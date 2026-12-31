module

public import MobilityMatters.Assemble.Search.ComposeFacts
public import MobilityMatters.Survey.EvacuationRows.Discovery
public import MobilityMatters.Survey.EvacuationRows.Tour
public import MobilityMatters.Survey.Evacuation.Models.TwoExitsF2f
public import MobilityMatters.Survey.Evacuation.Models.TwoExitsWireless
public import MobilityMatters.Survey.Evacuation.Models.Assumptions.TwoExitsF2f
public import MobilityMatters.Survey.Evacuation.Models.Assumptions.TwoExitsWireless

@[expose] public section

/-!
# Two exits on the circle: two robots need `1 + π/2`

The variants `two-exits-f2f` and `two-exits-wireless` [Pattanayak2018TwoExits]: two robots
start at the centre of the unit disk, and two exits lie on the boundary circle at a known
distance from each other.  Since the repair of the assembler (5 November 2026) the
generated model asks **both** exits to be on the circle and at the known distance
`w.sep` (`ExitsOk .two`).

**The first-discovery bound for a pair.**  By the time `1 + x` two unit-speed robots have
seen at most an arc measure `2x` of the circle.  If `2x < π`, the unseen part `U` has
measure more than `π`, so `U` and its rotation by the arc `d` between the exits meet: some
pair of points at the arc distance `d` is unseen, and with the exits there no robot is at an
exit by `1 + x`.  Hence every algorithm needs `1 + π/2` in the worst case, **whatever** the
separation `d` and the communication model.  The proof below takes the antipodal pairs
(`d = π`) of a grid of `2N` equally spaced points, the run of the pair found last (it agrees
with every other run up to that run's first hit of its hidden exit), and the packing bound
`counting_bound`, which gives `(N - 2) sin (π/2N) ≤ T - 1`; letting `N → ∞` gives
`1 + π/2 ≤ T`.

This discharges the generated lower bounds `1 + π/2` (face-to-face) and `2` (wireless).
The same argument shows that the survey's **wireless upper bound** `1 + π/3` (NOT STATED,
hub task 231) is false in the model (`two_exits_wireless_upper_false`, a remark): no algorithm
evacuates two robots through one of two exits of the circle before `1 + π/2` (see the tracker).

Non-vacuity: the walk around the circle solves every two-exit instance in `1 + 2π`
(`tour2_solves`), and the idle strategy, of cost `0`, is admitted.
-/

namespace MobilityMatters.Survey.EvacuationRows.TwoExits

open MobilityMatters.Search
open MobilityMatters.Assemble.Search
open MobilityMatters.Assemble.Search.Compose
open MobilityMatters.Assemble.Search.Assumptions
open MobilityMatters.Formalization
open MobilityMatters.Survey.Evacuation
open MobilityMatters.Survey.EvacuationDisk
open MobilityMatters.Survey.EvacuationDisk.WirelessLower
open MobilityMatters.Survey.EvacuationRows.Discovery
open MobilityMatters.Survey.EvacuationRows.Tour

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "S1" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1

/-! ## Geometry -/

/-- The antipode `-p` of a point `p` of the unit circle is again on the unit circle (`‖-p‖ = ‖p‖ = 1`). Used in `pair_grid_bound` (to apply `one_le_of_hit` to the second exit of a pair) and in `pairInst_wf` (the exit `-p` lies on the circle). -/
theorem neg_mem_S1 {p : E} (hp : p ∈ S1) : -p ∈ S1 := by
  rw [Metric.mem_sphere, dist_zero_right, norm_neg]
  rwa [Metric.mem_sphere, dist_zero_right] at hp

/-- A point of the unit circle differs from its antipode: `p = -p` would give `2 • p = 0`, so `p = 0`, which has norm `0 ≠ 1`. Used in `pairInst_card` to show that the two exits `p` and `-p` are distinct. -/
theorem ne_neg_of_mem_S1 {p : E} (hp : p ∈ S1) : p ≠ -p := by
  intro h
  have h2 : (2 : ℝ) • p = 0 := by rw [two_smul]; nth_rewrite 2 [h]; exact add_neg_cancel p
  have hp0 : p = 0 := by
    rcases smul_eq_zero.mp h2 with h' | h'
    · norm_num at h'
    · exact h'
  rw [Metric.mem_sphere, hp0, dist_self] at hp
  norm_num at hp

/-- A point `p` of the unit circle is at distance `2` from its antipode `-p`, since `dist p (-p) = ‖2 • p‖ = 2‖p‖ = 2`. Used in `pairInst_wf` to show that the two exits are at the known separation `2`. -/
theorem dist_neg_of_mem_S1 {p : E} (hp : p ∈ S1) : dist p (-p) = 2 := by
  rw [dist_eq_norm, sub_neg_eq_add, ← two_smul ℝ p, norm_smul]
  rw [Metric.mem_sphere, dist_zero_right] at hp
  rw [hp]
  norm_num

/-- The grid point `N` steps further on a grid of `2N` points is the antipode. -/
theorem gridPt_add_half (N l : ℕ) (hN : 0 < N) :
    gridPt (2 * N) (l + N) = -gridPt (2 * N) l := by
  unfold gridPt
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have harg : 2 * Real.pi * ((l + N : ℕ) : ℝ) / ((2 * N : ℕ) : ℝ) =
      2 * Real.pi * (l : ℝ) / ((2 * N : ℕ) : ℝ) + Real.pi := by
    push_cast
    field_simp
  rw [harg]
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [circlePoint, Real.cos_add_pi, Real.sin_add_pi]

/-! ## The first hit by some robot -/

/-- **The first hit of a point by some robot of a team**, when some robot reaches it. -/
theorem some_hit_spec {k : ℕ} {γ : Fin k → ℝ → E} {p : E}
    (hspeed : ∀ i, SpeedBounded 1 (γ i)) (hne : ∃ i t, 0 ≤ t ∧ γ i t = p) :
    ∃ F : ℝ, 0 ≤ F ∧ (∃ i, γ i F = p) ∧ ∀ i t, 0 ≤ t → γ i t = p → F ≤ t := by
  classical
  let H : Fin k → Prop := fun i => ∃ t, 0 ≤ t ∧ γ i t = p
  let a : Fin k → ℝ := fun i =>
    if h : H i then Classical.choose (hit_spec (hspeed i) h) else 0
  have ha : ∀ i (h : H i), 0 ≤ a i ∧ γ i (a i) = p ∧ ∀ t, 0 ≤ t → γ i t = p → a i ≤ t := by
    intro i h
    have hs := Classical.choose_spec (hit_spec (hspeed i) h)
    simp only [a, h, ↓reduceDIte]
    exact hs
  let S : Finset (Fin k) := Finset.univ.filter H
  obtain ⟨i₀, t₀, ht₀, hit₀⟩ := hne
  have hS : S.Nonempty := ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, t₀, ht₀, hit₀⟩⟩
  obtain ⟨j, hjS, hj⟩ := Finset.exists_mem_eq_inf' hS a
  have hHj : H j := (Finset.mem_filter.mp hjS).2
  refine ⟨S.inf' hS a, ?_, ⟨j, ?_⟩, ?_⟩
  · rw [hj]; exact (ha j hHj).1
  · rw [hj]; exact (ha j hHj).2.1
  · intro i t ht0 ht
    have hHi : H i := ⟨t, ht0, ht⟩
    have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hHi⟩
    exact le_trans (Finset.inf'_le a hiS) ((ha i hHi).2.2 t ht0 ht)

/-! ## The pair families and the bound -/

/-- The hypotheses on a family of runs indexed by the hidden exit `p` of the pair
`{p, -p}`: start at the centre, unit speed, agreement while neither hidden exit has been
reached, and some robot at an exit of the pair by `T`. -/
structure PairFamily (k : ℕ) (run : E → Fin k → ℝ → E) (T : ℝ) : Prop where
  start : ∀ p ∈ S1, ∀ i, run p i 0 = 0
  speed : ∀ p ∈ S1, ∀ i, SpeedBounded 1 (run p i)
  agree : ∀ p q, p ∈ S1 → q ∈ S1 → ∀ s, 0 ≤ s →
    (∀ j u, 0 ≤ u → u ≤ s → run p j u ≠ p) →
    (∀ j u, 0 ≤ u → u ≤ s → run q j u ≠ q) → ∀ i, run p i s = run q i s
  reach : ∀ p ∈ S1, ∃ i t, 0 ≤ t ∧ t ≤ T ∧ (run p i t = p ∨ run p i t = -p)

/-- **The finite core**: with the `N ≥ 2` antipodal pairs of a grid of `2N` points,
`1 + (N - 2) · sin (π/2N) ≤ T`. -/
theorem pair_grid_bound {k : ℕ} (hk : 0 < k) (hk2 : k ≤ 2) {run : E → Fin k → ℝ → E}
    {T : ℝ} (h : PairFamily k run T) {N : ℕ} (hN : 2 ≤ N) :
    1 + ((N : ℝ) - 2) * Real.sin (Real.pi / (2 * N)) ≤ T := by
  classical
  let M : ℕ := 2 * N
  have hM2 : 2 ≤ M := by omega
  let pt : ℕ → E := gridPt M
  have hpt : ∀ l, pt l ∈ S1 := fun l => gridPt_mem M l
  have hT1 : 1 ≤ T := by
    obtain ⟨i, t, ht0, htT, ht⟩ := h.reach _ (hpt 0)
    rcases ht with ht | ht
    · exact (one_le_of_hit (h.start _ (hpt 0) i) (h.speed _ (hpt 0) i) (hpt 0) ht0 ht).trans htT
    · exact (one_le_of_hit (h.start _ (hpt 0) i) (h.speed _ (hpt 0) i) (neg_mem_S1 (hpt 0))
        ht0 ht).trans htT
  -- the first hit of the hidden exit, capped at `T`
  have hex : ∀ l, ∃ F : ℝ, 1 ≤ F ∧ F ≤ T ∧
      (∀ j u, 0 ≤ u → u < F → run (pt l) j u ≠ pt l) ∧
      ∃ i t, 0 ≤ t ∧ t ≤ F ∧ (run (pt l) i t = pt l ∨ run (pt l) i t = -pt l) := by
    intro l
    by_cases hA : ∃ i t, 0 ≤ t ∧ t ≤ T ∧ run (pt l) i t = pt l
    · obtain ⟨i₀, t₀, ht₀, ht₀T, hit₀⟩ := hA
      obtain ⟨F, hF0, ⟨i, hi⟩, hmin⟩ :=
        some_hit_spec (h.speed _ (hpt l)) ⟨i₀, t₀, ht₀, hit₀⟩
      refine ⟨F, one_le_of_hit (h.start _ (hpt l) i) (h.speed _ (hpt l) i) (hpt l) hF0 hi,
        (hmin i₀ t₀ ht₀ hit₀).trans ht₀T, ?_, i, F, hF0, le_rfl, Or.inl hi⟩
      intro j u hu0 huF hu
      have := hmin j u hu0 hu
      linarith
    · push Not at hA
      refine ⟨T, hT1, le_rfl, fun j u hu0 huT => hA j u hu0 huT.le, ?_⟩
      exact h.reach _ (hpt l)
  choose F hF1 hFT hFno hFvis using hex
  obtain ⟨q, -, hqmax⟩ := Finset.exists_max_image (Finset.range M) F
    ⟨0, Finset.mem_range.mpr (by omega)⟩
  -- the run of `q` meets every pair by `T`
  have hvis : ∀ l, l ∈ Finset.range M → ∃ i t, 0 ≤ t ∧ t ≤ T ∧
      (run (pt q) i t = pt l ∨ run (pt q) i t = -pt l) := by
    intro l hl
    have hlt : ∀ s, 0 ≤ s → s < F l → ∀ i, run (pt l) i s = run (pt q) i s := by
      intro s hs0 hsF i
      apply h.agree _ _ (hpt l) (hpt q) s hs0
      · intro j u hu0 hus
        exact hFno l j u hu0 (by linarith)
      · intro j u hu0 hus
        exact hFno q j u hu0 (by linarith [hqmax l hl])
    have hag : ∀ s, 0 ≤ s → s ≤ F l → ∀ i, run (pt l) i s = run (pt q) i s := by
      intro s hs0 hsF i
      rcases lt_or_eq_of_le hsF with hs | hs
      · exact hlt s hs0 hs i
      · rw [hs]
        exact agree_at_limit (h.speed _ (hpt l) i) (h.speed _ (hpt q) i)
          (by linarith [hF1 l]) (fun s hs0 hs' => hlt s hs0 hs' i)
    obtain ⟨i, t, ht0, htF, hvt⟩ := hFvis l
    refine ⟨i, t, ht0, htF.trans (hFT l), ?_⟩
    rw [← hag t ht0 htF i]
    exact hvt
  -- one visited point of every antipodal pair
  have hpair : ∀ m, m < N → ∃ c, (c = m ∨ c = m + N) ∧
      ∃ i t, 0 ≤ t ∧ t ≤ T ∧ run (pt q) i t = pt c := by
    intro m hm
    obtain ⟨i, t, ht0, htT, hv⟩ := hvis m (Finset.mem_range.mpr (by omega))
    rcases hv with hv | hv
    · exact ⟨m, Or.inl rfl, i, t, ht0, htT, hv⟩
    · refine ⟨m + N, Or.inr rfl, i, t, ht0, htT, ?_⟩
      rw [hv]
      exact (gridPt_add_half N m (by omega)).symm
  choose! c hc hcvis using hpair
  have hclt : ∀ m, m < N → c m < M := by
    intro m hm
    rcases hc m hm with h1 | h1 <;> omega
  have hcinj : Set.InjOn c (Finset.range N) := by
    intro a ha b hb hab
    have ha' : a < N := Finset.mem_range.mp ha
    have hb' : b < N := Finset.mem_range.mp hb
    rcases hc a ha' with h1 | h1 <;> rcases hc b hb' with h2 | h2 <;> omega
  set d : ℝ := 2 * Real.sin (Real.pi / (M : ℝ)) with hd
  have hMpos : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  have hdpos : 0 < d := by
    have : Real.pi / (M : ℝ) < Real.pi := by
      rw [div_lt_iff₀ hMpos]
      have : (2 : ℝ) ≤ M := by exact_mod_cast hM2
      nlinarith [Real.pi_pos]
    have := Real.sin_pos_of_pos_of_lt_pi (div_pos Real.pi_pos hMpos) this
    rw [hd]; linarith
  let toExit : ℕ → Exit := fun l => ⟨pt l, hpt l⟩
  let I : Finset ℕ := (Finset.range N).image c
  have hIlt : ∀ l ∈ I, l < M := by
    intro l hl
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hl
    exact hclt m (Finset.mem_range.mp hm)
  let P : Finset Exit := I.image toExit
  have hinj : Set.InjOn toExit I := by
    intro a ha b hb hab
    by_contra hne
    have hs := gridPt_sep hM2 (hIlt a ha) (hIlt b hb) hne
    have : pt a = pt b := congrArg Exit.pos hab
    change gridPt M a = gridPt M b at this
    rw [this, dist_self] at hs
    linarith
  have hIcard : I.card = N := by
    rw [Finset.card_image_of_injOn hcinj, Finset.card_range]
  have hPcard : P.card = N := by
    rw [Finset.card_image_of_injOn hinj, hIcard]
  have hPne : P.Nonempty := by
    rw [← Finset.card_pos, hPcard]; omega
  have hb := counting_bound (by omega) (run (pt q)) (h.start _ (hpt q)) (h.speed _ (hpt q))
    P hPne d hdpos
    (by
      intro e₁ he₁ e₂ he₂ hne
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp he₁
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp he₂
      have hab : a ≠ b := fun h' => hne (by rw [h'])
      exact gridPt_sep hM2 (hIlt a ha) (hIlt b hb) hab)
    T hT1
    (by
      intro e he
      obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp he
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hl
      obtain ⟨i, t, ht0, htT, ht⟩ := hcvis m (Finset.mem_range.mp hm)
      exact ⟨i, t, ht0, htT, ht⟩)
  rw [hPcard] at hb
  have hkr : (k : ℝ) ≤ 2 := by exact_mod_cast hk2
  have hnn : 0 ≤ T - 1 + d := by linarith
  have h2 : (N : ℝ) * d ≤ 2 * (T - 1 + d) :=
    hb.trans (mul_le_mul_of_nonneg_right hkr hnn)
  have hMcast : (M : ℝ) = 2 * N := by simp [M]
  rw [hd, hMcast] at h2
  nlinarith

/-- For every `η > 0` some `N ≥ 2` makes `(N - 2) · sin (π/2N)` exceed `π/2 - η`. -/
theorem exists_pair_grid {η : ℝ} (hη : 0 < η) :
    ∃ N : ℕ, 2 ≤ N ∧ Real.pi / 2 - η < ((N : ℝ) - 2) * Real.sin (Real.pi / (2 * N)) := by
  obtain ⟨M, hM, hlt⟩ := Discovery.exists_grid (η := 2 * η) (by linarith)
  refine ⟨M, hM, ?_⟩
  have hMpos : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  have hM2 : (0 : ℝ) ≤ (M : ℝ) - 2 := by
    have : (2 : ℝ) ≤ M := by exact_mod_cast hM
    linarith
  set y : ℝ := Real.pi / (2 * M) with hy
  have hy0 : 0 ≤ y := by positivity
  have hyπ : y ≤ Real.pi := by
    rw [hy, div_le_iff₀ (by positivity)]
    have : (1 : ℝ) ≤ 2 * M := by
      have : (2 : ℝ) ≤ M := by exact_mod_cast hM
      linarith
    nlinarith [Real.pi_pos]
  have hsin_y : 0 ≤ Real.sin y := Real.sin_nonneg_of_nonneg_of_le_pi hy0 hyπ
  have hdouble : Real.sin (Real.pi / M) ≤ 2 * Real.sin y := by
    have h2y : Real.pi / M = 2 * y := by rw [hy]; field_simp
    rw [h2y, Real.sin_two_mul]
    have := Real.cos_le_one y
    nlinarith
  have := mul_le_mul_of_nonneg_left hdouble hM2
  nlinarith

/-- **The first-discovery bound for a pair of antipodal exits**: some pair is reached
only at the time `1 + π/2`, or later, by at most two robots. -/
theorem pair_bound {k : ℕ} (hk : 0 < k) (hk2 : k ≤ 2) {run : E → Fin k → ℝ → E} {T : ℝ}
    (h : PairFamily k run T) : 1 + Real.pi / 2 ≤ T := by
  by_contra hT
  push Not at hT
  obtain ⟨N, hN, hlt⟩ := exists_pair_grid (η := 1 + Real.pi / 2 - T) (by linarith)
  have := pair_grid_bound hk hk2 h hN
  linarith

/-! ## The instances of the generated models -/

/-- The two-exit instance with the hidden exit `p` and the other exit `-p` (the exits at
the distance `2`, known to the robots). -/
noncomputable def pairInst (p : E) : SearchInstance :=
  { instanceOf .disk .two 2 with hidden := p, exits := {p, -p}, sep := 2 }

/-- The pair instance `pairInst p` of a point `p` of the unit circle has exactly two exits, `p` and `-p`; they are distinct by `ne_neg_of_mem_S1`. Used in `pairInst_wf` (the exit-count field) and in `pairInst_sameShape`. -/
theorem pairInst_card {p : E} (hp : p ∈ S1) : (pairInst p).exits.card = 2 := by
  show ({p, -p} : Finset E).card = 2
  rw [Finset.card_insert_of_notMem (by simpa using ne_neg_of_mem_S1 hp)]
  simp

/-- **The pair instances are well formed** in every disk variant with two exits, two
robots, no faults and equal speeds. -/
theorem pairInst_wf {P : Parts} (hd : P.domain = Family.Domain.Disk.meaning)
    (he : P.exits = Family.Exits.Two.meaning) (hr : P.robots = Family.Robots.Two.meaning)
    (hb : P.budget = 0) (hs : P.speeds = Model.Speeds.Equal.meaning)
    {p : E} (hp : p ∈ S1) (hwt : P.goal.weightOk (pairInst p)) : WellFormed P (pairInst p) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, hwt⟩
  · rw [hr]; rfl
  · rw [he, hd]
    refine ⟨pairInst_card hp, ?_, ?_⟩
    · intro x hx
      have hx' : x = p ∨ x = -p := by simpa [pairInst] using hx
      rcases hx' with rfl | rfl
      · exact hp
      · exact neg_mem_S1 hp
    · intro x hx y hy hxy
      have hx' : x = p ∨ x = -p := by simpa [pairInst] using hx
      have hy' : y = p ∨ y = -p := by simpa [pairInst] using hy
      show dist x y = 2
      rcases hx' with rfl | rfl <;> rcases hy' with rfl | rfl
      · exact absurd rfl hxy
      · exact dist_neg_of_mem_S1 hp
      · rw [dist_comm]; exact dist_neg_of_mem_S1 hp
      · exact absurd rfl hxy
  · rw [hd]
    exact ⟨hp, rfl, rfl, by simp [pairInst]⟩
  · show 0 < 2; norm_num
  · show 0 < 2; norm_num
  · rw [hb]; show (∅ : Finset ℕ).card ≤ 0; simp
  · rw [hs]; trivial

/-- Any two pair instances `pairInst p` and `pairInst q` with `p, q` on the unit circle have the same shape: all fields agree by `rfl`, and the exit counts agree (both are `2`) by `pairInst_card`. Used in `deadline_ge` to apply `CommOk.found_of_none`, so that two runs agree until one of them finds its hidden exit. -/
theorem pairInst_sameShape {p q : E} (hp : p ∈ S1) (hq : q ∈ S1) :
    SameShape (pairInst p) (pairInst q) := by
  refine ⟨rfl, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rw [pairInst_card hp, pairInst_card hq]

/-! ## The lower bound over the generated models -/

/-- **Every admissible algorithm of a two-exit disk variant that solves every instance it
admits has deadline at least `1 + π/2`**, whatever the communication model. -/
theorem deadline_ge {axes : SearchAxes} {P : Parts} (hd : P.domain = Family.Domain.Disk.meaning)
    (he : P.exits = Family.Exits.Two.meaning) (hr : P.robots = Family.Robots.Two.meaning)
    (hf : P.faults = Model.Faults.None.meaning) (hs : P.speeds = Model.Speeds.Equal.meaning)
    (hg : P.goal = Family.Evacuation.Goal.All.meaning)
    (hmv : P.movement = Family.Patrolling.Movement.OneWay.meaning) (hb : P.budget = 0)
    (A : (assemble axes evacuationGoal P).Algo)
    (hsol : ∀ w, (assemble axes evacuationGoal P).admits A w →
      (assemble axes evacuationGoal P).Solves A w) :
    1 + Real.pi / 2 ≤ A.val.T := by
  have hA : Admissible P A.val := A.property
  obtain ⟨hk, hstart, hspeed, -, hcomm, -, -, -⟩ := hA
  have hst : P.goal.startOk = Goal.commonStart := by rw [hg]; rfl
  rw [hst] at hstart
  have hk2 : A.val.k = 2 := by
    have h := hk
    rw [hr] at h
    exact h
  have hwf : ∀ {p : E}, p ∈ S1 → WellFormed P (pairInst p) := fun hp =>
    pairInst_wf hd he hr hb hs hp (by rw [hg]; exact fun h => nomatch h)
  let run : E → Fin A.val.k → ℝ → E := fun p => A.val.γ (pairInst p) A.val.coins
  refine pair_bound (k := A.val.k) (by omega) (by omega) (run := run) ⟨?_, ?_, ?_, ?_⟩
  · intro p hp i
    exact hstart _ (hwf hp) _ i
  · intro p hp i
    have h := hspeed _ (hwf hp)
    rw [hs] at h
    exact h i
  · intro p q hp hq s hs0 hnp hnq i
    by_contra hne
    have hc := hcomm _ _ (hwf hp) (hwf hq)
    obtain ⟨j, u, hu0, hus, hfound⟩ :=
      CommOk.found_of_none hf hc (pairInst_sameShape hp hq) A.val.coins i s hne
    rcases hfound with ⟨s', hs'0, hs'u, hs'⟩ | ⟨s', hs'0, hs'u, hs'⟩
    · exact hnp j s' hs'0 (by linarith) hs'
    · exact hnq j s' hs'0 (by linarith) hs'
  · intro p hp
    have hadm : (assemble axes evacuationGoal P).admits A ⟨pairInst p, hwf hp⟩ := by
      show (pairInst p).k = A.val.k
      rw [hk2]; rfl
    have h := hsol ⟨pairInst p, hwf hp⟩ hadm
    have hk0 : 0 < A.val.k := by omega
    change P.movement.constrain P.domain.closedFence A.val (pairInst p)
      (P.goal.within P.algorithm (withDeadline A.val
        (P.goal.deadline P.domain P.speeds A.val (pairInst p))) (pairInst p)) at h
    rw [hmv, hd, hg] at h
    obtain ⟨t, ht0, htT, e, hemem, het⟩ := h ⟨0, hk0⟩ (by simp [pairInst, instanceOf])
    have he' : e = p ∨ e = -p := by simpa [pairInst] using hemem
    refine ⟨⟨0, hk0⟩, t, ht0, htT, ?_⟩
    rcases he' with rfl | rfl
    · exact Or.inl het
    · exact Or.inr het

/-! ## Non-vacuity: the walk around the circle -/

/-- **The tour is admissible** in every disk variant (any number of exits). -/
theorem tour2_admissible {P : Parts} (hd : P.domain = Family.Domain.Disk.meaning) {k : ℕ}
    (hk : P.robots.ok k) (hstart : P.goal.startOk = Goal.commonStart)
    (hspeeds : P.speeds = Model.Speeds.Equal.meaning ∨ P.speeds = Model.Speeds.Distinct.meaning)
    (hfaults : P.faults = Model.Faults.None.meaning ∨ P.faults = Model.Faults.Crash.meaning ∨
      P.faults = Model.Faults.Byzantine.meaning)
    (hcoins : P.algorithm.AdmitsCoinFree) : Admissible P (tour k) := by
  have hfacts : ∀ w, WellFormed P w → w.start = 0 ∧ w.domain = unitDisk := by
    intro w hw
    have hdom := hw.2.2.1
    rw [hd] at hdom
    exact ⟨hdom.2.2.1, hdom.2.1⟩
  have hrel : ∀ (w : SearchInstance) (i : Fin k),
      Reliable (fun _ t => walkPos t : Fin k → ℝ → E) w.hidden
        (fun _ t => if walkPos t = w.hidden then some w.hidden else none) i :=
    fun w i => reports_reliable (fun _ _ => rfl) i
  have hsp : ∀ (w : SearchInstance) (i : Fin k),
      SpeedBounded 1 ((tour k).γ w (tour k).coins i) := by
    intro w i s t hs hst
    have := dist_walkPos_le hs hst
    show dist (walkPos s) (walkPos t) ≤ 1 * (t - s)
    linarith
  refine ⟨hk, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro w hw
    rw [hstart]
    intro r i
    show walkPos 0 = w.start
    rw [walkPos_zero, (hfacts w hw).1]
  · intro w hw
    exact speedOk_of_unit hspeeds (hsp w) (fun hs i => one_le_speeds_disk hw hd hs i)
  · intro w hw r i t ht
    show walkPos t ∈ w.domain
    rw [(hfacts w hw).2, unitDisk, Metric.mem_closedBall, dist_eq_norm, sub_zero]
    exact norm_walkPos_le ht
  · intro w w' hw hw' hshape r i s hne
    exact absurd rfl hne
  · intro w hw
    rcases hfaults with h | h | h <;> rw [h]
    · intro i; exact hrel w i
    · refine ⟨fun i _ => hrel w i, ?_⟩
      intro i _ t y hy
      exact (hrel w i).2 t y hy
    · intro i _; exact hrel w i
  · exact hcoins _ (fun _ _ _ _ _ => rfl)
  · rcases hspeeds with hs | hs <;> rw [hs]
    · intro _ i
      rfl
    · intro h
      cases h

/-- **The tour solves every instance of a disk variant with the goal `all`** (any number of
exits): every robot passes the hidden exit by `1 + 2π`. -/
theorem tour2_solves {axes : SearchAxes} {P : Parts} (hd : P.domain = Family.Domain.Disk.meaning)
    (hg : P.goal = Family.Evacuation.Goal.All.meaning)
    (hmv : P.movement = Family.Patrolling.Movement.OneWay.meaning) {k : ℕ} (hk : P.robots.ok k)
    (hspeeds : P.speeds = Model.Speeds.Equal.meaning ∨ P.speeds = Model.Speeds.Distinct.meaning)
    (hfaults : P.faults = Model.Faults.None.meaning ∨ P.faults = Model.Faults.Crash.meaning ∨
      P.faults = Model.Faults.Byzantine.meaning)
    (hcoins : P.algorithm.AdmitsCoinFree)
    (w : (assemble axes evacuationGoal P).World) :
    (assemble axes evacuationGoal P).Solves
      ⟨tour k, tour2_admissible hd hk (by rw [hg]; rfl) hspeeds hfaults hcoins⟩ w := by
  have hw : WellFormed P w.1 := w.2
  have hdom := hw.2.2.1
  rw [hd] at hdom
  obtain ⟨hS, -, -, hmem⟩ := hdom
  obtain ⟨t, ht0, htT, hwalk⟩ := walkPos_hits hS
  change P.movement.constrain P.domain.closedFence (tour k) w.1
    (P.goal.within P.algorithm
      (withDeadline (tour k) (P.goal.deadline P.domain P.speeds (tour k) w.1)) w.1)
  rw [hmv, hd, hg]
  intro i _
  exact ⟨t, ht0, htT, w.1.hidden, hmem, hwalk⟩

/-- **Non-vacuity of the two lower bounds**: the tour of two robots solves every instance,
and the idle strategy, of cost `0 < 1 + π/2`, is admitted on every instance. -/
theorem nonvacuous :
    (∃ A : Models.model_two_exits_f2f.Algo, ∀ w, Models.model_two_exits_f2f.admits A w →
      Models.model_two_exits_f2f.Solves A w) ∧
    (∃ A : Models.model_two_exits_wireless.Algo, ∀ w,
      Models.model_two_exits_wireless.admits A w → Models.model_two_exits_wireless.Solves A w) ∧
    (∃ A : Models.model_two_exits_f2f.Algo, ∀ w, Models.model_two_exits_f2f.admits A w ∧
      Models.model_two_exits_f2f.cost A w = 0) ∧
    (∃ A : Models.model_two_exits_wireless.Algo, ∀ w,
      Models.model_two_exits_wireless.admits A w ∧ Models.model_two_exits_wireless.cost A w = 0) := by
  refine ⟨⟨⟨tour 2, tour2_admissible (P := Models.parts_two_exits_f2f) (k := 2) rfl rfl rfl
        (Or.inl rfl) (Or.inl rfl) Model.Algorithm.Deterministic.admitsCoinFree⟩,
      fun w _ => tour2_solves (P := Models.parts_two_exits_f2f) rfl rfl rfl rfl (Or.inl rfl)
        (Or.inl rfl) Model.Algorithm.Deterministic.admitsCoinFree w⟩,
    ⟨⟨tour 2, tour2_admissible (P := Models.parts_two_exits_wireless) (k := 2) rfl rfl rfl
        (Or.inl rfl) (Or.inl rfl) Model.Algorithm.Deterministic.admitsCoinFree⟩,
      fun w _ => tour2_solves (P := Models.parts_two_exits_wireless) rfl rfl rfl rfl (Or.inl rfl)
        (Or.inl rfl) Model.Algorithm.Deterministic.admitsCoinFree w⟩,
    ⟨⟨idleStrategy 2, idleStrategy_admissible Models.parts_two_exits_f2f rfl rfl (Or.inl rfl)
        disk_startIn (Or.inl rfl) Model.Algorithm.Deterministic.admitsCoinFree⟩,
      fun w => ⟨?_, ?_⟩⟩,
    ⟨⟨idleStrategy 2, idleStrategy_admissible Models.parts_two_exits_wireless rfl rfl (Or.inl rfl)
        disk_startIn (Or.inl rfl) Model.Algorithm.Deterministic.admitsCoinFree⟩,
      fun w => ⟨?_, ?_⟩⟩⟩
  · exact w.2.1
  · change (idleStrategy 2).dist.expect (fun _ => (idleStrategy 2).T) = 0
    rw [SearchDistribution.expect_const]; rfl
  · exact w.2.1
  · change (idleStrategy 2).dist.expect (fun _ => (idleStrategy 2).T) = 0
    rw [SearchDistribution.expect_const]; rfl

/-- A world of the two-exit models (the exits `(1,0)` and `(-1,0)`). -/
theorem refPoint_mem : (circlePoint 0) ∈ S1 := circlePoint_mem_sphere 0

/-- **`obligation_lb_Pattanayak2018TwoExits_two_exits_f2f_0`**: two face-to-face robots need
`1 + π/2` to evacuate the disk through one of two exits of the circle. -/
theorem Pattanayak2018TwoExits_two_exits_f2f_lower :
    Claims.evacuation.obligation_lb_Pattanayak2018TwoExits_two_exits_f2f_0
      Models.model_two_exits_f2f Models.model_two_exits_f2f_assumptions := by
  change RNeeds Models.model_two_exits_f2f (1 + Real.pi / 2)
  refine RNeeds.of_attained ?_
  intro A hsol
  refine ⟨⟨pairInst (circlePoint 0), pairInst_wf (P := Models.parts_two_exits_f2f) rfl rfl
    rfl rfl rfl refPoint_mem (fun h => nomatch h)⟩, ?_⟩
  change 1 + Real.pi / 2 ≤ A.val.dist.expect (fun _ => A.val.T)
  rw [SearchDistribution.expect_const]
  exact deadline_ge (P := Models.parts_two_exits_f2f) rfl rfl rfl rfl rfl rfl rfl rfl A hsol

/-- **The wireless lower bound `1 + π/2`**, over the generated model. -/
theorem two_exits_wireless_deadline (A : Models.model_two_exits_wireless.Algo)
    (hsol : ∀ w, Models.model_two_exits_wireless.admits A w →
      Models.model_two_exits_wireless.Solves A w) : 1 + Real.pi / 2 ≤ A.val.T :=
  deadline_ge (P := Models.parts_two_exits_wireless) rfl rfl rfl rfl rfl rfl rfl rfl A hsol

/-- **`obligation_lb_Pattanayak2018TwoExits_two_exits_wireless_0`**: two wireless robots need
`2` (indeed `1 + π/2 > 2`). -/
theorem Pattanayak2018TwoExits_two_exits_wireless_lower :
    Claims.evacuation.obligation_lb_Pattanayak2018TwoExits_two_exits_wireless_0
      Models.model_two_exits_wireless Models.model_two_exits_wireless_assumptions := by
  change RNeeds Models.model_two_exits_wireless 2
  refine RNeeds.of_attained ?_
  intro A hsol
  refine ⟨⟨pairInst (circlePoint 0), pairInst_wf (P := Models.parts_two_exits_wireless) rfl
    rfl rfl rfl rfl refPoint_mem (fun h => nomatch h)⟩, ?_⟩
  change 2 ≤ A.val.dist.expect (fun _ => A.val.T)
  rw [SearchDistribution.expect_const]
  have := two_exits_wireless_deadline A hsol
  linarith [Real.pi_gt_three]

/-- **Remark: the survey's wireless upper bound `1 + π/3` is false in the model**: every
algorithm that solves every instance has deadline at least `1 + π/2 > 1 + π/3`.  The survey row
for [Pattanayak2018TwoExits] (time `1 + π/3`) is NOT STATED (hub task 231, ruling of
19 Nov 2026: the source has no wireless upper-bound theorem), so this remark states the
proposition explicitly rather than through a withdrawn obligation; see the tracker. -/
theorem two_exits_wireless_upper_false :
    ¬ RClaim Models.model_two_exits_wireless Bound.finite Bound.finite Bound.finite
      (RBound.atMost (1 + Real.pi / 3)) := by
  rintro ⟨A, -, -, -, hcost, -, hsol⟩
  have h1 := two_exits_wireless_deadline A hsol
  have h2 : Models.model_two_exits_wireless.cost A
      ⟨pairInst (circlePoint 0), pairInst_wf (P := Models.parts_two_exits_wireless) rfl rfl
        rfl rfl rfl refPoint_mem (fun h => nomatch h)⟩ ≤ 1 + Real.pi / 3 := hcost _
  change A.val.dist.expect (fun _ => A.val.T) ≤ 1 + Real.pi / 3 at h2
  rw [SearchDistribution.expect_const] at h2
  linarith [Real.pi_pos]

#print axioms pair_bound
#print axioms Pattanayak2018TwoExits_two_exits_f2f_lower
#print axioms Pattanayak2018TwoExits_two_exits_wireless_lower
#print axioms two_exits_wireless_upper_false
#print axioms nonvacuous

end MobilityMatters.Survey.EvacuationRows.TwoExits
