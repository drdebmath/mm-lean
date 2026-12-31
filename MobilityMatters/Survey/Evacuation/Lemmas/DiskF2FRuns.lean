module

public import MobilityMatters.Techniques.Trajectories.LightCone
public import MobilityMatters.Survey.EvacuationDiskWirelessLower.Grid

@[expose] public section

/-!
# Face-to-face run families on the unit disk (shared lemmas)

Hub task 674 (cleanup, follow-up of #432), lemma file of the family `evacuation`. The ingredients
of [Czyzowicz2014Evacuating] Lemma 1 (pp. 5-6) used by the face-to-face lower bounds
`EvacuationRows/DiskF2FLower.lean` (rows of `disk_many_f2f`, `disk_crash_f2f`,
`disk_byzantine_f2f`) and `Evacuation/Rows/DiskThreeF2f.lean` (row of `disk_three_f2f`), and the
packing count used by `EvacuationRows/CentroidTwoLower.lean`. Before this file each of them held
its own copy (`F2FFamily` in `DiskF2FLower`, `F2FRuns` in `DiskThreeF2f`); the proofs below are
those copies, unchanged.

`F2FRuns k run T`: the runs `run p` indexed by the exit `p` on the unit circle, every robot
starting at the centre with speed at most `1` and at the exit by `T`, with face-to-face causality
in its weakest reading (`Cone.F2FCausal`: news travels at unit speed from the discovery). `F p`
is the first time a robot is at `p` in the run of `p`.

| source | Lean name | status |
|---|---|---|
| chord of angle in `[2c, 2π - 2c]` is at least `2 sin c` | `chord_ge` | PROVED |
| rotation invariance of chords; `circlePoint` is `2π`-periodic | `dist_rotate`, `circlePoint_add_two_pi` | PROVED |
| antipodes on the unit circle: `-p ∈ S1`, `dist p (-p) = 2` | `neg_mem_S1`, `dist_neg_of_mem_S1` | PROVED |
| packing: `k` unit-speed robots visit at most `k (T - ρ + d)/d` points of a `d`-separated set at distance `≥ ρ` | `counting_bound_points` | PROVED |
| first-discovery times exist | `F2FRuns.first`, `F2FRuns.F`, `F2FRuns.F_spec` | PROVED |
| runs agree up to the earlier first discovery (light cone) | `F2FRuns.agree` | PROVED |
| [Czyzowicz2014Evacuating] Lemma 1, two exits: `T ≥ min F + |pq|`; two late exits: `T ≥ 3 + |pq|` | `F2FRuns.late_pair`, `F2FRuns.late_late` | PROVED |
| Lemma 1, case of an exit found before `3`: its antipode costs `2` more | `F2FRuns.early_antipode` | PROVED |
| Lemma 1, the early exits of a separated set are at most `k (τ - 1 + d)/d` | `F2FRuns.early_count` | PROVED |

Imports: `Techniques/Trajectories/LightCone.lean` (the light-cone lemma) and
`EvacuationDiskWirelessLower/Grid.lean` (chord trigonometry, first hits); no row proof file and
no model.
-/

namespace MobilityMatters.Survey.Evacuation.LemmasDiskF2FRuns

open MobilityMatters.Search
open MobilityMatters.Survey.EvacuationDisk
open MobilityMatters.Survey.EvacuationDisk.WirelessLower
open MobilityMatters.Survey.EvacuationRows

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "S1" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1

/-! ## Chords and antipodes -/

/-- **Antipodal chord**: for `p` on the unit circle `S1`, the distance from `p` to `-p` is `2`
(the diameter). Used by `F2FRuns.early_antipode`. -/
theorem dist_neg_of_mem_S1 {p : E} (hp : p ∈ S1) : dist p (-p) = 2 := by
  rw [dist_eq_norm, sub_neg_eq_add, ← two_smul ℝ p, norm_smul]
  rw [Metric.mem_sphere, dist_zero_right] at hp
  rw [hp]
  norm_num

/-- **A chord of angle in `[2c, 2π - 2c]` is at least `2 sin c`.** -/
theorem chord_ge {α β c : ℝ} (hc0 : 0 ≤ c) (hc : c ≤ Real.pi / 2) (h1 : 2 * c ≤ α - β)
    (h2 : α - β ≤ 2 * Real.pi - 2 * c) :
    2 * Real.sin c ≤ dist (circlePoint α) (circlePoint β) := by
  have hsq := dist_circlePoint_sq α β
  have harg : α - β = 2 * ((α - β) / 2) := by ring
  rw [harg, two_sub_two_cos_two_mul] at hsq
  have hs : Real.sin c ≤ Real.sin ((α - β) / 2) :=
    sin_ge_of_mem hc0 hc (by linarith) (by linarith)
  have hsc : 0 ≤ Real.sin c :=
    Real.sin_nonneg_of_nonneg_of_le_pi hc0 (by linarith [Real.pi_pos])
  have hd := dist_nonneg (x := circlePoint α) (y := circlePoint β)
  nlinarith

/-- **Rotating both points does not change the chord.** -/
theorem dist_rotate (θ a b : ℝ) :
    dist (circlePoint (θ + a)) (circlePoint (θ + b)) = dist (circlePoint a) (circlePoint b) := by
  have h1 := dist_circlePoint_sq (θ + a) (θ + b)
  have h2 := dist_circlePoint_sq a b
  have e : θ + a - (θ + b) = a - b := by ring
  rw [e, ← h2] at h1
  have := dist_nonneg (x := circlePoint (θ + a)) (y := circlePoint (θ + b))
  have := dist_nonneg (x := circlePoint a) (y := circlePoint b)
  nlinarith

/-- `circlePoint` is `2π`-periodic: adding `2π` to the angle gives the same point. -/
theorem circlePoint_add_two_pi (θ : ℝ) : circlePoint (θ + 2 * Real.pi) = circlePoint θ := by
  apply PiLp.ext
  intro i
  fin_cases i
  · simp [Real.cos_add_two_pi]
  · simp [Real.sin_add_two_pi]

/-- The antipode `-p` of a point `p` of the unit circle `S1` is again on `S1`. Used by
`F2FRuns.early_antipode`. -/
theorem neg_mem_S1 {p : E} (hp : p ∈ S1) : -p ∈ S1 := by
  rw [Metric.mem_sphere, dist_zero_right, norm_neg]
  rwa [Metric.mem_sphere, dist_zero_right] at hp

/-! ## Counting the points visited by a team -/

/-- **Packing the visited points**: `k` robots of speed at most `1` starting at `c` visit, by the
time `T`, at most `k (T - ρ + d) / d` points of a `d`-separated set at distance at least `ρ`
from `c`. -/
theorem counting_bound_points {k : ℕ} (c : E) (ρ : ℝ)
    (γ : Fin k → ℝ → E)
    (hstart : ∀ i, γ i 0 = c)
    (hspeed : ∀ i, SpeedBounded 1 (γ i))
    (P : Finset E) (_hP : P.Nonempty) (d : ℝ) (hd : 0 < d)
    (hsep : ∀ e₁ ∈ P, ∀ e₂ ∈ P, e₁ ≠ e₂ → d ≤ dist e₁ e₂)
    (hboundary : ∀ e ∈ P, ρ ≤ dist c e)
    (T : ℝ) (hT : ρ ≤ T)
    (hall : ∀ e ∈ P, ∃ i, ∃ t, 0 ≤ t ∧ t ≤ T ∧ γ i t = e) :
    (P.card : ℝ) * d ≤ (k : ℝ) * ((T - ρ) + d) := by
  classical
  -- the points of `P` that robot `i` reaches by time `T`
  set V : Fin k → Finset E := fun i =>
    P.filter (fun e => ∃ t, 0 ≤ t ∧ t ≤ T ∧ γ i t = e) with hV
  have hVmem : ∀ (i : Fin k) (e : E),
      e ∈ V i ↔ e ∈ P ∧ ∃ t, 0 ≤ t ∧ t ≤ T ∧ γ i t = e := by
    intro i e
    simp [hV]
  -- for every robot, the times at which it reaches two different points of `P`
  -- are at least `d` apart
  have hpack : ∀ i : Fin k, (V i).card * d ≤ (T - ρ) + d := by
    intro i
    have hchoice : ∀ e ∈ V i, ∃ t, 0 ≤ t ∧ t ≤ T ∧ γ i t = e := by
      intro e he
      obtain ⟨t, ht0, ht1, hreach⟩ := (hVmem i e).mp he |>.2
      exact ⟨t, ht0, ht1, hreach⟩
    set τ : E → ℝ := fun e => if he : e ∈ V i then Classical.choose (hchoice e he) else 0 with hτdef
    have hτspec : ∀ e ∈ V i, 0 ≤ τ e ∧ τ e ≤ T ∧ γ i (τ e) = e := by
      intro e he
      have hval : τ e = Classical.choose (hchoice e he) := by
        simp only [hτdef]
        split
        · rfl
        · contradiction
      rw [hval]
      exact Classical.choose_spec (hchoice e he)
    have hτsep : ∀ e₁ ∈ V i, ∀ e₂ ∈ V i, e₁ ≠ e₂ → d ≤ |τ e₁ - τ e₂| := by
      intro e₁ he₁ e₂ he₂ hne
      have h1 : dist (γ i (τ e₁)) (γ i (τ e₂)) ≤ |τ e₁ - τ e₂| := by
        have hs := hspeed i
        by_cases hlt : τ e₁ ≤ τ e₂
        · have h := hs (τ e₁) (τ e₂) (hτspec e₁ he₁).1 hlt
          rw [abs_sub_comm, abs_of_nonneg (by linarith)]
          linarith
        · have hlt2 : τ e₂ ≤ τ e₁ := le_of_not_ge hlt
          have h := hs (τ e₂) (τ e₁) (hτspec e₂ he₂).1 hlt2
          rw [dist_comm] at h
          rw [abs_of_nonneg (by linarith)]
          linarith
      have h2 : d ≤ dist e₁ e₂ :=
        hsep e₁ ((hVmem i e₁).mp he₁).1 e₂ ((hVmem i e₂).mp he₂).1 hne
      have h3 : γ i (τ e₁) = e₁ := (hτspec e₁ he₁).2.2
      have h4 : γ i (τ e₂) = e₂ := (hτspec e₂ he₂).2.2
      rw [h3, h4] at h1
      exact le_trans h2 h1
    have hτbounds : ∀ e ∈ V i, ρ ≤ τ e ∧ τ e ≤ T := by
      intro e he
      have h1 := hspeed i 0 (τ e) le_rfl (hτspec e he).1
      rw [hstart i, (hτspec e he).2.2, one_mul, sub_zero] at h1
      exact ⟨(hboundary e ((hVmem i e).mp he).1).trans h1, (hτspec e he).2.1⟩
    set S : Finset ℝ := (V i).image τ with hS
    have hSbounds : ∀ x ∈ S, ρ ≤ x ∧ x ≤ T := by
      intro x hx
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hx
      exact hτbounds e he
    have hSsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → d ≤ |x - y| := by
      intro x hx y hy hxy
      obtain ⟨e₁, he₁, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨e₂, he₂, rfl⟩ := Finset.mem_image.mp hy
      have hne' : e₁ ≠ e₂ := by
        intro hcon
        subst hcon
        exact hxy rfl
      exact hτsep e₁ he₁ e₂ he₂ hne'
    have hcard : S.card = (V i).card := by
      rw [hS]
      apply Finset.card_image_of_injOn
      intro e₁ he₁ e₂ he₂ hEq
      by_contra hne
      have h := hτsep e₁ he₁ e₂ he₂ hne
      rw [hEq, sub_self, abs_zero] at h
      linarith
    have hpack' := packing_le (S.card) S d ρ T rfl hd hT hSbounds hSsep
    rw [hcard] at hpack'
    exact hpack'
  -- every point of `P` is reached by one of the robots
  have hcover : P ⊆ Finset.biUnion Finset.univ (fun i => V i) := by
    intro e he
    obtain ⟨i, t, ht0, ht1, hreach⟩ := hall e he
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, (hVmem i e).2 ⟨he, ⟨t, ht0, ht1, hreach⟩⟩⟩
  have hcardsum : P.card ≤ ∑ i : Fin k, (V i).card :=
    le_trans (Finset.card_le_card hcover) (Finset.card_biUnion_le)
  have hcardsum' : (P.card : ℝ) ≤ ∑ i : Fin k, ((V i).card : ℝ) := by
    exact_mod_cast hcardsum
  have hsum' : (∑ i : Fin k, ((V i).card : ℝ)) * d ≤ (k : ℝ) * ((T - ρ) + d) := by
    have h1 : ∑ i : Fin k, ((V i).card : ℝ) * d ≤ ∑ i : Fin k, ((T - ρ) + d) := by
      refine Finset.sum_le_sum fun i _ => ?_
      exact_mod_cast hpack i
    calc (∑ i : Fin k, ((V i).card : ℝ)) * d = ∑ i : Fin k, ((V i).card : ℝ) * d :=
        Finset.sum_mul Finset.univ (fun i : Fin k => ((V i).card : ℝ)) d
      _ ≤ ∑ i : Fin k, ((T - ρ) + d) := h1
      _ = (k : ℝ) * ((T - ρ) + d) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
        ring
  have hd0 : 0 ≤ d := hd.le
  calc (P.card : ℝ) * d ≤ (∑ i : Fin k, ((V i).card : ℝ)) * d := by
        exact mul_le_mul_of_nonneg_right hcardsum' hd0
      _ ≤ (k : ℝ) * ((T - ρ) + d) := hsum'

/-! ## The runs -/

/-- The runs indexed by the exit, with **face-to-face** causality (in its weakest reading),
in which every robot reaches the exit by `T`. -/
structure F2FRuns (k : ℕ) (run : E → Fin k → ℝ → E) (T : ℝ) : Prop where
  start : ∀ p ∈ S1, ∀ i, run p i 0 = 0
  speed : ∀ p ∈ S1, ∀ i, SpeedBounded 1 (run p i)
  causal : ∀ p q, p ∈ S1 → q ∈ S1 → Cone.F2FCausal (run p) (run q) p q
  reach : ∀ p ∈ S1, ∀ i, ∃ t, 0 ≤ t ∧ t ≤ T ∧ run p i t = p

section Family

variable {k : ℕ} {run : E → Fin k → ℝ → E} {T : ℝ}

/-- **Existence of the first discovery time** (team of `k > 0` robots): for any `p`, there is an
`F` such that, if `p ∈ S1`, then `1 ≤ F`, some robot is at `p` at time `F` in the run of `p`, and
no robot is at `p` at an earlier time. For `p ∉ S1` it is vacuous. `F2FRuns.F` is chosen from
this. -/
theorem F2FRuns.first (h : F2FRuns k run T) (hk : 0 < k) (p : E) :
    ∃ F : ℝ, p ∈ S1 → 1 ≤ F ∧ (∃ i, run p i F = p) ∧
      ∀ i t, 0 ≤ t → run p i t = p → F ≤ t := by
  by_cases hp : p ∈ S1
  · obtain ⟨F, hF0, ⟨i, hi⟩, hmin⟩ := team_hit_spec hk (h.speed p hp)
      (fun i => by obtain ⟨t, ht0, -, ht⟩ := h.reach p hp i; exact ⟨t, ht0, ht⟩)
    exact ⟨F, fun _ => ⟨one_le_of_hit (h.start p hp i) (h.speed p hp i) hp hF0 hi, ⟨i, hi⟩,
      hmin⟩⟩
  · exact ⟨0, fun h' => absurd h' hp⟩

/-- The first-discovery times. -/
noncomputable def F2FRuns.F (h : F2FRuns k run T) (hk : 0 < k) (p : E) : ℝ :=
  (h.first hk p).choose

/-- **Specification of `F2FRuns.F`** at an exit `p ∈ S1`: `1 ≤ F p`, some robot is at `p` at time
`F p` in the run of `p`, and no robot is at `p` at any earlier time `t ≥ 0` in that run. Used by
`F2FRuns.agree`, `F2FRuns.late_pair` and `F2FRuns.early_antipode`. -/
theorem F2FRuns.F_spec (h : F2FRuns k run T) (hk : 0 < k) {p : E} (hp : p ∈ S1) :
    1 ≤ h.F hk p ∧ (∃ i, run p i (h.F hk p) = p) ∧
      ∀ i t, 0 ≤ t → run p i t = p → h.F hk p ≤ t :=
  (h.first hk p).choose_spec hp

/-- **The runs agree up to the earlier first discovery.** -/
theorem F2FRuns.agree (h : F2FRuns k run T) (hk : 0 < k) {p q : E} (hp : p ∈ S1)
    (hq : q ∈ S1) (hle : h.F hk p ≤ h.F hk q) (i : Fin k) {t : ℝ} (ht0 : 0 ≤ t)
    (ht : t ≤ h.F hk p) : run p i t = run q i t := by
  have hp1 := (h.F_spec hk hp).1
  exact Cone.agree_before (fun i => h.speed p hp i) (fun i => h.speed q hq i)
    (fun i => (h.start p hp i).trans (h.start q hq i).symm)
    (fun j t ht hv => (h.F_spec hk hp).2.2 j t ht hv)
    (fun j t ht hv => (h.F_spec hk hq).2.2 j t ht hv) (h.causal p q hp hq)
    (lt_min (by linarith) (by linarith)) i ht0 (le_min ht (ht.trans hle))

/-- **Two exits**: `T ≥ min F + |pq|`. -/
theorem F2FRuns.late_pair (h : F2FRuns k run T) (hk : 0 < k) {p q : E} (hp : p ∈ S1)
    (hq : q ∈ S1) (hle : h.F hk p ≤ h.F hk q) : h.F hk p + dist p q ≤ T := by
  obtain ⟨hp1, ⟨j, hj⟩, -⟩ := h.F_spec hk hp
  have hjq : run q j (h.F hk p) = p := by
    rw [← h.agree hk hp hq hle j (by linarith) le_rfl]; exact hj
  obtain ⟨t, ht0, htT, ht⟩ := h.reach q hq j
  have htF : h.F hk q ≤ t := (h.F_spec hk hq).2.2 j t ht0 ht
  have hsp := h.speed q hq j (h.F hk p) t (by linarith) (by linarith)
  rw [hjq, ht, one_mul] at hsp
  linarith

/-- **Two late exits**: `T ≥ 3 + |pq|`. -/
theorem F2FRuns.late_late (h : F2FRuns k run T) (hk : 0 < k) {p q : E} (hp : p ∈ S1)
    (hq : q ∈ S1) (hp3 : 3 ≤ h.F hk p) (hq3 : 3 ≤ h.F hk q) : 3 + dist p q ≤ T := by
  rcases le_total (h.F hk p) (h.F hk q) with hle | hle
  · have := h.late_pair hk hp hq hle; linarith
  · have := h.late_pair hk hq hp hle; rw [dist_comm] at this; linarith

/-- **Case A**: an exit found before `3` costs its antipode `2` more. -/
theorem F2FRuns.early_antipode (h : F2FRuns k run T) (hk : 0 < k) {p : E} (hp : p ∈ S1)
    (h3 : h.F hk p < 3) : h.F hk p + 2 ≤ T := by
  have hq := neg_mem_S1 hp
  obtain ⟨hp1, ⟨j, hj⟩, hpmin⟩ := h.F_spec hk hp
  obtain ⟨hq1, -, hqmin⟩ := h.F_spec hk hq
  have h2 : dist p (-p) = 2 := dist_neg_of_mem_S1 hp
  have hagree : ∀ s, 0 ≤ s → s < h.F hk p → run p j s = run (-p) j s := by
    intro s hs0 hs
    by_contra hne
    have hc := Cone.cone_lemma (γa := run p) (γb := run (-p)) (va := p) (vb := -p)
      (Fa := h.F hk p) (Fb := h.F hk (-p)) (fun i => h.speed p hp i) (fun i => h.speed (-p) hq i)
      (fun i => (h.start p hp i).trans (h.start (-p) hq i).symm)
      (fun j t ht hv => hpmin j t ht hv) (fun j t ht hv => hqmin j t ht hv)
      (h.causal p (-p) hp hq) j hs0 hne
    rcases hc with hc | hc
    · have := dist_nonneg (x := run p j s) (y := p)
      linarith
    · have hsp := h.speed p hp j s (h.F hk p) hs0 hs.le
      rw [hj, one_mul] at hsp
      have tri := dist_triangle p (run p j s) (-p)
      rw [dist_comm p (run p j s)] at tri
      linarith
  have hat : run (-p) j (h.F hk p) = p :=
    (agree_at_limit (h.speed p hp j) (h.speed (-p) hq j) (by linarith) hagree).symm.trans hj
  obtain ⟨t, ht0, htT, ht⟩ := h.reach (-p) hq j
  rcases le_or_gt (h.F hk p) t with hle | hlt
  · have hsp := h.speed (-p) hq j (h.F hk p) t (by linarith) hle
    rw [hat, ht, one_mul, h2] at hsp
    linarith
  · have ht1 : 1 ≤ t := one_le_of_hit (h.start (-p) hq j) (h.speed (-p) hq j) hq ht0 ht
    have hsp := h.speed (-p) hq j t (h.F hk p) ht0 hlt.le
    rw [hat, ht, one_mul, dist_comm, h2] at hsp
    linarith

/-- **The early exits of a separated set** are at most `k(τ - 1 + d)/d`. -/
theorem F2FRuns.early_count (h : F2FRuns k run T) (hk : 0 < k) {τ : ℝ} (hτ : 1 ≤ τ)
    (P : Finset E) (hP : ∀ e ∈ P, e ∈ S1 ∧ h.F hk e < τ) {d : ℝ} (hd : 0 < d)
    (hsep : ∀ e₁ ∈ P, ∀ e₂ ∈ P, e₁ ≠ e₂ → d ≤ dist e₁ e₂) :
    (P.card : ℝ) * d ≤ (k : ℝ) * ((τ - 1) + d) := by
  classical
  rcases P.eq_empty_or_nonempty with hE | hne
  · rw [hE, Finset.card_empty, Nat.cast_zero, zero_mul]
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have : 0 ≤ (τ - 1) + d := by linarith
    positivity
  obtain ⟨ps, hps, hmax⟩ := P.exists_max_image (h.F hk) hne
  have hpsS := (hP ps hps).1
  have hb := counting_bound_points (0 : E) 1 (run ps) (h.start ps hpsS) (h.speed ps hpsS) P hne d
    hd hsep (fun e he => by rw [dist_comm]; exact le_of_eq (Metric.mem_sphere.mp (hP e he).1).symm)
    (h.F hk ps) (h.F_spec hk hpsS).1
    (by
      intro e he
      have heS := (hP e he).1
      obtain ⟨he1, ⟨i, hi⟩, -⟩ := h.F_spec hk heS
      refine ⟨i, h.F hk e, by linarith, hmax e he, ?_⟩
      rw [← h.agree hk heS hpsS (hmax e he) i (by linarith) le_rfl]
      exact hi)
  have hFτ := (hP ps hps).2
  have : (k : ℝ) * ((h.F hk ps - 1) + d) ≤ (k : ℝ) * ((τ - 1) + d) :=
    mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg k)
  linarith

end Family

end MobilityMatters.Survey.Evacuation.LemmasDiskF2FRuns
