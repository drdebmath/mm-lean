module

public import MobilityMatters.Survey.EvacuationRows.DiskSrStrictRigid
public import MobilityMatters.Survey.EvacuationRows.DiskLower
public import MobilityMatters.Formalization.Bound.Evacuation.DiskTwoSr
public import Mathlib.Analysis.Convex.StrictConvexBetween

@[expose] public section

/-!
# The strict sender/receiver lower bound of [Georgiou2022Asymmetric] Theorem 12

"There is no evacuation algorithm in the SR model whose evacuation time is equal to the
optimal evacuation time in the WiFi model" (§1.4 p. 4; Theorem 12, pp. 12-15): every
sender/receiver algorithm that evacuates every exit of the unit disk has an exit with
evacuation time **strictly** above `1 + 2π/3 + √3` (hub task 1481).

| Source | Lean name | Status |
|---|---|---|
| strict convexity of the circle: a circle point on the chord `XY` is `X` or `Y` | `eq_end_of_dist_add_le` | PROVED |
| [Georgiou2022Asymmetric] Thm 12, the SR endgame (pp. 14-15), over abstract runs | `sr_core` | PROVED |
| the deadline `1 + 2π/3 + √3` exactly is impossible for an SR algorithm | `sr_deadline_ne` | PROVED |
| [Georgiou2022Asymmetric] Thm 12 at the generated model | `Georgiou2022Asymmetric_disk_two_sr_strict_lower` | PROVED |

Proof.  The non-strict bound is the wireless transfer (`DiskLower.sr_deadline_ge`); suppose the
deadline is `T = τ + √3` exactly, `τ = 1 + 2π/3`.  By `rigid` (sibling task 1871) the two robots
stand at `τ` at the ends `X`, `Y` (chord `≥ √3`) of the unexplored arc in the run of every exit
unfound at `τ`, and unfound exits accumulate at both ends.  Let `σ` be a robot that cannot
receive from the other wirelessly (with two robots one always exists; it stands at `X`), and
`ρ` the other (at `Y`); `ε = 1/10`, `t₁ = τ + (√3 - ε)/2`.

1. In the run of an exit `p` unfound at `τ` near `Y`, `σ` learns nothing before `t₁`: it must
   find `p` itself or meet a finder, and both need `|p - X| ≤ 2 (s - τ)`.
2. An exit `q` unfound at `τ` near `X` stays unfound before `t₁` in its own run: `ρ` is too far;
   if `σ` finds it first at `G < t₁`, then `σ` follows the same path in the runs of the exits
   `p` near `Y` (step 1), is at `q` at `G` in them, and must still reach `p`; so
   `|q - X| + |q - Y| ≤ √3 ≤ |X - Y|`, and strict convexity puts `q` at an end: impossible.
3. Fix `p` near `Y` unfound at `τ`, first found at `F`.  If `F < t₁` the finder is `ρ` (`σ` is
   too far); the runs of `p` and of any `q` near `X` agree until `F` (step 2), so `ρ` is at `p`
   at `F` in the run of `q` and must reach `q`: `|p - Y| + |p - X| ≤ √3`, impossible as in 2.
   If `F ≥ t₁`, both `p` and a `q` near `X` are unfound before `t₁`; the first finder must cover
   `|p - q| > √3 - 2ε` in time `T - t₁ = (√3 + ε)/2`: impossible.
-/

namespace MobilityMatters.Survey.EvacuationRows.DiskSrStrict

open MobilityMatters.Search
open MobilityMatters.Assemble.Search
open MobilityMatters.Assemble.Search.Compose
open MobilityMatters.Formalization
open MobilityMatters.Survey.Evacuation
open MobilityMatters.Survey.EvacuationDisk
open MobilityMatters.Survey.EvacuationDisk.WirelessLower
open MobilityMatters.Survey.EvacuationDisk.WirelessLower.Assembled
open MobilityMatters.Survey.EvacuationRows.DiskLower

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "S1" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1

/-- **Strict convexity of the circle**: a point of the unit circle on the chord `XY` of two
points of the circle is one of its ends. -/
theorem eq_end_of_dist_add_le {X Y z : E} (hX : X ∈ S1) (hY : Y ∈ S1) (hz : z ∈ S1)
    (h : dist z X + dist z Y ≤ dist X Y) : z = X ∨ z = Y := by
  by_contra hne
  push Not at hne
  have heq : dist X z + dist z Y = dist X Y :=
    le_antisymm (by rw [dist_comm X z]; exact h) (dist_triangle _ _ _)
  have hw : Wbtw ℝ X z Y := dist_add_dist_eq_iff.mp heq
  have hs : Sbtw ℝ X z Y := ⟨hw, hne.1, hne.2⟩
  have hlt := hs.dist_lt_max_dist (0 : E)
  rw [Metric.mem_sphere.mp hX, Metric.mem_sphere.mp hY, Metric.mem_sphere.mp hz, max_self] at hlt
  exact lt_irrefl _ hlt

/-- **The sender/receiver endgame** ([Georgiou2022Asymmetric] Thm 12), over abstract runs:
no family of runs of two robots meets the deadline `1 + 2π/3 + √3` exactly when its runs differ
only after news reaches a robot through a sender/receiver channel, given the configuration of
`rigid` at time `1 + 2π/3` with the robot `σ` at `X` unable to receive from `ρ` at `Y`. -/
theorem sr_core {k : ℕ} {run : E → Fin k → ℝ → E}
    (h : RunFamily k run (1 + 2 * Real.pi / 3 + Real.sqrt 3)) (S : Set (Fin k))
    (hcomm : ∀ p q, p ∈ S1 → q ∈ S1 → ∀ (i : Fin k) (s : ℝ), run p i s ≠ run q i s →
      ∃ (j : Fin k) (u : ℝ), 0 ≤ u ∧ u ≤ s ∧
        ((SenderReceiver S (run p) j i u s ∧ ∃ u', 0 ≤ u' ∧ u' ≤ u ∧ run p j u' = p) ∨
         (SenderReceiver S (run q) j i u s ∧ ∃ u', 0 ≤ u' ∧ u' ≤ u ∧ run q j u' = q)))
    {X Y : E} {σ ρ : Fin k} (hX : X ∈ S1) (hY : Y ∈ S1) (hXY : Real.sqrt 3 ≤ dist X Y)
    (hall : ∀ j, j = σ ∨ j = ρ) (hS : ¬ (ρ ∈ S ∧ σ ∉ S))
    (hpos : ∀ p ∈ S1, Unfound run p (1 + 2 * Real.pi / 3) →
      run p σ (1 + 2 * Real.pi / 3) = X ∧ run p ρ (1 + 2 * Real.pi / 3) = Y)
    (hnX : ∀ ε : ℝ, 0 < ε → ∃ p ∈ S1, dist p X < ε ∧ Unfound run p (1 + 2 * Real.pi / 3))
    (hnY : ∀ ε : ℝ, 0 < ε → ∃ p ∈ S1, dist p Y < ε ∧ Unfound run p (1 + 2 * Real.pi / 3)) :
    False := by
  classical
  have hpi := Real.pi_gt_three
  have hτ0 : 0 < 1 + 2 * Real.pi / 3 := by linarith
  generalize 1 + 2 * Real.pi / 3 = τ at h hpos hnX hnY hτ0
  have h3 := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  have hs3 : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  have hs31 : 1 < Real.sqrt 3 := by nlinarith
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = 1 / 10 := ⟨_, rfl⟩
  have hε0 : 0 < ε := by rw [hε]; norm_num
  obtain ⟨t1, ht1⟩ : ∃ t1 : ℝ, t1 = τ + (Real.sqrt 3 - ε) / 2 := ⟨_, rfl⟩
  have hk : 0 < k := Nat.lt_of_le_of_lt (Nat.zero_le _) σ.isLt
  have hsp : ∀ p ∈ S1, ∀ i s t, 0 ≤ s → s ≤ t → dist (run p i s) (run p i t) ≤ t - s := by
    intro p hp i s t hs hst
    have := h.speed p hp i s t hs hst
    linarith
  have hhit : ∀ p ∈ S1, ∃ F : ℝ, 0 ≤ F ∧ (∃ i, run p i F = p) ∧
      ∀ i t, 0 ≤ t → run p i t = p → F ≤ t := by
    intro p hp
    exact team_hit_spec hk (h.speed p hp) (fun i => by
      obtain ⟨t, ht0, -, ht⟩ := h.solve p hp i
      exact ⟨t, ht0, ht⟩)
  have hlate : ∀ p, Unfound run p τ → ∀ j u, 0 ≤ u → run p j u = p → τ < u := by
    intro p hu j u hu0 hj
    by_contra hle
    exact hu j u hu0 (not_lt.mp hle) hj
  -- the limit along unfound exits near an end
  have hlimY : ∀ z : E, ∀ c : ℝ, (∀ p ∈ S1, Unfound run p τ → dist p Y < ε →
      c + dist z p ≤ Real.sqrt 3) → c + dist z Y ≤ Real.sqrt 3 := by
    intro z c hb
    apply le_of_forall_pos_lt_add
    intro δ hδ
    obtain ⟨p, hp, hpY, hup⟩ := hnY (min δ ε) (lt_min hδ hε0)
    have h1 := hb p hp hup (lt_of_lt_of_le hpY (min_le_right _ _))
    have h2 := dist_triangle z p Y
    have h4 := min_le_left δ ε
    linarith
  have hlimX : ∀ z : E, ∀ c : ℝ, (∀ q ∈ S1, Unfound run q τ → dist q X < ε →
      c + dist z q ≤ Real.sqrt 3) → c + dist z X ≤ Real.sqrt 3 := by
    intro z c hb
    apply le_of_forall_pos_lt_add
    intro δ hδ
    obtain ⟨q, hq, hqX, huq⟩ := hnX (min δ ε) (lt_min hδ hε0)
    have h1 := hb q hq huq (lt_of_lt_of_le hqX (min_le_right _ _))
    have h2 := dist_triangle z q X
    have h4 := min_le_left δ ε
    linarith
  -- step 1: `σ` learns nothing before `t₁` in the runs of the exits near `Y`
  have hc1 : ∀ p ∈ S1, Unfound run p τ → dist p Y < ε → ∀ s, s < t1 → ∀ j u, 0 ≤ u → u ≤ s →
      SenderReceiver S (run p) j σ u s → (∃ u', 0 ≤ u' ∧ u' ≤ u ∧ run p j u' = p) → False := by
    intro p hp hu hpY s hs j u hu0 hus hsr hf
    obtain ⟨u', hu'0, hu'u, hu'⟩ := hf
    have hτu' := hlate p hu j u' hu'0 hu'
    obtain ⟨hpX, -⟩ := hpos p hp hu
    have hfar : Real.sqrt 3 - ε < dist p X := by
      have := dist_triangle X p Y
      rw [dist_comm X p] at this
      linarith
    unfold SenderReceiver FaceToFace at hsr
    rcases hsr with hff | ⟨hj, hσ, -⟩
    · rcases hff with hjσ | ⟨v, huv, hvs, hmeet⟩
      · rw [hjσ] at hu'
        have := hsp p hp σ τ u' hτ0.le hτu'.le
        rw [hpX, hu', dist_comm] at this
        linarith
      · have h1 := hsp p hp j u' v hu'0 (by linarith)
        have h2 := hsp p hp σ τ v hτ0.le (by linarith)
        rw [hu'] at h1
        rw [hpX, ← hmeet] at h2
        have h4 := dist_triangle p (run p j v) X
        rw [dist_comm X] at h2
        linarith
    · rcases hall j with hjσ | hjρ
      · rw [hjσ] at hj
        exact hσ hj
      · rw [hjρ] at hj
        exact hS ⟨hj, hσ⟩
  -- step 2: the exits near `X` stay unfound before `t₁`
  have hQ : ∀ q ∈ S1, Unfound run q τ → dist q X < ε →
      ∀ j u, 0 ≤ u → u < t1 → run q j u ≠ q := by
    intro q hq hu hqX j0 u0 hu00 hu0t hj0
    obtain ⟨G, hG0, ⟨j, hj⟩, hGmin⟩ := hhit q hq
    have hGu : G ≤ u0 := hGmin j0 u0 hu00 hj0
    have hτG : τ < G := hlate q hu j G hG0 hj
    obtain ⟨hqX', hqY'⟩ := hpos q hq hu
    have hfarY : Real.sqrt 3 - ε < dist q Y := by
      have := dist_triangle X q Y
      rw [dist_comm X q] at this
      linarith
    rcases hall j with hjσ | hjρ
    · rw [hjσ] at hj
      have hsame : ∀ p ∈ S1, Unfound run p τ → dist p Y < ε → run p σ G = q := by
        intro p hp hup hpY
        have hag : run q σ G = run p σ G := by
          apply agree_at_limit (h.speed q hq σ) (h.speed p hp σ) (by linarith)
          intro s hs0 hsG
          by_contra hne
          obtain ⟨j', u, hu0, hus, hcase⟩ := hcomm q p hq hp σ s hne
          rcases hcase with ⟨-, u', hu'0, hu'u, hu'⟩ | ⟨hsr, hfound⟩
          · have := hGmin j' u' hu'0 hu'
            linarith
          · exact hc1 p hp hup hpY s (by linarith) j' u hu0 hus hsr hfound
        rw [← hag, hj]
      have hbound : ∀ p ∈ S1, Unfound run p τ → dist p Y < ε →
          dist q X + dist q p ≤ Real.sqrt 3 := by
        intro p hp hup hpY
        have hpq := hsame p hp hup hpY
        obtain ⟨hpX, -⟩ := hpos p hp hup
        have hfarp : Real.sqrt 3 - ε < dist p X := by
          have := dist_triangle X p Y
          rw [dist_comm X p] at this
          linarith
        obtain ⟨t', ht'0, ht'T, ht'⟩ := h.solve p hp σ
        have hGt' : G ≤ t' := by
          by_contra hlt
          push Not at hlt
          have hτt' := hlate p hup σ t' ht'0 ht'
          have := hsp p hp σ τ t' hτ0.le hτt'.le
          rw [hpX, ht', dist_comm] at this
          linarith
        have h1 := hsp p hp σ G t' hG0 hGt'
        rw [hpq, ht'] at h1
        have h2 := hsp q hq σ τ G hτ0.le hτG.le
        rw [hqX', hj, dist_comm] at h2
        linarith
      have hsum : dist q X + dist q Y ≤ dist X Y :=
        le_trans (hlimY q (dist q X) hbound) hXY
      rcases eq_end_of_dist_add_le hX hY hq hsum with h' | h'
      · exact hu σ τ hτ0.le le_rfl (by rw [hqX', h'])
      · exact hu ρ τ hτ0.le le_rfl (by rw [hqY', h'])
    · rw [hjρ] at hj
      have := hsp q hq ρ τ G hτ0.le hτG.le
      rw [hqY', hj, dist_comm] at this
      linarith
  -- the adversary step between two exits
  have hpair : ∀ p q, p ∈ S1 → q ∈ S1 → ∀ F, 0 < F → ∀ j, run p j F = p →
      (∀ i u, 0 ≤ u → u < F → run p i u ≠ p) → (∀ i u, 0 ≤ u → u < F → run q i u ≠ q) →
      run q j F = p ∧ dist p q ≤ τ + Real.sqrt 3 - F := by
    intro p q hp hq F hF j hj hp' hq'
    have hag : run p j F = run q j F := agree_at_limit (h.speed p hp j) (h.speed q hq j) hF
      (fun s hs0 hsF => h.agree p q hp hq s hs0
        (fun i u hu0 hus => hp' i u hu0 (by linarith))
        (fun i u hu0 hus => hq' i u hu0 (by linarith)) j)
    rw [hj] at hag
    refine ⟨hag.symm, ?_⟩
    obtain ⟨t, ht0, htT, ht⟩ := h.solve q hq j
    have hFt : F ≤ t := by
      by_contra hlt
      push Not at hlt
      exact hq' j t ht0 hlt ht
    have := hsp q hq j F t hF.le hFt
    rw [← hag, ht] at this
    linarith
  -- step 3
  obtain ⟨p, hp, hpY, hup⟩ := hnY ε hε0
  obtain ⟨q, hq, hqX, huq⟩ := hnX ε hε0
  obtain ⟨F, hF0, ⟨j, hj⟩, hFmin⟩ := hhit p hp
  have hτF := hlate p hup j F hF0 hj
  obtain ⟨hpX', hpY'⟩ := hpos p hp hup
  have hfarp : Real.sqrt 3 - ε < dist p X := by
    have := dist_triangle X p Y
    rw [dist_comm X p] at this
    linarith
  have hpq : Real.sqrt 3 - 2 * ε < dist p q := by
    have h1 := dist_triangle X q Y
    have h2 := dist_triangle q p Y
    rw [dist_comm X q, dist_comm q p] at *
    linarith
  have hFmin' : ∀ i u, 0 ≤ u → u < F → run p i u ≠ p := fun i u hu0 hu hi => by
    have := hFmin i u hu0 hi
    linarith
  rcases lt_or_ge F t1 with hFt1 | hFt1
  · rcases hall j with hjσ | hjρ
    · rw [hjσ] at hj
      have := hsp p hp σ τ F hτ0.le hτF.le
      rw [hpX', hj, dist_comm] at this
      linarith
    · rw [hjρ] at hj
      have hb : ∀ q ∈ S1, Unfound run q τ → dist q X < ε →
          dist p Y + dist p q ≤ Real.sqrt 3 := by
        intro q hq huq hqX
        have h1 := (hpair p q hp hq F (by linarith) ρ hj hFmin'
          (fun i u hu0 hu => hQ q hq huq hqX i u hu0 (by linarith))).2
        have h2 := hsp p hp ρ τ F hτ0.le hτF.le
        rw [hpY', hj, dist_comm] at h2
        linarith
      have hsum : dist p X + dist p Y ≤ dist X Y := by
        have := hlimX p (dist p Y) hb
        linarith
      rcases eq_end_of_dist_add_le hX hY hp hsum with h' | h'
      · exact hup σ τ hτ0.le le_rfl (by rw [hpX', h'])
      · exact hup ρ τ hτ0.le le_rfl (by rw [hpY', h'])
  · obtain ⟨G, hG0, ⟨j', hj'⟩, hGmin⟩ := hhit q hq
    have hGt1 : t1 ≤ G := by
      by_contra hlt
      push Not at hlt
      exact hQ q hq huq hqX j' G hG0 hlt hj'
    have hGmin' : ∀ i u, 0 ≤ u → u < G → run q i u ≠ q := fun i u hu0 hu hi => by
      have := hGmin i u hu0 hi
      linarith
    rcases le_total F G with hFG | hGF
    · have := (hpair p q hp hq F (by linarith) j hj hFmin' (fun i u hu0 hu => hGmin' i u hu0
        (by linarith))).2
      linarith
    · have := (hpair q p hq hp G (by linarith) j' hj' hGmin' (fun i u hu0 hu => hFmin' i u hu0
        (by linarith))).2
      rw [dist_comm] at this
      linarith

/-- **The deadline `1 + 2π/3 + √3` exactly is impossible** for a sender/receiver algorithm of
the generated model that solves every admitted instance. -/
theorem sr_deadline_ne (A : Models.model_disk_two_sr.Algo)
    (hsol : ∀ w, Models.model_disk_two_sr.admits A w → Models.model_disk_two_sr.Solves A w)
    (hT : A.val.T = 1 + 2 * Real.pi / 3 + Real.sqrt 3) : False := by
  have hadmOld : Admissible Models.parts_disk_two_sr A.val := A.property
  obtain ⟨hk, hstart, hspeed, -, hcomm, -, -, -⟩ := hadmOld
  have hk2 : A.val.k = 2 := hk
  let run : E → Fin A.val.k → ℝ → E := fun p => A.val.γ (exitInstance p) A.val.coins
  have hfam : RunFamily A.val.k run (1 + 2 * Real.pi / 3 + Real.sqrt 3) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro p hp i
      exact hstart _ (exitInstance_wf_sr hp) _ i
    · intro p hp i
      exact hspeed _ (exitInstance_wf_sr hp) i
    · intro p q hp hq s hs0 hnp hnq i
      by_contra hne
      obtain ⟨j, u, hu0, hus, hfound⟩ :=
        CommOk.found_of_none rfl (hcomm _ _ (exitInstance_wf_sr hp) (exitInstance_wf_sr hq))
          (exitInstance_sameShape p q) A.val.coins i s hne
      rcases hfound with ⟨s', hs'0, hs'u, hs'⟩ | ⟨s', hs'0, hs'u, hs'⟩
      · exact hnp j s' hs'0 (by linarith) hs'
      · exact hnq j s' hs'0 (by linarith) hs'
    · intro p hp i
      have h : ∀ i : Fin A.val.k, i.val ∉ (exitInstance p).faulty →
          ∃ t : ℝ, 0 ≤ t ∧ t ≤ A.val.T ∧
            ∃ e ∈ (exitInstance p).exits, A.val.γ (exitInstance p) A.val.coins i t = e :=
        hsol ⟨exitInstance p, exitInstance_wf_sr hp⟩ (by
          change (exitInstance p).k = A.val.k
          rw [hk2]; rfl)
      obtain ⟨t, ht0, htT, e, he, het⟩ := h i (by simp [exitInstance, SearchInstance.ofDisk])
      have : e = p := by simpa [exitInstance] using he
      refine ⟨t, ht0, by rw [← hT]; exact htT, ?_⟩
      change A.val.γ (exitInstance p) A.val.coins i t = p
      exact het.trans this
  obtain ⟨X, Y, a, b, hX, hY, hXY, hab, hpos, hnX, hnY⟩ := rigid hk2 hfam
  have hcomm' : ∀ p q, p ∈ S1 → q ∈ S1 → ∀ (i : Fin A.val.k) (s : ℝ), run p i s ≠ run q i s →
      ∃ (j : Fin A.val.k) (u : ℝ), 0 ≤ u ∧ u ≤ s ∧
        ((SenderReceiver A.val.senders (run p) j i u s ∧
            ∃ u', 0 ≤ u' ∧ u' ≤ u ∧ run p j u' = p) ∨
         (SenderReceiver A.val.senders (run q) j i u s ∧
            ∃ u', 0 ≤ u' ∧ u' ≤ u ∧ run q j u' = q)) := by
    intro p q hp hq i s hne
    obtain ⟨j, u, hu0, hus, hcase⟩ := hcomm _ _ (exitInstance_wf_sr hp) (exitInstance_wf_sr hq)
      (exitInstance_sameShape p q) A.val.coins i s hne
    refine ⟨j, u, hu0, hus, ?_⟩
    rcases hcase with ⟨hl, s', hs'0, hs'u, hs'⟩ | ⟨hl, s', hs'0, hs'u, hs'⟩
    · exact Or.inl ⟨hl, s', hs'0, hs'u, hs'⟩
    · exact Or.inr ⟨hl, s', hs'0, hs'u, hs'⟩
  have hall : ∀ j : Fin A.val.k, j = a ∨ j = b := by
    intro j
    have hab' : a.val ≠ b.val := fun h => hab (Fin.ext h)
    have h1 := a.isLt
    have h2 := b.isLt
    have h3 := j.isLt
    rcases (by omega : j.val = a.val ∨ j.val = b.val) with h | h
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Fin.ext h)
  by_cases hba : b ∈ A.val.senders ∧ a ∉ A.val.senders
  · exact sr_core hfam A.val.senders hcomm' hY hX (by rwa [dist_comm])
      (fun j => (hall j).symm) (fun h => h.2 hba.1)
      (fun p hp hu => ⟨(hpos p hp hu).2, (hpos p hp hu).1⟩) hnY hnX
  · exact sr_core hfam A.val.senders hcomm' hX hY hXY hall hba hpos hnX hnY

/-- **[Georgiou2022Asymmetric] Theorem 12** at the generated model `model_disk_two_sr`: every
sender/receiver algorithm that evacuates every admitted instance has an admitted exit whose
evacuation time is strictly above `1 + 2π/3 + √3`. -/
theorem Georgiou2022Asymmetric_disk_two_sr_strict_lower :
    Claims.evacuation.obligation_lb_Georgiou2022Asymmetric_disk_two_sr_0_at_model := by
  intro A hsol
  have hk2 : A.val.k = 2 := A.property.1
  refine ⟨⟨exitInstance (circlePoint 0), exitInstance_wf_sr (circlePoint_mem_sphere 0)⟩, ?_, ?_⟩
  · change (exitInstance (circlePoint 0)).k = A.val.k
    rw [hk2]; rfl
  · change _ < A.val.dist.expect (fun _ => A.val.T)
    rw [SearchDistribution.expect_const]
    exact lt_of_le_of_ne (sr_deadline_ge A hsol) (fun hEq => sr_deadline_ne A hsol hEq.symm)

end MobilityMatters.Survey.EvacuationRows.DiskSrStrict
