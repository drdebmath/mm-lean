module

public import MobilityMatters.Assemble.Search.ComposeFacts
public import MobilityMatters.Survey.EvacuationRows.DiskCrashF2F

@[expose] public section

/-!
# `k` face-to-face robots with one Byzantine robot evacuate the disk by `3 + 4π/k + 2 sin(π/k)`

[Leonardos2023Symmetric] Algorithm 3 and Theorem 6 at `f = 1`:

1. every robot walks the spread exploration until `E = 1 + 4π/k` (every point of the circle is
   seen by two distinct robots, `spread_double_cover`), then walks back to the centre and waits
   until the meeting `M = E + 1 = 2 + 4π/k` (`DiskCrashF2F.cBase`);
2. at the meeting the robots share what they announced (face to face); the **transcript** is
   the record of the messages of every robot on `[0, M]` (`tr`);
3. every robot walks from the centre to a **candidate** (an exit consistent with the
   transcript, `Cand`), and then to the other candidate, if there is one.

**The candidates** (`cand_pair`, `cand_triple`).  If two well-formed instances `v`, `v'` have
the same transcript and different exits `p ≠ q`, then a robot that sees `p` and is not faulty
in `v` announced `p`, so it is faulty in `v'` (`honest_seen`): every robot that sees `p` or `q`
is faulty in `v` or in `v'`, so at most two robots see them.  The point `p` of the piece `i`
(`[θᵢ, θᵢ + 2π/k]`) is seen by robots `i` and `i - 1`; so `p` and `q` lie in the same piece
(else three distinct robots see them, `k ≥ 3`), and their chord is at most `2 sin(π/k)`
(`chord_same_piece`); for `k = 2` the chord is at most the diameter `2 = 2 sin(π/2)`.  Three
candidates are impossible: an honest finder of the first is faulty in the other two runs, an
honest finder of the second likewise, and they differ, so the third run has two faulty robots.

So every robot reaches the exit by `M + 1 + 2 sin(π/k) = 3 + 4π/k + 2 sin(π/k)`.

**The causality condition with Byzantine faults** (`CommOkF .byzantine .f2f`): before `M` the
motion does not depend on the instance; after `M` it depends only on the transcript, so a
divergence comes with a robot `j` and a time `u ∈ [0, M]` at which the messages of `j` differ
(the news), and the channel from `j` is the meeting at the centre at `M`.
-/

namespace MobilityMatters.Survey.EvacuationRows.DiskByzantineF2F

open MobilityMatters.Search
open MobilityMatters.Assemble.Search
open MobilityMatters.Assemble.Search.Compose
open MobilityMatters.Assemble.Search.Assumptions
open MobilityMatters.Formalization
open MobilityMatters.Survey.Evacuation
open MobilityMatters.Survey.EvacuationDisk
open MobilityMatters.Survey.EvacuationRows.Split
open MobilityMatters.Survey.EvacuationRows.Broadcast
open MobilityMatters.Survey.EvacuationRows.Tour
open MobilityMatters.Survey.EvacuationRows.DiskSpread
open MobilityMatters.Survey.EvacuationRows.DiskCrashF2F
open MobilityMatters.Survey.LinearSearch.Proofs

local notation "E" => EuclideanSpace ℝ (Fin 2)

/-! ## Pieces and their visitors -/

/-- The robot before `i`, cyclically. -/
def prev {k : ℕ} (i : Fin k) : Fin k :=
  ⟨if i.val = 0 then k - 1 else i.val - 1, by have := i.isLt; split_ifs <;> omega⟩

/-- Before the end of the spread phase, robot `i` follows its arc walk. If `t ≤ endT k`, then `cBase k i t = arcWalk (angle k i) t`: the motion is the `arcWalk` starting at the angle `angle k i` of robot `i`. -/
theorem cBase_eq_arcWalk (k : ℕ) (i : Fin k) {t : ℝ} (ht : t ≤ endT k) :
    cBase k i t = arcWalk (angle k i) t := glue_before _ _ ht

/-- **The visitors of a piece**: the point at the angle `σ` of the piece of robot `i` is seen by
robot `i` and robot `i - 1` by the time `E = 1 + 4π/k`. -/
theorem piece_visitors {k : ℕ} (hk : 2 ≤ k) {σ : ℝ} (h0 : 0 ≤ σ) (h1 : σ ≤ 2 * Real.pi) :
    ∃ i : Fin k, angle k i ≤ σ ∧ σ ≤ angle k i + 2 * Real.pi / k ∧
      (∃ t, 0 ≤ t ∧ t ≤ endT k ∧ cBase k i t = circlePoint σ) ∧
      (∃ t, 0 ≤ t ∧ t ≤ endT k ∧ cBase k (prev i) t = circlePoint σ) := by
  have hk0 : 0 < k := by omega
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk0
  have hpi := Real.pi_pos
  obtain ⟨i, hi0, hi1⟩ := exists_piece hk0 (by positivity : (0 : ℝ) < 2 * Real.pi) h0 h1
  have hθi : angle k i = (i : ℝ) * (2 * Real.pi) / k := rfl
  have hpos : 0 ≤ 2 * Real.pi / k := by positivity
  have h4 : 4 * Real.pi / k = 2 * Real.pi / k + 2 * Real.pi / k := by ring
  refine ⟨i, by rw [hθi]; exact hi0, by rw [hθi]; exact hi1, ?_, ?_⟩
  · refine ⟨1 + (σ - angle k i), by rw [hθi]; linarith, by unfold endT; rw [hθi]; linarith, ?_⟩
    rw [cBase_eq_arcWalk k i (by unfold endT; rw [hθi]; linarith), arcWalk_hit (by rw [hθi]; linarith)]
  · by_cases hi : (i : ℕ) = 0
    · have hp : prev i = ⟨k - 1, by omega⟩ := Fin.ext (by simp [prev, hi])
      have hj1 : ((k - 1 : ℕ) : ℝ) = k - 1 := by rw [Nat.cast_sub (by omega)]; simp
      have hθj : angle k (prev i) = 2 * Real.pi - 2 * Real.pi / k := by
        rw [hp]
        show ((k - 1 : ℕ) : ℝ) * (2 * Real.pi) / k = _
        rw [hj1]; field_simp
      have hiR : (i : ℝ) = 0 := by exact_mod_cast hi
      have hσ1 : σ ≤ 2 * Real.pi / k := by
        have := hi1; rw [hiR] at this; simpa using this
      have hle : angle k (prev i) ≤ σ + 2 * Real.pi := by rw [hθj]; linarith
      refine ⟨1 + ((σ + 2 * Real.pi) - angle k (prev i)), by linarith,
        by unfold endT; rw [hθj]; linarith, ?_⟩
      rw [cBase_eq_arcWalk k _ (by unfold endT; rw [hθj]; linarith), arcWalk_hit hle,
        circlePoint_add_two_pi]
    · have hp : prev i = ⟨(i : ℕ) - 1, by omega⟩ := Fin.ext (by simp [prev, hi])
      have hj1 : (((i : ℕ) - 1 : ℕ) : ℝ) = (i : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega)]; simp
      have hθj : angle k (prev i) = angle k i - 2 * Real.pi / k := by
        rw [hp]
        show (((i : ℕ) - 1 : ℕ) : ℝ) * (2 * Real.pi) / k = (i : ℝ) * (2 * Real.pi) / k - _
        rw [hj1]; field_simp
      have hle : angle k (prev i) ≤ σ := by rw [hθj, hθi]; linarith
      refine ⟨1 + (σ - angle k (prev i)), by linarith,
        by unfold endT; rw [hθj, hθi]; linarith, ?_⟩
      rw [cBase_eq_arcWalk k _ (by unfold endT; rw [hθj, hθi]; linarith), arcWalk_hit hle]

/-- Two points of one piece are within `2 sin(π/k)`. -/
theorem chord_same_piece {k : ℕ} (hk : 2 ≤ k) {θ a b : ℝ} (ha0 : θ ≤ a)
    (ha1 : a ≤ θ + 2 * Real.pi / k) (hb0 : θ ≤ b) (hb1 : b ≤ θ + 2 * Real.pi / k) :
    dist (circlePoint a) (circlePoint b) ≤ 2 * Real.sin (Real.pi / k) := by
  have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hpi := Real.pi_pos
  have hx0 : 0 ≤ Real.pi / k := by positivity
  have hxπ : 2 * (Real.pi / k) ≤ Real.pi := by
    rw [mul_div_assoc', div_le_iff₀ (by linarith)]; nlinarith
  have hab : |a - b| ≤ 2 * (Real.pi / k) := by
    rw [abs_le]; constructor <;> [skip; skip] <;>
      (have : 2 * Real.pi / k = 2 * (Real.pi / k) := by ring) <;> linarith
  have hc : Real.cos (2 * (Real.pi / k)) ≤ Real.cos (a - b) := by
    rw [← Real.cos_abs (a - b)]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) hxπ hab
  rw [Real.cos_two_mul] at hc
  have hs : 0 ≤ Real.sin (Real.pi / k) :=
    Real.sin_nonneg_of_nonneg_of_le_pi hx0 (by linarith)
  have hsc := Real.sin_sq_add_cos_sq (Real.pi / k)
  have hsq := dist_circlePoint_sq a b
  have hd := dist_nonneg (x := circlePoint a) (y := circlePoint b)
  have hle : dist (circlePoint a) (circlePoint b) ^ 2 ≤ (2 * Real.sin (Real.pi / k)) ^ 2 := by
    rw [hsq]; nlinarith
  by_contra h
  push_neg at h
  nlinarith

/-- Two points of the circle are within the diameter `2`. -/
theorem dist_le_two_of_sphere {p q : E} (hp : p ∈ Metric.sphere (0 : E) 1)
    (hq : q ∈ Metric.sphere (0 : E) 1) : dist p q ≤ 2 := by
  have h1 : dist p 0 = 1 := Metric.mem_sphere.mp hp
  have h2 : dist (0 : E) q = 1 := by rw [dist_comm]; exact Metric.mem_sphere.mp hq
  have := dist_triangle p 0 q
  linarith

/-- Three distinct elements of a finset of naturals. -/
theorem three_le_card {U : Finset ℕ} {a b c : ℕ} (ha : a ∈ U) (hb : b ∈ U) (hc : c ∈ U)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : 3 ≤ U.card := by
  have hsub : ({a, b, c} : Finset ℕ) ⊆ U := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have hcard : ({a, b, c} : Finset ℕ).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hab, hac]),
      Finset.card_insert_of_notMem (by simp [hbc]), Finset.card_singleton]
  exact hcard ▸ Finset.card_le_card hsub

/-- **Two pieces, four visitors, three distinct robots** (`k ≥ 3`, `i ≠ j`). -/
theorem visitors_three {k : ℕ} (hk : 3 ≤ k) {i j : Fin k} (hij : i ≠ j) {U : Finset ℕ}
    (hi : i.val ∈ U) (hpi : (prev i).val ∈ U) (hj : j.val ∈ U) (hpj : (prev j).val ∈ U) :
    3 ≤ U.card := by
  have hiv := i.isLt
  have hjv := j.isLt
  have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
  have epi : (prev i).val = if i.val = 0 then k - 1 else i.val - 1 := rfl
  have epj : (prev j).val = if j.val = 0 then k - 1 else j.val - 1 := rfl
  generalize (prev i).val = pi at hpi epi
  generalize (prev j).val = pj at hpj epj
  by_cases hjp : j.val = pi
  · refine three_le_card hi hpi hpj ?_ ?_ ?_ <;> split_ifs at epi epj <;> omega
  · refine three_le_card hi hpi hj ?_ hne (Ne.symm hjp) <;> split_ifs at epi <;> omega

/-! ## The transcript and the candidates -/

variable {k : ℕ}

/-- The message of robot `j` at the time `u`, in the run of `w`, before the meeting: the
adversary's claim for a faulty robot, the discovery for a non-faulty one. -/
noncomputable def msg (w : SearchInstance) (j : Fin k) (u : ℝ) : Option E :=
  if j.val ∈ w.faulty then w.lies j.val u else
    if cBase k j u = w.hidden then some w.hidden else none

/-- **The transcript** of the run of `w`: the messages on `[0, M]`. -/
noncomputable def tr (w : SearchInstance) : Fin k → ℝ → Option E :=
  fun j u => if 0 ≤ u ∧ u ≤ meetT k then msg w j u else none

/-- **The candidates** of a transcript: the exits of the well-formed instances with that
transcript. -/
def Cand (P : Parts) (τ : Fin k → ℝ → Option E) : Set E :=
  {x | ∃ v, WellFormed P v ∧ tr v = τ ∧ v.hidden = x}

/-- The first candidate visited. -/
noncomputable def P1 (P : Parts) (τ : Fin k → ℝ → Option E) : E :=
  Classical.epsilon (fun x => x ∈ Cand P τ)

open Classical in
/-- The second candidate visited (the first one again if there is no other). -/
noncomputable def P2 (P : Parts) (τ : Fin k → ℝ → Option E) : E :=
  if h : ∃ y ∈ Cand P τ, y ≠ P1 P τ then Classical.choose h else P1 P τ

/-- The spread phase ends no later than the meeting. `endT k ≤ meetT k`, so a time `t ≤ endT k` is also within the transcript window `[0, meetT k]`. -/
theorem endT_le_meetT' : endT k ≤ meetT k := by unfold meetT; linarith

section Facts

variable {P : Parts} (hd : P.domain = Family.Domain.Disk.meaning)
  (he : P.exits = Family.Exits.One.meaning) (hb : P.budget = 1)
include hd he hb

/-- **An honest finder is faulty in a run with the same transcript and another exit.** -/
theorem honest_seen {v v' : SearchInstance} (hT : tr (k := k) v = tr v')
    (hne : v.hidden ≠ v'.hidden) {a : Fin k} {t : ℝ} (ht0 : 0 ≤ t) (htE : t ≤ endT k)
    (hvis : cBase k a t = v.hidden) (ha : a.val ∉ v.faulty) : a.val ∈ v'.faulty := by
  have h := congrFun (congrFun hT a) t
  have hin : 0 ≤ t ∧ t ≤ meetT k := ⟨ht0, htE.trans endT_le_meetT'⟩
  simp only [tr, if_pos hin, msg, if_neg ha, if_pos hvis] at h
  by_contra ha'
  rw [if_neg ha', hvis, if_neg hne] at h
  exact Option.some_ne_none _ h

/-- A visitor of one exit is faulty in one of two runs with the same transcript. Under the section hypotheses `hd`, `he` and `hb`, if `tr (k := k) v = tr v'`, `v.hidden ≠ v'.hidden`, and robot `a` reaches `v.hidden` at a time `t` with `0 ≤ t` and `t ≤ endT k` (`cBase k a t = v.hidden`), then `a.val ∈ v.faulty ∪ v'.faulty`: either `a` is faulty in `v`, or `a` is honest in `v` and therefore faulty in `v'` by `honest_seen`. -/
theorem visitor_faulty {v v' : SearchInstance} (hT : tr (k := k) v = tr v')
    (hne : v.hidden ≠ v'.hidden) {a : Fin k} {t : ℝ} (ht0 : 0 ≤ t) (htE : t ≤ endT k)
    (hvis : cBase k a t = v.hidden) : a.val ∈ v.faulty ∪ v'.faulty := by
  by_cases ha : a.val ∈ v.faulty
  · exact Finset.mem_union_left _ ha
  · exact Finset.mem_union_right _ (honest_seen hd he hb hT hne ht0 htE hvis ha)

/-- **Two candidates are within `2 sin(π/k)`.** -/
theorem cand_pair (hk : 2 ≤ k) {v v' : SearchInstance} (hv : WellFormed P v)
    (hv' : WellFormed P v') (hT : tr (k := k) v = tr v') (hne : v.hidden ≠ v'.hidden) :
    dist v.hidden v'.hidden ≤ 2 * Real.sin (Real.pi / k) := by
  obtain ⟨-, -, -, hS⟩ := disk_facts hd he hv
  obtain ⟨-, -, -, hS'⟩ := disk_facts hd he hv'
  obtain ⟨σ, h0, h1, hσ⟩ := sphere_angle hS
  obtain ⟨σ', h0', h1', hσ'⟩ := sphere_angle hS'
  by_cases hk2 : k = 2
  · subst hk2
    have : dist v.hidden v'.hidden ≤ 2 := dist_le_two_of_sphere hS hS'
    rw [show Real.pi / ((2 : ℕ) : ℝ) = Real.pi / 2 by norm_num, Real.sin_pi_div_two]
    linarith
  obtain ⟨i, hi0, hi1, ⟨ti, hti0, htiE, hti⟩, ⟨tp, htp0, htpE, htp⟩⟩ := piece_visitors hk h0 h1
  obtain ⟨j, hj0, hj1, ⟨tj, htj0, htjE, htj⟩, ⟨tq, htq0, htqE, htq⟩⟩ :=
    piece_visitors hk h0' h1'
  by_cases hij : i = j
  · subst hij
    rw [← hσ, ← hσ']
    exact chord_same_piece hk hi0 hi1 hj0 hj1
  · exfalso
    rw [hσ] at hti htp
    rw [hσ'] at htj htq
    have hT' := hT.symm
    have hne' := Ne.symm hne
    have hcard : (v.faulty ∪ v'.faulty).card ≤ 2 := by
      have := Finset.card_union_le v.faulty v'.faulty
      have h1 := hv.card_faulty; have h2 := hv'.card_faulty
      rw [hb] at h1 h2; omega
    have h3 := visitors_three (by omega) hij
      (visitor_faulty hd he hb hT hne hti0 htiE hti)
      (visitor_faulty hd he hb hT hne htp0 htpE htp)
      (Finset.union_comm v'.faulty v.faulty ▸ visitor_faulty hd he hb hT' hne' htj0 htjE htj)
      (Finset.union_comm v'.faulty v.faulty ▸ visitor_faulty hd he hb hT' hne' htq0 htqE htq)
    omega

/-- An honest finder of the exit of a well-formed run. -/
theorem honest_finder (hk : 2 ≤ k) {v : SearchInstance} (hv : WellFormed P v) :
    ∃ a : Fin k, a.val ∉ v.faulty ∧ ∃ t, 0 ≤ t ∧ t ≤ endT k ∧ cBase k a t = v.hidden := by
  obtain ⟨-, -, -, hS⟩ := disk_facts hd he hv
  obtain ⟨a, b, hab, ⟨ta, ha0, haT, ha⟩, ⟨tb, hb0, hbT, hbx⟩⟩ := spread_double_cover hk hS
  have hcard := hv.card_faulty
  rw [hb] at hcard
  have hE : 1 + 4 * Real.pi / k = endT k := rfl
  rcases exists_reliable_of_card_le_one (w := v) (i := a.val) (j := b.val)
      (fun h => hab (Fin.ext h)) hcard with h | h
  · exact ⟨a, h, ta, ha0, hE ▸ haT, by rw [cBase_eq_arcWalk k a (hE ▸ haT)]; exact ha⟩
  · exact ⟨b, h, tb, hb0, hE ▸ hbT, by rw [cBase_eq_arcWalk k b (hE ▸ hbT)]; exact hbx⟩

/-- **No three candidates.** -/
theorem cand_triple (hk : 2 ≤ k) {v₁ v₂ v₃ : SearchInstance} (h₁ : WellFormed P v₁)
    (h₂ : WellFormed P v₂) (h₃ : WellFormed P v₃) (hT₁₂ : tr (k := k) v₁ = tr v₂)
    (hT₁₃ : tr (k := k) v₁ = tr v₃) (n₁₂ : v₁.hidden ≠ v₂.hidden)
    (n₁₃ : v₁.hidden ≠ v₃.hidden) (n₂₃ : v₂.hidden ≠ v₃.hidden) : False := by
  obtain ⟨a, ha, ta, ha0, haE, hav⟩ := honest_finder hd he hb hk h₁
  obtain ⟨b, hb', tb, hb0, hbE, hbv⟩ := honest_finder hd he hb hk h₂
  have ha2 := honest_seen hd he hb hT₁₂ n₁₂ ha0 haE hav ha
  have ha3 := honest_seen hd he hb hT₁₃ n₁₃ ha0 haE hav ha
  have hb3 := honest_seen hd he hb (hT₁₂.symm.trans hT₁₃) n₂₃ hb0 hbE hbv hb'
  have hab : a.val ≠ b.val := fun h => hb' (h ▸ ha2)
  have hc := h₃.card_faulty
  rw [hb] at hc
  have : 2 ≤ v₃.faulty.card := by
    have hsub : ({a.val, b.val} : Finset ℕ) ⊆ v₃.faulty := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have := Finset.card_le_card hsub
    rwa [Finset.card_pair hab] at this
  omega

/-- Every candidate lies on the unit circle. Under the section hypotheses `hd`, `he` and `hb`, if `x ∈ Cand P τ`, then `x ∈ Metric.sphere (0 : E) 1`: the witness `v` of `Cand` is well-formed, and its exit `v.hidden = x` is on the unit sphere for the disk. -/
theorem cand_sphere {τ : Fin k → ℝ → Option E} {x : E} (hx : x ∈ Cand P τ) :
    x ∈ Metric.sphere (0 : E) 1 := by
  obtain ⟨v, hv, -, rfl⟩ := hx
  exact (disk_facts hd he hv).2.2.2

/-- The exit of a well-formed run is a candidate for its own transcript. Under the section hypotheses `hd`, `he` and `hb`, if `hw : WellFormed P w`, then `w.hidden ∈ Cand P (tr (k := k) w)`, witnessed by `w` itself. -/
theorem mem_cand {w : SearchInstance} (hw : WellFormed P w) :
    w.hidden ∈ Cand P (tr (k := k) w) := ⟨w, hw, rfl, rfl⟩

/-- The first candidate visited is a candidate. Under the section hypotheses `hd`, `he` and `hb`, if `hw : WellFormed P w`, then `P1 P (tr (k := k) w) ∈ Cand P (tr (k := k) w)`: `P1` is the chosen element of `Cand P (tr (k := k) w)`, nonempty by `mem_cand`. -/
theorem P1_mem {w : SearchInstance} (hw : WellFormed P w) :
    P1 P (tr (k := k) w) ∈ Cand P (tr (k := k) w) :=
  Classical.epsilon_spec ⟨_, mem_cand hd he hb hw⟩

/-- The second candidate visited is a candidate. Under the section hypotheses `hd`, `he` and `hb`, if `hw : WellFormed P w`, then `P2 P (tr (k := k) w) ∈ Cand P (tr (k := k) w)`: if there is a candidate other than `P1 P (tr (k := k) w)`, `P2` is chosen from those, and otherwise `P2` is `P1 P (tr (k := k) w)`, a candidate by `P1_mem`. -/
theorem P2_mem {w : SearchInstance} (hw : WellFormed P w) :
    P2 P (tr (k := k) w) ∈ Cand P (tr (k := k) w) := by
  unfold P2
  split_ifs with h
  · exact (Classical.choose_spec h).1
  · exact P1_mem hd he hb hw

/-- **The exit is one of the two candidates visited.** -/
theorem hidden_P (hk : 2 ≤ k) {w : SearchInstance} (hw : WellFormed P w) :
    w.hidden = P1 P (tr (k := k) w) ∨ w.hidden = P2 P (tr (k := k) w) := by
  by_cases h1 : w.hidden = P1 P (tr (k := k) w)
  · exact Or.inl h1
  · right
    have hex : ∃ y ∈ Cand P (tr (k := k) w), y ≠ P1 P (tr (k := k) w) :=
      ⟨w.hidden, mem_cand hd he hb hw, h1⟩
    have hP2 : P2 P (tr (k := k) w) = Classical.choose hex := by
      unfold P2; rw [dif_pos hex]
    obtain ⟨hy, hyne⟩ := Classical.choose_spec hex
    rw [hP2]
    by_contra h2
    obtain ⟨v₁, hv₁, hT₁, hv₁h⟩ := P1_mem hd he hb hw
    obtain ⟨v₂, hv₂, hT₂, hv₂h⟩ := hy
    refine cand_triple hd he hb hk hw hv₁ hv₂ hT₁.symm hT₂.symm ?_ ?_ ?_
    · rw [hv₁h]; exact h1
    · rw [hv₂h]; exact h2
    · rw [hv₁h, hv₂h]; exact fun h => hyne h.symm

/-- **The two candidates visited are within `2 sin(π/k)`.** -/
theorem P_close (hk : 2 ≤ k) {w : SearchInstance} (hw : WellFormed P w) :
    dist (P1 P (tr (k := k) w)) (P2 P (tr (k := k) w)) ≤ 2 * Real.sin (Real.pi / k) := by
  have hs : 0 ≤ Real.sin (Real.pi / k) := by
    have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk
    exact Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
      (div_le_self Real.pi_pos.le (by linarith))
  by_cases heq : P1 P (tr (k := k) w) = P2 P (tr (k := k) w)
  · rw [heq, dist_self]; linarith
  · obtain ⟨v₁, hv₁, hT₁, h₁⟩ := P1_mem hd he hb hw
    obtain ⟨v₂, hv₂, hT₂, h₂⟩ := P2_mem hd he hb hw
    rw [← h₁, ← h₂] at heq ⊢
    exact cand_pair hd he hb hk hv₁ hv₂ (hT₁.trans hT₂.symm) heq

end Facts

/-! ## The strategy -/

/-- From the centre to `a` (time `1`), then to `b`. -/
noncomputable def twoLeg (a b : E) : ℝ → E := glue 1 (go 0 a) (go a b)

/-- Robot `i`: `cBase` until the meeting, then the two candidates of the transcript. -/
noncomputable def bRun (P : Parts) (w : SearchInstance) (i : Fin k) : ℝ → E :=
  glue (meetT k) (cBase k i) (twoLeg (P1 P (tr (k := k) w)) (P2 P (tr (k := k) w)))

/-- **The strategy**, with the deadline `T`. -/
noncomputable def byzF2F (P : Parts) (k : ℕ) (T : ℝ) : SearchStrategy where
  k := k
  speed := fun _ => 1
  senders := ∅
  coins := fun _ => 0
  γ := fun w _ i t => bRun P w i t
  T := T
  reports := fun w i t => if bRun P w i t = w.hidden then some w.hidden else none

/-- The two-leg walk starts at the centre. `twoLeg a b 0 = 0`, since the first leg `go 0 a` starts at `0`. -/
theorem twoLeg_zero (a b : E) : twoLeg a b 0 = 0 := by
  unfold twoLeg; rw [glue_before _ _ zero_le_one, go_zero]

/-- The two-leg walk is `1`-Lipschitz when its first destination is in the unit disk. If `dist (0 : E) a ≤ 1`, then `Lip1 (twoLeg a b)`: the first leg `go 0 a` reaches `a` in time `1`, so the two legs glue at `a` at time `1` and the glued walk has speed at most `1`. -/
theorem twoLeg_lip {a b : E} (ha : dist (0 : E) a ≤ 1) : Lip1 (twoLeg a b) :=
  glue_lip zero_le_one (go_lip1 _ _) (go_lip1 _ _) ((go_zero _ _).trans (go_reach _ _ ha).symm)

/-- The two-leg walk stays in the unit disk when both destinations are in it. If `ha : a ∈ unitDisk` and `hb : b ∈ unitDisk`, then `twoLeg a b t ∈ unitDisk` for every `t`: each leg `go 0 a` and `go a b` stays in the convex closed ball `unitDisk`. -/
theorem twoLeg_mem {a b : E} (ha : a ∈ unitDisk) (hb : b ∈ unitDisk) (t : ℝ) :
    twoLeg a b t ∈ unitDisk := by
  unfold twoLeg glue
  split_ifs
  · exact go_mem (convex_closedBall _ _) zero_mem_unitDisk ha _
  · exact go_mem (convex_closedBall _ _) ha hb _

/-- The two-leg walk reaches its first destination at time `1`. If `dist (0 : E) a ≤ 1`, then `twoLeg a b 1 = a`: the first leg `go 0 a` reaches `a` in time `1`. -/
theorem twoLeg_first {a b : E} (ha : dist (0 : E) a ≤ 1) : twoLeg a b 1 = a := by
  unfold twoLeg; rw [glue_before _ _ le_rfl, go_reach _ _ ha]

/-- The two-leg walk reaches its second destination after the second leg. If `dist (0 : E) a ≤ 1`, then `twoLeg a b (1 + dist a b) = b`: after reaching `a` at time `1`, the second leg `go a b` needs `dist a b` more time. -/
theorem twoLeg_second {a b : E} (ha : dist (0 : E) a ≤ 1) :
    twoLeg a b (1 + dist a b) = b := by
  unfold twoLeg
  rw [glue_after ((go_zero _ _).trans (go_reach _ _ ha).symm) dist_nonneg]
  exact go_reach _ _ le_rfl

theorem bRun_before (P : Parts) (w : SearchInstance) (i : Fin k) {s : ℝ}
    (hs : s ≤ meetT k) : bRun P w i s = cBase k i s := glue_before _ _ hs

theorem bRun_zero (P : Parts) (w : SearchInstance) (i : Fin k) : bRun P w i 0 = 0 := by
  rw [bRun_before P w i (meetT_nonneg k)]
  unfold cBase
  rw [glue_before _ _ (endT_nonneg k), arcWalk_zero]

theorem bRun_meet (P : Parts) (w : SearchInstance) (i : Fin k) :
    bRun P w i (meetT k) = 0 :=
  (bRun_before P w i le_rfl).trans (cBase_meet k i)

theorem bRun_of_tr (P : Parts) {w w' : SearchInstance} (h : tr (k := k) w = tr w')
    (i : Fin k) (s : ℝ) : bRun P w i s = bRun P w' i s := by
  unfold bRun; rw [h]

theorem bRun_after (P : Parts) (w : SearchInstance) (i : Fin k) {s : ℝ} (hs : 0 ≤ s) :
    bRun P w i (meetT k + s) =
      twoLeg (P1 P (tr (k := k) w)) (P2 P (tr (k := k) w)) s := by
  unfold bRun
  rw [glue_after ((twoLeg_zero _ _).trans (cBase_meet k i).symm) hs]

/-- **The strategy is admissible** in a disk variant with face-to-face communication, one
Byzantine robot and equal speeds, for every team `k ≥ 2`. -/
theorem byzF2F_admissible {P : Parts} (hd : P.domain = Family.Domain.Disk.meaning)
    (he : P.exits = Family.Exits.One.meaning)
    (hc : P.communication = Model.Communication.F2f.meaning)
    (hf : P.faults = Model.Faults.Byzantine.meaning) (hs : P.speeds = Model.Speeds.Equal.meaning)
    (hb : P.budget = 1) (hk2 : 2 ≤ k) (hk : P.robots.ok k) (T : ℝ)
    (hstart : P.goal.startOk = Goal.commonStart) (hcoins : P.algorithm.AdmitsCoinFree) :
    Admissible P (byzF2F P k T) := by
  have hrel : ∀ (w : SearchInstance) (i : Fin k),
      Reliable (fun i t => bRun P w i t : Fin k → ℝ → E) w.hidden
        (fun i t => if bRun P w i t = w.hidden then some w.hidden else none) i :=
    fun w i => reports_reliable (fun _ _ => rfl) i
  have hP : ∀ w, WellFormed P w →
      P1 P (tr (k := k) w) ∈ unitDisk ∧ P2 P (tr (k := k) w) ∈ unitDisk ∧
        dist (0 : E) (P1 P (tr (k := k) w)) ≤ 1 := by
    intro w hw
    have h1 := cand_sphere (k := k) hd he hb (P1_mem hd he hb hw)
    have h2 := cand_sphere (k := k) hd he hb (P2_mem hd he hb hw)
    refine ⟨Metric.sphere_subset_closedBall h1, Metric.sphere_subset_closedBall h2, ?_⟩
    rw [dist_comm]; exact (Metric.mem_sphere.mp h1).le
  refine ⟨hk, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro w hw
    rw [hstart]
    intro r i
    exact (bRun_zero P w i).trans (disk_facts hd he hw).2.1.symm
  · intro w hw
    obtain ⟨-, -, hP1⟩ := hP w hw
    have hlip : ∀ i : Fin k, Lip1 (bRun P w i) := fun i =>
      glue_lip (meetT_nonneg k) (cBase_lip k i) (twoLeg_lip hP1)
        ((twoLeg_zero _ _).trans (cBase_meet k i).symm)
    rw [hs]
    exact fun i => (hlip i).speedBounded
  · intro w hw r i t ht
    obtain ⟨-, -, hD, -⟩ := disk_facts hd he hw
    obtain ⟨h1, h2, -⟩ := hP w hw
    have hmem : bRun P w i t ∈ unitDisk := by
      refine glue_mem (fun t _ => ?_) (fun t _ => twoLeg_mem h1 h2 t) t ht
      unfold cBase glue
      split_ifs
      · exact arcWalk_mem _ _
      · exact go_mem (convex_closedBall _ _) (arcWalk_mem _ _) zero_mem_unitDisk _
    have h : bRun P w i t ∈ w.domain := hD ▸ hmem
    exact h
  · intro w w' _ _
    unfold Compose.CommOk
    rw [hf, hc]
    intro _ r i s hne
    have hne' : bRun P w i s ≠ bRun P w' i s := hne
    have hlt : meetT k < s := by
      by_contra hle
      push_neg at hle
      exact hne' (by rw [bRun_before P w i hle, bRun_before P w' i hle])
    have hT : tr (k := k) w ≠ tr w' := fun hT => hne' (bRun_of_tr P hT i s)
    obtain ⟨j, u, hju⟩ : ∃ j u, tr (k := k) w j u ≠ tr w' j u := by
      by_contra hall
      push_neg at hall
      exact hT (funext fun j => funext fun u => hall j u)
    have hu : 0 ≤ u ∧ u ≤ meetT k := by
      by_contra hu
      apply hju
      simp only [tr, if_neg hu]
    have hmsg : msg (k := k) w j u ≠ msg w' j u := by
      simpa only [tr, if_pos hu] using hju
    refine ⟨j, u, hu.1, hu.2.trans hlt.le, ?_, ?_⟩
    · show FaceToFace (fun i t => bRun P w i t) j i u s
      refine Or.inr ⟨meetT k, hu.2, hlt.le, ?_⟩
      exact (bRun_meet P w j).trans (bRun_meet P w i).symm
    · have hm : ∀ v : SearchInstance,
          Model.Faults.Byzantine.message (byzF2F P k T) v r j u = msg v j u := by
        intro v
        unfold Model.Faults.Byzantine.message msg
        split_ifs <;> first | rfl | (exfalso; simp_all [byzF2F, bRun_before P v j hu.2])
      rw [hm, hm]
      exact hmsg
  · intro w _
    rw [hf]
    intro i _
    exact hrel w i
  · exact hcoins _ (fun _ _ _ _ _ => rfl)
  · rw [hs]
    intro _ i
    rfl

/-- **`obligation_Leonardos2023Symmetric_disk_byzantine_f2f_0`** ([Leonardos2023Symmetric]
Theorem 6 at `f = 1`): for every team `k ≥ 2`, `3 + 4π/k + 2 sin(π/k)`, over the generated
model. -/
theorem Leonardos2023Symmetric_disk_byzantine_f2f_0 :
    Claims.evacuation.obligation_Leonardos2023Symmetric_disk_byzantine_f2f_0
      Models.model_disk_byzantine_f2f Models.model_disk_byzantine_f2f_assumptions := by
  intro k hk
  let ax := Models.parts_disk_byzantine_f2f
  let T : ℝ := 3 + 4 * Real.pi / (k : ℝ) + 2 * Real.sin (Real.pi / (k : ℝ))
  let A : Models.model_disk_byzantine_f2f.Algo :=
    ⟨byzF2F ax k T, byzF2F_admissible (P := ax) rfl rfl rfl rfl rfl rfl hk
      (show 1 ≤ k by omega) T rfl (by first | exact Model.Algorithm.Deterministic.admitsCoinFree | exact Model.Algorithm.Randomized.admitsCoinFree)⟩
  obtain ⟨w₀, hw₀⟩ := admits_instanceOf_one _ _ A .disk (show 1 ≤ k by omega) (show 1 ≤ k by omega)
    rfl (disk_ok_instanceOf _ _) (by first | trivial | exact ⟨fun _ => one_pos, fun _ => rfl⟩ | exact ⟨fun _ => one_pos, rfl, le_rfl, fun _ _ => rfl⟩)
    (fun h => nomatch h)
  refine ⟨A, fun _ => rfl, trivial, trivial, ⟨w₀, hw₀, trivial⟩, fun w _ _ => ⟨?_, ?_⟩⟩
  · show ∀ i : Fin k, i.val ∉ w.1.faulty → ∃ t, 0 ≤ t ∧ t ≤ T ∧
      ∃ e ∈ w.1.exits, bRun ax w.1 i t = e
    intro i _
    obtain ⟨hex, -, -, -⟩ := disk_facts (P := ax) rfl rfl w.2
    have hmemx : w.1.hidden ∈ w.1.exits := by rw [hex]; exact Finset.mem_singleton_self _
    have h1 := cand_sphere (k := k) (P := ax) rfl rfl rfl (P1_mem (P := ax) rfl rfl rfl w.2)
    have hP1 : dist (0 : E) (P1 ax (tr (k := k) w.1)) ≤ 1 := by
      rw [dist_comm]; exact (Metric.mem_sphere.mp h1).le
    have hclose := P_close (P := ax) rfl rfl rfl hk w.2
    have hM : meetT k = 2 + 4 * Real.pi / k := by unfold meetT endT; ring
    rcases hidden_P (P := ax) rfl rfl rfl hk w.2 with h | h
    · refine ⟨meetT k + 1, by linarith [meetT_nonneg k], ?_, w.1.hidden, hmemx, ?_⟩
      · rw [hM]
        have : 0 ≤ 2 * Real.sin (Real.pi / k) := by
          have := dist_nonneg (x := P1 ax (tr (k := k) w.1)) (y := P2 ax (tr (k := k) w.1))
          linarith
        show _ ≤ 3 + 4 * Real.pi / (k : ℝ) + 2 * Real.sin (Real.pi / (k : ℝ))
        linarith
      · rw [bRun_after ax w.1 i zero_le_one, twoLeg_first hP1, ← h]
    · have hd0 := dist_nonneg (x := P1 ax (tr (k := k) w.1)) (y := P2 ax (tr (k := k) w.1))
      have hm0 := meetT_nonneg k
      refine ⟨meetT k + (1 + dist (P1 ax (tr (k := k) w.1)) (P2 ax (tr (k := k) w.1))),
        by linarith, ?_, w.1.hidden, hmemx, ?_⟩
      · rw [hM]
        show _ ≤ 3 + 4 * Real.pi / (k : ℝ) + 2 * Real.sin (Real.pi / (k : ℝ))
        linarith
      · rw [bRun_after ax w.1 i (by positivity), twoLeg_second hP1, ← h]
  · change (byzF2F ax k T).dist.expect (fun _ => T) ≤ T
    rw [SearchDistribution.expect_const]

end MobilityMatters.Survey.EvacuationRows.DiskByzantineF2F
