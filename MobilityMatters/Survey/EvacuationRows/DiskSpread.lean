module

public import MobilityMatters.Assemble.Search.ComposeFacts
public import MobilityMatters.Survey.EvacuationRows.Broadcast
public import MobilityMatters.Survey.EvacuationRows.DiskSpreadWalk
public import MobilityMatters.Survey.EvacuationRows.Repaired
public import MobilityMatters.Survey.Evacuation.Models.Assumptions.DiskSearchByzantine
public import MobilityMatters.Survey.Evacuation.Models.Assumptions.DiskSearchCrash

@[expose] public section

/-!
# The spread explorations of the disk, and the search rows with one fault

**The spread exploration** (`spread k`): robot `i` of `k` walks from the centre to the
point of the circle at the angle `θᵢ = 2πi/k` (time `1`), and then along the circle,
counter-clockwise, at unit speed.  It is the exploration of [Czyzowicz2014Evacuating]
(algorithm A4, step 1–2) and of [Georgiou2023OptimalCircle] (each robot explores the arc
of length `2π(f+1)/k` that starts at its own point).

**Every point of the circle is seen by two distinct robots by `1 + 4π/k`**
(`spread_double_cover`), for `k ≥ 2`: the point at the angle `σ` lies in the piece
`[θᵢ, θᵢ + 2π/k]` of some robot `i` (`Split.exists_piece`), which reaches it by
`1 + 2π/k`, and the previous robot (`i - 1`, or `k - 1` when `i = 0`, one turn later)
reaches it by `1 + 4π/k`.

**The search rows** ([Georgiou2023OptimalCircle] Theorem 2 with `f = 1`, and the visit goal of
`disk_search_byzantine`; its Theorem 3 row, which also asks for certification, is proved in
`Survey/Evacuation/Rows/DiskSearchByzantine.lean`): the goal
`search` of the generated model asks a robot the adversary has **not** made faulty to be at
the exit by the deadline; the budget is `1`, so one of the two robots that see the exit is
not faulty.  The exploration does not depend on the exit, so it is admissible with crash
and with Byzantine faults alike (`Broadcast.Explore.explore_admissible_parts`).  Both hold
with the deadline `1 + 4π/k`, which is the survey's `1 + 2π(f+1)/k` at `f = 1`; with Byzantine
faults this is the visit goal only ([Georgiou2023OptimalCircle] §1.1.4 p.2 also asks that the
others be convinced of the exit's location; engine finding SE-search-cert), so the Byzantine form
is the non-row lemma `spread_visit_disk_search_byzantine`.

**Over the composed engine (task 90, 16 Nov 2026).**  This file is stated over the parts of the
composed engine (`Compose.Parts`): `spread_fit_parts`, `spread_search_parts`, and the two rows.  The
forms stated for an axes record of the reference engine (`disk_facts`, `spread_fit`,
`spread_search`) are kept, with their statements and names unchanged, in the equality-check file
`Assemble/Search/RestateCheckCleanup.lean`, where each is proved equivalent to its form over the
parts (`disk_facts` is `Tour.disk_facts` over the parts).
-/

namespace MobilityMatters.Survey.EvacuationRows.DiskSpread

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
open MobilityMatters.Survey.LinearSearch.Proofs

local notation "E" => EuclideanSpace ℝ (Fin 2)

/-! ## The spread exploration -/

/-- **The spread exploration** of `k` robots. -/
noncomputable def spread (k : ℕ) : Explore k where
  D := unitDisk
  c := 0
  base := fun i => arcWalk (angle k i)
  convex := convex_closedBall _ _
  base_zero := fun i => arcWalk_zero _
  base_lip := fun i => arcWalk_lip _
  base_mem := fun i t => arcWalk_mem _ t

/-- **Every point of the circle is seen by two distinct robots by `1 + 4π/k`**, for
`k ≥ 2`. -/
theorem spread_double_cover {k : ℕ} (hk : 2 ≤ k) {x : E} (hx : x ∈ Metric.sphere (0 : E) 1) :
    ∃ i j : Fin k, i ≠ j ∧
      (∃ t, 0 ≤ t ∧ t ≤ 1 + 4 * Real.pi / k ∧ (spread k).base i t = x) ∧
      (∃ t, 0 ≤ t ∧ t ≤ 1 + 4 * Real.pi / k ∧ (spread k).base j t = x) := by
  have hk0 : 0 < k := by omega
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk0
  have hpi := Real.pi_pos
  obtain ⟨σ, h0, h1, hσ⟩ := sphere_angle hx
  obtain ⟨i, hi0, hi1⟩ := exists_piece hk0 (by positivity : (0 : ℝ) < 2 * Real.pi) h0 h1
  have hstep : 2 * Real.pi / k ≤ 4 * Real.pi / k := by
    apply div_le_div_of_nonneg_right _ hkR.le; linarith
  have hfirst : ∃ t, 0 ≤ t ∧ t ≤ 1 + 4 * Real.pi / k ∧ (spread k).base i t = x := by
    refine ⟨1 + (σ - angle k i), ?_, ?_, ?_⟩
    · unfold angle; linarith
    · unfold angle; linarith
    · show arcWalk (angle k i) _ = x
      rw [arcWalk_hit (by unfold angle; linarith), hσ]
  by_cases hi : (i : ℕ) = 0
  · -- the previous robot is `k - 1`, one turn later
    let j : Fin k := ⟨k - 1, by omega⟩
    have hj1 : ((k - 1 : ℕ) : ℝ) = k - 1 := by rw [Nat.cast_sub (by omega)]; simp
    have hθj : angle k j = 2 * Real.pi - 2 * Real.pi / k := by
      show ((k - 1 : ℕ) : ℝ) * (2 * Real.pi) / k = _
      rw [hj1]; field_simp
    have hiR : (i : ℝ) = 0 := by exact_mod_cast hi
    have hσ1 : σ ≤ 2 * Real.pi / k := by
      have := hi1; rw [hiR] at this; simpa using this
    refine ⟨i, j, fun h => by have := congrArg Fin.val h; simp [j] at this; omega, hfirst, ?_⟩
    have hpos : 0 ≤ 2 * Real.pi / k := by positivity
    have h4 : 4 * Real.pi / k = 2 * Real.pi / k + 2 * Real.pi / k := by ring
    have hle : angle k j ≤ σ + 2 * Real.pi := by rw [hθj]; linarith
    refine ⟨1 + ((σ + 2 * Real.pi) - angle k j), ?_, ?_, ?_⟩
    · linarith
    · rw [hθj]; linarith
    · show arcWalk (angle k j) _ = x
      rw [arcWalk_hit hle, circlePoint_add_two_pi, hσ]
  · let j : Fin k := ⟨(i : ℕ) - 1, by omega⟩
    have hj1 : (((i : ℕ) - 1 : ℕ) : ℝ) = (i : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]; simp
    have hθj : angle k j = angle k i - 2 * Real.pi / k := by
      show (((i : ℕ) - 1 : ℕ) : ℝ) * (2 * Real.pi) / k = (i : ℝ) * (2 * Real.pi) / k - _
      rw [hj1]; field_simp
    refine ⟨i, j, fun h => by have := congrArg Fin.val h; simp [j] at this; omega, hfirst, ?_⟩
    have hθi : angle k i = (i : ℝ) * (2 * Real.pi) / k := rfl
    have hpos : 0 ≤ 2 * Real.pi / k := by positivity
    have h4 : 4 * Real.pi / k = 2 * Real.pi / k + 2 * Real.pi / k := by ring
    have hle : angle k j ≤ σ := by rw [hθj, hθi]; linarith
    refine ⟨1 + (σ - angle k j), ?_, ?_, ?_⟩
    · linarith
    · rw [hθj, hθi]; linarith
    · show arcWalk (angle k j) _ = x
      rw [arcWalk_hit hle, hσ]

/-! ## The search rows -/

/-- The spread exploration fits every well-formed instance of a disk variant with one exit (the
form over the parts of `spread_fit`, kept in `RestateCheckCleanup.lean`). -/
theorem spread_fit_parts {P : Parts} (hd : P.domain = Family.Domain.Disk.meaning)
    (he : P.exits = Family.Exits.One.meaning) (k : ℕ) :
    ∀ w, WellFormed P w → w.start = (spread k).c ∧ w.domain = (spread k).D := by
  intro w hw
  obtain ⟨-, hs, hD, -⟩ := Tour.disk_facts hd he hw
  exact ⟨hs, hD⟩

/-- **The spread exploration meets the goal `search` by `1 + 4π/k`** in a disk variant with
fault budget `1`, for every team `k ≥ 2` (the form over the parts of `spread_search`). -/
theorem spread_search_parts {P : Parts} (hd : P.domain = Family.Domain.Disk.meaning)
    (he : P.exits = Family.Exits.One.meaning) (hb : P.budget = 1) {k : ℕ} (hk : 2 ≤ k)
    {w : SearchInstance} (hw : WellFormed P w) :
    ∃ (i : Fin k) (t : ℝ), i.val ∉ w.faulty ∧ 0 ≤ t ∧ t ≤ 1 + 4 * Real.pi / k ∧
      (spread k).base i t = w.hidden := by
  obtain ⟨-, -, -, hS⟩ := Tour.disk_facts hd he hw
  obtain ⟨i, j, hij, ⟨ti, hi0, hiT, hi⟩, ⟨tj, hj0, hjT, hj⟩⟩ := spread_double_cover hk hS
  have hc := hw.card_faulty
  rw [hb] at hc
  rcases exists_reliable_of_card_le_one (w := w) (i := i.val) (j := j.val)
      (fun h => hij (Fin.ext h)) hc with h | h
  · exact ⟨i, ti, h, hi0, hiT, hi⟩
  · exact ⟨j, tj, h, hj0, hjT, hj⟩

/-- **[Georgiou2023OptimalCircle] Theorem 2 at `f = 1`**: for every team `k ≥ 2`, the spread
exploration finds the exit with a non-faulty robot by `1 + 2π(1+1)/k`, over the generated
model with crash faults. -/
theorem Georgiou2023OptimalCircle_disk_search_crash_0 :
    Claims.evacuation.obligation_Georgiou2023OptimalCircle_disk_search_crash_0
      Models.model_disk_search_crash Models.model_disk_search_crash_assumptions := by
  intro k hk
  let T : ℝ := 1 + 2 * Real.pi * (1 + 1) / (k : ℝ)
  let A : Models.model_disk_search_crash.Algo :=
    ⟨(spread k).explore T, (spread k).explore_admissible_parts
      (P := Models.parts_disk_search_crash) rfl (show 1 ≤ k by omega) T (spread_fit_parts rfl rfl k)
      rfl (by first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl))
      (by first | exact Model.Algorithm.Deterministic.admitsCoinFree | exact Model.Algorithm.Randomized.admitsCoinFree)⟩
  obtain ⟨w₀, hw₀⟩ := admits_instanceOf_one _ _ A .disk (show 1 ≤ k by omega) (show 1 ≤ k by omega)
    rfl (disk_ok_instanceOf _ _)
    (by first | trivial | exact ⟨fun _ => one_pos, fun _ => rfl⟩ | exact ⟨fun _ => one_pos, rfl, le_rfl, fun _ _ => rfl⟩)
    (fun h => nomatch h)
  refine ⟨A, fun _ => rfl, trivial, trivial, ⟨w₀, hw₀, trivial⟩, fun w hw _ => ⟨?_, ?_⟩⟩
  · have hwk : w.1.k = k := hw
    obtain ⟨i, t, hi, ht0, htT, hit⟩ := spread_search_parts (P := Models.parts_disk_search_crash)
      rfl rfl rfl hk w.2
    refine ⟨i, t, hi, ht0, ?_, hit⟩
    show t ≤ T
    have : 1 + 4 * Real.pi / k = T := by show _ = 1 + 2 * Real.pi * (1 + 1) / (k : ℝ); ring
    linarith
  · change ((spread k).explore T).dist.expect (fun _ => T) ≤ T
    rw [SearchDistribution.expect_const]

/-- The visit-only parts of `disk_search_byzantine` (goal `Evacuation.Goal.Search`, before the
certified-search switch of hub task 373 2b): double coverage meets this visit goal by `1 + 4π/k`
without certifying the exit under Byzantine lies. -/
noncomputable def visitParts_disk_search_byzantine : Assemble.Search.Compose.Parts :=
  { Models.parts_disk_search_byzantine with
    goal := Assemble.Search.Assumptions.Family.Evacuation.Goal.Search.meaning }

/-- The visit-only model of `disk_search_byzantine` (non-row comparison model for
`spread_visit_disk_search_byzantine`). -/
noncomputable def visitModel_disk_search_byzantine : Model :=
  Assemble.Search.Compose.assemble Models.axes_disk_search_byzantine Models.familyGoal
    visitParts_disk_search_byzantine

/-- **Double coverage meets the visit goal of `disk_search_byzantine` by `1 + 4π/k`** (a non-row
lemma since hub task 222): for every team `k ≥ 2`, the spread exploration brings a non-faulty
robot to the exit by `1 + 4π/k`, over the visit-only goal with one Byzantine robot.  Since hub
task 373 2b (3 Dec 2026), `Models.model_disk_search_byzantine` uses `CertifiedSearch`
([Georgiou2023OptimalCircle] §1.1.4 p. 2), which double coverage alone does not satisfy; this lemma
keeps the visit-goal bound over `visitModel_disk_search_byzantine` (the crash bound of Theorem 2 at
`f = 1`, not Theorem 3). -/
theorem spread_visit_disk_search_byzantine :
    ∀ k : ℕ, 2 ≤ k → RClaimAt visitModel_disk_search_byzantine (Bound.exact k) (Bound.finite)
      (Bound.finite) (fun _ => True) (fun _ => (1 : ℝ) + (((4 : ℝ) * Real.pi) / (k : ℝ))) := by
  intro k hk
  let T : ℝ := 1 + 4 * Real.pi / (k : ℝ)
  let A : visitModel_disk_search_byzantine.Algo :=
    ⟨(spread k).explore T, (spread k).explore_admissible_parts
      (P := visitParts_disk_search_byzantine) rfl (show 1 ≤ k by omega) T
      (spread_fit_parts rfl rfl k) rfl (by first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl))
      (by first | exact Model.Algorithm.Deterministic.admitsCoinFree | exact Model.Algorithm.Randomized.admitsCoinFree)⟩
  obtain ⟨w₀, hw₀⟩ := admits_instanceOf_one _ _ A .disk (show 1 ≤ k by omega) (show 1 ≤ k by omega)
    rfl (disk_ok_instanceOf _ _)
    (by first | trivial | exact ⟨fun _ => one_pos, fun _ => rfl⟩ | exact ⟨fun _ => one_pos, rfl, le_rfl, fun _ _ => rfl⟩)
    (fun h => nomatch h)
  refine ⟨A, fun _ => rfl, trivial, trivial, ⟨w₀, hw₀, trivial⟩, fun w hw _ => ⟨?_, ?_⟩⟩
  · obtain ⟨i, t, hi, ht0, htT, hit⟩ := spread_search_parts (P := visitParts_disk_search_byzantine)
      rfl rfl rfl hk w.2
    exact ⟨i, t, hi, ht0, htT, hit⟩
  · change ((spread k).explore T).dist.expect (fun _ => T) ≤ T
    rw [SearchDistribution.expect_const]

end MobilityMatters.Survey.EvacuationRows.DiskSpread
