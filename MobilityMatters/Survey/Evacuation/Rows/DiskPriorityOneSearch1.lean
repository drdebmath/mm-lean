module

public import MobilityMatters.Survey.Evacuation.Models.DiskPriorityOne
public import MobilityMatters.Survey.Evacuation.Rows.DiskPriorityOneCost
public import MobilityMatters.Survey.EvacuationDiskTwoWireless.Motion
public import MobilityMatters.Assemble.Search.DiskPrograms
public import MobilityMatters.Assemble.Search.ComposeFacts

@[expose] public section

/-!
# Priority evacuation, queen and one servant: the upper bound `4.81855` (Algorithm `SEARCH1`)

Proof file of subtask 521 of hub task 428 (`evacuation/disk_priority_one`): Algorithm `SEARCH1` of [Czyzowicz2018GodSaveQueen] Thm 3.1 over model_disk_priority_one, PROVED.

Algorithm `SEARCH1(α, β)` of [Czyzowicz2018GodSaveQueen] (arXiv 1804.06011, §3.1) built as an
algorithm of the generated model `model_disk_priority_one`, at `α = 1.14193`, `β = 0.925793`.
Both robots walk to `C_π`; the servant searches clockwise; the queen searches
counter-clockwise to `C_{-α}`, walks the chord to `C_{β-α}`, then searches clockwise
(`Search1Cost.queenAfter`).  At the discovery (wireless) every robot walks straight to the exit
and stays.  The strategy reads the queen's index `w.queen` (shape, engine finding EF1; known
in the source).  Discovery bookkeeping from an angle `a ∈ [0, 2π]` of the exit (`disc`):
the servant's arc `[β-α, π]` and the queen's arcs `[π, 2π-α]`, `[-α, β-α]` cover the circle.
Causality (`path_physical`) is proved: the paths depend on the exit only after a robot stands
on it.  Every real inequality is taken from the sibling file `DiskPriorityOneCost`
(`chord_dist`, `servant_cost`, `queen_cost`; hub task 520).

| Source | Lean | Status |
|---|---|---|
| [Czyzowicz2018GodSaveQueen] Thm 3.1 (survey Thm 8), upper bound 4.81854 (rounded up to 4.81855) | `search1_upper` | PROVED (its real inequalities are the statements of `DiskPriorityOneCost`, hub task 520) |
| Algorithm `SEARCH1(α, β)`, its causality and admissibility in the model | `strat`, `path_physical`, `strat_admissible` | PROVED |
-/

namespace MobilityMatters.Survey.Evacuation.RowsDiskPriorityOne.Search1

open MobilityMatters.Formalization
open MobilityMatters.Survey.Evacuation

/-- A path with unit speed at every pair of times (not only nonnegative ones). -/
def Lip1 (f : ℝ → EuclideanSpace ℝ (Fin 2)) : Prop :=
  ∀ s t, s ≤ t → dist (f s) (f t) ≤ t - s

/-- If `f` and `g` are `Lip1` and agree at the junction, `f a = g a`, then the piecewise path that follows `f` for `t ≤ a` and `g` for `t > a` is `Lip1`: the two pieces meet at `a`, so the triangle inequality at `a` bounds a cross-junction pair `s ≤ a < t` by `(a - s) + (t - a) = t - s`. -/
theorem lip1_concat {f g : ℝ → EuclideanSpace ℝ (Fin 2)} {a : ℝ}
    (hf : Lip1 f) (hg : Lip1 g) (hjoin : f a = g a) :
    Lip1 (fun t => if t ≤ a then f t else g t) := by
  intro s t hst
  by_cases ht : t ≤ a
  · have hs' : s ≤ a := le_trans hst ht
    simpa only [ite_eq_left hs', ite_eq_left ht] using hf s t hst
  · by_cases hs' : s ≤ a
    · simp only [ite_eq_left hs', ite_eq_right ht]
      calc
        dist (f s) (g t) ≤ dist (f s) (f a) + dist (f a) (g t) := dist_triangle _ _ _
        _ = dist (f s) (f a) + dist (g a) (g t) := by rw [hjoin]
        _ ≤ (a - s) + (t - a) := add_le_add (hf s a hs') (hg a t (by linarith))
        _ = t - s := by ring
    · simpa only [ite_eq_right hs', ite_eq_right ht] using hg s t hst

/-- A `Lip1` path `f` is `SpeedBounded 1 f`: for `0 ≤ s` and `s ≤ t`, `dist (f s) (f t) ≤ 1 * (t - s)`, i.e. unit speed. -/
theorem lip1_speedBounded {f : ℝ → EuclideanSpace ℝ (Fin 2)} (h : Lip1 f) :
    MobilityMatters.Search.SpeedBounded 1 f := by
  intro s t _ hst
  simpa only [one_mul] using h s t hst

/-- Shifting a `Lip1` path `f` in time by the constant `c`, to `fun t => f (t - c)`, preserves `Lip1`: distances and time differences are unchanged by the shift. -/
theorem lip1_shift {f : ℝ → EuclideanSpace ℝ (Fin 2)} (h : Lip1 f) (c : ℝ) :
    Lip1 (fun t => f (t - c)) := by
  intro s t hst
  have := h (s - c) (t - c) (by linarith)
  simpa only [sub_sub_sub_cancel_right] using this

open MobilityMatters.Survey.EvacuationDisk in
/-- With `|σ| = 1`, the circular arc `fun s => circlePoint (c + σ * s)` is `Lip1`: `s` runs along the unit circle at unit angular speed in direction `σ` (clockwise or counter-clockwise), starting at angle `c` when `s = 0`. -/
theorem lip1_arc (c σ : ℝ) (hσ : |σ| = 1) : Lip1 (fun s => circlePoint (c + σ * s)) := by
  intro s t hst
  have h := dist_circlePoint_le (c + σ * s) (c + σ * t)
  have hd : c + σ * s - (c + σ * t) = σ * (s - t) := by ring
  rw [hd, abs_mul, hσ, one_mul, abs_of_nonpos (sub_nonpos.mpr hst)] at h
  simpa using h

open MobilityMatters.Survey.EvacuationDisk in
/-- The radial path `fun t : ℝ => t • circlePoint Real.pi`, from the origin out along the ray to `C_π = circlePoint Real.pi`, is `Lip1`: it moves at unit speed since `circlePoint Real.pi` has norm `1`. -/
theorem lip1_radial : Lip1 (fun t : ℝ => t • circlePoint Real.pi) := by
  intro s t hst
  rw [ThreeSector.Motion.dist_smul_unit (ThreeSector.Motion.norm_circlePoint _),
    abs_of_nonpos (sub_nonpos.mpr hst)]
  linarith

/-- If `‖v‖ = L` and `0 < L`, the straight segment `fun s => p + ((s - c) / L) • v` is `Lip1`: it starts at `p` when `s = c` and moves along the vector `v` at unit speed, covering length `|s - c|` in time `|s - c|`. -/
theorem lip1_segment (p v : EuclideanSpace ℝ (Fin 2)) (c L : ℝ) (hv : ‖v‖ = L) (hL : 0 < L) :
    Lip1 (fun s => p + ((s - c) / L) • v) := by
  intro s t hst
  rw [dist_eq_norm, add_sub_add_left_eq_sub, ← sub_smul, norm_smul, hv, Real.norm_eq_abs]
  have : (s - c) / L - (t - c) / L = (s - t) / L := by ring
  rw [this, abs_div, abs_of_pos hL, abs_of_nonpos (sub_nonpos.mpr hst), div_mul_cancel₀ _ hL.ne']
  linarith

open Search1Cost in
/-- The `SEARCH1` parameter `α = 114193 / 100000` (from `Search1Cost`) is positive. -/
theorem α_pos : 0 < α := by unfold α; norm_num
open Search1Cost in
/-- The `SEARCH1` parameter `β = 925793 / 1000000` (from `Search1Cost`) is positive. -/
theorem β_pos : 0 < β := by unfold β; norm_num
open Search1Cost in
/-- The `SEARCH1` parameter `β` is at most `α`, both from `Search1Cost`. -/
theorem β_le_α : β ≤ α := by unfold α β; norm_num
open Search1Cost in
/-- The `SEARCH1` parameter `α` (from `Search1Cost`) is strictly less than `Real.pi`, so the queen's first arc `circlePoint (Real.pi + s)` reaches `C_{-α}` before a full turn. -/
theorem α_lt_pi : α < Real.pi := by unfold α; linarith [Real.pi_gt_three]
open Search1Cost in
/-- The chord length `chordLen = 2 * Real.sin (β / 2)` (from `Search1Cost`) is positive: `β_pos` gives `0 < β / 2`, and `β / 2 < Real.pi`, so `Real.sin (β / 2) > 0`. -/
theorem chordLen_pos : 0 < chordLen := by
  unfold chordLen
  have : 0 < Real.sin (β / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith [β_pos])
    (by unfold β; linarith [Real.pi_gt_three])
  linarith

open MobilityMatters.Survey.EvacuationDisk in
/-- `circlePoint` is `2 * Real.pi`-periodic in its angle: shifting the angle by `-2 * Real.pi` gives the same point, `circlePoint (x - 2 * Real.pi) = circlePoint x`. -/
theorem circlePoint_sub_two_pi' (x : ℝ) : circlePoint (x - 2 * Real.pi) = circlePoint x := by
  simp [circlePoint, Real.cos_sub_two_pi, Real.sin_sub_two_pi]

open MobilityMatters.Survey.EvacuationDisk Search1Cost in
theorem lip1_queenAfter : Lip1 queenAfter := by
  unfold queenAfter
  apply lip1_concat
  · simpa using lip1_arc Real.pi 1 (by simp)
  · apply lip1_concat
    · exact lip1_segment _ _ _ _ (by rw [← dist_eq_norm', chord_dist]) chordLen_pos
    · have := lip1_shift (lip1_arc (β - α) (-1) (by simp)) (Real.pi - α + chordLen)
      simpa [sub_eq_add_neg, add_assoc] using this
    · simp [div_self chordLen_pos.ne']
  · simp only [sub_self, zero_div, zero_smul, add_zero]
    rw [ite_eq_left (by linarith [chordLen_pos]),
      show Real.pi + (Real.pi - α) = -α + 2 * Real.pi by ring, ← circlePoint_sub_two_pi']
    ring_nf


open MobilityMatters.Survey.EvacuationDisk Search1Cost in
/-- The queen's movement while no exit is known: to `C_π`, then `queenAfter`. -/
noncomputable def queenBase (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  if t ≤ 1 then t • circlePoint Real.pi else queenAfter (t - 1)

open MobilityMatters.Survey.EvacuationDisk in
/-- The servant's movement while no exit is known: to `C_π`, then clockwise. -/
noncomputable def servantBase (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  if t ≤ 1 then t • circlePoint Real.pi else circlePoint (Real.pi - (t - 1))

/-- The movement of robot `i` while no exit is known, when the queen is robot `q`. -/
noncomputable def base (q i : Fin 2) (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  if i = q then queenBase t else servantBase t

open MobilityMatters.Survey.EvacuationDisk in
/-- An angle in `[0, 2π]` of the exit. -/
noncomputable def ang (w : OneExit) : ℝ := Classical.choose (exists_angle w.exit)

open MobilityMatters.Survey.EvacuationDisk in
theorem ang_spec (w : OneExit) :
    0 ≤ ang w ∧ ang w ≤ 2 * Real.pi ∧ circlePoint (ang w) = w.exit.pos :=
  Classical.choose_spec (exists_angle w.exit)

open MobilityMatters.Survey.EvacuationDisk Search1Cost in
/-- The queen finds the exit (her arcs `[π, 2π - α]` and `[2π - α, 2π + β - α]`). -/
def queenFinds (w : OneExit) : Prop := Real.pi < ang w ∧ ang w ≤ 2 * Real.pi + β - α

open MobilityMatters.Survey.EvacuationDisk Search1Cost in
/-- The time at which the exit is found. -/
noncomputable def disc (w : OneExit) : ℝ :=
  if ang w ≤ Real.pi then 1 + (Real.pi - ang w)
  else if ang w ≤ 2 * Real.pi - α then 1 + (ang w - Real.pi)
  else if ang w ≤ 2 * Real.pi + β - α then
    1 + (Real.pi - α) + chordLen + (2 * Real.pi + β - α - ang w)
  else 1 + (3 * Real.pi - ang w)

/-- The other robot. -/
def other (q : Fin 2) : Fin 2 := if q = 0 then 1 else 0

theorem other_ne (q : Fin 2) : other q ≠ q := by
  unfold other; fin_cases q <;> simp

open Classical MobilityMatters.Survey.EvacuationDisk in
/-- The robot that finds the exit. -/
noncomputable def finder (q : Fin 2) (w : OneExit) : Fin 2 :=
  if queenFinds w then q else other q

open MobilityMatters.Survey.EvacuationDisk in
/-- Algorithm `SEARCH1(α, β)` with the queen at index `q`: the search, then, from the
discovery on, every robot walks straight to the exit (wireless). -/
noncomputable def path (q : Fin 2) (w : OneExit) (i : Fin 2) (t : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  if t ≤ disc w then base q i t
  else TwoWireless.travel (base q i (disc w)) w.exit.pos (t - disc w)

open MobilityMatters.Survey.EvacuationDisk Search1Cost in
theorem one_le_disc (w : OneExit) : 1 ≤ disc w := by
  have h := ang_spec w
  have := α_lt_pi; have := chordLen_pos; have := β_pos
  unfold disc
  split_ifs <;> linarith

theorem lip1_queenBase : Lip1 queenBase := by
  unfold queenBase
  apply lip1_concat lip1_radial (lip1_shift lip1_queenAfter 1)
  simp [Search1Cost.queenAfter, α_lt_pi.le, sub_nonneg]

theorem lip1_servantBase : Lip1 servantBase := by
  unfold servantBase
  apply lip1_concat lip1_radial
  · have := lip1_shift (lip1_arc Real.pi (-1) (by simp)) 1
    simpa [sub_eq_add_neg] using this
  · simp

theorem lip1_base (q i : Fin 2) : Lip1 (base q i) := by
  unfold base
  by_cases h : i = q
  · simpa [h] using lip1_queenBase
  · simpa [h] using lip1_servantBase

open MobilityMatters.Survey.EvacuationDisk MobilityMatters.Search in
theorem base_mem_unitDisk (q i : Fin 2) {t : ℝ} (ht : 0 ≤ t) : base q i t ∈ unitDisk := by
  have hrad : t ≤ 1 → t • circlePoint Real.pi ∈ unitDisk := by
    intro h1
    rw [unitDisk, Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg ht, ThreeSector.Motion.norm_circlePoint, mul_one]
    exact h1
  have hc : ∀ θ, circlePoint θ ∈ unitDisk := fun θ => by
    rw [unitDisk, Metric.mem_closedBall, dist_zero_right, ThreeSector.Motion.norm_circlePoint]
  unfold base
  split_ifs
  · unfold queenBase
    split_ifs with h1
    · exact hrad h1
    · unfold Search1Cost.queenAfter
      split_ifs with h2 h3
      · exact hc _
      · unfold unitDisk
        apply (convex_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1).add_smul_sub_mem (hc _) (hc _)
        have := chordLen_pos
        constructor
        · exact div_nonneg (by linarith) this.le
        · rw [div_le_one this]; linarith
      · exact hc _
  · unfold servantBase
    split_ifs with h1
    · exact hrad h1
    · exact hc _

open MobilityMatters.Survey.EvacuationDisk Search1Cost in
/-- The finder is at the exit at the discovery time. -/
theorem base_finder_disc (q : Fin 2) (w : OneExit) :
    base q (finder q w) (disc w) = w.exit.pos := by
  obtain ⟨ha0, ha1, hpos⟩ := ang_spec w
  have hαpi := α_lt_pi; have hc := chordLen_pos; have hβ := β_pos; have hβα := β_le_α
  rw [← hpos]
  unfold finder queenFinds base disc
  by_cases h1 : ang w ≤ Real.pi
  · have hnq : ¬ (Real.pi < ang w ∧ ang w ≤ 2 * Real.pi + β - α) := fun h => by linarith [h.1]
    rw [ite_eq_right hnq, ite_eq_right (other_ne q), ite_eq_left h1]
    unfold servantBase
    by_cases ht : 1 + (Real.pi - ang w) ≤ 1
    · have : ang w = Real.pi := by linarith
      rw [ite_eq_left ht, this]; simp
    · rw [ite_eq_right ht]; congr 1; ring
  · by_cases h2 : ang w ≤ 2 * Real.pi - α
    · have hq : Real.pi < ang w ∧ ang w ≤ 2 * Real.pi + β - α :=
        ⟨lt_of_not_ge h1, by linarith⟩
      rw [ite_eq_left hq, ite_eq_left rfl, ite_eq_right h1, ite_eq_left h2]
      unfold queenBase queenAfter
      rw [ite_eq_right (by linarith), ite_eq_left (by linarith)]
      congr 1; ring
    · by_cases h3 : ang w ≤ 2 * Real.pi + β - α
      · have hq : Real.pi < ang w ∧ ang w ≤ 2 * Real.pi + β - α := ⟨lt_of_not_ge h1, h3⟩
        rw [ite_eq_left hq, ite_eq_left rfl, ite_eq_right h1, ite_eq_right h2, ite_eq_left h3]
        unfold queenBase queenAfter
        rw [ite_eq_right (by linarith), ite_eq_right (by linarith)]
        rw [← circlePoint_sub_two_pi' (ang w)]
        by_cases h4 : 1 + (Real.pi - α) + chordLen + (2 * Real.pi + β - α - ang w) - 1 ≤
            Real.pi - α + chordLen
        · have he : ang w = 2 * Real.pi + β - α := by linarith
          rw [ite_eq_left h4, he]
          have : (1 + (Real.pi - α) + chordLen + (2 * Real.pi + β - α - (2 * Real.pi + β - α))
              - 1 - (Real.pi - α)) / chordLen = 1 := by
            rw [div_eq_one_iff_eq hc.ne']; ring
          rw [this, one_smul, add_sub_cancel]
          congr 1; ring
        · rw [ite_eq_right h4]; congr 1; ring
      · have hq : ¬ (Real.pi < ang w ∧ ang w ≤ 2 * Real.pi + β - α) := fun h => h3 h.2
        rw [ite_eq_right hq, ite_eq_right (other_ne q), ite_eq_right h1, ite_eq_right h2, ite_eq_right h3]
        unfold servantBase
        rw [ite_eq_right (by linarith [Real.pi_pos]), ← circlePoint_sub_two_pi' (ang w)]
        congr 1; ring


open MobilityMatters.Survey.EvacuationDisk in
theorem path_eq_base (q : Fin 2) (w : OneExit) (i : Fin 2) {t : ℝ} (ht : t ≤ disc w) :
    path q w i t = base q i t := by
  unfold path; rw [ite_eq_left ht]

open MobilityMatters.Survey.EvacuationDisk in
theorem path_discovery (q : Fin 2) (w : OneExit) :
    path q w (finder q w) (disc w) = w.exit.pos := by
  rw [path_eq_base q w _ le_rfl, base_finder_disc]

open MobilityMatters.Survey.EvacuationDisk MobilityMatters.Search in
theorem path_physical (q : Fin 2) : Physical (path q) OneExit.exits (fun _ _ => 1) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro w i
    rw [path_eq_base q w i (by linarith [one_le_disc w])]
    unfold base
    split_ifs
    · unfold queenBase; rw [ite_eq_left zero_le_one, zero_smul]
    · unfold servantBase; rw [ite_eq_left zero_le_one, zero_smul]
  · intro w i
    unfold path
    exact ThreeSector.Motion.speedBounded_concat (by linarith [one_le_disc w])
      (lip1_speedBounded (lip1_base q i))
      (TwoWireless.Motion.travel_shift_speedBounded _ _ _)
      (by simp only [sub_self, TwoWireless.Motion.travel_zero])
  · intro w i t ht
    unfold path
    split_ifs
    · exact base_mem_unitDisk q i ht
    · exact TwoWireless.Motion.travel_mem_unitDisk
        (base_mem_unitDisk q i (by linarith [one_le_disc w]))
        (TwoWireless.Motion.exit_mem_unitDisk w) _
  · intro w w' t hnot hnot' i s hst
    have before (v : OneExit) (hn : ∀ j, ¬ FoundExit (path q) OneExit.exits v j t) :
        t < disc v := by
      by_contra h
      exact hn (finder q v) ⟨disc v, by linarith [one_le_disc v], le_of_not_gt h,
        v.exit, by simp [OneExit.exits], path_discovery q v⟩
    rw [path_eq_base q w i (hst.trans (before w hnot).le),
      path_eq_base q w' i (hst.trans (before w' hnot').le)]

open MobilityMatters.Survey.EvacuationDisk Search1Cost in
theorem queenBase_one_add {s : ℝ} (hs : 0 ≤ s) : queenBase (1 + s) = queenAfter s := by
  unfold queenBase
  by_cases h : 1 + s ≤ 1
  · have : s = 0 := by linarith
    subst this
    rw [ite_eq_left h]
    unfold queenAfter
    rw [ite_eq_left (by linarith [α_lt_pi])]
    simp
  · rw [ite_eq_right h]; congr 1; ring

open MobilityMatters.Survey.EvacuationDisk in
theorem servantBase_one_add {s : ℝ} (hs : 0 ≤ s) :
    servantBase (1 + s) = circlePoint (Real.pi - s) := by
  unfold servantBase
  by_cases h : 1 + s ≤ 1
  · have : s = 0 := by linarith
    subst this
    rw [ite_eq_left h]; simp
  · rw [ite_eq_right h]; congr 1; ring

open MobilityMatters.Survey.EvacuationDisk Search1Cost in
/-- The queen's scheduled arrival at the exit is at most `bound`. -/
theorem arrival_le_bound (q : Fin 2) (w : OneExit) :
    disc w + dist (base q q (disc w)) w.exit.pos ≤ bound := by
  obtain ⟨ha0, ha1, -⟩ := ang_spec w
  have hαpi := α_lt_pi; have hc := chordLen_pos; have hβ := β_pos; have hβα := β_le_α
  have hqc := queen_cost
  have hf := base_finder_disc q w
  by_cases hq : queenFinds w
  · have hfq : finder q w = q := by unfold finder; exact ite_eq_left hq
    rw [hfq] at hf
    rw [hf, dist_self, add_zero]
    obtain ⟨hq1, hq2⟩ := hq
    unfold disc
    rw [ite_eq_right (by linarith)]
    split_ifs <;> linarith
  · have hfq : finder q w = other q := by unfold finder; exact ite_eq_right hq
    rw [hfq] at hf
    unfold base at hf ⊢
    rw [ite_eq_right (other_ne q)] at hf
    rw [ite_eq_left rfl]
    -- the servant found the exit at `1 + s`
    obtain ⟨s, hs0, hs1, hds⟩ : ∃ s, 0 ≤ s ∧ s ≤ Real.pi + α - β ∧ disc w = 1 + s := by
      unfold queenFinds at hq
      unfold disc
      by_cases h1 : ang w ≤ Real.pi
      · exact ⟨Real.pi - ang w, by linarith, by linarith, by rw [ite_eq_left h1]⟩
      · have h3 : ¬ ang w ≤ 2 * Real.pi + β - α := fun h => hq ⟨lt_of_not_ge h1, h⟩
        rw [ite_eq_right h1, ite_eq_right (by linarith), ite_eq_right h3]
        exact ⟨3 * Real.pi - ang w, by linarith, by linarith, rfl⟩
    rw [hds] at hf ⊢
    rw [servantBase_one_add hs0] at hf
    rw [queenBase_one_add hs0, ← hf]
    exact servant_cost s hs0 hs1

open MobilityMatters.Survey.EvacuationDisk in
theorem path_queen_at_bound (q : Fin 2) (w : OneExit) :
    path q w q Search1Cost.bound = w.exit.pos := by
  have harr := arrival_le_bound q w
  unfold path
  by_cases h : Search1Cost.bound ≤ disc w
  · have hd0 : dist (base q q (disc w)) w.exit.pos = 0 :=
      le_antisymm (by linarith) dist_nonneg
    have hb : Search1Cost.bound = disc w := le_antisymm h (by linarith [dist_nonneg (x := base q q (disc w)) (y := w.exit.pos)])
    rw [ite_eq_left h, hb]
    exact dist_eq_zero.mp hd0
  · rw [ite_eq_right h]
    exact TwoWireless.Motion.travel_eq_end _ _ (by linarith)


/-- The queen's index as a robot of the team of two (the instance's `queen`, shape, EF1). -/
def qOf (w : MobilityMatters.Assemble.Search.SearchInstance) : Fin 2 :=
  if w.queen = 0 then 0 else 1

open MobilityMatters.Survey.EvacuationDisk MobilityMatters.Assemble.Search in
/-- Algorithm `SEARCH1(α, β)` as a strategy of the search engine: it reads the queen's index. -/
noncomputable def strat : SearchStrategy where
  k := 2
  speed := fun _ => 1
  senders := ∅
  coins := fun _ => 0
  γ := fun w _ i t => path (qOf w) (OneExit.ofSearch w) i t
  T := Search1Cost.bound
  reports := fun w i t =>
    if path (qOf w) (OneExit.ofSearch w) i t = w.hidden then some w.hidden else none

open MobilityMatters.Assemble.Search in
/-- A priority instance meets the conditions of the ordinary wireless model. -/
theorem wellFormed_as_wireless {w : SearchInstance}
    (hw : Compose.WellFormed Models.parts_disk_priority_one w) :
    Compose.WellFormed Models.parts_disk_two_wireless w := by
  rcases hw with ⟨hk, he, hd, hq, ha, hf, hs, -⟩
  exact ⟨hk, he, hd, hq, ha, hf, trivial, fun h => nomatch h⟩

open MobilityMatters.Search MobilityMatters.Survey.EvacuationDisk MobilityMatters.Assemble.Search
  MobilityMatters.Assemble.Search.Assumptions in
theorem strat_admissible : Compose.Admissible Models.parts_disk_priority_one strat := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro w hw r i
    exact ((path_physical (qOf w)).1 (OneExit.ofSearch w) i).trans
      (wellFormed_disk_facts (wellFormed_as_wireless hw)).2.1.symm
  · intro w hw
    apply Compose.speedOk_of_unit (Or.inr rfl)
      (fun i => by
        show SpeedBounded 1 (fun t => path (qOf w) (OneExit.ofSearch w) i t)
        exact (path_physical (qOf w)).2.1 (OneExit.ofSearch w) i)
    intro _ i
    have h := hw.speedProfile
    change (∀ i, 0 < w.speeds i) ∧ ∀ i, w.speeds i = 1 at h
    rw [h.2 i]
  · intro w hw r i t ht
    rw [(wellFormed_disk_facts (wellFormed_as_wireless hw)).2.2.1]
    exact (path_physical (qOf w)).2.2.1 (OneExit.ofSearch w) i t ht
  · intro w w' hw hw' hshape r i s hne
    have hq : qOf w = qOf w' := by
      have : w.queen = w'.queen := hshape.2.2.2.2.2.2.1
      unfold qOf; rw [this]
    change path (qOf w) (OneExit.ofSearch w) i s ≠ path (qOf w') (OneExit.ofSearch w') i s at hne
    rw [← hq] at hne
    obtain ⟨j, t, ht0, ht1, hfound⟩ :=
      (path_physical (qOf w)).wirelessComm (OneExit.ofSearch w) (OneExit.ofSearch w') i s hne
    refine ⟨j, t, ht0, ht1, ?_⟩
    rcases hfound with hfound | hfound
    · refine Or.inl ⟨ht1, ?_⟩
      obtain ⟨s', hs0, hs1, e, he, hreach⟩ := hfound
      have hmem : e.pos = w.hidden := by
        have he' : e = ⟨w.hidden, hw.2.2.1.1⟩ := by
          have : e ∈ OneExit.exits (OneExit.ofSearch w) := he
          rw [(wellFormed_disk_facts (wellFormed_as_wireless hw)).2.2.2] at this
          simpa [OneExit.exits] using this
        exact congrArg Exit.pos he'
      exact ⟨s', hs0, hs1, hreach.trans hmem⟩
    · refine Or.inr ⟨ht1, ?_⟩
      obtain ⟨s', hs0, hs1, e, he, hreach⟩ := hfound
      have hmem : e.pos = w'.hidden := by
        have he' : e = ⟨w'.hidden, hw'.2.2.1.1⟩ := by
          have : e ∈ OneExit.exits (OneExit.ofSearch w') := he
          rw [(wellFormed_disk_facts (wellFormed_as_wireless hw')).2.2.2] at this
          simpa [OneExit.exits] using this
        exact congrArg Exit.pos he'
      have hq' : qOf w' = qOf w := hq.symm
      refine ⟨s', hs0, hs1, ?_⟩
      change path (qOf w') (OneExit.ofSearch w') j s' = w'.hidden
      rw [hq']
      exact hreach.trans hmem
  · intro w hw
    change NoFaults (fun i t => path (qOf w) (OneExit.ofSearch w) i t) w.hidden (strat.reports w)
    intro i
    exact reports_reliable (γ := fun i t => path (qOf w) (OneExit.ofSearch w) i t)
      (fun _ _ => rfl) i
  · intro _ w r r' i t
    rfl
  · intro h
    contradiction

/-- `SEARCH1(α, β)` as an algorithm of the generated model. -/
noncomputable def search1 : Models.model_disk_priority_one.Algo := ⟨strat, strat_admissible⟩

open MobilityMatters.Survey.EvacuationDisk MobilityMatters.Assemble.Search in
/-- The queen is at the exit at time `4.81855` on every instance. -/
theorem search1_solves (w : Models.model_disk_priority_one.World)
    (_hadm : Models.model_disk_priority_one.admits search1 w) :
    Models.model_disk_priority_one.Solves search1 w := by
  have hw := wellFormed_as_wireless w.property
  have hq : w.val.queen < 2 := by
    have := w.property.2.2.2.1
    have hk : w.val.k = 2 := w.property.1
    omega
  change ∃ (i : Fin 2) (t : ℝ), i.val = w.val.queen ∧ 0 ≤ t ∧ t ≤ Search1Cost.bound ∧
    ∃ e ∈ w.val.exits, path (qOf w.val) (OneExit.ofSearch w.val) i t = e
  have hqi : qOf w.val = ⟨w.val.queen, hq⟩ := by
    unfold qOf
    split_ifs with h
    · exact Fin.ext h.symm
    · exact Fin.ext (by simp; omega)
  refine ⟨⟨w.val.queen, hq⟩, Search1Cost.bound, rfl, by unfold Search1Cost.bound; norm_num,
    le_rfl, w.val.hidden, ?_, ?_⟩
  · rw [(wellFormed_disk_facts hw).1]
    exact Finset.mem_singleton_self _
  · rw [hqi, path_queen_at_bound, (wellFormed_disk_facts hw).2.2.2]


open MobilityMatters.Assemble.Search MobilityMatters.Assemble.Search.Compose in
/-- **[Czyzowicz2018GodSaveQueen] Theorem 3.1 (arXiv numbering)**: one algorithm of the
generated model of `disk_priority_one` evacuates the queen within `4.81855` on every instance. -/
theorem search1_upper :
    RClaim Models.model_disk_priority_one Bound.finite Bound.finite Bound.finite
      (RBound.atMost ((481855 : ℝ) / 100000)) := by
  refine ⟨search1, trivial, trivial, trivial, ?_,
    admits_instanceOf_one _ _ _ .disk (show 2 = 2 from rfl) (show 1 ≤ 2 by norm_num) rfl
      (disk_ok_instanceOf _ _) ⟨fun _ => one_pos, fun _ => rfl⟩ (fun h => nomatch h),
    search1_solves⟩
  intro w
  change strat.dist.expect (fun _ => strat.T) ≤ _
  rw [SearchDistribution.expect_const]
  exact le_rfl

end MobilityMatters.Survey.Evacuation.RowsDiskPriorityOne.Search1
