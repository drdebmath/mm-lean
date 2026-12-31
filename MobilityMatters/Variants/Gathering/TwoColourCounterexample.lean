module

public import MobilityMatters.Variants.Gathering.TwoColourSegment
public import MobilityMatters.Variants.Gathering.TwoColourSingletonPhase

@[expose] public section

/-!
# A fair SSYNC execution of the two-colour subroutine that never gathers

Source: Terai2023Gathering, Algorithm 1 (PDF p. 15) under the model of
Section 2 (SSYNC, fair, non-rigid with minimum move `δ`, full lights with the
two colours A and B, set view, local-unaware: a robot does not see the lights
of the other robots at its own position, footnote 4, PDF p. 9).

Lemma 12 (b) (PDF p. 18) claims that from an all-B configuration where the
robots at both endpoints are activated the configuration "eventually becomes
ABA" with the A robots not moving. It overlooks an inactive B robot left at an
endpoint, which the A robot at the same point cannot see. The execution below
is a fair SSYNC execution of the analytical step `globalStep 1` (minimum move
`δ = 1`), starts from three distinct collinear points with every light A
(Algorithm 1's input promise), and never gathers: robots 0 and 2 stand at
distinct points for ever.

| Source item | Lean declaration | Status |
|---|---|---|
| the start: three collinear A robots at 0, 1, 6 | `start`, `cfg_zero`, `start_injective` | PROVED |
| the configurations of the execution | `cfg` (via `c0`, ..., `c4`) | DEFINED |
| the fair SSYNC activation sets | `σ`, `σ_isSSync` | PROVED |
| the adversary's travel choices (non-rigid, `δ = 1`) | `τ` | DEFINED |
| each round is one step of Algorithm 1 | `step` (via `step0`, `step1`, `step2`, `step_odd`, `step_even`) | PROVED |
| the execution never gathers | `never_gathered`, `not_gathers` | PROVED |
| Lemma 12 (b), "eventually ABA with the A robots still" | refuted by `step_odd`/`step_even`: the B robot shuttles between the endpoints | REFUTED |

Reusable geometry: `pt` (the point `(x, 0)`), `dist_pt`, `pt_mem_segment`,
`midpoint_pt`, `stopPoint_reach`, `stopPoint_pt_third_zero`,
`stopPoint_pt_third_six`, `nearestEndpoint_eq_of_dist_lt`,
`nearestEndpoint_self`, `snapshotSupport_eq`.
-/

namespace MobilityMatters.Variants.Gathering.TwoColourProgram

open Classical
open MobilityMatters
open MobilityMatters.Plane
open MobilityMatters.Schedule
open MobilityMatters.Survey.Gathering

/-! ## Points of the x-axis -/

/-- The point `(x, 0)` of the plane. -/
noncomputable def pt (x : ℝ) : P := !₂[x, 0]

@[simp] theorem pt_apply_zero (x : ℝ) : pt x 0 = x := by simp [pt]

@[simp] theorem pt_apply_one (x : ℝ) : pt x 1 = 0 := by simp [pt]

/-- Distances on the x-axis are absolute differences. -/
theorem dist_pt (a b : ℝ) : dist (pt a) (pt b) = |a - b| := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp [Real.dist_eq, Real.sqrt_sq_eq_abs]

theorem pt_add (a b : ℝ) : pt a + pt b = pt (a + b) := by
  ext i; fin_cases i <;> simp [pt]

theorem pt_sub (a b : ℝ) : pt a - pt b = pt (a - b) := by
  ext i; fin_cases i <;> simp [pt]

theorem pt_smul (r a : ℝ) : r • pt a = pt (r * a) := by
  ext i; fin_cases i <;> simp [pt]

theorem pt_injective : Function.Injective pt := fun a b h => by
  simpa using congrArg (fun p : P => p 0) h

@[simp] theorem pt_inj {a b : ℝ} : pt a = pt b ↔ a = b :=
  pt_injective.eq_iff

/-- A point of the x-axis between two others lies on their segment. -/
theorem pt_mem_segment {a x b : ℝ} (hax : a ≤ x) (hxb : x ≤ b) :
    pt x ∈ segment ℝ (pt a) (pt b) := by
  rcases eq_or_lt_of_le (hax.trans hxb) with hab | hab
  · have hxa : x = a := le_antisymm (hab ▸ hxb) hax
    rw [hxa]
    exact left_mem_segment ℝ _ _
  · have hpos : 0 < b - a := sub_pos.mpr hab
    refine ⟨(b - x) / (b - a), (x - a) / (b - a), div_nonneg (by linarith) hpos.le,
      div_nonneg (by linarith) hpos.le, ?_, ?_⟩
    · field_simp
      ring
    · rw [pt_smul, pt_smul, pt_add]
      congr 1
      field_simp
      ring

/-- The midpoint of two points of the x-axis. -/
theorem midpoint_pt (a b : ℝ) : Plane.midpoint (pt a) (pt b) = pt ((a + b) / 2) := by
  rw [Plane.midpoint, pt_add, pt_smul]
  congr 1
  ring

/-! ## Non-rigid stopping points -/

/-- A travel fraction of at least `1` reaches the destination. -/
theorem stopPoint_reach (p D : P) {τ : ℝ} (hτ : 1 ≤ τ) (δ : ℝ) : stopPoint p D τ δ = D := by
  unfold stopPoint
  rw [dite_eq_left hτ]

/-- From `0` towards `3` with travel `1/3` and `δ = 1` the robot stops at `1`. -/
theorem stopPoint_pt_third_zero : stopPoint (pt 0) (pt 3) (1 / 3) 1 = pt 1 := by
  unfold stopPoint
  rw [dite_eq_right (by norm_num), dite_eq_left ⟨by norm_num, by rw [dist_pt]; norm_num⟩,
    pt_sub, pt_smul, pt_add]
  norm_num

/-- From `6` towards `3` with travel `1/3` and `δ = 1` the robot stops at `5`. -/
theorem stopPoint_pt_third_six : stopPoint (pt 6) (pt 3) (1 / 3) 1 = pt 5 := by
  unfold stopPoint
  rw [dite_eq_right (by norm_num), dite_eq_left ⟨by norm_num, by rw [dist_pt]; norm_num⟩,
    pt_sub, pt_smul, pt_add]
  norm_num

/-! ## The nearest endpoint on a segment -/

/-- On an onLDS set, the strictly nearer endpoint is the nearest endpoint,
whichever order the classical choice of the longest pair picks. -/
theorem nearestEndpoint_eq_of_dist_lt {s : Finset P} {p q : P} (hp : p ∈ s) (hq : q ∈ s)
    (hpq : p ≠ q) (hs : ∀ x ∈ s, x ∈ segment ℝ p q) (own : P)
    (h : dist own p < dist own q) : nearestEndpoint s own = p := by
  unfold nearestEndpoint
  rcases longestPair_endpoints hp hq hpq hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp only [h1, h2]
  · rw [ite_eq_left h.le]
  · rw [ite_eq_right (not_le.mpr h)]

/-- A robot at an endpoint of an onLDS set has that endpoint as nearest endpoint. -/
theorem nearestEndpoint_self {s : Finset P} {p q : P} (hp : p ∈ s) (hq : q ∈ s)
    (hpq : p ≠ q) (hs : ∀ x ∈ s, x ∈ segment ℝ p q) : nearestEndpoint s p = p :=
  nearestEndpoint_eq_of_dist_lt hp hq hpq hs p (by rw [dist_self]; exact dist_pos.mpr hpq)

/-! ## Local-unaware snapshots as finite sets -/

/-- The local-unaware snapshot support: the own position when the own light has
the colour, together with the colour's support at the other positions. -/
theorem snapshotSupport_eq {n : ℕ} (c : Config n) (i : Fin n) (col : Fin 2) :
    snapshotSupport c i col =
      if (c i).2 = col then insert (c i).1 ((support c col).erase (c i).1)
      else (support c col).erase (c i).1 := by
  ext x
  rw [mem_snapshotSupport_iff]
  by_cases h : (c i).2 = col
  · by_cases hx : x = (c i).1 <;> simp [h, hx]
  · simp [h, Finset.mem_erase]

theorem univ_fin3 : (Finset.univ : Finset (Fin 3)) = {0, 1, 2} := by
  ext i; fin_cases i <;> simp

/-- The occupied positions of a three-robot configuration. -/
theorem seen_eq (c : Config 3) :
    Finset.univ.image (fun j => (c j).1) = {(c 0).1, (c 1).1, (c 2).1} := by
  rw [univ_fin3]
  simp

/-- One round of `globalStep` for an active robot. -/
theorem globalStep_of_mem {n : ℕ} {δ : ℝ} {act : Set (Fin n)} {τ : Fin n → ℝ}
    {c : Config n} {i : Fin n} (h : i ∈ act) :
    globalStep δ act τ c i = (stopPoint (c i).1 (globalRule c i).2 (τ i) δ, (globalRule c i).1) := by
  simp [globalStep, h]

/-- One round of `globalStep` for an inactive robot. -/
theorem globalStep_of_not_mem {n : ℕ} {δ : ℝ} {act : Set (Fin n)} {τ : Fin n → ℝ}
    {c : Config n} {i : Fin n} (h : i ∉ act) : globalStep δ act τ c i = c i := by
  simp [globalStep, h]

/-- Extensionality for three robots, with the index in normal form. -/
theorem config3_ext {α : Type*} {f g : Fin 3 → α} (h0 : f 0 = g 0) (h1 : f 1 = g 1)
    (h2 : f 2 = g 2) : f = g := by
  funext i
  match i with
  | 0 => exact h0
  | 1 => exact h1
  | 2 => exact h2

/-! ## The execution -/

/-- Round 0: three A robots at `0`, `1`, `6`. -/
noncomputable def c0 : Config 3 := ![(pt 0, A), (pt 1, A), (pt 6, A)]
/-- Round 1: robot 1 has joined robot 0 at `0`; all A. -/
noncomputable def c1 : Config 3 := ![(pt 0, A), (pt 0, A), (pt 6, A)]
/-- Round 2: everybody turned B and moved one unit towards the midpoint `3`. -/
noncomputable def c2 : Config 3 := ![(pt 1, B), (pt 1, B), (pt 5, B)]
/-- Odd rounds `≥ 3`: the two endpoint robots turned A, robot 1 is B at `1`. -/
noncomputable def c3 : Config 3 := ![(pt 1, A), (pt 1, B), (pt 5, A)]
/-- Even rounds `≥ 4`: robot 1 is B at `5`. -/
noncomputable def c4 : Config 3 := ![(pt 1, A), (pt 5, B), (pt 5, A)]

/-- The start: three distinct collinear points, all A. -/
noncomputable def start : Fin 3 → P := ![pt 0, pt 1, pt 6]

/-- The configurations of the execution. -/
noncomputable def cfg : ℕ → Config 3 := fun t =>
  match t with
  | 0 => c0
  | 1 => c1
  | 2 => c2
  | n + 3 => if n % 2 = 0 then c3 else c4

/-- The active sets: `{1}`, everybody, `{0, 2}`, then `{1, 2}` at odd rounds and
`{0, 1}` at even rounds. -/
def σ : RoundSchedule (Fin 3) := fun t =>
  match t with
  | 0 => {1}
  | 1 => Set.univ
  | 2 => {0, 2}
  | n + 3 => if n % 2 = 0 then {1, 2} else {0, 1}

/-- The travel fractions: `1/3` at round 1, otherwise `1` (the destination). -/
noncomputable def τ : ℕ → Fin 3 → ℝ := fun t _ => if t = 1 then 1 / 3 else 1

theorem cfg_succ3 (n : ℕ) : cfg (n + 3) = if n % 2 = 0 then c3 else c4 := rfl

theorem σ_succ3 (n : ℕ) : σ (n + 3) = if n % 2 = 0 then {1, 2} else {0, 1} := rfl

theorem τ_succ3 (n : ℕ) : τ (n + 3) = fun _ => 1 := by
  funext i
  simp [τ]

/-- Round 0 is the start, with every light A. -/
theorem cfg_zero (i : Fin 3) : cfg 0 i = (start i, A) := by
  fin_cases i <;> rfl

/-- The three starting points are distinct. -/
theorem start_injective : Function.Injective start := by
  intro i j h
  fin_cases i <;> fin_cases j <;> first | rfl | norm_num [start] at h

/-! ## The supports -/

/-- Membership in the support of a three-robot configuration, robot by robot. -/
theorem mem_support3 (c : Config 3) (col : Fin 2) (x : P) :
    x ∈ support c col ↔
      ((c 0).2 = col ∧ (c 0).1 = x) ∨ ((c 1).2 = col ∧ (c 1).1 = x) ∨
        ((c 2).2 = col ∧ (c 2).1 = x) := by
  rw [mem_support_iff]
  constructor
  · rintro ⟨j, hj⟩
    match j with
    | 0 => exact Or.inl hj
    | 1 => exact Or.inr (Or.inl hj)
    | 2 => exact Or.inr (Or.inr hj)
  · rintro (h | h | h)
    exacts [⟨0, h⟩, ⟨1, h⟩, ⟨2, h⟩]

theorem support_c0_A : support c0 A = {pt 0, pt 1, pt 6} := by
  ext x; rw [mem_support3]; simp [c0, A, @eq_comm _ x]
theorem support_c0_B : support c0 B = ∅ := by
  ext x; rw [mem_support3]; simp [c0, A, B]
theorem support_c1_A : support c1 A = {pt 0, pt 6} := by
  ext x; rw [mem_support3]; simp [c1, A, @eq_comm _ x]
theorem support_c1_B : support c1 B = ∅ := by
  ext x; rw [mem_support3]; simp [c1, A, B]
theorem support_c2_A : support c2 A = ∅ := by
  ext x; rw [mem_support3]; simp [c2, A, B]
theorem support_c2_B : support c2 B = {pt 1, pt 5} := by
  ext x; rw [mem_support3]; simp [c2, B, @eq_comm _ x]
theorem support_c3_A : support c3 A = {pt 1, pt 5} := by
  ext x; rw [mem_support3]; simp [c3, A, B, @eq_comm _ x]
theorem support_c3_B : support c3 B = {pt 1} := by
  ext x; rw [mem_support3]; simp [c3, A, B, @eq_comm _ x]
theorem support_c4_A : support c4 A = {pt 5, pt 1} := by
  ext x; rw [mem_support3]; simp [c4, A, B, @eq_comm _ x, or_comm]
theorem support_c4_B : support c4 B = {pt 5} := by
  ext x; rw [mem_support3]; simp [c4, A, B, @eq_comm _ x]

/-- Every point of `{0, 1, 6}` lies on the segment `[0, 6]`. -/
theorem seg_016 : ∀ x ∈ ({pt 0, pt 1, pt 6} : Finset P), x ∈ segment ℝ (pt 0) (pt 6) := by
  intro x hx
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl <;> exact pt_mem_segment (by norm_num) (by norm_num)

theorem seg_06 : ∀ x ∈ ({pt 0, pt 6} : Finset P), x ∈ segment ℝ (pt 0) (pt 6) := by
  intro x hx
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl <;> exact pt_mem_segment (by norm_num) (by norm_num)

theorem seg_15 : ∀ x ∈ ({pt 1, pt 5} : Finset P), x ∈ segment ℝ (pt 1) (pt 5) := by
  intro x hx
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl <;> exact pt_mem_segment (by norm_num) (by norm_num)

theorem pt0_ne_pt6 : pt 0 ≠ pt 6 := by norm_num
theorem pt1_ne_pt5 : pt 1 ≠ pt 5 := by norm_num

theorem mem_016_0 : pt 0 ∈ ({pt 0, pt 1, pt 6} : Finset P) := by simp
theorem mem_016_6 : pt 6 ∈ ({pt 0, pt 1, pt 6} : Finset P) := by simp
theorem mem_06_0 : pt 0 ∈ ({pt 0, pt 6} : Finset P) := by simp
theorem mem_06_6 : pt 6 ∈ ({pt 0, pt 6} : Finset P) := by simp
theorem mem_15_1 : pt 1 ∈ ({pt 1, pt 5} : Finset P) := by simp
theorem mem_15_5 : pt 5 ∈ ({pt 1, pt 5} : Finset P) := by simp

theorem endpointSet_15 : endpointSet {pt 1, pt 5} = {pt 1, pt 5} :=
  endpointSet_eq mem_15_1 mem_15_5 pt1_ne_pt5 seg_15
theorem ldsMidpoint_15 : ldsMidpoint {pt 1, pt 5} = pt 3 := by
  rw [ldsMidpoint_eq mem_15_1 mem_15_5 pt1_ne_pt5 seg_15, midpoint_pt]
  norm_num
theorem ldsMidpoint_06 : ldsMidpoint {pt 0, pt 6} = pt 3 := by
  rw [ldsMidpoint_eq mem_06_0 mem_06_6 pt0_ne_pt6 seg_06, midpoint_pt]
  norm_num

/-! ## Round 0: robot 1 walks to the nearer endpoint `0` -/

/-- Robot 1 (A at `1`) sees A at `0`, `1`, `6`: three A positions, no B, so it
heads for the nearest endpoint `0` and keeps A (Algorithm 1, lines 5--7). -/
theorem rule_c0_1 : globalRule c0 1 = (A, pt 0) := by
  have h1 : c0 1 = (pt 1, A) := rfl
  have hseen : Finset.univ.image (fun j => (c0 j).1) = {pt 0, pt 1, pt 6} := by
    rw [seen_eq]; rfl
  have ha : snapshotSupport c0 1 A = {pt 0, pt 1, pt 6} := by
    rw [snapshotSupport_eq, support_c0_A, h1]
    simp
  have hb : snapshotSupport c0 1 B = ∅ := by
    rw [snapshotSupport_eq, support_c0_B, h1]
    simp [A, B]
  have hne : nearestEndpoint {pt 0, pt 1, pt 6} (pt 1) = pt 0 :=
    nearestEndpoint_eq_of_dist_lt mem_016_0 mem_016_6 pt0_ne_pt6 seg_016 (pt 1)
      (by rw [dist_pt, dist_pt]; norm_num)
  unfold globalRule
  rw [hseen, ha, hb, h1]
  simp [ruleCore, hne]

theorem step0 : globalStep 1 (σ 0) (τ 0) c0 = c1 := by
  refine config3_ext ?_ ?_ ?_
  · exact globalStep_of_not_mem (by simp [σ])
  · rw [globalStep_of_mem (by simp [σ]), rule_c0_1]
    show (stopPoint (pt 1) (pt 0) (τ 0 1) 1, A) = (pt 0, A)
    rw [stopPoint_reach _ _ (by simp [τ])]
  · exact globalStep_of_not_mem (by simp [σ])

/-! ## Round 1: all turn B and move a third of the way to the midpoint -/

/-- A robot of `c1` sees A at `0` and `6` only (a robot at `0` does not see the
other A at its own position): two A positions, no B, so it turns B and heads
for the midpoint `3` (Algorithm 1, line 4). -/
theorem rule_c1 (i : Fin 3) : globalRule c1 i = (B, pt 3) := by
  have hseen : Finset.univ.image (fun j => (c1 j).1) = {pt 0, pt 6} := by
    rw [seen_eq]
    show ({pt 0, pt 0, pt 6} : Finset P) = {pt 0, pt 6}
    simp
  have hb : snapshotSupport c1 i B = ∅ := by
    rw [snapshotSupport_eq, support_c1_B]
    fin_cases i <;> simp [c1, A, B]
  have ha : snapshotSupport c1 i A = {pt 0, pt 6} := by
    rw [snapshotSupport_eq, support_c1_A]
    fin_cases i <;> simp [c1]
  unfold globalRule
  rw [hseen, ha, hb]
  simp [ruleCore, ldsMidpoint_06]

theorem step1 : globalStep 1 (σ 1) (τ 1) c1 = c2 := by
  have hσ : σ 1 = Set.univ := rfl
  refine config3_ext ?_ ?_ ?_ <;> rw [globalStep_of_mem (hσ ▸ Set.mem_univ _), rule_c1]
  · show (stopPoint (pt 0) (pt 3) (τ 1 0) 1, B) = (pt 1, B)
    rw [show τ 1 0 = 1 / 3 from rfl, stopPoint_pt_third_zero]
  · show (stopPoint (pt 0) (pt 3) (τ 1 1) 1, B) = (pt 1, B)
    rw [show τ 1 1 = 1 / 3 from rfl, stopPoint_pt_third_zero]
  · show (stopPoint (pt 6) (pt 3) (τ 1 2) 1, B) = (pt 5, B)
    rw [show τ 1 2 = 1 / 3 from rfl, stopPoint_pt_third_six]

/-! ## Round 2: the endpoint robots turn A and stay -/

/-- Robot 0 (B at `1`) sees B only, and it stands at the nearest endpoint, so it
turns A and stays (Algorithm 1, lines 8--9). -/
theorem rule_c2_0 : globalRule c2 0 = (A, pt 1) := by
  have h0 : c2 0 = (pt 1, B) := rfl
  have hseen : Finset.univ.image (fun j => (c2 j).1) = {pt 1, pt 5} := by
    rw [seen_eq]
    show ({pt 1, pt 1, pt 5} : Finset P) = {pt 1, pt 5}
    simp
  have ha : snapshotSupport c2 0 A = ∅ := by
    rw [snapshotSupport_eq, support_c2_A, h0]
    simp [A, B]
  have hb : snapshotSupport c2 0 B = {pt 1, pt 5} := by
    rw [snapshotSupport_eq, support_c2_B, h0]
    simp
  have hne : nearestEndpoint {pt 1, pt 5} (pt 1) = pt 1 :=
    nearestEndpoint_self mem_15_1 mem_15_5 pt1_ne_pt5 seg_15
  unfold globalRule
  rw [hseen, ha, hb, h0]
  simp [ruleCore, hne]

/-- Robot 2 (B at `5`): the same, at the other endpoint. -/
theorem rule_c2_2 : globalRule c2 2 = (A, pt 5) := by
  have h2 : c2 2 = (pt 5, B) := rfl
  have hseen : Finset.univ.image (fun j => (c2 j).1) = {pt 1, pt 5} := by
    rw [seen_eq]
    show ({pt 1, pt 1, pt 5} : Finset P) = {pt 1, pt 5}
    simp
  have ha : snapshotSupport c2 2 A = ∅ := by
    rw [snapshotSupport_eq, support_c2_A, h2]
    simp [A, B]
  have hb : snapshotSupport c2 2 B = {pt 1, pt 5} := by
    rw [snapshotSupport_eq, support_c2_B, h2]
    simp
  have hne : nearestEndpoint {pt 1, pt 5} (pt 5) = pt 5 :=
    nearestEndpoint_self mem_15_5 mem_15_1 pt1_ne_pt5.symm
      (fun x hx => by rw [segment_symm]; exact seg_15 x hx)
  unfold globalRule
  rw [hseen, ha, hb, h2]
  simp [ruleCore, hne]

theorem step2 : globalStep 1 (σ 2) (τ 2) c2 = c3 := by
  refine config3_ext ?_ ?_ ?_
  · rw [globalStep_of_mem (by simp [σ]), rule_c2_0]
    show (stopPoint (pt 1) (pt 1) (τ 2 0) 1, A) = (pt 1, A)
    rw [stopPoint_self]
  · exact globalStep_of_not_mem (by simp [σ])
  · rw [globalStep_of_mem (by simp [σ]), rule_c2_2]
    show (stopPoint (pt 5) (pt 5) (τ 2 2) 1, A) = (pt 5, A)
    rw [stopPoint_self]

/-! ## Odd rounds: the B robot walks from `1` to `5`, the A robots stay -/

/-- Robot 1 (B at `1`; the A of robot 0 at the same point is invisible) sees
exactly one A position, `5`, so it keeps B and heads there (line 18). -/
theorem rule_c3_1 : globalRule c3 1 = (B, pt 5) := by
  have h1 : c3 1 = (pt 1, B) := rfl
  have ha : snapshotSupport c3 1 A = {pt 5} := by
    rw [snapshotSupport_eq, support_c3_A, h1]
    simp [A, B]
  have hb : snapshotSupport c3 1 B = {pt 1} := by
    rw [snapshotSupport_eq, support_c3_B, h1]
    simp
  unfold globalRule
  rw [ha, hb, h1]
  simp only
  rw [ruleCore_mixed_singleton _ _ _ _ _ (Finset.singleton_nonempty _)]
  simp [A, B]

/-- Robot 2 (A at `5`) sees A at `5` and `1` and B at `1`: the A positions are
the endpoints but the B position is not the midpoint, so it stays A at `5`
(the implicit stay of lines 12--16). -/
theorem rule_c3_2 : globalRule c3 2 = (A, pt 5) := by
  have h2 : c3 2 = (pt 5, A) := rfl
  have hseen : Finset.univ.image (fun j => (c3 j).1) = {pt 1, pt 5} := by
    rw [seen_eq]
    show ({pt 1, pt 1, pt 5} : Finset P) = {pt 1, pt 5}
    simp
  have ha : snapshotSupport c3 2 A = {pt 1, pt 5} := by
    rw [snapshotSupport_eq, support_c3_A, h2]
    simp
  have hb : snapshotSupport c3 2 B = {pt 1} := by
    rw [snapshotSupport_eq, support_c3_B, h2]
    simp [A, B]
  unfold globalRule
  rw [hseen, ha, hb, h2]
  simp [ruleCore, ldsMidpoint_15]

theorem step_odd : globalStep 1 {1, 2} (fun _ => 1) c3 = c4 := by
  refine config3_ext ?_ ?_ ?_
  · exact globalStep_of_not_mem (by simp)
  · rw [globalStep_of_mem (by simp), rule_c3_1]
    show (stopPoint (pt 1) (pt 5) 1 1, B) = (pt 5, B)
    rw [stopPoint_reach _ _ le_rfl]
  · rw [globalStep_of_mem (by simp), rule_c3_2]
    show (stopPoint (pt 5) (pt 5) 1 1, A) = (pt 5, A)
    rw [stopPoint_self]

/-! ## Even rounds: the B robot walks back from `5` to `1` -/

/-- Robot 1 (B at `5`; the A of robot 2 at the same point is invisible) sees
exactly one A position, `1`, so it keeps B and heads there (line 18). -/
theorem rule_c4_1 : globalRule c4 1 = (B, pt 1) := by
  have h1 : c4 1 = (pt 5, B) := rfl
  have ha : snapshotSupport c4 1 A = {pt 1} := by
    rw [snapshotSupport_eq, support_c4_A, h1]
    simp [A, B]
  have hb : snapshotSupport c4 1 B = {pt 5} := by
    rw [snapshotSupport_eq, support_c4_B, h1]
    simp
  unfold globalRule
  rw [ha, hb, h1]
  simp only
  rw [ruleCore_mixed_singleton _ _ _ _ _ (Finset.singleton_nonempty _)]
  simp [A, B]

/-- Robot 0 (A at `1`) sees A at `1` and `5` and B at `5`: again the B position
is not the midpoint, so it stays A at `1`. -/
theorem rule_c4_0 : globalRule c4 0 = (A, pt 1) := by
  have h0 : c4 0 = (pt 1, A) := rfl
  have hseen : Finset.univ.image (fun j => (c4 j).1) = {pt 1, pt 5} := by
    rw [seen_eq]
    show ({pt 1, pt 5, pt 5} : Finset P) = {pt 1, pt 5}
    simp
  have ha : snapshotSupport c4 0 A = {pt 5, pt 1} := by
    rw [snapshotSupport_eq, support_c4_A, h0]
    simp
  have hb : snapshotSupport c4 0 B = {pt 5} := by
    rw [snapshotSupport_eq, support_c4_B, h0]
    simp [A, B]
  unfold globalRule
  rw [hseen, ha, hb, h0]
  simp [ruleCore, ldsMidpoint_15]

theorem step_even : globalStep 1 {0, 1} (fun _ => 1) c4 = c3 := by
  refine config3_ext ?_ ?_ ?_
  · rw [globalStep_of_mem (by simp), rule_c4_0]
    show (stopPoint (pt 1) (pt 1) 1 1, A) = (pt 1, A)
    rw [stopPoint_self]
  · rw [globalStep_of_mem (by simp), rule_c4_1]
    show (stopPoint (pt 5) (pt 1) 1 1, B) = (pt 1, B)
    rw [stopPoint_reach _ _ le_rfl]
  · exact globalStep_of_not_mem (by simp)

/-! ## The deliverables -/

/-- Every round of the execution is one step of Algorithm 1 under the
non-rigid SSYNC step `globalStep` with minimum move `1`. -/
theorem step (t : ℕ) : cfg (t + 1) = globalStep 1 (σ t) (τ t) (cfg t) := by
  match t with
  | 0 => exact step0.symm
  | 1 => exact step1.symm
  | 2 => exact step2.symm
  | n + 3 =>
    rw [show n + 3 + 1 = (n + 1) + 3 by omega, cfg_succ3, cfg_succ3, σ_succ3, τ_succ3]
    rcases Nat.mod_two_eq_zero_or_one n with h | h
    · have h' : ¬ (n + 1) % 2 = 0 := by omega
      rw [ite_eq_left h, ite_eq_left h, ite_eq_right h']
      exact step_odd.symm
    · have h0 : ¬ n % 2 = 0 := by omega
      have h' : (n + 1) % 2 = 0 := by omega
      rw [ite_eq_right h0, ite_eq_right h0, ite_eq_left h']
      exact step_even.symm

/-- The schedule is SSYNC: every round activates somebody, and every robot is
activated infinitely often (robot 0 at every even round `≥ 4`, robot 1 at every
round `≥ 3`, robot 2 at every odd round `≥ 3`). -/
theorem σ_isSSync : Schedule.IsSSync σ := by
  refine ⟨fun t => ?_, fun a t => ?_⟩
  · match t with
    | 0 => exact ⟨1, Set.mem_singleton 1⟩
    | 1 => exact Set.univ_nonempty
    | 2 => exact ⟨0, Set.mem_insert 0 _⟩
    | n + 3 =>
      rw [σ_succ3]
      split_ifs
      · exact ⟨1, Set.mem_insert 1 _⟩
      · exact ⟨0, Set.mem_insert 0 _⟩
  · fin_cases a
    · refine ⟨2 * t + 1 + 3, by omega, ?_⟩
      rw [σ_succ3, ite_eq_right (show ¬ (2 * t + 1) % 2 = 0 by omega)]
      exact Set.mem_insert 0 _
    · refine ⟨t + 3, by omega, ?_⟩
      rw [σ_succ3]
      split_ifs
      · exact Set.mem_insert 1 _
      · exact Set.mem_insert_of_mem 0 (Set.mem_singleton 1)
    · refine ⟨2 * t + 3, by omega, ?_⟩
      rw [σ_succ3, ite_eq_left (show (2 * t) % 2 = 0 by omega)]
      exact Set.mem_insert_of_mem 1 (Set.mem_singleton 2)

/-- Robots 0 and 2 never stand at the same point. -/
theorem never_gathered (t : ℕ) : (cfg t 0).1 ≠ (cfg t 2).1 := by
  match t with
  | 0 => exact pt0_ne_pt6
  | 1 => exact pt0_ne_pt6
  | 2 => exact pt1_ne_pt5
  | n + 3 =>
    rw [cfg_succ3]
    split_ifs
    · exact pt1_ne_pt5
    · exact pt1_ne_pt5

/-- The execution does not gather: the goal `Gathers` of the survey's family
fails for its positions. -/
theorem not_gathers : ¬ Gathers (fun t i => (cfg t i).1) := by
  rintro ⟨T, p, h⟩
  exact never_gathered T ((h T le_rfl 0).trans (h T le_rfl 2).symm)

end MobilityMatters.Variants.Gathering.TwoColourProgram
