module

public import MobilityMatters.Formalization.Bound.Gathering.DefectedAdversarialOneAxis
public import MobilityMatters.Survey.Gathering.DefectedAdversarialView
public import MobilityMatters.Assemble.Plane.ComposeAdmissible
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Order.MonotoneConvergence

@[expose] public section

/-!
# Gathering, variant `defected_adversarial_one_axis`: the two rows (hub task 6379)

Source: [Shukla2026Gathering] (arXiv 2603.05788 v1, a preprint), Theorem 6.1, p. 16: "In the
adversarial (N, K) defected view model (N ≥ 3), Algorithm 2 solves gathering for asynchronous robots
without multiplicity detection, provided they have agreement on the vertical axis of the local
coordinate system."

| source | Lean name | status |
|---|---|---|
| Theorem 6.1 (p. 16) as the survey row: some program without colours gathers every team of at least three robots, for every `K` with `1 ≤ K i ≤ n - 2` | `obligation_Shukla2026Gathering_defected_adversarial_one_axis_0` | PROVED, by the program `prog` below, which is **not** the paper's Algorithm 2 |
| survey optimality "colours tight, no colours" | `obligation_optimal_colours_defected_adversarial_one_axis` | PROVED (the lower half `0 ≤ coloursAt` is trivial) |
| Algorithm 2 (pp. 14-15) and Lemmas 6.1-6.3 | none | NOT STATED: the row asks for a program, and `prog` is simpler |

* **Program** (`joinDest`). Read a point `(x, y)` in the coordinates `y + x` and `y - x` (`crd`). A
  robot goes to the *join* of the points it sees, its own included: the point whose two coordinates
  are the largest ones seen. It is the apex of the smallest right-angled triangle with a horizontal
  base that covers these points; Algorithm 2 uses the apex of an equilateral triangle, and lets
  robots wait. A frame with the common North scales and shifts the two coordinates, and exchanges
  them when it is reflected (`crd_toLocal`), so the join does not depend on the frame.
* **Runs** (`JRun`). An event run is read as positions `p` and targets `q`. The two coordinates of
  every position and target never decrease and stay bounded, whatever the adversary shows, also for
  stale Looks, interrupted moves and robots seen while they move.
* **Finite time** (`JRun.gathers`). The positions converge, so from some time on every move ends at
  the computed join (`late_look`). Let `G` be the robots whose limit is a lowest one, `L`. From some
  time on a robot of `G` sees robots of `G` only. The robots of `G` that never attain a coordinate
  of `L` then see only each other, so their largest value stays below that of `L`, a contradiction
  (`attains`). So the robots of `G` stand at `L`; if there were another robot, a robot of `G` would
  have to see a position different from its own, hence a robot outside `G`.

**Declared deviations.** Those of the model (`DefectedAdversarialOneAxisModel.lean`): the own
position is not one of the `K` (D8), the frames are chosen again at every activation, delta = 1 with
a variable unit, robots may start at the same point. No time bound is proved (the row asks for
finite time; the source proves none).
-/

namespace MobilityMatters.Survey.Gathering.Rows.DefectedAdversarialOneAxis

open MobilityMatters MobilityMatters.Formalization MobilityMatters.Survey.Gathering.Models
open MobilityMatters.Assemble.Plane MobilityMatters.Assemble.PlaneEvents
open MobilityMatters.Plane Filter

noncomputable section

/-! ## The two coordinates and the join -/

/-- The two **cone coordinates** of a point: `y + x` and `y - x`. -/
def crd (c : Bool) (p : P) : ℝ := if c then p 1 + p 0 else p 1 - p 0

theorem crd_ext {p q : P} (h : ∀ c, crd c p = crd c q) : p = q := by
  have h1 := h true
  have h2 := h false
  simp only [crd, ite_true, Bool.false_eq_true, ite_false] at h1 h2
  ext i
  fin_cases i
  · show p 0 = q 0
    linarith
  · show p 1 = q 1
    linarith

/-- Along a segment towards a larger value, a coordinate stays between the values of the ends. -/
theorem crd_segment {c : Bool} {p d x : P} (hx : x ∈ segment ℝ p d) (h : crd c p ≤ crd c d) :
    crd c p ≤ crd c x ∧ crd c x ≤ crd c d := by
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hx
  have e : crd c (a • p + b • d) = a * crd c p + b * crd c d := by
    cases c <;> simp [crd] <;> ring
  have ha' : a = 1 - b := by linarith
  rw [e, ha']
  constructor <;> nlinarith

/-- Two points whose coordinates differ by less than `1/2` are at distance less than `1`. -/
theorem dist_lt_one {p y : P} (h : ∀ c, |crd c y - crd c p| < 1 / 2) : dist p y < 1 := by
  have h1 := abs_lt.mp (h true)
  have h2 := abs_lt.mp (h false)
  simp only [crd, ite_true, Bool.false_eq_true, ite_false] at h1 h2
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]
  rw [Real.sqrt_lt' one_pos]
  have h3 : |p 0 - y 0| < 1 / 2 := abs_lt.mpr ⟨by linarith, by linarith⟩
  have h4 : |p 1 - y 1| < 1 / 2 := abs_lt.mpr ⟨by linarith, by linarith⟩
  have h5 : (p 0 - y 0) ^ 2 < (1 / 2) ^ 2 := sq_lt_sq' (abs_lt.mp h3).1 (abs_lt.mp h3).2
  have h6 : (p 1 - y 1) ^ 2 < (1 / 2) ^ 2 := sq_lt_sq' (abs_lt.mp h4).1 (abs_lt.mp h4).2
  linarith

/-- `d` is the **join** of the points of `S`: each coordinate of `d` is the largest one in `S`. -/
def IsJoin (S : Finset P) (d : P) : Prop :=
  ∀ c, (∀ x ∈ S, crd c x ≤ crd c d) ∧ ∃ x ∈ S, crd c x = crd c d

theorem exists_isJoin {S : Finset P} (hS : S.Nonempty) : ∃ d, IsJoin S d := by
  obtain ⟨u, hu, hu'⟩ := S.exists_max_image (crd true) hS
  obtain ⟨v, hv, hv'⟩ := S.exists_max_image (crd false) hS
  let d : P := !₂[(crd true u - crd false v) / 2, (crd true u + crd false v) / 2]
  have h1 : crd true d = crd true u := by
    show d 1 + d 0 = _
    simp only [d, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have h2 : crd false d = crd false v := by
    show d 1 - d 0 = _
    simp only [d, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  refine ⟨d, fun c => ?_⟩
  cases c
  · rw [h2]; exact ⟨hv', v, hv, rfl⟩
  · rw [h1]; exact ⟨hu', u, hu, rfl⟩

open Classical in
/-- The **destination**: the join of the points seen. -/
def joinDest (S : Finset P) : P := if h : ∃ d, IsJoin S d then Classical.choose h else 0

theorem joinDest_spec {S : Finset P} (hS : S.Nonempty) : IsJoin S (joinDest S) := by
  unfold joinDest
  rw [dite_eq_left (exists_isJoin hS)]
  exact Classical.choose_spec (exists_isJoin hS)

/-- A frame with the common North scales and shifts the two coordinates, and exchanges them when it
is reflected. -/
theorem crd_toLocal (F : Frame) (h01 : F.R 0 1 = 0) (h11 : F.R 1 1 = 1) (c : Bool) :
    ∃ c' : Bool, ∃ e : ℝ, ∀ p, crd c' (F.toLocal p) = F.scale * crd c p + e := by
  have hO := F.orthogonal
  have e01 := congrFun (congrFun hO 0) 1
  have e00 := congrFun (congrFun hO 0) 0
  simp [Matrix.mul_apply, Fin.sum_univ_two, h01, h11] at e01 e00
  have hy : ∀ p : P, F.toLocal p 1 = F.scale * (p 1 - F.origin 1) := by
    intro p
    change F.scale * (F.R.mulVec (fun i => p i - F.origin i)) 1 = _
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, e01, h11]
  have hx : ∀ p : P, F.toLocal p 0 = F.scale * (F.R 0 0 * (p 0 - F.origin 0)) := by
    intro p
    change F.scale * (F.R.mulVec (fun i => p i - F.origin i)) 0 = _
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h01]
  have hs : F.R 0 0 = 1 ∨ F.R 0 0 = -1 :=
    mul_self_eq_one_iff.mp (by simpa [e01] using e00)
  rcases hs with hs | hs
  · refine ⟨c, -(F.scale * crd c F.origin), fun p => ?_⟩
    cases c <;> simp only [crd, ite_true, Bool.false_eq_true, ite_false, hx, hy, hs] <;> ring
  · refine ⟨!c, -(F.scale * crd c F.origin), fun p => ?_⟩
    cases c <;> simp only [crd, Bool.not_true, Bool.not_false, ite_true, Bool.false_eq_true,
      ite_false, hx, hy, hs] <;> ring

/-- The join computed in a frame with the common North is the join of the global points. -/
theorem isJoin_toGlobal (F : Frame) (h01 : F.R 0 1 = 0) (h11 : F.R 1 1 = 1) {S : Finset P}
    (hS : S.Nonempty) : IsJoin S (F.toGlobal (joinDest (S.image F.toLocal))) := by
  have h := joinDest_spec (hS.image F.toLocal)
  generalize joinDest (S.image F.toLocal) = d at h
  intro c
  obtain ⟨c', e, hc⟩ := crd_toLocal F h01 h11 c
  have hd : crd c' d = F.scale * crd c (F.toGlobal d) + e := by
    rw [← hc, F.toLocal_toGlobal]
  obtain ⟨h1, x, hx, hxd⟩ := h c'
  constructor
  · intro x hx
    have := h1 _ (Finset.mem_image_of_mem F.toLocal hx)
    rw [hc, hd] at this
    exact le_of_mul_le_mul_left (by linarith) F.scale_pos
  · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    refine ⟨y, hy, ?_⟩
    rw [hc, hd] at hxd
    exact mul_left_cancel₀ F.scale_pos.ne' (by linarith)

/-! ## Runs as positions and targets -/

variable {k : ℕ}

/-- **What robot `i` at the configuration `c` aims at when it sees the robots of `J`**: the point
`d` is the join of its own position and theirs. -/
def Aims (c : Fin k → P) (i : Fin k) (J : Fin k → Prop) (d : P) : Prop :=
  ∀ a, crd a (c i) ≤ crd a d ∧ (∀ j, J j → crd a (c j) ≤ crd a d) ∧
    ∃ j, (j = i ∨ J j) ∧ crd a (c j) = crd a d

/-- The robots of `J` show robot `i` a position different from its own, if there is one. -/
def Shows (c : Fin k → P) (i : Fin k) (J : Fin k → Prop) : Prop :=
  (∃ j, c j ≠ c i) → ∃ j, J j ∧ c j ≠ c i

/-- **A Look of robot `i` at time `t`**, read on positions `p` and targets `q`: the robot had reached
its target; its new target lies on the segment to the join `d` of what it sees, and is `d` or at
distance at least 1; nothing else changes. -/
def LookAt (p q : ℕ → Fin k → P) (t : ℕ) (i : Fin k) : Prop :=
  q t i = p t i ∧
    (∃ J d, Aims (p t) i J d ∧ Shows (p t) i J ∧ q (t + 1) i ∈ segment ℝ (p t i) d ∧
      (q (t + 1) i = d ∨ 1 ≤ dist (p t i) (q (t + 1) i))) ∧
    (∀ j, j ≠ i → q (t + 1) j = q t j) ∧ p (t + 1) = p t

/-- **Fair runs of the program in global coordinates.** -/
structure JRun (p q : ℕ → Fin k → P) : Prop where
  /-- every robot waits at the start -/
  init : q 0 = p 0
  /-- a step is a Look of one robot, or moves robots towards their targets -/
  step : ∀ t, (∃ i, LookAt p q t i) ∨
    (q (t + 1) = q t ∧ ∀ i, p (t + 1) i ∈ segment ℝ (p t i) (q t i))
  /-- every target is reached -/
  reach : ∀ t i, ∃ u ≥ t, p u i = q t i
  /-- every robot looks again and again -/
  look : ∀ t i, ∃ u ≥ t, LookAt p q u i

namespace JRun

variable {p q : ℕ → Fin k → P}

theorem pos_le_target (h : JRun p q) (a : Bool) : ∀ t i, crd a (p t i) ≤ crd a (q t i) := by
  intro t
  induction t with
  | zero => intro i; rw [h.init]
  | succ t ih =>
    intro i
    rcases h.step t with ⟨j, _, ⟨J, d, hd, _, hs, _⟩, ho, hp⟩ | ⟨hq, hp⟩
    · rw [hp]
      by_cases hij : i = j
      · subst hij; exact (crd_segment hs (hd a).1).1
      · rw [ho i hij]; exact ih i
    · rw [hq]; exact (crd_segment (hp i) (ih i)).2

theorem mono (h : JRun p q) (a : Bool) (i : Fin k) : Monotone fun t => crd a (p t i) := by
  refine monotone_nat_of_le_succ fun t => ?_
  rcases h.step t with ⟨j, _, _, _, hp⟩ | ⟨_, hp⟩
  · rw [hp]
  · exact (crd_segment (hp i) (h.pos_le_target a t i)).1

theorem bounded (h : JRun p q) (a : Bool) : ∃ B, ∀ t i, crd a (q t i) ≤ B := by
  obtain ⟨B, hB⟩ := (Set.finite_range fun i => crd a (q 0 i)).bddAbove
  refine ⟨B, fun t => ?_⟩
  induction t with
  | zero => exact fun i => hB ⟨i, rfl⟩
  | succ t ih =>
    intro i
    rcases h.step t with ⟨j, _, ⟨J, d, hd, _, hs, _⟩, ho, _⟩ | ⟨hq, _⟩
    · by_cases hij : i = j
      · subst hij
        obtain ⟨h1, _, m, _, hm⟩ := hd a
        exact (crd_segment hs h1).2.trans
          (hm ▸ (h.pos_le_target a t m).trans (ih m))
      · rw [ho i hij]; exact ih i
    · rw [hq]; exact ih i

/-- The limit of a coordinate of a robot. -/
def lim (p : ℕ → Fin k → P) (a : Bool) (i : Fin k) : ℝ := ⨆ t, crd a (p t i)

theorem le_lim (h : JRun p q) (a : Bool) (t : ℕ) (i : Fin k) : crd a (p t i) ≤ lim p a i := by
  obtain ⟨B, hB⟩ := h.bounded a
  exact le_ciSup (f := fun t => crd a (p t i))
    ⟨B, by rintro _ ⟨t, rfl⟩; exact (h.pos_le_target a t i).trans (hB t i)⟩ t

theorem target_le_lim (h : JRun p q) (a : Bool) (t : ℕ) (i : Fin k) :
    crd a (q t i) ≤ lim p a i := by
  obtain ⟨u, _, hu⟩ := h.reach t i
  rw [← hu]; exact h.le_lim a u i

theorem eventually_gt (h : JRun p q) (a : Bool) (i : Fin k) {y : ℝ} (hy : y < lim p a i) :
    ∀ᶠ t in atTop, y < crd a (p t i) := by
  obtain ⟨T, hT⟩ := exists_lt_of_lt_ciSup hy
  exact eventually_atTop.mpr ⟨T, fun t ht => hT.trans_le (h.mono a i ht)⟩

/-- **From some time on every move ends at the computed join.** -/
theorem late_look (h : JRun p q) : ∀ᶠ t in atTop, ∀ i, LookAt p q t i →
    ∃ J, Aims (p t) i J (q (t + 1) i) ∧ Shows (p t) i J := by
  have h1 : ∀ᶠ t in atTop, ∀ i, ∀ a, lim p a i - 1 / 2 < crd a (p t i) :=
    eventually_all.mpr fun i => eventually_all.mpr fun a =>
      h.eventually_gt a i (by linarith)
  filter_upwards [h1] with t ht i hl
  obtain ⟨_, ⟨J, d, hd, hS, hs, hor⟩, _, _⟩ := hl
  refine ⟨J, ?_, hS⟩
  rcases hor with he | hfar
  · rw [he]; exact hd
  · refine absurd (dist_lt_one fun a => ?_) (not_lt.mpr hfar)
    have h2 := h.target_le_lim a (t + 1) i
    have h3 := (crd_segment hs (hd a).1).1
    have h4 := ht i a
    exact abs_lt.mpr ⟨by linarith, by linarith⟩

/-- **Every robot with a lowest limit attains it, coordinate by coordinate.** -/
theorem attains (h : JRun p q) {U : Bool → ℝ}
    (hlow : ∀ j, (∃ a, lim p a j ≠ U a) → ∃ a, U a < lim p a j) (a : Bool) (i : Fin k)
    (hi : ∀ a, lim p a i = U a) : ∃ t, crd a (p t i) = U a := by
  classical
  by_contra hno
  push Not at hno
  let H : Finset (Fin k) := Finset.univ.filter fun j =>
    (∀ a, lim p a j = U a) ∧ ∀ t, crd a (p t j) ≠ U a
  have hH : ∀ j, j ∈ H ↔ (∀ a, lim p a j = U a) ∧ ∀ t, crd a (p t j) ≠ U a := by
    intro j; simp [H]
  have e1 : ∀ᶠ t in atTop, ∀ j, (∃ a, lim p a j ≠ U a) → ∃ a, U a < crd a (p t j) := by
    refine eventually_all.mpr fun j => ?_
    by_cases hj : ∃ a, lim p a j ≠ U a
    · obtain ⟨b, hb⟩ := hlow j hj
      filter_upwards [h.eventually_gt b j hb] with t ht _ using ⟨b, ht⟩
    · exact Eventually.of_forall fun t h' => absurd h' hj
  have e2 : ∀ᶠ t in atTop, ∀ j, (∀ a, lim p a j = U a) → j ∉ H → crd a (p t j) = U a := by
    refine eventually_all.mpr fun j => ?_
    by_cases hj : (∀ a, lim p a j = U a) ∧ j ∉ H
    · obtain ⟨hj1, hj2⟩ := hj
      have : ∃ T, crd a (p T j) = U a := by
        by_contra hc
        push Not at hc
        exact hj2 ((hH j).mpr ⟨hj1, hc⟩)
      obtain ⟨T, hT⟩ := this
      filter_upwards [eventually_ge_atTop T] with t ht _ _
      exact le_antisymm (hj1 a ▸ h.le_lim a t j) (hT ▸ h.mono a j ht)
    · exact Eventually.of_forall fun t h1 h2 => absurd ⟨h1, h2⟩ hj
  obtain ⟨T, hT⟩ := eventually_atTop.mp ((h.late_look.and e1).and e2)
  obtain ⟨m, hm, hmax⟩ := H.exists_max_image (fun j => crd a (q T j)) ⟨i, (hH i).mpr ⟨hi, hno⟩⟩
  have hlt : ∀ t, ∀ j ∈ H, crd a (q t j) < U a := by
    intro t j hj
    obtain ⟨hj1, hj2⟩ := (hH j).mp hj
    obtain ⟨u, _, hu⟩ := h.reach t j
    exact lt_of_le_of_ne (hj1 a ▸ h.target_le_lim a t j) (hu ▸ hj2 u)
  have key : ∀ t ≥ T, ∀ j ∈ H, crd a (q t j) ≤ crd a (q T m) := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact hmax
    | succ t ht ih =>
      intro j hj
      obtain ⟨⟨hl, h1⟩, h2⟩ := hT t ht
      rcases h.step t with ⟨i', hL⟩ | ⟨hq, _⟩
      · by_cases hij : j = i'
        · subst hij
          obtain ⟨J, hA, _⟩ := hl j hL
          obtain ⟨_, _, n, hn, hne⟩ := hA a
          rw [← hne]
          refine (h.pos_le_target a t n).trans (ih n ?_)
          rcases hn with rfl | hn
          · exact hj
          · have hG : ∀ b, lim p b n = U b := by
              by_contra hc
              push Not at hc
              obtain ⟨b, hb⟩ := h1 n hc
              have h3 := (hA b).2.1 n hn
              have h4 := h.target_le_lim b (t + 1) j
              rw [((hH j).mp hj).1 b] at h4
              linarith
            by_contra hc
            have h5 := h2 n hG hc
            have h6 := hlt (t + 1) j hj
            linarith
        · rw [hL.2.2.1 j hij]; exact ih j hj
      · rw [hq]; exact ih j hj
  have hm' : crd a (q T m) < lim p a m := by
    rw [((hH m).mp hm).1 a]; exact hlt T m hm
  obtain ⟨t, h3, h4⟩ := ((h.eventually_gt a m hm').and (eventually_ge_atTop T)).exists
  have h5 := key t h4 m hm
  have h6 := h.pos_le_target a t m
  linarith

/-- **Every fair run of the program gathers in finite time.** -/
theorem gathers (h : JRun p q) (hk : 0 < k) : ∃ T x, ∀ t ≥ T, ∀ i, p t i = x := by
  classical
  obtain ⟨o, _, ho⟩ := (Finset.univ : Finset (Fin k)).exists_min_image
    (fun i => lim p true i + lim p false i) ⟨⟨0, hk⟩, Finset.mem_univ _⟩
  have hlow : ∀ j, (∃ a, lim p a j ≠ lim p a o) → ∃ a, lim p a o < lim p a j := by
    rintro j ⟨a, ha⟩
    by_contra hc
    push Not at hc
    have h1 := ho j (Finset.mem_univ j)
    have h2 := hc true
    have h3 := hc false
    apply ha
    cases a <;> linarith
  have e1 : ∀ᶠ t in atTop, ∀ i, (∀ a, lim p a i = lim p a o) → p t i = p t o := by
    have e : ∀ᶠ t in atTop, ∀ i, ∀ a, (∀ a, lim p a i = lim p a o) →
        crd a (p t i) = lim p a o := by
      refine eventually_all.mpr fun i => eventually_all.mpr fun a => ?_
      by_cases hi : ∀ a, lim p a i = lim p a o
      · obtain ⟨T, hT⟩ := h.attains hlow a i hi
        filter_upwards [eventually_ge_atTop T] with t ht _
        exact le_antisymm (hi a ▸ h.le_lim a t i) (hT ▸ h.mono a i ht)
      · exact Eventually.of_forall fun t h' => absurd h' hi
    filter_upwards [e] with t ht i hi
    exact crd_ext fun a => (ht i a hi).trans (ht o a fun _ => rfl).symm
  have hall : ∀ i, ∀ a, lim p a i = lim p a o := by
    by_contra hc
    push Not at hc
    obtain ⟨j, hj⟩ := hc
    obtain ⟨b, hb⟩ := hlow j hj
    have e2 : ∀ᶠ t in atTop, ∀ n, (∃ a, lim p a n ≠ lim p a o) →
        ∃ a, lim p a o < crd a (p t n) := by
      refine eventually_all.mpr fun n => ?_
      by_cases hn : ∃ a, lim p a n ≠ lim p a o
      · obtain ⟨b, hb⟩ := hlow n hn
        filter_upwards [h.eventually_gt b n hb] with t ht _ using ⟨b, ht⟩
      · exact Eventually.of_forall fun t h' => absurd h' hn
    obtain ⟨T, hT⟩ := eventually_atTop.mp ((h.late_look.and e1).and e2)
    obtain ⟨t, ht, hL⟩ := h.look T o
    obtain ⟨⟨hl, h1⟩, h2⟩ := hT t ht
    obtain ⟨J, hA, hS⟩ := hl o hL
    obtain ⟨n, hn, hne⟩ := hS ⟨j, fun he => by
      obtain ⟨a, ha⟩ := h2 j hj
      rw [he] at ha
      exact absurd (h.le_lim a t o) (not_le.mpr ha)⟩
    apply hne
    apply h1
    by_contra hc
    push Not at hc
    obtain ⟨a, ha⟩ := h2 n hc
    have h3 := (hA a).2.1 n hn
    have h4 := h.target_le_lim a (t + 1) o
    linarith
  have e3 : ∀ᶠ t in atTop, ∀ i, ∀ a, crd a (p t i) = lim p a o := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun a => ?_
    obtain ⟨T, hT⟩ := h.attains hlow a i (hall i)
    filter_upwards [eventually_ge_atTop T] with t ht
    exact le_antisymm (hall i a ▸ h.le_lim a t i) (hT ▸ h.mono a i ht)
  obtain ⟨T, hT⟩ := eventually_atTop.mp e3
  exact ⟨T, p T o, fun t ht i => crd_ext fun a => (hT t ht i a).trans (hT T le_rfl o a).symm⟩

end JRun

/-! ## The program and its event runs -/

/-- The axes of the variant. -/
abbrev ax := axes_defected_adversarial_one_axis

/-- The **program**, for every team: go to the join of the points seen. No colour, no memory. -/
def prog : PlaneUniformProgram ax where
  c := 1
  init := ()
  initLight := ()
  compute := fun _ v => ((), (), joinDest v.seen)

/-- The program as an algorithm of the model. -/
def algo : model_defected_adversarial_one_axis.Algo :=
  ⟨prog, Compose.Parts.uniform_admissible parts_defected_adversarial_one_axis
    axes_defected_adversarial_one_axis goal_defected_adversarial_one_axis rfl prog⟩

/-- An event run of the program in the defected system. -/
abbrev Run (k : ℕ) (F : Multiset P) := DefectedAdversarialView.DRun ax ((prog.run k).at F)

variable {F : Multiset P}

/-- The end of the move that robot `i` computes from the snapshot of `cf`. -/
def moveEnd (a : (DefectedAdversarialView.system ax ((prog.run k).at F)).Adv)
    (cf : Fin k → (DefectedAdversarialView.system ax ((prog.run k).at F)).Pos ×
      (DefectedAdversarialView.system ax ((prog.run k).at F)).Light) (i : Fin k) : P :=
  (DefectedAdversarialView.system ax ((prog.run k).at F)).move a cf i
    ((DefectedAdversarialView.algorithm ax ((prog.run k).at F)).compute ()
      ((DefectedAdversarialView.system ax ((prog.run k).at F)).look a cf i)).2.2

/-- **The Look in global coordinates**: with a legal choice of the adversary, the robot's move ends
on the segment to the join of the points it sees (`c` holds the positions of the snapshot). -/
theorem moveEnd_spec (a : (DefectedAdversarialView.system ax ((prog.run k).at F)).Adv)
    (cf : Fin k → (DefectedAdversarialView.system ax ((prog.run k).at F)).Pos ×
      (DefectedAdversarialView.system ax ((prog.run k).at F)).Light) (c : Config k)
    (hc : c = fun j => (cf j).1) (i : Fin k)
    (hF : (a.1.frames i).R 0 1 = 0 ∧ (a.1.frames i).R 1 1 = 1) {K : ℕ} (hK : 1 ≤ K)
    (hS : DefectedAdversarialView.LegalSelection K c i (a.2 i)) :
    ∃ J d, Aims c i J d ∧ Shows c i J ∧ moveEnd a cf i ∈ segment ℝ (c i) d ∧
      (moveEnd a cf i = d ∨ 1 ≤ dist (c i) (moveEnd a cf i)) := by
  classical
  let fr : Frame := a.1.frames i
  let S : Finset P := a.2 i
  let d : P := fr.toGlobal (joinDest ((insert (c i) S).image fr.toLocal))
  have hmem : ∀ x ∈ S, x ≠ c i ∧ ∃ j, c j = x := by
    intro x hx
    have : x ∈ DefectedAdversarialView.othersPositions c i := hS.1 hx
    simp only [DefectedAdversarialView.othersPositions, Finset.mem_erase, Finset.mem_image] at this
    obtain ⟨h1, j, _, h2⟩ := this
    exact ⟨h1, j, h2⟩
  have hjoin : IsJoin (insert (c i) S) d :=
    isJoin_toGlobal fr hF.1 hF.2 (Finset.insert_nonempty _ _)
  have he : moveEnd a cf i = stopPoint (c i) d (a.1.travel i) 1 := by
    subst hc
    change stopPoint (cf i).1 (fr.toGlobal (joinDest
      (sightPositions Visibility.unlimited (fun c _ j => c j ∈ a.2 i) fr (fun j => (cf j).1) i).toFinset))
      (a.1.travel i) 1 = _
    rw [DefectedAdversarialView.sightPositions_toFinset fr _ i hS.1]
    exact congrArg (fun T => stopPoint (cf i).1 (fr.toGlobal (joinDest T)) (a.1.travel i) 1)
      (Finset.image_insert fr.toLocal (cf i).1 S).symm
  refine ⟨fun j => c j ∈ S, d, fun b => ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · exact (hjoin b).1 _ (Finset.mem_insert_self _ _)
  · exact fun j hj => (hjoin b).1 _ (Finset.mem_insert_of_mem hj)
  · obtain ⟨x, hx, hxd⟩ := (hjoin b).2
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact ⟨i, Or.inl rfl, hxd⟩
    · obtain ⟨_, j, rfl⟩ := hmem x hx
      exact ⟨j, Or.inr hx, hxd⟩
  · rintro ⟨j, hj⟩
    have hne : (DefectedAdversarialView.othersPositions c i).Nonempty := by
      refine ⟨c j, ?_⟩
      simp only [DefectedAdversarialView.othersPositions, Finset.mem_erase, Finset.mem_image]
      exact ⟨hj, j, ⟨fun h => hj (by rw [h]), Finset.mem_univ _⟩, rfl⟩
    have hcard : 0 < S.card := by
      rw [show S.card = _ from hS.2]
      exact lt_min hK (Finset.card_pos.mpr hne)
    obtain ⟨x, hx⟩ := Finset.card_pos.mp hcard
    obtain ⟨h1, n, rfl⟩ := hmem x hx
    exact ⟨n, hx, h1⟩
  · rw [he]; exact stopPoint_mem_segment _ _ _ _
  · rw [he]; exact stopPoint_reaches_or_far _ _ _ _

/-- The point at which the current cycle ends; the own position for a waiting robot. -/
def target (r : Run k F) (t : ℕ) (i : Fin k) : P :=
  match (r.state t).phase i with
  | .idle => r.posAt t i
  | .looked a cf => moveEnd a cf i
  | .moving y => y

theorem phase_ne {r : Run k F} {t : ℕ} {i : Fin k}
    (h : r.ev t ≠ .look i ∧ r.ev t ≠ .compute i ∧ r.ev t ≠ .arrive i) :
    (r.state (t + 1)).phase i = (r.state t).phase i := by
  rcases he : r.ev t with _ | j | j | ⟨j, q⟩ | j
  · simp only [ERun.state, he, EState.run]
  · have hij : i ≠ j := by rintro rfl; exact h.1 he
    cases hp : (r.state t).phase j <;>
      simp only [ERun.state, he, EState.run, hp, Function.update_of_ne hij]
  · have hij : i ≠ j := by rintro rfl; exact h.2.1 he
    cases hp : (r.state t).phase j <;>
      simp only [ERun.state, he, EState.run, hp, Function.update_of_ne hij]
  · cases hp : (r.state t).phase j <;> simp only [ERun.state, he, EState.run, hp]
    split <;> rfl
  · have hij : i ≠ j := by rintro rfl; exact h.2.2 he
    cases hp : (r.state t).phase j <;>
      simp only [ERun.state, he, EState.run, hp, Function.update_of_ne hij]

theorem pos_cases (r : Run k F) (t : ℕ) (i : Fin k) :
    r.posAt (t + 1) i = r.posAt t i ∨
      ∃ y : P, (r.state t).phase i = .moving y ∧
        (r.posAt (t + 1) i ∈ segment ℝ (r.posAt t i) y ∨ r.posAt (t + 1) i = y) :=
  EState.pos_run (r.state t) (r.adv t) (r.ev t) i

theorem pos_still (r : Run k F) (t : ℕ) (i : Fin k)
    (hn : ∀ y : P, (r.state t).phase i ≠ .moving y) : r.posAt (t + 1) i = r.posAt t i := by
  rcases pos_cases r t i with h | ⟨y, hp, _⟩
  · exact h
  · exact (hn y hp).elim

theorem pos_segment (r : Run k F) (t : ℕ) (i : Fin k) :
    r.posAt (t + 1) i ∈ segment ℝ (r.posAt t i) (target r t i) := by
  rcases pos_cases r t i with hpos | ⟨y, hp, hseg | hpos⟩
  · rw [hpos]; exact left_mem_segment ℝ _ _
  · simpa only [target, hp] using hseg
  · rw [target, hp, hpos]; exact right_mem_segment ℝ _ _

theorem pos_look (r : Run k F) {t : ℕ} {i : Fin k} (he : r.ev t = .look i) :
    r.posAt (t + 1) = r.posAt t := by
  funext j
  change (((r.state t).run _ _ (r.adv t) (r.ev t)).conf j).1.1 = ((r.state t).conf j).1.1
  rw [he]
  cases hp : (r.state t).phase i <;> simp only [EState.run, hp]

/-- A robot that does not look keeps its target. -/
theorem target_same (r : Run k F) (t : ℕ) (i : Fin k) (hN : ¬ r.Looks t i) :
    target r (t + 1) i = target r t i := by
  have same : (r.state (t + 1)).phase i = (r.state t).phase i →
      target r (t + 1) i = target r t i := by
    intro hs
    rcases hp : (r.state t).phase i with _ | ⟨a, cf⟩ | y
    · have hpos := pos_still r t i (by simp [hp])
      simp only [target, hs, hp, hpos]
    · simp only [target, hs, hp]
    · simp only [target, hs, hp]
      rfl
  by_cases h : r.ev t ≠ .look i ∧ r.ev t ≠ .compute i ∧ r.ev t ≠ .arrive i
  · exact same (phase_ne h)
  · by_cases h1 : r.ev t = .look i
    · apply same
      rcases hp : (r.state t).phase i with _ | ⟨a, cf⟩ | y
      · exact (hN ⟨h1, hp⟩).elim
      · simp only [ERun.state, h1, EState.run, hp]
      · simp only [ERun.state, h1, EState.run, hp]
    by_cases h2 : r.ev t = .compute i
    · rcases hp : (r.state t).phase i with _ | ⟨a, cf⟩ | y
      · apply same
        simp only [ERun.state, h2, EState.run, hp]
      · have hnew : (r.state (t + 1)).phase i = .moving (moveEnd a cf i) := by
          simp only [ERun.state, h2, EState.run, hp, Function.update_self]
          rfl
        simp only [target, hnew, hp]
      · apply same
        simp only [ERun.state, h2, EState.run, hp]
    have h3 : r.ev t = .arrive i := by
      by_contra h3
      exact h ⟨h1, h2, h3⟩
    rcases hp : (r.state t).phase i with _ | ⟨a, cf⟩ | y
    · apply same
      simp only [ERun.state, h3, EState.run, hp]
    · apply same
      simp only [ERun.state, h3, EState.run, hp]
    · have h4 : (r.state (t + 1)).phase i = .idle := by
        simp only [ERun.state, h3, EState.run, hp, Function.update_self]
      have h5 : r.posAt (t + 1) i = y := by
        change (((r.state t).run _ _ (r.adv t) (r.ev t)).conf i).1.1 = y
        rw [h3]
        exact EState.pos_arrive _ _ _ hp
      simp only [target, h4, hp, h5]
      rfl

/-- A waiting robot stays waiting without a Look. -/
theorem idle_stays (r : Run k F) (t : ℕ) (i : Fin k) (hi : (r.state t).phase i = .idle)
    (hl : ¬ r.Looks t i) : (r.state (t + 1)).phase i = .idle := by
  rcases EState.phase_run (alg := DefectedAdversarialView.algorithm ax ((prog.run k).at F))
    (paths := DefectedAdversarialView.paths ax ((prog.run k).at F))
    (r.state t) (r.adv t) (r.ev t) i with h | h | h | ⟨a, cf, h, _⟩
  · exact h.trans hi
  · exact h
  · by_cases he : r.ev t = .look i
    · exact (hl ⟨he, hi⟩).elim
    · by_cases h2 : r.ev t = .compute i
      · simp only [ERun.state, h2, EState.run, hi]
      · by_cases h3 : r.ev t = .arrive i
        · simp only [ERun.state, h3, EState.run, hi]
        · exact (phase_ne ⟨he, h2, h3⟩).trans hi
  · rw [hi] at h; cases h

/-- A busy robot stays busy until it completes its cycle. -/
theorem busy_stays (r : Run k F) (t : ℕ) (i : Fin k) (hi : (r.state t).phase i ≠ .idle)
    (hc : ¬ r.Completes t i) : (r.state (t + 1)).phase i ≠ .idle := by
  by_cases h : r.ev t ≠ .look i ∧ r.ev t ≠ .compute i ∧ r.ev t ≠ .arrive i
  · rw [phase_ne h]; exact hi
  · rcases hp : (r.state t).phase i with _ | ⟨a, cf⟩ | y
    · exact (hi hp).elim
    · by_cases h2 : r.ev t = .compute i
      · simp only [ERun.state, h2, EState.run, hp, Function.update_self]
        simp
      · have : (r.state (t + 1)).phase i = .looked a cf := by
          by_cases h1 : r.ev t = .look i
          · simp only [ERun.state, h1, EState.run, hp]
          · have h3 : r.ev t = .arrive i := by
              by_contra h3
              exact h ⟨h1, h2, h3⟩
            simp only [ERun.state, h3, EState.run, hp]
        rw [this]; simp
    · have h3 : r.ev t ≠ .arrive i := fun h3 => hc ⟨h3, y, hp⟩
      have : (r.state (t + 1)).phase i = .moving y := by
        by_cases h1 : r.ev t = .look i
        · simp only [ERun.state, h1, EState.run, hp]
        · have h2 : r.ev t = .compute i := by
            by_contra h2
            exact h ⟨h1, h2, h3⟩
          simp only [ERun.state, h2, EState.run, hp]
      rw [this]; simp

theorem reaches (r : Run k F) (hfair : ∀ i T, ∃ t ≥ T, r.Completes t i) (t : ℕ) (i : Fin k) :
    ∃ u ≥ t, r.posAt u i = target r t i := by
  classical
  by_cases hi : (r.state t).phase i = .idle
  · exact ⟨t, le_rfl, by simp only [target, hi]⟩
  · have hex := hfair i t
    obtain ⟨hut, hcu⟩ := Nat.find_spec hex
    have hmin := fun m hm => Nat.find_min hex (m := m) hm
    generalize Nat.find hex = u at hut hcu hmin
    have key : ∀ s, t ≤ s → s ≤ u →
        (r.state s).phase i ≠ .idle ∧ target r s i = target r t i := by
      intro s hs
      induction s, hs using Nat.le_induction with
      | base => exact fun _ => ⟨hi, rfl⟩
      | succ s hs ih =>
        intro hsu
        obtain ⟨h1, h2⟩ := ih (by omega)
        exact ⟨busy_stays r s i h1 fun hc => hmin s (by omega) ⟨hs, hc⟩,
          (target_same r s i fun hl => h1 hl.2).trans h2⟩
    obtain ⟨he, y, hy⟩ := hcu
    refine ⟨u + 1, by omega, ?_⟩
    rw [← (key u hut le_rfl).2]
    simp only [target, hy]
    change (((r.state u).run _ _ (r.adv u) (r.ev u)).conf i).1.1 = y
    rw [he]
    exact EState.pos_arrive _ _ _ hy

theorem looks_again (r : Run k F) (hfair : ∀ i T, ∃ t ≥ T, r.Completes t i) (t : ℕ) (i : Fin k) :
    ∃ u ≥ t, r.Looks u i := by
  by_contra hno
  push Not at hno
  obtain ⟨c, hc, he, y, hy⟩ := hfair i t
  have h0 : (r.state (c + 1)).phase i = .idle := by
    simp only [ERun.state, he, EState.run, hy, Function.update_self]
  have key : ∀ s ≥ c + 1, (r.state s).phase i = .idle := by
    intro s hs
    induction s, hs using Nat.le_induction with
    | base => exact h0
    | succ s hs ih => exact idle_stays r s i ih (hno s (by omega))
  obtain ⟨c', hc', _, y', hy'⟩ := hfair i (c + 1)
  rw [key c' hc'] at hy'
  cases hy'

/-- **An admitted event run of the program is a run in global coordinates.** -/
theorem jRun (r : Run k F) {K : Fin k → ℕ} (hK : DefectedAdversarialView.KOk k K)
    (hfr : ∀ t i, ((r.adv t).1.frames i).R 0 1 = 0 ∧ ((r.adv t).1.frames i).R 1 1 = 1)
    (hdef : r.Defected K) (hfair : ∀ i T, ∃ t ≥ T, r.Completes t i) :
    JRun r.posAt (target r) := by
  have hlook : ∀ t i, r.Looks t i → LookAt r.posAt (target r) t i := by
    intro t i hl
    refine ⟨by simp only [target, hl.2], ?_, fun j hj => target_same r t j ?_, pos_look r hl.1⟩
    · have h1 : (r.state (t + 1)).phase i = .looked (r.adv t) (r.state t).seen := by
        simp only [ERun.state, hl.1, EState.run, hl.2, Function.update_self]
      have h2 : target r (t + 1) i = moveEnd (r.adv t) (r.state t).seen i := by
        simp only [target, h1]
      rw [h2]
      exact moveEnd_spec (r.adv t) (r.state t).seen (r.posAt t) rfl i (hfr t i) (hK i).1 (hdef t i hl)
    · intro hl'
      have := hl.1.symm.trans hl'.1
      cases this
      exact hj rfl
  refine ⟨?_, fun t => ?_, reaches r hfair, fun t i => ?_⟩
  · funext i
    rfl
  · by_cases hL : ∃ i, r.Looks t i
    · obtain ⟨i, hl⟩ := hL
      exact Or.inl ⟨i, hlook t i hl⟩
    · exact Or.inr ⟨funext fun i => target_same r t i fun h => hL ⟨i, h⟩, pos_segment r t⟩
  · obtain ⟨u, hu, hl⟩ := looks_again r hfair t i
    exact ⟨u, hu, hlook u i hl⟩

/-! ## The rows -/

/-- On a well-formed world the uniform run is the program on the team of the world. -/
theorem uniformRun_eq (w : model_defected_adversarial_one_axis.World) :
    Compose.uniformRun axes_defected_adversarial_one_axis goal_defected_adversarial_one_axis
      (DefectedAdversarialView.readings parts_defected_adversarial_one_axis
        axes_defected_adversarial_one_axis goal_defected_adversarial_one_axis)
      (DefectedAdversarialView.admitsIdle _ _ _ rfl) algo () w.1.1 =
      ⟨w.1.1, prog.run w.1.1, algo.2 w.1.1 w.2.1⟩ := by
  unfold Compose.uniformRun
  exact dite_eq_left w.2.1

/-- The program is admitted on every instance. -/
theorem algo_admits (w : model_defected_adversarial_one_axis.World) :
    model_defected_adversarial_one_axis.admits algo w := by
  change (Compose.uniformRun axes_defected_adversarial_one_axis goal_defected_adversarial_one_axis
      (DefectedAdversarialView.readings parts_defected_adversarial_one_axis
        axes_defected_adversarial_one_axis goal_defected_adversarial_one_axis)
      (DefectedAdversarialView.admitsIdle _ _ _ rfl) algo () w.1.1).1 = w.1.1
  rw [uniformRun_eq]

/-- **The program gathers every instance**, for every `K`, in every admitted event run. -/
theorem algo_solves (w : model_defected_adversarial_one_axis.World) :
    model_defected_adversarial_one_axis.Solves algo w := by
  change (Compose.modelOf axes_defected_adversarial_one_axis goal_defected_adversarial_one_axis
      (DefectedAdversarialView.readings parts_defected_adversarial_one_axis
        axes_defected_adversarial_one_axis goal_defected_adversarial_one_axis)).Solves
    (Compose.uniformRun axes_defected_adversarial_one_axis goal_defected_adversarial_one_axis
      (DefectedAdversarialView.readings parts_defected_adversarial_one_axis
        axes_defected_adversarial_one_axis goal_defected_adversarial_one_axis)
      (DefectedAdversarialView.admitsIdle _ _ _ rfl) algo () w.1.1) w
  rw [uniformRun_eq]
  refine ⟨rfl, ?_⟩
  rw [ite_eq_left model_defected_adversarial_one_axis_events]
  intro h K hK r hadm
  have hframes := Assumptions.Model.FramePersistence.guard_left (PlaneUnit.withUnit.left hadm.2.1)
  have hk : 0 < w.1.1 := by
    have h3 : MobilityMatters.Problems.GatherThreePlus w.1.1 := w.2.1
    unfold MobilityMatters.Problems.GatherThreePlus at h3
    omega
  exact (jRun r hK (fun t i => mem_oneAxisFrames_similarity.1 (hframes t i))
    hadm.2.2.1 hadm.2.2.2).gathers hk

/-- **Row `obligation_Shukla2026Gathering_defected_adversarial_one_axis_0`**
([Shukla2026Gathering], Theorem 6.1, p. 16): one program without colours gathers every team of at
least three robots in finite time, under ASYNC, one common axis, non-rigid moves and the adversarial
defected view, for every `K` with `1 ≤ K i ≤ n - 2`. -/
theorem obligation_Shukla2026Gathering_defected_adversarial_one_axis_0 :
    Claims.gathering.obligation_Shukla2026Gathering_defected_adversarial_one_axis_0_at_model := by
  refine ⟨algo, 0, ⟨⟨world_spread, world_spread_wellFormed⟩, algo_admits _, trivial⟩, ?_, trivial,
    trivial, fun w _ => algo_solves w⟩
  intro w _
  exact le_of_eq rfl

/-- **Row `obligation_optimal_colours_defected_adversarial_one_axis`**: colour complexity `0`. -/
theorem obligation_optimal_colours_defected_adversarial_one_axis :
    Claims.gathering.obligation_optimal_colours_defected_adversarial_one_axis_at_model :=
  ⟨obligation_Shukla2026Gathering_defected_adversarial_one_axis_0,
    fun _ _ ⟨w, hw⟩ _ => ⟨w, hw, Nat.zero_le _⟩⟩

end

end MobilityMatters.Survey.Gathering.Rows.DefectedAdversarialOneAxis
