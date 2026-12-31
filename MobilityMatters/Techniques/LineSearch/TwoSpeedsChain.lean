module

public import MobilityMatters.Techniques.LineSearch.FaceToFace

@[expose] public section

/-!
# Two robots of speeds `1` and `v ≤ 1/3`: the lower bound `(1+3v)/(1−v)` (11 Nov 2026)

(Moved verbatim from `Survey/LinearSearch/TwoSpeedsChain.lean` by hub task #4672; the namespace is
unchanged.)

A finite version of [Bampas2019Speeds] §3.2 (Lemmas 3.3, 3.7, 3.8, Corollaries 3.4–3.6, 3.9) for
two robots communicating face to face, the fast one (robot `0`) of speed `≤ 1`, the slow one
(robot `1`) of speed `≤ v`, both required at the target.  The plan and the finite statements,
checked numerically on `A*`, are in `proof/linear-search-rows.md` ("Lower half, `v < 1/3`").

Part 1 (this section): the runs, the **reference trajectory** `ref` (the positions before any
discovery), its agreement with every run up to the first visit of that run's target, the deadline
(every far point is visited in `ref` by `T|y|`) and the slow robot's reach (Lemma 3.8's
ingredient).
-/

namespace MobilityMatters.Survey.LinearSearch.TwoSpeedsChain

open MobilityMatters.Search
open MobilityMatters.Assemble.Search
open MobilityMatters.Formalization
open MobilityMatters.Survey.EvacuationRows.Cone
open MobilityMatters.Survey.EvacuationRows.LineF2FLower (dist_on_line lp_zero lp_one first_hit)

local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The **wireless causality** of two runs: a robot moves differently only after some robot
found the exit of one of the runs. -/
def WCausal {k : ℕ} (γa γb : Fin k → ℝ → E) (va vb : E) : Prop :=
  ∀ (i : Fin k) (s : ℝ), 0 ≤ s → γa i s ≠ γb i s →
    ∃ (j : Fin k) (u : ℝ), 0 ≤ u ∧ u ≤ s ∧ (γa j u = va ∨ γb j u = vb)

/-- Face-to-face causality implies the wireless one. -/
theorem F2FCausal.toW {k : ℕ} {γa γb : Fin k → ℝ → E} {va vb : E}
    (h : F2FCausal γa γb va vb) : WCausal γa γb va vb := by
  intro i s _ hne
  obtain ⟨j, u, hu0, hus, -, ⟨h', h0, hu, hv⟩ | ⟨h', h0, hu, hv⟩⟩ := h i s hne
  · exact ⟨j, h', h0, hu.trans hus, Or.inl hv⟩
  · exact ⟨j, h', h0, hu.trans hus, Or.inr hv⟩

/-- **The runs agree before both first discoveries** (wireless causality). -/
theorem wagree_before {k : ℕ} {γa γb : Fin k → ℝ → E} {va vb : E} {Fa Fb : ℝ}
    (hsa : ∀ i, SpeedBounded 1 (γa i)) (hsb : ∀ i, SpeedBounded 1 (γb i))
    (hFa : ∀ j h, 0 ≤ h → γa j h = va → Fa ≤ h) (hFb : ∀ j h, 0 ≤ h → γb j h = vb → Fb ≤ h)
    (hc : WCausal γa γb va vb) (hpos : 0 < min Fa Fb) (i : Fin k) {t : ℝ} (ht0 : 0 ≤ t)
    (ht : t ≤ min Fa Fb) : γa i t = γb i t := by
  have key : ∀ s, 0 ≤ s → s < min Fa Fb → γa i s = γb i s := by
    intro s hs0 hs
    by_contra hne
    obtain ⟨j, u, hu0, hus, hv | hv⟩ := hc i s hs0 hne
    · have := hFa j u hu0 hv; have := min_le_left Fa Fb; linarith
    · have := hFb j u hu0 hv; have := min_le_right Fa Fb; linarith
  rcases ht.lt_or_eq with hlt | heq
  · exact key t ht0 hlt
  · rw [heq]
    exact MobilityMatters.Survey.EvacuationDisk.WirelessLower.agree_at_limit (hsa i) (hsb i)
      hpos key

/-- The runs of a strategy of two robots of speeds `1` and `v` on the line, one for every exit
`(x, 0)`, `|x| ≥ 1`, that brings both robots to the exit by `T·|x|`, with the **wireless**
causality (the weakest: a robot leaves the reference only after a discovery). -/
structure BRuns where
  γ : ℝ → Fin 2 → ℝ → E
  T : ℝ
  v : ℝ
  hv0 : 0 < v
  hv1 : v ≤ 1
  start : ∀ x, 1 ≤ |x| → ∀ i, γ x i 0 = 0
  speed : ∀ x, 1 ≤ |x| → ∀ i, SpeedBounded 1 (γ x i)
  slow : ∀ x, 1 ≤ |x| → SpeedBounded v (γ x 1)
  line : ∀ x, 1 ≤ |x| → ∀ i t, 0 ≤ t → γ x i t 1 = 0
  wcausal : ∀ x y, 1 ≤ |x| → 1 ≤ |y| → WCausal (γ x) (γ y) !₂[x, 0] !₂[y, 0]
  solve : ∀ x, 1 ≤ |x| → ∀ i, ∃ t, 0 ≤ t ∧ t ≤ T * |x| ∧ γ x i t = !₂[x, 0]

namespace BRuns

variable (R : BRuns)

/-- The coordinate of robot `i` at time `t` in the run of `x`. -/
def pos (x : ℝ) (i : Fin 2) (t : ℝ) : ℝ := R.γ x i t 0

/-- For an exit `x` with `1 ≤ |x|` and a time `t ≥ 0`, robot `i` in the run of `x` is on the line: its point is `(pos x i t, 0)`. -/
theorem pt_eq {x : ℝ} (hx : 1 ≤ |x|) (i : Fin 2) {t : ℝ} (ht : 0 ≤ t) :
    R.γ x i t = !₂[R.pos x i t, 0] := Compose.linePoint_eq (R.line x hx i t ht)

/-- For `1 ≤ |x|` and `t ≥ 0`, robot `i` is at the point `(y, 0)` at time `t` in the run of `x` exactly when its coordinate `pos x i t` equals `y`. -/
theorem pos_eq_iff {x : ℝ} (hx : 1 ≤ |x|) (i : Fin 2) {t : ℝ} (ht : 0 ≤ t) (y : ℝ) :
    R.γ x i t = !₂[y, 0] ↔ R.pos x i t = y := by
  rw [R.pt_eq hx i ht]
  constructor
  · intro h; have := congrArg (fun p : E => p 0) h; simpa using this
  · intro h; rw [h]

/-- Unit speed on the line: for `1 ≤ |x|` and `0 ≤ s ≤ t`, the coordinate of robot `i` in the run of `x` moves by at most `t − s` between `s` and `t`. -/
theorem pos_lip {x : ℝ} (hx : 1 ≤ |x|) (i : Fin 2) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    |R.pos x i t - R.pos x i s| ≤ t - s := by
  have h := lip_le (R.speed x hx i) hs hst
  rwa [dist_on_line (R.line x hx i t (hs.trans hst)) (R.line x hx i s hs)] at h

/-- Speed `v` of the slow robot on the line: for `1 ≤ |x|` and `0 ≤ s ≤ t`, the coordinate of robot `1` in the run of `x` moves by at most `v (t − s)` between `s` and `t`. -/
theorem pos_slow {x : ℝ} (hx : 1 ≤ |x|) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    |R.pos x 1 t - R.pos x 1 s| ≤ R.v * (t - s) := by
  have h := R.slow x hx s t hs hst
  rwa [dist_on_line (R.line x hx 1 s hs) (R.line x hx 1 t (hs.trans hst)), abs_sub_comm] at h

/-- For `1 ≤ |x|`, every robot starts at the origin in the run of `x`: `pos x i 0 = 0`. -/
theorem pos_zero {x : ℝ} (hx : 1 ≤ |x|) (i : Fin 2) : R.pos x i 0 = 0 := by
  unfold pos; rw [R.start x hx i]; rfl

/-- For `1 ≤ |x|` and `t ≥ 0`, robot `i` is within distance `t` of the origin at time `t` in the run of `x`: `|pos x i t| ≤ t`. -/
theorem pos_le {x : ℝ} (hx : 1 ≤ |x|) (i : Fin 2) {t : ℝ} (ht : 0 ≤ t) : |R.pos x i t| ≤ t := by
  have := R.pos_lip hx i le_rfl ht
  rwa [R.pos_zero hx, sub_zero, sub_zero] at this

/-- For `1 ≤ |x|` and `t ≥ 0`, the slow robot `1` is within distance `v t` of the origin at time `t` in the run of `x`: `|pos x 1 t| ≤ v t`. -/
theorem pos_le_slow {x : ℝ} (hx : 1 ≤ |x|) {t : ℝ} (ht : 0 ≤ t) : |R.pos x 1 t| ≤ R.v * t := by
  have := R.pos_slow hx le_rfl ht
  rwa [R.pos_zero hx, sub_zero, sub_zero] at this

/-- Nobody is at the exit `X` before the time `|X|`. -/
theorem hit_late {X : ℝ} (hX : 1 ≤ |X|) : ∀ j h, 0 ≤ h → R.γ X j h = !₂[X, 0] → |X| ≤ h := by
  intro j h hh hv
  have := R.pos_le hX j hh
  rw [(R.pos_eq_iff hX j hh X).mp hv] at this
  exact this

/-- The first visit of the exit `y` in its own run. -/
theorem first_own {y : ℝ} (hy : 1 ≤ |y|) :
    ∃ F, 0 ≤ F ∧ (∃ j, R.γ y j F = !₂[y, 0]) ∧
      ∀ j h, 0 ≤ h → R.γ y j h = !₂[y, 0] → F ≤ h :=
  first_hit (R.γ y) (R.speed y hy) _
    (by obtain ⟨t, ht0, -, ht⟩ := R.solve y hy 0; exact ⟨0, t, ht0, ht⟩)

/-- **Two runs whose exits are both farther than `t` agree at `t`.** -/
theorem agree_far {X X' : ℝ} (hX : 1 ≤ |X|) (hX' : 1 ≤ |X'|) (i : Fin 2) {t : ℝ} (ht0 : 0 ≤ t)
    (ht : t < |X|) (ht' : t < |X'|) : R.γ X i t = R.γ X' i t := by
  exact wagree_before (R.speed X hX) (R.speed X' hX') (R.hit_late hX) (R.hit_late hX')
    (R.wcausal X X' hX hX') (lt_min (by linarith) (by linarith)) i ht0
    (le_min ht.le ht'.le)

/-- **The reference trajectory**: the coordinate of robot `i` at `t` in the run of an exit
farther than `t`. -/
def ref (i : Fin 2) (t : ℝ) : ℝ := R.pos (|t| + 1) i t

/-- The reference trajectory is every run before its exit can be reached: for `1 ≤ |X|` and `0 ≤ t < |X|`, `ref i t = pos X i t`. -/
theorem ref_eq {X : ℝ} (hX : 1 ≤ |X|) (i : Fin 2) {t : ℝ} (ht0 : 0 ≤ t) (ht : t < |X|) :
    R.ref i t = R.pos X i t := by
  have h1 : (1 : ℝ) ≤ |(|t| + 1)| := by rw [abs_of_pos (by positivity)]; linarith [abs_nonneg t]
  have h2 : t < |(|t| + 1)| := by rw [abs_of_pos (by positivity), abs_of_nonneg ht0]; linarith
  unfold ref pos
  rw [R.agree_far h1 hX i ht0 h2 ht]

/-- Unit speed of the reference trajectory: for `0 ≤ s ≤ t`, `|ref i t − ref i s| ≤ t − s`. -/
theorem ref_lip (i : Fin 2) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    |R.ref i t - R.ref i s| ≤ t - s := by
  have hX : (1 : ℝ) ≤ |t + 1| := by rw [abs_of_pos (by linarith)]; linarith
  rw [R.ref_eq hX i (hs.trans hst) (by rw [abs_of_pos (by linarith)]; linarith),
    R.ref_eq hX i hs (by rw [abs_of_pos (by linarith)]; linarith)]
  exact R.pos_lip hX i hs hst

/-- Speed `v` of the slow robot in the reference trajectory: for `0 ≤ s ≤ t`, `|ref 1 t − ref 1 s| ≤ v (t − s)`. -/
theorem ref_slow {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    |R.ref 1 t - R.ref 1 s| ≤ R.v * (t - s) := by
  have hX : (1 : ℝ) ≤ |t + 1| := by rw [abs_of_pos (by linarith)]; linarith
  rw [R.ref_eq hX 1 (hs.trans hst) (by rw [abs_of_pos (by linarith)]; linarith),
    R.ref_eq hX 1 hs (by rw [abs_of_pos (by linarith)]; linarith)]
  exact R.pos_slow hX hs hst

/-- Both robots start at the origin in the reference trajectory: `ref i 0 = 0`. -/
theorem ref_zero (i : Fin 2) : R.ref i 0 = 0 := by
  have hX : (1 : ℝ) ≤ |(1 : ℝ)| := by norm_num
  rw [R.ref_eq hX i le_rfl (by norm_num), R.pos_zero hX]

/-- For `t ≥ 0`, robot `i` is within distance `t` of the origin in the reference trajectory: `|ref i t| ≤ t`. -/
theorem ref_le (i : Fin 2) {t : ℝ} (ht : 0 ≤ t) : |R.ref i t| ≤ t := by
  have := R.ref_lip i le_rfl ht
  rwa [R.ref_zero, sub_zero, sub_zero] at this

/-- For `t ≥ 0`, the slow robot is within distance `v t` of the origin in the reference trajectory: `|ref 1 t| ≤ v t`. -/
theorem ref_le_slow {t : ℝ} (ht : 0 ≤ t) : |R.ref 1 t| ≤ R.v * t := by
  have := R.ref_slow le_rfl ht
  rwa [R.ref_zero, sub_zero, sub_zero] at this

/-- The point `y` is **visited** in the reference trajectory by the time `t`. -/
def Vis (y t : ℝ) : Prop := ∃ (j : Fin 2) (h : ℝ), 0 ≤ h ∧ h ≤ t ∧ R.ref j h = y

/-- **Before its exit is visited in the reference trajectory, a run is the reference.** -/
theorem agree_unvisited {y : ℝ} (hy : 1 ≤ |y|) {t : ℝ} (ht0 : 0 ≤ t) (hv : ¬ R.Vis y t)
    (i : Fin 2) {h : ℝ} (hh0 : 0 ≤ h) (hht : h ≤ t) : R.pos y i h = R.ref i h := by
  set X := t + 1 with hXdef
  have hX : 1 ≤ |X| := by rw [abs_of_pos (by linarith)]; linarith
  have hXt : t < |X| := by rw [abs_of_pos (by linarith)]; linarith
  obtain ⟨F, hF0, ⟨jb, hjb⟩, hFmin⟩ := R.first_own hy
  have hc := R.wcausal X y hX hy
  have hF1 : 1 ≤ F := by
    have := R.pos_le hy jb hF0
    rw [(R.pos_eq_iff hy jb hF0 y).mp hjb] at this
    linarith
  -- the exit is not found in its own run by `t`
  have hFt : t < F := by
    by_contra hle
    push Not at hle
    have hag := wagree_before (R.speed X hX) (R.speed y hy) (R.hit_late hX) hFmin hc
      (lt_min (by linarith) (by linarith)) jb hF0 (le_min (by linarith) le_rfl)
    apply hv
    refine ⟨jb, F, hF0, hle, ?_⟩
    rw [R.ref_eq hX jb hF0 (by linarith)]
    exact (R.pos_eq_iff hX jb hF0 y).mp (hag.trans hjb)
  have hag := wagree_before (R.speed X hX) (R.speed y hy) (R.hit_late hX) hFmin hc
    (lt_min (by linarith) (by linarith)) i hh0 (le_min (by linarith) (by linarith))
  rw [R.ref_eq hX i hh0 (by linarith)]
  unfold pos
  rw [hag]

/-- **The deadline**: every point `|y| ≥ 1` is visited in the reference trajectory by `T|y|`. -/
theorem vis_deadline {y : ℝ} (hy : 1 ≤ |y|) : R.Vis y (R.T * |y|) := by
  obtain ⟨t, ht0, htT, hty⟩ := R.solve y hy 0
  by_contra hv
  have := R.agree_unvisited hy (ht0.trans htT) hv 0 ht0 htT
  exact hv ⟨0, t, ht0, htT, by rw [← this]; exact (R.pos_eq_iff hy 0 ht0 y).mp hty⟩

/-- **The slow robot's reach** (the ingredient of Lemma 3.8): from where it is at `t` in the
reference trajectory, the slow robot reaches every point not visited by `t` in time. -/
theorem reach {y : ℝ} (hy : 1 ≤ |y|) {t : ℝ} (ht0 : 0 ≤ t) (hv : ¬ R.Vis y t) :
    t + |y - R.ref 1 t| / R.v ≤ R.T * |y| := by
  obtain ⟨t', ht'0, ht'T, ht'y⟩ := R.solve y hy 1
  have hpy := (R.pos_eq_iff hy 1 ht'0 y).mp ht'y
  have htt' : t < t' := by
    by_contra hle
    push Not at hle
    apply hv
    refine ⟨1, t', ht'0, hle, ?_⟩
    rw [← R.agree_unvisited hy ht0 hv 1 ht'0 hle]
    exact hpy
  have hsl := R.pos_slow hy ht0 htt'.le
  rw [hpy, R.agree_unvisited hy ht0 hv 1 ht0 le_rfl] at hsl
  have hv0 := R.hv0
  have : |y - R.ref 1 t| / R.v ≤ t' - t := by rw [div_le_iff₀ hv0]; linarith
  linarith

/-- The slow robot cannot keep up with every point: `vT > 1`. -/
theorem vT_gt : 1 < R.v * R.T := by
  have hv0 := R.hv0
  have hfar : ∀ y : ℝ, |y| = 2 → ¬ R.Vis y 1 := by
    rintro y hy ⟨j, h, hh0, hht, hjy⟩
    have := R.ref_le j hh0
    rw [hjy, hy] at this
    linarith
  have h1 := R.reach (y := 2) (by norm_num) (by norm_num) (hfar 2 (by norm_num))
  have h2 := R.reach (y := -2) (by norm_num) (by norm_num) (hfar (-2) (by norm_num))
  have e1 : |(2 : ℝ)| = 2 := by norm_num
  have e2 : |(-2 : ℝ)| = 2 := by norm_num
  rw [e1] at h1
  rw [e2] at h2
  have a1 := le_abs_self (2 - R.ref 1 1)
  have a2 := neg_abs_le (-2 - R.ref 1 1)
  have hsum : 4 / R.v ≤ |2 - R.ref 1 1| / R.v + |-2 - R.ref 1 1| / R.v := by
    rw [← add_div]; exact div_le_div_of_nonneg_right (by linarith) hv0.le
  have : 4 / R.v ≤ 4 * R.T - 2 := by linarith
  rw [div_le_iff₀ hv0] at this
  nlinarith

/-! ## Part 3: the progress ratios (in place of the `lim sup`s) -/

/-- The eventual bounds of the ratio distance/time of robot `i`. -/
def progSet (i : Fin 2) : Set ℝ := {a | ∃ S, ∀ t, S ≤ t → |R.ref i t| ≤ a * t}

/-- **The progress ratio** of robot `i`: the least eventual bound of `|ref i t| / t`. -/
noncomputable def prog (i : Fin 2) : ℝ := sInf (R.progSet i)

/-- The ratio `1` is an eventual bound for every robot (from time `0`, by `ref_le`): `1 ∈ progSet i`. -/
theorem one_mem (i : Fin 2) : (1 : ℝ) ∈ R.progSet i :=
  ⟨0, fun t ht => by rw [one_mul]; exact R.ref_le i ht⟩

/-- The speed `v` is an eventual bound for the slow robot (from time `0`, by `ref_le_slow`): `v ∈ progSet 1`. -/
theorem v_mem : R.v ∈ R.progSet 1 := ⟨0, fun _ ht => R.ref_le_slow ht⟩

/-- Every eventual bound `a ∈ progSet i` is non-negative. -/
theorem nonneg_of_mem {i : Fin 2} {a : ℝ} (ha : a ∈ R.progSet i) : 0 ≤ a := by
  obtain ⟨S, hS⟩ := ha
  have h := hS (max S 1) (le_max_left _ _)
  have h1 : (0 : ℝ) < max S 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  by_contra hneg
  push Not at hneg
  have : a * max S 1 < 0 := mul_neg_of_neg_of_pos hneg h1
  linarith [abs_nonneg (R.ref i (max S 1))]

/-- The set `progSet i` of eventual bounds is bounded below (by `0`). -/
theorem bdd (i : Fin 2) : BddBelow (R.progSet i) := ⟨0, fun _ ha => R.nonneg_of_mem ha⟩

/-- The progress ratio of every robot is non-negative: `0 ≤ prog i`. -/
theorem prog_nonneg (i : Fin 2) : 0 ≤ R.prog i :=
  le_csInf ⟨1, R.one_mem i⟩ (fun _ ha => R.nonneg_of_mem ha)

/-- The progress ratio of every robot is at most `1`: `prog i ≤ 1`. -/
theorem prog_le_one (i : Fin 2) : R.prog i ≤ 1 := csInf_le (R.bdd i) (R.one_mem i)

/-- The progress ratio of the slow robot is at most its speed: `prog 1 ≤ v`. -/
theorem prog_slow : R.prog 1 ≤ R.v := csInf_le (R.bdd 1) R.v_mem

/-- **Eventually** the ratio of robot `i` is at most its progress plus `ε`. -/
theorem prog_eventually (i : Fin 2) {ε : ℝ} (hε : 0 < ε) :
    ∃ S, 0 ≤ S ∧ ∀ t, S ≤ t → |R.ref i t| ≤ (R.prog i + ε) * t := by
  obtain ⟨a, ⟨S, hS⟩, ha⟩ := exists_lt_of_csInf_lt ⟨1, R.one_mem i⟩ (lt_add_of_pos_right (R.prog i) hε)
  refine ⟨max S 0, le_max_right _ _, fun t ht => ?_⟩
  have h := hS t ((le_max_left _ _).trans ht)
  have ht0 : 0 ≤ t := (le_max_right _ _).trans ht
  nlinarith

/-- **Frequently** the ratio of robot `i` is at least its progress minus `ε`. -/
theorem prog_frequently (i : Fin 2) {ε : ℝ} (hε : 0 < ε) (S : ℝ) :
    ∃ t, S ≤ t ∧ 0 ≤ t ∧ (R.prog i - ε) * t ≤ |R.ref i t| := by
  by_contra hno
  push Not at hno
  have hmem : R.prog i - ε ∈ R.progSet i := ⟨max S 0, fun t ht =>
    (hno t ((le_max_left _ _).trans ht) ((le_max_right _ _).trans ht)).le⟩
  have := csInf_le (R.bdd i) hmem
  unfold prog at this
  linarith

/-! ## Part 5: Corollaries 3.4 and 3.5 -/

/-- A limit of non-negative values. -/
theorem limit_nonneg (g : ℝ → ℝ) (hg : ContinuousAt g 0) {ε0 : ℝ} (hε0 : 0 < ε0)
    (h : ∀ ε, 0 < ε → ε < ε0 → 0 ≤ g ε) : 0 ≤ g 0 := by
  have ht : Filter.Tendsto g (nhdsWithin 0 (Set.Ioi 0)) (nhds (g 0)) :=
    hg.tendsto.mono_left nhdsWithin_le_nhds
  apply ge_of_tendsto ht
  filter_upwards [Ioo_mem_nhdsGT hε0] with ε hε
  exact h ε hε.1 hε.2

/-- `τ*`, `W*` and the quadratic of Corollary 3.5. -/
noncomputable def tauS (v : ℝ) : ℝ := (1 + 3 * v) / (v * (1 - v))
noncomputable def WS (v : ℝ) : ℝ := (1 - v) / (1 + 3 * v)

/-- The factorisation of the quadratic of Corollary 3.5: for `0 < v < 1` and every `θ`, `τ*(v) θ (1 − θ) − (1 + 3θ) = −τ*(v) (θ − v) (θ − W*(v))`. -/
theorem quad_id {v : ℝ} (hv0 : 0 < v) (hv1 : v < 1) (θ : ℝ) :
    tauS v * θ * (1 - θ) - (1 + 3 * θ) = -(tauS v) * (θ - v) * (θ - WS v) := by
  unfold tauS WS
  have : 1 - v ≠ 0 := by linarith
  have : 1 + 3 * v ≠ 0 := by linarith
  field_simp
  ring

/-- Eventually every robot is at ratio `≤ W + ε`, `W` the larger progress. -/
theorem both_eventually {ε : ℝ} (hε : 0 < ε) :
    ∃ S, ∀ h, S ≤ h → ∀ j, |R.ref j h| ≤ (max (R.prog 0) (R.prog 1) + ε) * h := by
  obtain ⟨S0, hS00, h0⟩ := R.prog_eventually 0 hε
  obtain ⟨S1, hS10, h1⟩ := R.prog_eventually 1 hε
  refine ⟨max S0 S1, fun h hh j => ?_⟩
  have hh0 : 0 ≤ h := hS00.trans ((le_max_left _ _).trans hh)
  rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with hj | hj <;> subst hj
  · exact (h0 h ((le_max_left _ _).trans hh)).trans
      (mul_le_mul_of_nonneg_right (by linarith [le_max_left (R.prog 0) (R.prog 1)]) hh0)
  · exact (h1 h ((le_max_right _ _).trans hh)).trans
      (mul_le_mul_of_nonneg_right (by linarith [le_max_right (R.prog 0) (R.prog 1)]) hh0)

/-- **Case (ii)**: beyond `D₀`, wherever the slow robot is, the fast one was before. -/
def Lead (D0 : ℝ) : Prop :=
  ∀ y, D0 ≤ |y| → ∀ h, 0 ≤ h → R.ref 1 h = y → ∃ h', 0 ≤ h' ∧ h' ≤ h ∧ R.ref 0 h' = y

/-- **The dichotomy**: either case (ii), or the slow robot is at ratio `≥ 1/c` arbitrarily
late (case (i)). -/
theorem dichotomy {c : ℝ} (hTc : R.T < c) :
    (∃ D0, R.Lead D0) ∨ ∀ S, ∃ s, S ≤ s ∧ 0 ≤ s ∧ (1 / c) * s ≤ |R.ref 1 s| := by
  by_cases h : ∃ D0, R.Lead D0
  · exact Or.inl h
  · right
    unfold Lead at h
    push Not at h
    intro S
    have hv0 := R.hv0
    have hT0 : 0 < R.T := by
      have := R.vT_gt
      by_contra hT; push Not at hT
      nlinarith
    obtain ⟨y, hy, h, hh0, hry, hno⟩ := h (max (R.v * S) 1)
    have hy1 : 1 ≤ |y| := (le_max_right _ _).trans hy
    -- a time `s ≤ T|y|` at which the slow robot is at `y`
    have hs : ∃ s, 0 ≤ s ∧ s ≤ R.T * |y| ∧ R.ref 1 s = y := by
      obtain ⟨j, h2, hh2, hh2T, hj⟩ := R.vis_deadline hy1
      rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with hj' | hj' <;> subst hj'
      · by_cases hle : h2 ≤ h
        · exact absurd hj (hno h2 hh2 hle)
        · exact ⟨h, hh0, (not_le.mp hle).le.trans hh2T, hry⟩
      · exact ⟨h2, hh2, hh2T, hj⟩
    obtain ⟨s, hs0, hsT, hsy⟩ := hs
    have hvs : |y| ≤ R.v * s := by rw [← hsy]; exact R.ref_le_slow hs0
    refine ⟨s, ?_, hs0, ?_⟩
    · have : R.v * S ≤ R.v * s := (le_max_left _ _).trans (hy.trans hvs)
      exact le_of_mul_le_mul_left this hv0
    · rw [hsy]
      have hc0 : 0 < c := lt_trans hT0 hTc
      have : s / c ≤ s / R.T := div_le_div_of_nonneg_left hs0 hT0 hTc.le
      have : s / R.T ≤ |y| := by rw [div_le_iff₀ hT0]; linarith
      rw [one_div_mul_eq_div]
      linarith

/-- The algebra of Lemma 3.3. -/
theorem step_algebra {σ c θ W' s d m : ℝ} (hs : 0 < s) (hθd : θ * s ≤ d)
    (hσc : 1 < σ * c) (hm : m * (σ * c - 1) = σ * s + d) (hW : 0 ≤ W')
    (hmW : m ≤ W' * (s - d - m)) :
    σ + θ + W' + σ * W' ≤ σ * c * W' * (1 - θ) := by
  have hc1 : 0 < σ * c - 1 := by linarith
  have h1 : m * (1 + W') ≤ W' * (s - d) := by nlinarith
  have h2 : (σ * s + d) * (1 + W') ≤ W' * (s - d) * (σ * c - 1) := by
    have := mul_le_mul_of_nonneg_right h1 hc1.le
    nlinarith
  have h3 : (σ * s + θ * s) * (1 + W') ≤ W' * (s - θ * s) * (σ * c - 1) := by
    have e1 : (σ * s + θ * s) * (1 + W') ≤ (σ * s + d) * (1 + W') :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have e2 : W' * (s - d) * (σ * c - 1) ≤ W' * (s - θ * s) * (σ * c - 1) := by
      apply mul_le_mul_of_nonneg_right _ hc1.le
      exact mul_le_mul_of_nonneg_left (by linarith) hW
    linarith
  have h4 : s * ((σ + θ) * (1 + W')) ≤ s * (W' * (1 - θ) * (σ * c - 1)) := by
    have e : (σ * s + θ * s) * (1 + W') = s * ((σ + θ) * (1 + W')) := by ring
    have e' : W' * (s - θ * s) * (σ * c - 1) = s * (W' * (1 - θ) * (σ * c - 1)) := by ring
    linarith
  have h5 := le_of_mul_le_mul_left h4 hs
  nlinarith

/-! ## Part 7: first visits and Lemma 3.7a -/

/-- **The first visit** of a point in the reference trajectory. -/
theorem first_visit {p : ℝ} (hp : 1 ≤ |p|) :
    ∃ t, 0 ≤ t ∧ t ≤ R.T * |p| ∧ (∃ j, R.ref j t = p) ∧
      ∀ j h, 0 ≤ h → h < t → R.ref j h ≠ p := by
  obtain ⟨j, h, hh0, hhT, hjp⟩ := R.vis_deadline hp
  have hT0 : 0 < R.T := by
    have := R.vT_gt; have := R.hv0
    by_contra hT; push Not at hT; nlinarith
  have hTp : 0 ≤ R.T * |p| := by positivity
  set X := R.T * |p| + 1 with hXdef
  have hXpos : 0 < X := by linarith
  have hX : 1 ≤ |X| := by rw [abs_of_pos hXpos]; linarith
  have hXT : R.T * |p| < |X| := by rw [abs_of_pos hXpos]; linarith
  have hit : ∀ j' h', 0 ≤ h' → h' < |X| → (R.γ X j' h' = !₂[p, 0] ↔ R.ref j' h' = p) := by
    intro j' h' hh' hlt
    rw [R.ref_eq hX j' hh' hlt, R.pos_eq_iff hX j' hh' p]
  obtain ⟨F, hF0, ⟨jf, hjf⟩, hFmin⟩ := first_hit (R.γ X) (R.speed X hX) (!₂[p, 0])
    ⟨j, h, hh0, (hit j h hh0 (by linarith)).mpr hjp⟩
  have hFh : F ≤ h := hFmin j h hh0 ((hit j h hh0 (by linarith)).mpr hjp)
  refine ⟨F, hF0, hFh.trans hhT, ⟨jf, (hit jf F hF0 (by linarith)).mp hjf⟩, ?_⟩
  intro j' h' hh' hlt hj'
  have := hFmin j' h' hh' ((hit j' h' hh' (by linarith)).mpr hj')
  linarith

/-- The reference trajectory of robot `j` is continuous on every interval `[0, a]` (it is `1`-Lipschitz on `t ≥ 0` by `ref_lip`). -/
theorem ref_cont (j : Fin 2) (a : ℝ) : ContinuousOn (R.ref j) (Set.Icc 0 a) := by
  rw [Metric.continuousOn_iff]
  intro b hb ε hε
  refine ⟨ε, hε, fun x hx hxb => ?_⟩
  rw [Real.dist_eq] at hxb ⊢
  rcases le_total x b with h | h
  · have := R.ref_lip j hx.1 h
    rw [abs_sub_comm]; rw [abs_of_nonpos (by linarith)] at hxb; linarith
  · have := R.ref_lip j hb.1 h
    rw [abs_of_nonneg (by linarith)] at hxb; linarith

/-- **Beyond a first visit nothing is visited yet**: if `p` is first visited at `t`, the point
`η` farther on the same side is not visited by `t`. -/
theorem beyond_unvisited {p t : ℝ} (hp : 0 < |p|) (ht : ∀ j h, 0 ≤ h → h < t → R.ref j h ≠ p)
    {η : ℝ} (hη : 0 < η) : ¬ R.Vis (p + (if 0 < p then η else -η)) t := by
  rintro ⟨j, h, hh0, hht, hj⟩
  have hc := R.ref_cont j h
  have hz := R.ref_zero j
  -- the robot passed `p` at some `h'' ≤ h`
  obtain ⟨h'', hh'', hjp⟩ : ∃ h'' ∈ Set.Icc 0 h, R.ref j h'' = p := by
    by_cases hpos : 0 < p
    · simp only [hpos, ↓reduceIte] at hj
      have := intermediate_value_Icc hh0 hc (show p ∈ Set.Icc (R.ref j 0) (R.ref j h) by
        rw [hz, hj]; constructor <;> linarith)
      exact this
    · simp only [hpos, ↓reduceIte] at hj
      have hp' : p < 0 := by
        rcases lt_or_eq_of_le (not_lt.mp hpos) with h' | h'
        · exact h'
        · rw [h', abs_zero] at hp; linarith
      have := intermediate_value_Icc' hh0 hc (show p ∈ Set.Icc (R.ref j h) (R.ref j 0) by
        rw [hz, hj]; constructor <;> linarith)
      exact this
  have hlip := R.ref_lip j hh''.1 hh''.2
  rw [hj, hjp] at hlip
  have hηle : η ≤ h - h'' := by
    split_ifs at hlip <;> simp [abs_of_pos hη] at hlip <;> linarith
  exact ht j h'' hh''.1 (by linarith) hjp

/-- In case (ii), at a first visit far enough, the fast robot is there. -/
theorem lead_at_first {D0 : ℝ} (hL : R.Lead D0) {p t : ℝ} (hp : D0 ≤ |p|) (ht0 : 0 ≤ t)
    (hj : ∃ j, R.ref j t = p) (hmin : ∀ j h, 0 ≤ h → h < t → R.ref j h ≠ p) : R.ref 0 t = p := by
  obtain ⟨j, hj⟩ := hj
  rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with h | h <;> subst h
  · exact hj
  · obtain ⟨h', hh'0, hh't, hh'p⟩ := hL p hp t ht0 hj
    rcases lt_or_eq_of_le hh't with hlt | heq
    · exact absurd hh'p (hmin 0 h' hh'0 hlt)
    · rw [← heq]; exact hh'p

/-- **Lemma 3.7a.**  In case (ii), for `1 < τ̄` with `τ̄W(1−W) < 1 + 3W` (`W` the fast robot's
progress), arbitrarily far points are first visited after `τ̄|p|`. -/
theorem late_points {D0 τb : ℝ} (hL : R.Lead D0) (hτ1 : 1 < τb)
    (hτ : τb * R.prog 0 * (1 - R.prog 0) < 1 + 3 * R.prog 0) (D : ℝ) :
    ∃ p, D ≤ |p| ∧ 1 ≤ |p| ∧ ¬ R.Vis p (τb * |p|) := by
  by_contra hno
  push Not at hno
  set W := R.prog 0 with hWdef
  have hg := limit_nonneg (fun ε => (τb + ε) * (W + ε) * (1 - (W - ε)) -
      (1 + (W - ε) + (W + ε) + 1 * (W + ε))) (by fun_prop) one_pos (fun ε hε _ => by
    show 0 ≤ _
    obtain ⟨S0, hS00, hS0⟩ := R.prog_eventually 0 hε
    set c2 := τb + ε with hc2
    have hc21 : 0 < c2 - 1 := by linarith
    set B := max (max D D0) (max S0 1) with hB
    have hB1 : 1 ≤ B := (le_max_right _ _).trans (le_max_right _ _)
    obtain ⟨s, hsS, hs0, hθs⟩ := R.prog_frequently 0 hε (B * (c2 - 1) + 1)
    have hs : 0 < s := by nlinarith
    set a := R.ref 0 s with ha
    set d := |a| with hd
    set m := (s + d) / (c2 - 1) with hmdef
    have hmeq : m * (1 * c2 - 1) = 1 * s + d := by rw [hmdef]; field_simp
    have hmB : B ≤ m := by
      rw [hmdef, le_div_iff₀ hc21]; nlinarith [abs_nonneg a]
    have hm0 : 0 < m := by linarith
    set y : ℝ := if 0 ≤ a then -m else m with hy
    have hyabs : |y| = m := by rw [hy]; split_ifs <;> simp [abs_of_pos hm0]
    have hay : |a - y| = d + m := by
      rw [hy, hd]
      split_ifs with h
      · rw [abs_of_nonneg h, sub_neg_eq_add, abs_of_nonneg (by linarith)]
      · rw [not_le] at h
        rw [abs_of_neg h, abs_of_neg (by linarith)]
        ring
    have hyD : D ≤ |y| := by
      rw [hyabs]; exact (le_max_left _ _).trans ((le_max_left _ _).trans hmB)
    have hyD0 : D0 ≤ |y| := by
      rw [hyabs]; exact (le_max_right _ _).trans ((le_max_left _ _).trans hmB)
    obtain ⟨j, h, hh0, hhτ, hjy⟩ := hno y hyD (by rw [hyabs]; linarith)
    -- the fast robot visited `y` at some `h' ≤ h`
    obtain ⟨h', hh'0, hh'h, hh'y⟩ : ∃ h', 0 ≤ h' ∧ h' ≤ h ∧ R.ref 0 h' = y := by
      rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with hj | hj <;> subst hj
      · exact ⟨h, hh0, le_rfl, hjy⟩
      · exact hL y hyD0 h hh0 hjy
    rw [hyabs] at hhτ
    have hh's : h' ≤ s - d - m := by
      rcases le_or_gt h' s with hle | hlt
      · have := R.ref_lip 0 hh'0 hle
        rw [hh'y, ← ha, hay] at this
        linarith
      · exfalso
        have := R.ref_lip 0 hs0 hlt.le
        rw [hh'y, ← ha, abs_sub_comm, hay] at this
        have e : c2 * m = s + d + m := by linarith
        nlinarith
    have hmh : m ≤ h' := by
      have := R.ref_le 0 hh'0; rw [hh'y, hyabs] at this; exact this
    have hW := hS0 h' (by linarith [le_max_left S0 1, le_max_right (max D D0) (max S0 1)])
    rw [hh'y, hyabs] at hW
    have hW0 : 0 ≤ W + ε := by linarith [R.prog_nonneg 0]
    have := step_algebra (σ := 1) (c := c2) (θ := W - ε) (W' := W + ε) hs hθs (by linarith)
      hmeq hW0 (hW.trans (mul_le_mul_of_nonneg_left hh's hW0))
    linarith)
  simp only [add_zero, sub_zero, one_mul] at hg
  linarith

/-! ## Part 8: case (ii) (Lemmas 3.7b, 3.8, Corollary 3.9) and the bound -/

/-- From `∀ η ∈ (0,1), A ≤ B + Kη`, `A ≤ B`. -/
theorem le_of_small {A B K : ℝ} (hK : 0 ≤ K) (h : ∀ η, 0 < η → η < 1 → A ≤ B + K * η) :
    A ≤ B := by
  by_contra hno
  push Not at hno
  set η := min (1 / 2) ((A - B) / (2 * K + 2)) with hηdef
  have hη0 : 0 < η := lt_min (by norm_num) (div_pos (by linarith) (by linarith))
  have hη1 : η < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have h1 := h η hη0 hη1
  have h2 : K * η ≤ K * ((A - B) / (2 * K + 2)) :=
    mul_le_mul_of_nonneg_left (min_le_right _ _) hK
  have h3 : K * ((A - B) / (2 * K + 2)) < A - B := by
    rw [mul_div_assoc', div_lt_iff₀ (by linarith)]
    nlinarith
  linarith

/-- The arithmetic of one `η` (Lemmas 3.7b and 3.8 combined). -/
theorem eta_arith {v T c t P Q q0 η W ε τb : ℝ} (hv0 : 0 < v) (hvT : 1 < v * T) (hTc : T < c)
    (hη : 0 < η) (hW : 0 ≤ W + ε) (hP : 0 ≤ P) (hq0 : 0 ≤ q0)
    (hq0W : q0 ≤ (W + ε) * (t - P - q0))
    (h38 : 2 * t + (P + Q + 2 * η) / v ≤ T * (P + Q + 2 * η)) (hQ : Q < q0 + η)
    (hQ0 : 0 ≤ Q) (hPt : P ≤ t / τb) :
    2 * v * t * (1 + W + ε) ≤ (v * c - 1) * (t / τb + (W + ε) * t) +
      (3 * (v * c - 1) * (1 + W + ε)) * η := by
  set L := P + Q + 2 * η with hL
  have hL0 : 0 ≤ L := by rw [hL]; linarith
  have e1 : L / v * v = L := by field_simp
  have h1 : 2 * v * t ≤ (v * T - 1) * L := by
    have := mul_le_mul_of_nonneg_right h38 hv0.le
    nlinarith
  have hvc : 0 < v * c - 1 := by nlinarith
  have h2 : (v * T - 1) * L ≤ (v * c - 1) * (P + q0 + 3 * η) := by
    have a1 : (v * T - 1) * L ≤ (v * T - 1) * (P + q0 + 3 * η) :=
      mul_le_mul_of_nonneg_left (by rw [hL]; linarith) (by linarith)
    have a2 : (v * T - 1) * (P + q0 + 3 * η) ≤ (v * c - 1) * (P + q0 + 3 * η) :=
      mul_le_mul_of_nonneg_right (by nlinarith) (by linarith)
    linarith
  have h3 : (P + q0) * (1 + W + ε) ≤ P + (W + ε) * t := by nlinarith
  have h4 : 2 * v * t * (1 + W + ε) ≤ (v * c - 1) * (P + q0 + 3 * η) * (1 + W + ε) :=
    mul_le_mul_of_nonneg_right (h1.trans h2) (by linarith)
  have h5 : (v * c - 1) * (P + q0 + 3 * η) * (1 + W + ε) ≤
      (v * c - 1) * (P + (W + ε) * t) + (3 * (v * c - 1) * (1 + W + ε)) * η := by
    have := mul_le_mul_of_nonneg_left h3 hvc.le
    nlinarith
  have h6 : (v * c - 1) * (P + (W + ε) * t) ≤ (v * c - 1) * (t / τb + (W + ε) * t) :=
    mul_le_mul_of_nonneg_left (by linarith) hvc.le
  linarith

/-- The arithmetic after `η → 0`: divide by `t`, multiply by `τb`. -/
theorem eps_arith {v c t W ε τb : ℝ} (ht : 0 < t) (hτb : 0 < τb)
    (hA : 2 * v * t * (1 + W + ε) ≤ (v * c - 1) * (t / τb + (W + ε) * t)) :
    2 * v * (1 + W + ε) * τb ≤ (v * c - 1) * (1 + (W + ε) * τb) := by
  have e : (v * c - 1) * (t / τb + (W + ε) * t) * τb =
      t * ((v * c - 1) * (1 + (W + ε) * τb)) := by field_simp
  have h1 : t * (2 * v * (1 + W + ε) * τb) ≤ t * ((v * c - 1) * (1 + (W + ε) * τb)) := by
    have := mul_le_mul_of_nonneg_right hA hτb.le
    rw [e] at this
    linarith [show 2 * v * t * (1 + W + ε) * τb = t * (2 * v * (1 + W + ε) * τb) by ring]
  exact le_of_mul_le_mul_left h1 ht

/-- The final contradiction of case (ii): `(vc − 1)(1 + WF) ≥ 2v(1+W)F` with `F = f(W)` is false
for `v < W < W*` and `c < τ*`. -/
theorem final_arith {v c W F : ℝ} (hv0 : 0 < v) (hv3 : v ≤ 1 / 3) (hvW : v < W) (hWS : W < WS v)
    (hcτ : c < tauS v) (hFeq : F * (W * (1 - W)) = 1 + 3 * W)
    (hg : 2 * v * (1 + W) * F ≤ (v * c - 1) * (1 + W * F)) : False := by
  have hW0 : 0 < W := lt_trans hv0 hvW
  have hv1 : v < 1 := by linarith
  have hW1 : W < 1 := by
    have : WS v ≤ 1 := by unfold WS; rw [div_le_one (by linarith)]; linarith
    linarith
  have hWW : 0 < W * (1 - W) := mul_pos hW0 (by linarith)
  -- multiply by `W(1−W)`: `2v(1+W)(1+3W) ≤ (vc−1)(W(1−W) + W(1+3W)) = (vc−1)·2W(1+W)`
  have h1 : 2 * v * (1 + W) * (1 + 3 * W) ≤ (v * c - 1) * (2 * W * (1 + W)) := by
    have := mul_le_mul_of_nonneg_right hg hWW.le
    have e1 : 2 * v * (1 + W) * F * (W * (1 - W)) = 2 * v * (1 + W) * (1 + 3 * W) := by
      rw [show 2 * v * (1 + W) * F * (W * (1 - W)) = 2 * v * (1 + W) * (F * (W * (1 - W))) by
        ring, hFeq]
    have e2 : (v * c - 1) * (1 + W * F) * (W * (1 - W)) = (v * c - 1) * (2 * W * (1 + W)) := by
      have : W * F * (W * (1 - W)) = W * (1 + 3 * W) := by
        rw [show W * F * (W * (1 - W)) = W * (F * (W * (1 - W))) by ring, hFeq]
      nlinarith
    linarith
  have h2 : v * (1 + 3 * W) ≤ (v * c - 1) * W := by
    have h1' : (2 * (1 + W)) * (v * (1 + 3 * W)) ≤ (2 * (1 + W)) * ((v * c - 1) * W) := by
      nlinarith
    exact le_of_mul_le_mul_left h1' (by linarith)
  have hτ : v * tauS v = (1 + 3 * v) / (1 - v) := by unfold tauS; field_simp
  have hvc : v * c < (1 + 3 * v) / (1 - v) := by rw [← hτ]; exact mul_lt_mul_of_pos_left hcτ hv0
  have hvc' : v * c * (1 - v) < 1 + 3 * v := by
    have := mul_lt_mul_of_pos_right hvc (show 0 < 1 - v by linarith)
    rwa [div_mul_cancel₀ _ (show (1 : ℝ) - v ≠ 0 by linarith)] at this
  have hWS' : W * (1 + 3 * v) < 1 - v := by
    have := hWS; unfold WS at this; rwa [lt_div_iff₀ (by linarith)] at this
  -- `v + W + 3vW ≤ vcW`, times `(1 − v)`: `< W(1+3v)`; i.e. `W(1+3v) > (1−v)` — contradiction
  have h3 : (v + W + 3 * v * W) * (1 - v) ≤ v * c * W * (1 - v) :=
    mul_le_mul_of_nonneg_right (by nlinarith) (by linarith)
  have h4 : v * c * W * (1 - v) < W * (1 + 3 * v) := by
    have := mul_lt_mul_of_pos_left hvc' hW0
    nlinarith
  nlinarith

/-- The fixed-`ε` part of case (ii). -/
theorem case_ii_eps {c D0 ε : ℝ} (hv3 : R.v ≤ 1 / 3) (hTc : R.T < c) (hvc : 1 < R.v * c)
    (hL : R.Lead D0) (hle : R.prog 1 ≤ R.prog 0) (hW0 : 0 < R.prog 0) (hW1 : R.prog 0 < 1)
    {F : ℝ} (hFeq : F * (R.prog 0 * (1 - R.prog 0)) = 1 + 3 * R.prog 0)
    (hε : 0 < ε) (hεF : 1 < F - ε) :
    2 * R.v * (1 + R.prog 0 + ε) * (F - ε) ≤
      (R.v * c - 1) * (1 + (R.prog 0 + ε) * (F - ε)) := by
  have hv0 := R.hv0
  set W := R.prog 0 with hWdef
  have hmax : max (R.prog 0) (R.prog 1) = W := max_eq_left hle
  have hWW : 0 < W * (1 - W) := mul_pos hW0 (by linarith)
  have hT0 : 0 < R.T := by
    have := R.vT_gt
    by_contra hT; push Not at hT; nlinarith
  set τb := F - ε with hτbdef
  have hτ1 : 1 < τb := hεF
  have hτ : τb * W * (1 - W) < 1 + 3 * W := by
    have : τb * W * (1 - W) = F * (W * (1 - W)) - ε * (W * (1 - W)) := by ring
    nlinarith
  obtain ⟨Sε, hSε⟩ := R.both_eventually hε
  rw [hmax] at hSε
  set B0 := max (max D0 Sε) 1 with hB0
  have hB01 : 1 ≤ B0 := le_max_right _ _
  have hD0B : D0 ≤ B0 := (le_max_left _ _).trans (le_max_left _ _)
  have hSB : Sε ≤ B0 := (le_max_right _ _).trans (le_max_left _ _)
  obtain ⟨p, hpD, hp1, hpnv⟩ := R.late_points hL hτ1 hτ (R.T * (B0 + 2) + 1)
  obtain ⟨t, ht0, -, hvis, hmin⟩ := R.first_visit hp1
  have htlate : τb * |p| < t := by
    by_contra hno; push Not at hno
    obtain ⟨j, hj⟩ := hvis
    exact hpnv ⟨j, t, ht0, hno, hj⟩
  have hpt : |p| < t := by nlinarith
  have hT1 : 1 < R.T := by have := R.vT_gt; have := R.hv1; nlinarith
  have hD0p : D0 ≤ |p| := by nlinarith
  have hR : R.ref 0 t = p := R.lead_at_first hL hD0p ht0 hvis hmin
  have hp0 : p ≠ 0 := by intro h; rw [h, abs_zero] at hp1; linarith
  set σp : ℝ := if 0 < p then 1 else -1 with hσp
  have hσabs : ∀ q, |-σp * q| = |q| := by
    intro q; rw [hσp]; split_ifs <;> simp
  set Sset : Set ℝ := {q | 1 ≤ q ∧ R.Vis (-σp * q) t} with hSset
  have hbdd : BddAbove Sset := ⟨t, fun q ⟨hq1, j, h, hh0, hht, hj⟩ => by
    have := R.ref_le j hh0
    rw [hj, hσabs, abs_of_pos (by linarith)] at this
    linarith⟩
  set q1 := t / R.T with hq1def
  have hq1 : B0 + 2 ≤ q1 := by rw [hq1def, le_div_iff₀ hT0]; nlinarith
  have hq1mem : q1 ∈ Sset := by
    refine ⟨by linarith, ?_⟩
    have := R.vis_deadline (y := -σp * q1) (by rw [hσabs, abs_of_pos (by linarith)]; linarith)
    rw [hσabs, abs_of_pos (by linarith), hq1def, mul_div_cancel₀ _ hT0.ne'] at this
    exact this
  set Q := sSup Sset with hQdef
  have hQ1 : q1 ≤ Q := le_csSup hbdd hq1mem
  have hmain : ∀ η, 0 < η → η < 1 →
      2 * R.v * t * (1 + W + ε) ≤ (R.v * c - 1) * (t / τb + (W + ε) * t) +
        (3 * (R.v * c - 1) * (1 + W + ε)) * η := by
    intro η hη hη1
    obtain ⟨q0, ⟨hq01, j0, h0, hh00, hh0t, hj0⟩, hq0⟩ :=
      exists_lt_of_lt_csSup ⟨q1, hq1mem⟩ (show Q - η < Q by linarith)
    have hq0B : B0 + 1 ≤ q0 := by linarith
    have hq0D0 : D0 ≤ |-σp * q0| := by rw [hσabs, abs_of_pos (by linarith)]; linarith
    obtain ⟨h1, hh10, hh1t, hj1⟩ : ∃ h1, 0 ≤ h1 ∧ h1 ≤ t ∧ R.ref 0 h1 = -σp * q0 := by
      rcases Fin.exists_fin_two.mp ⟨j0, rfl⟩ with hj | hj <;> subst hj
      · exact ⟨h0, hh00, hh0t, hj0⟩
      · obtain ⟨h', hh'0, hh'h, hh'⟩ := hL _ hq0D0 h0 hh00 hj0
        exact ⟨h', hh'0, hh'h.trans hh0t, hh'⟩
    have hdist : |p - -σp * q0| = |p| + q0 := by
      rw [hσp]; split_ifs with h
      · rw [abs_of_pos h, abs_of_pos (by linarith)]; ring
      · have hn : p < 0 := lt_of_le_of_ne (not_lt.mp h) hp0
        rw [abs_of_neg hn, show p - -(-1) * q0 = -(-p + q0) by ring, abs_neg,
          abs_of_pos (by linarith)]
    have htrav : |p| + q0 ≤ t - h1 := by
      have := R.ref_lip 0 hh10 hh1t
      rw [hR, hj1, hdist] at this
      exact this
    have hq0h1 : q0 ≤ h1 := by
      have := R.ref_le 0 hh10; rw [hj1, hσabs, abs_of_pos (by linarith)] at this; exact this
    have hq0W : q0 ≤ (W + ε) * (t - |p| - q0) := by
      have := hSε h1 (by linarith) 0
      rw [hj1, hσabs, abs_of_pos (by linarith)] at this
      exact this.trans (mul_le_mul_of_nonneg_left (by linarith) (by linarith [R.prog_nonneg 0]))
    have hy1 := R.beyond_unvisited (p := p) (t := t) (by linarith) hmin hη
    have hy1abs : |p + (if 0 < p then η else -η)| = |p| + η := by
      split_ifs with h
      · rw [abs_of_pos h, abs_of_pos (by linarith)]
      · have hn : p < 0 := lt_of_le_of_ne (not_lt.mp h) hp0
        rw [abs_of_neg hn, abs_of_neg (by linarith)]; ring
    have hy2 : ¬ R.Vis (-σp * (Q + η)) t := by
      intro hv
      have := le_csSup hbdd (show Q + η ∈ Sset from ⟨by linarith, hv⟩)
      linarith
    have r1 := R.reach (y := p + (if 0 < p then η else -η)) (by rw [hy1abs]; linarith) ht0 hy1
    have r2 := R.reach (y := -σp * (Q + η)) (by rw [hσabs, abs_of_pos (by linarith)]; linarith)
      ht0 hy2
    rw [hy1abs] at r1
    rw [hσabs, abs_of_pos (show 0 < Q + η by linarith)] at r2
    have hsep : |p| + Q + 2 * η ≤ |p + (if 0 < p then η else -η) - R.ref 1 t| +
        |-σp * (Q + η) - R.ref 1 t| := by
      have e : |(p + (if 0 < p then η else -η)) - -σp * (Q + η)| = |p| + Q + 2 * η := by
        rw [hσp]; split_ifs with h
        · rw [abs_of_pos (by linarith), abs_of_pos h]; ring
        · have hn : p < 0 := lt_of_le_of_ne (not_lt.mp h) hp0
          rw [show p + -η - -(-1) * (Q + η) = -(-p + Q + 2 * η) by ring, abs_neg,
            abs_of_pos (by linarith), abs_of_neg hn]
      rw [← e]
      have := abs_sub_le (p + (if 0 < p then η else -η)) (R.ref 1 t) (-σp * (Q + η))
      rw [abs_sub_comm (R.ref 1 t)] at this
      exact this
    have h38 : 2 * t + (|p| + Q + 2 * η) / R.v ≤ R.T * (|p| + Q + 2 * η) := by
      have hsum : (|p| + Q + 2 * η) / R.v ≤
          |p + (if 0 < p then η else -η) - R.ref 1 t| / R.v +
            |-σp * (Q + η) - R.ref 1 t| / R.v := by
        rw [← add_div]; exact div_le_div_of_nonneg_right hsep hv0.le
      have e : R.T * (|p| + η) + R.T * (Q + η) = R.T * (|p| + Q + 2 * η) := by ring
      linarith
    exact eta_arith hv0 R.vT_gt hTc hη (by linarith [R.prog_nonneg 0]) (abs_nonneg p)
      (by linarith) hq0W h38 (by linarith) (by linarith)
      (by rw [le_div_iff₀ (by linarith)]; linarith)
  have hK : 0 ≤ 3 * (R.v * c - 1) * (1 + W + ε) := by
    have : 0 < R.v * c - 1 := by linarith
    have : 0 ≤ W := R.prog_nonneg 0
    positivity
  exact eps_arith (by linarith) (by linarith) (le_of_small hK hmain)

end BRuns

/-- The runs of a **face-to-face** strategy: the wireless runs, and the face-to-face causality. -/
structure SRuns extends BRuns where
  causal : ∀ x y, 1 ≤ |x| → 1 ≤ |y| → F2FCausal (γ x) (γ y) !₂[x, 0] !₂[y, 0]

namespace SRuns

open BRuns

variable (R : SRuns)

/-! ## Part 2: the step ([Bampas2019Speeds] Lemma 3.3, one instance) -/

/-- **The step.**  Robot `i` of speed `σ` is at distance `d` at time `s` in the reference
trajectory; with `m = (σs + d)/(σc − 1) ≥ 1` (`T < c`), the point at distance `m` on the other side
was visited by `s − d − m`: the robot could not reach it by its deadline `T m < c m` from where it
is, so it must have been told, and the news travels at unit speed. -/
theorem step (σ c : ℝ) (i : Fin 2) (hσ : ∀ x, 1 ≤ |x| → SpeedBounded σ (R.γ x i))
    (hσ0 : 0 < σ) (hσc : 1 < σ * c) (hTc : R.T < c) {s : ℝ} (hs0 : 0 ≤ s)
    (hm : 1 ≤ (σ * s + |R.ref i s|) / (σ * c - 1)) :
    R.Vis (if 0 ≤ R.ref i s then -((σ * s + |R.ref i s|) / (σ * c - 1))
        else (σ * s + |R.ref i s|) / (σ * c - 1))
      (s - |R.ref i s| - (σ * s + |R.ref i s|) / (σ * c - 1)) := by
  set a := R.ref i s with ha
  set d := |a| with hd
  set m := (σ * s + d) / (σ * c - 1) with hmdef
  set y : ℝ := if 0 ≤ a then -m else m with hy
  have hd0 : 0 ≤ d := abs_nonneg a
  have hc1 : 0 < σ * c - 1 := by linarith
  have hmσ : σ * c * m = σ * s + d + m := by
    have : m * (σ * c - 1) = σ * s + d := by rw [hmdef]; field_simp
    linarith
  have hm0 : 0 < m := by linarith
  have hyabs : |y| = m := by rw [hy]; split_ifs <;> simp [abs_of_pos hm0]
  have hy1 : 1 ≤ |y| := by rw [hyabs]; exact hm
  have hay : |a - y| = d + m := by
    rw [hy, hd]
    split_ifs with h
    · rw [abs_of_nonneg h, sub_neg_eq_add, abs_of_nonneg (by linarith)]
    · rw [not_le] at h
      rw [abs_of_neg h, abs_of_neg (by linarith)]
      ring
  set X := s + 1 with hXdef
  have hX : 1 ≤ |X| := by rw [abs_of_pos (by linarith)]; linarith
  have hXs : s < |X| := by rw [abs_of_pos (by linarith)]; linarith
  have haX : R.pos X i s = a := (R.ref_eq hX i hs0 hXs).symm
  obtain ⟨Fb, hFb0, ⟨jb, hjb⟩, hFb⟩ := R.first_own hy1
  have h0 : ∀ j, R.γ X j 0 = R.γ y j 0 := fun j => by rw [R.start X hX, R.start y hy1]
  have hc' := R.causal X y hX hy1
  have hsa := R.speed X hX
  have hsb := R.speed y hy1
  have hdist_p : dist (R.γ X i s) (!₂[y, 0]) = d + m := by
    rw [dist_on_line (R.line X hX i s hs0) (by simp), lp_zero]
    show |R.pos X i s - y| = d + m
    rw [haX, hay]
  rcases agree_or_cone hsa hsb h0 (R.hit_late hX) hFb hc' i s with hagree | ⟨D, hD0, hDs, -, hcone⟩
  · obtain ⟨t, ht0, htT, hty⟩ := R.solve y hy1 i
    rw [hyabs] at htT
    have hTm : R.T * m < c * m := mul_lt_mul_of_pos_right hTc hm0
    by_cases hts : s ≤ t
    · exfalso
      have h1 := hσ y hy1 s t hs0 hts
      rw [← hagree s hs0 le_rfl, hty, hdist_p] at h1
      have e1 : σ * c * m ≤ σ * t := by linarith
      have e2 : σ * t ≤ σ * (R.T * m) := mul_le_mul_of_nonneg_left htT hσ0.le
      have e3 : σ * (R.T * m) < σ * (c * m) := mul_lt_mul_of_pos_left hTm hσ0
      nlinarith
    · rw [not_le] at hts
      have hXt : R.γ X i t = !₂[y, 0] := (hagree t ht0 hts.le).trans hty
      have h1 := lip_le (hsa i) ht0 hts.le
      rw [hXt, hdist_p] at h1
      refine ⟨i, t, ht0, by linarith, ?_⟩
      rw [R.ref_eq hX i ht0 (by linarith)]
      exact (R.pos_eq_iff hX i ht0 y).mp hXt
  · rcases hcone with hcX | hcy
    · exfalso
      have := dist_nonneg (x := R.γ X i D) (y := !₂[X, 0])
      linarith
    · have h1 := lip_le (hsa i) hD0 hDs
      have htri := dist_triangle (R.γ X i s) (R.γ X i D) (!₂[y, 0])
      rw [hdist_p] at htri
      have hFbs : Fb ≤ s - d - m := by linarith
      have hFb1 : m ≤ Fb := by
        have := R.pos_le hy1 jb hFb0
        rw [(R.pos_eq_iff hy1 jb hFb0 y).mp hjb, hyabs] at this
        exact this
      have hpos : 0 < min |X| Fb := lt_min (by linarith) (by linarith)
      have hagb := agree_before hsa hsb h0 (R.hit_late hX) hFb hc' hpos jb hFb0
        (le_min (by linarith) le_rfl)
      refine ⟨jb, Fb, hFb0, hFbs, ?_⟩
      rw [R.ref_eq hX jb hFb0 (by linarith)]
      exact (R.pos_eq_iff hX jb hFb0 y).mp (hagb.trans hjb)

/-! ## Part 4: Lemma 3.3, finite -/

/-- **Lemma 3.3, finite.**  If robot `Γ` (speed `σ`) is at ratio `≥ θ` at arbitrarily late
times, and eventually every robot is at ratio `≤ W'`, then
`σ + θ + W' + σW' ≤ σcW'(1 − θ)`. -/
theorem lemma33 (σ c θ W' : ℝ) (Γ : Fin 2) (hσ : ∀ x, 1 ≤ |x| → SpeedBounded σ (R.γ x Γ))
    (hσ0 : 0 < σ) (hσc : 1 < σ * c) (hTc : R.T < c)
    (hfreq : ∀ S, ∃ s, S ≤ s ∧ 0 ≤ s ∧ θ * s ≤ |R.ref Γ s|)
    (hev : ∃ S, ∀ h, S ≤ h → ∀ j, |R.ref j h| ≤ W' * h) :
    σ + θ + W' + σ * W' ≤ σ * c * W' * (1 - θ) := by
  obtain ⟨S0, hS0⟩ := hev
  set B := max S0 1 with hB
  have hB1 : 1 ≤ B := le_max_right _ _
  have hc1 : 0 < σ * c - 1 := by linarith
  obtain ⟨s, hsS, hs0, hθs⟩ := hfreq (B * (σ * c - 1) / σ + 1)
  have hBpos : 0 < B * (σ * c - 1) / σ := by positivity
  have hs : 0 < s := by linarith
  set d := |R.ref Γ s| with hd
  set m := (σ * s + d) / (σ * c - 1) with hmdef
  have hmeq : m * (σ * c - 1) = σ * s + d := by rw [hmdef]; field_simp
  have hmB : B ≤ m := by
    rw [hmdef, le_div_iff₀ hc1]
    have : B * (σ * c - 1) ≤ σ * s := by
      have := (div_le_iff₀ hσ0).mp (show B * (σ * c - 1) / σ ≤ s by linarith)
      linarith
    linarith [abs_nonneg (R.ref Γ s)]
  obtain ⟨j, h, hh0, hhs, hjy⟩ := R.step σ c Γ hσ hσ0 hσc hTc hs0 (by linarith)
  have hym : |R.ref j h| = m := by
    have hm0 : 0 < m := by linarith
    rw [hjy]; split_ifs
    · rw [abs_neg]; exact abs_of_pos hm0
    · exact abs_of_pos hm0
  have hmh : m ≤ h := by rw [← hym]; exact R.ref_le j hh0
  have hW := hS0 h (by linarith [le_max_left S0 1]) j
  rw [hym] at hW
  have hW0 : 0 ≤ W' := by
    by_contra hneg; push Not at hneg
    have : W' * h < 0 := mul_neg_of_neg_of_pos hneg (by linarith)
    linarith
  have hmW : m ≤ W' * (s - d - m) := hW.trans (mul_le_mul_of_nonneg_left hhs hW0)
  exact step_algebra hs hθs hσc hmeq hW0 hmW

/-- **Corollaries 3.4 and 3.5.**  With `T < c < τ*` and `v ≤ 1/3`: the fast robot leads
(`prog 1 ≤ prog 0`), and its progress `W` satisfies `cW(1−W) ≥ 1 + 3W` and `v < W < W*`. -/
theorem cor35 {c : ℝ} (hv3 : R.v ≤ 1 / 3) (hTc : R.T < c) (hcτ : c < tauS R.v)
    (hvc : 1 < R.v * c) :
    R.prog 1 ≤ R.prog 0 ∧ 1 + 3 * R.prog 0 ≤ c * R.prog 0 * (1 - R.prog 0) ∧
      R.v < R.prog 0 ∧ R.prog 0 < WS R.v := by
  have hv0 := R.hv0
  set W := max (R.prog 0) (R.prog 1) with hWdef
  have hc1 : 1 < c := by
    have := R.hv1; nlinarith
  have hW0 : 0 ≤ W := (R.prog_nonneg 0).trans (le_max_left _ _)
  -- the key inequality for the robot achieving `W`
  have key : 1 + 3 * W ≤ c * W * (1 - W) := by
    rcases le_total (R.prog 1) (R.prog 0) with hle | hle
    · have hW : W = R.prog 0 := max_eq_left hle
      have hg := limit_nonneg (fun ε => c * (W + ε) * (1 - (W - ε)) -
          (1 + (W - ε) + (W + ε) + 1 * (W + ε))) (by fun_prop) one_pos (fun ε hε _ => by
        have := R.lemma33 1 c (W - ε) (W + ε) 0 (fun x hx => R.speed x hx 0) one_pos (by linarith) hTc
          (fun S => by
            obtain ⟨t, h1, h2, h3⟩ := R.prog_frequently 0 hε S
            exact ⟨t, h1, h2, by rw [hW]; exact h3⟩)
          (R.both_eventually hε)
        show 0 ≤ _
        linarith)
      simp only [add_zero, sub_zero, one_mul] at hg
      nlinarith
    · have hW : W = R.prog 1 := max_eq_right hle
      have hWv : W ≤ R.v := hW ▸ R.prog_slow
      have hg := limit_nonneg (fun ε => R.v * c * (W + ε) * (1 - (W - ε)) -
          (R.v + (W - ε) + (W + ε) + R.v * (W + ε))) (by fun_prop) one_pos (fun ε hε _ => by
        have := R.lemma33 R.v c (W - ε) (W + ε) 1 (R.slow) hv0 hvc hTc
          (fun S => by
            obtain ⟨t, h1, h2, h3⟩ := R.prog_frequently 1 hε S
            exact ⟨t, h1, h2, by rw [hW]; exact h3⟩)
          (R.both_eventually hε)
        show 0 ≤ _
        linarith)
      simp only [add_zero, sub_zero] at hg
      have hv1 := R.hv1
      have : R.v * (1 + 3 * W) ≤ R.v * (c * W * (1 - W)) := by nlinarith
      exact le_of_mul_le_mul_left this hv0
  -- the quadratic
  have hv1' : R.v < 1 := by linarith
  have hWS : R.v ≤ WS R.v := by
    unfold WS; rw [le_div_iff₀ (by linarith)]; nlinarith
  have hτ : 0 < tauS R.v := by unfold tauS; apply div_pos (by linarith); nlinarith
  have hpos : 0 < W * (1 - W) := by
    by_contra hno; push Not at hno
    have : c * W * (1 - W) ≤ 0 := by
      have := mul_nonpos_of_nonneg_of_nonpos (by linarith : (0:ℝ) ≤ c) hno
      linarith [show c * W * (1 - W) = c * (W * (1 - W)) by ring]
    linarith
  have hlt : 1 + 3 * W < tauS R.v * W * (1 - W) := by
    have : c * (W * (1 - W)) < tauS R.v * (W * (1 - W)) := mul_lt_mul_of_pos_right hcτ hpos
    nlinarith
  have hq := quad_id hv0 hv1' W
  have hneg : (W - R.v) * (W - WS R.v) < 0 := by
    have : 0 < tauS R.v * ((W - R.v) * (W - WS R.v)) * (-1) := by nlinarith
    nlinarith
  have hvW : R.v < W ∧ W < WS R.v := by
    rcases lt_or_ge W R.v with h | h
    · have : 0 < (W - R.v) * (W - WS R.v) := mul_pos_of_neg_of_neg (by linarith) (by linarith)
      linarith
    · rcases lt_or_ge W (WS R.v) with h' | h'
      · refine ⟨lt_of_le_of_ne h ?_, h'⟩
        intro heq; rw [← heq] at hneg; simp at hneg
      · have : 0 ≤ (W - R.v) * (W - WS R.v) := mul_nonneg (by linarith) (by linarith)
        linarith
  have hle : R.prog 1 ≤ R.prog 0 := by
    by_contra hno; push Not at hno
    have : W = R.prog 1 := max_eq_right hno.le
    have := R.prog_slow
    linarith [hvW.1]
  have hW : W = R.prog 0 := max_eq_left hle
  rw [hW] at key hvW
  exact ⟨hle, key, hvW.1, hvW.2⟩

/-! ## Part 6: the dichotomy and case (i) (Corollary 3.6) -/

/-- **Case (i) is impossible**: if the slow robot is at ratio `≥ 1/c` at arbitrarily late times,
Lemma 3.3 for it contradicts `W < W*` and `c < τ*`. -/
theorem case_i {c : ℝ} (hv3 : R.v ≤ 1 / 3) (hTc : R.T < c) (hcτ : c < tauS R.v)
    (hvc : 1 < R.v * c)
    (hfar : ∀ S, ∃ s, S ≤ s ∧ 0 ≤ s ∧ (1 / c) * s ≤ |R.ref 1 s|) : False := by
  have hv0 := R.hv0
  obtain ⟨hle, -, hvW, hWS⟩ := R.cor35 hv3 hTc hcτ hvc
  set W := R.prog 0 with hWdef
  have hmax : max (R.prog 0) (R.prog 1) = W := max_eq_left hle
  have hc1 : 1 < c := by have := R.hv1; nlinarith
  have hg := limit_nonneg (fun ε => R.v * c * (W + ε) * (1 - 1 / c) -
      (R.v + 1 / c + (W + ε) + R.v * (W + ε))) (by fun_prop) one_pos (fun ε hε _ => by
    have := R.lemma33 R.v c (1 / c) (W + ε) 1 (R.slow) hv0 hvc hTc hfar
      (by obtain ⟨S, hS⟩ := R.both_eventually hε; rw [hmax] at hS; exact ⟨S, hS⟩)
    show 0 ≤ _
    linarith)
  simp only [add_zero] at hg
  -- `W (vc − 1 − 2v) ≥ v + 1/c`
  have hc0 : 0 < c := by linarith
  have key : R.v + 1 / c ≤ W * (R.v * c - 1 - 2 * R.v) := by
    have e : R.v * c * W * (1 - 1 / c) = W * (R.v * c - R.v) := by field_simp
    nlinarith
  -- but `W* (vc − 1 − 2v) < v + 1/c` for `c < τ*`
  have hv1' : R.v < 1 := by linarith
  have hτ : 0 < tauS R.v := by unfold tauS; apply div_pos (by linarith); nlinarith
  have hWS0 : 0 < WS R.v := by unfold WS; apply div_pos <;> linarith
  have hid : WS R.v * (R.v * c - 1 - 2 * R.v) - R.v - 1 / c =
      (c - tauS R.v) * (WS R.v * R.v + 1 / (c * tauS R.v)) := by
    unfold WS tauS
    have : 1 - R.v ≠ 0 := by linarith
    have : 1 + 3 * R.v ≠ 0 := by linarith
    field_simp
    ring
  have hneg : WS R.v * (R.v * c - 1 - 2 * R.v) - R.v - 1 / c < 0 := by
    rw [hid]
    apply mul_neg_of_neg_of_pos (by linarith)
    positivity
  have hpos : 0 < R.v + 1 / c := by positivity
  rcases le_or_gt (R.v * c - 1 - 2 * R.v) 0 with hk | hk
  · have : W * (R.v * c - 1 - 2 * R.v) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) hk
    linarith
  · have : W * (R.v * c - 1 - 2 * R.v) < WS R.v * (R.v * c - 1 - 2 * R.v) :=
      mul_lt_mul_of_pos_right hWS hk
    linarith

/-- **Case (ii) is impossible.** -/
theorem case_ii {c D0 : ℝ} (hv3 : R.v ≤ 1 / 3) (hTc : R.T < c) (hcτ : c < tauS R.v)
    (hvc : 1 < R.v * c) (hL : R.Lead D0) : False := by
  have hv0 := R.hv0
  obtain ⟨hle, -, hvW, hWS⟩ := R.cor35 hv3 hTc hcτ hvc
  have hW0 : 0 < R.prog 0 := lt_trans hv0 hvW
  have hW1 : R.prog 0 < 1 := by
    have : WS R.v ≤ 1 := by unfold WS; rw [div_le_one (by linarith)]; linarith
    linarith
  have hWW : 0 < R.prog 0 * (1 - R.prog 0) := mul_pos hW0 (by linarith)
  set F := (1 + 3 * R.prog 0) / (R.prog 0 * (1 - R.prog 0)) with hFdef
  have hFeq : F * (R.prog 0 * (1 - R.prog 0)) = 1 + 3 * R.prog 0 := by
    rw [hFdef, div_mul_cancel₀ _ hWW.ne']
  have hF1 : 1 < F := by rw [hFdef, lt_div_iff₀ hWW]; nlinarith
  set ε0 := min 1 ((F - 1) / 2) with hε0
  have hε00 : 0 < ε0 := lt_min one_pos (by linarith)
  have hg := limit_nonneg (fun ε => (R.v * c - 1) * (1 + (R.prog 0 + ε) * (F - ε)) -
      2 * R.v * (1 + R.prog 0 + ε) * (F - ε)) (by fun_prop) hε00 (fun ε hε hεlt => by
    show 0 ≤ _
    have hεF : ε < (F - 1) / 2 := lt_of_lt_of_le hεlt (min_le_right _ _)
    have := R.case_ii_eps hv3 hTc hvc hL hle hW0 hW1 hFeq hε (by linarith)
    linarith)
  simp only [add_zero, sub_zero] at hg
  exact final_arith hv0 hv3 hvW hWS hcτ hFeq (by linarith)

/-- **The lower bound** ([Bampas2019Speeds] Proposition 3.10, `v ≤ 1/3`): `T ≥ τ*`. -/
theorem tau_le (hv3 : R.v ≤ 1 / 3) : tauS R.v ≤ R.T := by
  by_contra h
  push Not at h
  set c := (R.T + tauS R.v) / 2 with hc
  have hTc : R.T < c := by rw [hc]; linarith
  have hcτ : c < tauS R.v := by rw [hc]; linarith
  have hvc : 1 < R.v * c := by
    have := R.vT_gt
    have : R.v * R.T < R.v * c := mul_lt_mul_of_pos_left hTc R.hv0
    linarith
  rcases R.dichotomy hTc with ⟨D0, hL⟩ | hfar
  · exact R.case_ii hv3 hTc hcτ hvc hL
  · exact R.case_i hv3 hTc hcτ hvc hfar

end SRuns

end MobilityMatters.Survey.LinearSearch.TwoSpeedsChain

#print axioms MobilityMatters.Survey.LinearSearch.TwoSpeedsChain.SRuns.tau_le
