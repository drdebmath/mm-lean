module

public import MobilityMatters.Survey.Evacuation.Models.LineWeightedF2f

@[expose] public section

/-!
# Search in geometric domains: the missed-rendezvous reading of face-to-face communication

Hub task #795 (engine finding SE-f2f-absence, ruling of hub task #437, 21 Nov 2026; Step-1
contract approved by the coordinator on 8 Dec 2026).

Under `communication = f2f` and `faults = none` the composed engine (`Compose.CommOk` with
`Faults/None.lean`, `newsReaches`) lets the motion of a robot differ between two instances of the
same shape only after a meeting, in one run, with a robot that has found the exit in that run.
A rendezvous that happens in one run and not in the other is not news there, so a strategy that
changes course because a scheduled partner failed to appear (a *missed rendezvous*) is not
admissible.  The source strategy of [Georgiou2023WeightedLine] (Def. 4.3 and Lemma 4.4, p. 8;
Lemmas 4.8–4.9, pp. 11–12; Thm 4.10, p. 13) is such a strategy: after an expected meeting fails,
the robot that did not find the exit continues in the same direction.

This file adds, **as a component only** (no model or claim file is rebound here), the source
reading: a strategy fixes once, from the public weight `W` only (`SameShape` compares only equal
weights, `Core.lean`), a nominal pre-discovery plan and a schedule of rendezvous both robots attend
in that plan (`Plan`).  The motion of robot `i` at time `s` may then also differ when a scheduled
partner was present at the rendezvous point in one run and, in the other run, had followed its
nominal path until it visited the exit at a time `v` before the rendezvous and stayed there
(`Missed`); the receiver `i` was at the rendezvous point with the same history in both runs.
The positive-news clause of `Compose.CommOk` is kept as the other disjunct (`CommOkMissed`), the
plan is quantified outside the compared worlds (`AdmissibleMissed`), and every other conjunct of
`Compose.Admissible`, as well as the world, task, solution and measure (`Compose.Parts.readings`,
`Compose.modelOf`), is unchanged (`missedReadings`, `assembleMissed`).

## Table (source → Lean name → status)

| source | Lean name | status |
|---|---|---|
| SE-f2f-absence, separating execution of #437 ([Georgiou2023WeightedLine] Def. 4.3, p. 8: a round with equal radii `R` and rendezvous at the origin, `W = 1`, near exit `+d`, far exit `+e`, `1 ≤ d ≤ R < e`) | `old_violated`, `roundStrategy_not_admissible` (the old `CommOk` fails), `new_holds` (the new clause holds on the same pair) | PROVED |
| Recovery: old admissibility ⇒ new (positive-news disjunct, empty schedule) | `commOkMissed_of_commOk`, `admissibleWith_of_admissible`, `admissibleMissed_of_admissible` | PROVED |
| Recovery: no distinguishing scheduled presence/absence ⇒ exactly the old `CommOk` | `commOkMissed_iff`, `admissibleWith_iff`, `admissibleWith_empty_iff` | PROVED |
| Lower-bound bridge (`Hyp.agree` of `Survey/EvacuationRows/WeightedLower.lean`): a path difference implies a discovery by time `s` in one of the runs | `CommOkMissed.found_of_none`, `AdmissibleMissed.agree` | PROVED |
| [Georgiou2023WeightedLine] Thm 4.10, p. 13, row `obligation_Georgiou2023WeightedLine_line_weighted_f2f_0` | — | WITHHELD (NOT FORMALISED on the current engine; no source algorithm and ratio proof here) |
| [Georgiou2023WeightedLine] Thm 3.6, p. 7, row `lb_Georgiou2023WeightedLine_line_weighted_f2f_0` | (unchanged, proved on the current model) | PROVED on the current model; rebinding to `assembleMissed` is generator scope (2b) and ports through `AdmissibleMissed.agree` |

`model_line_priority_f2f` is not touched.  The separating strategy `roundStrategy` is the first
round of the source's scaled strategy, restricted to the two compared instances (the light robot
`0` goes right to the radius `R` and back, the heavy robot `1` goes left and back, rendezvous at the
origin at `2R`); it is a witness for the communication clause only, not a solving strategy.
-/

namespace MobilityMatters.Assemble.Search.MissedRendezvous

open MobilityMatters.Search
open MobilityMatters.Formalization
open MobilityMatters.Assemble.Search
open MobilityMatters.Assemble.Search.Compose
open MobilityMatters.Assemble.Search.Assumptions
open Classical

/-- A point of the plane. -/
abbrev Point := EuclideanSpace ℝ (Fin 2)

/-! ## The plan and the missed rendezvous -/

/-- A **scheduled rendezvous**: the robot `sender` is expected to meet the robot `receiver` at the
point `point` at the time `time`. -/
structure Rendezvous (k : ℕ) where
  /-- the robot whose presence is expected -/
  sender : Fin k
  /-- the robot that waits for it -/
  receiver : Fin k
  /-- the time of the rendezvous -/
  time : ℝ
  /-- the point of the rendezvous -/
  point : Point

/-- A **rendezvous plan**, a function of the public weight `W` only: the nominal pre-discovery
path of every robot, and a schedule of rendezvous both robots attend in the nominal plan. -/
structure Plan (k : ℕ) where
  /-- the nominal path of every robot, before any discovery -/
  nominal : ℝ → Fin k → ℝ → Point
  /-- the scheduled rendezvous -/
  schedule : ℝ → Set (Rendezvous k)
  /-- both robots of a scheduled rendezvous attend it in the nominal plan -/
  attend : ∀ W m, m ∈ schedule W →
    nominal W m.sender m.time = m.point ∧ nominal W m.receiver m.time = m.point

/-- The **empty plan**: no rendezvous is scheduled. -/
def Plan.empty (k : ℕ) : Plan k where
  nominal := fun _ _ _ => 0
  schedule := fun _ => ∅
  attend := by
    intro W m h
    simp at h

/-- **A missed rendezvous**: robot `i` (the receiver) was at the point of a scheduled rendezvous at
its time `u < s`, with the same history through `u` in the run `wp`, where the partner (the
sender) was present, and in the run `wa`, where the partner had followed its nominal path until a
visit to the exit at a time `v ∈ [0, u)` and stayed at the exit, away from the rendezvous point,
through `u`. -/
def Missed (alg : SearchStrategy) (σ : Plan alg.k) (wp wa : SearchInstance)
    (r : Fin alg.k → ℝ) (i : Fin alg.k) (s : ℝ) : Prop :=
  ∃ m ∈ σ.schedule wp.weight, m.receiver = i ∧ m.sender ≠ i ∧ 0 ≤ m.time ∧ m.time < s ∧
    (∀ t, 0 ≤ t → t ≤ m.time → alg.γ wp r i t = alg.γ wa r i t) ∧
    alg.γ wp r i m.time = m.point ∧
    alg.γ wp r m.sender m.time = m.point ∧
    ∃ v, 0 ≤ v ∧ v < m.time ∧ alg.γ wa r m.sender v = wa.hidden ∧ wa.hidden ≠ m.point ∧
      (∀ t, 0 ≤ t → t ≤ v → alg.γ wa r m.sender t = σ.nominal wa.weight m.sender t) ∧
      (∀ t, v ≤ t → t ≤ m.time → alg.γ wa r m.sender t = wa.hidden)

/-- The **communication condition with missed rendezvous**: the old positive-news clause of
`Compose.CommOk`, or a missed rendezvous of the plan, in either order of the compared runs. -/
def CommOkMissed (P : Parts) (alg : SearchStrategy) (σ : Plan alg.k)
    (w w' : SearchInstance) : Prop :=
  P.faults.shape w w' →
    ∀ (r : Fin alg.k → ℝ) (i : Fin alg.k) (s : ℝ),
      alg.γ w r i s ≠ alg.γ w' r i s →
      (∃ (j : Fin alg.k) (u : ℝ), 0 ≤ u ∧ u ≤ s ∧
        P.faults.newsReaches P.communication.learns alg w w' r j i u s) ∨
      Missed alg σ w w' r i s ∨ Missed alg σ w' w r i s

/-- **Admissibility with a fixed plan**: `Compose.Admissible` with `CommOkMissed` in place of
`CommOk`, every other conjunct unchanged and in the same order. -/
def AdmissibleWith (P : Parts) (alg : SearchStrategy) (σ : Plan alg.k) : Prop :=
  P.robots.ok alg.k ∧
    (∀ (w : SearchInstance), WellFormed P w → P.goal.startOk alg w) ∧
    (∀ (w : SearchInstance), WellFormed P w → P.speeds.ok alg w) ∧
    (∀ (w : SearchInstance), WellFormed P w →
      ∀ (r : Fin alg.k → ℝ) (i : Fin alg.k) (t : ℝ), 0 ≤ t → alg.γ w r i t ∈ w.domain) ∧
    (∀ (w w' : SearchInstance), WellFormed P w → WellFormed P w' →
      CommOkMissed P alg σ w w') ∧
    (∀ (w : SearchInstance), WellFormed P w → P.faults.ok alg w) ∧
    P.algorithm.ignoresCoins alg ∧
    P.speeds.nominal alg

/-- **Admissibility with missed rendezvous**: some plan, fixed outside the compared worlds. -/
def AdmissibleMissed (P : Parts) (alg : SearchStrategy) : Prop :=
  ∃ σ : Plan alg.k, AdmissibleWith P alg σ

/-- The **readings** of the parts with missed rendezvous: `Compose.Parts.readings` with only the
admissible strategies replaced. -/
def missedReadings (P : Parts) : Readings :=
  { P.readings with admissible := AdmissibleMissed P }

/-- The **model** of the parts with missed rendezvous (`Compose.modelOf` at `missedReadings`). -/
noncomputable def assembleMissed (axes : SearchAxes) (goal : SearchGoal) (P : Parts) : Model :=
  modelOf (axesToAssumptions axes goal) (missedReadings P)

theorem missedReadings_wellFormed (P : Parts) :
    (missedReadings P).wellFormed = P.readings.wellFormed := rfl

theorem missedReadings_task (P : Parts) : (missedReadings P).task = P.readings.task := rfl

theorem missedReadings_solves (P : Parts) : (missedReadings P).solves = P.readings.solves := rfl

theorem missedReadings_measure (P : Parts) :
    (missedReadings P).measure = P.readings.measure := rfl

theorem assembleMissed_assumptions (axes : SearchAxes) (goal : SearchGoal) (P : Parts) :
    (assembleMissed axes goal P).assumptions = axesToAssumptions axes goal := rfl

/-! ## Recovery of the old reading -/

/-- The old communication condition implies the new one (positive-news disjunct). -/
theorem commOkMissed_of_commOk {P : Parts} {alg : SearchStrategy} {w w' : SearchInstance}
    (h : Compose.CommOk P alg w w') (σ : Plan alg.k) : CommOkMissed P alg σ w w' := by
  unfold Compose.CommOk at h
  intro hsh r i s hne
  exact Or.inl (h hsh r i s hne)

/-- Old admissibility implies admissibility with any fixed plan. -/
theorem admissibleWith_of_admissible {P : Parts} {alg : SearchStrategy}
    (h : Compose.Admissible P alg) (σ : Plan alg.k) : AdmissibleWith P alg σ :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1,
    fun w w' hw hw' => commOkMissed_of_commOk (h.2.2.2.2.1 w w' hw hw') σ,
    h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2⟩

/-- **Old admissibility implies the new one** (with the empty schedule). -/
theorem admissibleMissed_of_admissible {P : Parts} {alg : SearchStrategy}
    (h : Compose.Admissible P alg) : AdmissibleMissed P alg :=
  ⟨Plan.empty _, admissibleWith_of_admissible h _⟩

/-- **No distinguishing scheduled presence or absence** in the two compared runs: at every
scheduled rendezvous the sender is at the rendezvous point in one run iff it is in the other. -/
def NoMiss (alg : SearchStrategy) (σ : Plan alg.k) (w w' : SearchInstance) : Prop :=
  ∀ (r : Fin alg.k → ℝ) (m : Rendezvous alg.k),
    (m ∈ σ.schedule w.weight ∨ m ∈ σ.schedule w'.weight) →
    (alg.γ w r m.sender m.time = m.point ↔ alg.γ w' r m.sender m.time = m.point)

/-- Without a distinguishing scheduled presence or absence there is no missed rendezvous. -/
theorem not_missed {alg : SearchStrategy} {σ : Plan alg.k} {w w' : SearchInstance}
    (h : NoMiss alg σ w w') (r : Fin alg.k → ℝ) (i : Fin alg.k) (s : ℝ) :
    ¬ Missed alg σ w w' r i s ∧ ¬ Missed alg σ w' w r i s := by
  constructor
  · rintro ⟨m, hm, -, -, -, -, -, -, hsp, v, -, hvu, -, hne, -, hstay⟩
    have h1 := (h r m (Or.inl hm)).1 hsp
    rw [hstay m.time hvu.le le_rfl] at h1
    exact hne h1
  · rintro ⟨m, hm, -, -, -, -, -, -, hsp, v, -, hvu, -, hne, -, hstay⟩
    have h1 := (h r m (Or.inr hm)).2 hsp
    rw [hstay m.time hvu.le le_rfl] at h1
    exact hne h1

/-- **Recovery**: without a distinguishing scheduled presence or absence, the new communication
condition is exactly the old `Compose.CommOk`. -/
theorem commOkMissed_iff {P : Parts} {alg : SearchStrategy} {σ : Plan alg.k}
    {w w' : SearchInstance} (h : NoMiss alg σ w w') :
    CommOkMissed P alg σ w w' ↔ Compose.CommOk P alg w w' := by
  constructor
  · intro hc
    unfold CommOkMissed at hc
    unfold Compose.CommOk
    intro hsh r i s hne
    rcases hc hsh r i s hne with h1 | h1 | h1
    · exact h1
    · exact absurd h1 (not_missed h r i s).1
    · exact absurd h1 (not_missed h r i s).2
  · intro hc
    exact commOkMissed_of_commOk hc σ

/-- **Recovery** at the level of admissibility: a plan that distinguishes no pair of well-formed
instances gives exactly the old admissibility. -/
theorem admissibleWith_iff {P : Parts} {alg : SearchStrategy} {σ : Plan alg.k}
    (h : ∀ w w', WellFormed P w → WellFormed P w' → NoMiss alg σ w w') :
    AdmissibleWith P alg σ ↔ Compose.Admissible P alg := by
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
    exact ⟨h1, h2, h3, h4,
      fun w w' hw hw' => (commOkMissed_iff (h w w' hw hw')).1 (h5 w w' hw hw'), h6, h7, h8⟩
  · intro h'
    exact admissibleWith_of_admissible h' σ

/-- With the empty schedule the new admissibility is exactly the old one. -/
theorem admissibleWith_empty_iff {P : Parts} {alg : SearchStrategy} :
    AdmissibleWith P alg (Plan.empty alg.k) ↔ Compose.Admissible P alg := by
  refine admissibleWith_iff ?_
  intro w w' _ _ r m hm
  simp [Plan.empty] at hm

/-! ## The lower-bound bridge -/

/-- **Bridge** (fault-free): under the new communication condition, a difference of path at the
time `s` implies a discovery by the time `s` in one of the two runs (the form of `Hyp.agree`,
`Survey/EvacuationRows/WeightedLower.lean`, read from `CommOk.found_of_none` there). -/
theorem CommOkMissed.found_of_none {P : Parts} (hf : P.faults = Model.Faults.None.meaning)
    {alg : SearchStrategy} {σ : Plan alg.k} {w w' : SearchInstance}
    (h : CommOkMissed P alg σ w w') (hshape : SameShape w w') (i : Fin alg.k) (s : ℝ)
    (hne : alg.γ w alg.coins i s ≠ alg.γ w' alg.coins i s) :
    ∃ (j : Fin alg.k) (u : ℝ), 0 ≤ u ∧ u ≤ s ∧ (Found alg w j u ∨ Found alg w' j u) := by
  unfold CommOkMissed at h
  rw [hf] at h
  rcases h hshape alg.coins i s hne with ⟨j, u, hu0, hus, ⟨-, hf'⟩ | ⟨-, hf'⟩⟩ |
      ⟨m, -, -, -, -, hus, -, -, -, v, hv0, hvu, hvis, -⟩ |
      ⟨m, -, -, -, -, hus, -, -, -, v, hv0, hvu, hvis, -⟩
  · exact ⟨j, u, hu0, hus, Or.inl hf'⟩
  · exact ⟨j, u, hu0, hus, Or.inr hf'⟩
  · exact ⟨m.sender, v, hv0, by linarith, Or.inr ⟨v, hv0, le_rfl, hvis⟩⟩
  · exact ⟨m.sender, v, hv0, by linarith, Or.inl ⟨v, hv0, le_rfl, hvis⟩⟩

/-- **Bridge** at the level of admissibility: the `agree` fact the weighted lower bound reads,
for every pair of well-formed instances of the same shape.  The other facts it reads (team, start,
speeds, domain, solution) are the unchanged conjuncts of `AdmissibleWith`. -/
theorem AdmissibleMissed.agree {P : Parts} (hf : P.faults = Model.Faults.None.meaning)
    {A : SearchStrategy} (hA : AdmissibleMissed P A) {w w' : SearchInstance}
    (hw : WellFormed P w) (hw' : WellFormed P w') (hshape : SameShape w w')
    (i : Fin A.k) (s : ℝ) (hne : A.γ w A.coins i s ≠ A.γ w' A.coins i s) :
    ∃ (j : Fin A.k) (u : ℝ), 0 ≤ u ∧ u ≤ s ∧ (Found A w j u ∨ Found A w' j u) := by
  obtain ⟨σ, hσ⟩ := hA
  exact CommOkMissed.found_of_none hf (hσ.2.2.2.2.1 w w' hw hw') hshape i s hne

/-! ## The separating execution (#437) -/

/-- The point `(x, 0)` of the line. -/
noncomputable def pt (x : ℝ) : Point := !₂[x, 0]

theorem pt_inj {x y : ℝ} : pt x = pt y ↔ x = y := by
  constructor
  · intro h
    have h0 := congrArg (fun p : Point => p 0) h
    exact h0
  · intro h
    rw [h]

/-- The instance of the line with two robots, weight `W = 1` and the exit at `(x, 0)`. -/
noncomputable def lineWorld (x : ℝ) : SearchInstance where
  k := 2
  carrySpeed := 1
  hidden := pt x
  exits := {pt x}
  domain := lineAxis
  start := 0
  fence := lineAxis
  queen := 0
  active := 0
  rays := 2
  ray := 0
  radius := 1
  len := 1
  faulty := ∅
  crashed := 0
  weight := 1

theorem lineWorld_shape (x y : ℝ) : SameShape (lineWorld x) (lineWorld y) := by
  simp [SameShape, lineWorld]

theorem lineWorld_wf {x : ℝ} (hx : 1 ≤ x) :
    WellFormed Survey.Evacuation.Models.parts_line_weighted_f2f (lineWorld x) := by
  refine ⟨rfl, ?_, ?_, by change 0 < 2; decide, by change 0 < 2; decide, ?_, trivial, ?_⟩
  · change ({pt x} : Finset Point).card = 1
    simp
  · change (pt x) 1 = 0 ∧ LineExit ((pt x) 0) ∧ lineAxis = lineAxis ∧ (0 : Point) = 0 ∧
      pt x ∈ ({pt x} : Finset Point)
    refine ⟨rfl, ?_, rfl, rfl, by simp⟩
    change 1 ≤ |x|
    rw [abs_of_nonneg (by linarith)]
    exact hx
  · change (∅ : Finset ℕ).card ≤ 0
    simp
  · change SearchGoalKind.weighted = .weighted → (1 : ℝ) ≤ 1
    exact fun _ => le_rfl

/-- The first round with no discovery: out to the radius `R` and back to the origin at `2R`, then
out again. -/
noncomputable def farPos (R t : ℝ) : ℝ :=
  if t ≤ 2 * R then min t (2 * R - t) else t - 2 * R

/-- The heavy robot when the light robot has found the near exit: left to `-R`, back to the
origin at `2R`, where the light robot is missing, and on to the right (Def. 4.3: it continues in
the same direction), up to the exit. -/
noncomputable def heavyNear (R d t : ℝ) : ℝ :=
  if t ≤ R then -t else min (t - 2 * R) d

/-- The positions of the separating strategy: on the instance with the exit at `d` the light robot
`0` goes right and stays at the exit; otherwise both robots follow the round. -/
noncomputable def pos (R d x : ℝ) (i : Fin 2) (t : ℝ) : ℝ :=
  if x = d then (if i = 0 then min t d else heavyNear R d t)
  else (if i = 0 then farPos R t else -farPos R t)

/-- The **separating strategy** of #437, read on the line instances. -/
noncomputable def roundStrategy (R d : ℝ) : SearchStrategy where
  k := 2
  speed := fun _ => 1
  senders := ∅
  coins := fun _ => 0
  γ := fun w _ i t => pt (pos R d (w.hidden 0) i t)
  T := 0
  reports := fun _ _ _ => none

/-- The nominal round plan. -/
noncomputable def nomPos (R : ℝ) (i : Fin 2) (t : ℝ) : ℝ :=
  if i = 0 then farPos R t else -farPos R t

theorem farPos_two {R : ℝ} (hR : 0 ≤ R) : farPos R (2 * R) = 0 := by
  rw [farPos, ite_eq_left le_rfl, sub_self, min_eq_right (by linarith)]

/-- The **plan** of the round: one rendezvous of the light robot `0` with the heavy robot `1` at
the origin at the time `2R`. -/
noncomputable def roundPlan (R : ℝ) (hR : 0 ≤ R) : Plan 2 where
  nominal := fun _ i t => pt (nomPos R i t)
  schedule := fun _ => {⟨0, 1, 2 * R, pt 0⟩}
  attend := by
    intro W m hm
    rw [Set.mem_singleton_iff] at hm
    subst hm
    refine ⟨?_, ?_⟩
    · show pt (nomPos R 0 (2 * R)) = pt 0
      rw [nomPos, ite_eq_left rfl, farPos_two hR]
    · show pt (nomPos R 1 (2 * R)) = pt 0
      rw [nomPos, ite_eq_right (by decide), farPos_two hR, neg_zero]

theorem fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 := by
  fin_cases i
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem pos_near0 (R d t : ℝ) : pos R d d 0 t = min t d := by simp [pos]

theorem pos_near1 (R d t : ℝ) : pos R d d 1 t = heavyNear R d t := by simp [pos]

theorem pos_far0 {R d e : ℝ} (h : e ≠ d) (t : ℝ) : pos R d e 0 t = farPos R t := by
  simp [pos, h]

theorem pos_far1 {R d e : ℝ} (h : e ≠ d) (t : ℝ) : pos R d e 1 t = -farPos R t := by
  simp [pos, h]

theorem heavyNear_lt {R d t : ℝ} (hd : 0 < d) (ht : 0 ≤ t) (hmax : t ≤ 2 * R + d / 2) :
    heavyNear R d t < d := by
  unfold heavyNear
  split_ifs
  · linarith
  · exact lt_of_le_of_lt (min_le_left _ _) (by linarith)

theorem farPos_range {R d t : ℝ} (hdR : d ≤ R) (ht : 0 ≤ t) (hmax : t ≤ 2 * R + d / 2) :
    0 ≤ farPos R t ∧ farPos R t ≤ R := by
  unfold farPos
  split_ifs with hs
  · refine ⟨le_min ht (by linarith), ?_⟩
    rcases le_or_gt t R with h | h
    · exact (min_le_left _ _).trans h
    · exact (min_le_right _ _).trans (by linarith)
  · exact ⟨by linarith, by linarith⟩

/-- The fault-free face-to-face news, read. -/
theorem found_of_news {P : Parts} (hf : P.faults = Model.Faults.None.meaning)
    (hc : P.communication = Model.Communication.F2f.meaning) {alg : SearchStrategy}
    {w w' : SearchInstance} {r : Fin alg.k → ℝ} {j i : Fin alg.k} {u s : ℝ}
    (h : P.faults.newsReaches P.communication.learns alg w w' r j i u s) :
    (FaceToFace (alg.γ w r) j i u s ∧ Found alg w j u) ∨
      (FaceToFace (alg.γ w' r) j i u s ∧ Found alg w' j u) := by
  rw [hf, hc] at h
  exact h

/-- A robot that has found the exit has news for itself. -/
theorem news_of_found_self {P : Parts} (hf : P.faults = Model.Faults.None.meaning)
    (hc : P.communication = Model.Communication.F2f.meaning) {alg : SearchStrategy}
    {w w' : SearchInstance} {r : Fin alg.k → ℝ} {j : Fin alg.k} {u s : ℝ}
    (h : Found alg w j u) :
    P.faults.newsReaches P.communication.learns alg w w' r j j u s := by
  rw [hf, hc]
  exact Or.inl (And.intro (Or.inl rfl) h)

/-- **The old reading rejects the source round** (#437 re-proved): on the instances with the exit
at `d` and at `e`, `1 ≤ d ≤ R < e` (any `0 < d` suffices), the heavy robot is at `d/2` and at
`-d/2` at the time `2R + d/2`, with no news in either run. -/
theorem old_violated {P : Parts} (hf : P.faults = Model.Faults.None.meaning)
    (hc : P.communication = Model.Communication.F2f.meaning) {R d e : ℝ}
    (hd : 0 < d) (hdR : d ≤ R) (hRe : R < e) :
    ¬ Compose.CommOk P (roundStrategy R d) (lineWorld d) (lineWorld e) := by
  intro h
  unfold Compose.CommOk at h
  have hed : e ≠ d := by intro h'; rw [h'] at hRe; linarith
  have hsh : P.faults.shape (lineWorld d) (lineWorld e) := by
    rw [hf]
    exact lineWorld_shape d e
  have hne : (roundStrategy R d).γ (lineWorld d) (roundStrategy R d).coins (1 : Fin 2)
      (2 * R + d / 2) ≠
      (roundStrategy R d).γ (lineWorld e) (roundStrategy R d).coins (1 : Fin 2)
      (2 * R + d / 2) := by
    change pt (pos R d d 1 (2 * R + d / 2)) ≠ pt (pos R d e 1 (2 * R + d / 2))
    rw [Ne, pt_inj, pos_near1, pos_far1 hed, heavyNear, farPos, ite_eq_right (by linarith),
      ite_eq_right (by linarith), min_eq_left (by linarith)]
    intro h'
    linarith
  obtain ⟨j, u, -, hus, hnews⟩ := h hsh _ _ _ hne
  rcases found_of_news hf hc hnews with ⟨hmeet, v, hv0, hvu, hv⟩ | ⟨-, v, hv0, hvu, hv⟩
  · have hv' : pos R d d j v = d := pt_inj.1 hv
    rcases fin2_cases j with rfl | rfl
    · rw [pos_near0] at hv'
      have hdv : d ≤ v := hv' ▸ min_le_left v d
      rcases hmeet with h0 | ⟨m, hum, hms, hm⟩
      · exact absurd h0 (by decide : ¬ ((0 : Fin 2) = 1))
      · have hm' : pos R d d 0 m = pos R d d 1 m := pt_inj.1 hm
        rw [pos_near0, pos_near1, min_eq_right (by linarith)] at hm'
        have := heavyNear_lt (R := R) hd (by linarith) hms
        linarith
    · rw [pos_near1] at hv'
      have := heavyNear_lt (R := R) hd hv0 (by linarith)
      linarith
  · have hv' : pos R d e j v = e := pt_inj.1 hv
    obtain ⟨hlo, hhi⟩ := farPos_range hdR hv0 (by linarith : v ≤ 2 * R + d / 2)
    rcases fin2_cases j with rfl | rfl
    · rw [pos_far0 hed] at hv'
      linarith
    · rw [pos_far1 hed] at hv'
      linarith

/-- **The separating strategy is not admissible in the generated weighted model**
(`parts_line_weighted_f2f`, the current engine). -/
theorem roundStrategy_not_admissible {R d e : ℝ} (hd : 1 ≤ d) (hdR : d ≤ R) (hRe : R < e) :
    ¬ Compose.Admissible Survey.Evacuation.Models.parts_line_weighted_f2f (roundStrategy R d) :=
  fun h => old_violated rfl rfl (by linarith) hdR hRe
    (h.2.2.2.2.1 _ _ (lineWorld_wf hd) (lineWorld_wf (by linarith)))

/-- **The new reading admits the same pair** with the round plan: the light robot's difference is
positive news (it found the near exit), the heavy robot's difference follows the rendezvous at the
origin at `2R` that the light robot missed in the near run. -/
theorem new_holds {P : Parts} (hf : P.faults = Model.Faults.None.meaning)
    (hc : P.communication = Model.Communication.F2f.meaning) {R d e : ℝ}
    (hd : 0 < d) (hdR : d ≤ R) (hed : e ≠ d) :
    CommOkMissed P (roundStrategy R d) (roundPlan R (hd.le.trans hdR))
      (lineWorld d) (lineWorld e) := by
  have hR : 0 ≤ R := hd.le.trans hdR
  intro _ r i s hne
  rcases fin2_cases i with rfl | rfl
  · have hne' : min s d ≠ farPos R s := by
      intro h'
      apply hne
      change pt (pos R d d 0 s) = pt (pos R d e 0 s)
      rw [pos_near0, pos_far0 hed, h']
    have hsd : d < s := by
      by_contra hsd
      replace hsd := not_lt.1 hsd
      apply hne'
      rw [min_eq_left hsd, farPos, ite_eq_left (by linarith), min_eq_left (by linarith)]
    refine Or.inl ⟨(0 : Fin 2), d, hd.le, hsd.le, news_of_found_self hf hc ?_⟩
    refine ⟨d, hd.le, le_rfl, ?_⟩
    change pt (pos R d d 0 d) = pt d
    rw [pos_near0, min_self]
  · have hne' : heavyNear R d s ≠ -farPos R s := by
      intro h'
      apply hne
      change pt (pos R d d 1 s) = pt (pos R d e 1 s)
      rw [pos_near1, pos_far1 hed, h']
    have hs2 : 2 * R < s := by
      by_contra hs2
      replace hs2 := not_lt.1 hs2
      apply hne'
      rw [heavyNear, farPos, ite_eq_left hs2]
      split_ifs with h1
      · rw [min_eq_left (by linarith)]
      · rw [min_eq_left (by linarith : s - 2 * R ≤ d), min_eq_right (by linarith)]
        linarith
    refine Or.inr (Or.inr ⟨⟨(0 : Fin 2), (1 : Fin 2), 2 * R, pt 0⟩, rfl, rfl, (by decide : (0 : Fin 2) ≠ 1),
      by linarith, hs2, ?_, ?_, ?_, d, hd.le, by linarith, ?_, ?_, ?_, ?_⟩)
    · intro t _ ht
      have ht' : t ≤ 2 * R := ht
      change pt (pos R d e 1 t) = pt (pos R d d 1 t)
      rw [pos_far1 hed, pos_near1, heavyNear, farPos, ite_eq_left ht']
      split_ifs with h1
      · rw [min_eq_left (by linarith)]
      · rw [min_eq_left (by linarith : t - 2 * R ≤ d), min_eq_right (by linarith)]
        congr 1; ring
    · change pt (pos R d e 1 (2 * R)) = pt 0
      rw [pos_far1 hed, farPos_two hR, neg_zero]
    · change pt (pos R d e 0 (2 * R)) = pt 0
      rw [pos_far0 hed, farPos_two hR]
    · change pt (pos R d d 0 d) = pt d
      rw [pos_near0, min_self]
    · change pt d ≠ pt 0
      rw [Ne, pt_inj]
      exact hd.ne'
    · intro t _ ht
      change pt (pos R d d 0 t) = pt (nomPos R 0 t)
      rw [pos_near0, nomPos, ite_eq_left rfl, min_eq_left ht, farPos, ite_eq_left (by linarith),
        min_eq_left (by linarith)]
    · intro t ht _
      change pt (pos R d d 0 t) = pt d
      rw [pos_near0, min_eq_right ht]

end MobilityMatters.Assemble.Search.MissedRendezvous
