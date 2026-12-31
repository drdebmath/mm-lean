module

public import MobilityMatters.Survey.Gathering.DefectedView
public import MobilityMatters.Common.Schedule
public import MobilityMatters.Formalization.TeamFromInstance.Core

@[expose] public section

/-!
# The distance-based defected view under SSYNC (hub task 816)

The runtime of the variant `defected_distance_ssync` of the family `gathering`: the SSYNC rounds
over the defected-view Look of `Survey/Gathering/DefectedView.lean` (hub task 815:
`DistanceView`, `observe`), the model builder `DefectedSsync.ssyncModel` (and its instance
`DefectedSsync.variantModel`, `K = n - 2`, teams of three robots or more), and the sanity
theorems of the variant. The generated model `Survey/Gathering/Models/DefectedDistanceSsync.lean`
is a thin wrapper, `model_defected_distance_ssync := DefectedSsync.variantModel <the survey's
assumptions>` (generator patch posted on the task); every theorem below about
`variantModel a` holds for it by unfolding.

**The assumptions of [Aliberti2025Defected] and their Lean reading** (source contract hub task
855, approved 8 Dec 2026; Defs. 1-4, Sect. II.A-C p. 123, Theorem 2 p. 126).

* Robots: `n` identical, anonymous, oblivious point robots; a program is a map `Obs → P` (a
  local destination), deterministic, no colours. Starts are arbitrary in the model (co-location
  allowed); the source's start class "four distinct points" (Theorem 2) is the row's class
  `size = 4` with the team `4`, and `class_iff` proves that this is exactly "four robots at
  pairwise distinct points" (the size is the number of distinct start points, as in the plane
  engine, finding PE2).
* Look (`DefectedView.DistanceView`, `DefectedView.observe`): robot `i` sees whether another robot
  shares its point (the local accompanied flag) and the points of `min K m` robots off its point
  (`m` the number of such robots), chosen among the closest ones with ties broken by the
  adversary per robot and per round; only robots off the own point count towards `K`; weak
  multiplicity is counted among the seen robots. `K = n - 2` (the survey's rows are `(4, 2)`,
  Theorem 2, and `(3, 1)`, [Kim2023Gathering] Theorem 18); unlimited visibility.
* Frames: a similarity per robot and per activation (reflections allowed), origin at the robot,
  re-chosen at every activation (engine finding D1, accepted by the coordinator 9 Dec 2026: an
  impossibility proved here is the weaker per-activation-frame reading of the source's fixed
  frames; upper rows are stronger).
* Scheduler (`SsyncStep`, `IsRun`): atomic SSYNC rounds; the adversary picks a nonempty set of
  robots per round, fairly (`Schedule.IsSSync`: every robot is activated infinitely often); the
  active robots move rigidly to their destinations, the others stay.
* Goal (Def. 2): on every fair run, eventually all robots are at one point and no robot moves
  (`DefectedView.GatheredFrom`). Time: epochs (`EpochsBy`: `T` consecutive intervals in each of
  which every robot is activated), uniform over runs (`GathersWithin`); `time` is read only
  together with `timeBounded`, so `sInf ∅ = 0` carries no claim.

| row / item | source | Lean | status |
|---|---|---|---|
| lower bound, (4,2), four distinct starts | Thm 2 p. 126 | `Claims.…obligation_lb_Aliberti2025Defected_defected_distance_ssync_0` | STATED ONLY (follow-up; the row's class is inhabited: `lb_inhabited`) |
| colours optimality (same impossibility) | Thm 2 p. 126 | `Claims.…obligation_optimal_colours_defected_distance_ssync` | STATED ONLY |
| time optimality | unknown | comment in the claims file | text only |
| open questions 0, 1 | survey | `open_defected_distance_ssync_gathering_0/1` | text only (a comment in the claims file) |
| the row class `size = 4`, team `4` is "four distinct start points" | Thm 2 | `class_iff` | PROVED |
| runs exist (Solves not vacuous) | | `DefectedSsync.someRun_isRun` | PROVED |
| an admitted world of 4 robots at distinct points; idle fails on it | Def. 2 | `square_admits`, `square_distinct`, `idle_not_solves_square` | PROVED |
| a solver (accompanied robots stay, a lone robot joins the one point it sees) on a tower of 3 and one robot apart, within exactly 1 epoch, and idle fails there | Def. 2 | `tower_solves`, `tower_time_eq`, `tower_timeBounded`, `idle_not_solves_tower` | PROVED |

`joinRule`, `ptB`, `tower_eq0` and `tower_acc` repeat helpers of #815's withdrawn sanity file
(kept here per the coordinator ruling of 9 Dec 2026). No plane-level point constructor exists,
so points are written with Mathlib's `!₂[x, y]`.
-/

namespace MobilityMatters.Survey.Gathering.DefectedSsync

open MobilityMatters.Plane
open MobilityMatters.Formalization
open MobilityMatters.Schedule
open MobilityMatters.Survey.Gathering.DefectedView

noncomputable section
open Classical

/-- One atomic SSYNC round with the distance-based defected Look: the robots of `A` look
(frames and ties chosen by the adversary) and move rigidly to their destinations, the others
stay. -/
def SsyncStep {n : ℕ} (K : ℕ) (alg : Program) (A : Set (Fin n)) (c c' : DefectedView.Config n) : Prop :=
  ∃ (F : Fin n → Frame) (S : Fin n → Finset (Fin n)),
    (∀ i, (F i).origin = c i) ∧ (∀ i, DistanceView K c i (S i)) ∧
    ∀ i, c' i = if i ∈ A then (F i).toGlobal (alg (observe (F i) c i (S i))) else c i

/-- A run under a fair SSYNC schedule `σ`. -/
def IsRun {n : ℕ} (K : ℕ) (alg : Program) (start : DefectedView.Config n) (σ : RoundSchedule (Fin n))
    (pos : ℕ → DefectedView.Config n) : Prop :=
  IsSSync σ ∧ pos 0 = start ∧ ∀ t, SsyncStep K alg (σ t) (pos t) (pos (t + 1))

/-- At round `t`, `T` epochs have passed: consecutive intervals `[b k, b (k+1))`, `k < T`,
starting at round `0` and ending by `t`, in each of which every robot is activated. -/
def EpochsBy {n : ℕ} (σ : RoundSchedule (Fin n)) (T t : ℕ) : Prop :=
  ∃ b : ℕ → ℕ, b 0 = 0 ∧ b T ≤ t ∧
    ∀ k < T, ∀ i, ∃ s, b k ≤ s ∧ s < b (k + 1) ∧ i ∈ σ s

/-- Gathering within `T` epochs, on every fair run. -/
def GathersWithin {n : ℕ} (K : ℕ) (alg : Program) (start : DefectedView.Config n) (T : ℕ) : Prop :=
  ∀ σ pos, IsRun K alg start σ pos → ∀ t, EpochsBy σ T t → GatheredFrom pos t

/-- Gathering (Def. 2): on every fair run, eventually gathered and nobody moves. -/
def Gathers {n : ℕ} (K : ℕ) (alg : Program) (start : DefectedView.Config n) : Prop :=
  ∀ σ pos, IsRun K alg start σ pos → ∃ T, GatheredFrom pos T

/-- The model builder: worlds are teams with starts, `K` a function of the team. -/
def ssyncModel (assumptions : Assumptions) (K : ℕ → ℕ) (minTeam : ℕ) : Model where
  assumptions := assumptions
  World := DefectedView.World
  Algo := Program
  goal alg w := Gathers (K w.n) alg w.start
  Solves alg w := Gathers (K w.n) alg w.start
  team w := w.n
  size w := (Finset.univ.image w.start).card
  edges _ := 0
  degree _ := 0
  agents _ := 0
  colours _ := 0
  bits _ _ := 0
  time alg w := sInf {T | GathersWithin (K w.n) alg w.start T}
  admits _ w := minTeam ≤ w.n
  timeBounded alg w := ∃ T, GathersWithin (K w.n) alg w.start T
  teamAt _ w := w.n

theorem exists_ssyncStep {n : ℕ} (K : ℕ) (alg : Program) (A : Set (Fin n)) (c : DefectedView.Config n) :
    ∃ c', SsyncStep K alg A c c' := by
  choose S hS using fun i => exists_distanceView K c i
  exact ⟨fun i => if i ∈ A then (frameAt (c i)).toGlobal (alg (observe (frameAt (c i)) c i (S i)))
      else c i, fun i => frameAt (c i), S, fun _ => rfl, hS, fun _ => rfl⟩

/-- The schedule activating every robot in every round. -/
def allActive (n : ℕ) : RoundSchedule (Fin n) := fun _ => Set.univ

theorem allActive_isSSync {n : ℕ} (hn : 0 < n) : IsSSync (allActive n) :=
  ⟨fun _ => ⟨⟨0, hn⟩, Set.mem_univ _⟩, fun _ t => ⟨t, le_refl t, Set.mem_univ _⟩⟩

def someRun {n : ℕ} (K : ℕ) (alg : Program) (σ : RoundSchedule (Fin n)) (start : DefectedView.Config n) :
    ℕ → DefectedView.Config n
  | 0 => start
  | t + 1 => Classical.choose (exists_ssyncStep K alg (σ t) (someRun K alg σ start t))

/-- Runs exist under every fair SSYNC schedule, so `Solves` is not vacuous. -/
theorem someRun_isRun {n : ℕ} (K : ℕ) (alg : Program) (σ : RoundSchedule (Fin n))
    (start : DefectedView.Config n) (hσ : IsSSync σ) : IsRun K alg start σ (someRun K alg σ start) :=
  ⟨hσ, rfl, fun t => Classical.choose_spec (exists_ssyncStep K alg (σ t) (someRun K alg σ start t))⟩

theorem ssyncStep_stay {n K : ℕ} {alg : Program} {A : Set (Fin n)} {c c' : DefectedView.Config n}
    (hz : ∀ o, alg o = 0) (h : SsyncStep K alg A c c') : c' = c := by
  obtain ⟨F, S, hF, -, hn⟩ := h
  funext i
  rw [hn i]
  split_ifs
  · rw [hz, toGlobal_zero, hF]
  · rfl

theorem isRun_stay {n K : ℕ} {alg : Program} {start : DefectedView.Config n} {σ : RoundSchedule (Fin n)}
    {pos : ℕ → DefectedView.Config n} (hz : ∀ o, alg o = 0) (h : IsRun K alg start σ pos) (t : ℕ) :
    pos t = start := by
  induction t with
  | zero => exact h.2.1
  | succ t ih => exact (ssyncStep_stay hz (h.2.2 t)).trans ih

/-- The size (number of distinct start points) equals the team iff the start is injective. -/
theorem card_image_eq_iff (w : DefectedView.World) :
    (Finset.univ.image w.start).card = w.n ↔ Function.Injective w.start := by
  have h := Finset.card_image_iff (s := (Finset.univ : Finset (Fin w.n))) (f := w.start)
  rw [Finset.card_univ, Fintype.card_fin, Finset.coe_univ, Set.injOn_univ] at h
  exact h

/-- The variant's model with given survey assumptions: `K = n - 2`, teams of three robots or
more. The generated `model_defected_distance_ssync` is `variantModel` of the survey's
assumptions. -/
abbrev variantModel (assumptions : Assumptions) : Model :=
  ssyncModel assumptions (fun n => n - 2) 3

end

end MobilityMatters.Survey.Gathering.DefectedSsync

namespace MobilityMatters.Survey.Gathering.DefectedDistanceSsyncSanity

open MobilityMatters.Plane
open MobilityMatters.Formalization
open MobilityMatters.Schedule
open MobilityMatters.Survey.Gathering.DefectedView
open MobilityMatters.Survey.Gathering.DefectedSsync

noncomputable section
open Classical

variable (a : Assumptions)

/-- The class of the lower-bound row (team `4`, size `4`) is exactly "four robots at pairwise
distinct start points" (Theorem 2's start class). -/
theorem class_iff (alg : (variantModel a).Algo) (w : DefectedView.World) :
    ((variantModel a).teamAt alg w = 4 ∧ (variantModel a).size w = 4) ↔
      (w.n = 4 ∧ Function.Injective w.start) := by
  constructor
  · rintro ⟨h1, h2⟩
    have h1' : w.n = 4 := h1
    have h2' : (Finset.univ.image w.start).card = 4 := h2
    exact ⟨h1', (card_image_eq_iff w).1 (by rw [h2', h1'])⟩
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    show (Finset.univ.image w.start).card = 4
    rw [(card_image_eq_iff w).2 h2, h1]

/-! ### Four robots at the corners of a unit square: admitted, distinct; idle fails -/

def startSquare : DefectedView.Config 4 := ![!₂[0, 0], !₂[1, 0], !₂[0, 1], !₂[1, 1]]

theorem square_injective : Function.Injective startSquare := by
  intro i j h
  have h0 := congrArg (fun v : P => v 0) h
  have h1 := congrArg (fun v : P => v 1) h
  fin_cases i <;> fin_cases j <;>
    first
    | rfl
    | (exfalso; simp [startSquare] at h0 h1)

def wSquare : DefectedView.World := ⟨4, startSquare⟩

def idle : Program := fun _ => 0

theorem square_admits (alg : (variantModel a).Algo) :
    (variantModel a).admits alg wSquare := by
  show 3 ≤ 4
  norm_num

theorem square_size : (variantModel a).size wSquare = 4 := by
  show (Finset.univ.image startSquare).card = 4
  rw [Finset.card_image_of_injective _ square_injective, Finset.card_univ, Fintype.card_fin]

theorem square_distinct (alg : (variantModel a).Algo) :
    (variantModel a).teamAt alg wSquare = 4 ∧
      (variantModel a).size wSquare = 4 :=
  ⟨rfl, square_size a⟩

theorem idle_not_solves_square : ¬ (variantModel a).Solves idle wSquare := by
  intro h
  have hs : DefectedSsync.Gathers 2 idle startSquare := h
  have hrun := someRun_isRun 2 idle (allActive 4) startSquare (allActive_isSSync (by norm_num))
  obtain ⟨T, hT, -⟩ := hs _ _ hrun
  have hc := isRun_stay (fun _ => rfl) hrun T
  have := hT 0 1
  rw [hc] at this
  exact absurd (square_injective this) (by decide)

/-- Non-vacuity of the lower-bound rows' class: it is inhabited by a covered instance. -/
theorem lb_inhabited : QuestionOnT.Inhabited (variantModel a)
    (fun w => (variantModel a).size w = 4) (Bound.exact 4) :=
  ⟨idle, 0, wSquare, ⟨square_admits a idle, show (4 : ℕ) = 4 from rfl⟩, square_size a⟩

/-! ### A tower of three robots and one robot apart: a solver and a failing algorithm -/

def ptB : P := !₂[1, 0]

theorem ptB_ne : ptB ≠ 0 := by
  intro h
  have := congrArg (fun v : P => v 0) h
  simp [ptB] at this

def startTower : DefectedView.Config 4 := ![0, 0, 0, ptB]

def wTower : DefectedView.World := ⟨4, startTower⟩

/-- Accompanied robots stay; a lone robot that sees exactly one point goes there. -/
def joinRule : Program := fun o =>
  if h : o.accompanied = false ∧ ∃ q : P, o.seen.image Prod.fst = {q} then
    Classical.choose h.2 else 0

theorem joinRule_acc {o : Obs} (h : o.accompanied = true) : joinRule o = 0 := by
  unfold joinRule
  split_ifs with h1
  · rw [h] at h1
    exact Bool.noConfusion h1.1
  · rfl

theorem joinRule_single {o : Obs} {q : P} (ha : o.accompanied = false)
    (hq : o.seen.image Prod.fst = {q}) : joinRule o = q := by
  have hh : o.accompanied = false ∧ ∃ q : P, o.seen.image Prod.fst = {q} := ⟨ha, q, hq⟩
  unfold joinRule
  split_ifs
  exact (Finset.singleton_inj.1 (hq.symm.trans (Classical.choose_spec hh.2))).symm

/-- In a constant configuration of four robots, every robot shares its point with another. -/
theorem exists_other (p : P) (i : Fin 4) : ∃ j : Fin 4, j ≠ i ∧ (fun _ => p) j = (fun _ => p) i := by
  fin_cases i
  exacts [⟨1, by decide, rfl⟩, ⟨0, by decide, rfl⟩, ⟨0, by decide, rfl⟩, ⟨0, by decide, rfl⟩]

theorem const_stays (A : Set (Fin 4)) {c' : DefectedView.Config 4}
    (h : SsyncStep 2 joinRule A (fun _ => (0 : P)) c') : c' = fun _ => 0 := by
  obtain ⟨F, S, hF, -, hn⟩ := h
  funext i
  rw [hn i]
  split_ifs
  · rw [joinRule_acc (observe_accompanied_true (exists_other 0 i)), toGlobal_zero, hF]
  · rfl

theorem tower_eq0 (i : Fin 4) (hi : i ≠ 3) : startTower i = 0 := by
  fin_cases i
  · rfl
  · rfl
  · rfl
  · exact absurd rfl hi

theorem tower_acc (i : Fin 4) (hi : i ≠ 3) : ∃ j, j ≠ i ∧ startTower j = startTower i := by
  fin_cases i
  · exact ⟨1, by decide, rfl⟩
  · exact ⟨0, by decide, rfl⟩
  · exact ⟨0, by decide, rfl⟩
  · exact absurd rfl hi

/-- One SSYNC round from the tower: the lone robot joins the tower iff it is active. -/
theorem tower_step (A : Set (Fin 4)) {c' : DefectedView.Config 4}
    (h : SsyncStep 2 joinRule A startTower c') :
    c' = if (3 : Fin 4) ∈ A then (fun _ => 0) else startTower := by
  obtain ⟨F, S, hF, hS, hn⟩ := h
  have h3 : (F 3).toGlobal (joinRule (observe (F 3) startTower 3 (S 3))) = 0 := by
    have hacc : (observe (F 3) startTower 3 (S 3)).accompanied = false := by
      refine observe_accompanied_false ?_
      rintro ⟨j, hj, hjeq⟩
      fin_cases j
      · exact ptB_ne hjeq.symm
      · exact ptB_ne hjeq.symm
      · exact ptB_ne hjeq.symm
      · exact hj rfl
    have hoff : ∀ j ∈ S 3, startTower j = 0 := by
      intro j hj
      have hj' := (hS 3).sub hj
      simp only [offRobots, Finset.mem_filter, Finset.mem_univ, true_and] at hj'
      fin_cases j
      · rfl
      · rfl
      · rfl
      · exact absurd rfl hj'
    have h0off : (0 : Fin 4) ∈ offRobots startTower 3 := by
      simp only [offRobots, Finset.mem_filter, Finset.mem_univ, true_and]
      exact fun h => ptB_ne h.symm
    have hcard : 0 < (S 3).card := by
      rw [(hS 3).card]
      have := Finset.card_pos.2 ⟨0, h0off⟩
      omega
    obtain ⟨j0, hj0⟩ := Finset.card_pos.1 hcard
    have himg : (observe (F 3) startTower 3 (S 3)).seen.image Prod.fst = {(F 3).toLocal 0} := by
      rw [observe_seen_fst, Finset.eq_singleton_iff_unique_mem]
      refine ⟨Finset.mem_image.2 ⟨j0, hj0, by rw [hoff j0 hj0]⟩, ?_⟩
      intro x hx
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hx
      rw [hoff j hj]
    rw [joinRule_single hacc himg, Frame.toGlobal_toLocal]
  have hother : ∀ i, i ≠ 3 →
      (F i).toGlobal (joinRule (observe (F i) startTower i (S i))) = startTower i := by
    intro i hi
    rw [joinRule_acc (observe_accompanied_true (tower_acc i hi)), toGlobal_zero, hF]
  funext i
  rw [hn i]
  by_cases hi : i = 3
  · subst hi
    by_cases hA : (3 : Fin 4) ∈ A
    · simp only [hA, ↓reduceIte, h3]
    · simp only [hA, ↓reduceIte]
  · by_cases hA : (3 : Fin 4) ∈ A
    · simp only [hA, ↓reduceIte]
      split_ifs
      · rw [hother i hi, tower_eq0 i hi]
      · exact tower_eq0 i hi
    · simp only [hA, ↓reduceIte]
      split_ifs
      · exact hother i hi
      · rfl

section Run

variable {σ : RoundSchedule (Fin 4)} {pos : ℕ → DefectedView.Config 4}

theorem tower_cases (hrun : DefectedSsync.IsRun 2 joinRule startTower σ pos) (t : ℕ) :
    pos t = startTower ∨ pos t = fun _ => 0 := by
  induction t with
  | zero => exact Or.inl hrun.2.1
  | succ t ih =>
    have hs := hrun.2.2 t
    rcases ih with h | h
    · rw [h] at hs
      have := tower_step (σ t) hs
      split_ifs at this
      · exact Or.inr this
      · exact Or.inl this
    · rw [h] at hs
      exact Or.inr (const_stays (σ t) hs)

theorem tower_zero_stays (hrun : DefectedSsync.IsRun 2 joinRule startTower σ pos) {t : ℕ}
    (h : pos t = fun _ => 0) (t' : ℕ) (ht : t ≤ t') : pos t' = fun _ => 0 := by
  induction t', ht using Nat.le_induction with
  | base => exact h
  | succ m _ ih =>
    have hs := hrun.2.2 m
    rw [ih] at hs
    exact const_stays _ hs

theorem tower_active (hrun : DefectedSsync.IsRun 2 joinRule startTower σ pos) {s : ℕ}
    (hs : (3 : Fin 4) ∈ σ s) : pos (s + 1) = fun _ => 0 := by
  have hst := hrun.2.2 s
  rcases tower_cases hrun s with h | h
  · rw [h] at hst
    have := tower_step (σ s) hst
    simpa only [hs, ↓reduceIte] using this
  · rw [h] at hst
    exact const_stays _ hst

end Run

theorem tower_gathersWithin : DefectedSsync.GathersWithin 2 joinRule startTower 1 := by
  rintro σ pos hrun t ⟨b, -, hbT, hb⟩
  obtain ⟨s, -, hs, hsA⟩ := hb 0 (by norm_num) 3
  have hs' : s < b 1 := hs
  have hz := tower_zero_stays hrun (tower_active hrun hsA)
  have ht : s + 1 ≤ t := by omega
  exact ⟨fun i j => by rw [hz t ht], fun t' ht' => by rw [hz t' (le_trans ht ht'), hz t ht]⟩

theorem tower_admits (alg : (variantModel a).Algo) :
    (variantModel a).admits alg wTower := by
  show 3 ≤ 4
  norm_num

theorem tower_solves : (variantModel a).Solves joinRule wTower := by
  show DefectedSsync.Gathers 2 joinRule startTower
  intro σ pos hrun
  obtain ⟨s, -, hs⟩ := hrun.1.2 3 0
  have hz := tower_zero_stays hrun (tower_active hrun hs)
  exact ⟨s + 1, fun i j => by rw [hz (s + 1) le_rfl],
    fun t ht => by rw [hz t ht, hz (s + 1) le_rfl]⟩

theorem tower_timeBounded : (variantModel a).timeBounded joinRule wTower :=
  ⟨1, tower_gathersWithin⟩

theorem tower_not_within0 : ¬ DefectedSsync.GathersWithin 2 joinRule startTower 0 := by
  intro h
  have hrun := someRun_isRun 2 joinRule (allActive 4) startTower (allActive_isSSync (by norm_num))
  have := (h _ _ hrun 0 ⟨fun _ => 0, rfl, le_refl 0, fun k hk => absurd hk (Nat.not_lt_zero k)⟩).1 0 3
  rw [hrun.2.1] at this
  exact ptB_ne this.symm

/-- The time measure is informative: the solver needs exactly one epoch on the tower. -/
theorem tower_time_eq : (variantModel a).time joinRule wTower = 1 := by
  have hmem : (1 : ℕ) ∈ {T | DefectedSsync.GathersWithin 2 joinRule startTower T} :=
    tower_gathersWithin
  have hle : (variantModel a).time joinRule wTower ≤ 1 := Nat.sInf_le hmem
  apply le_antisymm hle
  rw [Nat.one_le_iff_ne_zero]
  intro h0
  have h0' : sInf {T | DefectedSsync.GathersWithin 2 joinRule startTower T} = 0 := h0
  rcases Nat.sInf_eq_zero.1 h0' with h | h
  · exact tower_not_within0 h
  · rw [h] at hmem
    exact hmem

theorem idle_not_solves_tower : ¬ (variantModel a).Solves idle wTower := by
  intro h
  have hs : DefectedSsync.Gathers 2 idle startTower := h
  have hrun := someRun_isRun 2 idle (allActive 4) startTower (allActive_isSSync (by norm_num))
  obtain ⟨T, hT, -⟩ := hs _ _ hrun
  have hc := isRun_stay (fun _ => rfl) hrun T
  have := hT 0 3
  rw [hc] at this
  exact ptB_ne this.symm

end

end MobilityMatters.Survey.Gathering.DefectedDistanceSsyncSanity
