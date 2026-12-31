module

public import MobilityMatters.Basic
public import MobilityMatters.Search.Domains
public import MobilityMatters.Problems.Other
public import MobilityMatters.Specs.Search
public import MobilityMatters.Formalization.Framework
public import MobilityMatters.Formalization.TeamFromInstance
public import MobilityMatters.Formalization.Claims.Evacuation.LineCrash
public import MobilityMatters.Formalization.Claims.Evacuation.LineF2f
public import MobilityMatters.Formalization.Claims.Evacuation.LineSr
public import MobilityMatters.Formalization.Claims.Evacuation.LineTwoSpeedsF2f
public import MobilityMatters.Formalization.Claims.Evacuation.LineTwoSpeedsWireless
public import MobilityMatters.Formalization.Claims.Evacuation.LineWireless
public import MobilityMatters.Formalization.Claims.Evacuation.RaysJunction

@[expose] public section

/-!
# Evacuation on the line and on the rays

The survey's family `evacuation` has 28 variants; this file models the ones whose
**domain** axis has the value `line` or `rays`:

* `line-f2f`, `line-wireless`, `line-two-speeds-f2f`, `line-two-speeds-wireless`,
  `line-sr` and `line-crash` are the variants on the **infinite line**: the robots
  start at the origin, the exit is at an unknown point at distance at least `1`
  from the origin, and the measure is the **competitive ratio**, the time by which
  every robot has reached the exit divided by that distance;
* `rays-junction` is the variant on **`m` rays** from a junction: the robots start
  at the junction, one per ray, the exit is at distance at least `1` on one of the
  rays, and the measure is again the competitive ratio.

The building blocks are the ones of the layer `MobilityMatters.Search`
(`Search/Domains.lean`):

* `LineExit` and `RaysExit` are the two domains: the exit is at distance at least
  `1` from the starting point;
* `SpeedBounded`, `EqualSpeeds` and `DistinctSpeeds` are the speed bound and the
  two values of the axis `speeds`;
* `FaceToFace`, `SenderReceiver` and `Wireless` are the three communication
  models, and `Reports`, `NoFaults` and `CrashFaults` are the fault models;
* `MobilityMatters.Problems` gives the goal (`evacTime`) and the number of
  robots, and `MobilityMatters.Specs` gives the causal reading of a strategy: the
  robots do not react to the exit before some robot has found it.

A **strategy** is a family of trajectories, one per robot, for every instance (the
position of the exit); the claims of the survey are stated over the models built
here, in the namespace `Claims.evacuation`.

What is proved here:

* the **two-robot wireless strategy** on the line -- the robots search in opposite
  directions and the one that finds the exit tells the other -- evacuates the line
  with competitive ratio exactly `3`, which is the survey's result for the variant
  `line-wireless` ([Chrobak2015GroupSearch]);
* no strategy with a competitive ratio below `1` evacuates the line in every
  instance (the trivial lower bound: the exit is at distance at least `1`);
* the star `Search.StarPoint` is a pseudo-metric space, so that the shared speed
  bound applies to the rays.

The sharp bounds of the other variants are *stated* (`stmt_…`), with the reason
they are not proved here: they are the results of [Bampas2019Speeds],
[Czyzowicz2021GroupEvacuation], [Czyzowicz2021NearMajority] and [Brandt2020Rays],
whose strategies (the doubling group search of the line, the two-speed strategies,
the sender/receiver protocol and the crash-robust protocol) are not formalised in
this file.
-/


namespace MobilityMatters.Survey.EvacuationLine

open MobilityMatters.Search
open MobilityMatters.Specs
open MobilityMatters.Problems
open MobilityMatters.Formalization

variable {k : ℕ}

/-! ## Instances, exits, and the physical constraints -/

/-- Robot `i` has found the exit `e` of the instance `e` by time `t`. -/
def FoundExit {X : Type*} (γ : X → Fin k → ℝ → X) (e : X) (i : Fin k) (t : ℝ) : Prop :=
  ∃ s, 0 ≤ s ∧ s ≤ t ∧ γ e i s = e

/-- The **physical constraints** of a strategy on a domain `X` whose robots start at
`o`, with **equal** speeds (the axis value `speeds = equal`): every robot starts at
`o`, every robot moves at unit speed, and the robots do not react to the exit
before some robot has found it -- the causal reading of `MobilityMatters.Specs.Causal`. -/
def EqualSpeedPhysical {X : Type*} [PseudoMetricSpace X]
    (γ : X → Fin k → ℝ → X) (o : X) : Prop :=
  (∀ w i, γ w i 0 = o) ∧ (∀ w, EqualSpeeds (γ w)) ∧ Causal γ

/-- The **physical constraints** of a strategy on a domain `X` whose robots start at
`o`, with **distinct** speeds (the axis value `speeds = distinct`): robot `i` has
its own maximum speed `v i`, which all the robots know. -/
def DistinctSpeedPhysical {X : Type*} [PseudoMetricSpace X]
    (γ : X → Fin k → ℝ → X) (o : X) (v : Fin k → ℝ) : Prop :=
  (∀ w i, γ w i 0 = o) ∧ (∀ w, DistinctSpeeds v (γ w)) ∧ Causal γ

/-! ## The communication models -/

/-- **Wireless** communication: a robot may react to the exit as soon as *any* robot
has found it, because the news travels instantly at any distance -- this is what
`Search.Wireless` says of the flow of information.  This is exactly the causal
reading of `MobilityMatters.Specs.Causal`: two instances that no robot has
reached yet produce the same movements. -/
def WirelessComm {X : Type*} (γ : X → Fin k → ℝ → X) : Prop := Causal γ

/-- The exits that robot `i` knows about by time `t` under **face-to-face**
communication: those found by a robot that `i` has met by then. -/
def FaceToFaceKnows {X : Type*} (γ : X → Fin k → ℝ → X) (i : Fin k) (t : ℝ) : Set X :=
  {e | ∃ j v w, 0 ≤ v ∧ v ≤ w ∧ w ≤ t ∧ γ e j v = e ∧ γ e i w = γ e j w}

/-- **Face-to-face** communication: the behaviour of a robot is a function of its own
history and of the exits it has been told about, and it is told about an exit only
by meeting a robot that has found it. -/
def FaceToFaceComm {X : Type*} (γ : X → Fin k → ℝ → X) : Prop :=
  ∀ i, ∃ f : (ℝ → Option X) → (ℝ → Set X) → ℝ → X,
    ∀ e t, γ e i t
      = f (fun s => if s < t then some (γ e i s) else none)
            (fun u => if u ≤ t then FaceToFaceKnows γ i u else ∅) t

/-- The exits that robot `i` knows about by time `t` under **sender/receiver**
communication: those found by a robot whose message can reach `i`. -/
def SenderReceiverKnows {X : Type*} (γ : X → Fin k → ℝ → X) (S : Set (Fin k))
    (i : Fin k) (t : ℝ) : Set X :=
  {e | ∃ j v, 0 ≤ v ∧ v ≤ t ∧ γ e j v = e ∧ SenderReceiver S (γ e) j i v t}

/-- **Sender/receiver** communication: the robots of `S` send to the others instantly
at any distance, and the robots outside `S` only receive; the behaviour of a robot
is a function of its own history and of the exits it has been told about. -/
def SenderReceiverComm {X : Type*} (γ : X → Fin k → ℝ → X) (S : Set (Fin k)) : Prop :=
  ∀ i, ∃ f : (ℝ → Option X) → (ℝ → Set X) → ℝ → X,
    ∀ e t, γ e i t
      = f (fun s => if s < t then some (γ e i s) else none)
            (fun u => if u ≤ t then SenderReceiverKnows γ S i u else ∅) t

/-! ## The goals -/

/-- The goal of the variants in which **every robot** must leave: every robot reaches
the exit of the instance within the time `T · d`, where `d` is the distance of the
exit from the point where the robots started and `T` is the claimed competitive
ratio. -/
def GoalAll {X : Type*} (γ : X → Fin k → ℝ → X) (T d : ℝ) (e : X) : Prop :=
  ∀ i, ∃ t, 0 ≤ t ∧ t ≤ T * d ∧ γ e i t = e

/-- The goal of the variants with **crash faults**: every robot that has not crashed
reaches the exit of the instance within the time `T · d`. -/
def GoalCrash {X : Type*} (γ : X → Fin k → ℝ → X) (T d : ℝ) (f : ℕ) (e : X) : Prop :=
  ∃ F : Finset (Fin k), F.card ≤ f ∧
    ∀ i ∉ F, ∃ t, 0 ≤ t ∧ t ≤ T * d ∧ γ e i t = e

/-! ## The line -/

/-- An instance of the **line** problem: the exit, a point of the line at distance at
least `1` from the origin, where the robots start. -/
abbrev LineInstance := {x : ℝ // LineExit x}

/-- A **line evacuation strategy**: for every position of the exit, the trajectory of
every robot; the competitive ratio the strategy claims; and the physical
constraints. -/
structure LineStrategy (k : ℕ) where
  /-- the trajectory of every robot, for every position of the exit -/
  γ : ℝ → Fin k → ℝ → ℝ
  /-- the competitive ratio the strategy claims -/
  T : ℝ
  /-- the robots start at the origin, move at unit speed, and do not react to the
      exit before it has been found -/
  physical : EqualSpeedPhysical γ 0

/-- A line evacuation strategy in which the robots communicate **face-to-face**. -/
structure LineF2FStrategy (k : ℕ) extends LineStrategy k where
  /-- a robot only reacts to the exit after meeting a robot that has found it -/
  comm : FaceToFaceComm γ

/-- A line evacuation strategy in which the robots communicate **wirelessly**. -/
structure LineWirelessStrategy (k : ℕ) extends LineStrategy k where
  /-- a robot reacts to the exit as soon as some robot has found it -/
  comm : WirelessComm γ

/-- A line evacuation strategy in which the robots of `S` **send** and the others
only **receive**. -/
structure LineSRStrategy (k : ℕ) (S : Set (Fin k)) extends LineStrategy k where
  /-- the senders tell everybody; the receivers learn only from the senders -/
  comm : SenderReceiverComm γ S

/-- A line evacuation strategy with **distinct** speeds: robot `i` has its own
maximum speed `v i`, known to all. -/
structure LineTwoSpeedStrategy (k : ℕ) (v : Fin k → ℝ) where
  /-- the trajectory of every robot, for every position of the exit -/
  γ : ℝ → Fin k → ℝ → ℝ
  /-- the competitive ratio the strategy claims -/
  T : ℝ
  /-- the robots start at the origin, move at their own speed, and do not react to
      the exit before it has been found -/
  physical : DistinctSpeedPhysical γ 0 v

/-- A line evacuation strategy with **distinct** speeds in which the robots
communicate **face-to-face**. -/
structure LineTwoSpeedF2FStrategy (k : ℕ) (v : Fin k → ℝ) extends LineTwoSpeedStrategy k v where
  /-- a robot only reacts to the exit after meeting a robot that has found it -/
  comm : FaceToFaceComm γ

/-- A line evacuation strategy with **distinct** speeds in which the robots
communicate **wirelessly**. -/
structure LineTwoSpeedWirelessStrategy (k : ℕ) (v : Fin k → ℝ)
    extends LineTwoSpeedStrategy k v where
  /-- a robot reacts to the exit as soon as some robot has found it -/
  comm : WirelessComm γ

/-- A line evacuation strategy with **crash faults**: up to `f` robots fail to
report the exit, but never report a false one. -/
structure LineCrashStrategy (k : ℕ) (f : ℕ) where
  /-- the trajectory of every robot, for every position of the exit -/
  γ : ℝ → Fin k → ℝ → ℝ
  /-- what every robot reports about the exit, at every time -/
  r : ℝ → Fin k → ℝ → Option ℝ
  /-- the competitive ratio the strategy claims -/
  T : ℝ
  /-- the robots start at the origin, move at unit speed, and do not react to the
      exit before it has been found -/
  physical : EqualSpeedPhysical γ 0
  /-- the fault model: at most `f` robots fail to report the exit -/
  faults : ∀ x, CrashFaults f (γ x) x (r x)

/-! ### The two-robot strategy: search in opposite directions -/

/-- The trajectory of robot `0` of the two-robot strategy: it goes to the right, and
when robot `1` finds the exit it turns around and goes to the exit.  If the exit is
at `x ≥ 0` it stops there; otherwise it comes back to it. -/
noncomputable def opp0 (x : ℝ) (t : ℝ) : ℝ :=
  if 0 ≤ x then min t x else -x - |t + x|

/-- The trajectory of robot `1` of the two-robot strategy: it goes to the left, and
when robot `0` finds the exit it turns around and goes to the exit.  If the exit is
at `x ≤ 0` it stops there; otherwise it comes back to it. -/
noncomputable def opp1 (x : ℝ) (t : ℝ) : ℝ :=
  if x ≤ 0 then max (-t) x else -x + |t - x|

/-- The **two-robot strategy** on the line: the two robots search in opposite
directions, and the one that finds the exit tells the other, which turns around and
goes to the exit.  This is the strategy of [Chrobak2015GroupSearch] for the line
with wireless communication; its competitive ratio is `3`. -/
noncomputable def oppositePos (x : ℝ) : Fin 2 → ℝ → ℝ
  | ⟨0, _⟩, t => opp0 x t
  | ⟨1, _⟩, t => opp1 x t

theorem opp0_zero (x : ℝ) : opp0 x 0 = 0 := by
  by_cases hx : 0 ≤ x
  · rw [opp0, ite_eq_left hx, min_eq_left hx]
  · have hneg : 0 + x < 0 := by linarith
    rw [opp0, ite_eq_right hx, abs_of_neg hneg]
    ring

theorem opp1_zero (x : ℝ) : opp1 x 0 = 0 := by
  by_cases hx : x ≤ 0
  · have hneg : -0 ≥ x := by linarith
    rw [opp1, ite_eq_left hx, max_eq_left hneg, neg_zero]
  · have hpos : 0 - x ≤ 0 := by linarith
    rw [opp1, ite_eq_right hx, abs_of_nonpos hpos]
    ring

/-- The two-robot strategy moves at unit speed: robot `0` goes right, and comes back
to the exit if it is on the other side. -/
theorem opp0_speed (x : ℝ) : SpeedBounded 1 (opp0 x) := by
  intro s t hs hst
  have key : |opp0 x s - opp0 x t| ≤ t - s := by
    by_cases hx : 0 ≤ x
    · have hform : ∀ u, opp0 x u = min u x := by
        intro u; simp [opp0, hx]
      rw [hform, hform]
      by_cases hss : s ≤ x
      · by_cases hts : t ≤ x
        · have hmin_s : min s x = s := min_eq_left hss
          have hmin_t : min t x = t := min_eq_left hts
          rw [hmin_s, hmin_t]
          apply (abs_le).2
          constructor <;> linarith
        · have hmin_s : min s x = s := min_eq_left hss
          have hmin_t : min t x = x := min_eq_right (le_of_not_ge hts)
          rw [hmin_s, hmin_t]
          apply (abs_le).2
          constructor <;> linarith
      · by_cases hts : t ≤ x
        · have hmin_s : min s x = x := min_eq_right (le_of_not_ge hss)
          have hmin_t : min t x = t := min_eq_left hts
          rw [hmin_s, hmin_t]
          apply (abs_le).2
          constructor <;> linarith
        · have hmin_s : min s x = x := min_eq_right (le_of_not_ge hss)
          have hmin_t : min t x = x := min_eq_right (le_of_not_ge hts)
          rw [hmin_s, hmin_t, abs_of_nonneg (by linarith)]
          linarith
    · have hform : ∀ u, opp0 x u = -x - |u + x| := by
        intro u; simp [opp0, hx]
      have h1 : abs (abs (t + x) - abs (s + x)) ≤ abs (t - s) := by
        have h := abs_abs_sub_abs_le_abs_sub (t + x) (s + x)
        rwa [show t + x - (s + x) = t - s by ring] at h
      have h2 : abs (t - s) = t - s := abs_of_nonneg (sub_nonneg.mpr hst)
      calc abs (opp0 x s - opp0 x t) = abs (abs (t + x) - abs (s + x)) := by
            rw [hform, hform]; congr 1 <;> ring
        _ ≤ abs (t - s) := h1
        _ = t - s := h2
        _ ≤ t - s := le_rfl
  simpa [SpeedBounded, Real.dist_eq] using key

/-- ... and so does robot `1`, which goes left. -/
theorem opp1_speed (x : ℝ) : SpeedBounded 1 (opp1 x) := by
  intro s t hs hst
  have key : |opp1 x s - opp1 x t| ≤ t - s := by
    by_cases hx : x ≤ 0
    · have hform : ∀ u, opp1 x u = max (-u) x := by
        intro u; simp [opp1, hx]
      rw [hform, hform]
      by_cases hss : x ≤ -s
      · by_cases hts : x ≤ -t
        · have hmax_s : max (-s) x = -s := max_eq_left hss
          have hmax_t : max (-t) x = -t := max_eq_left hts
          rw [hmax_s, hmax_t]
          apply (abs_le).2
          constructor <;> linarith
        · have hmax_s : max (-s) x = -s := max_eq_left hss
          have hmax_t : max (-t) x = x := max_eq_right (le_of_not_ge hts)
          rw [hmax_s, hmax_t]
          apply (abs_le).2
          constructor <;> linarith
      · have hxs : -s ≤ x := by linarith
        have hxt : -t ≤ x := by linarith
        have hmax_s : max (-s) x = x := max_eq_right hxs
        have hmax_t : max (-t) x = x := max_eq_right hxt
        rw [hmax_s, hmax_t, abs_of_nonneg (by linarith)]
        linarith
    · have hform : ∀ u, opp1 x u = -x + |u - x| := by
        intro u; simp [opp1, hx]
      have h1 : abs (abs (s - x) - abs (t - x)) ≤ abs (s - t) := by
        have h := abs_abs_sub_abs_le_abs_sub (s - x) (t - x)
        rwa [show s - x - (t - x) = s - t by ring] at h
      have h2 : abs (s - t) = t - s := by
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hst)]
      calc abs (opp1 x s - opp1 x t) = abs (abs (s - x) - abs (t - x)) := by
            rw [hform, hform]; congr 1 <;> ring
        _ ≤ abs (s - t) := h1
        _ = t - s := h2
        _ ≤ t - s := le_rfl
  simpa [SpeedBounded, Real.dist_eq] using key

/-- Robot `0` is at the exit at time `x`, when the exit is on its side. -/
theorem opp0_reaches (x : ℝ) (hx : 0 ≤ x) : opp0 x x = x := by
  rw [opp0, ite_eq_left hx, min_eq_left (le_refl x)]

/-- Robot `1` is at the exit at time `-x`, when the exit is on its side. -/
theorem opp1_reaches (x : ℝ) (hx : x ≤ 0) : opp1 x (-x) = x := by
  rw [opp1, ite_eq_left hx, neg_neg, max_eq_left (le_refl x)]

/-- **Before the exit is found**, robot `0` is at `s` and robot `1` is at `-s`: they
search in opposite directions, and they have not yet heard about the exit. -/
theorem opp0_initial (x s : ℝ) (h : s < |x|) : opp0 x s = s := by
  by_cases hx : 0 ≤ x
  · have habs : |x| = x := abs_of_nonneg hx
    rw [habs] at h
    rw [opp0, ite_eq_left hx, min_eq_left (by linarith)]
  · have hxneg : x < 0 := by linarith
    have hsx : s + x < 0 := by
      have habs : |x| = -x := abs_of_neg hxneg
      linarith
    rw [opp0, ite_eq_right hx, abs_of_neg hsx]
    linarith

theorem opp1_initial (x s : ℝ) (h : s < |x|) : opp1 x s = -s := by
  by_cases hx : x ≤ 0
  · have hle : x ≤ -s := by
      have habs : |x| = -x := abs_of_nonpos hx
      rw [habs] at h
      linarith
    rw [opp1, ite_eq_left hx, max_eq_left hle]
  · have hxpos : 0 < x := by linarith
    have hsx : s - x < 0 := by
      have habs : |x| = x := abs_of_nonneg (by linarith)
      linarith
    rw [opp1, ite_eq_right hx, abs_of_neg hsx]
    linarith

/-- If robot `0` is at the exit at time `s`, then the exit is at distance at most
`s` from the origin. -/
theorem opp0_ge (x s : ℝ) (hs : 0 ≤ s) (h : opp0 x s = x) : |x| ≤ s := by
  by_cases hx : 0 ≤ x
  · have hform : opp0 x s = min s x := by simp [opp0, hx]
    rw [hform] at h
    rw [abs_of_nonneg hx]
    by_cases h2 : s ≤ x
    · rw [min_eq_left h2] at h
      linarith
    · have h3 : x ≤ s := by linarith
      rw [min_eq_right h3] at h
      linarith
  · have hform : opp0 x s = -x - |s + x| := by simp [opp0, hx]
    rw [hform] at h
    have hxneg : x < 0 := by linarith
    rw [abs_of_neg hxneg]
    by_cases h2 : 0 ≤ s + x
    · rw [abs_of_nonneg h2] at h
      linarith
    · rw [abs_of_neg (by linarith)] at h
      linarith

/-- If robot `1` is at the exit at time `s`, then the exit is at distance at most
`s` from the origin. -/
theorem opp1_ge (x s : ℝ) (hs : 0 ≤ s) (h : opp1 x s = x) : |x| ≤ s := by
  by_cases hx : x ≤ 0
  · have hform : opp1 x s = max (-s) x := by simp [opp1, hx]
    rw [hform] at h
    rw [abs_of_nonpos hx]
    by_cases h2 : x ≤ -s
    · rw [max_eq_left h2] at h
      linarith
    · have h3 : -s ≤ x := by linarith
      rw [max_eq_right h3] at h
      linarith
  · have hform : opp1 x s = -x + |s - x| := by simp [opp1, hx]
    rw [hform] at h
    have hxpos : 0 < x := by linarith
    rw [abs_of_nonneg (by linarith)]
    by_cases h2 : 0 ≤ s - x
    · rw [abs_of_nonneg h2] at h
      linarith
    · rw [abs_of_neg (by linarith)] at h
      linarith

/-- **The exit is found at time `|x|`**: the exit is at distance `|x|` from the
origin, and the robot that goes towards it reaches it after `|x|` time units. -/
theorem opposite_reached_iff (x : ℝ) (t : ℝ) :
    Reached (oppositePos x) x t ↔ |x| ≤ t := by
  constructor
  · rintro ⟨i, s, hs0, hs1, hpos⟩
    fin_cases i
    · have h : |x| ≤ s := opp0_ge x s hs0 (by exact hpos)
      linarith
    · have h : |x| ≤ s := opp1_ge x s hs0 (by exact hpos)
      linarith
  · intro h
    by_cases hx : 0 ≤ x
    · refine ⟨⟨0, by decide⟩, |x|, abs_nonneg x, h, ?_⟩
      have habs : |x| = x := abs_of_nonneg hx
      rw [habs]
      exact opp0_reaches x hx
    · refine ⟨⟨1, by decide⟩, |x|, abs_nonneg x, h, ?_⟩
      have hxneg : x < 0 := by linarith
      have habs : |x| = -x := abs_of_neg hxneg
      rw [habs]
      exact opp1_reaches x (by linarith)

/-- **The two-robot strategy is causal**: the robots do not react to the exit before
some robot has found it. -/
theorem opposite_causal : Causal (oppositePos) := by
  intro x x' t hx hx' i s hs
  have h1 : t < |x| := lt_of_not_ge (fun hle => hx ((opposite_reached_iff x t).2 hle))
  have h2 : t < |x'| := lt_of_not_ge (fun hle => hx' ((opposite_reached_iff x' t).2 hle))
  have hlt1 : s < |x| := by linarith
  have hlt2 : s < |x'| := by linarith
  fin_cases i
  · simp only [oppositePos]
    rw [opp0_initial x s hlt1, opp0_initial x' s hlt2]
  · simp only [oppositePos]
    rw [opp1_initial x s hlt1, opp1_initial x' s hlt2]

/-- Robot `0` reaches the exit at time `3 |x|`, when the exit is on the other
side: it has to come back. -/
theorem opp0_far (x : ℝ) (hx : x < 0) : opp0 x (3 * |x|) = x := by
  have habs : |x| = -x := abs_of_neg hx
  rw [opp0, ite_eq_right (by linarith), habs]
  rw [show 3 * (-x) + x = -2 * x by ring, abs_of_nonneg (by linarith)]
  ring

/-- Robot `1` reaches the exit at time `3 |x|`, when the exit is on the other
side: it has to come back. -/
theorem opp1_far (x : ℝ) (hx : 0 < x) : opp1 x (3 * |x|) = x := by
  have habs : |x| = x := abs_of_nonneg (by linarith)
  rw [opp1, ite_eq_right (by linarith : ¬(x ≤ 0)), habs]
  rw [show 3 * x - x = 2 * x by ring, abs_of_nonneg (by linarith)]
  ring

/-- **The two-robot strategy evacuates the line with competitive ratio `3`**: every
robot is at the exit within the time `3 |x|`, where `|x|` is the distance of the
exit. -/
theorem opposite_goal (x : ℝ) : GoalAll oppositePos 3 |x| x := by
  intro i
  fin_cases i
  · by_cases hx : 0 ≤ x
    · refine ⟨|x|, abs_nonneg x, ?_, ?_⟩
      · nlinarith [abs_nonneg x]
      · simp only [oppositePos]
        have habs : |x| = x := abs_of_nonneg hx
        rw [habs]
        exact opp0_reaches x hx
    · refine ⟨3 * |x|, by positivity, le_rfl, ?_⟩
      simp only [oppositePos]
      exact opp0_far x (by linarith : x < 0)
  · by_cases hx : x ≤ 0
    · refine ⟨|x|, abs_nonneg x, ?_, ?_⟩
      · nlinarith [abs_nonneg x]
      · simp only [oppositePos]
        have habs : |x| = -x := abs_of_nonpos hx
        rw [habs]
        exact opp1_reaches x hx
    · refine ⟨3 * |x|, by positivity, le_rfl, ?_⟩
      simp only [oppositePos]
      exact opp1_far x (by linarith : 0 < x)

/-- **The two-robot wireless strategy** on the line, with competitive ratio `3`. -/
noncomputable def oppositeStrategy : LineWirelessStrategy 2 where
  γ := oppositePos
  T := 3
  physical := by
    refine ⟨?_, ?_, opposite_causal⟩
    · intro x i
      fin_cases i
      · exact opp0_zero x
      · exact opp1_zero x
    · intro x i
      fin_cases i
      · exact opp0_speed x
      · exact opp1_speed x
  comm := opposite_causal

/-! ## The rays -/

/-- An instance of the **rays** problem: the exit, a point of one of the `m` rays,
at distance at least `1` from the junction. -/
abbrev RaysInstance (m : ℕ) := {e : StarPoint m // RaysExit m e}

/-- The **junction** of the `m` rays, as it is seen from the ray `i`: the point of
radius `0` on that ray.  All the representations of the junction are at distance
`0` from each other, so they are the same point of the star. -/
def junctionOn (i : Fin m) : StarPoint m := (i, 0)

/-- The distance of a point of the star from the junction. -/
def rayRadius {m : ℕ} (p : StarPoint m) : ℝ := (p.2 : ℝ)

theorem starDist_self {m : ℕ} (p : StarPoint m) : starDist p p = 0 := by
  simp [starDist]

theorem starDist_comm {m : ℕ} (p q : StarPoint m) : starDist p q = starDist q p := by
  by_cases h : p.1 = q.1
  · simp [starDist, h, abs_sub_comm]
  · have h' : ¬(q.1 = p.1) := Ne.symm h
    simp [starDist, h, h', add_comm]

/-- The **triangle inequality** in the star: the distance between two points is the
length of the path between them through the junction. -/
theorem starDist_triangle {m : ℕ} (p q r : StarPoint m) :
    starDist p q ≤ starDist p r + starDist r q := by
  have habs : |(p.2 : ℝ) - (q.2 : ℝ)| ≤ (p.2 : ℝ) + (q.2 : ℝ) := by
    rw [abs_le]; constructor <;> linarith [abs_nonneg ((p.2 : ℝ) - (q.2 : ℝ))]
  have habs2 : (p.2 : ℝ) ≤ |(p.2 : ℝ) - (r.2 : ℝ)| + (r.2 : ℝ) := by
    have h1 : (p.2 : ℝ) - (r.2 : ℝ) ≤ |(p.2 : ℝ) - (r.2 : ℝ)| := le_abs_self _
    linarith
  have habs3 : (q.2 : ℝ) ≤ (r.2 : ℝ) + |(r.2 : ℝ) - (q.2 : ℝ)| := by
    have h1 : (q.2 : ℝ) - (r.2 : ℝ) ≤ |(r.2 : ℝ) - (q.2 : ℝ)| := by
      rw [abs_sub_comm]; exact le_abs_self _
    linarith
  by_cases hpq : p.1 = q.1
  · by_cases hpr : p.1 = r.1
    · simp only [starDist, if_pos hpq, if_pos hpr, if_pos (hpr.symm.trans hpq)]
      exact abs_sub_le (p.2 : ℝ) (r.2 : ℝ) (q.2 : ℝ)
    · by_cases hqr : r.1 = q.1
      · simp only [starDist, if_pos hpq, if_neg hpr, if_pos hqr]
        linarith [NNReal.coe_nonneg (r.2 : NNReal)]
      · simp only [starDist, if_pos hpq, if_neg hpr, if_neg hqr]
        linarith [NNReal.coe_nonneg (r.2 : NNReal)]
  · by_cases hpr : p.1 = r.1
    · by_cases hqr : r.1 = q.1
      · exact absurd (hqr.symm.trans hpr.symm).symm hpq
      · simp only [starDist, if_neg hpq, if_pos hpr, if_neg hqr]
        linarith
    · by_cases hqr : q.1 = r.1
      · simp only [starDist, if_neg hpq, if_neg hpr, if_pos hqr.symm]
        linarith
      · simp only [starDist, if_neg hpq, if_neg hpr, if_neg (Ne.symm hqr)]
        linarith [NNReal.coe_nonneg (r.2 : NNReal)]

/-- The star is a **pseudo-metric space** with the distance `starDist` of
`MobilityMatters.Search`. -/
noncomputable instance starPseudoMetricSpace (m : ℕ) : PseudoMetricSpace (StarPoint m) where
  dist := starDist
  dist_self := starDist_self
  dist_comm := starDist_comm
  dist_triangle := fun x y z => starDist_triangle x z y

/-- The **physical constraints** of a rays strategy: every robot starts at the
junction, moves at unit speed, and does not react to the exit before it has been
found. -/
def RaysPhysical {m : ℕ} (γ : StarPoint m → Fin m → ℝ → StarPoint m) : Prop :=
  (∀ e i, γ e i 0 = junctionOn i) ∧ (∀ e, EqualSpeeds (γ e)) ∧ Causal γ

/-- A **rays evacuation strategy**: for every position of the exit, the trajectory
of every robot; the competitive ratio the strategy claims; and the physical
constraints. -/
structure RaysStrategy (m : ℕ) where
  /-- the trajectory of every robot, for every position of the exit -/
  γ : StarPoint m → Fin m → ℝ → StarPoint m
  /-- the competitive ratio the strategy claims -/
  T : ℝ
  /-- the robots start at the junction, move at unit speed, and do not react to the
      exit before it has been found -/
  physical : RaysPhysical γ

/-- A rays evacuation strategy in which the robots communicate **wirelessly**. -/
structure RaysWirelessStrategy (m : ℕ) extends RaysStrategy m where
  /-- a robot reacts to the exit as soon as some robot has found it -/
  comm : WirelessComm γ

/-! ### The rays strategy: every robot explores its own ray -/

/-- The **distance of robot `i` from the junction** at time `t`: the robot goes out
on its own ray; when the exit is found (at time `d`) it comes back to the junction
and then goes out to the exit. -/
noncomputable def raysRadius {m : ℕ} (e : StarPoint m) (i : Fin m) (t : ℝ) : ℝ :=
  let d : ℝ := (e.2 : ℝ)
  let u : ℝ := max t 0
  if u ≤ d then u
  else if i = e.1 then d
  else abs (d - abs (u - d))

/-- The **ray** robot `i` is on at time `t`: its own ray until it has come back to
the junction, and then the ray of the exit. -/
noncomputable def raysRay {m : ℕ} (e : StarPoint m) (i : Fin m) (t : ℝ) : Fin m :=
  let d : ℝ := (e.2 : ℝ)
  let u : ℝ := max t 0
  if u ≤ d then i
  else if i = e.1 then e.1
  else if u ≤ 2 * d then i
  else e.1

theorem raysRadius_nonneg {m : ℕ} (e : StarPoint m) (i : Fin m) (t : ℝ) :
    0 ≤ raysRadius e i t := by
  have hd : 0 ≤ (e.2 : ℝ) := NNReal.coe_nonneg _
  dsimp only [raysRadius]
  split_ifs with h1 h2 h3
  · exact le_max_right _ _
  · exact hd
  · exact abs_nonneg _

/-- The **position** of robot `i` at time `t` in the rays model. -/
noncomputable def raysPos {m : ℕ} (e : StarPoint m) (i : Fin m) (t : ℝ) : StarPoint m :=
  (raysRay e i t, ⟨raysRadius e i t, raysRadius_nonneg e i t⟩)

/-! ## The models of the variants -/

/-- **The model of the variant "Line, any number of face-to-face robots"**: the
robots start at the origin of the line, the exit is at an unknown point at distance
at least `1`, the robots move at unit speed, and they can only tell each other the
position of the exit when they meet.  The measure is the **competitive ratio**: the
time by which every robot has reached the exit, divided by the distance of the
exit. -/
noncomputable def model_line_f2f (k : ℕ) : Model where
  assumptions := Claims.evacuation.assumptions_line_f2f
  World := LineInstance
  Algo := LineF2FStrategy k
  goal A w := GoalAll A.γ A.T |w| (w : ℝ)
  Solves A w := GoalAll A.γ A.T |w| (w : ℝ)
  team _ := k
  size _ := 0
  edges _ := 0
  degree _ := 0
  agents _ := k
  colours _ := 0
  bits _ _ := 0
  time A _ := Nat.ceil A.T
  -- the real measure of the family is the competitive ratio itself, and not
  -- its ceiling: the survey's bounds are ratios, and not numbers of rounds
  cost A _ := A.T

/-- **The model of the variant "Line, any number of wireless robots"**: as above,
but the news of the exit travels instantly. -/
noncomputable def model_line_wireless (k : ℕ) : Model where
  assumptions := Claims.evacuation.assumptions_line_wireless
  World := LineInstance
  Algo := LineWirelessStrategy k
  goal A w := GoalAll A.γ A.T |w| (w : ℝ)
  Solves A w := GoalAll A.γ A.T |w| (w : ℝ)
  team _ := k
  size _ := 0
  edges _ := 0
  degree _ := 0
  agents _ := k
  colours _ := 0
  bits _ _ := 0
  time A _ := Nat.ceil A.T
  -- the real measure of the family is the competitive ratio itself, and not
  -- its ceiling: the survey's bounds are ratios, and not numbers of rounds
  cost A _ := A.T

/-- The **speeds** of the two robots of the two-speed variants: robot `0` has maximum
speed `1`, robot `1` maximum speed `v`. -/
def twoSpeeds (v : ℝ) : Fin 2 → ℝ := fun i => if i = 0 then 1 else v

/-- **The model of the variant "Line, two face-to-face robots of different
speeds"**: robot `0` has maximum speed `1` and robot `1` maximum speed `v`, and both
know the speeds. -/
noncomputable def model_line_two_speeds_f2f (v : ℝ) : Model where
  assumptions := Claims.evacuation.assumptions_line_two_speeds_f2f
  World := LineInstance
  Algo := LineTwoSpeedF2FStrategy 2 (twoSpeeds v)
  goal A w := GoalAll A.γ A.T |w| (w : ℝ)
  Solves A w := GoalAll A.γ A.T |w| (w : ℝ)
  team _ := 2
  size _ := 0
  edges _ := 0
  degree _ := 0
  agents _ := 2
  colours _ := 0
  bits _ _ := 0
  time A _ := Nat.ceil A.T
  -- the real measure of the family is the competitive ratio itself, and not
  -- its ceiling: the survey's bounds are ratios, and not numbers of rounds
  cost A _ := A.T

/-- **The model of the variant "Line, two wireless robots of different speeds"**. -/
noncomputable def model_line_two_speeds_wireless (v : ℝ) : Model where
  assumptions := Claims.evacuation.assumptions_line_two_speeds_wireless
  World := LineInstance
  Algo := LineTwoSpeedWirelessStrategy 2 (twoSpeeds v)
  goal A w := GoalAll A.γ A.T |w| (w : ℝ)
  Solves A w := GoalAll A.γ A.T |w| (w : ℝ)
  team _ := 2
  size _ := 0
  edges _ := 0
  degree _ := 0
  agents _ := 2
  colours _ := 0
  bits _ _ := 0
  time A _ := Nat.ceil A.T
  -- the real measure of the family is the competitive ratio itself, and not
  -- its ceiling: the survey's bounds are ratios, and not numbers of rounds
  cost A _ := A.T

/-- **The model of the variant "Line, a sender and a receiver"**: robot `0` sends
and robot `1` only receives; the sender's message reaches the receiver instantly. -/
noncomputable def model_line_sr : Model where
  assumptions := Claims.evacuation.assumptions_line_sr
  World := LineInstance
  Algo := LineSRStrategy 2 ({0} : Set (Fin 2))
  goal A w := GoalAll A.γ A.T |w| (w : ℝ)
  Solves A w := GoalAll A.γ A.T |w| (w : ℝ)
  team _ := 2
  size _ := 0
  edges _ := 0
  degree _ := 0
  agents _ := 2
  colours _ := 0
  bits _ _ := 0
  time A _ := Nat.ceil A.T
  -- the real measure of the family is the competitive ratio itself, and not
  -- its ceiling: the survey's bounds are ratios, and not numbers of rounds
  cost A _ := A.T

/-- **The model of the variant "Line, `2f+1` wireless robots, `f` crash faults"**:
up to `f` robots fail to report the exit (but never report a false one), and every
robot that has not crashed has to reach it. -/
noncomputable def model_line_crash (f : ℕ) : Model where
  assumptions := Claims.evacuation.assumptions_line_crash
  World := LineInstance
  Algo := LineCrashStrategy (2 * f + 1) f
  goal A w := GoalCrash A.γ A.T |w| f (w : ℝ)
  Solves A w := GoalCrash A.γ A.T |w| f (w : ℝ)
  team _ := 2 * f + 1
  size _ := 0
  edges _ := 0
  degree _ := 0
  agents _ := 2 * f + 1
  colours _ := 0
  bits _ _ := 0
  time A _ := Nat.ceil A.T
  -- the real measure of the family is the competitive ratio itself, and not
  -- its ceiling: the survey's bounds are ratios, and not numbers of rounds
  cost A _ := A.T

/-- **The model of the variant "`m` rays, `k = m` wireless robots at the junction"**:
the `m` rays meet at the junction, the robots start there, and the exit is at
distance at least `1` on one of the rays. -/
noncomputable def model_rays_junction (m : ℕ) : Model where
  assumptions := Claims.evacuation.assumptions_rays_junction
  World := {e : StarPoint m // RaysExit m e}
  Algo := RaysWirelessStrategy m
  goal A w := GoalAll A.γ A.T (w.val.2 : ℝ) w.val
  Solves A w := GoalAll A.γ A.T (w.val.2 : ℝ) w.val
  team _ := m
  size _ := 0
  edges _ := 0
  degree _ := 0
  agents _ := m
  colours _ := 0
  bits _ _ := 0
  time A _ := Nat.ceil A.T
  -- the real measure of the family is the competitive ratio itself, and not
  -- its ceiling: the survey's bounds are ratios, and not numbers of rounds
  cost A _ := A.T

/-! ## The obligations of the survey -/

/-- **No strategy with a competitive ratio below `r` evacuates every instance.**
This is the shape of a lower bound on the competitive ratio: the measure `M.time`
of a strategy is the ratio it claims, so the bound says that every strategy that
evacuates *every* instance claims at least `r`.  (The generated obligation
`Needs M … r` of the framework reads, with a measure that does not depend on the
instance, "a strategy that claims less than `r` fails in *every* instance", which
is stronger than the survey's claim and is not the statement of the papers.) -/
def NeedsRatio (M : Model) (r : ℕ) : Prop :=
  ¬ ∃ alg : M.Algo, (∀ w : M.World, M.admits alg w → M.Solves alg w) ∧
    (∀ w : M.World, M.time alg w < r)

/-- The survey's claim that the competitive ratio of a variant is exactly `r`: some
strategy achieves it, and no strategy with a smaller ratio evacuates every
instance. -/
def ExactRatio (M : Model) (r : ℕ) : Prop :=
  Claim M (Bound.finite) (Bound.finite) (Bound.finite) (Bound.exact r) ∧
  NeedsRatio M r

/-! ### The trivial lower bound -/

/-- **A robot cannot reach the exit before the time equal to its distance**: the
robots start at the origin and move at speed at most `1`, so a robot that is at
the exit `x` at time `t` has `t ≥ |x|`. -/
theorem reaches_exit_ge_dist {k : ℕ} {γ : ℝ → Fin k → ℝ → ℝ}
    (hstart : ∀ x i, γ x i 0 = 0) (hspeed : ∀ x i, SpeedBounded 1 (γ x i))
    {x : ℝ} (i : Fin k) {t : ℝ} (ht : 0 ≤ t) (hreach : γ x i t = x) : |x| ≤ t := by
  have h1 : dist (γ x i 0) (γ x i t) = |x| := by
    rw [hstart x i, hreach, Real.dist_eq, show (0:ℝ) - x = -x by ring, abs_neg]
  have h2 : dist (γ x i 0) (γ x i t) ≤ t := by
    have h := hspeed x i 0 t (by norm_num) ht
    simpa [SpeedBounded] using h
  linarith

/-- **No line strategy with a competitive ratio below `1` evacuates every
instance**: the exit is at distance at least `1`, and a robot needs at least that
much time to reach it.  This is the shape of a lower bound for every variant of
the family on the line. -/
theorem line_needs_ratio_one {k : ℕ} (hk : 0 < k) {γ : ℝ → Fin k → ℝ → ℝ} {T : ℝ}
    (hphys : EqualSpeedPhysical γ 0) (hsol : ∀ w : LineInstance, GoalAll γ T |w| (w : ℝ))
    (htime : ∀ w : LineInstance, Nat.ceil T < 1) : False := by
  have hT : T ≤ 0 := by
    have hceil : Nat.ceil T < 1 := htime ⟨1, by norm_num [LineExit]⟩
    have hzero : Nat.ceil T = 0 := by omega
    exact (Nat.ceil_eq_zero.mp hzero)
  have hone : ∀ i, ∃ t, 0 ≤ t ∧ t ≤ T * |1| ∧ γ 1 i t = 1 := by
    have h := hsol ⟨1, by norm_num [LineExit]⟩
    simpa [GoalAll] using h
  obtain ⟨t, ht0, ht1, hreach⟩ := hone ⟨0, by omega⟩
  have habs1 : |(1 : ℝ)| = 1 := by norm_num
  have hdist : |(1 : ℝ)| ≤ t :=
    reaches_exit_ge_dist hphys.1 (fun x i => hphys.2.1 x i) ⟨0, by omega⟩ ht0 hreach
  have ht : t ≤ 0 := by nlinarith [habs1]
  linarith

/-- **No strategy with a competitive ratio below `1` evacuates the line in every
instance**, for the wireless variant. -/
theorem line_wireless_ratio_ge_one (k : ℕ) (hk : 0 < k) :
    NeedsRatio (model_line_wireless k) 1 := by
  rintro ⟨alg, hsol, htime⟩
  have hsol' : ∀ w : LineInstance, GoalAll alg.γ alg.T |w| (w : ℝ) := by
    intro w; simpa [model_line_wireless] using hsol w trivial
  have htime' : ∀ w : LineInstance, Nat.ceil alg.T < 1 := by
    intro w; simpa [model_line_wireless] using htime w
  exact line_needs_ratio_one hk alg.physical hsol' htime'

/-- **No strategy with a competitive ratio below `1` evacuates the line in every
instance**, for the face-to-face variant. -/
theorem line_f2f_ratio_ge_one (k : ℕ) (hk : 0 < k) : NeedsRatio (model_line_f2f k) 1 := by
  rintro ⟨alg, hsol, htime⟩
  have hsol' : ∀ w : LineInstance, GoalAll alg.γ alg.T |w| (w : ℝ) := by
    intro w; simpa [model_line_f2f] using hsol w trivial
  have htime' : ∀ w : LineInstance, Nat.ceil alg.T < 1 := by
    intro w; simpa [model_line_f2f] using htime w
  exact line_needs_ratio_one hk alg.physical hsol' htime'

/-- **No strategy with a competitive ratio below `1` evacuates the line in every
instance**, for the sender/receiver variant. -/
theorem line_sr_ratio_ge_one : NeedsRatio model_line_sr 1 := by
  rintro ⟨alg, hsol, htime⟩
  have hsol' : ∀ w : LineInstance, GoalAll alg.γ alg.T |w| (w : ℝ) := by
    intro w; simpa [model_line_sr] using hsol w trivial
  have htime' : ∀ w : LineInstance, Nat.ceil alg.T < 1 := by
    intro w; simpa [model_line_sr] using htime w
  exact line_needs_ratio_one (by decide) alg.physical hsol' htime'

/-! ### The line with wireless communication -/

/-- **Two wireless robots evacuate the line with competitive ratio exactly `3`**
([Chrobak2015GroupSearch]): the two robots search in opposite directions, and the
one that finds the exit tells the other, which turns around and goes to the exit.
Every robot is at the exit within the time `3 |x|`, where `|x|` is the distance of
the exit from the origin. -/
theorem line_wireless_result :
    Claims.evacuation.obligation_Bampas2019Speeds_line_wireless_1
      (model_line_wireless 2) rfl := by
  refine ⟨oppositeStrategy, trivial, trivial, trivial, ?_,
    ⟨(⟨1, by simp [LineExit]⟩ : LineInstance), trivial⟩, ?_⟩
  · intro w; simp [model_line_wireless, oppositeStrategy]
  · intro w _; exact opposite_goal (show LineInstance from w).val

/-- **Stated, not proved**: no strategy with a competitive ratio below `3` evacuates
the line in every instance.  This is the lower bound of [Chrobak2015GroupSearch],
as cited by [Czyzowicz2021GroupEvacuation]; its proof is a search argument and is
not reproduced here. -/
def stmt_lb_line_wireless_3 (M : Model)
    (hassumptions : M.assumptions = Claims.evacuation.assumptions_line_wireless) : Prop :=
  NeedsRatio M 3

/-- **Stated, not proved**: the competitive ratio of the line with wireless
communication is exactly `3`.  The upper bound is the theorem above; the lower
bound is `stmt_lb_line_wireless_3`. -/
def stmt_optimal_line_wireless (M : Model)
    (hassumptions : M.assumptions = Claims.evacuation.assumptions_line_wireless) : Prop :=
  ExactRatio M 3

/-! ### The line with face-to-face communication -/

/-- **Stated, not proved**: some strategy evacuates the line with face-to-face
communication with competitive ratio exactly `9`.  The strategy is the *doubling*
group search: the robots move together, exploring to distance `1`, `2`, `4`, ...
on each side of the origin, and the competitive ratio of the group search on the
line is `9` ([Chrobak2015GroupSearch], [Bampas2019Speeds]).  The cow-path analysis
of the doubling strategy is not formalised here. -/
def stmt_result_line_f2f (M : Model)
    (hassumptions : M.assumptions = Claims.evacuation.assumptions_line_f2f) : Prop :=
  Claim M (Bound.finite) (Bound.finite) (Bound.finite) (Bound.exact 9)

/-- **Stated, not proved**: no strategy with a competitive ratio below `9` evacuates
the line in every instance, with face-to-face communication.  This is the lower
bound of [Bampas2019Speeds] (Theorem 3.11), a full proof of `9d - o(d)`; it is not
reproduced here. -/
def stmt_lb_line_f2f_9 (M : Model)
    (hassumptions : M.assumptions = Claims.evacuation.assumptions_line_f2f) : Prop :=
  NeedsRatio M 9

/-- **Stated, not proved**: the competitive ratio of the line with face-to-face
communication is exactly `9`. -/
def stmt_optimal_line_f2f (M : Model)
    (hassumptions : M.assumptions = Claims.evacuation.assumptions_line_f2f) : Prop :=
  ExactRatio M 9

/-! ### The line with two robots of different speeds -/

/-- **Stated, not proved**: two face-to-face robots of speeds `1` and `v` evacuate
the line with competitive ratio `(1 + 3v)/(1 - v)` for `v ≤ 1/3` and `9v` for
`v ≥ 1/3` ([Bampas2019Speeds], Theorem 3.11).  The strategy of that theorem is not
formalised here. -/
def stmt_result_line_two_speeds_f2f (v : ℝ) (M : Model)
    (hassumptions : M.assumptions = Claims.evacuation.assumptions_line_two_speeds_f2f) : Prop :=
  Claim M (Bound.finite) (Bound.finite) (Bound.finite) (Bound.finite)

/-- **Stated, not proved**: two *wireless* robots of speeds `1` and `v` evacuate
the line with competitive ratio `(1 + 3v)/(1 - v)` for `v ≤ √17 - 4` and
`(2 + v + √(v² + 8v))/2` above ([Bampas2019Speeds], Theorem 4.8). -/
def stmt_result_line_two_speeds_wireless (v : ℝ) (M : Model)
    (hassumptions : M.assumptions = Claims.evacuation.assumptions_line_two_speeds_wireless) : Prop :=
  Claim M (Bound.finite) (Bound.finite) (Bound.finite) (Bound.finite)

/-- **Stated, not proved**: the optimal competitive ratio of the line with two
face-to-face robots of speeds `1` and `v` is `(1 + 3v)/(1 - v)` for `v ≤ 1/3` and
`9v` above ([Bampas2019Speeds], Theorem 3.11). -/
def stmt_optimal_line_two_speeds_f2f (v : ℝ) (M : Model)
    (hassumptions : M.assumptions = Claims.evacuation.assumptions_line_two_speeds_f2f) : Prop :=
  Claim M (Bound.finite) (Bound.finite) (Bound.finite)
    (Bound.atMost (fun _ => Nat.ceil (if v ≤ 1 / 3 then (1 + 3 * v) / (1 - v) else 9 * v)))

/-- **Stated, not proved**: the optimal competitive ratio of the line with two
wireless robots of speeds `1` and `v` is `(1 + 3v)/(1 - v)` for `v ≤ √17 - 4` and
`(2 + v + √(v² + 8v))/2` above ([Bampas2019Speeds], Theorem 4.8). -/
def stmt_optimal_line_two_speeds_wireless (v : ℝ) (M : Model)
    (hassumptions : M.assumptions = Claims.evacuation.assumptions_line_two_speeds_wireless) : Prop :=
  Claim M (Bound.finite) (Bound.finite) (Bound.finite)
    (Bound.atMost (fun _ =>
      Nat.ceil (if v ≤ Real.sqrt 17 - 4 then (1 + 3 * v) / (1 - v)
                else (2 + v + Real.sqrt (v ^ 2 + 8 * v)) / 2)))

/-! ### The line with a sender and a receiver -/

/-- **Stated, not proved**: a sender and a receiver evacuate the line with
competitive ratio exactly `3 + 2√2` ([Czyzowicz2021GroupEvacuation], Theorem 1).
The strategy of that theorem is not formalised here. -/
def stmt_result_line_sr (M : Model)
    (hassumptions : M.assumptions = Claims.evacuation.assumptions_line_sr) : Prop :=
  Claim M (Bound.finite) (Bound.finite) (Bound.finite) (Bound.finite)

/-- **Stated, not proved**: the competitive ratio of the line with a sender and a
receiver is exactly `3 + 2√2` ([Czyzowicz2021GroupEvacuation], Theorem 10). -/
def stmt_optimal_line_sr (M : Model)
    (hassumptions : M.assumptions = Claims.evacuation.assumptions_line_sr) : Prop :=
  Claim M (Bound.finite) (Bound.finite) (Bound.finite)
    (Bound.atMost (fun _ => Nat.ceil (3 + 2 * Real.sqrt 2)))

/- Not stated in Lean: it names no measure the model can state. **Open question of the survey**: close the gaps for one sender and many
receivers (`2 + √5` against `5`) and for many senders and one receiver (`3` against
about `5.681`) [Czyzowicz2021GroupEvacuation]. -/

/-! ### The line with crash faults -/

/-- **Stated, not proved**: `2f + 1` wireless robots, of which up to `f` may fail
to report the exit, evacuate the line with competitive ratio about `7.437` for
`(k, f) = (3, 1)`, `7.254` for `(5, 2)`, `7.147` for `(9, 4)`, tending to
`4 + 2√2` ([Czyzowicz2021NearMajority], Theorems 2.2, 3.1, 3.2). -/
def stmt_result_line_crash (f : ℕ) (M : Model)
    (hassumptions : M.assumptions = Claims.evacuation.assumptions_line_crash) : Prop :=
  Claim M (Bound.finite) (Bound.finite) (Bound.finite) (Bound.atMost (fun _ => 8))

/- Not stated in Lean: it names no measure the model can state. **Open question of the survey**: tight bounds for evacuation with `k = 2f + 1`
crash or Byzantine robots [Czyzowicz2021NearMajority]. -/

/-! ### The rays -/

/-- **Stated, not proved**: `m` wireless robots, one per ray, starting at the
junction, evacuate the rays with competitive ratio exactly `3`
([Brandt2020Rays], Observation 1): every robot explores its own ray, and when one
of them finds the exit the others come back to the junction and go to the exit.
The strategy is not formalised here. -/
def stmt_result_rays_junction (m : ℕ) (M : Model)
    (hassumptions : M.assumptions = Claims.evacuation.assumptions_rays_junction) : Prop :=
  Claim M (Bound.finite) (Bound.finite) (Bound.finite) (Bound.exact 3)

/-- **Stated, not proved**: no strategy with a competitive ratio below `3` evacuates
the rays in every instance ([Brandt2020Rays], Observation 2). -/
def stmt_lb_rays_junction_3 (M : Model)
    (hassumptions : M.assumptions = Claims.evacuation.assumptions_rays_junction) : Prop :=
  NeedsRatio M 3

/-- **Stated, not proved**: the competitive ratio of the rays with `k = m` robots at
the junction is exactly `3`. -/
def stmt_optimal_rays_junction (M : Model)
    (hassumptions : M.assumptions = Claims.evacuation.assumptions_rays_junction) : Prop :=
  ExactRatio M 3

/- Not stated in Lean: it names no measure the model can state. **Open question of the survey**: starting off the junction with `k = m`: close
`2 + √(7/3) ≈ 3.528` against `4` [Brandt2020Rays]. -/

/- Not stated in Lean: it names no measure the model can state. **Open question of the survey**: fewer robots than rays (`1 < k < m`): the
bounds `3 + 2⌊(m-1)/k⌋` and `1 + 2 (m-1)/k (1 + k/(m-1))^(1+(m-1)/k)` differ
[Brandt2020Rays]. -/

end MobilityMatters.Survey.EvacuationLine

