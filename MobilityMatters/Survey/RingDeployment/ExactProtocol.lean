module

public import MobilityMatters.Survey.RingDeployment.Models.Oriented

@[expose] public section

/-!
# The protocol *Uniform Known* of [Flocchini2008Deployment], Theorem 2, on `model_oriented`

[Flocchini2008Deployment] P. Flocchini, G. Prencipe, N. Santoro, *Self-deployment of mobile
sensors on a ring*, Theoret. Comput. Sci. 402 (2008) 67–80, §4 (Theorem 2, p. 73; protocol
*Uniform Known* §4.1 and its correctness §4.2, pp. 74–75).

## The model and the protocol

The generated model `model_oriented` (`Survey/RingDeployment/Models/Oriented.lean`) runs **one**
rule, told the team `k` (so the robots know `d = L/k`, the hypothesis of Theorem 2), on the
oriented circle; *Look* returns the occupied points in the robot's own frame (the robot stands
at `0`, the clockwise orientation is common), with unlimited visibility; *Move* is a clockwise
displacement, applied exactly; a round activates any set of robots, and the `async` value of
the scheduler asks for a **fair** round schedule (every robot is activated infinitely often)
that is the trace of a fair asynchronous execution.  The starts are pairwise distinct
(`startDistinct`, [Flocchini2008Deployment] §3).

The rule `uniformKnown` is the protocol of §4.1, verbatim, with the window of radius `2d`
simulated inside the unlimited view: the robot reads the clockwise distance `g` to its
clockwise neighbour (`gapOf`; `L` when it is alone), sees `dᵢ = min g (2d)`, does not move when
`dᵢ ≤ d`, and otherwise moves clockwise by `dᵢ - d`, i.e. to distance `d` from `s_{i+1}` if it
is visible and by `d` otherwise (`moveOf`).  It is oblivious: one colour, one state.

## The proof, against the paper's

The robots are numbered clockwise from the start and lifted to reals
`x 0 < x 1 < … < x (k-1) < x 0 + L` (`exists_sorted_lift`, `Sorted`); `gapAt L x j` is the
paper's `dⱼ`.  Every round is then a step of the lifted dynamics (`Run`), and the execution's
positions are the lifted ones (`uniformKnown_solves`, `hpos`).

| [Flocchini2008Deployment] | Lean | status |
|---|---|---|
| §4.1, protocol *Uniform Known* | `uniformKnown`, `moveOf`, `gapOf` | definition |
| §4.2, a sensor never passes its neighbour (implicit in Lemma 3) | `Run.sorted`, `gapOf_view` | PROVED |
| Lemma 3 (a white sensor cannot become grey) | `Run.white_succ`, `Run.min_gap_le_succ` | PROVED |
| a grey sensor does not move (rule) | `Run.still_of_le` | PROVED |
| Lemma 4 (a large sensor before frozen sensors becomes good) | `Run.freeze_of_next` (a robot whose clockwise neighbour has stopped reaches `dⱼ ≤ d` and stops; a far robot moves by `d` and its distance is bounded) | PROVED (own route) |
| Lemmas 5–7 (bubbles grow; the grey count decreases) | replaced by: a robot grey forever never moves, and `ring_induction` + `Run.freeze_of_next` stop every robot; otherwise all robots are white at some time | PROVED (own route) |
| Lemma 6's counting (`L = d·n`) | `sum_gapAt`, `gaps_eq_of_le`, `gaps_eq_of_ge` | PROVED |
| Theorem 3 (in finite time all sensors are good) | `Run.eventually_uniform` | PROVED |
| Theorem 2 (exact self-deployment, oriented, `d` known, ASYNC) | `uniformKnown_solves` | PROVED over `model_oriented` |

The rows themselves are in `Survey/RingDeployment/ExactProtocolRows.lean`.

## What is not said

* The model's ASYNC is the library's round-based restriction of the papers' ASYNC
  (`Scheduler.holds`, `docs/library-redesign.md` §6 item 6): a Look happens at the start of a
  round and the Move is atomic, so a robot never acts on an outdated snapshot across another
  robot's move inside its cycle.  The theorem covers every execution the model admits; the
  proof uses only the fairness of the round schedule.
* The model measures no time (`time = 0`); nothing is said about the number of rounds.
* The model's movement is rigid; the non-rigid moves of the movement axis are not modelled
  (`Assemble/RingDeploymentTeam.lean`, "What is not repaired here").
-/

namespace MobilityMatters.Survey.RingDeployment.ExactProtocol

open MobilityMatters.Common
open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphRobots
open MobilityMatters.Assemble.RingDeploymentTeam
open MobilityMatters.Survey.RingDeployment.Models

/-! ## The rule -/

/-- The **clockwise distance from the robot** to a point of its view: the representative in
`(0, L]` of the point (the robot itself, at `0`, is a full turn away). -/
noncomputable def arcRep (L : ℝ) (z : AddCircle L) : ℝ :=
  if h : 0 < L then
    haveI : Fact (0 < L) := ⟨h⟩
    ((AddCircle.equivIoc L 0 z : Set.Ioc (0 : ℝ) (0 + L)) : ℝ)
  else 0

/-- The coercion `(r : AddCircle L)` has clockwise representative `r` when `hL : 0 < L`, `h0 : 0 < r` and `h1 : r ≤ L`: the representative chosen by `arcRep L` lies in `(0, L]`, so it is `r` itself. -/
theorem arcRep_coe {L : ℝ} (hL : 0 < L) {r : ℝ} (h0 : 0 < r) (h1 : r ≤ L) :
    arcRep L (r : AddCircle L) = r := by
  have : Fact (0 < L) := ⟨hL⟩
  rw [arcRep, dite_eq_left hL]
  exact AddCircle.equivIoc_coe_of_mem ⟨h0, by simpa using h1⟩

/-- **The distance to the clockwise neighbour** `s_{i+1}` read off the view: the least
clockwise distance to an occupied point (`L` when the robot is alone). -/
noncomputable def gapOf (L : ℝ) (v : Set (AddCircle L)) : ℝ := sInf (arcRep L '' v)

/-- **The move of *Uniform Known*** for the known distance `d` and the distance `g` to the
clockwise neighbour: the robot locates clockwise at distance `2d`, so it sees
`dᵢ = min g (2d)`; if `dᵢ ≤ d` it does not move, otherwise it moves clockwise to distance `d`
from `s_{i+1}` (if visible: `g - d`; else `d`, i.e. `dᵢ - d` in both cases). -/
noncomputable def moveOf (d g : ℝ) : ℝ :=
  if min g (2 * d) ≤ d then 0 else min g (2 * d) - d

/-- **The protocol *Uniform Known*** ([Flocchini2008Deployment] §4.1), as a rule of the model:
oblivious (one colour, one state), told the team `k`, so `d = L/k`. -/
noncomputable def uniformKnown : CircleUniformAlgorithm where
  colours := 1
  states := 1
  program :=
    { init := 0
      initLight := 0
      compute := fun L x s v => (s, 0, moveOf (L / (x : ℝ)) (gapOf L v))
      stopped := fun _ => False
      staysWhenStopped := fun _ _ _ _ h => h.elim }

/-- `uniformKnown` is admissible for every `axes : GraphRobotAxes`. Its `colours` and `states` are both `1`, so the `memory = .none` clause holds by `⟨rfl, rfl⟩` and the `memory = .both` clause holds by `1 ≤ 1`. -/
theorem uniformKnown_admissible (axes : GraphRobotAxes) : uniformKnown.Admissible axes :=
  ⟨fun _ => ⟨rfl, rfl⟩, fun _ => le_rfl⟩

/-! ## Facts about the move -/

section Move

variable {d g : ℝ}

/-- If the distance `g` to the clockwise neighbour satisfies `h : g ≤ d`, then `min g (2 * d) ≤ d` and the `if` in `moveOf d g` takes the left branch, so the move is `0`. -/
theorem moveOf_of_le (h : g ≤ d) : moveOf d g = 0 :=
  ite_eq_left (le_trans (min_le_left _ _) h)

/-- If `d < g` (`h1`) and `g ≤ 2 * d` (`h2`), then `min g (2 * d) = g`, the `if` in `moveOf d g` takes the right branch, and the move is `g - d`. -/
theorem moveOf_of_mid (h1 : d < g) (h2 : g ≤ 2 * d) : moveOf d g = g - d := by
  have hm : min g (2 * d) = g := min_eq_left h2
  rw [moveOf, hm, ite_eq_right (not_le.mpr h1)]

/-- If `0 < d` (`hd`) and `2 * d < g` (`h`), then `min g (2 * d) = 2 * d`, the `if` in `moveOf d g` takes the right branch, and the move is `2 * d - d = d`. -/
theorem moveOf_of_far (hd : 0 < d) (h : 2 * d < g) : moveOf d g = d := by
  have hm : min g (2 * d) = 2 * d := min_eq_right h.le
  rw [moveOf, hm, ite_eq_right (by linarith)]
  ring

/-- For `0 < d` (`hd`) and every `g : ℝ`, the move `moveOf d g` is nonnegative: it is `0` when `g ≤ d`, `g - d` when `d < g ≤ 2 * d`, and `d` when `g > 2 * d`. -/
theorem moveOf_nonneg (hd : 0 < d) (g : ℝ) : 0 ≤ moveOf d g := by
  rcases le_or_gt g d with h | h
  · rw [moveOf_of_le h]
  rcases le_or_gt g (2 * d) with h2 | h2
  · rw [moveOf_of_mid h h2]; linarith
  · rw [moveOf_of_far hd h2]; exact hd.le

/-- After the move the robot is at least `min g d` behind its old neighbour position. -/
theorem min_le_sub_moveOf (hd : 0 < d) (g : ℝ) : min g d ≤ g - moveOf d g := by
  rcases le_or_gt g d with h | h
  · rw [moveOf_of_le h, min_eq_left h]; linarith
  rcases le_or_gt g (2 * d) with h2 | h2
  · rw [moveOf_of_mid h h2]; linarith [min_le_right g d]
  · rw [moveOf_of_far hd h2]; linarith [min_le_right g d]

end Move

/-! ## The lifted dynamics

The robots are numbered `0, …, k-1` clockwise and lifted to real positions `x 0 < … < x (k-1)
< x 0 + L`.  `nxt j` is the clockwise neighbour, and `gapAt L x j` is the distance `dⱼ` of the
paper. -/

section Dynamics

variable {k : ℕ} [NeZero k]

/-- The robot `0`. -/
def fz : Fin k := ⟨0, NeZero.pos k⟩

/-- The clockwise neighbour `s_{i+1}`. -/
def nxt (j : Fin k) : Fin k := ⟨(j.val + 1) % k, Nat.mod_lt _ (NeZero.pos k)⟩

/-- One full turn is added after the last robot. -/
def wrapOf (L : ℝ) (j : Fin k) : ℝ := if j.val + 1 < k then 0 else L

/-- The distance `dⱼ` from the robot `j` to its clockwise neighbour. -/
def gapAt (L : ℝ) (x : Fin k → ℝ) (j : Fin k) : ℝ := x (nxt j) - x j + wrapOf L j

/-- **No robot has passed another**: every gap is positive. -/
def Sorted (L : ℝ) (x : Fin k → ℝ) : Prop := ∀ j, 0 < gapAt L x j

/-- The positions as a sequence `y 0 ≤ … ≤ y k = y 0 + L`. -/
noncomputable def lift (L : ℝ) (x : Fin k → ℝ) (n : ℕ) : ℝ :=
  if h : n < k then x ⟨n, h⟩ else x fz + L

/-- When `h : j.val + 1 < k`, the clockwise neighbour does not wrap: `nxt j = ⟨j.val + 1, h⟩`, since `(j.val + 1) % k = j.val + 1`. -/
theorem nxt_of_lt {j : Fin k} (h : j.val + 1 < k) : nxt j = ⟨j.val + 1, h⟩ :=
  Fin.ext (Nat.mod_eq_of_lt h)

/-- When `h : ¬ j.val + 1 < k`, the clockwise neighbour wraps: `j.val + 1 = k`, so `(j.val + 1) % k = 0` and `nxt j = fz`, the robot `0`. -/
theorem nxt_of_not_lt {j : Fin k} (h : ¬ j.val + 1 < k) : nxt j = fz := by
  have hj : j.val + 1 = k := by have := j.isLt; omega
  apply Fin.ext
  show (j.val + 1) % k = 0
  rw [hj, Nat.mod_self]

/-- At an index `j.val` of a robot `j : Fin k`, the lifted sequence takes the left branch of `lift` (`j.val < k`) and `lift L x j.val = x j`. -/
theorem lift_val (L : ℝ) (x : Fin k → ℝ) (j : Fin k) : lift L x j.val = x j := by
  rw [lift, dite_eq_left j.isLt]

/-- At index `k`, past the last robot, the lifted sequence takes the right branch of `lift` and `lift L x k = x fz + L`: one full turn after robot `0`. -/
theorem lift_k (L : ℝ) (x : Fin k → ℝ) : lift L x k = x fz + L := by
  rw [lift, dite_eq_right (lt_irrefl k)]

/-- At index `0`, the lifted sequence takes the left branch of `lift` (as `0 < k` by `NeZero k`) and `lift L x 0 = x fz`. -/
theorem lift_zero (L : ℝ) (x : Fin k → ℝ) : lift L x 0 = x fz := by
  rw [lift, dite_eq_left (NeZero.pos k)]; rfl

/-- The gap `gapAt L x j` from robot `j` to its clockwise neighbour is the difference of consecutive lifted positions, `lift L x (j.val + 1) - lift L x j.val`; the `+ L` term of `wrapOf L j` for the last robot is absorbed by `lift L x k = x fz + L`. -/
theorem gapAt_lift (L : ℝ) (x : Fin k → ℝ) (j : Fin k) :
    gapAt L x j = lift L x (j.val + 1) - lift L x j.val := by
  rw [lift_val, gapAt, wrapOf]
  by_cases h : j.val + 1 < k
  · rw [ite_eq_left h, nxt_of_lt h, lift, dite_eq_left h]; ring
  · rw [ite_eq_right h, nxt_of_not_lt h, lift, dite_eq_right h]; ring

theorem lift_lt_of_sorted {L : ℝ} {x : Fin k → ℝ} (hs : Sorted L x) :
    ∀ m n, n + m + 1 ≤ k → lift L x n < lift L x (n + m + 1) := by
  intro m
  induction m with
  | zero =>
    intro n hn
    have h := hs ⟨n, by omega⟩
    rw [gapAt_lift] at h
    simpa using h
  | succ m ih =>
    intro n hn
    have h1 := ih n (by omega)
    have h := hs ⟨n + m + 1, by omega⟩
    rw [gapAt_lift] at h
    have : n + (m + 1) + 1 = n + m + 1 + 1 := by ring
    rw [this]
    simp only at h
    linarith

theorem lift_le_of_sorted {L : ℝ} {x : Fin k → ℝ} (hs : Sorted L x) {n m : ℕ} (hnm : n ≤ m)
    (hm : m ≤ k) : lift L x n ≤ lift L x m := by
  rcases Nat.eq_or_lt_of_le hnm with h | h
  · rw [h]
  · obtain ⟨c, rfl⟩ : ∃ c, m = n + c + 1 := ⟨m - n - 1, by omega⟩
    exact (lift_lt_of_sorted hs c n hm).le

/-- **The gaps add up to the ring.** -/
theorem sum_gapAt (L : ℝ) (x : Fin k → ℝ) : ∑ j, gapAt L x j = L := by
  have h1 : ∑ j : Fin k, gapAt L x j =
      ∑ j : Fin k, (fun n : ℕ => lift L x (n + 1) - lift L x n) (j : ℕ) := by
    exact Finset.sum_congr rfl (fun j _ => gapAt_lift L x j)
  rw [h1, Fin.sum_univ_eq_sum_range (fun n : ℕ => lift L x (n + 1) - lift L x n) k,
    Finset.sum_range_sub (lift L x) k, lift_k, lift_zero]
  ring

theorem gaps_eq_of_le {L d : ℝ} (hdk : d = L / k) {x : Fin k → ℝ}
    (hle : ∀ j, gapAt L x j ≤ d) : ∀ j, gapAt L x j = d := by
  have hk : (k : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne k)
  have hsum : ∑ j : Fin k, gapAt L x j = ∑ _j : Fin k, d := by
    rw [sum_gapAt, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hdk]
    field_simp
  intro j
  exact (Finset.sum_eq_sum_iff_of_le (fun j _ => hle j)).1 hsum j (Finset.mem_univ _)

theorem gaps_eq_of_ge {L d : ℝ} (hdk : d = L / k) {x : Fin k → ℝ}
    (hge : ∀ j, d ≤ gapAt L x j) : ∀ j, gapAt L x j = d := by
  have hk : (k : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne k)
  have hsum : ∑ _j : Fin k, d = ∑ j : Fin k, gapAt L x j := by
    rw [sum_gapAt, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hdk]
    field_simp
  intro j
  exact ((Finset.sum_eq_sum_iff_of_le (fun j _ => hge j)).1 hsum j (Finset.mem_univ _)).symm

/-- **Equal gaps are the uniform placement.** -/
theorem uniform_of_gaps {L d : ℝ} {x : Fin k → ℝ} (h : ∀ j, gapAt L x j = d) :
    ∀ j : Fin k, x j = x fz + (j.val : ℝ) * d := by
  have key : ∀ n, n ≤ k → lift L x n = lift L x 0 + (n : ℝ) * d := by
    intro n
    induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro hn
      have h1 := h ⟨n, by omega⟩
      rw [gapAt_lift] at h1
      simp only at h1
      rw [Nat.cast_succ]
      linarith [ih (by omega)]
  intro j
  have := key j.val j.isLt.le
  rwa [lift_val, lift_zero] at this

/-! ### The view of a robot -/

theorem arcRep_view {L : ℝ} (hL : 0 < L) {x : Fin k → ℝ} (hs : Sorted L x) (i j : Fin k) :
    arcRep L ((x i - x j : ℝ) : AddCircle L) = x i - x j + (if i.val ≤ j.val then L else 0) ∧
      gapAt L x j ≤ x i - x j + (if i.val ≤ j.val then L else 0) := by
  have hi := lift_val L x i
  have hj := lift_val L x j
  have hk := lift_k L x
  have h0 := lift_zero L x
  have hgap := gapAt_lift L x j
  by_cases hij : i.val ≤ j.val
  · rw [ite_eq_left hij]
    have a1 : lift L x i.val ≤ lift L x j.val := lift_le_of_sorted hs hij j.isLt.le
    have a2 : lift L x j.val < lift L x k := by
      have := lift_lt_of_sorted hs (k - j.val - 1) j.val (by have := j.isLt; omega)
      have e : j.val + (k - j.val - 1) + 1 = k := by have := j.isLt; omega
      rwa [e] at this
    have a3 : lift L x 0 ≤ lift L x i.val := lift_le_of_sorted hs (Nat.zero_le _) i.isLt.le
    have a4 : lift L x (j.val + 1) ≤ lift L x k := lift_le_of_sorted hs j.isLt le_rfl
    refine ⟨?_, by linarith⟩
    have hc : ((x i - x j : ℝ) : AddCircle L) = ((x i - x j + L : ℝ) : AddCircle L) := by
      rw [AddCircle.coe_add, AddCircle.coe_period, add_zero]
    rw [hc]
    exact arcRep_coe hL (by linarith) (by linarith)
  · rw [ite_eq_right hij]
    have hji : j.val + 1 ≤ i.val := by omega
    have a1 : lift L x (j.val + 1) ≤ lift L x i.val := lift_le_of_sorted hs hji i.isLt.le
    have a2 : lift L x i.val < lift L x k := by
      have := lift_lt_of_sorted hs (k - i.val - 1) i.val (by have := i.isLt; omega)
      have e : i.val + (k - i.val - 1) + 1 = k := by have := i.isLt; omega
      rwa [e] at this
    have a3 : lift L x 0 ≤ lift L x j.val := lift_le_of_sorted hs (Nat.zero_le _) j.isLt.le
    have a5 : lift L x j.val < lift L x (j.val + 1) := by
      have := lift_lt_of_sorted hs 0 j.val (by have := j.isLt; omega)
      simpa using this
    refine ⟨?_, by linarith⟩
    rw [add_zero]
    exact arcRep_coe hL (by linarith) (by linarith)

/-- **The rule reads the distance to its clockwise neighbour** from its view. -/
theorem gapOf_view {L : ℝ} (hL : 0 < L) {x : Fin k → ℝ} (hs : Sorted L x) (j : Fin k) :
    gapOf L (Set.range fun i => ((x i - x j : ℝ) : AddCircle L)) = gapAt L x j := by
  apply IsLeast.csInf_eq
  refine ⟨⟨_, ⟨nxt j, rfl⟩, ?_⟩, ?_⟩
  · rw [(arcRep_view hL hs (nxt j) j).1, gapAt, wrapOf]
    by_cases h : j.val + 1 < k
    · have hn : ¬ (nxt j).val ≤ j.val := by rw [nxt_of_lt h]; simp
      rw [ite_eq_right hn, ite_eq_left h]
    · have hn : (nxt j).val ≤ j.val := by rw [nxt_of_not_lt h]; exact Nat.zero_le _
      rw [ite_eq_left hn, ite_eq_right h]
  · rintro r ⟨z, ⟨i, rfl⟩, rfl⟩
    rw [(arcRep_view hL hs i j).1]
    exact (arcRep_view hL hs i j).2

/-! ### Runs of the lifted dynamics -/

variable {L d : ℝ} {x : ℕ → Fin k → ℝ} {act : ℕ → Fin k → Prop}

/-- The lifted dynamics: an active robot makes the move of *Uniform Known*, an inactive one
stays. -/
structure Run (L d : ℝ) (x : ℕ → Fin k → ℝ) (act : ℕ → Fin k → Prop) : Prop where
  hd : 0 < d
  on : ∀ t j, act t j → x (t + 1) j = x t j + moveOf d (gapAt L (x t) j)
  off : ∀ t j, ¬ act t j → x (t + 1) j = x t j
  sorted0 : Sorted L (x 0)

/-- How a gap changes in a round: the robot's move shortens it, its neighbour's lengthens it. -/
theorem gap_succ_eq (t : ℕ) (j : Fin k) :
    gapAt L (x (t + 1)) j =
      gapAt L (x t) j - (x (t + 1) j - x t j) + (x (t + 1) (nxt j) - x t (nxt j)) := by
  unfold gapAt; ring

namespace Run

variable (R : Run L d x act)
include R

theorem delta_bounds (t : ℕ) (j : Fin k) :
    0 ≤ x (t + 1) j - x t j ∧ x (t + 1) j - x t j ≤ moveOf d (gapAt L (x t) j) := by
  by_cases h : act t j
  · rw [R.on t j h]; constructor <;> linarith [moveOf_nonneg R.hd (gapAt L (x t) j)]
  · rw [R.off t j h]; constructor <;> linarith [moveOf_nonneg R.hd (gapAt L (x t) j)]

/-- `min dⱼ d` never decreases: the paper's Lemma 3 (a white robot stays white) and the fact
that the neighbour only moves away. -/
theorem min_gap_le_succ (t : ℕ) (j : Fin k) :
    min (gapAt L (x t) j) d ≤ gapAt L (x (t + 1)) j := by
  rw [gap_succ_eq]
  have h1 := R.delta_bounds t j
  have h2 := R.delta_bounds t (nxt j)
  have h3 := min_le_sub_moveOf R.hd (gapAt L (x t) j)
  linarith [h1.2, h2.1]

/-- **No robot passes another** (the invariant of the lifted positions). -/
theorem sorted (t : ℕ) : Sorted L (x t) := by
  induction t with
  | zero => exact R.sorted0
  | succ t ih =>
    intro j
    exact lt_of_lt_of_le (lt_min (ih j) R.hd) (R.min_gap_le_succ t j)

theorem mono_succ (t : ℕ) (j : Fin k) : x t j ≤ x (t + 1) j := by
  linarith [(R.delta_bounds t j).1]

theorem mono {s t : ℕ} (h : s ≤ t) (j : Fin k) : x s j ≤ x t j :=
  monotone_nat_of_le_succ (fun n => R.mono_succ n j) h

/-- **Lemma 3**: a white robot stays white. -/
theorem white_succ {t : ℕ} {j : Fin k} (h : d ≤ gapAt L (x t) j) : d ≤ gapAt L (x (t + 1)) j := by
  have := R.min_gap_le_succ t j
  rwa [min_eq_right h] at this

/-- A robot whose gap is at most `d` does not move. -/
theorem still_of_le {t : ℕ} {j : Fin k} (h : gapAt L (x t) j ≤ d) : x (t + 1) j = x t j := by
  have hb := R.delta_bounds t j
  rw [moveOf_of_le h] at hb
  linarith [hb.1, hb.2]

/-- **The analogue of Lemma 4**: if the clockwise neighbour of `j` no longer moves, then `j`
reaches distance at most `d` from it and stops. -/
theorem freeze_of_next (hfair : ∀ j t, ∃ t' ≥ t, act t' j) (j : Fin k) (T : ℕ)
    (hT : ∀ t ≥ T, x t (nxt j) = x T (nxt j)) :
    ∃ T' ≥ T, ∀ t ≥ T', gapAt L (x t) j ≤ d ∧ x t j = x T' j := by
  set U := x T (nxt j) + wrapOf L j with hU
  have hg : ∀ t ≥ T, gapAt L (x t) j = U - x t j := by
    intro t ht; rw [gapAt, hT t ht, hU]; ring
  have hA : ∃ s ≥ T, gapAt L (x s) j ≤ d := by
    by_contra hne
    push Not at hne
    have key : ∀ n : ℕ, ∃ s ≥ T, x T j + (n : ℝ) * d ≤ x s j := by
      intro n
      induction n with
      | zero => exact ⟨T, le_rfl, by simp⟩
      | succ n ih =>
        obtain ⟨s, hsT, hs⟩ := ih
        obtain ⟨s', hs's, hact⟩ := hfair j s
        have hgs' := hne s' (by omega)
        have hmono := R.mono hs's j
        have hon := R.on s' j hact
        by_cases h2 : gapAt L (x s') j ≤ 2 * d
        · rw [moveOf_of_mid hgs' h2] at hon
          have h3 := hne (s' + 1) (by omega)
          rw [hg (s' + 1) (by omega)] at h3
          rw [hg s' (by omega)] at hon
          linarith
        · rw [moveOf_of_far R.hd (not_le.mp h2)] at hon
          refine ⟨s' + 1, by omega, ?_⟩
          push_cast
          linarith
    obtain ⟨n, hn⟩ := exists_nat_gt ((U - x T j) / d)
    obtain ⟨s, hsT, hs⟩ := key n
    have h1 := hne s hsT
    rw [hg s hsT] at h1
    have h2 : U - x T j < (n : ℝ) * d := by
      have := (div_lt_iff₀ R.hd).1 hn
      linarith
    linarith [R.hd]
  obtain ⟨s, hsT, hs⟩ := hA
  refine ⟨s, hsT, ?_⟩
  have hm : ∀ m, gapAt L (x (s + m)) j ≤ d ∧ x (s + m) j = x s j := by
    intro m
    induction m with
    | zero => exact ⟨hs, rfl⟩
    | succ m ih =>
      have h1 : x (s + m + 1) j = x (s + m) j := R.still_of_le ih.1
      have h2 : x (s + (m + 1)) j = x s j := by rw [← add_assoc, h1, ih.2]
      refine ⟨?_, h2⟩
      rw [hg (s + (m + 1)) (by omega), h2, ← hg s hsT]
      exact hs
  intro t ht
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le ht
  exact hm m

end Run

/-- **Induction around the ring**: a property that holds at one robot and passes from the
clockwise neighbour to the robot holds at every robot. -/
theorem ring_induction (P : Fin k → Prop) (j0 : Fin k) (h0 : P j0)
    (hstep : ∀ j, P (nxt j) → P j) : ∀ j, P j := by
  have part1 : ∀ m (hm : m ≤ j0.val), P ⟨j0.val - m, by have := j0.isLt; omega⟩ := by
    intro m
    induction m with
    | zero => intro _; simpa using h0
    | succ m ih =>
      intro hm
      apply hstep
      have hlt : (j0.val - (m + 1)) + 1 < k := by have := j0.isLt; omega
      rw [nxt_of_lt hlt]
      have e : (⟨j0.val - (m + 1) + 1, hlt⟩ : Fin k) =
          ⟨j0.val - m, by have := j0.isLt; omega⟩ := Fin.ext (by simp; omega)
      rw [e]
      exact ih (by omega)
  have part2 : ∀ m (hm : j0.val < k - 1 - m), P ⟨k - 1 - m, by omega⟩ := by
    intro m
    induction m with
    | zero =>
      intro _
      apply hstep
      rw [nxt_of_not_lt (by simp; omega)]
      have e : (fz : Fin k) = ⟨j0.val - j0.val, by have := j0.isLt; omega⟩ :=
        Fin.ext (by simp [fz])
      rw [e]
      exact part1 j0.val le_rfl
    | succ m ih =>
      intro hm
      apply hstep
      have hlt : (k - 1 - (m + 1)) + 1 < k := by omega
      rw [nxt_of_lt hlt]
      have e : (⟨k - 1 - (m + 1) + 1, hlt⟩ : Fin k) = ⟨k - 1 - m, by omega⟩ :=
        Fin.ext (by simp; omega)
      rw [e]
      exact ih (by omega)
  intro j
  by_cases hj : j.val ≤ j0.val
  · have e : j = ⟨j0.val - (j0.val - j.val), by have := j0.isLt; omega⟩ := Fin.ext (by simp; omega)
    rw [e]
    exact part1 _ (by omega)
  · have e : j = ⟨k - 1 - (k - 1 - j.val), by omega⟩ :=
      Fin.ext (by simp; have := j.isLt; omega)
    rw [e]
    exact part2 _ (by have := j.isLt; omega)

namespace Run

variable (R : Run L d x act)
include R

/-- **Theorem 3 of the paper**: in finite time all the robots are good (every gap is `d`),
and they stay there. -/
theorem eventually_uniform (hdk : d = L / k) (hfair : ∀ j t, ∃ t' ≥ t, act t' j) :
    ∃ T, (∀ t ≥ T, x t = x T) ∧ ∀ j, gapAt L (x T) j = d := by
  by_cases hgrey : ∃ j0, ∀ t, gapAt L (x t) j0 < d
  · obtain ⟨j0, hj0⟩ := hgrey
    have hstill : ∀ t, x t j0 = x 0 j0 := by
      intro t
      induction t with
      | zero => rfl
      | succ t ih => rw [R.still_of_le (hj0 t).le, ih]
    have hfr : ∀ j, ∃ T, ∀ t ≥ T, x t j = x T j := by
      refine ring_induction _ j0 ⟨0, fun t _ => hstill t⟩ ?_
      rintro j ⟨T, hT⟩
      obtain ⟨T', -, h⟩ := R.freeze_of_next hfair j T hT
      exact ⟨T', fun t ht => (h t ht).2⟩
    choose Tf hTf using hfr
    have hfin := fun j => R.freeze_of_next hfair j (Tf (nxt j)) (hTf (nxt j))
    choose T' hT'ge hT' using hfin
    refine ⟨Finset.univ.sup T', ?_, ?_⟩
    · intro t ht
      funext j
      have hj : T' j ≤ Finset.univ.sup T' := Finset.le_sup (Finset.mem_univ j)
      rw [(hT' j t (le_trans hj ht)).2, (hT' j _ hj).2]
    · apply gaps_eq_of_le hdk
      intro j
      exact (hT' j _ (Finset.le_sup (Finset.mem_univ j))).1
  · push Not at hgrey
    choose tw htw using hgrey
    have hwhite : ∀ j, ∀ t ≥ tw j, d ≤ gapAt L (x t) j := by
      intro j t ht
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le ht
      induction m with
      | zero => exact htw j
      | succ m ih => exact R.white_succ (ih (by omega))
    set T := Finset.univ.sup tw
    have hgT : ∀ j, gapAt L (x T) j = d :=
      gaps_eq_of_ge hdk (fun j => hwhite j T (Finset.le_sup (Finset.mem_univ j)))
    have hm : ∀ m, x (T + m) = x T := by
      intro m
      induction m with
      | zero => rfl
      | succ m ih =>
        funext j
        rw [← add_assoc, R.still_of_le (by rw [ih, hgT j]), ih]
    refine ⟨T, ?_, hgT⟩
    intro t ht
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le ht
    exact hm m

end Run

end Dynamics

/-! ## The start: the robots sorted clockwise -/

theorem exists_sorted_lift {L : ℝ} (hL : 0 < L) {k : ℕ} [NeZero k] (s : Fin k → AddCircle L)
    (hs : Function.Injective s) :
    ∃ (b : AddCircle L) (ρ : Fin k ≃ Fin k) (a : Fin k → ℝ),
      Sorted L a ∧ ∀ j, s (ρ j) = b + (a j : AddCircle L) := by
  have : Fact (0 < L) := ⟨hL⟩
  set b := s fz
  let r : Fin k → ℝ := fun i => (AddCircle.equivIco L 0 (s i - b) : ℝ)
  have hr_coe : ∀ i, (r i : AddCircle L) = s i - b := fun i => AddCircle.coe_equivIco
  have hr_mem : ∀ i, 0 ≤ r i ∧ r i < L := by
    intro i
    have h := (AddCircle.equivIco L 0 (s i - b)).2
    exact ⟨h.1, by simpa using h.2⟩
  have hr_inj : Function.Injective r := by
    intro i i' h
    apply hs
    have := congrArg (fun z : ℝ => (z : AddCircle L)) h
    simp only [hr_coe] at this
    simpa using this
  set S : Finset ℝ := Finset.univ.image r
  have hcard : S.card = k := by
    rw [Finset.card_image_of_injective _ hr_inj, Finset.card_univ, Fintype.card_fin]
  set a := S.orderEmbOfFin hcard
  have hmem : ∀ j, ∃ i, r i = a j := by
    intro j
    obtain ⟨i, -, hi⟩ := Finset.mem_image.1 (S.orderEmbOfFin_mem hcard j)
    exact ⟨i, hi⟩
  choose ρf hρf using hmem
  have hρinj : Function.Injective ρf := by
    intro j j' h
    apply a.injective
    rw [← hρf j, ← hρf j', h]
  let ρ : Fin k ≃ Fin k := Equiv.ofBijective ρf (Finite.injective_iff_bijective.mp hρinj)
  refine ⟨b, ρ, fun j => a j, ?_, ?_⟩
  · intro j
    simp only [gapAt, wrapOf]
    by_cases h : j.val + 1 < k
    · rw [ite_eq_left h, nxt_of_lt h, add_zero, sub_pos]
      exact a.strictMono (show j < ⟨j.val + 1, h⟩ from Fin.mk_lt_mk.mpr (by omega) |>.trans_le' le_rfl)
    · rw [ite_eq_right h, nxt_of_not_lt h]
      have h1 := hr_mem (ρf j)
      have h2 := hr_mem (ρf fz)
      rw [hρf] at h1 h2
      linarith
  · intro j
    show s (ρf j) = b + ((a j : ℝ) : AddCircle L)
    rw [← hρf j, hr_coe]
    abel

/-- **The lifted trajectory**: from the sorted start `a`, an active robot makes the move of
*Uniform Known* on its gap, an inactive one stays. -/
noncomputable def liftTraj {k : ℕ} [NeZero k] (L d : ℝ) (a : Fin k → ℝ)
    (act : ℕ → Fin k → Prop) : ℕ → Fin k → ℝ
  | 0 => a
  | t + 1 => fun j => by
      classical
      exact liftTraj L d a act t j +
        if act t j then moveOf d (gapAt L (liftTraj L d a act t) j) else 0

/-! ## The protocol meets the goal on every instance with distinct starts -/

/-- **Theorem 2 of [Flocchini2008Deployment]** over the generated model: from every start with
distinct positions, every execution of *Uniform Known* under every fair asynchronous schedule
the model admits ends, in finite time, in the uniform placement, and stays there. -/
theorem uniformKnown_solves (w : CircleTeamInstance) (hinj : Function.Injective w.start) :
    circleTeamTask axes_oriented uniformKnown w.k w := by
  classical
  intro e he hsched
  have : NeZero w.k := ⟨by have := w.hk; omega⟩
  obtain ⟨hfair, -⟩ : ExecUnder (fun σ => σ.Fair) e ∧ AsyncRun e := hsched
  obtain ⟨b, ρ, a, hsa, hpos0⟩ := exists_sorted_lift w.hL w.start hinj
  set d : ℝ := w.L / (w.k : ℝ) with hd
  have hdpos : 0 < d := div_pos w.hL (by exact_mod_cast (NeZero.pos w.k))
  let act : ℕ → Fin w.k → Prop := fun t j => ρ j ∈ e.sched t
  -- the lifted positions
  let x : ℕ → Fin w.k → ℝ := liftTraj w.L d a act
  have hxs : ∀ t j, x (t + 1) j =
      x t j + (if act t j then moveOf d (gapAt w.L (x t) j) else 0) := fun t j => rfl
  have R : Run w.L d x act :=
    { hd := hdpos
      on := fun t j h => by rw [hxs, ite_eq_left h]
      off := fun t j h => by rw [hxs, ite_eq_right h, add_zero]
      sorted0 := hsa }
  -- the execution follows the lifted positions
  let P : ℕ → Fin w.k → AddCircle w.L := fun t i => (e.conf t i).1.1
  have hpos : ∀ t j, P t (ρ j) = b + ((x t j : ℝ) : AddCircle w.L) := by
    intro t
    induction t with
    | zero =>
      intro j
      show (e.conf 0 (ρ j)).1.1 = _
      rw [he]
      exact hpos0 j
    | succ t ih =>
      intro j
      by_cases hj : ρ j ∈ e.sched t
      · have hstep : P (t + 1) (ρ j) = P t (ρ j) +
            ((moveOf d (gapOf w.L (Set.range (fun i' => P t i' - P t (ρ j)))) : ℝ) :
              AddCircle w.L) := by
          show (e.conf (t + 1) (ρ j)).1.1 = _
          rw [e.step_eq t, step_active_position _ _ _ _ _ hj]
          rfl
        have hview : Set.range (fun i' => P t i' - P t (ρ j)) =
            Set.range (fun i => ((x t i - x t j : ℝ) : AddCircle w.L)) := by
          rw [← ρ.surjective.range_comp]
          congr 1
          funext i
          simp only [Function.comp_apply, ih, AddCircle.coe_sub]
          abel
        rw [hstep, hview, gapOf_view w.hL (R.sorted t) j, ih, R.on t j hj, AddCircle.coe_add,
          add_assoc]
      · show (e.conf (t + 1) (ρ j)).1.1 = _
        rw [e.step_eq t, step_inactive _ _ _ _ _ hj]
        exact (ih j).trans (by rw [R.off t j hj])
  obtain ⟨T, hT, hgT⟩ := R.eventually_uniform hd (fun j t => hfair (ρ j) t)
  have hunif := uniform_of_gaps hgT
  refine ⟨T, b + ((x T fz : ℝ) : AddCircle w.L), ρ, ?_, ?_⟩
  · intro t ht
    funext i
    obtain ⟨j, rfl⟩ := ρ.surjective i
    show P t (ρ j) = P T (ρ j)
    rw [hpos, hpos, hT t ht]
  · intro i
    show P T (ρ i) = _
    rw [hpos, hunif i, AddCircle.coe_add, add_assoc]

end MobilityMatters.Survey.RingDeployment.ExactProtocol
