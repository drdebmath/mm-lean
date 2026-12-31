module

public import MobilityMatters.Survey.RingDeployment.Goal

@[expose] public section

/-!
# Variant `ring-deployment/oriented`: the impossibility without orientation

Survey: `problems/ring-deployment.json`, variant `oriented` (oriented ring, asynchronous,
oblivious).  Its recorded lower bound is "impossible" for exact deployment *without
orientation, even semi-synchronous* [Flocchini2008Deployment, Theorem 1, p. 71]; this module
proves it, in the paper's own (unoriented, SSYNC, oblivious, unlimited visibility) model.  The
oriented variant's model is not used for it: the theorem is the reason chirality is assumed.
The documentation of the proof follows (moved from `Papers/Flocchini2008Deployment.lean`).

## Status table (survey / paper -> Lean -> status)

| statement | Lean name | status |
|---|---|---|
| Thm 1 (p. 71): no oblivious algorithm solves exact deployment on an unoriented ring, SSYNC, even `n` | `theorem1`, `theorem1_not_solves` | PROVED (oblivious sensors, even `n`; persistent memory not covered) |
| Claim 1 (p. 72) | `view_eq_zero`, `bad_of_deployed`, `not_bad_double` | PROVED (necessary-condition form) |
| Thm 2 (p. 73), protocol Uniform Known (p. 74), Lemma 3, Thm 3 (p. 75) (oriented, known `d`) | none here | NOT STATED in this file; PROVED over `model_oriented` in `Survey/RingDeployment/ExactProtocol.lean` (`uniformKnown_solves`, `Run.white_succ`, `Run.eventually_uniform`; hub task 119), whose moves are rigid and whose ASYNC is fair round runs (engine finding GR-async) |
| Lemmas 4-7 (pp. 74-75) | none here | NOT STATED in this file; replaced by an own route in `ExactProtocol.lean` (`Run.freeze_of_next`, `ring_induction`; hub task 119) |
| Lemmas 1-2 (pp. 74-75) | none | NOT STATED |
| Thm 4, Uniform Unknown, Lemmas 8-15, Thm 5 (`epsilon`-deployment, pp. 75-79) | none | NOT STATED |
| open (§6, p. 79): is `d` necessary on an oriented ring? | none | NOT STATED (text only; `model_oriented` tells the rule the team, hence `d`) |

## Survey linkage (artifact audit, hub task 337, 21 Nov 2026)

Classification **(c) result in its own model**, and **(b) supporting file** for
`Survey/RingDeployment/UnorientedBridge.lean` (`flocchini2008_theorem1`,
`flocchini2008_theorem1_execution` re-export `theorem1`, `theorem1_not_solves`). Record
`ring-deployment/oriented/lower_bound/Flocchini2008Deployment` ("impossible", precondition "exact
deployment without orientation, even semi-synchronous"): catalogue linkage `WITHDRAWN_NOT_STATED`;
the generated row `obligation_lb_Flocchini2008Deployment_oriented_0` was withdrawn by hub task 120,
because its precondition (no common orientation) is not a value of the variant. So no bridge to
`model_oriented` is possible; the differences (adversarial per-sensor frames against chirality,
SSYNC rigid moves against the engine's ASYNC, `d` unknown, even `n`) are tabulated in
`UnorientedBridge.lean`. The other records of the variant are not proved in this file:
`result/Flocchini2008Deployment` and `optimality/colours` are PROVED over `model_oriented` in
`Survey/RingDeployment/ExactProtocolRows.lean` (`obligation_Flocchini2008Deployment_oriented_0`,
`obligation_optimal_colours_oriented`; hub task 119), and the open question is NOT STATED (text).
-/

/-!
# Source paper: Self-deployment of mobile sensors on a ring (Flocchini, Prencipe and Santoro, 2008)

Paola Flocchini, Giuseppe Prencipe and Nicola Santoro, *Self-deployment of mobile sensors on
a ring*, **Theoretical Computer Science** 402(1):67–80, 2008 (preliminary version at
ALGOSENSORS 2006).  The PDF is `papers/Flocchini2008Deployment.pdf`.

This file formalises the model of §2 and the **impossibility of exact self-deployment on an
unoriented ring** (§3: Theorem 1, Claim 1 and the adversary of Algorithm 1), for **oblivious**
sensors.  The positive results of §4 and §5 are not formalised.

## The model (§2, the setting of §3)

* The ring is `AddCircle L`; a sensor is a point of it; there are `n` sensors.
* Each sensor has its own orientation of the ring (`Frame`); the ring is **unoriented**:
  the adversary chooses the frames.
* **View** (`View`): the multiset of the arcs from the sensor to all sensors, measured in its
  own orientation; visibility is unlimited, the sensors are anonymous.
* **Algorithm** (`Algo`): an **oblivious** program, the same for all sensors, from the view to
  a signed move length in the sensor's own orientation.
* **Execution** (`Execution`): semi-synchronous (SSYNC); the adversary picks a non-empty set of
  active sensors at every step, every sensor is active infinitely often; active sensors move
  rigidly by their computed move, inactive ones stay.
* **Exact self-deployment** (`Deployed`, the library's `IsUniform`): the sensors stand at
  `x₀ + k·L/n`, one at each point (§2: `dᵢ(t) = d = L/n` for all `i`).  An algorithm
  **solves** the problem (`Solves`) if every execution from a start with no two sensors at the
  same point is deployed from some time on (§2).

Two choices of the adversary are fixed in the model, which is legitimate for an
impossibility (an execution here is an execution of the paper's model): **rigid moves** (the
paper's (A2) allows a move to stop short, but does not force it), and the sensor's own
position as the **origin of its coordinate system**.

## The proof (the paper's)

1. `Y(a, b)` (`yPos`, `yFrame`): `S₁ = {0, …, m−1}` at `a + k·s`, clockwise; `S₂ = {m, …, 2m−1}`
   at `b − k·s`, the opposite orientation; `s = L/m`, `n = 2m`.
2. The two halves see the same view (`view_psi`, via the reflection `ψ`, `yPos_psi`), and
   all of `S₁` sees the same view (`view_rho`, via the rotation `ρ` by `s`); so every sensor
   has the same view (`view_eq_zero`) and computes the same move `o` (`yMove`).  This is the
   step "all sensors in `S₁` have the same view of the world and the same placement in `C` as
   those in `S₂`, but with the opposite orientation" of the proof of Claim 1.
3. Activating `S₁` alone, `S₂` alone, or everybody gives `Y` again, with the offset `b − a`
   changed by `−o`, `−o`, `−2o` (the `step` field of `adversary`).
4. A deployed `Y(a, b)` has `b − a ≡ s/2 (mod s)` (`bad_of_deployed`); if `b − a` is not
   `≡ s/2` but `b − a − o` is, then `b − a − 2o` is not (`not_bad_double`): this is
   "`β + γ = 360°/n`, hence `β + 2γ ≠ 360°/n`" of Claim 1(3).
5. The adversary (`adversary`, Algorithm 1) alternates `S₁` and `S₂`, and activates everybody
   when the half of the phase would make the offset `≡ s/2`.  The offset never is
   (`adv_not_bad`), so the sensors are never deployed (`adversary_never_deployed`); the start
   has no two sensors at the same point (`adversary_injective`); every sensor is active at
   least every two steps.

## Correspondence

| paper statement (number, page) | Lean name | status |
|---|---|---|
| §2, the model (ring, frames, view, Look–Compute–Move, SSYNC, exact self-deployment, "solves") | `Frame`, `Conf`, `View`, `Algo`, `displacement`, `Execution`, `Deployed`, `Solves` | DEFINED (oblivious sensors only; persistent memory, limited visibility and ASYNC are not modelled) |
| §3, the configuration `Y(α)` (p. 72) | `yPos`, `yFrame`, `yPsi`, `yRho` | DEFINED |
| §3, proof of Claim 1: all sensors of `Y(α)` have the same view (p. 72) | `yPos_psi`, `view_psi`, `view_rho`, `view_eq_zero` | PROVED |
| §3, Claim 1 (1)–(3) (p. 72) | `view_eq_zero`, `bad_of_deployed`, `not_bad_double`, the `step` field of `adversary` | PROVED in the form the proof of Theorem 1 uses: "reaches an exact self-deployment" is replaced by the necessary condition `Bad` (offset `≡ s/2 mod s`); not stated literally |
| §3, Algorithm 1, the adversary (p. 72) | `advStep`, `advAct`, `advState`, `adversary` | DEFINED (its test "would reach a deployment" replaced by `Bad`) |
| §3, Theorem 1 (p. 71) | `theorem1`, `theorem1_not_solves` | PROVED for **oblivious** sensors and every even `n = 2m ≥ 2` (the proof of the paper is for even `n`); the paper's statement for sensors with **persistent memory** is NOT STATED (see the gaps below) |
| §4, Theorem 2 (p. 73) | — | NOT STATED in this file; PROVED over `model_oriented` in `Survey/RingDeployment/ExactProtocol.lean` (`uniformKnown_solves`, hub task 119; rigid moves, fair round runs) |
| §4.1, protocol *Uniform Known* (p. 74) | — | NOT STATED in this file; DEFINED in `ExactProtocol.lean` (`uniformKnown`) |
| §4.2, Lemmas 1–2 (pp. 74–75) | — | NOT STATED |
| §4.2, Lemma 3 (pp. 74–75) | — | NOT STATED in this file; PROVED in `ExactProtocol.lean` (`Run.white_succ`) |
| §4.2, Lemmas 4–7 (pp. 74–75) | — | NOT STATED in this file; replaced by an own route in `ExactProtocol.lean` (`Run.freeze_of_next`, `ring_induction`) |
| §4.2, Theorem 3 (p. 75) | — | NOT STATED in this file; PROVED in `ExactProtocol.lean` (`Run.eventually_uniform`) |
| §5, Theorem 4, protocol *Uniform Unknown*, Lemmas 8–15, Theorem 5 (pp. 75–79) | — | NOT STATED |
| §6, open question: is `d` necessary on an oriented ring? (p. 79) | — | NOT STATED (text only) |

Statements of the paper: 21 (Theorems 1–5, Claim 1, Lemmas 1–15).  Genuinely proved: Theorem 1
for oblivious sensors (even `n`), and Claim 1 in the form used.  No hypothesis of `theorem1`
carries part of the argument (its only hypothesis is `0 < m`).

## Remarks on the paper (checked against the PDF twice)

* **Theorem 1 with persistent memory.**  The proof of Claim 1(1)–(2) uses only that the sensors
  of `S₁` and `S₂` have the same view and placement.  With persistent memory the sensors also
  need the same *memory*, and under the alternation of Algorithm 1 (`S₁` alone, then `S₂`
  alone) their histories differ (after step (a), `S₁` has seen one view and `S₂` none).  So
  the proof as written covers oblivious sensors (and the steps where both halves are
  activated together), not the persistent-memory case the statement and the abstract claim.
  This is a gap in the proof, not a claim that the statement is false.
* **Theorem 1 and `n`.**  The statement does not fix `n`; the proof takes `n` even.  That
  suffices for "no algorithm solves the problem for every `n`"; the file proves it for each
  even `n`.  Nothing is claimed here about odd `n`.  (An earlier version of this file said the
  theorem is false for `n = 2`; that was wrong: the proof works for `m = 1`, and the file's
  theorem covers it.)
* **Lemma 6** reads `l(W_k) ≥ d · |W_k| + 1` in the text, while its proof (and Lemma 5, which
  uses it) has `d · (|W_k| + 1)`: a missing parenthesis, most likely.
* The earlier version of this file also claimed gaps in Lemmas 4 and 5; they were not checked
  against a formalisation and are withdrawn.

## The model of the library

The generated model of the family `ring-deployment` (`Survey/RingDeployment`) has only the
oriented variant and a blind Look (`circleView_blind` in `Survey/RingDeployment/Proofs.lean`),
so it cannot state Theorem 1; no obligation is discharged through this file.
-/

namespace MobilityMatters.Variants.RingDeployment.Oriented

open MobilityMatters.Survey.RingDeployment
open Classical

/-! ## The model of the paper (§2) -/

/-- The **frame** of a sensor: the orientation of its own coordinate system on the ring.
`true` means that the positive direction of the sensor is the *clockwise* one, `false` that it
is the *counterclockwise* one (§3: "In absence of common orientation of `C`"). -/
abbrev Frame := Bool

/-- A **configuration** of the `n` sensors on the ring of length `L`: the point of the ring at
which each sensor stands (§2: "Let `S = {s₁, …, sₙ}` be the `n` sensors initially randomly
placed on the ring `C`"). -/
abbrev Conf (L : ℝ) (n : ℕ) := Fin n → AddCircle L

/-- The **view** of a sensor: the multiset of the arcs from the sensor to every sensor
(itself included, at `0`), measured in the sensor's *own* orientation (§2, *Locate*: "It
determines, in its own coordinate system, the positions of the other sensors within its radius
of visibility").  The visibility is unlimited (the setting of §3).  The sensors are anonymous,
so the view is a multiset: it does not say which sensor is where.

Taking the sensor's own position as the origin of its coordinate system is a choice of the
adversary, which the impossibility of §3 may make. -/
noncomputable def View [Fact (0 < L)] (n : ℕ) (frame : Fin n → Frame) (pos : Conf L n)
    (i : Fin n) : Multiset ℝ :=
  (Finset.univ : Finset (Fin n)).val.map fun j =>
    if frame i then Clockwise L (pos i) (pos j) else Clockwise L (pos j) (pos i)

/-- An **oblivious algorithm**: the same program for every sensor, from the current view to the
signed length of the move, in the sensor's own orientation (§2, *Compute*).  A signed length
is at least as expressive as a destination point together with the way round the ring. -/
abbrev Algo := Multiset ℝ → ℝ

/-- The **displacement** of a sensor whose program answers `o`, in the global orientation. -/
def displacement (frame : Frame) (o : ℝ) : ℝ := if frame then o else -o

/-- An **execution** of the oblivious algorithm `A` under the semi-synchronous scheduler
(§2, SSYNC) with rigid moves.

* `act t` is the set of the sensors active at the step `t`, chosen by the adversary;
* an active sensor moves by its displacement, computed on the configuration at the beginning
  of the step, and an inactive sensor does not move;
* at least one sensor is active at every step, and every sensor is active infinitely often
  (§2, SSYNC).

Rigid moves are one of the behaviours (A2) allows, so an execution here is an execution of the
paper's model; this is the right direction for an impossibility. -/
structure Execution (L : ℝ) (n : ℕ) (A : Algo) [Fact (0 < L)] where
  /-- the configuration at the beginning of the step `t` -/
  conf : ℕ → Conf L n
  /-- the frame of each sensor, fixed by the adversary -/
  frame : Fin n → Frame
  /-- the sensors active at the step `t` -/
  act : ℕ → Set (Fin n)
  /-- active sensors move according to `A`, inactive ones stay -/
  step : ∀ t i, conf (t + 1) i =
    if i ∈ act t then conf t i + ((displacement (frame i) (A (View n frame (conf t) i)) : ℝ) :
      AddCircle L) else conf t i
  /-- at least one sensor is active at every step -/
  nonempty : ∀ t, (act t).Nonempty
  /-- every sensor is active infinitely often -/
  fair : ∀ i t, ∃ t' ≥ t, i ∈ act t'

/-- **Exact self-deployment** at a configuration (§2: `dᵢ(t) = d = L/n` for all `i`): the
sensors stand at the points `x₀ + k·L/n`, one at each.  This is the library's `IsUniform`. -/
abbrev Deployed (L : ℝ) {n : ℕ} (cfg : Conf L n) : Prop := IsUniform L cfg

/-- An oblivious algorithm **solves exact self-deployment** on `n` sensors (§2): in every
execution from a start with no two sensors at the same point, there is a time from which on the
sensors are deployed. -/
def Solves (L : ℝ) [Fact (0 < L)] (n : ℕ) (A : Algo) : Prop :=
  ∀ e : Execution L n A, Function.Injective (e.conf 0) →
    ∃ t₀, ∀ t ≥ t₀, Deployed L (e.conf t)

/-! ## Arithmetic on the ring -/

theorem coe_eq_coe_iff' {L : ℝ} (x y : ℝ) :
    (x : AddCircle L) = (y : AddCircle L) ↔ ∃ z : ℤ, y - x = z * L := by
  rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
  constructor
  · rintro ⟨z, hz⟩; exact ⟨-z, by rw [zsmul_eq_mul] at hz; push_cast; linarith⟩
  · rintro ⟨z, hz⟩; exact ⟨-z, by rw [zsmul_eq_mul]; push_cast; linarith⟩

/-! ## The configuration `Y(α)` of §3 -/

variable {L : ℝ} {m : ℕ}

/-- The side `s = L/m` of the two regular `m`-gons (`m = n/2`); it is `2d`. -/
noncomputable def ySp (L : ℝ) (m : ℕ) : ℝ := L / (m : ℝ)

/-- **The configuration `Y`** with parameters `a, b`: the sensors `k < m` (the set `S₁`) stand
at `a + k·s`, and the sensors `m + k` (the set `S₂`) at `b − k·s`.  Both halves are regular
`m`-gons, rotated against each other by `α = b − a` (modulo `s`). -/
noncomputable def yPos (L : ℝ) (m : ℕ) (a b : ℝ) (i : Fin (2 * m)) : AddCircle L :=
  if i.val < m then ((a + (i.val : ℝ) * ySp L m : ℝ) : AddCircle L)
  else ((b - ((i.val - m : ℕ) : ℝ) * ySp L m : ℝ) : AddCircle L)

/-- The frames of `Y`: `S₁` clockwise, `S₂` the opposite orientation (§3). -/
def yFrame {m : ℕ} (i : Fin (2 * m)) : Frame := decide (i.val < m)

/-- The value of the pairing `ψ` of the two halves: `k ↔ m + k`. -/
def yPsiVal (m : ℕ) (k : ℕ) : ℕ := if k < m then m + k else k - m

/-- The pairing `ψ` of the two halves. -/
def yPsi {m : ℕ} (i : Fin (2 * m)) : Fin (2 * m) :=
  ⟨yPsiVal m i.val, by unfold yPsiVal; split <;> omega⟩

theorem yPsi_involutive {m : ℕ} : Function.Involutive (yPsi (m := m)) := by
  intro i; apply Fin.ext; simp only [yPsi, yPsiVal]; split_ifs <;> omega

theorem yFrame_psi {m : ℕ} (i : Fin (2 * m)) : yFrame (yPsi i) = !yFrame i := by
  have := i.isLt
  unfold yFrame yPsi yPsiVal
  by_cases h : i.val < m <;> simp [h]
  all_goals omega

theorem yPos_of_lt {a b : ℝ} {i : Fin (2 * m)} (h : i.val < m) :
    yPos L m a b i = ((a + (i.val : ℝ) * ySp L m : ℝ) : AddCircle L) := by
  simp only [yPos, h, if_true]

theorem yPos_of_ge {a b : ℝ} {i : Fin (2 * m)} (h : ¬ i.val < m) :
    yPos L m a b i = ((b - ((i.val - m : ℕ) : ℝ) * ySp L m : ℝ) : AddCircle L) := by
  simp only [yPos, h, if_false]

/-- **The symmetry of `Y`**: `pos (ψ i) + pos i = a + b`, so `ψ` is a reflection of the ring
exchanging the two halves. -/
theorem yPos_psi (a b : ℝ) (i : Fin (2 * m)) :
    yPos L m a b (yPsi i) + yPos L m a b i = ((a + b : ℝ) : AddCircle L) := by
  have hi := i.isLt
  by_cases h : i.val < m
  · have h1 : ¬ (yPsi i).val < m := by simp only [yPsi, yPsiVal, h, if_true]; omega
    have h2 : (yPsi i).val - m = i.val := by simp only [yPsi, yPsiVal, h, if_true]; omega
    rw [yPos_of_ge h1, yPos_of_lt h, h2, ← AddCircle.coe_add]
    congr 1; ring
  · have h1 : (yPsi i).val < m := by simp only [yPsi, yPsiVal, h, if_false]; omega
    have h2 : (yPsi i).val = i.val - m := by simp only [yPsi, yPsiVal, h, if_false]
    rw [yPos_of_lt h1, yPos_of_ge h, h2, ← AddCircle.coe_add]
    congr 1; ring

/-- Reindexing a view by a permutation of the sensors does not change it. -/
theorem map_univ_perm {n : ℕ} {β : Type*} (e : Fin n ≃ Fin n) (f : Fin n → β) :
    (Finset.univ : Finset (Fin n)).val.map (fun k => f (e k)) =
      (Finset.univ : Finset (Fin n)).val.map f := by
  show Multiset.map (f ∘ e) _ = _
  rw [← Multiset.map_map f e]
  congr 1
  exact Multiset.map_univ_val_equiv e

/-- **The two halves see the same view** (§3, the proof of Claim 1: "all sensors in `S₁` have
the same view of the world and the same placement in `C` as those in `S₂`, but with the
opposite orientation"). -/
theorem view_psi [Fact (0 < L)] (a b : ℝ) (i : Fin (2 * m)) :
    View (2 * m) yFrame (yPos L m a b) (yPsi i) = View (2 * m) yFrame (yPos L m a b) i := by
  set pos := yPos L m a b
  have hc : ∀ j, pos (yPsi j) = ((a + b : ℝ) : AddCircle L) - pos j := fun j =>
    eq_sub_of_add_eq (yPos_psi a b j)
  have hcw : ∀ i j, Clockwise L (pos (yPsi j)) (pos (yPsi i)) = Clockwise L (pos i) (pos j) := by
    intro i j
    simp only [Clockwise, hc, sub_sub_sub_cancel_left]
  let e : Fin (2 * m) ≃ Fin (2 * m) := yPsi_involutive.toPerm _
  unfold View
  rw [← map_univ_perm e]
  simp only [e, Function.Involutive.coe_toPerm, yFrame_psi]
  congr 1; funext k
  rcases Bool.eq_false_or_eq_true (yFrame i) with hf | hf <;> simp [hf, hcw]

/-- The value of the rotation `ρ` of `Y` by one side `s`: `k ↦ k + 1` on `S₁`, `m + k ↦
m + k − 1` on `S₂`, cyclically. -/
def yRhoVal (m : ℕ) (k : ℕ) : ℕ :=
  if k < m then (if k + 1 < m then k + 1 else 0) else (if m < k then k - 1 else 2 * m - 1)

theorem yRho_lt {m : ℕ} (i : Fin (2 * m)) : yRhoVal m i.val < 2 * m := by
  have := i.isLt; unfold yRhoVal; split_ifs <;> omega

/-- The rotation `ρ` of the sensors of `Y`. -/
def yRho {m : ℕ} (i : Fin (2 * m)) : Fin (2 * m) := ⟨yRhoVal m i.val, yRho_lt i⟩

theorem yRho_injective {m : ℕ} : Function.Injective (yRho (m := m)) := by
  intro i j h
  have hv := congrArg Fin.val h
  have hi := i.isLt; have hj := j.isLt
  apply Fin.ext
  simp only [yRho, yRhoVal] at hv
  split_ifs at hv <;> omega

theorem ySp_mul (hm : 0 < m) : (m : ℝ) * ySp L m = L := by
  unfold ySp; field_simp

/-- `ρ` is the rotation of `Y` by `s`: `pos (ρ i) = pos i + s`. -/
theorem yPos_rho (hm : 0 < m) (a b : ℝ) (i : Fin (2 * m)) :
    yPos L m a b (yRho i) = yPos L m a b i + ((ySp L m : ℝ) : AddCircle L) := by
  have hi := i.isLt
  have hL := ySp_mul (L := L) hm
  have hv : (yRho i).val = yRhoVal m i.val := rfl
  by_cases h1 : i.val < m
  · by_cases h2 : i.val + 1 < m
    · have hr : (yRho i).val = i.val + 1 := by rw [hv, yRhoVal, if_pos h1, if_pos h2]
      rw [yPos_of_lt (by omega), yPos_of_lt h1, hr, ← AddCircle.coe_add]
      congr 1; push_cast; ring
    · have hr : (yRho i).val = 0 := by rw [hv, yRhoVal, if_pos h1, if_neg h2]
      rw [yPos_of_lt (by omega), yPos_of_lt h1, hr, ← AddCircle.coe_add]
      have hv : (i.val : ℝ) = m - 1 := by
        have : i.val + 1 = m := by omega
        have : ((i.val + 1 : ℕ) : ℝ) = (m : ℝ) := by rw [this]
        push_cast at this; linarith
      rw [hv, show a + ((m : ℝ) - 1) * ySp L m + ySp L m = (a + ((0 : ℕ) : ℝ) * ySp L m) + L by
        push_cast; linear_combination hL, AddCircle.coe_add_period]
  · by_cases h2 : m < i.val
    · have hr : (yRho i).val = i.val - 1 := by rw [hv, yRhoVal, if_neg h1, if_pos h2]
      rw [yPos_of_ge (by omega), yPos_of_ge h1, hr, ← AddCircle.coe_add]
      congr 1
      rw [show i.val - 1 - m = (i.val - m) - 1 by omega,
        Nat.cast_sub (show 1 ≤ i.val - m by omega)]
      ring
    · have hr : (yRho i).val = 2 * m - 1 := by rw [hv, yRhoVal, if_neg h1, if_neg h2]
      rw [yPos_of_ge (by omega), yPos_of_ge h1, hr, ← AddCircle.coe_add]
      have hv0 : i.val - m = 0 := by omega
      have hv2 : ((2 * m - 1 - m : ℕ) : ℝ) = m - 1 := by
        rw [show 2 * m - 1 - m = m - 1 by omega, Nat.cast_sub (by omega : 1 ≤ m)]; simp
      rw [hv0, hv2, show b - ((0 : ℕ) : ℝ) * ySp L m + ySp L m
        = b - ((m : ℝ) - 1) * ySp L m + L by push_cast; linear_combination hL,
        AddCircle.coe_add_period]

theorem yFrame_rho {m : ℕ} (i : Fin (2 * m)) : yFrame (yRho i) = yFrame i := by
  have := i.isLt
  simp only [yFrame, yRho, yRhoVal]; split_ifs <;> simp <;> omega

/-- The rotation does not change the view. -/
theorem view_rho [Fact (0 < L)] (hm : 0 < m) (a b : ℝ) (i : Fin (2 * m)) :
    View (2 * m) yFrame (yPos L m a b) (yRho i) = View (2 * m) yFrame (yPos L m a b) i := by
  let e : Fin (2 * m) ≃ Fin (2 * m) :=
    Equiv.ofBijective _ (Finite.injective_iff_bijective.mp yRho_injective)
  unfold View
  rw [← map_univ_perm e]
  simp only [e, Equiv.ofBijective_apply, yFrame_rho, yPos_rho hm, Clockwise,
    add_sub_add_right_eq_sub]

/-- **Every sensor of `Y` has the same view**: that of the sensor `0`. -/
theorem view_eq_zero [Fact (0 < L)] (hm : 0 < m) (a b : ℝ) (i : Fin (2 * m)) :
    View (2 * m) yFrame (yPos L m a b) i =
      View (2 * m) yFrame (yPos L m a b) ⟨0, by omega⟩ := by
  have key : ∀ k (hk : k < m), View (2 * m) yFrame (yPos L m a b) ⟨k, by omega⟩ =
      View (2 * m) yFrame (yPos L m a b) ⟨0, by omega⟩ := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      have hr : yRho (⟨k, by omega⟩ : Fin (2 * m)) = ⟨k + 1, by omega⟩ := by
        apply Fin.ext; simp only [yRho, yRhoVal]; rw [if_pos (by omega), if_pos hk]
      rw [← hr, view_rho hm, ih (by omega)]
  by_cases h : i.val < m
  · exact key i.val h
  · rw [← view_psi a b i]
    have h1 : (yPsi i).val < m := by
      have := i.isLt; simp only [yPsi, yPsiVal, if_neg h]; omega
    exact key _ h1

/-! ## Claim 1: the effect of one step on `Y` -/

/-- The common move of the sensors of `Y` (all have the same view). -/
noncomputable def yMove (L : ℝ) [Fact (0 < L)] (hm : 0 < m) (A : Algo) (a b : ℝ) : ℝ :=
  A (View (2 * m) yFrame (yPos L m a b) ⟨0, by omega⟩)

theorem yPos_S1 {a b a' b' : ℝ} {i : Fin (2 * m)} (h : i.val < m) :
    yPos L m a' b' i = yPos L m a b i + ((a' - a : ℝ) : AddCircle L) := by
  simp only [yPos, if_pos h, ← AddCircle.coe_add]; congr 1; ring

theorem yPos_S2 {a b a' b' : ℝ} {i : Fin (2 * m)} (h : ¬ i.val < m) :
    yPos L m a' b' i = yPos L m a b i + ((b' - b : ℝ) : AddCircle L) := by
  simp only [yPos, if_neg h, ← AddCircle.coe_add]; congr 1; ring

/-- The configuration `Y(a, b)` is **uniformly deployed only if** `b − a ≡ s/2 (mod s)`:
the offset of the two `m`-gons must be half a side. -/
def Bad (s α : ℝ) : Prop := ∃ q : ℤ, α - s / 2 = q * s

theorem ySp_pos [Fact (0 < L)] (hm : 0 < m) : 0 < ySp L m :=
  div_pos Fact.out (by exact_mod_cast hm)

/-- **A deployed `Y` is `Bad`** (the geometric content of "`β + γ = 360°/n`", §3). -/
theorem bad_of_deployed [Fact (0 < L)] (hm : 0 < m) (a b : ℝ)
    (hd : Deployed L (yPos L m a b)) : Bad (ySp L m) (b - a) := by
  obtain ⟨x₀, σ, hσ⟩ := hd
  set s := ySp L m
  have hs := ySp_pos (L := L) hm
  have hL : (m : ℝ) * s = L := ySp_mul hm
  have hn : ((2 * m : ℕ) : ℝ) ≠ 0 := by positivity
  have hd2 : L / ((2 * m : ℕ) : ℝ) = s / 2 := by
    simp only [s, ySp]; push_cast; field_simp
  -- the clockwise neighbour of the sensor `0`
  let i0 : Fin (2 * m) := ⟨0, by omega⟩
  let k0 := σ.symm i0
  have hk0 := k0.isLt
  let k1 : Fin (2 * m) := ⟨if k0.val + 1 < 2 * m then k0.val + 1 else 0, by split_ifs <;> omega⟩
  have hnext : yPos L m a b (σ k1) = yPos L m a b i0 + ((s / 2 : ℝ) : AddCircle L) := by
    have h0 : yPos L m a b i0 = x₀ + ((((k0 : ℕ) : ℝ) * (L / ((2 * m : ℕ) : ℝ)) : ℝ)) := by
      rw [← hσ k0]; simp [k0]
    rw [hσ k1, h0, hd2, add_assoc, ← AddCircle.coe_add]
    by_cases h : k0.val + 1 < 2 * m
    · simp only [k1, if_pos h]; congr 2; push_cast; ring
    · have hv : (k0.val : ℝ) = 2 * m - 1 := by
        have : k0.val + 1 = 2 * m := by omega
        have : ((k0.val + 1 : ℕ) : ℝ) = ((2 * m : ℕ) : ℝ) := by rw [this]
        push_cast at this; linarith
      simp only [k1, if_neg h, hv]
      rw [show ((0 : ℕ) : ℝ) * (s / 2) = (((2 : ℝ) * m - 1) * (s / 2) + s / 2) - L by
        push_cast; linear_combination -hL]
      rw [AddCircle.coe_sub, AddCircle.coe_period, sub_zero]
  set j := σ k1
  have hj := j.isLt
  have ha : yPos L m a b i0 = ((a : ℝ) : AddCircle L) := by
    simp [yPos, i0, hm]
  rw [ha, ← AddCircle.coe_add] at hnext
  by_cases h : j.val < m
  · exfalso
    simp only [yPos, if_pos h] at hnext
    obtain ⟨z, hz⟩ := (coe_eq_coe_iff' _ _).mp hnext
    have hz' : (2 * (z * m) : ℝ) = 1 - 2 * (j.val : ℝ) := by
      have := mul_left_cancel₀ hs.ne' (show s * ((1 - 2 * (j.val : ℝ)) / 2) = s * (z * m) by
        linear_combination hz - (z : ℝ) * hL)
      linarith
    have hint : (2 * (z * m) : ℤ) = 1 - 2 * (j.val : ℤ) := by exact_mod_cast hz'
    omega
  · simp only [yPos, if_neg h] at hnext
    obtain ⟨z, hz⟩ := (coe_eq_coe_iff' _ _).mp hnext
    refine ⟨((j.val - m : ℕ) : ℤ) - z * m, ?_⟩
    push_cast
    linear_combination -hz + (z : ℝ) * hL

/-- **Claim 1, in the form the adversary uses.**  If `b − a` is not `Bad` and `b − a − o` is
`Bad`, then `b − a − 2o` is not `Bad`: if moving one half deploys the sensors, moving both
does not ("since `β + 2γ ≠ 360°/n`"). -/
theorem not_bad_double {s α o : ℝ} (hs : s ≠ 0) (h0 : ¬ Bad s α) (h1 : Bad s (α - o)) :
    ¬ Bad s (α - 2 * o) := by
  rintro ⟨q', hq'⟩
  obtain ⟨q, hq⟩ := h1
  exact h0 ⟨2 * q - q', by push_cast; linarith⟩

/-! ## The adversary (Algorithm 1) -/

/-- One step of the adversary, on the parameters `(a, b)` of `Y`: at even steps it is in the
phase (a) of Algorithm 1 (activate `S₁`, or everybody if `S₁` alone would deploy the sensors);
at odd steps in the phase (b) (the same with `S₂`).  The test "would deploy" is replaced by
the stronger test `Bad`, which is what makes the configuration never deployed. -/
noncomputable def advStep (L : ℝ) [Fact (0 < L)] (hm : 0 < m) (A : Algo) (t : ℕ) (p : ℝ × ℝ) :
    ℝ × ℝ :=
  let o := yMove L hm A p.1 p.2
  if Bad (ySp L m) (p.2 - p.1 - o) then (p.1 + o, p.2 - o)
  else if t % 2 = 0 then (p.1 + o, p.2) else (p.1, p.2 - o)

/-- The active sensors chosen by the adversary. -/
noncomputable def advAct (L : ℝ) [Fact (0 < L)] (hm : 0 < m) (A : Algo) (t : ℕ) (p : ℝ × ℝ) :
    Set (Fin (2 * m)) :=
  if Bad (ySp L m) (p.2 - p.1 - yMove L hm A p.1 p.2) then Set.univ
  else if t % 2 = 0 then {i | i.val < m} else {i | ¬ i.val < m}

/-- The parameters of `Y` along the adversary's execution, from `Y(0, s/4)`. -/
noncomputable def advState (L : ℝ) [Fact (0 < L)] (hm : 0 < m) (A : Algo) : ℕ → ℝ × ℝ
  | 0 => (0, ySp L m / 4)
  | t + 1 => advStep L hm A t (advState L hm A t)

/-- The adversary's execution. -/
noncomputable def adversary [Fact (0 < L)] (hm : 0 < m) (A : Algo) : Execution L (2 * m) A where
  conf t := yPos L m (advState L hm A t).1 (advState L hm A t).2
  frame := yFrame
  act t := advAct L hm A t (advState L hm A t)
  step t i := by
    set p := advState L hm A t
    have hv : A (View (2 * m) yFrame (yPos L m p.1 p.2) i) = yMove L hm A p.1 p.2 := by
      rw [yMove, view_eq_zero hm]
    rw [hv, show advState L hm A (t + 1) = advStep L hm A t p from rfl]
    simp only [advStep, advAct, displacement, yFrame]
    by_cases h : i.val < m
    · by_cases hb : Bad (ySp L m) (p.2 - p.1 - yMove L hm A p.1 p.2) <;> by_cases ht : t % 2 = 0 <;>
        simp only [hb, ht, h, if_true, if_false, decide_true, decide_false,
          Set.mem_univ, Set.mem_setOf_eq, not_true_eq_false] <;>
        rw [yPos_of_lt h, yPos_of_lt h] <;> (try rw [← AddCircle.coe_add]) <;>
        (try (congr 1; ring))
    · by_cases hb : Bad (ySp L m) (p.2 - p.1 - yMove L hm A p.1 p.2) <;> by_cases ht : t % 2 = 0 <;>
        simp only [hb, ht, h, if_true, if_false, decide_true, decide_false,
          Set.mem_univ, Set.mem_setOf_eq, not_false_eq_true, Bool.false_eq_true] <;>
        rw [yPos_of_ge h, yPos_of_ge h] <;> (try rw [← AddCircle.coe_add]) <;>
        (try (congr 1; ring))
  nonempty t := by
    simp only [advAct]
    split_ifs
    · exact ⟨⟨0, by omega⟩, trivial⟩
    · exact ⟨⟨0, by omega⟩, show 0 < m from hm⟩
    · exact ⟨⟨m, by omega⟩, show ¬ m < m from lt_irrefl m⟩
  fair i t := by
    have key : ∀ t', (t' % 2 = 0 ↔ i.val < m) → i ∈ advAct L hm A t' (advState L hm A t') := by
      intro t' ht'
      simp only [advAct]
      split_ifs with h1 h2
      · trivial
      · exact ht'.mp h2
      · exact fun h => h2 (ht'.mpr h)
    by_cases h : (t % 2 = 0 ↔ i.val < m)
    · exact ⟨t, le_rfl, key t h⟩
    · exact ⟨t + 1, by omega, key (t + 1) (by omega)⟩

/-- Along the adversary's execution, the offset `b − a` is never `Bad`. -/
theorem adv_not_bad [Fact (0 < L)] (hm : 0 < m) (A : Algo) (t : ℕ) :
    ¬ Bad (ySp L m) ((advState L hm A t).2 - (advState L hm A t).1) := by
  have hs := ySp_pos (L := L) hm
  induction t with
  | zero =>
    rintro ⟨q, hq⟩
    simp only [advState] at hq
    have : (4 * q : ℝ) = -1 := by
      have := mul_left_cancel₀ hs.ne'
        (show ySp L m * (4 * q) = ySp L m * (-1) by linarith)
      exact this
    have : (4 * q : ℤ) = -1 := by exact_mod_cast this
    omega
  | succ t ih =>
    simp only [advState, advStep]
    set p := advState L hm A t
    set o := yMove L hm A p.1 p.2
    split_ifs with h1 h2
    · have := not_bad_double hs.ne' ih h1
      simpa [show p.2 - o - (p.1 + o) = p.2 - p.1 - 2 * o by ring] using this
    · simpa [show p.2 - (p.1 + o) = p.2 - p.1 - o by ring] using h1
    · simpa [show p.2 - o - p.1 = p.2 - p.1 - o by ring] using h1

/-- The adversary starts with no two sensors at the same point (§2). -/
theorem adversary_injective [Fact (0 < L)] (hm : 0 < m) (A : Algo) :
    Function.Injective ((adversary (L := L) hm A).conf 0) := by
  have hs := ySp_pos (L := L) hm
  have hL : (m : ℝ) * ySp L m = L := ySp_mul hm
  intro i j hij
  have hi := i.isLt; have hj := j.isLt
  simp only [adversary, advState, yPos] at hij
  apply Fin.ext
  set s := ySp L m
  -- from an equation `X * s = z * (m * s)` to the integers
  have cancel : ∀ (X : ℝ) (z : ℤ), X * s = z * L → X = z * m := by
    intro X z h; rw [← hL] at h
    exact mul_right_cancel₀ hs.ne' (by rw [h]; ring)
  split_ifs at hij with h1 h2 h2
  · obtain ⟨z, hz⟩ := (coe_eq_coe_iff' _ _).mp hij
    have := cancel ((j.val : ℝ) - i.val) z (by linarith)
    have h' : (j.val : ℤ) - i.val = z * m := by exact_mod_cast this
    rcases lt_trichotomy z 0 with hz0 | hz0 | hz0
    · nlinarith
    · subst hz0; omega
    · nlinarith
  · obtain ⟨z, hz⟩ := (coe_eq_coe_iff' _ _).mp hij
    have := cancel (1 / 4 - ((j.val - m : ℕ) : ℝ) - i.val) z (by linarith)
    have h4 : (1 - 4 * ((j.val - m : ℕ) : ℝ) - 4 * i.val) = 4 * (z * m) := by linarith
    have : (1 - 4 * ((j.val - m : ℕ) : ℤ) - 4 * i.val) = 4 * (z * m) := by exact_mod_cast h4
    omega
  · obtain ⟨z, hz⟩ := (coe_eq_coe_iff' _ _).mp hij
    have := cancel ((j.val : ℝ) - 1 / 4 + ((i.val - m : ℕ) : ℝ)) z (by linarith)
    have h4 : (4 * (j.val : ℝ) - 1 + 4 * ((i.val - m : ℕ) : ℝ)) = 4 * (z * m) := by linarith
    have : (4 * (j.val : ℤ) - 1 + 4 * ((i.val - m : ℕ) : ℤ)) = 4 * (z * m) := by
      exact_mod_cast h4
    omega
  · obtain ⟨z, hz⟩ := (coe_eq_coe_iff' _ _).mp hij
    have := cancel (((i.val - m : ℕ) : ℝ) - ((j.val - m : ℕ) : ℝ)) z (by linarith)
    have h' : ((i.val - m : ℕ) : ℤ) - ((j.val - m : ℕ) : ℤ) = z * m := by exact_mod_cast this
    have b1 : ((i.val - m : ℕ) : ℤ) < m := by omega
    have b2 : ((j.val - m : ℕ) : ℤ) < m := by omega
    have hm' : (0 : ℤ) < m := by exact_mod_cast hm
    rcases lt_trichotomy z 0 with hz0 | hz0 | hz0
    · have : z * (m : ℤ) ≤ -m := by nlinarith
      omega
    · subst hz0; omega
    · have : (m : ℤ) ≤ z * m := by nlinarith
      omega

/-- **The adversary's execution never reaches an exact self-deployment.** -/
theorem adversary_never_deployed [Fact (0 < L)] (hm : 0 < m) (A : Algo) (t : ℕ) :
    ¬ Deployed L ((adversary (L := L) hm A).conf t) := fun hd =>
  adv_not_bad hm A t (bad_of_deployed hm _ _ hd)

/-- **Theorem 1 (§3), for oblivious sensors and an even number `n = 2m ≥ 2` of sensors.**
On an unoriented ring, for every oblivious algorithm there is a semi-synchronous execution,
from a start with no two sensors at the same point, in which the sensors are never in an exact
self-deployment.  In particular no oblivious algorithm solves exact self-deployment. -/
theorem theorem1 [Fact (0 < L)] (hm : 0 < m) (A : Algo) :
    ∃ e : Execution L (2 * m) A, Function.Injective (e.conf 0) ∧
      ∀ t, ¬ Deployed L (e.conf t) :=
  ⟨adversary hm A, adversary_injective hm A, adversary_never_deployed hm A⟩

/-- **Theorem 1 (§3)**, in the paper's form: no oblivious algorithm solves exact
self-deployment of an even number of sensors on an unoriented ring. -/
theorem theorem1_not_solves [Fact (0 < L)] (hm : 0 < m) (A : Algo) :
    ¬ Solves L (2 * m) A := by
  intro hA
  obtain ⟨t₀, ht⟩ := hA (adversary hm A) (adversary_injective hm A)
  exact adversary_never_deployed hm A t₀ (ht t₀ le_rfl)

end MobilityMatters.Variants.RingDeployment.Oriented
