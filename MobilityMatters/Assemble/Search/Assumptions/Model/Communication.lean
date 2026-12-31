module

public import MobilityMatters.Assemble.Search.Core

@[expose] public section

/-!
# The communication axis of the model `search-in-geometric-domains`

What robot `i` may learn from robot `j` between two times: the **meaning** of a value is the
learning relation it allows.  The value files are `Communication/{F2f,Sr,Wireless}.lean`.

The old engine's reading by value, `Learns` (moved here verbatim from `Assemble/Search.lean`, full
name kept), stays for the old engine and for the moving-target engine (`Assemble/MovingTarget.lean`),
whose axes carry the value; each value's meaning is `Learns` at that value (`SplitCheck`).
-/

namespace MobilityMatters.Assemble.Search

open MobilityMatters.Search
open MobilityMatters.Formalization
open MobilityMatters.Assemble.Search
open Classical

/-- What robot `i` may learn from robot `j` between the times `s` and `t`, in the
communication model `c`: the component of `MobilityMatters.Search` that models it. -/
def Learns (c : Communication) (S : Set (Fin k)) (γ : Fin k → ℝ → EuclideanSpace ℝ (Fin 2))
    (j i : Fin k) (s t : ℝ) : Prop :=
  match c with
  | .f2f => FaceToFace γ j i s t
  | .sr => SenderReceiver S γ j i s t
  | .wireless => Wireless γ j i s t

/-- **Face-to-face is at least as strong as sender/receiver**: what a robot learns
by meeting a robot, a sender transmits to a receiver at any distance. -/
theorem Learns.f2f_le_sr {S : Set (Fin k)}
    {γ : Fin k → ℝ → EuclideanSpace ℝ (Fin 2)} {j i : Fin k} {s t : ℝ}
    (h : Learns .f2f S γ j i s t) : Learns .sr S γ j i s t := by
  unfold Learns at h ⊢
  exact FaceToFace.senderReceiver h

/-- **Sender/receiver is at least as strong as wireless**: a sender transmits to a
receiver at any distance, and wireless transmits at any distance.  The news only
travels forward in time, so `s ≤ t` is needed. -/
theorem Learns.sr_le_wireless {S : Set (Fin k)}
    {γ : Fin k → ℝ → EuclideanSpace ℝ (Fin 2)} {j i : Fin k} {s t : ℝ}
    (hst : s ≤ t) (h : Learns .sr S γ j i s t) : Learns .wireless S γ j i s t := by
  unfold Learns at h ⊢
  exact SenderReceiver.wireless hst h

/-- The **communication condition**: the movements of a robot may only differ between
two instances of the same shape once the news has reached it, through a channel the
communication model allows, **in the run in which the news exists**: in one of the two
runs, some robot `j` has found the hidden point of that run by the time `u ≤ s`, and robot
`i` could learn it from `j` between `u` and `s` in that same run.  This is the causal reading
of the model: the robots do not react to the hidden point before some robot has found it,
and a finder tells the others in its own run ([Czyzowicz2014Evacuating]: "communication is
possible between robots which arrive at the same point at the same moment";
[Chuangpishit2020Triangles]: "a robot that found the exit must intercept other robot(s)";
[Georgiou2022Asymmetric]: the receiver that finds the exit goes to meet the sender).  It is
the reading of the hand-written `FaceToFaceComm` and `SenderReceiverComm` of
`Survey/EvacuationDisk.lean`.

(Until 10 November 2026 the channel was asked in the run of `w` whatever the run of the
discovery; that condition is `CommOkCrossRun`.)

This is the condition of the **fault-free** variants; the variants with faults use
`CommOkF`, whose news come only from what the robots may tell (`NewsFor`). -/
def CommOk (c : Communication) (alg : SearchStrategy) (w w' : SearchInstance) : Prop :=
  SameShape w w' →
    ∀ (r : Fin alg.k → ℝ) (i : Fin alg.k) (s : ℝ),
      alg.γ w r i s ≠ alg.γ w' r i s →
      ∃ (j : Fin alg.k) (u : ℝ), 0 ≤ u ∧ u ≤ s ∧
        ((Learns c alg.senders (alg.γ w r) j i u s ∧ Found alg w j u) ∨
          (Learns c alg.senders (alg.γ w' r) j i u s ∧ Found alg w' j u))

/-- The communication condition **of the model before 10 November 2026**, read by no model
now: the channel is asked in the run of `w`, the discovery in the run of `w` or of `w'`.
Asked for both orders of a pair (as `Admissible` did), it makes a robot that moves
differently in two runs be informed in **both** runs.  Kept so that what was proved
against it can be stated (`DiskSenderSpeed.sender_divergence_needs_meeting_crossRun`). -/
def CommOkCrossRun (c : Communication) (alg : SearchStrategy) (w w' : SearchInstance) :
    Prop :=
  SameShape w w' →
    ∀ (r : Fin alg.k → ℝ) (i : Fin alg.k) (s : ℝ),
      alg.γ w r i s ≠ alg.γ w' r i s →
      ∃ (j : Fin alg.k) (u : ℝ), 0 ≤ u ∧ u ≤ s ∧
        Learns c alg.senders (alg.γ w r) j i u s ∧
        (Found alg w j u ∨ Found alg w' j u)

/-- **The found clause** of the condition: two runs of instances of the same shape agree
until some robot has found the hidden point of one of them.  This is all the adversary
arguments of the found kind read (`DiskLower`, `Polygons`, `CentroidTwoLower`, `TwoExits`,
the wireless lower bounds, the line lower bound `9`). -/
theorem CommOk.found {c : Communication} {alg : SearchStrategy} {w w' : SearchInstance}
    (h : CommOk c alg w w') (hshape : SameShape w w') (r : Fin alg.k → ℝ) (i : Fin alg.k)
    (s : ℝ) (hne : alg.γ w r i s ≠ alg.γ w' r i s) :
    ∃ (j : Fin alg.k) (u : ℝ), 0 ≤ u ∧ u ≤ s ∧ (Found alg w j u ∨ Found alg w' j u) := by
  obtain ⟨j, u, hu0, hus, ⟨-, hf⟩ | ⟨-, hf⟩⟩ := h hshape r i s hne
  · exact ⟨j, u, hu0, hus, Or.inl hf⟩
  · exact ⟨j, u, hu0, hus, Or.inr hf⟩

/-- The found clause of the former condition. -/
theorem CommOkCrossRun.found {c : Communication} {alg : SearchStrategy}
    {w w' : SearchInstance} (h : CommOkCrossRun c alg w w') (hshape : SameShape w w')
    (r : Fin alg.k → ℝ) (i : Fin alg.k) (s : ℝ) (hne : alg.γ w r i s ≠ alg.γ w' r i s) :
    ∃ (j : Fin alg.k) (u : ℝ), 0 ≤ u ∧ u ≤ s ∧ (Found alg w j u ∨ Found alg w' j u) := by
  obtain ⟨j, u, hu0, hus, -, hf⟩ := h hshape r i s hne
  exact ⟨j, u, hu0, hus, hf⟩

/-- **A witness in the run of `w`**: a divergence explained, in the run of `w` itself, by a
discovery and a channel, satisfies the condition (for the pair `(w, w')`).  The upper bounds
whose finder tells the others in its own run use this form. -/
theorem commOk_of_sameRun {c : Communication} {alg : SearchStrategy} {w w' : SearchInstance}
    (h : SameShape w w' → ∀ (r : Fin alg.k → ℝ) (i : Fin alg.k) (s : ℝ),
      alg.γ w r i s ≠ alg.γ w' r i s →
      ∃ (j : Fin alg.k) (u : ℝ), 0 ≤ u ∧ u ≤ s ∧
        Learns c alg.senders (alg.γ w r) j i u s ∧ Found alg w j u) :
    CommOk c alg w w' := by
  intro hshape r i s hne
  obtain ⟨j, u, hu0, hus, hl, hf⟩ := h hshape r i s hne
  exact ⟨j, u, hu0, hus, Or.inl ⟨hl, hf⟩⟩

/-- A witness in the run of `w` satisfies the former condition as well. -/
theorem commOkCrossRun_of_sameRun {c : Communication} {alg : SearchStrategy}
    {w w' : SearchInstance}
    (h : SameShape w w' → ∀ (r : Fin alg.k → ℝ) (i : Fin alg.k) (s : ℝ),
      alg.γ w r i s ≠ alg.γ w' r i s →
      ∃ (j : Fin alg.k) (u : ℝ), 0 ≤ u ∧ u ≤ s ∧
        Learns c alg.senders (alg.γ w r) j i u s ∧ Found alg w j u) :
    CommOkCrossRun c alg w w' := by
  intro hshape r i s hne
  obtain ⟨j, u, hu0, hus, hl, hf⟩ := h hshape r i s hne
  exact ⟨j, u, hu0, hus, hl, Or.inl hf⟩

/-- **Wireless learning does not read the run**: `Learns .wireless` is `u ≤ s`. -/
theorem learns_wireless_iff {S : Set (Fin k)} {γ γ' : Fin k → ℝ → EuclideanSpace ℝ (Fin 2)}
    {j i : Fin k} {u s : ℝ} : Learns .wireless S γ j i u s ↔ Learns .wireless S γ' j i u s :=
  Iff.rfl

/-- **For wireless communication the repaired and the former conditions agree**: the
channel does not depend on the run that carries it. -/
theorem commOk_wireless_iff_crossRun {alg : SearchStrategy} {w w' : SearchInstance} :
    CommOk .wireless alg w w' ↔ CommOkCrossRun .wireless alg w w' := by
  constructor
  · intro h hshape r i s hne
    obtain ⟨j, u, hu0, hus, ⟨hl, hf⟩ | ⟨hl, hf⟩⟩ := h hshape r i s hne
    · exact ⟨j, u, hu0, hus, hl, Or.inl hf⟩
    · exact ⟨j, u, hu0, hus, hl, Or.inr hf⟩
  · intro h hshape r i s hne
    obtain ⟨j, u, hu0, hus, hl, hf | hf⟩ := h hshape r i s hne
    · exact ⟨j, u, hu0, hus, Or.inl ⟨hl, hf⟩⟩
    · exact ⟨j, u, hu0, hus, Or.inr ⟨hl, hf⟩⟩

end MobilityMatters.Assemble.Search

namespace MobilityMatters.Assemble.Search.Assumptions.Model.Communication

open MobilityMatters.Search
open MobilityMatters.Formalization
open MobilityMatters.Assemble.Search
open Classical

/-- The **learning relation** of a communication model: `learns S γ j i s t` -- robot `i` may learn
from robot `j` between the times `s` and `t`, the trajectories being `γ` and the senders `S`. -/
abbrev LearnsRel : Type :=
  ∀ {k : ℕ}, Set (Fin k) → (Fin k → ℝ → EuclideanSpace ℝ (Fin 2)) → Fin k → Fin k → ℝ → ℝ → Prop

/-- The **meaning** of a communication model: its learning relation. -/
structure Meaning where
  /-- what robot `i` may learn from robot `j` between `s` and `t` -/
  learns : LearnsRel

/-- A communication model is **at most wireless**: whatever it lets a robot learn, forward in time,
the wireless model lets it learn (every value of the axis has it, `Communication/Inclusions.lean`). -/
def Meaning.AtMostWireless (C : Meaning) : Prop :=
  ∀ {k : ℕ} (S : Set (Fin k)) (γ : Fin k → ℝ → EuclideanSpace ℝ (Fin 2)) (j i : Fin k) (s t : ℝ),
    s ≤ t → C.learns S γ j i s t → Wireless γ j i s t

end MobilityMatters.Assemble.Search.Assumptions.Model.Communication
