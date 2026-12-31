module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.HypercubeRr
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Helpers06
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Qnflipne
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Qndestsome
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Qnflipcomm
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Qnschedule
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Qnframeinj
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Qnfarne
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Qnpairview
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Qnvectorocc
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Qnpairocc
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Qnstep2
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Qnstep3
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Qnstep0
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Qnstep1
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Qnviewnone
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Qntransportorigin
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Qntransportflip
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Qntransportframe
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Qntransportview

@[expose] public section

/-!
# Hypercubes, round robin: a three-node path, the endpoint leaves the square, dimension at least 4, the centre leaves the square, the star moves to its centre, Q = to the neighbour, R = stay

Source: [Cicerone2025Gathering] Theorem 3 p.7, Corollary 1 p.8, §5.2 p.9, §3 p.4 (an occupancy
is gatherable if one algorithm gathers all its placements).  Subtask of #1490
(`path3_bad_endOut_high_cOut_tCentre_qNbr`, `HypercubeUPath3EndOutHighCOutTAQNbr.lean`), split by
the answer `R` of the rule at the view of the robot at `y` (frame `1`) after the four opening
rounds.  The opening (three robots `0, 1, 2` at `y, flipR y a, flipR y b`, round robin `0, 1, 2`,
frames chosen by the adversary):

| round | robot | view | answer used | move |
| --- | --- | --- | --- | --- |
| 0 | `0` at `y` | `{0, e_a, e_b}` (corner) | `hC` | `y → flipR y f` |
| 1 | `1` at `flipR y a` | `{0, e_a ⊕ e_b, e_a ⊕ e_f}` (equilateral) | `hT` | `flipR y a → y` |
| 2 | `2` at `flipR y b` | `{0, e_b, e_b ⊕ e_f}` (bent path, frame `π a = b`, `π b = f`, `π e = a`) | `hE` | `flipR y b → flipR (flipR y a) b` |
| 3 | `0` at `flipR y f` | `{0, e_f, e_f ⊕ e_a ⊕ e_b}` (long hook) | `hQ` | `flipR y f → y` |

so the state is two robots at `y` and one at `q = flipR (flipR y a) b`, at distance `2`.  In this
branch the rule, at the two-site view `{0, e_a ⊕ e_b}` with frame `1`, stays.

| Source | Lean name | Status |
| --- | --- | --- |
| Corollary 1 p.8, dimension at least 4, the robot at the bent view stays | `path3_bad_endOut_high_cOut_tCentre_qNbr_rStay` | PROVED (CONDITIONAL on the stated rule answers) |

**Proof.**  On two occupied sites every robot has the same view with frame `1` (the occupied
relative words are `{0, q ⊕ y}` at both sites), so every active robot answers `none` and stays:
the state never changes and never gathers.  The run is explicit (`qnPos`, `qnFrame`,
`qnExecution`); the frame of round 2 comes from `exists_perm_three`.  Helpers of `HypercubeUPath3.lean`
§1 and of the sibling `HypercubeUPath3EndOutHighCOutTAQStayRStay.lean` are copied under the prefix
`qn`.  `hA` and `hd4` are not used by this run.
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeUPath3EndOutHighCOutTAQNbrRStay

open MobilityMatters.Formalization
open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs
open MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Helpers06
open MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Qntransportorigin (qnTransport)
open MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Qntransportview
  (qnFlipIndex qnViewOcc qnTransportView qnActive qnSchedule)

/-- A word of the `d`-dimensional hypercube: a function assigning a `Bool` to each coordinate `Fin d`.  This abbreviation is used for positions of the robots in the run below. -/
abbrev QnWord (d : ℕ) := Fin d → Bool

/-- Flipping coordinate `i` of `p` and then coordinate `j` gives the same word as flipping `j` and then `i`; the two flips commute, with no hypothesis on `i` and `j`. -/
private theorem qnFlipComm {d : ℕ} (p : QnWord d) (i j : Fin d) :
    flipR (flipR p i) j = flipR (flipR p j) i :=
  Shared.Qnflipcomm.qnFlipComm p i j

/-- Flipping the coordinate `i` of `p` changes the word: `flipR p i` is different from `p`. -/
private theorem qnFlipNe {d : ℕ} (p : QnWord d) (i : Fin d) : flipR p i ≠ p :=
  Shared.Qnflipne.qnFlipNe p i


/-- If `i ≠ j`, flipping `p` first at `i` and then at `j` does not return `p`: the word `flipR (flipR p i) j` differs from `p`. -/
private theorem qnFarNe {d : ℕ} (p : QnWord d) {i j : Fin d} (hij : i ≠ j) :
    flipR (flipR p i) j ≠ p :=
  Shared.Qnfarne.qnFarNe p hij

/-- The destination `hdest p π (some i)` of a move answering `some i`, from position `p` under the frame `π`, is the word obtained by flipping `p` at the coordinate `π i`. -/
private theorem qnDestSome {d : ℕ} (p : QnWord d) (π : Equiv.Perm (Fin d)) (i : Fin d) :
    hdest p π (some i) = flipR p (π i) :=
  Shared.Qndestsome.qnDestSome p π i

/-- For the no-multiplicity view, `hview .none c p π z` is `1` exactly when some robot position `c j` equals `hframe p π z`, the position of `z` as seen from `p` under the frame `π`, and is `0` otherwise. -/
private theorem qnViewNone {d k : ℕ} (c : Fin k → QnWord d) (p : QnWord d)
    (π : Equiv.Perm (Fin d)) (z : QnWord d) :
    hview .none c p π z = if ∃ j, c j = hframe p π z then 1 else 0 :=
  Shared.Qnviewnone.qnViewNone c p π z


/-- Some entry of the three-vector `![p, q, r]` equals `x` if and only if `p = x` or `q = x` or `r = x`. -/
private theorem qnVectorOcc {d : ℕ} (p q r x : QnWord d) :
    (∃ j : Fin 3, (![p, q, r] : Fin 3 → QnWord d) j = x) ↔
      p = x ∨ q = x ∨ r = x :=
  Shared.Qnvectorocc.qnVectorOcc p q r x

/-- Some entry of the two-vector `![p, q]` equals `x` if and only if `p = x` or `q = x`. -/
private theorem qnPairOcc {d : ℕ} (p q x : QnWord d) :
    (∃ j : Fin 2, (![p, q] : Fin 2 → QnWord d) j = x) ↔ p = x ∨ q = x :=
  Shared.Qnpairocc.qnPairOcc p q x

/-- On two occupied nodes both robots see the same view with frame `1`. -/
private theorem qnPairView {d : ℕ} (p q : QnWord d) :
    hview .none ![p, q] q 1 = hview .none ![p, q] p 1 := by
  exact Shared.Qnpairview.qnPairView p q

/-- The framing map `hframe p π` is injective: distinct words `z` have distinct framed positions under `p` and `π`. -/
private theorem qnFrameInj {d : ℕ} (p : QnWord d) (π : Equiv.Perm (Fin d)) :
    Function.Injective (hframe p π) :=
  Shared.Qnframeinj.qnFrameInj p π



private theorem qnTransportOrigin {d : ℕ} (y q : QnWord d) (π : Equiv.Perm (Fin d)) :
    qnTransport y q π y = q :=
  Shared.Qntransportorigin.qnTransportOrigin y q π

private theorem qnTransportFlip {d : ℕ} (y q p : QnWord d)
    (π : Equiv.Perm (Fin d)) (i : Fin d) :
    qnTransport y q π (flipR p i) = flipR (qnTransport y q π p) (π i) :=
  Shared.Qntransportflip.qnTransportFlip y q p π i

private theorem qnTransportFrame {d : ℕ} (y q p : QnWord d)
    (π : Equiv.Perm (Fin d)) (z : QnWord d) :
    hframe (qnTransport y q π p) π z = qnTransport y q π (hframe p 1 z) :=
  Shared.Qntransportframe.qnTransportFrame y q p π z




/-- The positions of the run: the four opening rounds, then two robots at `y` and one at
`q = flipR (flipR y a) b` for ever. -/
def qnPos {d : ℕ} (y : QnWord d) (a b f : Fin d) : ℕ → Fin 3 → QnWord d
  | 0 => ![y, flipR y a, flipR y b]
  | 1 => ![flipR y f, flipR y a, flipR y b]
  | 2 => ![flipR y f, y, flipR y b]
  | 3 => ![flipR y f, y, flipR (flipR y a) b]
  | _ + 4 => ![y, y, flipR (flipR y a) b]

/-- The frames: `π` for the robot moving in round `2`, `1` otherwise. -/
def qnFrame {d : ℕ} (π : Equiv.Perm (Fin d)) : ℕ → Equiv.Perm (Fin d)
  | 2 => π
  | _ => 1

private theorem qnStep0 {d : ℕ} (u : HRule) (y : QnWord d) (a b f : Fin d)
    (hC : u.move d (hview .none ![flipR y a, y, flipR y b] y 1) = some f) :
    flipR y f = hdest y 1 (u.move d (hview .none ![y, flipR y a, flipR y b] y 1)) :=
  Shared.Qnstep0.qnStep0 u y a b f hC

private theorem qnStep1 {d : ℕ} (u : HRule) (y : QnWord d) (a b f : Fin d)
    (hT : u.move d (hview .none ![flipR y a, flipR y b, flipR y f] (flipR y a) 1) = some a) :
    y = hdest (flipR y a) 1
      (u.move d (hview .none ![flipR y f, flipR y a, flipR y b] (flipR y a) 1)) :=
  Shared.Qnstep1.qnStep1 u y a b f hT

private theorem qnStep2 {d : ℕ} (u : HRule) (y : QnWord d) (a b e f : Fin d)
    (π : Equiv.Perm (Fin d)) (hπa : π a = b) (hπb : π b = f) (hπe : π e = a)
    (hE : u.move d (hview .none ![flipR y a, y, flipR y b] (flipR y a) 1) = some e) :
    flipR (flipR y a) b = hdest (flipR y b) π
      (u.move d (hview .none ![flipR y f, y, flipR y b] (flipR y b) π)) :=
  Shared.Qnstep2.qnStep2 u y a b e f π hπa hπb hπe hE

private theorem qnStep3 {d : ℕ} (u : HRule) (y : QnWord d) (a b f : Fin d)
    (hQ : u.move d (hview .none ![flipR y f, y, flipR (flipR y a) b] (flipR y f) 1) = some f) :
    y = hdest (flipR y f) 1
      (u.move d (hview .none ![flipR y f, y, flipR (flipR y a) b] (flipR y f) 1)) :=
  Shared.Qnstep3.qnStep3 u y a b f hQ

private theorem qnStepStay {d : ℕ} (u : HRule) (y : QnWord d) (a b : Fin d)
    (hR : u.move d (hview .none ![y, flipR (flipR y a) b] y 1) = none) (j : Fin 3) :
    (![y, y, flipR (flipR y a) b] : Fin 3 → QnWord d) j =
      hdest ((![y, y, flipR (flipR y a) b] : Fin 3 → QnWord d) j) 1
        (u.move d (hview .none ![y, y, flipR (flipR y a) b]
          ((![y, y, flipR (flipR y a) b] : Fin 3 → QnWord d) j) 1)) := by
  have hocc : hview .none ![y, y, flipR (flipR y a) b] =
      hview .none ![y, flipR (flipR y a) b] := by
    funext p π
    exact qnViewOcc _ _ (fun x => by simp only [qnVectorOcc, qnPairOcc]; tauto) _ _
  have hq : u.move d (hview .none ![y, flipR (flipR y a) b] (flipR (flipR y a) b) 1) = none := by
    rw [qnPairView, hR]
  rw [hocc]
  have key : ∀ x, x = y ∨ x = flipR (flipR y a) b →
      x = hdest x 1 (u.move d (hview .none ![y, flipR (flipR y a) b] x 1)) := by
    intro x hx
    rcases hx with hx | hx
    · rw [hx, hR]
      rfl
    · rw [hx, hq]
      rfl
  apply key
  fin_cases j <;> simp

def qnExecution {d : ℕ} (hd : 1 ≤ d) (u : HRule) (y : QnWord d) (a b e f : Fin d)
    (π : Equiv.Perm (Fin d)) (hπa : π a = b) (hπb : π b = f) (hπe : π e = a)
    (hE : u.move d (hview .none ![flipR y a, y, flipR y b] (flipR y a) 1) = some e)
    (hC : u.move d (hview .none ![flipR y a, y, flipR y b] y 1) = some f)
    (hT : u.move d (hview .none ![flipR y a, flipR y b, flipR y f] (flipR y a) 1) = some a)
    (hQ : u.move d (hview .none ![flipR y f, y, flipR (flipR y a) b] (flipR y f) 1) = some f)
    (hR : u.move d (hview .none ![y, flipR (flipR y a) b] y 1) = none) :
    HExecution Models.axes_hypercube_rr
      ⟨d, hd, 3, by decide, ![y, flipR y a, flipR y b]⟩ u where
  pos := qnPos y a b f
  active := fun t => {qnActive t}
  frame := fun t _ => qnFrame π t
  start := rfl
  step_active t j hj := by
    have he : j = qnActive t := hj
    subst j
    rcases t with _ | _ | _ | _ | t
    · exact qnStep0 u y a b f hC
    · exact qnStep1 u y a b f hT
    · exact qnStep2 u y a b e f π hπa hπb hπe hE
    · exact qnStep3 u y a b f hQ
    · exact qnStepStay u y a b hR _
  step_idle t j hj := by
    have hne : j ≠ qnActive t := hj
    rcases t with _ | _ | _ | _ | t
    · fin_cases j <;> first | rfl | exact (hne rfl).elim
    · fin_cases j <;> first | rfl | exact (hne rfl).elim
    · fin_cases j <;> first | rfl | exact (hne rfl).elim
    · fin_cases j <;> first | rfl | exact (hne rfl).elim
    · rfl
  sched := qnSchedule

/-- At the view `R` the robot at `y` stays. -/
theorem path3_bad_endOut_high_cOut_tCentre_qNbr_rStay (u : HRule) {d : ℕ} (hd : 1 ≤ d) (hd4 : 4 ≤ d) (y : Fin d → Bool)
    (a b e : Fin d) (hab : a ≠ b) (hea : e ≠ a) (heb : e ≠ b)
    (hA : u.move d (hview .none ![y, flipR y a] y 1) = some a)
    (hE : u.move d (hview .none ![flipR y a, y, flipR y b] (flipR y a) 1) = some e)
    (f : Fin d) (hfa : f ≠ a) (hfb : f ≠ b)
    (hC : u.move d (hview .none ![flipR y a, y, flipR y b] y 1) = some f)
    (hT : u.move d (hview .none ![flipR y a, flipR y b, flipR y f] (flipR y a) 1) = some a)
    (hQ : u.move d (hview .none ![flipR y f, y, flipR (flipR y a) b] (flipR y f) 1) = some f)
    (hR : u.move d (hview .none ![y, flipR (flipR y a) b] y 1) = none) :
    ∃ k, ∃ hk : 1 ≤ k, ∃ c : Fin k → (Fin d → Bool),
      (∀ j, c j = flipR y a ∨ c j = y ∨ c j = flipR y b) ∧ (∃ j, c j = flipR y a) ∧
      (∃ j, c j = y) ∧ (∃ j, c j = flipR y b) ∧
      ¬ hSolves Models.axes_hypercube_rr u ⟨d, hd, k, hk, c⟩ := by
  -- The run uses the corner, equilateral, bent-path, long-hook and two-site answers; the
  -- branch's fixed contract also records the dimension bound and the two-site answer `hA`.
  have _ := hd4
  have _ := hA
  obtain ⟨π, hπa, hπb, hπe⟩ := exists_perm_three hab hea.symm heb.symm hfb.symm hab.symm hfa
  refine ⟨3, by decide, ![y, flipR y a, flipR y b], ?_, ⟨1, rfl⟩, ⟨0, rfl⟩, ⟨2, rfl⟩, ?_⟩
  · intro j
    fin_cases j
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl rfl
    · exact Or.inr (Or.inr rfl)
  · intro hu
    let E := qnExecution hd u y a b e f π hπa hπb hπe hE hC hT hQ hR
    refine not_gathers_of_forall (pos := E.pos) (fun t hg => ?_) (hu.2 E)
    rcases t with _ | _ | _ | _ | t
    · exact qnFlipNe y a (hg 1 0)
    · exact hfa (qnFlipIndex (hg 0 1))
    · exact qnFlipNe y f (hg 0 1)
    · exact qnFlipNe y f (hg 0 1)
    · exact qnFarNe y hab (hg 2 0)

end MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeUPath3EndOutHighCOutTAQNbrRStay
