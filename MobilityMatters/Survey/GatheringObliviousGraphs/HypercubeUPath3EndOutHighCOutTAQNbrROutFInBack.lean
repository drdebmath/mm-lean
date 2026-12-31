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
# Hypercubes, round robin: a three-node path, endOut high cOut tCentre qNbr rOut, F = towards y or along g (two theorems)

Source: [Cicerone2025Gathering] Theorem 3 p.7, Corollary 1 p.8, §5.2 p.9, §3 p.4 (an occupancy
is gatherable if one algorithm gathers all its placements).  Subtask of #1627
(`path3_bad_endOut_high_cOut_tCentre_qNbr_rOut`, `HypercubeUPath3EndOutHighCOutTAQNbrROut.lean`), split by the answer `F` at the
view of the robot at the far end `q = flipR (flipR y a) b` (frame `1`) of the three-site state
`flipR y g`, `y`, `q` reached after round 4 (and, for `F = stay`, by the answer `M` at the view
of the robot at the middle `y`, frame `1`).

| Source | Lean name | Status |
| --- | --- | --- |
| Corollary 1 p.8, dimension at least 4, case F = towards y | `path3_bad_endOut_high_cOut_tCentre_qNbr_rOut_fIn` | PROVED (CONDITIONAL on the stated rule answers) |
| Corollary 1 p.8, dimension at least 4, case F = along g (away from the near site) | `path3_bad_endOut_high_cOut_tCentre_qNbr_rOut_fBack` | PROVED (CONDITIONAL on the stated rule answers) |

**Proof.**  Explicit round-robin runs (robots `0, 1, 2` at `y, A = flipR y a, B = flipR y b`) with
adversarial frames, closed by `not_gathers_of_forall`.  Rounds 0–3 are those of the sibling
`HypercubeUPath3EndOutHighCOutTAQNbrRStay.lean` (#1625, helpers copied under the prefix `qn`);
round 4 moves robot 1 from `y` to `G = flipR y g` (`hR`).  Write `Q = flipR A b`.
* F = along g: the states from round 4 on repeat with period 6:
  `(y, y, Q) → (y, G, Q) → (y, G, Q') → (G, G, Q') → (G, y, Q') → (G, y, Q) → (y, y, Q)`
  with `Q' = flipR Q g` (answers `hR`, `hF`, `hQ` with a frame `f ↦ g`, `hR` translated by
  `e_g`, `hF` translated by `e_g`, `hQ` translated).
* F = towards y: pick a coordinate `c ∉ {a, b, g}` (`d ≥ 4`), `C = flipR (flipR y c) b`.  Round 5
  moves robot 2 from `Q` to `B` (`hF`, frame `1` or `swap`-type), and from round 6 on the states
  repeat with period 6: `(y, G, B) → (A, G, B) → (A, y, B) → (A, y, C) → (y, y, C) → (y, G, C) →
  (y, G, B)` (answers `hC`, `hT`, `hE` with `e ↦ c`, `hQ`, `hR`, `hF`, all under adversarial frames).
In every state two robots are on distinct nodes.  `hA` is not used by these runs.
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeUPath3EndOutHighCOutTAQNbrROutFInBack

open MobilityMatters.Formalization
open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs
open MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Helpers06
open MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Qntransportorigin (qnTransport)
open MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Qntransportview
  (qnFlipIndex qnViewOcc qnTransportView qnActive qnSchedule)

/-- A node of the `d`-dimensional hypercube, written as a word assigning a `Bool` to each coordinate `Fin d`. This is the local spelling of `Fin d → Bool` used throughout the file. -/
abbrev QnWord (d : ℕ) := Fin d → Bool

/-- Flipping coordinate `i` of `p` and then coordinate `j` gives the same word as flipping `j` first and then `i`. There are no hypotheses on `i` and `j`: the two flips commute even when `i = j`. -/
private theorem qnFlipComm {d : ℕ} (p : QnWord d) (i j : Fin d) :
    flipR (flipR p i) j = flipR (flipR p j) i :=
  Shared.Qnflipcomm.qnFlipComm p i j

/-- For any word `p` and any coordinate `i`, flipping coordinate `i` changes the word: `flipR p i` differs from `p` at coordinate `i`. -/
private theorem qnFlipNe {d : ℕ} (p : QnWord d) (i : Fin d) : flipR p i ≠ p :=
  Shared.Qnflipne.qnFlipNe p i


/-- If `i ≠ j`, then flipping `p` at `i` and then at `j` gives a word different from `p`. The hypothesis `hij : i ≠ j` is needed: flipping the same coordinate twice returns `p`. -/
private theorem qnFarNe {d : ℕ} (p : QnWord d) {i j : Fin d} (hij : i ≠ j) :
    flipR (flipR p i) j ≠ p :=
  Shared.Qnfarne.qnFarNe p hij

/-- A robot at `p` whose frame is `π` and whose answer is `some i` moves to `flipR p (π i)`: the answer `i` is read in the frame, so the coordinate flipped in the word is `π i`. -/
private theorem qnDestSome {d : ℕ} (p : QnWord d) (π : Equiv.Perm (Fin d)) (i : Fin d) :
    hdest p π (some i) = flipR p (π i) :=
  Shared.Qndestsome.qnDestSome p π i

/-- With no multiplicity detection (`.none`), the view of a robot at `p` through frame `π`, evaluated at `z`, is `1` exactly when some robot position `c j` equals the node `hframe p π z` seen as `z`, and `0` otherwise. -/
private theorem qnViewNone {d k : ℕ} (c : Fin k → QnWord d) (p : QnWord d)
    (π : Equiv.Perm (Fin d)) (z : QnWord d) :
    hview .none c p π z = if ∃ j, c j = hframe p π z then 1 else 0 :=
  Shared.Qnviewnone.qnViewNone c p π z


/-- For the three-element configuration `![p, q, r]`, some index `j : Fin 3` has entry `x` exactly when `p = x` or `q = x` or `r = x`. -/
private theorem qnVectorOcc {d : ℕ} (p q r x : QnWord d) :
    (∃ j : Fin 3, (![p, q, r] : Fin 3 → QnWord d) j = x) ↔
      p = x ∨ q = x ∨ r = x :=
  Shared.Qnvectorocc.qnVectorOcc p q r x

/-- For the two-element configuration `![p, q]`, some index `j : Fin 2` has entry `x` exactly when `p = x` or `q = x`. -/
private theorem qnPairOcc {d : ℕ} (p q x : QnWord d) :
    (∃ j : Fin 2, (![p, q] : Fin 2 → QnWord d) j = x) ↔ p = x ∨ q = x :=
  Shared.Qnpairocc.qnPairOcc p q x

/-- On two occupied nodes both robots see the same view with frame `1`. -/
private theorem qnPairView {d : ℕ} (p q : QnWord d) :
    hview .none ![p, q] q 1 = hview .none ![p, q] p 1 := by
  exact Shared.Qnpairview.qnPairView p q

/-- For a fixed word `p` and frame `π`, the frame map `hframe p π` is injective: distinct words `z` are seen as distinct nodes. -/
private theorem qnFrameInj {d : ℕ} (p : QnWord d) (π : Equiv.Perm (Fin d)) :
    Function.Injective (hframe p π) :=
  Shared.Qnframeinj.qnFrameInj p π



/-- The transport `qnTransport y q π` sends its origin `y` to the target word `q`: changing viewpoint from `y` to `q` maps `y` itself to `q`. There are no hypotheses on `y`, `q` or `π`. -/
private theorem qnTransportOrigin {d : ℕ} (y q : QnWord d) (π : Equiv.Perm (Fin d)) :
    qnTransport y q π y = q :=
  Shared.Qntransportorigin.qnTransportOrigin y q π

/-- Transport commutes with flipping a coordinate: transporting the word `flipR p i` from `y` to `q` under frame `π` gives the word obtained by flipping the transported word `qnTransport y q π p` at the coordinate `π i` read in the frame `π`. There are no hypotheses on `y`, `q`, `p`, `π` or `i`. -/
private theorem qnTransportFlip {d : ℕ} (y q p : QnWord d)
    (π : Equiv.Perm (Fin d)) (i : Fin d) :
    qnTransport y q π (flipR p i) = flipR (qnTransport y q π p) (π i) :=
  Shared.Qntransportflip.qnTransportFlip y q p π i

/-- Reading a word `z` from the transported position `qnTransport y q π p` with frame `π` gives the same word as first reading `z` from `p` with the identity frame `1` and then transporting the result from `y` to `q` under frame `π`. There are no hypotheses on `y`, `q`, `p`, `π` or `z`. -/
private theorem qnTransportFrame {d : ℕ} (y q p : QnWord d)
    (π : Equiv.Perm (Fin d)) (z : QnWord d) :
    hframe (qnTransport y q π p) π z = qnTransport y q π (hframe p 1 z) :=
  Shared.Qntransportframe.qnTransportFrame y q p π z



/-- Round 0: the hypothesis `hC` says that the rule `u` answers `some f` at the view from `y` with identity frame of the configuration `![flipR y a, y, flipR y b]`; the destination computed from the same occupied nodes listed as `![y, flipR y a, flipR y b]` is therefore `flipR y f`. -/
private theorem qnStep0 {d : ℕ} (u : HRule) (y : QnWord d) (a b f : Fin d)
    (hC : u.move d (hview .none ![flipR y a, y, flipR y b] y 1) = some f) :
    flipR y f = hdest y 1 (u.move d (hview .none ![y, flipR y a, flipR y b] y 1)) :=
  Shared.Qnstep0.qnStep0 u y a b f hC

/-- Round 1: the hypothesis `hT` says that the rule `u` answers `some a` at the view from `flipR y a` with identity frame of the configuration `![flipR y a, flipR y b, flipR y f]`; the destination computed from the same occupied nodes listed as `![flipR y f, flipR y a, flipR y b]` is therefore `y`. -/
private theorem qnStep1 {d : ℕ} (u : HRule) (y : QnWord d) (a b f : Fin d)
    (hT : u.move d (hview .none ![flipR y a, flipR y b, flipR y f] (flipR y a) 1) = some a) :
    y = hdest (flipR y a) 1
      (u.move d (hview .none ![flipR y f, flipR y a, flipR y b] (flipR y a) 1)) :=
  Shared.Qnstep1.qnStep1 u y a b f hT

/-- Round 2: the hypotheses `hπa`, `hπb` and `hπe` say that the frame `π` sends `a` to `b`, `b` to `f` and `e` to `a`, and `hE` says that the rule `u` answers `some e` at the view from `flipR y a` with identity frame of the configuration `![flipR y a, y, flipR y b]`; the destination computed from `flipR y b` with frame `π` from the configuration `![flipR y f, y, flipR y b]` is therefore `flipR (flipR y a) b`. -/
private theorem qnStep2 {d : ℕ} (u : HRule) (y : QnWord d) (a b e f : Fin d)
    (π : Equiv.Perm (Fin d)) (hπa : π a = b) (hπb : π b = f) (hπe : π e = a)
    (hE : u.move d (hview .none ![flipR y a, y, flipR y b] (flipR y a) 1) = some e) :
    flipR (flipR y a) b = hdest (flipR y b) π
      (u.move d (hview .none ![flipR y f, y, flipR y b] (flipR y b) π)) :=
  Shared.Qnstep2.qnStep2 u y a b e f π hπa hπb hπe hE

/-- Round 3: the hypothesis `hQ` says that the rule `u` answers `some f` at the view from `flipR y f` with identity frame of the configuration `![flipR y f, y, flipR (flipR y a) b]`; the destination computed from `flipR y f` from that same view is therefore `y`. -/
private theorem qnStep3 {d : ℕ} (u : HRule) (y : QnWord d) (a b f : Fin d)
    (hQ : u.move d (hview .none ![flipR y f, y, flipR (flipR y a) b] (flipR y f) 1) = some f) :
    y = hdest (flipR y f) 1
      (u.move d (hview .none ![flipR y f, y, flipR (flipR y a) b] (flipR y f) 1)) :=
  Shared.Qnstep3.qnStep3 u y a b f hQ

/-- Rotating three flips. -/
private theorem qnFlip3 {d : ℕ} (p : QnWord d) (i j l : Fin d) :
    flipR (flipR (flipR p i) j) l = flipR (flipR (flipR p l) i) j := by
  rw [qnFlipComm (flipR p i) j l, qnFlipComm p i l]

/-- Round 4 (two sites `y`, `q`): the robot at `y` moves to `flipR y g` (`hR`). -/
private theorem qnStepR {d : ℕ} (u : HRule) (y : QnWord d) (a b g : Fin d)
    (hR : u.move d (hview .none ![y, flipR (flipR y a) b] y 1) = some g) :
    flipR y g = hdest y 1 (u.move d (hview .none ![y, y, flipR (flipR y a) b] y 1)) := by
  have hv : hview .none ![y, y, flipR (flipR y a) b] y 1 =
      hview .none ![y, flipR (flipR y a) b] y 1 :=
    qnViewOcc _ _ (fun x => by simp only [qnVectorOcc, qnPairOcc]; tauto) _ _
  rw [hv, hR, qnDestSome]
  rfl

/-! ### Case F = along g -/

/-- The six states of the period, from round 4 on (`Q = flipR (flipR y a) b`,
`G = flipR y g`, `Q' = flipR Q g`). -/
def qnBCyc {d : ℕ} (y : QnWord d) (a b g : Fin d) : ℕ → Fin 3 → QnWord d
  | 0 => ![y, y, flipR (flipR y a) b]
  | 1 => ![y, flipR y g, flipR (flipR y a) b]
  | 2 => ![y, flipR y g, flipR (flipR (flipR y a) b) g]
  | 3 => ![flipR y g, flipR y g, flipR (flipR (flipR y a) b) g]
  | 4 => ![flipR y g, y, flipR (flipR (flipR y a) b) g]
  | _ => ![flipR y g, y, flipR (flipR y a) b]

/-- The frame used at each index of the period-6 cycle `qnBCyc`: the adversarial frame `π` at indices `2` and `5`, and the identity frame `1` at every other index. -/
def qnBCycFrame {d : ℕ} (π : Equiv.Perm (Fin d)) : ℕ → Equiv.Perm (Fin d)
  | 2 => π
  | 5 => π
  | _ => 1

/-- The positions of the three robots in round `t` of the case F = along `g`: the explicit configurations for rounds `0` through `3` (using the coordinate `f` in rounds `1` to `3`), and from round `4` on the period-6 cycle `qnBCyc y a b g (t % 6)`, where `t` counts rounds from round `4`. -/
def qnBPos {d : ℕ} (y : QnWord d) (a b f g : Fin d) : ℕ → Fin 3 → QnWord d
  | 0 => ![y, flipR y a, flipR y b]
  | 1 => ![flipR y f, flipR y a, flipR y b]
  | 2 => ![flipR y f, y, flipR y b]
  | 3 => ![flipR y f, y, flipR (flipR y a) b]
  | t + 4 => qnBCyc y a b g (t % 6)

def qnBFrame {d : ℕ} (π₀ π₁ : Equiv.Perm (Fin d)) : ℕ → Equiv.Perm (Fin d)
  | 2 => π₀
  | t + 4 => qnBCycFrame π₁ (t % 6)
  | _ => 1

/-- Phase 2: the robot at `y` sees the long hook `{0, e_g, e_g ⊕ e_a ⊕ e_b}` and moves to `G`. -/
private theorem qnBPhase2 {d : ℕ} (u : HRule) (y : QnWord d) (a b f g : Fin d)
    (π : Equiv.Perm (Fin d)) (hπf : π f = g) (hπa : π a = a) (hπb : π b = b)
    (hQ : u.move d (hview .none ![flipR y f, y, flipR (flipR y a) b] (flipR y f) 1) = some f) :
    flipR y g = hdest y π (u.move d (hview .none
      ![y, flipR y g, flipR (flipR (flipR y a) b) g] y π)) := by
  have t₀ : qnTransport (flipR y f) y π (flipR y f) = y := qnTransportOrigin _ _ _
  have t₁ : qnTransport (flipR y f) y π y = flipR y g := by
    have h := qnTransportFlip (flipR y f) y (flipR y f) π f
    rw [flipR_flipR, t₀, hπf] at h
    exact h
  have t₂ : qnTransport (flipR y f) y π (flipR (flipR y a) b) =
      flipR (flipR (flipR y a) b) g := by
    rw [qnTransportFlip, qnTransportFlip, t₁, hπa, hπb, qnFlip3 y a b g]
  have hv := qnTransportView (flipR y f) y (flipR y f) y (flipR (flipR y a) b) (flipR y f) π
  rw [t₀, t₁, t₂] at hv
  rw [hv, hQ, qnDestSome, hπf]

/-- Phase 3: the robot at `G` sees two sites at distance 2 and moves along `g` to `y`. -/
private theorem qnBPhase3 {d : ℕ} (u : HRule) (y : QnWord d) (a b g : Fin d)
    (hR : u.move d (hview .none ![y, flipR (flipR y a) b] y 1) = some g) :
    y = hdest (flipR y g) 1 (u.move d (hview .none
      ![flipR y g, flipR y g, flipR (flipR (flipR y a) b) g] (flipR y g) 1)) := by
  have t₀ : qnTransport y (flipR y g) 1 y = flipR y g := qnTransportOrigin _ _ _
  have t₁ : qnTransport y (flipR y g) 1 (flipR (flipR y a) b) =
      flipR (flipR (flipR y a) b) g := by
    rw [qnTransportFlip, qnTransportFlip, t₀, qnFlip3 y a b g, Equiv.Perm.one_apply,
      Equiv.Perm.one_apply]
  have hv := qnTransportView y (flipR y g) y y (flipR (flipR y a) b) y 1
  rw [t₀, t₁] at hv
  have hocc : hview .none ![y, y, flipR (flipR y a) b] y 1 =
      hview .none ![y, flipR (flipR y a) b] y 1 :=
    qnViewOcc _ _ (fun x => by simp only [qnVectorOcc, qnPairOcc]; tauto) _ _
  rw [hv, hocc, hR, qnDestSome, Equiv.Perm.one_apply, flipR_flipR]

/-- Phase 4: the robot at `Q'` sees the round-5 view translated by `e_g` and moves to `Q`. -/
private theorem qnBPhase4 {d : ℕ} (u : HRule) (y : QnWord d) (a b g : Fin d)
    (hF : u.move d (hview .none ![y, flipR y g, flipR (flipR y a) b]
      (flipR (flipR y a) b) 1) = some g) :
    flipR (flipR y a) b = hdest (flipR (flipR (flipR y a) b) g) 1 (u.move d (hview .none
      ![flipR y g, y, flipR (flipR (flipR y a) b) g] (flipR (flipR (flipR y a) b) g) 1)) := by
  have t₀ : qnTransport y (flipR y g) 1 y = flipR y g := qnTransportOrigin _ _ _
  have t₁ : qnTransport y (flipR y g) 1 (flipR y g) = y := by
    rw [qnTransportFlip, t₀, Equiv.Perm.one_apply, flipR_flipR]
  have t₂ : qnTransport y (flipR y g) 1 (flipR (flipR y a) b) =
      flipR (flipR (flipR y a) b) g := by
    rw [qnTransportFlip, qnTransportFlip, t₀, qnFlip3 y a b g, Equiv.Perm.one_apply,
      Equiv.Perm.one_apply]
  have hv := qnTransportView y (flipR y g) y (flipR y g) (flipR (flipR y a) b)
    (flipR (flipR y a) b) 1
  rw [t₀, t₁, t₂] at hv
  rw [hv, hF, qnDestSome, Equiv.Perm.one_apply, flipR_flipR]

/-- Phase 5: the robot at `G` sees the long hook and moves onto `y`. -/
private theorem qnBPhase5 {d : ℕ} (u : HRule) (y : QnWord d) (a b f g : Fin d)
    (π : Equiv.Perm (Fin d)) (hπf : π f = g) (hπa : π a = a) (hπb : π b = b)
    (hQ : u.move d (hview .none ![flipR y f, y, flipR (flipR y a) b] (flipR y f) 1) = some f) :
    y = hdest (flipR y g) π (u.move d (hview .none
      ![flipR y g, y, flipR (flipR y a) b] (flipR y g) π)) := by
  have t₀ : qnTransport (flipR y f) (flipR y g) π (flipR y f) = flipR y g :=
    qnTransportOrigin _ _ _
  have t₁ : qnTransport (flipR y f) (flipR y g) π y = y := by
    have h := qnTransportFlip (flipR y f) (flipR y g) (flipR y f) π f
    rw [flipR_flipR, t₀, hπf, flipR_flipR] at h
    exact h
  have t₂ : qnTransport (flipR y f) (flipR y g) π (flipR (flipR y a) b) =
      flipR (flipR y a) b := by
    rw [qnTransportFlip, qnTransportFlip, t₁, hπa, hπb]
  have hv := qnTransportView (flipR y f) (flipR y g) (flipR y f) y (flipR (flipR y a) b)
    (flipR y f) π
  rw [t₀, t₁, t₂] at hv
  rw [hv, hQ, qnDestSome, hπf, flipR_flipR]

private theorem qnBCycStep {d : ℕ} (u : HRule) (y : QnWord d) (a b f g : Fin d)
    (π : Equiv.Perm (Fin d)) (hπf : π f = g) (hπa : π a = a) (hπb : π b = b)
    (hQ : u.move d (hview .none ![flipR y f, y, flipR (flipR y a) b] (flipR y f) 1) = some f)
    (hR : u.move d (hview .none ![y, flipR (flipR y a) b] y 1) = some g)
    (hF : u.move d (hview .none ![y, flipR y g, flipR (flipR y a) b]
      (flipR (flipR y a) b) 1) = some g)
    (r : ℕ) (hr : r < 6) (j : Fin 3) (hj : j.val = (r + 1) % 3) :
    qnBCyc y a b g ((r + 1) % 6) j = hdest (qnBCyc y a b g r j) (qnBCycFrame π r)
      (u.move d (hview .none (qnBCyc y a b g r) (qnBCyc y a b g r j) (qnBCycFrame π r))) := by
  interval_cases r
  · obtain rfl : j = 1 := Fin.ext (hj.trans (by decide))
    exact qnStepR u y a b g hR
  · obtain rfl : j = 2 := Fin.ext (hj.trans (by decide))
    show flipR (flipR (flipR y a) b) g = hdest (flipR (flipR y a) b) 1
      (u.move d (hview .none ![y, flipR y g, flipR (flipR y a) b] (flipR (flipR y a) b) 1))
    rw [hF, qnDestSome]
    rfl
  · obtain rfl : j = 0 := Fin.ext (hj.trans (by decide))
    exact qnBPhase2 u y a b f g π hπf hπa hπb hQ
  · obtain rfl : j = 1 := Fin.ext (hj.trans (by decide))
    exact qnBPhase3 u y a b g hR
  · obtain rfl : j = 2 := Fin.ext (hj.trans (by decide))
    exact qnBPhase4 u y a b g hF
  · obtain rfl : j = 0 := Fin.ext (hj.trans (by decide))
    exact qnBPhase5 u y a b f g π hπf hπa hπb hQ

private theorem qnBCycIdle {d : ℕ} (y : QnWord d) (a b g : Fin d)
    (r : ℕ) (hr : r < 6) (j : Fin 3) (hj : j.val ≠ (r + 1) % 3) :
    qnBCyc y a b g ((r + 1) % 6) j = qnBCyc y a b g r j := by
  interval_cases r <;> fin_cases j <;> first | rfl | exact absurd rfl hj

private theorem qnBCycApart {d : ℕ} (y : QnWord d) (a b g : Fin d) (hab : a ≠ b)
    (r : ℕ) (hr : r < 6) : ¬ ∀ i j : Fin 3, qnBCyc y a b g r i = qnBCyc y a b g r j := by
  intro h
  interval_cases r
  · exact qnFarNe y hab (h 2 0)
  · exact qnFlipNe y g (h 1 0)
  · exact qnFlipNe y g (h 1 0)
  · have h' : flipR (flipR (flipR y a) b) g = flipR y g := h 2 0
    have h'' := congrArg (fun p => flipR p g) h'
    simp only [flipR_flipR] at h''
    exact qnFarNe y hab h''
  · exact qnFlipNe y g (h 0 1)
  · exact qnFlipNe y g (h 0 1)

def qnBExecution {d : ℕ} (hd : 1 ≤ d) (u : HRule) (y : QnWord d) (a b e f g : Fin d)
    (π₀ : Equiv.Perm (Fin d)) (hπa : π₀ a = b) (hπb : π₀ b = f) (hπe : π₀ e = a)
    (π₁ : Equiv.Perm (Fin d)) (hπ₁f : π₁ f = g) (hπ₁a : π₁ a = a) (hπ₁b : π₁ b = b)
    (hE : u.move d (hview .none ![flipR y a, y, flipR y b] (flipR y a) 1) = some e)
    (hC : u.move d (hview .none ![flipR y a, y, flipR y b] y 1) = some f)
    (hT : u.move d (hview .none ![flipR y a, flipR y b, flipR y f] (flipR y a) 1) = some a)
    (hQ : u.move d (hview .none ![flipR y f, y, flipR (flipR y a) b] (flipR y f) 1) = some f)
    (hR : u.move d (hview .none ![y, flipR (flipR y a) b] y 1) = some g)
    (hF : u.move d (hview .none ![y, flipR y g, flipR (flipR y a) b]
      (flipR (flipR y a) b) 1) = some g) :
    HExecution Models.axes_hypercube_rr
      ⟨d, hd, 3, by decide, ![y, flipR y a, flipR y b]⟩ u where
  pos := qnBPos y a b f g
  active := fun t => {qnActive t}
  frame := fun t _ => qnBFrame π₀ π₁ t
  start := rfl
  step_active t j hj := by
    have he : j = qnActive t := hj
    rcases t with _ | _ | _ | _ | t
    · subst j
      exact qnStep0 u y a b f hC
    · subst j
      exact qnStep1 u y a b f hT
    · subst j
      exact qnStep2 u y a b e f π₀ hπa hπb hπe hE
    · subst j
      exact qnStep3 u y a b f hQ
    · have hjv : j.val = (t % 6 + 1) % 3 := by
        have h' : j.val = (t + 4) % 3 := congrArg Fin.val he
        omega
      have key := qnBCycStep u y a b f g π₁ hπ₁f hπ₁a hπ₁b hQ hR hF (t % 6)
        (Nat.mod_lt _ (by decide)) j hjv
      rw [show (t % 6 + 1) % 6 = (t + 1) % 6 by omega] at key
      exact key
  step_idle t j hj := by
    have hne : j ≠ qnActive t := hj
    rcases t with _ | _ | _ | _ | t
    · fin_cases j <;> first | rfl | exact (hne rfl).elim
    · fin_cases j <;> first | rfl | exact (hne rfl).elim
    · fin_cases j <;> first | rfl | exact (hne rfl).elim
    · fin_cases j <;> first | rfl | exact (hne rfl).elim
    · have hjv : j.val ≠ (t % 6 + 1) % 3 := by
        intro h'
        apply hne
        apply Fin.ext
        change j.val = (t + 4) % 3
        omega
      have key := qnBCycIdle y a b g (t % 6) (Nat.mod_lt _ (by decide)) j hjv
      rw [show (t % 6 + 1) % 6 = (t + 1) % 6 by omega] at key
      exact key
  sched := qnSchedule

/-! ### Case F = towards y -/

/-- The far end `X = flipR (flipR y x) b` of the state `y`, `G`, `X` moves to `flipR y b` under a
frame chosen by the adversary (`hF`, the robot moves along `h ∈ {a, b}`). -/
private theorem qnFarStep {d : ℕ} (u : HRule) (y : QnWord d) (a b g x h : Fin d)
    (hab : a ≠ b) (hga : g ≠ a) (hgb : g ≠ b) (hxb : x ≠ b) (hxg : x ≠ g)
    (hh : h = a ∨ h = b)
    (hF : u.move d (hview .none ![y, flipR y g, flipR (flipR y a) b]
      (flipR (flipR y a) b) 1) = some h) :
    ∃ ν : Equiv.Perm (Fin d), flipR y b = hdest (flipR (flipR y x) b) ν
      (u.move d (hview .none ![y, flipR y g, flipR (flipR y x) b] (flipR (flipR y x) b) ν)) := by
  have hdst : flipR (flipR (flipR y x) b) x = flipR y b := by
    rw [qnFlipComm (flipR y x) b x, flipR_flipR]
  rcases hh with hh | hh
  · rw [hh] at hF
    obtain ⟨ν, hνa, hνb, hνg⟩ := exists_perm_three hab hga.symm hgb.symm hxb hxg hgb.symm
    have t₀ : qnTransport (flipR (flipR y a) b) (flipR (flipR y x) b) ν (flipR (flipR y a) b) =
        flipR (flipR y x) b := qnTransportOrigin _ _ _
    have h₁ := qnTransportFlip (flipR (flipR y a) b) (flipR (flipR y x) b)
      (flipR (flipR y a) b) ν b
    rw [flipR_flipR, t₀, hνb] at h₁
    have h₂ := qnTransportFlip (flipR (flipR y a) b) (flipR (flipR y x) b) (flipR y a) ν a
    rw [flipR_flipR, h₁, hνa, flipR_flipR, flipR_flipR] at h₂
    have t₂ : qnTransport (flipR (flipR y a) b) (flipR (flipR y x) b) ν (flipR y g) =
        flipR y g := by
      rw [qnTransportFlip, h₂, hνg]
    have hv := qnTransportView (flipR (flipR y a) b) (flipR (flipR y x) b) y (flipR y g)
      (flipR (flipR y a) b) (flipR (flipR y a) b) ν
    rw [h₂, t₂, t₀] at hv
    refine ⟨ν, ?_⟩
    rw [hv, hF, qnDestSome, hνa, hdst]
  · rw [hh] at hF
    obtain ⟨ν, hνa, hνb, hνg⟩ := exists_perm_three hab hga.symm hgb.symm hxb.symm hgb.symm hxg
    have t₀ : qnTransport (flipR (flipR y a) b) (flipR (flipR y x) b) ν (flipR (flipR y a) b) =
        flipR (flipR y x) b := qnTransportOrigin _ _ _
    have h₁ := qnTransportFlip (flipR (flipR y a) b) (flipR (flipR y x) b)
      (flipR (flipR y a) b) ν b
    rw [flipR_flipR, t₀, hνb] at h₁
    have h₂ := qnTransportFlip (flipR (flipR y a) b) (flipR (flipR y x) b) (flipR y a) ν a
    rw [flipR_flipR, h₁, hνa, hdst, flipR_flipR] at h₂
    have t₂ : qnTransport (flipR (flipR y a) b) (flipR (flipR y x) b) ν (flipR y g) =
        flipR y g := by
      rw [qnTransportFlip, h₂, hνg]
    have hv := qnTransportView (flipR (flipR y a) b) (flipR (flipR y x) b) y (flipR y g)
      (flipR (flipR y a) b) (flipR (flipR y a) b) ν
    rw [h₂, t₂, t₀] at hv
    refine ⟨ν, ?_⟩
    rw [hv, hF, qnDestSome, hνb, hdst]

/-- The six states of the period, from round 6 on (`A = flipR y a`, `B = flipR y b`,
`G = flipR y g`, `C = flipR (flipR y c) b`). -/
def qnICyc {d : ℕ} (y : QnWord d) (a b g c : Fin d) : ℕ → Fin 3 → QnWord d
  | 0 => ![y, flipR y g, flipR y b]
  | 1 => ![flipR y a, flipR y g, flipR y b]
  | 2 => ![flipR y a, y, flipR y b]
  | 3 => ![flipR y a, y, flipR (flipR y c) b]
  | 4 => ![y, y, flipR (flipR y c) b]
  | _ => ![y, flipR y g, flipR (flipR y c) b]

def qnICycFrame {d : ℕ} (π ρ τ κ ν : Equiv.Perm (Fin d)) : ℕ → Equiv.Perm (Fin d)
  | 0 => π
  | 1 => π
  | 2 => ρ
  | 3 => τ
  | 4 => κ
  | _ => ν

def qnIPos {d : ℕ} (y : QnWord d) (a b f g c : Fin d) : ℕ → Fin 3 → QnWord d
  | 0 => ![y, flipR y a, flipR y b]
  | 1 => ![flipR y f, flipR y a, flipR y b]
  | 2 => ![flipR y f, y, flipR y b]
  | 3 => ![flipR y f, y, flipR (flipR y a) b]
  | 4 => ![y, y, flipR (flipR y a) b]
  | 5 => ![y, flipR y g, flipR (flipR y a) b]
  | t + 6 => qnICyc y a b g c (t % 6)

def qnIFrame {d : ℕ} (π₀ ν₅ π ρ τ κ ν : Equiv.Perm (Fin d)) : ℕ → Equiv.Perm (Fin d)
  | 2 => π₀
  | 5 => ν₅
  | t + 6 => qnICycFrame π ρ τ κ ν (t % 6)
  | _ => 1

/-- Phase 0: the robot at `y` sees the corner `{0, e_g, e_b}` and moves to `A`. -/
private theorem qnIPhase0 {d : ℕ} (u : HRule) (y : QnWord d) (a b f g : Fin d)
    (π : Equiv.Perm (Fin d)) (hπa : π a = g) (hπb : π b = b) (hπf : π f = a)
    (hC : u.move d (hview .none ![flipR y a, y, flipR y b] y 1) = some f) :
    flipR y a = hdest y π (u.move d (hview .none ![y, flipR y g, flipR y b] y π)) := by
  have t₀ : qnTransport y y π y = y := qnTransportOrigin _ _ _
  have t₁ : qnTransport y y π (flipR y a) = flipR y g := by
    rw [qnTransportFlip, t₀, hπa]
  have t₂ : qnTransport y y π (flipR y b) = flipR y b := by
    rw [qnTransportFlip, t₀, hπb]
  have hv := qnTransportView y y (flipR y a) y (flipR y b) y π
  rw [t₀, t₁, t₂] at hv
  have hocc : hview .none ![y, flipR y g, flipR y b] y π =
      hview .none ![flipR y g, y, flipR y b] y π :=
    qnViewOcc _ _ (fun x => by simp only [qnVectorOcc]; tauto) _ _
  rw [hocc, hv, hC, qnDestSome, hπf]

/-- Phase 1: the robot at `G` sees the equilateral triangle and moves to `y`. -/
private theorem qnIPhase1 {d : ℕ} (u : HRule) (y : QnWord d) (a b f g : Fin d)
    (π : Equiv.Perm (Fin d)) (hπa : π a = g) (hπb : π b = b) (hπf : π f = a)
    (hT : u.move d (hview .none ![flipR y a, flipR y b, flipR y f] (flipR y a) 1) = some a) :
    y = hdest (flipR y g) π (u.move d (hview .none
      ![flipR y a, flipR y g, flipR y b] (flipR y g) π)) := by
  have t₀ : qnTransport (flipR y a) (flipR y g) π (flipR y a) = flipR y g :=
    qnTransportOrigin _ _ _
  have t₁ : qnTransport (flipR y a) (flipR y g) π y = y := by
    have h := qnTransportFlip (flipR y a) (flipR y g) (flipR y a) π a
    rw [flipR_flipR, t₀, hπa, flipR_flipR] at h
    exact h
  have t₂ : qnTransport (flipR y a) (flipR y g) π (flipR y b) = flipR y b := by
    rw [qnTransportFlip, t₁, hπb]
  have t₃ : qnTransport (flipR y a) (flipR y g) π (flipR y f) = flipR y a := by
    rw [qnTransportFlip, t₁, hπf]
  have hv := qnTransportView (flipR y a) (flipR y g) (flipR y a) (flipR y b) (flipR y f)
    (flipR y a) π
  rw [t₀, t₂, t₃] at hv
  have hocc : hview .none ![flipR y a, flipR y g, flipR y b] (flipR y g) π =
      hview .none ![flipR y g, flipR y b, flipR y a] (flipR y g) π :=
    qnViewOcc _ _ (fun x => by simp only [qnVectorOcc]; tauto) _ _
  rw [hocc, hv, hT, qnDestSome, hπa, flipR_flipR]

/-- Phase 2: the robot at `B` sees the bent path and moves along the fresh coordinate `c`. -/
private theorem qnIPhase2 {d : ℕ} (u : HRule) (y : QnWord d) (a b e c : Fin d)
    (ρ : Equiv.Perm (Fin d)) (hρa : ρ a = b) (hρb : ρ b = a) (hρe : ρ e = c)
    (hE : u.move d (hview .none ![flipR y a, y, flipR y b] (flipR y a) 1) = some e) :
    flipR (flipR y c) b = hdest (flipR y b) ρ (u.move d (hview .none
      ![flipR y a, y, flipR y b] (flipR y b) ρ)) := by
  have t₀ : qnTransport (flipR y a) (flipR y b) ρ (flipR y a) = flipR y b :=
    qnTransportOrigin _ _ _
  have t₁ : qnTransport (flipR y a) (flipR y b) ρ y = y := by
    have h := qnTransportFlip (flipR y a) (flipR y b) (flipR y a) ρ a
    rw [flipR_flipR, t₀, hρa, flipR_flipR] at h
    exact h
  have t₂ : qnTransport (flipR y a) (flipR y b) ρ (flipR y b) = flipR y a := by
    rw [qnTransportFlip, t₁, hρb]
  have hv := qnTransportView (flipR y a) (flipR y b) (flipR y a) y (flipR y b) (flipR y a) ρ
  rw [t₀, t₁, t₂] at hv
  have hocc : hview .none ![flipR y a, y, flipR y b] (flipR y b) ρ =
      hview .none ![flipR y b, y, flipR y a] (flipR y b) ρ :=
    qnViewOcc _ _ (fun x => by simp only [qnVectorOcc]; tauto) _ _
  rw [hocc, hv, hE, qnDestSome, hρe, qnFlipComm]

/-- Phase 3: the robot at `A` sees the long hook and moves onto `y`. -/
private theorem qnIPhase3 {d : ℕ} (u : HRule) (y : QnWord d) (a b f c : Fin d)
    (τ : Equiv.Perm (Fin d)) (hτf : τ f = a) (hτa : τ a = c) (hτb : τ b = b)
    (hQ : u.move d (hview .none ![flipR y f, y, flipR (flipR y a) b] (flipR y f) 1) = some f) :
    y = hdest (flipR y a) τ (u.move d (hview .none
      ![flipR y a, y, flipR (flipR y c) b] (flipR y a) τ)) := by
  have t₀ : qnTransport (flipR y f) (flipR y a) τ (flipR y f) = flipR y a :=
    qnTransportOrigin _ _ _
  have t₁ : qnTransport (flipR y f) (flipR y a) τ y = y := by
    have h := qnTransportFlip (flipR y f) (flipR y a) (flipR y f) τ f
    rw [flipR_flipR, t₀, hτf, flipR_flipR] at h
    exact h
  have t₂ : qnTransport (flipR y f) (flipR y a) τ (flipR (flipR y a) b) =
      flipR (flipR y c) b := by
    rw [qnTransportFlip, qnTransportFlip, t₁, hτa, hτb]
  have hv := qnTransportView (flipR y f) (flipR y a) (flipR y f) y (flipR (flipR y a) b)
    (flipR y f) τ
  rw [t₀, t₁, t₂] at hv
  rw [hv, hQ, qnDestSome, hτf, flipR_flipR]

/-- Phase 4: the robot at `y` sees two sites at distance 2 and moves to `G`. -/
private theorem qnIPhase4 {d : ℕ} (u : HRule) (y : QnWord d) (a b g c : Fin d)
    (κ : Equiv.Perm (Fin d)) (hκa : κ a = c) (hκb : κ b = b) (hκg : κ g = g)
    (hR : u.move d (hview .none ![y, flipR (flipR y a) b] y 1) = some g) :
    flipR y g = hdest y κ (u.move d (hview .none ![y, y, flipR (flipR y c) b] y κ)) := by
  have t₀ : qnTransport y y κ y = y := qnTransportOrigin _ _ _
  have t₁ : qnTransport y y κ (flipR (flipR y a) b) = flipR (flipR y c) b := by
    rw [qnTransportFlip, qnTransportFlip, t₀, hκa, hκb]
  have hv := qnTransportView y y y y (flipR (flipR y a) b) y κ
  rw [t₀, t₁] at hv
  have hocc : hview .none ![y, y, flipR (flipR y a) b] y 1 =
      hview .none ![y, flipR (flipR y a) b] y 1 :=
    qnViewOcc _ _ (fun x => by simp only [qnVectorOcc, qnPairOcc]; tauto) _ _
  rw [hv, hocc, hR, qnDestSome, hκg]

private theorem qnICycStep {d : ℕ} (u : HRule) (y : QnWord d) (a b e f g c : Fin d)
    (π ρ τ κ ν : Equiv.Perm (Fin d)) (hπa : π a = g) (hπb : π b = b) (hπf : π f = a)
    (hρa : ρ a = b) (hρb : ρ b = a) (hρe : ρ e = c)
    (hτf : τ f = a) (hτa : τ a = c) (hτb : τ b = b)
    (hκa : κ a = c) (hκb : κ b = b) (hκg : κ g = g)
    (hν : flipR y b = hdest (flipR (flipR y c) b) ν
      (u.move d (hview .none ![y, flipR y g, flipR (flipR y c) b] (flipR (flipR y c) b) ν)))
    (hE : u.move d (hview .none ![flipR y a, y, flipR y b] (flipR y a) 1) = some e)
    (hC : u.move d (hview .none ![flipR y a, y, flipR y b] y 1) = some f)
    (hT : u.move d (hview .none ![flipR y a, flipR y b, flipR y f] (flipR y a) 1) = some a)
    (hQ : u.move d (hview .none ![flipR y f, y, flipR (flipR y a) b] (flipR y f) 1) = some f)
    (hR : u.move d (hview .none ![y, flipR (flipR y a) b] y 1) = some g)
    (r : ℕ) (hr : r < 6) (j : Fin 3) (hj : j.val = r % 3) :
    qnICyc y a b g c ((r + 1) % 6) j = hdest (qnICyc y a b g c r j) (qnICycFrame π ρ τ κ ν r)
      (u.move d (hview .none (qnICyc y a b g c r) (qnICyc y a b g c r j)
        (qnICycFrame π ρ τ κ ν r))) := by
  interval_cases r
  · obtain rfl : j = 0 := Fin.ext (hj.trans (by decide))
    exact qnIPhase0 u y a b f g π hπa hπb hπf hC
  · obtain rfl : j = 1 := Fin.ext (hj.trans (by decide))
    exact qnIPhase1 u y a b f g π hπa hπb hπf hT
  · obtain rfl : j = 2 := Fin.ext (hj.trans (by decide))
    exact qnIPhase2 u y a b e c ρ hρa hρb hρe hE
  · obtain rfl : j = 0 := Fin.ext (hj.trans (by decide))
    exact qnIPhase3 u y a b f c τ hτf hτa hτb hQ
  · obtain rfl : j = 1 := Fin.ext (hj.trans (by decide))
    exact qnIPhase4 u y a b g c κ hκa hκb hκg hR
  · obtain rfl : j = 2 := Fin.ext (hj.trans (by decide))
    exact hν

private theorem qnICycIdle {d : ℕ} (y : QnWord d) (a b g c : Fin d)
    (r : ℕ) (hr : r < 6) (j : Fin 3) (hj : j.val ≠ r % 3) :
    qnICyc y a b g c ((r + 1) % 6) j = qnICyc y a b g c r j := by
  interval_cases r <;> fin_cases j <;> first | rfl | exact absurd rfl hj

private theorem qnICycApart {d : ℕ} (y : QnWord d) (a b g c : Fin d) (hga : g ≠ a)
    (hcb : c ≠ b) (r : ℕ) (hr : r < 6) :
    ¬ ∀ i j : Fin 3, qnICyc y a b g c r i = qnICyc y a b g c r j := by
  intro h
  interval_cases r
  · exact qnFlipNe y g (h 1 0)
  · exact hga (qnFlipIndex (h 0 1)).symm
  · exact qnFlipNe y a (h 0 1)
  · exact qnFlipNe y a (h 0 1)
  · exact qnFarNe y hcb (h 2 0)
  · exact qnFlipNe y g (h 1 0)

def qnIExecution {d : ℕ} (hd : 1 ≤ d) (u : HRule) (y : QnWord d) (a b e f g c : Fin d)
    (π₀ : Equiv.Perm (Fin d)) (hπ₀a : π₀ a = b) (hπ₀b : π₀ b = f) (hπ₀e : π₀ e = a)
    (ν₅ π ρ τ κ ν : Equiv.Perm (Fin d)) (hπa : π a = g) (hπb : π b = b) (hπf : π f = a)
    (hρa : ρ a = b) (hρb : ρ b = a) (hρe : ρ e = c)
    (hτf : τ f = a) (hτa : τ a = c) (hτb : τ b = b)
    (hκa : κ a = c) (hκb : κ b = b) (hκg : κ g = g)
    (hν₅ : flipR y b = hdest (flipR (flipR y a) b) ν₅
      (u.move d (hview .none ![y, flipR y g, flipR (flipR y a) b] (flipR (flipR y a) b) ν₅)))
    (hν : flipR y b = hdest (flipR (flipR y c) b) ν
      (u.move d (hview .none ![y, flipR y g, flipR (flipR y c) b] (flipR (flipR y c) b) ν)))
    (hE : u.move d (hview .none ![flipR y a, y, flipR y b] (flipR y a) 1) = some e)
    (hC : u.move d (hview .none ![flipR y a, y, flipR y b] y 1) = some f)
    (hT : u.move d (hview .none ![flipR y a, flipR y b, flipR y f] (flipR y a) 1) = some a)
    (hQ : u.move d (hview .none ![flipR y f, y, flipR (flipR y a) b] (flipR y f) 1) = some f)
    (hR : u.move d (hview .none ![y, flipR (flipR y a) b] y 1) = some g) :
    HExecution Models.axes_hypercube_rr
      ⟨d, hd, 3, by decide, ![y, flipR y a, flipR y b]⟩ u where
  pos := qnIPos y a b f g c
  active := fun t => {qnActive t}
  frame := fun t _ => qnIFrame π₀ ν₅ π ρ τ κ ν t
  start := rfl
  step_active t j hj := by
    have he : j = qnActive t := hj
    rcases t with _ | _ | _ | _ | _ | _ | t
    · subst j
      exact qnStep0 u y a b f hC
    · subst j
      exact qnStep1 u y a b f hT
    · subst j
      exact qnStep2 u y a b e f π₀ hπ₀a hπ₀b hπ₀e hE
    · subst j
      exact qnStep3 u y a b f hQ
    · subst j
      exact qnStepR u y a b g hR
    · subst j
      exact hν₅
    · have hjv : j.val = t % 6 % 3 := by
        have h' : j.val = (t + 6) % 3 := congrArg Fin.val he
        omega
      have key := qnICycStep u y a b e f g c π ρ τ κ ν hπa hπb hπf hρa hρb hρe hτf hτa hτb
        hκa hκb hκg hν hE hC hT hQ hR (t % 6) (Nat.mod_lt _ (by decide)) j hjv
      rw [show (t % 6 + 1) % 6 = (t + 1) % 6 by omega] at key
      exact key
  step_idle t j hj := by
    have hne : j ≠ qnActive t := hj
    rcases t with _ | _ | _ | _ | _ | _ | t
    · fin_cases j <;> first | rfl | exact (hne rfl).elim
    · fin_cases j <;> first | rfl | exact (hne rfl).elim
    · fin_cases j <;> first | rfl | exact (hne rfl).elim
    · fin_cases j <;> first | rfl | exact (hne rfl).elim
    · fin_cases j <;> first | rfl | exact (hne rfl).elim
    · fin_cases j <;> first | rfl | exact (hne rfl).elim
    · have hjv : j.val ≠ t % 6 % 3 := by
        intro h'
        apply hne
        apply Fin.ext
        change j.val = (t + 6) % 3
        omega
      have key := qnICycIdle y a b g c (t % 6) (Nat.mod_lt _ (by decide)) j hjv
      rw [show (t % 6 + 1) % 6 = (t + 1) % 6 by omega] at key
      exact key
  sched := qnSchedule

/-- Case F = towards y: the robot at the far end `q` moves along `h ∈ {a, b}` towards `y` (`hF`; the view is symmetric in `a, b`, so with frame `swap a b` the adversary can send it to `flipR y b` either way). -/
theorem path3_bad_endOut_high_cOut_tCentre_qNbr_rOut_fIn (u : HRule) {d : ℕ} (hd : 1 ≤ d) (hd4 : 4 ≤ d) (y : Fin d → Bool)
    (a b e : Fin d) (hab : a ≠ b) (hea : e ≠ a) (heb : e ≠ b)
    (hA : u.move d (hview .none ![y, flipR y a] y 1) = some a)
    (hE : u.move d (hview .none ![flipR y a, y, flipR y b] (flipR y a) 1) = some e)
    (f : Fin d) (hfa : f ≠ a) (hfb : f ≠ b)
    (hC : u.move d (hview .none ![flipR y a, y, flipR y b] y 1) = some f)
    (hT : u.move d (hview .none ![flipR y a, flipR y b, flipR y f] (flipR y a) 1) = some a)
    (hQ : u.move d (hview .none ![flipR y f, y, flipR (flipR y a) b] (flipR y f) 1) = some f)
    (g : Fin d) (hga : g ≠ a) (hgb : g ≠ b)
    (hR : u.move d (hview .none ![y, flipR (flipR y a) b] y 1) = some g)
    (h : Fin d) (hh : h = a ∨ h = b) (hF : u.move d (hview .none ![y, flipR y g, flipR (flipR y a) b] (flipR (flipR y a) b) 1) = some h) :
    ∃ k, ∃ hk : 1 ≤ k, ∃ c : Fin k → (Fin d → Bool),
      (∀ j, c j = flipR y a ∨ c j = y ∨ c j = flipR y b) ∧ (∃ j, c j = flipR y a) ∧
      (∃ j, c j = y) ∧ (∃ j, c j = flipR y b) ∧
      ¬ hSolves Models.axes_hypercube_rr u ⟨d, hd, k, hk, c⟩ := by
  -- The run does not use the two-site answer `hA`.
  have _ := hA
  obtain ⟨c, hc⟩ : ∃ c : Fin d, c ∉ ({a, b, g} : Finset (Fin d)) := by
    by_contra hne
    simp only [not_exists, not_not] at hne
    have h1 : (Finset.univ : Finset (Fin d)).card ≤ ({a, b, g} : Finset (Fin d)).card :=
      Finset.card_le_card (fun x _ => hne x)
    rw [Finset.card_univ, Fintype.card_fin] at h1
    have h2 : ({a, b, g} : Finset (Fin d)).card ≤ 3 := Finset.card_le_three
    omega
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc
  obtain ⟨hca, hcb, hcg⟩ := hc
  obtain ⟨π₀, hπ₀a, hπ₀b, hπ₀e⟩ := exists_perm_three hab hea.symm heb.symm hfb.symm hab.symm hfa
  obtain ⟨π, hπa, hπb, hπf⟩ := exists_perm_three hab hfa.symm hfb.symm hgb hga hab.symm
  obtain ⟨ρ, hρa, hρb, hρe⟩ := exists_perm_three hab hea.symm heb.symm hab.symm (Ne.symm hcb) (Ne.symm hca)
  obtain ⟨τ, hτf, hτa, hτb⟩ := exists_perm_three hfa hfb hab (Ne.symm hca) hab hcb
  obtain ⟨κ, hκa, hκb, hκg⟩ := exists_perm_three hab hga.symm hgb.symm hcb hcg hgb.symm
  obtain ⟨ν₅, hν₅⟩ := qnFarStep u y a b g a h hab hga hgb hab hga.symm hh hF
  obtain ⟨ν, hν⟩ := qnFarStep u y a b g c h hab hga hgb hcb hcg hh hF
  refine ⟨3, by decide, ![y, flipR y a, flipR y b], ?_, ⟨1, rfl⟩, ⟨0, rfl⟩, ⟨2, rfl⟩, ?_⟩
  · intro j
    fin_cases j
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl rfl
    · exact Or.inr (Or.inr rfl)
  · intro hu
    let E := qnIExecution hd u y a b e f g c π₀ hπ₀a hπ₀b hπ₀e ν₅ π ρ τ κ ν hπa hπb hπf
      hρa hρb hρe hτf hτa hτb hκa hκb hκg hν₅ hν hE hC hT hQ hR
    refine not_gathers_of_forall (pos := E.pos) (fun t hg => ?_) (hu.2 E)
    rcases t with _ | _ | _ | _ | _ | _ | t
    · exact qnFlipNe y a (hg 1 0)
    · exact hfa (qnFlipIndex (hg 0 1))
    · exact qnFlipNe y f (hg 0 1)
    · exact qnFlipNe y f (hg 0 1)
    · exact qnFarNe y hab (hg 2 0)
    · exact qnFlipNe y g (hg 1 0)
    · exact qnICycApart y a b g c hga hcb (t % 6) (Nat.mod_lt _ (by decide))
        (fun i j => hg i j)

/-- Case F = along g (away from the near site): the robot at the far end `q` moves along `g` to `flipR q g`, at distance 3 from `y` and 2 from `flipR y g` (`hF`). -/
theorem path3_bad_endOut_high_cOut_tCentre_qNbr_rOut_fBack (u : HRule) {d : ℕ} (hd : 1 ≤ d) (hd4 : 4 ≤ d) (y : Fin d → Bool)
    (a b e : Fin d) (hab : a ≠ b) (hea : e ≠ a) (heb : e ≠ b)
    (hA : u.move d (hview .none ![y, flipR y a] y 1) = some a)
    (hE : u.move d (hview .none ![flipR y a, y, flipR y b] (flipR y a) 1) = some e)
    (f : Fin d) (hfa : f ≠ a) (hfb : f ≠ b)
    (hC : u.move d (hview .none ![flipR y a, y, flipR y b] y 1) = some f)
    (hT : u.move d (hview .none ![flipR y a, flipR y b, flipR y f] (flipR y a) 1) = some a)
    (hQ : u.move d (hview .none ![flipR y f, y, flipR (flipR y a) b] (flipR y f) 1) = some f)
    (g : Fin d) (hga : g ≠ a) (hgb : g ≠ b)
    (hR : u.move d (hview .none ![y, flipR (flipR y a) b] y 1) = some g)
    (hF : u.move d (hview .none ![y, flipR y g, flipR (flipR y a) b] (flipR (flipR y a) b) 1) = some g) :
    ∃ k, ∃ hk : 1 ≤ k, ∃ c : Fin k → (Fin d → Bool),
      (∀ j, c j = flipR y a ∨ c j = y ∨ c j = flipR y b) ∧ (∃ j, c j = flipR y a) ∧
      (∃ j, c j = y) ∧ (∃ j, c j = flipR y b) ∧
      ¬ hSolves Models.axes_hypercube_rr u ⟨d, hd, k, hk, c⟩ := by
  -- The run uses neither the dimension bound nor the two-site answer `hA`.
  have _ := hd4
  have _ := hA
  obtain ⟨π₀, hπa, hπb, hπe⟩ := exists_perm_three hab hea.symm heb.symm hfb.symm hab.symm hfa
  obtain ⟨π₁, hπ₁f, hπ₁a, hπ₁b⟩ := exists_perm_three hfa hfb hab hga hgb hab
  refine ⟨3, by decide, ![y, flipR y a, flipR y b], ?_, ⟨1, rfl⟩, ⟨0, rfl⟩, ⟨2, rfl⟩, ?_⟩
  · intro j
    fin_cases j
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl rfl
    · exact Or.inr (Or.inr rfl)
  · intro hu
    let E := qnBExecution hd u y a b e f g π₀ hπa hπb hπe π₁ hπ₁f hπ₁a hπ₁b hE hC hT hQ hR hF
    refine not_gathers_of_forall (pos := E.pos) (fun t hg => ?_) (hu.2 E)
    rcases t with _ | _ | _ | _ | t
    · exact qnFlipNe y a (hg 1 0)
    · exact hfa (qnFlipIndex (hg 0 1))
    · exact qnFlipNe y f (hg 0 1)
    · exact qnFlipNe y f (hg 0 1)
    · exact qnBCycApart y a b g hab (t % 6) (Nat.mod_lt _ (by decide)) (fun i j => hg i j)

end MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeUPath3EndOutHighCOutTAQNbrROutFInBack
