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
# Hypercubes, round robin: a three-node path, the endpoint leaves the square, dimension at least 4, the centre leaves the square, the star moves to its centre, Q = to the neighbour, R = toward the neighbour `flipR y a` or `flipR y b`

Source: [Cicerone2025Gathering] Theorem 3 p.7, Corollary 1 p.8, §5.2 p.9, §3 p.4 (an occupancy
is gatherable if one algorithm gathers all its placements).  Subtask of #1490
(`path3_bad_endOut_high_cOut_tCentre_qNbr`, `HypercubeUPath3EndOutHighCOutTAQNbr.lean`), split by
the answer `R` of the rule at the view of the robot at `y` (frame `1`) after the four opening
rounds: the centre leaves along `f` (`hC`), the leaf `flipR y a` moves to `y` (`hT`), the endpoint
`flipR y b` leaves along `a` (`hE`, frame `π a = b`, `π b = f`, `π e = a`), the robot at
`flipR y f` moves onto `y` (`hQ`).  The state is then two robots at `y` and one at
`q = flipR (flipR y a) b`, at distance `2`; the robot at `y` sees `{0, e_a ⊕ e_b}` with frame `1`.

In this branch the rule moves it onto the midpoint `flipR y a` (`g = a`) or `flipR y b` (`g = b`),
so the state is the three-site path `y, flipR y a, q` (or `y, flipR y b, q`) and all three robots
then see a corner, a corner and a bent path.

| Source | Lean name | Status |
| --- | --- | --- |
| Corollary 1 p.8, dimension at least 4, the robot at the two-site view moves to the midpoint | `path3_bad_endOut_high_cOut_tCentre_qNbr_rNear` | PROVED (CONDITIONAL on the stated rule answers) |

**Proof.**  Write `h` for the other coordinate of `{a, b}`, so `q = flipR (flipR y g) h`.  After
the opening (as in the sibling `...RStay`) the run repeats a cycle of three rounds.  At the start
of cycle `k` robots `0, 1` are at a site `T` and robot `2` at `T ⊕ e_s ⊕ e_h`, where
`s = g` for even `k` and `s = f` for odd `k`:

| phase | robot | view | answer used | move |
| --- | --- | --- | --- | --- |
| 0 | `1` at `T` | two sites `{0, e_s ⊕ e_h}` | `hR` (frame `π g = s`, `π h = h`) | `T → T ⊕ e_s` (midpoint) |
| 1 | `2` at `T ⊕ e_s ⊕ e_h` | bent path | `hE` (frame `π a = h`, `π b = s`, `π e = s'`) | flips the fresh `s'` |
| 2 | `0` at `T` | long hook | `hQ` (frame `π f = s`, `π g = s'`, `π h = h`) | `T → T ⊕ e_s` |

with `s'` the coordinate of cycle `k + 1`; the state is then the start of cycle `k + 1` with
`T ⊕ e_s` in place of `T`.  The frames are `1`, `swap g f` and two permutations from
`exists_perm_three`.  In every state two robots are at distinct sites (`h ∉ {g, f}`), so the run never
gathers.  The helpers of `HypercubeUPath3.lean` §1 and of the sibling
`HypercubeUPath3EndOutHighCOutTAQNbrRStay.lean` are copied under the prefix `qn`.  `hA` and `hd4`
are not used by this run (`d ≥ 3` suffices for the coordinates `a, b, f`).
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeUPath3EndOutHighCOutTAQNbrRNear

open MobilityMatters.Formalization
open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs
open MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Helpers06
open MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Qntransportorigin (qnTransport)
open MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Qntransportview
  (qnFlipIndex qnViewOcc qnTransportView qnActive qnSchedule)

/-- A vertex of the `d`-dimensional hypercube, as a word of `d` Booleans indexed by `Fin d`. -/
abbrev QnWord (d : ℕ) := Fin d → Bool

/-- Flipping coordinate `i` and then coordinate `j` in the word `p` gives the same word as flipping `j` and then `i`; no hypothesis on `i` and `j` is needed. -/
private theorem qnFlipComm {d : ℕ} (p : QnWord d) (i j : Fin d) :
    flipR (flipR p i) j = flipR (flipR p j) i :=
  Shared.Qnflipcomm.qnFlipComm p i j

/-- Flipping coordinate `i` in the word `p` changes `p`: the flipped word is never equal to `p` itself. -/
private theorem qnFlipNe {d : ℕ} (p : QnWord d) (i : Fin d) : flipR p i ≠ p :=
  Shared.Qnflipne.qnFlipNe p i


/-- If `i ≠ j`, flipping `p` at `i` and then at `j` moves two steps from `p` and never returns to `p`. -/
private theorem qnFarNe {d : ℕ} (p : QnWord d) {i j : Fin d} (hij : i ≠ j) :
    flipR (flipR p i) j ≠ p :=
  Shared.Qnfarne.qnFarNe p hij

/-- A destination given as `some i` from position `p` under frame `π` is the neighbour obtained by flipping coordinate `π i` in `p`. -/
private theorem qnDestSome {d : ℕ} (p : QnWord d) (π : Equiv.Perm (Fin d)) (i : Fin d) :
    hdest p π (some i) = flipR p (π i) :=
  Shared.Qndestsome.qnDestSome p π i

/-- With no multiplicity detection, the view at `p` under frame `π` reports `1` at `z` exactly when some occupied configuration entry `c j` equals the framed position `hframe p π z`, and `0` otherwise. -/
private theorem qnViewNone {d k : ℕ} (c : Fin k → QnWord d) (p : QnWord d)
    (π : Equiv.Perm (Fin d)) (z : QnWord d) :
    hview .none c p π z = if ∃ j, c j = hframe p π z then 1 else 0 :=
  Shared.Qnviewnone.qnViewNone c p π z


/-- For the three-entry configuration `![p, q, r]`, some entry equals `x` if and only if `p = x` or `q = x` or `r = x`. -/
private theorem qnVectorOcc {d : ℕ} (p q r x : QnWord d) :
    (∃ j : Fin 3, (![p, q, r] : Fin 3 → QnWord d) j = x) ↔
      p = x ∨ q = x ∨ r = x :=
  Shared.Qnvectorocc.qnVectorOcc p q r x

/-- For the two-entry configuration `![p, q]`, some entry equals `x` if and only if `p = x` or `q = x`. -/
private theorem qnPairOcc {d : ℕ} (p q x : QnWord d) :
    (∃ j : Fin 2, (![p, q] : Fin 2 → QnWord d) j = x) ↔ p = x ∨ q = x :=
  Shared.Qnpairocc.qnPairOcc p q x

/-- On two occupied nodes both robots see the same view with frame `1`. -/
private theorem qnPairView {d : ℕ} (p q : QnWord d) :
    hview .none ![p, q] q 1 = hview .none ![p, q] p 1 := by
  exact Shared.Qnpairview.qnPairView p q

/-- Framing positions relative to `p` under the permutation `π` is injective: distinct positions give distinct framed values. -/
private theorem qnFrameInj {d : ℕ} (p : QnWord d) (π : Equiv.Perm (Fin d)) :
    Function.Injective (hframe p π) :=
  Shared.Qnframeinj.qnFrameInj p π



/-- Transporting the origin `y` from the frame at `y` with frame `1` to the frame at `q` under `π` gives `q`; no hypothesis on `y`, `q` or `π` is needed. -/
private theorem qnTransportOrigin {d : ℕ} (y q : QnWord d) (π : Equiv.Perm (Fin d)) :
    qnTransport y q π y = q :=
  Shared.Qntransportorigin.qnTransportOrigin y q π

/-- Transporting a flipped word commutes with flipping: transporting `flipR p i` from the frame at `y` with frame `1` to the frame at `q` under `π` gives the flip of the transported word `qnTransport y q π p` at the permuted coordinate `π i`. No hypothesis on `y`, `q`, `p` or `π` is needed. -/
private theorem qnTransportFlip {d : ℕ} (y q p : QnWord d)
    (π : Equiv.Perm (Fin d)) (i : Fin d) :
    qnTransport y q π (flipR p i) = flipR (qnTransport y q π p) (π i) :=
  Shared.Qntransportflip.qnTransportFlip y q p π i

/-- Framing commutes with transport: framing `z` relative to the transported point `qnTransport y q π p` under `π` gives the transport of framing `z` relative to `p` under frame `1`. No hypothesis on `y`, `q`, `p` or `π` is needed. -/
private theorem qnTransportFrame {d : ℕ} (y q p : QnWord d)
    (π : Equiv.Perm (Fin d)) (z : QnWord d) :
    hframe (qnTransport y q π p) π z = qnTransport y q π (hframe p 1 z) :=
  Shared.Qntransportframe.qnTransportFrame y q p π z



/-- Opening step at `y`: if `hC` says the rule answers `some f` at the no-multiplicity view of `![flipR y a, y, flipR y b]` at `y` under frame `1`, then the destination from the view of `![y, flipR y a, flipR y b]` at `y` under frame `1` is `flipR y f`. No distinctness hypothesis on `a`, `b` or `f` is assumed. -/
private theorem qnStep0 {d : ℕ} (u : HRule) (y : QnWord d) (a b f : Fin d)
    (hC : u.move d (hview .none ![flipR y a, y, flipR y b] y 1) = some f) :
    flipR y f = hdest y 1 (u.move d (hview .none ![y, flipR y a, flipR y b] y 1)) :=
  Shared.Qnstep0.qnStep0 u y a b f hC

/-- Opening step at `flipR y a`: if `hT` says the rule answers `some a` at the no-multiplicity view of `![flipR y a, flipR y b, flipR y f]` at `flipR y a` under frame `1`, then the destination from the view of `![flipR y f, flipR y a, flipR y b]` at `flipR y a` under frame `1` is `y`. No distinctness hypothesis on `a`, `b` or `f` is assumed. -/
private theorem qnStep1 {d : ℕ} (u : HRule) (y : QnWord d) (a b f : Fin d)
    (hT : u.move d (hview .none ![flipR y a, flipR y b, flipR y f] (flipR y a) 1) = some a) :
    y = hdest (flipR y a) 1
      (u.move d (hview .none ![flipR y f, flipR y a, flipR y b] (flipR y a) 1)) :=
  Shared.Qnstep1.qnStep1 u y a b f hT

/-- Opening step at `flipR y b` under frame `π`: assuming `hπa : π a = b`, `hπb : π b = f` and `hπe : π e = a`, if `hE` says the rule answers `some e` at the no-multiplicity view of `![flipR y a, y, flipR y b]` at `flipR y a` under frame `1`, then the destination from the view of `![flipR y f, y, flipR y b]` at `flipR y b` under `π` is `flipR (flipR y a) b`. No distinctness hypothesis on `a`, `b`, `e` or `f` is assumed. -/
private theorem qnStep2 {d : ℕ} (u : HRule) (y : QnWord d) (a b e f : Fin d)
    (π : Equiv.Perm (Fin d)) (hπa : π a = b) (hπb : π b = f) (hπe : π e = a)
    (hE : u.move d (hview .none ![flipR y a, y, flipR y b] (flipR y a) 1) = some e) :
    flipR (flipR y a) b = hdest (flipR y b) π
      (u.move d (hview .none ![flipR y f, y, flipR y b] (flipR y b) π)) :=
  Shared.Qnstep2.qnStep2 u y a b e f π hπa hπb hπe hE

/-- Opening step at `flipR y f`: if `hQ` says the rule answers `some f` at the no-multiplicity view of `![flipR y f, y, flipR (flipR y a) b]` at `flipR y f` under frame `1`, then the destination from that same view and position is `y`, since flipping coordinate `f` twice returns to `y`. No distinctness hypothesis on `a`, `b` or `f` is assumed. -/
private theorem qnStep3 {d : ℕ} (u : HRule) (y : QnWord d) (a b f : Fin d)
    (hQ : u.move d (hview .none ![flipR y f, y, flipR (flipR y a) b] (flipR y f) 1) = some f) :
    y = hdest (flipR y f) 1
      (u.move d (hview .none ![flipR y f, y, flipR (flipR y a) b] (flipR y f) 1)) :=
  Shared.Qnstep3.qnStep3 u y a b f hQ

/-- The `qnStep2` conclusion restated for the far site written as `flipR (flipR y g) h`: assuming `hπa : π a = b`, `hπb : π b = f` and `hπe : π e = a`, `hE` gives the answer `some e` at `flipR y a` under frame `1`, and `hq` identifies `flipR (flipR y a) b` with `flipR (flipR y g) h`, then the destination from the view of `![flipR y f, y, flipR y b]` at `flipR y b` under `π` is `flipR (flipR y g) h`. No distinctness hypothesis is assumed. -/
private theorem qnStep2G {d : ℕ} (u : HRule) (y : QnWord d) (a b e f g h : Fin d)
    (π : Equiv.Perm (Fin d)) (hπa : π a = b) (hπb : π b = f) (hπe : π e = a)
    (hE : u.move d (hview .none ![flipR y a, y, flipR y b] (flipR y a) 1) = some e)
    (hq : flipR (flipR y a) b = flipR (flipR y g) h) :
    flipR (flipR y g) h = hdest (flipR y b) π
      (u.move d (hview .none ![flipR y f, y, flipR y b] (flipR y b) π)) := by
  rw [← hq]
  exact qnStep2 u y a b e f π hπa hπb hπe hE

/-- The `qnStep3` step with the far site written generally as `flipR (flipR y g) h`: if `hQ` says the rule answers `some f` at the no-multiplicity view of `![flipR y f, y, flipR (flipR y g) h]` at `flipR y f` under frame `1`, then the destination from that same view and position is `y`, since flipping coordinate `f` twice returns to `y`. No distinctness hypothesis on `f`, `g` or `h` is assumed. -/
private theorem qnStep3G {d : ℕ} (u : HRule) (y : QnWord d) (f g h : Fin d)
    (hQ : u.move d (hview .none ![flipR y f, y, flipR (flipR y g) h] (flipR y f) 1) = some f) :
    y = hdest (flipR y f) 1
      (u.move d (hview .none ![flipR y f, y, flipR (flipR y g) h] (flipR y f) 1)) := by
  rw [hQ, qnDestSome]
  exact (flipR_flipR y f).symm

/-- Two-site state, tower at `T`, other robot at `T ⊕ e_s ⊕ e_h`: the tower robot moves to the
midpoint `flipR T s` (the answer `hR`, transported by a frame `π` with `π g = s`, `π h = h`). -/
private theorem qnPhase0 {d : ℕ} (u : HRule) (y : QnWord d) (g h : Fin d)
    (hR : u.move d (hview .none ![y, flipR (flipR y g) h] y 1) = some g)
    (T : QnWord d) (s : Fin d) (π : Equiv.Perm (Fin d)) (hπg : π g = s) (hπh : π h = h) :
    flipR T s = hdest T π (u.move d (hview .none ![T, T, flipR (flipR T s) h] T π)) := by
  have t₀ : qnTransport y T π y = T := qnTransportOrigin _ _ _
  have t₁ : qnTransport y T π (flipR (flipR y g) h) = flipR (flipR T s) h := by
    rw [qnTransportFlip, qnTransportFlip, t₀, hπg, hπh]
  have hv := qnTransportView y T y y (flipR (flipR y g) h) y π
  rw [t₀, t₁] at hv
  have hv' : hview .none ![y, y, flipR (flipR y g) h] y 1 =
      hview .none ![y, flipR (flipR y g) h] y 1 :=
    qnViewOcc _ _ (fun x => by simp only [qnVectorOcc, qnPairOcc]; tauto) _ _
  rw [hv, hv', hR, qnDestSome, hπg]

/-- Path `T - flipR T s - flipR (flipR T s) h`: the far endpoint (bent view, `hE`) flips the fresh
coordinate `s'`. -/
private theorem qnPhase1 {d : ℕ} (u : HRule) (y : QnWord d) (a b e h : Fin d)
    (hE : u.move d (hview .none ![flipR y a, y, flipR y b] (flipR y a) 1) = some e)
    (T : QnWord d) (s s' : Fin d) (π : Equiv.Perm (Fin d))
    (hπa : π a = h) (hπb : π b = s) (hπe : π e = s') :
    flipR (flipR (flipR T s) s') h = hdest (flipR (flipR T s) h) π
      (u.move d (hview .none ![T, flipR T s, flipR (flipR T s) h]
        (flipR (flipR T s) h) π)) := by
  have hy : flipR (flipR y a) a = y := flipR_flipR y a
  have t₀ : qnTransport (flipR y a) (flipR (flipR T s) h) π (flipR y a) =
      flipR (flipR T s) h := qnTransportOrigin _ _ _
  have t₁ : qnTransport (flipR y a) (flipR (flipR T s) h) π y = flipR T s := by
    have h1 := qnTransportFlip (flipR y a) (flipR (flipR T s) h) (flipR y a) π a
    rw [hy, t₀, hπa] at h1
    rw [h1]
    exact flipR_flipR _ _
  have t₂ : qnTransport (flipR y a) (flipR (flipR T s) h) π (flipR y b) = T := by
    rw [qnTransportFlip, t₁, hπb, flipR_flipR]
  have hv := qnTransportView (flipR y a) (flipR (flipR T s) h) (flipR y a) y (flipR y b)
    (flipR y a) π
  rw [t₀, t₁, t₂] at hv
  have hv' : hview .none ![T, flipR T s, flipR (flipR T s) h] (flipR (flipR T s) h) π =
      hview .none ![flipR (flipR T s) h, flipR T s, T] (flipR (flipR T s) h) π :=
    qnViewOcc _ _ (fun x => by simp only [qnVectorOcc]; tauto) _ _
  rw [hv', hv, hE, qnDestSome, hπe]
  exact qnFlipComm (flipR T s) s' h

/-- Long hook `T`, `flipR T s`, `flipR (flipR (flipR T s) s') h`: the robot at `T` moves onto
its neighbour (`hQ`). -/
private theorem qnPhase2 {d : ℕ} (u : HRule) (y : QnWord d) (f g h : Fin d)
    (hQ : u.move d (hview .none ![flipR y f, y, flipR (flipR y g) h] (flipR y f) 1) = some f)
    (T : QnWord d) (s s' : Fin d) (π : Equiv.Perm (Fin d))
    (hπf : π f = s) (hπg : π g = s') (hπh : π h = h) :
    flipR T s = hdest T π
      (u.move d (hview .none ![T, flipR T s, flipR (flipR (flipR T s) s') h] T π)) := by
  have t₀ : qnTransport (flipR y f) T π (flipR y f) = T := qnTransportOrigin _ _ _
  have t₁ : qnTransport (flipR y f) T π y = flipR T s := by
    have h1 := qnTransportFlip (flipR y f) T (flipR y f) π f
    rw [flipR_flipR, t₀, hπf] at h1
    exact h1
  have t₂ : qnTransport (flipR y f) T π (flipR (flipR y g) h) =
      flipR (flipR (flipR T s) s') h := by
    rw [qnTransportFlip, qnTransportFlip, t₁, hπg, hπh]
  have hv := qnTransportView (flipR y f) T (flipR y f) y (flipR (flipR y g) h) (flipR y f) π
  rw [t₀, t₁, t₂] at hv
  rw [hv, hQ, qnDestSome, hπf]

/-- The coordinate of the midpoint in cycle `k`: `g` for even `k`, `f` for odd `k`. -/
def qnU {d : ℕ} (g f : Fin d) (k : ℕ) : Fin d := if k % 2 = 0 then g else f

/-- The tower site at the start of cycle `k`. -/
def qnT {d : ℕ} (y : QnWord d) (g f : Fin d) : ℕ → QnWord d
  | 0 => y
  | k + 1 => flipR (qnT y g f k) (qnU g f k)

/-- The three states of a cycle with tower site `T`, midpoint coordinate `s`, next coordinate `s'`. -/
def qnCycS {d : ℕ} (h : Fin d) (T : QnWord d) (s s' : Fin d) : ℕ → Fin 3 → QnWord d
  | 0 => ![T, T, flipR (flipR T s) h]
  | 1 => ![T, flipR T s, flipR (flipR T s) h]
  | _ => ![T, flipR T s, flipR (flipR (flipR T s) s') h]

def qnCycAt {d : ℕ} (y : QnWord d) (g h f : Fin d) (n : ℕ) : Fin 3 → QnWord d :=
  qnCycS h (qnT y g f (n / 3)) (qnU g f (n / 3)) (qnU g f (n / 3 + 1)) (n % 3)

def qnFrameKR {d : ℕ} (σ ρ₀ ρ₁ : Equiv.Perm (Fin d)) (k : ℕ) : ℕ → Equiv.Perm (Fin d)
  | 0 => if k % 2 = 0 then 1 else σ
  | 1 => if k % 2 = 0 then ρ₀ else ρ₁
  | _ => if k % 2 = 0 then σ else 1

def qnCycFrame {d : ℕ} (σ ρ₀ ρ₁ : Equiv.Perm (Fin d)) (n : ℕ) : Equiv.Perm (Fin d) :=
  qnFrameKR σ ρ₀ ρ₁ (n / 3) (n % 3)

private theorem qnAtEq {d : ℕ} (y : QnWord d) (g h f : Fin d) (n k r : ℕ)
    (hn : n = 3 * k + r) (hr : r < 3) :
    qnCycAt y g h f n = qnCycS h (qnT y g f k) (qnU g f k) (qnU g f (k + 1)) r := by
  unfold qnCycAt
  rw [show n / 3 = k by omega, show n % 3 = r by omega]

private theorem qnFrameEq {d : ℕ} (σ ρ₀ ρ₁ : Equiv.Perm (Fin d)) (n k r : ℕ)
    (hn : n = 3 * k + r) (hr : r < 3) :
    qnCycFrame σ ρ₀ ρ₁ n = qnFrameKR σ ρ₀ ρ₁ k r := by
  unfold qnCycFrame
  rw [show n / 3 = k by omega, show n % 3 = r by omega]

private theorem qnUEven {d : ℕ} (g f : Fin d) {k : ℕ} (hk : k % 2 = 0) :
    qnU g f k = g ∧ qnU g f (k + 1) = f := by
  have hk' : ¬ (k + 1) % 2 = 0 := by omega
  exact ⟨ite_eq_left_of_eq_true _ _ (eq_true hk), ite_eq_right_of_eq_false _ _ (eq_false hk')⟩

private theorem qnUOdd {d : ℕ} (g f : Fin d) {k : ℕ} (hk : k % 2 = 1) :
    qnU g f k = f ∧ qnU g f (k + 1) = g := by
  have hk₀ : ¬ k % 2 = 0 := by omega
  have hk' : (k + 1) % 2 = 0 := by omega
  exact ⟨ite_eq_right_of_eq_false _ _ (eq_false hk₀), ite_eq_left_of_eq_true _ _ (eq_true hk')⟩

private theorem qnUNe {d : ℕ} {g f h : Fin d} (hgh : g ≠ h) (hfh : f ≠ h) (k : ℕ) :
    qnU g f k ≠ h := by
  unfold qnU
  split_ifs
  · exact hgh
  · exact hfh

private theorem qnActiveVal (n : ℕ) (j : Fin 3) (hj : n % 3 = j.val) : qnActive n = j :=
  Fin.ext hj

private theorem qnCycActive {d : ℕ} (u : HRule) (y : QnWord d) (a b e f g h : Fin d)
    (hE : u.move d (hview .none ![flipR y a, y, flipR y b] (flipR y a) 1) = some e)
    (hQ : u.move d (hview .none ![flipR y f, y, flipR (flipR y g) h] (flipR y f) 1) = some f)
    (hR : u.move d (hview .none ![y, flipR (flipR y g) h] y 1) = some g)
    (σ ρ₀ ρ₁ : Equiv.Perm (Fin d)) (hσg : σ g = f) (hσf : σ f = g) (hσh : σ h = h)
    (hρ₀a : ρ₀ a = h) (hρ₀b : ρ₀ b = g) (hρ₀e : ρ₀ e = f)
    (hρ₁a : ρ₁ a = h) (hρ₁b : ρ₁ b = f) (hρ₁e : ρ₁ e = g)
    (n : ℕ) (j : Fin 3) (hj : j = qnActive (n + 4)) :
    qnCycAt y g h f (n + 1) j = hdest (qnCycAt y g h f n j) (qnCycFrame σ ρ₀ ρ₁ n)
      (u.move d (hview .none (qnCycAt y g h f n) (qnCycAt y g h f n j)
        (qnCycFrame σ ρ₀ ρ₁ n))) := by
  obtain ⟨k, rfl | rfl | rfl⟩ : ∃ k, n = 3 * k ∨ n = 3 * k + 1 ∨ n = 3 * k + 2 :=
    ⟨n / 3, by omega⟩
  · have hj' : j = 1 := hj.trans (qnActiveVal _ 1 (by show (3 * k + 4) % 3 = 1; omega))
    subst hj'
    rw [qnAtEq y g h f (3 * k + 1) k 1 rfl (by omega), qnAtEq y g h f (3 * k) k 0 rfl (by omega),
      qnFrameEq σ ρ₀ ρ₁ (3 * k) k 0 rfl (by omega)]
    rcases Nat.mod_two_eq_zero_or_one k with hk | hk
    · have hF : qnFrameKR σ ρ₀ ρ₁ k 0 = 1 := ite_eq_left_of_eq_true _ _ (eq_true hk)
      have hu := (qnUEven g f hk).1
      exact qnPhase0 u y g h hR (qnT y g f k) (qnU g f k) _
        (by rw [hF, hu]; rfl) (by rw [hF]; rfl)
    · have hF : qnFrameKR σ ρ₀ ρ₁ k 0 = σ := ite_eq_right_of_eq_false _ _ (eq_false (by omega))
      have hu := (qnUOdd g f hk).1
      exact qnPhase0 u y g h hR (qnT y g f k) (qnU g f k) _
        (by rw [hF, hu, hσg]) (by rw [hF, hσh])
  · have hj' : j = 2 := hj.trans (qnActiveVal _ 2 (by show (3 * k + 1 + 4) % 3 = 2; omega))
    subst hj'
    rw [qnAtEq y g h f (3 * k + 1 + 1) k 2 rfl (by omega),
      qnAtEq y g h f (3 * k + 1) k 1 rfl (by omega),
      qnFrameEq σ ρ₀ ρ₁ (3 * k + 1) k 1 rfl (by omega)]
    rcases Nat.mod_two_eq_zero_or_one k with hk | hk
    · have hF : qnFrameKR σ ρ₀ ρ₁ k 1 = ρ₀ := ite_eq_left_of_eq_true _ _ (eq_true hk)
      have hu := qnUEven g f hk
      exact qnPhase1 u y a b e h hE (qnT y g f k) (qnU g f k) (qnU g f (k + 1)) _
        (by rw [hF, hρ₀a]) (by rw [hF, hu.1, hρ₀b]) (by rw [hF, hu.2, hρ₀e])
    · have hF : qnFrameKR σ ρ₀ ρ₁ k 1 = ρ₁ := ite_eq_right_of_eq_false _ _ (eq_false (by omega))
      have hu := qnUOdd g f hk
      exact qnPhase1 u y a b e h hE (qnT y g f k) (qnU g f k) (qnU g f (k + 1)) _
        (by rw [hF, hρ₁a]) (by rw [hF, hu.1, hρ₁b]) (by rw [hF, hu.2, hρ₁e])
  · have hj' : j = 0 := hj.trans (qnActiveVal _ 0 (by show (3 * k + 2 + 4) % 3 = 0; omega))
    subst hj'
    rw [qnAtEq y g h f (3 * k + 2 + 1) (k + 1) 0 (by omega) (by omega),
      qnAtEq y g h f (3 * k + 2) k 2 rfl (by omega),
      qnFrameEq σ ρ₀ ρ₁ (3 * k + 2) k 2 rfl (by omega)]
    rcases Nat.mod_two_eq_zero_or_one k with hk | hk
    · have hF : qnFrameKR σ ρ₀ ρ₁ k 2 = σ := ite_eq_left_of_eq_true _ _ (eq_true hk)
      have hu := qnUEven g f hk
      exact qnPhase2 u y f g h hQ (qnT y g f k) (qnU g f k) (qnU g f (k + 1)) _
        (by rw [hF, hu.1, hσf]) (by rw [hF, hu.2, hσg]) (by rw [hF, hσh])
    · have hF : qnFrameKR σ ρ₀ ρ₁ k 2 = 1 := ite_eq_right_of_eq_false _ _ (eq_false (by omega))
      have hu := qnUOdd g f hk
      exact qnPhase2 u y f g h hQ (qnT y g f k) (qnU g f k) (qnU g f (k + 1)) _
        (by rw [hF, hu.1]; rfl) (by rw [hF, hu.2]; rfl) (by rw [hF]; rfl)

private theorem qnCycIdle {d : ℕ} (y : QnWord d) (g h f : Fin d)
    (n : ℕ) (j : Fin 3) (hj : j ≠ qnActive (n + 4)) :
    qnCycAt y g h f (n + 1) j = qnCycAt y g h f n j := by
  obtain ⟨k, rfl | rfl | rfl⟩ : ∃ k, n = 3 * k ∨ n = 3 * k + 1 ∨ n = 3 * k + 2 :=
    ⟨n / 3, by omega⟩
  · rw [qnActiveVal _ 1 (by show (3 * k + 4) % 3 = 1; omega)] at hj
    rw [qnAtEq y g h f (3 * k + 1) k 1 rfl (by omega), qnAtEq y g h f (3 * k) k 0 rfl (by omega)]
    fin_cases j <;> first | rfl | exact (hj rfl).elim
  · rw [qnActiveVal _ 2 (by show (3 * k + 1 + 4) % 3 = 2; omega)] at hj
    rw [qnAtEq y g h f (3 * k + 1 + 1) k 2 rfl (by omega),
      qnAtEq y g h f (3 * k + 1) k 1 rfl (by omega)]
    fin_cases j <;> first | rfl | exact (hj rfl).elim
  · rw [qnActiveVal _ 0 (by show (3 * k + 2 + 4) % 3 = 0; omega)] at hj
    rw [qnAtEq y g h f (3 * k + 2 + 1) (k + 1) 0 (by omega) (by omega),
      qnAtEq y g h f (3 * k + 2) k 2 rfl (by omega)]
    fin_cases j <;> first | rfl | exact (hj rfl).elim

private theorem qnCycNe {d : ℕ} (y : QnWord d) {g h f : Fin d} (hgh : g ≠ h) (hfh : f ≠ h)
    (n : ℕ) : ¬ ∀ i j, qnCycAt y g h f n i = qnCycAt y g h f n j := by
  obtain ⟨k, rfl | rfl | rfl⟩ : ∃ k, n = 3 * k ∨ n = 3 * k + 1 ∨ n = 3 * k + 2 :=
    ⟨n / 3, by omega⟩
  · rw [qnAtEq y g h f (3 * k) k 0 rfl (by omega)]
    intro hall
    exact qnFarNe (qnT y g f k) (qnUNe hgh hfh k) (hall 2 0)
  · rw [qnAtEq y g h f (3 * k + 1) k 1 rfl (by omega)]
    intro hall
    exact qnFlipNe (qnT y g f k) (qnU g f k) (hall 1 0)
  · rw [qnAtEq y g h f (3 * k + 2) k 2 rfl (by omega)]
    intro hall
    exact qnFlipNe (qnT y g f k) (qnU g f k) (hall 1 0)

/-- The positions of the run: the four opening rounds, then the cycles. -/
def qnPos {d : ℕ} (y : QnWord d) (a b f g h : Fin d) : ℕ → Fin 3 → QnWord d
  | 0 => ![y, flipR y a, flipR y b]
  | 1 => ![flipR y f, flipR y a, flipR y b]
  | 2 => ![flipR y f, y, flipR y b]
  | 3 => ![flipR y f, y, flipR (flipR y g) h]
  | n + 4 => qnCycAt y g h f n

/-- The frames: `π` in round `2`, the cycle frames from round `4` on, `1` otherwise. -/
def qnFrame {d : ℕ} (π σ ρ₀ ρ₁ : Equiv.Perm (Fin d)) : ℕ → Equiv.Perm (Fin d)
  | 2 => π
  | n + 4 => qnCycFrame σ ρ₀ ρ₁ n
  | _ => 1

def qnExecution {d : ℕ} (hd : 1 ≤ d) (u : HRule) (y : QnWord d) (a b e f g h : Fin d)
    (π : Equiv.Perm (Fin d)) (hπa : π a = b) (hπb : π b = f) (hπe : π e = a)
    (σ ρ₀ ρ₁ : Equiv.Perm (Fin d)) (hσg : σ g = f) (hσf : σ f = g) (hσh : σ h = h)
    (hρ₀a : ρ₀ a = h) (hρ₀b : ρ₀ b = g) (hρ₀e : ρ₀ e = f)
    (hρ₁a : ρ₁ a = h) (hρ₁b : ρ₁ b = f) (hρ₁e : ρ₁ e = g)
    (hq : flipR (flipR y a) b = flipR (flipR y g) h)
    (hE : u.move d (hview .none ![flipR y a, y, flipR y b] (flipR y a) 1) = some e)
    (hC : u.move d (hview .none ![flipR y a, y, flipR y b] y 1) = some f)
    (hT : u.move d (hview .none ![flipR y a, flipR y b, flipR y f] (flipR y a) 1) = some a)
    (hQ : u.move d (hview .none ![flipR y f, y, flipR (flipR y g) h] (flipR y f) 1) = some f)
    (hR : u.move d (hview .none ![y, flipR (flipR y g) h] y 1) = some g) :
    HExecution Models.axes_hypercube_rr
      ⟨d, hd, 3, by decide, ![y, flipR y a, flipR y b]⟩ u where
  pos := qnPos y a b f g h
  active := fun t => {qnActive t}
  frame := fun t _ => qnFrame π σ ρ₀ ρ₁ t
  start := rfl
  step_active t j hj := by
    have he : j = qnActive t := hj
    rcases t with _ | _ | _ | _ | t
    · subst he
      exact qnStep0 u y a b f hC
    · subst he
      exact qnStep1 u y a b f hT
    · subst he
      exact qnStep2G u y a b e f g h π hπa hπb hπe hE hq
    · subst he
      exact qnStep3G u y f g h hQ
    · exact qnCycActive u y a b e f g h hE hQ hR σ ρ₀ ρ₁ hσg hσf hσh hρ₀a hρ₀b hρ₀e
        hρ₁a hρ₁b hρ₁e t j he
  step_idle t j hj := by
    have hne : j ≠ qnActive t := hj
    rcases t with _ | _ | _ | _ | t
    · fin_cases j <;> first | rfl | exact (hne rfl).elim
    · fin_cases j <;> first | rfl | exact (hne rfl).elim
    · fin_cases j <;> first | rfl | exact (hne rfl).elim
    · fin_cases j <;> first | rfl | exact (hne rfl).elim
    · exact qnCycIdle y g h f t j hne
  sched := qnSchedule

/-- At the view `R` the robot at `y` moves onto `flipR y a` or `flipR y b`. -/
theorem path3_bad_endOut_high_cOut_tCentre_qNbr_rNear (u : HRule) {d : ℕ} (hd : 1 ≤ d) (hd4 : 4 ≤ d) (y : Fin d → Bool)
    (a b e : Fin d) (hab : a ≠ b) (hea : e ≠ a) (heb : e ≠ b)
    (hA : u.move d (hview .none ![y, flipR y a] y 1) = some a)
    (hE : u.move d (hview .none ![flipR y a, y, flipR y b] (flipR y a) 1) = some e)
    (f : Fin d) (hfa : f ≠ a) (hfb : f ≠ b)
    (hC : u.move d (hview .none ![flipR y a, y, flipR y b] y 1) = some f)
    (hT : u.move d (hview .none ![flipR y a, flipR y b, flipR y f] (flipR y a) 1) = some a)
    (hQ : u.move d (hview .none ![flipR y f, y, flipR (flipR y a) b] (flipR y f) 1) = some f)
    (g : Fin d) (hg : g = a ∨ g = b)
    (hR : u.move d (hview .none ![y, flipR (flipR y a) b] y 1) = some g) :
    ∃ k, ∃ hk : 1 ≤ k, ∃ c : Fin k → (Fin d → Bool),
      (∀ j, c j = flipR y a ∨ c j = y ∨ c j = flipR y b) ∧ (∃ j, c j = flipR y a) ∧
      (∃ j, c j = y) ∧ (∃ j, c j = flipR y b) ∧
      ¬ hSolves Models.axes_hypercube_rr u ⟨d, hd, k, hk, c⟩ := by
  -- The run uses the corner, equilateral, bent-path, long-hook and two-site answers; the
  -- branch's fixed contract also records the dimension bound and the adjacent-pair answer `hA`.
  have _ := hd4
  have _ := hA
  obtain ⟨h, hgh, hfh, hgf, hq⟩ : ∃ h, g ≠ h ∧ f ≠ h ∧ g ≠ f ∧
      flipR (flipR y a) b = flipR (flipR y g) h := by
    rcases hg with hga | hgb
    · exact ⟨b, by rw [hga]; exact hab, hfb, by rw [hga]; exact hfa.symm, by rw [hga]⟩
    · exact ⟨a, by rw [hgb]; exact hab.symm, hfa, by rw [hgb]; exact hfb.symm,
        by rw [hgb]; exact qnFlipComm y a b⟩
  have hQ' : u.move d (hview .none ![flipR y f, y, flipR (flipR y g) h] (flipR y f) 1) =
      some f := by
    rw [← hq]
    exact hQ
  have hR' : u.move d (hview .none ![y, flipR (flipR y g) h] y 1) = some g := by
    rw [← hq]
    exact hR
  obtain ⟨π, hπa, hπb, hπe⟩ := exists_perm_three hab hea.symm heb.symm hfb.symm hab.symm hfa
  obtain ⟨ρ₀, hρ₀a, hρ₀b, hρ₀e⟩ :=
    exists_perm_three hab hea.symm heb.symm hgh.symm hfh.symm hgf
  obtain ⟨ρ₁, hρ₁a, hρ₁b, hρ₁e⟩ :=
    exists_perm_three hab hea.symm heb.symm hfh.symm hgh.symm hgf.symm
  have hσg : Equiv.swap g f g = f := Equiv.swap_apply_left g f
  have hσf : Equiv.swap g f f = g := Equiv.swap_apply_right g f
  have hσh : Equiv.swap g f h = h := Equiv.swap_apply_of_ne_of_ne hgh.symm hfh.symm
  refine ⟨3, by decide, ![y, flipR y a, flipR y b], ?_, ⟨1, rfl⟩, ⟨0, rfl⟩, ⟨2, rfl⟩, ?_⟩
  · intro j
    fin_cases j
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl rfl
    · exact Or.inr (Or.inr rfl)
  · intro hu
    let E := qnExecution hd u y a b e f g h π hπa hπb hπe (Equiv.swap g f) ρ₀ ρ₁ hσg hσf hσh
      hρ₀a hρ₀b hρ₀e hρ₁a hρ₁b hρ₁e hq hE hC hT hQ' hR'
    refine not_gathers_of_forall (pos := E.pos) (fun t hg => ?_) (hu.2 E)
    rcases t with _ | _ | _ | _ | t
    · exact qnFlipNe y a (hg 1 0)
    · exact hfa (qnFlipIndex (hg 0 1))
    · exact qnFlipNe y f (hg 0 1)
    · exact qnFlipNe y f (hg 0 1)
    · exact qnCycNe y hgh hfh t hg

end MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeUPath3EndOutHighCOutTAQNbrRNear
