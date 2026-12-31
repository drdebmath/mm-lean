module

public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.SafetyInv

@[expose] public section

/-!
# Mutual visibility, fat robots ([Bhagat2024Fat]): the auxiliary arranged invariant `ArrInv`

Hub task #3416 (`Arranged.arranged_holds`), route of the coordinator (12 Dec 2026 04:3x, 06:3x,
06:4x, 08:5x).  The history `Arranged.ArrangedAt` alone is not inductive (findings of #3460/#3461,
accepted 12 Dec 01:5x).  `ArrInv r a b t₀ t` strengthens it; `Arranged.lean` derives
`ArrangedAt` from it and proves it by induction on time from the pieces `ArrangedInvInit` and
`ArrangedStep*` (flat split of #3416).  Notation: `Y = lpY` the height of `L_p` (of `a` at `t₀`),
`cx = cxAt` the centre between the pivots, `R = radAt` the radius of `S(t)`.

Clauses ([Bhagat2024Fat] §3.4-3.5, §3.7, Lemmas 3.1, 3.6-3.15, pp. 89-93; letters of the route):
* `PivPart` (pivots, (b)): both pivots show a pivot colour, stay on `L_p`, keep their sides, are at
  least `14` apart (clause (f′), radius at least `7`), and their pending targets are on `L_p`.
* `RestPart` (Lemma 3.1 and the clauses of `ArrangedAt`): the other robots show a colour of
  `restFam`; `off`/`mid`/aligning robots are below `L_p`; placed robots on or above `L_p`; while
  both pivots show `pivot`/`free`, every `vertex` robot is on `S(t)`.
* `DodgePart` ((d), (e), y-clause of (f′)): `off`/`mid` robots are more than `8` below `L_p`, or
  more than `5` below and aligned (at most `R/2` from the centre, outside an expansion); aligning
  robots and their targets more than `5` below; `cMv1` robots (and their targets) in the region
  `DodgeLow`; `cMv2` heading to `h2 = (cx ± 3, Y + 1)`; `cMv3` inside `S(t)` on or above `L_p`;
  `cMv4` heading to a point of `S(t)`; and while an aligning or dodging robot exists both pivots
  show `pivot` or `free`.
* `ExpPart` ((c)): during an expansion (a pivot shows `expansion`, `pivot moving`, `expanded`)
  there are a pre-expansion centre `cx0` and radius `R0 ≥ 7`: the pivots are at `cx0 ± R0` or
  `cx0 ± 2 R0` (in between while moving, target `cx0 ± 2 R0`), `vertex` robots on one of the two
  circles (on the doubled one once a pivot has moved), `expand moving` robots only while both
  pivots show `expansion`, going horizontally to the doubled circle, aligned robots within `R0/2`
  of `cx0`.
* `SnapPart` ((a)): a held snapshot was taken at a *Look* at a time `s ∈ [t₀, t)` with no
  *Compute* since, or is the snapshot already held at `t₀` (no *Compute* since).
* `LookPart` ((g), (h), exactly as consumed by #3619 `SafetyOffAlignReady.off_align_ready`): right
  after the alignment *Look* of an `off`/`mid` robot, `5 < pY O - secY O`, and every other
  reservation point below `L_p` is not ahead of the move or more than `6` from the robot.

| source | Lean name | status |
|---|---|---|
| [Bhagat2024Fat] §3.4-3.5, §3.7 (auxiliary invariant, route of #3416) | `lpY`, `cxAt`, `radAt`, `expFam`, `restFam`, `dodgeFam`, `ReadyAt`, `PivPart`, `RestPart`, `DodgeLow`, `DodgePart`, `ExpPart`, `SnapPart`, `LookPart`, `ArrInv` | DEFINED |
-/

namespace MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.ArrangedInv

open MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Common
  MobilityMatters.Formalization MobilityMatters.Plane
open MobilityMatters.Survey.MutualVisibility.Models
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Stmts
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Program
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.SafetyInv

/-- The height `Y` of the pivotal line `L_p`: the height of `a` at the ready time `t₀`. -/
noncomputable def lpY {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) (a : Fin k) (t₀ : ℕ) :
    ℝ :=
  r.posAt t₀ a 1

/-- The `x` of the centre of `S(t)`, midway between the pivots. -/
noncomputable def cxAt {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst)
    (a b : Fin k) (t : ℕ) : ℝ :=
  (r.posAt t a 0 + r.posAt t b 0) / 2

/-- The radius of `S(t)`, half the distance between the pivots. -/
noncomputable def radAt {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst)
    (a b : Fin k) (t : ℕ) : ℝ :=
  |r.posAt t a 0 - r.posAt t b 0| / 2

/-- The colours of a pivot during an expansion. -/
def expFam : Finset Col := {cExpansion, cPemove, cExpanded}

/-- The colours a robot other than the pivots may show after the ready time. -/
def restFam : Finset Col :=
  {cOff, cMid, cAlign1, cAlign2, cMv1, cMv2, cMv3, cMv4, cVertex, cEmove, cAlign1o}

/-- The colours of the aligning and dodging robots. -/
def dodgeFam : Finset Col := {cAlign1, cAlign2, cMv1, cMv2, cMv3, cMv4, cAlign1o}

/-- `Arranged.ArrangedReady` with `Pivots.PivotsReady` unfolded (to keep the import closure of the
pieces small); `Arranged.lean` converts. -/
def ReadyAt {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) (a b : Fin k)
    (t₀ : ℕ) : Prop :=
  (a ≠ b ∧ colAt r t₀ a = cPivot ∧ colAt r t₀ b = cPivot ∧ r.posAt t₀ a 1 = r.posAt t₀ b 1 ∧
    ∀ l, l ≠ a → l ≠ b →
      (colAt r t₀ l = cOff ∨ colAt r t₀ l = cMid) ∧ r.posAt t₀ l 1 + 8 < r.posAt t₀ a 1) ∧
  14 ≤ |r.posAt t₀ a 0 - r.posAt t₀ b 0| ∧
  (∀ l (a' : PlaneAdv k) (cf : Fin k → P × Col), (r.state t₀).phase l = .looked a' cf →
      (cf a).2 = cPivot ∧ (cf b).2 = cPivot ∧ (cf a).1 1 = r.posAt t₀ a 1 ∧
        (cf b).1 1 = r.posAt t₀ a 1 ∧ ((l = a ∨ l = b) → (cf l).1 = r.posAt t₀ l) ∧
        ∀ m, m ≠ a → m ≠ b → (cf m).2 = cOff ∨ (cf m).2 = cMid) ∧
  (∀ l, (l = a ∨ l = b) → ∀ y, (r.state t₀).phase l = .moving y → y = r.posAt t₀ l)

/-- **Pivot clauses** at `t`: pivot colours, `L_p`, sides kept, gap at least `14`, pending targets
on `L_p`. -/
def PivPart {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) (a b : Fin k)
    (t₀ t : ℕ) : Prop :=
  colAt r t a ∈ pivFam ∧ colAt r t b ∈ pivFam ∧
  r.posAt t a 1 = lpY r a t₀ ∧ r.posAt t b 1 = lpY r a t₀ ∧
  0 < (r.posAt t a 0 - r.posAt t b 0) * (r.posAt t₀ a 0 - r.posAt t₀ b 0) ∧
  14 ≤ |r.posAt t a 0 - r.posAt t b 0| ∧
  tgt r t a 1 = lpY r a t₀ ∧ tgt r t b 1 = lpY r a t₀

/-- **Clauses of the other robots** at `t` (Lemma 3.1 and the clauses of `ArrangedAt`). -/
def RestPart {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) (a b : Fin k)
    (t₀ t : ℕ) : Prop :=
  (∀ l, l ≠ a → l ≠ b → colAt r t l ∈ restFam) ∧
  (∀ l, (colAt r t l = cOff ∨ colAt r t l = cMid ∨ colAt r t l = cAlign1 ∨
      colAt r t l = cAlign2 ∨ colAt r t l = cAlign1o) → r.posAt t l 1 < lpY r a t₀) ∧
  (∀ l, colAt r t l ∈ ({cVertex, cEmove} : Finset Col) → lpY r a t₀ ≤ r.posAt t l 1) ∧
  ((colAt r t a = cPivot ∨ colAt r t a = cPrefree ∨ colAt r t a = cFree) → (colAt r t b = cPivot ∨ colAt r t b = cPrefree ∨ colAt r t b = cFree) →
    ∀ l, colAt r t l = cVertex →
      dist (r.posAt t l) !₂[cxAt r a b t, lpY r a t₀] = radAt r a b t)

/-- The region of a `cMv1` robot (first halting point `h1` and the way to it): off the centre
line, and more than `5` below `L_p` within `5/4` outside the pivots' window (it came from more
than `8` below), or more than `2` below within `R/2 + 5/4` of the centre (it came from an aligned
position).  `5/4 > 3 tan(π/8)`, the outward shift of an inclined upward move. -/
def DodgeLow {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) (a b : Fin k)
    (t₀ t : ℕ) (z : P) : Prop :=
  0 < |z 0 - cxAt r a b t| ∧
  ((z 1 + 5 < lpY r a t₀ ∧ |z 0 - cxAt r a b t| < radAt r a b t + 5 / 4) ∨
    (z 1 + 2 < lpY r a t₀ ∧ 8 * |z 0 - cxAt r a b t| ≤ 5 * radAt r a b t + 10))

/-- **Clauses of the intermediate, aligning and dodging robots** at `t` ((d), (e), (f′)). -/
def DodgePart {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) (a b : Fin k)
    (t₀ t : ℕ) : Prop :=
  (∀ l, (colAt r t l = cOff ∨ colAt r t l = cMid) →
    r.posAt t l 1 + 8 < lpY r a t₀ ∨
      (r.posAt t l 1 + 5 < lpY r a t₀ ∧
        (8 * |r.posAt t l 0 - cxAt r a b t| ≤ 5 * radAt r a b t ∨
          colAt r t a ∈ expFam ∨ colAt r t b ∈ expFam))) ∧
  (∀ l, (colAt r t l = cAlign1 ∨ colAt r t l = cAlign2 ∨ colAt r t l = cAlign1o) →
    r.posAt t l 1 + 5 < lpY r a t₀ ∧
      ∀ y : P, (r.state t).phase l = .moving y → y 1 + 5 < lpY r a t₀) ∧
  (∀ l, colAt r t l = cAlign2 →
    (∀ y : P, (r.state t).phase l = .moving y → 2 * |y 0 - cxAt r a b t| ≤ radAt r a b t) ∧
    ((∀ y : P, (r.state t).phase l ≠ .moving y) →
      2 * |r.posAt t l 0 - cxAt r a b t| ≤ radAt r a b t) ∧
    (∀ y : P, (r.state t).phase l = .moving y →
      radAt r a b t ≤ 8 * |y 0 - cxAt r a b t| ∧ 8 * |y 0 - cxAt r a b t| ≤ 5 * radAt r a b t) ∧
    ((∀ y : P, (r.state t).phase l ≠ .moving y) →
      radAt r a b t ≤ 8 * |r.posAt t l 0 - cxAt r a b t| ∧
        8 * |r.posAt t l 0 - cxAt r a b t| ≤ 5 * radAt r a b t)) ∧
  (∀ l, colAt r t l = cMv1 →
    DodgeLow r a b t₀ t (r.posAt t l) ∧
      ∀ y : P, (r.state t).phase l = .moving y → DodgeLow r a b t₀ t y) ∧
  (∀ l, colAt r t l = cMv2 → ∃ e : ℝ, (e = 1 ∨ e = -1) ∧
    0 < e * (r.posAt t l 0 - cxAt r a b t) ∧
    (∀ y : P, (r.state t).phase l = .moving y →
      y = !₂[cxAt r a b t + 3 * e, lpY r a t₀ + 1]) ∧
    ((∀ y : P, (r.state t).phase l ≠ .moving y) →
      r.posAt t l = !₂[cxAt r a b t + 3 * e, lpY r a t₀ + 1])) ∧
  (∀ l, colAt r t l = cMv3 →
    lpY r a t₀ ≤ r.posAt t l 1 ∧
      dist (r.posAt t l) !₂[cxAt r a b t, lpY r a t₀] < radAt r a b t ∧
      ∀ y : P, (r.state t).phase l = .moving y →
        lpY r a t₀ ≤ y 1 ∧ dist y !₂[cxAt r a b t, lpY r a t₀] < radAt r a b t) ∧
  (∀ l, colAt r t l = cMv4 →
    lpY r a t₀ ≤ r.posAt t l 1 ∧
      dist (r.posAt t l) !₂[cxAt r a b t, lpY r a t₀] ≤ radAt r a b t ∧
      (∀ y : P, (r.state t).phase l = .moving y →
        lpY r a t₀ ≤ y 1 ∧ dist y !₂[cxAt r a b t, lpY r a t₀] = radAt r a b t) ∧
      ((∀ y : P, (r.state t).phase l ≠ .moving y) →
        dist (r.posAt t l) !₂[cxAt r a b t, lpY r a t₀] = radAt r a b t)) ∧
  ((∃ l, colAt r t l ∈ dodgeFam) →
    (colAt r t a = cPivot ∨ colAt r t a = cPrefree ∨ colAt r t a = cFree) ∧ (colAt r t b = cPivot ∨ colAt r t b = cPrefree ∨ colAt r t b = cFree))

/-- **The expansion clause** at `t` ((c)): while a pivot shows a colour of `expFam`, a
pre-expansion centre `cx0` and radius `R0 ≥ 7` (pivot `a` on the side `e`, `b` on the side `-e`)
describe the pivots, the `vertex` and `expand moving` robots and the aligned robots. -/
def ExpPart {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) (a b : Fin k)
    (t₀ t : ℕ) : Prop :=
  (colAt r t a ∈ expFam ∨ colAt r t b ∈ expFam) →
  ∃ cx0 R0 e : ℝ, 7 ≤ R0 ∧ (e = 1 ∨ e = -1) ∧
    (∀ p q : Fin k, ∀ ep : ℝ, ((p = a ∧ q = b ∧ ep = e) ∨ (p = b ∧ q = a ∧ ep = -e)) →
      R0 ≤ ep * (r.posAt t p 0 - cx0) ∧ ep * (r.posAt t p 0 - cx0) ≤ 2 * R0 ∧
      (colAt r t p = cExpansion → ep * (r.posAt t p 0 - cx0) = R0 ∧
        (ep * (tgt r t p 0 - cx0) = R0 ∨ ep * (tgt r t p 0 - cx0) = 2 * R0)) ∧
      (colAt r t p = cPemove →
        (∀ y : P, (r.state t).phase p = .moving y → y = !₂[cx0 + ep * (2 * R0), lpY r a t₀]) ∧
        ((∀ y : P, (r.state t).phase p ≠ .moving y) → ep * (r.posAt t p 0 - cx0) = 2 * R0)) ∧
      (colAt r t p = cExpanded → ep * (r.posAt t p 0 - cx0) = 2 * R0) ∧
      ((colAt r t p = cPivot ∨ colAt r t p = cPrefree ∨ colAt r t p = cFree) →
        (ep * (r.posAt t p 0 - cx0) = R0 ∧ colAt r t q = cExpansion) ∨
          (ep * (r.posAt t p 0 - cx0) = 2 * R0 ∧ colAt r t q = cExpanded))) ∧
    (∀ l, colAt r t l = cVertex →
      dist (r.posAt t l) !₂[cx0, lpY r a t₀] = R0 ∨
        dist (r.posAt t l) !₂[cx0, lpY r a t₀] = 2 * R0) ∧
    ((e * (r.posAt t a 0 - cx0) = 2 * R0 ∨ -e * (r.posAt t b 0 - cx0) = 2 * R0 ∨
        colAt r t a = cPemove ∨ colAt r t b = cPemove) →
      (∀ l, colAt r t l = cVertex → dist (r.posAt t l) !₂[cx0, lpY r a t₀] = 2 * R0) ∧
        ∀ l, colAt r t l ≠ cEmove) ∧
    (∀ l, colAt r t l = cEmove →
      colAt r t a = cExpansion ∧ colAt r t b = cExpansion ∧
        R0 ≤ dist (r.posAt t l) !₂[cx0, lpY r a t₀] ∧
        dist (r.posAt t l) !₂[cx0, lpY r a t₀] ≤ 2 * R0 ∧
        (∀ y : P, (r.state t).phase l = .moving y →
          y 1 = r.posAt t l 1 ∧ dist y !₂[cx0, lpY r a t₀] = 2 * R0) ∧
        ((∀ y : P, (r.state t).phase l ≠ .moving y) →
          dist (r.posAt t l) !₂[cx0, lpY r a t₀] = 2 * R0)) ∧
    (∀ l, (colAt r t l = cOff ∨ colAt r t l = cMid) → lpY r a t₀ ≤ r.posAt t l 1 + 8 →
      4 * |r.posAt t l 0 - cx0| ≤ 5 * R0 ∧
        ((∀ s, t₀ ≤ s → s ≤ t → colAt r s l = cOff ∨ colAt r s l = cMid) →
          2 * |r.posAt t l 0 - cx0| ≤ R0))

/-- **The snapshot clause** at `t` ((a)): a held snapshot was taken at a *Look* at a time
`s ∈ [t₀, t)` with no *Compute* of the robot since, or it is the snapshot held at `t₀` (no
*Compute* since). -/
def SnapPart {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst)
    (t₀ t : ℕ) : Prop :=
  ∀ l (a' : PlaneAdv k) (cf : Fin k → P × Col), (r.state t).phase l = .looked a' cf →
    (∃ s, t₀ ≤ s ∧ s < t ∧ r.ev s = .look l ∧ (r.state s).phase l = .idle ∧
        cf = (r.state s).seen ∧ ∀ s', s < s' → s' < t → r.ev s' ≠ .compute l) ∨
      ((r.state t₀).phase l = .looked a' cf ∧ ∀ s', t₀ ≤ s' → s' < t → r.ev s' ≠ .compute l)

/-- **The alignment-Look clause** at `t` ((g), (h), as consumed by #3619): if an idle `off`/`mid`
robot `i` looked at `t - 1 ≥ t₀` and its view selects the alignment move of `interRule`, then the
vertical gap `pY O - secY O` exceeds `5`, and every point of another robot's reservation at `t`
below `L_p` (flipped) is not ahead of the move or more than `6` from the robot. -/
def LookPart {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst)
    (t₀ t : ℕ) : Prop :=
  ∀ s (i : Fin k), t₀ ≤ s → s + 1 = t → r.ev s = .look i → (r.state s).phase i = .idle →
    ∀ (a' : PlaneAdv k) (cf : Fin k → P × Col), (r.state t).phase i = .looked a' cf →
    ∀ σ : ℝ, (σ = 1 ∨ σ = -1) → ∀ (p : P) (O : Finset (P × Col)),
      p = flipX σ (r.posAt s i) → O = (gviewF cf i).image (fun x => (flipX σ x.1, x.2)) →
      (colAt r s i = cOff ∨ colAt r s i = cMid) → (TwoPiv O ∧ p 1 < pY O) → p 1 = secY O →
      ¬ BothPivot O → AlignSel p O →
      5 < pY O - secY O ∧
        ∀ j, j ≠ i → ∀ q ∈ res r t j, (flipX σ q) 1 < pY O →
          (upDest p O (alignSide p O) 3 0 - p 0) * ((flipX σ q) 0 - p 0) +
              (upDest p O (alignSide p O) 3 1 - p 1) * ((flipX σ q) 1 - p 1) ≤ 0 ∨
            6 < dist (flipX σ q) p

/-- **The auxiliary arranged invariant** at `t`, for the pivots `a`, `b` ready at `t₀`. -/
def ArrInv {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) (a b : Fin k)
    (t₀ t : ℕ) : Prop :=
  t₀ ≤ t ∧ PivPart r a b t₀ t ∧ RestPart r a b t₀ t ∧ DodgePart r a b t₀ t ∧
    ExpPart r a b t₀ t ∧ SnapPart r t₀ t ∧ LookPart r t₀ t

end MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.ArrangedInv
