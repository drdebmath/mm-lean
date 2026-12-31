module

public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.PrefreeGeo

@[expose] public section

/-!
# Mutual visibility, fat robots ([Bhagat2024Fat]): the aligner invariant and what a selecting *Look* shows (PrefreeSel, #3721)

`AlInv`: every selected, not yet placed robot has a target side with room and no other dodger (`KA`),
two of them have different sides, a robot at the centre line is the only selected one (`KB`), a stale
`pivot` output has a blocking robot (`Stale`), the dodgers stay in the regions `CD` (`Band`).
The second pivot *Look* is our addition to [Bhagat2024Fat] §3.4 (p. 90 claims the property, that no
robot moves when an expansion starts, without a mechanism).

| source | Lean name | status |
|---|---|---|
| [Bhagat2024Fat] §3.4–3.5 (auxiliary) | `AlInv`, `KA`, `KB`, `Bas`, `Stale`, `Band` | DEFINED |
| [Bhagat2024Fat] §3.4–3.5 (auxiliary; what a selecting alignment *Look* shows) | `SelF`, `selR_s0` (field `s0`); all fields: `PrefreeWindow.selF` | DEFINED, PROVED |
| [Bhagat2024Fat] §3.4–3.5 (auxiliary; the other *Look*s) | `mv1F`, `mvF`, `alF`, `pivF` | PROVED |

Axioms: propext, Classical.choice, Quot.sound.
-/

namespace MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PrefreeSel

open MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Common
  MobilityMatters.Formalization MobilityMatters.Plane
open MobilityMatters.Survey.MutualVisibility.Models
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Stmts
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Program
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.SafetyInv
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.ArrangedInv
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PhaseCertificate
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PhaseCertArrStepExpND
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PrefreeInv
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PrefreeGeo

section

/-! ### Definitions -/

/-- Robot `l` is moving to `y` at `t`. -/
def Mov {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) (t : ℕ) (l : Fin k)
    (y : P) : Prop := (r.state t).phase l = .moving y

/-- Robot `l` holds a snapshot whose rule outputs the colour `c` and the target `z`. -/
def Held {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) (t : ℕ) (l : Fin k)
    (c : Col) (z : P) : Prop :=
  ∃ (a : PlaneAdv k) (cf : Fin k → P × Col) (σ : ℝ), (r.state t).phase l = .looked a cf ∧
    (σ = 1 ∨ σ = -1) ∧ c = (gRule σ (cf l).1 (cf l).2 (gviewF cf l)).1 ∧
    z = (gRule σ (cf l).1 (cf l).2 (gviewF cf l)).2

/-- The output of a *Look* of `l` at `t`. -/
def Fresh {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) (t : ℕ) (l : Fin k)
    (c : Col) (z : P) : Prop :=
  ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
    c = (gRule σ (r.posAt t l) (colAt r t l) (viewAt r t l)).1 ∧
    z = (gRule σ (r.posAt t l) (colAt r t l) (viewAt r t l)).2

/-- Robot `l` shows `off` or `mid` at time `t`: `colAt r t l = cOff ∨ colAt r t l = cMid`.
This concerns the displayed colour only: `l` may already hold an output. -/
abbrev Om {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) (t : ℕ) (l : Fin k) :
    Prop := colAt r t l = cOff ∨ colAt r t l = cMid
/-- `c` is one of the two first-stage alignment colours: `c = cAlign1 ∨ c = cAlign1o`. -/
abbrev AlC (c : Col) : Prop := c = cAlign1 ∨ c = cAlign1o

/-- `l` is selected for the alignment, or has landed, and is not placed or dodging. -/
def Act {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) (t₀ t : ℕ) (l : Fin k) :
    Prop :=
  (Om r t l ∧ ∃ c z, Held r t l c z ∧ AlC c) ∨ (AlC (colAt r t l) ∨ colAt r t l = cAlign2) ∨
    (Om r t l ∧ ¬ Never r t₀ t l)

/-- Neither pivot `x` nor `y` shows an expansion colour at time `t`:
`colAt r t x ∉ expFam ∧ colAt r t y ∉ expFam`. -/
abbrev PF {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) (x y : Fin k) (t : ℕ) :
    Prop := colAt r t x ∉ expFam ∧ colAt r t y ∉ expFam

/-- The side `e` has room. -/
def Low {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) (x y : Fin k)
    (t₀ t : ℕ) (e : ℝ) : Prop :=
  ∀ v, colAt r t v = cVertex → 0 < e * (r.posAt t v 0 - cxAt r x y t) →
    r.posAt t v 1 + 4 ≤ lpY r x t₀ + radAt r x y t

/-- The pivot of side `e` is `free`. -/
def FS {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) (x y : Fin k)
    (t : ℕ) (e : ℝ) : Prop :=
  ∃ p, (p = x ∨ p = y) ∧ colAt r t p = cFree ∧ 0 < e * (r.posAt t p 0 - cxAt r x y t)

/-- The landing point `z` of a selection from `Q` towards the side `e`. -/
def LandOK (Q : P) (C e : ℝ) (c : Col) (z : P) : Prop :=
  z 1 = Q 1 + 3 ∧ 0 ≤ e * (z 0 - Q 0) ∧
    ((c = cAlign1 ∧ (z 0 = C ∨ 0 < e * (z 0 - C))) ∨ (c = cAlign1o ∧ 0 < -e * (z 0 - C)))

/-- What a selector at `Q` knows about the robots that never left `off`/`mid`. -/
structure Bas {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) (x y : Fin k)
    (t₀ t : ℕ) (l : Fin k) (Q : P) : Prop where
  top : ∀ u, Never r t₀ t u → u ≠ l → r.posAt t u 1 ≤ Q 1
  po : r.posAt t l = Q ∨ Q 1 < r.posAt t l 1
  s0 : ∀ s : ℝ, (s = 1 ∨ s = -1) → Low r x y t₀ t s →
    ¬ (0 < s * (Q 0 - cxAt r x y t) ∧ s * (Q 0 - cxAt r x y t) < radAt r x y t)
  s1 : ∀ u, Never r t₀ t u → u ≠ l → r.posAt t u 1 = Q 1 → ∀ s : ℝ, (s = 1 ∨ s = -1) →
    Low r x y t₀ t s → ¬ (0 < s * (r.posAt t u 0 - cxAt r x y t) ∧
      s * (r.posAt t u 0 - cxAt r x y t) < radAt r x y t)
  s2 : ∀ u, Never r t₀ t u → u ≠ l → r.posAt t u 1 = Q 1 → Q 0 = cxAt r x y t ∨
    (r.posAt t u 0 ≠ cxAt r x y t ∧ ∀ s : ℝ, (s = 1 ∨ s = -1) → 0 < s * (Q 0 - cxAt r x y t) →
      0 < s * (r.posAt t u 0 - cxAt r x y t) →
      s * (Q 0 - cxAt r x y t) ≤ s * (r.posAt t u 0 - cxAt r x y t))

/-- The target side `e` is the own side, or no line mate is there. -/
def S3 {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) (x y : Fin k)
    (t₀ t : ℕ) (l : Fin k) (Q : P) (e : ℝ) : Prop :=
  ∀ u, Never r t₀ t u → u ≠ l → r.posAt t u 1 = Q 1 → Q 0 = cxAt r x y t ∨
    0 < e * (Q 0 - cxAt r x y t) ∨ ¬ 0 < e * (r.posAt t u 0 - cxAt r x y t)

/-- **A selector with a definite target side `e`.** -/
structure KA {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) (x y : Fin k)
    (t₀ t : ℕ) (l : Fin k) (Q : P) (e : ℝ) : Prop where
  he : e = 1 ∨ e = -1
  low : Low r x y t₀ t e
  nd : ∀ d, d ≠ l → Dodger r t d → ¬ 0 < e * (r.posAt t d 0 - cxAt r x y t)
  s3 : r.posAt t l = Q → S3 r x y t₀ t l Q e
  st : (Om r t l ∧ Never r t₀ t l ∧ r.posAt t l = Q ∧ ∀ c z, Held r t l c z → AlC c →
      LandOK Q (cxAt r x y t) e c z ∧ z 0 ≠ cxAt r x y t) ∨
    (AlC (colAt r t l) ∧
      (∀ z, Mov r t l z → LandOK Q (cxAt r x y t) e (colAt r t l) z ∧ z 0 ≠ cxAt r x y t) ∧
      ((∀ z, ¬ Mov r t l z) → LandOK Q (cxAt r x y t) e (colAt r t l) (r.posAt t l) ∧
        r.posAt t l 0 ≠ cxAt r x y t) ∧
      ∀ c z, Held r t l c z → c = cAlign2 →
        2 * (e * (z 0 - cxAt r x y t)) = radAt r x y t ∧ z 1 = r.posAt t l 1) ∨
    (colAt r t l = cAlign2 ∧ Q 1 < r.posAt t l 1 ∧
      (∀ z, Mov r t l z → 2 * (e * (z 0 - cxAt r x y t)) = radAt r x y t ∧ Q 1 < z 1) ∧
      ((∀ z, ¬ Mov r t l z) → 2 * (e * (r.posAt t l 0 - cxAt r x y t)) = radAt r x y t)) ∨
    (Om r t l ∧ ¬ Never r t₀ t l ∧ Q 1 < r.posAt t l 1 ∧
      2 * (e * (r.posAt t l 0 - cxAt r x y t)) = radAt r x y t ∧
      ∀ c z, Held r t l c z → ¬ AlC c)

/-- **A selector at or landing on the centre line**: it is alone, and its side is chosen among the
`free` pivots, which stay `free` until its `align1` *Look* is computed. -/
structure KB {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) (x y : Fin k)
    (t₀ t : ℕ) (l : Fin k) (Q : P) : Prop where
  uq : ∀ d, d ≠ l → ¬ Act r t₀ t d
  cen : Q 0 = cxAt r x y t ∨ ∃ (e : ℝ) (z : P), (e = 1 ∨ e = -1) ∧ S3 r x y t₀ t l Q e ∧
    0 ≤ e * (z 0 - Q 0) ∧ z 0 = cxAt r x y t
  fr : ∃ e : ℝ, (e = 1 ∨ e = -1) ∧ FS r x y t e
  nx : ∀ p, (p = x ∨ p = y) → colAt r t p = cFree → ∀ c z, Held r t p c z → c = cFree
  st : (Om r t l ∧ Never r t₀ t l ∧ r.posAt t l = Q ∧ ∀ c z, Held r t l c z → AlC c →
      ∃ e : ℝ, (e = 1 ∨ e = -1) ∧ FS r x y t e ∧ LandOK Q (cxAt r x y t) e c z) ∨
    (AlC (colAt r t l) ∧
      (∀ z, Mov r t l z → ∃ e : ℝ, (e = 1 ∨ e = -1) ∧ FS r x y t e ∧
        LandOK Q (cxAt r x y t) e (colAt r t l) z) ∧
      ((∀ z, ¬ Mov r t l z) → ∃ e : ℝ, (e = 1 ∨ e = -1) ∧ FS r x y t e ∧
        LandOK Q (cxAt r x y t) e (colAt r t l) (r.posAt t l)) ∧
      ∀ c z, Held r t l c z → c = cAlign2 → ∃ e : ℝ, (e = 1 ∨ e = -1) ∧ FS r x y t e ∧
        2 * (e * (z 0 - cxAt r x y t)) = radAt r x y t ∧ z 1 = r.posAt t l 1)

/-- **A stale `pivot` output of a `free` pivot** has a robot that blocks every later selection. -/
def Stale {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) (x y : Fin k)
    (t₀ t : ℕ) : Prop :=
  ∀ p, (p = x ∨ p = y) → colAt r t p = cFree → ∀ c z, Held r t p c z → c ≠ cFree →
    (∀ w, colAt r t w ∉ waitingCol) ∨ ∃ (u : Fin k) (e : ℝ), Om r t u ∧ (e = 1 ∨ e = -1) ∧
      Low r x y t₀ t e ∧ 0 < e * (r.posAt t u 0 - cxAt r x y t) ∧
      e * (r.posAt t u 0 - cxAt r x y t) < radAt r x y t ∧
      ∀ w, Never r t₀ t w → r.posAt t w 1 ≤ r.posAt t u 1

/-- The region of a dodging robot of side `e` (position or target) by its colour. -/
def CD (C R Y e : ℝ) (c : Col) (z : P) : Prop :=
  (c ≠ cMv3 → c ≠ cMv4 → 0 < e * (z 0 - C) ∧ z 1 - Y + 5 ≤ 2 * (e * (z 0 - C)) ∧
    6 * (e * (z 0 - C) - 3) ≤ (Y + 1 - z 1) * (R - 7 / 4)) ∧
  ((c = cMv3 ∨ c = cMv4) → 3 ≤ e * (z 0 - C))

/-- **The band invariant** of the dodging robots. -/
def Band {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) (x y : Fin k)
    (t₀ t : ℕ) : Prop :=
  ∀ l, Dodger r t l → ∃ e : ℝ, (e = 1 ∨ e = -1) ∧
    CD (cxAt r x y t) (radAt r x y t) (lpY r x t₀) e (colAt r t l) (r.posAt t l) ∧
    (colAt r t l ∈ mvFam → ∀ z, Mov r t l z →
      CD (cxAt r x y t) (radAt r x y t) (lpY r x t₀) e (colAt r t l) z) ∧
    ∀ c z, Held r t l c z → c ∈ mvFam →
      CD (cxAt r x y t) (radAt r x y t) (lpY r x t₀) e c z

/-- **The aligner invariant.** -/
def AlInv {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) (x y : Fin k)
    (t₀ t : ℕ) : Prop :=
  (∃ q : Fin k → ℝ × P,
    (∀ l, Act r t₀ t l → Bas r x y t₀ t l (q l).2 ∧
      (KA r x y t₀ t l (q l).2 (q l).1 ∨ KB r x y t₀ t l (q l).2)) ∧
    ∀ l d, l ≠ d → Act r t₀ t l → Act r t₀ t d → KA r x y t₀ t l (q l).2 (q l).1 →
      KA r x y t₀ t d (q d).2 (q d).1 → (q l).1 ≠ (q d).1) ∧
  ((∃ l, Act r t₀ t l) → PF r x y t) ∧ Stale r x y t₀ t ∧ Band r x y t₀ t

/-- The facts available at the step from `t` to `t + 1`. -/
structure Cx {k : ℕ} (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst)
    (d : PlaneEventCrash r) (x y : Fin k) (t₀ t : ℕ) : Prop where
  ht : t₀ ≤ t
  adm : RunAdmitted bhagatProg inst r d
  A : ∀ s, t₀ ≤ s → s ≤ t + 1 → ArrInvW r x y t₀ s
  W : ∀ s, t₀ ≤ s → s ≤ t → Win r x y t₀ s
  OS : OffStill r t₀ (t + 1)
  EE : EmoveExp r x y (t + 1)
  inv : Inv r t
  ent : Entrants r {x, y} (t + 1)
  F : FreeInv r x y t₀ t
  F1 : FreeInv r x y t₀ (t + 1)
  HI : HeldIn r x y t

/-! ### One step of one robot -/

/-- A held output can be restated from the robot's current position and colour.
If `Held r t l c z`, then for some sign `σ = 1 ∨ σ = -1` and some observation `O`,
`c` and `z` are the colour and target given by `gRule σ (r.posAt t l) (colAt r t l) O`:
the snapshot underlying `Held` records `l`'s current position and colour. -/
theorem held_iff_looked {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst} {t : ℕ}
    {l : Fin k} {c : Col} {z : P} (h : Held r t l c z) : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      ∃ O, c = (gRule σ (r.posAt t l) (colAt r t l) O).1 ∧
        z = (gRule σ (r.posAt t l) (colAt r t l) O).2 := by
  obtain ⟨a, cf, σ, hph, hσ, h1, h2⟩ := h
  have h3 := (si_looked r t l a cf hph).2
  have h4 : (cf l).1 = r.posAt t l := congrArg Prod.fst h3
  have h5 : (cf l).2 = colAt r t l := congrArg Prod.snd h3
  rw [h4, h5] at h1 h2
  exact ⟨σ, hσ, _, h1, h2⟩

/-- A robot holding a snapshot is not moving: if `Held r t l c z`, then
`¬ Mov r t l y` for every target `y`, since `Held` requires the phase at `t` to be
`.looked`, not `.moving`. -/
theorem held_not_mov {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst} {t : ℕ}
    {l : Fin k} {c : Col} {z y : P} (h : Held r t l c z) : ¬ Mov r t l y := by
  obtain ⟨a, cf, σ, hph, -⟩ := h
  unfold Mov; rw [hph]; intro h; cases h

/-- Nothing about `l` changes. -/
abbrev SN {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) (t : ℕ) (l : Fin k) :
    Prop :=
  r.posAt (t + 1) l = r.posAt t l ∧ colAt r (t + 1) l = colAt r t l ∧
    (∀ c z, Held r (t + 1) l c z ↔ Held r t l c z) ∧ ∀ z, Mov r (t + 1) l z ↔ Mov r t l z
/-- An idle *Look*. -/
abbrev SL {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) (t : ℕ) (l : Fin k) :
    Prop :=
  r.ev t = .look l ∧ (r.state t).phase l = .idle ∧ r.posAt (t + 1) l = r.posAt t l ∧
    colAt r (t + 1) l = colAt r t l ∧ (∀ c z, Held r (t + 1) l c z ↔ Fresh r t l c z) ∧
    (∀ z, ¬ Mov r (t + 1) l z) ∧ (∀ z, ¬ Mov r t l z) ∧ ∀ c z, ¬ Held r t l c z
/-- A *Compute*. -/
abbrev SK {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) (t : ℕ) (l : Fin k) :
    Prop :=
  r.ev t = .compute l ∧ ∃ c z, Held r t l c z ∧ colAt r (t + 1) l = c ∧
    r.posAt (t + 1) l = r.posAt t l ∧ (∀ y, Mov r (t + 1) l y ↔ y = z) ∧
    (∀ y, ¬ Mov r t l y) ∧ ∀ c z, ¬ Held r (t + 1) l c z
/-- Progress or arrival. -/
abbrev SM {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) (t : ℕ) (l : Fin k) :
    Prop :=
  (r.ev t = .arrive l ∨ ∃ q, r.ev t = .progress l q) ∧ ∃ y, Mov r t l y ∧
    r.posAt (t + 1) l ∈ segment ℝ (r.posAt t l) y ∧ colAt r (t + 1) l = colAt r t l ∧
    (∀ z, Mov r (t + 1) l z → z = y) ∧ ((∀ z, ¬ Mov r (t + 1) l z) → r.posAt (t + 1) l = y) ∧
    (∀ c z, ¬ Held r t l c z) ∧ ∀ c z, ¬ Held r (t + 1) l c z

/-- One step of an admitted run, for a single robot `l` from `t` to `t + 1`.
Either nothing about `l` changes (`SN r t l`), or `l` does an idle *Look* (`SL r t l`),
or it *Computes* from a held snapshot (`SK r t l`), or it progresses toward its
moving target or arrives (`SM r t l`). The hypothesis `hadm` is admission of `r`
with the crash data `d`. -/
theorem rob_step {k : ℕ} (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmitted bhagatProg inst r d) (t : ℕ) (l : Fin k) :
    SN r t l ∨ SL r t l ∨ SK r t l ∨ SM r t l := by
  rcases dg_rstep inst r d hadm t l with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3, h4, h5⟩ |
      ⟨h1, a, cf, h2, h3, -, -, σ, hσ, h4, h5⟩ | ⟨y, q, h1, h2, h3, h4, h5⟩ | ⟨y, h1, h2, h3, h4, h5⟩
  · left
    refine ⟨h1, h2, fun c z => ?_, fun z => ?_⟩
    · unfold Held; rw [h3]
    · unfold Mov; rw [h3]
  · right; left
    refine ⟨h1, h2, h3, h4, fun c z => ⟨?_, ?_⟩, fun z h => ?_, fun z h => ?_, fun c z h => ?_⟩
    · rintro ⟨a, cf, σ, hph, hσ, e1, e2⟩
      rw [h5] at hph; cases hph
      exact ⟨σ, hσ, e1, e2⟩
    · rintro ⟨σ, hσ, e1, e2⟩
      exact ⟨_, _, σ, h5, hσ, e1, e2⟩
    · unfold Mov at h; rw [h5] at h; cases h
    · unfold Mov at h; rw [h2] at h; cases h
    · obtain ⟨a, cf, σ, hph, -⟩ := h
      rw [h2] at hph; cases hph
  · right; right; left
    refine ⟨h1, _, _, ⟨a, cf, σ, h2, hσ, rfl, rfl⟩, h4, h3, fun y => ?_, fun y h => ?_, fun c z h => ?_⟩
    · unfold Mov; rw [h5]
      constructor
      · intro h; injection h with h; exact h.symm
      · rintro rfl; rfl
    · unfold Mov at h; rw [h2] at h; cases h
    · obtain ⟨a, cf, σ, hph, -⟩ := h
      rw [h5] at hph; cases hph
  · right; right; right
    refine ⟨Or.inr ⟨q, h1⟩, y, h2, h3, h4, fun z h => ?_, fun h => absurd h5 (h y), fun c z h => ?_,
      fun c z h => ?_⟩
    · unfold Mov at h; rw [h5] at h; injection h with h; exact h.symm
    · obtain ⟨a, cf, σ, hph, -⟩ := h
      rw [h2] at hph; cases hph
    · obtain ⟨a, cf, σ, hph, -⟩ := h
      rw [h5] at hph; cases hph
  · right; right; right
    refine ⟨Or.inl h1, y, h2, by rw [h3]; exact right_mem_segment ℝ _ _, h4, fun z h => ?_,
      fun _ => h3, fun c z h => ?_, fun c z h => ?_⟩
    · unfold Mov at h; rw [h5] at h; cases h
    · obtain ⟨a, cf, σ, hph, -⟩ := h
      rw [h2] at hph; cases hph
    · obtain ⟨a, cf, σ, hph, -⟩ := h
      rw [h5] at hph; cases hph

/-- Only one robot acts. -/
theorem sn_of_look {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst}
    {d : PlaneEventCrash r} (hadm : RunAdmitted bhagatProg inst r d) {t : ℕ} {i l : Fin k}
    (hev : r.ev t = .look i) (hne : l ≠ i) : SN r t l := by
  rcases rob_step inst r d hadm t l with h | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h | ⟨q, h⟩, -⟩
  · exact h
  · rw [hev] at h; injection h with h; exact absurd h.symm hne
  all_goals rw [hev] at h; cases h

/-- Characterisation of a dodger at time `t`. `Dodger r t l` holds exactly when
`colAt r t l ∈ mvFam`, or `l` is still `off`/`mid` (`Om r t l`) and holds a `cMv1`
output (`∃ z, Held r t l cMv1 z`). -/
theorem dodger_iff {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst} {t : ℕ}
    {l : Fin k} : Dodger r t l ↔ colAt r t l ∈ mvFam ∨ (Om r t l ∧ ∃ z, Held r t l cMv1 z) := by
  constructor
  · rintro (h | ⟨a, cf, h1, h2, σ, hσ, h3⟩)
    · exact Or.inl h
    · exact Or.inr ⟨h2, _, a, cf, σ, h1, hσ, h3.symm, rfl⟩
  · rintro (h | ⟨h2, z, a, cf, σ, h1, hσ, h3, -⟩)
    · exact Or.inl h
    · exact Or.inr ⟨a, cf, h1, h2, σ, hσ, h3.symm⟩

/-! ### Rule level sources -/

/-- Waiting colours are only produced from waiting colours: if the colour component
of `bRule p c O` lies in `waitingCol`, then the input colour `c` already lies in
`waitingCol`. -/
theorem src_wait (p : P) (c : Col) (O : Finset (P × Col)) (h : (bRule p c O).1 ∈ waitingCol) :
    c ∈ waitingCol := by
  fin_cases c <;>
    simp (config := {decide := true}) only [bRule, mvRule, ite_true, ite_false] at h ⊢
  all_goals first
    | decide
    | exact absurd h (by decide)
    | (unfold candRule at h; split_ifs at h <;> (try dsimp only at h) <;> exact absurd h (by decide))
    | (unfold hmoveRule at h; split_ifs at h <;> (try dsimp only at h) <;> exact absurd h (by decide))
    | (unfold pivotRule at h; split_ifs at h <;> (try dsimp only at h) <;> exact absurd h (by decide))
    | (unfold prefreeRule at h; split_ifs at h <;> (try dsimp only at h) <;> exact absurd h (by decide))
    | (unfold freeRule at h; split_ifs at h <;> (try dsimp only at h) <;> exact absurd h (by decide))
    | (unfold expRule at h; split_ifs at h <;> (try dsimp only at h) <;> exact absurd h (by decide))
    | (unfold expandedRule at h; split_ifs at h <;> (try dsimp only at h) <;> exact absurd h (by decide))
    | (unfold vertexRule at h; split_ifs at h <;> (try dsimp only at h) <;> exact absurd h (by decide))
    | (split_ifs at h <;> (try dsimp only at h) <;> exact absurd h (by decide))

/-- Every waiting colour is an `off`/`mid` colour or an alignment colour.
For any `c : Col` with `c ∈ waitingCol`, either `c = cOff ∨ c = cMid`, or
`AlC c ∨ c = cAlign2`. -/
theorem wait_cases : ∀ c : Col, c ∈ waitingCol →
    (c = cOff ∨ c = cMid) ∨ (AlC c ∨ c = cAlign2) := by unfold AlC; decide

/-- What `bRule` does for an alignment colour `c` (with `AlC c`). Either `O` has
two pivots (`TwoPiv O`) and the output is `(cAlign2, !₂[(pivX O (alignTgt p c O) + cx O) / 2, p 1])`,
the midpoint in `x` between the target pivot and the centre, at `p`'s height; or
`bRule p c O = (c, p)`, leaving colour and position unchanged. -/
theorem out_al (p : P) (c : Col) (hc : AlC c) (O : Finset (P × Col)) :
    (TwoPiv O ∧ bRule p c O = (cAlign2, !₂[(pivX O (alignTgt p c O) + cx O) / 2, p 1])) ∨
      bRule p c O = (c, p) := al_al1 p c hc O

/-- A robot showing `cAlign2` returns to `off` without moving:
`bRule p cAlign2 O = (cOff, p)` for every observation `O`. -/
theorem out_al2 (p : P) (O : Finset (P × Col)) : bRule p cAlign2 O = (cOff, p) := by
  simp (config := {decide := true}) only [bRule, ite_true, ite_false]

/-- From `off`/`mid`: `off`, `mid`, `align1`, `align1o`, `move1` or a leader colour. -/
theorem out_om (p : P) (c : Col) (O : Finset (P × Col)) (hc : c = cOff ∨ c = cMid) :
    (bRule p c O).1 ≠ cAlign2 := by
  have h := al_off_out p c O hc
  intro h'; rw [h'] at h; exact absurd h (by decide)

/-- The `mv3`/`mv4` outputs only come from the preceding dodge colours. If `c` is
`off`/`mid` or in `mvFam`, then `(bRule p c O).1 = cMv3` implies `c = cMv2 ∨ c = cMv3`,
and `(bRule p c O).1 = cMv4` implies `c = cMv3`. -/
theorem out_mv34 (p : P) (c : Col) (O : Finset (P × Col)) (hc : (c = cOff ∨ c = cMid) ∨ c ∈ mvFam) :
    ((bRule p c O).1 = cMv3 → c = cMv2 ∨ c = cMv3) ∧ ((bRule p c O).1 = cMv4 → c = cMv3) := by
  have hm : ∀ c : Col, c ∈ mvFam → c = cMv1 ∨ c = cMv2 ∨ c = cMv3 ∨ c = cMv4 := by decide
  rcases hc with hc | hc
  · have h := al_off_out p c O hc
    constructor <;> intro h' <;> rw [h'] at h <;> exact absurd h (by decide)
  · rcases hm c hc with rfl | rfl | rfl | rfl
    · rcases al_mv1 p O with ⟨-, h⟩ | h <;> rw [h] <;> dsimp only <;> decide
    · rcases al_mv2 p O with ⟨-, h⟩ | h <;> rw [h] <;> dsimp only <;> decide
    · rcases al_mv3 p O with ⟨-, h⟩ | h <;> rw [h] <;> dsimp only <;> decide
    · rw [al_mv4]; dsimp only; decide

end

section

variable {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst} {x y : Fin k} {t₀ t : ℕ}

/-- The flipped view of `i` has the run's geometry. If `hA : ArrInvW r x y t₀ t`, every pivot-coloured robot at `t` is `x` or `y` (`hE`), `σ = 1 ∨ σ = -1` (`hσ`), and the flipped view `flipO σ (viewAt r t i)` has two pivots (`hT`), then its centre is `σ * cxAt r x y t`, its radius is `radAt r x y t`, and its pivot height is `lpY r x t₀`. -/
theorem vw (hA : ArrInvW r x y t₀ t) (hE : ∀ l, colAt r t l ∈ pivFam → l = x ∨ l = y) (i : Fin k)
    {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (hT : TwoPiv (flipO σ (viewAt r t i))) :
    cx (flipO σ (viewAt r t i)) = σ * cxAt r x y t ∧
      rad (flipO σ (viewAt r t i)) = radAt r x y t ∧ pY (flipO σ (viewAt r t i)) = lpY r x t₀ := by
  obtain ⟨-, ⟨-, -, hyx, hyy, -⟩, -⟩ := hA.2
  obtain ⟨h1, h2, h3⟩ := nd_view_piv r t i x y σ hσ hE hT
  exact ⟨h1, h2, (h3 (hyx.trans hyy.symm)).trans hyx⟩

/-- A robot seen in the flipped view. If `j = i`, or `j` is seen from `i` by `SeesFatBoundary (r.posAt t) i j`, then the flipped pair `(flipX σ (r.posAt t j), colAt r t j)` belongs to `flipO σ (viewAt r t i)`. -/
theorem mem_vw (i j : Fin k) (σ : ℝ) (h : j = i ∨ SeesFatBoundary (r.posAt t) i j) :
    (flipX σ (r.posAt t j), colAt r t j) ∈ flipO σ (viewAt r t i) := by
  refine Finset.mem_image.2 ⟨(r.posAt t j, colAt r t j), (Bridge.fb_mem_gviewF _ _ _).2 ⟨j, ?_, rfl⟩, rfl⟩
  by_cases hj : j = i
  · exact Or.inl hj
  · exact Or.inr ⟨hj, h.resolve_left hj⟩

/-- Every entry of the flipped view comes from a robot. If `z ∈ flipO σ (viewAt r t i)`, then for some robot `j`, either `j = i` or `j` is seen from `i` by `SeesFatBoundary`, and `z = (flipX σ (r.posAt t j), colAt r t j)`. -/
theorem vw_sees (i : Fin k) (σ : ℝ) {z : P × Col} (hz : z ∈ flipO σ (viewAt r t i)) :
    ∃ j, (j = i ∨ SeesFatBoundary (r.posAt t) i j) ∧ z = (flipX σ (r.posAt t j), colAt r t j) := by
  obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hz
  obtain ⟨j, hj, rfl⟩ := (Bridge.fb_mem_gviewF _ _ _).1 hw
  exact ⟨j, hj.imp id And.right, rfl⟩

/-- Side bookkeeping in a flipped frame. -/
theorem fl_side {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (e C : ℝ) (p : P) :
    σ * e * (flipX σ p 0 - σ * C) = e * (p 0 - C) := by
  rw [flip_apply0]; linear_combination (e * (p 0 - C)) * sq_sigma hσ

/-- The arranged radius is at least `7`. From `hA : ArrInvW r x y t₀ t`, `7 ≤ radAt r x y t`. -/
theorem r7 (hA : ArrInvW r x y t₀ t) : 7 ≤ radAt r x y t := by
  obtain ⟨-, ⟨-, -, -, -, -, h, -⟩, -⟩ := hA.2
  unfold radAt; linarith

/-- A waiting robot is at least `5` below the pivot height. If `hA : ArrInvW r x y t₀ t` and `colAt r t l ∈ waitingCol`, then `r.posAt t l 1 + 5 < lpY r x t₀`. -/
theorem wait5 (hA : ArrInvW r x y t₀ t) {l : Fin k} (h : colAt r t l ∈ waitingCol) :
    r.posAt t l 1 + 5 < lpY r x t₀ := by
  obtain ⟨-, -, -, ⟨h1, h2, -⟩, -⟩ := hA.2
  rcases wait_cases _ h with h | h
  · rcases h1 l h with h' | ⟨h', -⟩ <;> linarith
  · refine (h2 l ?_).1
    rcases h with (h | h) | h
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl h)

/-- An `off`/`mid` colour is a waiting colour: if `c = cOff ∨ c = cMid`, then `c ∈ waitingCol`. -/
theorem om_wait {c : Col} (h : c = cOff ∨ c = cMid) : c ∈ waitingCol := by
  rcases h with rfl | rfl <;> decide
/-- An alignment colour is a waiting colour: if `AlC c ∨ c = cAlign2`, then `c ∈ waitingCol`. -/
theorem al_wait {c : Col} (h : AlC c ∨ c = cAlign2) : c ∈ waitingCol := by
  rcases h with (rfl | rfl) | rfl <;> decide

/-- Without dodgers and expansion: a pivot, a `vertex`, or a waiting robot. -/
theorem cls (hA : ArrInvW r x y t₀ t) (hW : Win r x y t₀ t) (hX : PF r x y t)
    (hD : ∀ l, ¬ Dodger r t l) (l : Fin k) :
    ((l = x ∨ l = y) ∧ r.posAt t l 1 = lpY r x t₀) ∨
      (colAt r t l = cVertex ∧ lpY r x t₀ + 3 ≤ r.posAt t l 1) ∨ colAt r t l ∈ waitingCol := by
  obtain ⟨-, ⟨-, -, hyx, hyy, -⟩, ⟨hrf, -⟩, -⟩ := hA.2
  obtain ⟨hEE, -, -, -, -, -, -, -, -, -, -, -, -, hVH⟩ := hW
  by_cases hl : l = x ∨ l = y
  · left; exact ⟨hl, by rcases hl with rfl | rfl <;> assumption⟩
  · right
    push Not at hl
    have hc : ∀ c : Col, c ∈ restFam → c ∉ mvFam → c ≠ cEmove → c = cVertex ∨ c ∈ waitingCol := by
      decide
    rcases hc _ (hrf l hl.1 hl.2) (fun h => hD l (Or.inl h))
      (fun h => (hEE l h).elim hX.1 hX.2) with h | h
    · exact Or.inl ⟨h, (hVH.1 l (by rw [h]; decide)).1⟩
    · exact Or.inr h

/-- No low robot is higher than a robot of its own secondary line. -/
theorem top_of (hA : ArrInvW r x y t₀ t) (hinv : Inv r t)
    (hE : ∀ l, colAt r t l ∈ pivFam → l = x ∨ l = y) (i : Fin k) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (hT : TwoPiv (flipO σ (viewAt r t i)))
    (hsec : flipX σ (r.posAt t i) 1 = secY (flipO σ (viewAt r t i))) (u : Fin k)
    (hu : r.posAt t u 1 + 2 < lpY r x t₀) : r.posAt t u 1 ≤ r.posAt t i 1 := by
  obtain ⟨-, -, hpY⟩ := vw hA hE i hσ hT
  by_contra hlt
  have hlt := not_le.1 hlt
  have hul : u ≠ i := by rintro rfl; exact lt_irrefl _ hlt
  obtain ⟨f, hfl, hf1, hf2, -, hsee⟩ := sees_up_of_above (r.posAt t) (sep_of_inv r t hinv) i u hul hlt
  have hlow : (flipX σ (r.posAt t f), colAt r t f) ∈ lowS (flipO σ (viewAt r t i)) := by
    refine Finset.mem_filter.2 ⟨mem_vw i f σ (Or.inr hsee), ?_⟩
    show flipX σ (r.posAt t f) 1 < pY (flipO σ (viewAt r t i))
    rw [flip_apply1, hpY]; linarith
  have hle : flipX σ (r.posAt t f) 1 ≤ secY (flipO σ (viewAt r t i)) := by
    unfold secY; rw [dite_eq_left ⟨_, hlow⟩]
    exact Finset.le_sup' (fun x : P × Col => x.1 1) hlow
  rw [← hsec, flip_apply1, flip_apply1] at hle
  linarith

/-- The top of the flipped view on side `σ * e` stays below the pivot height plus radius minus `4`. If `hA : ArrInvW r x y t₀ t`, every pivot-coloured robot at `t` is `x` or `y` (`hE`), `σ = 1 ∨ σ = -1` (`hσ`), the flipped view of `i` has two pivots (`hT`), and side `e` has room (`hL : Low r x y t₀ t e`), then `topY (flipO σ (viewAt r t i)) (σ * e) ≤ lpY r x t₀ + radAt r x y t - 4`. -/
theorem topY_le (hA : ArrInvW r x y t₀ t) (hE : ∀ l, colAt r t l ∈ pivFam → l = x ∨ l = y)
    (i : Fin k) {σ e : ℝ} (hσ : σ = 1 ∨ σ = -1) (hT : TwoPiv (flipO σ (viewAt r t i)))
    (hL : Low r x y t₀ t e) :
    topY (flipO σ (viewAt r t i)) (σ * e) ≤ lpY r x t₀ + radAt r x y t - 4 := by
  obtain ⟨hcx, -, hpY⟩ := vw hA hE i hσ hT
  have hR := r7 hA
  unfold topY
  split_ifs with h
  · refine max_le (by rw [hpY]; linarith) (Finset.sup'_le _ _ fun z hz => ?_)
    obtain ⟨hz1, hz2, hz3, -⟩ := Finset.mem_filter.1 hz
    obtain ⟨j, -, rfl⟩ := vw_sees i σ hz1
    rw [hcx, fl_side hσ] at hz3
    have := hL j hz2 hz3
    show flipX σ (r.posAt t j) 1 ≤ _
    rw [flip_apply1]; linarith
  · rw [hpY]; linarith

/-- The signed horizontal offset of the arc point. For `s = 1 ∨ s = -1`, `s * (arcX O s h - cx O) = Real.sqrt (rad O ^ 2 - (h - pY O) ^ 2)`. -/
theorem arcX_side (O : Finset (P × Col)) {s : ℝ} (hs : s = 1 ∨ s = -1) (h : ℝ) :
    s * (arcX O s h - cx O) = Real.sqrt (rad O ^ 2 - (h - pY O) ^ 2) := by
  unfold arcX; linear_combination Real.sqrt (rad O ^ 2 - (h - pY O) ^ 2) * sq_sigma hs

/-- Side `e` has free space in the flipped view. If `hA : ArrInvW r x y t₀ t`, every pivot-coloured robot at `t` is `x` or `y` (`hE`), `σ` and `e` are each `1 ∨ -1` (`hσ`, `he`), the flipped view of `i` has two pivots (`hT`), and side `e` has room (`hL : Low r x y t₀ t e`), then `FreeS (flipO σ (viewAt r t i)) (σ * e)`. -/
theorem freeS_of (hA : ArrInvW r x y t₀ t) (hE : ∀ l, colAt r t l ∈ pivFam → l = x ∨ l = y)
    (i : Fin k) {σ e : ℝ} (hσ : σ = 1 ∨ σ = -1) (he : e = 1 ∨ e = -1)
    (hT : TwoPiv (flipO σ (viewAt r t i))) (hL : Low r x y t₀ t e) :
    FreeS (flipO σ (viewAt r t i)) (σ * e) := by
  obtain ⟨-, hrad, hpY⟩ := vw hA hE i hσ hT
  have h1 := topY_le hA hE i hσ hT hL
  have h2 := al_topY (flipO σ (viewAt r t i)) (σ * e)
  have hR := r7 hA
  rw [hpY] at h2
  refine ⟨?_, by rw [hrad, hpY]; linarith⟩
  rw [arcX_side _ (al_pm hσ he), hrad, hpY]
  refine Real.le_sqrt_of_sq_le ?_
  generalize topY (flipO σ (viewAt r t i)) (σ * e) = T at *
  nlinarith

/-- A `free` pivot on either side is `free` on the aligned side. If `O` has a pivot of colour `cFree` on side `1` or on side `-1`, then it has one on side `alignSide p O`. -/
theorem als_free (p : P) (O : Finset (P × Col)) (h : PivCol O 1 cFree ∨ PivCol O (-1) cFree) :
    PivCol O (alignSide p O) cFree := by
  unfold alignSide
  split_ifs with h1 h2
  · exact h1.2
  · exact h2
  · exact h.resolve_left h2

/-- A `free` pivot in the flipped view gives a `free` pivot of the run. If `hA : ArrInvW r x y t₀ t`, every pivot-coloured robot at `t` is `x` or `y` (`hE`), `σ = 1 ∨ σ = -1` (`hσ`), the flipped view of `i` has two pivots (`hT`), and `PivCol (flipO σ (viewAt r t i)) a cFree`, then `FS r x y t (σ * a)`. -/
theorem fs_of_pivCol (hA : ArrInvW r x y t₀ t) (hE : ∀ l, colAt r t l ∈ pivFam → l = x ∨ l = y)
    (i : Fin k) {σ a : ℝ} (hσ : σ = 1 ∨ σ = -1) (hT : TwoPiv (flipO σ (viewAt r t i)))
    (h : PivCol (flipO σ (viewAt r t i)) a cFree) : FS r x y t (σ * a) := by
  obtain ⟨hcx, -, -⟩ := vw hA hE i hσ hT
  obtain ⟨z, hz, hz1, hz2⟩ := h
  obtain ⟨j, -, rfl⟩ := vw_sees i σ (Finset.mem_filter.1 hz).1
  refine ⟨j, hE j (Finset.mem_filter.1 hz).2, hz2, ?_⟩
  rw [hcx] at hz1
  have := fl_side hσ (σ * a) (cxAt r x y t) (r.posAt t j)
  rw [← this, ← mul_assoc, sq_sigma hσ, one_mul]; exact hz1

theorem pivCol_of_fs (hA : ArrInvW r x y t₀ t) (hE : ∀ l, colAt r t l ∈ pivFam → l = x ∨ l = y)
    (i : Fin k) {σ e : ℝ} (hσ : σ = 1 ∨ σ = -1) (hT : TwoPiv (flipO σ (viewAt r t i)))
    (h : FS r x y t e) : PivCol (flipO σ (viewAt r t i)) (σ * e) cFree := by
  obtain ⟨hcx, -, -⟩ := vw hA hE i hσ hT
  obtain ⟨p, hp, hc, hs⟩ := h
  obtain ⟨h1, h2⟩ := two_both r t i x y σ hE hT
  refine ⟨(flipX σ (r.posAt t p), colAt r t p), by rcases hp with rfl | rfl <;> assumption, ?_, hc⟩
  show 0 < σ * e * (flipX σ (r.posAt t p) 0 - cx (flipO σ (viewAt r t i)))
  rw [hcx, fl_side hσ]; exact hs

theorem hwin_mem (hA : ArrInvW r x y t₀ t) (hE : ∀ l, colAt r t l ∈ pivFam → l = x ∨ l = y)
    (i : Fin k) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (hT : TwoPiv (flipO σ (viewAt r t i))) {s : ℝ}
    (hs : s = 1 ∨ s = -1) (f : Fin k) :
    ((flipX σ (r.posAt t f), colAt r t f) ∈ hwin (flipO σ (viewAt r t i)) (σ * s)) ↔
      (flipX σ (r.posAt t f), colAt r t f) ∈ onSec (flipO σ (viewAt r t i)) ∧
        0 < s * (r.posAt t f 0 - cxAt r x y t) ∧ s * (r.posAt t f 0 - cxAt r x y t) < radAt r x y t := by
  obtain ⟨hcx, hrad, -⟩ := vw hA hE i hσ hT
  have hpv := al_pivX (flipO σ (viewAt r t i)) (al_pm hσ hs)
  have e1 := fl_side hσ s (cxAt r x y t) (r.posAt t f)
  rw [← hcx] at e1
  unfold hwin
  rw [Finset.mem_filter]
  refine and_congr Iff.rfl (and_congr ?_ ?_)
  · show 0 < σ * s * (flipX σ (r.posAt t f) 0 - _) ↔ _
    rw [e1]
  · show σ * s * (flipX σ (r.posAt t f) 0 - _) < 0 ↔ _
    rw [← e1, ← hrad, ← hpv]
    constructor <;> intro h <;> linarith

/-- One-dimensional transfer from the nearest line mate `b` towards `c` to `c`. -/
theorem oned {a b c δ R e : ℝ} (hδ : δ = 1 ∨ δ = -1) (he : e = 1 ∨ e = -1) (h1 : 0 < δ * (b - a))
    (h2 : δ * (b - a) ≤ δ * (c - a)) (L : ℝ → Prop)
    (v1 : ∀ s : ℝ, (s = 1 ∨ s = -1) → L s → ¬ (0 < s * b ∧ s * b < R))
    (v2 : a = 0 ∨ (b ≠ 0 ∧ (∀ s : ℝ, (s = 1 ∨ s = -1) → 0 < s * a → 0 < s * b → s * a ≤ s * b) ∧
      (0 < e * a ∨ ¬ 0 < e * b))) :
    (∀ s : ℝ, (s = 1 ∨ s = -1) → L s → ¬ (0 < s * c ∧ s * c < R)) ∧
    (a = 0 ∨ (c ≠ 0 ∧ (∀ s : ℝ, (s = 1 ∨ s = -1) → 0 < s * a → 0 < s * c → s * a ≤ s * c) ∧
      (0 < e * a ∨ ¬ 0 < e * c))) := by
  have hb : 0 < δ * b := by
    rcases v2 with h | ⟨h0, h, -⟩
    · rw [h, sub_zero] at h1; exact h1
    · by_contra hn
      have hn := not_lt.1 hn
      have h3 := h (-δ) (by rcases hδ with rfl | rfl <;> norm_num) (by linarith) (by
        rcases hδ with rfl | rfl
        · have := lt_of_le_of_ne (by linarith : b ≤ 0) h0; linarith
        · have := lt_of_le_of_ne (by linarith : 0 ≤ b) (Ne.symm h0); linarith)
      linarith
  have hc : δ * b ≤ δ * c := by linarith
  have hs : ∀ s : ℝ, (s = 1 ∨ s = -1) → 0 < s * c → s = δ := by
    intro s hs h
    rcases hs with rfl | rfl <;> rcases hδ with rfl | rfl <;> first | rfl | (exfalso; linarith)
  refine ⟨fun s hs' hL ⟨g1, g2⟩ => ?_, ?_⟩
  · obtain rfl := hs s hs' g1
    exact v1 s hs' hL ⟨hb, by linarith⟩
  · rcases v2 with h | ⟨-, -, h⟩
    · exact Or.inl h
    · refine Or.inr ⟨fun h' => ?_, fun s hs' _ g2 => ?_, ?_⟩
      · rw [h', mul_zero] at hc; linarith
      · obtain rfl := hs s hs' g2; linarith
      · rcases h with h | h
        · exact Or.inl h
        · right; intro g
          obtain rfl := hs e he g
          exact h hb

/-- **What a selecting alignment *Look* shows.** -/
structure SelF (r : Stmts.Run bhagatProg k inst) (x y : Fin k) (t₀ t : ℕ) (i : Fin k) (e : ℝ)
    (c : Col) (z : P) : Prop where
  he : e = 1 ∨ e = -1
  fs : FS r x y t e
  land : LandOK (r.posAt t i) (cxAt r x y t) e c z
  s4 : r.posAt t i 0 = cxAt r x y t ∨ 0 < e * (r.posAt t i 0 - cxAt r x y t) ∨
    (0 < -e * (r.posAt t i 0 - cxAt r x y t) ∧ ¬ FS r x y t (-e))
  nd : ∀ l, ¬ Dodger r t l
  pf : PF r x y t
  low : Low r x y t₀ t e
  top : ∀ u, colAt r t u ∈ waitingCol → r.posAt t u 1 ≤ r.posAt t i 1
  s0 : ∀ s : ℝ, (s = 1 ∨ s = -1) → Low r x y t₀ t s →
    ¬ (0 < s * (r.posAt t i 0 - cxAt r x y t) ∧ s * (r.posAt t i 0 - cxAt r x y t) < radAt r x y t)
  s1 : ∀ o, o ≠ i → r.posAt t o 1 = r.posAt t i 1 → ∀ s : ℝ, (s = 1 ∨ s = -1) →
    Low r x y t₀ t s → ¬ (0 < s * (r.posAt t o 0 - cxAt r x y t) ∧
      s * (r.posAt t o 0 - cxAt r x y t) < radAt r x y t)
  s2 : ∀ o, o ≠ i → r.posAt t o 1 = r.posAt t i 1 → r.posAt t i 0 - cxAt r x y t = 0 ∨
    (r.posAt t o 0 - cxAt r x y t ≠ 0 ∧ (∀ s : ℝ, (s = 1 ∨ s = -1) →
      0 < s * (r.posAt t i 0 - cxAt r x y t) → 0 < s * (r.posAt t o 0 - cxAt r x y t) →
      s * (r.posAt t i 0 - cxAt r x y t) ≤ s * (r.posAt t o 0 - cxAt r x y t)) ∧
      (0 < e * (r.posAt t i 0 - cxAt r x y t) ∨ ¬ 0 < e * (r.posAt t o 0 - cxAt r x y t)))

theorem fs_free (hF : FreeInv r x y t₀ t) {e : ℝ} (he : e = 1 ∨ e = -1) (h : FS r x y t e) :
    (∀ l, ¬ Dodger r t l) ∧ PF r x y t ∧ Low r x y t₀ t e := by
  obtain ⟨p, hp, hc, hs⟩ := h
  obtain ⟨h1, h2, h3⟩ := hF p hp (Or.inl hc)
  refine ⟨h1, h2, fun v hv hvs => h3 v hv ?_⟩
  have := mul_pos hvs hs
  have hee := sq_sigma he
  have e5 : e * (r.posAt t v 0 - cxAt r x y t) * (e * (r.posAt t p 0 - cxAt r x y t)) =
    (e * e) * ((r.posAt t v 0 - cxAt r x y t) * (r.posAt t p 0 - cxAt r x y t)) := by ring
  rw [e5, hee, one_mul] at this; exact this

/-- The colour of a selected aligner against its landing side. -/
theorem al_colour (p : P) (c : Col) (O : Finset (P × Col)) (hc : c = cOff ∨ c = cMid)
    (h : AlC (bRule p c O).1) :
    ((bRule p c O).1 = cAlign1o ↔ sgn (upDest p O (alignSide p O) 3 0 - cx O) = - alignSide p O) := by
  have hn : ¬ AlC c := by rcases hc with rfl | rfl <;> unfold AlC <;> decide
  have hne : cAlign1 ≠ cAlign1o := by decide
  have hmv : ¬ AlC cMv1 := by unfold AlC; decide
  have hsel : ¬ AlC (selectRule p c O).1 := fun h' => al_select p c O hc (by
    rcases h' with h' | h' <;> rw [h'] <;> decide)
  rw [al_bOff p c O hc] at h ⊢
  unfold offRule at h ⊢
  split_ifs at h ⊢ with g
  · unfold interRule at h ⊢
    split_ifs at h ⊢ with g1 g2 g3 g4 g5
    all_goals first
      | exact absurd h hn
      | exact absurd h hmv
      | exact ⟨fun _ => g5, fun _ => rfl⟩
      | exact ⟨fun h' => absurd h' hne, fun h' => absurd h' g5⟩
  · exact absurd h hsel

/-- **Field `s0` of `SelF`**, from the view alone: a robot selected by `AlignSel` is not in the half window
of a side with free space. -/
theorem selR_s0 (hA : ArrInvW r x y t₀ t) (hE : ∀ l, colAt r t l ∈ pivFam → l = x ∨ l = y) (i : Fin k)
    {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (hT : TwoPiv (flipO σ (viewAt r t i)))
    (hS : AlignSel (flipX σ (r.posAt t i)) (flipO σ (viewAt r t i))) {s : ℝ} (hs : s = 1 ∨ s = -1)
    (hL : Low r x y t₀ t s) :
    ¬ (0 < s * (r.posAt t i 0 - cxAt r x y t) ∧
      s * (r.posAt t i 0 - cxAt r x y t) < radAt r x y t) := by
  rintro ⟨h0, h1⟩
  obtain ⟨hcx, hrad, -⟩ := vw hA hE i hσ hT
  have hsg : sgn (flipX σ (r.posAt t i) 0 - cx (flipO σ (viewAt r t i))) = σ * s := by
    rw [hcx, flip_apply0]; exact al_sgn hσ hs h0
  refine hS.2.2.2.1 ⟨?_, ?_⟩ <;> rw [hsg]
  · have e1 := al_pivX (flipO σ (viewAt r t i)) (al_pm hσ hs)
    have e2 := fl_side hσ s (cxAt r x y t) (r.posAt t i)
    rw [← hcx] at e2
    rw [hrad] at e1
    linarith
  · exact freeS_of hA hE i hσ hs hT hL


end

section

variable {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst} {x y : Fin k} {t₀ t : ℕ}

/-- **What a selecting dodge *Look* shows.** -/
theorem mv1F (hA : ArrInvW r x y t₀ t) (hinv : Inv r t)
    (hE : ∀ l, colAt r t l ∈ pivFam → l = x ∨ l = y) (i : Fin k) (hom : Om r t i) (z : P)
    (hf : Fresh r t i cMv1 z) :
    (colAt r t x = cPivot ∧ colAt r t y = cPivot) ∧
    (∀ u, colAt r t u ∈ waitingCol → r.posAt t u 1 ≤ r.posAt t i 1) ∧
    ∃ e : ℝ, (e = 1 ∨ e = -1) ∧ 0 < e * (r.posAt t i 0 - cxAt r x y t) ∧
      e * (r.posAt t i 0 - cxAt r x y t) < radAt r x y t ∧ z 1 = r.posAt t i 1 + 3 ∧
      0 ≤ e * (z 0 - r.posAt t i 0) ∧ e * (z 0 - r.posAt t i 0) < 5 / 4 := by
  obtain ⟨σ, hσ, hc, hz⟩ := hf
  have hc' : (bRule (flipX σ (r.posAt t i)) (colAt r t i) (flipO σ (viewAt r t i))).1 = cMv1 := hc.symm
  have hz' : z = flipX σ (bRule (flipX σ (r.posAt t i)) (colAt r t i) (flipO σ (viewAt r t i))).2 := hz
  obtain ⟨hT, hlow, hsec, hsel⟩ := al_off _ _ _ hom (by rw [hc']; decide)
  have hlt := (look_mv1 hA hinv hE i hom σ hσ hc.symm).2
  obtain ⟨hcx, hrad, hpY⟩ := vw hA hE i hσ hT
  refine ⟨fresh_mv1 r t x y hE i hom σ hc.symm, fun u hu =>
    top_of hA hinv hE i hσ hT hsec u (by linarith [wait5 hA hu]), ?_⟩
  obtain ⟨hDS, hb⟩ : DodgeSel (flipX σ (r.posAt t i)) (flipO σ (viewAt r t i)) ∧
      (bRule (flipX σ (r.posAt t i)) (colAt r t i) (flipO σ (viewAt r t i))).2 =
        upDest' (flipX σ (r.posAt t i)) (flipO σ (viewAt r t i))
          (sgn (flipX σ (r.posAt t i) 0 - cx (flipO σ (viewAt r t i)))) 3 := by
    rcases hsel with ⟨h1, h⟩ | ⟨-, -, h | h⟩
    · exact ⟨h1, by rw [h]⟩
    · rw [h] at hc'; dsimp only at hc'; exact absurd hc' (by decide)
    · rw [h] at hc'; dsimp only at hc'; exact absurd hc' (by decide)
  have e0 : flipX σ (r.posAt t i) 0 - cx (flipO σ (viewAt r t i)) =
      σ * (r.posAt t i 0 - cxAt r x y t) := by rw [hcx, flip_apply0]; ring
  have hi0 : r.posAt t i 0 ≠ cxAt r x y t := by
    intro h; apply hDS.1; rw [e0, h, sub_self, mul_zero]; unfold sgn; simp
  obtain ⟨e, he, hpos⟩ := al_side hi0
  have hsg : sgn (flipX σ (r.posAt t i) 0 - cx (flipO σ (viewAt r t i))) = σ * e := by
    rw [e0, mul_sub]; exact al_sgn hσ he hpos
  rw [hsg] at hb
  obtain ⟨u1, u2⟩ := UpAngleFeas.upDest'_shift (flipX σ (r.posAt t i)) (flipO σ (viewAt r t i))
    (al_pm hσ he)
  have ez : e * (z 0 - r.posAt t i 0) = σ * e * (upDest' (flipX σ (r.posAt t i))
      (flipO σ (viewAt r t i)) (σ * e) 3 0 - flipX σ (r.posAt t i) 0) := by
    rw [hz', hb, flip_apply0, flip_apply0]; linear_combination (e * r.posAt t i 0) * sq_sigma hσ
  refine ⟨e, he, hpos, by rw [← al_abs he hpos]; exact hlt, ?_, by rw [ez]; exact u1,
    by rw [ez]; exact u2⟩
  rw [hz', hb, flip_apply1, UpAngleFeas.upDest'_y _ _ _ (by norm_num), flip_apply1]

/-- **The next leg of a dodging robot** of side `e`. -/
theorem mvF (hA : ArrInvW r x y t₀ t) (hW : Win r x y t₀ t)
    (hE : ∀ l, colAt r t l ∈ pivFam → l = x ∨ l = y) (i : Fin k) {e : ℝ} (he : e = 1 ∨ e = -1)
    (hmv : colAt r t i ∈ mvFam) (hpos : 0 < e * (r.posAt t i 0 - cxAt r x y t))
    (hcd : CD (cxAt r x y t) (radAt r x y t) (lpY r x t₀) e (colAt r t i) (r.posAt t i))
    (c : Col) (z : P) (hf : Fresh r t i c z) (hcm : c ∈ mvFam) :
    CD (cxAt r x y t) (radAt r x y t) (lpY r x t₀) e c z := by
  obtain ⟨σ, hσ, hc, hz⟩ := hf
  have hc' : c = (bRule (flipX σ (r.posAt t i)) (colAt r t i) (flipO σ (viewAt r t i))).1 := hc
  have hz' : z = flipX σ (bRule (flipX σ (r.posAt t i)) (colAt r t i) (flipO σ (viewAt r t i))).2 := hz
  have hstay : bRule (flipX σ (r.posAt t i)) (colAt r t i) (flipO σ (viewAt r t i)) =
      (colAt r t i, flipX σ (r.posAt t i)) → CD (cxAt r x y t) (radAt r x y t) (lpY r x t₀) e c z := by
    intro h
    rw [hc', hz', h]; dsimp only
    rw [Bridge.fb_flip_flip hσ]; exact hcd
  have hL : Low r x y t₀ t e := by
    obtain ⟨-, -, -, hDE, -⟩ := hW
    obtain ⟨e', he', h1, -, h3⟩ := hDE i hmv
    have : e = e' := by
      rcases he with rfl | rfl <;> rcases he' with rfl | rfl <;> first | rfl | (exfalso; linarith)
    rw [this]; exact h3
  have hR := r7 hA
  have hss := sq_sigma hσ
  have key : TwoPiv (flipO σ (viewAt r t i)) →
      cx (flipO σ (viewAt r t i)) = σ * cxAt r x y t ∧
      rad (flipO σ (viewAt r t i)) = radAt r x y t ∧ pY (flipO σ (viewAt r t i)) = lpY r x t₀ ∧
      sgn (flipX σ (r.posAt t i) 0 - cx (flipO σ (viewAt r t i))) = σ * e ∧
      lpY r x t₀ ≤ topY (flipO σ (viewAt r t i)) (σ * e) ∧
      topY (flipO σ (viewAt r t i)) (σ * e) ≤ lpY r x t₀ + radAt r x y t - 4 := by
    intro hT
    obtain ⟨h1, h2, h3⟩ := vw hA hE i hσ hT
    have h4 := al_topY (flipO σ (viewAt r t i)) (σ * e)
    rw [h3] at h4
    refine ⟨h1, h2, h3, ?_, h4, topY_le hA hE i hσ hT hL⟩
    rw [h1, flip_apply0]; exact al_sgn hσ he hpos
  have h4 : ∀ c : Col, c ∈ mvFam → c = cMv1 ∨ c = cMv2 ∨ c = cMv3 ∨ c = cMv4 := by decide
  have hee := sq_sigma he
  rcases h4 _ hmv with g | g | g | g <;> rw [g] at hstay hc' hz'
  · rcases al_mv1 (flipX σ (r.posAt t i)) (flipO σ (viewAt r t i)) with ⟨hT, h⟩ | h
    · obtain ⟨k1, k2, k3, k4, -, -⟩ := key hT
      rw [h] at hc' hz'
      have z0 : e * (z 0 - cxAt r x y t) = 3 := by
        rw [hz']; dsimp only; rw [flip_apply0, al_v0, k1, flip_apply0, ← flip_apply0 σ (r.posAt t i), ← k1, k4, k1]
        linear_combination (e * cxAt r x y t + 3 * (e * e)) * hss + 3 * hee
      have z1 : z 1 = lpY r x t₀ + 1 := by
        rw [hz']; dsimp only; rw [flip_apply1, al_v1, k3]
      dsimp only at hc'
      rw [hc']
      refine ⟨fun _ _ => ?_, fun h => absurd h (by decide)⟩
      rw [z0, z1]; refine ⟨by norm_num, by linarith, by nlinarith⟩
    · exact hstay h
  · rcases al_mv2 (flipX σ (r.posAt t i)) (flipO σ (viewAt r t i)) with ⟨hT, h⟩ | h
    · obtain ⟨k1, k2, k3, k4, k5, k6⟩ := key hT
      rw [h] at hc' hz'
      dsimp only at hc'
      rw [hc']
      refine ⟨fun h => absurd rfl h, fun _ => ?_⟩
      have ha := arcX_side (flipO σ (viewAt r t i)) (al_pm hσ he)
        (h3Y (flipO σ (viewAt r t i)) (σ * e))
      have g1 : lpY r x t₀ ≤ h3Y (flipO σ (viewAt r t i)) (σ * e) := k5.trans (le_max_left _ _)
      have g2 : h3Y (flipO σ (viewAt r t i)) (σ * e) ≤ lpY r x t₀ + radAt r x y t - 4 :=
        max_le k6 (by rw [k3]; linarith)
      have hsq : 6 ≤ Real.sqrt (rad (flipO σ (viewAt r t i)) ^ 2 -
          (h3Y (flipO σ (viewAt r t i)) (σ * e) - pY (flipO σ (viewAt r t i))) ^ 2) := by
        refine Real.le_sqrt_of_sq_le ?_
        rw [k2, k3]
        generalize h3Y (flipO σ (viewAt r t i)) (σ * e) = T at *
        nlinarith
      have z0 : 2 * (e * (z 0 - cxAt r x y t)) = Real.sqrt (rad (flipO σ (viewAt r t i)) ^ 2 -
          (h3Y (flipO σ (viewAt r t i)) (σ * e) - pY (flipO σ (viewAt r t i))) ^ 2) := by
        rw [← ha, hz']; dsimp only; rw [flip_apply0, al_v0, k4, k1]
        linear_combination (2 * e * cxAt r x y t) * hss
      linarith
    · exact hstay h
  · rcases al_mv3 (flipX σ (r.posAt t i)) (flipO σ (viewAt r t i)) with ⟨hT, h⟩ | h
    · obtain ⟨k1, k2, k3, k4, k5, k6⟩ := key hT
      rw [h] at hc' hz'
      dsimp only at hc'
      rw [hc']
      refine ⟨fun _ h => absurd rfl h, fun _ => ?_⟩
      have ha := arcX_side (flipO σ (viewAt r t i)) (al_pm hσ he)
        (topY (flipO σ (viewAt r t i)) (σ * e) + 3)
      have hsq : 3 ≤ Real.sqrt (rad (flipO σ (viewAt r t i)) ^ 2 -
          (topY (flipO σ (viewAt r t i)) (σ * e) + 3 - pY (flipO σ (viewAt r t i))) ^ 2) := by
        refine Real.le_sqrt_of_sq_le ?_
        rw [k2, k3]
        generalize topY (flipO σ (viewAt r t i)) (σ * e) = T at *
        nlinarith
      have z0 : e * (z 0 - cxAt r x y t) = Real.sqrt (rad (flipO σ (viewAt r t i)) ^ 2 -
          (topY (flipO σ (viewAt r t i)) (σ * e) + 3 - pY (flipO σ (viewAt r t i))) ^ 2) := by
        rw [← ha, hz']; dsimp only; rw [flip_apply0, al_v0, k4, k1]
        linear_combination (e * cxAt r x y t) * hss
      linarith
    · exact hstay h
  · rw [al_mv4] at hc'; dsimp only at hc'; rw [hc'] at hcm; exact absurd hcm (by decide)

/-- **The horizontal leg of an aligner** standing at its landing point for the side `e`. -/
theorem alF (hA : ArrInvW r x y t₀ t) (hE : ∀ l, colAt r t l ∈ pivFam → l = x ∨ l = y) (i : Fin k)
    (hal : AlC (colAt r t i)) {Q : P} {e : ℝ} (he : e = 1 ∨ e = -1)
    (hland : LandOK Q (cxAt r x y t) e (colAt r t i) (r.posAt t i)) (z : P)
    (hf : Fresh r t i cAlign2 z) :
    ∃ e' : ℝ, (e' = 1 ∨ e' = -1) ∧ 2 * (e' * (z 0 - cxAt r x y t)) = radAt r x y t ∧
      z 1 = r.posAt t i 1 ∧ (r.posAt t i 0 ≠ cxAt r x y t → e' = e) ∧
      (r.posAt t i 0 = cxAt r x y t → FS r x y t e → FS r x y t e') := by
  obtain ⟨σ, hσ, hc, hz⟩ := hf
  have hc' : cAlign2 = (bRule (flipX σ (r.posAt t i)) (colAt r t i) (flipO σ (viewAt r t i))).1 := hc
  have hz' : z = flipX σ (bRule (flipX σ (r.posAt t i)) (colAt r t i) (flipO σ (viewAt r t i))).2 := hz
  have hne : colAt r t i ≠ cAlign2 := by rcases hal with h | h <;> rw [h] <;> decide
  rcases out_al (flipX σ (r.posAt t i)) (colAt r t i) hal (flipO σ (viewAt r t i)) with ⟨hT, h⟩ | h
  swap
  · rw [h] at hc'; exact absurd hc'.symm hne
  rw [h] at hz'
  obtain ⟨hcx, hrad, hpY⟩ := vw hA hE i hσ hT
  have hss := sq_sigma hσ
  have e0 : flipX σ (r.posAt t i) 0 - cx (flipO σ (viewAt r t i)) =
      σ * (r.posAt t i 0 - cxAt r x y t) := by rw [hcx, flip_apply0]; ring
  -- the target for a side `σ * e'`
  have hgen : ∀ e' : ℝ, (e' = 1 ∨ e' = -1) →
      alignTgt (flipX σ (r.posAt t i)) (colAt r t i) (flipO σ (viewAt r t i)) = σ * e' →
      2 * (e' * (z 0 - cxAt r x y t)) = radAt r x y t ∧ z 1 = r.posAt t i 1 := by
    intro e' he' ha
    have hp := al_pivX (flipO σ (viewAt r t i)) (al_pm hσ he')
    constructor
    · rw [← hrad, ← hp, hz']; dsimp only; rw [flip_apply0, al_v0, ha, hcx]
      linear_combination (2 * e' * cxAt r x y t) * hss
    · rw [hz']; dsimp only; rw [flip_apply1, al_v1, flip_apply1]
  by_cases hi0 : r.posAt t i 0 = cxAt r x y t
  · have hs0 : sgn (flipX σ (r.posAt t i) 0 - cx (flipO σ (viewAt r t i))) = 0 := by
      rw [e0, hi0, sub_self, mul_zero]; unfold sgn; simp
    have ha : alignTgt (flipX σ (r.posAt t i)) (colAt r t i) (flipO σ (viewAt r t i)) =
        alignSide (flipX σ (r.posAt t i)) (flipO σ (viewAt r t i)) := by
      unfold alignTgt; rw [ite_eq_left hs0]
    have ha1 := al_align_pm (flipX σ (r.posAt t i)) (flipO σ (viewAt r t i))
    obtain ⟨g1, g2⟩ := hgen (σ * alignSide (flipX σ (r.posAt t i)) (flipO σ (viewAt r t i)))
      (al_pm hσ ha1) (by rw [ha, ← mul_assoc, hss, one_mul])
    refine ⟨_, al_pm hσ ha1, g1, g2, fun h => absurd hi0 h, fun _ hfs => ?_⟩
    refine fs_of_pivCol hA hE i hσ hT (als_free _ _ ?_)
    have := pivCol_of_fs hA hE i hσ hT hfs
    rcases al_pm hσ he with h | h <;> rw [h] at this
    · exact Or.inl this
    · exact Or.inr this
  · have hs : alignTgt (flipX σ (r.posAt t i)) (colAt r t i) (flipO σ (viewAt r t i)) = σ * e := by
      unfold alignTgt
      rcases hland.2.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hsg : sgn (flipX σ (r.posAt t i) 0 - cx (flipO σ (viewAt r t i))) = σ * e := by
          rw [e0, mul_sub]; exact al_sgn hσ he (h2.resolve_left hi0)
        rw [hsg, h1, ite_eq_right (by rcases al_pm hσ he with h | h <;> rw [h] <;> norm_num),
          ite_eq_right (by decide)]
      · have hsg : sgn (flipX σ (r.posAt t i) 0 - cx (flipO σ (viewAt r t i))) = σ * -e := by
          rw [e0, mul_sub]; exact al_sgn hσ (by rcases he with rfl | rfl <;> norm_num) h2
        rw [hsg, h1, ite_eq_right (by rcases al_pm hσ he with h | h <;> rw [mul_neg, h] <;> norm_num),
          ite_eq_left rfl]
        ring
    obtain ⟨g1, g2⟩ := hgen e he hs
    exact ⟨e, he, g1, g2, fun _ => rfl, fun h => absurd h hi0⟩

theorem pivs_pair (O : Finset (P × Col)) (A B : P × Col) (hAB : pivs O = {A, B})
    (hne : A.1 0 ≠ B.1 0) (hY : A.1 1 = B.1 1) : TwoPiv O := by
  have hn : (pivs O).Nonempty := by rw [hAB]; simp
  have hall : ∀ z ∈ pivs O, z.1 1 = A.1 1 := by
    intro z hz; rw [hAB] at hz
    rcases Finset.mem_insert.1 hz with rfl | hz
    · rfl
    · rw [Finset.mem_singleton.1 hz]; exact hY.symm
  refine ⟨?_, ?_⟩
  · rw [hAB]; exact Finset.card_pair (fun h => hne (by rw [h]))
  · unfold pyMin pY
    rw [dite_eq_left hn, dite_eq_left hn]
    obtain ⟨u, hu, hu'⟩ := Finset.exists_mem_eq_inf' hn (fun z : P × Col => z.1 1)
    obtain ⟨v, hv, hv'⟩ := Finset.exists_mem_eq_sup' hn (fun z : P × Col => z.1 1)
    rw [hu', hv', hall u hu, hall v hv]

/-- **What the *Look* of a `free` pivot shows when its output is not `free`.** -/
theorem pivF (hA : ArrInvW r x y t₀ t) (hW : Win r x y t₀ t) (hinv : Inv r t)
    (hE : ∀ l, colAt r t l ∈ pivFam → l = x ∨ l = y) (hF : FreeInv r x y t₀ t) (p : Fin k)
    (hp : p = x ∨ p = y) (hcp : colAt r t p = cFree) (c : Col) (z : P) (hf : Fresh r t p c z)
    (hc : c ≠ cFree) :
    (∀ w, colAt r t w ∉ waitingCol) ∨ ∃ (u : Fin k) (e : ℝ), Om r t u ∧ (e = 1 ∨ e = -1) ∧
      Low r x y t₀ t e ∧ 0 < e * (r.posAt t u 0 - cxAt r x y t) ∧
      e * (r.posAt t u 0 - cxAt r x y t) < radAt r x y t ∧
      ∀ w, colAt r t w ∈ waitingCol → r.posAt t w 1 ≤ r.posAt t u 1 ∧
        (r.posAt t w 1 = r.posAt t u 1 → Om r t w) := by
  by_cases hw : ∀ w, colAt r t w ∉ waitingCol
  · exact Or.inl hw
  right
  push Not at hw
  obtain ⟨w0, hw0⟩ := hw
  obtain ⟨σ, hσ, hc1, -⟩ := hf
  have hc1' : c = (bRule (flipX σ (r.posAt t p)) (colAt r t p) (flipO σ (viewAt r t p))).1 := hc1
  obtain ⟨hnd, hpf, hlowp⟩ := hF p hp (Or.inl hcp)
  have hsep := sep_of_inv r t hinv
  have hR := r7 hA
  obtain ⟨-, ⟨hpx, hpy, hyx, hyy, -, hgap, -, -⟩, ⟨-, -, -, hS⟩, -⟩ := id hA.2
  have hwc : ∀ c : Col, c ∈ pivFam → c ∉ expFam → c = cPivot ∨ c = cPrefree ∨ c = cFree := by decide
  have hon := hS (hwc _ hpx hpf.1) (hwc _ hpy hpf.2)
  have hpos1 : ∀ q, q = x ∨ q = y → r.posAt t q 1 = lpY r x t₀ := by
    rintro q (rfl | rfl) <;> assumption
  have hne0 : r.posAt t x 0 ≠ r.posAt t y 0 := by
    intro h; rw [h, sub_self, abs_zero] at hgap; linarith
  have hcl := cls hA hW hpf hnd
  -- the pivots see each other
  have hpd : ∀ q, q = x ∨ q = y →
      dist (r.posAt t q) !₂[cxAt r x y t, lpY r x t₀] = radAt r x y t := by
    intro q hq
    have hsq := pc_dist_sq (r.posAt t q) !₂[cxAt r x y t, lpY r x t₀]
    have h2 : (r.posAt t q 0 - cxAt r x y t) ^ 2 = radAt r x y t ^ 2 := by
      unfold cxAt radAt; rw [div_pow, sq_abs]; rcases hq with rfl | rfl <;> ring
    rw [al_v0, al_v1, hpos1 q hq, h2] at hsq
    have h3 : (0 : ℝ) ≤ dist (r.posAt t q) !₂[cxAt r x y t, lpY r x t₀] := dist_nonneg
    nlinarith
  have hsees : ∀ q, q = x ∨ q = y → q = p ∨ SeesFatBoundary (r.posAt t) p q := by
    intro q hq
    by_cases hqp : q = p
    · exact Or.inl hqp
    refine Or.inr (chord_sees (r.posAt t) !₂[cxAt r x y t, lpY r x t₀] (radAt r x y t) hsep p q
      (Ne.symm hqp) (by linarith) ⟨hpd p hp, by rw [al_v1, hpos1 p hp]⟩
      ⟨hpd q hq, by rw [al_v1, hpos1 q hq]⟩ fun l _ _ => ?_)
    rcases hcl l with ⟨h, -⟩ | ⟨h, -⟩ | h
    · exact Or.inl (hpd l h)
    · exact Or.inl (hon l h)
    · right; rw [al_v1]; linarith [wait5 hA h]
  have hT : TwoPiv (flipO σ (viewAt r t p)) := by
    refine pivs_pair _ (flipX σ (r.posAt t x), colAt r t x) (flipX σ (r.posAt t y), colAt r t y) ?_ ?_ ?_
    · ext w
      constructor
      · intro hw
        obtain ⟨hw1, hw2⟩ := Finset.mem_filter.1 hw
        obtain ⟨j, -, rfl⟩ := vw_sees p σ hw1
        rcases hE j hw2 with h | h <;> rw [h] <;> simp
      · intro hw
        rcases Finset.mem_insert.1 hw with h | h
        · rw [h]; exact Finset.mem_filter.2 ⟨mem_vw p x σ (hsees x (Or.inl rfl)), hpx⟩
        · rw [Finset.mem_singleton.1 h]
          exact Finset.mem_filter.2 ⟨mem_vw p y σ (hsees y (Or.inr rfl)), hpy⟩
    · show flipX σ (r.posAt t x) 0 ≠ flipX σ (r.posAt t y) 0
      rw [flip_apply0, flip_apply0]
      intro h; apply hne0
      rcases hσ with rfl | rfl <;> linarith
    · show flipX σ (r.posAt t x) 1 = flipX σ (r.posAt t y) 1
      rw [flip_apply1, flip_apply1, hyx, hyy]
  obtain ⟨hcx, hrad, hpY⟩ := vw hA hE p hσ hT
  -- the highest waiting line
  obtain ⟨u0, hu0, humax⟩ := Finset.exists_max_image
    (Finset.univ.filter (fun m => colAt r t m ∈ waitingCol)) (fun m => r.posAt t m 1)
    ⟨w0, by simp [hw0]⟩
  have hu0w : colAt r t u0 ∈ waitingCol := (Finset.mem_filter.1 hu0).2
  have hmax : ∀ m, colAt r t m ∈ waitingCol → r.posAt t m 1 ≤ r.posAt t u0 1 := fun m hm =>
    humax m (by simp [hm])
  have hseeT : ∀ m, colAt r t m ∈ waitingCol → r.posAt t m 1 = r.posAt t u0 1 →
      SeesFatBoundary (r.posAt t) p m := by
    intro m hm hmy
    refine top_sees (r.posAt t) hsep p m _ (cxAt r x y t) (hpos1 p hp)
      (by linarith [wait5 hA hm]) fun l _ _ => ?_
    rcases hcl l with ⟨-, h⟩ | ⟨-, h⟩ | h
    · exact Or.inl h.ge
    · exact Or.inl (by linarith)
    · exact Or.inr (Or.inl (by rw [hmy]; exact hmax l h))
  have hlowS : ∀ m, colAt r t m ∈ waitingCol → r.posAt t m 1 = r.posAt t u0 1 →
      (flipX σ (r.posAt t m), colAt r t m) ∈ lowS (flipO σ (viewAt r t p)) := by
    intro m hm hmy
    refine Finset.mem_filter.2 ⟨mem_vw p m σ (Or.inr (hseeT m hm hmy)), ?_⟩
    show flipX σ (r.posAt t m) 1 < _
    rw [flip_apply1, hpY]; linarith [wait5 hA hm]
  have hlowinv : ∀ m, (flipX σ (r.posAt t m), colAt r t m) ∈ lowS (flipO σ (viewAt r t p)) →
      colAt r t m ∈ waitingCol := by
    intro m hm
    have h := (Finset.mem_filter.1 hm).2
    change flipX σ (r.posAt t m) 1 < _ at h
    rw [flip_apply1, hpY] at h
    rcases hcl m with ⟨-, h'⟩ | ⟨-, h'⟩ | h'
    · linarith
    · linarith
    · exact h'
  have hsecY : secY (flipO σ (viewAt r t p)) = r.posAt t u0 1 := by
    unfold secY; rw [dite_eq_left ⟨_, hlowS u0 hu0w rfl⟩]
    refine le_antisymm (Finset.sup'_le _ _ fun w hw => ?_) ?_
    · obtain ⟨j, -, rfl⟩ := vw_sees p σ (Finset.mem_filter.1 hw).1
      show flipX σ (r.posAt t j) 1 ≤ _
      rw [flip_apply1]; exact hmax j (hlowinv j hw)
    · have := Finset.le_sup' (fun w : P × Col => w.1 1) (hlowS u0 hu0w rfl)
      dsimp only at this; rw [flip_apply1] at this; exact this
  -- the rule
  have hp0 : r.posAt t p 0 ≠ cxAt r x y t := by
    intro h; apply hne0; unfold cxAt at h; rcases hp with rfl | rfl <;> linarith
  obtain ⟨ep, hep, hpe⟩ := al_side hp0
  have hsg : sgn (flipX σ (r.posAt t p) 0 - cx (flipO σ (viewAt r t p))) = σ * ep := by
    rw [hcx, flip_apply0]; exact al_sgn hσ hep hpe
  have hLp : Low r x y t₀ t ep := (fs_free hF hep ⟨p, hp, hcp, hpe⟩).2.2
  have hr : ((HBlock (flipO σ (viewAt r t p)) 1 ∨ HBlock (flipO σ (viewAt r t p)) (-1)) ∧
      ∀ w ∈ flipO σ (viewAt r t p), w.2 ≠ cAlign1 ∧ w.2 ≠ cAlign2 ∧ w.2 ≠ cAlign1o) := by
    by_contra hn
    apply hc
    rw [hc1', hcp]
    simp (config := {decide := true}) only [bRule, ite_true, ite_false]
    unfold freeRule
    rw [ite_eq_right]
    rintro (h | h | h | h)
    · exact h hT
    · have := hlowS u0 hu0w rfl; rw [h] at this; exact absurd this (Finset.notMem_empty _)
    · rw [hsg] at h; exact h (freeS_of hA hE p hσ hep hT hLp)
    · exact hn h
  obtain ⟨hB, hnal⟩ := hr
  obtain ⟨s, hs, hBs⟩ : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ HBlock (flipO σ (viewAt r t p)) (σ * s) := by
    rcases hB with h | h
    · refine ⟨σ, hσ, by rw [sq_sigma hσ]; exact h⟩
    · refine ⟨-σ, by rcases hσ with rfl | rfl <;> norm_num, by rw [mul_neg, sq_sigma hσ]; exact h⟩
  obtain ⟨⟨f0, hf0⟩, hFS⟩ := hBs
  obtain ⟨u, hu, rfl⟩ := vw_sees p σ (Finset.mem_filter.1 (Finset.mem_filter.1 (Finset.mem_filter.1 hf0).1).1).1
  obtain ⟨hon', hu1, hu2⟩ := (hwin_mem hA hE p hσ hT hs u).1 hf0
  obtain ⟨hol, hoy⟩ := Finset.mem_filter.1 hon'
  have huw := hlowinv u hol
  have huy : r.posAt t u 1 = r.posAt t u0 1 := by
    have : flipX σ (r.posAt t u) 1 = secY (flipO σ (viewAt r t p)) := hoy
    rw [flip_apply1, hsecY] at this; exact this
  have hOm : ∀ m, colAt r t m ∈ waitingCol → r.posAt t m 1 = r.posAt t u0 1 → Om r t m := by
    intro m hm hmy
    obtain ⟨a1, a2, a3⟩ := hnal _ (mem_vw p m σ (Or.inr (hseeT m hm hmy)))
    rcases wait_cases _ hm with h | (h | h) | h
    · exact h
    · exact absurd h a1
    · exact absurd h a3
    · exact absurd h a2
  refine ⟨u, s, hOm u huw huy, hs, ?_, hu1, hu2, fun w hw => ⟨by rw [huy]; exact hmax w hw,
    fun h => hOm w hw (h.trans huy)⟩⟩
  -- the side `s` has room: every `vertex` robot is seen
  intro v hv hvs
  have hvsee := vert_sight hA hW hinv hnd hpf p hp v hv
  have hvh : lpY r x t₀ + 3 ≤ r.posAt t v 1 := by
    rcases hcl v with ⟨h, -⟩ | ⟨-, h⟩ | h
    · have : colAt r t v ∈ pivFam := by rcases h with h | h <;> rw [h] <;> assumption
      rw [hv] at this; exact absurd this (by decide)
    · exact h
    · rw [hv] at h; exact absurd h (by decide)
  have harc : (flipX σ (r.posAt t v), colAt r t v) ∈ arcS (flipO σ (viewAt r t p)) (σ * s) := by
    refine Finset.mem_filter.2 ⟨mem_vw p v σ (Or.inr hvsee), hv, ?_, ?_⟩
    · show 0 < σ * s * (flipX σ (r.posAt t v) 0 - _)
      rw [hcx, fl_side hσ]; exact hvs
    · show _ ≤ flipX σ (r.posAt t v) 1
      rw [flip_apply1, hpY]; linarith
  have htop : r.posAt t v 1 ≤ topY (flipO σ (viewAt r t p)) (σ * s) := by
    have hle := Finset.le_sup' (fun z : P × Col => z.1 1) harc
    dsimp only at hle
    rw [flip_apply1] at hle
    unfold topY; rw [dite_eq_left ⟨_, harc⟩]
    exact hle.trans (le_max_right _ _)
  have h4 := hFS.2
  rw [hpY, hrad] at h4
  linarith

end

end MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PrefreeSel
