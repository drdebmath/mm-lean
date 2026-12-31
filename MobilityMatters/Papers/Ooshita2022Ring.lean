module

public import Mathlib.Tactic
public import Mathlib.Data.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Nat.Log
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import MobilityMatters.Theorems.RingCrashTerminating

@[expose] public section

/-!
# Ring exploration with myopic luminous robots (Ooshita and Tixeuil, 2022)

Fukuhito Ooshita and Sébastien Tixeuil, *Ring exploration with myopic luminous robots*,
Information and Computation 285:104702, 2022 (SSS 2018, LNCS 11201, pp. 301–316). The PDF read
here is the arXiv version `arXiv:1805.03965v1` (10 May 2018); the journal version was not
available. Symbols (rules, arrows, guards, `n` bounds) were checked twice, with `pdftotext
-layout` and `pdftotext -raw`.

This file **replaces** the earlier version whose confinement lemma was vacuous (audit of
22 Oct 2026, `verify/papers-audit.md`): Lemma 4 is now proved with the paper's territories
(`lemma4`, `confine2`), and the impossibility results built on it are proved.

## The model (§2.1, §2.2, §2.4)

* An anonymous, unoriented ring of `n` nodes, `ZMod n`; the line `ℤ` is used in the proof of
  Theorem 8. Robots do not know `n`.
* `k` identical robots with lights; `Col` is any type (finite or infinite). A configuration
  gives each robot a node and a colour; several robots may share a node (towers).
* `φ = 1`: a robot's **view** is `(c_r, M_{i-1}, M_i, M_{i+1})`, the multisets of colours on
  its node and its two neighbours (multiplicities visible). The forward and backward views are
  `v` and `v.rev`; the robot cannot tell them apart.
* An **algorithm** maps a view to an action (new colour, movement `⊥`, `←`, `→`, `← ∨ →`) or
  to `none` (not enabled). `WellDefined A` says that a rule matching `v` matches `v.rev` with
  the mirrored movement: this is the paper's "a robot is enabled if its forward *or* backward
  view matches a guard" for a rule set without contradictory rules (`close` builds it from a
  rule table). `RespectsSymmetry A` is the §2.4 convention ("when the view in a guard is
  symmetric, the movement is `⊥` or `← ∨ →`"); it follows from `WellDefined`. The robot
  follows the rule matched by its forward view if any, else by its backward view; for a
  well-defined algorithm the two give the same move.
* `← ∨ →`: the scheduler picks the direction, robot by robot.
* **Executions** (`Execution`): each round the scheduler activates a non-empty set of robots,
  each robot infinitely often (fair SSYNC); FSYNC executions activate every robot every round
  (`Execution.IsFSYNC`). The ASYNC model is **not** formalised.
* **Definition 1** `ExploresPerpetually`, **Definition 2** `ExploresTerminating` (every node
  visited, and from some time on no robot enabled). "`A` solves `P` from `C₀`" is
  `SolvesFSYNC` / `SolvesSSYNC`: every execution of the model from `C₀` is in `P`.

## Status of the paper's statements

| paper statement (number, page) | Lean name | status |
|---|---|---|
| Definitions 1, 2 (p. 5) | `ExploresPerpetually`, `ExploresTerminating` | DEFINED |
| Lemma 4 (p. 7), territories | `lemma4`; two robots: `confine2` | PROVED (FSYNC executions, hence SSYNC; ASYNC not modelled). Hypotheses exactly the paper's: occupied nodes pairwise non-adjacent, one colour per node, every robot in its territory `{b, b+1}`, distinct territories at distance ≥ 2 |
| Lemma 5 (p. 7), disconnected robots, `n ≥ 6` | `lemma5`, `lemma5_unsolvable`, `lemma5_territories` | PROVED, any colours, with the paper's territories |
| Lemma 6 (p. 8), `GG` and `WW`, `n ≥ 6` | `lemma6`, `lemma6_unsolvable` | PROVED for well-defined algorithms (the model), any colours |
| Theorem 3 (p. 7), Algorithm 1 explores perpetually from `GW`, `WG` | `theorem3` | PROVED for `n ≥ 3` (the case `n = 2` is not formalised) |
| Theorem 7 (p. 8), Algorithm 1 is universal for `n ≥ 6` | `theorem7_fails`, `tower_solvable`, `algorithm1_not_tower` | **FALSE AS STATED** (arXiv v1): the tower `{G, W}` is solvable (Algorithm 1 plus a tower rule), but Algorithm 1 never moves from it. The paper's list `Cs = {GW, WG}` omits the towers |
| Theorem 8 (p. 8), two robots cannot terminate (FSYNC, any colours) | `theorem8`, `theorem8_unsolvable` | PROVED, for every algorithm respecting §2.4 and every initial pattern fixed on the line (`castC n P`): some FSYNC execution fails on every ring with `n ≥ N`. Non-vacuous: `theorem8_nonvacuous` (three robots, Algorithm 2) |
| Theorem 9 (p. 9), Algorithm 2 terminates | `theorem9` | PROVED from `GWW` for `n ≥ 4` (the paper: four initial configurations, `n ≥ 3`; the other three and `n = 3` are not formalised) |
| Lemma 10 (p. 9) | — | NOT STATED |
| Theorem 11 (p. 10, Appendix A), no universal terminating algorithm | — | NOT STATED |
| Theorem 12 (p. 11), two robots cannot explore perpetually (SSYNC, any colours) | `theorem12`, `theorem12_unsolvable` | PROVED for SSYNC, every `n ≥ 6`, every initial configuration (the ASYNC corollary needs the ASYNC model, not formalised). Non-vacuous: `theorem12_nonvacuous` (three robots, Algorithm 3) |
| Theorem 13 (p. 12), Algorithm 3 explores perpetually (ASYNC) | `theorem13_ssync` | PARTIAL: PROVED from `WWG`, `n ≥ 4`, under every fair SSYNC scheduler; the ASYNC model and the other seven initial configurations are not formalised |
| Theorem 15 (p. 13, Appendix B), three robots cannot terminate (SSYNC) | `Survey.ExplorationLuminous.RingThreeStop.three_robots_not_terminate` | PROVED (5 Nov 2026; a simpler adversary than Appendix B) |
| Theorems 14, 16, 18; Lemma 17 (pp. 12–15, Appendices B, C) | — | NOT STATED (Theorem 16's variant `algorithm4Seq` is in `Papers/Ooshita2022RingAsyncStop.lean`) |

## The proofs

* **Lemma 4.** An isolated robot has empty neighbour columns, so its view is symmetric and its
  movement is `⊥` or `← ∨ →` (`newPos_isolated`); the scheduler sends it to the other node of
  its territory (`keepDir`). Robots of one territory stay on one node with one colour (they see
  the same view), so they stay isolated (`confInv_step`).
* **Lemma 5.** The paper's territories, `{p - 1, p}` and `{q, q + 1}` when `q - p = 2`,
  `{p, p + 1}` and `{q, q + 1}` otherwise (and the mirror case `q - p = -2`); the robots visit
  at most four nodes.
* **Lemma 6.** Two adjacent robots of one colour have mirrored views, so they make mirrored
  moves (`adj_step`): they stay on their pair, swap, or move apart to distance three; then
  Lemma 4 (`gap3`). At most five nodes are visited.
* **Theorem 12.** While the two robots are on a pair `{a, a + 1}`, the scheduler sends `← ∨ →`
  moves inside the pair; if a robot is about to leave the pair ("moves against the other
  robot") it activates that robot alone (`pairPol`). A robot in a tower cannot leave the pair
  (its view is symmetric), so the robots end at distance two (`pair_bad`), and Lemma 4 applies
  (`gap2`). Either way at most five nodes are visited.
* **Theorem 8.** The line run `L` (FSYNC, every `← ∨ →` to `+1`) and its image on the ring
  agree while the robots are connected (`stepS_cast`, "they do not recognize the difference
  between `R₁` and `R₂`"). If the robots stay connected and enabled forever, the ring
  execution never terminates. Otherwise let `T` be the first instant at which they terminate
  or are disconnected; on a ring with `n > 2 (B + T + 1) + 5` they have visited too few nodes
  when they terminate, or they are confined by Lemma 5 from `T` on.

## Gaps and remarks

* **Theorem 7 is false as stated** (checked twice against the PDF, pp. 7–8): the paper
  derives `Cs = {GW, WG}` from Theorem 3 and Lemmas 5 and 6, which do not cover the towers.
  The tower `{G, W}` is solvable (`tower_solvable`: the `G` robot leaves the tower by the rule
  `∅ (G over W) ∅ :: G, ← ∨ →`, then Algorithm 1 runs) while Algorithm 1 is never enabled there
  (`algorithm1_not_tower`). Towers are configurations of the paper's model (§2.1) and appear
  as initial configurations of Algorithm 3. The repair is to add the tower rule to Algorithm 1
  or to restrict Theorem 7 to tower-free configurations. (The towers `{G, G}` and `{W, W}` are
  unsolvable by the argument of Theorem 12's tower case, not formalised.)
* **Theorem 8 needs the initial configuration to be fixed independently of `n`** (as the
  paper's configurations `GW`, `WWG`, ... are): it is formalised so. If the start could be
  chosen per ring, the clause "even with infinitely many colours" would fail: robots carrying a
  counter in their colours could stop after `n` steps. (Remark only; not formalised.)
* **Lemma 6 needs well-definedness.** With an arbitrary map from oriented views to actions
  and the forward-view-first tie-break, two adjacent `W` robots could act asymmetrically (one
  joins the other, forming a tower); the paper's robots cannot tell their two views apart, so
  `WellDefined` is the model, not an extra hypothesis.
* **The bounds on `n`**: Theorem 3 is stated for `n ≥ 2` and Theorem 9 for `n ≥ 3`; the
  paper dismisses `n = 3, 4` for Theorem 9 with "we can easily verify". The formal versions
  cover `n ≥ 3` and `n ≥ 4`.

## Reuse

`cast_eq_iff` and `exists_unvisited` are taken from
`MobilityMatters.Theorems.RingCrashTerminating` (arithmetic only). That file's model differs
(the adversary picks every robot's orientation every round, and termination means a constant
configuration); its Theorem A at `f = 0` is Theorem 8 in that model, so it is not reused for
the statement here.
-/

namespace MobilityMatters.Papers.Ooshita2022Ring

open MobilityMatters.Theorems.RingCrashTerminating (cast_eq_iff exists_unvisited)

universe u

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

/-! ## The model (§2.1, §2.2, §2.4) -/

section Model

variable {G : Type} [CommRing G] [DecidableEq G] {Col : Type u} {k : ℕ}

/-- A **configuration** (§2.1): the node and the colour of every robot. -/
abbrev Config (G : Type) (Col : Type u) (k : ℕ) := Fin k → G × Col

/-- The multiset `M_x` of the colours of the robots on node `x` (§2.1). -/
def occ (c : Config G Col k) (x : G) : Multiset Col :=
  ∑ i, if (c i).1 = x then ({(c i).2} : Multiset Col) else 0

/-- An oriented **view** with `φ = 1` (§2.1): `(c_r, M_{i-1}, M_i, M_{i+1})`. -/
structure View (Col : Type u) where
  /-- the colours on the node the robot calls left -/
  left : Multiset Col
  /-- the colours on the robot's own node -/
  own : Multiset Col
  /-- the colours on the node the robot calls right -/
  right : Multiset Col
  /-- the robot's own colour -/
  colour : Col

/-- The other orientation of a view (forward view ↔ backward view). -/
def View.rev (v : View Col) : View Col := ⟨v.right, v.own, v.left, v.colour⟩

@[simp] lemma View.rev_rev (v : View Col) : v.rev.rev = v := by cases v; rfl

/-- The movement of a rule (§2.4): `⊥`, `←`, `→`, `← ∨ →`. -/
inductive Move where
  | stay : Move
  | left : Move
  | right : Move
  | either : Move
  deriving DecidableEq, Repr

/-- The movement read in the other orientation. -/
def Move.mirror : Move → Move
  | .stay => .stay
  | .left => .right
  | .right => .left
  | .either => .either

@[simp] lemma Move.mirror_mirror (m : Move) : m.mirror.mirror = m := by cases m <;> rfl

/-- An **algorithm** (§2.2, §2.4): the action (new colour, movement) of the rule whose guard
is the given oriented view, `none` when no guard matches. -/
abbrev Algo (Col : Type u) := View Col → Option (Col × Move)

/-- An action read in the other orientation. -/
def mirrorAct (a : Col × Move) : Col × Move := (a.1, a.2.mirror)

/-- **Well-definedness** (§2.1–§2.2): a robot cannot tell its forward view from its backward
view, so a rule that matches a view `v` matches `v.rev` with the mirrored movement. -/
def WellDefined (A : Algo Col) : Prop := ∀ v, A v.rev = (A v).map mirrorAct

/-- The **convention on symmetric views** (§2.4): "When the view `V` described in a guard is
symmetric, `Movement` should be either `⊥` or `← ∨ →`". -/
def RespectsSymmetry (A : Algo Col) : Prop :=
  ∀ v : View Col, v.left = v.right → ∀ col mv, A v = some (col, mv) → mv = .stay ∨ mv = .either

/-- A well-defined algorithm respects the convention on symmetric views. -/
theorem WellDefined.respectsSymmetry {A : Algo Col} (hA : WellDefined A) :
    RespectsSymmetry A := by
  intro v hv col mv h
  have hrev : v.rev = v := by
    cases v with
    | mk l o r c => simp only at hv; subst hv; rfl
  have h2 := hA v
  rw [hrev, h] at h2
  simp only [Option.map_some, mirrorAct, Option.some.injEq, Prod.mk.injEq, true_and] at h2
  cases mv <;> first | exact Or.inl rfl | exact Or.inr rfl | exact absurd h2 (by decide)

/-- The two **orientations** of a robot. -/
inductive Orient where
  | fwd : Orient
  | bwd : Orient
  deriving DecidableEq, Repr

/-- The node the robot calls left in orientation `o`. -/
def leftNode (x : G) : Orient → G
  | .fwd => x - 1
  | .bwd => x + 1

/-- The node the robot calls right in orientation `o`. -/
def rightNode (x : G) : Orient → G
  | .fwd => x + 1
  | .bwd => x - 1

/-- The view of robot `i` in orientation `o`. -/
def view (c : Config G Col k) (i : Fin k) (o : Orient) : View Col :=
  ⟨occ c (leftNode (c i).1 o), occ c (c i).1, occ c (rightNode (c i).1 o), (c i).2⟩

lemma view_bwd (c : Config G Col k) (i : Fin k) : view c i .bwd = (view c i .fwd).rev := rfl

/-- The rule a robot follows, with the orientation in which its guard matched. -/
def act (A : Algo Col) (c : Config G Col k) (i : Fin k) : Option ((Col × Move) × Orient) :=
  match A (view c i .fwd) with
  | some a => some (a, .fwd)
  | none => (A (view c i .bwd)).map fun a => (a, .bwd)

/-- The node reached from `x` (§2.4); `s = ±1` is the scheduler's choice for `← ∨ →`. -/
def target (x : G) (o : Orient) (s : ℤ) : Move → G
  | .stay => x
  | .left => leftNode x o
  | .right => rightNode x o
  | .either => if s = 1 then x + 1 else x - 1

/-- Node and colour of robot `i` after a full cycle. -/
def newPos (A : Algo Col) (c : Config G Col k) (i : Fin k) (s : ℤ) : G × Col :=
  match act A c i with
  | none => c i
  | some ((col, mv), o) => (target (c i).1 o s mv, col)

/-- One round: the robots with `a i = true` execute a full cycle (§2.1). -/
def stepS (A : Algo Col) (c : Config G Col k) (a : Fin k → Bool) (s : Fin k → ℤ) :
    Config G Col k :=
  fun i => if a i then newPos A c i (s i) else c i

/-- No robot is enabled (Definition 2). -/
def NoEnabled (A : Algo Col) (c : Config G Col k) : Prop := ∀ i, act A c i = none

/-- An **execution** under a fair SSYNC scheduler (§2.1–§2.2). -/
structure Execution (A : Algo Col) (c₀ : Config G Col k) where
  conf : ℕ → Config G Col k
  active : ℕ → Fin k → Bool
  dir : ℕ → Fin k → ℤ
  start : conf 0 = c₀
  step : ∀ t, conf (t + 1) = stepS A (conf t) (active t) (dir t)
  dir_range : ∀ t i, dir t i = 1 ∨ dir t i = -1
  nonempty : ∀ t, ∃ i, active t i = true
  fair : ∀ i t, ∃ t' ≥ t, active t' i = true

variable {A : Algo Col} {c₀ : Config G Col k}

/-- An FSYNC execution. -/
def Execution.IsFSYNC (e : Execution A c₀) : Prop := ∀ t i, e.active t i = true

/-- **Definition 1.** -/
def ExploresPerpetually (e : Execution A c₀) : Prop :=
  ∀ x : G, ∀ t, ∃ t' ≥ t, ∃ i, (e.conf t' i).1 = x

/-- **Definition 2.** -/
def ExploresTerminating (e : Execution A c₀) : Prop :=
  (∀ x : G, ∃ t i, (e.conf t i).1 = x) ∧ ∃ t₀, ∀ t ≥ t₀, NoEnabled A (e.conf t)

/-- `A` solves `P` from `c₀` in the FSYNC model (§2.2). -/
def SolvesFSYNC (A : Algo Col) (c₀ : Config G Col k) (P : Execution A c₀ → Prop) : Prop :=
  ∀ e : Execution A c₀, e.IsFSYNC → P e

/-- `A` solves `P` from `c₀` in the SSYNC model (§2.2). -/
def SolvesSSYNC (A : Algo Col) (c₀ : Config G Col k) (P : Execution A c₀ → Prop) : Prop :=
  ∀ e : Execution A c₀, P e

lemma not_perpetual_of_unvisited {e : Execution A c₀} {x : G}
    (h : ∀ t i, (e.conf t i).1 ≠ x) : ¬ ExploresPerpetually e := by
  intro hp
  obtain ⟨t, -, i, hi⟩ := hp x 0
  exact h t i hi

lemma not_terminating_of_unvisited {e : Execution A c₀} {x : G}
    (h : ∀ t i, (e.conf t i).1 ≠ x) : ¬ ExploresTerminating e := by
  intro hp
  obtain ⟨t, i, hi⟩ := hp.1 x
  exact h t i hi

end Model

/-! ## Basic facts about a round -/

section Basic

variable {G : Type} [CommRing G] [DecidableEq G] {Col : Type u} {k : ℕ} {A : Algo Col}

lemma occ_eq_zero {c : Config G Col k} {x : G} (h : ∀ i, (c i).1 ≠ x) : occ c x = 0 :=
  Finset.sum_eq_zero fun i _ => by simp [h i]

lemma act_spec {c : Config G Col k} {i : Fin k} {a : Col × Move} {o : Orient}
    (h : act A c i = some (a, o)) : A (view c i o) = some a := by
  unfold act at h
  cases h1 : A (view c i .fwd) with
  | some b =>
    rw [h1] at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact h1
  | none =>
    rw [h1] at h
    cases h2 : A (view c i .bwd) with
    | none => rw [h2] at h; simp at h
    | some b =>
      rw [h2] at h
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact h2

/-- A robot moves to a neighbouring node or stays. -/
lemma newPos_mem (c : Config G Col k) (i : Fin k) {s : ℤ} :
    (newPos A c i s).1 = (c i).1 ∨ (newPos A c i s).1 = (c i).1 + 1 ∨
      (newPos A c i s).1 = (c i).1 - 1 := by
  unfold newPos
  rcases act A c i with _ | ⟨⟨col, mv⟩, o⟩
  · exact Or.inl rfl
  · cases mv <;> cases o <;> simp only [target, leftNode, rightNode] <;> (try split_ifs) <;>
      simp

/-- The result of a cycle depends only on the robot's own node and colour. -/
lemma newPos_congr {c : Config G Col k} {i j : Fin k} (h : c i = c j) (s : ℤ) :
    newPos A c i s = newPos A c j s := by
  have hv : ∀ o, view c i o = view c j o := fun o => by simp only [view, h]
  unfold newPos act
  rw [hv .fwd, hv .bwd, h]

/-- An inactive or not enabled robot does not change. -/
lemma newPos_none {c : Config G Col k} {i : Fin k} (h : act A c i = none) (s : ℤ) :
    newPos A c i s = c i := by
  unfold newPos; rw [h]

lemma ne_add_one (h1 : (1 : G) ≠ 0) (x : G) : x ≠ x + 1 := by
  intro h; apply h1; linear_combination -h

lemma ne_sub_one (h1 : (1 : G) ≠ 0) (x : G) : x ≠ x - 1 := by
  intro h; apply h1; linear_combination h

/-- **An isolated robot** (§2.1: it sees no other robot) has a symmetric view, so it stays
or moves where the scheduler sends it (the §2.4 convention). -/
lemma newPos_isolated (hA : RespectsSymmetry A) {c : Config G Col k}
    {i : Fin k} (hiso : ∀ j, (c j).1 ≠ (c i).1 + 1 ∧ (c j).1 ≠ (c i).1 - 1) (s : ℤ) :
    (newPos A c i s).1 = (c i).1 ∨
      (newPos A c i s).1 = (if s = 1 then (c i).1 + 1 else (c i).1 - 1) := by
  have hl : occ c ((c i).1 + 1) = 0 := occ_eq_zero fun j => (hiso j).1
  have hr : occ c ((c i).1 - 1) = 0 := occ_eq_zero fun j => (hiso j).2
  have hsym : ∀ o, (view c i o).left = (view c i o).right := by
    intro o; cases o <;> simp only [view, leftNode, rightNode, hl, hr]
  unfold newPos
  cases hact : act A c i with
  | none => exact Or.inl rfl
  | some p =>
    obtain ⟨⟨col, mv⟩, o⟩ := p
    have hmv := hA _ (hsym o) col mv (act_spec hact)
    rcases hmv with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl

end Basic

/-! ## Lemma 4: the territories -/

section Territories

variable {G : Type} [CommRing G] [DecidableEq G] {Col : Type u} {k : ℕ} {A : Algo Col}

/-- `x` lies in the **territory** `{b, b + 1}` (§3.1: a set of two neighbouring nodes). -/
def InT (x b : G) : Prop := x = b ∨ x = b + 1

/-- The scheduler's choice that keeps a robot in its territory `{b i, b i + 1}`. -/
def keepDir (b : Fin k → G) (c : Config G Col k) (i : Fin k) : ℤ :=
  if (c i).1 = b i then 1 else -1

/-- The run produced by a scheduler policy (activations and directions as functions of the
current configuration). -/
def runPol (A : Algo Col) (pol : Config G Col k → (Fin k → Bool) × (Fin k → ℤ))
    (c₀ : Config G Col k) : ℕ → Config G Col k
  | 0 => c₀
  | t + 1 => stepS A (runPol A pol c₀ t) (pol (runPol A pol c₀ t)).1
      (pol (runPol A pol c₀ t)).2

/-- The FSYNC policy that sends every robot towards the other node of its territory. -/
def confPol (b : Fin k → G) (c : Config G Col k) : (Fin k → Bool) × (Fin k → ℤ) :=
  (fun _ => true, keepDir b c)

/-- The **confined run**: FSYNC, the scheduler keeping every robot in its territory. -/
def confRun (A : Algo Col) (b : Fin k → G) (c₀ : Config G Col k) : ℕ → Config G Col k :=
  runPol A (confPol b) c₀

/-- An FSYNC run given by a policy is an execution. -/
def polExec (A : Algo Col) (pol : Config G Col k → (Fin k → Bool) × (Fin k → ℤ))
    (c₀ : Config G Col k) (hk : 0 < k) (hall : ∀ c i, (pol c).1 i = true)
    (hdir : ∀ c i, (pol c).2 i = 1 ∨ (pol c).2 i = -1) : Execution A c₀ where
  conf := runPol A pol c₀
  active t := (pol (runPol A pol c₀ t)).1
  dir t := (pol (runPol A pol c₀ t)).2
  start := rfl
  step _ := rfl
  dir_range _ _ := hdir _ _
  nonempty _ := ⟨⟨0, hk⟩, hall _ _⟩
  fair _ t := ⟨t, le_refl t, hall _ _⟩

lemma polExec_fsync {pol : Config G Col k → (Fin k → Bool) × (Fin k → ℤ)} {c₀ : Config G Col k}
    (hk : 0 < k) (hall : ∀ c i, (pol c).1 i = true)
    (hdir : ∀ c i, (pol c).2 i = 1 ∨ (pol c).2 i = -1) :
    (polExec A pol c₀ hk hall hdir).IsFSYNC := fun _ _ => hall _ _

lemma keepDir_range (b : Fin k → G) (c : Config G Col k) (i : Fin k) :
    keepDir b c i = 1 ∨ keepDir b c i = -1 := by
  unfold keepDir; split_ifs <;> simp

/-- The confined run as an FSYNC execution. -/
def confExec (A : Algo Col) (b : Fin k → G) (c₀ : Config G Col k) (hk : 0 < k) :
    Execution A c₀ :=
  polExec A (confPol b) c₀ hk (fun _ _ => rfl) (fun c i => keepDir_range b c i)

lemma confExec_fsync (b : Fin k → G) (c₀ : Config G Col k) (hk : 0 < k) :
    (confExec A b c₀ hk).IsFSYNC := fun _ _ => rfl

lemma confExec_conf (b : Fin k → G) (c₀ : Config G Col k) (hk : 0 < k) (t : ℕ) :
    (confExec A b c₀ hk).conf t = confRun A b c₀ t := rfl

/-- The invariant of the confined run. -/
def ConfInv (b : Fin k → G) (c : Config G Col k) : Prop :=
  (∀ i, InT (c i).1 (b i)) ∧ ∀ i j, b i = b j → c i = c j

/-- One round of the confined run keeps the invariant (the induction step of Lemma 4). -/
lemma confInv_step (h1 : (1 : G) ≠ 0) (hA : RespectsSymmetry A) (b : Fin k → G)
    (hind : ∀ i j, b i ≠ b j → ∀ u v, InT u (b i) → InT v (b j) →
      v ≠ u ∧ v ≠ u + 1 ∧ v ≠ u - 1)
    {c : Config G Col k} (hc : ConfInv b c) :
    ConfInv b (stepS A c (fun _ => true) (keepDir b c)) := by
  obtain ⟨hT, hsame⟩ := hc
  constructor
  · intro i
    -- every robot is isolated: it sees no robot on its two neighbours
    have hiso : ∀ j, (c j).1 ≠ (c i).1 + 1 ∧ (c j).1 ≠ (c i).1 - 1 := by
      intro j
      by_cases hb : b i = b j
      · rw [hsame i j hb]
        exact ⟨ne_add_one h1 _, ne_sub_one h1 _⟩
      · have := hind i j hb _ _ (hT i) (hT j)
        exact ⟨this.2.1, this.2.2⟩
    show InT (if true = true then newPos A c i (keepDir b c i) else c i).1 (b i)
    rw [ite_eq_left rfl]
    rcases newPos_isolated hA hiso (keepDir b c i) with h | h
    · rw [h]; exact hT i
    · rw [h]
      unfold keepDir
      rcases hT i with hx | hx
      · rw [ite_eq_left hx, ite_eq_left rfl, hx]; exact Or.inr rfl
      · have hne : (c i).1 ≠ b i := by rw [hx]; exact (ne_add_one h1 _).symm
        rw [ite_eq_right hne, ite_eq_right (by norm_num), hx]
        left; ring
  · intro i j hb
    show (if true = true then _ else _) = (if true = true then _ else _)
    rw [ite_eq_left rfl, ite_eq_left rfl]
    have hk : keepDir b c i = keepDir b c j := by
      unfold keepDir; rw [hsame i j hb, hb]
    rw [hk]
    exact newPos_congr (hsame i j hb) _

/-- **Lemma 4** (p. 7). Let `C` be a configuration in which no two occupied nodes are
neighbours and the robots on a node have the same colour, and let `b i` be the territory
`{b i, b i + 1}` of robot `i`, containing its node, the territories being independent (two
distinct territories are at distance at least two). Then in the FSYNC execution in which the
scheduler sends every robot towards the other node of its territory, no robot ever leaves its
territory. -/
theorem lemma4 (h1 : (1 : G) ≠ 0) (hA : RespectsSymmetry A) (b : Fin k → G)
    (c₀ : Config G Col k)
    (hnadj : ∀ i j, (c₀ j).1 ≠ (c₀ i).1 → (c₀ j).1 ≠ (c₀ i).1 + 1)
    (hcol : ∀ i j, (c₀ i).1 = (c₀ j).1 → (c₀ i).2 = (c₀ j).2)
    (hT : ∀ i, InT (c₀ i).1 (b i))
    (hind : ∀ i j, b i ≠ b j → ∀ u v, InT u (b i) → InT v (b j) →
      v ≠ u ∧ v ≠ u + 1 ∧ v ≠ u - 1) :
    ∀ t i, InT (confRun A b c₀ t i).1 (b i) := by
  have h0 : ConfInv b c₀ := by
    refine ⟨hT, fun i j hb => ?_⟩
    have hnode : (c₀ i).1 = (c₀ j).1 := by
      by_contra hne
      rcases hT i with hi | hi <;> rcases hT j with hj | hj
      · exact hne (hi.trans (hb.trans hj.symm))
      · exact hnadj i j (Ne.symm hne) (by rw [hj, hi, hb])
      · exact hnadj j i hne (by rw [hj, hi, hb])
      · exact hne (hi.trans (by rw [hb, hj]))
    exact Prod.ext hnode (hcol i j hnode)
  have hinv : ∀ t, ConfInv b (confRun A b c₀ t) := by
    intro t
    induction t with
    | zero => exact h0
    | succ t ih => exact confInv_step h1 hA b hind ih
  exact fun t i => (hinv t).1 i

/-- Two territories are **far** when `b' - b ∉ {-2, …, 2}`. -/
def Far (D : G) : Prop := D ≠ 0 ∧ D ≠ 1 ∧ D ≠ -1 ∧ D ≠ 2 ∧ D ≠ -2

lemma far_terr {b b' u v : G} (hF : Far (b' - b)) (hu : InT u b) (hv : InT v b') :
    v ≠ u ∧ v ≠ u + 1 ∧ v ≠ u - 1 := by
  obtain ⟨f0, f1, f2, f3, f4⟩ := hF
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
    refine ⟨?_, ?_, ?_⟩ <;> intro h <;>
    first
    | exact f0 (by linear_combination h)
    | exact f1 (by linear_combination h)
    | exact f2 (by linear_combination h)
    | exact f3 (by linear_combination h)
    | exact f4 (by linear_combination h)

lemma far_neg {D : G} (hF : Far D) : Far (-D) := by
  obtain ⟨f0, f1, f2, f3, f4⟩ := hF
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intro h
  · exact f0 (by linear_combination -h)
  · exact f2 (by linear_combination -h)
  · exact f1 (by linear_combination -h)
  · exact f4 (by linear_combination -h)
  · exact f3 (by linear_combination -h)

/-- **Lemma 4 for two robots.** Two robots in two far territories can be confined to them
forever by an FSYNC execution. -/
theorem confine2 (h1 : (1 : G) ≠ 0) (hA : RespectsSymmetry A) (c₀ : Config G Col 2)
    (b0 b1 : G) (h0 : InT (c₀ 0).1 b0) (h1' : InT (c₀ 1).1 b1) (hF : Far (b1 - b0)) :
    ∃ e : Execution A c₀, e.IsFSYNC ∧ ∀ t, InT (e.conf t 0).1 b0 ∧ InT (e.conf t 1).1 b1 := by
  let b : Fin 2 → G := ![b0, b1]
  have hT : ∀ i, InT (c₀ i).1 (b i) := by
    intro i; fin_cases i
    · exact h0
    · exact h1'
  have hfar : ∀ i j, i ≠ j → ∀ u v, InT u (b i) → InT v (b j) →
      v ≠ u ∧ v ≠ u + 1 ∧ v ≠ u - 1 := by
    intro i j hij u v hu hv
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact far_terr hF hu hv
    · exact far_terr (by have := far_neg hF; rwa [neg_sub] at this) hu hv
    · exact absurd rfl hij
  have hind : ∀ i j, b i ≠ b j → ∀ u v, InT u (b i) → InT v (b j) →
      v ≠ u ∧ v ≠ u + 1 ∧ v ≠ u - 1 := by
    intro i j hb
    exact hfar i j (fun h => hb (by rw [h]))
  have hnadj : ∀ i j, (c₀ j).1 ≠ (c₀ i).1 → (c₀ j).1 ≠ (c₀ i).1 + 1 := by
    intro i j hne
    by_cases hij : i = j
    · subst hij; exact absurd rfl hne
    · exact (hfar i j hij _ _ (hT i) (hT j)).2.1
  have hcol : ∀ i j, (c₀ i).1 = (c₀ j).1 → (c₀ i).2 = (c₀ j).2 := by
    intro i j he
    by_cases hij : i = j
    · subst hij; rfl
    · exact absurd he.symm (hfar i j hij _ _ (hT i) (hT j)).1
  have hL := lemma4 h1 hA b c₀ hnadj hcol hT hind
  exact ⟨confExec A b c₀ (by norm_num), confExec_fsync b c₀ _,
    fun t => ⟨hL t 0, hL t 1⟩⟩

end Territories

/-! ## Gluing executions; unvisited nodes -/

section Glue

variable {G : Type} [CommRing G] [DecidableEq G] {Col : Type u} {k : ℕ} {A : Algo Col}

/-- A finite prefix of rounds `c 0, …, c T` followed by an execution from `c T`. -/
def glue {c₀ : Config G Col k} (T : ℕ) (c : ℕ → Config G Col k) (a : ℕ → Fin k → Bool)
    (d : ℕ → Fin k → ℤ) (h0 : c 0 = c₀)
    (hstep : ∀ t < T, c (t + 1) = stepS A (c t) (a t) (d t))
    (hdir : ∀ t < T, ∀ i, d t i = 1 ∨ d t i = -1) (hne : ∀ t < T, ∃ i, a t i = true)
    (e : Execution A (c T)) : Execution A c₀ where
  conf t := if t ≤ T then c t else e.conf (t - T)
  active t := if t < T then a t else e.active (t - T)
  dir t := if t < T then d t else e.dir (t - T)
  start := by simp [h0]
  step t := by
    by_cases ht : t < T
    · have h1 : t + 1 ≤ T := ht
      have h2 : t ≤ T := le_of_lt ht
      simp only [h1, h2, ht, ite_true]
      exact hstep t ht
    · have h1 : ¬ t + 1 ≤ T := by omega
      have h3 : t + 1 - T = (t - T) + 1 := by omega
      simp only [h1, ht, ite_false, h3, e.step]
      by_cases hT : t ≤ T
      · have : t = T := by omega
        subst this
        simp [e.start]
      · simp [hT]
  dir_range t i := by
    by_cases ht : t < T
    · simp only [ht, ite_true]; exact hdir t ht i
    · simp only [ht, ite_false]; exact e.dir_range _ i
  nonempty t := by
    by_cases ht : t < T
    · simp only [ht, ite_true]; exact hne t ht
    · simp only [ht, ite_false]; exact e.nonempty _
  fair i t := by
    obtain ⟨t', ht', h⟩ := e.fair i t
    refine ⟨t' + T, by omega, ?_⟩
    have : ¬ (t' + T < T) := by omega
    simp only [this, ite_false, Nat.add_sub_cancel]
    exact h

lemma glue_conf {c₀ : Config G Col k} {T : ℕ} {c : ℕ → Config G Col k} {a : ℕ → Fin k → Bool}
    {d : ℕ → Fin k → ℤ} {h0 : c 0 = c₀}
    {hstep : ∀ t < T, c (t + 1) = stepS A (c t) (a t) (d t)}
    {hdir : ∀ t < T, ∀ i, d t i = 1 ∨ d t i = -1} {hne : ∀ t < T, ∃ i, a t i = true}
    {e : Execution A (c T)} (t : ℕ) :
    (glue T c a d h0 hstep hdir hne e).conf t = if t ≤ T then c t else e.conf (t - T) := rfl

lemma glue_fsync {c₀ : Config G Col k} {T : ℕ} {c : ℕ → Config G Col k} {a : ℕ → Fin k → Bool}
    {d : ℕ → Fin k → ℤ} {h0 : c 0 = c₀}
    {hstep : ∀ t < T, c (t + 1) = stepS A (c t) (a t) (d t)}
    {hdir : ∀ t < T, ∀ i, d t i = 1 ∨ d t i = -1} {hne : ∀ t < T, ∃ i, a t i = true}
    {e : Execution A (c T)} (ha : ∀ t < T, ∀ i, a t i = true) (he : e.IsFSYNC) :
    (glue T c a d h0 hstep hdir hne e).IsFSYNC := by
  intro t i
  show (if t < T then a t else e.active (t - T)) i = true
  by_cases ht : t < T
  · simp only [ht, ite_true]; exact ha t ht i
  · simp only [ht, ite_false]; exact he _ i

/-- The execution given by a policy, when the activations along the run are non-empty and
fair. -/
def runExec (A : Algo Col) (pol : Config G Col k → (Fin k → Bool) × (Fin k → ℤ))
    (c₀ : Config G Col k) (hdir : ∀ c i, (pol c).2 i = 1 ∨ (pol c).2 i = -1)
    (hne : ∀ t, ∃ i, (pol (runPol A pol c₀ t)).1 i = true)
    (hfair : ∀ i t, ∃ t' ≥ t, (pol (runPol A pol c₀ t')).1 i = true) : Execution A c₀ where
  conf := runPol A pol c₀
  active t := (pol (runPol A pol c₀ t)).1
  dir t := (pol (runPol A pol c₀ t)).2
  start := rfl
  step _ := rfl
  dir_range _ _ := hdir _ _
  nonempty := hne
  fair := hfair

end Glue

section ZModFacts

variable {n : ℕ}

lemma small_ne_zero (hn : 6 ≤ n) {m : ℕ} (h0 : 0 < m) (hm : m < 6) : ((m : ℕ) : ZMod n) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  intro hd
  have := Nat.le_of_dvd h0 hd
  omega

lemma smalls (hn : 6 ≤ n) : (1 : ZMod n) ≠ 0 ∧ (2 : ZMod n) ≠ 0 ∧ (3 : ZMod n) ≠ 0 ∧
    (4 : ZMod n) ≠ 0 ∧ (5 : ZMod n) ≠ 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa using small_ne_zero hn (m := 1) (by norm_num) (by norm_num)
  · simpa using small_ne_zero hn (m := 2) (by norm_num) (by norm_num)
  · simpa using small_ne_zero hn (m := 3) (by norm_num) (by norm_num)
  · simpa using small_ne_zero hn (m := 4) (by norm_num) (by norm_num)
  · simpa using small_ne_zero hn (m := 5) (by norm_num) (by norm_num)

lemma far3 (hn : 6 ≤ n) : Far (3 : ZMod n) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := smalls hn
  refine ⟨h3, ?_, ?_, ?_, ?_⟩ <;> intro h
  · exact h2 (by linear_combination h)
  · exact h4 (by linear_combination h)
  · exact h1 (by linear_combination h)
  · exact h5 (by linear_combination h)

lemma farm3 (hn : 6 ≤ n) : Far (-3 : ZMod n) := far_neg (far3 hn)

/-- On a ring of more than `|l|` nodes, some node is not in the list `l`. -/
lemma exists_not_mem_list (l : List (ZMod n)) (hl : l.length < n) : ∃ x, x ∉ l := by
  have : NeZero n := ⟨by omega⟩
  by_contra h
  simp only [not_exists, not_not] at h
  have hsub : (Finset.univ : Finset (ZMod n)) ⊆ l.toFinset :=
    fun x _ => List.mem_toFinset.mpr (h x)
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_univ, ZMod.card] at h1
  have h2 := List.toFinset_card_le l
  omega

lemma zmod_one_ne_zero (hn : 2 ≤ n) : (1 : ZMod n) ≠ 0 := by
  intro h
  have h' : ((1 : ℕ) : ZMod n) = 0 := by simpa using h
  rw [ZMod.natCast_eq_zero_iff] at h'; have := Nat.le_of_dvd one_pos h'; omega

lemma zmod_two_ne_zero (hn : 3 ≤ n) : (2 : ZMod n) ≠ 0 := by
  intro h
  have h' : ((2 : ℕ) : ZMod n) = 0 := by simpa using h
  rw [ZMod.natCast_eq_zero_iff] at h'; have := Nat.le_of_dvd two_pos h'; omega

end ZModFacts

/-! ## Lemma 5: two disconnected robots -/

section Lemma5

variable {Col : Type u} {A : Algo Col} {n : ℕ}

/-- Two robots are **disconnected** (§2.1) when their nodes are neither equal nor
neighbours. -/
def Disconnected {G : Type} [CommRing G] (c : Config G Col 2) : Prop :=
  (c 1).1 - (c 0).1 ≠ 0 ∧ (c 1).1 - (c 0).1 ≠ 1 ∧ (c 1).1 - (c 0).1 ≠ -1

/-- **Lemma 5, the territories** (the paper's proof: `T₁ = {v₀, v_{n-1}}`,
`T₂ = {v_d, v_{d+1}}` when `d = 2`, and `T₁ = {v₀, v₁}`, `T₂ = {v_d, v_{d+1}}` otherwise). -/
theorem lemma5_territories (hn : 6 ≤ n) (hA : RespectsSymmetry A) (c₀ : Config (ZMod n) Col 2)
    (hd : Disconnected c₀) :
    ∃ b0 b1 : ZMod n, (b0 = (c₀ 0).1 - 1 ∨ b0 = (c₀ 0).1) ∧ (b1 = (c₀ 1).1 - 1 ∨ b1 = (c₀ 1).1) ∧
      ∃ e : Execution A c₀, e.IsFSYNC ∧
        ∀ t, InT (e.conf t 0).1 b0 ∧ InT (e.conf t 1).1 b1 := by
  have h1 : (1 : ZMod n) ≠ 0 := (smalls hn).1
  obtain ⟨d0, d1, d2⟩ := hd
  by_cases h2 : (c₀ 1).1 - (c₀ 0).1 = 2
  · refine ⟨(c₀ 0).1 - 1, (c₀ 1).1, Or.inl rfl, Or.inr rfl, ?_⟩
    have hF : (c₀ 1).1 - ((c₀ 0).1 - 1) = 3 := by linear_combination h2
    exact confine2 h1 hA c₀ _ _ (Or.inr (by ring)) (Or.inl rfl) (hF ▸ far3 hn)
  by_cases h2' : (c₀ 1).1 - (c₀ 0).1 = -2
  · refine ⟨(c₀ 0).1, (c₀ 1).1 - 1, Or.inr rfl, Or.inl rfl, ?_⟩
    have hF : ((c₀ 1).1 - 1) - (c₀ 0).1 = -3 := by linear_combination h2'
    exact confine2 h1 hA c₀ _ _ (Or.inl rfl) (Or.inr (by ring)) (hF ▸ farm3 hn)
  · refine ⟨(c₀ 0).1, (c₀ 1).1, Or.inr rfl, Or.inr rfl, ?_⟩
    exact confine2 h1 hA c₀ _ _ (Or.inl rfl) (Or.inl rfl) ⟨d0, d1, d2, h2, h2'⟩

/-- **Lemma 5** (p. 7). Assume `n ≥ 6`. From a configuration in which the two robots are
disconnected, some FSYNC execution never visits some node; so the configuration is unsolvable
(for perpetual, and a fortiori for terminating, exploration). -/
theorem lemma5 (hn : 6 ≤ n) (hA : RespectsSymmetry A) (c₀ : Config (ZMod n) Col 2)
    (hd : Disconnected c₀) :
    ∃ e : Execution A c₀, e.IsFSYNC ∧ ∃ x : ZMod n, ∀ t i, (e.conf t i).1 ≠ x := by
  obtain ⟨b0, b1, -, -, e, he, hT⟩ := lemma5_territories hn hA c₀ hd
  obtain ⟨x, hx⟩ := exists_not_mem_list [b0, b0 + 1, b1, b1 + 1] (by simp; omega)
  refine ⟨e, he, x, fun t i hti => hx ?_⟩
  fin_cases i
  · rcases (hT t).1 with h | h <;> simp [← hti, h]
  · rcases (hT t).2 with h | h <;> simp [← hti, h]

theorem lemma5_unsolvable (hn : 6 ≤ n) (hA : RespectsSymmetry A) (c₀ : Config (ZMod n) Col 2)
    (hd : Disconnected c₀) : ¬ SolvesFSYNC A c₀ ExploresPerpetually := by
  intro hs
  obtain ⟨e, he, x, hx⟩ := lemma5 hn hA c₀ hd
  exact not_perpetual_of_unvisited hx (hs e he)

end Lemma5

/-! ## Two robots: the gap lemmas -/

section Gaps

variable {Col : Type u} {A : Algo Col} {n : ℕ}

/-- Two robots in two far territories, all of whose nodes are in the list `l`, can be kept
inside `l` forever by an FSYNC execution (Lemma 4). -/
lemma gap_exec (hn : 6 ≤ n) (hA : RespectsSymmetry A) (c : Config (ZMod n) Col 2)
    (b0 b1 : ZMod n) (h0 : InT (c 0).1 b0) (h1 : InT (c 1).1 b1) (hF : Far (b1 - b0))
    (l : List (ZMod n)) (hl : ∀ x, InT x b0 → x ∈ l) (hl' : ∀ x, InT x b1 → x ∈ l) :
    ∃ e : Execution A c, e.IsFSYNC ∧ ∀ t i, (e.conf t i).1 ∈ l := by
  obtain ⟨e, he, hT⟩ := confine2 (smalls hn).1 hA c b0 b1 h0 h1 hF
  refine ⟨e, he, fun t i => ?_⟩
  fin_cases i
  · exact hl _ (hT t).1
  · exact hl' _ (hT t).2

/-- Two robots at distance two, on `m - 1` and `m + 1`, are kept in `[m - 2, m + 2]`. -/
lemma gap2 (hn : 6 ≤ n) (hA : RespectsSymmetry A) (c : Config (ZMod n) Col 2) (m : ZMod n)
    (h : (c 0).1 = m - 1 ∧ (c 1).1 = m + 1 ∨ (c 0).1 = m + 1 ∧ (c 1).1 = m - 1) :
    ∃ e : Execution A c, e.IsFSYNC ∧ ∀ t i, (e.conf t i).1 ∈ [m - 2, m - 1, m, m + 1, m + 2] := by
  have hL : ∀ x, InT x (m - 2) → x ∈ [m - 2, m - 1, m, m + 1, m + 2] := by
    rintro x (rfl | rfl) <;> simp [show m - 2 + 1 = m - 1 by ring]
  have hR : ∀ x, InT x (m + 1) → x ∈ [m - 2, m - 1, m, m + 1, m + 2] := by
    rintro x (rfl | rfl) <;> simp [show m + 1 + 1 = m + 2 by ring]
  rcases h with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · refine gap_exec hn hA c (m - 2) (m + 1) (Or.inr (by rw [h0]; ring)) (Or.inl h1) ?_ _ hL hR
    have : m + 1 - (m - 2) = 3 := by ring
    rw [this]; exact far3 hn
  · refine gap_exec hn hA c (m + 1) (m - 2) (Or.inl h0) (Or.inr (by rw [h1]; ring)) ?_ _ hR hL
    have : m - 2 - (m + 1) = -3 := by ring
    rw [this]; exact farm3 hn

/-- Two robots at distance three, on `u - 1` and `u + 2`, are kept in `[u - 1, u + 3]`. -/
lemma gap3 (hn : 6 ≤ n) (hA : RespectsSymmetry A) (c : Config (ZMod n) Col 2) (u : ZMod n)
    (h : (c 0).1 = u - 1 ∧ (c 1).1 = u + 2 ∨ (c 0).1 = u + 2 ∧ (c 1).1 = u - 1) :
    ∃ e : Execution A c, e.IsFSYNC ∧ ∀ t i, (e.conf t i).1 ∈ [u - 1, u, u + 1, u + 2, u + 3] := by
  have hL : ∀ x, InT x (u - 1) → x ∈ [u - 1, u, u + 1, u + 2, u + 3] := by
    rintro x (rfl | rfl) <;> simp [show u - 1 + 1 = u by ring]
  have hR : ∀ x, InT x (u + 2) → x ∈ [u - 1, u, u + 1, u + 2, u + 3] := by
    rintro x (rfl | rfl) <;> simp [show u + 2 + 1 = u + 3 by ring]
  rcases h with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · refine gap_exec hn hA c (u - 1) (u + 2) (Or.inl h0) (Or.inl h1) ?_ _ hL hR
    have : u + 2 - (u - 1) = 3 := by ring
    rw [this]; exact far3 hn
  · refine gap_exec hn hA c (u + 2) (u - 1) (Or.inl h0) (Or.inl h1) ?_ _ hR hL
    have : u - 1 - (u + 2) = -3 := by ring
    rw [this]; exact farm3 hn

end Gaps

/-! ## Lemma 6: two adjacent robots of the same colour -/

section Lemma6

variable {G : Type} [CommRing G] [DecidableEq G] {Col : Type u} {A : Algo Col}

lemma fin2_univ {i j : Fin 2} (hij : i ≠ j) : (Finset.univ : Finset (Fin 2)) = {i, j} := by
  ext l; fin_cases i <;> fin_cases j <;> fin_cases l <;> simp_all

lemma fin2_cases {i j : Fin 2} (hij : i ≠ j) (l : Fin 2) : l = i ∨ l = j := by
  fin_cases i <;> fin_cases j <;> fin_cases l <;> simp_all

lemma occ_pair {c : Config G Col 2} {i j : Fin 2} (hij : i ≠ j) (x : G) :
    occ c x = (if (c i).1 = x then {(c i).2} else 0) + (if (c j).1 = x then {(c j).2} else 0) := by
  unfold occ
  rw [fin2_univ hij, Finset.sum_pair hij]

/-- **The step of Lemma 6.** Two adjacent robots `i` (on `u`) and `j` (on `u + 1`) of the
same colour, under a well-defined algorithm, with the scheduler sending a robot on `u` to
`+1` and a robot on `u + 1` to `-1`: they stay on `{u, u + 1}` with equal colours, or they
move away from each other, to `u - 1` and `u + 2`. -/
lemma adj_step (h1 : (1 : G) ≠ 0) (h2 : (2 : G) ≠ 0) (hA : WellDefined A)
    {c : Config G Col 2} {i j : Fin 2} (hij : i ≠ j) {u : G} (hi : (c i).1 = u)
    (hj : (c j).1 = u + 1) (hc : (c i).2 = (c j).2) :
    (((newPos A c i 1).1 = u ∧ (newPos A c j (-1)).1 = u + 1 ∨
        (newPos A c i 1).1 = u + 1 ∧ (newPos A c j (-1)).1 = u) ∧
        (newPos A c i 1).2 = (newPos A c j (-1)).2) ∨
      ((newPos A c i 1).1 = u - 1 ∧ (newPos A c j (-1)).1 = u + 2) := by
  have e1 : u ≠ u - 1 := ne_sub_one h1 u
  have e2 : u + 1 ≠ u - 1 := by intro h; apply h2; linear_combination h
  have e3 : u + 1 ≠ u := fun h => ne_add_one h1 u h.symm
  have e4 : u ≠ u + 1 + 1 := by intro h; apply h2; linear_combination -h
  have e5 : u + 1 ≠ u + 1 + 1 := ne_add_one h1 _
  let X := (c i).2
  have hvi : view c i .fwd = ⟨0, {X}, {X}, X⟩ := by
    simp only [view, leftNode, rightNode, occ_pair hij, hi, hj, ← hc, e1, e2, e3,
      ite_false, ite_true, add_zero]
    simp [X, h1]
  have hvj : view c j .fwd = (⟨0, {X}, {X}, X⟩ : View Col).rev := by
    simp only [view, leftNode, rightNode, occ_pair hij, hi, hj, ← hc, add_sub_cancel_right,
      e3, e4, e5, ite_false, ite_true, add_zero, View.rev]
    simp [X, hc, e3.symm]
  set v : View Col := ⟨0, {X}, {X}, X⟩ with hv
  cases hAv : A v with
  | none =>
    have hAr : A v.rev = none := by rw [hA v, hAv]; rfl
    have hai : act A c i = none := by
      unfold act; rw [hvi, hAv, view_bwd, hvi, hAr]; rfl
    have haj : act A c j = none := by
      unfold act; rw [hvj, hAr, view_bwd, hvj, View.rev_rev, hAv]; rfl
    left
    rw [newPos_none hai, newPos_none haj]
    exact ⟨Or.inl ⟨hi, hj⟩, hc⟩
  | some a =>
    obtain ⟨col, mv⟩ := a
    have hAr : A v.rev = some (col, mv.mirror) := by rw [hA v, hAv]; rfl
    have hai : act A c i = some ((col, mv), .fwd) := by
      unfold act; rw [hvi, hAv]
    have haj : act A c j = some ((col, mv.mirror), .fwd) := by
      unfold act; rw [hvj, hAr]
    have hni : newPos A c i 1 = (target u .fwd 1 mv, col) := by
      unfold newPos; rw [hai, hi]
    have hnj : newPos A c j (-1) = (target (u + 1) .fwd (-1) mv.mirror, col) := by
      unfold newPos; rw [haj, hj]
    rw [hni, hnj]
    cases mv
    · exact Or.inl ⟨Or.inl ⟨rfl, rfl⟩, rfl⟩
    · exact Or.inr ⟨rfl, by simp only [target, Move.mirror, rightNode]; ring⟩
    · exact Or.inl ⟨Or.inr ⟨rfl, by simp only [target, Move.mirror, leftNode]; ring⟩, rfl⟩
    · refine Or.inl ⟨Or.inr ⟨?_, ?_⟩, rfl⟩
      · simp [target]
      · simp only [target, Move.mirror]; norm_num

variable {n : ℕ}

/-- **Lemma 6** (p. 8). Assume `n ≥ 6`. From a configuration of two adjacent robots of the same
colour (`GG` or `WW`), some FSYNC execution of any (well-defined) algorithm never visits some
node; so the configuration is unsolvable. -/
theorem lemma6 (hn : 6 ≤ n) (hA : WellDefined A) (c₀ : Config (ZMod n) Col 2) (u : ZMod n)
    (hpos : (c₀ 0).1 = u ∧ (c₀ 1).1 = u + 1 ∨ (c₀ 0).1 = u + 1 ∧ (c₀ 1).1 = u)
    (hcol : (c₀ 0).2 = (c₀ 1).2) :
    ∃ e : Execution A c₀, e.IsFSYNC ∧ ∃ x : ZMod n, ∀ t i, (e.conf t i).1 ≠ x := by
  obtain ⟨h1, h2, -, -, -⟩ := smalls hn
  let b : Fin 2 → ZMod n := fun _ => u
  let R := confRun A b c₀
  let PS : Config (ZMod n) Col 2 → Prop := fun c =>
    ((c 0).1 = u ∧ (c 1).1 = u + 1 ∨ (c 0).1 = u + 1 ∧ (c 1).1 = u) ∧ (c 0).2 = (c 1).2
  let Split : Config (ZMod n) Col 2 → Prop := fun c =>
    (c 0).1 = u - 1 ∧ (c 1).1 = u + 2 ∨ (c 0).1 = u + 2 ∧ (c 1).1 = u - 1
  have hR : ∀ t, R (t + 1) = stepS A (R t) (fun _ => true) (keepDir b (R t)) := fun _ => rfl
  have hne10 : (1 : Fin 2) ≠ 0 := by decide
  have hstep : ∀ c, PS c → PS (stepS A c (fun _ => true) (keepDir b c)) ∨
      Split (stepS A c (fun _ => true) (keepDir b c)) := by
    rintro c ⟨hp | hp, hc⟩
    · have k0 : keepDir b c 0 = 1 := by
        show (if (c 0).1 = u then (1 : ℤ) else -1) = 1; rw [hp.1]; simp
      have k1 : keepDir b c 1 = -1 := by
        show (if (c 1).1 = u then (1 : ℤ) else -1) = -1
        rw [hp.2, ite_eq_right (ne_add_one h1 u).symm]
      have := adj_step h1 h2 hA (i := 0) (j := 1) (by decide) hp.1 hp.2 hc
      have hs0 : stepS A c (fun _ => true) (keepDir b c) 0 = newPos A c 0 1 := by
        simp only [stepS, ite_true, k0]
      have hs1 : stepS A c (fun _ => true) (keepDir b c) 1 = newPos A c 1 (-1) := by
        simp only [stepS, ite_true, k1]
      simp only [PS, Split, hs0, hs1]
      rcases this with ⟨hq, hc'⟩ | hq
      · exact Or.inl ⟨hq, hc'⟩
      · exact Or.inr (Or.inl hq)
    · have k0 : keepDir b c 0 = -1 := by
        show (if (c 0).1 = u then (1 : ℤ) else -1) = -1
        rw [hp.1, ite_eq_right (ne_add_one h1 u).symm]
      have k1 : keepDir b c 1 = 1 := by
        show (if (c 1).1 = u then (1 : ℤ) else -1) = 1; rw [hp.2]; simp
      have := adj_step h1 h2 hA (i := 1) (j := 0) hne10 hp.2 hp.1 hc.symm
      have hs0 : stepS A c (fun _ => true) (keepDir b c) 0 = newPos A c 0 (-1) := by
        simp only [stepS, ite_true, k0]
      have hs1 : stepS A c (fun _ => true) (keepDir b c) 1 = newPos A c 1 1 := by
        simp only [stepS, ite_true, k1]
      simp only [PS, Split, hs0, hs1]
      rcases this with ⟨hq | hq, hc'⟩ | hq
      · exact Or.inl ⟨Or.inr ⟨hq.2, hq.1⟩, hc'.symm⟩
      · exact Or.inl ⟨Or.inl ⟨hq.2, hq.1⟩, hc'.symm⟩
      · exact Or.inr (Or.inr ⟨hq.2, hq.1⟩)
  have hPS0 : PS (R 0) := ⟨hpos, hcol⟩
  by_cases hall : ∀ t, PS (R t)
  · obtain ⟨x, hx⟩ := exists_not_mem_list [u, u + 1] (by simp; omega)
    have hmem : ∀ t i, (R t i).1 ∈ [u, u + 1] := by
      intro t
      obtain ⟨hp, -⟩ := hall t
      rw [Fin.forall_fin_two]
      rcases hp with hp | hp <;> simp [hp.1, hp.2]
    refine ⟨confExec A b c₀ (by norm_num), confExec_fsync b c₀ _, x, fun t i hti => hx ?_⟩
    rw [← hti]; exact hmem t i
  · push Not at hall
    classical
    let T := Nat.find hall
    have hT : ¬ PS (R T) := Nat.find_spec hall
    have hbefore : ∀ t < T, PS (R t) := fun t ht => by
      have := Nat.find_min hall ht; simpa using this
    obtain ⟨T', hT'⟩ : ∃ T', T = T' + 1 := by
      rcases Nat.eq_zero_or_pos T with h | h
      · exact absurd (h ▸ hPS0) hT
      · exact ⟨T - 1, by omega⟩
    have hsplit : Split (R T) := by
      have hps := hbefore T' (by omega)
      rcases hstep _ hps with h | h
      · rw [hT', hR] at hT; exact absurd h hT
      · rw [hT', hR]; exact h
    obtain ⟨e₂, he₂, hin⟩ := gap3 hn hA.respectsSymmetry (R T) u hsplit
    let e := glue (A := A) T R (fun _ _ => true) (fun t => keepDir b (R t)) rfl
      (fun t _ => hR t) (fun t _ i => keepDir_range b (R t) i) (fun _ _ => ⟨0, rfl⟩) e₂
    obtain ⟨x, hx⟩ := exists_not_mem_list [u - 1, u, u + 1, u + 2, u + 3] (by simp; omega)
    refine ⟨e, glue_fsync (fun _ _ _ => rfl) he₂, x, fun t i hti => hx ?_⟩
    rw [glue_conf] at hti
    have hmem : ∀ t ≤ T, ∀ i, (R t i).1 ∈ [u - 1, u, u + 1, u + 2, u + 3] := by
      intro t htT
      rw [Fin.forall_fin_two]
      rcases Nat.lt_or_ge t T with htT' | htT'
      · obtain ⟨hp, -⟩ := hbefore t htT'
        rcases hp with hp | hp <;> simp [hp.1, hp.2]
      · have : t = T := le_antisymm htT htT'
        subst this
        rcases hsplit with hp | hp <;> simp [hp.1, hp.2]
    split_ifs at hti with htT
    · rw [← hti]; exact hmem t htT i
    · rw [← hti]; exact hin _ _

/-- **Lemma 6**, as stated: `GG` and `WW` are unsolvable for perpetual exploration. -/
theorem lemma6_unsolvable (hn : 6 ≤ n) (hA : WellDefined A) (c₀ : Config (ZMod n) Col 2)
    (u : ZMod n) (hpos : (c₀ 0).1 = u ∧ (c₀ 1).1 = u + 1 ∨ (c₀ 0).1 = u + 1 ∧ (c₀ 1).1 = u)
    (hcol : (c₀ 0).2 = (c₀ 1).2) : ¬ SolvesFSYNC A c₀ ExploresPerpetually := by
  intro hs
  obtain ⟨e, he, x, hx⟩ := lemma6 hn hA c₀ u hpos hcol
  exact not_perpetual_of_unvisited hx (hs e he)

end Lemma6

/-! ## Theorem 12: two robots cannot explore perpetually under SSYNC -/

section Theorem12

variable {G : Type} [CommRing G] [DecidableEq G] {Col : Type u} {A : Algo Col}

instance (x b : G) : Decidable (InT x b) := inferInstanceAs (Decidable (x = b ∨ x = b + 1))

/-- The SSYNC scheduler of the proof of Theorem 12, while both robots are on the pair
`{a, a + 1}`: the directions keep the robots on the pair; if one robot is about to leave the
pair ("moves against the other robot"), the scheduler activates only that robot; otherwise
it activates both. -/
def pairPol (A : Algo Col) (a : G) (c : Config G Col 2) : (Fin 2 → Bool) × (Fin 2 → ℤ) :=
  (if ¬ InT (newPos A c 0 (keepDir (fun _ => a) c 0)).1 a then fun i => decide (i = 0)
    else if ¬ InT (newPos A c 1 (keepDir (fun _ => a) c 1)).1 a then fun i => decide (i = 1)
    else fun _ => true, keepDir (fun _ => a) c)

lemma pairPol_ne (a : G) (c : Config G Col 2) : ∃ i, (pairPol A a c).1 i = true := by
  unfold pairPol
  split_ifs
  · exact ⟨0, by simp⟩
  · exact ⟨1, by simp⟩
  · exact ⟨0, rfl⟩

/-- **The bad step.** If both robots are on `{a, a + 1}` and robot `i` is about to leave the
pair, then the two robots are on distinct nodes and robot `i` moves away from robot `j`. -/
lemma pair_bad (h1 : (1 : G) ≠ 0) (hA : RespectsSymmetry A) {c : Config G Col 2} {a : G}
    {i j : Fin 2} (hij : i ≠ j) (hi : InT (c i).1 a) (hj : InT (c j).1 a)
    (hbad : ¬ InT (newPos A c i (keepDir (fun _ => a) c i)).1 a) :
    ((c i).1 = a ∧ (c j).1 = a + 1 ∧ (newPos A c i (keepDir (fun _ => a) c i)).1 = a - 1) ∨
    ((c i).1 = a + 1 ∧ (c j).1 = a ∧ (newPos A c i (keepDir (fun _ => a) c i)).1 = a + 2) := by
  by_cases htow : (c j).1 = (c i).1
  · exfalso
    have hiso : ∀ l, (c l).1 ≠ (c i).1 + 1 ∧ (c l).1 ≠ (c i).1 - 1 := by
      intro l
      rcases fin2_cases hij l with rfl | rfl
      · exact ⟨ne_add_one h1 _, ne_sub_one h1 _⟩
      · rw [htow]; exact ⟨ne_add_one h1 _, ne_sub_one h1 _⟩
    apply hbad
    rcases newPos_isolated hA hiso (keepDir (fun _ => a) c i) with h | h
    · rw [h]; exact hi
    · rw [h]
      unfold keepDir
      rcases hi with hx | hx
      · rw [ite_eq_left hx, ite_eq_left rfl, hx]; exact Or.inr rfl
      · have hne : (c i).1 ≠ a := by rw [hx]; exact (ne_add_one h1 _).symm
        rw [ite_eq_right hne, ite_eq_right (by norm_num), hx]
        left; ring
  · rcases newPos_mem (A := A) c i (s := keepDir (fun _ => a) c i) with h | h | h <;>
      rcases hi with hx | hx <;> rcases hj with hy | hy
    all_goals first
      | exact absurd (hy.trans hx.symm) htow
      | exact absurd (Or.inl (h.trans hx)) hbad
      | exact absurd (Or.inr (h.trans hx)) hbad
      | skip
    · exact absurd (Or.inr (by rw [h, hx])) hbad
    · exact Or.inr ⟨hx, hy, by rw [h, hx]; ring⟩
    · exact Or.inl ⟨hx, hy, by rw [h, hx]⟩
    · exact absurd (Or.inl (by rw [h, hx]; ring)) hbad

variable {n : ℕ}

/-- **Theorem 12** (p. 11). Assume `n ≥ 6`. For every algorithm for two robots (with any set of
colours, finite or not) and every initial configuration, some execution under a fair SSYNC
scheduler never visits some node. So no algorithm solves perpetual exploration with two
robots in the SSYNC model. -/
theorem theorem12 (hn : 6 ≤ n) (hA : RespectsSymmetry A) (c₀ : Config (ZMod n) Col 2) :
    ∃ e : Execution A c₀, ∃ x : ZMod n, ∀ t i, (e.conf t i).1 ≠ x := by
  obtain ⟨h1, -, -, -, -⟩ := smalls hn
  by_cases hd : Disconnected c₀
  · obtain ⟨e, -, hx⟩ := lemma5 hn hA c₀ hd
    exact ⟨e, hx⟩
  -- the two robots are connected: they lie on a pair `{a, a + 1}`
  obtain ⟨a, ha0, ha1⟩ : ∃ a, InT (c₀ 0).1 a ∧ InT (c₀ 1).1 a := by
    unfold Disconnected at hd
    by_cases d0 : (c₀ 1).1 - (c₀ 0).1 = 0
    · exact ⟨(c₀ 0).1, Or.inl rfl, Or.inl (by linear_combination d0)⟩
    by_cases d1 : (c₀ 1).1 - (c₀ 0).1 = 1
    · exact ⟨(c₀ 0).1, Or.inl rfl, Or.inr (by linear_combination d1)⟩
    have d2 : (c₀ 1).1 - (c₀ 0).1 = -1 := by
      by_contra d2; exact hd ⟨d0, d1, d2⟩
    exact ⟨(c₀ 1).1, Or.inr (by linear_combination -d2), Or.inl rfl⟩
  let pol := pairPol A a
  let R := runPol A pol c₀
  have hR : ∀ t, R (t + 1) = stepS A (R t) (pol (R t)).1 (pol (R t)).2 := fun _ => rfl
  let Good : Config (ZMod n) Col 2 → Prop := fun c => InT (c 0).1 a ∧ InT (c 1).1 a
  let Bad : Config (ZMod n) Col 2 → Prop := fun c =>
    ¬ InT (newPos A c 0 (keepDir (fun _ => a) c 0)).1 a ∨
      ¬ InT (newPos A c 1 (keepDir (fun _ => a) c 1)).1 a
  have hgood : ∀ c, ¬ Bad c → (pol c).1 = (fun _ => true) ∧
      Good (stepS A c (pol c).1 (pol c).2) := by
    intro c hc
    simp only [Bad, not_or, not_not] at hc
    have hp : (pol c).1 = fun _ => true := by
      simp only [pol, pairPol, hc.1, hc.2, not_true_eq_false, ite_false]
    refine ⟨hp, ?_⟩
    rw [hp]
    exact ⟨hc.1, hc.2⟩
  have hdir : ∀ c i, (pol c).2 i = 1 ∨ (pol c).2 i = -1 := fun c i => keepDir_range (fun _ => a) c i
  by_cases hb : ∃ t, Bad (R t)
  · classical
    let T := Nat.find hb
    have hT : Bad (R T) := Nat.find_spec hb
    have hbefore : ∀ t < T, ¬ Bad (R t) := fun t ht => Nat.find_min hb ht
    have hG : ∀ t ≤ T, Good (R t) := by
      intro t
      induction t with
      | zero => intro _; exact ⟨ha0, ha1⟩
      | succ t ih =>
        intro ht
        rw [hR]
        exact (hgood _ (hbefore t (by omega))).2
    have hGT := hG T le_rfl
    -- the bad step: one robot leaves the pair, the two robots end at distance two
    obtain ⟨m, hm, hma⟩ : ∃ m : ZMod n,
        ((R (T + 1) 0).1 = m - 1 ∧ (R (T + 1) 1).1 = m + 1 ∨
          (R (T + 1) 0).1 = m + 1 ∧ (R (T + 1) 1).1 = m - 1) ∧ (a = m - 1 ∨ a = m) := by
      rw [hR]
      by_cases hb0 : ¬ InT (newPos A (R T) 0 (keepDir (fun _ => a) (R T) 0)).1 a
      · have hp : (pol (R T)).1 = fun i => decide (i = 0) := by
          simp only [pol, pairPol, hb0, not_false_eq_true, ite_true]
        have hs0 : stepS A (R T) (pol (R T)).1 (pol (R T)).2 0 =
            newPos A (R T) 0 (keepDir (fun _ => a) (R T) 0) := by
          simp only [stepS, hp]; rfl
        have hs1 : stepS A (R T) (pol (R T)).1 (pol (R T)).2 1 = R T 1 := by
          simp only [stepS, hp]; rfl
        rw [hs0, hs1]
        rcases pair_bad h1 hA (i := 0) (j := 1) (by decide) hGT.1 hGT.2 hb0 with
          ⟨_, hy, hz⟩ | ⟨_, hy, hz⟩
        · exact ⟨a, Or.inl ⟨hz, hy⟩, Or.inr rfl⟩
        · refine ⟨a + 1, Or.inr ⟨by rw [hz]; ring, by rw [hy]; ring⟩, Or.inl (by ring)⟩
      · have hb1 : ¬ InT (newPos A (R T) 1 (keepDir (fun _ => a) (R T) 1)).1 a := by
          rcases hT with h | h
          · exact absurd h hb0
          · exact h
        have hp : (pol (R T)).1 = fun i => decide (i = 1) := by
          simp only [pol, pairPol, hb0, hb1, not_false_eq_true, ite_true, ite_false]
        have hs0 : stepS A (R T) (pol (R T)).1 (pol (R T)).2 0 = R T 0 := by
          simp only [stepS, hp]; rfl
        have hs1 : stepS A (R T) (pol (R T)).1 (pol (R T)).2 1 =
            newPos A (R T) 1 (keepDir (fun _ => a) (R T) 1) := by
          simp only [stepS, hp]; rfl
        rw [hs0, hs1]
        rcases pair_bad h1 hA (i := 1) (j := 0) (by decide) hGT.2 hGT.1 hb1 with
          ⟨_, hy, hz⟩ | ⟨_, hy, hz⟩
        · exact ⟨a, Or.inr ⟨hy, hz⟩, Or.inr rfl⟩
        · refine ⟨a + 1, Or.inl ⟨by rw [hy]; ring, by rw [hz]; ring⟩, Or.inl (by ring)⟩
    obtain ⟨e₂, -, hin⟩ := gap2 hn hA (R (T + 1)) m hm
    let e := glue (A := A) (T + 1) R (fun t => (pol (R t)).1) (fun t => (pol (R t)).2) rfl
      (fun t _ => hR t) (fun t _ i => hdir _ i) (fun t _ => pairPol_ne a (R t)) e₂
    obtain ⟨x, hx⟩ := exists_not_mem_list [m - 2, m - 1, m, m + 1, m + 2] (by simp; omega)
    refine ⟨e, x, fun t i hti => hx ?_⟩
    have hmem : ∀ t ≤ T + 1, ∀ i, (R t i).1 ∈ [m - 2, m - 1, m, m + 1, m + 2] := by
      intro t ht
      rw [Fin.forall_fin_two]
      rcases Nat.lt_or_ge t (T + 1) with ht' | ht'
      · obtain ⟨g0, g1⟩ := hG t (by omega)
        rcases hma with hma | hma <;> rcases g0 with g0 | g0 <;> rcases g1 with g1 | g1 <;>
          simp [g0, g1, hma]
      · have : t = T + 1 := le_antisymm ht ht'
        subst this
        rcases hm with hp | hp <;> simp [hp.1, hp.2]
    rw [glue_conf] at hti
    split_ifs at hti with htT
    · rw [← hti]; exact hmem t htT i
    · rw [← hti]; exact hin _ _
  · -- no robot ever leaves the pair: both robots stay on `{a, a + 1}`
    push Not at hb
    have hG : ∀ t, Good (R t) ∧ (pol (R t)).1 = (fun _ => true) := by
      intro t
      induction t with
      | zero => exact ⟨⟨ha0, ha1⟩, (hgood _ (hb 0)).1⟩
      | succ t ih =>
        refine ⟨?_, (hgood _ (hb (t + 1))).1⟩
        rw [hR]; exact (hgood _ (hb t)).2
    let e := runExec A pol c₀ hdir (fun t => pairPol_ne a (R t))
      (fun i t => ⟨t, le_rfl, by rw [(hG t).2]⟩)
    obtain ⟨x, hx⟩ := exists_not_mem_list [a, a + 1] (by simp; omega)
    refine ⟨e, x, fun t i hti => hx ?_⟩
    have hmem : ∀ i, (R t i).1 ∈ [a, a + 1] := by
      obtain ⟨⟨g0, g1⟩, -⟩ := hG t
      rw [Fin.forall_fin_two]
      rcases g0 with g0 | g0 <;> rcases g1 with g1 | g1 <;> simp [g0, g1]
    rw [← hti]; exact hmem i

/-- **Theorem 12**, as stated: no algorithm for two robots solves perpetual exploration from
any initial configuration in the SSYNC model, for every `n ≥ 6`. -/
theorem theorem12_unsolvable (hn : 6 ≤ n) (hA : RespectsSymmetry A)
    (c₀ : Config (ZMod n) Col 2) : ¬ SolvesSSYNC A c₀ ExploresPerpetually := by
  intro hs
  obtain ⟨e, x, hx⟩ := theorem12 hn hA c₀
  exact not_perpetual_of_unvisited hx (hs e)

end Theorem12

/-! ## Theorem 8: two robots cannot terminate under FSYNC -/

section Theorem8

variable {Col : Type u} {A : Algo Col} {k : ℕ}

/-- A configuration on the line `ℤ`, placed on the ring of `n` nodes. -/
def castC (n : ℕ) (c : Config ℤ Col k) : Config (ZMod n) Col k :=
  fun i => (((c i).1 : ZMod n), (c i).2)

/-- Two robots on the line are **connected**: on the same node or on neighbouring nodes. -/
def Conn (c : Config ℤ Col 2) : Prop := ((c 1).1 - (c 0).1).natAbs ≤ 1

variable {n : ℕ}

lemma occ_cast (hn : 3 ≤ n) {c : Config ℤ Col 2} (hc : Conn c) {i : Fin 2} {y : ℤ}
    (hy : (y - (c i).1).natAbs ≤ 1) : occ (castC n c) (y : ZMod n) = occ c y := by
  unfold occ
  apply Finset.sum_congr rfl
  intro j _
  have hj : ((c j).1 - y).natAbs < n := by
    unfold Conn at hc
    fin_cases i <;> fin_cases j <;> simp at hy ⊢ <;> omega
  have : ((c j).1 : ZMod n) = (y : ZMod n) ↔ (c j).1 = y := cast_eq_iff hj
  simp only [castC, this]

lemma leftNode_cast (x : ℤ) (o : Orient) :
    leftNode ((x : ZMod n)) o = ((leftNode x o : ℤ) : ZMod n) := by
  cases o <;> simp [leftNode]

lemma rightNode_cast (x : ℤ) (o : Orient) :
    rightNode ((x : ZMod n)) o = ((rightNode x o : ℤ) : ZMod n) := by
  cases o <;> simp [rightNode]

lemma target_cast (x : ℤ) (o : Orient) (s : ℤ) (mv : Move) :
    target ((x : ZMod n)) o s mv = ((target x o s mv : ℤ) : ZMod n) := by
  cases mv
  · rfl
  · exact leftNode_cast x o
  · exact rightNode_cast x o
  · simp only [target]; split_ifs <;> push_cast <;> rfl

lemma view_cast (hn : 3 ≤ n) {c : Config ℤ Col 2} (hc : Conn c) (i : Fin 2) (o : Orient) :
    view (castC n c) i o = view c i o := by
  have hl : occ (castC n c) (leftNode ((castC n c i).1) o) = occ c (leftNode (c i).1 o) := by
    rw [show (castC n c i).1 = ((c i).1 : ZMod n) from rfl, leftNode_cast]
    exact occ_cast hn hc (i := i) (by cases o <;> simp [leftNode])
  have hr : occ (castC n c) (rightNode ((castC n c i).1) o) = occ c (rightNode (c i).1 o) := by
    rw [show (castC n c i).1 = ((c i).1 : ZMod n) from rfl, rightNode_cast]
    exact occ_cast hn hc (i := i) (by cases o <;> simp [rightNode])
  have hm : occ (castC n c) ((castC n c i).1) = occ c (c i).1 :=
    occ_cast hn hc (i := i) (by simp)
  simp only [view, hl, hr, hm]
  rfl

lemma act_cast (hn : 3 ≤ n) {c : Config ℤ Col 2} (hc : Conn c) (i : Fin 2) :
    act A (castC n c) i = act A c i := by
  unfold act; rw [view_cast hn hc, view_cast hn hc]

lemma noEnabled_cast (hn : 3 ≤ n) {c : Config ℤ Col 2} (hc : Conn c) :
    NoEnabled A (castC n c) ↔ NoEnabled A c := by
  unfold NoEnabled; simp only [act_cast hn hc]

/-- **Locality** (the proof of Theorem 8: "as long as two robots keep connected, they do not
recognize the difference between `R₁` and `R₂`"). -/
lemma stepS_cast (hn : 3 ≤ n) {c : Config ℤ Col 2} (hc : Conn c) (a : Fin 2 → Bool)
    (s : Fin 2 → ℤ) : stepS A (castC n c) a s = castC n (stepS A c a s) := by
  funext i
  simp only [stepS, castC]
  split_ifs
  · unfold newPos
    rw [act_cast hn hc]
    rcases act A c i with _ | ⟨⟨col, mv⟩, o⟩
    · rfl
    · simp only [castC]; rw [target_cast]
  · rfl

/-- The execution that stays at a terminal configuration. -/
def constExec {G : Type} [CommRing G] [DecidableEq G] (c : Config G Col 2)
    (h : NoEnabled A c) : Execution A c where
  conf _ := c
  active _ _ := true
  dir _ _ := 1
  start := rfl
  step _ := by funext i; simp only [stepS, ite_true]; rw [newPos_none (h i)]
  dir_range _ _ := Or.inl rfl
  nonempty _ := ⟨0, rfl⟩
  fair _ t := ⟨t, le_rfl, rfl⟩

lemma exists_unvisited' {W : ℕ} (hn : 2 * W + 1 < n) (q : ℕ → Fin 2 → ZMod n)
    (h : ∀ t i, ∃ z : ℤ, z.natAbs ≤ W ∧ (z : ZMod n) = q t i) : ∃ x, ∀ t i, q t i ≠ x := by
  choose p hp using h
  obtain ⟨x, hx⟩ := exists_unvisited hn p (fun t i => (hp t i).1)
  exact ⟨x, fun t i h => hx t i (by rw [(hp t i).2, h])⟩

/-- **Theorem 8** (p. 8). For every algorithm for two robots (with any set of colours, even an
infinite one) respecting the §2.4 convention, and every initial configuration given as a
pattern `P` on the line, there is `N` such that on every ring of `n ≥ N` nodes some FSYNC
execution from `P` is not a terminating exploration. So no algorithm solves terminating
exploration with two robots in the FSYNC model. -/
theorem theorem8 (hA : RespectsSymmetry A) (P : Config ℤ Col 2) :
    ∃ N : ℕ, ∀ n, N ≤ n → ∃ e : Execution A (castC n P), e.IsFSYNC ∧ ¬ ExploresTerminating e := by
  let pol₁ : Config ℤ Col 2 → (Fin 2 → Bool) × (Fin 2 → ℤ) := fun _ => (fun _ => true, fun _ => 1)
  let L := runPol A pol₁ P
  have hL : ∀ t, L (t + 1) = stepS A (L t) (fun _ => true) (fun _ => 1) := fun _ => rfl
  let B := (P 0).1.natAbs + (P 1).1.natAbs
  have hbound : ∀ t i, (L t i).1.natAbs ≤ B + t := by
    intro t
    induction t with
    | zero =>
      intro i; fin_cases i <;> simp [L, runPol, B]
    | succ t ih =>
      intro i
      have h := ih i
      rw [hL]
      simp only [stepS, ite_true]
      rcases newPos_mem (A := A) (L t) i (s := 1) with h' | h' | h' <;> rw [h'] <;> omega
  -- the ring execution that follows the line run while the robots are connected
  have hstepC : ∀ n, 3 ≤ n → ∀ t, Conn (L t) →
      castC n (L (t + 1)) = stepS A (castC n (L t)) (fun _ => true) (fun _ => 1) := by
    intro n hn t hc
    rw [stepS_cast hn hc, hL]
  by_cases hall : ∀ t, Conn (L t) ∧ ¬ NoEnabled A (L t)
  · -- the robots stay connected and never terminate: the ring execution never terminates
    refine ⟨3, fun n hn => ?_⟩
    let e : Execution A (castC n P) :=
      { conf := fun t => castC n (L t)
        active := fun _ _ => true
        dir := fun _ _ => 1
        start := rfl
        step := fun t => hstepC n hn t (hall t).1
        dir_range := fun _ _ => Or.inl rfl
        nonempty := fun _ => ⟨0, rfl⟩
        fair := fun _ t => ⟨t, le_rfl, rfl⟩ }
    refine ⟨e, fun _ _ => rfl, ?_⟩
    rintro ⟨-, t₀, ht₀⟩
    have h := ht₀ t₀ le_rfl
    exact (hall t₀).2 ((noEnabled_cast hn (hall t₀).1).mp h)
  · -- `T`: the first instant at which the robots terminate or become disconnected
    push Not at hall
    classical
    let T := Nat.find hall
    have hT : Conn (L T) → NoEnabled A (L T) := Nat.find_spec hall
    have hbefore : ∀ t < T, Conn (L t) ∧ ¬ NoEnabled A (L t) := fun t ht => by
      have := Nat.find_min hall ht
      simp only [not_imp] at this
      exact this
    let W := B + T + 1
    refine ⟨2 * W + 6, fun n hn => ?_⟩
    have hn3 : 3 ≤ n := by omega
    have hrepL : ∀ t ≤ T, ∀ i, ∃ z : ℤ, z.natAbs ≤ W ∧ (z : ZMod n) = (castC n (L t) i).1 :=
      fun t ht i => ⟨(L t i).1, by have := hbound t i; omega, rfl⟩
    by_cases hc : Conn (L T)
    · -- the robots terminate at `T` after visiting at most `2 (T + 1)` nodes
      have hne : NoEnabled A (castC n (L T)) := (noEnabled_cast hn3 hc).mpr (hT hc)
      let e := glue (A := A) T (fun t => castC n (L t)) (fun _ _ => true) (fun _ _ => 1) rfl
        (fun t ht => hstepC n hn3 t (hbefore t ht).1) (fun _ _ _ => Or.inl rfl)
        (fun _ _ => ⟨0, rfl⟩) (constExec _ hne)
      refine ⟨e, glue_fsync (fun _ _ _ => rfl) (fun _ _ => rfl), ?_⟩
      obtain ⟨x, hx⟩ := exists_unvisited' (W := W) (by omega) (fun t i => (e.conf t i).1)
        (by
          intro t i
          rw [glue_conf]
          split_ifs with ht
          · exact hrepL t ht i
          · exact hrepL T le_rfl i)
      exact not_terminating_of_unvisited hx
    · -- the robots are disconnected at `T`: Lemma 5 confines them
      have hd : Disconnected (castC n (L T)) := by
        have h0 := hbound T 0
        have h1 := hbound T 1
        unfold Conn at hc
        have e : (castC n (L T) 1).1 - (castC n (L T) 0).1 =
            (((L T 1).1 - (L T 0).1 : ℤ) : ZMod n) := by simp [castC]
        refine ⟨?_, ?_, ?_⟩ <;> rw [e]
        · intro h
          have := (cast_eq_iff (a := (L T 1).1 - (L T 0).1) (b := 0) (n := n)
            (by omega)).mp (by simpa using h)
          omega
        · intro h
          have := (cast_eq_iff (a := (L T 1).1 - (L T 0).1) (b := 1) (n := n)
            (by omega)).mp (by simpa using h)
          omega
        · intro h
          have := (cast_eq_iff (a := (L T 1).1 - (L T 0).1) (b := -1) (n := n)
            (by omega)).mp (by simpa using h)
          omega
      obtain ⟨b0, b1, hb0, hb1, e₂, he₂, hin⟩ :=
        lemma5_territories (by omega) hA (castC n (L T)) hd
      let e := glue (A := A) T (fun t => castC n (L t)) (fun _ _ => true) (fun _ _ => 1) rfl
        (fun t ht => hstepC n hn3 t (hbefore t ht).1) (fun _ _ _ => Or.inl rfl)
        (fun _ _ => ⟨0, rfl⟩) e₂
      refine ⟨e, glue_fsync (fun _ _ _ => rfl) he₂, ?_⟩
      have hterr : ∀ (z : ℤ) (b y : ZMod n), (b = (z : ZMod n) - 1 ∨ b = (z : ZMod n)) →
          InT y b → z.natAbs ≤ B + T → ∃ z' : ℤ, z'.natAbs ≤ W ∧ (z' : ZMod n) = y := by
        rintro z b y (rfl | rfl) (rfl | rfl) hz
        · exact ⟨z - 1, by omega, by push_cast; ring⟩
        · exact ⟨z, by omega, by ring⟩
        · exact ⟨z, by omega, rfl⟩
        · exact ⟨z + 1, by omega, by push_cast; ring⟩
      obtain ⟨x, hx⟩ := exists_unvisited' (W := W) (by omega) (fun t i => (e.conf t i).1)
        (by
          intro t i
          rw [glue_conf]
          split_ifs with ht
          · exact hrepL t ht i
          · fin_cases i
            · exact hterr _ _ _ hb0 (hin _).1 (hbound T 0)
            · exact hterr _ _ _ hb1 (hin _).2 (hbound T 1))
      exact not_terminating_of_unvisited hx

/-- **Theorem 8**, as stated: no algorithm for two robots solves terminating exploration from
a fixed initial pattern on all large rings in the FSYNC model. -/
theorem theorem8_unsolvable (hA : RespectsSymmetry A) (P : Config ℤ Col 2) :
    ¬ ∃ N : ℕ, ∀ n, N ≤ n → SolvesFSYNC A (castC n P) ExploresTerminating := by
  rintro ⟨N₁, hN₁⟩
  obtain ⟨N₂, hN₂⟩ := theorem8 hA P
  obtain ⟨e, he, hnot⟩ := hN₂ (max N₁ N₂) (le_max_right _ _)
  exact hnot (hN₁ _ (le_max_left _ _) e he)

end Theorem8

/-! ## The algorithms of the paper; Theorem 3; the towers left out of Theorem 7 -/

section Algorithms

variable {Col : Type u}

/-- The **rules** of an algorithm, closed under the two orientations (§2.2: a robot is enabled
when its forward *or* its backward view matches a guard). -/
def close (A₀ : Algo Col) : Algo Col := fun v =>
  match A₀ v with
  | some a => some a
  | none => (A₀ v.rev).map mirrorAct

/-- A rule table is **consistent** when a view and its reverse are never given conflicting
actions. -/
def Consistent (A₀ : Algo Col) : Prop :=
  ∀ v a b, A₀ v = some a → A₀ v.rev = some b → b = mirrorAct a

@[simp] lemma mirrorAct_mirrorAct (a : Col × Move) : mirrorAct (mirrorAct a) = a := by
  simp [mirrorAct]

theorem close_wellDefined {A₀ : Algo Col} (h : Consistent A₀) : WellDefined (close A₀) := by
  intro v
  unfold close
  cases h1 : A₀ v with
  | none =>
    cases h2 : A₀ v.rev with
    | none => simp [h1, h2]
    | some b => simp [h1, h2]
  | some a =>
    cases h2 : A₀ v.rev with
    | none => simp [h1, h2]
    | some b => simp [h1, h2, h v a b h1 h2]

lemma close_of_some {A₀ : Algo Col} {v : View Col} {a : Col × Move} (h : A₀ v = some a) :
    close A₀ v = some a := by
  unfold close; rw [h]

/-- The two **colours** of the paper. -/
inductive Colour where
  | W : Colour
  | G : Colour
  deriving DecidableEq, Repr

open Colour

/-- The guard `∅ (G) W` of rule `0GW`. -/
def g0GW : View Colour := ⟨0, {G}, {W}, G⟩
/-- The guard `∅ (W) G` of rule `0WG`. -/
def g0WG : View Colour := ⟨0, {W}, {G}, W⟩

/-- The rule table of **Algorithm 1** (p. 7): `0GW : ∅ (G) W :: G, ←` and
`0WG : ∅ (W) G :: W, →`. -/
noncomputable def alg1Rules : Algo Colour := fun v =>
  open Classical in
  if v = g0GW then some (G, .left) else if v = g0WG then some (W, .right) else none

/-- **Algorithm 1** (p. 7). -/
noncomputable def algorithm1 : Algo Colour := close alg1Rules

lemma rev_ne_g0GW (v : View Colour) (h : v = g0GW ∨ v = g0WG) : v.rev ≠ g0GW ∧ v.rev ≠ g0WG := by
  rcases h with rfl | rfl <;> simp [View.rev, g0GW, g0WG]

lemma alg1Rules_consistent : Consistent alg1Rules := by
  intro v a b h1 h2
  exfalso
  have hv : v = g0GW ∨ v = g0WG := by
    unfold alg1Rules at h1; split_ifs at h1 with h h' <;> simp_all
  obtain ⟨r1, r2⟩ := rev_ne_g0GW v hv
  unfold alg1Rules at h2
  simp [r1, r2] at h2

theorem algorithm1_wellDefined : WellDefined algorithm1 := close_wellDefined alg1Rules_consistent

lemma algorithm1_0GW : algorithm1 g0GW = some (G, .left) :=
  close_of_some (by simp [alg1Rules])

lemma algorithm1_0WG : algorithm1 g0WG = some (W, .right) :=
  close_of_some (by simp [alg1Rules, g0GW, g0WG])

variable {n : ℕ}

lemma occ_two (c : Config (ZMod n) Colour 2) (x : ZMod n) :
    occ c x = (if (c 0).1 = x then {(c 0).2} else 0) + (if (c 1).1 = x then {(c 1).2} else 0) :=
  Fin.sum_univ_two _

/-- The configuration `GW` on the ring: `G` on `y`, `W` on `y + ε`. -/
def gwConf (y ε : ZMod n) : Config (ZMod n) Colour 2 := ![(y, G), (y + ε, W)]

/-- **The step of Theorem 3**: from `GW`, both robots move one step away from `W`'s side
("the robot with color `G` moves against the other robot, and the robot with color `W` moves
toward the other robot"). This holds for every algorithm that contains the rules `0GW` and
`0WG` and is well defined. -/
lemma gw_step (hn : 3 ≤ n) {A : Algo Colour} (hA : WellDefined A)
    (h1 : A g0GW = some (G, .left)) (h2 : A g0WG = some (W, .right))
    (y ε : ZMod n) (hε : ε = 1 ∨ ε = -1) (s : Fin 2 → ℤ) :
    stepS A (gwConf y ε) (fun _ => true) s = gwConf (y - ε) ε := by
  have : NeZero n := ⟨by omega⟩
  have o1 : (1 : ZMod n) ≠ 0 := zmod_one_ne_zero (by omega)
  have o2 : (2 : ZMod n) ≠ 0 := zmod_two_ne_zero hn
  have hr1 : A g0GW.rev = some (G, .right) := by rw [hA, h1]; rfl
  have hr2 : A g0WG.rev = some (W, .left) := by rw [hA, h2]; rfl
  funext i
  simp only [stepS, ite_true]
  have ne1 : ∀ z : ZMod n, z ≠ z + 1 := fun z => ne_add_one o1 z
  have ne2 : ∀ z : ZMod n, z ≠ z - 1 := fun z => ne_sub_one o1 z
  have ne3 : ∀ z : ZMod n, z + 1 ≠ z - 1 := fun z h => o2 (by linear_combination h)
  have ne4 : ∀ z : ZMod n, z - 1 ≠ z + 1 := fun z h => o2 (by linear_combination -h)
  have ne5 : ∀ z : ZMod n, z - 1 - 1 ≠ z := fun z h => o2 (by linear_combination -h)
  have ne6 : ∀ z : ZMod n, z + 1 + 1 ≠ z := fun z h => o2 (by linear_combination h)
  rcases hε with rfl | rfl
  · -- `G` on `y`, `W` on `y + 1`
    have hv0 : view (gwConf y 1) 0 .fwd = g0GW := by
      simp [view, occ_two, gwConf, leftNode, rightNode, g0GW, ne1, ne2, ne3, ne4,
        (ne1 y).symm, (ne2 y).symm]
    have hv1 : view (gwConf y 1) 1 .fwd = g0WG.rev := by
      simp [view, occ_two, gwConf, leftNode, rightNode, g0WG, View.rev, ne1, ne6,
        (ne1 y).symm, (ne1 (y + 1)).symm, (ne6 y).symm]
    fin_cases i
    · have hact : act A (gwConf y 1) 0 = some ((G, .left), .fwd) := by
        unfold act; rw [hv0, h1]
      simp only [Fin.zero_eta, Fin.isValue]
      unfold newPos; rw [hact]
      simp [gwConf, target, leftNode]
    · have hact : act A (gwConf y 1) 1 = some ((W, .left), .fwd) := by
        unfold act; rw [hv1, hr2]
      simp only [Fin.mk_one, Fin.isValue]
      unfold newPos; rw [hact]
      simp [gwConf, target, leftNode]
  · -- `G` on `y`, `W` on `y - 1`
    have hv0 : view (gwConf y (-1)) 0 .fwd = g0GW.rev := by
      simp [view, occ_two, gwConf, leftNode, rightNode, g0GW, View.rev, ne1, ne2, ne3, ne4,
        ← sub_eq_add_neg, (ne2 y).symm]
    have hv1 : view (gwConf y (-1)) 1 .fwd = g0WG := by
      simp [view, occ_two, gwConf, leftNode, rightNode, g0WG, ne2, ne5, ← sub_eq_add_neg,
        (ne2 y).symm, (ne2 (y - 1)).symm, (ne5 y).symm]
    fin_cases i
    · have hact : act A (gwConf y (-1)) 0 = some ((G, .right), .fwd) := by
        unfold act; rw [hv0, hr1]
      simp only [Fin.zero_eta, Fin.isValue]
      unfold newPos; rw [hact]
      simp [gwConf, target, rightNode]
    · have hact : act A (gwConf y (-1)) 1 = some ((W, .right), .fwd) := by
        unfold act; rw [hv1, h2]
      simp only [Fin.mk_one, Fin.isValue]
      unfold newPos; rw [hact]
      simp [gwConf, target, rightNode]

end Algorithms

section Theorem3

open Colour

variable {n : ℕ}

/-- From a `GW` configuration at time `t₀`, an FSYNC execution of an algorithm that contains
`0GW` and `0WG` sweeps the ring: at time `t₀ + t` it is `GW` shifted by `-t ε`. -/
lemma gw_run (hn : 3 ≤ n) {A : Algo Colour} (hA : WellDefined A)
    (h1 : A g0GW = some (G, .left)) (h2 : A g0WG = some (W, .right))
    {c₀ : Config (ZMod n) Colour 2} (e : Execution A c₀) (he : e.IsFSYNC) (t₀ : ℕ)
    (y ε : ZMod n) (hε : ε = 1 ∨ ε = -1) (h : e.conf t₀ = gwConf y ε) :
    ∀ t : ℕ, e.conf (t₀ + t) = gwConf (y - (t : ZMod n) * ε) ε := by
  intro t
  induction t with
  | zero => simp [h]
  | succ t ih =>
    rw [← add_assoc, e.step, ih]
    have : e.active (t₀ + t) = fun _ => true := funext (he _)
    rw [this, gw_step hn hA h1 h2 _ ε hε]
    congr 1
    push_cast; ring

lemma gw_perpetual (hn : 3 ≤ n) {A : Algo Colour} (hA : WellDefined A)
    (h1 : A g0GW = some (G, .left)) (h2 : A g0WG = some (W, .right))
    {c₀ : Config (ZMod n) Colour 2} (e : Execution A c₀) (he : e.IsFSYNC) (t₀ : ℕ)
    (y ε : ZMod n) (hε : ε = 1 ∨ ε = -1) (h : e.conf t₀ = gwConf y ε) :
    ExploresPerpetually e := by
  intro z t
  have : NeZero n := ⟨by omega⟩
  let m := ((y - z) * ε).val
  have htn : t ≤ n * t := Nat.le_mul_of_pos_left t (by omega)
  refine ⟨t₀ + (n * t + m), by omega, 0, ?_⟩
  rw [gw_run hn hA h1 h2 e he t₀ y ε hε h]
  show y - ((n * t + m : ℕ) : ZMod n) * ε = z
  push_cast
  rw [ZMod.natCast_self, zero_mul, zero_add, ZMod.natCast_zmod_val]
  rcases hε with rfl | rfl <;> ring

/-- **Theorem 3** (p. 7). With `φ = 1` and `k = 2`, Algorithm 1 solves perpetual exploration
from `GW` and `WG` (`W` on either side of `G`) for `n ≥ 3` in the FSYNC model. -/
theorem theorem3 (hn : 3 ≤ n) (y ε : ZMod n) (hε : ε = 1 ∨ ε = -1) :
    SolvesFSYNC algorithm1 (gwConf y ε) ExploresPerpetually :=
  fun e he => gw_perpetual hn algorithm1_wellDefined algorithm1_0GW algorithm1_0WG e he 0 y ε hε
    e.start

/-- The guard of a tower `{G, W}` seen by its `G` robot, with no neighbour. -/
def gTow : View Colour := ⟨0, {G} + {W}, 0, G⟩

/-- **Algorithm 1 with a tower rule**: Algorithm 1 together with
`T : ∅ (G over W) ∅ :: G, ← ∨ →` (the `G` robot of a lone tower `{G, W}` leaves it; the
movement is `← ∨ →` because the guard is symmetric, §2.4). -/
noncomputable def alg1TRules : Algo Colour := fun v =>
  open Classical in
  if v = g0GW then some (G, .left) else if v = g0WG then some (W, .right)
  else if v = gTow then some (G, .either) else none

/-- Algorithm 1 extended by the tower rule. -/
noncomputable def algorithm1T : Algo Colour := close alg1TRules

lemma tow_ne_single (c : Colour) : ({G} + {W} : Multiset Colour) ≠ {c} := by
  intro h; have := congrArg Multiset.card h; simp at this

lemma gTow_ne : gTow ≠ g0GW ∧ gTow ≠ g0WG :=
  ⟨fun h => tow_ne_single G (congrArg View.own h), fun h => tow_ne_single W (congrArg View.own h)⟩

lemma alg1TRules_consistent : Consistent alg1TRules := by
  intro v a b h1 h2
  have hv : v = g0GW ∨ v = g0WG ∨ v = gTow := by
    unfold alg1TRules at h1; split_ifs at h1 with h h' h'' <;> simp_all
  rcases hv with rfl | rfl | rfl
  · exfalso
    have hr : g0GW.rev ≠ gTow := by
      intro h; have := congrArg View.own h; simp [gTow, g0GW, View.rev] at this
    obtain ⟨r1, r2⟩ := rev_ne_g0GW g0GW (Or.inl rfl)
    unfold alg1TRules at h2; simp [r1, r2, hr] at h2
  · exfalso
    have hr : g0WG.rev ≠ gTow := by
      intro h; have := congrArg View.own h; simp [gTow, g0WG, View.rev] at this
    obtain ⟨r1, r2⟩ := rev_ne_g0GW g0WG (Or.inr rfl)
    unfold alg1TRules at h2; simp [r1, r2, hr] at h2
  · have hrev : gTow.rev = gTow := rfl
    rw [hrev] at h2
    rw [h1] at h2
    cases h2
    unfold alg1TRules at h1
    simp only [gTow_ne.1, gTow_ne.2, ite_false, ite_true] at h1
    cases h1
    rfl

theorem algorithm1T_wellDefined : WellDefined algorithm1T :=
  close_wellDefined alg1TRules_consistent

lemma algorithm1T_0GW : algorithm1T g0GW = some (G, .left) :=
  close_of_some (by simp [alg1TRules])

lemma algorithm1T_0WG : algorithm1T g0WG = some (W, .right) :=
  close_of_some (by simp [alg1TRules, g0GW, g0WG])

/-- The **tower** configuration `{G, W}` on node `x`. -/
def towerConf (x : ZMod n) : Config (ZMod n) Colour 2 := ![(x, G), (x, W)]

lemma tower_views (hn : 3 ≤ n) (x : ZMod n) (o : Orient) :
    view (towerConf x) 0 o = gTow ∧ view (towerConf x) 1 o = ⟨0, {G} + {W}, 0, W⟩ := by
  have o1 : (1 : ZMod n) ≠ 0 := zmod_one_ne_zero (by omega)
  have a1 : x ≠ x + 1 := ne_add_one o1 x
  have a2 : x ≠ x - 1 := ne_sub_one o1 x
  cases o <;> simp [view, occ_two, towerConf, leftNode, rightNode, gTow, a1, a2]

/-- The tower `{G, W}` is a solvable configuration: Algorithm 1 with the tower rule solves
perpetual exploration from it, for every `n ≥ 3`. -/
theorem tower_solvable (hn : 3 ≤ n) (x : ZMod n) :
    SolvesFSYNC algorithm1T (towerConf x) ExploresPerpetually := by
  intro e he
  have o1 : (1 : ZMod n) ≠ 0 := zmod_one_ne_zero (by omega)
  obtain ⟨v0, v1⟩ := tower_views hn x .fwd
  obtain ⟨v0b, v1b⟩ := tower_views hn x .bwd
  have hW : alg1TRules ⟨0, {G} + {W}, 0, W⟩ = none := by
    have n1 : (⟨0, {G} + {W}, 0, W⟩ : View Colour) ≠ g0GW :=
      fun h => tow_ne_single G (congrArg View.own h)
    have n2 : (⟨0, {G} + {W}, 0, W⟩ : View Colour) ≠ g0WG :=
      fun h => tow_ne_single W (congrArg View.own h)
    have n3 : (⟨0, {G} + {W}, 0, W⟩ : View Colour) ≠ gTow := by
      intro h; have := congrArg View.colour h; simp [gTow] at this
    unfold alg1TRules
    rw [ite_eq_right n1, ite_eq_right n2, ite_eq_right n3]
  have hW' : algorithm1T ⟨0, {G} + {W}, 0, W⟩ = none := by
    unfold algorithm1T close; rw [hW]; simp only [View.rev]; rw [hW]; rfl
  have hact0 : act algorithm1T (towerConf x) 0 = some ((G, .either), .fwd) := by
    have hT : algorithm1T gTow = some (G, .either) := by
      apply close_of_some
      unfold alg1TRules
      rw [ite_eq_right gTow_ne.1, ite_eq_right gTow_ne.2, ite_eq_left rfl]
    unfold act; rw [v0, hT]
  have hact1 : act algorithm1T (towerConf x) 1 = none := by
    unfold act; rw [v1, hW', v1b, hW']; rfl
  let σ : ZMod n := if e.dir 0 0 = 1 then 1 else -1
  have hσ : σ = 1 ∨ σ = -1 := by
    simp only [σ]; split_ifs <;> simp
  have hc1 : e.conf 1 = gwConf (x + σ) (-σ) := by
    rw [e.step, e.start]
    have : e.active 0 = fun _ => true := funext (he 0)
    rw [this]
    funext i
    fin_cases i
    · simp only [stepS, ite_true, Fin.zero_eta, Fin.isValue]
      unfold newPos; rw [hact0]
      simp only [target, towerConf, gwConf, σ]
      split_ifs <;> simp [sub_eq_add_neg]
    · simp only [stepS, ite_true, Fin.mk_one, Fin.isValue]
      rw [newPos_none hact1]
      simp [towerConf, gwConf]
  exact gw_perpetual hn algorithm1T_wellDefined algorithm1T_0GW algorithm1T_0WG e he 1 _ _
    (by rcases hσ with h | h <;> simp [h]) hc1

/-- Algorithm 1 does not solve perpetual exploration from the tower `{G, W}`: no robot is
ever enabled. -/
theorem algorithm1_not_tower (hn : 3 ≤ n) (x : ZMod n) :
    ¬ SolvesFSYNC algorithm1 (towerConf x) ExploresPerpetually := by
  have o1 : (1 : ZMod n) ≠ 0 := zmod_one_ne_zero (by omega)
  have hnone : ∀ v : View Colour, v.own = {G} + {W} → v.rev = v → algorithm1 v = none := by
    intro v hown hrev
    have n1 : v ≠ g0GW := by intro h; rw [h] at hown; exact tow_ne_single G hown.symm
    have n2 : v ≠ g0WG := by intro h; rw [h] at hown; exact tow_ne_single W hown.symm
    have h0 : alg1Rules v = none := by
      unfold alg1Rules; rw [ite_eq_right n1, ite_eq_right n2]
    unfold algorithm1 close; rw [h0, hrev, h0]; rfl
  have hne : NoEnabled algorithm1 (towerConf x) := by
    obtain ⟨v0, v1⟩ := tower_views hn x .fwd
    obtain ⟨v0b, v1b⟩ := tower_views hn x .bwd
    refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
    · unfold act
      rw [v0, hnone gTow rfl rfl, v0b, hnone gTow rfl rfl]; rfl
    · unfold act
      rw [v1, hnone _ rfl rfl, v1b, hnone _ rfl rfl]; rfl
  intro hs
  have hp := hs (constExec (towerConf x) hne) (fun _ _ => rfl)
  obtain ⟨t, -, i, hi⟩ := hp (x + 1) 0
  fin_cases i <;> simp [constExec, towerConf] at hi <;> exact o1 hi

/-- **Theorem 7** (p. 8) **does not hold as stated**: on every ring of `n ≥ 3` nodes (in
particular `n ≥ 6`), the tower `{G, W}` is solvable for perpetual exploration but Algorithm 1
does not solve it, so Algorithm 1 is not universal. (The paper's list of solvable
configurations, `Cs = {GW, WG}`, omits the towers; Lemmas 5 and 6 cover the disconnected
configurations and `GG`, `WW` only.) -/
theorem theorem7_fails (hn : 3 ≤ n) :
    ¬ ∀ c₀ : Config (ZMod n) Colour 2,
      (∃ A' : Algo Colour, WellDefined A' ∧ SolvesFSYNC A' c₀ ExploresPerpetually) →
        SolvesFSYNC algorithm1 c₀ ExploresPerpetually := by
  intro h
  exact algorithm1_not_tower hn 0 (h _ ⟨algorithm1T, algorithm1T_wellDefined,
    tower_solvable hn 0⟩)

end Theorem3

/-! ## Theorem 9: Algorithm 2 (three robots, terminating exploration) -/

section Theorem9

open Colour

variable {n : ℕ}

/-- The guard `∅ (W) W` of rule `0WW`. -/
def g0WW : View Colour := ⟨0, {W}, {W}, W⟩
/-- The guard `G (W) W` of rule `GWW`. -/
def gGWW : View Colour := ⟨{G}, {W}, {W}, W⟩
/-- The guard `G (W) G` of rule `GWG`. -/
def gGWG : View Colour := ⟨{G}, {W}, {G}, W⟩

/-- The rule table of **Algorithm 2** (p. 9):
`0GW : ∅ (G) W :: G, ←`, `0WG : ∅ (W) G :: W, →`, `0WW : ∅ (W) W :: G, ⊥`,
`GWW : G (W) W :: W, ←`, `GWG : G (W) G :: W, ← ∨ →`. -/
noncomputable def alg2Rules : Algo Colour := fun v =>
  open Classical in
  if v = g0GW then some (G, .left) else if v = g0WG then some (W, .right)
  else if v = g0WW then some (G, .stay) else if v = gGWW then some (W, .left)
  else if v = gGWG then some (W, .either) else none

/-- **Algorithm 2** (p. 9). -/
noncomputable def algorithm2 : Algo Colour := close alg2Rules

lemma alg2Rules_none {v : View Colour} (h1 : v ≠ g0GW) (h2 : v ≠ g0WG) (h3 : v ≠ g0WW)
    (h4 : v ≠ gGWW) (h5 : v ≠ gGWG) : alg2Rules v = none := by
  unfold alg2Rules
  rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, ite_eq_right h5]

lemma alg2Rules_consistent : Consistent alg2Rules := by
  intro v a b h1 h2
  unfold alg2Rules at h1
  split_ifs at h1 with c1 c2 c3 c4 c5 <;> subst v <;> cases h1
  · exfalso; rw [alg2Rules_none] at h2 <;> first | cases h2 | simp [View.rev, g0GW, g0WG, g0WW, gGWW, gGWG]
  · exfalso; rw [alg2Rules_none] at h2 <;> first | cases h2 | simp [View.rev, g0GW, g0WG, g0WW, gGWW, gGWG]
  · exfalso; rw [alg2Rules_none] at h2 <;> first | cases h2 | simp [View.rev, g0GW, g0WG, g0WW, gGWW, gGWG]
  · exfalso; rw [alg2Rules_none] at h2 <;> first | cases h2 | simp [View.rev, g0GW, g0WG, g0WW, gGWW, gGWG]
  · have hr : gGWG.rev = gGWG := rfl
    rw [hr] at h2
    unfold alg2Rules at h2
    rw [ite_eq_right c1, ite_eq_right c2, ite_eq_right c3, ite_eq_right c4, ite_eq_left rfl] at h2
    cases h2; rfl

theorem algorithm2_wellDefined : WellDefined algorithm2 := close_wellDefined alg2Rules_consistent

lemma algorithm2_none {v : View Colour} (h : alg2Rules v = none) (h' : alg2Rules v.rev = none) :
    algorithm2 v = none := by
  unfold algorithm2 close; rw [h, h']; rfl

/-- The node `x + d` (`d` an integer offset). -/
def pos (x : ZMod n) (d : ℤ) : ZMod n := x + (d : ZMod n)

lemma pos_sub_one (x : ZMod n) (d : ℤ) : pos x d - 1 = pos x (d - 1) := by
  simp only [pos]; push_cast; ring

lemma pos_add_one (x : ZMod n) (d : ℤ) : pos x d + 1 = pos x (d + 1) := by
  simp only [pos]; push_cast; ring

lemma pos_eq_false {x : ZMod n} {d₁ d₂ : ℤ} (h : d₁ ≠ d₂) (hn : (d₁ - d₂).natAbs < n) :
    (pos x d₁ = pos x d₂) = False := by
  simp only [pos, add_right_inj, eq_iff_iff, iff_false]
  intro h'; exact h ((cast_eq_iff hn).mp h')

lemma pos_eq_true {x : ZMod n} {d₁ d₂ : ℤ} (h : d₁ = d₂) : (pos x d₁ = pos x d₂) = True := by
  subst h; simp

lemma pos_eq_true_n {x : ZMod n} {d₁ d₂ : ℤ} (h : d₁ = d₂ + n) : (pos x d₁ = pos x d₂) = True := by
  subst h; simp [pos]

lemma pos_eq_true_n' {x : ZMod n} {d₁ d₂ : ℤ} (h : d₂ = d₁ + n) : (pos x d₁ = pos x d₂) = True := by
  subst h; simp [pos]

lemma occ_three (c : Config (ZMod n) Colour 3) (y : ZMod n) :
    occ c y = (if (c 0).1 = y then {(c 0).2} else 0) + (if (c 1).1 = y then {(c 1).2} else 0) +
      (if (c 2).1 = y then {(c 2).2} else 0) :=
  Fin.sum_univ_three _

/-- The initial configuration `GWW`. -/
def c2init (x : ZMod n) : Config (ZMod n) Colour 3 := ![(pos x 0, G), (pos x 1, W), (pos x 2, W)]

/-- The configuration after `t ≥ 1` rounds: the pair `GW` has moved `t` steps, `G` waits. -/
def c2 (x : ZMod n) (t : ℕ) : Config (ZMod n) Colour 3 :=
  ![(pos x (-t), G), (pos x (1 - t), W), (pos x 2, G)]

/-- The terminal configuration: the tower `{G, W}` next to `G`. -/
def c2fin (x : ZMod n) (t : ℕ) : Config (ZMod n) Colour 3 :=
  ![(pos x (-t), G), (pos x (-t), W), (pos x 2, G)]

lemma newPos_fwd {G : Type} [CommRing G] [DecidableEq G] {Col : Type u} {k : ℕ} {A : Algo Col}
    {c : Config G Col k} {i : Fin k} {v : View Col} {a : Col × Move}
    (hv : view c i .fwd = v) (h : A v = some a) (s : ℤ) :
    newPos A c i s = (target (c i).1 .fwd s a.2, a.1) := by
  unfold newPos act; rw [hv, h]

lemma newPos_stays {G : Type} [CommRing G] [DecidableEq G] {Col : Type u} {k : ℕ} {A : Algo Col}
    {c : Config G Col k} {i : Fin k} {v : View Col}
    (hv : view c i .fwd = v) (h : A v = none) (h' : A v.rev = none) (s : ℤ) :
    newPos A c i s = c i := by
  apply newPos_none; unfold act; rw [hv, h, view_bwd, hv, h']; rfl

lemma act_none_of {G : Type} [CommRing G] [DecidableEq G] {Col : Type u} {k : ℕ} {A : Algo Col}
    {c : Config G Col k} {i : Fin k} {v : View Col}
    (hv : view c i .fwd = v) (h : A v = none) (h' : A v.rev = none) : act A c i = none := by
  unfold act; rw [hv, h, view_bwd, hv, h']; rfl

lemma config3_ext {c d : Config (ZMod n) Colour 3} (h0 : c 0 = d 0) (h1 : c 1 = d 1)
    (h2 : c 2 = d 2) : c = d := by
  funext i; fin_cases i <;> assumption

lemma a2_0GW : algorithm2 g0GW = some (G, .left) := close_of_some (by simp [alg2Rules])

lemma a2_GWW : algorithm2 gGWW = some (W, .left) :=
  close_of_some (by simp [alg2Rules, g0GW, g0WG, g0WW, gGWW])

lemma a2_0WW : algorithm2 g0WW = some (G, .stay) :=
  close_of_some (by simp [alg2Rules, g0GW, g0WG, g0WW])

lemma a2_0WG : algorithm2 g0WG = some (W, .right) :=
  close_of_some (by simp [alg2Rules, g0GW, g0WG])

lemma a2_0WWrev : algorithm2 g0WW.rev = some (G, .stay) := by
  rw [algorithm2_wellDefined, a2_0WW]; rfl

lemma a2_0WGrev : algorithm2 g0WG.rev = some (W, .left) := by
  rw [algorithm2_wellDefined, a2_0WG]; rfl

@[simp] lemma cons_ne_single (a b c : Colour) : (a ::ₘ ({b} : Multiset Colour)) ≠ {c} := by
  intro h; have := congrArg Multiset.card h; simp at this

/-- A view that matches no guard of Algorithm 2, in either orientation. -/
lemma a2_none (v : View Colour)
    (h : v ≠ g0GW ∧ v ≠ g0WG ∧ v ≠ g0WW ∧ v ≠ gGWW ∧ v ≠ gGWG)
    (h' : v.rev ≠ g0GW ∧ v.rev ≠ g0WG ∧ v.rev ≠ g0WW ∧ v.rev ≠ gGWW ∧ v.rev ≠ gGWG) :
    algorithm2 v = none ∧ algorithm2 v.rev = none := by
  have e1 := alg2Rules_none h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2
  have e2 := alg2Rules_none h'.1 h'.2.1 h'.2.2.1 h'.2.2.2.1 h'.2.2.2.2
  exact ⟨algorithm2_none e1 e2, algorithm2_none e2 (by rw [View.rev_rev]; exact e1)⟩

/-- **Round 0** (Fig. 2(d)–(e)): from `GWW`, `G` and the middle `W` move away from the last
`W`, which turns `G`. -/
lemma alg2_round0 (hn : 4 ≤ n) (x : ZMod n) (s : Fin 3 → ℤ) :
    stepS algorithm2 (c2init x) (fun _ => true) s = c2 x 1 := by
  have hv0 : view (c2init x) 0 .fwd = g0GW := by
    simp (disch := omega) [view, occ_three, c2init, leftNode, rightNode, pos_sub_one,
      pos_add_one, pos_eq_false, pos_eq_true, g0GW]
  have hv1 : view (c2init x) 1 .fwd = gGWW := by
    simp (disch := omega) [view, occ_three, c2init, leftNode, rightNode, pos_sub_one,
      pos_add_one, pos_eq_false, pos_eq_true, gGWW]
  have hv2 : view (c2init x) 2 .fwd = g0WW.rev := by
    simp (disch := omega) [view, occ_three, c2init, leftNode, rightNode, pos_sub_one,
      pos_add_one, pos_eq_false, pos_eq_true, g0WW, View.rev]
  apply config3_ext <;> simp only [stepS, ite_true]
  · rw [newPos_fwd hv0 a2_0GW]
    simp [c2init, c2, target, leftNode, pos_sub_one]
  · rw [newPos_fwd hv1 a2_GWW]
    simp [c2init, c2, target, leftNode, pos_sub_one]
  · rw [newPos_fwd hv2 a2_0WWrev]
    simp [c2init, c2, target]

/-- **Round `t`** (Fig. 2(e)–(f)): the pair `GW` moves one step, `G` waits. -/
lemma alg2_round (x : ZMod n) {t : ℕ} (ht1 : 1 ≤ t) (ht : t + 4 ≤ n) (s : Fin 3 → ℤ) :
    stepS algorithm2 (c2 x t) (fun _ => true) s = c2 x (t + 1) := by
  have hv0 : view (c2 x t) 0 .fwd = g0GW := by
    simp (disch := omega) [view, occ_three, c2, leftNode, rightNode, pos_sub_one,
      pos_add_one, pos_eq_false, pos_eq_true, g0GW]
  have hv1 : view (c2 x t) 1 .fwd = g0WG.rev := by
    simp (disch := omega) [view, occ_three, c2, leftNode, rightNode, pos_sub_one,
      pos_add_one, pos_eq_false, pos_eq_true, g0WG, View.rev]
  have hv2 : view (c2 x t) 2 .fwd = ⟨0, {G}, 0, G⟩ := by
    simp (disch := omega) [view, occ_three, c2, leftNode, rightNode, pos_sub_one,
      pos_add_one, pos_eq_false, pos_eq_true]
  obtain ⟨n2, n2'⟩ := a2_none ⟨0, {G}, 0, G⟩
    (by simp [g0GW, g0WG, g0WW, gGWW, gGWG]) (by simp [View.rev, g0GW, g0WG, g0WW, gGWW, gGWG])
  apply config3_ext <;> simp only [stepS, ite_true]
  · rw [newPos_fwd hv0 a2_0GW]
    simp only [c2, target, leftNode, pos_sub_one, Matrix.cons_val_zero]
    congr 2; push_cast; ring
  · rw [newPos_fwd hv1 a2_0WGrev]
    simp only [c2, target, leftNode, pos_sub_one, Matrix.cons_val_one, Matrix.cons_val_zero]
    congr 2; push_cast; ring
  · rw [newPos_stays hv2 n2 n2']
    simp [c2]

/-- **The last round** (Fig. 2(f)–(g)): `W` joins `G`, forming a tower next to the waiting `G`. -/
lemma alg2_last (hn : 4 ≤ n) (x : ZMod n) {t : ℕ} (ht : t + 3 = n)
    (s : Fin 3 → ℤ) : stepS algorithm2 (c2 x t) (fun _ => true) s = c2fin x t := by
  have hv0 : view (c2 x t) 0 .fwd = ⟨{G}, {G}, {W}, G⟩ := by
    simp (disch := omega) [view, occ_three, c2, leftNode, rightNode, pos_sub_one,
      pos_add_one, pos_eq_false, pos_eq_true, pos_eq_true_n, pos_eq_true_n']
  have hv1 : view (c2 x t) 1 .fwd = g0WG.rev := by
    simp (disch := omega) [view, occ_three, c2, leftNode, rightNode, pos_sub_one,
      pos_add_one, pos_eq_false, pos_eq_true, pos_eq_true_n, pos_eq_true_n', g0WG, View.rev]
  have hv2 : view (c2 x t) 2 .fwd = ⟨0, {G}, {G}, G⟩ := by
    simp (disch := omega) [view, occ_three, c2, leftNode, rightNode, pos_sub_one,
      pos_add_one, pos_eq_false, pos_eq_true, pos_eq_true_n, pos_eq_true_n']
  obtain ⟨n0, n0'⟩ := a2_none ⟨{G}, {G}, {W}, G⟩
    (by simp [g0GW, g0WG, g0WW, gGWW, gGWG]) (by simp [View.rev, g0GW, g0WG, g0WW, gGWW, gGWG])
  obtain ⟨n2, n2'⟩ := a2_none ⟨0, {G}, {G}, G⟩
    (by simp [g0GW, g0WG, g0WW, gGWW, gGWG]) (by simp [View.rev, g0GW, g0WG, g0WW, gGWW, gGWG])
  apply config3_ext <;> simp only [stepS, ite_true]
  · rw [newPos_stays hv0 n0 n0']; simp [c2, c2fin]
  · rw [newPos_fwd hv1 a2_0WGrev]
    simp only [c2, c2fin, target, leftNode, pos_sub_one, Matrix.cons_val_one,
      Matrix.cons_val_zero]
    congr 2; ring
  · rw [newPos_stays hv2 n2 n2']; simp [c2, c2fin]

/-- **Termination** (Fig. 2(g)): no robot is enabled. -/
lemma alg2_terminal (hn : 4 ≤ n) (x : ZMod n) {t : ℕ} (ht : t + 3 = n) :
    NoEnabled algorithm2 (c2fin x t) := by
  have hv0 : view (c2fin x t) 0 .fwd = ⟨{G}, {G} + {W}, 0, G⟩ := by
    simp (disch := omega) [view, occ_three, c2fin, leftNode, rightNode, pos_sub_one,
      pos_add_one, pos_eq_false, pos_eq_true, pos_eq_true_n, pos_eq_true_n']
  have hv1 : view (c2fin x t) 1 .fwd = ⟨{G}, {G} + {W}, 0, W⟩ := by
    simp (disch := omega) [view, occ_three, c2fin, leftNode, rightNode, pos_sub_one,
      pos_add_one, pos_eq_false, pos_eq_true, pos_eq_true_n, pos_eq_true_n']
  have hv2 : view (c2fin x t) 2 .fwd = ⟨0, {G}, {G} + {W}, G⟩ := by
    simp (disch := omega) [view, occ_three, c2fin, leftNode, rightNode, pos_sub_one,
      pos_add_one, pos_eq_false, pos_eq_true, pos_eq_true_n, pos_eq_true_n']
  obtain ⟨n0, n0'⟩ := a2_none ⟨{G}, {G} + {W}, 0, G⟩
    (by simp [g0GW, g0WG, g0WW, gGWW, gGWG]) (by simp [View.rev, g0GW, g0WG, g0WW, gGWW, gGWG])
  obtain ⟨n1, n1'⟩ := a2_none ⟨{G}, {G} + {W}, 0, W⟩
    (by simp [g0GW, g0WG, g0WW, gGWW, gGWG]) (by simp [View.rev, g0GW, g0WG, g0WW, gGWW, gGWG])
  obtain ⟨n2, n2'⟩ := a2_none ⟨0, {G}, {G} + {W}, G⟩
    (by simp [g0GW, g0WG, g0WW, gGWW, gGWG]) (by simp [View.rev, g0GW, g0WG, g0WW, gGWW, gGWG])
  intro i
  fin_cases i
  · exact act_none_of hv0 n0 n0'
  · exact act_none_of hv1 n1 n1'
  · exact act_none_of hv2 n2 n2'

/-- **Theorem 9** (p. 9), for the initial configuration `GWW`. With `φ = 1` and `k = 3`,
Algorithm 2 solves terminating exploration from `GWW` for every `n ≥ 4` in the FSYNC model:
every FSYNC execution visits every node and reaches, after `n - 2` rounds, a configuration in
which no robot is enabled. -/
theorem theorem9 (hn : 4 ≤ n) (x : ZMod n) :
    SolvesFSYNC algorithm2 (c2init x) ExploresTerminating := by
  intro e he
  have hact : ∀ t, e.active t = fun _ => true := fun t => funext (he t)
  have h1 : e.conf 1 = c2 x 1 := by rw [e.step, hact, e.start, alg2_round0 hn]
  have hmid : ∀ j, j + 4 ≤ n → e.conf (j + 1) = c2 x (j + 1) := by
    intro j
    induction j with
    | zero => intro _; exact h1
    | succ j ih =>
      intro hj
      rw [e.step, hact, ih (by omega), alg2_round x (by omega) (by omega)]
  have hlast : ∀ j, e.conf (n - 2 + j) = c2fin x (n - 3) := by
    intro j
    induction j with
    | zero =>
      have : n - 2 + 0 = (n - 4 + 1) + 1 := by omega
      rw [this, e.step, hact, hmid (n - 4) (by omega), show n - 4 + 1 = n - 3 by omega,
        alg2_last hn x (by omega)]
    | succ j ih =>
      rw [← add_assoc, e.step, hact, ih]
      funext i
      simp only [stepS, ite_true]
      exact newPos_none (alg2_terminal hn x (by omega) i) _
  refine ⟨?_, n - 2, fun t ht => ?_⟩
  · intro z
    have : NeZero n := ⟨by omega⟩
    set j := (x - z).val with hj
    have hjn : j < n := ZMod.val_lt _
    have hz : z = x - (j : ZMod n) := by rw [hj, ZMod.natCast_zmod_val]; ring
    by_cases h0 : j = 0
    · exact ⟨0, 0, by rw [e.start, hz, h0]; simp [c2init, pos]⟩
    by_cases h1' : j = n - 1
    · refine ⟨0, 1, ?_⟩
      rw [e.start, hz, h1']
      simp only [c2init, pos, Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [Nat.cast_sub (by omega), ZMod.natCast_self]; push_cast; ring
    by_cases h2 : j = n - 2
    · refine ⟨0, 2, ?_⟩
      rw [e.start, hz, h2]
      simp only [c2init, pos]
      rw [Nat.cast_sub (by omega), ZMod.natCast_self]
      simp
    · refine ⟨j, 0, ?_⟩
      obtain ⟨j', hj'⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      rw [hj'] at hz
      rw [hj', hmid j' (by omega), hz]
      simp [c2, pos, sub_eq_add_neg]
  · obtain ⟨j, rfl⟩ : ∃ j, t = n - 2 + j := ⟨t - (n - 2), by omega⟩
    rw [hlast j]
    exact alg2_terminal hn x (by omega)

end Theorem9

/-! ## Theorem 13 (SSYNC part): Algorithm 3, three robots, perpetual exploration -/

section Theorem13

open Colour

variable {n : ℕ}

/-- The guard `∅ (G) W` of rule `0GW` of Algorithm 3 (same guard as in Algorithm 1). -/
def h0GW : View Colour := ⟨0, {G}, {W}, G⟩
/-- The guard of rule `0TW`: an empty node, the tower `{G, W}` (own colour `W`), a `W`. -/
def h0TW : View Colour := ⟨0, {G} + {W}, {W}, W⟩
/-- The guard of rule `0TG`: an empty node, the tower `{W, G}` (own colour `G`), a `G`. -/
def h0TG : View Colour := ⟨0, {G} + {W}, {G}, G⟩
/-- The guard `∅ (W) G` of rule `0WG`. -/
def h0WG : View Colour := ⟨0, {W}, {G}, W⟩

/-- The rule table of **Algorithm 3** (p. 11): `0GW : ∅ (G) W :: G, →`,
`0TW : ∅ (G over W) W :: G, →`, `0TG : ∅ (W over G) G :: W, ←`, `0WG : ∅ (W) G :: W, →`. -/
noncomputable def alg3Rules : Algo Colour := fun v =>
  open Classical in
  if v = h0GW then some (G, .right) else if v = h0TW then some (G, .right)
  else if v = h0TG then some (W, .left) else if v = h0WG then some (W, .right) else none

/-- **Algorithm 3** (p. 11). -/
noncomputable def algorithm3 : Algo Colour := close alg3Rules

lemma alg3Rules_none {v : View Colour} (h1 : v ≠ h0GW) (h2 : v ≠ h0TW) (h3 : v ≠ h0TG)
    (h4 : v ≠ h0WG) : alg3Rules v = none := by
  unfold alg3Rules
  rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4]

@[simp] lemma cons_swap_WG : (W ::ₘ ({G} : Multiset Colour)) = G ::ₘ {W} :=
  Multiset.cons_swap _ _ _

lemma alg3Rules_consistent : Consistent alg3Rules := by
  intro v a b h1 h2
  exfalso
  unfold alg3Rules at h1
  split_ifs at h1 with c1 c2 c3 c4 <;> subst v <;> cases h1 <;>
    rw [alg3Rules_none] at h2 <;>
    first | cases h2 | simp [View.rev, h0GW, h0TW, h0TG, h0WG]

theorem algorithm3_wellDefined : WellDefined algorithm3 := close_wellDefined alg3Rules_consistent

lemma a3_none (v : View Colour) (h : v ≠ h0GW ∧ v ≠ h0TW ∧ v ≠ h0TG ∧ v ≠ h0WG)
    (h' : v.rev ≠ h0GW ∧ v.rev ≠ h0TW ∧ v.rev ≠ h0TG ∧ v.rev ≠ h0WG) :
    algorithm3 v = none ∧ algorithm3 v.rev = none := by
  have e1 := alg3Rules_none h.1 h.2.1 h.2.2.1 h.2.2.2
  have e2 := alg3Rules_none h'.1 h'.2.1 h'.2.2.1 h'.2.2.2
  refine ⟨?_, ?_⟩
  · unfold algorithm3 close; rw [e1, e2]; rfl
  · unfold algorithm3 close; rw [e2, View.rev_rev, e1]; rfl

lemma a3_0GWrev : algorithm3 h0GW.rev = some (G, .left) := by
  rw [algorithm3_wellDefined, show algorithm3 h0GW = some (G, .right) from
    close_of_some (by simp [alg3Rules])]; rfl

lemma a3_0TWrev : algorithm3 h0TW.rev = some (G, .left) := by
  rw [algorithm3_wellDefined, show algorithm3 h0TW = some (G, .right) from
    close_of_some (by simp [alg3Rules, h0GW, h0TW])]; rfl

lemma a3_0TG : algorithm3 h0TG = some (W, .left) :=
  close_of_some (by simp [alg3Rules, h0GW, h0TW, h0TG])

/-- Phase (a), `WWG`: `W` (robot `u`) on `b`, `W` (robot `v`) on `b + 1`, `G` (robot 2) on
`b + 2`. -/
def sA (x : ZMod n) (b : ℤ) (u v : Fin 3) : Config (ZMod n) Colour 3 := fun i =>
  if i = u then (pos x b, W) else if i = v then (pos x (b + 1), W) else (pos x (b + 2), G)

/-- Phase (b): `G` has joined the second `W` (a tower `{W, G}` on `b + 1`). -/
def sB (x : ZMod n) (b : ℤ) (u v : Fin 3) : Config (ZMod n) Colour 3 := fun i =>
  if i = u then (pos x b, W) else if i = v then (pos x (b + 1), W) else (pos x (b + 1), G)

/-- Phase (c): robot `v`, now `G`, has joined robot `u` (a tower `{W, G}` on `b`). -/
def sC (x : ZMod n) (b : ℤ) (u v : Fin 3) : Config (ZMod n) Colour 3 := fun i =>
  if i = u then (pos x b, W) else if i = v then (pos x b, G) else (pos x (b + 1), G)

/-- A round in which only robot `j` is enabled: the configuration becomes `c'` if `j` is
activated, and does not change otherwise. -/
lemma step_one {k : ℕ} {A : Algo Colour} (c c' : Config (ZMod n) Colour k) (j : Fin k)
    (a : Fin k → Bool) (s : Fin k → ℤ) (hj : newPos A c j (s j) = c' j)
    (hother : ∀ i, i ≠ j → newPos A c i (s i) = c i ∧ c' i = c i) :
    stepS A c a s = if a j then c' else c := by
  funext i
  by_cases hi : i = j
  · subst hi
    simp only [stepS]
    split_ifs <;> simp_all
  · obtain ⟨h1, h2⟩ := hother i hi
    simp only [stepS, h1]
    split_ifs <;> simp_all

/-- **Phase (a) → (b)** (Fig. 3(a)–(b)): only `G` is enabled (rule `0GW`); it moves towards
the second `W`. -/
lemma alg3_A (hn : 4 ≤ n) (x : ZMod n) (b : ℤ) {u v : Fin 3}
    (huv : (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0)) (a : Fin 3 → Bool) (s : Fin 3 → ℤ) :
    stepS algorithm3 (sA x b u v) a s = if a 2 then sB x b u v else sA x b u v := by
  have hv2 : view (sA x b u v) 2 .fwd = h0GW.rev := by
    rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp (disch := omega) [view, occ_three, sA, leftNode, rightNode, pos_sub_one,
      pos_add_one, pos_eq_false, pos_eq_true, h0GW, View.rev]
  have hvu : view (sA x b u v) u .fwd = ⟨0, {W}, {W}, W⟩ := by
    rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp (disch := omega) [view, occ_three, sA, leftNode, rightNode, pos_sub_one,
      pos_add_one, pos_eq_false, pos_eq_true]
  have hvv : view (sA x b u v) v .fwd = ⟨{W}, {W}, {G}, W⟩ := by
    rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp (disch := omega) [view, occ_three, sA, leftNode, rightNode, pos_sub_one,
      pos_add_one, pos_eq_false, pos_eq_true]
  obtain ⟨nu, nu'⟩ := a3_none ⟨0, {W}, {W}, W⟩
    (by simp [h0GW, h0TW, h0TG, h0WG]) (by simp [View.rev, h0GW, h0TW, h0TG, h0WG])
  obtain ⟨nv, nv'⟩ := a3_none ⟨{W}, {W}, {G}, W⟩
    (by simp [h0GW, h0TW, h0TG, h0WG]) (by simp [View.rev, h0GW, h0TW, h0TG, h0WG])
  have h2 : newPos algorithm3 (sA x b u v) 2 (s 2) = sB x b u v 2 := by
    rw [newPos_fwd hv2 a3_0GWrev]
    rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp (disch := omega) [sA, sB, target, leftNode, pos_sub_one, pos_eq_true]
  have hu : newPos algorithm3 (sA x b u v) u (s u) = sA x b u v u := newPos_stays hvu nu nu' _
  have hv : newPos algorithm3 (sA x b u v) v (s v) = sA x b u v v := newPos_stays hvv nv nv' _
  apply step_one _ _ 2 a s h2
  intro i hi
  have hiuv : i = u ∨ i = v := by
    rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> fin_cases i <;> simp_all
  rcases hiuv with rfl | rfl
  · exact ⟨hu, by rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [sA, sB]⟩
  · exact ⟨hv, by rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [sA, sB]⟩

/-- **Phase (b) → (c)** (Fig. 3(b)–(c)): only the `W` of the tower is enabled (rule `0TW`); it
turns `G` and moves towards the first `W`. -/
lemma alg3_B (hn : 4 ≤ n) (x : ZMod n) (b : ℤ) {u v : Fin 3}
    (huv : (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0)) (a : Fin 3 → Bool) (s : Fin 3 → ℤ) :
    stepS algorithm3 (sB x b u v) a s = if a v then sC x b u v else sB x b u v := by
  have hvv : view (sB x b u v) v .fwd = h0TW.rev := by
    rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp (disch := omega) [view, occ_three, sB, leftNode, rightNode, pos_sub_one,
      pos_add_one, pos_eq_false, pos_eq_true, h0TW, View.rev]
  have hvu : view (sB x b u v) u .fwd = ⟨0, {W}, {G} + {W}, W⟩ := by
    rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp (disch := omega) [view, occ_three, sB, leftNode, rightNode, pos_sub_one,
      pos_add_one, pos_eq_false, pos_eq_true]
  have hv2 : view (sB x b u v) 2 .fwd = ⟨{W}, {G} + {W}, 0, G⟩ := by
    rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp (disch := omega) [view, occ_three, sB, leftNode, rightNode, pos_sub_one,
      pos_add_one, pos_eq_false, pos_eq_true]
  obtain ⟨nu, nu'⟩ := a3_none ⟨0, {W}, {G} + {W}, W⟩
    (by simp [h0GW, h0TW, h0TG, h0WG]) (by simp [View.rev, h0GW, h0TW, h0TG, h0WG])
  obtain ⟨n2, n2'⟩ := a3_none ⟨{W}, {G} + {W}, 0, G⟩
    (by simp [h0GW, h0TW, h0TG, h0WG]) (by simp [View.rev, h0GW, h0TW, h0TG, h0WG])
  have hv : newPos algorithm3 (sB x b u v) v (s v) = sC x b u v v := by
    rw [newPos_fwd hvv a3_0TWrev]
    rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp (disch := omega) [sB, sC, target, leftNode, pos_sub_one, pos_eq_true]
  have hu : newPos algorithm3 (sB x b u v) u (s u) = sB x b u v u := newPos_stays hvu nu nu' _
  have h2 : newPos algorithm3 (sB x b u v) 2 (s 2) = sB x b u v 2 := newPos_stays hv2 n2 n2' _
  apply step_one _ _ v a s hv
  intro i hi
  have hiu2 : i = u ∨ i = 2 := by
    rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> fin_cases i <;> simp_all
  rcases hiu2 with rfl | rfl
  · exact ⟨hu, by rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [sB, sC]⟩
  · exact ⟨h2, by rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [sB, sC]⟩

/-- **Phase (c) → (a)** (Fig. 3(c)–(e)): only the `G` of the tower is enabled (rule `0TG`); it
turns `W` and moves away, giving `WWG` one node further, the two `W` robots exchanged. -/
lemma alg3_C (hn : 4 ≤ n) (x : ZMod n) (b : ℤ) {u v : Fin 3}
    (huv : (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0)) (a : Fin 3 → Bool) (s : Fin 3 → ℤ) :
    stepS algorithm3 (sC x b u v) a s = if a v then sA x (b - 1) v u else sC x b u v := by
  have hvv : view (sC x b u v) v .fwd = h0TG := by
    rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp (disch := omega) [view, occ_three, sC, leftNode, rightNode, pos_sub_one,
      pos_add_one, pos_eq_false, pos_eq_true, h0TG]
  have hvu : view (sC x b u v) u .fwd = ⟨0, {G} + {W}, {G}, W⟩ := by
    rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp (disch := omega) [view, occ_three, sC, leftNode, rightNode, pos_sub_one,
      pos_add_one, pos_eq_false, pos_eq_true]
  have hv2 : view (sC x b u v) 2 .fwd = ⟨{G} + {W}, {G}, 0, G⟩ := by
    rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp (disch := omega) [view, occ_three, sC, leftNode, rightNode, pos_sub_one,
      pos_add_one, pos_eq_false, pos_eq_true]
  obtain ⟨nu, nu'⟩ := a3_none ⟨0, {G} + {W}, {G}, W⟩
    (by simp [h0GW, h0TW, h0TG, h0WG]) (by simp [View.rev, h0GW, h0TW, h0TG, h0WG])
  obtain ⟨n2, n2'⟩ := a3_none ⟨{G} + {W}, {G}, 0, G⟩
    (by simp [h0GW, h0TW, h0TG, h0WG]) (by simp [View.rev, h0GW, h0TW, h0TG, h0WG])
  have hv : newPos algorithm3 (sC x b u v) v (s v) = sA x (b - 1) v u v := by
    rw [newPos_fwd hvv a3_0TG]
    rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp (disch := omega) [sA, sC, target, leftNode, pos_sub_one, pos_eq_true]
  have hu : newPos algorithm3 (sC x b u v) u (s u) = sC x b u v u := newPos_stays hvu nu nu' _
  have h2 : newPos algorithm3 (sC x b u v) 2 (s 2) = sC x b u v 2 := newPos_stays hv2 n2 n2' _
  apply step_one _ _ v a s hv
  intro i hi
  have hiu2 : i = u ∨ i = 2 := by
    rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> fin_cases i <;> simp_all
  rcases hiu2 with rfl | rfl
  · exact ⟨hu, by rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp (disch := omega) [sA, sC, pos_eq_true]⟩
  · exact ⟨h2, by rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp (disch := omega) [sA, sC, pos_eq_true]⟩

/-- **Progress under a fair SSYNC scheduler**: if only robot `j` is enabled at `c`, and its
move leads to `c'`, then every fair execution at `c` reaches `c'` later. -/
lemma progress {k : ℕ} {A : Algo Colour} {c₀ : Config (ZMod n) Colour k} (e : Execution A c₀)
    (t : ℕ) (c c' : Config (ZMod n) Colour k) (j : Fin k)
    (hstep : ∀ a s, stepS A c a s = if a j then c' else c) (hc : e.conf t = c) :
    ∃ t' > t, e.conf t' = c' := by
  classical
  have hex : ∃ m, e.active (t + m) j = true := by
    obtain ⟨t', ht', h⟩ := e.fair j t
    exact ⟨t' - t, by rw [Nat.add_sub_cancel' ht']; exact h⟩
  let m₀ := Nat.find hex
  have hm₀ : e.active (t + m₀) j = true := Nat.find_spec hex
  have hbefore : ∀ m ≤ m₀, e.conf (t + m) = c := by
    intro m
    induction m with
    | zero => intro _; exact hc
    | succ m ih =>
      intro hm
      have hnot : e.active (t + m) j = false := by
        have := Nat.find_min hex (show m < m₀ by omega)
        simpa using this
      rw [← add_assoc, e.step, ih (by omega), hstep, hnot]
      rfl
  refine ⟨t + m₀ + 1, by omega, ?_⟩
  rw [e.step, hbefore m₀ le_rfl, hstep, hm₀]
  rfl

/-- **Theorem 13** (p. 12), in the SSYNC model and from `WWG`. With `φ = 1` and `k = 3`,
Algorithm 3 solves perpetual exploration from `WWG` for every `n ≥ 4` under every fair
SSYNC scheduler. (The paper states it for the ASYNC model, which is not formalised here.) -/
theorem theorem13_ssync (hn : 4 ≤ n) (x : ZMod n) :
    SolvesSSYNC algorithm3 (sA x 0 0 1) ExploresPerpetually := by
  intro e
  -- after `L` laps, the robots form `WWG` on `-L, -L + 1, -L + 2`
  have laps : ∀ L : ℕ, ∃ t ≥ L, ∃ u v : Fin 3, ((u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0)) ∧
      e.conf t = sA x (-(L : ℤ)) u v := by
    intro L
    induction L with
    | zero => exact ⟨0, le_rfl, 0, 1, Or.inl ⟨rfl, rfl⟩, by simpa using e.start⟩
    | succ L ih =>
      obtain ⟨t, ht, u, v, huv, hc⟩ := ih
      obtain ⟨t₁, ht₁, h₁⟩ := progress e t _ _ 2 (alg3_A hn x _ huv) hc
      obtain ⟨t₂, ht₂, h₂⟩ := progress e t₁ _ _ v (alg3_B hn x _ huv) h₁
      obtain ⟨t₃, ht₃, h₃⟩ := progress e t₂ _ _ v (alg3_C hn x _ huv) h₂
      refine ⟨t₃, by omega, v, u, by tauto, ?_⟩
      rw [h₃]
      congr 1
      push_cast; ring
  intro z t
  have : NeZero n := ⟨by omega⟩
  let L := n * t + (x - z).val
  have htn : t ≤ n * t := Nat.le_mul_of_pos_left t (by omega)
  obtain ⟨t', ht', u, v, huv, hc⟩ := laps L
  refine ⟨t', by omega, u, ?_⟩
  rw [hc]
  simp only [sA, ite_true, pos]
  have hL : ((L : ℤ) : ZMod n) = x - z := by
    simp only [L]; push_cast
    rw [ZMod.natCast_self, zero_mul, zero_add, ZMod.natCast_zmod_val]
  push_cast at hL ⊢
  rw [hL]; ring

end Theorem13

/-! ## Non-vacuity: the lower bounds are tight in this model -/

section NonVacuity

open Colour

/-- The pattern `GWW` on the line. -/
def gwwLine : Config ℤ Colour 3 := ![(0, G), (1, W), (2, W)]

lemma castC_gwwLine (n : ℕ) : castC n gwwLine = c2init (0 : ZMod n) := by
  apply config3_ext <;> simp [castC, gwwLine, c2init, pos]

/-- **Theorem 8 is not vacuous**: with three robots, terminating exploration from a fixed
pattern on all large rings (the property that Theorem 8 denies to two robots) is achieved,
by Algorithm 2 (Theorem 9). -/
theorem theorem8_nonvacuous : ∃ P : Config ℤ Colour 3, ∃ N : ℕ, ∀ n, N ≤ n →
    SolvesFSYNC algorithm2 (castC n P) ExploresTerminating :=
  ⟨gwwLine, 4, fun n hn => by rw [castC_gwwLine]; exact theorem9 hn 0⟩

/-- **Lemmas 5 and 6 are not vacuous**: two robots do solve perpetual exploration in the FSYNC
model from `GW` (Theorem 3). -/
theorem lemma5_nonvacuous {n : ℕ} (hn : 3 ≤ n) : ∃ c₀ : Config (ZMod n) Colour 2,
    ∃ A : Algo Colour, WellDefined A ∧ SolvesFSYNC A c₀ ExploresPerpetually :=
  ⟨gwConf 0 1, algorithm1, algorithm1_wellDefined, theorem3 hn 0 1 (Or.inl rfl)⟩

/-- **Theorem 12 is not vacuous**: three robots do solve perpetual exploration under every
fair SSYNC scheduler (Algorithm 3, Theorem 13). -/
theorem theorem12_nonvacuous {n : ℕ} (hn : 4 ≤ n) : ∃ c₀ : Config (ZMod n) Colour 3,
    ∃ A : Algo Colour, WellDefined A ∧ SolvesSSYNC A c₀ ExploresPerpetually :=
  ⟨sA 0 0 0 1, algorithm3, algorithm3_wellDefined, theorem13_ssync hn 0⟩

end NonVacuity

end MobilityMatters.Papers.Ooshita2022Ring
