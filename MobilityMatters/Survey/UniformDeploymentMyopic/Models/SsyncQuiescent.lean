module

public import MobilityMatters.Formalization.Framework.Core
public import MobilityMatters.Formalization.Claims.UniformDeploymentMyopic.SsyncQuiescent
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.ENat.Basic

@[expose] public section

/-!
# The model of the variant `ssync-quiescent` of the family `uniform-deployment-myopic`

HAND-WRITTEN MODEL (hub task #839, 9 Dec 2026), to be registered for the generator as an entry of
`HAND_WRITTEN_MODELS` of `scripts/generate_models.py` (the patch is posted on #839); the generator
never writes over this file (it carries no generated banner).

Source: [Shibata2026Myopic] (SIROCCO 2026, LNCS 16488), §2 (pp. 511-512), Definition 2 (p. 513),
Theorem 2 (p. 513, proof omitted), Theorem 4 (p. 525; §4 intro p. 514).  The hypothesis
`φ ≥ ⌊n/k⌋` was checked on the rendered PDF pages 513-514 (pdftotext loses the floor glyphs):
p. 514 "SSYNC robots with visibility range at least ⌊n/k⌋ and 20 light colors"; p. 513
Theorem 2 "When φ < ⌊n/k⌋, there is no algorithm ...".  Source contract: hub task #895
(accepted 9 Dec 2026) and its requirements (a)-(d), copied on #839 by the coordinator.

## The paper's model and its Lean reading

| source | Lean | reading |
|---|---|---|
| ring `v0 … v(n-1)`, forward = `+1` (p. 511), common sense of direction | `World.n`, positions in `ZMod n`, `Move` | `Move.fwd` is `+1` for every robot |
| `k` robots, distinct nodes, same colour `F`, adversarial placement (p. 512) | `World.k`, `World.start`, `start_inj`, `init` | `1 ≤ k ≤ n`; every such start is an instance |
| visibility `φ`, known to the robots (p. 511) | `World.phi : ℕ∞`, `Algo.rule` receives `φ` | requirement (a): `φ` belongs to the instance, the algorithm is parametric in it |
| no knowledge of `n`, `k` (p. 511) | `Algo.rule` reads only `φ` and the view | one algorithm for every ring, team and start |
| hypothesis of Thm 4: `φ ≥ ⌊n/k⌋` | `Admits`, `Model.admits` | requirement (a): does not read the algorithm (`model_ssync_quiescent_admits_indep`) |
| luminous, finitely many colours, no other memory (p. 511) | `Algo`: `ncol`, `c0 : Fin ncol`, `rule` | requirement (b); the measure `colours` is `ncol` |
| opaque; view `((bDis,bCol),col,(fDis,fCol))` of the **adjacent** robots, `(∞,⊥)` beyond `φ` (p. 512) | `View`, `occ`, `sideOf`, `view` | requirement (b): a side is the nearest occupied node within `φ` and the set of colours shown there (towers: the paper does not define them; a tower is never uniform) |
| SSYNC: a non-empty set of robots per step, each does an atomic LCM cycle; fair (p. 512) | `Schedule`, `Fair`, `step`, `run` | the schedule is the adversary's |
| Definition 2 (p. 513), quiescent | `Solves`, `Uniform` | requirement (c): for **every** fair schedule, some round at which every forward gap is `⌊n/k⌋` or `⌈n/k⌉` and no robot moves thereafter (lights may change) |
| time and moves "not analysed" (p. 525) | `time = 0`, `timeBounded = False` | requirement (d): the rows read time only as `Bound.finite`; `agents = bits = 0` are junk values the rows do not read |

## Rows of the variant (`Formalization/Claims/UniformDeploymentMyopic/SsyncQuiescent.lean`)

| row | source | Lean | status |
|---|---|---|---|
| `obligation_Shibata2026Myopic_ssync_quiescent_0` | Thm 4, p. 525 (Lemmas 1-3, Algorithms 1-4; Lemma 2's proof omitted) | — | WITHHELD: a full verification of the paper's 20-colour protocol under fair SSYNC; not formalised here (proposed as a follow-up task on #839) |
| lower bound `visibility` (comment only, no proposition) | Thm 2, p. 513 (proof omitted) | `visibility_lb` | PROVED in the uniform reading (∀ alg ∃ instance with `φ < ⌊n/k⌋`); the per-instance reading is false (#895: `n=10, k=2, φ=4`) |
| optimality `colours` (unknown; comment only) | p. 510-511 | — | NOT STATED (text) |
| optimality `visibility` (tight; comment only) | Thms 2 and 4 | `visibility_lb` + row 0 | NOT STATED (text); lower half PROVED as above |
| `open_ssync_quiescent_uniform_deployment_myopic_0` | open question, p. 525 | — | text only (a comment in the claims file) |
| `open_ssync_quiescent_uniform_deployment_myopic_1` | p. 525 | `model_ssync_quiescent_open_1_of_row` | PROVED (CONDITIONAL: on row 0; a corollary of Thm 4, finding of #895) |
| `open_ssync_quiescent_uniform_deployment_myopic_2` | open question, p. 525 | — | text only (a comment in the claims file) |

Theorem 2's proof (`fails_B`, a new complete proof along the paper's outline "a non-uniform
initial configuration from which robots never detect the existence of an adjacent robot"):
`worldB`, `6` nodes, robots at `0, 2`, `φ = 1 < 3`.  Under FSYNC (a fair schedule) both robots
always see `(∞, ⊥)` on both sides and show the same colour (`view_blind`), so they make the same
move and the gap `2 < 3` never changes (`invB`, `notUB`).

## Sanity of the model (this file)

* `admits_worldU`, `admits_worldN`, `not_admits_worldB`: admitted and non-admitted instances;
* `stayAlg_solves_worldU`: the algorithm that never moves solves the uniform admitted world
  `worldU` under **every** fair schedule;
* `moveAlg_fails_worldU`: the algorithm that always moves forward fails it (never quiescent);
* `stayAlg_fails_worldN`: `stayAlg` fails the non-uniform admitted world `worldN`;
* `stayAlg_fails_worldB`: every algorithm fails the blind world `worldB` (Theorem 2).
-/

namespace MobilityMatters.Survey.UniformDeploymentMyopic.Models

open MobilityMatters.Formalization

namespace SsyncQuiescent

universe u

/-- A move of a robot in one activation: stay, one edge forward (`+1`, the common direction),
one edge backward. -/
inductive Move
  | stay
  | fwd
  | bwd

/-- The displacement of a move (forward is `+1` for every robot: common sense of direction). -/
def Move.toInt : Move → ℤ
  | .stay => 0
  | .fwd => 1
  | .bwd => -1

/-- An instance `(n, k, φ, C₀)`: a ring of `n` nodes `ZMod n`, `k ≥ 1` robots, `k ≤ n`, the
visibility range `φ` (known to the robots, `⊤` is infinite), and the start `C₀`, placed by the
adversary on distinct nodes.  All robots start with the algorithm's colour `F` (`Algo.c0`). -/
structure World where
  n : ℕ
  k : ℕ
  phi : ℕ∞
  start : Fin k → ZMod n
  one_le_k : 1 ≤ k
  k_le_n : k ≤ n
  start_inj : Function.Injective start

/-- What a robot sees on one side: `none` is `(∞, ⊥)`; `some (δ, S)` is the adjacent robot at
distance `δ`, `S` the colours shown at that node. -/
abbrev Side (C : Type u) := Option (ℕ × Set C)

/-- The view `((bDis, bCol), col, (fDis, fCol))` (p. 512). -/
structure View (C : Type u) where
  back : Side C
  own : C
  fwd : Side C

/-- An algorithm: a finite palette `Fin ncol`, the initial colour `F`, and the rule, which
receives the known visibility `φ` and the view, and returns the new colour and the move. -/
structure Algo where
  ncol : ℕ
  c0 : Fin ncol
  rule : ℕ∞ → View (Fin ncol) → Fin ncol × Move

/-- A configuration. -/
@[ext]
structure Config (C : Type u) (n k : ℕ) where
  pos : Fin k → ZMod n
  col : Fin k → C

variable {C : Type u} {n k : ℕ}

/-- The colours shown at distance `δ` from robot `i` in the direction `dir` (by the other
robots). -/
def occ (c : Config C n k) (i : Fin k) (dir : ZMod n) (δ : ℕ) : Set C :=
  {x | ∃ j, j ≠ i ∧ c.pos j = c.pos i + dir * (δ : ZMod n) ∧ c.col j = x}

open Classical in
/-- The nearest occupied distance within `φ` and its colours; `none` beyond `φ`. -/
noncomputable def sideOf (phi : ℕ∞) (n : ℕ) (f : ℕ → Set C) : Side C :=
  if h : ∃ δ : ℕ, 1 ≤ δ ∧ δ < n ∧ (δ : ℕ∞) ≤ phi ∧ (f δ).Nonempty then
    some (Nat.find h, f (Nat.find h))
  else none

/-- The view of robot `i`: its two adjacent robots within `φ`, in the common orientation. -/
noncomputable def view (phi : ℕ∞) (c : Config C n k) (i : Fin k) : View C :=
  ⟨sideOf phi n (occ c i (-1)), c.col i, sideOf phi n (occ c i 1)⟩

/-- One SSYNC step: the activated robots (`act i = true`) do one atomic Look-Compute-Move
cycle on the same configuration; the others keep their node and colour. -/
noncomputable def step (alg : Algo) (phi : ℕ∞) (act : Fin k → Bool)
    (c : Config (Fin alg.ncol) n k) : Config (Fin alg.ncol) n k where
  pos i := if act i then c.pos i + (((alg.rule phi (view phi c i)).2.toInt : ℤ) : ZMod n)
    else c.pos i
  col i := if act i then (alg.rule phi (view phi c i)).1 else c.col i

/-- An SSYNC schedule: the set of robots activated at each step. -/
abbrev Schedule (k : ℕ) := ℕ → Fin k → Bool

/-- A fair SSYNC schedule (p. 512): a non-empty set of robots at every step, and every robot
activated infinitely often.  The schedule is chosen by the adversary. -/
def Fair (s : Schedule k) : Prop :=
  (∀ t, ∃ i, s t i = true) ∧ ∀ i t, ∃ u, t ≤ u ∧ s u i = true

/-- The initial configuration: the start `C₀`, every light showing `F`. -/
def init (alg : Algo) (w : World) : Config (Fin alg.ncol) w.n w.k := ⟨w.start, fun _ => alg.c0⟩

/-- The execution under the schedule `s`. -/
noncomputable def run (alg : Algo) (w : World) (s : Schedule w.k) :
    ℕ → Config (Fin alg.ncol) w.n w.k
  | 0 => init alg w
  | t + 1 => step alg w.phi (s t) (run alg w s t)

/-- Uniform deployment: every forward gap is at least `⌊n/k⌋`, and some robot is within
`⌈n/k⌉`. -/
def Uniform (c : Config C n k) : Prop :=
  ∀ i, (∀ j, j ≠ i → n / k ≤ (c.pos j - c.pos i).val) ∧
    (2 ≤ k → ∃ j, j ≠ i ∧ (c.pos j - c.pos i).val ≤ (n + k - 1) / k)

/-- Definition 2 (p. 513), under SSYNC: **every** fair execution reaches a uniform
configuration after which no robot moves (lights may still change). -/
def Solves (alg : Algo) (w : World) : Prop :=
  ∀ s : Schedule w.k, Fair s → ∃ t, Uniform (run alg w s t) ∧
    ∀ u, (run alg w s (t + u)).pos = (run alg w s t).pos

/-- The hypothesis of Theorem 4 (p. 514, p. 525): `φ ≥ ⌊n/k⌋`.  It does not read the
algorithm. -/
def Admits (w : World) : Prop := ((w.n / w.k : ℕ) : ℕ∞) ≤ w.phi

/-- The FSYNC schedule: every robot at every step. -/
def fsync : Schedule k := fun _ _ => true

/-- The FSYNC schedule `fsync` is fair whenever `1 ≤ k`. At every step some robot is activated, witnessed by robot `⟨0, hk⟩`, and every robot `i` is activated at every step, in particular at step `t` itself. -/
theorem fair_fsync (hk : 1 ≤ k) : Fair (fsync : Schedule k) :=
  ⟨fun _ => ⟨⟨0, hk⟩, rfl⟩, fun _ t => ⟨t, le_rfl, rfl⟩⟩

/-! ### Theorem 2, in the uniform reading (requirement of the #895 contract) -/

/-- The positions `d, d + 2` on `6` nodes. -/
def PB (d : ZMod 6) (i : Fin 2) : ZMod 6 := d + 2 * (i.val : ZMod 6)

/-- The blind world: `6` nodes, `2` robots at `0, 2`, `φ = 1 < 3 = ⌊6/2⌋`. -/
abbrev worldB : World where
  n := 6
  k := 2
  phi := 1
  start := PB 0
  one_le_k := by norm_num
  k_le_n := by norm_num
  start_inj := by unfold Function.Injective PB; decide

/-- In the blind family `PB d`, the other robot is never adjacent to robot `i`: for `j ≠ i`, `PB d j` differs from `PB d i` by neither `-1` nor `+1` on `ZMod 6`. The two positions are `d` and `d + 2`, so the separation is `2` in one direction and `-2` (that is, `4`) in the other. -/
theorem sepB : ∀ d : ZMod 6, ∀ i j : Fin 2, j ≠ i → PB d j ≠ PB d i + -1 ∧ PB d j ≠ PB d i + 1 := by
  decide

/-- The forward gap from robot `0` to robot `1` in `PB d` is `2`, whose representative as a natural number is strictly below `3 = 6 / 2 = ⌊n/k⌋`. Hence the blind configuration never meets the lower bound required by `Uniform` for that gap. -/
theorem notUB : ∀ d : ZMod 6, (PB d 1 - PB d 0).val < 3 := by
  decide

/-- A configuration of the blind family. -/
def cfgB (d : ZMod 6) (x : C) : Config C 6 2 := ⟨PB d, fun _ => x⟩

/-- In the blind configuration `cfgB d x`, with visibility `1` and direction `e = -1` or `e = 1`, `sideOf` returns `none`. No other robot lies at distance `1` from robot `i` in direction `e`, by `sepB`, and a visible neighbour would have to be at distance `δ` with `1 ≤ δ ≤ 1`. -/
theorem side_blind (d : ZMod 6) (x : C) (i : Fin 2) (e : ZMod 6) (he : e = -1 ∨ e = 1) :
    sideOf (1 : ℕ∞) 6 (occ (cfgB d x) i e) = none := by
  unfold sideOf
  rw [dite_eq_right_of_eq_false (eq_false ?_)]
  rintro ⟨δ, h1, -, h3, y, j, hj, hp, -⟩
  have hδ : δ = 1 := by
    have : δ ≤ 1 := by exact_mod_cast h3
    omega
  subst hδ
  simp only [cfgB, Nat.cast_one, mul_one] at hp
  rcases he with rfl | rfl
  · exact (sepB d i j hj).1 hp
  · exact (sepB d i j hj).2 hp

/-- In the blind configuration `cfgB d x`, robot `i` sees `⟨none, x, none⟩` at visibility `1`: its own colour is `x`, and both sides are `none` by `side_blind`. -/
theorem view_blind (d : ZMod 6) (x : C) (i : Fin 2) :
    view (1 : ℕ∞) (cfgB d x) i = ⟨none, x, none⟩ := by
  unfold view
  rw [side_blind d x i (-1) (Or.inl rfl), side_blind d x i 1 (Or.inr rfl)]
  rfl

/-- Under full activation, `step` sends the blind configuration `cfgB d x` to another blind configuration. Every robot queries the same blind view `⟨none, x, none⟩` at visibility `1`, so `alg.rule` returns the same colour and move for both: the start is shifted by the move's displacement and the common colour becomes the returned colour. -/
theorem step_blind (alg : Algo) (d : ZMod 6) (x : Fin alg.ncol) :
    step alg (1 : ℕ∞) (fun _ => true) (cfgB d x) =
      cfgB (d + (((alg.rule 1 ⟨none, x, none⟩).2.toInt : ℤ) : ZMod 6))
        (alg.rule 1 ⟨none, x, none⟩).1 := by
  apply Config.ext
  · funext i
    show (if true = true then
        PB d i + (((alg.rule 1 (view 1 (cfgB d x) i)).2.toInt : ℤ) : ZMod 6) else PB d i) = PB _ i
    rw [view_blind, ite_eq_left_of_eq_true _ _ (eq_self true)]
    unfold PB
    ring
  · funext i
    show (if true = true then (alg.rule 1 (view 1 (cfgB d x) i)).1 else x) = _
    rw [view_blind, ite_eq_left_of_eq_true _ _ (eq_self true)]
    rfl

/-- Every execution of `alg` on `worldB` under `fsync` stays in the blind family: at each step `t` there are `d` and `x` with `run alg worldB fsync t = cfgB d x`. The base case is the initial configuration (`d = 0`, `x = alg.c0`); the successor step uses `step_blind`. -/
theorem invB (alg : Algo) : ∀ t, ∃ d x, run alg worldB fsync t = cfgB d x
  | 0 => ⟨0, alg.c0, rfl⟩
  | t + 1 => by
    obtain ⟨d, x, hd⟩ := invB alg t
    refine ⟨d + (((alg.rule 1 ⟨none, x, none⟩).2.toInt : ℤ) : ZMod 6),
      (alg.rule 1 ⟨none, x, none⟩).1, ?_⟩
    show step alg (1 : ℕ∞) (fun _ => true) (run alg worldB fsync t) = _
    rw [hd]
    exact step_blind alg d x

/-- Every algorithm fails the blind world under the FSYNC schedule. -/
theorem fails_B (alg : Algo) : ¬ Solves alg worldB := by
  intro h
  obtain ⟨t, hU, -⟩ := h fsync (fair_fsync worldB.one_le_k)
  obtain ⟨d, x, hd⟩ := invB alg t
  rw [hd] at hU
  have h1 : 6 / 2 ≤ (PB d 1 - PB d 0).val := (hU 0).1 1 (by decide)
  have h2 := notUB d
  omega

/-- **Theorem 2 of [Shibata2026Myopic]** (p. 513), uniform reading: for every algorithm there is
an instance with `φ < ⌊n/k⌋` on which it fails (under FSYNC, hence under fair SSYNC). -/
theorem visibility_lb (alg : Algo) :
    ∃ w : World, w.phi < ((w.n / w.k : ℕ) : ℕ∞) ∧ ¬ Solves alg w :=
  ⟨worldB, by show ((1 : ℕ) : ℕ∞) < ((6 / 2 : ℕ) : ℕ∞); exact_mod_cast (by decide : 1 < 6 / 2),
    fails_B alg⟩

/-! ### The model -/

/-- The model of the variant. -/
def model_ssync_quiescent : Model where
  assumptions := Claims.uniform_deployment_myopic.assumptions_ssync_quiescent
  World := World
  Algo := Algo
  goal := Solves
  Solves := Solves
  team w := w.k
  size w := w.n
  edges w := w.n
  degree _ := 2
  agents _ := 0
  colours alg := alg.ncol
  bits _ _ := 0
  time _ _ := 0
  timeBounded _ _ := False
  admits _ w := Admits w
  teamAt _ w := w.k

/-- The `assumptions` field of `model_ssync_quiescent` is definitionally `Claims.uniform_deployment_myopic.assumptions_ssync_quiescent`, as recorded by `rfl`. -/
theorem model_ssync_quiescent_assumptions_eq :
    model_ssync_quiescent.assumptions =
      Claims.uniform_deployment_myopic.assumptions_ssync_quiescent :=
  rfl

/-- Requirement (a): the admissibility does not read the algorithm. -/
theorem model_ssync_quiescent_admits_indep (a b : model_ssync_quiescent.Algo)
    (w : model_ssync_quiescent.World) :
    model_ssync_quiescent.admits a w ↔ model_ssync_quiescent.admits b w :=
  Iff.rfl

/-- A uniform admitted world: `2` robots at `0, 3` on `6` nodes, `φ = 3 = ⌊6/2⌋`. -/
abbrev worldU : World where
  n := 6
  k := 2
  phi := 3
  start i := 3 * (i.val : ZMod 6)
  one_le_k := by norm_num
  k_le_n := by norm_num
  start_inj := by unfold Function.Injective; decide

/-- A non-uniform admitted world: `2` robots at `0, 1` on `6` nodes, `φ = 3`. -/
abbrev worldN : World where
  n := 6
  k := 2
  phi := 3
  start i := (i.val : ZMod 6)
  one_le_k := by norm_num
  k_le_n := by norm_num
  start_inj := by unfold Function.Injective; decide

/-- The uniform world `worldU` is admitted: it has `n = 6`, `k = 2` and `phi = 3`, so `((6 / 2 : ℕ) : ℕ∞) = 3 ≤ 3 = phi`, i.e. `φ ≥ ⌊n/k⌋`. -/
theorem admits_worldU : Admits worldU := by
  show ((6 / 2 : ℕ) : ℕ∞) ≤ ((3 : ℕ) : ℕ∞)
  exact_mod_cast (by decide : 6 / 2 ≤ 3)

/-- The non-uniform world `worldN` is admitted. It has the same `n = 6`, `k = 2` and `phi = 3` as `worldU`, and `Admits` reads only `n`, `k` and `phi`, so the proof for `worldU` applies. -/
theorem admits_worldN : Admits worldN := admits_worldU

/-- The blind world `worldB` is not admitted: it has `n = 6`, `k = 2` and `phi = 1`, and `((6 / 2 : ℕ) : ℕ∞) = 3` is not `≤ 1 = phi`, i.e. `φ < ⌊n/k⌋`. -/
theorem not_admits_worldB : ¬ Admits worldB := by
  show ¬ ((6 / 2 : ℕ) : ℕ∞) ≤ ((1 : ℕ) : ℕ∞)
  exact_mod_cast (by decide : ¬ 6 / 2 ≤ 1)

/-- The model has an admitted instance for every algorithm `alg`: `worldU`, since `model_ssync_quiescent.admits alg w` is `Admits w` and does not depend on `alg`. -/
theorem model_ssync_quiescent_admitted (alg : model_ssync_quiescent.Algo) :
    ∃ w, model_ssync_quiescent.admits alg w :=
  ⟨worldU, admits_worldU⟩

/-- `open_1` (`∃ c, ColourComplexityIs`) is a corollary of the Theorem 4 row (finding of #895):
the least palette of a solver is the colour complexity. -/
theorem model_ssync_quiescent_open_1_of_row
    (h : Claims.uniform_deployment_myopic.obligation_Shibata2026Myopic_ssync_quiescent_0
      model_ssync_quiescent rfl) :
    Claims.uniform_deployment_myopic.open_ssync_quiescent_uniform_deployment_myopic_1
      model_ssync_quiescent rfl := by
  classical
  obtain ⟨alg, -, -, -, -, -, hs⟩ := h
  have hP : ∃ c, ∃ a : Algo, a.ncol = c ∧ ∀ w : World, Admits w → Solves a w :=
    ⟨alg.ncol, alg, rfl, hs⟩
  refine ⟨Nat.find hP, ?_, ?_⟩
  · obtain ⟨a, ha, hsa⟩ := Nat.find_spec hP
    exact ⟨a, ha.le, ⟨worldU, admits_worldU⟩, hsa⟩
  · intro a hsa
    exact Nat.find_min' hP ⟨a, rfl, hsa⟩

/-! ### Sanity of the model -/

/-- The algorithm that never moves (one colour). -/
def stayAlg : Algo := ⟨1, 0, fun _ v => (v.own, .stay)⟩

/-- The algorithm that always moves forward (one colour). -/
def moveAlg : Algo := ⟨1, 0, fun _ v => (v.own, .fwd)⟩

theorem step_stay (phi : ℕ∞) (a : Fin k → Bool) (c : Config (Fin stayAlg.ncol) n k) :
    step stayAlg phi a c = c := by
  apply Config.ext
  · funext i
    show (if a i = true then c.pos i + (((Move.stay.toInt : ℤ)) : ZMod n) else c.pos i) = c.pos i
    simp [Move.toInt]
  · funext i
    show (if a i = true then c.col i else c.col i) = c.col i
    simp

theorem run_stay (w : World) (s : Schedule w.k) : ∀ t, run stayAlg w s t = init stayAlg w
  | 0 => rfl
  | t + 1 => by
    show step stayAlg w.phi (s t) (run stayAlg w s t) = _
    rw [step_stay, run_stay w s t]

/-- The algorithm that never moves solves the uniform world under every fair schedule. -/
theorem stayAlg_solves_worldU : Solves stayAlg worldU := by
  intro s _
  refine ⟨0, ?_, fun u => by rw [run_stay, run_stay]⟩
  show Uniform (⟨worldU.start, fun _ => (0 : Fin 1)⟩ : Config (Fin 1) 6 2)
  unfold Uniform
  decide

/-- It fails the non-uniform admitted world. -/
theorem stayAlg_fails_worldN : ¬ Solves stayAlg worldN := by
  intro h
  obtain ⟨t, hU, -⟩ := h fsync (fair_fsync worldN.one_le_k)
  rw [run_stay] at hU
  have hn : ¬ Uniform (⟨worldN.start, fun _ => (0 : Fin 1)⟩ : Config (Fin 1) 6 2) := by
    unfold Uniform
    decide
  exact hn hU

theorem run_move (w : World) :
    ∀ t, (run moveAlg w fsync t).pos = fun i => w.start i + (t : ZMod w.n)
  | 0 => by funext i; simp [run, init]
  | t + 1 => by
    have h : run moveAlg w fsync (t + 1) =
        step moveAlg w.phi (fsync t) (run moveAlg w fsync t) := rfl
    funext i
    rw [h]
    show (if (true = true) then (run moveAlg w fsync t).pos i + (((Move.fwd.toInt : ℤ)) : ZMod w.n)
      else (run moveAlg w fsync t).pos i) = _
    rw [ite_eq_left_of_eq_true _ _ (eq_self true), run_move w t]
    simp only [Move.toInt]
    push_cast
    ring

/-- The algorithm that always moves forward fails the uniform world (never quiescent). -/
theorem moveAlg_fails_worldU : ¬ Solves moveAlg worldU := by
  intro h
  obtain ⟨t, -, hq⟩ := h fsync (fair_fsync worldU.one_le_k)
  have h1 := congrFun (hq 1) 0
  simp only [run_move] at h1
  have h2 : ((t + 1 : ℕ) : ZMod 6) = (t : ZMod 6) := add_left_cancel h1
  have h3 : (1 : ZMod 6) = 0 := by
    calc (1 : ZMod 6) = ((t + 1 : ℕ) : ZMod 6) - t := by push_cast; ring
      _ = 0 := by rw [h2, sub_self]
  exact absurd h3 (by decide)

/-- Every algorithm, `stayAlg` included, fails the blind world `worldB` (not admitted). -/
theorem stayAlg_fails_worldB : ¬ Solves stayAlg worldB :=
  fails_B stayAlg

end SsyncQuiescent

end MobilityMatters.Survey.UniformDeploymentMyopic.Models
