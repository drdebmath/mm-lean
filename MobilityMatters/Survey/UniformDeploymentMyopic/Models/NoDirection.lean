module

public import MobilityMatters.Formalization.Framework.Core
public import MobilityMatters.Formalization.Claims.UniformDeploymentMyopic.NoDirection
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.ENat.Basic

@[expose] public section

/-!
# The model of the variant `no-direction` of the family `uniform-deployment-myopic`

HAND-WRITTEN MODEL (hub task #838, 9 Dec 2026), to be registered for the generator as an entry of
`HAND_WRITTEN_MODELS` of `scripts/generate_models.py` (the patch is posted on #838); the generator
never writes over this file (it carries no generated banner).

Source: [Shibata2026Myopic] (SIROCCO 2026, LNCS 16488), §2 (pp. 511-512), Definition 2 (p. 513),
Theorem 1 (p. 513: "When robots do not have a common sense of direction, there is no algorithm
that achieves uniform deployment even for FSYNC robots with infinite visibility range and infinite
number of light colors"; the paper **omits the proof**, saying it follows [13] (Elor and
Bruckstein), with the outline "a non-uniform start in which every robot takes the same view", so
the proof below is a new, complete one along that outline).  Source contract: hub task #894
(accepted 9 Dec 2026) and its requirements (a)-(e), copied on #838 by the coordinator.

## The paper's model and its Lean reading

| source | Lean | reading |
|---|---|---|
| ring of `n` nodes (p. 511) | `World.n`, positions in `ZMod n` | `+1` is the clockwise direction, known to no robot |
| no common sense of direction (Thm 1) | `World.orient` | requirement (b): each robot's forward (`true`: `+1`, `false`: `-1`) is chosen by the adversary and fixed for the execution |
| `k` robots, distinct nodes, same colour, adversarial placement (p. 512) | `World.k`, `World.start`, `start_inj`, `init` | `1 ≤ k ≤ n` (requirement (e)); every such start is an instance |
| no knowledge of `n`, `k` (p. 511) | `admits` left at `True` | requirement (a): one algorithm for every ring, team, start and orientation |
| luminous, colours `Col`, no other memory (p. 511) | `Algo C`: `c0`, `rule : View C → C × Move` | the state of a robot is its colour; the model's palette is `ℕ` (`Model.Algo : Type`); `no_algorithm` holds for every `C : Type u` (an infinite palette included) |
| visibility `φ`, known, any value (p. 511) | `Algo.phi : ℕ∞` | `⊤` is infinite visibility |
| opaque; view `((bDis,bCol),col,(fDis,fCol))` of the **adjacent** robots, `(∞,⊥)` beyond `φ` (p. 512) | `View`, `occ`, `sideOf`, `view` | both sides in the robot's **local** orientation; a side is the nearest occupied node within `φ` and the set of colours shown there; robots on the robot's own node are not seen (towers: the paper does not define them; a tower is never uniform) |
| a move to an adjacent node or stay, in the robot's local orientation | `Move`, `step` | the global displacement is `dirOf (orient i) * mv.toInt` |
| FSYNC: all robots do one LCM cycle per round (p. 512) | `step`, `run` | the unique execution |
| Definition 2 (p. 513), quiescent termination | `Solves`, `Uniform` | some round at which every robot's forward gap is `⌊n/k⌋` or `⌈n/k⌉` (a tower is a gap `0`) and no robot moves thereafter |
| measures | `colours = agents = bits = time = 0`, `timeBounded = False` | junk values (unbounded palette and time); the rows read none of them |

## Rows of the variant (`Formalization/Claims/UniformDeploymentMyopic/NoDirection.lean`)

| row | source | Lean | status |
|---|---|---|---|
| `obligation_lb_Shibata2026Myopic_no_direction_0` | Thm 1, p. 513 (proof omitted) | `model_no_direction_row_lb` | PROVED |
| `obligation_optimal_colours_no_direction` | Thm 1, p. 513 (any palette) | `model_no_direction_row_optimal_colours` | PROVED |
| `obligation_optimal_visibility_no_direction` | Thm 1, p. 513 (every `φ : ℕ∞`) | `model_no_direction_row_optimal_visibility` | PROVED |
| `open_no_direction_uniform_deployment_myopic_0` | open question, p. 525 | — | text only (a comment in the claims file) |

The proof (`no_algorithm`, algorithm-independent witness): `worldS`, a ring of `12` nodes with
`4` robots at `1-d, 1+d, 7-d, 7+d` for `d = 1` (nodes `0, 2, 6, 8`), oriented `ccw, cw, ccw, cw`.
For every `d` and every common colour the four robots have the same view (`view_S`, the
configuration is fixed by the reflections `p ↦ 2 - p` and `p ↦ 8 - p`, which swap mirrored
robots), so they show the same colour and make the same local move, and the next configuration
is the one of `d + move` (`step_cfg`, `invS`).  No such configuration is uniform (`notU`: two
robots are always at distance less than `3 = 12/4`).

## Sanity of the model (this file)

* `stayAlg_solves_worldU`: the algorithm that never moves solves the uniform world `worldU`;
* `moveAlg_fails_worldU`: the algorithm that always moves forward fails it (never quiescent);
* `stayAlg_fails_worldS`: every algorithm, the first one included, fails the admitted world `worldS`.
-/

namespace MobilityMatters.Survey.UniformDeploymentMyopic.Models

open MobilityMatters.Formalization

namespace NoDirection

universe u

/-- A move of a robot in one round, in its local orientation: stay, one edge forward, one edge
backward. -/
inductive Move
  | stay
  | fwd
  | bwd

/-- The displacement of a move along the robot's own forward direction. -/
def Move.toInt : Move → ℤ
  | .stay => 0
  | .fwd => 1
  | .bwd => -1

/-- The global direction of a robot's forward: `true` is `+1` (clockwise), `false` is `-1`. -/
def dirOf {n : ℕ} : Bool → ZMod n
  | true => 1
  | false => -1

/-- An instance: a ring of `n` nodes `ZMod n`, `k ≥ 1` robots, `k ≤ n`, placed by the adversary on
distinct nodes, each with its own orientation chosen by the adversary. -/
structure World where
  n : ℕ
  k : ℕ
  start : Fin k → ZMod n
  orient : Fin k → Bool
  one_le_k : 1 ≤ k
  k_le_n : k ≤ n
  start_inj : Function.Injective start

/-- What a robot sees on one side: `none` is `(∞, ⊥)`; `some (δ, S)` is an adjacent robot at
distance `δ`, `S` the colours shown at that node. -/
abbrev Side (C : Type u) := Option (ℕ × Set C)

/-- The view `((bDis, bCol), col, (fDis, fCol))`, in the robot's local orientation. -/
structure View (C : Type u) where
  back : Side C
  own : C
  fwd : Side C

/-- An algorithm over the colour type `C`. -/
structure Algo (C : Type u) where
  phi : ℕ∞
  c0 : C
  rule : View C → C × Move

/-- A configuration. -/
@[ext]
structure Config (C : Type u) (n k : ℕ) where
  pos : Fin k → ZMod n
  col : Fin k → C

variable {C : Type u} {n k : ℕ}

/-- The colours shown at distance `δ` from robot `i` in the global direction `dir` (by the other
robots). -/
def occ (c : Config C n k) (i : Fin k) (dir : ZMod n) (δ : ℕ) : Set C :=
  {x | ∃ j, j ≠ i ∧ c.pos j = c.pos i + dir * (δ : ZMod n) ∧ c.col j = x}

open Classical in
/-- The nearest occupied distance within `φ` and its colours. -/
noncomputable def sideOf (phi : ℕ∞) (n : ℕ) (f : ℕ → Set C) : Side C :=
  if h : ∃ δ : ℕ, 1 ≤ δ ∧ δ < n ∧ (δ : ℕ∞) ≤ phi ∧ (f δ).Nonempty then
    some (Nat.find h, f (Nat.find h))
  else none

/-- The view of robot `i` under the orientations `o`. -/
noncomputable def view (alg : Algo C) (o : Fin k → Bool) (c : Config C n k) (i : Fin k) : View C :=
  ⟨sideOf alg.phi n (occ c i (-dirOf (o i))), c.col i, sideOf alg.phi n (occ c i (dirOf (o i)))⟩

/-- One FSYNC round. -/
noncomputable def step (alg : Algo C) (o : Fin k → Bool) (c : Config C n k) : Config C n k where
  pos i := c.pos i + dirOf (o i) * (((alg.rule (view alg o c i)).2.toInt : ℤ) : ZMod n)
  col i := (alg.rule (view alg o c i)).1

/-- The initial configuration. -/
def init (alg : Algo C) (w : World) : Config C w.n w.k := ⟨w.start, fun _ => alg.c0⟩

/-- The unique FSYNC execution. -/
noncomputable def run (alg : Algo C) (w : World) : ℕ → Config C w.n w.k
  | 0 => init alg w
  | t + 1 => step alg w.orient (run alg w t)

/-- Uniform deployment: every forward gap is at least `⌊n/k⌋`, and some robot is within
`⌈n/k⌉`. -/
def Uniform (c : Config C n k) : Prop :=
  ∀ i, (∀ j, j ≠ i → n / k ≤ (c.pos j - c.pos i).val) ∧
    (2 ≤ k → ∃ j, j ≠ i ∧ (c.pos j - c.pos i).val ≤ (n + k - 1) / k)

/-- Definition 2 (quiescent): some round is uniform and no robot moves thereafter. -/
def Solves (alg : Algo C) (w : World) : Prop :=
  ∃ t, Uniform (run alg w t) ∧ ∀ u, (run alg w (t + u)).pos = (run alg w t).pos

/-! ### The mirror-symmetric world `S` -/

/-- The orientations of `worldS`: `ccw, cw, ccw, cw`. -/
def oS (i : Fin 4) : Bool := decide (i.val % 2 = 1)

/-- The positions `1-d, 1+d, 7-d, 7+d`. -/
def P (d : ZMod 12) (i : Fin 4) : ZMod 12 :=
  (if i.val < 2 then 1 else 7) + dirOf (oS i) * d

/-- The configuration of the family. -/
def cfg (d : ZMod 12) (x : C) : Config C 12 4 := ⟨P d, fun _ => x⟩

/-- The non-uniform admitted world. -/
abbrev worldS : World where
  n := 12
  k := 4
  start := P 1
  orient := oS
  one_le_k := by norm_num
  k_le_n := by norm_num
  start_inj := by unfold Function.Injective; decide

/-- For every `d e : ZMod 12` and every robot `i : Fin 4`, there is another robot `j` at forward offset `e` from `i` in `P d`, measured along `dirOf (oS i)`, if and only if there is another robot `j` at the same forward offset `e` from robot `0`, measured along `dirOf (oS 0)`. Thus forward occupancy in the family `P d` is the same for every robot as it is for robot `0`. -/
theorem symm_fwd : ∀ d e : ZMod 12, ∀ i : Fin 4,
    (∃ j, j ≠ i ∧ P d j = P d i + dirOf (oS i) * e) ↔
      (∃ j, j ≠ 0 ∧ P d j = P d 0 + dirOf (oS 0) * e) := by
  decide

/-- For every `d e : ZMod 12` and every robot `i : Fin 4`, there is another robot `j` at backward offset `e` from `i` in `P d`, measured along `-dirOf (oS i)`, if and only if there is another robot `j` at the same backward offset `e` from robot `0`, measured along `-dirOf (oS 0)`. Thus backward occupancy in the family `P d` is the same for every robot as it is for robot `0`. -/
theorem symm_back : ∀ d e : ZMod 12, ∀ i : Fin 4,
    (∃ j, j ≠ i ∧ P d j = P d i + -dirOf (oS i) * e) ↔
      (∃ j, j ≠ 0 ∧ P d j = P d 0 + -dirOf (oS 0) * e) := by
  decide

/-- For every `d : ZMod 12`, some pair of distinct robots `i j : Fin 4` has `(P d j - P d i).val < 3`. Since `12 / 4 = 3`, such a forward gap is below the lower bound required by `Uniform`, so no configuration `cfg d x` is uniform. -/
theorem notU : ∀ d : ZMod 12, ∃ i j : Fin 4, j ≠ i ∧ (P d j - P d i).val < 3 := by
  decide

/-- If every robot in `c` has colour `x` (`hc`) and every robot in `c'` has colour `x` (`hc'`), and the occupied offsets from `i` along `dir` in `c` coincide with those from `i'` along `dir'` in `c'` for every `e : ZMod n` (`h`), then `occ c i dir = occ c' i' dir'`: the colours seen at every distance `δ` are the same. -/
theorem occ_congr {c c' : Config C n k} {i i' : Fin k} {dir dir' : ZMod n} (x : C)
    (hc : ∀ j, c.col j = x) (hc' : ∀ j, c'.col j = x)
    (h : ∀ e : ZMod n, (∃ j, j ≠ i ∧ c.pos j = c.pos i + dir * e) ↔
      (∃ j, j ≠ i' ∧ c'.pos j = c'.pos i' + dir' * e)) :
    occ c i dir = occ c' i' dir' := by
  funext δ
  ext y
  simp only [occ, Set.mem_ofPred_eq, hc, hc']
  constructor
  · rintro ⟨j, hj, hp, rfl⟩
    obtain ⟨j', hj', hp'⟩ := (h _).1 ⟨j, hj, hp⟩
    exact ⟨j', hj', hp', rfl⟩
  · rintro ⟨j, hj, hp, rfl⟩
    obtain ⟨j', hj', hp'⟩ := (h _).2 ⟨j, hj, hp⟩
    exact ⟨j', hj', hp', rfl⟩

/-- Every robot of a configuration of the family has the view of robot `0`. -/
theorem view_S (alg : Algo C) (d : ZMod 12) (x : C) (i : Fin 4) :
    view alg oS (cfg d x) i = view alg oS (cfg d x) 0 := by
  have hb : occ (cfg d x) i (-dirOf (oS i)) = occ (cfg d x) 0 (-dirOf (oS 0)) :=
    occ_congr x (fun _ => rfl) (fun _ => rfl) (fun e => symm_back d e i)
  have hf : occ (cfg d x) i (dirOf (oS i)) = occ (cfg d x) 0 (dirOf (oS 0)) :=
    occ_congr x (fun _ => rfl) (fun _ => rfl) (fun e => symm_fwd d e i)
  unfold view
  rw [hb, hf]
  rfl

/-- One `step` under `oS` sends `cfg d x` to the family configuration `cfg (d + displacement) (new colour)`, where the displacement and the new colour are the move and colour produced by `alg.rule` applied to the view of robot `0` in `cfg d x`. This uses `view_S`: every robot has robot `0`'s view, hence makes the same local move and adopts the same colour. -/
theorem step_cfg (alg : Algo C) (d : ZMod 12) (x : C) :
    step alg oS (cfg d x) =
      cfg (d + (((alg.rule (view alg oS (cfg d x) 0)).2.toInt : ℤ) : ZMod 12))
        (alg.rule (view alg oS (cfg d x) 0)).1 := by
  have hv := view_S alg d x
  apply Config.ext
  · funext i
    show P d i + dirOf (oS i) * (((alg.rule (view alg oS (cfg d x) i)).2.toInt : ℤ) : ZMod 12) =
      P _ i
    rw [hv i]
    unfold P
    ring
  · funext i
    show (alg.rule (view alg oS (cfg d x) i)).1 = _
    rw [hv i]
    rfl

/-- For every algorithm `alg` and every round `t`, the execution `run alg worldS t` stays in the family: there are `d : ZMod 12` and a colour `x : C` with `run alg worldS t = cfg d x`. The base case is `t = 0`, with `d = 1` and `x = alg.c0`; the step case follows from `step_cfg`. -/
theorem invS (alg : Algo C) : ∀ t, ∃ d x, run alg worldS t = cfg d x
  | 0 => ⟨1, alg.c0, rfl⟩
  | t + 1 => by
    obtain ⟨d, x, hd⟩ := invS alg t
    refine ⟨d + (((alg.rule (view alg oS (cfg d x) 0)).2.toInt : ℤ) : ZMod 12),
      (alg.rule (view alg oS (cfg d x) 0)).1, ?_⟩
    show step alg oS (run alg worldS t) = _
    rw [hd]
    exact step_cfg alg d x

/-- **Theorem 1 of [Shibata2026Myopic]**, for any colour type and any visibility `φ`: no
algorithm solves the admitted world `worldS`. -/
theorem fails_S (alg : Algo C) : ¬ Solves alg worldS := by
  rintro ⟨t, hU, -⟩
  obtain ⟨d, x, hd⟩ := invS alg t
  rw [hd] at hU
  obtain ⟨i, j, hne, hlt⟩ := notU d
  have h := (hU i).1 j hne
  have h' : 12 / 4 ≤ (P d j - P d i).val := h
  omega

/-- The impossibility with its quantifiers: every algorithm fails some admitted world. -/
theorem no_algorithm (alg : Algo C) : ∃ w : World, ¬ Solves alg w :=
  ⟨worldS, fails_S alg⟩

/-! ### The model -/

/-- The model of the variant. -/
def model_no_direction : Model where
  assumptions := Claims.uniform_deployment_myopic.assumptions_no_direction
  World := World
  Algo := Algo ℕ
  goal := Solves
  Solves := Solves
  team w := w.k
  size w := w.n
  edges w := w.n
  degree _ := 2
  agents _ := 0
  colours _ := 0
  bits _ _ := 0
  time _ _ := 0
  timeBounded _ _ := False
  teamAt _ w := w.k

/-- The `assumptions` field of `model_no_direction` is definitionally `Claims.uniform_deployment_myopic.assumptions_no_direction`, proved by `rfl`. It supplies the assumptions argument required by the survey-row obligations for this variant. -/
theorem model_no_direction_assumptions_eq :
    model_no_direction.assumptions = Claims.uniform_deployment_myopic.assumptions_no_direction :=
  rfl

/-- Every algorithm `alg : model_no_direction.Algo` admits every world `w : model_no_direction.World` in `model_no_direction`: `model_no_direction.admits alg w` holds with no side condition, since the model imposes no restriction on algorithms or worlds. -/
theorem model_no_direction_admits (alg : model_no_direction.Algo)
    (w : model_no_direction.World) : model_no_direction.admits alg w := trivial

/-- `Question model_no_direction .finite .finite .finite .finite` holds: no algorithm of `model_no_direction` solves every admitted world. The proof uses `fails_S` on the admitted world `worldS`, so the impossibility holds for the model's algorithms with arbitrary visibility `phi` and colour palette. -/
theorem model_no_direction_question :
    Question model_no_direction .finite .finite .finite .finite := by
  rintro ⟨alg, -, -, -, -, -, hall⟩
  exact fails_S alg (hall worldS trivial)

/-- The survey lower bound `Claims.uniform_deployment_myopic.obligation_lb_Shibata2026Myopic_no_direction_0` holds for `model_no_direction`, with `rfl` proving its assumptions argument. The obligation unfolds to `Question model_no_direction .finite .finite .finite .finite`, so it is discharged by `model_no_direction_question`. -/
theorem model_no_direction_row_lb :
    Claims.uniform_deployment_myopic.obligation_lb_Shibata2026Myopic_no_direction_0
      model_no_direction rfl :=
  model_no_direction_question

/-- The survey optimality row `Claims.uniform_deployment_myopic.obligation_optimal_colours_no_direction` holds for `model_no_direction`, with `rfl` proving its assumptions argument. The obligation states that the `colours` measure is impossible, unfolding to the same `Question` as `model_no_direction_row_lb`, so it is discharged by `model_no_direction_question`. -/
theorem model_no_direction_row_optimal_colours :
    Claims.uniform_deployment_myopic.obligation_optimal_colours_no_direction
      model_no_direction rfl :=
  model_no_direction_question

/-- The survey optimality row `Claims.uniform_deployment_myopic.obligation_optimal_visibility_no_direction` holds for `model_no_direction`, with `rfl` proving its assumptions argument. The obligation states that the `visibility` measure is impossible, unfolding to the same `Question` as `model_no_direction_row_lb`, so it is discharged by `model_no_direction_question`. -/
theorem model_no_direction_row_optimal_visibility :
    Claims.uniform_deployment_myopic.obligation_optimal_visibility_no_direction
      model_no_direction rfl :=
  model_no_direction_question

/-! ### Sanity of the model -/

/-- A uniform world: `4` robots at `0, 3, 6, 9` on `12` nodes, all oriented clockwise. -/
abbrev worldU : World where
  n := 12
  k := 4
  start i := 3 * (i.val : ZMod 12)
  orient _ := true
  one_le_k := by norm_num
  k_le_n := by norm_num
  start_inj := by unfold Function.Injective; decide

/-- The algorithm that never moves. -/
def stayAlg : Algo ℕ := ⟨⊤, 0, fun v => (v.own, .stay)⟩

/-- The algorithm that always moves forward. -/
def moveAlg : Algo ℕ := ⟨⊤, 0, fun v => (v.own, .fwd)⟩

theorem step_stay (o : Fin k → Bool) (c : Config ℕ n k) : step stayAlg o c = c := by
  apply Config.ext
  · funext i
    show c.pos i + dirOf (o i) * (((Move.stay.toInt : ℤ)) : ZMod n) = c.pos i
    simp [Move.toInt]
  · rfl

theorem run_stay (w : World) : ∀ t, run stayAlg w t = init stayAlg w
  | 0 => rfl
  | t + 1 => by
    show step stayAlg w.orient (run stayAlg w t) = _
    rw [step_stay, run_stay w t]

theorem stayAlg_solves_worldU : Solves stayAlg worldU := by
  refine ⟨0, ?_, fun u => by rw [run_stay, run_stay]⟩
  show Uniform (⟨worldU.start, fun _ => (0 : ℕ)⟩ : Config ℕ 12 4)
  unfold Uniform
  decide

theorem run_move : ∀ t, (run moveAlg worldU t).pos = fun i => worldU.start i + (t : ZMod 12)
  | 0 => by funext i; simp [run, init]
  | t + 1 => by
    funext i
    show (run moveAlg worldU t).pos i + dirOf true * (((Move.fwd.toInt : ℤ)) : ZMod 12) =
      worldU.start i + ((t + 1 : ℕ) : ZMod 12)
    simp only [run_move t, dirOf, Move.toInt]
    push_cast
    ring

theorem moveAlg_fails_worldU : ¬ Solves moveAlg worldU := by
  rintro ⟨t, -, hq⟩
  have h := congrFun (hq 1) 0
  simp only [run_move] at h
  have h2 : ((t + 1 : ℕ) : ZMod 12) = (t : ZMod 12) := add_left_cancel h
  have h3 : (1 : ZMod 12) = 0 := by
    calc (1 : ZMod 12) = ((t + 1 : ℕ) : ZMod 12) - t := by push_cast; ring
      _ = 0 := by rw [h2, sub_self]
  exact absurd h3 (by decide)

theorem stayAlg_fails_worldS : ¬ Solves stayAlg worldS :=
  fails_S stayAlg

end NoDirection

end MobilityMatters.Survey.UniformDeploymentMyopic.Models
