module

public import MobilityMatters.Formalization.Framework.Core
public import MobilityMatters.Formalization.Claims.UniformDeploymentMyopic.ExplicitTermination
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.ENat.Basic

@[expose] public section


/-!
# The model of the variant `explicit-termination` of the family `uniform-deployment-myopic`

HAND-WRITTEN MODEL (hub task #837, 9 Dec 2026), to be registered for the generator as an entry of
`HAND_WRITTEN_MODELS` of `scripts/generate_models.py` (the patch is posted on #837); the generator
never writes over this file (it carries no generated banner).

Source: [Shibata2026Myopic] (SIROCCO 2026, LNCS 16488), §2 (pp. 511-512), Definition 1 (p. 513),
Theorem 3 (p. 514; the paper gives **only an outline** of the proof, so the proof below is a new,
complete one along that outline).  Source contract: hub task #893 (accepted 9 Dec 2026) and its
requirements (a)-(d), copied on #837 by the coordinator.

## The paper's model and its Lean reading

| source | Lean | reading |
|---|---|---|
| ring `v0 … v(n-1)`, forward = `+1` (p. 511) | `World.n`, positions in `ZMod n` | common sense of direction: `Move.fwd` is `+1` for every robot |
| `k` robots, distinct nodes, same colour, adversarial placement (p. 512) | `World.k`, `World.start`, `start_inj`, `init` | `1 ≤ k ≤ n` (requirement (d)); every such start is an instance |
| no knowledge of `n`, `k` (p. 511) | `admits` left at `True` | requirement (a): one algorithm for every ring, team and start |
| luminous, colours `Col`, no other memory (p. 511) | `Algo C`: `c0`, `rule : View C → C × Move` | the state of a robot is its colour; the model's palette is `ℕ` (`Model.Algo : Type`); `no_algorithm` holds for every `C : Type u` |
| visibility `φ`, known, any value (p. 511) | `Algo.phi : ℕ∞` | `⊤` is infinite visibility |
| opaque; view `((bDis,bCol),col,(fDis,fCol))` of the **adjacent** robots, `(∞,⊥)` beyond `φ` (p. 512) | `View`, `side`, `view` | `side` = the nearest occupied node within `φ` on that side and the colours shown there (a set: the paper does not define towers); requirement (c) |
| FSYNC: all robots do one LCM cycle per round (p. 512) | `step`, `run` | the unique execution |
| explicit termination: a robot emits a terminating colour and never moves thereafter, it "terminates the algorithm execution" (pp. 513-514) | `Algo.term`, `step` | a robot showing a terminating colour halts for good (`run_frozen`) |
| Definition 1 (p. 513) | `Solves`, `Uniform` | some round at which every robot shows a terminating colour and every robot's forward gap is `⌊n/k⌋` or `⌈n/k⌉` (a tower is a gap `0`) |
| measures | `colours = agents = bits = time = 0`, `timeBounded = False` | junk values (unbounded palette and time); the rows read none of them |

## Rows of the variant (`Formalization/Claims/UniformDeploymentMyopic/ExplicitTermination.lean`)

| row | source | Lean | status |
|---|---|---|---|
| `obligation_lb_Shibata2026Myopic_explicit_termination_0` | Thm 3, p. 514 (outline only) | `model_explicit_termination_row_lb` | PROVED |
| `obligation_optimal_colours_explicit_termination` | Thm 3, p. 514 | `model_explicit_termination_row_optimal_colours` | PROVED |
| `obligation_optimal_visibility_explicit_termination` | Thm 3, p. 514 (every `φ : ℕ∞`) | `model_explicit_termination_row_optimal_visibility` | PROVED |
| `open_explicit_termination_uniform_deployment_myopic_0` | open question, p. 525 | — | text only (a comment in the claims file) |

The proof (`no_algorithm`): in `worldE` (two robots on two nodes) every robot has the same view
`V`, so all follow the common run `sigma` and, the algorithm being a solver, show a terminating
colour at some round `T`.  In `worldF T` (`m = 2T²+3` robots on consecutive nodes of a ring of `3m`
nodes, not uniform) the robots `i` with `t² ≤ i` and `i + t² + 1 ≤ m` follow `sigma` up to round
`t` (`invF`: a robot drifts at most `t` nodes, so any robot next to such an `i` is itself one of
them); the robots `T²` and `T²+1` halt at distance `1`, while `n/k = 3` (`fails_F`).

## Sanity of the model (this file)

* `haltAlg_solves_worldE`: the algorithm that halts at once solves the uniform world `worldE`;
* `haltAlg_fails_worldF`: it fails the non-uniform world `worldF 0` (3 robots on 9 nodes);
* `neverAlg_fails_worldE`: an algorithm that never shows a terminating colour fails `worldE`.
-/

namespace MobilityMatters.Survey.UniformDeploymentMyopic.Models

open MobilityMatters.Formalization

namespace ExplicitTermination

universe u

/-- A move of a robot in one round: stay, one edge forward, one edge backward. -/
inductive Move
  | stay
  | fwd
  | bwd

/-- The displacement of a move along the common direction. -/
def Move.toInt : Move → ℤ
  | .stay => 0
  | .fwd => 1
  | .bwd => -1

/-- The displacement `mv.toInt` of any move `mv` lies between `-1` and `1` inclusive: `stay` contributes `0`, `fwd` contributes `1`, and `bwd` contributes `-1`. -/
theorem Move.toInt_bounds (mv : Move) : -1 ≤ mv.toInt ∧ mv.toInt ≤ 1 := by
  cases mv <;> simp [Move.toInt]

/-- An instance: a ring of `n` nodes `ZMod n`, `k ≥ 1` robots, `k ≤ n`, placed by the adversary on
distinct nodes. -/
structure World where
  n : ℕ
  k : ℕ
  start : Fin k → ZMod n
  one_le_k : 1 ≤ k
  k_le_n : k ≤ n
  start_inj : Function.Injective start

/-- What a robot sees on one side: `none` is `(∞, ⊥)`; `some (δ, S)` is an adjacent robot at
distance `δ`, `S` the colours shown at that node. -/
abbrev Side (C : Type u) := Option (ℕ × Set C)

/-- The view `((bDis, bCol), col, (fDis, fCol))`. -/
structure View (C : Type u) where
  back : Side C
  own : C
  fwd : Side C

/-- An algorithm over the colour type `C`. -/
structure Algo (C : Type u) where
  phi : ℕ∞
  c0 : C
  term : C → Bool
  rule : View C → C × Move

/-- A configuration. -/
structure Config (C : Type u) (n k : ℕ) where
  pos : Fin k → ZMod n
  col : Fin k → C

variable {C : Type u} {n k : ℕ}

open Classical in
/-- The side `dir` (`1` forward, `-1` backward) of the view of robot `i`. -/
noncomputable def side (phi : ℕ∞) (c : Config C n k) (i : Fin k) (dir : ZMod n) : Side C :=
  if h : ∃ δ : ℕ, 1 ≤ δ ∧ δ < n ∧ (δ : ℕ∞) ≤ phi ∧
      ∃ j, j ≠ i ∧ c.pos j = c.pos i + dir * (δ : ZMod n) then
    some (Nat.find h, {x | ∃ j, j ≠ i ∧ c.pos j = c.pos i + dir * ((Nat.find h : ℕ) : ZMod n) ∧
      c.col j = x})
  else none

/-- The view of robot `i`. -/
noncomputable def view (alg : Algo C) (c : Config C n k) (i : Fin k) : View C :=
  ⟨side alg.phi c i (-1), c.col i, side alg.phi c i 1⟩

/-- One FSYNC round. -/
noncomputable def step (alg : Algo C) (c : Config C n k) : Config C n k where
  pos i := if alg.term (c.col i) then c.pos i
    else c.pos i + (((alg.rule (view alg c i)).2.toInt : ℤ) : ZMod n)
  col i := if alg.term (c.col i) then c.col i else (alg.rule (view alg c i)).1

/-- The initial configuration. -/
def init (alg : Algo C) (w : World) : Config C w.n w.k := ⟨w.start, fun _ => alg.c0⟩

/-- The unique FSYNC execution. -/
noncomputable def run (alg : Algo C) (w : World) : ℕ → Config C w.n w.k
  | 0 => init alg w
  | t + 1 => step alg (run alg w t)

/-- Uniform deployment. -/
def Uniform (c : Config C n k) : Prop :=
  ∀ i, (∀ j, j ≠ i → n / k ≤ (c.pos j - c.pos i).val) ∧
    (2 ≤ k → ∃ j, j ≠ i ∧ (c.pos j - c.pos i).val ≤ (n + k - 1) / k)

/-- Definition 1. -/
def Solves (alg : Algo C) (w : World) : Prop :=
  ∃ t, (∀ i, alg.term ((run alg w t).col i) = true) ∧ Uniform (run alg w t)

/-! ### Basic facts -/

/-- If robot `i` in configuration `c` shows a terminating colour, i.e. `alg.term (c.col i) = true`, then one round of `alg` leaves both its position and its colour unchanged: `(step alg c).pos i = c.pos i` and `(step alg c).col i = c.col i`. -/
theorem step_frozen (alg : Algo C) (c : Config C n k) (i : Fin k)
    (h : alg.term (c.col i) = true) :
    (step alg c).pos i = c.pos i ∧ (step alg c).col i = c.col i := by
  simp [step, h]

/-- If robot `i` of world `w` shows a terminating colour at round `t`, i.e. `alg.term ((run alg w t).col i) = true`, then its position and colour never change afterwards: for every `u`, the position and colour at round `t + u` equal those at round `t`. -/
theorem run_frozen (alg : Algo C) (w : World) (t : ℕ) (i : Fin w.k)
    (h : alg.term ((run alg w t).col i) = true) :
    ∀ u, (run alg w (t + u)).pos i = (run alg w t).pos i ∧
      (run alg w (t + u)).col i = (run alg w t).col i
  | 0 => ⟨rfl, rfl⟩
  | u + 1 => by
    obtain ⟨h1, h2⟩ := run_frozen alg w t i h u
    have h3 : alg.term ((run alg w (t + u)).col i) = true := by rw [h2]; exact h
    have h4 := step_frozen alg (run alg w (t + u)) i h3
    show (step alg (run alg w (t + u))).pos i = _ ∧ (step alg (run alg w (t + u))).col i = _
    rw [h4.1, h4.2]
    exact ⟨h1, h2⟩

/-- One round moves robot `i` by at most one edge: there is an integer `e` with `-1 ≤ e` and `e ≤ 1` such that `(step alg c).pos i = c.pos i + (e : ZMod n)`. The integer is `0` when `i` shows a terminating colour, and otherwise the displacement of the move chosen by `alg.rule` from the view of `i`. -/
theorem step_pos (alg : Algo C) (c : Config C n k) (i : Fin k) :
    ∃ e : ℤ, -1 ≤ e ∧ e ≤ 1 ∧ (step alg c).pos i = c.pos i + (e : ZMod n) := by
  by_cases h : alg.term (c.col i) = true
  · exact ⟨0, by norm_num, by norm_num, by simp [step, h]⟩
  · obtain ⟨h1, h2⟩ := Move.toInt_bounds (alg.rule (view alg c i)).2
    exact ⟨_, h1, h2, by simp [step, h]⟩

/-- By round `t`, robot `i` of world `w` has drifted from its starting node `w.start i` by at most `t` edges: there is an integer `e` with `-(t : ℤ) ≤ e` and `e ≤ t` such that `(run alg w t).pos i = w.start i + (e : ZMod w.n)`. -/
theorem run_disp (alg : Algo C) (w : World) (i : Fin w.k) :
    ∀ t : ℕ, ∃ e : ℤ, -(t : ℤ) ≤ e ∧ e ≤ t ∧ (run alg w t).pos i = w.start i + (e : ZMod w.n)
  | 0 => ⟨0, by simp, by simp, by simp [run, init]⟩
  | t + 1 => by
    obtain ⟨e, h1, h2, h3⟩ := run_disp alg w i t
    obtain ⟨e', h1', h2', h3'⟩ := step_pos alg (run alg w t) i
    refine ⟨e + e', by push_cast; omega, by push_cast; omega, ?_⟩
    show (step alg (run alg w t)).pos i = _
    rw [h3', h3]; push_cast; ring

/-! ### The common run of the robots of a uniform world -/

open Classical in
/-- The side of a robot whose adjacent robots are at distance `1` and show colour `x`. -/
noncomputable def sideV (phi : ℕ∞) (x : C) : Side C :=
  if (1 : ℕ∞) ≤ phi then some (1, {x}) else none

/-- The view of such a robot. -/
noncomputable def V (alg : Algo C) (x : C) : View C := ⟨sideV alg.phi x, x, sideV alg.phi x⟩

/-- The colour and displacement of every robot of the uniform world at round `t`. -/
noncomputable def sigma (alg : Algo C) : ℕ → C × ℤ
  | 0 => (alg.c0, 0)
  | t + 1 =>
    if alg.term (sigma alg t).1 then sigma alg t
    else ((alg.rule (V alg (sigma alg t).1)).1,
      (sigma alg t).2 + (alg.rule (V alg (sigma alg t).1)).2.toInt)

/-- The common displacement `(sigma alg t).2` accumulated by round `t` lies between `-(t : ℤ)` and `t` inclusive, since each round of the common run changes it by at most one edge and it does not change at all once the common colour is terminating. -/
theorem sigma_bounds (alg : Algo C) : ∀ t : ℕ, -(t : ℤ) ≤ (sigma alg t).2 ∧ (sigma alg t).2 ≤ t
  | 0 => by simp [sigma]
  | t + 1 => by
    obtain ⟨h1, h2⟩ := sigma_bounds alg t
    by_cases h : alg.term (sigma alg t).1 = true
    · rw [sigma, if_pos h]; push_cast; omega
    · obtain ⟨h3, h4⟩ := Move.toInt_bounds (alg.rule (V alg (sigma alg t).1)).2
      rw [sigma, if_neg h]; dsimp only; push_cast; omega

/-- If `1 < n`, some robot other than `i` sits exactly one step from `i` in direction `dir` (`hA`), and every such robot shows colour `x` (`hB`), then the `dir` side of the view of `i` in configuration `c` equals the ideal side `sideV phi x`: it is `some (1, {x})` when `1 ≤ phi` and `none` otherwise. -/
theorem side_eq (phi : ℕ∞) (c : Config C n k) (i : Fin k) (dir : ZMod n) (x : C) (hn : 1 < n)
    (hA : ∃ j, j ≠ i ∧ c.pos j = c.pos i + dir)
    (hB : ∀ j, j ≠ i → c.pos j = c.pos i + dir → c.col j = x) :
    side phi c i dir = sideV phi x := by
  unfold side sideV
  by_cases hphi : (1 : ℕ∞) ≤ phi
  · have hA' : ∃ j, j ≠ i ∧ c.pos j = c.pos i + dir * ((1 : ℕ) : ZMod n) := by
      simpa using hA
    have hphi' : ((1 : ℕ) : ℕ∞) ≤ phi := by simpa using hphi
    have hex : ∃ δ : ℕ, 1 ≤ δ ∧ δ < n ∧ (δ : ℕ∞) ≤ phi ∧
        ∃ j, j ≠ i ∧ c.pos j = c.pos i + dir * (δ : ZMod n) := ⟨1, le_rfl, hn, hphi', hA'⟩
    have h1 : Nat.find hex = 1 := by
      rw [Nat.find_eq_iff]
      refine ⟨⟨le_rfl, hn, hphi', hA'⟩, ?_⟩
      rintro m hm ⟨h, -⟩
      omega
    rw [dif_pos hex, if_pos hphi]
    congr 2
    · ext y
      simp only [h1, Set.mem_setOf_eq, Set.mem_singleton_iff, Nat.cast_one, mul_one]
      constructor
      · rintro ⟨j, hj, hp, rfl⟩
        exact hB j hj hp
      · rintro rfl
        obtain ⟨j, hj, hp⟩ := hA
        exact ⟨j, hj, hp, hB j hj hp⟩
  · have hno : ¬ ∃ δ : ℕ, 1 ≤ δ ∧ δ < n ∧ (δ : ℕ∞) ≤ phi ∧
        ∃ j, j ≠ i ∧ c.pos j = c.pos i + dir * (δ : ZMod n) := by
      rintro ⟨δ, h1, -, h3, -⟩
      exact hphi (le_trans (by exact_mod_cast h1) h3)
    rw [dif_neg hno, if_neg hphi]

/-- If `1 < n`, robot `i` shows colour `x` (`hcol`), and on both sides there is a robot one step away (`hAf`, `hAb`) all of whose colours are `x` (`hBf`, `hBb`), then the view of `i` in configuration `c` is the common view `V alg x`. -/
theorem view_eq_V (alg : Algo C) (c : Config C n k) (i : Fin k) (x : C) (hn : 1 < n)
    (hcol : c.col i = x)
    (hAf : ∃ j, j ≠ i ∧ c.pos j = c.pos i + 1)
    (hBf : ∀ j, j ≠ i → c.pos j = c.pos i + 1 → c.col j = x)
    (hAb : ∃ j, j ≠ i ∧ c.pos j = c.pos i + -1)
    (hBb : ∀ j, j ≠ i → c.pos j = c.pos i + -1 → c.col j = x) :
    view alg c i = V alg x := by
  unfold view V
  rw [side_eq alg.phi c i (-1) x hn hAb hBb, side_eq alg.phi c i 1 x hn hAf hBf, hcol]

/-- One round of a robot that follows the common run. -/
theorem step_track (alg : Algo C) (c : Config C n k) (r : Fin k) (b : ZMod n) (t : ℕ)
    (hpos : c.pos r = b + ((sigma alg t).2 : ZMod n)) (hcol : c.col r = (sigma alg t).1)
    (hview : alg.term (sigma alg t).1 = false → view alg c r = V alg (sigma alg t).1) :
    (step alg c).pos r = b + ((sigma alg (t + 1)).2 : ZMod n) ∧
      (step alg c).col r = (sigma alg (t + 1)).1 := by
  cases hT : alg.term (sigma alg t).1
  · have hv := hview hT
    simp only [step, hcol, hT, hv, sigma, Bool.false_eq_true, if_false, hpos]
    constructor
    · push_cast; ring
    · trivial
  · simp [step, hcol, hT, sigma, hpos]

/-! ### World `E`: two robots on a ring of two nodes -/

/-- The uniform world `E`. -/
abbrev worldE : World where
  n := 2
  k := 2
  start := fun r => (r.val : ZMod 2)
  one_le_k := by norm_num
  k_le_n := le_rfl
  start_inj := by decide

/-- In `ZMod 2`, adding `1` twice returns to the same element, so `x = 1 + x + 1` for every `x : ZMod 2`. -/
theorem zmod2_aux (x : ZMod 2) : x = 1 + x + 1 := by
  rw [add_comm 1 x, add_assoc, show (1 : ZMod 2) + 1 = 0 from rfl, add_zero]

/-- In the world `worldE`, every robot `r : Fin 2` follows the common run `sigma` at every round `t`: its position is `(r.val : ZMod 2) + ((sigma alg t).2 : ZMod 2)` and its colour is `(sigma alg t).1`. -/
theorem invE (alg : Algo C) : ∀ t (r : Fin 2),
    (run alg worldE t).pos r = (r.val : ZMod 2) + ((sigma alg t).2 : ZMod 2) ∧
      (run alg worldE t).col r = (sigma alg t).1
  | 0 => fun r => by simp [run, init, worldE, sigma]
  | t + 1 => fun r => by
    have ih := invE alg t
    refine step_track alg (run alg worldE t) r _ t (ih r).1 (ih r).2 (fun _ => ?_)
    refine view_eq_V alg _ r _ (by decide) (ih r).2 ?_ (fun j _ _ => (ih j).2) ?_
      (fun j _ _ => (ih j).2)
    · rcases r with ⟨_ | _ | rv, hr⟩
      · exact ⟨⟨1, by decide⟩, by simp, by
          rw [(ih ⟨1, by decide⟩).1, (ih ⟨0, hr⟩).1]; simp <;> first | exact zmod2_aux _ | ring⟩
      · exact ⟨⟨0, by decide⟩, by simp, by
          rw [(ih ⟨0, by decide⟩).1, (ih ⟨1, hr⟩).1]; simp <;> first | exact zmod2_aux _ | ring⟩
      · omega
    · rcases r with ⟨_ | _ | rv, hr⟩
      · exact ⟨⟨1, by decide⟩, by simp, by
          rw [(ih ⟨1, by decide⟩).1, (ih ⟨0, hr⟩).1]; simp <;> first | exact zmod2_aux _ | ring⟩
      · exact ⟨⟨0, by decide⟩, by simp, by
          rw [(ih ⟨0, by decide⟩).1, (ih ⟨1, hr⟩).1]; simp <;> first | exact zmod2_aux _ | ring⟩
      · omega

/-! ### World `E'`: `m` robots on consecutive nodes of a ring of `3m` nodes -/

/-- The number of robots of `E'` for the termination round `T` of `E`. -/
def mF (T : ℕ) : ℕ := 2 * T ^ 2 + 3

/-- If integers `a` and `b` have the same image in `ZMod N` (`h`) and their difference `a - b` lies strictly between `-(N : ℤ)` and `N` (`h1` and `h2`), then `a = b`: the difference is a multiple of `N` in that open interval, hence `0`. -/
theorem int_eq_of_cast_eq {N : ℕ} {a b : ℤ} (h : (a : ZMod N) = b)
    (h1 : -(N : ℤ) < a - b) (h2 : a - b < N) : a = b := by
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at h
  have := Int.eq_zero_of_abs_lt_dvd h (abs_lt.mpr ⟨by omega, by omega⟩)
  omega

/-- The non-uniform world `E'`. -/
abbrev worldF (T : ℕ) : World where
  n := 3 * mF T
  k := mF T
  start := fun i => (i.val : ZMod (3 * mF T))
  one_le_k := by unfold mF; omega
  k_le_n := by omega
  start_inj := by
    intro a b h
    have h' := congrArg ZMod.val h
    simp only [ZMod.val_natCast] at h'
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h'
    exact Fin.ext h'

/-- In `worldF T`, robot `i` follows the common run `sigma` at round `t` provided it starts far enough from both ends: `t ^ 2 ≤ i.val` and `i.val + t ^ 2 + 1 ≤ mF T`. Then its position is `(i.val : ZMod (3 * mF T)) + ((sigma alg t).2 : ZMod (3 * mF T))` and its colour is `(sigma alg t).1`. -/
theorem invF (alg : Algo C) (T : ℕ) : ∀ t (i : Fin (mF T)), t ^ 2 ≤ i.val → i.val + t ^ 2 + 1 ≤ mF T →
    (run alg (worldF T) t).pos i = (i.val : ZMod (3 * mF T)) + ((sigma alg t).2 : ZMod (3 * mF T)) ∧
      (run alg (worldF T) t).col i = (sigma alg t).1
  | 0 => fun i _ _ => by simp [run, init, worldF, sigma]
  | t + 1 => fun i hi1 hi2 => by
    have ih := invF alg T t
    have hsq : (t + 1) ^ 2 = t ^ 2 + 2 * t + 1 := by ring
    have hs := sigma_bounds alg t
    have hm : (worldF T).n = 3 * mF T := rfl
    -- every robot at a node next to robot `i` follows the common run
    have window : ∀ ε : ℤ, (ε = 1 ∨ ε = -1) → ∀ j : Fin (mF T), j ≠ i →
        (run alg (worldF T) t).pos j = (run alg (worldF T) t).pos i + (ε : ZMod (3 * mF T)) →
        (run alg (worldF T) t).col j = (sigma alg t).1 := by
      intro ε hε j _ hj
      obtain ⟨e, he1, he2, he⟩ := run_disp alg (worldF T) j t
      rw [(ih i (by omega) (by omega)).1, he] at hj
      have hj' : (((j.val : ℤ) + e : ℤ) : ZMod (3 * mF T)) =
          (((i.val : ℤ) + (sigma alg t).2 + ε : ℤ) : ZMod (3 * mF T)) := by
        push_cast; exact hj
      have hjv := j.isLt
      have hiv := i.isLt
      have := int_eq_of_cast_eq hj' (by push_cast; omega) (by push_cast; omega)
      exact (ih j (by omega) (by omega)).2
    refine step_track alg (run alg (worldF T) t) i _ t (ih i (by omega) (by omega)).1
      (ih i (by omega) (by omega)).2 (fun _ => ?_)
    have hn : 1 < (worldF T).n := by rw [hm]; unfold mF; omega
    refine view_eq_V alg _ i _ hn (ih i (by omega) (by omega)).2 ?_ ?_ ?_ ?_
    · refine ⟨⟨i.val + 1, by omega⟩, fun h => by simp [Fin.ext_iff] at h, ?_⟩
      rw [(ih _ (by simp; omega) (by simp; omega)).1, (ih i (by omega) (by omega)).1]
      push_cast; ring
    · intro j hj hp; exact window 1 (Or.inl rfl) j hj (by simpa using hp)
    · refine ⟨⟨i.val - 1, by omega⟩, fun h => by simp [Fin.ext_iff] at h; omega, ?_⟩
      rw [(ih _ (by simp; omega) (by simp; omega)).1, (ih i (by omega) (by omega)).1]
      have : 1 ≤ i.val := by omega
      simp only [Nat.cast_sub this]
      push_cast; ring
    · intro j hj hp; exact window (-1) (Or.inr rfl) j hj (by simpa using hp)

/-- In `E'`, two adjacent interior robots terminate at distance `1` instead of `3`. -/
theorem fails_F (alg : Algo C) (T : ℕ) (hT : alg.term (sigma alg T).1 = true) :
    ¬ Solves alg (worldF T) := by
  rintro ⟨t0, hterm, hU⟩
  have hmF : mF T = 2 * T ^ 2 + 3 := rfl
  let i : Fin (mF T) := ⟨T ^ 2, by omega⟩
  let i' : Fin (mF T) := ⟨T ^ 2 + 1, by omega⟩
  have hi := invF alg T T i (by simp [i]) (by simp [i]; omega)
  have hi' := invF alg T T i' (by simp [i']) (by simp [i']; omega)
  have key : ∀ r, alg.term ((run alg (worldF T) T).col r) = true →
      (run alg (worldF T) t0).pos r = (run alg (worldF T) T).pos r := by
    intro r hr
    rcases le_total T t0 with h | h
    · obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le h
      exact (run_frozen alg (worldF T) T r hr u).1
    · obtain ⟨u, hu⟩ := Nat.exists_eq_add_of_le h
      have h5 := (run_frozen alg (worldF T) t0 r (hterm r) u).1
      rw [← hu] at h5
      exact h5.symm
  have h1 := key i (by rw [hi.2]; exact hT)
  have h2 := key i' (by rw [hi'.2]; exact hT)
  have hne : i' ≠ i := by simp [i, i', Fin.ext_iff]
  have hb := (hU i).1 i' hne
  rw [h1, h2, hi.1, hi'.1] at hb
  have hdiff : ((i'.val : ℕ) : ZMod (3 * mF T)) + ((sigma alg T).2 : ZMod (3 * mF T)) -
      ((i.val : ZMod (3 * mF T)) + ((sigma alg T).2 : ZMod (3 * mF T))) = ((1 : ℕ) : ZMod (3 * mF T)) := by
    simp [i, i']
  have hb' : (3 * mF T) / mF T ≤ (((1 : ℕ) : ZMod (3 * mF T))).val := by
    rw [← hdiff]; exact hb
  rw [ZMod.val_natCast, Nat.mul_div_cancel _ (by omega), Nat.mod_eq_of_lt (by omega)] at hb'
  omega

/-- **Theorem 3 of [Shibata2026Myopic]**, for any colour type and any visibility `φ`. -/
theorem no_algorithm (alg : Algo C) : ∃ w : World, ¬ Solves alg w := by
  by_contra h0
  have h : ∀ w, Solves alg w := fun w => by
    by_contra hw
    exact h0 ⟨w, hw⟩
  obtain ⟨t, hterm, -⟩ := h worldE
  have hT : alg.term (sigma alg t).1 = true := by rw [← (invE alg t 0).2]; exact hterm 0
  exact fails_F alg t hT (h (worldF t))

/-! ### The model -/

/-- The model of the variant. -/
def model_explicit_termination : Model where
  assumptions := Claims.uniform_deployment_myopic.assumptions_explicit_termination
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

theorem model_explicit_termination_assumptions_eq :
    model_explicit_termination.assumptions =
      Claims.uniform_deployment_myopic.assumptions_explicit_termination := rfl

theorem model_explicit_termination_admits (alg : model_explicit_termination.Algo)
    (w : model_explicit_termination.World) : model_explicit_termination.admits alg w := trivial

theorem model_explicit_termination_question :
    Question model_explicit_termination .finite .finite .finite .finite := by
  rintro ⟨alg, -, -, -, -, -, hall⟩
  obtain ⟨w, hw⟩ := no_algorithm alg
  exact hw (hall w trivial)

theorem model_explicit_termination_row_lb :
    Claims.uniform_deployment_myopic.obligation_lb_Shibata2026Myopic_explicit_termination_0
      model_explicit_termination rfl :=
  model_explicit_termination_question

theorem model_explicit_termination_row_optimal_colours :
    Claims.uniform_deployment_myopic.obligation_optimal_colours_explicit_termination
      model_explicit_termination rfl :=
  model_explicit_termination_question

theorem model_explicit_termination_row_optimal_visibility :
    Claims.uniform_deployment_myopic.obligation_optimal_visibility_explicit_termination
      model_explicit_termination rfl :=
  model_explicit_termination_question

/-! ### Sanity of the model -/

/-- The algorithm whose initial colour is terminating. -/
def haltAlg : Algo ℕ := ⟨⊤, 0, fun _ => true, fun v => (v.own, .stay)⟩

/-- The algorithm that never shows a terminating colour. -/
def neverAlg : Algo ℕ := ⟨⊤, 0, fun _ => false, fun v => (v.own, .stay)⟩

theorem haltAlg_solves_worldE : Solves haltAlg worldE := by
  refine ⟨0, fun _ => rfl, ?_⟩
  show Uniform (⟨worldE.start, fun _ => (0 : ℕ)⟩ : Config ℕ 2 2)
  unfold Uniform
  decide

theorem neverAlg_fails_worldE : ¬ Solves neverAlg worldE := by
  rintro ⟨t, h, -⟩
  exact absurd (h 0) (by simp [neverAlg])

theorem haltAlg_fails_worldF : ¬ Solves haltAlg (worldF 0) :=
  fails_F haltAlg 0 rfl

end ExplicitTermination

end MobilityMatters.Survey.UniformDeploymentMyopic.Models
