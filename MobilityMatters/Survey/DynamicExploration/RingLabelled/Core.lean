module

public import MobilityMatters.Assemble.DynamicRing.Labelled
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.IntervalCases

@[expose] public section

/-!
# Three labelled agents on a dynamic ring: lifted runs (hub task #6077)

Shared by the protocols of `RingLabelled/Das.lean` and `RingLabelled/Mandal.lean`.  An execution of
the labelled engine (`Assemble/DynamicRing/Labelled.lean`) is lifted to integer coordinates: the
agents walk on `ℤ`, two agents are at one node when their coordinates agree modulo the ring size
`m`, and at most one edge is missing per round.

| content | Lean name | status |
|---|---|---|
| walks on the lifted ring, one missing edge per round | `Walk` | DEFINED |
| two agents walking apart from one node cover the ring | `Walk.cover` | PROVED |
| two agents walking against each other: progress, or both face the missing edge | `Walk.opp_step` | PROVED |
| the lifted run of a protocol, with labels, looks and stops | `Run`, `mkRun` | PROVED |
| from lifted runs to `UniformExplicit` | `uniform_of_runs` | PROVED |

This file states no row of the survey.
-/

namespace MobilityMatters.Survey.DynamicExploration.RingLabelled

open MobilityMatters.Assemble.DynamicGraph
open MobilityMatters.Assemble.DynamicRing
open MobilityMatters.Assemble.DynamicRing.Labelled

/-! ## Integer sequences with unit steps -/

/-- A sequence with steps at most one takes every value between its ends (upwards). -/
theorem ivt_up (f : ℕ → ℤ) (s : ℕ) : ∀ e, s ≤ e → (∀ u, s ≤ u → u < e → |f (u + 1) - f u| ≤ 1) →
    ∀ z, f s ≤ z → z ≤ f e → ∃ u, s ≤ u ∧ u ≤ e ∧ f u = z := by
  intro e hse
  induction e, hse using Nat.le_induction with
  | base => intro _ z h1 h2; exact ⟨s, le_rfl, le_rfl, le_antisymm h1 h2⟩
  | succ e he ih =>
    intro hst z h1 h2
    by_cases hz : z ≤ f e
    · obtain ⟨u, a, b, c⟩ := ih (fun u hu hu' => hst u hu (by omega)) z h1 hz
      exact ⟨u, a, by omega, c⟩
    · have := abs_le.1 (hst e he (by omega))
      exact ⟨e + 1, by omega, le_rfl, by omega⟩

/-- The downward form of `ivt_up`. -/
theorem ivt_down (f : ℕ → ℤ) (s e : ℕ) (hse : s ≤ e)
    (hst : ∀ u, s ≤ u → u < e → |f (u + 1) - f u| ≤ 1) (z : ℤ) (h1 : z ≤ f s) (h2 : f e ≤ z) :
    ∃ u, s ≤ u ∧ u ≤ e ∧ f u = z := by
  obtain ⟨u, a, b, c⟩ := ivt_up (fun t => - f t) s e hse
    (fun u hu hu' => by have := abs_le.1 (hst u hu hu'); rw [abs_le]; constructor <;> omega)
    (-z) (by simpa using h1) (by simpa using h2)
  exact ⟨u, a, b, by simpa using c⟩

/-- A unit-step sequence that avoids the multiples of `m` does not pass below one. -/
theorem gap_lb (m : ℤ) (f : ℕ → ℤ) (q : ℤ) (s : ℕ) : ∀ e, s ≤ e →
    (∀ u, s ≤ u → u < e → |f (u + 1) - f u| ≤ 1) → (∀ u, s ≤ u → u < e → ¬ m ∣ f u) →
    m * q ≤ f s → m * q ≤ f e := by
  intro e hse
  induction e, hse using Nat.le_induction with
  | base => intro _ _ h; exact h
  | succ e he ih =>
    intro hst hd h
    have h1 := ih (fun u hu hu' => hst u hu (by omega)) (fun u hu hu' => hd u hu (by omega)) h
    have h2 := abs_le.1 (hst e he (by omega))
    have h3 : f e ≠ m * q := fun h' => hd e he (by omega) (h' ▸ dvd_mul_right m q)
    omega

/-- The upper-bound form of `gap_lb`: if `s ≤ e`, every step of `f` on `s ≤ u < e` satisfies `|f (u + 1) - f u| ≤ 1`, no `u` with `s ≤ u < e` has `m ∣ f u`, and `f s ≤ m * q`, then `f e ≤ m * q`. Thus a unit-step sequence starting at or below a multiple of `m` and avoiding multiples of `m` on `[s, e)` does not pass above that multiple. -/
theorem gap_ub (m : ℤ) (f : ℕ → ℤ) (q : ℤ) (s e : ℕ) (hse : s ≤ e)
    (hst : ∀ u, s ≤ u → u < e → |f (u + 1) - f u| ≤ 1) (hd : ∀ u, s ≤ u → u < e → ¬ m ∣ f u)
    (h : f s ≤ m * q) : f e ≤ m * q := by
  have := gap_lb m (fun t => - f t) (-q) s e hse
    (fun u hu hu' => by have := abs_le.1 (hst u hu hu'); rw [abs_le]; constructor <;> omega)
    (fun u hu hu' => by simpa using hd u hu hu') (by simp only [mul_neg]; omega)
  simp only [mul_neg] at this
  omega

/-- A unit-step sequence that avoids the multiples of `m` moves by at most `m`. -/
theorem gap_abs (m : ℤ) (hm : 0 < m) (f : ℕ → ℤ) (s e : ℕ) (hse : s ≤ e)
    (hst : ∀ u, s ≤ u → u < e → |f (u + 1) - f u| ≤ 1) (hd : ∀ u, s ≤ u → u < e → ¬ m ∣ f u) :
    |f e - f s| ≤ m := by
  have h1 := Int.mul_ediv_add_emod (f s) m
  have h2 := Int.emod_nonneg (f s) (by omega : m ≠ 0)
  have h3 := Int.emod_lt_of_pos (f s) hm
  have a := gap_lb m f (f s / m) s e hse hst hd (by omega)
  have b := gap_ub m f (f s / m + 1) s e hse hst hd (by rw [mul_add]; omega)
  rw [mul_add] at b
  rw [abs_le]; constructor <;> omega

/-! ## Walks on the ring, in lifted coordinates -/

/-- Agents on a ring of `m` nodes in lifted integer coordinates.  In every round agent `i` intends
the step `g i t ∈ {-1, 0, 1}`; `B i t` says that the missing edge blocks it.  Only one edge is
missing in a round. -/
structure Walk (ι : Type) (m : ℕ) where
  X : ι → ℕ → ℤ
  g : ι → ℕ → ℤ
  B : ι → ℕ → Prop
  g_vals : ∀ i t, g i t = 0 ∨ g i t = 1 ∨ g i t = -1
  free : ∀ i t, ¬ B i t → X i (t + 1) = X i t + g i t
  blk : ∀ i t, B i t → X i (t + 1) = X i t
  B_ne : ∀ i t, B i t → g i t ≠ 0
  same : ∀ i j t, B i t → B j t → g i t = g j t → (m : ℤ) ∣ X i t - X j t
  opp : ∀ i j t, B i t → B j t → g i t = 1 → g j t = -1 → (m : ℤ) ∣ X i t + 1 - X j t
  together : ∀ i j t, (m : ℤ) ∣ X i t - X j t → g i t = g j t → (B i t ↔ B j t)

namespace Walk
variable {ι : Type} {m : ℕ} (W : Walk ι m)

/-- Agents `i` and `j` are at one node at time `t`. -/
def co (i j : ι) (t : ℕ) : Prop := (m : ℤ) ∣ W.X i t - W.X j t

/-- Symmetry of being at one node: if `W.co i j t`, i.e. `(m : ℤ) ∣ W.X i t - W.X j t`, then `W.co j i t`, i.e. `(m : ℤ) ∣ W.X j t - W.X i t`. -/
theorem co_symm {i j : ι} {t : ℕ} (h : W.co i j t) : W.co j i t := by
  have := (dvd_neg (α := ℤ)).2 h; rwa [neg_sub] at this

/-- Transitivity of being at one node at the same time `t`: from `W.co i j t` and `W.co j k t` conclude `W.co i k t`. -/
theorem co_trans {i j k : ι} {t : ℕ} (h : W.co i j t) (h' : W.co j k t) : W.co i k t := by
  have := dvd_add h h'; rwa [sub_add_sub_cancel] at this

/-- The exhaustive cases for one step of agent `i` at time `t`: either `W.B i t` holds and `W.X i (t + 1) = W.X i t` (the missing edge blocks the step), or `¬ W.B i t` and `W.X i (t + 1) = W.X i t + W.g i t` (the intended step `W.g i t` is taken). -/
theorem step_cases (i : ι) (t : ℕ) :
    (W.B i t ∧ W.X i (t + 1) = W.X i t) ∨ (¬ W.B i t ∧ W.X i (t + 1) = W.X i t + W.g i t) := by
  by_cases h : W.B i t
  · exact .inl ⟨h, W.blk i t h⟩
  · exact .inr ⟨h, W.free i t h⟩

/-- One step of agent `i` at time `t` changes its lifted position by at most one: `|W.X i (t + 1) - W.X i t| ≤ 1`, since the intended step `W.g i t` is in `{-1, 0, 1}` and a blocked step does not move. -/
theorem step_abs (i : ι) (t : ℕ) : |W.X i (t + 1) - W.X i t| ≤ 1 := by
  rw [abs_le]
  rcases W.step_cases i t with ⟨_, h⟩ | ⟨_, h⟩ <;> rcases W.g_vals i t with h' | h' | h' <;>
    constructor <;> omega

/-- If agent `i` intends no move at time `t` (`W.g i t = 0`), then its lifted position is unchanged: `W.X i (t + 1) = W.X i t`, whether or not the missing edge blocks it. -/
theorem stay {i : ι} {t : ℕ} (h : W.g i t = 0) : W.X i (t + 1) = W.X i t := by
  rcases W.step_cases i t with ⟨_, h'⟩ | ⟨_, h'⟩ <;> omega

/-- If agent `i` intends no move at every round `u` with `s ≤ u < e` (for `e ≥ s`), then its lifted position at `e` equals its position at `s`: `W.X i e = W.X i s`. -/
theorem stay_range {i : ι} {s : ℕ} : ∀ e, s ≤ e → (∀ u, s ≤ u → u < e → W.g i u = 0) →
    W.X i e = W.X i s := by
  intro e he
  induction e, he using Nat.le_induction with
  | base => intro _; rfl
  | succ e he ih =>
    intro h
    rw [W.stay (h e he (by omega)), ih fun u hu hu' => h u hu (by omega)]

/-- Agents at one node with one direction stay together. -/
theorem co_step {i j : ι} {t : ℕ} (h : W.co i j t) (hg : W.g i t = W.g j t) : W.co i j (t + 1) := by
  have hb := W.together i j t h hg
  unfold co at *
  rcases W.step_cases i t with ⟨a, h'⟩ | ⟨a, h'⟩ <;> rcases W.step_cases j t with ⟨b, h''⟩ | ⟨b, h''⟩
  · rwa [h', h'']
  · exact absurd (hb.1 a) b
  · exact absurd (hb.2 b) a
  · rw [h', h'', hg, add_sub_add_right_eq_sub]; exact h

/-- Two agents that move one way and are not together: one of them advances, by one. -/
theorem same_step {i j : ι} {t : ℕ} {w : ℤ} (hi : W.g i t = w) (hj : W.g j t = w)
    (hn : ¬ W.co i j t) : ¬ (W.B i t ∧ W.B j t) := fun h =>
  hn (W.same i j t h.1 h.2 (hi.trans hj.symm))

/-- **Same direction.**  Two agents walk one way for `e - s` rounds and are never together: their
advances sum to at least `e - s` and differ by at most `m`. -/
theorem samedir (hm : 0 < m) {i j : ι} {w : ℤ} (hw : w = 1 ∨ w = -1) {s : ℕ} : ∀ e, s ≤ e →
    (∀ u, s ≤ u → u < e → W.g i u = w ∧ W.g j u = w ∧ ¬ W.co i j u) →
    0 ≤ w * (W.X i e - W.X i s) ∧ 0 ≤ w * (W.X j e - W.X j s) ∧
    ((e : ℤ) - s ≤ w * (W.X i e - W.X i s) + w * (W.X j e - W.X j s)) ∧
    |w * (W.X i e - W.X i s) - w * (W.X j e - W.X j s)| ≤ m := by
  intro e he h
  have key : 0 ≤ w * (W.X i e - W.X i s) ∧ 0 ≤ w * (W.X j e - W.X j s) ∧
      ((e : ℤ) - s ≤ w * (W.X i e - W.X i s) + w * (W.X j e - W.X j s)) := by
    induction e, he using Nat.le_induction with
    | base => simp
    | succ e he ih =>
      obtain ⟨a, b, c⟩ := ih fun u hu hu' => h u hu (by omega)
      obtain ⟨gi, gj, hn⟩ := h e he (by omega)
      have hnb := W.same_step gi gj hn
      rcases W.step_cases i e with ⟨bi, h1⟩ | ⟨_, h1⟩ <;>
        rcases W.step_cases j e with ⟨bj, h2⟩ | ⟨_, h2⟩
      · exact absurd ⟨bi, bj⟩ hnb
      all_goals
        rw [h1, h2]; push_cast
        rcases hw with rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> omega
  refine ⟨key.1, key.2.1, key.2.2, ?_⟩
  have := gap_abs m (by exact_mod_cast hm) (fun t => W.X i t - W.X j t) s e he
    (fun u hu hu' => by
      obtain ⟨gi, gj, hn⟩ := h u hu hu'
      have hnb := W.same_step gi gj hn
      rw [abs_le]
      rcases W.step_cases i u with ⟨bi, h1⟩ | ⟨_, h1⟩ <;>
        rcases W.step_cases j u with ⟨bj, h2⟩ | ⟨_, h2⟩ <;> rw [h1, h2] <;>
        rcases hw with rfl | rfl <;> constructor <;> omega)
    (fun u hu hu' => (h u hu hu').2.2)
  rw [abs_le] at this ⊢
  rcases hw with rfl | rfl <;> constructor <;> omega

/-- Every node (residue) is visited in the time interval `[s, e]`. -/
def Cov (s e : ℕ) : Prop := ∀ z : ℤ, ∃ u, s ≤ u ∧ u ≤ e ∧ ∃ i, (m : ℤ) ∣ W.X i u - z

/-- Coverage is monotone in the time interval: if `W.Cov s e`, `s' ≤ s` and `e ≤ e'`, then `W.Cov s' e'`, since every witness time `u` with `s ≤ u ≤ e` also satisfies `s' ≤ u ≤ e'`. -/
theorem Cov.mono {s e s' e' : ℕ} (h : W.Cov s e) (hs : s' ≤ s) (he : e ≤ e') : W.Cov s' e' := by
  intro z; obtain ⟨u, a, b, c⟩ := h z; exact ⟨u, by omega, by omega, c⟩

/-- Coverage from a signed relative displacement: with `hm : 0 < m`, `s ≤ e`, agents `i` and `j` together at `s` (`hc : W.co i j s`), and the signed displacement difference `(W.X i e - W.X i s) - (W.X j e - W.X j s)` at least `(m : ℤ) - 1` (`hd`), every node residue is visited in `[s, e]`, i.e. `W.Cov s e`. -/
theorem cover_aux (hm : 0 < m) {i j : ι} {s e : ℕ} (hse : s ≤ e) (hc : W.co i j s)
    (hd : (m : ℤ) - 1 ≤ (W.X i e - W.X i s) - (W.X j e - W.X j s)) : W.Cov s e := by
  intro z
  have hm' : (0 : ℤ) < m := by exact_mod_cast hm
  -- the offset in `[b, b + m)` congruent to `z`
  let b := W.X j e - W.X j s
  let y := b + (z - W.X i s - b) % m
  have y1 := Int.emod_nonneg (z - W.X i s - b) (by omega : (m : ℤ) ≠ 0)
  have y2 := Int.emod_lt_of_pos (z - W.X i s - b) hm'
  have y3 := Int.mul_ediv_add_emod (z - W.X i s - b) m
  have hyz : (m : ℤ) ∣ W.X i s + y - z :=
    ⟨-((z - W.X i s - b) / m), by simp only [y, mul_neg]; omega⟩
  by_cases hy : 0 ≤ y
  · obtain ⟨u, a, c, h⟩ := ivt_up (W.X i) s e hse (fun u _ _ => W.step_abs i u)
      (W.X i s + y) (by omega) (by simp only [y, b] at *; omega)
    exact ⟨u, a, c, i, h ▸ hyz⟩
  · obtain ⟨u, a, c, h⟩ := ivt_down (W.X j) s e hse (fun u _ _ => W.step_abs j u)
      (W.X j s + y) (by omega) (by simp only [y, b] at *; omega)
    refine ⟨u, a, c, j, ?_⟩
    rw [h]
    have := dvd_sub hyz hc
    have e1 : W.X i s + y - z - (W.X i s - W.X j s) = W.X j s + y - z := by ring
    rwa [e1] at this

/-- **Coverage from relative displacement.**  Two agents together at time `s` whose displacements
since then differ by at least `m - 1` have visited every node. -/
theorem cover (hm : 0 < m) {i j : ι} {s e : ℕ} (hse : s ≤ e) (hc : W.co i j s)
    (hd : (m : ℤ) - 1 ≤ |(W.X i e - W.X i s) - (W.X j e - W.X j s)|) : W.Cov s e := by
  rcases le_abs.1 hd with h | h
  · exact W.cover_aux hm hse hc h
  · exact W.cover_aux hm hse (W.co_symm hc) (by omega)

/-- **Opposite directions.**  `i` walks along `w`, `j` against it: every round the difference
grows by one or two, unless both face the missing edge from its two ends. -/
theorem opp_step {i j : ι} {t : ℕ} {w : ℤ} (hw : w = 1 ∨ w = -1) (hi : W.g i t = w)
    (hj : W.g j t = -w) :
    (1 ≤ w * (W.X i (t + 1) - W.X j (t + 1)) - w * (W.X i t - W.X j t) ∧
      w * (W.X i (t + 1) - W.X j (t + 1)) - w * (W.X i t - W.X j t) ≤ 2) ∨
    (W.B i t ∧ W.B j t ∧ W.X i (t + 1) = W.X i t ∧ W.X j (t + 1) = W.X j t ∧
      (m : ℤ) ∣ w * (W.X i t - W.X j t) + 1) := by
  rcases W.step_cases i t with ⟨bi, h1⟩ | ⟨_, h1⟩ <;>
    rcases W.step_cases j t with ⟨bj, h2⟩ | ⟨_, h2⟩
  · right
    refine ⟨bi, bj, h1, h2, ?_⟩
    rcases hw with rfl | rfl
    · have := W.opp i j t bi bj hi hj
      have e : 1 * (W.X i t - W.X j t) + 1 = W.X i t + 1 - W.X j t := by ring
      rwa [e]
    · have := W.opp j i t bj bi (by omega) hi
      have e : -1 * (W.X i t - W.X j t) + 1 = W.X j t + 1 - W.X i t := by ring
      rwa [e]
  all_goals left; rw [h1, h2]; rcases hw with rfl | rfl <;> constructor <;> omega

end Walk

/-! ## The runs of the engine as walks -/

section Engine
variable {S : Type} {r : Reading}

/-- A protocol for three agents whose message is its state. -/
def proto (init : InitialLabel → S) (prog : LView S → S → S × Action) : LAlgorithm S S :=
  ⟨3, init, id, prog⟩

/-- The step an action asks for, in the agent's own orientation. -/
def aval : Action → ℤ
  | .port0 => 1
  | .port1 => -1
  | _ => 0

/-- The sign of an agent's private orientation. -/
def osign (w : LWorld r) (i : Fin 3) : ℤ := if w.base.reversed i then -1 else 1

/-- The orientation sign of agent `i` in world `w` is `1` or `-1`: it is `-1` exactly when `w.base.reversed i` holds, and `1` otherwise. -/
theorem osign_cases (w : LWorld r) (i : Fin 3) : osign w i = 1 ∨ osign w i = -1 := by
  unfold osign; split <;> simp

variable (init : InitialLabel → S) (prog : LView S → S → S × Action) (w : LWorld r)
  (h : w.base.team = 3) (sch : ℕ → Deletion w.base)
  (arbs : LArbitrationSchedule (proto init prog).forExecution w)

/-- The configuration at time `t`. -/
noncomputable def cfg (t : ℕ) : LConfig (proto init prog).forExecution w :=
  lrun (proto init prog).forExecution w h sch arbs t

/-- State, stop flag, node and intended step of agent `i` at time `t`. -/
noncomputable def stt (i : Fin 3) (t : ℕ) : S := (cfg init prog w h sch arbs t).state i
/-- The stop flag of agent `i` at time `t`: the `stopped i` field of the configuration `cfg init prog w h sch arbs t`. -/
noncomputable def stp (i : Fin 3) (t : ℕ) : Bool := (cfg init prog w h sch arbs t).stopped i
/-- The node of agent `i` at time `t`: the `pos i` field of the configuration `cfg init prog w h sch arbs t`, as an element of `Fin (w.base.n + 3)`. -/
noncomputable def nod (i : Fin 3) (t : ℕ) : Fin (w.base.n + 3) := (cfg init prog w h sch arbs t).pos i
/-- The last-blocked flag of agent `i` at time `t`: the `lastBlocked i` field of the configuration `cfg init prog w h sch arbs t`. -/
noncomputable def lbl (i : Fin 3) (t : ℕ) : Bool := (cfg init prog w h sch arbs t).lastBlocked i
/-- The view of agent `i` at time `t`: `lobservation` of the configuration `cfg init prog w h sch arbs t` for agent `i` under the protocol `proto init prog` in world `w`. -/
noncomputable def vw (i : Fin 3) (t : ℕ) : LView S :=
  lobservation (proto init prog).forExecution w (cfg init prog w h sch arbs t) i
/-- The action proposed by agent `i` at time `t`: the second component of `lproposed` for agent `i` in the configuration `cfg init prog w h sch arbs t`, under the protocol `proto init prog` in world `w`. -/
noncomputable def act (i : Fin 3) (t : ℕ) : Action :=
  (lproposed (proto init prog).forExecution w (cfg init prog w h sch arbs t) i).2
/-- The intended step of agent `i` at time `t`, in lifted coordinates: `osign w i * aval (act init prog w h sch arbs i t)`, i.e. the value `aval` assigns to the proposed action, corrected by the agent's orientation sign `osign w i`. Hence `stepG` takes values in `{-1, 0, 1}`. -/
noncomputable def stepG (i : Fin 3) (t : ℕ) : ℤ :=
  osign w i * aval (act init prog w h sch arbs i t)

/-- The lifted position. -/
noncomputable def lift (i : Fin 3) : ℕ → ℤ
  | 0 => (nod init prog w h sch arbs i 0).val
  | t + 1 => lift i t + if nod init prog w h sch arbs i (t + 1) = nod init prog w h sch arbs i t
      then 0 else stepG init prog w h sch arbs i t

/-- Every action has step value `0`, `1` or `-1`: `aval a = 0 ∨ aval a = 1 ∨ aval a = -1`. -/
theorem aval_cases (a : Action) : aval a = 0 ∨ aval a = 1 ∨ aval a = -1 := by cases a <;> simp [aval]

section Ring
variable {n : ℕ}

/-- The successor `p + 1` in `Fin (n + 3)` differs from the integer successor `p.val + 1` by a multiple of `n + 3`: `((n + 3 : ℕ) : ℤ) ∣ ((p + 1 : Fin (n + 3)).val : ℤ) - (p.val + 1)`. The difference is the wraparound correction when `p.val + 1` reaches `n + 3`. -/
theorem fin_succ_cast (p : Fin (n + 3)) :
    ((n + 3 : ℕ) : ℤ) ∣ ((p + 1 : Fin (n + 3)).val : ℤ) - (p.val + 1) := by
  have h1 : (p + 1 : Fin (n + 3)).val = (p.val + 1) % (n + 3) := by
    rw [Fin.val_add]; congr 1
  rw [h1]
  exact ⟨-(((p.val + 1) / (n + 3) : ℕ) : ℤ), by
    have := Nat.div_add_mod (p.val + 1) (n + 3)
    have h2 : (((n + 3) * ((p.val + 1) / (n + 3)) + (p.val + 1) % (n + 3) : ℕ) : ℤ) = (p.val + 1 : ℕ) := by
      rw [this]
    push_cast at h2 ⊢
    linarith⟩

/-- The predecessor `p - 1` in `Fin (n + 3)` differs from the integer predecessor `p.val - 1` by a multiple of `n + 3`: `((n + 3 : ℕ) : ℤ) ∣ ((p - 1 : Fin (n + 3)).val : ℤ) - (p.val - 1)`. The difference is the wraparound correction when `p.val = 0`. -/
theorem fin_pred_cast (p : Fin (n + 3)) :
    ((n + 3 : ℕ) : ℤ) ∣ ((p - 1 : Fin (n + 3)).val : ℤ) - (p.val - 1) := by
  have h := fin_succ_cast (p - 1)
  rw [sub_add_cancel] at h
  have := (dvd_neg (α := ℤ)).2 h
  have e : -((p.val : ℤ) - (((p - 1 : Fin (n + 3)).val : ℤ) + 1)) =
    ((p - 1 : Fin (n + 3)).val : ℤ) - (p.val - 1) := by ring
  rwa [e] at this

/-- Two elements of `Fin (n + 3)` whose integer values differ by a multiple of `n + 3` are equal: if `h : ((n + 3 : ℕ) : ℤ) ∣ (p.val : ℤ) - q.val`, then `p = q`, since both values lie in `[0, n + 3)`. -/
theorem fin_eq_of_dvd {p q : Fin (n + 3)} (h : ((n + 3 : ℕ) : ℤ) ∣ (p.val : ℤ) - q.val) : p = q := by
  obtain ⟨c, hc⟩ := h
  have hp := p.isLt; have hq := q.isLt
  have : c = 0 := by
    rcases lt_trichotomy c 0 with h | h | h
    · have : ((n + 3 : ℕ) : ℤ) * c ≤ ((n + 3 : ℕ) : ℤ) * (-1) :=
        mul_le_mul_of_nonneg_left (by omega) (by positivity)
      omega
    · exact h
    · have : ((n + 3 : ℕ) : ℤ) * 1 ≤ ((n + 3 : ℕ) : ℤ) * c :=
        mul_le_mul_of_nonneg_left (by omega) (by positivity)
      omega
  subst this
  exact Fin.ext (by omega)

/-- The successor of `p : Fin (n + 3)` is not `p` itself: `p + 1 ≠ p`, as `n + 3 > 1` rules out a full turn in one step. -/
theorem succ_ne (p : Fin (n + 3)) : p + 1 ≠ p := by
  intro h
  have := fin_succ_cast p
  rw [h] at this
  obtain ⟨c, hc⟩ := this
  have : ((n + 3 : ℕ) : ℤ) ∣ 1 := ⟨-c, by rw [mul_neg]; omega⟩
  have := Int.le_of_dvd (by norm_num) this
  omega

/-- Two steps from `p : Fin (n + 3)` do not return to `p`: `p + 1 + 1 ≠ p`, as `n + 3 > 2` rules out a full turn in two steps. -/
theorem succ_succ_ne (p : Fin (n + 3)) : p + 1 + 1 ≠ p := by
  intro h
  have h1 := fin_succ_cast p
  have h2 := fin_succ_cast (p + 1)
  rw [h] at h2
  have h3 := dvd_add h1 h2
  have e : ((p + 1 : Fin (n + 3)).val : ℤ) - (p.val + 1) + ((p.val : ℤ) - ((p + 1 : Fin (n + 3)).val + 1)) = -2 := by
    ring
  rw [e] at h3
  have := Int.le_of_dvd (by norm_num) ((dvd_neg (α := ℤ)).1 h3)
  omega

/-- In the cycle graph on `Fin (n + 3)`, `p` is adjacent to its successor: `(SimpleGraph.cycleGraph (n + 3)).Adj p (p + 1)`. -/
theorem cyc_adj (p : Fin (n + 3)) : (SimpleGraph.cycleGraph (n + 3)).Adj p (p + 1) :=
  request_is_cycle_edge p _ .port0 rfl

end Ring

variable {init prog w h sch arbs}

/-- The edge from `p` to `p + 1` is missing. -/
def miss (w : LWorld r) (d : Deletion w.base) (p : Fin (w.base.n + 3)) : Prop :=
  ¬ (snapshot w.base d).Adj p (p + 1)

/-- At most one edge of the form `p → p + 1` is missing under a deletion `d`: if `hp : miss w d p` and `hq : miss w d q`, then `p = q`. -/
theorem miss_unique {d : Deletion w.base} {p q : Fin (w.base.n + 3)} (hp : miss w d p)
    (hq : miss w d q) : p = q := by
  unfold miss at hp hq
  rcases d with _ | ⟨x, y⟩
  · exact absurd (cyc_adj p) hp
  · simp only [snapshot, deleteEdge, not_and, not_not] at hp hq
    have h1 := hp (cyc_adj p)
    have h2 := hq (cyc_adj q)
    rcases h1 with ⟨a, b⟩ | ⟨a, b⟩ <;> rcases h2 with ⟨c, e⟩ | ⟨c, e⟩
    · exact a.trans c.symm
    · exfalso
      have h3 : q = p + 1 := c.trans b.symm
      have h4 : q + 1 = p := e.trans a.symm
      rw [h3] at h4; exact succ_succ_ne p h4
    · exfalso
      have h3 : q = p + 1 := c.trans b.symm
      have h4 : q + 1 = p := e.trans a.symm
      rw [h3] at h4; exact succ_succ_ne p h4
    · exact a.trans c.symm

theorem cfg_succ (t : ℕ) : cfg init prog w h sch arbs (t + 1) =
    lstep (proto init prog).forExecution w (sch t) (cfg init prog w h sch arbs t)
      (arbs t (cfg init prog w h sch arbs t)) := rfl

/-- One round of one agent under unrestricted ports. -/
theorem round (hr : r.ports = .unrestricted) (i : Fin 3) (t : ℕ) :
    (stepG init prog w h sch arbs i t = 0 ∧
      nod init prog w h sch arbs i (t + 1) = nod init prog w h sch arbs i t ∧
      lbl init prog w h sch arbs i (t + 1) = false) ∨
    (stepG init prog w h sch arbs i t = 1 ∧
      ((lbl init prog w h sch arbs i (t + 1) = true ∧
        nod init prog w h sch arbs i (t + 1) = nod init prog w h sch arbs i t ∧
        miss w (sch t) (nod init prog w h sch arbs i t)) ∨
       (lbl init prog w h sch arbs i (t + 1) = false ∧
        nod init prog w h sch arbs i (t + 1) = nod init prog w h sch arbs i t + 1 ∧
        ¬ miss w (sch t) (nod init prog w h sch arbs i t)))) ∨
    (stepG init prog w h sch arbs i t = -1 ∧
      ((lbl init prog w h sch arbs i (t + 1) = true ∧
        nod init prog w h sch arbs i (t + 1) = nod init prog w h sch arbs i t ∧
        miss w (sch t) (nod init prog w h sch arbs i t - 1)) ∨
       (lbl init prog w h sch arbs i (t + 1) = false ∧
        nod init prog w h sch arbs i (t + 1) = nod init prog w h sch arbs i t - 1 ∧
        ¬ miss w (sch t) (nod init prog w h sch arbs i t - 1)))) := by
  classical
  have key : ∀ (c : LConfig (proto init prog).forExecution w) (d : Deletion w.base)
      (arb : LArbitration (proto init prog).forExecution w c) (i : Fin 3) (a : Action),
      (lproposed (proto init prog).forExecution w c i).2 = a →
      (osign w i * aval a = 0 ∧ (lstep _ w d c arb).pos i = c.pos i ∧
        (lstep _ w d c arb).lastBlocked i = false) ∨
      (osign w i * aval a = 1 ∧
        (((lstep _ w d c arb).lastBlocked i = true ∧ (lstep _ w d c arb).pos i = c.pos i ∧
            miss w d (c.pos i)) ∨
         ((lstep _ w d c arb).lastBlocked i = false ∧ (lstep _ w d c arb).pos i = c.pos i + 1 ∧
            ¬ miss w d (c.pos i)))) ∨
      (osign w i * aval a = -1 ∧
        (((lstep _ w d c arb).lastBlocked i = true ∧ (lstep _ w d c arb).pos i = c.pos i ∧
            miss w d (c.pos i - 1)) ∨
         ((lstep _ w d c arb).lastBlocked i = false ∧ (lstep _ w d c arb).pos i = c.pos i - 1 ∧
            ¬ miss w d (c.pos i - 1)))) := by
    intro c d arb i a ha
    have hplus : ∀ p : Fin (w.base.n + 3),
        (move (snapshot w.base d) p (.move (p + 1)) = p ∧ miss w d p) ∨
        (move (snapshot w.base d) p (.move (p + 1)) = p + 1 ∧ ¬ miss w d p) := by
      intro p
      by_cases hp : miss w d p
      · left; exact ⟨by simp only [move]; rw [ite_eq_right hp], hp⟩
      · right; refine ⟨?_, hp⟩
        simp only [move]; rw [ite_eq_left (not_not.1 hp)]
    have hminus : ∀ p : Fin (w.base.n + 3),
        (move (snapshot w.base d) p (.move (p - 1)) = p ∧ miss w d (p - 1)) ∨
        (move (snapshot w.base d) p (.move (p - 1)) = p - 1 ∧ ¬ miss w d (p - 1)) := by
      intro p
      have hs : (snapshot w.base d).Adj p (p - 1) ↔ ¬ miss w d (p - 1) := by
        unfold miss
        rw [not_not, sub_add_cancel, SimpleGraph.adj_comm]
      by_cases hp : miss w d (p - 1)
      · left; refine ⟨?_, hp⟩
        simp only [move]; rw [ite_eq_right (fun h => hs.1 h hp)]
      · right; refine ⟨?_, hp⟩
        simp only [move]; rw [ite_eq_left (hs.2 hp)]
    have pne : ∀ p : Fin (w.base.n + 3), p - 1 ≠ p := fun p hp => by
      have := succ_ne (p - 1); rw [sub_add_cancel] at this; exact this hp.symm
    have hpos : (lstep _ w d c arb).pos i = lnext _ w d c arb i := rfl
    have hbl : (lstep _ w d c arb).lastBlocked i =
      (laccess _ w c arb i && decide (lnext _ w d c arb i = c.pos i)) := rfl
    have hac : laccess _ w c arb i = (desiredPort w.base i a).isSome := by
      unfold laccess; rw [hr, ha]; rfl
    rw [hpos, hbl]
    unfold lnext
    rw [hac, ha]
    unfold osign agentRequest
    cases hv : w.base.reversed i <;> cases a <;>
      simp only [desiredPort, aval, request, Option.isSome, hv, Bool.false_eq_true,
        ↓reduceIte, Bool.true_and, Bool.false_and, decide_eq_true_eq, decide_eq_false_iff_not]
    all_goals first
      | (left; refine ⟨by norm_num, ?_, ?_⟩ <;> first | rfl | trivial | simp)
      | (right; left; refine ⟨by norm_num, ?_⟩
         rcases hplus (c.pos i) with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a]
         · exact .inl ⟨rfl, rfl, b⟩
         · exact .inr ⟨succ_ne _, rfl, b⟩)
      | (right; right; refine ⟨by norm_num, ?_⟩
         rcases hminus (c.pos i) with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a]
         · exact .inl ⟨rfl, rfl, b⟩
         · exact .inr ⟨pne _, rfl, b⟩)
  exact key _ _ _ i _ rfl

variable (init prog w h sch arbs) in
theorem lift_nod (hr : r.ports = .unrestricted) (i : Fin 3) (t : ℕ) :
    ((w.base.n + 3 : ℕ) : ℤ) ∣ ((nod init prog w h sch arbs i t).val : ℤ) - lift init prog w h sch arbs i t := by
  induction t with
  | zero => simp [lift]
  | succ t ih =>
    simp only [lift]
    rcases round (h := h) (sch := sch) (arbs := arbs) hr i t with ⟨_, b, _⟩ | ⟨a, ⟨_, b, _⟩ | ⟨_, b, _⟩⟩ | ⟨a, ⟨_, b, _⟩ | ⟨_, b, _⟩⟩
    · rw [ite_eq_left b, b, add_zero]; exact ih
    · rw [ite_eq_left b, b, add_zero]; exact ih
    · rw [ite_eq_right (by rw [b]; exact succ_ne _), b, a]
      have := dvd_add (fin_succ_cast (nod init prog w h sch arbs i t)) ih
      convert this using 1; ring
    · rw [ite_eq_left b, b, add_zero]; exact ih
    · rw [ite_eq_right (by
        rw [b]; intro hp
        have := succ_ne (nod init prog w h sch arbs i t - 1); rw [sub_add_cancel] at this
        exact this hp.symm), b, a]
      have := dvd_add (fin_pred_cast (nod init prog w h sch arbs i t)) ih
      convert this using 1; ring

variable (init prog w h sch arbs) in
theorem nod_eq_iff' (hr : r.ports = .unrestricted) (i j : Fin 3) (t t' : ℕ) :
    ((w.base.n + 3 : ℕ) : ℤ) ∣ lift init prog w h sch arbs i t - lift init prog w h sch arbs j t' ↔
      nod init prog w h sch arbs i t = nod init prog w h sch arbs j t' := by
  have h1 := lift_nod init prog w h sch arbs hr i t
  have h2 := lift_nod init prog w h sch arbs hr j t'
  constructor
  · intro h3
    apply fin_eq_of_dvd
    have := dvd_sub (dvd_add h1 h3) h2
    convert this using 1; ring
  · intro h3
    rw [h3] at h1
    have := dvd_sub h2 h1
    convert this using 1; ring

variable (init prog w h sch arbs) in
theorem nod_eq_iff (hr : r.ports = .unrestricted) (i j : Fin 3) (t : ℕ) :
    ((w.base.n + 3 : ℕ) : ℤ) ∣ lift init prog w h sch arbs i t - lift init prog w h sch arbs j t ↔
      nod init prog w h sch arbs i t = nod init prog w h sch arbs j t :=
  nod_eq_iff' init prog w h sch arbs hr i j t t

variable (init prog w h sch arbs) in
/-- **The run as a walk**, for unrestricted ports. -/
noncomputable def walk (hr : r.ports = .unrestricted) : Walk (Fin 3) (w.base.n + 3) where
  X := lift init prog w h sch arbs
  g := stepG init prog w h sch arbs
  B i t := lbl init prog w h sch arbs i (t + 1) = true
  g_vals i t := by
    rcases round (h := h) (sch := sch) (arbs := arbs) hr i t with a | a | a
    · exact .inl a.1
    · exact .inr (.inl a.1)
    · exact .inr (.inr a.1)
  free i t hb := by
    simp only [lift]
    rcases round (h := h) (sch := sch) (arbs := arbs) hr i t with ⟨a, b, _⟩ | ⟨a, ⟨c, b, _⟩ | ⟨_, b, _⟩⟩ | ⟨a, ⟨c, b, _⟩ | ⟨_, b, _⟩⟩
    · rw [ite_eq_left b, a]
    · exact absurd c hb
    · rw [ite_eq_right (by rw [b]; exact succ_ne _)]
    · exact absurd c hb
    · rw [ite_eq_right (by
        rw [b]; intro hp
        have := succ_ne (nod init prog w h sch arbs i t - 1); rw [sub_add_cancel] at this
        exact this hp.symm)]
  blk i t hb := by
    simp only [lift]
    rcases round (h := h) (sch := sch) (arbs := arbs) hr i t with ⟨a, b, c⟩ | ⟨a, ⟨c, b, _⟩ | ⟨c, b, _⟩⟩ | ⟨a, ⟨c, b, _⟩ | ⟨c, b, _⟩⟩
    · rw [ite_eq_left b, add_zero]
    · rw [ite_eq_left b, add_zero]
    · rw [c] at hb; cases hb
    · rw [ite_eq_left b, add_zero]
    · rw [c] at hb; cases hb
  B_ne i t hb := by
    rcases round (h := h) (sch := sch) (arbs := arbs) hr i t with ⟨a, b, c⟩ | ⟨a, _⟩ | ⟨a, _⟩
    · rw [c] at hb; cases hb
    · rw [a]; norm_num
    · rw [a]; norm_num
  same i j t hi hj hg := by
    rw [nod_eq_iff init prog w h sch arbs hr]
    rcases round (h := h) (sch := sch) (arbs := arbs) hr i t with ⟨a, b, c⟩ | ⟨a, ⟨c, b, e⟩ | ⟨c, b, _⟩⟩ | ⟨a, ⟨c, b, e⟩ | ⟨c, b, _⟩⟩ <;>
    rcases round (h := h) (sch := sch) (arbs := arbs) hr j t with ⟨a', b', c'⟩ | ⟨a', ⟨c', b', e'⟩ | ⟨c', b', _⟩⟩ | ⟨a', ⟨c', b', e'⟩ | ⟨c', b', _⟩⟩
    all_goals first
      | (rw [c] at hi; cases hi; done)
      | (rw [c'] at hj; cases hj; done)
      | (rw [a, a'] at hg; norm_num at hg; done)
      | exact miss_unique e e'
      | exact sub_left_injective (miss_unique e e')
  opp i j t hi hj gi gj := by
    rcases round (h := h) (sch := sch) (arbs := arbs) hr i t with ⟨a, b, c⟩ | ⟨a, ⟨c, b, e⟩ | ⟨c, b, _⟩⟩ | ⟨a, ⟨c, b, e⟩ | ⟨c, b, _⟩⟩ <;>
    rcases round (h := h) (sch := sch) (arbs := arbs) hr j t with ⟨a', b', c'⟩ | ⟨a', ⟨c', b', e'⟩ | ⟨c', b', _⟩⟩ | ⟨a', ⟨c', b', e'⟩ | ⟨c', b', _⟩⟩
    all_goals first
      | (rw [c] at hi; cases hi; done)
      | (rw [c'] at hj; cases hj; done)
      | (rw [a] at gi; norm_num at gi; done)
      | (rw [a'] at gj; norm_num at gj; done)
      | skip
    have e1 := miss_unique e e'
    have h1 := lift_nod init prog w h sch arbs hr i t
    have h2 := lift_nod init prog w h sch arbs hr j t
    have h3 := fin_succ_cast (nod init prog w h sch arbs i t)
    rw [show nod init prog w h sch arbs i t + 1 = nod init prog w h sch arbs j t by
      rw [e1, sub_add_cancel]] at h3
    have := dvd_sub (dvd_sub h2 h1) h3
    convert this using 1; ring
  together i j t hc hg := by
    rw [nod_eq_iff init prog w h sch arbs hr] at hc
    rcases round (h := h) (sch := sch) (arbs := arbs) hr i t with ⟨a, b, c⟩ | ⟨a, ⟨c, b, e⟩ | ⟨c, b, e⟩⟩ | ⟨a, ⟨c, b, e⟩ | ⟨c, b, e⟩⟩ <;>
    rcases round (h := h) (sch := sch) (arbs := arbs) hr j t with ⟨a', b', c'⟩ | ⟨a', ⟨c', b', e'⟩ | ⟨c', b', e'⟩⟩ | ⟨a', ⟨c', b', e'⟩ | ⟨c', b', e'⟩⟩
    all_goals first
      | (rw [c, c']; done)
      | (rw [a, a'] at hg; norm_num at hg; done)
      | (rw [hc] at e; exact absurd e e')
      | (rw [hc] at e; exact absurd e' e)

variable (init prog w h sch arbs)

theorem stp_zero (i : Fin 3) : stp init prog w h sch arbs i 0 = false := rfl
theorem lbl_zero (i : Fin 3) : lbl init prog w h sch arbs i 0 = false := rfl

theorem stt_zero (hl : r.labelled = true) (i : Fin 3) :
    stt init prog w h sch arbs i 0 = init (some (w.label i.val + 1, w.bits)) :=
  linit_labelled (proto init prog) w hl h i

theorem stt_succ (i : Fin 3) (t : ℕ) (hs : stp init prog w h sch arbs i t = false) :
    stt init prog w h sch arbs i (t + 1) =
      (prog (vw init prog w h sch arbs i t) (stt init prog w h sch arbs i t)).1 ∧
    act init prog w h sch arbs i t =
      (prog (vw init prog w h sch arbs i t) (stt init prog w h sch arbs i t)).2 := by
  have hs' : (cfg init prog w h sch arbs t).stopped i = false := hs
  have : lproposed (proto init prog).forExecution w (cfg init prog w h sch arbs t) i =
      prog (vw init prog w h sch arbs i t) (stt init prog w h sch arbs i t) := by
    unfold lproposed; rw [hs']; rfl
  exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩

/-- A stopped agent keeps its state. -/
theorem stt_stopped (i : Fin 3) (t : ℕ) (hs : stp init prog w h sch arbs i t = true) :
    stt init prog w h sch arbs i (t + 1) = stt init prog w h sch arbs i t ∧
    act init prog w h sch arbs i t = .stay := by
  have hs' : (cfg init prog w h sch arbs t).stopped i = true := hs
  have : lproposed (proto init prog).forExecution w (cfg init prog w h sch arbs t) i =
      (stt init prog w h sch arbs i t, .stay) := by
    unfold lproposed; rw [hs']; rfl
  exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩

theorem stp_succ (i : Fin 3) (t : ℕ) : stp init prog w h sch arbs i (t + 1) = true ↔
    stp init prog w h sch arbs i t = true ∨ act init prog w h sch arbs i t = .terminate := by
  have : stp init prog w h sch arbs i (t + 1) =
    (stp init prog w h sch arbs i t || decide (act init prog w h sch arbs i t = .terminate)) := rfl
  rw [this, Bool.or_eq_true, decide_eq_true_eq]

/-- The states an agent receives at its node. -/
def here (v : LView S) : Set S := {p | ∃ n, (n, p) ∈ v.present}
/-- The states an agent receives from the agents it has just crossed. -/
def crs (v : LView S) : Set S := {p | ∃ n, (n, p) ∈ v.crossed}

theorem mem_here (hm : r.nodeMessages = true) (i : Fin 3) (t : ℕ) (p : S) :
    p ∈ here (vw init prog w h sch arbs i t) ↔ ∃ j, j ≠ i ∧
      nod init prog w h sch arbs j t = nod init prog w h sch arbs i t ∧
      (r.invisibleStopped = false ∨ stp init prog w h sch arbs j t = false) ∧
      p = stt init prog w h sch arbs j t := by
  simp only [here, vw, lobservation, hm, ↓reduceIte, Set.mem_ofPred_eq, Multiset.mem_map,
    Finset.mem_val, Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq]
  constructor
  · rintro ⟨n, j, ⟨a, b, c⟩, _, d⟩
    refine ⟨j, a, b, ?_, d.symm⟩
    simpa [visible, stp] using c
  · rintro ⟨j, a, b, c, d⟩
    exact ⟨_, j, ⟨a, b, by simpa [visible, stp] using c⟩, rfl, d.symm⟩

theorem crs_zero (i : Fin 3) : crs (vw init prog w h sch arbs i 0) = ∅ := by
  ext p; simp [crs, vw, lobservation, cfg, lrun, linit]

theorem mem_crs (hm : r.crossing = true) (i : Fin 3) (t : ℕ) (p : S) :
    p ∈ crs (vw init prog w h sch arbs i (t + 1)) ↔ ∃ j,
      nod init prog w h sch arbs j t ≠ nod init prog w h sch arbs i t ∧
      nod init prog w h sch arbs j (t + 1) = nod init prog w h sch arbs i t ∧
      nod init prog w h sch arbs i (t + 1) = nod init prog w h sch arbs j t ∧
      p = stt init prog w h sch arbs j (t + 1) := by
  classical
  have : (vw init prog w h sch arbs i (t + 1)).crossed =
      (lstep (proto init prog).forExecution w (sch t) (cfg init prog w h sch arbs t)
        (arbs t (cfg init prog w h sch arbs t))).crossed i := rfl
  simp only [crs, this, Set.mem_ofPred_eq]
  simp only [lstep, hm, ↓reduceIte, Multiset.mem_map, Finset.mem_val, Finset.mem_filter,
    Finset.mem_univ, true_and, Prod.mk.injEq]
  constructor
  · rintro ⟨n, j, ⟨a, b, c⟩, _, d⟩; exact ⟨j, a, b, c, d.symm⟩
  · rintro ⟨j, a, b, c, d⟩; exact ⟨_, j, ⟨a, b, c⟩, rfl, d.symm⟩

theorem vw_blocked (i : Fin 3) (t : ℕ) :
    (vw init prog w h sch arbs i t).lastBlocked = lbl init prog w h sch arbs i t := rfl

/-- Coverage of the walk is coverage of the run. -/
theorem covered_of_cov (hr : r.ports = .unrestricted) {s e : ℕ}
    (hc : (walk init prog w h sch arbs hr).Cov s e) :
    Covered (proto init prog).forExecution w h sch arbs e := by
  intro v
  obtain ⟨u, _, b, i, hi⟩ := hc (v.val : ℤ)
  have hi : ((w.base.n + 3 : ℕ) : ℤ) ∣ lift init prog w h sch arbs i u - (v.val : ℤ) := hi
  refine ⟨u, b, i, ?_⟩
  have h1 := lift_nod init prog w h sch arbs hr i u
  apply fin_eq_of_dvd
  have := dvd_add h1 hi
  convert this using 1
  simp only [nod, cfg]; ring

/-- **The explicit goal from simultaneous or late stops**: coverage by `T₀`, no stop decision
before `T₀`, and every agent has decided by `T`. -/
theorem explicit_of (T₀ T : ℕ) (hT : T₀ ≤ T)
    (hc : Covered (proto init prog).forExecution w h sch arbs T₀)
    (hn : ∀ i t, act init prog w h sch arbs i t = .terminate → T₀ ≤ t)
    (hs : ∀ i, ∃ t ≤ T, stp init prog w h sch arbs i (t + 1) = true) :
    ExplicitBy (proto init prog).forExecution w h sch arbs T := by
  refine ⟨fun v => ?_, hs, fun t i h1 h2 v => ?_⟩
  · obtain ⟨u, a, b⟩ := hc v; exact ⟨u, a.trans hT, b⟩
  · have h3 : stp init prog w h sch arbs i t = false := h1
    rcases (stp_succ init prog w h sch arbs i t).1 h2 with h4 | h4
    · rw [h3] at h4; cases h4
    · obtain ⟨u, a, b⟩ := hc v
      exact ⟨u, a.trans (hn i t h4), b⟩

end Engine

/-! ## Runs of three labelled agents, free of the engine -/

/-- What the proofs use of a run of three labelled agents on `m` nodes: the walk, the states, the
stop flags, the actions and the views, with names in `[1, 2 ^ bits]` and orientation signs. -/
structure Run {S : Type} (r : Reading) (init : InitialLabel → S) (prog : LView S → S → S × Action)
    (m bits : ℕ) where
  W : Walk (Fin 3) m
  st : Fin 3 → ℕ → S
  stop : Fin 3 → ℕ → Bool
  ac : Fin 3 → ℕ → Action
  v : Fin 3 → ℕ → LView S
  nm : Fin 3 → ℕ
  o : Fin 3 → ℤ
  hm : 3 ≤ m
  o_cases : ∀ i, o i = 1 ∨ o i = -1
  nm_pos : ∀ i, 1 ≤ nm i
  nm_lt : ∀ i, nm i - 1 < 2 ^ bits
  nm_inj : ∀ i j, nm i = nm j → i = j
  st0 : ∀ i, st i 0 = init (some (nm i, bits))
  stop0 : ∀ i, stop i 0 = false
  step : ∀ i t, stop i t = false →
    st i (t + 1) = (prog (v i t) (st i t)).1 ∧ ac i t = (prog (v i t) (st i t)).2
  stopped : ∀ i t, stop i t = true → st i (t + 1) = st i t ∧ ac i t = .stay
  stop_succ : ∀ i t, stop i (t + 1) = true ↔ stop i t = true ∨ ac i t = .terminate
  g_eq : ∀ i t, W.g i t = o i * aval (ac i t)
  bl0 : ∀ i, (v i 0).lastBlocked = false
  bl : ∀ i t, (v i (t + 1)).lastBlocked = true ↔ W.B i t
  mem_here : ∀ i t p, p ∈ here (v i t) ↔ ∃ j, j ≠ i ∧ W.co j i t ∧
    (r.invisibleStopped = false ∨ stop j t = false) ∧ p = st j t
  crs0 : ∀ i, crs (v i 0) = ∅
  mem_crs : r.crossing = true → ∀ i t p, p ∈ crs (v i (t + 1)) ↔ ∃ j, ¬ W.co j i t ∧
    (m : ℤ) ∣ W.X j (t + 1) - W.X i t ∧ (m : ℤ) ∣ W.X i (t + 1) - W.X j t ∧ p = st j (t + 1)

/-- The run of the engine. -/
noncomputable def mkRun {S : Type} {r : Reading} (init : InitialLabel → S)
    (prog : LView S → S → S × Action) (w : LWorld r) (h : w.base.team = 3)
    (sch : ℕ → Deletion w.base) (arbs : LArbitrationSchedule (proto init prog).forExecution w)
    (hr : r.ports = .unrestricted) (hl : r.labelled = true) (hm : r.nodeMessages = true) :
    Run r init prog (w.base.n + 3) w.bits where
  W := walk init prog w h sch arbs hr
  st := stt init prog w h sch arbs
  stop := stp init prog w h sch arbs
  ac := act init prog w h sch arbs
  v := vw init prog w h sch arbs
  nm i := w.label i + 1
  o := osign w
  hm := by omega
  o_cases := osign_cases w
  nm_pos i := by omega
  nm_lt i := by have := w.label_lt hl i (by omega); omega
  nm_inj i j hij := Fin.ext (w.label_inj hl i (by omega) j (by omega) (by omega))
  st0 := stt_zero init prog w h sch arbs hl
  stop0 := stp_zero init prog w h sch arbs
  step := stt_succ init prog w h sch arbs
  stopped := stt_stopped init prog w h sch arbs
  stop_succ := stp_succ init prog w h sch arbs
  g_eq _ _ := rfl
  bl0 := lbl_zero init prog w h sch arbs
  bl _ _ := Iff.rfl
  mem_here i t p := by
    rw [RingLabelled.mem_here init prog w h sch arbs hm]
    refine exists_congr fun j => and_congr_right fun _ => and_congr_left fun _ => ?_
    exact (nod_eq_iff init prog w h sch arbs hr j i t).symm
  crs0 := crs_zero init prog w h sch arbs
  mem_crs hc i t p := by
    rw [RingLabelled.mem_crs init prog w h sch arbs hc]
    refine exists_congr fun j => ?_
    rw [← nod_eq_iff' init prog w h sch arbs hr j i (t + 1) t,
      ← nod_eq_iff' init prog w h sch arbs hr i j (t + 1) t, Ne,
      ← nod_eq_iff init prog w h sch arbs hr j i t]
    exact Iff.rfl

/-- **From runs to the row**: if in every run all agents decide by `T`, no decision comes before
`T₀`, and the walk covers the ring by `T₀`, the protocol meets the explicit goal by `T`. -/
theorem uniform_of_runs {S : Type} {r : Reading} (init : InitialLabel → S)
    (prog : LView S → S → S × Action) (w : LWorld r)
    (hr : r.ports = .unrestricted) (hl : r.labelled = true) (hm : r.nodeMessages = true) (T : ℕ)
    (H : ∀ R : Run r init prog (w.base.n + 3) w.bits, ∃ T₀ ≤ T, R.W.Cov 0 T₀ ∧
      (∀ i t, R.ac i t = .terminate → T₀ ≤ t) ∧ ∀ i, ∃ t ≤ T, R.stop i (t + 1) = true) :
    UniformExplicit (proto init prog).forExecution w T := by
  intro h sch arbs
  obtain ⟨T₀, h0, h1, h2, h3⟩ := H (mkRun init prog w h sch arbs hr hl hm)
  exact explicit_of init prog w h sch arbs T₀ T h0 (covered_of_cov init prog w h sch arbs hr h1) h2 h3

end MobilityMatters.Survey.DynamicExploration.RingLabelled
