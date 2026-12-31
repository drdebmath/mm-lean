module

public import MobilityMatters.Survey.DynamicExploration.RingLabelled.Core
public import Mathlib.Data.Nat.Log

@[expose] public section

/-!
# [Mandal2023Live], ring: three labelled agents with crossing detection (hub task #6077)

A protocol for three agents with `k`-bit labels, no bound on the ring size `m`, and exchange of
messages at a node and when crossing on an edge, which explores and terminates explicitly within
`7 m + m · 2 ^ k` rounds.

| source | Lean name | status |
|---|---|---|
| [Mandal2023Live] §II p. 3, footnote 2 p. 5, §IV p. 5, Thm IV.8 (arXiv pp. 8-9) | `mandal_row` | PROVED |
| first meeting within `2 ^ k (m - 2) + m - 3` rounds | `first_enc` | PROVED |
| a certificate within `3 m + 4` rounds of the runner stage | `J.fi` | PROVED |
| all agents know a deadline `m` rounds after the first certificate | `Fi.spread` | PROVED |

## The protocol

1. *Free agents* walk in phases of `2 ^ i` rounds, in the direction given by label bit `i mod k`.
   Some bit separates the three directions, so two agents meet or cross.
2. The two agents that meet become *runners* and walk apart; the third becomes the *messenger* when
   it reaches a runner, and walks from one runner to the other, turning at each visit.
3. *Certificates.*  The runners meet again; or the messenger goes from one runner to the other in
   fewer rounds than the runners had been walking when it left, which is possible only if both faced
   the same missing edge, with everything between them explored.
4. The agents holding a certificate set a deadline about `m` rounds ahead and walk towards each
   other through the ring, so that the third agent is met before the deadline; all stop then.

## Declared deviations

* The protocol follows the outline of the paper but is not its algorithm in detail.  The row asserts
  that some protocol for three agents meets the bound; the statement is the row, unchanged.
* States and messages are unbounded, as the model allows.
* The case of one-bit labels is vacuous: three distinct labels need two bits.
-/

namespace MobilityMatters.Survey.DynamicExploration.RingLabelled.Mandal

open MobilityMatters.Assemble.DynamicRing
open MobilityMatters.Assemble.DynamicRing.Labelled

/-! ## The protocol -/

/-- The role of an agent: `free` (no meeting yet), `run partner start fixed steps` (one of the two
runners), `zig start last-runner time-of-that-visit steps-since` (the messenger). -/
inductive Rl where
  | free
  | run (p T : ℕ) (fx : Bool) (c : ℤ)
  | zig (T la lam : ℕ) (σ : ℤ)

/-- The state of an agent; it is also its message.  `dl` holds the known deadlines. -/
structure St where
  name : ℕ
  k : ℕ
  t : ℕ
  dir : Bool
  role : Rl
  dl : Set ℕ

/-- `isRun s` says that the role of `s` is `.run`, i.e. that `s` is one of the two runners. -/
def isRun (s : St) : Prop := ∃ p T fx c, s.role = .run p T fx c
/-- `rT s` is the `T` field when the role of `s` is `.run p T fx c`, and `0` for every other role. -/
def rT (s : St) : ℕ := match s.role with
  | .run _ T _ _ => T
  | _ => 0

/-- The direction letter of round `t`: phase `i` has `2 ^ i` rounds and uses bit `i mod k`. -/
def ltr (nm k t : ℕ) : Bool := (nm - 1).testBit (Nat.log 2 (t + 1) % k)

/-- The two runners meet again. -/
def cAB (s x : St) (N : ℤ) : Prop := ∃ T fx c T' fx' c', s.role = .run x.name T fx c ∧
  x.role = .run s.name T' fx' c' ∧ (fx = true ∨ T + 1 < s.t) ∧ N = c + c' + 3

/-- Messenger `z` reaches runner `x` from the other one, on a way shorter than the time that the
runners had been apart when it started. -/
def cZ (z x : St) (N : ℤ) : Prop := isRun x ∧ ∃ T la lam σ, z.role = .zig T la lam σ ∧ la ≠ x.name ∧
  σ + 4 + T < lam ∧ N = σ + 3

/-- Deadlines certified by a runner–runner meeting: for a state `x` in `P` or `Q` with `cAB s x N`, the deadline `s.t + 1 + N`. -/
def dAB (P Q : Set St) (s : St) : Set ℕ :=
  {d | ∃ x, (x ∈ P ∨ x ∈ Q) ∧ ∃ N, cAB s x N ∧ (d : ℤ) = s.t + 1 + N}
/-- Deadlines certified by a messenger–runner meeting: for a state `x` in `P` with `cZ s x N` or `cZ x s N`, the deadline `s.t + 1 + N`. -/
def dZ (P : Set St) (s : St) : Set ℕ :=
  {d | ∃ x ∈ P, ∃ N, (cZ s x N ∨ cZ x s N) ∧ (d : ℤ) = s.t + 1 + N}
/-- The deadlines already present in the `dl` field of some state in `P` or in `Q`. -/
def heard (P Q : Set St) : Set ℕ := {d | ∃ x, (x ∈ P ∨ x ∈ Q) ∧ d ∈ x.dl}

open Classical in
/-- The deadlines after a look. -/
noncomputable def newDl (P Q : Set St) (s : St) : Set ℕ :=
  if s.dl ≠ ∅ then s.dl else if heard P Q ≠ ∅ then heard P Q
  else if dAB P Q s ≠ ∅ then dAB P Q s else dZ P s

/-- The direction kept by an agent that leaves the role `free`. -/
def dirS (s : St) : Bool := if s.t = 0 then ltr s.name s.k 0 else s.dir

open Classical in
/-- The next role and direction for a state `s` without a deadline, from the blocked flag `b` and the states seen in `P` and `Q`. A `free` agent becomes a messenger or a runner when the first branches match, and otherwise stays `free` with direction `ltr s.name s.k s.t`; a runner whose first meeting was not yet fixed (`fx = false`) and that sees its partner in `P` in round `T + 1` restarts with `fx = true`, reversing its direction if its name is the smaller one; one with `fx = false` that sees another runner than its partner in `P` becomes a messenger and reverses; otherwise it keeps its direction and increments its counter `c` when `b` is `false`. A messenger that sees a runner in `P` records it and reverses; otherwise it keeps its direction and increments `σ` when `b` is `false`. -/
noncomputable def newRD (b : Bool) (P Q : Set St) (s : St) : Rl × Bool :=
  match s.role with
  | .free =>
    if h : ∃ x, (x ∈ P ∨ x ∈ Q) ∧ isRun x then (.zig (rT h.choose) h.choose.name (rT h.choose) 0, dirS s)
    else if h : ∃ x, x ∈ Q then (.run h.choose.name s.t true 0, dirS s)
    else if h : ∃ x, x ∈ P ∧ ∃ y ∈ P, x.name < y.name ∧ y.name < s.name then
      (.zig s.t h.choose.name s.t 0, dirS s)
    else if h : ∃ x, x ∈ P ∧ ∀ y ∈ P, x.name ≤ y.name then (.run h.choose.name s.t false 0, dirS s)
    else (.free, ltr s.name s.k s.t)
  | .run p T fx c =>
    if fx = false ∧ s.t = T + 1 ∧ ∃ x ∈ P, x.name = p then
      (.run p s.t true 0, if s.name < p then !s.dir else s.dir)
    else if h : fx = false ∧ ∃ x, x ∈ P ∧ isRun x ∧ x.name ≠ p then
      (.zig T h.2.choose.name s.t 0, !s.dir)
    else (.run p T fx (c + if b then 0 else 1), s.dir)
  | .zig T la lam σ =>
    if h : ∃ x, x ∈ P ∧ isRun x then (.zig T h.choose.name s.t 0, !s.dir)
    else (.zig T la lam (σ + if b then 0 else 1), s.dir)

open Classical in
/-- The successor state after a look with blocked flag `b` and seen states `P` and `Q`. If `s.dl` is already nonempty, only the time field advances, keeping the name, label bound, direction, role and deadlines. Otherwise the role and direction come from `newRD` and the deadlines from `newDl`. -/
noncomputable def upd (b : Bool) (P Q : Set St) (s : St) : St :=
  if s.dl ≠ ∅ then ⟨s.name, s.k, s.t + 1, s.dir, s.role, s.dl⟩
  else ⟨s.name, s.k, s.t + 1, (newRD b P Q s).2, (newRD b P Q s).1, newDl P Q s⟩

open Classical in
/-- The action after a look with blocked flag `b` and seen states `P` and `Q`: terminate if some deadline in `newDl P Q s` is at most `s.t`; otherwise stay when `s` and the seen states had no deadline before and `newDl P Q s` is nonempty; otherwise move through port `0` or port `1` according to the direction of `upd b P Q s`. -/
noncomputable def out (b : Bool) (P Q : Set St) (s : St) : Action :=
  if ∃ d ∈ newDl P Q s, d ≤ s.t then .terminate
  else if s.dl = ∅ ∧ heard P Q = ∅ ∧ newDl P Q s ≠ ∅ then .stay
  else if (upd b P Q s).dir then .port0 else .port1

/-- The program on a view `v` and current state `s`: the successor state `upd` and the action `out`, both applied with `v.lastBlocked`, the states seen at the current node `here v`, and the states seen while crossing `crs v`. -/
noncomputable def prog (v : LView St) (s : St) : St × Action :=
  (upd v.lastBlocked (here v) (crs v) s, out v.lastBlocked (here v) (crs v) s)

/-- The initial state: for `some (nm, k)` it has name `nm`, label bound `k`, time `0`, direction `false`, role `free` and no deadlines; for `none` all numerical fields are `0`, with the same direction, role and deadlines. -/
def init : InitialLabel → St
  | some (nm, k) => ⟨nm, k, 0, false, .free, ∅⟩
  | none => ⟨0, 0, 0, false, .free, ∅⟩

/-- Four fields of `upd b P Q s` (nothing is said about direction and role): the name and `k` are those of `s`, the time is `s.t + 1`, and the deadlines are `newDl P Q s` (which is `s.dl` itself when `s.dl` was already nonempty). -/
theorem upd_flds (b P Q s) : (upd b P Q s).name = s.name ∧ (upd b P Q s).k = s.k ∧
    (upd b P Q s).t = s.t + 1 ∧ (upd b P Q s).dl = newDl P Q s := by
  unfold upd
  split
  · next h => exact ⟨rfl, rfl, rfl, by unfold newDl; rw [ite_eq_left h]⟩
  · exact ⟨rfl, rfl, rfl, rfl⟩

/-- The sign of a direction bit. -/
def sv (d : Bool) : ℤ := if d then 1 else -1

/-- Negating the direction bit flips the sign of `sv`. -/
theorem sv_not (d : Bool) : sv (!d) = - sv d := by cases d <;> simp [sv]

/-! ## Basic facts of a run -/

section Runs
variable {m k : ℕ} (R : Run Reading.mandal init prog m k)

/-- The `lastBlocked` flag of agent `i`'s view at round `t` in run `R`. -/
def bf (i : Fin 3) (t : ℕ) : Bool := (R.v i t).lastBlocked
/-- The states seen at the current node, `here (R.v i t)`, by agent `i` at round `t` in run `R`. -/
def pr (i : Fin 3) (t : ℕ) : Set St := here (R.v i t)
/-- The states seen while crossing, `crs (R.v i t)`, by agent `i` at round `t` in run `R`. -/
def qr (i : Fin 3) (t : ℕ) : Set St := crs (R.v i t)

/-- Agents `i` and `j` crossed each other in round `t`. -/
def cr (i j : Fin 3) (t : ℕ) : Prop := ¬ R.W.co i j t ∧ (m : ℤ) ∣ R.W.X i (t + 1) - R.W.X j t ∧
  (m : ℤ) ∣ R.W.X j (t + 1) - R.W.X i t

/-- Crossing is symmetric: if agents `i` and `j` crossed in round `t` in run `R`, then agents `j` and `i` crossed in round `t`. -/
theorem cr_symm {i j : Fin 3} {t : ℕ} (h : cr R i j t) : cr R j i t :=
  ⟨fun h' => h.1 (R.W.co_symm h'), h.2.2, h.2.1⟩

/-- A state `p` belongs to `pr R i t` exactly when some agent `j` different from `i` was co-located with `i` at round `t` (`R.W.co j i t`) and `p` is that agent's state at round `t`, `R.st j t`. -/
theorem mem_pr (i : Fin 3) (t : ℕ) (p : St) :
    p ∈ pr R i t ↔ ∃ j, j ≠ i ∧ R.W.co j i t ∧ p = R.st j t := by
  unfold pr
  rw [R.mem_here]
  exact exists_congr fun j => and_congr_right fun _ => and_congr_right fun _ =>
    ⟨fun x => x.2, fun x => ⟨.inl rfl, x⟩⟩

/-- A state `p` belongs to `qr R i (t + 1)` exactly when some agent `j` crossed agent `i` in round `t` (`cr R j i t`) and `p` is that agent's state at round `t + 1`, `R.st j (t + 1)`. -/
theorem mem_qr (i : Fin 3) (t : ℕ) (p : St) :
    p ∈ qr R i (t + 1) ↔ ∃ j, cr R j i t ∧ p = R.st j (t + 1) := by
  unfold qr
  rw [R.mem_crs rfl]
  exact exists_congr fun j => by unfold cr; tauto

/-- No states are seen while crossing in round `0`: `qr R i 0 = ∅` for every agent `i`. -/
theorem qr_zero (i : Fin 3) : qr R i 0 = ∅ := R.crs0 i

/-- While agent `i` has not stopped at round `t` (`R.stop i t = false`), its state `R.st i t` keeps the agent's name `R.nm i` and label bound `k`, and its time field is `t`. -/
theorem flds (i : Fin 3) : ∀ t, R.stop i t = false →
    (R.st i t).name = R.nm i ∧ (R.st i t).k = k ∧ (R.st i t).t = t := by
  intro t
  induction t with
  | zero => intro _; rw [R.st0]; exact ⟨rfl, rfl, rfl⟩
  | succ t ih =>
    intro h
    have h0 : R.stop i t = false := by
      by_contra hc
      have := (R.stop_succ i t).2 (.inl (by simpa using hc))
      rw [h] at this; cases this
    obtain ⟨a, b, c⟩ := ih h0
    rw [(R.step i t h0).1]
    obtain ⟨a', b', c', _⟩ := upd_flds (R.v i t).lastBlocked (here (R.v i t)) (crs (R.v i t)) (R.st i t)
    exact ⟨a'.trans a, b'.trans b, c'.trans (by rw [c])⟩

/-- Distinct agents `i` and `j` have distinct names: `R.nm i ≠ R.nm j` whenever `i ≠ j`. -/
theorem nm_ne {i j : Fin 3} (h : i ≠ j) : R.nm i ≠ R.nm j := fun h' => h (R.nm_inj i j h')

/-- Nobody knows a deadline at time `t`. -/
def Quiet (t : ℕ) : Prop := ∀ i, (R.st i t).dl = ∅

/-- If agent `i` has not stopped at round `t` (`R.stop i t = false`), its deadlines at round `t + 1` are `newDl (pr R i t) (qr R i t) (R.st i t)`, computed from the states seen at the node and while crossing at round `t`. -/
theorem dl_succ {i : Fin 3} {t : ℕ} (h : R.stop i t = false) :
    (R.st i (t + 1)).dl = newDl (pr R i t) (qr R i t) (R.st i t) := by
  rw [(R.step i t h).1]; exact (upd_flds _ _ _ _).2.2.2

/-- Once agent `i` knows a deadline at round `t` (`(R.st i t).dl ≠ ∅`), its deadlines are unchanged at round `t + 1`. -/
theorem dl_keep {i : Fin 3} {t : ℕ} (h : (R.st i t).dl ≠ ∅) :
    (R.st i (t + 1)).dl = (R.st i t).dl := by
  by_cases hs : R.stop i t = false
  · rw [dl_succ R hs]; unfold newDl; rw [ite_eq_left h]
  · rw [(R.stopped i t (by simpa using hs)).1]

/-- Quietness is monotone backwards: if no agent knows a deadline at round `t` (`Quiet R t`) and `s ≤ t`, then no agent knows a deadline at round `s` either (`Quiet R s`). -/
theorem Quiet.down {s t : ℕ} (hq : Quiet R t) (h : s ≤ t) : Quiet R s := by
  intro i
  by_contra hc
  have : ∀ u, s ≤ u → (R.st i u).dl ≠ ∅ := by
    intro u hu
    induction u, hu using Nat.le_induction with
    | base => exact hc
    | succ u _ ih => rw [dl_keep R ih]; exact ih
  exact this t h (hq i)

/-- When agent `i` has not stopped at round `t` (`R.stop i t = false`), its action at round `t` is `.terminate` exactly when its state at round `t + 1` knows a deadline `d` with `d ≤ t`. -/
theorem ac_term {i : Fin 3} {t : ℕ} (h : R.stop i t = false) : R.ac i t = .terminate ↔
    ∃ d ∈ (R.st i (t + 1)).dl, d ≤ t := by
  have ht := (flds R i t h).2.2
  rw [dl_succ R h, (R.step i t h).2]
  change out (bf R i t) (pr R i t) (qr R i t) (R.st i t) = _ ↔ _
  unfold out
  rw [ht]
  constructor
  · intro h1
    by_contra h2
    rw [ite_eq_right h2] at h1
    split at h1
    · cases h1
    · split at h1 <;> cases h1
  · intro h1; exact ite_eq_left h1

/-- If no agent knows a deadline at round `t` (`Quiet R t`), then agent `i` has not stopped at round `t`. -/
theorem Quiet.run {t : ℕ} (hq : Quiet R t) (i : Fin 3) : R.stop i t = false := by
  induction t with
  | zero => exact R.stop0 i
  | succ t ih =>
    have h0 := ih (hq.down R (Nat.le_succ t))
    by_contra h
    rcases (R.stop_succ i t).1 (by simpa using h) with h' | h'
    · rw [h0] at h'; cases h'
    · obtain ⟨d, a, _⟩ := (ac_term R h0).1 h'
      rw [hq i] at a; exact a

/-- The role and direction after a look of an agent without a deadline. -/
theorem role_next {t : ℕ} (hq : Quiet R t) (i : Fin 3) :
    (R.st i (t + 1)).role = (newRD (bf R i t) (pr R i t) (qr R i t) (R.st i t)).1 ∧
    (R.st i (t + 1)).dir = (newRD (bf R i t) (pr R i t) (qr R i t) (R.st i t)).2 := by
  have hs : R.st i (t + 1) = upd (bf R i t) (pr R i t) (qr R i t) (R.st i t) :=
    (R.step i t (hq.run R i)).1
  have hn : ¬ (R.st i t).dl ≠ ∅ := not_not.2 (hq i)
  rw [hs]; unfold upd; rw [ite_eq_right hn]; exact ⟨rfl, rfl⟩

/-- One quiet round: the state and the step. -/
theorem quiet_step {t : ℕ} (hq : Quiet R (t + 1)) (i : Fin 3) :
    (R.st i (t + 1)).role = (newRD (bf R i t) (pr R i t) (qr R i t) (R.st i t)).1 ∧
    (R.st i (t + 1)).dir = (newRD (bf R i t) (pr R i t) (qr R i t) (R.st i t)).2 ∧
    R.W.g i t = R.o i * sv (R.st i (t + 1)).dir := by
  have h0 := (hq.down R (Nat.le_succ t)).run R i
  have hd := hq i
  rw [dl_succ R h0] at hd
  have hs : R.st i (t + 1) = upd (bf R i t) (pr R i t) (qr R i t) (R.st i t) := (R.step i t h0).1
  have hn : ¬ (R.st i t).dl ≠ ∅ := not_not.2 ((hq.down R (Nat.le_succ t)) i)
  have hu : upd (bf R i t) (pr R i t) (qr R i t) (R.st i t) =
      ⟨(R.st i t).name, (R.st i t).k, (R.st i t).t + 1, (newRD (bf R i t) (pr R i t) (qr R i t) (R.st i t)).2,
        (newRD (bf R i t) (pr R i t) (qr R i t) (R.st i t)).1, newDl (pr R i t) (qr R i t) (R.st i t)⟩ := by
    unfold upd; rw [ite_eq_right hn]
  refine ⟨by rw [hs, hu], by rw [hs, hu], ?_⟩
  rw [R.g_eq, (R.step i t h0).2, hs]
  congr 1
  change aval (out (bf R i t) (pr R i t) (qr R i t) (R.st i t)) = _
  unfold out
  rw [ite_eq_right (by rw [hd]; rintro ⟨d, a, _⟩; exact a), ite_eq_right (fun h => h.2.2 hd)]
  cases (upd (bf R i t) (pr R i t) (qr R i t) (R.st i t)).dir <;> simp [aval, sv]

/-- A quiet look sees no certificate. -/
theorem quiet_no {t : ℕ} (hq : Quiet R (t + 1)) (i : Fin 3) :
    dAB (pr R i t) (qr R i t) (R.st i t) = ∅ ∧ dZ (pr R i t) (R.st i t) = ∅ := by
  have h0 := (hq.down R (Nat.le_succ t)).run R i
  have hd := hq i
  rw [dl_succ R h0] at hd
  unfold newDl at hd
  rw [ite_eq_right (not_not.2 ((hq.down R (Nat.le_succ t)) i))] at hd
  split at hd
  · next h => exact absurd hd h
  · split at hd
    · next h => exact absurd hd h
    · next h => exact ⟨not_not.1 h, hd⟩

/-- Initially, at round `0`, no agent knows a deadline. -/
theorem init_quiet : Quiet R 0 := fun i => by rw [R.st0]; rfl

/-- For every agent `i` and direction bit `d`, the signed direction `R.o i * sv d` is either `1` or `-1`. -/
theorem gs_cases (i : Fin 3) (d : Bool) : R.o i * sv d = 1 ∨ R.o i * sv d = -1 := by
  rcases R.o_cases i with h | h <;> rw [h] <;> cases d <;> simp [sv]

/-! ### The transitions of the roles -/

section Trans
variable {b : Bool} {P Q : Set St} {s : St}

/-- A `free` state `s` that sees a runner in `P` or `Q` becomes a messenger: for some such runner `x`, `newRD` gives role `.zig (rT x) x.name (rT x) 0` and direction `dirS s`. -/
theorem free_run (hs : s.role = .free) (h : ∃ x, (x ∈ P ∨ x ∈ Q) ∧ isRun x) :
    ∃ x, (x ∈ P ∨ x ∈ Q) ∧ isRun x ∧ newRD b P Q s = (.zig (rT x) x.name (rT x) 0, dirS s) := by
  refine ⟨h.choose, h.choose_spec.1, h.choose_spec.2, ?_⟩
  unfold newRD; rw [hs]; simp only [dite_eq_left h]

/-- A `free` state `s` that sees no runner in `P` or `Q` but sees some state in `Q` becomes a runner: for some `x ∈ Q`, `newRD` gives role `.run x.name s.t true 0` and direction `dirS s`. -/
theorem free_cross (hs : s.role = .free) (h0 : ¬ ∃ x, (x ∈ P ∨ x ∈ Q) ∧ isRun x) (h : ∃ x, x ∈ Q) :
    ∃ x ∈ Q, newRD b P Q s = (.run x.name s.t true 0, dirS s) := by
  refine ⟨h.choose, h.choose_spec, ?_⟩
  unfold newRD; rw [hs]; simp only [dite_eq_right h0, dite_eq_left h]

/-- A `free` state `s` that sees no runner in `P` or `Q` and nothing in `Q`, but sees `x, y ∈ P` with `x.name < y.name < s.name` (so `s` has the largest of the three names), becomes a messenger: for some `x ∈ P`, `newRD` gives role `.zig s.t x.name s.t 0` and direction `dirS s`. -/
theorem free_three (hs : s.role = .free) (h0 : ¬ ∃ x, (x ∈ P ∨ x ∈ Q) ∧ isRun x) (h1 : ¬ ∃ x, x ∈ Q)
    (h : ∃ x, x ∈ P ∧ ∃ y ∈ P, x.name < y.name ∧ y.name < s.name) :
    ∃ x ∈ P, newRD b P Q s = (.zig s.t x.name s.t 0, dirS s) := by
  refine ⟨h.choose, h.choose_spec.1, ?_⟩
  unfold newRD; rw [hs]; simp only [dite_eq_right h0, dite_eq_right h1, dite_eq_left h]

/-- A `free` state `s` that sees no runner in `P` or `Q`, nothing in `Q`, and no `x, y ∈ P` with `x.name < y.name < s.name`, but sees a state `x ∈ P` whose name is minimal among the states in `P`, becomes a runner: `newRD` gives role `.run x.name s.t false 0` and direction `dirS s`. -/
theorem free_pair (hs : s.role = .free) (h0 : ¬ ∃ x, (x ∈ P ∨ x ∈ Q) ∧ isRun x) (h1 : ¬ ∃ x, x ∈ Q)
    (h2 : ¬ ∃ x, x ∈ P ∧ ∃ y ∈ P, x.name < y.name ∧ y.name < s.name) {x : St} (hx : x ∈ P)
    (h : ∀ y ∈ P, x.name ≤ y.name) : newRD b P Q s = (.run x.name s.t false 0, dirS s) := by
  have hex : ∃ x, x ∈ P ∧ ∀ y ∈ P, x.name ≤ y.name := ⟨x, hx, h⟩
  have hn : hex.choose.name = x.name :=
    le_antisymm (hex.choose_spec.2 x hx) (h _ hex.choose_spec.1)
  unfold newRD; rw [hs]
  simp only [dite_eq_right h0, dite_eq_right h1, dite_eq_right h2, dite_eq_left hex, hn]

/-- A `free` state `s` that sees no states in `P` or `Q` stays `free`, with direction `ltr s.name s.k s.t`. -/
theorem free_none (hs : s.role = .free) (hP : ∀ x, x ∉ P) (hQ : ∀ x, x ∉ Q) :
    newRD b P Q s = (.free, ltr s.name s.k s.t) := by
  unfold newRD; rw [hs]
  simp only [dite_eq_right (show ¬ ∃ x, (x ∈ P ∨ x ∈ Q) ∧ isRun x from
      fun ⟨x, h, _⟩ => h.elim (hP x) (hQ x)),
    dite_eq_right (show ¬ ∃ x, x ∈ Q from fun ⟨x, h⟩ => hQ x h),
    dite_eq_right (show ¬ ∃ x, x ∈ P ∧ ∃ y ∈ P, x.name < y.name ∧ y.name < s.name from
      fun ⟨x, h, _⟩ => hP x h),
    dite_eq_right (show ¬ ∃ x, x ∈ P ∧ ∀ y ∈ P, x.name ≤ y.name from fun ⟨x, h, _⟩ => hP x h)]

variable {p T : ℕ} {fx : Bool} {c : ℤ}

/-- An unfixed runner `s` with role `.run p T false c`, at time `s.t = T + 1`, that sees its partner `p` in `P` restarts as a fixed runner: `newRD` gives role `.run p s.t true 0`, reversing the direction when `s.name < p`. -/
theorem run_fix (hs : s.role = .run p T false c) (ht : s.t = T + 1) (h : ∃ x ∈ P, x.name = p) :
    newRD b P Q s = (.run p s.t true 0, if s.name < p then !s.dir else s.dir) := by
  unfold newRD; rw [hs]; simp only [ite_eq_left (show false = false ∧ s.t = T + 1 ∧ _ from ⟨rfl, ht, h⟩)]

/-- A runner `s` with role `.run p T fx c` that does not fix its first meeting and does not see a different runner in `P` (when `fx = false`) keeps its role and direction, incrementing `c` by `1` exactly when `b` is `false`. -/
theorem run_keep (hs : s.role = .run p T fx c)
    (h : fx = false → ¬ (s.t = T + 1 ∧ ∃ x ∈ P, x.name = p) ∧ ¬ ∃ x, x ∈ P ∧ isRun x ∧ x.name ≠ p) :
    newRD b P Q s = (.run p T fx (c + if b then 0 else 1), s.dir) := by
  unfold newRD; rw [hs]
  simp only [ite_eq_right (show ¬ (fx = false ∧ s.t = T + 1 ∧ ∃ x ∈ P, x.name = p) from
    fun h' => (h h'.1).1 h'.2), dite_eq_right (show ¬ (fx = false ∧ ∃ x, x ∈ P ∧ isRun x ∧ x.name ≠ p) from
    fun h' => (h h'.1).2 h'.2)]

/-- An unfixed runner `s` with role `.run p T false c` that does not fix its first meeting but sees a runner `x ∈ P` different from its partner `p` becomes a messenger: for some such `x`, `newRD` gives role `.zig T x.name s.t 0` and the reversed direction. -/
theorem run_conv (hs : s.role = .run p T false c) (h0 : ¬ (s.t = T + 1 ∧ ∃ x ∈ P, x.name = p))
    (h : ∃ x, x ∈ P ∧ isRun x ∧ x.name ≠ p) :
    ∃ x ∈ P, isRun x ∧ x.name ≠ p ∧ newRD b P Q s = (.zig T x.name s.t 0, !s.dir) := by
  have hex : false = false ∧ ∃ x, x ∈ P ∧ isRun x ∧ x.name ≠ p := ⟨rfl, h⟩
  refine ⟨hex.2.choose, hex.2.choose_spec.1, hex.2.choose_spec.2.1, hex.2.choose_spec.2.2, ?_⟩
  unfold newRD; rw [hs]
  simp only [ite_eq_right (show ¬ (false = false ∧ s.t = T + 1 ∧ ∃ x ∈ P, x.name = p) from
    fun h' => h0 h'.2), dite_eq_left hex]

variable {la lam : ℕ} {σ : ℤ}

/-- A messenger `s` with role `.zig T la lam σ` that sees a runner `x` in `P` records that runner: for some such `x`, `newRD` gives role `.zig T x.name s.t 0` (keeping `T`, resetting `lam` to `s.t` and `σ` to `0`) and the reversed direction `!s.dir`. -/
theorem zig_here (hs : s.role = .zig T la lam σ) (h : ∃ x, x ∈ P ∧ isRun x) :
    ∃ x ∈ P, isRun x ∧ newRD b P Q s = (.zig T x.name s.t 0, !s.dir) := by
  refine ⟨h.choose, h.choose_spec.1, h.choose_spec.2, ?_⟩
  unfold newRD; rw [hs]; simp only [dite_eq_left h]

/-- A messenger `s` with role `.zig T la lam σ` that sees no runner in `P` keeps `T`, `la` and `lam`, increments `σ` by `1` exactly when `b` is `false`, and keeps its direction: `newRD` gives `(.zig T la lam (σ + if b then 0 else 1), s.dir)`. -/
theorem zig_keep (hs : s.role = .zig T la lam σ) (h0 : ¬ ∃ x, x ∈ P ∧ isRun x) :
    newRD b P Q s = (.zig T la lam (σ + if b then 0 else 1), s.dir) := by
  unfold newRD; rw [hs]; simp only [dite_eq_right h0]

end Trans

/-! ## Crossing and meeting in lifted coordinates -/

/-- Two agents face each other at distance one and both advance: they cross. -/
theorem cr_of {i j : Fin 3} {t : ℕ} {w : ℤ} (hw : w = 1 ∨ w = -1) (hi : R.W.g i t = w)
    (hj : R.W.g j t = -w) (bi : ¬ R.W.B i t) (bj : ¬ R.W.B j t)
    (h : (m : ℤ) ∣ w * (R.W.X i t - R.W.X j t) + 1) : cr R i j t := by
  have hm := R.hm
  have h1 := R.W.free i t bi
  have h2 := R.W.free j t bj
  refine ⟨fun hc => ?_, ?_, ?_⟩
  · have h3 : (m : ℤ) ∣ w * (R.W.X i t - R.W.X j t) := hc.mul_left w
    have := (dvd_add_right h3).1 h
    have := Int.le_of_dvd (by norm_num) this; omega
  · rw [h1, hi]
    rcases hw with rfl | rfl
    · convert h using 1; ring
    · have := (dvd_neg (α := ℤ)).2 h; convert this using 1; ring
  · rw [h2, hj]
    rcases hw with rfl | rfl
    · have := (dvd_neg (α := ℤ)).2 h; convert this using 1; ring
    · convert h using 1; ring

end Runs
end MobilityMatters.Survey.DynamicExploration.RingLabelled.Mandal

namespace MobilityMatters.Survey.DynamicExploration.RingLabelled

namespace Walk
variable {ι : Type} {m : ℕ} (W : Walk ι m)

/-- Coverage by two agents that start at one node (`δ = 0`) or at adjacent nodes, facing away from
each other (`δ = 1`). -/
theorem cover2 (hm : 0 < m) {i j : ι} {s e : ℕ} (hse : s ≤ e) {δ : ℤ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1)
    (hc : (m : ℤ) ∣ W.X i s - W.X j s - δ)
    (hd : (m : ℤ) - 1 ≤ δ + (W.X i e - W.X i s) - (W.X j e - W.X j s)) : W.Cov s e := by
  intro z
  have hm' : (0 : ℤ) < m := by exact_mod_cast hm
  let b := W.X j e - W.X j s - δ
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
      (W.X j s + y + δ) (by omega) (by simp only [y, b] at *; omega)
    refine ⟨u, a, c, j, ?_⟩
    rw [h]
    have := dvd_sub hyz hc
    have e1 : W.X i s + y - z - (W.X i s - W.X j s - δ) = W.X j s + y + δ - z := by ring
    rwa [e1] at this

end Walk

namespace Mandal
open MobilityMatters.Assemble.DynamicRing
open MobilityMatters.Assemble.DynamicRing.Labelled

/-- A multiple of `(m : ℤ)` strictly between `-(m : ℤ)` and `(m : ℤ)` is `0`. -/
theorem dz {m : ℕ} {x : ℤ} (h : (m : ℤ) ∣ x) (h1 : -(m : ℤ) < x) (h2 : x < m) : x = 0 := by
  by_contra hx
  rcases lt_or_gt_of_ne hx with h3 | h3
  · have := Int.le_of_dvd (by omega) ((dvd_neg (α := ℤ)).2 h); omega
  · have := Int.le_of_dvd h3 h; omega

/-- A positive multiple of `(m : ℤ)` strictly below `2 * (m : ℤ)` is exactly `(m : ℤ)`. -/
theorem dm {m : ℕ} {x : ℤ} (h : (m : ℤ) ∣ x) (h1 : 0 < x) (h2 : x < 2 * m) : x = m := by
  have := dz (dvd_sub h (dvd_refl (m : ℤ))) (by omega) (by omega); omega

/-- Multiplying `x` by a unit `w = 1` or `w = -1` does not change divisibility by `(m : ℤ)`. -/
theorem dvd_w {m : ℕ} {w x : ℤ} (hw : w = 1 ∨ w = -1) : (m : ℤ) ∣ w * x ↔ (m : ℤ) ∣ x := by
  rcases hw with rfl | rfl
  · rw [one_mul]
  · rw [neg_one_mul, dvd_neg]

/-- Divisibility by `(m : ℤ)` is transported along an equality `x = y`. -/
theorem dvd_cg {m : ℕ} {x y : ℤ} (h : (m : ℤ) ∣ x) (e : x = y) : (m : ℤ) ∣ y := e ▸ h

/-- Three pairwise distinct elements of `Fin 3` exhaust it: every `j : Fin 3` equals `a`, `b` or `c`. -/
theorem fin3 {a b c : Fin 3} (h1 : a ≠ b) (h2 : a ≠ c) (h3 : b ≠ c) (j : Fin 3) :
    j = a ∨ j = b ∨ j = c := by omega

section Runs
variable {m k : ℕ} (R : Run Reading.mandal init prog m k)

open Classical in
/-- `1` when the move of agent `i` in round `t` succeeds, `0` when it is blocked. -/
noncomputable def u (i : Fin 3) (t : ℕ) : ℤ := if R.W.B i t then 0 else 1

/-- The movement factor `u R i t` is `0` when agent `i` is blocked in round `t` and `1` otherwise, so it is always `0` or `1`. -/
theorem u01 (i : Fin 3) (t : ℕ) : u R i t = 0 ∨ u R i t = 1 := by unfold u; split <;> simp
/-- `u R i t = 0` exactly when agent `i` is blocked in round `t` (`R.W.B i t`). -/
theorem u0 {i : Fin 3} {t : ℕ} : u R i t = 0 ↔ R.W.B i t := by unfold u; split <;> simp_all
/-- `u R i t = 1` exactly when agent `i` is not blocked in round `t`. -/
theorem u1 {i : Fin 3} {t : ℕ} : u R i t = 1 ↔ ¬ R.W.B i t := by unfold u; split <;> simp_all

/-- The lifted position of agent `i` advances by its step `R.W.g i t` scaled by `u R i t`: by one step when the move is not blocked, and not at all when it is blocked. -/
theorem X_succ (i : Fin 3) (t : ℕ) : R.W.X i (t + 1) = R.W.X i t + R.W.g i t * u R i t := by
  by_cases h : R.W.B i t
  · rw [R.W.blk i t h, (u0 R).2 h]; ring
  · rw [R.W.free i t h, (u1 R).2 h]; ring

/-- Oppositely directed agents `i` and `j` (steps `w` and `-w`, with `w = 1` or `w = -1`) that are both blocked in round `t` are facing each other at distance one, modulo `m`: `(m : ℤ)` divides `w * (R.W.X i t - R.W.X j t) + 1`. -/
theorem opp0 {i j : Fin 3} {t : ℕ} {w : ℤ} (hw : w = 1 ∨ w = -1) (hi : R.W.g i t = w)
    (hj : R.W.g j t = -w) (h1 : u R i t = 0) (h2 : u R j t = 0) :
    (m : ℤ) ∣ w * (R.W.X i t - R.W.X j t) + 1 := by
  rcases R.W.opp_step hw hi hj with h | h
  · rw [X_succ, X_succ, h1, h2] at h; simp only [mul_zero, add_zero] at h; omega
  · exact h.2.2.2.2

theorem tog {i j : Fin 3} {t : ℕ} (h : R.W.co i j t) (hg : R.W.g i t = R.W.g j t) :
    u R i t = u R j t := by
  unfold u; rw [propext (R.W.together i j t h hg)]

theorem co_iff {i j : Fin 3} {t : ℕ} {w G : ℤ} (hw : w = 1 ∨ w = -1)
    (h : (m : ℤ) ∣ w * (R.W.X i t - R.W.X j t) - G) : R.W.co i j t ↔ (m : ℤ) ∣ G := by
  unfold Walk.co
  rw [← dvd_w hw]
  constructor
  · intro h'; exact dvd_cg (dvd_sub h' h) (by ring)
  · intro h'; exact dvd_cg (dvd_add h h') (by ring)

theorem bf_u (i : Fin 3) (t : ℕ) : (if bf R i (t + 1) then (0 : ℤ) else 1) = u R i t := by
  unfold bf u
  by_cases h : R.W.B i t
  · rw [ite_eq_left ((R.bl i t).2 h), ite_eq_left h]
  · rw [ite_eq_right (fun h' => h ((R.bl i t).1 h')), ite_eq_right h]

/-- The two runners `a` (along `w`) and `b` (against it) after the look at time `t`: `G` is the
distance from `b` to `a` along `w`, which is the stretch explored since they separated. -/
structure Cor (a b c : Fin 3) (w : ℤ) (S t : ℕ) (G : ℤ) : Prop where
  ab : a ≠ b
  ac : a ≠ c
  bc : b ≠ c
  hw : w = 1 ∨ w = -1
  hG : (m : ℤ) ∣ w * (R.W.X a t - R.W.X b t) - G
  G0 : 0 ≤ G
  G1 : G ≤ m - 1
  hSt : S ≤ t
  grow : (t : ℤ) ≤ G + S ∨ G = m - 1
  disp : ∃ s ≤ t, ∃ e : ℤ, 0 ≤ e ∧ e ≤ 1 ∧ (m : ℤ) ∣ w * (R.W.X a s - R.W.X b s) - e ∧
    w * (R.W.X a t - R.W.X b t) - w * (R.W.X a s - R.W.X b s) = G - e
  da : R.o a * sv (R.st a (t + 1)).dir = w
  db : R.o b * sv (R.st b (t + 1)).dir = -w
  rr : ∃ Ta fa ca Tb fb cb, (R.st a (t + 1)).role = .run (R.nm b) Ta fa ca ∧
    (R.st b (t + 1)).role = .run (R.nm a) Tb fb cb ∧ S ≤ Ta + 1 ∧ S ≤ Tb + 1 ∧ Ta ≤ S ∧ Tb ≤ S ∧
    ca + cb ≤ G ∧ G ≤ ca + cb + 1 ∧ (fa = true ∨ Ta < t ∨ G = 0) ∧ (fb = true ∨ Tb < t ∨ G = 0) ∧
    (isRun (R.st c (t + 1)) → fa = true ∧ fb = true)

/-- The third agent walks towards runner `b`, at distance `H` from it, inside the explored
stretch. -/
structure In (a b c : Fin 3) (w : ℤ) (S t : ℕ) (G H : ℤ) : Prop where
  hH : (m : ℤ) ∣ w * (R.W.X c t - R.W.X b t) - H
  H0 : 0 ≤ H
  H1 : H ≤ G
  dc : R.o c * sv (R.st c (t + 1)).dir = -w
  rc : (∃ T la lam σ, (R.st c (t + 1)).role = .zig T la lam σ ∧ S ≤ T + 1 ∧ T ≤ S ∧ 0 ≤ σ ∧
      (lam ≤ T + 4 ∨ (H = 0 ∧ la = R.nm b ∧ σ = 0) ∨ (la = R.nm a ∧ H + σ ≤ G ∧
        ((lam : ℤ) ≤ H + σ + T + 2 ∨ (G = m - 1 ∧ (m : ℤ) - 2 ≤ H + σ))))) ∨
    ∃ T s, (R.st c (t + 1)).role = .run (R.nm a) T false s ∧ S ≤ T + 1 ∧ T ≤ S

/-- The third agent is outside the explored stretch. -/
structure Front (b c : Fin 3) (w : ℤ) (S t : ℕ) (G H : ℤ) : Prop where
  hH : (m : ℤ) ∣ w * (R.W.X c t - R.W.X b t) - H
  H0 : G < H
  H1 : H ≤ m - 1
  rc : (R.st c (t + 1)).role = .free ∨ ∃ T la lam σ, (R.st c (t + 1)).role = .zig T la lam σ ∧
    S ≤ T + 1 ∧ T ≤ S ∧ 0 ≤ σ ∧ lam ≤ T + 4

/-- The certificates of the look at time `C`. -/
structure Fi (C : ℕ) : Prop where
  quiet : Quiet R C
  cov : R.W.Cov 0 C
  pq : ∃ p q w, ∃ L : ℤ, p ≠ q ∧ (w = 1 ∨ w = -1) ∧ (L = m - 1 ∨ L = m) ∧
    (m : ℤ) ∣ w * (R.W.X q C - R.W.X p C) - L ∧
    R.o p * sv (R.st p (C + 1)).dir = w ∧ R.o q * sv (R.st q (C + 1)).dir = -w ∧
    (R.st p (C + 1)).dl ≠ ∅ ∧ (R.st q (C + 1)).dl ≠ ∅ ∧
    (∀ d ∈ (R.st p (C + 1)).dl, C + 1 + m ≤ d) ∧ (∀ d ∈ (R.st q (C + 1)).dl, C + 1 + m ≤ d)
  all : ∀ i, ∀ d ∈ (R.st i (C + 1)).dl, C ≤ d ∧ d ≤ C + m + 3

variable {R}
variable {a b c : Fin 3} {w : ℤ} {S t : ℕ} {G H : ℤ}

theorem Cor.swap (C : Cor R a b c w S t G) : Cor R b a c (-w) S t G := by
  obtain ⟨s, h1, e, h2, h3, h4, h5⟩ := C.disp
  obtain ⟨Ta, fa, ca, Tb, fb, cb, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11⟩ := C.rr
  exact ⟨C.ab.symm, C.bc, C.ac, by have := C.hw; omega, dvd_cg C.hG (by ring), C.G0, C.G1, C.hSt,
    C.grow, ⟨s, h1, e, h2, h3, dvd_cg h4 (by ring), by linarith⟩, C.db, by rw [C.da, neg_neg],
    ⟨Tb, fb, cb, Ta, fa, ca, r2, r1, r4, r3, r6, r5, by omega, by omega, r10, r9,
      fun h => (r11 h).symm⟩⟩

theorem Front.swap (C : Cor R a b c w S t G) (F : Front R b c w S t G H) :
    Front R a c (-w) S t G (G - H + m) := by
  refine ⟨?_, by have := F.H1; omega, by have := F.H0; omega, F.rc⟩
  exact dvd_cg (dvd_sub (dvd_sub C.hG F.hH) (dvd_refl (m : ℤ))) (by ring)

/-- The moves of the two runners in one round. -/
theorem Cor.mv (C : Cor R a b c w S t G) (hq : Quiet R (t + 1)) :
    R.W.g a t = w ∧ R.W.g b t = -w ∧ R.W.X a (t + 1) = R.W.X a t + w * u R a t ∧
    R.W.X b (t + 1) = R.W.X b t - w * u R b t ∧
    (m : ℤ) ∣ w * (R.W.X a (t + 1) - R.W.X b (t + 1)) - (G + u R a t + u R b t) ∧
    (G = m - 1 ∨ 1 ≤ u R a t + u R b t) := by
  have g1 : R.W.g a t = w := by rw [(quiet_step R hq a).2.2, C.da]
  have g2 : R.W.g b t = -w := by rw [(quiet_step R hq b).2.2, C.db]
  have x1 := X_succ R a t
  have x2 := X_succ R b t
  rw [g1] at x1; rw [g2] at x2
  have hww : w * w = 1 := by rcases C.hw with h | h <;> rw [h] <;> norm_num
  refine ⟨g1, g2, x1, by rw [x2]; ring, ?_, ?_⟩
  · refine dvd_cg C.hG ?_
    rw [x1, x2]
    linear_combination (-(u R a t) - u R b t) * hww
  · by_contra h
    push Not at h
    have a0 : u R a t = 0 := by have := u01 R a t; have := u01 R b t; omega
    have b0 : u R b t = 0 := by have := u01 R a t; have := u01 R b t; omega
    have h1 := dvd_cg (dvd_sub (opp0 R C.hw g1 g2 a0 b0) C.hG)
      (show _ = G + 1 by ring)
    have := dm h1 (by have := C.G0; omega) (by have := C.G1; have := R.hm; omega)
    omega

theorem st_name (hq : Quiet R t) (i : Fin 3) : (R.st i t).name = R.nm i := (flds R i t (hq.run R i)).1
theorem st_t (hq : Quiet R t) (i : Fin 3) : (R.st i t).t = t := (flds R i t (hq.run R i)).2.2

/-- A runner keeps its role and its direction. -/
theorem Cor.run_next (C : Cor R a b c w S t G) (hq : Quiet R (t + 1)) {T : ℕ} {f : Bool} {s : ℤ}
    (hr : (R.st a (t + 1)).role = .run (R.nm b) T f s) (hf : f = true ∨ T < t ∨ G = 0)
    (hc : isRun (R.st c (t + 1)) → f = true) :
    (R.st a (t + 2)).role = .run (R.nm b) T f (s + u R a t) ∧
    (R.st a (t + 2)).dir = (R.st a (t + 1)).dir := by
  obtain ⟨h1, h2⟩ := role_next R hq a
  have key := run_keep (b := bf R a (t + 1)) (P := pr R a (t + 1)) (Q := qr R a (t + 1)) hr (by
    intro hf0
    constructor
    · rintro ⟨h3, x, hx, h4⟩
      rw [st_t hq] at h3
      obtain ⟨j, j1, j2, rfl⟩ := (mem_pr R a (t + 1) x).1 hx
      rw [st_name hq] at h4
      obtain rfl := R.nm_inj _ _ h4
      have hG0 : G = 0 := by
        rcases hf with h | h | h
        · rw [h] at hf0; cases hf0
        · omega
        · exact h
      have h5 := (co_iff R C.hw (C.mv hq).2.2.2.2.1).1 (R.W.co_symm j2)
      have := (C.mv hq).2.2.2.2.2
      have := u01 R a t; have := u01 R j t; have := R.hm
      have := Int.le_of_dvd (by omega) h5
      omega
    · rintro ⟨x, hx, h4, h5⟩
      obtain ⟨j, j1, j2, rfl⟩ := (mem_pr R a (t + 1) x).1 hx
      rw [st_name hq] at h5
      rcases fin3 C.ab C.ac C.bc j with rfl | rfl | rfl
      · exact j1 rfl
      · exact h5 rfl
      · rw [hc h4] at hf0; cases hf0)
  rw [key, bf_u] at h1
  rw [key] at h2
  exact ⟨h1, h2⟩

/-- The runners meet or cross at the end of round `t`. -/
def Re (R : Run Reading.mandal init prog m k) (a b : Fin 3) (t : ℕ) : Prop :=
  R.W.co a b (t + 1) ∨ cr R a b t

theorem Re.symm (h : Re R a b t) : Re R b a t := h.imp (R.W.co_symm) (cr_symm R)

theorem Cor.G_next (C : Cor R a b c w S t G) (hq : Quiet R (t + 1)) (hE : ¬ Re R a b t) :
    G + u R a t + u R b t ≤ m - 1 := by
  obtain ⟨g1, g2, x1, x2, h1, h2⟩ := C.mv hq
  have ua := u01 R a t; have ub := u01 R b t
  have := C.G1; have := R.hm; have := C.G0
  by_contra h3
  by_cases h4 : G + u R a t + u R b t = m
  · exact hE (.inl ((co_iff R C.hw h1).2 (h4 ▸ dvd_refl _)))
  · have e1 : u R a t = 1 := by omega
    have e2 : u R b t = 1 := by omega
    refine hE (.inr (cr_of R C.hw g1 g2 ((u1 R).1 e1) ((u1 R).1 e2) ?_))
    have h5 : (m : ℤ) ∣ G + 1 := by
      rw [show G + 1 = m by omega]
    exact dvd_cg (dvd_add C.hG h5) (by ring)

theorem Cor.cov (C : Cor R a b c w S t G) (hq : Quiet R (t + 1))
    (h : (m : ℤ) - 1 ≤ G + u R a t + u R b t) : R.W.Cov 0 (t + 1) := by
  obtain ⟨s, h1, e, h2, h3, h4, h5⟩ := C.disp
  obtain ⟨-, -, x1, x2, -, -⟩ := C.mv hq
  have hm := R.hm
  have hw := C.hw
  refine Walk.Cov.mono R.W (s := s) ?_ (Nat.zero_le _) le_rfl
  rcases hw with rfl | rfl
  · exact R.W.cover2 (i := a) (j := b) (by omega) (by omega) h2 h3 (dvd_cg h4 (by ring))
      (by rw [x1, x2]; linarith)
  · exact R.W.cover2 (i := b) (j := a) (by omega) (by omega) h2 h3 (dvd_cg h4 (by ring))
      (by rw [x1, x2]; linarith)

theorem Cor.next (C : Cor R a b c w S t G) (hq : Quiet R (t + 1)) (hE : ¬ Re R a b t)
    (hc : isRun (R.st c (t + 2)) → isRun (R.st c (t + 1))) :
    Cor R a b c w S (t + 1) (G + u R a t + u R b t) := by
  obtain ⟨g1, g2, x1, x2, h1, h2⟩ := C.mv hq
  have ua := u01 R a t; have ub := u01 R b t
  have := C.G1; have := R.hm; have := C.G0
  have hle := C.G_next hq hE
  obtain ⟨s, d1, e, d2, d3, d4, d5⟩ := C.disp
  obtain ⟨Ta, fa, ca, Tb, fb, cb, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11⟩ := C.rr
  obtain ⟨n1, n2⟩ := C.run_next hq r1 r9 (fun h => (r11 h).1)
  obtain ⟨n3, n4⟩ := C.swap.run_next hq r2 r10 (fun h => (r11 h).2)
  have hSt := C.hSt
  refine ⟨C.ab, C.ac, C.bc, C.hw, h1, by omega, hle, by omega, ?_,
    ⟨s, by omega, e, d2, d3, d4, ?_⟩, by rw [n2, C.da], by rw [n4, C.db],
    ⟨Ta, fa, _, Tb, fb, _, n1, n3, r3, r4, r5, r6, by omega, by omega, .inr (.inl (by omega)),
      .inr (.inl (by omega)), fun h => r11 (hc h)⟩⟩
  · rcases C.grow with h | h <;> push_cast <;> omega
  · rw [x1, x2]
    rcases C.hw with rfl | rfl <;> linarith

/-! ### Deadlines created by a look -/

theorem dl_quiet (hq : Quiet R t) (i : Fin 3) : (R.st i (t + 1)).dl =
    if dAB (pr R i t) (qr R i t) (R.st i t) ≠ ∅ then dAB (pr R i t) (qr R i t) (R.st i t)
    else dZ (pr R i t) (R.st i t) := by
  rw [dl_succ R (hq.run R i)]
  have hh : heard (pr R i t) (qr R i t) = ∅ := by
    ext d
    simp only [heard, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨x, hx, hd⟩
    have : x.dl = ∅ := by
      rcases hx with hx | hx
      · obtain ⟨j, _, _, rfl⟩ := (mem_pr R i t x).1 hx; exact hq j
      · cases t with
        | zero => rw [qr_zero] at hx; exact hx.elim
        | succ t => obtain ⟨j, _, rfl⟩ := (mem_qr R i t x).1 hx; exact hq j
    rw [this] at hd; exact hd
  unfold newDl
  rw [ite_eq_right (not_not.2 (hq i)), ite_eq_right (not_not.2 hh)]

/-- What the certificate of the two runners can look like. -/
theorem Cor.ab_cert (C : Cor R a b c w S t G) (hq : Quiet R (t + 1)) {i : Fin 3} {x : St} {N : ℤ}
    (hx : x ∈ pr R i (t + 1) ∨ x ∈ qr R i (t + 1)) (h : cAB (R.st i (t + 1)) x N) :
    Re R a b t ∧ (i = a ∨ i = b) ∧ G + 2 ≤ N ∧ N ≤ G + 3 := by
  obtain ⟨Ta, fa, ca, Tb, fb, cb, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11⟩ := C.rr
  obtain ⟨T, f, s, T', f', s', c1, c2, c3, c4⟩ := h
  have hj : ∃ j, j ≠ i ∧ x = R.st j (t + 1) ∧ Re R i j t := by
    rcases hx with hx | hx
    · obtain ⟨j, j1, j2, j3⟩ := (mem_pr R i (t + 1) x).1 hx
      exact ⟨j, j1, j3, .inl (R.W.co_symm j2)⟩
    · obtain ⟨j, j1, j2⟩ := (mem_qr R i t x).1 hx
      refine ⟨j, ?_, j2, .inr (cr_symm R j1)⟩
      rintro rfl
      exact j1.1 (by unfold Walk.co; simp)
  obtain ⟨j, j1, rfl, j2⟩ := hj
  rw [st_name hq] at c1 c2
  rcases fin3 C.ab C.ac C.bc i with rfl | rfl | rfl
  · rw [r1] at c1
    injection c1 with e1 e2 e3 e4
    obtain rfl := R.nm_inj _ _ e1
    rw [r2] at c2
    injection c2 with f1 f2 f3 f4
    exact ⟨j2, .inl rfl, by omega, by omega⟩
  · rw [r2] at c1
    injection c1 with e1 e2 e3 e4
    obtain rfl := R.nm_inj _ _ e1
    rw [r1] at c2
    injection c2 with f1 f2 f3 f4
    exact ⟨j2.symm, .inr rfl, by omega, by omega⟩
  · exfalso
    rcases fin3 C.ab C.ac C.bc j with rfl | rfl | rfl
    · rw [r1] at c2; injection c2 with e1; exact C.bc (R.nm_inj _ _ e1)
    · rw [r2] at c2; injection c2 with e1; exact C.ac (R.nm_inj _ _ e1)
    · exact j1 rfl

/-- What a messenger certificate can look like. -/
theorem Cor.z_cert (C : Cor R a b c w S t G) (hq : Quiet R (t + 1)) {i : Fin 3} {x : St} {N : ℤ}
    (hx : x ∈ pr R i (t + 1)) (h : cZ (R.st i (t + 1)) x N ∨ cZ x (R.st i (t + 1)) N) :
    ∃ y T la lam σ, (y = a ∨ y = b) ∧ R.W.co c y (t + 1) ∧ (i = c ∨ i = y) ∧
      (R.st c (t + 1)).role = .zig T la lam σ ∧ la ≠ R.nm y ∧ σ + 4 + T < lam ∧ N = σ + 3 := by
  obtain ⟨Ta, fa, ca, Tb, fb, cb, r1, r2, -⟩ := C.rr
  obtain ⟨j, j1, j2, rfl⟩ := (mem_pr R i (t + 1) x).1 hx
  have key : ∀ i j : Fin 3, j ≠ i → R.W.co i j (t + 1) → cZ (R.st i (t + 1)) (R.st j (t + 1)) N →
      i = c ∧ ∃ T la lam σ, (j = a ∨ j = b) ∧ R.W.co c j (t + 1) ∧
      (R.st c (t + 1)).role = .zig T la lam σ ∧ la ≠ R.nm j ∧ σ + 4 + T < lam ∧ N = σ + 3 := by
    rintro i j hij hco ⟨-, T, la, lam, σ, z1, z2, z3, z4⟩
    rw [st_name hq] at z2
    rcases fin3 C.ab C.ac C.bc i with rfl | rfl | rfl
    · rw [r1] at z1; cases z1
    · rw [r2] at z1; cases z1
    · refine ⟨rfl, T, la, lam, σ, ?_, hco, z1, z2, z3, z4⟩
      rcases fin3 C.ab C.ac C.bc j with h | h | h
      · exact .inl h
      · exact .inr h
      · exact absurd h hij
  rcases h with h | h
  · obtain ⟨e, T, la, lam, σ, z⟩ := key i j j1 (R.W.co_symm j2) h
    exact ⟨j, T, la, lam, σ, z.1, z.2.1, .inl e, z.2.2⟩
  · obtain ⟨e, T, la, lam, σ, z⟩ := key j i j1.symm j2 h
    exact ⟨i, T, la, lam, σ, z.1, z.2.1, .inr rfl, z.2.2⟩

theorem nat_of (t : ℕ) (N : ℤ) (h : 0 ≤ N) : ∃ d : ℕ, (d : ℤ) = t + 1 + N :=
  ⟨t + 1 + N.toNat, by push_cast; omega⟩

/-- **The runners meet again**: everything is explored and both know a deadline. -/
theorem Cor.fin (C : Cor R a b c w S t G) (hq : Quiet R (t + 1)) (hE : Re R a b t)
    (hz : ∀ T la lam σ, (R.st c (t + 1)).role = .zig T la lam σ → σ + 4 + T < lam →
      0 ≤ σ ∧ σ ≤ m - 1) : Fi R (t + 1) := by
  obtain ⟨g1, g2, x1, x2, h1, h2⟩ := C.mv hq
  have ua := u01 R a t; have ub := u01 R b t
  have hG1 := C.G1; have hm := R.hm; have hG0 := C.G0
  have hG' : G + u R a t + u R b t = m ∨ G + u R a t + u R b t = m + 1 := by
    rcases hE with h | h
    · left; exact dm ((co_iff R C.hw h1).1 h) (by omega) (by omega)
    · right
      have h3 : (m : ℤ) ∣ G + u R a t := by
        refine dvd_cg (dvd_sub ((dvd_w C.hw).2 h.2.1) C.hG) ?_
        rw [x1]; rcases C.hw with rfl | rfl <;> ring
      have h4 : (m : ℤ) ∣ G + u R b t := by
        refine dvd_cg (dvd_neg.2 (dvd_add ((dvd_w C.hw).2 h.2.2) C.hG)) ?_
        rw [x2]; rcases C.hw with rfl | rfl <;> ring
      by_cases h5 : G = 0
      · have : u R a t = 1 ∨ u R b t = 1 := by omega
        rcases this with h6 | h6
        · have := Int.le_of_dvd (by omega) h3; omega
        · have := Int.le_of_dvd (by omega) h4; omega
      · have := Int.le_of_dvd (by omega) h3
        have := Int.le_of_dvd (by omega) h4
        omega
  obtain ⟨Ta, fa, ca, Tb, fb, cb, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11⟩ := C.rr
  obtain ⟨n1, n2⟩ := C.run_next hq r1 r9 (fun h => (r11 h).1)
  obtain ⟨n3, n4⟩ := C.swap.run_next hq r2 r10 (fun h => (r11 h).2)
  have ta := st_t hq a; have tb := st_t hq b
  have na := st_name hq a; have nb := st_name hq b
  have mem : ∀ i j : Fin 3, j ≠ i → Re R i j t →
      R.st j (t + 1) ∈ pr R i (t + 1) ∨ R.st j (t + 1) ∈ qr R i (t + 1) := by
    intro i j hij h
    rcases h with h | h
    · exact .inl ((mem_pr R i (t + 1) _).2 ⟨j, hij, R.W.co_symm h, rfl⟩)
    · exact .inr ((mem_qr R i t _).2 ⟨j, cr_symm R h, rfl⟩)
  have neA : dAB (pr R a (t + 1)) (qr R a (t + 1)) (R.st a (t + 1)) ≠ ∅ := by
    obtain ⟨d, hd⟩ := nat_of (t + 1) (ca + cb + 3) (by omega)
    intro h
    have : d ∈ dAB (pr R a (t + 1)) (qr R a (t + 1)) (R.st a (t + 1)) :=
      ⟨_, mem a b C.ab.symm hE, _, ⟨Ta, fa, ca, Tb, fb, cb, by rw [nb]; exact r1,
        by rw [na]; exact r2, by rw [ta]; exact r9.imp id (fun h => by rcases h with h | h <;> omega), rfl⟩, by rw [ta]; exact hd⟩
    rw [h] at this; exact this
  have neB : dAB (pr R b (t + 1)) (qr R b (t + 1)) (R.st b (t + 1)) ≠ ∅ := by
    obtain ⟨d, hd⟩ := nat_of (t + 1) (cb + ca + 3) (by omega)
    intro h
    have : d ∈ dAB (pr R b (t + 1)) (qr R b (t + 1)) (R.st b (t + 1)) :=
      ⟨_, mem b a C.ab hE.symm, _, ⟨Tb, fb, cb, Ta, fa, ca, by rw [na]; exact r2,
        by rw [nb]; exact r1, by rw [tb]; exact r10.imp id (fun h => by rcases h with h | h <;> omega), rfl⟩, by rw [tb]; exact hd⟩
    rw [h] at this; exact this
  have bd : ∀ i, ∀ d ∈ dAB (pr R i (t + 1)) (qr R i (t + 1)) (R.st i (t + 1)),
      t + 1 + 1 + m ≤ d ∧ d ≤ t + 1 + m + 3 := by
    rintro i d ⟨x, hx, N, hN, hd⟩
    obtain ⟨-, -, k1, k2⟩ := C.ab_cert hq hx hN
    rw [st_t hq] at hd; push_cast at hd; omega
  have dA := dl_quiet hq a; rw [ite_eq_left neA] at dA
  have dB := dl_quiet hq b; rw [ite_eq_left neB] at dB
  refine ⟨hq, C.cov hq (by omega), ⟨a, b, w, 2 * m - (G + u R a t + u R b t), C.ab, C.hw, by omega, ?_,
    by rw [n2, C.da], by rw [n4, C.db], by rw [dA]; exact neA, by rw [dB]; exact neB,
    fun d hd => (bd a d (dA ▸ hd)).1, fun d hd => (bd b d (dB ▸ hd)).1⟩, ?_⟩
  · exact dvd_cg (dvd_sub (dvd_neg.2 h1) (Dvd.intro 2 rfl)) (by ring)
  · intro i d hd
    rw [dl_quiet hq i] at hd
    split at hd
    · have := bd i d hd; omega
    · obtain ⟨x, hx, N, hN, hd⟩ := hd
      obtain ⟨y, T, la, lam, σ, -, -, -, z1, -, z2, z3⟩ := C.z_cert hq hx hN
      have := hz T la lam σ z1 z2
      rw [st_t hq] at hd; push_cast at hd; omega

/-- No meeting of the runners and no messenger certificate: nobody learns a deadline. -/
theorem Cor.quiet_next (C : Cor R a b c w S t G) (hq : Quiet R (t + 1)) (hE : ¬ Re R a b t)
    (hz : ∀ y T la lam σ, (y = a ∨ y = b) → R.W.co c y (t + 1) →
      (R.st c (t + 1)).role = .zig T la lam σ → la ≠ R.nm y → ¬ σ + 4 + T < lam) :
    Quiet R (t + 2) := by
  intro i
  rw [dl_quiet hq i, ite_eq_right]
  · ext d
    simp only [Set.mem_empty_iff_false, iff_false]
    rintro ⟨x, hx, N, hN, -⟩
    obtain ⟨y, T, la, lam, σ, z0, z1, -, z2, z3, z4, -⟩ := C.z_cert hq hx hN
    exact hz y T la lam σ z0 z1 z2 z3 z4
  · rw [not_not]
    ext d
    simp only [Set.mem_empty_iff_false, iff_false]
    rintro ⟨x, hx, N, hN, -⟩
    exact hE (C.ab_cert hq hx hN).1

end Runs
end Mandal
end MobilityMatters.Survey.DynamicExploration.RingLabelled

namespace MobilityMatters.Survey.DynamicExploration.RingLabelled.Mandal
open MobilityMatters.Assemble.DynamicRing
open MobilityMatters.Assemble.DynamicRing.Labelled

section Runs
variable {m k : ℕ} {R : Run Reading.mandal init prog m k}
variable {a b c : Fin 3} {w : ℤ} {S t : ℕ} {G H : ℤ}

/-- The messenger last visited runner `a`, at time `L`. -/
def Fr (R : Run Reading.mandal init prog m k) (a c : Fin 3) (L t : ℕ) : Prop :=
  ∃ T σ, (R.st c (t + 1)).role = .zig T (R.nm a) L σ

theorem Cor.isRun_a (C : Cor R a b c w S t G) : isRun (R.st a (t + 1)) := by
  obtain ⟨Ta, fa, ca, Tb, fb, cb, r1, -⟩ := C.rr
  exact ⟨_, _, _, _, r1⟩

theorem Cor.co_xor (_C : Cor R a b c w S t G) (hE : ¬ Re R a b t) (h : R.W.co c b (t + 1)) :
    ¬ R.W.co c a (t + 1) := fun h' => hE (.inl (R.W.co_trans (R.W.co_symm h') h))

/-- The only runner present is `b`. -/
theorem Cor.only (C : Cor R a b c w S t G) (hE : ¬ Re R a b t) (h : R.W.co c b (t + 1)) {x : St}
    (hx : x ∈ pr R c (t + 1)) : x = R.st b (t + 1) := by
  obtain ⟨j, j1, j2, rfl⟩ := (mem_pr R c (t + 1) x).1 hx
  rcases fin3 C.ab C.ac C.bc j with rfl | rfl | rfl
  · exact absurd (R.W.co_symm j2) (C.co_xor hE h)
  · rfl
  · exact absurd rfl j1

/-- **Record**: the third agent reaches runner `b`, notes it and turns. -/
theorem Cor.record (C : Cor R a b c w S t G) (hq : Quiet R (t + 1)) (hE : ¬ Re R a b t)
    (h : R.W.co c b (t + 1)) {T : ℕ}
    (hr : (∃ la lam σ, (R.st c (t + 1)).role = .zig T la lam σ) ∨
      ∃ s, (R.st c (t + 1)).role = .run (R.nm a) T false s) :
    (R.st c (t + 2)).role = .zig T (R.nm b) (t + 1) 0 ∧
    R.o c * sv (R.st c (t + 2)).dir = -(R.o c * sv (R.st c (t + 1)).dir) := by
  obtain ⟨h1, h2⟩ := role_next R hq c
  have hb : R.st b (t + 1) ∈ pr R c (t + 1) :=
    (mem_pr R c (t + 1) _).2 ⟨b, C.bc, R.W.co_symm h, rfl⟩
  have hrun : isRun (R.st b (t + 1)) := C.swap.isRun_a
  have key : newRD (bf R c (t + 1)) (pr R c (t + 1)) (qr R c (t + 1)) (R.st c (t + 1)) =
      (.zig T (R.nm b) (t + 1) 0, !(R.st c (t + 1)).dir) := by
    rcases hr with ⟨la, lam, σ, hr⟩ | ⟨s, hr⟩
    · obtain ⟨x, hx, -, e⟩ := zig_here (b := bf R c (t + 1)) (Q := qr R c (t + 1)) hr ⟨_, hb, hrun⟩
      rw [e, C.only hE h hx, st_name hq, st_t hq]
    · obtain ⟨x, hx, -, -, e⟩ := run_conv (b := bf R c (t + 1)) (Q := qr R c (t + 1)) hr (by
        rintro ⟨-, x, hx, hn⟩
        rw [C.only hE h hx, st_name hq] at hn
        exact C.ab (R.nm_inj _ _ hn).symm)
        ⟨_, hb, hrun, by rw [st_name hq]; exact nm_ne R C.ab.symm⟩
      rw [e, C.only hE h hx, st_name hq, st_t hq]
  rw [key] at h1 h2
  refine ⟨h1, ?_⟩
  rw [h2, sv_not]; ring

/-- After a record the third agent walks back to the other runner. -/
theorem Cor.in_back (C : Cor R a b c w S t G) (hq : Quiet R (t + 1)) (hE : ¬ Re R a b t)
    (h : R.W.co c b (t + 1)) {T : ℕ} (hT : S ≤ T + 1 ∧ T ≤ S)
    (hr : (∃ la lam σ, (R.st c (t + 1)).role = .zig T la lam σ) ∨
      ∃ s, (R.st c (t + 1)).role = .run (R.nm a) T false s)
    (hd : R.o c * sv (R.st c (t + 1)).dir = -w) :
    Cor R b a c (-w) S (t + 1) (G + u R a t + u R b t) ∧
    In R b a c (-w) S (t + 1) (G + u R a t + u R b t) (G + u R a t + u R b t) ∧
    Fr R b c (t + 1) (t + 1) := by
  obtain ⟨r1, r2⟩ := C.record hq hE h hr
  have C' := C.next hq hE (by rintro ⟨_, _, _, _, h'⟩; rw [r1] at h'; cases h')
  refine ⟨C'.swap, ⟨?_, C'.G0, le_rfl, by rw [r2, hd], .inl ⟨T, _, _, _, r1, hT.1, hT.2, le_rfl,
    .inr (.inr ⟨rfl, by omega, ?_⟩)⟩⟩, T, 0, r1⟩
  · refine dvd_cg (dvd_sub C'.hG ((dvd_w C.hw).2 h)) (by ring)
  · have := C'.grow; push_cast at this ⊢; omega

theorem harmless_no {T lam : ℕ} {σ : ℤ} (h0 : 0 ≤ σ) (h : lam ≤ T + 4) : ¬ σ + 4 + T < lam := by
  omega

/-- The certificate of the messenger that reaches `b`. -/
theorem Cor.fin_z (C : Cor R a b c w S t G) (hq : Quiet R (t + 1)) (hE : ¬ Re R a b t)
    (h : R.W.co c b (t + 1)) {T la lam : ℕ} {σ : ℤ}
    (hr : (R.st c (t + 1)).role = .zig T la lam σ) (hla : la ≠ R.nm b) (hl : σ + 4 + T < lam)
    (hd : R.o c * sv (R.st c (t + 1)).dir = -w) (hG : G = m - 1) (s1 : (m : ℤ) - 3 ≤ σ)
    (s2 : σ ≤ m - 1) : Fi R (t + 1) := by
  have hm := R.hm
  have hb : R.st b (t + 1) ∈ pr R c (t + 1) :=
    (mem_pr R c (t + 1) _).2 ⟨b, C.bc, R.W.co_symm h, rfl⟩
  have hc : R.st c (t + 1) ∈ pr R b (t + 1) := (mem_pr R b (t + 1) _).2 ⟨c, C.bc.symm, h, rfl⟩
  have hrun : isRun (R.st b (t + 1)) := C.swap.isRun_a
  have cz : cZ (R.st c (t + 1)) (R.st b (t + 1)) (σ + 3) :=
    ⟨hrun, T, la, lam, σ, hr, by rw [st_name hq]; exact hla, hl, rfl⟩
  have dl : ∀ i, (R.st i (t + 2)).dl = dZ (pr R i (t + 1)) (R.st i (t + 1)) := by
    intro i
    rw [dl_quiet hq i, ite_eq_right]
    rw [not_not]
    ext d
    simp only [Set.mem_empty_iff_false, iff_false]
    rintro ⟨x, hx, N, hN, -⟩
    exact hE (C.ab_cert hq hx hN).1
  have bd : ∀ i, ∀ d ∈ (R.st i (t + 2)).dl, t + 1 + 1 + m ≤ d ∧ d ≤ t + 1 + m + 3 := by
    intro i d hd
    rw [dl i] at hd
    obtain ⟨x, hx, N, hN, hd⟩ := hd
    obtain ⟨y, T', la', lam', σ', -, -, -, z1, -, -, z3⟩ := C.z_cert hq hx hN
    rw [hr] at z1; injection z1 with e1 e2 e3 e4
    rw [st_t hq] at hd; push_cast at hd; omega
  obtain ⟨d, hd'⟩ := nat_of (t + 1) (σ + 3) (by omega)
  obtain ⟨Ta, fa, ca, Tb, fb, cb, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11⟩ := C.rr
  obtain ⟨-, n4⟩ := C.swap.run_next hq r2 r10 (fun h => (r11 h).2)
  obtain ⟨-, q2⟩ := C.record hq hE h (.inl ⟨_, _, _, hr⟩)
  have := u01 R a t; have := u01 R b t
  refine ⟨hq, C.cov hq (by omega), ⟨c, b, w, m, C.bc.symm, C.hw, .inr rfl, ?_, by rw [q2, hd, neg_neg],
    by rw [n4, C.db], ?_, ?_, fun d hd => (bd c d hd).1, fun d hd => (bd b d hd).1⟩,
    fun i d hd => by have := bd i d hd; omega⟩
  · exact dvd_sub ((dvd_w C.hw).2 (R.W.co_symm h)) (dvd_refl _)
  · intro h0
    have : d ∈ (R.st c (t + 2)).dl := by
      rw [dl c]; exact ⟨_, hb, _, .inl cz, by rw [st_t hq]; exact hd'⟩
    change (R.st c (t + 2)).dl = ∅ at h0
    rw [h0] at this; exact this
  · intro h0
    have : d ∈ (R.st b (t + 2)).dl := by
      rw [dl b]; exact ⟨_, hc, _, .inr cz, by rw [st_t hq]; exact hd'⟩
    change (R.st b (t + 2)).dl = ∅ at h0
    rw [h0] at this; exact this

/-- Position of the third agent after a round in which it walks against `w`. -/
theorem Cor.c_mv (C : Cor R a b c w S t G) (hq : Quiet R (t + 1))
    (hH : (m : ℤ) ∣ w * (R.W.X c t - R.W.X b t) - H) (hd : R.o c * sv (R.st c (t + 1)).dir = -w) :
    R.W.g c t = -w ∧
    (m : ℤ) ∣ w * (R.W.X c (t + 1) - R.W.X b (t + 1)) - (H + u R b t - u R c t) ∧
    (u R a t = 0 → u R c t = 0 → (m : ℤ) ∣ G - H + 1) ∧ (H = 0 → u R b t = u R c t) := by
  obtain ⟨g1, g2, x1, x2, h1, h2⟩ := C.mv hq
  have g3 : R.W.g c t = -w := by rw [(quiet_step R hq c).2.2, hd]
  have x3 := X_succ R c t
  rw [g3] at x3
  refine ⟨g3, ?_, ?_, ?_⟩
  · rw [x2, x3]
    refine dvd_cg hH ?_
    rcases C.hw with rfl | rfl <;> ring
  · intro e1 e2
    exact dvd_cg (dvd_add (dvd_sub (opp0 R C.hw g1 g3 e1 e2) C.hG) hH) (by ring)
  · intro h
    refine tog R (R.W.co_symm ((co_iff R C.hw hH).2 (h ▸ dvd_zero _))) (by rw [g2, g3])

theorem Cor.c_a (C : Cor R a b c w S t G) (hq : Quiet R (t + 1)) {H' : ℤ}
    (h : (m : ℤ) ∣ w * (R.W.X c (t + 1) - R.W.X b (t + 1)) - H') :
    (m : ℤ) ∣ w * (R.W.X c (t + 1) - R.W.X a (t + 1)) - (H' - (G + u R a t + u R b t)) :=
  dvd_cg (dvd_sub h (C.mv hq).2.2.2.2.1) (by ring)

/-- No runner at the node: the messenger walks on. -/
theorem Cor.zig_on (C : Cor R a b c w S t G) (hq : Quiet R (t + 1)) (ha : ¬ R.W.co c a (t + 1))
    (hb : ¬ R.W.co c b (t + 1)) {T la lam : ℕ} {σ : ℤ}
    (hr : (R.st c (t + 1)).role = .zig T la lam σ) :
    (R.st c (t + 2)).role = .zig T la lam (σ + u R c t) ∧
    (R.st c (t + 2)).dir = (R.st c (t + 1)).dir := by
  obtain ⟨h1, h2⟩ := role_next R hq c
  have key := zig_keep (b := bf R c (t + 1)) (P := pr R c (t + 1)) (Q := qr R c (t + 1)) hr (by
    rintro ⟨x, hx, -⟩
    obtain ⟨j, j1, j2, rfl⟩ := (mem_pr R c (t + 1) x).1 hx
    rcases fin3 C.ab C.ac C.bc j with rfl | rfl | rfl
    · exact ha (R.W.co_symm j2)
    · exact hb (R.W.co_symm j2)
    · exact j1 rfl)
  rw [key] at h1 h2
  rw [bf_u] at h1
  exact ⟨h1, h2⟩

/-- **One round of the third agent inside the explored stretch.** -/
theorem In.step (C : Cor R a b c w S t G) (I : In R a b c w S t G H) (hq : Quiet R (t + 1)) :
    Fi R (t + 1) ∨ (Quiet R (t + 2) ∧ ∃ G',
      (Cor R a b c w S (t + 1) G' ∧ ∃ H', In R a b c w S (t + 1) G' H' ∧ (S + m ≤ t → H' < H) ∧
        ∀ L, Fr R a c L t → Fr R a c L (t + 1)) ∨
      (Cor R b a c (-w) S (t + 1) G' ∧ In R b a c (-w) S (t + 1) G' G' ∧ Fr R b c (t + 1) (t + 1) ∧
        ∀ L, Fr R a c L t → L < S + m + 4)) := by
  have hm := R.hm
  have hG1 := C.G1; have hG0 := C.G0; have hH0 := I.H0; have hH1 := I.H1
  by_cases hE : Re R a b t
  · left
    refine C.fin hq hE ?_
    intro T la lam σ hr hl
    rcases I.rc with ⟨T', la', lam', σ', r, -, -, s0, s⟩ | ⟨T', s, r, -⟩
    · rw [hr] at r; injection r with e1 e2 e3 e4
      subst e1 e2 e3 e4
      rcases s with s | s | s
      · omega
      · omega
      · omega
    · rw [hr] at r; cases r
  obtain ⟨g3, h3, h4, h5⟩ := C.c_mv hq I.hH I.dc
  have hle := C.G_next hq hE
  have ua := u01 R a t; have ub := u01 R b t; have uc := u01 R c t
  have hlt : H + u R b t - u R c t < G + u R a t + u R b t := by
    by_contra h
    have e1 : u R a t = 0 := by omega
    have e2 : u R c t = 0 := by omega
    have := Int.le_of_dvd (by omega) (h4 e1 e2)
    omega
  have hge : 0 ≤ H + u R b t - u R c t := by
    by_cases h : H = 0
    · have := h5 h; omega
    · omega
  have hca := C.c_a hq h3
  have hna : ¬ R.W.co c a (t + 1) := by
    intro h
    have := dz ((co_iff R C.hw hca).1 h) (by omega) (by omega)
    omega
  have hTr : ∃ T, (S ≤ T + 1 ∧ T ≤ S) ∧ ((∃ la lam σ, (R.st c (t + 1)).role = .zig T la lam σ) ∨
      ∃ s, (R.st c (t + 1)).role = .run (R.nm a) T false s) := by
    rcases I.rc with ⟨T, la, lam, σ, r, s1, s2, -⟩ | ⟨T, s, r, s1, s2⟩
    · exact ⟨T, ⟨s1, s2⟩, .inl ⟨_, _, _, r⟩⟩
    · exact ⟨T, ⟨s1, s2⟩, .inr ⟨_, r⟩⟩
  obtain ⟨T₁, hT₁, hr₁⟩ := hTr
  by_cases hb : R.W.co c b (t + 1)
  · -- arrival at `b`
    have hH' : H + u R b t - u R c t = 0 := dz ((co_iff R C.hw h3).1 hb) (by omega) (by omega)
    by_cases hz : ∃ T la lam σ, (R.st c (t + 1)).role = .zig T la lam σ ∧ la ≠ R.nm b ∧
        σ + 4 + T < lam
    · left
      obtain ⟨T, la, lam, σ, hr, z1, z2⟩ := hz
      rcases I.rc with ⟨T', la', lam', σ', r, -, -, s0, s⟩ | ⟨T', s, r, -⟩
      · rw [hr] at r; injection r with e1 e2 e3 e4
        subst e1 e2 e3 e4
        rcases s with s | ⟨-, s, -⟩ | ⟨-, s1, s2 | ⟨s2, s3⟩⟩
        · omega
        · exact absurd s z1
        · omega
        · exact C.fin_z hq hE hb hr z1 z2 I.dc s2 (by omega) (by omega)
      · rw [hr] at r; cases r
    · right
      have q : Quiet R (t + 2) := by
        refine C.quiet_next hq hE ?_
        rintro y T la lam σ (rfl | rfl) h hr hla hl
        · exact hna h
        · exact hz ⟨T, la, lam, σ, hr, hla, hl⟩
      obtain ⟨k1, k2, k3⟩ := C.in_back hq hE hb hT₁ hr₁ I.dc
      refine ⟨q, _, .inr ⟨k1, k2, k3, ?_⟩⟩
      rintro L ⟨T, σ, hr⟩
      by_contra hL
      refine hz ⟨T, _, L, σ, hr, nm_ne R C.ab, ?_⟩
      rcases I.rc with ⟨T', la', lam', σ', r, -, s0', s0, s⟩ | ⟨T', s, r, -⟩
      · rw [hr] at r; injection r with e1 e2 e3 e4
        subst e1 e2 e3 e4
        rcases s with s | ⟨-, -, s⟩ | ⟨-, s1, -⟩ <;> omega
      · rw [hr] at r; cases r
  · -- on the way
    right
    have q : Quiet R (t + 2) := by
      refine C.quiet_next hq hE ?_
      rintro y T la lam σ (rfl | rfl) h
      · exact absurd h hna
      · exact absurd h hb
    have hne : H + u R b t - u R c t ≠ 0 := fun h => hb ((co_iff R C.hw h3).2 (h ▸ dvd_zero _))
    have hdec : S + m ≤ t → H + u R b t - u R c t < H := by
      intro h
      have := C.grow
      have e0 : u R a t = 0 := by omega
      have e1 : u R b t = 0 := by omega
      rcases uc with e2 | e2
      · have := dm (h4 e0 e2) (by omega) (by omega)
        omega
      · omega
    have hrole : ((R.st c (t + 2)).dir = (R.st c (t + 1)).dir) ∧
        ((∃ T la lam σ, (R.st c (t + 1)).role = .zig T la lam σ ∧
          (R.st c (t + 2)).role = .zig T la lam (σ + u R c t)) ∨
        ∃ T s s', (R.st c (t + 1)).role = .run (R.nm a) T false s ∧
          (R.st c (t + 2)).role = .run (R.nm a) T false s') := by
      rcases hr₁ with ⟨la, lam, σ, r⟩ | ⟨s, r⟩
      · obtain ⟨k1, k2⟩ := C.zig_on hq hna hb r
        exact ⟨k2, .inl ⟨_, _, _, _, r, k1⟩⟩
      · obtain ⟨k1, k2⟩ := role_next R hq c
        have hno : ∀ x ∈ pr R c (t + 1), False := by
          intro x hx
          obtain ⟨j, j1, j2, rfl⟩ := (mem_pr R c (t + 1) x).1 hx
          rcases fin3 C.ab C.ac C.bc j with rfl | rfl | rfl
          · exact hna (R.W.co_symm j2)
          · exact hb (R.W.co_symm j2)
          · exact j1 rfl
        have key := run_keep (b := bf R c (t + 1)) (P := pr R c (t + 1)) (Q := qr R c (t + 1)) r
          (fun _ => ⟨fun ⟨_, x, hx, _⟩ => hno x hx, fun ⟨x, hx, _⟩ => hno x hx⟩)
        rw [key] at k1 k2
        exact ⟨k2, .inr ⟨_, _, _, r, k1⟩⟩
    obtain ⟨hdir, hrole⟩ := hrole
    have C' := C.next hq hE (by
      rintro ⟨_, _, _, _, h'⟩
      rcases hrole with ⟨T, la, lam, σ, r, r'⟩ | ⟨T, s, s', r, -⟩
      · rw [r'] at h'; cases h'
      · exact ⟨_, _, _, _, r⟩)
    refine ⟨q, _, .inl ⟨C', _, ⟨h3, hge, hlt.le, by rw [hdir, I.dc], ?_⟩, hdec, ?_⟩⟩
    · rcases hrole with ⟨T, la, lam, σ, r, r'⟩ | ⟨T, s, s', r, r'⟩
      · left
        refine ⟨T, la, lam, _, r', ?_⟩
        rcases I.rc with ⟨T', la', lam', σ', r2, s1, s2, s0, s⟩ | ⟨T', s, r2, -⟩
        · rw [r] at r2; injection r2 with e1 e2 e3 e4
          subst e1 e2 e3 e4
          refine ⟨s1, s2, by omega, ?_⟩
          rcases s with s | ⟨s, -, -⟩ | ⟨s, s3, s4⟩
          · exact .inl s
          · have := h5 s; omega
          · refine .inr (.inr ⟨s, by omega, ?_⟩)
            rcases s4 with s4 | s4
            · left; omega
            · right; omega
        · rw [r] at r2; cases r2
      · right
        rcases I.rc with ⟨T', la', lam', σ', r2, -⟩ | ⟨T', s2, r2, z1, z2⟩
        · rw [r] at r2; cases r2
        · rw [r] at r2; injection r2 with e1 e2 e3 e4
          subst e2
          exact ⟨T, _, r', z1, z2⟩
    · rintro L ⟨T, σ, hr⟩
      obtain ⟨k1, -⟩ := C.zig_on hq hna hb hr
      exact ⟨T, _, k1⟩

/-- The invariant of the runner stage. -/
def J (R : Run Reading.mandal init prog m k) (S t : ℕ) : Prop :=
  ∃ a b c w G, Cor R a b c w S t G ∧ ((∃ H, In R a b c w S t G H) ∨ ∃ H, Front R b c w S t G H)

theorem Front.step_aux (C : Cor R a b c w S t G) (F : Front R b c w S t G H) (hq : Quiet R (t + 1))
    (hd : R.o c * sv (R.st c (t + 1)).dir = -w) :
    Fi R (t + 1) ∨ (Quiet R (t + 2) ∧ J R S (t + 1)) := by
  have hm := R.hm
  have hG1 := C.G1; have hG0 := C.G0; have hH0 := F.H0; have hH1 := F.H1
  have harm : ∀ T la lam σ, (R.st c (t + 1)).role = .zig T la lam σ →
      S ≤ T + 1 ∧ T ≤ S ∧ 0 ≤ σ ∧ lam ≤ T + 4 := by
    intro T la lam σ hr
    rcases F.rc with r | ⟨T', la', lam', σ', r, s⟩
    · rw [hr] at r; cases r
    · rw [hr] at r; injection r with e1 e2 e3 e4
      subst e1 e2 e3 e4; exact s
  by_cases hE : Re R a b t
  · left
    refine C.fin hq hE ?_
    intro T la lam σ hr hl
    have := harm T la lam σ hr; omega
  right
  have q : Quiet R (t + 2) := by
    refine C.quiet_next hq hE ?_
    intro y T la lam σ _ _ hr _ hl
    have := harm T la lam σ hr; omega
  refine ⟨q, ?_⟩
  obtain ⟨g3, h3, h4, h5⟩ := C.c_mv hq F.hH hd
  obtain ⟨g1, g2, -, -, -, -⟩ := C.mv hq
  have hle := C.G_next hq hE
  have ua := u01 R a t; have ub := u01 R b t; have uc := u01 R c t
  have hca := C.c_a hq h3
  have hrel : G + u R a t + u R b t ≤ H + u R b t - u R c t + 1 := by omega
  -- the position of a messenger that does not carry a usable record
  have place : ∀ T la lam σ, (R.st c (t + 2)).role = .zig T la lam σ → S ≤ T + 1 → T ≤ S → 0 ≤ σ →
      lam ≤ T + 4 → (R.st c (t + 2)).dir = (R.st c (t + 1)).dir → J R S (t + 1) := by
    intro T la lam σ r s1 s2 s3 s4 hdir
    have C' := C.next hq hE (by rintro ⟨_, _, _, _, h'⟩; rw [r] at h'; cases h')
    refine ⟨a, b, c, w, _, C', ?_⟩
    by_cases h1 : H + u R b t - u R c t ≤ G + u R a t + u R b t
    · exact .inl ⟨_, h3, by omega, h1, by rw [hdir, hd], .inl ⟨T, la, lam, σ, r, s1, s2, s3, .inl s4⟩⟩
    · by_cases h2 : H + u R b t - u R c t = m
      · exact .inl ⟨0, dvd_cg (dvd_add h3 (dvd_refl (m : ℤ))) (by rw [h2]; ring), le_rfl, C'.G0,
          by rw [hdir, hd], .inl ⟨T, la, lam, σ, r, s1, s2, s3, .inl s4⟩⟩
      · exact .inr ⟨_, h3, by omega, by omega, .inr ⟨T, la, lam, σ, r, s1, s2, s3, s4⟩⟩
  rcases F.rc with r | ⟨T, la, lam, σ, r, s1, s2, s3, s4⟩
  · obtain ⟨k1, k2⟩ := role_next R hq c
    by_cases hs : ∃ x, (x ∈ pr R c (t + 1) ∨ x ∈ qr R c (t + 1)) ∧ isRun x
    · obtain ⟨x, hx, hx', key⟩ := free_run (b := bf R c (t + 1)) r hs
      rw [key] at k1 k2
      have hT : S ≤ rT x + 1 ∧ rT x ≤ S := by
        obtain ⟨Ta, fa, ca, Tb, fb, cb, r1, r2, r3, r4, r5, r6, -⟩ := C.rr
        have : ∃ j, j ≠ c ∧ x = R.st j (t + 1) := by
          rcases hx with hx | hx
          · obtain ⟨j, j1, j2, j3⟩ := (mem_pr R c (t + 1) x).1 hx; exact ⟨j, j1, j3⟩
          · obtain ⟨j, j1, j2⟩ := (mem_qr R c t x).1 hx
            refine ⟨j, ?_, j2⟩
            rintro rfl
            exact j1.1 (by unfold Walk.co; simp)
        obtain ⟨j, j1, rfl⟩ := this
        rcases fin3 C.ab C.ac C.bc j with rfl | rfl | rfl
        · simp only [rT, r1]; exact ⟨r3, r5⟩
        · simp only [rT, r2]; exact ⟨r4, r6⟩
        · exact absurd rfl j1
      refine place _ _ _ _ k1 hT.1 hT.2 le_rfl (by omega) ?_
      rw [k2]; unfold dirS; rw [st_t hq, ite_eq_right (by omega)]
    · have no : ∀ j, j ≠ c → ¬ R.W.co j c (t + 1) ∧ ¬ cr R j c t := by
        intro j hj
        have hjr : isRun (R.st j (t + 1)) := by
          rcases fin3 C.ab C.ac C.bc j with rfl | rfl | rfl
          · exact C.isRun_a
          · exact C.swap.isRun_a
          · exact absurd rfl hj
        exact ⟨fun h => hs ⟨_, .inl ((mem_pr R c (t + 1) _).2 ⟨j, hj, h, rfl⟩), hjr⟩,
          fun h => hs ⟨_, .inr ((mem_qr R c t _).2 ⟨j, h, rfl⟩), hjr⟩⟩
      have key := free_none (b := bf R c (t + 1)) (P := pr R c (t + 1)) (Q := qr R c (t + 1)) r
        (by
          intro x hx
          obtain ⟨j, j1, j2, -⟩ := (mem_pr R c (t + 1) x).1 hx
          exact (no j j1).1 j2)
        (by
          intro x hx
          obtain ⟨j, j1, -⟩ := (mem_qr R c t x).1 hx
          refine (no j ?_).2 j1
          rintro rfl
          exact j1.1 (by unfold Walk.co; simp))
      rw [key] at k1
      have C' := C.next hq hE (by rintro ⟨_, _, _, _, h'⟩; rw [k1] at h'; cases h')
      refine ⟨a, b, c, w, _, C', .inr ⟨_, h3, ?_, ?_, .inl k1⟩⟩
      · by_contra h
        by_cases h6 : H + u R b t - u R c t = G + u R a t + u R b t
        · exact (no a C.ac).1 (R.W.co_symm ((co_iff R C.hw hca).2 (by rw [h6]; simp)))
        · have e1 : u R a t = 1 := by omega
          have e2 : u R c t = 1 := by omega
          have e3 : H = G + 1 := by omega
          refine (no a C.ac).2 (cr_of R C.hw g1 g3 ((u1 R).1 e1) ((u1 R).1 e2) ?_)
          exact dvd_cg (dvd_sub C.hG F.hH) (by rw [e3]; ring)
      · by_contra h
        have h6 : H + u R b t - u R c t = m := by omega
        exact (no b C.bc).1 (R.W.co_symm ((co_iff R C.hw h3).2 (by rw [h6])))
  · by_cases hb : R.W.co c b (t + 1)
    · obtain ⟨n1, n2, -⟩ := C.in_back hq hE hb ⟨s1, s2⟩ (.inl ⟨_, _, _, r⟩) hd
      exact ⟨b, a, c, -w, _, n1, .inl ⟨_, n2⟩⟩
    by_cases ha : R.W.co c a (t + 1)
    · obtain ⟨n1, n2⟩ := C.swap.record hq (fun h => hE h.symm) ha (.inl ⟨_, _, _, r⟩)
      have C' := C.next hq hE (by rintro ⟨_, _, _, _, h'⟩; rw [n1] at h'; cases h')
      refine ⟨b, a, c, -w, _, C'.swap, .inl ⟨0, ?_, le_rfl, C'.G0, by rw [n2, hd],
        .inl ⟨T, _, _, _, n1, s1, s2, le_rfl, .inr (.inl ⟨rfl, rfl, rfl⟩)⟩⟩⟩
      rw [sub_zero]
      exact (dvd_w C.swap.hw).2 ha
    · obtain ⟨n1, n2⟩ := C.zig_on hq ha hb r
      exact place _ _ _ _ n1 s1 s2 (by omega) s4 n2

/-- **One round of the runner stage.** -/
theorem J.step (h : J R S t) (hq : Quiet R (t + 1)) :
    Fi R (t + 1) ∨ (Quiet R (t + 2) ∧ J R S (t + 1)) := by
  obtain ⟨a, b, c, w, G, C, ⟨H, I⟩ | ⟨H, F⟩⟩ := h
  · rcases I.step C hq with h | ⟨q, G', ⟨C', H', I', -⟩ | ⟨C', I', -⟩⟩
    · exact .inl h
    · exact .inr ⟨q, _, _, _, _, _, C', .inl ⟨_, I'⟩⟩
    · exact .inr ⟨q, _, _, _, _, _, C', .inl ⟨_, I'⟩⟩
  · have : R.o c * sv (R.st c (t + 1)).dir = -w ∨ R.o c * sv (R.st c (t + 1)).dir = - -w := by
      have := gs_cases R c (R.st c (t + 1)).dir
      have := C.hw; omega
    rcases this with hd | hd
    · exact F.step_aux C hq hd
    · exact (F.swap C).step_aux C.swap hq hd

/-- From time `S + m` on the third agent walks straight from one runner to the other. -/
theorem drive : ∀ (h : ℕ) (a b c : Fin 3) (w : ℤ) (t : ℕ) (G H : ℤ), S + m ≤ t →
    Quiet R (t + 1) → Cor R a b c w S t G → In R a b c w S t G H → H ≤ h →
    (∃ C ≤ t + h + 1, Fi R C) ∨ ∃ t' a' b' w' G', t < t' ∧ t' ≤ t + h + 1 ∧ Quiet R (t' + 1) ∧
      Cor R a' b' c w' S t' G' ∧ In R a' b' c w' S t' G' G' ∧ Fr R a' c t' t' ∧
      ∀ L, Fr R a c L t → L < S + m + 4 := by
  intro h
  induction h with
  | zero =>
    intro a b c w t G H ht hq C I hH
    rcases I.step C hq with h | ⟨q, G', ⟨C', H', I', h1, -⟩ | ⟨C', I', h1, h2⟩⟩
    · exact .inl ⟨_, by omega, h⟩
    · have := h1 ht; have := I'.H0; push_cast at hH; omega
    · exact .inr ⟨t + 1, _, _, _, _, by omega, by omega, q, C', I', h1, h2⟩
  | succ h ih =>
    intro a b c w t G H ht hq C I hH
    rcases I.step C hq with h | ⟨q, G', ⟨C', H', I', h1, h3⟩ | ⟨C', I', h1, h2⟩⟩
    · exact .inl ⟨_, by omega, h⟩
    · have := h1 ht
      rcases ih a b c w (t + 1) G' H' (by omega) q C' I' (by push_cast at hH; omega) with
        ⟨D, d1, d2⟩ | ⟨t', a', b', w', G'', d1, d2, d3, d4, d5, d6, d7⟩
      · exact .inl ⟨D, by omega, d2⟩
      · exact .inr ⟨t', a', b', w', G'', by omega, by omega, d3, d4, d5, d6,
          fun L hL => d7 L (h3 L hL)⟩
    · exact .inr ⟨t + 1, _, _, _, _, by omega, by omega, q, C', I', h1, h2⟩

/-- **Certificates appear within `3 m + 4` rounds** of the runner stage. -/
theorem J.fi (h : J R S S) (hq : Quiet R (S + 1)) : ∃ C ≤ S + 3 * m + 4, Fi R C := by
  have hm := R.hm
  have go : ∀ n, (∃ C ≤ S + n, Fi R C) ∨ (Quiet R (S + n + 1) ∧ J R S (S + n)) := by
    intro n
    induction n with
    | zero => exact .inr ⟨hq, h⟩
    | succ n ih =>
      rcases ih with ⟨C, c1, c2⟩ | ⟨q, j⟩
      · exact .inl ⟨C, by omega, c2⟩
      · rcases j.step q with h | h
        · exact .inl ⟨_, by omega, h⟩
        · exact .inr h
  rcases go (m + 4) with ⟨C, c1, c2⟩ | ⟨q, a, b, c, w, G, C, ⟨H, I⟩ | ⟨H, F⟩⟩
  · exact ⟨C, by omega, c2⟩
  · have g1 := C.G1; have h1 := I.H1
    rcases drive (m - 1) a b c w _ G H (by omega) q C I (by omega) with
      ⟨D, d1, d2⟩ | ⟨t', a', b', w', G', d1, d2, d3, d4, d5, d6, -⟩
    · exact ⟨D, by omega, d2⟩
    · have g2 := d4.G1
      rcases drive (m - 1) a' b' c w' _ G' G' (by omega) d3 d4 d5 (by omega) with
        ⟨D, e1, e2⟩ | ⟨t'', a'', b'', w'', G'', e1, e2, e3, e4, e5, e6, e7⟩
      · exact ⟨D, by omega, e2⟩
      · have := e7 t' d6; omega
  · have := C.G1; have := C.grow; have := F.H0; have := F.H1
    omega

end Runs
end MobilityMatters.Survey.DynamicExploration.RingLabelled.Mandal

namespace MobilityMatters.Survey.DynamicExploration.RingLabelled.Mandal
open MobilityMatters.Assemble.DynamicRing
open MobilityMatters.Assemble.DynamicRing.Labelled

section Runs
variable {m k : ℕ} {R : Run Reading.mandal init prog m k}
variable {a b c : Fin 3} {w : ℤ} {S t : ℕ} {G H : ℤ}

/-! ## The first meeting -/

/-- Agents `i` and `j` crossed in the round before time `t`. -/
def crT (R : Run Reading.mandal init prog m k) (i j : Fin 3) (t : ℕ) : Prop :=
  ∃ s, t = s + 1 ∧ cr R i j s

theorem mem_qr' (i : Fin 3) (t : ℕ) (p : St) :
    p ∈ qr R i t ↔ ∃ j, crT R j i t ∧ p = R.st j t := by
  cases t with
  | zero =>
    rw [qr_zero]
    exact ⟨fun h => h.elim, fun ⟨j, ⟨s, h, _⟩, _⟩ => by omega⟩
  | succ t =>
    rw [mem_qr]
    refine exists_congr fun j => and_congr_left fun _ => ⟨fun h => ⟨t, rfl, h⟩, ?_⟩
    rintro ⟨s, h, h'⟩
    obtain rfl : t = s := by omega
    exact h'

theorem crT_ne {i j : Fin 3} (h : crT R i j t) : i ≠ j := by
  obtain ⟨s, -, h⟩ := h
  rintro rfl
  exact h.1 (by unfold Walk.co; simp)

theorem crT_symm {i j : Fin 3} (h : crT R i j t) : crT R j i t := by
  obtain ⟨s, h0, h⟩ := h; exact ⟨s, h0, cr_symm R h⟩

/-- Some two agents meet or have just crossed at time `t`. -/
def Enc (R : Run Reading.mandal init prog m k) (t : ℕ) : Prop :=
  ∃ i j, i ≠ j ∧ (R.W.co i j t ∨ crT R i j t)

def AllFree (R : Run Reading.mandal init prog m k) (t : ℕ) : Prop := ∀ i, (R.st i t).role = .free

theorem seen {i : Fin 3} {x : St} (h : x ∈ pr R i t ∨ x ∈ qr R i t) :
    ∃ j, j ≠ i ∧ x = R.st j t ∧ (R.W.co j i t ∨ crT R j i t) := by
  rcases h with h | h
  · obtain ⟨j, j1, j2, j3⟩ := (mem_pr R i t x).1 h; exact ⟨j, j1, j3, .inl j2⟩
  · obtain ⟨j, j1, j2⟩ := (mem_qr' i t x).1 h; exact ⟨j, crT_ne j1, j2, .inr j1⟩

theorem quiet_of_no (hq : Quiet R t)
    (h1 : ∀ i j N, (R.W.co j i t ∨ crT R j i t) → j ≠ i → ¬ cAB (R.st i t) (R.st j t) N)
    (h2 : ∀ i j N, j ≠ i → ¬ cZ (R.st i t) (R.st j t) N) : Quiet R (t + 1) := by
  intro i
  rw [dl_quiet hq i, ite_eq_right]
  · ext d
    simp only [Set.mem_empty_iff_false, iff_false]
    rintro ⟨x, hx, N, hN, -⟩
    obtain ⟨j, j1, rfl, -⟩ := seen (.inl hx)
    rcases hN with h | h
    · exact h2 i j N j1 h
    · exact h2 j i N j1.symm h
  · rw [not_not]
    ext d
    simp only [Set.mem_empty_iff_false, iff_false]
    rintro ⟨x, hx, N, hN, -⟩
    obtain ⟨j, j1, rfl, j2⟩ := seen hx
    exact h1 i j N j2 j1 hN

theorem free_quiet (hf : AllFree R t) (hq : Quiet R t) : Quiet R (t + 1) := by
  refine quiet_of_no hq ?_ ?_
  · rintro i j N - - ⟨T, f, s, T', f', s', h, -⟩
    rw [hf i] at h; cases h
  · rintro i j N - ⟨-, T, la, lam, σ, h, -⟩
    rw [hf i] at h; cases h

theorem st_k (hq : Quiet R t) (i : Fin 3) : (R.st i t).k = k := (flds R i t (hq.run R i)).2.1

/-- A free agent that meets nobody. -/
theorem free_alone (hf : (R.st a t).role = .free) (hq : Quiet R t)
    (h : ∀ j, j ≠ a → ¬ (R.W.co j a t ∨ crT R j a t)) :
    (R.st a (t + 1)).role = .free ∧ (R.st a (t + 1)).dir = ltr (R.nm a) k t := by
  obtain ⟨h1, h2⟩ := role_next R hq a
  have key := free_none (b := bf R a t) (P := pr R a t) (Q := qr R a t) hf
    (fun x hx => by obtain ⟨j, j1, -, j2⟩ := seen (.inl hx); exact h j j1 j2)
    (fun x hx => by obtain ⟨j, j1, -, j2⟩ := seen (.inr hx); exact h j j1 j2)
  rw [key] at h1 h2
  rw [st_name hq, st_k hq, st_t hq] at h2
  exact ⟨h1, h2⟩

/-- Before the first meeting all agents are free and walk by their letters. -/
theorem before : ∀ t, (∀ s < t, ¬ Enc R s) → AllFree R t ∧ Quiet R t := by
  intro t
  induction t with
  | zero => exact fun _ => ⟨fun i => by rw [R.st0]; rfl, init_quiet R⟩
  | succ t ih =>
    intro h
    obtain ⟨h1, h2⟩ := ih (fun s hs => h s (by omega))
    exact ⟨fun i => (free_alone (h1 i) h2 fun j hj h' => h t (by omega) ⟨j, i, hj, h'⟩).1,
      free_quiet h1 h2⟩

theorem before_g (h : ∀ s ≤ t, ¬ Enc R s) (i : Fin 3) :
    R.W.g i t = R.o i * sv (ltr (R.nm i) k t) := by
  obtain ⟨h1, h2⟩ := before t (fun s hs => h s (by omega))
  rw [(quiet_step R (free_quiet h1 h2) i).2.2,
    (free_alone (h1 i) h2 fun j hj h' => h t le_rfl ⟨j, i, hj, h'⟩).2]


theorem repr_mod (R : Run Reading.mandal init prog m k) (x : ℤ) :
    ∃ H : ℤ, (m : ℤ) ∣ x - H ∧ 0 ≤ H ∧ H < m := by
  have := R.hm
  exact ⟨x % m, Int.dvd_self_sub_emod, Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega)⟩

/-- **Two walkers against one**: somebody meets within `m - 2` rounds. -/
theorem converge {p q r : Fin 3} (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) (hw : w = 1 ∨ w = -1)
    {s : ℕ} (hg : ∀ t, s ≤ t → t + 2 < s + m → R.W.g p t = w ∧ R.W.g q t = w ∧ R.W.g r t = -w)
    (hn : ∀ t, s ≤ t → t + 2 ≤ s + m → ¬ Enc R t) : False := by
  have hm := R.hm
  -- order the two walkers
  have main : ∀ p q : Fin 3, p ≠ q → p ≠ r → q ≠ r →
      (∀ t, s ≤ t → t + 2 < s + m → R.W.g p t = w ∧ R.W.g q t = w ∧ R.W.g r t = -w) →
      ∀ y z : ℤ, (m : ℤ) ∣ w * (R.W.X r s - R.W.X q s) - y → (m : ℤ) ∣ w * (R.W.X r s - R.W.X p s) - z →
      1 ≤ z → z < y → y ≤ m - 1 → False := by
    intro p q hpq hpr hqr hg y z hy hz z1 zy y1
    have key : ∀ n : ℕ, n + 2 ≤ m → ∃ y z : ℤ, (m : ℤ) ∣ w * (R.W.X r (s + n) - R.W.X q (s + n)) - y ∧
        (m : ℤ) ∣ w * (R.W.X r (s + n) - R.W.X p (s + n)) - z ∧ 1 ≤ z ∧ z < y ∧ y ≤ m - 1 - n := by
      intro n
      induction n with
      | zero => exact fun _ => ⟨y, z, hy, hz, z1, zy, by push_cast; omega⟩
      | succ n ih =>
        intro hn'
        obtain ⟨y, z, hy, hz, z1, zy, y1⟩ := ih (by omega)
        obtain ⟨g1, g2, g3⟩ := hg (s + n) (by omega) (by omega)
        have x1 := X_succ R p (s + n); have x2 := X_succ R q (s + n); have x3 := X_succ R r (s + n)
        rw [g1] at x1; rw [g2] at x2; rw [g3] at x3
        have up := u01 R p (s + n); have uq := u01 R q (s + n); have ur := u01 R r (s + n)
        have hy' : (m : ℤ) ∣ w * (R.W.X r (s + n + 1) - R.W.X q (s + n + 1)) -
            (y - u R q (s + n) - u R r (s + n)) := by
          rw [x2, x3]; refine dvd_cg hy ?_
          rcases hw with rfl | rfl <;> ring
        have hz' : (m : ℤ) ∣ w * (R.W.X r (s + n + 1) - R.W.X p (s + n + 1)) -
            (z - u R p (s + n) - u R r (s + n)) := by
          rw [x1, x3]; refine dvd_cg hz ?_
          rcases hw with rfl | rfl <;> ring
        have hnE := hn (s + n + 1) (by omega) (by omega)
        have z2 : 1 ≤ z - u R p (s + n) - u R r (s + n) := by
          by_contra h
          by_cases h0 : z - u R p (s + n) - u R r (s + n) = 0
          · exact hnE ⟨r, p, hpr.symm, .inl ((co_iff R hw hz').2 (by rw [h0]; simp))⟩
          · have e1 : u R p (s + n) = 1 := by omega
            have e2 : u R r (s + n) = 1 := by omega
            refine hnE ⟨p, r, hpr, .inr ⟨s + n, rfl, cr_of R hw g1 g3 ((u1 R).1 e1) ((u1 R).1 e2) ?_⟩⟩
            have e3 : z = 1 := by omega
            exact dvd_cg (dvd_neg.2 hz) (by rw [e3]; ring)
        have z3 : z - u R p (s + n) - u R r (s + n) ≠ y - u R q (s + n) - u R r (s + n) := by
          intro h
          refine hnE ⟨p, q, hpq, .inl ?_⟩
          have := dvd_sub hy' hz'
          refine (dvd_w hw).1 (dvd_cg this ?_)
          rw [h]; ring
        have y2 : 1 ≤ u R q (s + n) + u R r (s + n) := by
          by_contra h
          have := dvd_add (opp0 R hw g2 g3 (by omega) (by omega)) hy
          have := dvd_cg this (show _ = 1 - y by ring)
          have := dz this (by omega) (by omega)
          omega
        exact ⟨_, _, hy', hz', z2, by omega, by push_cast; omega⟩
    obtain ⟨y', z', -, -, h1, h2, h3⟩ := key (m - 2) (by omega)
    omega
  have hE := hn s le_rfl (by omega)
  obtain ⟨y, hy, y0, y1⟩ := repr_mod R (w * (R.W.X r s - R.W.X q s))
  obtain ⟨z, hz, z0, z1⟩ := repr_mod R (w * (R.W.X r s - R.W.X p s))
  have y2 : y ≠ 0 := fun h => hE ⟨r, q, hqr.symm, .inl ((co_iff R hw hy).2 (by rw [h]; simp))⟩
  have z2 : z ≠ 0 := fun h => hE ⟨r, p, hpr.symm, .inl ((co_iff R hw hz).2 (by rw [h]; simp))⟩
  rcases lt_trichotomy z y with h | h | h
  · exact main p q hpq hpr hqr hg y z hy hz (by omega) h (by omega)
  · refine hE ⟨p, q, hpq, .inl ((dvd_w hw).1 (dvd_cg (dvd_sub hy hz) ?_))⟩
    rw [h]; ring
  · exact main q p hpq.symm hqr hpr
      (fun t h1 h2 => ⟨(hg t h1 h2).2.1, (hg t h1 h2).1, (hg t h1 h2).2.2⟩) z y hz hy (by omega) h
      (by omega)

theorem sv_inj {x y : Bool} (h : sv x = sv y) : x = y := by
  cases x <;> cases y <;> simp [sv] at h ⊢

/-- Some letter separates the three directions. -/
theorem good_letter (R : Run Reading.mandal init prog m k) : ∃ b < k,
    ¬ (R.o 0 * sv ((R.nm 0 - 1).testBit b) = R.o 1 * sv ((R.nm 1 - 1).testBit b) ∧
      R.o 1 * sv ((R.nm 1 - 1).testBit b) = R.o 2 * sv ((R.nm 2 - 1).testBit b)) := by
  by_contra hcon
  push Not at hcon
  have key : ∀ i j : Fin 3, i ≠ j → R.o i = R.o j →
      (∀ b < k, R.o i * sv ((R.nm i - 1).testBit b) = R.o j * sv ((R.nm j - 1).testBit b)) → False := by
    intro i j hij ho h
    have : R.nm i - 1 = R.nm j - 1 := by
      apply Nat.eq_of_testBit_eq
      intro b
      by_cases hb : b < k
      · have h1 := h b hb
        rw [ho] at h1
        apply sv_inj
        rcases R.o_cases j with h2 | h2 <;> rw [h2] at h1 <;> linarith
      · have hp : 2 ^ k ≤ 2 ^ b := Nat.pow_le_pow_right (by omega) (by omega)
        rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (R.nm_lt i) hp),
          Nat.testBit_lt_two_pow (lt_of_lt_of_le (R.nm_lt j) hp)]
    have h1 := R.nm_pos i; have h2 := R.nm_pos j
    exact hij (R.nm_inj i j (by omega))
  have h0 := R.o_cases 0; have h1 := R.o_cases 1; have h2 := R.o_cases 2
  have h3 : R.o 0 = R.o 1 ∨ R.o 1 = R.o 2 ∨ R.o 0 = R.o 2 := by omega
  rcases h3 with h | h | h
  · exact key 0 1 (by decide) h (fun b hb => (hcon b hb).1)
  · exact key 1 2 (by decide) h (fun b hb => (hcon b hb).2)
  · exact key 0 2 (by decide) h (fun b hb => (hcon b hb).1.trans (hcon b hb).2)

/-- **The first meeting** happens by time `2 ^ k (m - 2) + m - 3`. -/
theorem first_enc (R : Run Reading.mandal init prog m k) :
    ∃ t, t + 3 ≤ 2 ^ k * (m - 2) + m ∧ Enc R t ∧ ∀ s < t, ¬ Enc R s := by
  classical
  have hm := R.hm
  suffices h : ∃ t, t + 3 ≤ 2 ^ k * (m - 2) + m ∧ Enc R t by
    obtain ⟨t, h1, h2⟩ := h
    exact ⟨Nat.find ⟨t, h2⟩, by have := Nat.find_min' ⟨t, h2⟩ h2; omega, Nat.find_spec ⟨t, h2⟩,
      fun s hs => Nat.find_min ⟨t, h2⟩ hs⟩
  by_contra hcon
  push Not at hcon
  obtain ⟨b, hb, hsep⟩ := good_letter R
  set i₀ := Nat.log 2 (m - 2) + 1 with hi
  have p1 : m - 2 < 2 ^ i₀ := Nat.lt_pow_succ_log_self (by omega) _
  have p2 : 2 ^ i₀ ≤ 2 * (m - 2) := by
    have := Nat.pow_log_le_self 2 (show m - 2 ≠ 0 by omega)
    rw [hi, pow_succ]; omega
  obtain ⟨e, e1, e2, e3⟩ : ∃ e, i₀ ≤ e ∧ e + 1 ≤ i₀ + k ∧ e % k = b := by
    have d1 := Nat.div_add_mod (i₀ + k - 1 - b) k
    have d2 := Nat.mod_lt (i₀ + k - 1 - b) (show 0 < k by omega)
    refine ⟨k * ((i₀ + k - 1 - b) / k) + b, by omega, by omega, ?_⟩
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hb]
  have q1 : 2 ^ i₀ ≤ 2 ^ e := Nat.pow_le_pow_right (by omega) e1
  have q2 : 2 * 2 ^ e ≤ 2 ^ i₀ * 2 ^ k := by
    rw [← pow_add, ← pow_succ']; exact Nat.pow_le_pow_right (by omega) e2
  have q3 : 2 ^ i₀ * 2 ^ k ≤ 2 * (m - 2) * 2 ^ k := Nat.mul_le_mul_right _ p2
  have q4 : 2 * (m - 2) * 2 ^ k = 2 * (2 ^ k * (m - 2)) := by ring
  have hno : ∀ t, t + 3 ≤ 2 ^ e + m → ¬ Enc R t := fun t ht => hcon t (by omega)
  have hdir : ∀ i t, 2 ^ e - 1 ≤ t → t + 2 < 2 ^ e - 1 + m →
      R.W.g i t = R.o i * sv ((R.nm i - 1).testBit b) := by
    intro i t h1 h2
    rw [before_g (fun s hs => hno s (by omega)) i]
    unfold ltr
    have : Nat.log 2 (t + 1) = e :=
      Nat.log_eq_of_pow_le_of_lt_pow (by omega) (by rw [pow_succ]; omega)
    rw [this, e3]
  have hn : ∀ t, 2 ^ e - 1 ≤ t → t + 2 ≤ 2 ^ e - 1 + m → ¬ Enc R t :=
    fun t _ h => hno t (by omega)
  have c0 := gs_cases R 0 ((R.nm 0 - 1).testBit b)
  have c1 := gs_cases R 1 ((R.nm 1 - 1).testBit b)
  have c2 := gs_cases R 2 ((R.nm 2 - 1).testBit b)
  have fin : ∀ p q r : Fin 3, p ≠ q → p ≠ r → q ≠ r →
      R.o p * sv ((R.nm p - 1).testBit b) = R.o q * sv ((R.nm q - 1).testBit b) →
      R.o r * sv ((R.nm r - 1).testBit b) = -(R.o p * sv ((R.nm p - 1).testBit b)) → False := by
    intro p q r h1 h2 h3 h4 h5
    exact converge h1 h2 h3 (gs_cases R p ((R.nm p - 1).testBit b)) (s := 2 ^ e - 1)
      (fun t a1 a2 => ⟨hdir p t a1 a2, by rw [hdir q t a1 a2, h4], by rw [hdir r t a1 a2, h5]⟩) hn
  by_cases h1 : R.o 0 * sv ((R.nm 0 - 1).testBit b) = R.o 1 * sv ((R.nm 1 - 1).testBit b)
  · exact fin 0 1 2 (by decide) (by decide) (by decide) h1 (by
      have : R.o 1 * sv ((R.nm 1 - 1).testBit b) ≠ R.o 2 * sv ((R.nm 2 - 1).testBit b) :=
        fun h => hsep ⟨h1, h⟩
      omega)
  · by_cases h2 : R.o 0 * sv ((R.nm 0 - 1).testBit b) = R.o 2 * sv ((R.nm 2 - 1).testBit b)
    · exact fin 0 2 1 (by decide) (by decide) (by decide) h2 (by omega)
    · exact fin 1 2 0 (by decide) (by decide) (by decide) (by omega) (by omega)

end Runs
end MobilityMatters.Survey.DynamicExploration.RingLabelled.Mandal

namespace MobilityMatters.Survey.DynamicExploration.RingLabelled.Mandal
open MobilityMatters.Assemble.DynamicRing
open MobilityMatters.Assemble.DynamicRing.Labelled

section Runs
variable {m k : ℕ} {R : Run Reading.mandal init prog m k}
variable {a b c : Fin 3} {w : ℤ} {S t : ℕ} {G H : ℤ}

/-! ## The start of the runner stage -/

theorem place0 (C : Cor R a b c w S t 0)
    (h : ((R.st c (t + 1)).role = .free ∧ ¬ R.W.co c b t) ∨ ∃ T la lam σ,
      (R.st c (t + 1)).role = .zig T la lam σ ∧ S ≤ T + 1 ∧ T ≤ S ∧ 0 ≤ σ ∧ lam ≤ T + 4) :
    J R S t := by
  obtain ⟨H, hH, H0, H1⟩ := repr_mod R (w * (R.W.X c t - R.W.X b t))
  by_cases h0 : H = 0
  · subst h0
    have hco : R.W.co c b t := (co_iff R C.hw hH).2 (dvd_zero _)
    rcases h with ⟨-, h⟩ | ⟨T, la, lam, σ, r, s1, s2, s3, s4⟩
    · exact absurd hco h
    have hd : R.o c * sv (R.st c (t + 1)).dir = -w ∨ R.o c * sv (R.st c (t + 1)).dir = - -w := by
      have := gs_cases R c (R.st c (t + 1)).dir
      have := C.hw; omega
    rcases hd with hd | hd
    · exact ⟨a, b, c, w, 0, C, .inl ⟨0, hH, le_rfl, le_rfl, hd,
        .inl ⟨T, la, lam, σ, r, s1, s2, s3, .inl s4⟩⟩⟩
    · exact ⟨b, a, c, -w, 0, C.swap, .inl ⟨0, dvd_cg (dvd_sub C.hG hH) (by ring), le_rfl, le_rfl, hd,
        .inl ⟨T, la, lam, σ, r, s1, s2, s3, .inl s4⟩⟩⟩
  · exact ⟨a, b, c, w, 0, C, .inr ⟨H, hH, by omega, by omega, h.imp (fun h => h.1) id⟩⟩

theorem sort3 (R : Run Reading.mandal init prog m k) : ∃ a b c : Fin 3, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
    R.nm a < R.nm b ∧ R.nm b < R.nm c := by
  have h1 := nm_ne R (show (0 : Fin 3) ≠ 1 by decide)
  have h2 := nm_ne R (show (0 : Fin 3) ≠ 2 by decide)
  have h3 := nm_ne R (show (1 : Fin 3) ≠ 2 by decide)
  rcases lt_or_gt_of_ne h1 with h1 | h1 <;> rcases lt_or_gt_of_ne h2 with h2 | h2 <;>
    rcases lt_or_gt_of_ne h3 with h3 | h3
  · exact ⟨0, 1, 2, by decide, by decide, by decide, h1, h3⟩
  · exact ⟨0, 2, 1, by decide, by decide, by decide, h2, h3⟩
  · omega
  · exact ⟨2, 0, 1, by decide, by decide, by decide, h2, h1⟩
  · exact ⟨1, 0, 2, by decide, by decide, by decide, h1, h2⟩
  · omega
  · exact ⟨1, 2, 0, by decide, by decide, by decide, h3, h2⟩
  · exact ⟨2, 1, 0, by decide, by decide, by decide, h3, h1⟩

theorem no_run (hf : AllFree R t) (i : Fin 3) :
    ¬ ∃ x, (x ∈ pr R i t ∨ x ∈ qr R i t) ∧ isRun x := by
  rintro ⟨x, hx, T, f, s, s', h⟩
  obtain ⟨j, -, rfl, -⟩ := seen hx
  rw [hf j] at h; cases h

theorem third : ∀ a b : Fin 3, ∃ c : Fin 3, a ≠ c ∧ b ≠ c := by decide

/-- Two agents that meet and are not the largest of three: runners. -/
theorem role_pair (hf : AllFree R t) (hq : Quiet R t) (hx : ∀ i j, ¬ crT R i j t) {a b : Fin 3}
    (hab : a ≠ b) (hc : R.W.co b a t)
    (h1 : ∀ j, j ≠ a → R.W.co j a t → R.nm b ≤ R.nm j)
    (h2 : ∀ j, j ≠ a → R.W.co j a t → j ≠ b → R.nm a < R.nm j) :
    (R.st a (t + 1)).role = .run (R.nm b) t false 0 ∧ (R.st a (t + 1)).dir = dirS (R.st a t) := by
  obtain ⟨k1, k2⟩ := role_next R hq a
  have key := free_pair (b := bf R a t) (P := pr R a t) (Q := qr R a t) (x := R.st b t) (hf a)
    (no_run hf a)
    (by rintro ⟨x, hx'⟩; obtain ⟨j, j1, -⟩ := (mem_qr' a t x).1 hx'; exact hx _ _ j1)
    (by
      rintro ⟨x, hx, y, hy, h3, h4⟩
      obtain ⟨j, j1, j2, rfl⟩ := (mem_pr R a t x).1 hx
      obtain ⟨l, l1, l2, rfl⟩ := (mem_pr R a t y).1 hy
      rw [st_name hq] at h3 h4; rw [st_name hq] at h3 h4
      by_cases hl : l = b
      · subst hl; have := h1 j j1 j2; omega
      · have := h2 l l1 l2 hl; omega)
    ((mem_pr R a t _).2 ⟨b, hab.symm, hc, rfl⟩)
    (by
      intro y hy
      obtain ⟨l, l1, l2, rfl⟩ := (mem_pr R a t y).1 hy
      rw [st_name hq, st_name hq]; exact h1 l l1 l2)
  rw [key] at k1 k2
  rw [st_name hq, st_t hq] at k1
  exact ⟨k1, k2⟩

theorem pair_roles (hf : AllFree R t) (hq : Quiet R t) (hx : ∀ i j, ¬ crT R i j t)
    (hp : ∃ i j, i ≠ j ∧ R.W.co i j t) : ∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ R.W.co a b t ∧
      R.nm a < R.nm b ∧ (R.st a (t + 1)).role = .run (R.nm b) t false 0 ∧
      (R.st b (t + 1)).role = .run (R.nm a) t false 0 ∧
      (((R.st c (t + 1)).role = .free ∧ ¬ R.W.co c b t) ∨
        ∃ la, (R.st c (t + 1)).role = .zig t la t 0) := by
  by_cases hall : ∀ i j, R.W.co i j t
  · obtain ⟨a, b, c, h1, h2, h3, h4, h5⟩ := sort3 R
    refine ⟨a, b, c, h1, h2, h3, hall _ _, h4, ?_, ?_, .inr ?_⟩
    · refine (role_pair hf hq hx h1 (hall _ _) ?_ ?_).1
      · intro j hj _
        rcases fin3 h1 h2 h3 j with rfl | rfl | rfl
        · exact absurd rfl hj
        · exact le_rfl
        · exact h5.le
      · intro j hj _ hj'
        rcases fin3 h1 h2 h3 j with rfl | rfl | rfl
        · exact absurd rfl hj
        · exact absurd rfl hj'
        · omega
    · refine (role_pair hf hq hx h1.symm (hall _ _) ?_ ?_).1
      · intro j hj _
        rcases fin3 h1 h2 h3 j with rfl | rfl | rfl
        · exact le_rfl
        · exact absurd rfl hj
        · omega
      · intro j hj _ hj'
        rcases fin3 h1 h2 h3 j with rfl | rfl | rfl
        · exact absurd rfl hj'
        · exact absurd rfl hj
        · omega
    · obtain ⟨k1, -⟩ := role_next R hq c
      obtain ⟨x, -, key⟩ := free_three (b := bf R c t) (P := pr R c t) (Q := qr R c t) (hf c)
        (no_run hf c)
        (by rintro ⟨x, hx'⟩; obtain ⟨j, j1, -⟩ := (mem_qr' c t x).1 hx'; exact hx _ _ j1)
        ⟨_, (mem_pr R c t _).2 ⟨a, h2, hall _ _, rfl⟩, _, (mem_pr R c t _).2 ⟨b, h3, hall _ _, rfl⟩,
          by rw [st_name hq, st_name hq]; exact h4, by rw [st_name hq, st_name hq]; exact h5⟩
      rw [key, st_t hq] at k1
      exact ⟨_, k1⟩
  · have main : ∀ a b : Fin 3, a ≠ b → R.W.co a b t → R.nm a < R.nm b → ∃ a b c, a ≠ b ∧ a ≠ c ∧
        b ≠ c ∧ R.W.co a b t ∧ R.nm a < R.nm b ∧ (R.st a (t + 1)).role = .run (R.nm b) t false 0 ∧
        (R.st b (t + 1)).role = .run (R.nm a) t false 0 ∧
        (((R.st c (t + 1)).role = .free ∧ ¬ R.W.co c b t) ∨
          ∃ la, (R.st c (t + 1)).role = .zig t la t 0) := by
      intro a b h1 hc h4
      obtain ⟨c, h2, h3⟩ := third a b
      have n1 : ¬ R.W.co c b t := by
        intro h
        apply hall
        have ref : ∀ i, R.W.co i i t := fun i => by unfold Walk.co; simp
        have toB : ∀ i, R.W.co i b t := by
          intro i
          rcases fin3 h1 h2 h3 i with rfl | rfl | rfl
          · exact hc
          · exact ref _
          · exact h
        exact fun i j => R.W.co_trans (toB i) (R.W.co_symm (toB j))
      have n2 : ¬ R.W.co c a t := fun h => n1 (R.W.co_trans h hc)
      have o1 : ∀ j, j ≠ a → R.W.co j a t → j = b := by
        intro j hj hj'
        rcases fin3 h1 h2 h3 j with rfl | rfl | rfl
        · exact absurd rfl hj
        · rfl
        · exact absurd hj' n2
      have o2 : ∀ j, j ≠ b → R.W.co j b t → j = a := by
        intro j hj hj'
        rcases fin3 h1 h2 h3 j with rfl | rfl | rfl
        · rfl
        · exact absurd rfl hj
        · exact absurd hj' n1
      refine ⟨a, b, c, h1, h2, h3, hc, h4, ?_, ?_, .inl ⟨?_, n1⟩⟩
      · exact (role_pair hf hq hx h1 (R.W.co_symm hc) (fun j h h' => by rw [o1 j h h'])
          (fun j h h' h'' => absurd (o1 j h h') h'')).1
      · exact (role_pair hf hq hx h1.symm hc (fun j h h' => by rw [o2 j h h'])
          (fun j h h' h'' => absurd (o2 j h h') h'')).1
      · refine (free_alone (hf c) hq ?_).1
        intro j hj h
        rcases h with h | h
        · rcases fin3 h1 h2 h3 j with rfl | rfl | rfl
          · exact n2 (R.W.co_symm h)
          · exact n1 (R.W.co_symm h)
          · exact hj rfl
        · exact hx _ _ h
    obtain ⟨i, j, h1, h2⟩ := hp
    rcases lt_or_gt_of_ne (nm_ne R h1) with h | h
    · exact main i j h1 h2 h
    · exact main j i h1.symm (R.W.co_symm h2) h

/-- The runner stage starts after a meeting without a crossing. -/
theorem start_pair (hf : AllFree R t) (hq : Quiet R t) (hx : ∀ i j, ¬ crT R i j t)
    (hp : ∃ i j, i ≠ j ∧ R.W.co i j t) : ∃ S ≤ t + 1, J R S S ∧ Quiet R (S + 1) := by
  have hm := R.hm
  obtain ⟨a, b, c, h1, h2, h3, hc, h4, ra, rb, rc⟩ := pair_roles hf hq hx hp
  have q1 := free_quiet hf hq
  have da := gs_cases R a (R.st a (t + 1)).dir
  have db := gs_cases R b (R.st b (t + 1)).dir
  by_cases hd : R.o b * sv (R.st b (t + 1)).dir = -(R.o a * sv (R.st a (t + 1)).dir)
  · refine ⟨t, by omega, place0 (a := a) (b := b) (c := c) (w := R.o a * sv (R.st a (t + 1)).dir)
      ⟨h1, h2, h3, da, ?_, le_rfl, by omega, le_rfl, by omega, ⟨t, le_rfl, 0, le_rfl, by omega, ?_,
        by ring⟩, rfl, hd, ⟨t, false, 0, t, false, 0, ra, rb, by omega, by omega, le_rfl, le_rfl,
        by omega, by omega, .inr (.inr rfl), .inr (.inr rfl), ?_⟩⟩ ?_, q1⟩
    · rw [sub_zero]; exact (dvd_w da).2 hc
    · rw [sub_zero]; exact (dvd_w da).2 hc
    · rintro ⟨_, _, _, _, h⟩
      rcases rc with ⟨r, -⟩ | ⟨la, r⟩ <;> rw [r] at h <;> cases h
    · rcases rc with r | ⟨la, r⟩
      · exact .inl r
      · exact .inr ⟨t, la, t, 0, r, by omega, le_rfl, le_rfl, by omega⟩
  · have hsame : R.o b * sv (R.st b (t + 1)).dir = R.o a * sv (R.st a (t + 1)).dir := by omega
    have hc' : R.W.co a b (t + 1) := R.W.co_step hc (by
      rw [(quiet_step R q1 a).2.2, (quiet_step R q1 b).2.2, hsame])
    have q2 : Quiet R (t + 2) := by
      refine quiet_of_no q1 ?_ ?_
      · rintro i j N - - ⟨T, f, s, T', f', s', c1, -, c3, -⟩
        rw [st_t q1] at c3
        rcases fin3 h1 h2 h3 i with rfl | rfl | rfl
        · rw [ra] at c1; injection c1 with e1 e2 e3 e4; subst e2 e3; simp at c3
        · rw [rb] at c1; injection c1 with e1 e2 e3 e4; subst e2 e3; simp at c3
        · rcases rc with ⟨r, -⟩ | ⟨la, r⟩ <;> rw [r] at c1 <;> cases c1
      · rintro i j N - ⟨-, T, la, lam, σ, z1, -, z3, -⟩
        rcases fin3 h1 h2 h3 i with rfl | rfl | rfl
        · rw [ra] at z1; cases z1
        · rw [rb] at z1; cases z1
        · rcases rc with ⟨r, -⟩ | ⟨la', r⟩ <;> rw [r] at z1
          · cases z1
          · injection z1 with e1 e2 e3 e4; omega
    have pa : R.st b (t + 1) ∈ pr R a (t + 1) := (mem_pr R a _ _).2 ⟨b, h1.symm, R.W.co_symm hc', rfl⟩
    have pb : R.st a (t + 1) ∈ pr R b (t + 1) := (mem_pr R b _ _).2 ⟨a, h1, hc', rfl⟩
    obtain ⟨a1, a2⟩ := role_next R q1 a
    obtain ⟨b1, b2⟩ := role_next R q1 b
    obtain ⟨c1, c2⟩ := role_next R q1 c
    rw [run_fix ra (st_t q1 a) ⟨_, pa, st_name q1 b⟩, st_t q1] at a1
    rw [run_fix ra (st_t q1 a) ⟨_, pa, st_name q1 b⟩] at a2
    rw [run_fix rb (st_t q1 b) ⟨_, pb, st_name q1 a⟩, st_t q1] at b1
    rw [run_fix rb (st_t q1 b) ⟨_, pb, st_name q1 a⟩] at b2
    simp only [] at a2 b2
    rw [st_name q1, ite_eq_left h4] at a2
    rw [st_name q1, ite_eq_right (by omega)] at b2
    have hw' : -(R.o a * sv (R.st a (t + 1)).dir) = 1 ∨ -(R.o a * sv (R.st a (t + 1)).dir) = -1 := by
      omega
    have runs : ∀ j, j ≠ c → isRun (R.st j (t + 1)) := by
      intro j hj
      rcases fin3 h1 h2 h3 j with rfl | rfl | rfl
      · exact ⟨_, _, _, _, ra⟩
      · exact ⟨_, _, _, _, rb⟩
      · exact absurd rfl hj
    refine ⟨t + 1, le_rfl, place0 (a := a) (b := b) (c := c)
      (w := -(R.o a * sv (R.st a (t + 1)).dir))
      ⟨h1, h2, h3, hw', ?_, le_rfl, by omega, le_rfl, by omega, ⟨t + 1, le_rfl, 0, le_rfl, by omega, ?_,
        by ring⟩, by rw [a2, sv_not]; ring, by rw [b2, hsame]; ring,
        ⟨t + 1, true, 0, t + 1, true, 0, a1, b1, by omega, by omega, le_rfl, le_rfl,
        by omega, by omega, .inl rfl, .inl rfl, fun _ => ⟨rfl, rfl⟩⟩⟩ ?_, q2⟩
    · rw [sub_zero]; exact (dvd_w hw').2 hc'
    · rw [sub_zero]; exact (dvd_w hw').2 hc'
    · rcases rc with ⟨r, -⟩ | ⟨la, r⟩
      · by_cases hs : ∃ x, (x ∈ pr R c (t + 1) ∨ x ∈ qr R c (t + 1)) ∧ isRun x
        · obtain ⟨x, hx', -, key⟩ := free_run (b := bf R c (t + 1)) r hs
          rw [key] at c1
          have hT : rT x = t := by
            obtain ⟨j, hj, rfl, -⟩ := seen hx'
            rcases fin3 h1 h2 h3 j with rfl | rfl | rfl
            · simp only [rT, ra]
            · simp only [rT, rb]
            · exact absurd rfl hj
          exact .inr ⟨_, _, _, _, c1, by omega, by omega, le_rfl, by omega⟩
        · have no : ∀ j, j ≠ c → ¬ (R.W.co j c (t + 1) ∨ crT R j c (t + 1)) := by
            rintro j hj h
            refine hs ⟨R.st j (t + 1), ?_, runs j hj⟩
            rcases h with h | h
            · exact .inl ((mem_pr R c _ _).2 ⟨j, hj, h, rfl⟩)
            · exact .inr ((mem_qr' c _ _).2 ⟨j, h, rfl⟩)
          exact .inl ⟨(free_alone r q1 no).1, fun h => no b h3 (.inl (R.W.co_symm h))⟩
      · by_cases hs : ∃ x, x ∈ pr R c (t + 1) ∧ isRun x
        · obtain ⟨x, -, -, key⟩ := zig_here (b := bf R c (t + 1)) (Q := qr R c (t + 1)) r hs
          rw [key, st_t q1] at c1
          exact .inr ⟨_, _, _, _, c1, by omega, by omega, le_rfl, by omega⟩
        · rw [zig_keep (b := bf R c (t + 1)) (Q := qr R c (t + 1)) r hs, bf_u] at c1
          have := u01 R c t
          exact .inr ⟨_, _, _, _, c1, by omega, by omega, by omega, by omega⟩

/-- The runner stage starts after a crossing. -/
theorem start_cross (hf : AllFree R (t + 1)) (hq : Quiet R (t + 1)) (hn : ¬ Enc R t)
    {a b c : Fin 3} (h1 : a ≠ b) (h2 : a ≠ c) (h3 : b ≠ c) (hx : cr R a b t)
    (hb : ¬ R.W.co c b (t + 1)) : J R (t + 1) (t + 1) := by
  have hm := R.hm
  have nco : ∀ i j, i ≠ j → ¬ R.W.co i j t := fun i j h h' => hn ⟨i, j, h, .inl h'⟩
  have q1 := free_quiet hf hq
  have ga := (quiet_step R hq a).2.2
  have gb := (quiet_step R hq b).2.2
  have gc := (quiet_step R hq c).2.2
  have wa := gs_cases R a (R.st a (t + 1)).dir
  have wb := gs_cases R b (R.st b (t + 1)).dir
  have wc := gs_cases R c (R.st c (t + 1)).dir
  rw [← ga] at wa; rw [← gb] at wb; rw [← gc] at wc
  obtain ⟨-, x1, x2⟩ := hx
  have ba : u R a t = 1 := by
    rcases u01 R a t with h | h
    · rw [X_succ, h, mul_zero, add_zero] at x1; exact absurd x1 (nco a b h1)
    · exact h
  have bb : u R b t = 1 := by
    rcases u01 R b t with h | h
    · rw [X_succ, h, mul_zero, add_zero] at x2; exact absurd x2 (nco b a h1.symm)
    · exact h
  have xa := X_succ R a t; have xb := X_succ R b t; have xc := X_succ R c t
  rw [ba, mul_one] at xa; rw [bb, mul_one] at xb
  have hgb : R.W.g b t = -R.W.g a t := by
    by_contra h
    have : R.W.g b t = R.W.g a t := by omega
    have h4 := dvd_add x1 x2
    rw [xa, xb, this] at h4
    have := dz (dvd_cg h4 (show _ = 2 * R.W.g a t by ring)) (by omega) (by omega)
    omega
  have hG : (m : ℤ) ∣ R.W.g a t * (R.W.X a (t + 1) - R.W.X b (t + 1)) - 1 := by
    refine dvd_cg ((dvd_w wa).2 x1) ?_
    rw [xb, xa, hgb]
    rcases wa with h | h <;> rw [h] <;> ring
  have qa : ∀ j, cr R j a t → j = b := by
    intro j hj
    by_contra h
    exact nco j b h (dvd_cg (dvd_sub x1 hj.2.2) (by ring))
  have qb : ∀ j, cr R j b t → j = a := by
    intro j hj
    by_contra h
    exact nco j a h (dvd_cg (dvd_sub x2 hj.2.2) (by ring))
  have qc : ∀ j, ¬ cr R j c t := by
    intro j hj
    have hj' := hj.2.1
    rcases fin3 h1 h2 h3 j with rfl | rfl | rfl
    · exact nco c b h3.symm (dvd_cg (dvd_sub x1 hj') (by ring))
    · exact nco c a h2.symm (dvd_cg (dvd_sub x2 hj') (by ring))
    · exact hj.1 (by unfold Walk.co; simp)
  have dS : ∀ i, dirS (R.st i (t + 1)) = (R.st i (t + 1)).dir := by
    intro i; unfold dirS; rw [st_t hq, ite_eq_right (by omega)]
  have role : ∀ i j, cr R j i t → (∀ l, cr R l i t → l = j) →
      (R.st i (t + 2)).role = .run (R.nm j) (t + 1) true 0 ∧
      (R.st i (t + 2)).dir = (R.st i (t + 1)).dir := by
    intro i j hj hu
    obtain ⟨k1, k2⟩ := role_next R hq i
    obtain ⟨x, hx, key⟩ := free_cross (b := bf R i (t + 1)) (P := pr R i (t + 1)) (hf i) (no_run hf i)
      ⟨_, (mem_qr R i t _).2 ⟨j, hj, rfl⟩⟩
    obtain ⟨l, l1, rfl⟩ := (mem_qr R i t x).1 hx
    obtain rfl := hu l l1
    rw [key] at k1 k2
    rw [st_name hq, st_t hq] at k1
    exact ⟨k1, k2.trans (dS i)⟩
  have hcab : cr R a b t := ⟨nco a b h1, x1, x2⟩
  obtain ⟨a1, a2⟩ := role a b (cr_symm R hcab) qa
  obtain ⟨b1, b2⟩ := role b a hcab qb
  have C : Cor R a b c (R.W.g a t) (t + 1) (t + 1) 1 :=
    ⟨h1, h2, h3, wa, hG, by omega, by omega, le_rfl, by omega, ⟨t + 1, le_rfl, 1, by omega, le_rfl, hG,
      by ring⟩, by rw [a2, ← ga], by rw [b2, ← gb, hgb], ⟨t + 1, true, 0, t + 1, true, 0, a1, b1,
      by omega, by omega, le_rfl, le_rfl, by omega, by omega, .inl rfl, .inl rfl,
      fun _ => ⟨rfl, rfl⟩⟩⟩
  by_cases ha : R.W.co c a (t + 1)
  · have hcb : (m : ℤ) ∣ R.W.X c (t + 1) - R.W.X b t := dvd_cg (dvd_add ha x1) (by ring)
    have hgc : R.W.g c t = -R.W.g a t := by
      by_contra h
      have h' : R.W.g c t = R.W.g a t := by omega
      rcases u01 R c t with h5 | h5
      · rw [xc, h5, mul_zero, add_zero] at hcb; exact nco c b h3.symm hcb
      · refine nco c a h2.symm (dvd_cg ha ?_)
        rw [xc, xa, h5, h']; ring
    obtain ⟨k1, k2⟩ := role_next R hq c
    have only : ∀ x ∈ pr R c (t + 1), x = R.st a (t + 1) := by
      intro x hx
      obtain ⟨j, j1, j2, rfl⟩ := (mem_pr R c _ x).1 hx
      rcases fin3 h1 h2 h3 j with rfl | rfl | rfl
      · rfl
      · exact absurd (R.W.co_symm j2) hb
      · exact absurd rfl j1
    have key := free_pair (b := bf R c (t + 1)) (P := pr R c (t + 1)) (Q := qr R c (t + 1))
      (x := R.st a (t + 1)) (hf c) (no_run hf c)
      (by rintro ⟨x, hx⟩; obtain ⟨j, j1, -⟩ := (mem_qr R c t x).1 hx; exact qc j j1)
      (by rintro ⟨x, hx, y, hy, h, -⟩; rw [only x hx, only y hy] at h; omega)
      ((mem_pr R c _ _).2 ⟨a, h2, R.W.co_symm ha, rfl⟩)
      (fun y hy => by rw [only y hy])
    rw [key] at k1 k2
    rw [st_name hq, st_t hq] at k1
    refine ⟨a, b, c, _, 1, C, .inl ⟨1, ?_, by omega, le_rfl, ?_, .inr ⟨t + 1, 0, k1, by omega, le_rfl⟩⟩⟩
    · exact dvd_cg (dvd_add ((dvd_w wa).2 ha) hG) (by ring)
    · rw [k2, dS, ← gc, hgc]
  · have hfree := (free_alone (hf c) hq (by
      rintro j hj (h | ⟨s, hs, h⟩)
      · rcases fin3 h1 h2 h3 j with rfl | rfl | rfl
        · exact ha (R.W.co_symm h)
        · exact hb (R.W.co_symm h)
        · exact hj rfl
      · obtain rfl : t = s := by omega
        exact qc j h)).1
    obtain ⟨H, hH, H0, H1⟩ := repr_mod R (R.W.g a t * (R.W.X c (t + 1) - R.W.X b (t + 1)))
    have n0 : H ≠ 0 := fun h => hb ((co_iff R wa hH).2 (by rw [h]; simp))
    have n1 : H ≠ 1 := by
      intro h
      refine ha ((dvd_w wa).1 (dvd_cg (dvd_sub hH hG) ?_))
      rw [h]; ring
    exact ⟨a, b, c, _, 1, C, .inr ⟨H, hH, by omega, by omega, .inl hfree⟩⟩

/-- **The runner stage starts** at the first meeting or one round later. -/
theorem start (hE : Enc R t) (hn : ∀ s < t, ¬ Enc R s) : ∃ S ≤ t + 1, J R S S ∧ Quiet R (S + 1) := by
  obtain ⟨hf, hq⟩ := before t hn
  by_cases hx : ∃ i j, crT R i j t
  · obtain ⟨i, j, h0⟩ := hx
    have hij := crT_ne h0
    obtain ⟨s, rfl, h⟩ := h0
    obtain ⟨c, h2, h3⟩ := third i j
    refine ⟨s + 1, by omega, ?_, free_quiet hf hq⟩
    by_cases hb : R.W.co c j (s + 1)
    · refine start_cross hf hq (hn s (by omega)) hij.symm h3 h2 (cr_symm R h) ?_
      intro ha
      have h4 := R.W.co_trans (R.W.co_symm ha) hb
      -- crossed agents are at different places
      have h5 : R.W.co j i s := dvd_cg (dvd_add (dvd_sub h4 h.2.1) h.2.2) (by ring)
      exact h.1 (R.W.co_symm h5)
    · exact start_cross hf hq (hn s (by omega)) hij h2 h3 h hb
  · push Not at hx
    obtain ⟨i, j, h1, h | h⟩ := hE
    · exact start_pair hf hq hx ⟨i, j, h1, h⟩
    · exact absurd h (hx i j)

end Runs
end MobilityMatters.Survey.DynamicExploration.RingLabelled.Mandal

namespace MobilityMatters.Survey.DynamicExploration.RingLabelled.Mandal
open MobilityMatters.Assemble.DynamicRing
open MobilityMatters.Assemble.DynamicRing.Labelled

section Runs
variable {m k : ℕ} {R : Run Reading.mandal init prog m k} {C t : ℕ}

/-! ## Spreading the deadline -/

theorem Fi.inv (F : Fi R C) : ∀ t, C + 1 ≤ t → ∀ i, ∀ d ∈ (R.st i t).dl, C ≤ d ∧ d ≤ C + m + 3 := by
  obtain ⟨p, q, w, L, hpq, -, -, -, -, -, n1, n2, -, -⟩ := F.pq
  obtain ⟨r, r1, r2⟩ := third p q
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => exact F.all
  | succ t ht ih =>
    intro i d hd
    by_cases h0 : (R.st i t).dl = ∅
    swap
    · rw [dl_keep R h0] at hd; exact ih i d hd
    by_cases hs : R.stop i t = false
    swap
    · rw [(R.stopped i t (by simpa using hs)).1] at hd; exact ih i d hd
    have keep : ∀ j, (R.st j (C + 1)).dl ≠ ∅ → (R.st j t).dl ≠ ∅ := by
      intro j hj
      clear ih h0 hs hd
      induction t, ht using Nat.le_induction with
      | base => exact hj
      | succ t _ ih => rw [dl_keep R ih]; exact ih
    have hir : i = r := by
      rcases fin3 hpq r1 r2 i with rfl | rfl | rfl
      · exact absurd h0 (keep _ n1)
      · exact absurd h0 (keep _ n2)
      · rfl
    subst hir
    have others : ∀ j, j ≠ i → (R.st j t).dl ≠ ∅ := by
      intro j hj
      rcases fin3 hpq r1 r2 j with rfl | rfl | rfl
      · exact keep _ n1
      · exact keep _ n2
      · exact absurd rfl hj
    rw [dl_succ R hs] at hd
    unfold newDl at hd
    rw [ite_eq_right (not_not.2 h0)] at hd
    by_cases hh : heard (pr R i t) (qr R i t) = ∅
    · -- nobody is there, hence no certificate
      have no : ∀ x, ¬ (x ∈ pr R i t ∨ x ∈ qr R i t) := by
        intro x hx
        obtain ⟨j, j1, rfl, -⟩ := seen hx
        obtain ⟨e, he⟩ := Set.nonempty_iff_ne_empty.2 (others j j1)
        have : e ∈ heard (pr R i t) (qr R i t) := ⟨_, hx, he⟩
        rw [hh] at this; exact this
      rw [ite_eq_right (not_not.2 hh)] at hd
      split at hd
      · obtain ⟨x, hx, -⟩ := hd; exact absurd hx (no x)
      · obtain ⟨x, hx, -⟩ := hd; exact absurd (.inl hx) (no x)
    · rw [ite_eq_left hh] at hd
      obtain ⟨x, hx, hd⟩ := hd
      obtain ⟨j, j1, rfl, -⟩ := seen hx
      exact ih j d hd

/-- An agent with a deadline that has not come walks on in its direction. -/
theorem informed {i : Fin 3} {t₀ : ℕ} (h0 : (R.st i t₀).dl ≠ ∅) {D : ℕ}
    (hD : ∀ d ∈ (R.st i t₀).dl, D ≤ d) (hs : R.stop i t₀ = false) : ∀ t, t₀ ≤ t → t ≤ D →
    R.stop i t = false ∧ (R.st i t).dl = (R.st i t₀).dl ∧ (R.st i t).dir = (R.st i t₀).dir ∧
      (t < D → R.W.g i t = R.o i * sv (R.st i t₀).dir) := by
  intro t ht
  induction t, ht using Nat.le_induction with
  | base =>
    refine fun _ => ⟨hs, rfl, rfl, fun hlt => ?_⟩
    exact go h0 hD hs hlt
  | succ t ht ih =>
    intro hle
    obtain ⟨a1, a2, a3, -⟩ := ih (by omega)
    have h1 : (R.st i t).dl ≠ ∅ := by rw [a2]; exact h0
    have e1 : (R.st i (t + 1)).dl = (R.st i t₀).dl := (dl_keep R h1).trans a2
    have e2 : (R.st i (t + 1)).dir = (R.st i t₀).dir := by
      rw [(R.step i t a1).1, ← a3]
      change (upd _ _ _ _).dir = _
      unfold upd; rw [ite_eq_left h1]
    have e3 : R.stop i (t + 1) = false := by
      by_contra h
      rcases (R.stop_succ i t).1 (by simpa using h) with h | h
      · rw [a1] at h; cases h
      · obtain ⟨d, d1, d2⟩ := (ac_term R a1).1 h
        rw [e1] at d1
        have := hD d d1; omega
    refine ⟨e3, e1, e2, fun hlt => ?_⟩
    rw [← e2]
    exact go (by rw [e1]; exact h0) (by rw [e1]; exact hD) e3 hlt
where
  go {i : Fin 3} {t D : ℕ} (h0 : (R.st i t).dl ≠ ∅) (hD : ∀ d ∈ (R.st i t).dl, D ≤ d)
      (hs : R.stop i t = false) (hlt : t < D) : R.W.g i t = R.o i * sv (R.st i t).dir := by
    rw [R.g_eq, (R.step i t hs).2]
    congr 1
    change aval (out (bf R i t) (pr R i t) (qr R i t) (R.st i t)) = _
    have hn : newDl (pr R i t) (qr R i t) (R.st i t) = (R.st i t).dl := by
      unfold newDl; rw [ite_eq_left h0]
    have hu : (upd (bf R i t) (pr R i t) (qr R i t) (R.st i t)).dir = (R.st i t).dir := by
      unfold upd; rw [ite_eq_left h0]
    unfold out
    rw [hn, hu, (flds R i t hs).2.2, ite_eq_right (by
      rintro ⟨d, d1, d2⟩; have := hD d d1; omega), ite_eq_right (fun h => h0 h.1)]
    cases (R.st i t).dir <;> simp [aval, sv]

/-- An agent pauses in the round in which it finds a certificate. -/
theorem pause {i : Fin 3} (hq : Quiet R C) (h0 : (R.st i (C + 1)).dl ≠ ∅)
    (hD : ∀ d ∈ (R.st i (C + 1)).dl, C + 1 ≤ d) :
    R.W.X i (C + 1) = R.W.X i C ∧ R.stop i (C + 1) = false := by
  have hs := hq.run R i
  have hnd := dl_succ R hs
  have hh : heard (pr R i C) (qr R i C) = ∅ := by
    ext d
    simp only [Set.mem_empty_iff_false, iff_false]
    rintro ⟨x, hx, hd⟩
    obtain ⟨j, -, rfl, -⟩ := seen hx
    rw [hq j] at hd; exact hd
  have ht : R.ac i C ≠ .terminate := by
    intro h
    obtain ⟨d, d1, d2⟩ := (ac_term R hs).1 h
    have := hD d d1; omega
  constructor
  · apply R.W.stay
    rw [R.g_eq, (R.step i C hs).2]
    change _ * aval (out (bf R i C) (pr R i C) (qr R i C) (R.st i C)) = 0
    unfold out
    rw [ite_eq_right (by
      rintro ⟨d, d1, d2⟩
      rw [← hnd] at d1; rw [st_t hq] at d2
      have := hD d d1; omega), ite_eq_left ⟨hq i, hh, by rw [← hnd]; exact h0⟩]
    simp [aval]
  · by_contra h
    rcases (R.stop_succ i C).1 (by simpa using h) with h | h
    · rw [hs] at h; cases h
    · exact ht h

/-- **The third agent hears a deadline** within `m` rounds. -/
theorem Fi.spread (F : Fi R C) : ∀ i, (R.st i (C + m + 1)).dl ≠ ∅ := by
  have hm := R.hm
  obtain ⟨p, q, w, L, hpq, hw, hL, hLd, dp, dq, n1, n2, l1, l2⟩ := F.pq
  obtain ⟨r, r1, r2⟩ := third p q
  obtain ⟨sp, tp⟩ := pause F.quiet n1 (fun d hd => by have := l1 d hd; omega)
  obtain ⟨sq, tq⟩ := pause F.quiet n2 (fun d hd => by have := l2 d hd; omega)
  have ip := informed n1 l1 tp
  have iq := informed n2 l2 tq
  intro i
  rcases fin3 hpq r1 r2 i with rfl | rfl | rfl
  · rw [(ip (C + m + 1) (by omega) (by omega)).2.1]; exact n1
  · rw [(iq (C + m + 1) (by omega) (by omega)).2.1]; exact n2
  intro hr
  have r0 : ∀ t, t ≤ C + m + 1 → (R.st i t).dl = ∅ := by
    intro t ht
    by_contra h
    have : ∀ u, t ≤ u → (R.st i u).dl ≠ ∅ := by
      intro u hu
      induction u, hu using Nat.le_induction with
      | base => exact h
      | succ u _ ih => rw [dl_keep R ih]; exact ih
    exact this _ ht hr
  have rs : ∀ t, t ≤ C + m + 1 → R.stop i t = false := by
    intro t
    induction t with
    | zero => exact fun _ => R.stop0 i
    | succ t ih =>
      intro ht
      by_contra h
      rcases (R.stop_succ i t).1 (by simpa using h) with h | h
      · rw [ih (by omega)] at h; cases h
      · obtain ⟨d, d1, -⟩ := (ac_term R (ih (by omega))).1 h
        rw [r0 (t + 1) ht] at d1; exact d1
  have lone : ∀ t, C + 1 ≤ t → t ≤ C + m → ∀ j, j ≠ i → ¬ (R.W.co j i t ∨ crT R j i t) := by
    intro t h1 h2 j hj h
    have hjn : (R.st j t).dl ≠ ∅ := by
      rcases fin3 hpq r1 r2 j with rfl | rfl | rfl
      · rw [(ip t h1 (by omega)).2.1]; exact n1
      · rw [(iq t h1 (by omega)).2.1]; exact n2
      · exact absurd rfl hj
    obtain ⟨e, he⟩ := Set.nonempty_iff_ne_empty.2 hjn
    have hmem : e ∈ heard (pr R i t) (qr R i t) := by
      refine ⟨R.st j t, ?_, he⟩
      rcases h with h | h
      · exact .inl ((mem_pr R i t _).2 ⟨j, hj, h, rfl⟩)
      · exact .inr ((mem_qr' i t _).2 ⟨j, h, rfl⟩)
    have h3 := r0 (t + 1) (by omega)
    rw [dl_succ R (rs t (by omega))] at h3
    unfold newDl at h3
    have hne : heard (pr R i t) (qr R i t) ≠ ∅ := fun h => by rw [h] at hmem; exact hmem
    rw [ite_eq_right (not_not.2 (r0 t (by omega))), ite_eq_left hne] at h3
    exact hne h3
  have key : ∀ n : ℕ, n + 1 ≤ m → ∃ L h : ℤ,
      (m : ℤ) ∣ w * (R.W.X q (C + 1 + n) - R.W.X p (C + 1 + n)) - L ∧
      (m : ℤ) ∣ w * (R.W.X i (C + 1 + n) - R.W.X p (C + 1 + n)) - h ∧ 1 ≤ h ∧ h < L ∧ L ≤ m - n := by
    intro n
    induction n with
    | zero =>
      intro _
      obtain ⟨h, h1, h2, h3⟩ := repr_mod R (w * (R.W.X i (C + 1) - R.W.X p (C + 1)))
      have hl := lone (C + 1) le_rfl (by omega)
      have hL' : (m : ℤ) ∣ w * (R.W.X q (C + 1) - R.W.X p (C + 1)) - L := by rw [sp, sq]; exact hLd
      refine ⟨L, h, hL', h1, ?_, ?_, by push_cast; omega⟩
      · have : h ≠ 0 := fun h0 =>
          hl p r1 (.inl (R.W.co_symm ((co_iff R hw h1).2 (by rw [h0]; simp))))
        omega
      · have : h ≠ L := by
          intro h0
          refine hl q r2 (.inl ((dvd_w hw).1 (dvd_cg (dvd_sub hL' h1) ?_)))
          rw [h0]; ring
        omega
    | succ n ih =>
      intro hn
      obtain ⟨L, h, e1, e2, e3, e4, e5⟩ := ih (by omega)
      have gp := (ip (C + 1 + n) (by omega) (by omega)).2.2.2 (by omega)
      have gq := (iq (C + 1 + n) (by omega) (by omega)).2.2.2 (by omega)
      rw [dp] at gp; rw [dq] at gq
      have hl := lone (C + 1 + n + 1) (by omega) (by omega)
      have x1 := X_succ R p (C + 1 + n); have x2 := X_succ R q (C + 1 + n)
      have x3 := X_succ R i (C + 1 + n)
      have up := u01 R p (C + 1 + n); have uq := u01 R q (C + 1 + n); have ur := u01 R i (C + 1 + n)
      rw [gp] at x1; rw [gq] at x2
      have gr := R.W.g_vals i (C + 1 + n)
      obtain ⟨e, he, he1, he2, he3⟩ : ∃ e : ℤ, R.W.X i (C + 1 + n + 1) = R.W.X i (C + 1 + n) + w * e ∧
          (e = 0 ∨ e = 1 ∨ e = -1) ∧ (e = 1 → R.W.g i (C + 1 + n) = w ∧ u R i (C + 1 + n) = 1) ∧
          (e = -1 → R.W.g i (C + 1 + n) = -w ∧ u R i (C + 1 + n) = 1) := by
        refine ⟨w * (R.W.g i (C + 1 + n) * u R i (C + 1 + n)), ?_, ?_, ?_, ?_⟩
        · rw [x3]; rcases hw with rfl | rfl <;> ring
        all_goals
          rcases hw with rfl | rfl <;> rcases ur with hu | hu <;> rcases gr with g | g | g <;>
            rw [hu, g] <;> norm_num
      have l1' : (m : ℤ) ∣ w * (R.W.X q (C + 1 + n + 1) - R.W.X p (C + 1 + n + 1)) -
          (L - u R p (C + 1 + n) - u R q (C + 1 + n)) := by
        rw [x1, x2]; refine dvd_cg e1 ?_
        rcases hw with rfl | rfl <;> ring
      have l2' : (m : ℤ) ∣ w * (R.W.X i (C + 1 + n + 1) - R.W.X p (C + 1 + n + 1)) -
          (h + e - u R p (C + 1 + n)) := by
        rw [x1, he]; refine dvd_cg e2 ?_
        rcases hw with rfl | rfl <;> ring
      have dec : 1 ≤ u R p (C + 1 + n) + u R q (C + 1 + n) := by
        by_contra hc
        have h5 := dvd_add (opp0 R hw gp gq (by omega) (by omega)) e1
        have := dz (dvd_cg h5 (show _ = 1 - L by ring)) (by omega) (by omega)
        omega
      have s1 : 1 ≤ h + e - u R p (C + 1 + n) := by
        by_contra hc
        by_cases h0 : h + e - u R p (C + 1 + n) = 0
        · exact hl p r1 (.inl (R.W.co_symm ((co_iff R hw l2').2 (by rw [h0]; simp))))
        · have f1 : e = -1 := by omega
          have f2 : u R p (C + 1 + n) = 1 := by omega
          have f3 : h = 1 := by omega
          obtain ⟨f4, f5⟩ := he3 f1
          refine hl p r1 (.inr ⟨_, rfl, cr_of R hw gp f4 ((u1 R).1 f2) ((u1 R).1 f5) ?_⟩)
          exact dvd_cg (dvd_neg.2 e2) (by rw [f3]; ring)
      have s2 : h + e - u R p (C + 1 + n) < L - u R p (C + 1 + n) - u R q (C + 1 + n) := by
        by_contra hc
        by_cases h0 : h + e - u R p (C + 1 + n) = L - u R p (C + 1 + n) - u R q (C + 1 + n)
        · refine hl q r2 (.inl ((dvd_w hw).1 (dvd_cg (dvd_sub l1' l2') ?_)))
          rw [h0]; ring
        · have f1 : e = 1 := by omega
          have f2 : u R q (C + 1 + n) = 1 := by omega
          have f3 : L = h + 1 := by omega
          obtain ⟨f4, f5⟩ := he2 f1
          refine hl q r2 (.inr ⟨_, rfl, cr_symm R (cr_of R hw f4 gq ((u1 R).1 f5) ((u1 R).1 f2) ?_)⟩)
          exact dvd_cg (dvd_sub e2 e1) (by rw [f3]; ring)
      exact ⟨_, _, l1', l2', s1, s2, by push_cast; omega⟩
  obtain ⟨L, h, -, -, h1, h2, h3⟩ := key (m - 1) (by omega)
  omega

theorem Fi.stops (F : Fi R C) (i : Fin 3) : R.stop i (C + m + 3 + 1) = true := by
  by_cases hs : R.stop i (C + m + 3) = true
  · exact (R.stop_succ i _).2 (.inl hs)
  have h1 : (R.st i (C + m + 3)).dl ≠ ∅ := by
    have h := F.spread i
    rw [← dl_keep R h] at h
    rw [← dl_keep R h] at h
    exact h
  refine (R.stop_succ i _).2 (.inr ((ac_term R (by simpa using hs)).2 ?_))
  obtain ⟨d, hd⟩ := Set.nonempty_iff_ne_empty.2 h1
  exact ⟨d, by rw [dl_keep R h1]; exact hd, (F.inv _ (by omega) i d hd).2⟩

theorem Fi.sound (F : Fi R C) {i : Fin 3} (h : R.ac i t = .terminate) : C ≤ t := by
  by_contra hc
  have hq : Quiet R (t + 1) := F.quiet.down R (by omega)
  obtain ⟨d, d1, -⟩ := (ac_term R (hq.down R (Nat.le_succ t) |>.run R i)).1 h
  rw [hq i] at d1; exact d1

theorem run_done (R : Run Reading.mandal init prog m k) :
    ∃ T₀ ≤ 7 * m + m * 2 ^ k, R.W.Cov 0 T₀ ∧ (∀ i t, R.ac i t = .terminate → T₀ ≤ t) ∧
      ∀ i, ∃ t ≤ 7 * m + m * 2 ^ k, R.stop i (t + 1) = true := by
  have hm := R.hm
  obtain ⟨t, t1, t2, t3⟩ := first_enc R
  obtain ⟨S, s1, j, q⟩ := start t2 t3
  obtain ⟨C, c1, F⟩ := j.fi q
  have e : 2 ^ k * (m - 2) + 2 * 2 ^ k = m * 2 ^ k := by
    obtain ⟨n, rfl⟩ : ∃ n, m = n + 2 := ⟨m - 2, by omega⟩
    rw [Nat.add_sub_cancel]; ring
  exact ⟨C, by omega, F.cov, fun i t h => F.sound h, fun i => ⟨C + m + 3, by omega, F.stops i⟩⟩

end Runs

/-- **Mandal, Molla and Moses, ring row 1**, exactly as stated in the model file. -/
theorem mandal_row : statement_Mandal2023Live_ring_1 := by
  refine ⟨St, St, proto init prog, rfl, fun w _ => ?_⟩
  exact uniform_of_runs init prog w rfl rfl rfl _ run_done

end MobilityMatters.Survey.DynamicExploration.RingLabelled.Mandal
