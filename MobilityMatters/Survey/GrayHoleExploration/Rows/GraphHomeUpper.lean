module

public import MobilityMatters.Formalization.Bound.GrayHoleExploration.GraphHome
public import MobilityMatters.Survey.GrayHoleExploration.Shared.PathPorts
public import MobilityMatters.Survey.GrayHoleExploration.TreeWalk
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.IntervalCases

@[expose] public section

/-!
# `3 Δ + 3` agents explore every graph with a gray hole (hub task #6275)

Agents that know a bound `d` on the degrees, but neither the graph nor its size, start at a common home
and visit every node of the component of the home in the graph minus a Byzantine black hole again and
again, with `O(n d log n)` bits per agent.

## Table: source → Lean name → status

| Source | Lean name | Status |
|---|---|---|
| [Bhattacharya2025Perpetual] Thm 12 pp. 15 and 56: `3 Δ + 3` agents, the component of the home, `O(n Δ log n)` bits | `graph_home_upper` | PROVED (the row), with another protocol: see the deviations |
| the protocol, its correctness, its memory | `proto`, `live`, `stateBound` | DEFINED, PROVED, PROVED |
| the pattern of four agents finds a port to the hole (Sect. 3.2 and App. D) | `pat_step`, `phase1` | PROVED for the pattern of this file |
| Lemma 62 and Cor. 63 p. 56: every neighbour of the hole gets an anchor | — | NOT FORMALISED; `si_len` and `concl_ok` take their place |
| the construction of the map (`BFS-Tree-Construction`, App. G) | — | NOT FORMALISED; `tour` takes its place |
| lower bounds on the number of agents (Thm 10 p. 10, Thm 66 p. 57) | — | not in this file (hub tasks #6274, #6273) |

The binary code `put`, the places `Y` and `off` of the pattern and the instance `pathInst` are in
`Shared/PathPorts`.

## The protocol

All agents know their identifier, `d`, and the clock of the current excursion.  Every excursion starts
and ends at the home, and all agents at the home have the same knowledge.

1. **The enumeration.**  For the level `L = 1, 2, …` the team tries all lists of `L` ports as walks away
   from the home, and for the end of each one all lists of `L - 1` ports as walks back.  If every end
   has such a way home, every node of the component has been visited, and the enumeration starts again.
   So `L` is at most `n` (`Inv`, `tour`), and the agents need neither the size nor a map.
2. **The first phase.**  The next node of a walk is tested by agents 0 to 3, which go along the walk and
   back in a pattern with five rounds per edge.  Without a loss they report the port of arrival and the
   degree.  With a loss a survivor of the pattern stops beside the hole and claims its port to the hole for
   ever, and every claim is true (`ck_all`: a finite check; `pat_step`).
3. **The second phase.**  The other agents keep a list `H` of recorded ports to the hole.  The next node
   is tested by a pair, agents `5 + 2 |H|` and `6 + 2 |H|`, and by agent 4, the marker.  In stage 0 the
   pair goes to the last safe node and learns whether the port is already claimed there or recorded: the
   marker stands at the nodes of `H`, one after the other.  In stage 1 the pair enters the next node and
   compares it with the home, the claims and the nodes of `H`.  In stage 2 one agent of the pair waits at
   the next node, and the other visits its neighbours, one per excursion.
4. **A loss.**  If the waiting agent does not come back, the next node is the hole; if only the other one
   is missing, the neighbour is.  Both give a new neighbour of the hole for `H`.  So at most `d - 1` pairs
   are lost (`si_len`), and the list stays right (`SI`, `concl_ok`).

## Declared deviations

* **The protocol is not the one of the source.**  The statement is the one of the source (number of
  agents, memory, no knowledge of the graph); the source builds a map by a breadth-first search, moves
  in groups `LG_i`, and leaves an anchor at every neighbour of the hole.  Here every excursion starts at the
  home, there is no map, and only one agent stays beside the hole; the other neighbours are recorded as
  walks.
* The time is exponential, as the walks are enumerated; the row does not bound the time.
* The pattern of the first phase follows `Translate_Pattern` of the source; the decisions after a missing
  partner are changed, so that they are right also for walks that turn back or repeat nodes.
* The team has `3 d + 3` agents, as in the source, but at most `2 d + 5` of them ever leave the home.
* For `d = 1` the component of the home is the home alone, and all agents stay there (`proto1`).
* The number `d` is a bound on the degrees that the protocol knows; it need not be the largest degree.
* The memory `bits` counts the state of an agent, at most `400 * (n * d * log2 n) + 400`.  A message is the
  state of the agent that tells it.

[Bhattacharya2025Perpetual]: Bhattacharya et al., Perpetual exploration in anonymous synchronous networks
with a Byzantine black hole.
-/

namespace MobilityMatters.Survey.GrayHoleExploration.Rows.GraphHomeUpper

open MobilityMatters.Formalization MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Assemble.GrayHole
open MobilityMatters.Survey.GrayHoleExploration.Models
open MobilityMatters.Survey.GrayHoleExploration.Shared.PathPorts
open MobilityMatters.Survey.GrayHoleExploration.TreeWalk
open MobilityMatters.Papers.BlackHoleModel (NoLoops)

set_option linter.unusedSectionVars false

section

/-! ## The states -/

/-- A walk from the home: port of departure, port of arrival, degree of the new node. -/
abbrev Wk := List (ℕ × ℕ × ℕ)

/-- The enumeration: level, number of the walk away, number of the walk back, walk done so far. -/
structure Ou where
  (L x y : ℕ)
  r : Wk

/-- What all agents at the home know: the phase, the enumeration, the recorded ports to the hole (the
end of a walk and a port), the stage and the step of the test of the next node. -/
structure Sg where
  ph : ℕ
  ou : Ou
  H : List (Wk × ℕ)
  (g s : ℕ)

/-- What an agent saw at the end of its walk: port of arrival, degree, agent 4, a claim. -/
structure Ob where
  (b dg : ℕ)
  (sm an : Bool)

/-- The states: on an excursion with its clock; carrying the news that the hole is behind the port `p`
of the last node; waiting beside the hole, which is behind the port `p`; idle. -/
inductive Q where
  | N (σ : Sg) (θ : ℕ) (ob : Option Ob)
  | K (p : ℕ)
  | X (p : ℕ)
  | J

/-! ## The states as numbers -/

/-- `f a r` writes `a` before `r`, and both can be read again. -/
def Inj2 {α : Type*} (f : α → ℕ → ℕ) : Prop := ∀ a b r s, f a r = f b s → a = b ∧ r = s

/-- `put` is injective as a two-argument encoding: from `put x r = put y s` one recovers `x = y` and `r = s`. -/
theorem put_inj : Inj2 put := by
  intro x
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    intro y r s h
    by_cases hx : x = 0 <;> by_cases hy : y = 0
    · subst hx hy; rw [put_zero, put_zero] at h; omega
    · subst hx; rw [put_zero, put_pos hy] at h; omega
    · subst hy; rw [put_zero, put_pos hx] at h; omega
    · rw [put_pos hx, put_pos hy] at h
      obtain ⟨h1, h2⟩ := ih (x / 2) (by omega) (y / 2) r s (by omega)
      omega

/-- `f a` writes at most `b` bits. -/
def Sz (f : ℕ → ℕ) (b : ℕ) : Prop := ∀ r, f r + 1 ≤ 2 ^ b * (r + 1)

/-- Composing encodings adds their bit bounds: if `f` writes at most `b` bits and `g` writes at most `c` bits, then `f ∘ g` writes at most `b + c` bits. -/
theorem Sz.comp {f g : ℕ → ℕ} {b c : ℕ} (hf : Sz f b) (hg : Sz g c) : Sz (fun r => f (g r)) (b + c) := by
  intro r
  calc f (g r) + 1 ≤ 2 ^ b * (g r + 1) := hf _
    _ ≤ 2 ^ b * (2 ^ c * (r + 1)) := Nat.mul_le_mul_left _ (hg r)
    _ = 2 ^ (b + c) * (r + 1) := by rw [pow_add]; ring

/-- Widening the bound preserves a size bound: if `f` writes at most `b` bits and `b ≤ c`, then `f` writes at most `c` bits. -/
theorem Sz.mono {f : ℕ → ℕ} {b c : ℕ} (hf : Sz f b) (h : b ≤ c) : Sz f c := fun r =>
  le_trans (hf r) (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) h))

/-- The identity encoding writes no bits: `Sz (fun r => r) 0`. -/
theorem sz_id : Sz (fun r => r) 0 := fun r => by simp

/-- If `x < 2 ^ k`, then writing `x` with `put` uses at most `2 * k + 2` bits. -/
theorem sz_put : ∀ {k x : ℕ}, x < 2 ^ k → Sz (put x) (2 * k + 2) := by
  intro k
  induction k with
  | zero => intro x hx r; have : x = 0 := by simpa using hx
            subst this; rw [put_zero]; simp; omega
  | succ k ih =>
    intro x hx r
    by_cases h : x = 0
    · subst h
      rw [put_zero]
      have : 2 ^ 2 ≤ 2 ^ (2 * (k + 1) + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      nlinarith
    · rw [put_pos h]
      have h1 := ih (x := x / 2) (by rw [pow_succ] at hx; omega) r
      have h2 : 2 ^ (2 * (k + 1) + 2) * (r + 1) = 4 * (2 ^ (2 * k + 2) * (r + 1)) := by
        rw [show 2 * (k + 1) + 2 = 2 * k + 2 + 2 by ring, pow_add]; ring
      omega

/-- Write a list. -/
def wL {α : Type*} (f : α → ℕ → ℕ) : List α → ℕ → ℕ
  | [], r => put 0 r
  | a :: l, r => put 1 (f a (wL f l r))

/-- If `f` is injective as a two-argument encoding (`Inj2 f`), then the list encoding `wL f` is injective: equal encodings give equal lists and equal tails `r` and `s`. -/
theorem wL_inj {α : Type*} {f : α → ℕ → ℕ} (hf : Inj2 f) : Inj2 (wL f)
  | [], [], r, s, h => ⟨rfl, (put_inj _ _ _ _ h).2⟩
  | [], b :: m, r, s, h => absurd (put_inj _ _ _ _ h).1 (by omega)
  | a :: l, [], r, s, h => absurd (put_inj _ _ _ _ h).1 (by omega)
  | a :: l, b :: m, r, s, h => by
    obtain ⟨h1, h2⟩ := hf _ _ _ _ (put_inj _ _ _ _ h).2
    obtain ⟨h3, h4⟩ := wL_inj hf _ _ _ _ h2
    exact ⟨by rw [h1, h3], h4⟩

/-- If every element encoding `f a` for `a ∈ l` writes at most `b` bits, then `wL f l` writes at most `(b + 4) * l.length + 4` bits. -/
theorem sz_wL {α : Type*} {f : α → ℕ → ℕ} {b : ℕ} : ∀ {l : List α}, (∀ a ∈ l, Sz (f a) b) →
    Sz (wL f l) ((b + 4) * l.length + 4)
  | [], _ => (sz_put (k := 1) (by norm_num)).mono (by simp)
  | a :: l, h => by
    have h1 := sz_wL (l := l) fun x hx => h x (List.mem_cons_of_mem _ hx)
    have h2 := (sz_put (k := 1) (x := 1) (by norm_num)).comp ((h a List.mem_cons_self).comp h1)
    exact h2.mono (by
      have : (b + 4) * (a :: l).length = (b + 4) * l.length + (b + 4) := by
        rw [List.length_cons]; ring
      omega)

/-- Write a walk entry `e`, a triple of departure port, arrival port and degree, before `r` by nesting `put`: `put e.1 (put e.2.1 (put e.2.2 r))`. -/
def wE (e : ℕ × ℕ × ℕ) (r : ℕ) : ℕ := put e.1 (put e.2.1 (put e.2.2 r))

/-- `wE` is injective as a two-argument encoding: equal codes give the same walk entry and the same tail `r` and `s`. -/
theorem wE_inj : Inj2 wE := by
  rintro ⟨a, b, c⟩ ⟨a', b', c'⟩ r s h
  obtain ⟨h1, h⟩ := put_inj _ _ _ _ h
  obtain ⟨h2, h⟩ := put_inj _ _ _ _ h
  obtain ⟨h3, h⟩ := put_inj _ _ _ _ h
  simp only at h1 h2 h3
  exact ⟨by rw [h1, h2, h3], h⟩

/-- Write a recorded port to the hole `e`, a pair of a walk `e.1` and a port `e.2`, before the tail `r`: the walk is written with `wL wE` and then `e.2` with `put`. -/
def wH (e : Wk × ℕ) (r : ℕ) : ℕ := wL wE e.1 (put e.2 r)

/-- `wH` is injective as a two-argument encoding: from `wH e r = wH e' s` one recovers `e = e'` and `r = s`. -/
theorem wH_inj : Inj2 wH := by
  rintro ⟨a, b⟩ ⟨a', b'⟩ r s h
  obtain ⟨h1, h⟩ := wL_inj wE_inj _ _ _ _ h
  obtain ⟨h2, h⟩ := put_inj _ _ _ _ h
  simp only at h1 h2
  exact ⟨by rw [h1, h2], h⟩

/-- Write a shared state `σ` before the tail `r`, nesting `put` for `σ.ph`, `σ.ou.L`, `σ.ou.x`, `σ.ou.y`, then `wL wE` for the walk `σ.ou.r` and `wL wH` for the recorded ports `σ.H`, and finally `put` for `σ.g` and `σ.s`. -/
def wS (σ : Sg) (r : ℕ) : ℕ :=
  put σ.ph (put σ.ou.L (put σ.ou.x (put σ.ou.y (wL wE σ.ou.r (wL wH σ.H (put σ.g (put σ.s r)))))))

/-- `wS` is injective as a two-argument encoding: from `wS σ r = wS σ' s` one recovers `σ = σ'` and `r = s`. -/
theorem wS_inj : Inj2 wS := by
  rintro ⟨a, ⟨b, c, d, e⟩, f, g, i⟩ ⟨a', ⟨b', c', d', e'⟩, f', g', i'⟩ r s h
  obtain ⟨h1, h⟩ := put_inj _ _ _ _ h
  obtain ⟨h2, h⟩ := put_inj _ _ _ _ h
  obtain ⟨h3, h⟩ := put_inj _ _ _ _ h
  obtain ⟨h4, h⟩ := put_inj _ _ _ _ h
  obtain ⟨h5, h⟩ := wL_inj wE_inj _ _ _ _ h
  obtain ⟨h6, h⟩ := wL_inj wH_inj _ _ _ _ h
  obtain ⟨h7, h⟩ := put_inj _ _ _ _ h
  obtain ⟨h8, h9⟩ := put_inj _ _ _ _ h
  clear h
  simp only at h1 h2 h3 h4 h5 h6 h7 h8
  subst h1 h2 h3 h4 h5 h6 h7 h8
  exact ⟨rfl, h9⟩

/-- Write an observation `o` before the tail `r` by nesting `put` for `o.b`, `o.dg`, `o.sm.toNat` and `o.an.toNat`. -/
def wO (o : Ob) (r : ℕ) : ℕ := put o.b (put o.dg (put o.sm.toNat (put o.an.toNat r)))

/-- `wO` is injective as a two-argument encoding: from `wO o r = wO o' s` one recovers `o = o'` and `r = s`. -/
theorem wO_inj : Inj2 wO := by
  rintro ⟨a, b, c, d⟩ ⟨a', b', c', d'⟩ r s h
  obtain ⟨h1, h⟩ := put_inj _ _ _ _ h
  obtain ⟨h2, h⟩ := put_inj _ _ _ _ h
  obtain ⟨h3, h⟩ := put_inj _ _ _ _ h
  obtain ⟨h4, h⟩ := put_inj _ _ _ _ h
  simp only at h1 h2 h3 h4
  have h3 : c = c' := by revert h3; cases c <;> cases c' <;> simp
  have h4 : d = d' := by revert h4; cases d <;> cases d' <;> simp
  exact ⟨by rw [h1, h2, h3, h4], h⟩

/-- Write a state `q : Q` as a number, tagged by its constructor: `put 0 0` for `.J`, `put 1 (put p 0)` for `.X p`, `put 2 (put p 0)` for `.K p`, and `put 3 (put θ (wL wO ob.toList (wS σ 0)))` for `.N σ θ ob`. -/
def wQ : Q → ℕ
  | .J => put 0 0
  | .X p => put 1 (put p 0)
  | .K p => put 2 (put p 0)
  | .N σ θ ob => put 3 (put θ (wL wO ob.toList (wS σ 0)))

/-- `wQ` is injective: from `wQ a = wQ b` one recovers `a = b`. -/
theorem wQ_inj {a b : Q} (h : wQ a = wQ b) : a = b := by
  cases a with
  | J => cases b <;> first | rfl | exact absurd (put_inj _ _ _ _ h).1 (by omega)
  | X p => cases b with
    | X q => rw [(put_inj _ _ _ _ (put_inj _ _ _ _ h).2).1]
    | _ => exact absurd (put_inj _ _ _ _ h).1 (by omega)
  | K p => cases b with
    | K q => rw [(put_inj _ _ _ _ (put_inj _ _ _ _ h).2).1]
    | _ => exact absurd (put_inj _ _ _ _ h).1 (by omega)
  | N σ θ ob => cases b with
    | N σ' θ' ob' =>
      obtain ⟨h1, h⟩ := put_inj _ _ _ _ (put_inj _ _ _ _ h).2
      obtain ⟨h2, h⟩ := wL_inj wO_inj _ _ _ _ h
      obtain ⟨h3, -⟩ := wS_inj _ _ _ _ h
      have h2 : ob = ob' := by revert h2; cases ob <;> cases ob' <;> simp
      rw [h1, h2, h3]
    | _ => exact absurd (put_inj _ _ _ _ h).1 (by omega)

/-- The number of a state, with the identifier. -/
def enc (a : ℕ × Q) : ℕ := put a.1 (wQ a.2)

/-- `enc` is injective: from `enc a = enc b` for `a b : ℕ × Q` one recovers `a = b`, recovering the identifier with `put` and the state with `wQ_inj`. -/
theorem enc_inj : Function.Injective enc := by
  rintro ⟨i, a⟩ ⟨j, b⟩ h
  obtain ⟨h1, h2⟩ := put_inj _ _ _ _ h
  simp only at h1 h2
  rw [h1, wQ_inj h2]

instance : Inhabited Q := ⟨.J⟩

/-- Read a state. -/
noncomputable def dec : ℕ → ℕ × Q := Function.invFun enc

/-- `dec` reads back what `enc` writes: for every `a : ℕ × Q`, `dec (enc a) = a`. -/
theorem dec_enc (a : ℕ × Q) : dec (enc a) = a := Function.leftInverse_invFun enc_inj a

/-! ## The enumeration of the walks -/

/-- The `x`-th list of `L` ports below `d`. -/
def dig (d : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | L + 1, x => x % d :: dig d L (x / d)

/-- The ports of the current walk: away and back. -/
def ports (d : ℕ) (u : Ou) : List ℕ := dig d u.L u.x ++ dig d (u.L - 1) u.y

/-- The next port. -/
def Ou.o (d : ℕ) (u : Ou) : ℕ := (ports d u).getD u.r.length 0

/-- The start. -/
def st0 : Ou := ⟨1, 0, 0, []⟩

/-- The next walk away; after the last one the enumeration starts again. -/
def nextx (d : ℕ) (u : Ou) : Ou := if u.x + 1 < d ^ u.L then ⟨u.L, u.x + 1, 0, []⟩ else st0

/-- The next walk back; after the last one the level grows. -/
def nexty (d : ℕ) (u : Ou) : Ou :=
  if u.y + 1 < d ^ (u.L - 1) then ⟨u.L, u.x, u.y + 1, []⟩ else ⟨u.L + 1, 0, 0, []⟩

/-- The enumeration goes on: the next port is closed (`none`), or it leads to a node with this port of
arrival and this degree; `hm`: the node is the home. -/
def adv (d : ℕ) (u : Ou) : Option (ℕ × ℕ × Bool) → Ou
  | none => if u.r.length < u.L then nextx d u else nexty d u
  | some (b, dg, hm) =>
    if hm = true ∧ u.L ≤ u.r.length + 1 then nextx d u
    else if u.r.length + 1 = 2 * u.L - 1 then nexty d u
    else { u with r := u.r ++ [(u.o d, b, dg)] }

/-- The degree of the end of the walk; `dh` is the degree of the home. -/
def dend (dh : ℕ) (r : Wk) : ℕ := (r.getLast?.map fun e => e.2.2).getD dh

/-! ## The first phase: the pattern of four agents -/

/-- The number of steps of agent `i` at the clock `θ`. -/
def raw (i θ : ℕ) : ℕ := if θ = 0 then 0 else (θ - 1) / 5 + off i ((θ - 1) % 5)

/-- What an agent of the pattern decides: go on, stop, carry the news, or claim that the hole is at the
place `v` of the pattern. -/
inductive Dc where
  | go
  | quit
  | news
  | say (v : ℕ)
  deriving DecidableEq

/-- The decision of agent `i` in round `t` of five, when it sees the agents `P` on the excursion;
`K2`: agent 2 is there with the news; `eq`: the places 0 and 2 are the same node. -/
def dc (i t : ℕ) (P : ℕ → Bool) (K2 eq : Bool) : Dc :=
  if i = 0 then (if t = 3 ∧ P 1 = false then .say 1 else .go)
  else if i = 1 then (if t = 2 ∧ P 2 = false then .quit else .go)
  else if i = 2 then
    (if t = 0 ∧ P 3 = false then .quit
      else if t = 2 ∧ P 1 = false then .say 0
      else if t = 2 ∧ P 3 = false then .quit
      else if t = 4 ∧ P 1 = false then (if eq = true then .say 0 else .news) else .go)
  else (if t = 2 ∧ P 1 = false then .quit
      else if t = 0 ∧ P 2 = false then (if K2 = true then .quit else .say 0) else .go)

/-- The port from the place `a` to the place `b` of a walk, a neighbour or `a` itself. -/
def prt (W : Wk) (a b : ℕ) : Option ℕ :=
  if a = b then none else if a < b then some (W.getD a (0, 0, 0)).1 else some (W.getD b (0, 0, 0)).2.1

/-- The agent is on an excursion. -/
def isN : Option Q → Bool
  | some (.N _ _ _) => true
  | _ => false

/-- The agent carries the news. -/
def isK : Option Q → Bool
  | some (.K _) => true
  | _ => false

/-- The agent claims that its port `p` leads to the hole. -/
def isX (p : ℕ) : Option Q → Bool
  | some (.X q) => p == q
  | _ => false

/-- The agent claims a port. -/
def isA : Option Q → Bool
  | some (.X _) => true
  | _ => false

/-- Some agent of the pattern satisfies `f`. -/
def any4 (f : ℕ → Bool) : Bool := f 0 || f 1 || f 2 || f 3

/-- All agents of the pattern satisfy `f`. -/
def all4 (f : ℕ → Bool) : Bool := f 0 && f 1 && f 2 && f 3

/-- `any4 f` is true exactly when `f j` is true for some `j < 4`. -/
theorem any4_iff {f : ℕ → Bool} : any4 f = true ↔ ∃ j < 4, f j = true := by
  unfold any4
  constructor
  · intro h
    simp only [Bool.or_eq_true] at h
    rcases h with ((h | h) | h) | h
    exacts [⟨0, by omega, h⟩, ⟨1, by omega, h⟩, ⟨2, by omega, h⟩, ⟨3, by omega, h⟩]
  · rintro ⟨j, hj, h⟩
    interval_cases j <;> simp [h]

/-- `all4 f` is true exactly when `f j` is true for every `j < 4`. -/
theorem all4_iff {f : ℕ → Bool} : all4 f = true ↔ ∀ j < 4, f j = true := by
  unfold all4
  constructor
  · intro h j hj
    simp only [Bool.and_eq_true] at h
    interval_cases j
    exacts [h.1.1.1, h.1.1.2, h.1.2, h.2]
  · intro h
    rw [h 0 (by omega), h 1 (by omega), h 2 (by omega), h 3 (by omega)]; rfl

/-- The walk of the test: the walk so far and the next port; `ob` holds the port back. -/
def full (r : Wk) (o : ℕ) (ob : Option Ob) : Wk := r ++ [(o, (ob.map Ob.b).getD 0, 0)]

/-- The report of the agent `j` to agent `i`, who saw `ob` itself. -/
def rep (i : ℕ) (ob : Option Ob) (pr : ℕ → Option Q) (j : ℕ) : Option Ob :=
  if j = i then ob else match pr j with
    | some (.N _ _ (some o)) => some o
    | _ => none

/-- What agent `i` does after its decision; `W` is the walk of length `M`. -/
def act1 (i : ℕ) (σ : Sg) (θ : ℕ) (ob : Option Ob) (W : Wk) (M : ℕ) : Dc → Q × Option ℕ
  | .go => (.N σ (θ + 1) ob, prt W (Y M (raw i θ)) (Y M (raw i (θ + 1))))
  | .quit => (.J, none)
  | .news => (.K ((prt W (Y M ((θ - 1) / 5 + 1)) (Y M ((θ - 1) / 5))).getD 0),
      prt W (Y M ((θ - 1) / 5 + 1)) (Y M ((θ - 1) / 5 + 2)))
  | .say v => (.X ((prt W (Y M (raw i θ)) (Y M ((θ - 1) / 5 + v))).getD 0), none)

/-- The rule of the first phase. -/
def rule1 (d i : ℕ) (σ : Sg) (θ : ℕ) (ob : Option Ob) (dg ent : ℕ) (pr : ℕ → Option Q) :
    Q × Option ℕ :=
  let r := σ.ou.r
  let M := r.length + 1
  let a := Y M (raw i θ)
  let ob' := if i < 4 ∧ a = M then some ⟨ent, dg, isN (pr 4), false⟩ else ob
  let W := full r (σ.ou.o d) ob'
  let j := (θ - 1) / 5
  if θ = 10 * M then
    if all4 (fun j => j == i || isN (pr j)) = true then
      (.N { σ with ou := adv d σ.ou ((rep i ob' pr 0).map fun o => (o.b, o.dg, o.sm)) } 0 none, none)
    else if i < 4 then
      (if i = 2 ∧ isN (pr 1) = false then .X ((prt W (Y M (j + 1)) (Y M j)).getD 0) else .J, none)
    else (.N ⟨1, st0, [], 0, 0⟩ 0 none, none)
  else if i < 4 then
    act1 i σ θ ob' W M (if θ = 0 then .go else dc i ((θ - 1) % 5) (fun q => isN (pr q)) (isK (pr 2))
      (prt W (Y M (j + 1)) (Y M j) == prt W (Y M (j + 1)) (Y M (j + 2))))
  else (.N σ (θ + 1) ob', none)

/-! ## The second phase: a pair and a marker -/

/-- The walk of the marker. -/
def mkw (σ : Sg) : Wk :=
  if σ.g = 2 ∨ σ.s = 0 then [] else (σ.H.getD (σ.s - 1) ([], 0)).1

/-- The clock when all agents of the test are at the ends of their walks. -/
def N0 (σ : Sg) : ℕ := σ.ou.r.length + 1 + (mkw σ).length

/-- The agent that waits. -/
def e2 (σ : Sg) : ℕ := 5 + 2 * σ.H.length

/-- The agent that visits the neighbours. -/
def e3 (σ : Sg) : ℕ := 6 + 2 * σ.H.length

/-- The place on a walk of length `l` at the clock `θ`: out until `m`, back from `m + 2`. -/
def idx (l m θ : ℕ) : ℕ := if θ ≤ m then min θ l else l - (θ - (m + 2))

/-- The walk of agent `i`. -/
def myw (d i : ℕ) (σ : Sg) (ob : Option Ob) : Wk :=
  if i = 4 then mkw σ
  else if i = e2 σ ∨ i = e3 σ then
    (if σ.g = 0 then σ.ou.r else full σ.ou.r (σ.ou.o d) ob)
  else []

/-- The next node is decided. -/
def nxt (d : ℕ) (σ : Sg) (H : List (Wk × ℕ)) (a : Option (ℕ × ℕ × Bool)) : Sg :=
  ⟨1, adv d σ.ou a, H, 0, 0⟩

/-- What the agents conclude from the reports of the pair. -/
def concl (d : ℕ) (σ : Sg) (o2 o3 : Option Ob) : Sg :=
  let r := σ.ou.r
  let o := σ.ou.o d
  if σ.g = 0 then
    match o2 with
    | none => σ
    | some b =>
      if (σ.s = 0 ∧ b.an = true) ∨ (0 < σ.s ∧ b.sm = true ∧ (σ.H.getD (σ.s - 1) ([], 0)).2 = o) then
        nxt d σ σ.H none
      else if σ.s < σ.H.length then { σ with s := σ.s + 1 } else { σ with g := 1, s := 0 }
  else match o2 with
    | none => nxt d σ (σ.H ++ [(r, o)]) none
    | some b =>
      if σ.g = 1 then
        if b.sm = true ∨ (σ.s = 0 ∧ b.an = true) then
          nxt d σ σ.H (some (b.b, b.dg, decide (σ.s = 0) && b.sm))
        else if σ.s < σ.H.length then { σ with s := σ.s + 1 } else { σ with g := 2, s := 0 }
      else match o3 with
        | none => nxt d σ (σ.H ++ [(r ++ [(o, b.b, b.dg)], σ.s)]) (some (b.b, b.dg, false))
        | some b3 =>
          if b3.an = true then nxt d σ σ.H none
          else if σ.s + 1 < b.dg then { σ with s := σ.s + 1 }
          else nxt d σ σ.H (some (b.b, b.dg, false))

/-- What agent `i` has seen after the clock `θ`. -/
def see (d i : ℕ) (σ : Sg) (θ : ℕ) (ob : Option Ob) (dg ent : ℕ) (pr : ℕ → Option Q) : Option Ob :=
  if (i = e2 σ ∨ i = e3 σ) ∧ θ = N0 σ then
    some ⟨if σ.g = 0 then 0 else ent, dg, isN (pr 4),
      if σ.g = 0 then any4 fun j => isX (σ.ou.o d) (pr j)
      else if σ.g = 1 then (any4 fun j => isA (pr j)) else false⟩
  else if i = e3 σ ∧ σ.g = 2 ∧ θ = N0 σ + 1 then
    ob.map fun o => { o with an := any4 fun j => isX ent (pr j) }
  else ob

/-- The rule of the second phase. -/
def rule2 (d i : ℕ) (σ : Sg) (θ : ℕ) (ob : Option Ob) (dg ent : ℕ) (pr : ℕ → Option Q) :
    Q × Option ℕ :=
  let ob' := see d i σ θ ob dg ent pr
  let W := myw d i σ ob'
  if θ = 2 * N0 σ + 2 then
    (.N (concl d σ (rep i ob' pr (e2 σ)) (rep i ob' pr (e3 σ))) 0 none, none)
  else (.N σ (θ + 1) ob',
    if i = e3 σ ∧ σ.g = 2 ∧ θ = N0 σ then some σ.s
    else if i = e3 σ ∧ σ.g = 2 ∧ θ = N0 σ + 1 then some ent
    else prt W (idx W.length (N0 σ) θ) (idx W.length (N0 σ) (θ + 1)))

/-- **The rule.** -/
def rule (d i : ℕ) (q : Q) (dg ent : ℕ) (pr : ℕ → Option Q) : Q × Option ℕ :=
  match q with
  | .J => (.J, none)
  | .X p => (.X p, none)
  | .K p => (.X p, some ent)
  | .N σ θ ob =>
    if θ = 0 ∧ dend dg σ.ou.r ≤ σ.ou.o d then
      (.N ⟨σ.ph, adv d σ.ou none, σ.H, 0, 0⟩ 0 none, none)
    else if σ.ph = 0 then rule1 d i σ θ ob dg ent pr else rule2 d i σ θ ob dg ent pr

/-- The state of the mate `j`. -/
noncomputable def prs (l : List (ℕ × ℕ)) (j : ℕ) : Option Q :=
  (l.find? fun x => x.1 == j).map fun x => (dec x.2).2

/-- The first state. -/
def sg0 : Sg := ⟨0, st0, [], 0, 0⟩

/-- **The protocol** for the degree bound `d`. -/
noncomputable def proto (d : ℕ) : Proto where
  init i := enc (i, .N sg0 0 none)
  say s := s
  act s v :=
    let z := rule d (dec s).1 (dec s).2 v.deg (v.entry.getD 0) (prs v.mates)
    (enc ((dec s).1, z.1), ⟨z.2, none, .keep⟩)

/-! ## The engine -/

variable {n D k : ℕ} {G : PortGraph (Fin n) D}

/-- The run of the protocol: no Byzantine agent, everybody starts at the home. -/
structure Ctx (E : Env n D k) (c0 : Config n k) (h : Fin n) (d : ℕ) : Prop where
  P : E.P = proto d
  B : E.B = ∅
  hl : NoLoops E.G
  hg : h ≠ E.g
  hd : ∀ v, E.G.degree v ≤ d
  d2 : 2 ≤ d
  hk : k = 3 * d + 3
  pos0 : ∀ i, c0.pos i = h
  al0 : ∀ i, c0.alive i = true
  st0 : ∀ i, c0.state i = enc (i.val, .N sg0 0 none)

section Engine

variable (E : Env n D k) (c0 : Config n k) (d : ℕ)

/-- The state of agent `i` in round `t`. -/
noncomputable def qq (t : ℕ) (i : Fin k) : Q := (dec ((E.run c0 t).state i)).2

/-- Alive. -/
def Al (t : ℕ) (i : Fin k) : Prop := (E.run c0 t).alive i = true

/-- The node of an agent. -/
def Ps (t : ℕ) (i : Fin k) : Fin n := (E.run c0 t).pos i

/-- The entry port of an agent. -/
def En (t : ℕ) (i : Fin k) : Option ℕ := (E.run c0 t).entry i

/-- The agent acts in round `t`. -/
def Up (t : ℕ) (i : Fin k) : Prop := E.up t (E.run c0 t) i = true

/-- The mates of an agent. -/
noncomputable def PR (t : ℕ) (i : Fin k) : ℕ → Option Q := prs (E.view t (E.run c0 t) i).mates

/-- What the rule gives. -/
noncomputable def Rl (t : ℕ) (i : Fin k) : Q × Option ℕ :=
  rule d i.val (qq E c0 t i) (E.G.degree (Ps E c0 t i)) ((En E c0 t i).getD 0) (PR E c0 t i)

/-- The hole is active in round `t` and is the node `v`. -/
def Hit (t : ℕ) (v : Fin n) : Prop := E.active t = true ∧ v = E.g

end Engine

variable {E : Env n D k} {c0 : Config n k} {h : Fin n} {d : ℕ}

/-- Under Ctx E c0 h d, agent i acts in round t (Up E c0 t i) exactly when it is alive at round t (Al E c0 t i) and the hole is not active at its current node (not Hit E t (Ps E c0 t i)). The context supplies E.B = empty, so no Byzantine agent is involved. -/
theorem up_iff (C : Ctx E c0 h d) {t : ℕ} {i : Fin k} :
    Up E c0 t i ↔ Al E c0 t i ∧ ¬ Hit E t (Ps E c0 t i) := by
  unfold Up Al Ps Env.up Hit
  rw [C.B]
  cases E.active t <;> simp

/-- Under Ctx E c0 h d, if the state of i at round t is the encoding enc (i.val, qq E c0 t i), then E.res t (E.run c0 t) i is the encoded first component of Rl E c0 d t i together with the second component of Rl E c0 d t i, no entry, and .keep. -/
theorem res_eq (C : Ctx E c0 h d) {t : ℕ} {i : Fin k}
    (hs : (E.run c0 t).state i = enc (i.val, qq E c0 t i)) :
    E.res t (E.run c0 t) i = (enc (i.val, (Rl E c0 d t i).1), ⟨(Rl E c0 d t i).2, none, .keep⟩) := by
  have h1 : (dec ((E.run c0 t).state i)).1 = i.val := by rw [hs, dec_enc]
  unfold Env.res
  rw [C.P]
  simp only [proto]
  rw [h1]
  rfl

/-- Under Ctx E c0 h d, for every round t and agent i, the state in E.run c0 t is enc (i.val, qq E c0 t i): the decoded second component of the state is qq E c0 t i, and the decoded first component is i.val. -/
theorem state_eq (C : Ctx E c0 h d) : ∀ t i, (E.run c0 t).state i = enc (i.val, qq E c0 t i) := by
  intro t
  induction t with
  | zero => intro i; unfold qq; rw [show (E.run c0 0).state i = _ from C.st0 i, dec_enc]
  | succ t ih =>
    intro i
    have h1 : (E.run c0 (t + 1)).state i = if E.honestUp t (E.run c0 t) i = true then
      (E.res t (E.run c0 t) i).1 else (E.run c0 t).state i := rfl
    unfold qq
    rw [h1]
    split_ifs
    · rw [res_eq C (ih i), dec_enc]
    · rw [ih i, dec_enc]

/-- Under Ctx E c0 h d, if Up E c0 t i holds, then in round t + 1 agent i has state (Rl E c0 d t i).1, position and entry port given by moveTo E.G (Ps E c0 t i) (En E c0 t i) (Rl E c0 d t i).2, and is alive exactly when the hole is not active at its new position (not Hit E t (Ps E c0 (t + 1) i)). -/
theorem step_up (C : Ctx E c0 h d) {t : ℕ} {i : Fin k} (u : Up E c0 t i) :
    qq E c0 (t + 1) i = (Rl E c0 d t i).1 ∧
    Ps E c0 (t + 1) i = (moveTo E.G (Ps E c0 t i) (En E c0 t i) (Rl E c0 d t i).2).1 ∧
    En E c0 (t + 1) i = (moveTo E.G (Ps E c0 t i) (En E c0 t i) (Rl E c0 d t i).2).2 ∧
    (Al E c0 (t + 1) i ↔ ¬ Hit E t (Ps E c0 (t + 1) i)) := by
  have hr := res_eq C (state_eq C t i)
  have u' : E.up t (E.run c0 t) i = true := u
  have hB : i ∉ E.B := by rw [C.B]; simp
  have hd : E.dest t (E.run c0 t) i =
      moveTo E.G (Ps E c0 t i) (En E c0 t i) (Rl E c0 d t i).2 := by
    unfold Env.dest
    rw [ite_eq_right hB, hr]
    rfl
  have h1 : (E.run c0 (t + 1)).state i = enc (i.val, (Rl E c0 d t i).1) := by
    show (if E.honestUp t (E.run c0 t) i = true then
      (E.res t (E.run c0 t) i).1 else (E.run c0 t).state i) = _
    rw [ite_eq_left (by simp [Env.honestUp, u', hB]), hr]
  have h2 : Ps E c0 (t + 1) i = (E.dest t (E.run c0 t) i).1 := by
    show (if E.up t (E.run c0 t) i = true then _ else _) = _
    rw [ite_eq_left u']
  have h3 : En E c0 (t + 1) i = (E.dest t (E.run c0 t) i).2 := by
    show (if E.up t (E.run c0 t) i = true then _ else _) = _
    rw [ite_eq_left u']
  refine ⟨by unfold qq; rw [h1, dec_enc], by rw [h2, hd], by rw [h3, hd], ?_⟩
  rw [h2]
  show (E.up t (E.run c0 t) i &&
    (decide (i ∈ E.B) || !E.active t || decide ((E.dest t (E.run c0 t) i).1 ≠ E.g))) = true ↔ _
  rw [u']
  unfold Hit
  cases E.active t <;> simp [hB]

/-- If not Up E c0 t i, then agent i keeps the same qq in round t + 1 as in round t, and not Al E c0 (t + 1) i: a non-acting agent is not alive in the next round. -/
theorem step_dn {t : ℕ} {i : Fin k} (u : ¬ Up E c0 t i) :
    qq E c0 (t + 1) i = qq E c0 t i ∧ ¬ Al E c0 (t + 1) i := by
  have u' : E.up t (E.run c0 t) i = false := by simpa [Up] using u
  constructor
  · unfold qq
    have : (E.run c0 (t + 1)).state i = (E.run c0 t).state i := by
      show (if E.honestUp t (E.run c0 t) i = true then _ else _) = _
      rw [ite_eq_right (by simp [Env.honestUp, u'])]
    rw [this]
  · show ¬ (E.up t (E.run c0 t) i && _) = true
    simp [u']

/-- Under Ctx E c0 h d, a pair x : Nat x Nat belongs to (E.view t (E.run c0 t) i).mates exactly when x = (j.val, (E.run c0 t).state j) for some agent j different from i that acts in round t (Up E c0 t j) and is at the same node as i (Ps E c0 t j = Ps E c0 t i). -/
theorem mem_mates (C : Ctx E c0 h d) {t : ℕ} {i : Fin k} {x : ℕ × ℕ} :
    x ∈ (E.view t (E.run c0 t) i).mates ↔ ∃ j : Fin k, j ≠ i ∧ Up E c0 t j ∧
      Ps E c0 t j = Ps E c0 t i ∧ x = (j.val, (E.run c0 t).state j) := by
  have hsay : ∀ j, E.sayOf t (E.run c0 t) j i = some ((E.run c0 t).state j) := by
    intro j
    unfold Env.sayOf
    rw [C.B, C.P]
    simp [proto]
  show x ∈ (List.finRange k).filterMap _ ↔ _
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨j, -, hj⟩
    split_ifs at hj with hc
    rw [hsay] at hj
    exact ⟨j, hc.1, hc.2.1, hc.2.2, by simpa using hj.symm⟩
  · rintro ⟨j, h1, h2, h3, rfl⟩
    refine ⟨j, List.mem_finRange j, ?_⟩
    rw [ite_eq_left ⟨h1, h2, h3⟩, hsay]
    rfl

/-- Under Ctx E c0 h d, PR E c0 t i j = some q exactly when some agent j' : Fin k has j'.val = j, is different from i, acts in round t (Up E c0 t j'), is at the same node as i (Ps E c0 t j' = Ps E c0 t i), and q = qq E c0 t j'. -/
theorem PR_iff (C : Ctx E c0 h d) {t : ℕ} {i : Fin k} {j : ℕ} {q : Q} :
    PR E c0 t i j = some q ↔ ∃ j' : Fin k, j'.val = j ∧ j' ≠ i ∧ Up E c0 t j' ∧
      Ps E c0 t j' = Ps E c0 t i ∧ q = qq E c0 t j' := by
  unfold PR prs
  cases hf : (E.view t (E.run c0 t) i).mates.find? (fun x => x.1 == j) with
  | none =>
    rw [List.find?_eq_none] at hf
    constructor
    · intro h; simp at h
    · rintro ⟨j', rfl, h1, h2, h3, -⟩
      exact absurd (by simp) (hf _ ((mem_mates C).2 ⟨j', h1, h2, h3, rfl⟩))
  | some x =>
    have h1 := List.mem_of_find?_eq_some hf
    have h2 := List.find?_some hf
    obtain ⟨j', a1, a2, a3, rfl⟩ := (mem_mates C).1 h1
    have h2 : j'.val = j := by simpa using h2
    simp only [Option.map_some, Option.some.injEq]
    constructor
    · rintro rfl
      exact ⟨j', h2, a1, a2, a3, rfl⟩
    · rintro ⟨j'', b1, -, -, -, rfl⟩
      obtain rfl : j' = j'' := Fin.ext (h2.trans b1.symm)
      rfl

/-- If the acting agent `i` is not alone with `j`, it sees `j` exactly if `j` is alive at its node. -/
theorem PR_mate (C : Ctx E c0 h d) {t : ℕ} {i j : Fin k} (hij : j ≠ i) (u : Up E c0 t i) (f : Option Q → Bool)
    (hf : f none = false) :
    f (PR E c0 t i j.val) = true ↔ Al E c0 t j ∧ Ps E c0 t j = Ps E c0 t i ∧
      f (some (qq E c0 t j)) = true := by
  have hu := (up_iff C).1 u
  constructor
  · intro h1
    cases hq : PR E c0 t i j.val with
    | none => rw [hq, hf] at h1; simp at h1
    | some q =>
      obtain ⟨j', a1, -, a3, a4, rfl⟩ := (PR_iff C).1 hq
      obtain rfl : j' = j := Fin.ext a1
      rw [hq] at h1
      exact ⟨((up_iff C).1 a3).1, a4, h1⟩
  · rintro ⟨h1, h3, h2⟩
    have uj : Up E c0 t j := (up_iff C).2 ⟨h1, by rw [h3]; exact hu.2⟩
    rw [(PR_iff C).2 ⟨j, rfl, hij, uj, h3, rfl⟩]
    exact h2

/-- If agent i is alive in round t + 1 (Al E c0 (t + 1) i), then it acted in round t (Up E c0 t i). -/
theorem al_up {t : ℕ} {i : Fin k} (h : Al E c0 (t + 1) i) : Up E c0 t i := by
  by_contra u; exact (step_dn u).2 h

end

section

variable {n D k : ℕ} {G : PortGraph (Fin n) D} {h : Fin n} {d : ℕ}

/-! ## Walks -/

/-- The end of a walk. -/
def nd (G : PortGraph (Fin n) D) (v : Fin n) : Wk → Fin n
  | [] => v
  | e :: r => nd G (nb G v e.1) r

/-- The records of a walk are right, and its nodes after the first are in `ok`. -/
def Wok (G : PortGraph (Fin n) D) (ok : Fin n → Prop) (v : Fin n) : Wk → Prop
  | [] => True
  | e :: r => e.1 < G.degree v ∧ ok (nb G v e.1) ∧ e.2.1 = rv G v e.1 ∧
      e.2.2 = G.degree (nb G v e.1) ∧ Wok G ok (nb G v e.1) r

/-- The node after `m` steps. -/
def xn (G : PortGraph (Fin n) D) (v : Fin n) (r : Wk) (m : ℕ) : Fin n := nd G v (r.take m)

/-- The end of the concatenated walk r ++ s starting at v is obtained by first following r from v and then following s from nd G v r. -/
theorem nd_append (v : Fin n) (r s : Wk) : nd G v (r ++ s) = nd G (nd G v r) s := by
  induction r generalizing v with
  | nil => rfl
  | cons e r ih => exact ih _

/-- A concatenated walk r ++ s starting at v is well-formed for ok exactly when r is well-formed for ok starting at v and s is well-formed for ok starting at nd G v r. -/
theorem wok_append {ok : Fin n → Prop} {v : Fin n} {r s : Wk} :
    Wok G ok v (r ++ s) ↔ Wok G ok v r ∧ Wok G ok (nd G v r) s := by
  induction r generalizing v with
  | nil => simp [Wok, nd]
  | cons e r ih => simp only [List.cons_append, Wok, nd, ih]; tauto

/-- Taking 0 steps of the walk r starting at v gives v itself. -/
theorem xn_zero (v : Fin n) (r : Wk) : xn G v r 0 = v := by simp [xn, nd]

/-- If r.length is at most m, then taking m steps of the walk r starting at v gives the same node as the end of the whole walk, nd G v r. -/
theorem xn_top (v : Fin n) (r : Wk) {m : ℕ} (hm : r.length ≤ m) : xn G v r m = nd G v r := by
  unfold xn; rw [List.take_of_length_le hm]

/-- Taking `m` steps of the concatenated walk `r ++ s` starting at `v` depends only on `r` when `m ≤ r.length`: both `xn G v (r ++ s) m` and `xn G v r m` are the node reached by `r.take m`, since `m` steps do not reach into `s`. -/
theorem xn_append (v : Fin n) (r s : Wk) {m : ℕ} (hm : m ≤ r.length) :
    xn G v (r ++ s) m = xn G v r m := by
  unfold xn; rw [List.take_append_of_le_length hm]

/-- If the start `v` satisfies `ok` and the walk `r` is well-formed for `ok` from `v` (`Wok G ok v r`), then every prefix node `xn G v r m` satisfies `ok`, for every `m`. -/
theorem xn_ok {ok : Fin n → Prop} {v : Fin n} (hv : ok v) : ∀ {r : Wk}, Wok G ok v r → ∀ m,
    ok (xn G v r m) := by
  intro r
  induction r generalizing v with
  | nil => intro _ m; simpa [xn, nd] using hv
  | cons e r ih =>
    intro hr m
    cases m with
    | zero => rw [xn_zero]; exact hv
    | succ m => exact ih hr.2.1 hr.2.2.2.2 m

/-- Well-formedness is monotone in the predicate: if `ok v` implies `ok' v` for every `v`, then `Wok G ok v r` implies `Wok G ok' v r`, with the same start `v` and walk `r`. -/
theorem wok_mono {ok ok' : Fin n → Prop} (hm : ∀ v, ok v → ok' v) {v : Fin n} {r : Wk} :
    Wok G ok v r → Wok G ok' v r := by
  induction r generalizing v with
  | nil => exact id
  | cons e r ih => exact fun h => ⟨h.1, hm _ h.2.1, h.2.2.1, h.2.2.2.1, ih h.2.2.2.2⟩

/-- One step of a walk. -/
theorem xn_step {ok : Fin n → Prop} {v : Fin n} {r : Wk} (hr : Wok G ok v r) {m : ℕ}
    (hm : m < r.length) : (r.getD m (0, 0, 0)).1 < G.degree (xn G v r m) ∧
      nb G (xn G v r m) (r.getD m (0, 0, 0)).1 = xn G v r (m + 1) ∧
      (r.getD m (0, 0, 0)).2.1 = rv G (xn G v r m) (r.getD m (0, 0, 0)).1 := by
  induction r generalizing v m with
  | nil => simp at hm
  | cons e r ih =>
    cases m with
    | zero =>
      rw [xn_zero]
      exact ⟨hr.1, by simp [xn, nd], hr.2.2.1⟩
    | succ m =>
      exact ih hr.2.2.2.2 (m := m) (by simpa using hm)

/-- For a well-formed walk `r` from `v` (`Wok G ok v r`), `dend (G.degree v) r` — the degree recorded in the last entry of `r`, or `G.degree v` when `r` is empty — equals the degree of the end node `nd G v r`. -/
theorem dend_eq {ok : Fin n → Prop} {v : Fin n} {r : Wk} (hr : Wok G ok v r) :
    dend (G.degree v) r = G.degree (nd G v r) := by
  rcases List.eq_nil_or_concat r with rfl | ⟨r, e, rfl⟩
  · rfl
  · rw [List.concat_eq_append] at hr ⊢
    rw [wok_append] at hr
    simp only [dend, List.getLast?_append, List.getLast?_singleton, nd_append]
    exact hr.2.2.2.2.1

/-! ## The lists of ports -/

/-- `dig d L x` is a list of exactly `L` ports, for every base `d` and index `x`; the length does not depend on `d` or `x`. -/
theorem dig_length (d L x : ℕ) : (dig d L x).length = L := by
  induction L generalizing x with
  | zero => rfl
  | succ L ih => simp [dig, ih]

/-- `dig d` is surjective onto lists of ports below `d`: every list `l` with every entry `o ∈ l` satisfying `o < d` is `dig d l.length x` for some `x < d ^ l.length`. -/
theorem dig_surj : ∀ l : List ℕ, (∀ o ∈ l, o < d) → ∃ x < d ^ l.length, dig d l.length x = l
  | [], _ => ⟨0, by simp, rfl⟩
  | o :: l, h => by
    obtain ⟨x, h1, h2⟩ := dig_surj l fun a ha => h a (List.mem_cons_of_mem _ ha)
    have ho : o < d := h o List.mem_cons_self
    refine ⟨o + d * x, ?_, ?_⟩
    · rw [List.length_cons, pow_succ]
      have : d * (x + 1) ≤ d * d ^ l.length := Nat.mul_le_mul_left _ h1
      nlinarith
    · rw [List.length_cons, dig, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ho,
        Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt ho, Nat.zero_add, h2]

/-- Follow the ports `l` from `v`, through nodes in `ok`. -/
noncomputable def go (G : PortGraph (Fin n) D) (ok : Fin n → Prop) (v : Fin n) : List ℕ → Option (Fin n)
  | [] => some v
  | o :: l => by
    classical
    exact if o < G.degree v ∧ ok (nb G v o) then go G ok (nb G v o) l else none

variable {ok : Fin n → Prop}

/-- Following `o :: l` from `v` to `w` succeeds exactly when the first port `o` is below `G.degree v`, the neighbour `nb G v o` satisfies `ok`, and the rest `l` follows from `nb G v o` to `w`. -/
theorem go_cons {v w : Fin n} {o : ℕ} {l : List ℕ} : go G ok v (o :: l) = some w ↔
    o < G.degree v ∧ ok (nb G v o) ∧ go G ok (nb G v o) l = some w := by
  rw [go]
  split_ifs with h1
  · exact ⟨fun h => ⟨h1.1, h1.2, h⟩, fun h => h.2.2⟩
  · exact ⟨fun h => by simp at h, fun h => absurd ⟨h.1, h.2.1⟩ h1⟩

/-- Following the concatenated list `l ++ m` from `v` to `w` succeeds exactly when some intermediate node `u` is reached by `l` from `v` and then `m` is followed from `u` to `w`. -/
theorem go_append {v w : Fin n} {l m : List ℕ} : go G ok v (l ++ m) = some w ↔
    ∃ u, go G ok v l = some u ∧ go G ok u m = some w := by
  induction l generalizing v with
  | nil => simp [go]
  | cons o l ih =>
    rw [List.cons_append, go_cons]
    constructor
    · rintro ⟨h1, h2, h3⟩
      obtain ⟨u, h4, h5⟩ := ih.1 h3
      exact ⟨u, go_cons.2 ⟨h1, h2, h4⟩, h5⟩
    · rintro ⟨u, h4, h5⟩
      obtain ⟨h1, h2, h3⟩ := go_cons.1 h4
      exact ⟨h1, h2, ih.2 ⟨u, h3, h5⟩⟩

/-- Following the single-port list `[o]` from `v` to `w` succeeds exactly when `o < G.degree v`, `ok (nb G v o)` holds, and `nb G v o = w`. -/
theorem go_one {v w : Fin n} {o : ℕ} : go G ok v [o] = some w ↔
    o < G.degree v ∧ ok (nb G v o) ∧ nb G v o = w := by
  rw [go_cons]; simp [go]

/-- If the start `v` satisfies `ok` and `l` is followed successfully from `v` to `w` (`go G ok v l = some w`), then the end `w` also satisfies `ok`. -/
theorem go_ok {v w : Fin n} {l : List ℕ} (hv : ok v) (hg : go G ok v l = some w) : ok w := by
  induction l generalizing v with
  | nil => simp [go] at hg; exact hg ▸ hv
  | cons o l ih => obtain ⟨-, h2, h3⟩ := go_cons.1 hg; exact ih h2 h3

/-- If every degree is bounded by `d` and `l` is followed successfully from `v` to `w` (`go G ok v l = some w`), then every port `o ∈ l` is below `d`. -/
theorem go_lt (hd : ∀ v, G.degree v ≤ d) {v w : Fin n} {l : List ℕ} (hg : go G ok v l = some w) :
    ∀ o ∈ l, o < d := by
  induction l generalizing v with
  | nil => simp
  | cons o l ih =>
    obtain ⟨h1, -, h3⟩ := go_cons.1 hg
    intro a ha
    rcases List.mem_cons.1 ha with rfl | ha
    · exact lt_of_lt_of_le h1 (hd _)
    · exact ih h3 a ha

/-- If `ok v` holds and `o < G.degree v`, then the reverse port `rv G v o` takes the walk from `nb G v o` back to `v` in one step. -/
theorem go_back {v : Fin n} {o : ℕ} (hv : ok v) (ho : o < G.degree v) :
    go G ok (nb G v o) [rv G v o] = some v :=
  go_one.2 ⟨rv_lt ho, by rw [nb_rv ho]; exact hv, nb_rv ho⟩

theorem go_rev {v w : Fin n} {l : List ℕ} (hv : ok v) (hg : go G ok v l = some w) :
    ∃ l', l'.length = l.length ∧ go G ok w l' = some v := by
  induction l generalizing v with
  | nil => simp [go] at hg; exact ⟨[], rfl, by simp [go, hg]⟩
  | cons o l ih =>
    obtain ⟨h1, h2, h3⟩ := go_cons.1 hg
    obtain ⟨l', h4, h5⟩ := ih h2 h3
    exact ⟨l' ++ [rv G v o], by simp [h4], go_append.2 ⟨_, h5, go_back hv h1⟩⟩

/-- A node can be reached in fewer than `n` steps. -/
theorem go_short {v w : Fin n} : ∀ (m : ℕ) (l : List ℕ), l.length = m → go G ok v l = some w →
    ∃ l', l'.length < n ∧ go G ok v l' = some w := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro l hl hg
    by_cases hn : l.length < n
    · exact ⟨l, hn, hg⟩
    have hpre : ∀ i : Fin (l.length + 1), ∃ u, go G ok v (l.take i) = some u ∧
        go G ok u (l.drop i) = some w := fun i => go_append.1 (by rw [List.take_append_drop]; exact hg)
    choose f hf using hpre
    obtain ⟨i, j, hij, hfe⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp; omega)
    wlog hlt : i < j generalizing i j
    · exact this j i hij.symm hfe.symm (lt_of_le_of_ne (not_lt.1 hlt) hij.symm)
    refine ih (l.take i ++ l.drop j).length ?_ _ rfl (go_append.2 ⟨f i, (hf i).1, by rw [hfe]; exact (hf j).2⟩)
    have := i.isLt; have := j.isLt
    simp only [List.length_append, List.length_take, List.length_drop]
    have : i.val < j.val := hlt
    omega

/-- From `v` the home is less than `L` steps away. -/
def Nr (G : PortGraph (Fin n) D) (ok : Fin n → Prop) (h : Fin n) (L : ℕ) (v : Fin n) : Prop :=
  ∃ l, l.length < L ∧ go G ok v l = some h

/-- `v` is reached from the home through nodes in `ok`. -/
def Rc (G : PortGraph (Fin n) D) (ok : Fin n → Prop) (h v : Fin n) : Prop := ∃ l, go G ok h l = some v

theorem nr_all (hh : ok h) {v : Fin n} (hv : Rc G ok h v) : Nr G ok h n v := by
  obtain ⟨l, hl⟩ := hv
  obtain ⟨l', h1⟩ := go_rev hh hl
  exact go_short _ _ rfl h1.2

theorem go_wok {v : Fin n} {r : Wk} (hr : Wok G ok v r) :
    go G ok v (r.map Prod.fst) = some (nd G v r) := by
  induction r generalizing v with
  | nil => rfl
  | cons e r ih => exact go_cons.2 ⟨hr.1, hr.2.1, ih hr.2.2.2.2⟩

theorem wok_take {v : Fin n} {r : Wk} (hr : Wok G ok v r) (m : ℕ) : Wok G ok v (r.take m) := by
  have := hr
  rw [← List.take_append_drop m r, wok_append] at this
  exact this.1

/-! ## One step of the enumeration -/

/-- The next step stays in `ok`. -/
def Opn (G : PortGraph (Fin n) D) (ok : Fin n → Prop) (h : Fin n) (d : ℕ) (u : Ou) : Prop :=
  u.o d < G.degree (nd G h u.r) ∧ ok (nb G (nd G h u.r) (u.o d))

/-- The next node. -/
def tgt (G : PortGraph (Fin n) D) (h : Fin n) (d : ℕ) (u : Ou) : Fin n := nb G (nd G h u.r) (u.o d)

/-- The record of the next node. -/
def rec (G : PortGraph (Fin n) D) (h : Fin n) (d : ℕ) (u : Ou) : ℕ × ℕ × Bool :=
  (rv G (nd G h u.r) (u.o d), G.degree (tgt G h d u), decide (tgt G h d u = h))

/-- The enumeration on the graph. -/
noncomputable def nx (G : PortGraph (Fin n) D) (ok : Fin n → Prop) (h : Fin n) (d : ℕ) (u : Ou) : Ou := by
  classical
  exact if Opn G ok h d u then adv d u (some (rec G h d u)) else adv d u none

/-- The invariant of the enumeration; `V`: the nodes visited since its start. -/
structure Inv (G : PortGraph (Fin n) D) (ok : Fin n → Prop) (h : Fin n) (d : ℕ) (V : Fin n → Prop)
    (u : Ou) : Prop where
  L1 : 1 ≤ u.L
  Ln : u.L ≤ n
  hx : u.x < d ^ u.L
  hy : u.y < d ^ (u.L - 1)
  hr : u.r.length < 2 * u.L - 1
  W : Wok G ok h u.r
  pre : u.r.map Prod.fst = (ports d u).take u.r.length
  Ir : ∀ t, u.L ≤ t → t ≤ u.r.length → xn G h u.r t ≠ h
  Ix : ∀ x' < u.x, ∀ v, go G ok h (dig d u.L x') = some v → Nr G ok h u.L v
  Iy : 0 < u.y → ∃ v, go G ok h (dig d u.L u.x) = some v ∧ ∀ y' < u.y, ∀ m ≤ u.L - 1,
    go G ok v ((dig d (u.L - 1) y').take m) ≠ some h
  Vx : ∀ x' < u.x, ∀ t v, go G ok h ((dig d u.L x').take t) = some v → V v
  Vy : 0 < u.y → ∀ t v, go G ok h ((dig d u.L u.x).take t) = some v → V v
  Vr : ∀ t, V (xn G h u.r t)

theorem inv_st0 (hd : 1 ≤ d) (hn : 1 ≤ n) {V : Fin n → Prop} (hV : V h) : Inv G ok h d V st0 where
  L1 := le_refl _
  Ln := hn
  hx := by simp [st0]; omega
  hy := by simp [st0]
  hr := by simp [st0]
  W := trivial
  pre := by simp [st0]
  Ir t h1 h2 := by simp [st0] at h1 h2; omega
  Ix x' h' := absurd h' (by simp [st0])
  Iy h' := absurd h' (by simp [st0])
  Vx x' h' := absurd h' (by simp [st0])
  Vy h' := absurd h' (by simp [st0])
  Vr t := by simpa [st0, xn, nd] using hV

/-- The enumeration went on. -/
def Lt (n d : ℕ) (a b : Ou) : Prop :=
  (a.L = b.L + 1 ∧ a.L ≤ n) ∨ (a.L = b.L ∧ a.x = b.x + 1 ∧ b.x < d ^ b.L) ∨
    (a.L = b.L ∧ a.x = b.x ∧ a.y = b.y + 1 ∧ b.y < d ^ (b.L - 1)) ∨
    (a.L = b.L ∧ a.x = b.x ∧ a.y = b.y ∧ a.r.length = b.r.length + 1 ∧ b.r.length < 2 * b.L)

theorem ports_take {u : Ou} {t : ℕ} (ht : t ≤ u.L) : (ports d u).take t = (dig d u.L u.x).take t := by
  unfold ports; rw [List.take_append_of_le_length (by rw [dig_length]; exact ht)]

theorem ports_take' {u : Ou} (m : ℕ) : (ports d u).take (u.L + m) =
    dig d u.L u.x ++ (dig d (u.L - 1) u.y).take m := by
  have := List.take_length_add_append (l₁ := dig d u.L u.x) (l₂ := dig d (u.L - 1) u.y) (i := m)
  rw [dig_length] at this
  exact this

/-- The walk away is done: the next one, or the start again. -/
theorem to_nextx (hd : ∀ v, G.degree v ≤ d) (hh : ok h) {V V' : Fin n → Prop} {u : Ou}
    (I : Inv G ok h d V u) (hV : ∀ v, V v → V' v)
    (h1 : ∀ v, go G ok h (dig d u.L u.x) = some v → Nr G ok h u.L v)
    (h2 : ∀ t v, go G ok h ((dig d u.L u.x).take t) = some v → V' v) :
    (nextx d u = st0 ∧ ∀ v, Rc G ok h v → V' v) ∨ (Inv G ok h d V' (nextx d u) ∧ Lt n d (nextx d u) u) := by
  have hx : ∀ x' < u.x + 1, ∀ v, go G ok h (dig d u.L x') = some v → Nr G ok h u.L v := by
    intro x' hx' v hv
    rcases Nat.lt_succ_iff_lt_or_eq.1 hx' with h' | rfl
    · exact I.Ix x' h' v hv
    · exact h1 v hv
  have hx2 : ∀ x' < u.x + 1, ∀ t v, go G ok h ((dig d u.L x').take t) = some v → V' v := by
    intro x' hx' t v hv
    rcases Nat.lt_succ_iff_lt_or_eq.1 hx' with h' | rfl
    · exact hV _ (I.Vx x' h' t v hv)
    · exact h2 t v hv
  have hVh : V' h := hV _ (by simpa [xn_zero] using I.Vr 0)
  have L1 := I.L1
  unfold nextx
  split_ifs with hc
  · right
    refine ⟨?_, .inr (.inl ⟨rfl, rfl, I.hx⟩)⟩
    exact
      { L1 := I.L1, Ln := I.Ln, hx := hc, hy := Nat.pos_of_ne_zero (by
          have := I.hy; intro h0; simp only at h0; omega), hr := by simp; omega
        W := trivial, pre := by simp
        Ir := fun t h3 h4 => by simp at h3 h4; omega
        Ix := hx, Iy := fun h' => absurd h' (by simp), Vx := hx2
        Vy := fun h' => absurd h' (by simp), Vr := fun t => by simpa [xn, nd] using hVh }
  · left
    have hxe : d ^ u.L = u.x + 1 := by have := I.hx; omega
    refine ⟨rfl, ?_⟩
    have hnr : ∀ l : List ℕ, ∀ v, go G ok h l = some v → Nr G ok h u.L v := by
      intro l
      induction l using List.reverseRecOn with
      | nil => intro v hv; exact ⟨[], by simp only [List.length_nil]; omega, by simp [go] at hv ⊢; exact hv.symm⟩
      | append_singleton l o ih =>
        intro v hv
        obtain ⟨w, h3, h4⟩ := go_append.1 hv
        obtain ⟨h5, h6, rfl⟩ := go_one.1 h4
        have hw := go_ok hh h3
        obtain ⟨l1, h7, h8⟩ := ih w h3
        by_cases h9 : l1.length + 1 < u.L
        · exact ⟨[rv G w o] ++ l1, by simp; omega, go_append.2 ⟨w, go_back hw h5, h8⟩⟩
        · obtain ⟨l2, h10, h11⟩ := go_rev hw h8
          have h12 := go_append.2 ⟨w, h11, h4⟩
          obtain ⟨x', h13, h14⟩ := dig_surj _ (go_lt hd h12)
          have h15 : (l2 ++ [o]).length = u.L := by simp; omega
          rw [h15] at h13 h14
          exact hx x' (by omega) _ (by rw [h14]; exact h12)
    have hext : ∀ m v, ok v → (∃ o, o < G.degree v ∧ ok (nb G v o)) →
        ∃ l w, l.length = m ∧ go G ok v l = some w := by
      intro m
      induction m with
      | zero => intro v _ _; exact ⟨[], v, rfl, rfl⟩
      | succ m ih =>
        rintro v hv ⟨o, ho, hok⟩
        obtain ⟨l, w, h3, h4⟩ := ih (nb G v o) hok ⟨rv G v o, rv_lt ho, by rw [nb_rv ho]; exact hv⟩
        exact ⟨o :: l, w, by simp [h3], go_cons.2 ⟨ho, hok, h4⟩⟩
    rintro v ⟨l, hl⟩
    obtain ⟨l1, h3, h4⟩ := hnr l v hl
    have hv := go_ok hh hl
    obtain ⟨l2, h5, h6⟩ := go_rev hv h4
    by_cases hvh : v = h
    · rw [hvh]; exact hVh
    have hne : ∃ o, o < G.degree v ∧ ok (nb G v o) := by
      cases l1 with
      | nil => simp [go] at h4; exact absurd h4 hvh
      | cons o l1 => obtain ⟨h7, h8, -⟩ := go_cons.1 h4; exact ⟨o, h7, h8⟩
    obtain ⟨l3, w, h7, h8⟩ := hext (u.L - l2.length) v hv hne
    have h12 := go_append.2 ⟨v, h6, h8⟩
    obtain ⟨x', h13, h14⟩ := dig_surj _ (go_lt hd h12)
    have h15 : (l2 ++ l3).length = u.L := by simp; omega
    rw [h15] at h13 h14
    exact hx2 x' (by omega) l2.length v (by rw [h14, List.take_left]; exact h6)

/-- The walk back is done: the next one, or the next level. -/
theorem to_nexty (hd : ∀ v, G.degree v ≤ d) (hd1 : 1 ≤ d) (hh : ok h) {V V' : Fin n → Prop} {u : Ou}
    (I : Inv G ok h d V u) (hV : ∀ v, V v → V' v) {v : Fin n}
    (h1 : go G ok h (dig d u.L u.x) = some v)
    (h3 : ∀ m ≤ u.L - 1, go G ok v ((dig d (u.L - 1) u.y).take m) ≠ some h)
    (h2 : ∀ t v, go G ok h ((dig d u.L u.x).take t) = some v → V' v) :
    Inv G ok h d V' (nexty d u) ∧ Lt n d (nexty d u) u := by
  have hy : ∀ y' < u.y + 1, ∀ m ≤ u.L - 1, go G ok v ((dig d (u.L - 1) y').take m) ≠ some h := by
    intro y' hy' m hm
    rcases Nat.lt_succ_iff_lt_or_eq.1 hy' with h' | rfl
    · obtain ⟨v', h4, h5⟩ := I.Iy (by omega)
      rw [h1] at h4
      obtain rfl := Option.some.inj h4
      exact h5 y' h' m hm
    · exact h3 m hm
  have hVh : V' h := hV _ (by simpa [xn_zero] using I.Vr 0)
  have L1 := I.L1
  unfold nexty
  split_ifs with hc
  · refine ⟨?_, .inr (.inr (.inl ⟨rfl, rfl, rfl, I.hy⟩))⟩
    exact
      { L1 := I.L1, Ln := I.Ln, hx := I.hx, hy := hc, hr := by simp; omega
        W := trivial, pre := by simp
        Ir := fun t h3 h4 => by simp at h3 h4; omega
        Ix := I.Ix, Iy := fun _ => ⟨v, h1, hy⟩, Vx := fun x' hx' t v hv => hV _ (I.Vx x' hx' t v hv)
        Vy := fun _ => h2, Vr := fun t => by simpa [xn, nd] using hVh }
  · have hye : d ^ (u.L - 1) = u.y + 1 := by have := I.hy; omega
    have hfar : ¬ Nr G ok h u.L v := by
      rintro ⟨l, h4, h5⟩
      have h6 : ∀ o ∈ l ++ List.replicate (u.L - 1 - l.length) 0, o < d := by
        intro o ho
        rcases List.mem_append.1 ho with ho | ho
        · exact go_lt hd h5 o ho
        · rw [List.eq_of_mem_replicate ho]; omega
      obtain ⟨y', h7, h8⟩ := dig_surj _ h6
      have h9 : (l ++ List.replicate (u.L - 1 - l.length) 0).length = u.L - 1 := by simp; omega
      rw [h9] at h7 h8
      exact hy y' (by omega) l.length (by omega) (by rw [h8, List.take_left]; exact h5)
    have hLn : u.L + 1 ≤ n := by
      by_contra hcon
      obtain ⟨l, h4, h5⟩ := nr_all hh ⟨_, h1⟩
      exact hfar ⟨l, by omega, h5⟩
    refine ⟨?_, .inl ⟨rfl, hLn⟩⟩
    exact
      { L1 := by simp, Ln := hLn, hx := Nat.pow_pos (by omega), hy := Nat.pow_pos (by omega)
        hr := by simp; omega
        W := trivial, pre := by simp
        Ir := fun t h3 h4 => by simp at h3 h4; omega
        Ix := fun x' h' => absurd h' (by simp), Iy := fun h' => absurd h' (by simp)
        Vx := fun x' h' => absurd h' (by simp)
        Vy := fun h' => absurd h' (by simp), Vr := fun t => by simpa [xn, nd] using hVh }

/-- The nodes visited after one more step. -/
def Vis (G : PortGraph (Fin n) D) (ok : Fin n → Prop) (h : Fin n) (d : ℕ) (V : Fin n → Prop) (u : Ou)
    (v : Fin n) : Prop := V v ∨ (Opn G ok h d u ∧ v = tgt G h d u)

theorem map_take_fst (r : Wk) (t : ℕ) : (r.take t).map Prod.fst = (r.map Prod.fst).take t := by
  rw [List.map_take]

theorem ports_length {u : Ou} (h1 : 1 ≤ u.L) : (ports d u).length = 2 * u.L - 1 := by
  unfold ports; rw [List.length_append, dig_length, dig_length]; omega

/-- **One step of the enumeration.** -/
theorem nx_step (hd : ∀ v, G.degree v ≤ d) (hd1 : 1 ≤ d) (hh : ok h) {V : Fin n → Prop} {u : Ou}
    (I : Inv G ok h d V u) :
    (nx G ok h d u = st0 ∧ ∀ v, Rc G ok h v → Vis G ok h d V u v) ∨
      (Inv G ok h d (Vis G ok h d V u) (nx G ok h d u) ∧ Lt n d (nx G ok h d u) u) := by
  have hV : ∀ v, V v → Vis G ok h d V u v := fun v => .inl
  have L1 := I.L1
  have hr := I.hr
  have hpl := ports_length (d := d) L1
  -- the walk so far follows the ports
  have hgo : ∀ t ≤ u.r.length, go G ok h ((ports d u).take t) = some (xn G h u.r t) := by
    intro t ht
    have := go_wok (wok_take I.W t)
    rw [map_take_fst, I.pre, List.take_take, min_eq_left ht] at this
    exact this
  have hport : (ports d u).take (u.r.length + 1) = (ports d u).take u.r.length ++ [u.o d] := by
    rw [List.take_succ_eq_append_getElem (by omega)]
    unfold Ou.o
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
    rfl
  have hend := hgo _ le_rfl
  rw [xn_top _ _ le_rfl] at hend
  unfold nx
  split_ifs with hop
  · -- the next node is open
    set r' : Wk := u.r ++ [(u.o d, rv G (nd G h u.r) (u.o d), G.degree (tgt G h d u))] with hr'
    have hW' : Wok G ok h r' := by
      rw [hr', wok_append]; exact ⟨I.W, hop.1, hop.2, rfl, rfl, trivial⟩
    have hlen : r'.length = u.r.length + 1 := by simp [hr']
    have hnd' : nd G h r' = tgt G h d u := by rw [hr', nd_append]; rfl
    have hVr : ∀ t, Vis G ok h d V u (xn G h r' t) := by
      intro t
      by_cases ht : t ≤ u.r.length
      · rw [hr', xn_append _ _ _ ht]; exact .inl (I.Vr t)
      · rw [xn_top _ _ (by omega), hnd']; exact .inr ⟨hop, rfl⟩
    have hgo' : ∀ t ≤ u.r.length + 1, go G ok h ((ports d u).take t) = some (xn G h r' t) := by
      intro t ht
      by_cases ht' : t ≤ u.r.length
      · rw [hr', xn_append _ _ _ ht']; exact hgo t ht'
      · obtain rfl : t = u.r.length + 1 := by omega
        rw [xn_top _ _ (by omega), hnd', hport]
        exact go_append.2 ⟨_, hend, go_one.2 ⟨hop.1, hop.2, rfl⟩⟩
    have hvc : u.L ≤ u.r.length + 1 → ∀ t v, go G ok h ((dig d u.L u.x).take t) = some v →
        Vis G ok h d V u v := by
      intro hL t v hv
      by_cases ht : t ≤ u.L
      · rw [← ports_take ht, hgo' t (by omega)] at hv
        exact Option.some.inj hv ▸ hVr t
      · rw [List.take_of_length_le (by rw [dig_length]; omega),
          ← List.take_of_length_le (i := u.L) (l := dig d u.L u.x) (by rw [dig_length]),
          ← ports_take le_rfl, hgo' _ hL] at hv
        exact Option.some.inj hv ▸ hVr _
    have hcv : u.L ≤ u.r.length + 1 → go G ok h (dig d u.L u.x) = some (xn G h r' u.L) := by
      intro hL
      have := hgo' u.L hL
      rwa [ports_take le_rfl, List.take_of_length_le (by rw [dig_length])] at this
    have hrest : ∀ m, u.L + m ≤ u.r.length + 1 →
        go G ok (xn G h r' u.L) ((dig d (u.L - 1) u.y).take m) = some (xn G h r' (u.L + m)) := by
      intro m hm
      have h1 := hgo' (u.L + m) hm
      rw [ports_take'] at h1
      obtain ⟨w, h2, h3⟩ := go_append.1 h1
      rw [hcv (by omega)] at h2
      exact Option.some.inj h2 ▸ h3
    unfold adv rec
    simp only [decide_eq_true_eq]
    split_ifs with hc1 hc2
    · -- the home is found
      refine to_nextx hd hh I hV ?_ (hvc hc1.2)
      intro v hv
      rw [hcv hc1.2] at hv
      obtain rfl := Option.some.inj hv
      refine ⟨(dig d (u.L - 1) u.y).take (u.r.length + 1 - u.L), ?_, ?_⟩
      · rw [List.length_take, dig_length]; omega
      · rw [hrest _ (by omega), show u.L + (u.r.length + 1 - u.L) = u.r.length + 1 by omega,
          xn_top _ _ (by omega), hnd', hc1.1]
    · -- the end of the walk
      right
      refine to_nexty hd hd1 hh I hV (hcv (by omega)) ?_ (hvc (by omega))
      intro m hm
      rw [hrest m (by omega)]
      intro h1
      have h1 := Option.some.inj h1
      by_cases hm' : u.L + m ≤ u.r.length
      · rw [hr', xn_append _ _ _ hm'] at h1
        exact I.Ir _ (by omega) hm' h1
      · rw [xn_top _ _ (by omega), hnd'] at h1
        exact hc1 ⟨h1, by omega⟩
    · right
      refine ⟨?_, .inr (.inr (.inr ⟨rfl, rfl, rfl, by simp, by omega⟩))⟩
      exact
        { L1 := I.L1, Ln := I.Ln, hx := I.hx, hy := I.hy
          hr := by simp; omega
          W := hW'
          pre := by
            show List.map Prod.fst r' = List.take r'.length (ports d u)
            rw [hlen, hport, ← I.pre, hr']; simp
          Ir := by
            intro t h1 h2 h3
            have h2 : t ≤ r'.length := h2
            have h3 : xn G h r' t = h := h3
            by_cases ht : t ≤ u.r.length
            · rw [hr', xn_append _ _ _ ht] at h3; exact I.Ir t h1 ht h3
            · rw [xn_top _ _ (by omega), hnd'] at h3
              have h1 : u.L ≤ t := h1
              exact hc1 ⟨h3, by omega⟩
          Ix := I.Ix, Iy := I.Iy
          Vx := fun x' hx' t v hv => hV _ (I.Vx x' hx' t v hv)
          Vy := fun h' t v hv => hV _ (I.Vy h' t v hv), Vr := hVr }
  · -- the next node is closed
    have hno : ∀ t, u.r.length < t → t ≤ 2 * u.L - 1 → go G ok h ((ports d u).take t) = none := by
      intro t h1 h2
      cases hg : go G ok h ((ports d u).take t) with
      | none => rfl
      | some w =>
        exfalso
        have h3 : (ports d u).take t = ((ports d u).take u.r.length ++ [u.o d]) ++
            ((ports d u).take t).drop (u.r.length + 1) := by
          rw [← hport]
          conv_lhs => rw [← List.take_append_drop (u.r.length + 1) ((ports d u).take t)]
          rw [List.take_take, min_eq_left (by omega)]
        rw [h3] at hg
        obtain ⟨w1, h4, -⟩ := go_append.1 hg
        obtain ⟨w2, h5, h6⟩ := go_append.1 h4
        rw [hend] at h5
        obtain rfl := Option.some.inj h5
        obtain ⟨h7, h8, -⟩ := go_one.1 h6
        exact hop ⟨h7, h8⟩
    unfold adv
    simp only
    split_ifs with hc
    · refine to_nextx hd hh I hV ?_ ?_
      · intro v hv
        have := hno u.L hc (by omega)
        rw [ports_take le_rfl, List.take_of_length_le (by rw [dig_length]), hv] at this
        simp at this
      · intro t v hv
        by_cases ht : t ≤ u.r.length
        · rw [← ports_take (by omega), hgo t ht] at hv
          exact Option.some.inj hv ▸ .inl (I.Vr t)
        · exfalso
          by_cases ht' : t ≤ u.L
          · rw [← ports_take ht', hno t (by omega) (by omega)] at hv; simp at hv
          · rw [List.take_of_length_le (by rw [dig_length]; omega),
              ← List.take_of_length_le (i := u.L) (l := dig d u.L u.x) (by rw [dig_length]),
              ← ports_take le_rfl, hno _ hc (by omega)] at hv
            simp at hv
    · right
      have hcv : go G ok h (dig d u.L u.x) = some (xn G h u.r u.L) := by
        have := hgo u.L (by omega)
        rwa [ports_take le_rfl, List.take_of_length_le (by rw [dig_length])] at this
      refine to_nexty hd hd1 hh I hV hcv ?_ ?_
      · intro m hm h1
        have h2 := go_append.2 ⟨_, hcv, h1⟩
        rw [← ports_take'] at h2
        by_cases hm' : u.L + m ≤ u.r.length
        · rw [hgo _ hm'] at h2
          exact I.Ir _ (by omega) hm' (Option.some.inj h2)
        · rw [hno _ (by omega) (by omega)] at h2; simp at h2
      · intro t v hv
        by_cases ht : t ≤ u.L
        · rw [← ports_take ht, hgo t (by omega)] at hv
          exact Option.some.inj hv ▸ .inl (I.Vr t)
        · rw [List.take_of_length_le (by rw [dig_length]; omega), hcv] at hv
          exact Option.some.inj hv ▸ .inl (I.Vr _)

/-- **The enumeration starts again, and visits every node before.** -/
theorem tour (hd : ∀ v, G.degree v ≤ d) (hd1 : 1 ≤ d) (hh : ok h) (u : Ou) (V : Fin n → Prop)
    (I : Inv G ok h d V u) : ∃ N, 1 ≤ N ∧ (nx G ok h d)^[N] u = st0 ∧ ∀ v, Rc G ok h v →
      V v ∨ ∃ m < N, Opn G ok h d ((nx G ok h d)^[m] u) ∧ v = tgt G h d ((nx G ok h d)^[m] u) := by
  rcases nx_step hd hd1 hh I with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨1, le_rfl, h1, fun v hv => (h2 v hv).imp id fun h3 => ⟨0, by omega, h3⟩⟩
  · obtain ⟨N, h3, h4, h5⟩ := tour hd hd1 hh _ _ h1
    refine ⟨N + 1, by omega, h4, fun v hv => ?_⟩
    rcases h5 v hv with (h6 | h6) | ⟨m, h6, h7⟩
    · exact .inl h6
    · exact .inr ⟨0, by omega, h6⟩
    · exact .inr ⟨m + 1, by omega, h7⟩
termination_by (n - u.L, d ^ u.L - u.x, d ^ (u.L - 1) - u.y, 2 * u.L - u.r.length)
decreasing_by
  generalize nx G ok h d u = a at h2
  obtain ⟨L, x, y, r⟩ := a
  obtain ⟨L', x', y', r'⟩ := u
  simp only [Lt] at h2
  simp only [Prod.lex_def]
  rcases h2 with ⟨rfl, h2⟩ | ⟨rfl, rfl, h2⟩ | ⟨rfl, rfl, rfl, h2⟩ | ⟨rfl, rfl, rfl, h3, h2⟩
  · left; omega
  · right; exact ⟨rfl, .inl (by omega)⟩
  · right; exact ⟨rfl, .inr ⟨rfl, .inl (by omega)⟩⟩
  · right; exact ⟨rfl, .inr ⟨rfl, .inr ⟨rfl, by omega⟩⟩⟩

/-- The states of the enumeration. -/
def OI (G : PortGraph (Fin n) D) (ok : Fin n → Prop) (h : Fin n) (d : ℕ) (u : Ou) : Prop :=
  ∃ V, Inv G ok h d V u

theorem oi_st0 (hd : 1 ≤ d) : OI G ok h d st0 :=
  ⟨fun _ => True, inv_st0 hd (lt_of_le_of_lt (Nat.zero_le _) h.isLt) trivial⟩

theorem oi_nx (hd : ∀ v, G.degree v ≤ d) (hd1 : 1 ≤ d) (hh : ok h) {u : Ou} (I : OI G ok h d u) :
    OI G ok h d (nx G ok h d u) := by
  obtain ⟨V, I⟩ := I
  rcases nx_step hd hd1 hh I with ⟨h1, -⟩ | ⟨h1, -⟩
  · rw [h1]; exact oi_st0 hd1
  · exact ⟨_, h1⟩

end

section

/-! ## The pattern: a finite check of one round -/

/-- The place of agent `i` after round `t` of five. -/
def nof (i t : ℕ) : ℕ := if t < 4 then off i (t + 1) else 1 + off i 0

/-- Four values as a function. -/
def lk (a b c e : Bool) (i : ℕ) : Bool := if i = 0 then a else if i = 1 then b else if i = 2 then c else e

/-- Three values as a function. -/
def lh (a b c e : Bool) (i : ℕ) : Bool := if i = 0 then a else if i = 1 then b else if i = 2 then c else e

/-- The possible situations before anybody claims: the agents `l` are on the excursion, `k`: agent 2
carries the news, the places `h0`, `h1`, `h2` of the pattern are the hole. -/
def inv4 (t : ℕ) (l0 l1 l2 l3 k h0 h1 h2 : Bool) : Bool :=
  (l0 && l1 && l2 && l3 && !k) ||
  (decide (t = 0) && k && !l0 && !l1 && !l2) ||
  (!k && (
    (h0 && !l0 && !l1 && (if t = 0 then !l2 && l3 else l2 && !(h2 && l3))) ||
    (h1 && (if t = 0 then l0 && l1 && !l3 else if t = 1 then l0 && l1 && !l2 && !l3 else if t ≤ 3 then l0 && !l2 && !l3 && (decide (t = 2) || !l1)
      else !l0 && !l1 && !l2 && l3)) ||
    (h2 && !h0 && decide (1 ≤ t) && l0 && l1 && !l3 && (l2 || decide (3 ≤ t)))))

/-- Agent `i` acts in this round. -/
def acts (t : ℕ) (l h : ℕ → Bool) (a : Bool) (i : ℕ) : Bool := l i && !(a && h (off i t))

/-- Agent `i` is on the excursion after the round. -/
def stay (t : ℕ) (l h : ℕ → Bool) (k eq a : Bool) (i : ℕ) : Bool :=
  acts t l h a i && decide (dc i t l k eq = .go) && !(a && h (nof i t))

/-- Agent `i` carries the news after the round. -/
def newk (t : ℕ) (l h : ℕ → Bool) (k eq a : Bool) : Bool :=
  acts t l h a 2 && decide (dc 2 t l k eq = .news)

/-- What a decision needs. -/
def sound (t : ℕ) (h : ℕ → Bool) (i : ℕ) : Dc → Bool
  | .say v => h v && !h (off i t) && decide (v ≤ 2) && decide (v + 1 = off i t ∨ off i t + 1 = v)
  | .news => h 0 && !h 1 && !h 2 && decide (t = 4 ∧ i = 2)
  | _ => true

/-- The agent claims. -/
def tells : Dc → Bool
  | .say _ => true
  | _ => false

/-- The situation after the round. -/
def after (t : ℕ) (l' h : ℕ → Bool) (k' : Bool) : Bool :=
  if t < 4 then inv4 (t + 1) (l' 0) (l' 1) (l' 2) (l' 3) k' (h 0) (h 1) (h 2)
  else inv4 0 (l' 0) (l' 1) (l' 2) (l' 3) k' (h 1) (h 2) (h 3)

/-- The check of one round. -/
def ck (t : ℕ) (l h : ℕ → Bool) (k eq a : Bool) : Bool :=
  (all4 fun i => !acts t l h a i || sound t h i (dc i t l k eq)) &&
  (after t (stay t l h k eq a) h (newk t l h k eq a) ||
    ((all4 fun i => !stay t l h k eq a i) && !newk t l h k eq a &&
      (k || any4 fun i => acts t l h a i && tells (dc i t l k eq))))

set_option maxRecDepth 100000 in
theorem ck_all : ∀ t : Fin 5, ∀ l0 l1 l2 l3 k h0 h1 h2 h3 eq a : Bool,
    inv4 t l0 l1 l2 l3 k h0 h1 h2 = true → (h0 && h1) = false → (h1 && h2) = false →
    (h2 && h3) = false → (t.val = 4 → (h0 && h2 && !eq) = false ∧ (eq && (h0 != h2)) = false) →
    ck t (lk l0 l1 l2 l3) (lh h0 h1 h2 h3) k eq a = true := by
  decide

/-- At the end of the excursion somebody claims or agent 2 knows the hole. -/
theorem end4 : ∀ l0 l1 l2 l3 k h0 : Bool, inv4 4 l0 l1 l2 l3 k h0 false false = true →
    k = false ∧ ((l0 && l1 && l2 && l3) = true ∨ (l2 && !l1 && h0) = true) ∧
      ((l2 && !l1) = true → h0 = true) := by
  decide

theorem dc_congr {i t : ℕ} (hi : i < 4) (ht : t < 5) {P P' : ℕ → Bool} {K K' eq eq' : Bool}
    (H : ∀ q < 4, q ≠ i → off q t = off i t → P q = P' q) (HK : i = 3 → t = 0 → K = K')
    (HE : i = 2 → t = 4 → eq = eq') : dc i t P K eq = dc i t P' K' eq' := by
  have h1 := H 1 (by omega)
  have h2 := H 2 (by omega)
  have h3 := H 3 (by omega)
  interval_cases i <;> interval_cases t <;> simp [off] at h1 h2 h3 HK HE <;> simp [dc, *]

end

section

variable {n D k : ℕ} {G : PortGraph (Fin n) D} {h : Fin n} {d : ℕ}

/-! ## Moves along a walk -/

/-- The full record of the walk to the next node. -/
def Rw (G : PortGraph (Fin n) D) (h : Fin n) (d : ℕ) (u : Ou) : Wk :=
  u.r ++ [(u.o d, rv G (nd G h u.r) (u.o d), G.degree (tgt G h d u))]

theorem rw_length (u : Ou) : (Rw G h d u).length = u.r.length + 1 := by simp [Rw]

theorem rw_wok {ok : Fin n → Prop} {u : Ou} (hW : Wok G ok h u.r) (ho : Opn G ok h d u) :
    Wok G ok h (Rw G h d u) := by
  unfold Rw; rw [wok_append]; exact ⟨hW, ho.1, ho.2, rfl, rfl, trivial⟩

theorem rw_top (u : Ou) : xn G h (Rw G h d u) (u.r.length + 1) = tgt G h d u := by
  rw [xn_top _ _ (by rw [rw_length]), Rw, nd_append]; rfl

theorem full_fst (r : Wk) (o b c m : ℕ) (ob : Option Ob) :
    ((full r o ob).getD m (0, 0, 0)).1 = ((r ++ [(o, b, c)]).getD m (0, 0, 0)).1 := by
  unfold full
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
  by_cases hm : m < r.length
  · rw [List.getElem?_append_left hm, List.getElem?_append_left hm]
  · rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega)]
    cases m - r.length <;> simp

theorem full_snd (r : Wk) (o b c m : ℕ) (ob : Option Ob)
    (hm : m < r.length ∨ (ob.map Ob.b).getD 0 = b) :
    ((full r o ob).getD m (0, 0, 0)).2.1 = ((r ++ [(o, b, c)]).getD m (0, 0, 0)).2.1 := by
  unfold full
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
  by_cases hm' : m < r.length
  · rw [List.getElem?_append_left hm', List.getElem?_append_left hm']
  · rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega)]
    have := hm.resolve_left hm'
    cases m - r.length <;> simp [this]

theorem prt_ok {ok : Fin n → Prop} {R W : Wk} (hR : Wok G ok h R) {a b : ℕ} (ha : a ≤ R.length)
    (hb : b ≤ R.length) (hab : a ≤ b + 1) (hba : b ≤ a + 1) (hne : a ≠ b)
    (h1 : ∀ m, (W.getD m (0, 0, 0)).1 = (R.getD m (0, 0, 0)).1)
    (h2 : b < a → (W.getD b (0, 0, 0)).2.1 = (R.getD b (0, 0, 0)).2.1) :
    ∃ p, prt W a b = some p ∧ p < G.degree (xn G h R a) ∧ nb G (xn G h R a) p = xn G h R b ∧
      (a < b → rv G (xn G h R a) p = (R.getD a (0, 0, 0)).2.1) := by
  unfold prt
  rw [ite_eq_right hne]
  split_ifs with hlt
  · obtain rfl : b = a + 1 := by omega
    obtain ⟨h3, h4, h5⟩ := xn_step hR (m := a) (by omega)
    rw [h1]
    exact ⟨_, rfl, h3, h4, fun _ => h5.symm⟩
  · obtain rfl : a = b + 1 := by omega
    obtain ⟨h3, h4, h5⟩ := xn_step hR (m := b) (by omega)
    rw [h2 (by omega), h5]
    refine ⟨_, rfl, ?_, ?_, fun h => absurd h hlt⟩
    · rw [← h4]; exact rv_lt h3
    · rw [← h4]; exact nb_rv h3

/-- One move along a walk. -/
theorem move_ok {ok : Fin n → Prop} {R W : Wk} (hR : Wok G ok h R) {a b : ℕ} (ha : a ≤ R.length)
    (hb : b ≤ R.length) (hab : a ≤ b + 1) (hba : b ≤ a + 1)
    (h1 : ∀ m, (W.getD m (0, 0, 0)).1 = (R.getD m (0, 0, 0)).1)
    (h2 : b < a → (W.getD b (0, 0, 0)).2.1 = (R.getD b (0, 0, 0)).2.1) (e : Option ℕ) :
    (moveTo G (xn G h R a) e (prt W a b)).1 = xn G h R b ∧
    (a < b → (moveTo G (xn G h R a) e (prt W a b)).2 = some (R.getD a (0, 0, 0)).2.1) ∧
    (a = b → (moveTo G (xn G h R a) e (prt W a b)).2 = e) := by
  by_cases hne : a = b
  · subst hne
    simp [prt, moveTo]
  · obtain ⟨p, h3, h4, h5, h6⟩ := prt_ok hR ha hb hab hba hne h1 h2
    rw [h3, moveTo_eq _ h4]
    exact ⟨h5, fun hlt => by rw [← h6 hlt], fun h => absurd h hne⟩

/-! ## The places of the pattern -/

theorem Y_le (M j : ℕ) : Y M j ≤ M := by unfold Y; split_ifs <;> omega

theorem raw_win (i j t : ℕ) (ht : t < 5) : raw i (5 * j + t + 1) = j + off i t := by
  have h1 : (5 * j + t + 1 - 1) / 5 = j := by omega
  have h2 : (5 * j + t + 1 - 1) % 5 = t := by omega
  unfold raw
  rw [ite_eq_right (by omega), h1, h2]

theorem raw_nxt (i j t : ℕ) (ht : t < 5) : raw i (5 * j + t + 1 + 1) = j + nof i t := by
  unfold nof
  split_ifs with h
  · exact raw_win i j (t + 1) (by omega)
  · obtain rfl : t = 4 := by omega
    have := raw_win i (j + 1) 0 (by omega)
    rw [show 5 * j + 4 + 1 + 1 = 5 * (j + 1) + 0 + 1 by ring, this]; omega

theorem nof_le (i t : ℕ) (ht : t < 5) : nof i t ≤ off i t + 1 ∧ off i t ≤ nof i t + 1 := by
  unfold nof off
  split_ifs <;> omega

theorem raw_near (i θ : ℕ) : raw i θ ≤ raw i (θ + 1) + 1 ∧ raw i (θ + 1) ≤ raw i θ + 1 := by
  rcases Nat.eq_zero_or_pos θ with rfl | h
  · have := raw_win i 0 0 (by omega)
    simp only [Nat.mul_zero, Nat.zero_add] at this
    rw [Nat.zero_add, this]
    have : off i 0 ≤ 1 := by unfold off; simp; split_ifs <;> omega
    simp only [raw]; simp; omega
  · obtain ⟨j, t, ht, rfl⟩ : ∃ j t, t < 5 ∧ θ = 5 * j + t + 1 :=
      ⟨(θ - 1) / 5, (θ - 1) % 5, by omega, by omega⟩
    rw [raw_win i j t ht, raw_nxt i j t ht]
    have := nof_le i t ht
    omega

/-! ## The first phase -/

/-- The common state in the first phase. -/
abbrev s1 (u : Ou) : Sg := ⟨0, u, [], 0, 0⟩

/-- What is to be seen at the next node. -/
def obT (G : PortGraph (Fin n) D) (h : Fin n) (d : ℕ) (u : Ou) : Ob :=
  ⟨rv G (nd G h u.r) (u.o d), G.degree (tgt G h d u), decide (tgt G h d u = h), false⟩

/-- The place `a` of the walk to the next node. -/
def pl (G : PortGraph (Fin n) D) (h : Fin n) (d : ℕ) (u : Ou) (a : ℕ) : Fin n :=
  xn G h (Rw G h d u) (Y (u.r.length + 1) a)

/-- Agent `i` of the pattern is on the excursion. -/
def PhN (G : PortGraph (Fin n) D) (h : Fin n) (d : ℕ) (u : Ou) (θ i : ℕ) (q : Q) (v : Fin n)
    (en : Option ℕ) : Prop :=
  ∃ ob, q = .N (s1 u) θ ob ∧ v = pl G h d u (raw i θ) ∧
    (Y (u.r.length + 1) (raw i θ) = u.r.length + 1 → en = some (rv G (nd G h u.r) (u.o d))) ∧
    (ob = none ∨ ob = some (obT G h d u)) ∧ (u.r.length + 1 < raw i θ → ob = some (obT G h d u))

/-- The agent carries the news. -/
def PhK (G : PortGraph (Fin n) D) (g h : Fin n) (d : ℕ) (u : Ou) (θ i : ℕ) (q : Q) (v : Fin n)
    (en : Option ℕ) : Prop :=
  i = 2 ∧ ∃ p e, q = .K p ∧ en = some e ∧ v = pl G h d u (raw 3 θ) ∧ v ≠ g ∧ e < G.degree v ∧
    nb G v e ≠ g ∧ p < G.degree (nb G v e) ∧ nb G (nb G v e) p = g

/-- The agent stands beside the hole and knows the port. -/
def PhX (G : PortGraph (Fin n) D) (g : Fin n) (q : Q) (v : Fin n) : Prop :=
  ∃ p, q = .X p ∧ v ≠ g ∧ p < G.degree v ∧ nb G v p = g

variable {E : Env n D k} {c0 : Config n k}

/-- Any state of an agent of the pattern. -/
def PhA (E : Env n D k) (c0 : Config n k) (h : Fin n) (d : ℕ) (u : Ou) (θ τ : ℕ) (i : Fin k) : Prop :=
  PhN E.G h d u θ i.val (qq E c0 τ i) (Ps E c0 τ i) (En E c0 τ i) ∨
  PhK E.G E.g h d u θ i.val (qq E c0 τ i) (Ps E c0 τ i) (En E c0 τ i) ∨
  PhX E.G E.g (qq E c0 τ i) (Ps E c0 τ i) ∨ qq E c0 τ i = .J

open Classical in
/-- Agent `m` is alive and on the excursion. -/
noncomputable def lb (E : Env n D k) (c0 : Config n k) (τ m : ℕ) : Bool :=
  decide (∃ i : Fin k, i.val = m ∧ Al E c0 τ i ∧ isN (some (qq E c0 τ i)) = true)

open Classical in
/-- Agent 2 carries the news. -/
noncomputable def kb (E : Env n D k) (c0 : Config n k) (τ : ℕ) : Bool :=
  decide (∃ i : Fin k, i.val = 2 ∧ Al E c0 τ i ∧ isK (some (qq E c0 τ i)) = true)

/-- The place `j + v` of the pattern is the hole. -/
def hb (E : Env n D k) (h : Fin n) (d : ℕ) (u : Ou) (j v : ℕ) : Bool :=
  decide (pl E.G h d u (j + v) = E.g)

/-- Somebody claims, and nobody is on the excursion. -/
def Fl (E : Env n D k) (c0 : Config n k) (τ : ℕ) : Prop :=
  (∃ i : Fin k, i.val < 4 ∧ Al E c0 τ i ∧ PhX E.G E.g (qq E c0 τ i) (Ps E c0 τ i)) ∧
    (∀ m < 4, lb E c0 τ m = false) ∧ kb E c0 τ = false

/-- The situation in the first phase at the clock `θ` of an excursion. -/
structure P1 (E : Env n D k) (c0 : Config n k) (h : Fin n) (d : ℕ) (u : Ou) (θ τ : ℕ) : Prop where
  A : ∀ i : Fin k, 4 ≤ i.val → Al E c0 τ i ∧ qq E c0 τ i = .N (s1 u) θ none ∧ Ps E c0 τ i = h
  B : ∀ i : Fin k, i.val < 4 → Al E c0 τ i → PhA E c0 h d u θ τ i
  Z : θ = 0 → ∀ m < 4, lb E c0 τ m = true
  S : ∀ j t, t < 5 → θ = 5 * j + t + 1 → Fl E c0 τ ∨
    inv4 t (lb E c0 τ 0) (lb E c0 τ 1) (lb E c0 τ 2) (lb E c0 τ 3) (kb E c0 τ)
      (hb E h d u j 0) (hb E h d u j 1) (hb E h d u j 2) = true

open Classical in
theorem lb_iff {τ : ℕ} {i : Fin k} :
    lb E c0 τ i.val = true ↔ Al E c0 τ i ∧ isN (some (qq E c0 τ i)) = true := by
  unfold lb
  rw [decide_eq_true_eq]
  constructor
  · rintro ⟨j, h1, h2⟩; rw [← Fin.ext h1]; exact h2
  · intro h; exact ⟨i, rfl, h⟩

open Classical in
theorem kb_iff {τ : ℕ} {i : Fin k} (hi : i.val = 2) :
    kb E c0 τ = true ↔ Al E c0 τ i ∧ isK (some (qq E c0 τ i)) = true := by
  unfold kb
  rw [decide_eq_true_eq]
  constructor
  · rintro ⟨j, h1, h2⟩; rw [← Fin.ext (h1.trans hi.symm)]; exact h2
  · intro h; exact ⟨i, hi, h⟩

theorem lk_lb (τ : ℕ) {m : ℕ} (hm : m < 4) :
    lk (lb E c0 τ 0) (lb E c0 τ 1) (lb E c0 τ 2) (lb E c0 τ 3) m = lb E c0 τ m := by
  interval_cases m <;> rfl

theorem lh_hb (u : Ou) (j : ℕ) {m : ℕ} (hm : m < 4) :
    lh (hb E h d u j 0) (hb E h d u j 1) (hb E h d u j 2) (hb E h d u j 3) m = hb E h d u j m := by
  interval_cases m <;> rfl

theorem P1.phN {u : Ou} {θ τ : ℕ} (p : P1 E c0 h d u θ τ) {i : Fin k} (hi : i.val < 4)
    (hL : lb E c0 τ i.val = true) :
    PhN E.G h d u θ i.val (qq E c0 τ i) (Ps E c0 τ i) (En E c0 τ i) := by
  have h1 := lb_iff.1 hL
  rcases p.B i hi h1.1 with h2 | ⟨-, q, e, h2, -⟩ | ⟨q, h2, -⟩ | h2
  · exact h2
  all_goals rw [h2] at h1; simp [isN] at h1

theorem pl_near {ok : Fin n → Prop} (hl : NoLoops G) {u : Ou} (hR : Wok G ok h (Rw G h d u)) {a : ℕ}
    (ha : a + 1 ≤ 2 * (u.r.length + 1)) : pl G h d u a ≠ pl G h d u (a + 1) := by
  unfold pl
  have h1 := Y_ne ha
  have h2 := Y_near (M := u.r.length + 1) (a := a) (b := a + 1) (by omega) (by omega)
  have h3 := Y_near (M := u.r.length + 1) (a := a + 1) (b := a) (by omega) (by omega)
  obtain ⟨p, -, h4, h5, -⟩ := prt_ok (W := Rw G h d u) hR (by rw [rw_length]; exact Y_le _ a)
    (by rw [rw_length]; exact Y_le _ (a + 1)) h2 h3 h1 (fun _ => rfl) (fun _ => rfl)
  intro h6
  rw [← h5, nb_eq h4] at h6
  exact hl _ _ h4 h6.symm

/-- Two neighbouring places are not both the hole. -/
theorem hb_near (C : Ctx E c0 h d) {ok : Fin n → Prop} {u : Ou} (hR : Wok E.G ok h (Rw E.G h d u))
    (j v : ℕ) : (hb E h d u j v && hb E h d u j (v + 1)) = false := by
  by_contra hc
  simp only [hb, Bool.not_eq_false, Bool.and_eq_true, decide_eq_true_eq] at hc
  by_cases ha : j + v + 1 ≤ 2 * (u.r.length + 1)
  · exact pl_near C.hl hR ha (hc.1.trans hc.2.symm)
  · have : pl E.G h d u (j + (v + 1)) = h := by
      unfold pl
      rw [show Y (u.r.length + 1) (j + (v + 1)) = 0 by unfold Y; split_ifs <;> omega, xn_zero]
    exact C.hg (this.symm.trans hc.2)

/-- The observation of an agent after its look. -/
theorem look (C : Ctx E c0 h d) {u : Ou} {θ τ : ℕ} (p : P1 E c0 h d u θ τ) {i : Fin k} (hi : i.val < 4)
    (U : Up E c0 τ i) {ob : Option Ob} (hv : Ps E c0 τ i = pl E.G h d u (raw i.val θ))
    (hen : Y (u.r.length + 1) (raw i.val θ) = u.r.length + 1 →
      En E c0 τ i = some (rv E.G (nd E.G h u.r) (u.o d))) (ob' : Option Ob)
    (hob' : ob' = if i.val < 4 ∧ Y (u.r.length + 1) (raw i.val θ) = u.r.length + 1 then
      some ⟨(En E c0 τ i).getD 0, E.G.degree (Ps E c0 τ i), isN (PR E c0 τ i 4), false⟩ else ob) :
    (Y (u.r.length + 1) (raw i.val θ) = u.r.length + 1 → ob' = some (obT E.G h d u)) ∧
    (Y (u.r.length + 1) (raw i.val θ) ≠ u.r.length + 1 → ob' = ob) := by
  constructor
  · intro hM
    rw [hob', ite_eq_left ⟨hi, hM⟩, hen hM]
    have hv' : Ps E c0 τ i = tgt E.G h d u := by rw [hv]; unfold pl; rw [hM, rw_top]
    have h4 : isN (PR E c0 τ i 4) = decide (tgt E.G h d u = h) := by
      have hk4 : 4 < k := by have := C.hk; have := C.d2; omega
      obtain ⟨a1, a2, a3⟩ := p.A ⟨4, hk4⟩ le_rfl
      rw [Bool.eq_iff_iff, decide_eq_true_eq]
      have := PR_mate C (i := i) (j := ⟨4, hk4⟩) (fun h => by have := congrArg Fin.val h; simp at this; omega)
        U isN rfl
      rw [show (4 : ℕ) = (⟨4, hk4⟩ : Fin k).val from rfl, this, a2, a3, hv']
      exact ⟨fun h => h.2.1.symm, fun h => ⟨a1, h.symm, rfl⟩⟩
    rw [h4, hv']
    rfl
  · intro hM
    rw [hob', ite_eq_right (fun h => hM h.2)]

/-- An agent that goes on is on the excursion after the round. -/
theorem go_on (C : Ctx E c0 h d) {ok : Fin n → Prop} {u : Ou} (hR : Wok E.G ok h (Rw E.G h d u))
    {θ τ : ℕ} {i : Fin k} (U : Up E c0 τ i) {ob ob' : Option Ob}
    (hv : Ps E c0 τ i = pl E.G h d u (raw i.val θ))
    (hen : Y (u.r.length + 1) (raw i.val θ) = u.r.length + 1 →
      En E c0 τ i = some (rv E.G (nd E.G h u.r) (u.o d)))
    (ho1 : ob = none ∨ ob = some (obT E.G h d u))
    (ho2 : u.r.length + 1 < raw i.val θ → ob = some (obT E.G h d u))
    (hl : (Y (u.r.length + 1) (raw i.val θ) = u.r.length + 1 → ob' = some (obT E.G h d u)) ∧
      (Y (u.r.length + 1) (raw i.val θ) ≠ u.r.length + 1 → ob' = ob))
    (hrl : Rl E c0 d τ i = (.N (s1 u) (θ + 1) ob', prt (full u.r (u.o d) ob')
      (Y (u.r.length + 1) (raw i.val θ)) (Y (u.r.length + 1) (raw i.val (θ + 1))))) :
    PhN E.G h d u (θ + 1) i.val (qq E c0 (τ + 1) i) (Ps E c0 (τ + 1) i) (En E c0 (τ + 1) i) := by
  obtain ⟨h1, h2, h3, -⟩ := step_up C U
  rw [hrl] at h1 h2 h3
  rw [hv] at h2 h3
  have hn := raw_near i.val θ
  have hY := Y_le (u.r.length + 1) (raw i.val θ)
  have hY' := Y_le (u.r.length + 1) (raw i.val (θ + 1))
  obtain ⟨m1, m2, m3⟩ := move_ok (W := full u.r (u.o d) ob') hR (by rw [rw_length]; exact hY)
    (by rw [rw_length]; exact hY') (Y_near hn.1 hn.2) (Y_near hn.2 hn.1)
    (fun m => full_fst _ _ _ _ _ _)
    (fun hlt => full_snd _ _ _ _ _ _ (by
      by_cases hM : Y (u.r.length + 1) (raw i.val θ) = u.r.length + 1
      · right; rw [hl.1 hM]; rfl
      · left; omega)) (En E c0 τ i)
  refine ⟨ob', h1, h2.trans m1, ?_, ?_, ?_⟩
  · intro hM
    rw [h3]
    by_cases hM' : Y (u.r.length + 1) (raw i.val θ) = u.r.length + 1
    · unfold pl; rw [m3 (hM'.trans hM.symm)]; exact hen hM'
    · unfold pl
      rw [m2 (by omega)]
      have hYn := Y_near (M := u.r.length + 1) hn.2 hn.1
      rw [show Y (u.r.length + 1) (raw i.val θ) = u.r.length by omega]
      simp [Rw]
  · by_cases hM : Y (u.r.length + 1) (raw i.val θ) = u.r.length + 1
    · exact .inr (hl.1 hM)
    · rw [hl.2 hM]; exact ho1
  · intro hr
    by_cases hM : Y (u.r.length + 1) (raw i.val θ) = u.r.length + 1
    · exact hl.1 hM
    · rw [hl.2 hM]
      refine ho2 ?_
      by_contra h'
      have : raw i.val θ = u.r.length + 1 := by omega
      rw [this] at hM
      exact hM (by unfold Y; simp)

end

section

variable {n D k : ℕ} {G : PortGraph (Fin n) D} {h : Fin n} {d : ℕ}
variable {E : Env n D k} {c0 : Config n k}

/-- What an agent sees after its look in the first phase. -/
noncomputable def ob1 (E : Env n D k) (c0 : Config n k) (u : Ou) (θ τ : ℕ) (i : Fin k) (ob : Option Ob) :
    Option Ob :=
  if i.val < 4 ∧ Y (u.r.length + 1) (raw i.val θ) = u.r.length + 1 then
    some ⟨(En E c0 τ i).getD 0, E.G.degree (Ps E c0 τ i), isN (PR E c0 τ i 4), false⟩ else ob

/-- The rule on an excursion of the first phase. -/
theorem rl_one {ok : Fin n → Prop} {u : Ou} (hW : Wok E.G ok h u.r)
    (ho : u.o d < E.G.degree (nd E.G h u.r)) {θ τ : ℕ} {i : Fin k} {ob : Option Ob}
    (hq : qq E c0 τ i = .N (s1 u) θ ob) (h0 : θ = 0 → Ps E c0 τ i = h) :
    Rl E c0 d τ i = rule1 d i.val (s1 u) θ ob (E.G.degree (Ps E c0 τ i)) ((En E c0 τ i).getD 0)
      (PR E c0 τ i) := by
  unfold Rl
  rw [hq]
  simp only [rule]
  rw [ite_eq_right, ite_eq_left (by trivial)]
  rintro ⟨h1, h2⟩
  rw [h0 h1] at h2
  have := dend_eq hW
  omega

theorem rl_pat {ok : Fin n → Prop} {u : Ou} (hW : Wok E.G ok h u.r)
    (ho : u.o d < E.G.degree (nd E.G h u.r)) {θ τ : ℕ} {i : Fin k} (hi : i.val < 4) {ob : Option Ob}
    (hq : qq E c0 τ i = .N (s1 u) θ ob) (h0 : θ = 0 → Ps E c0 τ i = h) (hθ : θ ≠ 10 * (u.r.length + 1)) :
    Rl E c0 d τ i = act1 i.val (s1 u) θ (ob1 E c0 u θ τ i ob) (full u.r (u.o d) (ob1 E c0 u θ τ i ob))
      (u.r.length + 1) (if θ = 0 then .go else dc i.val ((θ - 1) % 5) (fun q => isN (PR E c0 τ i q))
        (isK (PR E c0 τ i 2))
        (prt (full u.r (u.o d) (ob1 E c0 u θ τ i ob)) (Y (u.r.length + 1) ((θ - 1) / 5 + 1))
          (Y (u.r.length + 1) ((θ - 1) / 5)) ==
        prt (full u.r (u.o d) (ob1 E c0 u θ τ i ob)) (Y (u.r.length + 1) ((θ - 1) / 5 + 1))
          (Y (u.r.length + 1) ((θ - 1) / 5 + 2)))) := by
  rw [rl_one hW ho hq h0]
  unfold rule1
  simp only [s1]
  rw [ite_eq_right hθ, ite_eq_left hi]
  rfl

theorem stay_put {τ : ℕ} {i : Fin k} (C : Ctx E c0 h d) (U : Up E c0 τ i) {q : Q}
    (hr : Rl E c0 d τ i = (q, none)) :
    qq E c0 (τ + 1) i = q ∧ Ps E c0 (τ + 1) i = Ps E c0 τ i ∧ En E c0 (τ + 1) i = En E c0 τ i ∧
      Al E c0 (τ + 1) i := by
  obtain ⟨h1, h2, h3, h4⟩ := step_up C U
  rw [hr] at h1 h2 h3
  have h2 : Ps E c0 (τ + 1) i = Ps E c0 τ i := h2
  exact ⟨h1, h2, h3, h4.2 (by rw [h2]; exact ((up_iff C).1 U).2)⟩

/-- An agent that claims stays beside the hole. -/
theorem step_X (C : Ctx E c0 h d) {τ : ℕ} {i : Fin k} (ha : Al E c0 τ i)
    (hx : PhX E.G E.g (qq E c0 τ i) (Ps E c0 τ i)) :
    Al E c0 (τ + 1) i ∧ qq E c0 (τ + 1) i = qq E c0 τ i ∧ Ps E c0 (τ + 1) i = Ps E c0 τ i := by
  obtain ⟨p, h1, h2, h3⟩ := hx
  have U : Up E c0 τ i := (up_iff C).2 ⟨ha, fun h => h2 h.2⟩
  have hr : Rl E c0 d τ i = (.X p, none) := by unfold Rl; rw [h1]; rfl
  obtain ⟨h4, h5, -, h6⟩ := stay_put C U hr
  exact ⟨h6, h4.trans h1.symm, h5⟩

theorem step_J (C : Ctx E c0 h d) {τ : ℕ} {i : Fin k} (U : Up E c0 τ i) (hx : qq E c0 τ i = .J) :
    qq E c0 (τ + 1) i = .J :=
  (stay_put C U (q := .J) (by unfold Rl; rw [hx]; rfl)).1

/-- The news is told: the agent goes back one node and claims. -/
theorem step_K (C : Ctx E c0 h d) {u : Ou} {θ τ : ℕ} {i : Fin k} (ha : Al E c0 τ i)
    (hx : PhK E.G E.g h d u θ i.val (qq E c0 τ i) (Ps E c0 τ i) (En E c0 τ i)) :
    Al E c0 (τ + 1) i ∧ PhX E.G E.g (qq E c0 (τ + 1) i) (Ps E c0 (τ + 1) i) := by
  obtain ⟨-, p, e, h1, h2, -, h3, h4, h5, h6, h7⟩ := hx
  have U : Up E c0 τ i := (up_iff C).2 ⟨ha, fun h => h3 h.2⟩
  have hr : Rl E c0 d τ i = (.X p, some e) := by unfold Rl; rw [h1, h2]; rfl
  obtain ⟨a1, a2, -, a4⟩ := step_up C U
  rw [hr] at a1 a2
  rw [moveTo_eq _ h4] at a2
  exact ⟨a4.2 fun h => h5 (a2.symm.trans h.2), p, a1, by rw [a2]; exact h5, by rw [a2]; exact h6,
    by rw [a2]; exact h7⟩

/-- The port from a place of the pattern to a neighbouring place. -/
theorem prt_pl {ok : Fin n → Prop} {u : Ou} (hR : Wok E.G ok h (Rw E.G h d u)) {a b : ℕ}
    (h1 : a ≤ b + 1) (h2 : b ≤ a + 1) (hne : pl E.G h d u a ≠ pl E.G h d u b) {ob : Option Ob}
    (hob : Y (u.r.length + 1) a = u.r.length + 1 → ob = some (obT E.G h d u)) :
    ∃ p, prt (full u.r (u.o d) ob) (Y (u.r.length + 1) a) (Y (u.r.length + 1) b) = some p ∧
      p < E.G.degree (pl E.G h d u a) ∧ nb E.G (pl E.G h d u a) p = pl E.G h d u b := by
  have hY := Y_le (u.r.length + 1) a
  obtain ⟨p, h3, h4, h5, -⟩ := prt_ok (W := full u.r (u.o d) ob) hR (by rw [rw_length]; exact hY)
    (by rw [rw_length]; exact Y_le _ b) (Y_near h1 h2) (Y_near h2 h1)
    (fun h => hne (by unfold pl; rw [h])) (fun m => full_fst _ _ _ _ _ _)
    (fun hlt => full_snd _ _ _ _ _ _ (by
      by_cases hM : Y (u.r.length + 1) a = u.r.length + 1
      · right; rw [hob hM]; rfl
      · left; omega))
  exact ⟨p, h3, h4, h5⟩

/-- **One round of the pattern.** -/
theorem pat_step (C : Ctx E c0 h d) {ok : Fin n → Prop} {u : Ou} (hW : Wok E.G ok h u.r)
    (ho : Opn E.G ok h d u) {θ τ : ℕ} (p : P1 E c0 h d u θ τ) (hθ : θ < 10 * (u.r.length + 1)) :
    P1 E c0 h d u (θ + 1) (τ + 1) ∧
    (∀ i : Fin k, i.val < 4 → Up E c0 τ i → PhA E c0 h d u (θ + 1) (τ + 1) i) ∧
    (∀ m < 4, lb E c0 (τ + 1) m = true → lb E c0 τ m = true) := by
  have hR := rw_wok hW ho
  have hk4 : 4 < k := by have := C.hk; have := C.d2; omega
  -- the agents at the home
  have hA : ∀ i : Fin k, 4 ≤ i.val → Al E c0 (τ + 1) i ∧ qq E c0 (τ + 1) i = .N (s1 u) (θ + 1) none ∧
      Ps E c0 (τ + 1) i = h := by
    intro i hi
    obtain ⟨a1, a2, a3⟩ := p.A i hi
    have U : Up E c0 τ i := (up_iff C).2 ⟨a1, fun h' => C.hg (a3.symm.trans h'.2)⟩
    have hr : Rl E c0 d τ i = (.N (s1 u) (θ + 1) none, none) := by
      rw [rl_one hW ho.1 a2 fun _ => a3]
      unfold rule1
      simp only [s1]
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    obtain ⟨b1, b2, -, b4⟩ := stay_put C U hr
    exact ⟨b4, b1, b2.trans a3⟩
  -- an agent on the excursion: its place, its look, its decision
  have hN : ∀ i : Fin k, i.val < 4 → lb E c0 τ i.val = true → ∃ ob, qq E c0 τ i = .N (s1 u) θ ob ∧
      Ps E c0 τ i = pl E.G h d u (raw i.val θ) ∧
      (Up E c0 τ i → (Y (u.r.length + 1) (raw i.val θ) = u.r.length + 1 →
        ob1 E c0 u θ τ i ob = some (obT E.G h d u)) ∧
        ((act1 i.val (s1 u) θ (ob1 E c0 u θ τ i ob) (full u.r (u.o d) (ob1 E c0 u θ τ i ob))
          (u.r.length + 1) .go = Rl E c0 d τ i) →
          PhN E.G h d u (θ + 1) i.val (qq E c0 (τ + 1) i) (Ps E c0 (τ + 1) i) (En E c0 (τ + 1) i))) := by
    intro i hi hL
    obtain ⟨ob, a1, a2, a3, a4, a5⟩ := p.phN hi hL
    refine ⟨ob, a1, a2, fun U => ?_⟩
    have hl := look C p hi U a2 a3 (ob1 E c0 u θ τ i ob) rfl
    exact ⟨hl.1, fun hr => go_on C hR U a2 a3 a4 a5 hl hr.symm⟩
  have hY0 : pl E.G h d u 0 = h := by
    unfold pl; rw [show Y (u.r.length + 1) 0 = 0 by simp [Y], xn_zero]
  have hrl : ∀ i : Fin k, i.val < 4 → lb E c0 τ i.val = true → ∀ ob, qq E c0 τ i = .N (s1 u) θ ob →
      Rl E c0 d τ i = _ := fun i hi hL ob hq => rl_pat hW ho.1 hi hq (fun h0 => by
        obtain ⟨_, -, a2, -⟩ := hN i hi hL
        rw [a2, h0]; simp only [raw]; exact hY0) (by omega)
  have hnewL : ∀ i : Fin k, i.val < 4 → lb E c0 (τ + 1) i.val = true → Up E c0 τ i ∧
      lb E c0 τ i.val = true := by
    intro i hi hL
    obtain ⟨b1, b2⟩ := lb_iff.1 hL
    have U := al_up b1
    refine ⟨U, lb_iff.2 ⟨((up_iff C).1 U).1, ?_⟩⟩
    rcases p.B i hi ((up_iff C).1 U).1 with h2 | h2 | h2 | h2
    · obtain ⟨ob, h2, _⟩ := h2; rw [h2]; rfl
    · obtain ⟨-, q, h3, -⟩ := step_K C ((up_iff C).1 U).1 h2; rw [h3] at b2; simp [isN] at b2
    · obtain ⟨q, h3, -⟩ := id h2
      rw [(step_X C ((up_iff C).1 U).1 h2).2.1, h3] at b2; simp [isN] at b2
    · rw [step_J C U h2] at b2; simp [isN] at b2
  have hback : ∀ m < 4, lb E c0 (τ + 1) m = true → lb E c0 τ m = true :=
    fun m hm hL => (hnewL ⟨m, by omega⟩ hm hL).2
  -- it is enough to treat the agents on the excursion
  have hB : (∀ i : Fin k, i.val < 4 → lb E c0 τ i.val = true → Up E c0 τ i →
      PhA E c0 h d u (θ + 1) (τ + 1) i) →
      ∀ i : Fin k, i.val < 4 → Up E c0 τ i → PhA E c0 h d u (θ + 1) (τ + 1) i := by
    intro H i hi U
    have ha := ((up_iff C).1 U).1
    rcases p.B i hi ha with h2 | h2 | h2 | h2
    · refine H i hi (lb_iff.2 ⟨ha, ?_⟩) U
      obtain ⟨ob, h2, _⟩ := h2; rw [h2]; rfl
    · exact .inr (.inr (.inl (step_K C ha h2).2))
    · have := step_X C ha h2
      right; right; left; rw [this.2.1, this.2.2]; exact h2
    · exact .inr (.inr (.inr (step_J C U h2)))
  rcases Nat.eq_zero_or_pos θ with rfl | hpos
  · -- the first round
    have hZ := p.Z rfl
    have hgo : ∀ i : Fin k, i.val < 4 → Up E c0 τ i ∧
        PhN E.G h d u (0 + 1) i.val (qq E c0 (τ + 1) i) (Ps E c0 (τ + 1) i) (En E c0 (τ + 1) i) := by
      intro i hi
      have hL := hZ i.val hi
      obtain ⟨ob, a1, a2, a3⟩ := hN i hi hL
      have hv : Ps E c0 τ i = h := by rw [a2]; simp only [raw]; exact hY0
      have U : Up E c0 τ i := (up_iff C).2 ⟨(lb_iff.1 hL).1, fun h' => C.hg (hv.symm.trans h'.2)⟩
      exact ⟨U, (a3 U).2 (hrl i hi hL ob a1).symm⟩
    have hB' := hB fun i hi _ _ => .inl (hgo i hi).2
    refine ⟨⟨hA, fun i hi ha => hB' i hi (al_up ha), fun h' => by omega, ?_⟩, hB', hback⟩
    intro j t ht hjt
    obtain rfl : j = 0 := by omega
    obtain rfl : t = 0 := by omega
    right
    have hK : kb E c0 (τ + 1) = false := by
      by_contra h'
      rw [Bool.not_eq_false, kb_iff (i := ⟨2, by omega⟩) rfl] at h'
      obtain ⟨ob, h1, -⟩ := (hgo ⟨2, by omega⟩ (by simp)).2
      rw [h1] at h'; simp [isK] at h'
    have hl : ∀ m < 4, lb E c0 (τ + 1) m = true ∨ (off m 0 = 1 ∧ hb E h d u 0 1 = true) := by
      intro m hm
      obtain ⟨U, ob, h1, h2, -⟩ := hgo ⟨m, by omega⟩ hm
      by_cases ha : Al E c0 (τ + 1) ⟨m, by omega⟩
      · exact .inl ((lb_iff (i := ⟨m, by omega⟩)).2 ⟨ha, by rw [h1]; rfl⟩)
      · right
        have hh := not_not.1 (fun h' => ha ((step_up C U).2.2.2.2 h'))
        have h3 : raw m (0 + 1) = 0 + off m 0 := by
          have := raw_win m 0 0 (by omega); simpa using this
        have h4 : pl E.G h d u (raw m (0 + 1)) = E.g := h2.symm.trans hh.2
        have h5 : off m 0 = 0 ∨ off m 0 = 1 := by interval_cases m <;> simp [off]
        rcases h5 with h5 | h5
        · rw [h3, h5, hY0] at h4; exact absurd h4 C.hg
        · refine ⟨h5, ?_⟩
          rw [h3, h5] at h4
          simpa [hb] using h4
    have e0 := (hl 0 (by omega)).resolve_right (by simp [off])
    have e1 := (hl 1 (by omega)).resolve_right (by simp [off])
    have e2 := hl 2 (by omega)
    have e3 := hl 3 (by omega)
    have h2 := hb_near C hR 0 1
    have h0 := hb_near C hR 0 0
    rw [e0, e1, hK]
    by_cases h1 : hb E h d u 0 1 = true
    · have hall : ∀ m, off m 0 = 1 → m < 4 → lb E c0 (τ + 1) m = decide (E.active τ = false) := by
        intro m hm hm4
        obtain ⟨U, ob, q1, q2, -⟩ := hgo ⟨m, by omega⟩ hm4
        have h3 : raw m (0 + 1) = 0 + off m 0 := by
          have := raw_win m 0 0 (by omega); simpa using this
        have h4 : Ps E c0 (τ + 1) ⟨m, by omega⟩ = E.g := by
          rw [q2]
          show pl E.G h d u (raw m (0 + 1)) = E.g
          rw [h3, hm]; simpa [hb] using h1
        rw [Bool.eq_iff_iff, decide_eq_true_eq]
        have := lb_iff (E := E) (c0 := c0) (τ := τ + 1) (i := ⟨m, by omega⟩)
        rw [show m = (⟨m, by omega⟩ : Fin k).val from rfl, this, (step_up C U).2.2.2]
        unfold Hit
        rw [h4, q1]
        simp [isN]
      rw [hall 2 (by simp [off]) (by omega), hall 3 (by simp [off]) (by omega), h1]
      cases decide (E.active τ = false) <;> simp [inv4]
    · rw [e2.resolve_right (fun h => h1 h.2), e3.resolve_right (fun h => h1 h.2)]
      simp [inv4]
  · -- a round of a window
    obtain ⟨j, t, ht, rfl⟩ : ∃ j t, t < 5 ∧ θ = 5 * j + t + 1 :=
      ⟨(θ - 1) / 5, (θ - 1) % 5, by omega, by omega⟩
    have hd1 : (5 * j + t + 1 - 1) / 5 = j := by omega
    have hd2 : (5 * j + t + 1 - 1) % 5 = t := by omega
    rcases p.S j t ht rfl with hF | hI
    · -- somebody claims already
      obtain ⟨⟨i0, hi0, ha0, hx0⟩, hF1, hF2⟩ := hF
      have hB' := hB fun i hi hL _ => by rw [hF1 _ hi] at hL; simp at hL
      refine ⟨⟨hA, fun i hi ha => hB' i hi (al_up ha), fun h' => by omega, ?_⟩, hB', hback⟩
      intro _ _ _ _
      left
      have hx := step_X C ha0 hx0
      refine ⟨⟨i0, hi0, hx.1, by rw [hx.2.1, hx.2.2]; exact hx0⟩, ?_, ?_⟩
      · intro m hm
        by_contra h'
        rw [Bool.not_eq_false] at h'
        have := hback m hm h'
        rw [hF1 m hm] at this; simp at this
      · by_contra h'
        rw [Bool.not_eq_false, kb_iff (i := ⟨2, by omega⟩) rfl] at h'
        have U := al_up h'.1
        have ha := ((up_iff C).1 U).1
        rcases p.B ⟨2, by omega⟩ (by simp) ha with h2 | h2 | h2 | h2
        · obtain ⟨ob, h2, _⟩ := h2
          have := (lb_iff (E := E) (c0 := c0) (τ := τ) (i := ⟨2, by omega⟩)).2 ⟨ha, by rw [h2]; rfl⟩
          rw [hF1 2 (by omega)] at this; simp at this
        · obtain ⟨-, q, e, h3, -⟩ := h2
          have := (kb_iff (E := E) (c0 := c0) (τ := τ) (i := ⟨2, by omega⟩) rfl).2 ⟨ha, by rw [h3]; rfl⟩
          rw [hF2] at this; simp at this
        · obtain ⟨q, h3, -⟩ := id h2
          rw [(step_X C ha h2).2.1, h3] at h'; simp [isK] at h'
        · rw [step_J C U h2] at h'; simp [isK] at h'
    · -- the finite check
      set l := lk (lb E c0 τ 0) (lb E c0 τ 1) (lb E c0 τ 2) (lb E c0 τ 3) with hl
      set hf := lh (hb E h d u j 0) (hb E h d u j 1) (hb E h d u j 2) (hb E h d u j 3) with hhf
      set eq := decide (pl E.G h d u j = pl E.G h d u (j + 2)) with heq
      have hck := ck_all ⟨t, ht⟩ _ _ _ _ _ _ _ _ (hb E h d u j 3) eq (E.active τ) hI
        (hb_near C hR j 0) (hb_near C hR j 1) (hb_near C hR j 2) (fun _ => by
          constructor
          · by_contra h'
            simp only [hb, heq, Bool.not_eq_false, Bool.and_eq_true, Bool.not_eq_true',
              decide_eq_true_eq, decide_eq_false_iff_not] at h'
            exact h'.2 (h'.1.1.trans h'.1.2.symm)
          · by_contra h'
            simp only [hb, heq, Bool.not_eq_false, Bool.and_eq_true, bne_iff_ne, ne_eq,
              decide_eq_true_eq] at h'
            obtain ⟨h1, h2⟩ := h'
            rw [Nat.add_zero, h1] at h2
            exact h2 rfl)
      simp only [← hl, ← hhf] at hck
      have hlm : ∀ m < 4, l m = lb E c0 τ m := fun m hm => lk_lb τ hm
      have hfm : ∀ m < 4, hf m = decide (pl E.G h d u (j + m) = E.g) := fun m hm => lh_hb u j hm
      have hraw : ∀ i, raw i (5 * j + t + 1) = j + off i t := fun i => raw_win i j t ht
      have hraw' : ∀ i, raw i (5 * j + t + 1 + 1) = j + nof i t := fun i => raw_nxt i j t ht
      have hoff : ∀ i, off i t < 4 := fun i => lt_of_le_of_lt (off_le i t) (by omega)
      have hnof : ∀ i, nof i t < 4 := fun i => by have := nof_le i t ht; have := off_le i t; omega
      have hHit : ∀ m < 4, (Hit E τ (pl E.G h d u (j + m)) ↔ (E.active τ && hf m) = true) := by
        intro m hm; rw [hfm m hm]; unfold Hit; simp
      have hacts : ∀ i : Fin k, i.val < 4 → (acts t l hf (E.active τ) i.val = true ↔
          lb E c0 τ i.val = true ∧ Up E c0 τ i) := by
        intro i hi
        unfold acts
        rw [hlm _ hi, Bool.and_eq_true, Bool.not_eq_true']
        constructor
        · rintro ⟨h1, h2⟩
          obtain ⟨ob, -, a2, -⟩ := hN i hi h1
          refine ⟨h1, (up_iff C).2 ⟨(lb_iff.1 h1).1, ?_⟩⟩
          rw [a2, hraw, hHit _ (hoff _), h2]; simp
        · rintro ⟨h1, h2⟩
          obtain ⟨ob, -, a2, -⟩ := hN i hi h1
          have := ((up_iff C).1 h2).2
          rw [a2, hraw, hHit _ (hoff _), Bool.not_eq_true] at this
          exact ⟨h1, this⟩
      set Dd : ℕ → Dc := fun m => dc m t l (kb E c0 τ) eq with hDd
      unfold ck at hck
      rw [Bool.and_eq_true, all4_iff] at hck
      obtain ⟨hsound, hrest⟩ := hck
      -- the decision of the agent is the decision of the check
      have hdec : ∀ i : Fin k, i.val < 4 → lb E c0 τ i.val = true → Up E c0 τ i →
          ∀ ob, qq E c0 τ i = .N (s1 u) (5 * j + t + 1) ob →
          Rl E c0 d τ i = act1 i.val (s1 u) (5 * j + t + 1) (ob1 E c0 u (5 * j + t + 1) τ i ob)
            (full u.r (u.o d) (ob1 E c0 u (5 * j + t + 1) τ i ob)) (u.r.length + 1) (Dd i.val) := by
        intro i hi hL U ob hq
        rw [hrl i hi hL ob hq, ite_eq_right (by omega), hd1, hd2]
        congr 1
        obtain ⟨ob2, b1, b2, b3⟩ := hN i hi hL
        have : ob2 = ob := by rw [hq] at b1; injection b1 with _ _ b1; exact b1.symm
        subst this
        refine dc_congr hi ht ?_ ?_ ?_
        · intro q hq4 hqi hoq
          have hqk : q < k := by omega
          have := PR_mate C (i := i) (j := ⟨q, hqk⟩) (fun h' => hqi (congrArg Fin.val h')) U isN rfl
          rw [Bool.eq_iff_iff, hlm q hq4]
          rw [show q = (⟨q, hqk⟩ : Fin k).val from rfl, this, lb_iff]
          constructor
          · rintro ⟨h1, -, h2⟩; exact ⟨h1, h2⟩
          · rintro ⟨h1, h2⟩
            obtain ⟨_, -, b4, -⟩ := hN ⟨q, hqk⟩ hq4 (lb_iff.2 ⟨h1, h2⟩)
            refine ⟨h1, ?_, h2⟩
            rw [b4, b2, hraw, hraw]
            show pl E.G h d u (j + off q t) = _
            rw [hoq]
        · rintro hi3 rfl
          have := PR_mate C (i := i) (j := ⟨2, by omega⟩)
            (fun h' => by have := congrArg Fin.val h'; simp at this; omega) U isK rfl
          rw [Bool.eq_iff_iff]
          rw [show (2 : ℕ) = (⟨2, by omega⟩ : Fin k).val from rfl, this, kb_iff (i := ⟨2, by omega⟩) rfl]
          constructor
          · rintro ⟨h1, -, h2⟩; exact ⟨h1, h2⟩
          · rintro ⟨h1, h2⟩
            refine ⟨h1, ?_, h2⟩
            rcases p.B ⟨2, by omega⟩ (by simp) h1 with h3 | h3 | h3 | h3
            · obtain ⟨_, h3, _⟩ := h3; rw [h3] at h2; simp [isK] at h2
            · obtain ⟨-, _, _, -, -, h3, -⟩ := h3; rw [h3, b2, hi3]
            · obtain ⟨_, h3, _⟩ := h3; rw [h3] at h2; simp [isK] at h2
            · rw [h3] at h2; simp [isK] at h2
        · rintro hi2 rfl
          have hrw : raw i.val (5 * j + 4 + 1) = j + 1 := by rw [hraw, hi2]; rfl
          have hob := (b3 U).1
          rw [hrw] at hob
          obtain ⟨p1, c1, c2, c3⟩ := prt_pl hR (a := j + 1) (b := j) (by omega) (by omega)
            (pl_near C.hl hR (by omega)).symm hob
          obtain ⟨p2, c4, c5, c6⟩ := prt_pl hR (a := j + 1) (b := j + 2) (by omega) (by omega)
            (pl_near C.hl hR (by omega)) hob
          rw [c1, c4, heq, Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, Option.some.injEq, ← c3, ← c6]
          exact ⟨fun h' => by rw [h'], fun h' => nb_inj c2 c5 h'⟩
      -- what the agents on the excursion do
      have hall : ∀ i : Fin k, i.val < 4 → lb E c0 τ i.val = true → Up E c0 τ i →
          PhA E c0 h d u (5 * j + t + 1 + 1) (τ + 1) i ∧
          (Dd i.val = .go → isN (some (qq E c0 (τ + 1) i)) = true ∧
            Ps E c0 (τ + 1) i = pl E.G h d u (j + nof i.val t)) ∧
          (Dd i.val ≠ .go → isN (some (qq E c0 (τ + 1) i)) = false) ∧
          (isK (some (qq E c0 (τ + 1) i)) = true ↔ Dd i.val = .news) ∧
          (Dd i.val = .news → Al E c0 (τ + 1) i) ∧
          (tells (Dd i.val) = true → Al E c0 (τ + 1) i ∧
            PhX E.G E.g (qq E c0 (τ + 1) i) (Ps E c0 (τ + 1) i)) := by
        intro i hi hL U
        obtain ⟨ob, b1, b2, b3⟩ := hN i hi hL
        have hr := hdec i hi hL U ob b1
        have hs := hsound i.val hi
        rw [(hacts i hi).2 ⟨hL, U⟩] at hs
        simp only [Bool.not_true, Bool.false_or] at hs
        change sound t hf i.val (Dd i.val) = true at hs
        have hob := (b3 U).1
        generalize ob1 E c0 u (5 * j + t + 1) τ i ob = ob' at hr hob b3
        rcases hD : Dd i.val with _ | _ | _ | v
        · rw [hD] at hr
          have h1 := (b3 U).2 hr.symm
          have h2 := h1
          obtain ⟨_, h3, h4, -⟩ := h2
          refine ⟨.inl h1, fun _ => ⟨by rw [h3]; rfl, by rw [h4, hraw']⟩, fun h => absurd rfl h, ?_, by simp, by simp [tells]⟩
          rw [h3]; simp [isK]
        · rw [hD] at hr
          have h1 := (stay_put C U hr).1
          refine ⟨.inr (.inr (.inr h1)), by simp, fun _ => by rw [h1]; rfl, by rw [h1]; simp [isK], by simp, by simp [tells]⟩
        · rw [hD] at hr hs
          simp only [sound, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hs
          obtain ⟨⟨⟨s0, s1'⟩, s2⟩, rfl, hi2⟩ := hs
          rw [hfm _ (by omega), decide_eq_true_eq] at s0
          rw [hfm _ (by omega), decide_eq_false_iff_not] at s1' s2
          have hrw : raw i.val (5 * j + 4 + 1) = j + 1 := by rw [hraw, hi2]; rfl
          rw [hrw] at hob b2
          obtain ⟨p1, c1, c2, c3⟩ := prt_pl hR (a := j + 1) (b := j) (by omega) (by omega)
            (pl_near C.hl hR (by omega)).symm hob
          obtain ⟨p2, c4, c5, c6⟩ := prt_pl hR (a := j + 1) (b := j + 2) (by omega) (by omega)
            (pl_near C.hl hR (by omega)) hob
          simp only [act1, hd1] at hr
          rw [c1, c4] at hr
          obtain ⟨a1, a2, a3, a4⟩ := step_up C U
          rw [hr, b2, moveTo_eq _ c5] at a2 a3
          rw [hr] at a1
          simp only at a1 a2 a3
          have hv : Ps E c0 (τ + 1) i = pl E.G h d u (j + 2) := by rw [a2, c6]
          have hbk : nb E.G (pl E.G h d u (j + 2)) (rv E.G (pl E.G h d u (j + 1)) p2) =
              pl E.G h d u (j + 1) := by rw [← c6]; exact nb_rv c5
          have hrw3 : raw 3 (5 * j + 4 + 1 + 1) = j + 2 := by rw [hraw']; rfl
          refine ⟨.inr (.inl ⟨hi2, p1, _, by rw [a1]; rfl, a3, by rw [hrw3, hv], by rw [hv]; exact s2,
            ?_, ?_, ?_, ?_⟩), by simp, fun _ => by rw [a1]; rfl, by rw [a1]; simp [isK],
            fun _ => a4.2 fun h => s2 (hv.symm.trans h.2), by simp [tells]⟩
          · rw [hv, ← c6]; exact rv_lt c5
          · rw [hv, hbk]; exact s1'
          · rw [hv, hbk]; exact c2
          · rw [hv, hbk, c3]; exact s0
        · rw [hD] at hr hs
          simp only [sound, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hs
          obtain ⟨⟨⟨s0, s1'⟩, s2⟩, s3⟩ := hs
          rw [hfm _ (by omega), decide_eq_true_eq] at s0
          rw [hfm _ (hoff _), decide_eq_false_iff_not] at s1'
          have hrw := hraw i.val
          rw [hrw] at hob b2
          obtain ⟨p1, c1, c2, c3⟩ := prt_pl hR (a := j + off i.val t) (b := j + v) (by omega) (by omega)
            (fun h' => s1' (h'.trans s0)) hob
          simp only [act1, hd1] at hr
          rw [hrw, c1] at hr
          obtain ⟨a1, a2, -, a4⟩ := stay_put C U hr
          have hx : PhX E.G E.g (qq E c0 (τ + 1) i) (Ps E c0 (τ + 1) i) :=
            ⟨p1, a1, by rw [a2, b2]; exact s1', by rw [a2, b2]; exact c2, by rw [a2, b2, c3]; exact s0⟩
          exact ⟨.inr (.inr (.inl hx)), by simp, fun _ => by rw [a1]; rfl, by rw [a1]; simp [isK], by simp, fun _ => ⟨a4, hx⟩⟩
      have hB' := hB fun i hi hL U => (hall i hi hL U).1
      refine ⟨⟨hA, fun i hi ha => hB' i hi (al_up ha), fun h' => by omega, ?_⟩, hB', hback⟩
      have hstay : ∀ m < 4, stay t l hf (kb E c0 τ) eq (E.active τ) m = lb E c0 (τ + 1) m := by
        intro m hm
        have hmk : m < k := by omega
        rw [Bool.eq_iff_iff]
        unfold stay
        rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true']
        have e1 := hacts ⟨m, hmk⟩ hm
        have e2 := lb_iff (E := E) (c0 := c0) (τ := τ + 1) (i := ⟨m, hmk⟩)
        simp only at e1 e2
        rw [e1, e2]
        constructor
        · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
          obtain ⟨-, h5, -⟩ := hall ⟨m, hmk⟩ hm h1 h2
          obtain ⟨h6, h7⟩ := h5 h3
          refine ⟨(step_up C h2).2.2.2.2 ?_, h6⟩
          rw [h7, hHit _ (hnof _)]
          show ¬ (E.active τ && hf (nof m t)) = true
          rw [h4]; simp
        · rintro ⟨h1, h2⟩
          obtain ⟨U, hL⟩ := hnewL ⟨m, hmk⟩ hm (e2.2 ⟨h1, h2⟩)
          obtain ⟨-, h5, h6, -⟩ := hall ⟨m, hmk⟩ hm hL U
          have h7 : Dd m = .go := by
            by_contra h'
            have := h6 h'
            rw [h2] at this; simp at this
          refine ⟨⟨⟨hL, U⟩, h7⟩, ?_⟩
          have h8 := (step_up C U).2.2.2.1 h1
          rw [(h5 h7).2, hHit _ (hnof _), Bool.not_eq_true] at h8
          exact h8
      have hnk : newk t l hf (kb E c0 τ) eq (E.active τ) = kb E c0 (τ + 1) := by
        rw [Bool.eq_iff_iff]
        unfold newk
        have h2k : 2 < k := by omega
        have e1 := hacts ⟨2, h2k⟩ (by simp)
        simp only at e1
        rw [Bool.and_eq_true, decide_eq_true_eq, e1, kb_iff (i := ⟨2, h2k⟩) rfl]
        constructor
        · rintro ⟨⟨h1, h2⟩, h3⟩
          obtain ⟨-, -, -, h5, h6, -⟩ := hall ⟨2, h2k⟩ (by simp) h1 h2
          exact ⟨h6 h3, h5.2 h3⟩
        · rintro ⟨h1, h2⟩
          have U := al_up h1
          have ha := ((up_iff C).1 U).1
          have hL : lb E c0 τ 2 = true := by
            refine (lb_iff (i := ⟨2, h2k⟩)).2 ⟨ha, ?_⟩
            rcases p.B ⟨2, h2k⟩ (by simp) ha with h3 | h3 | h3 | h3
            · obtain ⟨_, h3, _⟩ := h3; rw [h3]; rfl
            · obtain ⟨-, q, h3, -⟩ := step_K C ha h3; rw [h3] at h2; simp [isK] at h2
            · obtain ⟨q, h4, -⟩ := id h3
              rw [(step_X C ha h3).2.1, h4] at h2; simp [isK] at h2
            · rw [step_J C U h3] at h2; simp [isK] at h2
          obtain ⟨-, -, -, h5, -⟩ := hall ⟨2, h2k⟩ (by simp) hL U
          exact ⟨⟨hL, U⟩, h5.1 h2⟩
      intro j' t' ht' hjt
      rw [Bool.or_eq_true] at hrest
      rcases hrest with hin | hcl
      · right
        unfold after at hin
        rw [hstay 0 (by omega), hstay 1 (by omega), hstay 2 (by omega), hstay 3 (by omega), hnk] at hin
        split_ifs at hin with h4
        · obtain rfl : j' = j := by omega
          obtain rfl : t' = t + 1 := by omega
          exact hin
        · obtain rfl : j' = j + 1 := by omega
          obtain rfl : t' = 0 := by omega
          have hs : ∀ m, hb E h d u (j + 1) m = hb E h d u j (m + 1) := by
            intro m; unfold hb; rw [show j + 1 + m = j + (m + 1) by ring]
          rw [hs, hs, hs]
          exact hin
      · left
        simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true, all4_iff, any4_iff] at hcl
        obtain ⟨⟨h1, h2⟩, h3⟩ := hcl
        refine ⟨?_, fun m hm => by rw [← hstay m hm]; exact h1 m hm, by rw [← hnk]; exact h2⟩
        rcases h3 with h3 | ⟨m, hm, h3, h4⟩
        · have h2k : 2 < k := by omega
          obtain ⟨h4, h5⟩ := (kb_iff (i := ⟨2, h2k⟩) rfl).1 h3
          rcases p.B ⟨2, h2k⟩ (by simp) h4 with h6 | h6 | h6 | h6
          · obtain ⟨_, h6, _⟩ := h6; rw [h6] at h5; simp [isK] at h5
          · exact ⟨⟨2, h2k⟩, by simp, step_K C h4 h6⟩
          · obtain ⟨_, h6, _⟩ := h6; rw [h6] at h5; simp [isK] at h5
          · rw [h6] at h5; simp [isK] at h5
        · have hmk : m < k := by omega
          obtain ⟨h5, h6⟩ := (hacts ⟨m, hmk⟩ hm).1 h3
          obtain ⟨-, -, -, -, -, h7⟩ := hall ⟨m, hmk⟩ hm h5 h6
          exact ⟨⟨m, hmk⟩, hm, h7 h4⟩

end

section

variable {n D k : ℕ} {G : PortGraph (Fin n) D} {h : Fin n} {d : ℕ}
variable {E : Env n D k} {c0 : Config n k}

/-- Everybody is at the home and starts an excursion of the first phase. -/
def Sy1 (E : Env n D k) (c0 : Config n k) (h : Fin n) (u : Ou) (t : ℕ) : Prop :=
  ∀ i, Al E c0 t i ∧ qq E c0 t i = .N (s1 u) 0 none ∧ Ps E c0 t i = h

/-- The start of the second phase. -/
abbrev sg2 : Sg := ⟨1, st0, [], 0, 0⟩

/-- The second phase starts: an agent of the pattern stands beside the hole for good. -/
def St2 (E : Env n D k) (c0 : Config n k) (h : Fin n) (t : ℕ) : Prop :=
  (∀ i : Fin k, 4 ≤ i.val → Al E c0 t i ∧ qq E c0 t i = .N sg2 0 none ∧ Ps E c0 t i = h) ∧
  (∀ i : Fin k, i.val < 4 → Al E c0 t i → PhX E.G E.g (qq E c0 t i) (Ps E c0 t i) ∨ qq E c0 t i = .J) ∧
  ∃ i : Fin k, i.val < 4 ∧ Al E c0 t i ∧ PhX E.G E.g (qq E c0 t i) (Ps E c0 t i)

/-- The node `v` is visited between the rounds `t` and `t'`. -/
def Seen (E : Env n D k) (c0 : Config n k) (t t' : ℕ) (v : Fin n) : Prop :=
  ∃ s, t ≤ s ∧ s ≤ t' ∧ ∃ i, Al E c0 s i ∧ Ps E c0 s i = v

/-- The states of the first phase. -/
def Gd1 (G : PortGraph (Fin n) D) (h : Fin n) (d : ℕ) (u : Ou) (q : Q) : Prop :=
  (∃ θ ob, θ ≤ 10 * (u.r.length + 1) ∧ q = .N (s1 u) θ ob ∧ (ob = none ∨ ob = some (obT G h d u))) ∨
  (∃ p v, p < G.degree v ∧ (q = .K p ∨ q = .X p)) ∨ q = .J

theorem phA_gd {u : Ou} {θ τ : ℕ} (hθ : θ ≤ 10 * (u.r.length + 1)) {i : Fin k}
    (hp : PhA E c0 h d u θ τ i) : Gd1 E.G h d u (qq E c0 τ i) := by
  rcases hp with ⟨ob, h1, -, -, h2, -⟩ | ⟨-, p, e, h1, -, -, -, -, -, h2, -⟩ | ⟨p, h1, -, h2, -⟩ | h1
  · exact .inl ⟨θ, ob, hθ, h1, h2⟩
  · exact .inr (.inl ⟨p, _, h2, .inl h1⟩)
  · exact .inr (.inl ⟨p, _, h2, .inr h1⟩)
  · exact .inr (.inr h1)

theorem nx_open {ok : Fin n → Prop} {u : Ou} (ho : Opn G ok h d u) :
    nx G ok h d u = adv d u (some (rec G h d u)) := by unfold nx; exact ite_eq_left ho

theorem nx_closed {ok : Fin n → Prop} {u : Ou} (ho : ¬ Opn G ok h d u) :
    nx G ok h d u = adv d u none := by unfold nx; exact ite_eq_right ho

theorem pat_run (C : Ctx E c0 h d) {ok : Fin n → Prop} {u : Ou} (hW : Wok E.G ok h u.r)
    (ho : Opn E.G ok h d u) {t : ℕ} (S : Sy1 E c0 h u t) :
    ∀ θ ≤ 10 * (u.r.length + 1), P1 E c0 h d u θ (t + θ) := by
  intro θ
  induction θ with
  | zero =>
    intro _
    rw [Nat.add_zero]
    refine ⟨fun i _ => S i, fun i _ _ => .inl ⟨none, (S i).2.1, ?_, ?_, .inl rfl, ?_⟩, ?_, by omega⟩
    · rw [(S i).2.2]; simp [raw, pl, Y, xn_zero]
    · simp [raw, Y]
    · simp [raw]
    · intro _ m hm
      have hmk : m < k := by have := C.hk; have := C.d2; omega
      exact (lb_iff (i := ⟨m, hmk⟩)).2 ⟨(S _).1, by rw [(S _).2.1]; rfl⟩
  | succ θ ih => intro hθ; exact (pat_step C hW ho (ih (by omega)) (by omega)).1

/-- Nobody is destroyed in the last round of an excursion. -/
theorem last_al (C : Ctx E c0 h d) {ok : Fin n → Prop} {u : Ou} (hW : Wok E.G ok h u.r)
    (ho : Opn E.G ok h d u) {τ : ℕ} (p : P1 E c0 h d u (10 * (u.r.length + 1)) τ) {i : Fin k}
    (U : Up E c0 τ i) : Al E c0 (τ + 1) i := by
  have hN : ∀ ob, qq E c0 τ i = .N (s1 u) (10 * (u.r.length + 1)) ob → Al E c0 (τ + 1) i := by
    intro ob hq
    have hr : (Rl E c0 d τ i).2 = none := by
      rw [rl_one hW ho.1 hq fun h' => absurd h' (by omega)]
      unfold rule1
      simp only []
      rw [ite_eq_left (by trivial)]
      split_ifs <;> rfl
    exact (stay_put C U (q := (Rl E c0 d τ i).1) (Prod.ext rfl hr)).2.2.2
  have ha := ((up_iff C).1 U).1
  by_cases hi : i.val < 4
  · rcases p.B i hi ha with h2 | h2 | h2 | h2
    · obtain ⟨ob, h2, -⟩ := h2; exact hN ob h2
    · exact (step_K C ha h2).1
    · exact (step_X C ha h2).1
    · exact (stay_put C U (q := .J) (by unfold Rl; rw [h2]; rfl)).2.2.2
  · exact hN _ (p.A i (by omega)).2.1

/-- The conclusion of an excursion of the first phase. -/
theorem phase1 (C : Ctx E c0 h d) {u : Ou} (hW : Wok E.G (fun _ => True) h u.r) {t : ℕ}
    (S : Sy1 E c0 h u t) : ∃ T, 1 ≤ T ∧
      ((Sy1 E c0 h (nx E.G (fun _ => True) h d u) (t + T) ∧
        (Opn E.G (fun _ => True) h d u → Seen E c0 t (t + T) (tgt E.G h d u))) ∨ St2 E c0 h (t + T)) ∧
      ∀ s, t ≤ s → s < t + T → ∀ i, Up E c0 s i →
        Gd1 E.G h d u (qq E c0 (s + 1) i) ∨ (s + 1 = t + T ∧ Al E c0 (s + 1) i) := by
  by_cases ho : Opn E.G (fun _ => True) h d u
  swap
  · -- the port is not there
    suffices hS : Sy1 E c0 h (nx E.G (fun _ => True) h d u) (t + 1) by
      refine ⟨1, le_rfl, .inl ⟨hS, fun h' => absurd h' ho⟩, fun s h1 h2 i _ => .inr ⟨by omega, ?_⟩⟩
      obtain rfl : s = t := by omega
      exact (hS i).1
    intro i
    obtain ⟨h1, h2, h3⟩ := S i
    have U : Up E c0 t i := (up_iff C).2 ⟨h1, fun h' => C.hg (h3.symm.trans h'.2)⟩
    have hr : Rl E c0 d t i = (.N (s1 (nx E.G (fun _ => True) h d u)) 0 none, none) := by
      unfold Rl
      rw [h2, h3, nx_closed ho]
      simp only [rule]
      rw [ite_eq_left]
      refine ⟨by trivial, ?_⟩
      rw [dend_eq hW]
      exact not_lt.1 fun h' => ho ⟨h', trivial⟩
    obtain ⟨b1, b2, -, b4⟩ := stay_put C U hr
    exact ⟨b4, b1, b2.trans h3⟩
  have hP := pat_run C hW ho S
  set M := u.r.length + 1 with hM
  have hk4 : 4 < k := by have := C.hk; have := C.d2; omega
  have p := hP (10 * M) le_rfl
  have hback : ∀ m < 4, lb E c0 (t + 10 * M) m = true → ∀ x ≤ 10 * M, lb E c0 (t + (10 * M - x)) m = true := by
    intro m hm h1 x
    induction x with
    | zero => intro _; exact h1
    | succ x ih =>
      intro hx
      refine (pat_step C hW ho (hP (10 * M - (x + 1)) (by omega)) (by omega)).2.2 m hm ?_
      rw [show t + (10 * M - (x + 1)) + 1 = t + (10 * M - x) by omega]
      exact ih (by omega)
  refine ⟨10 * M + 1, by omega, ?_, ?_⟩
  swap
  · intro s h1 h2 i U
    by_cases h3 : s + 1 = t + (10 * M + 1)
    · obtain rfl : s = t + 10 * M := by omega
      exact .inr ⟨h3, last_al C hW ho p U⟩
    left
    obtain ⟨θ, rfl⟩ : ∃ θ, s = t + θ := ⟨s - t, by omega⟩
    by_cases hi : i.val < 4
    · exact phA_gd (by omega) ((pat_step C hW ho (hP θ (by omega)) (by omega)).2.1 i hi U)
    · have := (hP (θ + 1) (by omega)).A i (by omega)
      exact .inl ⟨θ + 1, none, by omega, this.2.1, .inl rfl⟩
  -- the places at the end
  have hrawT : ∀ i < 4, M < raw i (10 * M) ∧ pl E.G h d u (raw i (10 * M)) = h ∧
      Y M (raw i (10 * M)) ≠ M := by
    intro i hi
    have h1 := raw_win i (2 * M - 1) 4 (by omega)
    rw [show 5 * (2 * M - 1) + 4 + 1 = 10 * M by omega] at h1
    have h2 : 1 ≤ off i 4 := by unfold off; split_ifs <;> omega
    have h3 : Y M (raw i (10 * M)) = 0 := by rw [h1]; unfold Y; split_ifs <;> omega
    refine ⟨by omega, ?_, by omega⟩
    unfold pl; rw [← hM, h3, xn_zero]
  have hNN : ∀ i : Fin k, i.val < 4 → lb E c0 (t + 10 * M) i.val = true →
      qq E c0 (t + 10 * M) i = .N (s1 u) (10 * M) (some (obT E.G h d u)) ∧
      Ps E c0 (t + 10 * M) i = h ∧ ob1 E c0 u (10 * M) (t + 10 * M) i (some (obT E.G h d u)) =
        some (obT E.G h d u) := by
    intro i hi hL
    obtain ⟨ob, a1, a2, -, -, a5⟩ := p.phN hi hL
    obtain ⟨b1, b2, b3⟩ := hrawT i.val hi
    rw [a5 b1] at a1
    exact ⟨a1, a2.trans b2, ite_eq_right fun h' => b3 h'.2⟩
  have hhome : ∀ i : Fin k, Al E c0 (t + 10 * M) i → Ps E c0 (t + 10 * M) i = h →
      Up E c0 (t + 10 * M) i := fun i h1 h2 =>
    (up_iff C).2 ⟨h1, fun h' => C.hg (h2.symm.trans h'.2)⟩
  -- what is seen of the pattern
  have hsee : ∀ i : Fin k, Up E c0 (t + 10 * M) i → Ps E c0 (t + 10 * M) i = h → ∀ m < 4, m ≠ i.val →
      isN (PR E c0 (t + 10 * M) i m) = lb E c0 (t + 10 * M) m := by
    intro i U hv m hm hmi
    have hmk : m < k := by omega
    have := PR_mate C (i := i) (j := ⟨m, hmk⟩) (fun h' => hmi (congrArg Fin.val h')) U isN rfl
    rw [Bool.eq_iff_iff, show m = (⟨m, hmk⟩ : Fin k).val from rfl, this, lb_iff]
    constructor
    · rintro ⟨h1, -, h2⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h1, (hNN ⟨m, hmk⟩ hm (lb_iff.2 ⟨h1, h2⟩)).2.1.trans hv.symm, h2⟩
  by_cases hF : ∀ m < 4, lb E c0 (t + 10 * M) m = true
  · -- everybody is back
    left
    constructor
    · intro i
      have hi : Al E c0 (t + 10 * M) i ∧ Ps E c0 (t + 10 * M) i = h ∧ ∃ ob,
          qq E c0 (t + 10 * M) i = .N (s1 u) (10 * M) ob ∧
          (i.val = 0 → ob1 E c0 u (10 * M) (t + 10 * M) i ob = some (obT E.G h d u)) := by
        by_cases hi : i.val < 4
        · obtain ⟨a1, a2, a3⟩ := hNN i hi (hF _ hi)
          exact ⟨(lb_iff.1 (hF _ hi)).1, a2, _, a1, fun _ => a3⟩
        · obtain ⟨a1, a2, a3⟩ := p.A i (by omega)
          exact ⟨a1, a3, _, a2, fun h' => by omega⟩
      obtain ⟨a1, a2, ob, a3, a4⟩ := hi
      have U := hhome i a1 a2
      have hr : Rl E c0 d (t + 10 * M) i = (.N (s1 (nx E.G (fun _ => True) h d u)) 0 none, none) := by
        rw [rl_one hW ho.1 a3 fun _ => a2]
        unfold rule1
        simp only []
        rw [ite_eq_left (by rfl), ite_eq_left]
        · have : rep i.val (ob1 E c0 u (10 * M) (t + 10 * M) i ob) (PR E c0 (t + 10 * M) i) 0 =
              some (obT E.G h d u) := by
            unfold rep
            split_ifs with h0
            · exact a4 h0.symm
            · have h0k : 0 < k := by omega
              obtain ⟨b1, b2, -⟩ := hNN ⟨0, h0k⟩ (by simp) (hF 0 (by omega))
              have := (PR_iff C (i := i) (j := 0)).2 ⟨⟨0, h0k⟩, rfl,
                fun h' => h0 (congrArg Fin.val h'),
                hhome _ ((lb_iff (i := ⟨0, h0k⟩)).1 (hF 0 (by omega))).1 b2, b2.trans a2.symm, rfl⟩
              rw [this, b1]
          show (Q.N ⟨0, adv d u ((rep i.val (ob1 E c0 u (10 * M) (t + 10 * M) i ob)
            (PR E c0 (t + 10 * M) i) 0).map _), [], 0, 0⟩ 0 none, none) = _
          rw [this, nx_open ho]
          rfl
        · rw [all4_iff]
          intro m hm
          by_cases hmi : m = i.val
          · simp [hmi]
          · rw [hsee i U a2 m hm hmi, hF m hm]; simp
      obtain ⟨b1, b2, -, b4⟩ := stay_put C U hr
      exact ⟨b4, b1, b2.trans a2⟩
    · intro _
      have h0k : 0 < k := by omega
      have h1 := hback 0 (by omega) (hF 0 (by omega)) (5 * M - 1) (by omega)
      rw [show 10 * M - (5 * M - 1) = 5 * M + 0 + 1 by omega] at h1
      obtain ⟨ob, -, h2, -⟩ := (hP (5 * M + 0 + 1) (by omega)).phN (i := ⟨0, h0k⟩) (by simp) h1
      refine ⟨t + (5 * M + 0 + 1), by omega, by omega, ⟨0, h0k⟩, (lb_iff.1 h1).1, ?_⟩
      rw [h2, raw_win 0 (5 * M / 5) 0 (by omega) |> fun h => (by rw [show 5 * M / 5 = M by omega] at h; exact h : raw 0 (5 * M + 0 + 1) = M + off 0 0)]
      show pl E.G h d u (M + 0) = _
      unfold pl
      rw [Nat.add_zero, show Y (u.r.length + 1) M = u.r.length + 1 by simp [Y, hM], rw_top]
  · -- somebody is missing
    right
    push Not at hF
    obtain ⟨m0, hm0, hm1⟩ := hF
    rw [ne_eq, Bool.not_eq_true] at hm1
    have hY2 : ∀ v, 1 ≤ v → hb E h d u (2 * M - 1) v = false := by
      intro v hv
      unfold hb pl
      rw [← hM, show Y M (2 * M - 1 + v) = 0 by unfold Y; split_ifs <;> omega, xn_zero]
      exact decide_eq_false C.hg
    have hS := p.S (2 * M - 1) 4 (by omega) (by omega)
    rw [hY2 1 le_rfl, hY2 2 (by omega)] at hS
    have hK : kb E c0 (t + 10 * M) = false := by
      rcases hS with h' | h'
      · exact h'.2.2
      · exact (end4 _ _ _ _ _ _ h').1
    have hh0 : lb E c0 (t + 10 * M) 2 = true → lb E c0 (t + 10 * M) 1 = false →
        pl E.G h d u (2 * M - 1) = E.g := by
      intro h1 h2
      rcases hS with h' | h'
      · rw [h'.2.1 2 (by omega)] at h1; simp at h1
      · have := (end4 _ _ _ _ _ _ h').2.2 (by rw [h1, h2]; rfl)
        simpa [hb] using this
    have hnot : ∀ i : Fin k, Up E c0 (t + 10 * M) i → Ps E c0 (t + 10 * M) i = h → m0 ≠ i.val →
        (all4 fun j => j == i.val || isN (PR E c0 (t + 10 * M) i j)) = true → False := by
      intro i U hv hne h'
      have := all4_iff.1 h' m0 hm0
      rw [hsee i U hv m0 hm0 hne, hm1] at this
      simp [hne] at this
    have hx2 : ∀ i : Fin k, i.val = 2 → lb E c0 (t + 10 * M) 2 = true → lb E c0 (t + 10 * M) 1 = false →
        Al E c0 (t + 10 * M + 1) i ∧
          PhX E.G E.g (qq E c0 (t + 10 * M + 1) i) (Ps E c0 (t + 10 * M + 1) i) := by
      intro i hi h1 h2
      have hL : lb E c0 (t + 10 * M) i.val = true := by rw [hi]; exact h1
      obtain ⟨a1, a2, a3⟩ := hNN i (by omega) hL
      have U := hhome i (lb_iff.1 hL).1 a2
      have hv : pl E.G h d u (2 * M - 1 + 1) = h := by
        unfold pl; rw [← hM, show Y M (2 * M - 1 + 1) = 0 by unfold Y; split_ifs <;> omega, xn_zero]
      obtain ⟨p1, c1, c2, c3⟩ := prt_pl (rw_wok hW ho) (a := 2 * M - 1 + 1) (b := 2 * M - 1)
        (by omega) (by omega) (by rw [hv, hh0 h1 h2]; exact C.hg)
        (ob := some (obT E.G h d u)) (fun _ => rfl)
      have hr : Rl E c0 d (t + 10 * M) i = (.X p1, none) := by
        rw [rl_one hW ho.1 a1 fun _ => a2]
        unfold rule1
        simp only []
        rw [ite_eq_left (by rfl), ite_eq_right (fun h' => hnot i U a2 (by rintro rfl; rw [hm1] at hL; simp at hL) h'),
          ite_eq_left (by omega), ite_eq_left ⟨hi, by rw [hsee i U a2 1 (by omega) (by omega)]; exact h2⟩]
        show (Q.X ((prt (full u.r (u.o d) (ob1 E c0 u (10 * M) (t + 10 * M) i _)) _ _).getD 0), none) = _
        rw [a3, show (10 * (u.r.length + 1) - 1) / 5 = 2 * M - 1 by omega, c1]
        rfl
      obtain ⟨b1, b2, -, b4⟩ := stay_put C U hr
      rw [hv, hh0 h1 h2] at c3
      rw [hv] at c2
      exact ⟨b4, p1, b1, by rw [b2, a2]; exact C.hg, by rw [b2, a2]; exact c2, by rw [b2, a2]; exact c3⟩
    refine ⟨?_, ?_, ?_⟩
    · intro i hi
      obtain ⟨a1, a2, a3⟩ := p.A i hi
      have U := hhome i a1 a3
      have hr : Rl E c0 d (t + 10 * M) i = (.N sg2 0 none, none) := by
        rw [rl_one hW ho.1 a2 fun _ => a3]
        unfold rule1
        simp only []
        rw [ite_eq_left (by rfl), ite_eq_right (fun h' => hnot i U a3 (by omega) h'), ite_eq_right (by omega)]
      obtain ⟨b1, b2, -, b4⟩ := stay_put C U hr
      exact ⟨b4, b1, b2.trans a3⟩
    · intro i hi ha
      have U := al_up (t := t + 10 * M) ha
      have ha' := ((up_iff C).1 U).1
      rcases p.B i hi ha' with h2 | h2 | h2 | h2
      · have hL : lb E c0 (t + 10 * M) i.val = true := by
          obtain ⟨ob, h2, -⟩ := h2
          exact lb_iff.2 ⟨ha', by rw [h2]; rfl⟩
        obtain ⟨a1, a2, a3⟩ := hNN i hi hL
        by_cases hc : i.val = 2 ∧ lb E c0 (t + 10 * M) 1 = false
        · exact .inl (hx2 i hc.1 (hc.1 ▸ hL) hc.2).2
        · right
          have hr : Rl E c0 d (t + 10 * M) i = (.J, none) := by
            rw [rl_one hW ho.1 a1 fun _ => a2]
            unfold rule1
            simp only []
            rw [ite_eq_left (by rfl), ite_eq_right (fun h' => hnot i U a2 (by rintro rfl; rw [hm1] at hL; simp at hL) h'),
              ite_eq_left hi, ite_eq_right]
            rintro ⟨h3, h4⟩
            rw [hsee i U a2 1 (by omega) (by omega)] at h4
            exact hc ⟨h3, h4⟩
          exact (stay_put C U hr).1
      · have := (kb_iff (i := i) h2.1).2 ⟨ha', by obtain ⟨-, q, e, h3, -⟩ := h2; rw [h3]; rfl⟩
        rw [hK] at this; simp at this
      · have := step_X C ha' h2
        left
        show PhX E.G E.g (qq E c0 (t + 10 * M + 1) i) (Ps E c0 (t + 10 * M + 1) i)
        rw [this.2.1, this.2.2]; exact h2
      · exact .inr (step_J C U h2)
    · rcases hS with h' | h'
      · obtain ⟨i, h1, h2, h3⟩ := h'.1
        have := step_X C h2 h3
        exact ⟨i, h1, this.1, by
          show PhX E.G E.g (qq E c0 (t + 10 * M + 1) i) (Ps E c0 (t + 10 * M + 1) i)
          rw [this.2.1, this.2.2]; exact h3⟩
      · rcases (end4 _ _ _ _ _ _ h').2.1 with h4 | h4
        · simp only [Bool.and_eq_true] at h4
          exfalso
          interval_cases m0 <;> simp_all
        · simp only [Bool.and_eq_true, Bool.not_eq_true'] at h4
          exact ⟨⟨2, by omega⟩, by simp, hx2 ⟨2, by omega⟩ rfl h4.1.1 h4.1.2⟩

end

section

variable {n D k : ℕ} {G : PortGraph (Fin n) D} {h : Fin n} {d : ℕ}
variable {E : Env n D k} {c0 : Config n k} {a0 : Fin k} {z : Fin n} {p0 : ℕ}

/-! ## The second phase: the agents of the pattern -/

/-- Agent `a0` stands at `z` beside the hole; the others of the pattern know the hole or are idle. -/
structure Old (E : Env n D k) (c0 : Config n k) (a0 : Fin k) (z : Fin n) (p0 t : ℕ) : Prop where
  lt : a0.val < 4
  al : Al E c0 t a0
  st : qq E c0 t a0 = .X p0
  ps : Ps E c0 t a0 = z
  zg : z ≠ E.g
  dz : p0 < E.G.degree z
  nz : nb E.G z p0 = E.g
  B : ∀ i : Fin k, i.val < 4 → Al E c0 t i → PhX E.G E.g (qq E c0 t i) (Ps E c0 t i) ∨ qq E c0 t i = .J

theorem old_step (C : Ctx E c0 h d) {t : ℕ} (O : Old E c0 a0 z p0 t) : Old E c0 a0 z p0 (t + 1) := by
  have hx := step_X C O.al ⟨p0, O.st, by rw [O.ps]; exact O.zg, by rw [O.ps]; exact O.dz,
    by rw [O.ps]; exact O.nz⟩
  refine ⟨O.lt, hx.1, hx.2.1.trans O.st, hx.2.2.trans O.ps, O.zg, O.dz, O.nz, fun i hi ha => ?_⟩
  have U := al_up ha
  have ha' := ((up_iff C).1 U).1
  rcases O.B i hi ha' with h2 | h2
  · have := step_X C ha' h2
    left; rw [this.2.1, this.2.2]; exact h2
  · exact .inr (step_J C U h2)

/-- A claim that is seen is true, and the claim at `z` is seen. -/
theorem see_X (C : Ctx E c0 h d) {t : ℕ} (O : Old E c0 a0 z p0 t) {i : Fin k} (hi : 4 ≤ i.val)
    (U : Up E c0 t i) (p : ℕ) :
    ((any4 fun j => isX p (PR E c0 t i j)) = true →
      p < E.G.degree (Ps E c0 t i) ∧ nb E.G (Ps E c0 t i) p = E.g) ∧
    (Ps E c0 t i = z → p = p0 → (any4 fun j => isX p (PR E c0 t i j)) = true) := by
  have hk := i.isLt
  constructor
  · intro h1
    obtain ⟨j, hj, h2⟩ := any4_iff.1 h1
    have := PR_mate C (i := i) (j := ⟨j, by omega⟩)
      (fun h' => by have := congrArg Fin.val h'; simp at this; omega) U (isX p) rfl
    obtain ⟨b1, b2, b3⟩ := this.1 h2
    rcases O.B _ hj b1 with ⟨q, c1, -, c2, c3⟩ | c1
    · rw [c1] at b3
      have : p = q := by simpa [isX] using b3
      rw [this, ← b2]; exact ⟨c2, c3⟩
    · rw [c1] at b3; simp [isX] at b3
  · rintro h1 rfl
    refine any4_iff.2 ⟨a0.val, O.lt, ?_⟩
    refine (PR_mate C (i := i) (j := a0)
      (fun h' => by have := congrArg Fin.val h'; have := O.lt; omega) U (isX p) rfl).2
      ⟨O.al, O.ps.trans h1.symm, by rw [O.st]; simp [isX]⟩

theorem see_A (C : Ctx E c0 h d) {t : ℕ} (O : Old E c0 a0 z p0 t) {i : Fin k} (hi : 4 ≤ i.val)
    (U : Up E c0 t i) :
    ((any4 fun j => isA (PR E c0 t i j)) = true → Ps E c0 t i ≠ E.g) ∧
    (Ps E c0 t i = z → (any4 fun j => isA (PR E c0 t i j)) = true) := by
  have hk := i.isLt
  constructor
  · intro h1
    obtain ⟨j, hj, h2⟩ := any4_iff.1 h1
    have := PR_mate C (i := i) (j := ⟨j, by omega⟩)
      (fun h' => by have := congrArg Fin.val h'; simp at this; omega) U isA rfl
    obtain ⟨b1, b2, b3⟩ := this.1 h2
    rcases O.B _ hj b1 with ⟨q, c1, c2, -⟩ | c1
    · rw [← b2]; exact c2
    · rw [c1] at b3; simp [isA] at b3
  · intro h1
    refine any4_iff.2 ⟨a0.val, O.lt, ?_⟩
    exact (PR_mate C (i := i) (j := a0)
      (fun h' => by have := congrArg Fin.val h'; have := O.lt; omega) U isA rfl).2
      ⟨O.al, O.ps.trans h1.symm, by rw [O.st]; rfl⟩

/-! ## One excursion of the pair and the marker -/

/-- The agent belongs to the pair. -/
abbrev Pr (σ : Sg) (i : ℕ) : Prop := i = e2 σ ∨ i = e3 σ

/-- The true walk of agent `i`. -/
def rw2 (G : PortGraph (Fin n) D) (h : Fin n) (d : ℕ) (σ : Sg) (i : ℕ) : Wk :=
  if i = 4 then mkw σ
  else if i = e2 σ ∨ i = e3 σ then (if σ.g = 0 then σ.ou.r else Rw G h d σ.ou)
  else []

/-- The place of agent `i` at the clock `θ`. -/
def plc (G : PortGraph (Fin n) D) (h : Fin n) (d : ℕ) (σ : Sg) (i θ : ℕ) : Fin n :=
  if i = e3 σ ∧ σ.g = 2 ∧ θ = N0 σ + 1 then nb G (tgt G h d σ.ou) σ.s
  else xn G h (rw2 G h d σ i) (idx (rw2 G h d σ i).length (N0 σ) θ)

/-- An excursion of the second phase can start. -/
structure EH (E : Env n D k) (h : Fin n) (d : ℕ) (σ : Sg) : Prop where
  ph : σ.ph = 1
  W : Wok E.G (fun v => v ≠ E.g) h σ.ou.r
  o : σ.ou.o d < E.G.degree (nd E.G h σ.ou.r)
  Wm : Wok E.G (fun v => v ≠ E.g) h (mkw σ)
  g2 : σ.g ≤ 2
  hs : σ.g = 2 → σ.s < E.G.degree (tgt E.G h d σ.ou)

/-- What an agent of the pair has seen after the clock `N0`. -/
structure Obs (E : Env n D k) (h : Fin n) (d : ℕ) (z : Fin n) (p0 : ℕ) (σ : Sg) (i θ : ℕ) (b : Ob) :
    Prop where
  b1 : σ.g ≠ 0 → b.b = rv E.G (nd E.G h σ.ou.r) (σ.ou.o d) ∧ b.dg = E.G.degree (tgt E.G h d σ.ou)
  b0 : σ.g = 0 → b.b = 0 ∧ ∃ v, b.dg = E.G.degree v
  g0 : σ.g = 0 → b.sm = decide (nd E.G h (mkw σ) = nd E.G h σ.ou.r) ∧
    (b.an = true → tgt E.G h d σ.ou = E.g) ∧ (nd E.G h σ.ou.r = z → σ.ou.o d = p0 → b.an = true)
  g1 : σ.g = 1 → b.sm = decide (nd E.G h (mkw σ) = tgt E.G h d σ.ou) ∧
    (b.an = true → tgt E.G h d σ.ou ≠ E.g) ∧ (tgt E.G h d σ.ou = z → b.an = true)
  g3 : σ.g = 2 → i = e3 σ → N0 σ + 1 < θ → (b.an = true → tgt E.G h d σ.ou = E.g) ∧
    (nb E.G (tgt E.G h d σ.ou) σ.s = z → tgt E.G h d σ.ou = E.g → b.an = true)

/-- Agent `i` is on the excursion. -/
def Ag (E : Env n D k) (h : Fin n) (d : ℕ) (z : Fin n) (p0 : ℕ) (σ : Sg) (θ i : ℕ) (q : Q) (v : Fin n)
    (en : Option ℕ) : Prop :=
  ∃ ob, q = .N σ θ ob ∧ v = plc E.G h d σ i θ ∧
    (Pr σ i → (θ ≤ N0 σ → ob = none) ∧ (N0 σ < θ → ∃ b, ob = some b ∧ Obs E h d z p0 σ i θ b)) ∧
    (¬ Pr σ i → ob = none) ∧
    (Pr σ i → σ.g ≠ 0 → σ.ou.r.length + 1 ≤ θ → θ ≤ N0 σ →
      en = some (rv E.G (nd E.G h σ.ou.r) (σ.ou.o d))) ∧
    (i = e3 σ → σ.g = 2 → θ = N0 σ + 1 → en = some (rv E.G (tgt E.G h d σ.ou) σ.s))

theorem rw2_len (σ : Sg) (i : ℕ) : (rw2 G h d σ i).length ≤ N0 σ := by
  unfold rw2 N0
  split_ifs
  · omega
  · omega
  · rw [rw_length]; omega
  · simp

theorem idx_facts {l m θ : ℕ} (hl : l ≤ m) (_hθ : θ < 2 * m + 2) :
    idx l m θ ≤ l ∧ idx l m (θ + 1) ≤ l ∧ idx l m θ ≤ idx l m (θ + 1) + 1 ∧
      idx l m (θ + 1) ≤ idx l m θ + 1 ∧ (idx l m (θ + 1) < idx l m θ → m < θ) := by
  unfold idx; split_ifs <;> omega

theorem idx_mid {l m : ℕ} (hl : l ≤ m) : idx l m m = l ∧ idx l m (m + 1) = l ∧ idx l m (m + 2) = l ∧
    idx l m (2 * m + 2) = 0 ∧ idx l m 0 = 0 := by
  unfold idx; refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> split_ifs <;> omega

theorem pr_ne4 {σ : Sg} {i : ℕ} (hp : Pr σ i) : i ≠ 4 := by
  rcases hp with rfl | rfl <;> simp only [e2, e3] <;> omega

theorem rw2_pr {σ : Sg} {i : ℕ} (hp : Pr σ i) :
    rw2 G h d σ i = if σ.g = 0 then σ.ou.r else Rw G h d σ.ou := by
  unfold rw2; rw [ite_eq_right (pr_ne4 hp), ite_eq_left hp]

theorem rw2_four (σ : Sg) : rw2 G h d σ 4 = mkw σ := by simp [rw2]

theorem wok_true {g : Fin n} {v : Fin n} {r : Wk} (hr : Wok G (fun v => v ≠ g) v r) :
    Wok G (fun _ => True) v r := wok_mono (fun _ _ => trivial) hr

theorem rw2_wok {σ : Sg} (H : EH E h d σ) (i : ℕ) : Wok E.G (fun _ => True) h (rw2 E.G h d σ i) := by
  unfold rw2
  split_ifs
  · exact wok_true H.Wm
  · exact wok_true H.W
  · exact rw_wok (wok_true H.W) ⟨H.o, trivial⟩
  · trivial

theorem plc_N0 {σ : Sg} (i : ℕ) : plc G h d σ i (N0 σ) = nd G h (rw2 G h d σ i) := by
  unfold plc
  rw [ite_eq_right (by omega), (idx_mid (rw2_len σ i)).1, xn_top _ _ le_rfl]

theorem nd_rw (u : Ou) : nd G h (Rw G h d u) = tgt G h d u := by rw [Rw, nd_append]; rfl

theorem rl_two (_C : Ctx E c0 h d) {σ : Sg} (H : EH E h d σ) {θ τ : ℕ} {i : Fin k} {ob : Option Ob}
    (hq : qq E c0 τ i = .N σ θ ob) (h0 : θ = 0 → Ps E c0 τ i = h) :
    Rl E c0 d τ i = rule2 d i.val σ θ ob (E.G.degree (Ps E c0 τ i)) ((En E c0 τ i).getD 0)
      (PR E c0 τ i) := by
  unfold Rl
  rw [hq]
  simp only [rule]
  rw [ite_eq_right, ite_eq_right (by rw [H.ph]; omega)]
  rintro ⟨h1, h2⟩
  rw [h0 h1, dend_eq H.W] at h2
  have := H.o
  omega

/-- The look of an agent. -/
theorem look2 (C : Ctx E c0 h d) {σ : Sg} (H : EH E h d σ) {θ τ : ℕ} (O : Old E c0 a0 z p0 τ)
    {i i4 : Fin k} (hi : 4 ≤ i.val) (h4 : i4.val = 4) (U : Up E c0 τ i) (hm : Al E c0 τ i4)
    (A4 : Ag E h d z p0 σ θ i4.val (qq E c0 τ i4) (Ps E c0 τ i4) (En E c0 τ i4)) {ob : Option Ob}
    (hv : Ps E c0 τ i = plc E.G h d σ i.val θ)
    (a1 : Pr σ i.val → (θ ≤ N0 σ → ob = none) ∧
      (N0 σ < θ → ∃ b, ob = some b ∧ Obs E h d z p0 σ i.val θ b))
    (a2 : ¬ Pr σ i.val → ob = none)
    (a3 : Pr σ i.val → σ.g ≠ 0 → σ.ou.r.length + 1 ≤ θ → θ ≤ N0 σ →
      En E c0 τ i = some (rv E.G (nd E.G h σ.ou.r) (σ.ou.o d)))
    (a4 : i.val = e3 σ → σ.g = 2 → θ = N0 σ + 1 → En E c0 τ i = some (rv E.G (tgt E.G h d σ.ou) σ.s))
    (ob' : Option Ob) (hob : ob' = see d i.val σ θ ob (E.G.degree (Ps E c0 τ i))
      ((En E c0 τ i).getD 0) (PR E c0 τ i)) :
    (Pr σ i.val → (θ + 1 ≤ N0 σ → ob' = none) ∧
      (N0 σ < θ + 1 → ∃ b, ob' = some b ∧ Obs E h d z p0 σ i.val (θ + 1) b)) ∧
    (¬ Pr σ i.val → ob' = none) := by
  constructor
  · intro hp
    constructor
    · intro h1
      rw [hob, see, ite_eq_right (by omega), ite_eq_right (by omega)]
      exact (a1 hp).1 (by omega)
    · intro h1
      by_cases hθ : θ = N0 σ
      · subst hθ
        rw [hob, see, ite_eq_left ⟨hp, rfl⟩]
        refine ⟨_, rfl, ?_⟩
        rw [plc_N0, rw2_pr hp] at hv
        have hsm : isN (PR E c0 τ i 4) = decide (nd E.G h (mkw σ) = Ps E c0 τ i) := by
          obtain ⟨ob4, c1, c2, -⟩ := A4
          rw [h4, plc_N0, rw2_four] at c2
          have := PR_mate C (i := i) (j := i4) (fun h' => pr_ne4 hp (by rw [← h', h4])) U isN rfl
          rw [h4] at this
          rw [Bool.eq_iff_iff, this, decide_eq_true_eq, c1, c2]
          exact ⟨fun h => h.2.1, fun h => ⟨hm, h, rfl⟩⟩
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · intro hg
          rw [ite_eq_right hg, nd_rw] at hv
          refine ⟨?_, by rw [hv]⟩
          show (if σ.g = 0 then 0 else (En E c0 τ i).getD 0) = _
          rw [ite_eq_right hg, a3 hp hg (by unfold N0; omega) le_rfl]
          rfl
        · intro hg
          exact ⟨ite_eq_left hg, _, rfl⟩
        · intro hg
          rw [ite_eq_left hg] at hv
          have hx := see_X C O hi U (σ.ou.o d)
          simp only [hg, ite_true]
          rw [hv] at hx hsm
          exact ⟨hsm, fun h' => (hx.1 h').2, hx.2⟩
        · intro hg
          rw [ite_eq_right (by omega), nd_rw] at hv
          have hx := see_A C O hi U
          rw [hv] at hx hsm
          simp only [hg]
          exact ⟨hsm, hx.1, hx.2⟩
        · intro _ _ h'; omega
      · obtain ⟨b, hb, B⟩ := (a1 hp).2 (by omega)
        by_cases hc : i.val = e3 σ ∧ σ.g = 2 ∧ θ = N0 σ + 1
        · rw [hob, see, ite_eq_right (by omega), ite_eq_left hc, hb]
          refine ⟨_, rfl, B.b1, B.b0, fun hg => by omega, fun hg => by omega, fun _ _ _ => ?_⟩
          have hs := H.hs hc.2.1
          have hv' : Ps E c0 τ i = nb E.G (tgt E.G h d σ.ou) σ.s := by
            rw [hv]; exact ite_eq_left hc
          have hx := see_X C O hi U (rv E.G (tgt E.G h d σ.ou) σ.s)
          have hbk := nb_rv hs
          rw [hv'] at hx
          show ((any4 fun j => isX ((En E c0 τ i).getD 0) (PR E c0 τ i j)) = true → _) ∧ _
          rw [a4 hc.1 hc.2.1 hc.2.2]
          refine ⟨fun h' => hbk.symm.trans (hx.1 h').2, fun h1 h2 => hx.2 h1 ?_⟩
          have h3 := rv_lt hs
          rw [h1] at h3 hbk
          exact nb_inj h3 O.dz (by rw [hbk, O.nz, h2])
        · rw [hob, see, ite_eq_right (by omega), ite_eq_right hc]
          exact ⟨b, hb, B.b1, B.b0, B.g0, B.g1, fun h1 h2 h3 => B.g3 h1 h2 (by
            by_contra h4; exact hc ⟨h2, h1, by omega⟩)⟩
  · intro hp
    rw [hob, see, ite_eq_right (fun h' => hp h'.1), ite_eq_right (fun h' => hp (.inr h'.1))]
    exact a2 hp

/-- **One round of an excursion of the second phase.** -/
theorem exc_step (C : Ctx E c0 h d) {σ : Sg} (H : EH E h d σ) {θ τ : ℕ} (O : Old E c0 a0 z p0 τ)
    {i i4 : Fin k} (hi : 4 ≤ i.val) (h4 : i4.val = 4) (U : Up E c0 τ i) (hm : Al E c0 τ i4)
    (A4 : Ag E h d z p0 σ θ i4.val (qq E c0 τ i4) (Ps E c0 τ i4) (En E c0 τ i4))
    (A : Ag E h d z p0 σ θ i.val (qq E c0 τ i) (Ps E c0 τ i) (En E c0 τ i)) (hθ : θ < 2 * N0 σ + 2) :
    Ag E h d z p0 σ (θ + 1) i.val (qq E c0 (τ + 1) i) (Ps E c0 (τ + 1) i) (En E c0 (τ + 1) i) := by
  obtain ⟨ob, hq, hv, a1, a2, a3, a4⟩ := A
  have hlen := rw2_len (G := E.G) (h := h) (d := d) σ i.val
  obtain ⟨m1, m2, m3, m4, m5⟩ := idx_mid hlen
  have h0 : θ = 0 → Ps E c0 τ i = h := by
    rintro rfl
    rw [hv]; unfold plc; rw [ite_eq_right (by omega), m5, xn_zero]
  have hr := rl_two C H hq h0
  obtain ⟨hl1, hl2⟩ := look2 C H O hi h4 U hm A4 hv a1 a2 a3 a4 _ rfl
  unfold rule2 at hr
  simp only [] at hr
  rw [ite_eq_right (by omega)] at hr
  generalize see d i.val σ θ ob (E.G.degree (Ps E c0 τ i)) ((En E c0 τ i).getD 0) (PR E c0 τ i) = ob'
    at hr hl1 hl2
  obtain ⟨s1', s2, s3, -⟩ := step_up C U
  rw [hr] at s1' s2 s3
  simp only at s1' s2 s3
  have htop : ∀ {j : ℕ}, i.val = e3 σ → σ.g = 2 → (rw2 E.G h d σ i.val).length ≤ j →
      xn E.G h (rw2 E.G h d σ i.val) j = tgt E.G h d σ.ou := by
    intro j he hg hj
    rw [xn_top _ _ hj, rw2_pr (.inr he), ite_eq_right (by omega), nd_rw]
  by_cases hc1 : i.val = e3 σ ∧ σ.g = 2 ∧ θ = N0 σ
  · -- to the neighbour
    obtain ⟨he, hg, rfl⟩ := hc1
    have hv' : Ps E c0 τ i = tgt E.G h d σ.ou := by
      rw [hv, plc_N0, rw2_pr (.inr he), ite_eq_right (by omega), nd_rw]
    rw [ite_eq_left ⟨he, hg, rfl⟩, hv', moveTo_eq _ (H.hs hg)] at s2 s3
    refine ⟨ob', s1', ?_, hl1, hl2, fun _ _ _ h' => by omega, fun _ _ _ => s3⟩
    rw [s2]; unfold plc; rw [ite_eq_left ⟨he, hg, rfl⟩]
  by_cases hc2 : i.val = e3 σ ∧ σ.g = 2 ∧ θ = N0 σ + 1
  · -- back from the neighbour
    obtain ⟨he, hg, rfl⟩ := hc2
    have hv' : Ps E c0 τ i = nb E.G (tgt E.G h d σ.ou) σ.s := by
      rw [hv]; exact ite_eq_left ⟨he, hg, rfl⟩
    rw [ite_eq_right hc1, ite_eq_left ⟨he, hg, rfl⟩, hv', a4 he hg rfl] at s2 s3
    simp only [Option.getD_some] at s2 s3
    rw [moveTo_eq _ (rv_lt (H.hs hg)), nb_rv (H.hs hg)] at s2
    refine ⟨ob', s1', ?_, hl1, hl2, fun _ _ _ h' => by omega, fun _ _ h' => by omega⟩
    rw [s2]; unfold plc; rw [ite_eq_right (by omega), m3, htop he hg le_rfl]
  · -- along the walk
    rw [ite_eq_right hc1, ite_eq_right hc2] at s2 s3
    have hmy : (myw d i.val σ ob').length = (rw2 E.G h d σ i.val).length := by
      unfold myw rw2
      split_ifs <;> simp [full, Rw]
    rw [hmy] at s2 s3
    obtain ⟨f1, f2, f3, f4, f5⟩ := idx_facts hlen hθ
    have hv' : Ps E c0 τ i = xn E.G h (rw2 E.G h d σ i.val)
        (idx (rw2 E.G h d σ i.val).length (N0 σ) θ) := by
      rw [hv]; exact ite_eq_right hc2
    rw [hv'] at s2 s3
    obtain ⟨g1, g2, g3⟩ := move_ok (W := myw d i.val σ ob') (rw2_wok H i.val) f1 f2 f3 f4 (by
      intro m
      unfold myw rw2
      split_ifs
      · rfl
      · rfl
      · exact full_fst _ _ _ _ _ _
      · rfl) (by
      intro hlt
      have h5 := f5 hlt
      by_cases hp : Pr σ i.val
      · by_cases hg : σ.g = 0
        · rw [rw2_pr hp, ite_eq_left hg]
          unfold myw
          rw [ite_eq_right (pr_ne4 hp), ite_eq_left hp, ite_eq_left hg]
        · obtain ⟨b, hb, B⟩ := (hl1 hp).2 (by omega)
          generalize idx (rw2 E.G h d σ i.val).length (N0 σ) (θ + 1) = m
          rw [rw2_pr hp, ite_eq_right hg]
          unfold myw
          rw [ite_eq_right (pr_ne4 hp), ite_eq_left hp, ite_eq_right hg]
          exact full_snd _ _ _ _ _ _ (.inr (by rw [hb]; exact (B.b1 hg).1))
      · unfold myw rw2
        by_cases h6 : i.val = 4
        · rw [ite_eq_left h6, ite_eq_left h6]
        · rw [ite_eq_right h6, ite_eq_right h6, ite_eq_right hp, ite_eq_right hp]) (En E c0 τ i)
    refine ⟨ob', s1', ?_, hl1, hl2, ?_, fun h1 h2 h3 => absurd ⟨h1, h2, by omega⟩ hc1⟩
    · rw [s2, g1]; unfold plc; rw [ite_eq_right (fun h' => hc1 ⟨h'.1, h'.2.1, by omega⟩)]
    · intro hp hg h1 h2
      have hle : (rw2 E.G h d σ i.val).length = σ.ou.r.length + 1 := by
        rw [rw2_pr hp, ite_eq_right hg, rw_length]
      have hi1 : idx (rw2 E.G h d σ i.val).length (N0 σ) (θ + 1) = σ.ou.r.length + 1 := by
        unfold idx; rw [ite_eq_left h2]; omega
      by_cases h3 : σ.ou.r.length + 1 ≤ θ
      · have hi2 : idx (rw2 E.G h d σ i.val).length (N0 σ) θ = σ.ou.r.length + 1 := by
          unfold idx; rw [ite_eq_left (by omega)]; omega
        rw [s3, g3 (by omega)]
        exact a3 hp hg h3 (by omega)
      · have hi2 : idx (rw2 E.G h d σ i.val).length (N0 σ) θ = σ.ou.r.length := by
          unfold idx; rw [ite_eq_left (by omega)]; omega
        rw [s3, g2 (by omega), hi2, rw2_pr hp, ite_eq_right hg]
        simp [Rw]

end

section

variable {n D k : ℕ} {G : PortGraph (Fin n) D} {h : Fin n} {d : ℕ}
variable {E : Env n D k} {c0 : Config n k} {a0 : Fin k} {z : Fin n} {p0 : ℕ}

/-- The states of the second phase, for the common state `σ`. -/
def Gd2 (G : PortGraph (Fin n) D) (σ : Sg) (q : Q) : Prop :=
  (∃ θ ob, θ ≤ 2 * N0 σ + 2 ∧ q = .N σ θ ob ∧
    ∀ b : Ob, ob = some b → (b.b = 0 ∨ ∃ v, b.b < G.degree v) ∧ ∃ v, b.dg = G.degree v) ∨
  (∃ p v, p < G.degree v ∧ (q = .K p ∨ q = .X p)) ∨ q = .J

theorem ag_gd {σ : Sg} (H : EH E h d σ) {θ i : ℕ} {q : Q} {v : Fin n} {en : Option ℕ}
    (hθ : θ ≤ 2 * N0 σ + 2) (A : Ag E h d z p0 σ θ i q v en) : Gd2 E.G σ q := by
  obtain ⟨ob, h1, -, h2, h3, -⟩ := A
  refine .inl ⟨θ, ob, hθ, h1, fun b hb => ?_⟩
  by_cases hp : Pr σ i
  · by_cases h4 : θ ≤ N0 σ
    · rw [(h2 hp).1 h4] at hb; simp at hb
    · obtain ⟨b', h5, B⟩ := (h2 hp).2 (by omega)
      rw [h5] at hb
      obtain rfl := Option.some.inj hb
      by_cases hg : σ.g = 0
      · exact ⟨.inl (B.b0 hg).1, (B.b0 hg).2⟩
      · refine ⟨.inr ⟨tgt E.G h d σ.ou, ?_⟩, _, (B.b1 hg).2⟩
        rw [(B.b1 hg).1]; exact rv_lt H.o
  · rw [h3 hp] at hb; simp at hb

/-- **The conclusion of an excursion of the second phase.** -/
theorem exc2 (C : Ctx E c0 h d) {σ : Sg} (H : EH E h d σ) {t : ℕ} (O : Old E c0 a0 z p0 t)
    {i4 i2 i3 : Fin k} (h4 : i4.val = 4) (h2 : i2.val = e2 σ) (h3 : i3.val = e3 σ)
    (hs : ∀ i : Fin k, 4 ≤ i.val → Al E c0 t i → qq E c0 t i = .N σ 0 none ∧ Ps E c0 t i = h)
    (l4 : Al E c0 t i4) (l2 : Al E c0 t i2) (l3 : Al E c0 t i3) :
    ∃ o2 o3 : Option Ob, Old E c0 a0 z p0 (t + (2 * N0 σ + 3)) ∧
      (∀ i : Fin k, 4 ≤ i.val → Al E c0 (t + (2 * N0 σ + 3)) i →
        qq E c0 (t + (2 * N0 σ + 3)) i = .N (concl d σ o2 o3) 0 none ∧
          Ps E c0 (t + (2 * N0 σ + 3)) i = h) ∧
      (∀ i : Fin k, 4 ≤ i.val → Al E c0 t i → ¬ Pr σ i.val → Al E c0 (t + (2 * N0 σ + 3)) i) ∧
      (o2 = none → σ.g ≠ 0 ∧ tgt E.G h d σ.ou = E.g) ∧
      (∀ b, o2 = some b → Obs E h d z p0 σ (e2 σ) (2 * N0 σ + 2) b ∧
        Al E c0 (t + (2 * N0 σ + 3)) i2) ∧
      (o2 ≠ none → o3 = none → σ.g = 2 ∧ nb E.G (tgt E.G h d σ.ou) σ.s = E.g) ∧
      (∀ b, o3 = some b → Obs E h d z p0 σ (e3 σ) (2 * N0 σ + 2) b ∧
        Al E c0 (t + (2 * N0 σ + 3)) i3) ∧
      (σ.g ≠ 0 → tgt E.G h d σ.ou ≠ E.g →
        Seen E c0 t (t + (2 * N0 σ + 3)) (tgt E.G h d σ.ou)) ∧
      ∀ s, t ≤ s → s < t + (2 * N0 σ + 3) → ∀ i, Up E c0 s i → Gd2 E.G σ (qq E c0 (s + 1) i) ∨
        (s + 1 = t + (2 * N0 σ + 3) ∧ Al E c0 (s + 1) i) := by
  have hne := C.hg
  have hplT : ∀ i, plc E.G h d σ i (2 * N0 σ + 2) = h := by
    intro i; unfold plc
    rw [ite_eq_right (by omega), (idx_mid (rw2_len σ i)).2.2.2.1, xn_zero]
  have hpl4 : ∀ θ, plc E.G h d σ 4 θ ≠ E.g := by
    intro θ; unfold plc
    rw [ite_eq_right (by simp only [e3]; omega), rw2_four]
    exact xn_ok (ok := fun v => v ≠ E.g) hne H.Wm _
  -- the run
  have hrun : ∀ θ ≤ 2 * N0 σ + 2, Old E c0 a0 z p0 (t + θ) ∧ Al E c0 (t + θ) i4 ∧
      ∀ i : Fin k, 4 ≤ i.val → Al E c0 (t + θ) i →
        Ag E h d z p0 σ θ i.val (qq E c0 (t + θ) i) (Ps E c0 (t + θ) i) (En E c0 (t + θ) i) := by
    intro θ
    induction θ with
    | zero =>
      intro _
      rw [Nat.add_zero]
      refine ⟨O, l4, fun i hi ha => ⟨none, (hs i hi ha).1, ?_, fun _ => ⟨fun _ => rfl, fun h => by omega⟩,
        fun _ => rfl, fun _ _ h => by omega, fun _ _ h => by omega⟩⟩
      rw [(hs i hi ha).2]; unfold plc
      rw [ite_eq_right (by omega), (idx_mid (rw2_len σ i.val)).2.2.2.2, xn_zero]
    | succ θ ih =>
      intro hθ
      obtain ⟨a1, a2, a3⟩ := ih (by omega)
      have A4 := a3 i4 (by omega) a2
      have hstep : ∀ i : Fin k, 4 ≤ i.val → Up E c0 (t + θ) i → _ := fun i hi U =>
        exc_step C H a1 hi h4 U a2 A4 (a3 i hi ((up_iff C).1 U).1) (by omega)
      refine ⟨old_step C a1, ?_, fun i hi ha => hstep i hi (al_up ha)⟩
      have U4 : Up E c0 (t + θ) i4 := by
        refine (up_iff C).2 ⟨a2, fun h' => ?_⟩
        obtain ⟨_, -, hv, -⟩ := A4
        rw [hv, h4] at h'; exact hpl4 _ h'.2
      obtain ⟨_, -, hv, -⟩ := hstep i4 (by omega) U4
      refine (step_up C U4).2.2.2.2 fun h' => ?_
      rw [hv, h4] at h'; exact hpl4 _ h'.2
  have hAg : ∀ θ < 2 * N0 σ + 2, ∀ i : Fin k, 4 ≤ i.val → Up E c0 (t + θ) i →
      Ag E h d z p0 σ (θ + 1) i.val (qq E c0 (t + θ + 1) i) (Ps E c0 (t + θ + 1) i)
        (En E c0 (t + θ + 1) i) := fun θ hθ i hi U => by
    obtain ⟨a1, a2, a3⟩ := hrun θ (by omega)
    exact exc_step C H a1 hi h4 U a2 (a3 i4 (by omega) a2) (a3 i hi ((up_iff C).1 U).1) hθ
  have hPs : ∀ θ ≤ 2 * N0 σ + 2, ∀ i : Fin k, 4 ≤ i.val → Al E c0 (t + θ) i →
      Ps E c0 (t + θ) i = plc E.G h d σ i.val θ := fun θ hθ i hi ha => by
    obtain ⟨_, -, hv, -⟩ := (hrun θ hθ).2.2 i hi ha; exact hv
  -- an agent whose places are safe survives
  have hsafe : ∀ i : Fin k, 4 ≤ i.val → Al E c0 t i → (∀ θ, plc E.G h d σ i.val θ ≠ E.g) →
      ∀ θ ≤ 2 * N0 σ + 2, Al E c0 (t + θ) i := by
    intro i hi ha hp θ
    induction θ with
    | zero => intro _; exact ha
    | succ θ ih =>
      intro hθ
      have h1 := ih (by omega)
      have U : Up E c0 (t + θ) i := (up_iff C).2 ⟨h1, fun h' => hp θ (by
        rw [← hPs θ (by omega) i hi h1]; exact h'.2)⟩
      obtain ⟨_, -, hv, -⟩ := hAg θ (by omega) i hi U
      exact (step_up C U).2.2.2.2 fun h' => hp (θ + 1) (hv.symm.trans h'.2)
  have hpair : ∀ i, Pr σ i → (σ.g ≠ 0 → tgt E.G h d σ.ou ≠ E.g) →
      (i = e3 σ → σ.g = 2 → nb E.G (tgt E.G h d σ.ou) σ.s ≠ E.g) →
      ∀ θ, plc E.G h d σ i θ ≠ E.g := by
    intro i hp h5 h6 θ
    unfold plc
    split_ifs with hc
    · exact h6 hc.1 hc.2.1
    · rw [rw2_pr hp]
      split_ifs with hg
      · exact xn_ok (ok := fun v => v ≠ E.g) hne H.W _
      · exact xn_ok (ok := fun v => v ≠ E.g) hne (rw_wok H.W ⟨H.o, h5 hg⟩) _
  -- if the waiting agent is alive, so is the other, unless the neighbour is the hole
  have hboth : (σ.g = 2 → nb E.G (tgt E.G h d σ.ou) σ.s ≠ E.g) → ∀ θ ≤ 2 * N0 σ + 2,
      Al E c0 (t + θ) i2 → Al E c0 (t + θ) i3 := by
    intro h5
    have heq : ∀ θ, plc E.G h d σ (e3 σ) θ = E.g → plc E.G h d σ (e2 σ) θ = E.g := by
      intro θ h6
      unfold plc at h6 ⊢
      split_ifs at h6 with hc
      · exact absurd h6 (h5 hc.2.1)
      · rw [ite_eq_right (by simp only [e2, e3]; omega)]
        rw [rw2_pr (.inr rfl)] at h6
        rw [rw2_pr (.inl rfl)]; exact h6
    intro θ
    induction θ with
    | zero => intro _ _; exact l3
    | succ θ ih =>
      intro hθ ha
      have U2 := al_up (t := t + θ) ha
      have b2 := (up_iff C).1 U2
      have b3 := ih (by omega) b2.1
      have q2 := hPs θ (by omega) i2 (by rw [h2]; simp only [e2]; omega) b2.1
      have q3 := hPs θ (by omega) i3 (by rw [h3]; simp only [e3]; omega) b3
      rw [h2] at q2; rw [h3] at q3
      have U3 : Up E c0 (t + θ) i3 := (up_iff C).2 ⟨b3, fun h' => b2.2 ⟨h'.1, by
        rw [q2]; exact heq θ (q3.symm.trans h'.2)⟩⟩
      obtain ⟨_, -, v2, -⟩ := hAg θ (by omega) i2 (by rw [h2]; simp only [e2]; omega) U2
      obtain ⟨_, -, v3, -⟩ := hAg θ (by omega) i3 (by rw [h3]; simp only [e3]; omega) U3
      rw [h2] at v2; rw [h3] at v3
      exact (step_up C U3).2.2.2.2 fun h' => (step_up C U2).2.2.2.1 ha ⟨h'.1, by
        rw [v2]; exact heq _ (v3.symm.trans h'.2)⟩
  obtain ⟨OT, l4T, AT⟩ := hrun (2 * N0 σ + 2) le_rfl
  have hhome : ∀ i : Fin k, 4 ≤ i.val → Al E c0 (t + (2 * N0 σ + 2)) i →
      Ps E c0 (t + (2 * N0 σ + 2)) i = h ∧ Up E c0 (t + (2 * N0 σ + 2)) i := by
    intro i hi ha
    have h5 : Ps E c0 (t + (2 * N0 σ + 2)) i = h := (hPs _ le_rfl i hi ha).trans (hplT _)
    exact ⟨h5, (up_iff C).2 ⟨ha, fun h' => hne (h5.symm.trans h'.2)⟩⟩
  -- the reports
  have hrep : ∀ ij : Fin k, Pr σ ij.val → ∃ o : Option Ob,
      (∀ b, o = some b → Obs E h d z p0 σ ij.val (2 * N0 σ + 2) b ∧ Al E c0 (t + (2 * N0 σ + 2)) ij) ∧
      (o = none → ¬ Al E c0 (t + (2 * N0 σ + 2)) ij) ∧
      ∀ i : Fin k, 4 ≤ i.val → Al E c0 (t + (2 * N0 σ + 2)) i → ∀ ob,
        qq E c0 (t + (2 * N0 σ + 2)) i = .N σ (2 * N0 σ + 2) ob →
        rep i.val ob (PR E c0 (t + (2 * N0 σ + 2)) i) ij.val = o := by
    intro ij hp
    have hij : 4 ≤ ij.val := by rcases hp with h' | h' <;> rw [h'] <;> simp only [e2, e3] <;> omega
    by_cases ha : Al E c0 (t + (2 * N0 σ + 2)) ij
    · obtain ⟨ob, b1, -, b2, -⟩ := AT ij hij ha
      obtain ⟨b, b3, B⟩ := (b2 hp).2 (by omega)
      refine ⟨some b, fun b' hb => by obtain rfl := Option.some.inj hb; exact ⟨B, ha⟩, by simp,
        fun i hi hai ob' hq => ?_⟩
      unfold rep
      split_ifs with hc
      · obtain rfl : ij = i := Fin.ext hc
        rw [b1] at hq; injection hq with _ _ hq; rw [← hq, b3]
      · have := (PR_iff C (i := i) (j := ij.val)).2 ⟨ij, rfl, fun h' => hc (congrArg Fin.val h'),
          (hhome ij hij ha).2, (hhome ij hij ha).1.trans (hhome i hi hai).1.symm, rfl⟩
        rw [this, b1, b3]
    · refine ⟨none, by simp, fun _ => ha, fun i hi hai ob' hq => ?_⟩
      unfold rep
      split_ifs with hc
      · obtain rfl : ij = i := Fin.ext hc
        exact absurd hai ha
      · cases hpr : PR E c0 (t + (2 * N0 σ + 2)) i ij.val with
        | none => rfl
        | some q =>
          obtain ⟨j', c1, -, c2, -⟩ := (PR_iff C).1 hpr
          obtain rfl : j' = ij := Fin.ext c1
          exact absurd ((up_iff C).1 c2).1 ha
  obtain ⟨o2, r1, r2, r3⟩ := hrep i2 (by rw [h2]; exact .inl rfl)
  obtain ⟨o3, r4, r5, r6⟩ := hrep i3 (by rw [h3]; exact .inr rfl)
  have hlast : ∀ i : Fin k, 4 ≤ i.val → Al E c0 (t + (2 * N0 σ + 2)) i →
      Al E c0 (t + (2 * N0 σ + 3)) i ∧ qq E c0 (t + (2 * N0 σ + 3)) i = .N (concl d σ o2 o3) 0 none ∧
        Ps E c0 (t + (2 * N0 σ + 3)) i = h := by
    intro i hi ha
    obtain ⟨hv, U⟩ := hhome i hi ha
    obtain ⟨ob, b1, -⟩ := AT i hi ha
    have hr : Rl E c0 d (t + (2 * N0 σ + 2)) i = (.N (concl d σ o2 o3) 0 none, none) := by
      rw [rl_two C H b1 fun h' => absurd h' (by omega)]
      unfold rule2
      simp only []
      rw [ite_eq_left (by trivial), see, ite_eq_right (by omega), ite_eq_right (by omega), ← h2, ← h3,
        r3 i hi ha ob b1, r6 i hi ha ob b1]
    obtain ⟨c1, c2, -, c4⟩ := stay_put C U hr
    exact ⟨c4, c1, c2.trans hv⟩
  have hback : ∀ i : Fin k, Al E c0 (t + (2 * N0 σ + 3)) i → Al E c0 (t + (2 * N0 σ + 2)) i :=
    fun i ha => ((up_iff C).1 (al_up (t := t + (2 * N0 σ + 2)) ha)).1
  refine ⟨o2, o3, old_step C OT, fun i hi ha => (hlast i hi (hback i ha)).2, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi ha hp
    refine (hlast i hi (hsafe i hi ha (fun θ => ?_) _ le_rfl)).1
    by_cases h5 : i.val = 4
    · rw [h5]; exact hpl4 θ
    · unfold plc rw2
      rw [ite_eq_right (fun h' => hp (.inr h'.1)), ite_eq_right h5, ite_eq_right hp]
      exact xn_ok (ok := fun v => v ≠ E.g) (r := []) hne trivial _
  · intro ho
    by_contra hcon
    refine r2 ho (hsafe i2 (by rw [h2]; simp only [e2]; omega) l2 ?_ _ le_rfl)
    rw [h2]
    exact hpair _ (.inl rfl) (fun hg h' => hcon ⟨hg, h'⟩) (fun h' => by simp only [e2, e3] at h'; omega)
  · intro b hb
    obtain ⟨B, ha⟩ := r1 b hb
    rw [h2] at B
    exact ⟨B, (hlast i2 (by rw [h2]; simp only [e2]; omega) ha).1⟩
  · intro ho2 ho3
    by_contra hcon
    obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.1 ho2
    exact r5 ho3 (hboth (fun hg h' => hcon ⟨hg, h'⟩) _ le_rfl (r1 b hb).2)
  · intro b hb
    obtain ⟨B, ha⟩ := r4 b hb
    rw [h3] at B
    exact ⟨B, (hlast i3 (by rw [h3]; simp only [e3]; omega) ha).1⟩
  · intro hg hv
    have h2' : 4 ≤ i2.val := by rw [h2]; simp only [e2]; omega
    have ha := hsafe i2 h2' l2 (by
      rw [h2]
      exact hpair _ (.inl rfl) (fun _ => hv) (fun h' => by simp only [e2, e3] at h'; omega))
      (N0 σ) (by omega)
    refine ⟨t + N0 σ, by omega, by omega, i2, ha, ?_⟩
    rw [hPs _ (by omega) i2 h2' ha, h2, plc_N0, rw2_pr (.inl rfl), ite_eq_right hg, nd_rw]
  · intro s hs1 hs2 i U
    obtain ⟨θ, rfl⟩ : ∃ θ, s = t + θ := ⟨s - t, by omega⟩
    by_cases hi : 4 ≤ i.val
    · by_cases h5 : θ < 2 * N0 σ + 2
      · exact .inl (ag_gd H (by omega) (hAg θ h5 i hi U))
      · obtain rfl : θ = 2 * N0 σ + 2 := by omega
        exact .inr ⟨rfl, (hlast i hi ((up_iff C).1 U).1).1⟩
    · left; right
      have OS := (hrun θ (by omega)).1
      have ha := ((up_iff C).1 U).1
      rcases OS.B i (by omega) ha with h6 | h6
      · rw [(step_X C ha h6).2.1]
        obtain ⟨p, c1, -, c2, -⟩ := h6
        exact .inl ⟨p, _, c2, .inr c1⟩
      · exact .inr (step_J C U h6)

end

section

variable {n D k : ℕ} {G : PortGraph (Fin n) D} {h : Fin n} {d : ℕ}
variable {E : Env n D k} {c0 : Config n k} {a0 : Fin k} {z : Fin n} {p0 : ℕ}


/-! ## What the agents know in the second phase -/

/-- A recorded port to the hole. -/
def HE (E : Env n D k) (h : Fin n) (e : Wk × ℕ) : Prop :=
  Wok E.G (fun v => v ≠ E.g) h e.1 ∧ e.2 < E.G.degree (nd E.G h e.1) ∧ nb E.G (nd E.G h e.1) e.2 = E.g ∧
    e.1.length ≤ 2 * n

/-- The nodes of the recorded ports. -/
def ends (E : Env n D k) (h : Fin n) (H : List (Wk × ℕ)) : List (Fin n) := H.map fun e => nd E.G h e.1

/-- The knowledge `σ` is right. -/
structure SI (E : Env n D k) (h : Fin n) (d : ℕ) (z : Fin n) (p0 : ℕ) (σ : Sg) : Prop where
  ph : σ.ph = 1
  I : OI E.G (fun v => v ≠ E.g) h d σ.ou
  Hk : ∀ e ∈ σ.H, HE E h e
  nod : (z :: ends E h σ.H).Nodup
  g2 : σ.g ≤ 2
  sH : σ.g ≤ 1 → σ.s ≤ σ.H.length
  s2 : σ.g = 2 → σ.s < E.G.degree (tgt E.G h d σ.ou)
  c0 : σ.g = 0 → (0 < σ.s → ¬ (nd E.G h σ.ou.r = z ∧ σ.ou.o d = p0)) ∧
    ∀ j, j + 1 < σ.s → ∀ e, σ.H[j]? = some e → ¬ (nd E.G h e.1 = nd E.G h σ.ou.r ∧ e.2 = σ.ou.o d)
  c1 : σ.g ≠ 0 → tgt E.G h d σ.ou = E.g → nd E.G h σ.ou.r ≠ z ∧ nd E.G h σ.ou.r ∉ ends E h σ.H
  c3 : σ.g = 1 → (0 < σ.s → tgt E.G h d σ.ou ≠ h ∧ tgt E.G h d σ.ou ≠ z) ∧
    ∀ j, j + 1 < σ.s → ∀ e, σ.H[j]? = some e → nd E.G h e.1 ≠ tgt E.G h d σ.ou
  c2 : σ.g = 2 → tgt E.G h d σ.ou ≠ h ∧ tgt E.G h d σ.ou ≠ z ∧ tgt E.G h d σ.ou ∉ ends E h σ.H ∧
    ∀ s' < σ.s, ¬ (tgt E.G h d σ.ou = E.g ∧ nb E.G (tgt E.G h d σ.ou) s' = z)

theorem si_new {u : Ou} {H : List (Wk × ℕ)} (I : OI E.G (fun v => v ≠ E.g) h d u)
    (Hk : ∀ e ∈ H, HE E h e) (nod : (z :: ends E h H).Nodup) : SI E h d z p0 ⟨1, u, H, 0, 0⟩ where
  ph := rfl
  I := I
  Hk := Hk
  nod := nod
  g2 := by simp
  sH := by simp
  s2 h := by simp at h
  c0 _ := ⟨fun h => by simp at h, fun j h => by simp at h⟩
  c1 h := by simp at h
  c3 h := by simp at h
  c2 h := by simp at h

/-- Neighbours of a node are at most as many as its ports. -/
theorem nbrs_le {g : Fin n} {l : List (Fin n)} (hl : l.Nodup)
    (h1 : ∀ v ∈ l, ∃ p, p < G.degree v ∧ nb G v p = g) : l.length ≤ G.degree g := by
  classical
  rw [← List.toFinset_card_of_nodup hl]
  calc l.toFinset.card ≤ ((Finset.range (G.degree g)).image (nb G g)).card := by
        refine Finset.card_le_card fun v hv => ?_
        obtain ⟨p, h2, h3⟩ := h1 v (List.mem_toFinset.1 hv)
        refine Finset.mem_image.2 ⟨rv G v p, Finset.mem_range.2 ?_, ?_⟩
        · rw [← h3]; exact rv_lt h2
        · rw [← h3]; exact nb_rv h2
    _ ≤ _ := le_trans Finset.card_image_le (by simp)

theorem si_len {σ : Sg} (S : SI E h d z p0 σ) (hd : ∀ v, E.G.degree v ≤ d)
    (dz : p0 < E.G.degree z) (nz : nb E.G z p0 = E.g) : σ.H.length + 1 ≤ d := by
  have := nbrs_le (G := E.G) (g := E.g) S.nod (by
    intro v hv
    rcases List.mem_cons.1 hv with rfl | hv
    · exact ⟨p0, dz, nz⟩
    · obtain ⟨e, he, rfl⟩ := List.mem_map.1 hv
      exact ⟨e.2, (S.Hk e he).2.1, (S.Hk e he).2.2.1⟩)
  simp only [List.length_cons, ends, List.length_map] at this
  exact this.trans (hd _)

theorem mkw_zero {σ : Sg} (hs : σ.g = 2 ∨ σ.s = 0) : mkw σ = [] := by unfold mkw; exact ite_eq_left hs

theorem mkw_succ {σ : Sg} (hg : σ.g ≠ 2) {j : ℕ} (hs : σ.s = j + 1) (hj : j < σ.H.length) :
    ∃ e, σ.H[j]? = some e ∧ e ∈ σ.H ∧ mkw σ = e.1 ∧ σ.H.getD (σ.s - 1) ([], 0) = e := by
  have h1 : σ.H[j]? = some σ.H[j] := List.getElem?_eq_getElem hj
  have h2 : σ.H.getD (σ.s - 1) ([], 0) = σ.H[j] := by
    rw [hs, Nat.add_sub_cancel, List.getD_eq_getElem?_getD, h1]; rfl
  refine ⟨_, h1, List.getElem_mem hj, ?_, h2⟩
  unfold mkw
  rw [ite_eq_right (by omega), h2]

theorem si_mkw {σ : Sg} (S : SI E h d z p0 σ) : mkw σ = [] ∨ ∃ e ∈ σ.H, mkw σ = e.1 := by
  by_cases hc : σ.g = 2 ∨ σ.s = 0
  · exact .inl (mkw_zero hc)
  · have := S.g2
    have := S.sH (by omega)
    obtain ⟨e, -, h1, h2, -⟩ := mkw_succ (σ := σ) (by omega) (j := σ.s - 1) (by omega) (by omega)
    exact .inr ⟨e, h1, h2⟩

theorem si_eh {σ : Sg} (S : SI E h d z p0 σ) (ho : σ.ou.o d < E.G.degree (nd E.G h σ.ou.r)) :
    EH E h d σ where
  ph := S.ph
  W := by obtain ⟨V, I⟩ := S.I; exact I.W
  o := ho
  Wm := by
    rcases si_mkw S with h1 | ⟨e, h1, h2⟩
    · rw [h1]; trivial
    · rw [h2]; exact (S.Hk e h1).1
  g2 := S.g2
  hs := S.s2

/-- The measure of the stages. -/
def ms (d : ℕ) (σ : Sg) : ℕ :=
  if σ.g = 0 then 2 * (σ.H.length + 2) + d - σ.s
  else if σ.g = 1 then σ.H.length + 2 + d - σ.s else d - σ.s

/-- The next knowledge: the same node with a smaller measure, or the next node. -/
def Nxt (E : Env n D k) (h : Fin n) (d : ℕ) (z : Fin n) (p0 : ℕ) (σ σ' : Sg) : Prop :=
  SI E h d z p0 σ' ∧ ((σ'.ou = σ.ou ∧ ms d σ' < ms d σ) ∨
    (σ'.ou = nx E.G (fun v => v ≠ E.g) h d σ.ou ∧ σ'.g = 0 ∧ σ'.s = 0 ∧
      (Opn E.G (fun v => v ≠ E.g) h d σ.ou → σ.g ≠ 0)))

/-- **The conclusions are right.** -/
theorem concl_ok (hl : NoLoops E.G) (hh : h ≠ E.g) (hd : ∀ v, E.G.degree v ≤ d) (hd1 : 1 ≤ d)
    (_zg : z ≠ E.g) (dz : p0 < E.G.degree z) (nz : nb E.G z p0 = E.g) {σ : Sg} (S : SI E h d z p0 σ)
    (ho : σ.ou.o d < E.G.degree (nd E.G h σ.ou.r)) {o2 o3 : Option Ob}
    (f1 : o2 = none → σ.g ≠ 0 ∧ tgt E.G h d σ.ou = E.g)
    (f2 : ∀ b, o2 = some b → Obs E h d z p0 σ (e2 σ) (2 * N0 σ + 2) b)
    (f3 : o2 ≠ none → o3 = none → σ.g = 2 ∧ nb E.G (tgt E.G h d σ.ou) σ.s = E.g)
    (f4 : ∀ b, o3 = some b → Obs E h d z p0 σ (e3 σ) (2 * N0 σ + 2) b) :
    Nxt E h d z p0 σ (concl d σ o2 o3) ∧
      ((o2 ≠ none ∧ o3 ≠ none ∧ (concl d σ o2 o3).H = σ.H) ∨
        σ.H.length + 1 ≤ (concl d σ o2 o3).H.length) := by
  have Inx := oi_nx (ok := fun v => v ≠ E.g) hd hd1 hh S.I
  have hcl : tgt E.G h d σ.ou = E.g → nx E.G (fun v => v ≠ E.g) h d σ.ou = adv d σ.ou none :=
    fun h1 => nx_closed fun h2 => h2.2 h1
  have hnop : tgt E.G h d σ.ou = E.g → Opn E.G (fun v => v ≠ E.g) h d σ.ou → σ.g ≠ 0 :=
    fun h1 h2 => absurd h1 h2.2
  have hop : ∀ (b : Ob) (hm : Bool), tgt E.G h d σ.ou ≠ E.g → σ.g ≠ 0 →
      Obs E h d z p0 σ (e2 σ) (2 * N0 σ + 2) b → hm = decide (tgt E.G h d σ.ou = h) →
      nx E.G (fun v => v ≠ E.g) h d σ.ou = adv d σ.ou (some (b.b, b.dg, hm)) := by
    intro b hm h1 h2 B h3
    rw [nx_open ⟨ho, h1⟩, (B.b1 h2).1, (B.b1 h2).2, h3]; rfl
  obtain ⟨V, I⟩ := S.I
  have hlen : σ.ou.r.length + 1 ≤ 2 * n := by have := I.hr; have := I.Ln; omega
  have fin : ∀ (H : List (Wk × ℕ)) (a : Option (ℕ × ℕ × Bool)), (∀ e ∈ H, HE E h e) →
      (z :: ends E h H).Nodup → nx E.G (fun v => v ≠ E.g) h d σ.ou = adv d σ.ou a →
      (Opn E.G (fun v => v ≠ E.g) h d σ.ou → σ.g ≠ 0) → Nxt E h d z p0 σ (nxt d σ H a) := by
    intro H a h1 h2 h3 h4
    exact ⟨si_new (by rw [← h3]; exact Inx) h1 h2, .inr ⟨h3.symm, rfl, rfl, h4⟩⟩
  -- a new recorded port
  have hadd : ∀ (e : Wk × ℕ), HE E h e → nd E.G h e.1 ≠ z → nd E.G h e.1 ∉ ends E h σ.H →
      (∀ e' ∈ σ.H ++ [e], HE E h e') ∧ (z :: ends E h (σ.H ++ [e])).Nodup := by
    intro e h1 h2 h3
    constructor
    · intro e' he
      rcases List.mem_append.1 he with he | he
      · exact S.Hk e' he
      · rw [List.mem_singleton.1 he]; exact h1
    · have h4 : z :: ends E h (σ.H ++ [e]) = (z :: ends E h σ.H) ++ [nd E.G h e.1] := by simp [ends]
      rw [h4, List.nodup_append]
      refine ⟨S.nod, by simp, fun a ha b hb => ?_⟩
      rw [List.mem_singleton.1 hb]
      rintro rfl
      rcases List.mem_cons.1 ha with ha | ha
      · exact h2 ha
      · exact h3 ha
  have hall : ∀ P : Wk × ℕ → Prop, (∀ j < σ.H.length, ∀ e, σ.H[j]? = some e → P e) → ∀ e ∈ σ.H, P e := by
    intro P h1 e he
    obtain ⟨j, h2, h3⟩ := List.getElem_of_mem he
    exact h1 j h2 e (by rw [List.getElem?_eq_getElem h2, h3])
  have g2 := S.g2
  by_cases hg0 : σ.g = 0
  · -- is the port recorded?
    cases ho2 : o2 with
    | none => exact absurd hg0 (f1 ho2).1
    | some b =>
      have B := f2 b ho2
      obtain ⟨b1, b2, b3⟩ := B.g0 hg0
      have hs := S.sH (by omega)
      have ho3 : o3 ≠ none := fun h' => by have := (f3 (by simp [ho2]) h').1; omega
      unfold concl
      try simp only []
      rw [ite_eq_left hg0]
      try simp only []
      split_ifs with hc hs1
      · have ht : tgt E.G h d σ.ou = E.g := by
          rcases hc with hc | ⟨hc1, hc2, hc3⟩
          · exact b2 hc.2
          · obtain ⟨e, -, h2, h3, h4⟩ := mkw_succ (σ := σ) (by omega) (j := σ.s - 1) (by omega) (by omega)
            rw [b1, h3] at hc2
            rw [h4] at hc3
            have hc2 := of_decide_eq_true hc2
            have := (S.Hk e h2).2.2.1
            rw [hc2, hc3] at this
            exact this
        exact ⟨fin _ _ S.Hk S.nod (hcl ht) (hnop ht), .inl ⟨by simp, ho3, rfl⟩⟩
      all_goals
        have hz : ¬ (nd E.G h σ.ou.r = z ∧ σ.ou.o d = p0) := by
          by_cases h0 : σ.s = 0
          · exact fun h' => hc (.inl ⟨h0, b3 h'.1 h'.2⟩)
          · exact (S.c0 hg0).1 (by omega)
        have hj : ∀ j, j + 1 < σ.s + 1 → ∀ e, σ.H[j]? = some e →
            ¬ (nd E.G h e.1 = nd E.G h σ.ou.r ∧ e.2 = σ.ou.o d) := by
          intro j h1 e h2
          by_cases h3 : j + 1 < σ.s
          · exact (S.c0 hg0).2 j h3 e h2
          · obtain ⟨e', h4, h5, h6, h7⟩ := mkw_succ (σ := σ) (by omega) (j := j) (by omega) (by omega)
            obtain rfl : e' = e := by rw [h4] at h2; exact Option.some.inj h2
            rintro ⟨h8, h9⟩
            exact hc (.inr ⟨by omega, by rw [b1, h6]; exact decide_eq_true h8, by rw [h7]; exact h9⟩)
      · refine ⟨⟨⟨S.ph, ⟨V, I⟩, S.Hk, S.nod, S.g2, fun _ => hs1, fun h' => ?_, fun _ => ⟨fun _ => hz, hj⟩,
          S.c1, fun h' => ?_, fun h' => ?_⟩, .inl ⟨rfl, ?_⟩⟩, .inl ⟨by simp, ho3, rfl⟩⟩
        · simp only at h'; omega
        · simp only at h'; omega
        · simp only at h'; omega
        · unfold ms; simp only []; rw [ite_eq_left hg0, ite_eq_left hg0]; omega
      · refine ⟨⟨⟨S.ph, ⟨V, I⟩, S.Hk, S.nod, by simp, by simp, by simp, by simp, fun _ ht => ⟨?_, ?_⟩,
          fun _ => ⟨by simp, by simp⟩, by simp⟩, .inl ⟨rfl, ?_⟩⟩, .inl ⟨by simp, ho3, rfl⟩⟩
        · intro h1
          have ht : nb E.G (nd E.G h σ.ou.r) (σ.ou.o d) = E.g := ht
          refine hz ⟨h1, ?_⟩
          rw [h1] at ht ho
          exact nb_inj ho dz (ht.trans nz.symm)
        · intro h1
          have ht : nb E.G (nd E.G h σ.ou.r) (σ.ou.o d) = E.g := ht
          obtain ⟨e, he, h2⟩ := List.mem_map.1 h1
          have h3 := S.Hk e he
          refine hall (fun e => ¬ (nd E.G h e.1 = nd E.G h σ.ou.r ∧ e.2 = σ.ou.o d))
            (fun j h4 => hj j (by omega)) e he ⟨h2, ?_⟩
          have h2 : nd E.G h e.1 = nd E.G h σ.ou.r := h2
          have h4 := h3.2.1
          have h5 := h3.2.2.1
          rw [h2] at h4 h5
          exact nb_inj h4 ho (h5.trans ht.symm)
        · unfold ms; simp only []; rw [ite_eq_left hg0]; simp; omega
  · cases ho2 : o2 with
    | none =>
      have ht := (f1 ho2).2
      obtain ⟨c1, c2⟩ := S.c1 hg0 ht
      unfold concl
      try simp only []
      rw [ite_eq_right hg0]
      try simp only []
      obtain ⟨a1, a2⟩ := hadd (σ.ou.r, σ.ou.o d) ⟨I.W, ho, ht, by simp only []; omega⟩ c1 c2
      exact ⟨fin _ _ a1 a2 (hcl ht) (hnop ht), .inr (by simp [nxt])⟩
    | some b =>
      have B := f2 b ho2
      by_cases hg1 : σ.g = 1
      · obtain ⟨b1, b2, b3⟩ := B.g1 hg1
        have hs := S.sH (by omega)
        have ho3 : o3 ≠ none := fun h' => by have := (f3 (by simp [ho2]) h').1; omega
        unfold concl
        try simp only []
        rw [ite_eq_right hg0]
        try simp only []
        rw [ite_eq_left hg1]
        have hwm := (si_eh S ho).Wm
        split_ifs with hc hs1
        · have ht : tgt E.G h d σ.ou ≠ E.g := by
            rcases hc with hc | hc
            · rw [b1] at hc
              rw [← of_decide_eq_true hc, ← xn_top h (mkw σ) le_rfl]
              exact xn_ok (ok := fun v => v ≠ E.g) hh hwm _
            · exact b2 hc.2
          refine ⟨fin _ _ S.Hk S.nod (hop b _ ht hg0 B ?_) (fun _ => hg0), .inl ⟨by simp, ho3, rfl⟩⟩
          by_cases h0 : σ.s = 0
          · rw [b1, mkw_zero (.inr h0)]
            simp only [h0, decide_true, Bool.true_and, nd]
            exact decide_eq_decide.2 eq_comm
          · have := ((S.c3 hg1).1 (by omega)).1
            simp [h0, this]
        all_goals
          have hz : tgt E.G h d σ.ou ≠ h ∧ tgt E.G h d σ.ou ≠ z := by
            by_cases h0 : σ.s = 0
            · refine ⟨fun h' => hc (.inl ?_), fun h' => hc (.inr ⟨h0, b3 h'⟩)⟩
              rw [b1, mkw_zero (.inr h0)]; exact decide_eq_true h'.symm
            · exact (S.c3 hg1).1 (by omega)
          have hj : ∀ j, j + 1 < σ.s + 1 → ∀ e, σ.H[j]? = some e → nd E.G h e.1 ≠ tgt E.G h d σ.ou := by
            intro j h1 e h2
            by_cases h3 : j + 1 < σ.s
            · exact (S.c3 hg1).2 j h3 e h2
            · obtain ⟨e', h4, h5, h6, h7⟩ := mkw_succ (σ := σ) (by omega) (j := j) (by omega) (by omega)
              obtain rfl : e' = e := by rw [h4] at h2; exact Option.some.inj h2
              intro h8
              exact hc (.inl (by rw [b1, h6]; exact decide_eq_true h8))
        · refine ⟨⟨⟨S.ph, ⟨V, I⟩, S.Hk, S.nod, S.g2, fun _ => hs1, fun h' => ?_, fun h' => absurd h' hg0,
            S.c1, fun _ => ⟨fun _ => hz, hj⟩, fun h' => ?_⟩, .inl ⟨rfl, ?_⟩⟩, .inl ⟨by simp, ho3, rfl⟩⟩
          · simp only at h'; omega
          · simp only at h'; omega
          · unfold ms; simp only []; rw [ite_eq_right hg0, ite_eq_right hg0, ite_eq_left hg1, ite_eq_left hg1]; omega
        · refine ⟨⟨⟨S.ph, ⟨V, I⟩, S.Hk, S.nod, by simp, by simp, fun _ => ?_, by simp, fun _ => S.c1 hg0,
            by simp, fun _ => ⟨hz.1, hz.2, ?_, by simp⟩⟩, .inl ⟨rfl, ?_⟩⟩, .inl ⟨by simp, ho3, rfl⟩⟩
          · exact lt_of_le_of_lt (Nat.zero_le _) (rv_lt ho)
          · intro h1
            obtain ⟨e, he, h2⟩ := List.mem_map.1 h1
            exact hall (fun e => nd E.G h e.1 ≠ tgt E.G h d σ.ou) (fun j h4 => hj j (by omega)) e he h2
          · unfold ms; simp only []; rw [ite_eq_right hg0, ite_eq_left hg1]; simp; omega
      · have hg2 : σ.g = 2 := by omega
        obtain ⟨c1, c2, c3, c4⟩ := S.c2 hg2
        have hs := S.s2 hg2
        have hfalse : false = decide (tgt E.G h d σ.ou = h) := by simp [c1]
        unfold concl
        try simp only []
        rw [ite_eq_right hg0]
        try simp only []
        rw [ite_eq_right hg1]
        cases ho3 : o3 with
        | none =>
          have ht := (f3 (by simp [ho2]) ho3).2
          have ht' : tgt E.G h d σ.ou ≠ E.g := by
            intro h'
            have h1 := hl (tgt E.G h d σ.ou) ⟨σ.s, lt_of_lt_of_le hs (E.G.degree_le _)⟩ hs
            exact h1 (by rw [← nb_eq hs, ht, h'])
          have hnd : nd E.G h (σ.ou.r ++ [(σ.ou.o d, b.b, b.dg)]) = tgt E.G h d σ.ou := by
            rw [nd_append]; rfl
          try simp only []
          obtain ⟨a1, a2⟩ := hadd (σ.ou.r ++ [(σ.ou.o d, b.b, b.dg)], σ.s)
            ⟨wok_append.2 ⟨I.W, ho, ht', (B.b1 hg0).1, (B.b1 hg0).2, trivial⟩, by
              simp only []; rw [hnd]; exact hs, by simp only []; rw [hnd]; exact ht, by
              simp only [List.length_append, List.length_singleton]; omega⟩
            (by simp only []; rw [hnd]; exact c2) (by simp only []; rw [hnd]; exact c3)
          exact ⟨fin _ _ a1 a2 (hop b _ ht' hg0 B hfalse) (fun _ => hg0), .inr (by simp [nxt])⟩
        | some b3 =>
          have B3 := f4 b3 ho3
          obtain ⟨d1, d2⟩ := B3.g3 hg2 rfl (by omega)
          try simp only []
          split_ifs with hc hs1
          · exact ⟨fin _ _ S.Hk S.nod (hcl (d1 hc)) (hnop (d1 hc)), .inl ⟨by simp, by simp, rfl⟩⟩
          all_goals
            have hj : ∀ s' < σ.s + 1, ¬ (tgt E.G h d σ.ou = E.g ∧ nb E.G (tgt E.G h d σ.ou) s' = z) := by
              intro s' h1
              by_cases h2 : s' < σ.s
              · exact c4 s' h2
              · obtain rfl : s' = σ.s := by omega
                exact fun h' => hc (d2 h'.2 h'.1)
          · rw [(B.b1 hg0).2] at hs1
            refine ⟨⟨⟨S.ph, ⟨V, I⟩, S.Hk, S.nod, S.g2, fun h' => ?_, fun _ => hs1, fun h' => absurd h' hg0,
              S.c1, fun h' => absurd h' hg1, fun _ => ⟨c1, c2, c3, hj⟩⟩, .inl ⟨rfl, ?_⟩⟩,
              .inl ⟨by simp, by simp, rfl⟩⟩
            · simp only at h'; omega
            · have := hd (tgt E.G h d σ.ou)
              unfold ms; simp only []
              rw [ite_eq_right hg0, ite_eq_right hg0, ite_eq_right hg1, ite_eq_right hg1]; omega
          · rw [(B.b1 hg0).2] at hs1
            have ht : tgt E.G h d σ.ou ≠ E.g := by
              intro h'
              have h1 : nb E.G (tgt E.G h d σ.ou) (rv E.G z p0) = z := by rw [h', ← nz]; exact nb_rv dz
              have h2 : rv E.G z p0 < E.G.degree (tgt E.G h d σ.ou) := by rw [h', ← nz]; exact rv_lt dz
              exact hj _ (by omega) ⟨h', h1⟩
            exact ⟨fin _ _ S.Hk S.nod (hop b _ ht hg0 B hfalse) (fun _ => hg0),
              .inl ⟨by simp, by simp, rfl⟩⟩

end

section

variable {n D k : ℕ} {G : PortGraph (Fin n) D} {h : Fin n} {d : ℕ}
variable {E : Env n D k} {c0 : Config n k} {a0 : Fin k} {z : Fin n} {p0 : ℕ}


/-! ## The loop of the second phase -/

/-- The agents are at the home with the knowledge `σ`; the pattern left an agent beside the hole. -/
structure Sy2 (E : Env n D k) (c0 : Config n k) (h : Fin n) (d : ℕ) (a0 : Fin k) (z : Fin n) (p0 : ℕ)
    (σ : Sg) (t : ℕ) : Prop where
  O : Old E c0 a0 z p0 t
  S : SI E h d z p0 σ
  hm : ∀ i : Fin k, 4 ≤ i.val → Al E c0 t i → qq E c0 t i = .N σ 0 none ∧ Ps E c0 t i = h
  l4 : ∀ i : Fin k, i.val = 4 → Al E c0 t i
  l5 : ∀ i : Fin k, 5 + 2 * σ.H.length ≤ i.val → Al E c0 t i

/-- The good states of the second phase. -/
def Gs (E : Env n D k) (h : Fin n) (d : ℕ) (q : Q) : Prop :=
  ∃ z p0 σ, SI E h d z p0 σ ∧ p0 < E.G.degree z ∧ nb E.G z p0 = E.g ∧ Gd2 E.G σ q

theorem sy2_gs {σ : Sg} {t : ℕ} (S : Sy2 E c0 h d a0 z p0 σ t) {i : Fin k} (ha : Al E c0 t i) :
    Gs E h d (qq E c0 t i) := by
  refine ⟨z, p0, σ, S.S, S.O.dz, S.O.nz, ?_⟩
  by_cases hi : 4 ≤ i.val
  · exact .inl ⟨0, none, by omega, (S.hm i hi ha).1, by simp⟩
  · rcases S.O.B i (by omega) ha with ⟨p, h1, -, h2, -⟩ | h1
    · exact .inr (.inl ⟨p, _, h2, .inr h1⟩)
    · exact .inr (.inr h1)

theorem seen_mono {t t' s s' : ℕ} {v : Fin n} (h1 : Seen E c0 t t' v) (h2 : s ≤ t) (h3 : t' ≤ s') :
    Seen E c0 s s' v := by
  obtain ⟨r, a1, a2, a3⟩ := h1
  exact ⟨r, by omega, by omega, a3⟩

/-- One stage. -/
theorem stage (C : Ctx E c0 h d) {σ : Sg} {t : ℕ} (S : Sy2 E c0 h d a0 z p0 σ t)
    (ho : σ.ou.o d < E.G.degree (nd E.G h σ.ou.r)) :
    ∃ T σ', 1 ≤ T ∧ Sy2 E c0 h d a0 z p0 σ' (t + T) ∧
      ((σ'.ou = σ.ou ∧ ms d σ' < ms d σ) ∨
        (σ'.ou = nx E.G (fun v => v ≠ E.g) h d σ.ou ∧ σ'.g = 0 ∧ σ'.s = 0 ∧
          (Opn E.G (fun v => v ≠ E.g) h d σ.ou → Seen E c0 t (t + T) (tgt E.G h d σ.ou)))) ∧
      ∀ s, t ≤ s → s < t + T → ∀ i, Up E c0 s i → Gs E h d (qq E c0 (s + 1) i) := by
  have hlen := si_len S.S C.hd S.O.dz S.O.nz
  have hk := C.hk
  have d2 := C.d2
  obtain ⟨o2, o3, O', a1, a2, a3, a4, a5, a6, a7, a8⟩ := exc2 C (si_eh S.S ho) S.O
    (i4 := ⟨4, by omega⟩) (i2 := ⟨e2 σ, by simp only [e2]; omega⟩) (i3 := ⟨e3 σ, by simp only [e3]; omega⟩)
    rfl rfl rfl S.hm (S.l4 _ rfl) (S.l5 _ (by simp only [e2]; omega)) (S.l5 _ (by simp only [e3]; omega))
  obtain ⟨⟨b1, b2⟩, b3⟩ := concl_ok C.hl C.hg C.hd (by omega) S.O.zg S.O.dz S.O.nz S.S ho a3
    (fun b hb => (a4 b hb).1) a5 (fun b hb => (a6 b hb).1)
  have S' : Sy2 E c0 h d a0 z p0 (concl d σ o2 o3) (t + (2 * N0 σ + 3)) := by
    refine ⟨O', b1, a1, fun i hi => a2 i (by omega) (S.l4 i hi) (fun h' => pr_ne4 h' hi), fun i hi => ?_⟩
    rcases b3 with ⟨h2, h3, h4⟩ | h4
    · rw [h4] at hi
      by_cases hp : Pr σ i.val
      · rcases hp with hp | hp
        · obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.1 h2
          rw [show i = ⟨e2 σ, by rw [← hp]; exact i.isLt⟩ from Fin.ext hp]
          exact (a4 b hb).2
        · obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.1 h3
          rw [show i = ⟨e3 σ, by rw [← hp]; exact i.isLt⟩ from Fin.ext hp]
          exact (a6 b hb).2
      · exact a2 i (by omega) (S.l5 i hi) hp
    · exact a2 i (by omega) (S.l5 i (by omega)) (by simp only [Pr, e2, e3]; omega)
  refine ⟨2 * N0 σ + 3, _, by omega, S', ?_, ?_⟩
  · rcases b2 with b2 | ⟨c1, c2, c3, c4⟩
    · exact .inl b2
    · exact .inr ⟨c1, c2, c3, fun h' => a7 (c4 h') h'.2⟩
  · intro s h1 h2 i U
    rcases a8 s h1 h2 i U with h3 | ⟨h3, h4⟩
    · exact ⟨z, p0, σ, S.S, S.O.dz, S.O.nz, h3⟩
    · rw [h3] at h4 ⊢; exact sy2_gs S' h4

/-- All stages for one next node. -/
theorem stages (C : Ctx E c0 h d) (m : ℕ) : ∀ {σ : Sg} {t : ℕ}, ms d σ = m → Sy2 E c0 h d a0 z p0 σ t →
    σ.ou.o d < E.G.degree (nd E.G h σ.ou.r) →
    ∃ T σ', 1 ≤ T ∧ Sy2 E c0 h d a0 z p0 σ' (t + T) ∧
      σ'.ou = nx E.G (fun v => v ≠ E.g) h d σ.ou ∧ σ'.g = 0 ∧ σ'.s = 0 ∧
      (Opn E.G (fun v => v ≠ E.g) h d σ.ou → Seen E c0 t (t + T) (tgt E.G h d σ.ou)) ∧
      ∀ s, t ≤ s → s < t + T → ∀ i, Up E c0 s i → Gs E h d (qq E c0 (s + 1) i) := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro σ t hm S ho
    obtain ⟨T, σ', a1, a2, a3, a4⟩ := stage C S ho
    rcases a3 with ⟨a5, a6⟩ | ⟨a5, a6, a7, a8⟩
    · obtain ⟨T', σ'', b1, b2, b3, b4, b5, b6, b7⟩ := ih _ (hm ▸ a6) rfl a2 (by rw [a5]; exact ho)
      rw [a5] at b3 b6
      refine ⟨T + T', σ'', by omega, by rw [← Nat.add_assoc]; exact b2, b3, b4, b5,
        fun h' => seen_mono (b6 h') (by omega) (by omega), fun s h1 h2 i U => ?_⟩
      by_cases h3 : s < t + T
      · exact a4 s h1 h3 i U
      · exact b7 s (by omega) (by omega) i U
    · exact ⟨T, σ', a1, a2, a5, a6, a7, a8, a4⟩

/-- **The second phase decides the next node.** -/
theorem phase2 (C : Ctx E c0 h d) {σ : Sg} {t : ℕ} (S : Sy2 E c0 h d a0 z p0 σ t) (_hg : σ.g = 0)
    (_hs : σ.s = 0) :
    ∃ T σ', 1 ≤ T ∧ Sy2 E c0 h d a0 z p0 σ' (t + T) ∧
      σ'.ou = nx E.G (fun v => v ≠ E.g) h d σ.ou ∧ σ'.g = 0 ∧ σ'.s = 0 ∧
      (Opn E.G (fun v => v ≠ E.g) h d σ.ou → Seen E c0 t (t + T) (tgt E.G h d σ.ou)) ∧
      ∀ s, t ≤ s → s < t + T → ∀ i, Up E c0 s i → Gs E h d (qq E c0 (s + 1) i) := by
  by_cases ho : σ.ou.o d < E.G.degree (nd E.G h σ.ou.r)
  · exact stages C _ rfl S ho
  have ho' : ¬ Opn E.G (fun v => v ≠ E.g) h d σ.ou := fun h' => ho h'.1
  obtain ⟨V, I⟩ := S.S.I
  have hr : ∀ i : Fin k, 4 ≤ i.val → Al E c0 t i →
      Al E c0 (t + 1) i ∧ qq E c0 (t + 1) i = .N ⟨1, adv d σ.ou none, σ.H, 0, 0⟩ 0 none ∧
        Ps E c0 (t + 1) i = h := by
    intro i hi ha
    obtain ⟨h1, h2⟩ := S.hm i hi ha
    have U : Up E c0 t i := (up_iff C).2 ⟨ha, fun h' => C.hg (h2.symm.trans h'.2)⟩
    have hr : Rl E c0 d t i = (.N ⟨1, adv d σ.ou none, σ.H, 0, 0⟩ 0 none, none) := by
      unfold Rl
      rw [h1, h2]
      simp only [rule]
      rw [ite_eq_left, S.S.ph]
      refine ⟨by trivial, ?_⟩
      rw [dend_eq I.W]
      exact not_lt.1 ho
    obtain ⟨b1, b2, -, b4⟩ := stay_put C U hr
    exact ⟨b4, b1, b2.trans h2⟩
  have S' : Sy2 E c0 h d a0 z p0 ⟨1, adv d σ.ou none, σ.H, 0, 0⟩ (t + 1) := by
    refine ⟨old_step C S.O, si_new ?_ S.S.Hk S.S.nod, fun i hi ha => ?_, fun i hi => ?_, fun i hi => ?_⟩
    · rw [← nx_closed ho']; exact oi_nx (ok := fun v => v ≠ E.g) C.hd (by have := C.d2; omega) C.hg S.S.I
    · exact (hr i hi ((up_iff C).1 (al_up ha)).1).2
    · exact (hr i (by omega) (S.l4 i hi)).1
    · exact (hr i (by omega) (S.l5 i hi)).1
  refine ⟨1, _, le_rfl, S', (nx_closed ho').symm, rfl, rfl, fun h' => absurd h' ho', fun s h1 h2 i U => ?_⟩
  obtain rfl : s = t := by omega
  by_cases hi : 4 ≤ i.val
  · exact sy2_gs S' (hr i hi ((up_iff C).1 U).1).1
  · have ha := ((up_iff C).1 U).1
    rcases S.O.B i (by omega) ha with h3 | h3
    · exact sy2_gs S' (step_X C ha h3).1
    · refine ⟨z, p0, σ, S.S, S.O.dz, S.O.nz, .inr (.inr (step_J C U h3))⟩

/-- The start of the second phase. -/
theorem st2_sy2 (C : Ctx E c0 h d) {t : ℕ} (S : St2 E c0 h t) :
    ∃ (a0 : Fin k) (z : Fin n) (p0 : ℕ), Sy2 E c0 h d a0 z p0 sg2 t := by
  obtain ⟨h1, h2, a0, h3, h4, p0, h5, h6, h7, h8⟩ := S
  refine ⟨a0, _, p0, ⟨h3, h4, h5, rfl, h6, h7, h8, h2⟩, si_new (oi_st0 (by have := C.d2; omega)) (by simp)
    (by simp [ends]), fun i hi _ => (h1 i hi).2, fun i hi => (h1 i (by omega)).1,
    fun i hi => (h1 i (by omega)).1⟩

/-! ## Every node is visited again and again -/

/-- Some agent is at `v` after every round. -/
def Io (E : Env n D k) (c0 : Config n k) (v : Fin n) : Prop := ∀ T, ∃ t, T ≤ t ∧ ∃ i, Al E c0 t i ∧ Ps E c0 t i = v

/-- The good states. -/
def Gq (E : Env n D k) (h : Fin n) (d : ℕ) (q : Q) : Prop :=
  (∃ u, OI E.G (fun _ => True) h d u ∧ Gd1 E.G h d u q) ∨ Gs E h d q

/-- The second phase, for ever. -/
theorem iter2 (C : Ctx E c0 h d) (m : ℕ) : ∀ {σ : Sg} {t : ℕ}, Sy2 E c0 h d a0 z p0 σ t → σ.g = 0 →
    σ.s = 0 → ∃ T σ', m ≤ T ∧ Sy2 E c0 h d a0 z p0 σ' (t + T) ∧
      σ'.ou = (nx E.G (fun v => v ≠ E.g) h d)^[m] σ.ou ∧ σ'.g = 0 ∧ σ'.s = 0 ∧
      (∀ j < m, Opn E.G (fun v => v ≠ E.g) h d ((nx E.G (fun v => v ≠ E.g) h d)^[j] σ.ou) →
        Seen E c0 t (t + T) (tgt E.G h d ((nx E.G (fun v => v ≠ E.g) h d)^[j] σ.ou))) ∧
      ∀ s, t ≤ s → s < t + T → ∀ i, Up E c0 s i → Gs E h d (qq E c0 (s + 1) i) := by
  induction m with
  | zero => intro σ t S hg hs
            exact ⟨0, σ, le_rfl, S, rfl, hg, hs, fun j hj => by omega, fun s h1 h2 => by omega⟩
  | succ m ih =>
    intro σ t S hg hs
    obtain ⟨T, σ', a1, a2, a3, a4, a5, a6, a7⟩ := phase2 C S hg hs
    obtain ⟨T', σ'', b1, b2, b3, b4, b5, b6, b7⟩ := ih a2 a4 a5
    rw [a3] at b3 b6
    refine ⟨T + T', σ'', by omega, by rw [← Nat.add_assoc]; exact b2, b3, b4, b5, fun j hj h' => ?_,
      fun s h1 h2 i U => ?_⟩
    · cases j with
      | zero => exact seen_mono (a6 h') (by omega) (by omega)
      | succ j => exact seen_mono (b6 j (by omega) h') (by omega) (by omega)
    · by_cases h3 : s < t + T
      · exact a7 s h1 h3 i U
      · exact b7 s (by omega) (by omega) i U

/-- The first phase, until the second starts. -/
theorem iter1 (C : Ctx E c0 h d) (m : ℕ) : ∀ {u : Ou} {t : ℕ}, Sy1 E c0 h u t →
    OI E.G (fun _ => True) h d u → ∃ T,
      ((m ≤ T ∧ Sy1 E c0 h ((nx E.G (fun _ => True) h d)^[m] u) (t + T) ∧
        ∀ j < m, Opn E.G (fun _ => True) h d ((nx E.G (fun _ => True) h d)^[j] u) →
          Seen E c0 t (t + T) (tgt E.G h d ((nx E.G (fun _ => True) h d)^[j] u))) ∨ St2 E c0 h (t + T)) ∧
      ∀ s, t ≤ s → s < t + T → ∀ i, Up E c0 s i → Gq E h d (qq E c0 (s + 1) i) := by
  induction m with
  | zero => intro u t S _
            exact ⟨0, .inl ⟨le_rfl, S, fun j hj => by omega⟩, fun s h1 h2 => by omega⟩
  | succ m ih =>
    intro u t S I
    have d2 := C.d2
    have I' := oi_nx (ok := fun _ => True) C.hd (by omega) trivial I
    have hW : Wok E.G (fun _ => True) h u.r := by obtain ⟨V, I⟩ := I; exact I.W
    obtain ⟨T, a1, a2, a3⟩ := phase1 C hW S
    have hgood : ∀ s, t ≤ s → s < t + T → ∀ i, Up E c0 s i → Gq E h d (qq E c0 (s + 1) i) := by
      intro s h1 h2 i U
      rcases a3 s h1 h2 i U with h3 | ⟨h3, h4⟩
      · exact .inl ⟨u, I, h3⟩
      · rw [h3] at h4 ⊢
        rcases a2 with ⟨a2, -⟩ | a2
        · exact .inl ⟨_, I', .inl ⟨0, none, by omega, (a2 i).2.1, .inl rfl⟩⟩
        · obtain ⟨a0, z, p0, S'⟩ := st2_sy2 C a2
          exact .inr (sy2_gs S' h4)
    rcases a2 with ⟨a2, a4⟩ | a2
    · obtain ⟨T', b1, b2⟩ := ih a2 I'
      refine ⟨T + T', ?_, fun s h1 h2 i U => ?_⟩
      · rw [← Nat.add_assoc]
        rcases b1 with ⟨b1, b3, b4⟩ | b1
        · refine .inl ⟨by omega, b3, fun j hj h' => ?_⟩
          cases j with
          | zero => exact seen_mono (a4 h') (by omega) (by omega)
          | succ j => exact seen_mono (b4 j (by omega) h') (by omega) (by omega)
        · exact .inr b1
      · by_cases h3 : s < t + T
        · exact hgood s h1 h3 i U
        · exact b2 s (by omega) (by omega) i U
    · exact ⟨T, .inr a2, hgood⟩

theorem rc_true {v : Fin n} {ok : Fin n → Prop} (hv : Rc G ok h v) : Rc G (fun _ => True) h v := by
  obtain ⟨l, hl⟩ := hv
  refine ⟨l, ?_⟩
  revert hl
  generalize h = w
  induction l generalizing w with
  | nil => exact id
  | cons o l ih => intro hl; obtain ⟨h1, -, h3⟩ := go_cons.1 hl; exact go_cons.2 ⟨h1, trivial, ih _ h3⟩

/-- In the second phase every node of the component is visited again and again. -/
theorem live2 (C : Ctx E c0 h d) {σ : Sg} {t : ℕ} (S : Sy2 E c0 h d a0 z p0 σ t) (hg : σ.g = 0)
    (hs : σ.s = 0) {v : Fin n} (hv : Rc E.G (fun v => v ≠ E.g) h v) : Io E c0 v := by
  intro T
  have d2 := C.d2
  obtain ⟨V, I⟩ := S.S.I
  obtain ⟨T1, σ1, a1, a2, a3, a4, a5, -⟩ := iter2 C T S hg hs
  obtain ⟨V1, I1⟩ := a2.S.I
  obtain ⟨N, b1, b2, -⟩ := tour (ok := fun v => v ≠ E.g) C.hd (by omega) C.hg _ _ I1
  obtain ⟨T2, σ2, c1, c2, c3, c4, c5, -⟩ := iter2 C N a2 a4 a5
  rw [b2] at c3
  have J : Inv E.G (fun v => v ≠ E.g) h d (fun w => w = h) st0 :=
    inv_st0 (by omega) (lt_of_le_of_lt (Nat.zero_le _) h.isLt) rfl
  obtain ⟨N', -, -, e3⟩ := tour (ok := fun v => v ≠ E.g) C.hd (by omega) C.hg _ _ J
  rcases e3 v hv with h1 | ⟨m, h1, h2, h3⟩
  · refine ⟨t + T1, by omega, ?_⟩
    have hk := C.hk
    exact ⟨⟨4, by omega⟩, a2.l4 _ rfl, h1 ▸ (a2.hm ⟨4, by omega⟩ (by simp) (a2.l4 _ rfl)).2⟩
  · obtain ⟨T3, σ3, -, -, -, -, -, f1, -⟩ := iter2 C N' c2 c4 c5
    rw [c3] at f1
    obtain ⟨s, g1, g2, g3⟩ := f1 m h1 h2
    exact ⟨s, by omega, h3 ▸ g3⟩

/-- **Every node of the component of the home is visited again and again.** -/
theorem live (C : Ctx E c0 h d) (S : Sy1 E c0 h st0 0) {v : Fin n}
    (hv : Rc E.G (fun v => v ≠ E.g) h v) : Io E c0 v := by
  have d2 := C.d2
  have I0 := oi_st0 (G := E.G) (ok := fun _ => True) (h := h) (d := d) (by omega)
  by_cases h2 : ∃ t, St2 E c0 h t
  · obtain ⟨t, h2⟩ := h2
    obtain ⟨a0, z, p0, S'⟩ := st2_sy2 C h2
    exact live2 C S' rfl rfl hv
  intro T
  have hit : ∀ m, ∀ {u : Ou} {t : ℕ}, Sy1 E c0 h u t → OI E.G (fun _ => True) h d u → ∃ T,
      m ≤ T ∧ Sy1 E c0 h ((nx E.G (fun _ => True) h d)^[m] u) (t + T) ∧
        ∀ j < m, Opn E.G (fun _ => True) h d ((nx E.G (fun _ => True) h d)^[j] u) →
          Seen E c0 t (t + T) (tgt E.G h d ((nx E.G (fun _ => True) h d)^[j] u)) := by
    intro m u t S I
    obtain ⟨T, h3 | h3, -⟩ := iter1 C m S I
    · exact ⟨T, h3⟩
    · exact absurd ⟨_, h3⟩ h2
  have hoi : ∀ m, OI E.G (fun _ => True) h d ((nx E.G (fun _ => True) h d)^[m] st0) := by
    intro m
    induction m with
    | zero => exact I0
    | succ m ih => rw [Function.iterate_succ_apply']; exact oi_nx C.hd (by omega) trivial ih
  obtain ⟨T1, a1, a2, -⟩ := hit T S I0
  obtain ⟨V1, I1⟩ := hoi T
  obtain ⟨N, b1, b2, -⟩ := tour C.hd (by omega) trivial _ _ I1
  obtain ⟨T2, c1, c2, -⟩ := hit N a2 (hoi T)
  rw [b2] at c2
  have J : Inv E.G (fun _ => True) h d (fun w => w = h) st0 :=
    inv_st0 (by omega) (lt_of_le_of_lt (Nat.zero_le _) h.isLt) rfl
  obtain ⟨N', -, -, e3⟩ := tour C.hd (by omega) trivial _ _ J
  rcases e3 v (rc_true hv) with h1 | ⟨m, h1, h2, h3⟩
  · have hk := C.hk
    exact ⟨0 + T1, by omega, ⟨4, by omega⟩, (a2 _).1, h1 ▸ (a2 _).2.2⟩
  · obtain ⟨T3, -, -, f1⟩ := hit N' c2 I0
    obtain ⟨s, g1, g2, g3⟩ := f1 m h1 h2
    exact ⟨s, by omega, h3 ▸ g3⟩

/-- **Every state is good.** -/
theorem good (C : Ctx E c0 h d) (S : Sy1 E c0 h st0 0) : ∀ t i, Gq E h d (qq E c0 t i) := by
  have d2 := C.d2
  have I0 := oi_st0 (G := E.G) (ok := fun _ => True) (h := h) (d := d) (by omega)
  have key : ∀ t i, Up E c0 t i → Gq E h d (qq E c0 (t + 1) i) := by
    intro t i U
    obtain ⟨T, h1, h2⟩ := iter1 C (t + 1) S I0
    by_cases h3 : t < 0 + T
    · exact h2 t (by omega) h3 i U
    · rcases h1 with ⟨h1, -⟩ | h1
      · omega
      · obtain ⟨a0, z, p0, S'⟩ := st2_sy2 C h1
        obtain ⟨T', σ', b1, -, -, -, -, -, b2⟩ := iter2 C (t + 1) S' rfl rfl
        exact .inr (b2 t (by omega) (by omega) i U)
  intro t
  induction t with
  | zero => intro i; exact .inl ⟨st0, I0, .inl ⟨0, none, by omega, (S i).2.1, .inl rfl⟩⟩
  | succ t ih =>
    intro i
    by_cases U : Up E c0 t i
    · exact key t i U
    · rw [(step_dn U).1]; exact ih i

end

section

variable {n D k : ℕ} {G : PortGraph (Fin n) D} {h : Fin n} {d : ℕ}
variable {E : Env n D k} {c0 : Config n k} {a0 : Fin k} {z : Fin n} {p0 : ℕ}


/-! ## The memory -/

theorem deg_le_n (v : Fin n) : G.degree v ≤ n := by
  classical
  have h1 : ((Finset.range (G.degree v)).image (nb G v)).card = G.degree v := by
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro p hp q hq h
    exact nb_inj (by simpa using hp) (by simpa using hq) h
  rw [← h1]
  exact le_trans (Finset.card_le_univ _) (by simp)

theorem rv_num {K : ℕ} (hK : ∀ v, G.degree v < 2 ^ K) (v : Fin n) (p : ℕ) : rv G v p < 2 ^ K := by
  by_cases h : p < G.degree v
  · exact lt_trans (rv_lt h) (hK _)
  · have : rv G v p = 0 := by simp [rv, moveTo, h]
    rw [this]; exact Nat.two_pow_pos K

theorem sz_walk {K m : ℕ} (hK : ∀ v, G.degree v < 2 ^ K) {ok : Fin n → Prop} {v : Fin n} {r : Wk}
    (hr : Wok G ok v r) (hm : r.length ≤ m) : Sz (wL wE r) ((6 * K + 10) * m + 4) := by
  have h1 : ∀ e ∈ r, Sz (wE e) (6 * K + 6) := by
    clear hm
    induction r generalizing v with
    | nil => simp
    | cons e r ih =>
      obtain ⟨h1, -, h3, h4, h5⟩ := hr
      intro a ha
      rcases List.mem_cons.1 ha with rfl | ha
      · have a1 := sz_put (k := K) (x := a.1) (lt_trans h1 (hK _))
        have a2 := sz_put (k := K) (x := a.2.1) (by rw [h3]; exact rv_num hK _ _)
        have a3 := sz_put (k := K) (x := a.2.2) (by rw [h4]; exact hK _)
        exact (a1.comp (a2.comp a3)).mono (by omega)
      · exact ih h5 a ha
  exact (sz_wL h1).mono (Nat.add_le_add_right (Nat.mul_le_mul_left _ hm) _)

/-- The number of bits. -/
def bb (n d K : ℕ) : ℕ :=
  ((6 * K + 10) * (2 * n) + 4 + (2 * K + 2) + 4) * d + (6 * K + 10) * (2 * n) + 4 * (d * n) + 8 * K +
    4 * d + 100

theorem pow_num {L y : ℕ} (hd : 1 ≤ d) (hL : L ≤ n) (hy : y < d ^ L) : y < 2 ^ (d * n) :=
  lt_of_lt_of_le hy (le_trans (Nat.pow_le_pow_right hd hL) (by
    rw [pow_mul]; exact Nat.pow_le_pow_left (Nat.lt_two_pow_self).le n))

theorem sz_sg {K : ℕ} (hK : ∀ v, E.G.degree v < 2 ^ K) (hn : n < 2 ^ K) (hd : 1 ≤ d)
    {ok : Fin n → Prop} {σ : Sg} (h1 : σ.ph ≤ 1) (h2 : OI E.G ok h d σ.ou) (h3 : ∀ e ∈ σ.H, HE E h e)
    (h4 : σ.H.length ≤ d) (h5 : σ.g ≤ 2) (h6 : σ.s ≤ d) :
    Sz (wS σ) (4 + (2 * K + 2) + 2 * (2 * (d * n) + 2) + ((6 * K + 10) * (2 * n) + 4) +
      (((6 * K + 10) * (2 * n) + 4 + (2 * K + 2) + 4) * d + 4) + 6 + (2 * d + 2)) := by
  obtain ⟨V, I⟩ := h2
  have a1 := sz_put (k := 1) (x := σ.ph) (by omega)
  have a2 := sz_put (k := K) (x := σ.ou.L) (lt_of_le_of_lt I.Ln hn)
  have a3 := sz_put (k := d * n) (x := σ.ou.x) (pow_num hd I.Ln I.hx)
  have a4 := sz_put (k := d * n) (x := σ.ou.y) (pow_num hd (by have := I.Ln; omega) I.hy)
  have a5 := sz_walk hK I.W (m := 2 * n) (by have := I.Ln; have := I.hr; omega)
  have a6 : Sz (wL wH σ.H) (((6 * K + 10) * (2 * n) + 4 + (2 * K + 2) + 4) * d + 4) :=
    (sz_wL (b := (6 * K + 10) * (2 * n) + 4 + (2 * K + 2)) fun e he => by
      obtain ⟨b1, b2, -, b4⟩ := h3 e he
      exact (sz_walk hK b1 b4).comp (sz_put (lt_trans b2 (hK _)))).mono
      (Nat.add_le_add_right (Nat.mul_le_mul_left _ h4) _)
  have a7 := sz_put (k := 2) (x := σ.g) (by omega)
  have a8 := sz_put (k := d) (x := σ.s) (lt_of_le_of_lt h6 Nat.lt_two_pow_self)
  exact (a1.comp (a2.comp (a3.comp (a4.comp (a5.comp (a6.comp (a7.comp a8))))))).mono (by omega)

theorem sz_ob {K : ℕ} {ob : Option Ob} (h1 : ∀ b, ob = some b → b.b < 2 ^ K ∧ b.dg < 2 ^ K) :
    Sz (wL wO ob.toList) (4 * K + 20) := by
  have h2 : ∀ b ∈ ob.toList, Sz (wO b) (4 * K + 12) := by
    intro b hb
    obtain ⟨h3, h4⟩ := h1 b (by simpa using hb)
    have a3 := sz_put (k := 1) (x := b.sm.toNat) (by cases b.sm <;> simp)
    have a4 := sz_put (k := 1) (x := b.an.toNat) (by cases b.an <;> simp)
    exact ((sz_put h3).comp ((sz_put h4).comp (a3.comp a4))).mono (by omega)
  refine (sz_wL h2).mono ?_
  cases ob <;> simp

theorem sz_st {f : ℕ → ℕ} {b c : ℕ} (hf : Sz f b) (h : b ≤ c) : f 0 < 2 ^ c := by
  have := (hf.mono h) 0
  omega

theorem enc_N {K i θ : ℕ} (hi : i < 3 * d + 3) (hK : ∀ v, E.G.degree v < 2 ^ K) (hn : n < 2 ^ K)
    (hd : 1 ≤ d) {ok : Fin n → Prop} {σ : Sg} (h1 : σ.ph ≤ 1) (h2 : OI E.G ok h d σ.ou)
    (h3 : ∀ e ∈ σ.H, HE E h e) (h4 : σ.H.length ≤ d) (h5 : σ.g ≤ 2) (h6 : σ.s ≤ d) (h7 : θ ≤ 20 * n)
    {ob : Option Ob} (h8 : ∀ b, ob = some b → b.b < 2 ^ K ∧ b.dg < 2 ^ K) :
    enc (i, .N σ θ ob) < 2 ^ bb n d K := by
  have a0 := sz_put (k := d + 2) (x := i) (by
    have : d < 2 ^ d := Nat.lt_two_pow_self
    rw [pow_add]; omega)
  have a1 := sz_put (k := 2) (x := 3) (by norm_num)
  have a2 := sz_put (k := K + 5) (x := θ) (by rw [pow_add]; omega)
  have a3 := sz_ob h8
  have a4 := sz_sg hK hn hd h1 h2 h3 h4 h5 h6
  exact sz_st (a0.comp (a1.comp (a2.comp (a3.comp a4)))) (by unfold bb; omega)

theorem enc_p {K i p c : ℕ} (hi : i < 3 * d + 3) (hc : c < 4) (hp : p < 2 ^ K) :
    put i (put c (put p 0)) < 2 ^ bb n d K := by
  have a0 := sz_put (k := d + 2) (x := i) (by
    have : d < 2 ^ d := Nat.lt_two_pow_self
    rw [pow_add]; omega)
  exact sz_st (a0.comp ((sz_put (k := 2) (x := c) hc).comp (sz_put hp))) (by unfold bb; omega)

theorem enc_J {K i : ℕ} (hi : i < 3 * d + 3) : enc (i, .J) < 2 ^ bb n d K := by
  have a0 := sz_put (k := d + 2) (x := i) (by
    have : d < 2 ^ d := Nat.lt_two_pow_self
    rw [pow_add]; omega)
  exact sz_st (a0.comp (sz_put (k := 0) (x := 0) (by simp))) (by unfold bb; omega)

theorem gq_lt (hd : ∀ v, E.G.degree v ≤ d) (hd1 : 1 ≤ d) {K i : ℕ} (hn : n < 2 ^ K)
    (hi : i < 3 * d + 3) {q : Q} (hq : Gq E h d q) : enc (i, q) < 2 ^ bb n d K := by
  have hK : ∀ v, E.G.degree v < 2 ^ K := fun v => lt_of_le_of_lt (deg_le_n v) hn
  have h0 := Nat.two_pow_pos K
  rcases hq with ⟨u, I, h1⟩ | ⟨z, p0, σ, S, dz, nz, h1⟩
  · rcases h1 with ⟨θ, ob, h2, rfl, h3⟩ | ⟨p, v, h2, rfl | rfl⟩ | rfl
    · refine enc_N (E := E) (h := h) hi hK hn hd1 (by simp) I (by simp) (by simp) (by simp) (by simp) ?_ ?_
      · obtain ⟨V, I⟩ := I
        have := I.Ln; have := I.hr; omega
      · rintro b rfl
        rcases h3 with h3 | h3
        · simp at h3
        · obtain rfl := Option.some.inj h3
          exact ⟨rv_num hK _ _, hK _⟩
    · exact enc_p hi (by omega) (lt_trans h2 (hK _))
    · exact enc_p hi (by omega) (lt_trans h2 (hK _))
    · exact enc_J hi
  · rcases h1 with ⟨θ, ob, h2, rfl, h3⟩ | ⟨p, v, h2, rfl | rfl⟩ | rfl
    · have hl := si_len S hd dz nz
      refine enc_N (E := E) (h := h) hi hK hn hd1 S.ph.le S.I S.Hk (by omega) S.g2 ?_ ?_ fun b hb => ?_
      · by_cases hg : σ.g ≤ 1
        · have := S.sH hg; omega
        · exact ((S.s2 (by have := S.g2; omega)).trans_le (hd _)).le
      · have h4 : (mkw σ).length ≤ 2 * n := by
          rcases si_mkw S with h5 | ⟨e, h5, h6⟩
          · rw [h5]; simp
          · rw [h6]; exact (S.Hk e h5).2.2.2
        obtain ⟨V, I⟩ := S.I
        have := I.Ln; have := I.hr; unfold N0 at h2; omega
      · obtain ⟨h4, v, h5⟩ := h3 b hb
        refine ⟨?_, by rw [h5]; exact hK _⟩
        rcases h4 with h4 | ⟨v, h4⟩
        · rw [h4]; exact h0
        · exact lt_trans h4 (hK _)
    · exact enc_p hi (by omega) (lt_trans h2 (hK _))
    · exact enc_p hi (by omega) (lt_trans h2 (hK _))
    · exact enc_J hi

theorem bb_le {l : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d) (hl : 1 ≤ l) : bb n d (l + 1) ≤ 400 * (n * d * l) := by
  have h1 : n * d ≤ n * d * l := Nat.le_mul_of_pos_right _ hl
  have h2 : n ≤ n * d := Nat.le_mul_of_pos_right _ hd
  have h3 : d ≤ n * d := Nat.le_mul_of_pos_left _ hn
  have h4 : n * l ≤ n * d * l := Nat.mul_le_mul_right _ h2
  have h5 : d * l ≤ n * d * l := Nat.mul_le_mul_right _ h3
  have h6 : l ≤ d * l := Nat.le_mul_of_pos_left _ hd
  have h7 : bb n d (l + 1) = 12 * (n * d * l) + 36 * (n * d) + 2 * (d * l) + 16 * d + 12 * (n * l) +
      32 * n + 8 * l + 108 := by unfold bb; ring
  omega

/-! ## The runs -/

/-- A run on an instance. -/
theorem ctx (hd2 : 2 ≤ d) (w : GHInst) (hw : Fits axes_graph_home w) (hk : w.k = 3 * d + 3)
    (hdeg : ∀ v, w.G.degree v ≤ d) (B : Finset (Fin w.k)) (adv : ByzAdv w.n w.k) (ha : HoleAdv)
    (hB : B.card ≤ w.f) : B = ∅ ∧ Ctx (envOf axes_graph_home w (proto d) B adv ha)
      (initConfig axes_graph_home.marking axes_graph_home.pebbles (proto d) w.h w.start) w.h d := by
  obtain ⟨-, hf0, hroot⟩ := hw
  have hB0 : B = ∅ := Finset.card_eq_zero.1 (Nat.le_zero.1 (hf0 rfl ▸ hB))
  exact ⟨hB0,
    { P := rfl
      B := hB0
      hl := w.noLoops
      hg := Ne.symm w.hole_ne_home
      hd := hdeg
      d2 := hd2
      hk := hk
      pos0 := hroot rfl
      al0 := fun _ => rfl
      st0 := fun _ => rfl }⟩

theorem sy1_zero (C : Ctx E c0 h d) : Sy1 E c0 h st0 0 := fun i =>
  ⟨C.al0 i, by show (dec (c0.state i)).2 = _; rw [C.st0 i, dec_enc]; rfl, C.pos0 i⟩

theorem reach_rc {g v : Fin n} (hv : Reach G g h v) : Rc G (fun v => v ≠ g) h v := by
  induction hv with
  | refl => exact ⟨[], rfl⟩
  | tail _ h2 ih =>
    obtain ⟨l, hl⟩ := ih
    obtain ⟨-, h3, h4⟩ := h2
    obtain ⟨p, h5, h6⟩ := adj_iff.1 h4
    exact ⟨l ++ [p], go_append.2 ⟨_, hl, go_one.2 ⟨h5, by rw [h6]; exact h3, h6⟩⟩⟩

theorem solves (hd2 : 2 ≤ d) (w : GHInst) (hw : Fits axes_graph_home w) (hk : w.k = 3 * d + 3)
    (hdeg : ∀ v, w.G.degree v ≤ d) : SolvesW axes_graph_home (proto d) w := by
  intro ha B adv hB
  obtain ⟨rfl, C⟩ := ctx hd2 w hw hk hdeg B adv ha hB
  intro v hv T
  obtain ⟨t, h1, i, h2, h3⟩ := live C (sy1_zero C) (reach_rc hv) T
  exact ⟨t, h1, i, by simp, h2, h3⟩

theorem stateBound (hd2 : 2 ≤ d) (w : GHInst) (hw : Fits axes_graph_home w) (hk : w.k = 3 * d + 3)
    (hdeg : ∀ v, w.G.degree v ≤ d) :
    StateBound axes_graph_home (proto d) w (bb w.n d (Nat.log2 w.n + 1)) := by
  intro ha B adv hB t i _
  obtain ⟨-, C⟩ := ctx hd2 w hw hk hdeg B adv ha hB
  show ((envOf axes_graph_home w (proto d) B adv ha).run _ t).state i < _
  rw [state_eq C]
  exact gq_lt C.hd (by omega) Nat.lt_log2_self (by have := i.isLt; omega) (good C (sy1_zero C) t i)

/-- A protocol whose first states are not zero needs a bit. -/
theorem one_le_bits (P : Proto) (w : GHInst) (hk : 0 < w.k) (hP : ∀ i, 1 ≤ P.init i) {b : ℕ}
    (hb : StateBound axes_graph_home P w b) : 1 ≤ bitsOf axes_graph_home P w := by
  classical
  have hex : ∃ b, StateBound axes_graph_home P w b := ⟨_, hb⟩
  unfold bitsOf
  rw [dite_eq_left hex]
  rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | h0
  · have h1 := Nat.find_spec hex
    rw [h0] at h1
    have h2 := h1 holeIdle ∅ advIdle (by simp) 0 ⟨0, hk⟩ (by simp)
    have h3 : 1 ≤ (runOf axes_graph_home w P ∅ advIdle holeIdle 0).state ⟨0, hk⟩ := hP _
    simp only [Nat.pow_zero] at h2
    omega
  · exact h0

/-! ## Degree one: the component of the home is the home -/

/-- Everybody stays. -/
def proto1 : Proto where
  init _ := 1
  say s := s
  act _ _ := (1, ⟨none, none, .keep⟩)

theorem adj_one (hd : ∀ v, G.degree v ≤ 1) {a b c : Fin n} (h1 : Papers.BlackHoleModel.Adj G a b)
    (h2 : Papers.BlackHoleModel.Adj G a c) : b = c := by
  obtain ⟨p, h3, h4⟩ := adj_iff.1 h1
  obtain ⟨q, h5, h6⟩ := adj_iff.1 h2
  have := hd a
  obtain rfl : p = q := by omega
  exact h4.symm.trans h6

theorem reach_one (hc : PConnected G) (hd : ∀ v, G.degree v ≤ 1) {g v : Fin n} (hg : g ≠ h)
    (hv : Reach G g h v) : v = h := by
  have h1 : ∀ v, Relation.ReflTransGen (Papers.BlackHoleModel.Adj G) h v →
      v = h ∨ Papers.BlackHoleModel.Adj G h v := by
    intro v hv
    induction hv with
    | refl => exact .inl rfl
    | tail _ h2 ih =>
      rcases ih with rfl | ih
      · exact .inr h2
      · exact .inl (adj_one hd h2 (adj_symm ih))
  have h2 := (h1 g (hc h g)).resolve_left hg
  induction hv with
  | refl => rfl
  | tail _ h3 ih =>
    obtain ⟨-, h4, h5⟩ := h3
    rw [ih] at h5
    exact absurd (adj_one hd h5 h2) h4

theorem run_one (w : GHInst) (hw : Fits axes_graph_home w) (B : Finset (Fin w.k))
    (adv : ByzAdv w.n w.k) (ha : HoleAdv) (hB : B = ∅) (t : ℕ) (i : Fin w.k) :
    (runOf axes_graph_home w proto1 B adv ha t).alive i = true ∧
      (runOf axes_graph_home w proto1 B adv ha t).pos i = w.h ∧
      (runOf axes_graph_home w proto1 B adv ha t).state i = 1 := by
  subst hB
  induction t with
  | zero => exact ⟨rfl, hw.2.2 rfl i, rfl⟩
  | succ t ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    have hne := Ne.symm w.hole_ne_home
    unfold runOf at h1 h2 h3 ⊢
    rw [Env.run_succ]
    simp only [Env.round, Env.honestUp, Env.up, Env.dest, Env.res, h1, h2, h3]
    simp [envOf, proto1, moveTo, hne]

/-! ## The instances -/

/-- One edge. -/
def edge : PortGraph (Fin 2) 1 where
  degree _ := 1
  degree_le _ := le_rfl
  nbr v _ := 1 - v
  nbr_inj v p q _ _ h := absurd (Subsingleton.elim p q) h
  rev _ _ := 0
  rev_valid _ _ _ := by simp
  rev_spec v _ _ := by revert v; decide

/-- One edge between the home and the hole. -/
def edgeInst (k : ℕ) : GHInst where
  n := 2
  D := 1
  G := edge
  noLoops := by
    intro v p hp
    clear hp
    show (1 - v : Fin 2) ≠ v
    clear p
    revert v; decide
  connected := by
    have h1 : ∀ v : Fin 2, Papers.BlackHoleModel.Adj edge v (1 - v) := fun v => ⟨0, by simp [edge], rfl⟩
    intro x y
    by_cases h2 : x = y
    · rw [h2]
    · have h3 : y = 1 - x := by revert x y; decide
      rw [h3]; exact .single (h1 x)
  h := 0
  g := 1
  hole_ne_home := by decide
  k := k
  f := 0
  start _ := 0
  start_safe _ := by decide

/-- **[Bhattacharya2025Perpetual] Theorem 12 (p. 15), Corollary 63 (p. 56)**: `3 d + 3` agents that
know the bound `d` on the degrees, but neither the graph nor its size, explore the component of the home
of every graph minus its gray hole perpetually, with `O(n d log n)` bits. -/
theorem graph_home_upper :
    Claims.gray_hole_exploration.obligation_Bhattacharya2025Perpetual_graph_home_0_at_model := by
  refine ⟨400, fun d hd => ?_⟩
  rcases Nat.lt_or_ge d 2 with h2 | h2
  · obtain rfl : d = 1 := by omega
    refine ⟨(⟨0, 6, 0, proto1⟩ : GHAlgo), le_rfl,
      ⟨⟨edgeInst 6, trivial, fun _ => rfl, fun _ _ => rfl⟩, ⟨rfl, fun h => absurd h (by decide),
        fun h => absurd h (by decide)⟩, (Finset.sup_le fun v _ => le_rfl : Finset.univ.sup (edgeInst 6).G.degree ≤ 1)⟩, ?_⟩
    rintro ⟨w, hw⟩ hadm hdeg
    have hk : w.k = 6 := hadm.1
    have hdeg : ∀ v, w.G.degree v ≤ 1 := fun v =>
      le_trans (Finset.le_sup (f := w.G.degree) (Finset.mem_univ v)) hdeg
    have hB : ∀ B : Finset (Fin w.k), B.card ≤ w.f → B = ∅ := fun B hB =>
      Finset.card_eq_zero.1 (Nat.le_zero.1 (hw.2.1 rfl ▸ hB))
    have hs : StateBound axes_graph_home proto1 w 1 := by
      intro ha B adv h3 t i _
      rw [(run_one w hw B adv ha (hB B h3) t i).2.2]
      norm_num
    refine ⟨?_, one_le_bits proto1 w (by omega) (fun _ => le_rfl) hs,
      le_trans (bitsOf_le _ _ _ _ hs) (by omega)⟩
    intro ha B adv h3 v hv T
    have h0 : 0 < w.k := by omega
    have h4 := run_one w hw B adv ha (hB B h3) T ⟨0, h0⟩
    exact ⟨T, le_rfl, ⟨0, h0⟩, by rw [hB B h3]; simp, h4.1,
      h4.2.1.trans (reach_one w.connected hdeg w.hole_ne_home hv).symm⟩
  · refine ⟨(⟨0, 3 * d + 3, 0, proto d⟩ : GHAlgo), le_rfl,
      ⟨⟨pathInst (3 * d + 3), trivial, fun _ => rfl, fun _ _ => rfl⟩, ⟨rfl, fun h => absurd h (by decide),
        fun h => absurd h (by decide)⟩, 
          (Finset.sup_le fun v _ => (path3.degree_le v).trans h2 :
            Finset.univ.sup (pathInst (3 * d + 3)).G.degree ≤ d)⟩, ?_⟩
    rintro ⟨w, hw⟩ hadm hdeg
    have hk : w.k = 3 * d + 3 := hadm.1
    have hdeg : ∀ v, w.G.degree v ≤ d := fun v =>
      le_trans (Finset.le_sup (f := w.G.degree) (Finset.mem_univ v)) hdeg
    have hs := stateBound h2 w hw hk hdeg
    refine ⟨solves h2 w hw hk hdeg, one_le_bits (proto d) w (by omega)
      (fun i => le_trans (by omega) (two_le_put _ _)) hs, le_trans (bitsOf_le _ _ _ _ hs) ?_⟩
    have hn : 2 ≤ w.n := by
      have h3 := w.h.isLt
      have h4 := w.g.isLt
      have h5 : w.g.val ≠ w.h.val := fun h' => w.hole_ne_home (Fin.ext h')
      omega
    have hl : 1 ≤ Nat.log2 w.n := (Nat.le_log2 (by omega)).2 (by omega)
    exact le_trans (bb_le (by omega) hd hl) (Nat.le_add_right _ _)

end

end MobilityMatters.Survey.GrayHoleExploration.Rows.GraphHomeUpper
