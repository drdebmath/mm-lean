module

public import MobilityMatters.Survey.GatheringGraphs.FaultBudget.SizeCertificate
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# A size test for port graphs with a token oracle

One agent, the explorer, starts at the node `v` of an unknown port graph and has a guess `N` of the
number of nodes. It sees the degree of its node, the port by which it arrived, and one bit, the
**token**: "I am at `v`". It keeps a list of paths from `v`, each a list of (port out, port in), first
the empty path. For each path and each port of its end it goes to the neighbour `x` and compares `x`
with the end of every path of the list: it walks this path backwards from `x`, compares the ports of
arrival, and looks at the token. If no path fits, the longer path joins the list. A degree of `N` or
more, or more than `N` paths, is a failure.

**The rule.** `step N : State → Obs → State × Option ℕ` is one round: the new state and the port to
take, if any. `State` holds only lists of numbers, numbers and bits, so an agent can carry it. One
**check** (one path, one port, one path to compare) takes `checkLen N = 4 N + 4` rounds and starts and
ends at `v`; a whole turn takes `turnLen N = N ^ 3 * (4 N + 4)` rounds, and a rule that is finished
earlier stays at `v`. `Walk` says that sequences of nodes, ports of arrival, token bits and states
follow the rule for `T` rounds. The token bits are arbitrary there, so they may depend on the time
and on anything else; `conf_walk` gives such a walk for every graph and every oracle.

**Sources.** The rule is ours: point (c) of the contract of hub task #7075 (25 Dec 2026), for a
gathering algorithm that replaces the one of [Dieudonne2014Mischief], Theorem 3.10 (p. 1:14), where
the size of the graph is unknown. Compare procedure EST of [Bouchard2016Byzantine], §4 (p. 21), which
also explores with a token. Neither printed algorithm is formalised here. The guesses `2 ^ 2 ^ i` are
points B4 and U6 of the same contract.

**Status.** `hG`: `H` is the graph of the valid ports of `G`. `hc`: `H` is connected. `hw`: the
sequences are a `Walk` of `T` rounds from `v`. `hs`: in these rounds the token bit is set only at `v`.
`he`: in these rounds the token bit is set whenever the explorer is at `v`.

| source | Lean name | status |
|---|---|---|
| #7075 (c), U2: success gives `n ≤ N` | `Walk.sound` | PROVED; hypotheses `hG`, `hc`, `hw`, `hs`; missed tokens are allowed |
| #7075 (c), U5: success if `n ≤ N`, distinct ends, exactly `n` paths | `Walk.exact` | PROVED; hypotheses `hG`, `hc`, `hw`, `hs`, `he`, `n ≤ N`, `turnLen N ≤ T` |
| #7075 U6: the rule is finished after `turnLen N` rounds | `finished`, `turnLen_le` | PROVED, for every sequence of observations |
| #7075 (c): the explorer is at `v` after each check | `Walk.back_home` | PROVED; hypothesis `hw`; every token |
| ours: the explorer is at `v` and at rest once it is finished | `Walk.at_rest` | PROVED; hypothesis `hw`; every token |
| ours: the rule takes only ports of its node | `step_port_lt` | PROVED |
| ours: walks exist | `conf_walk` | PROVED, for every graph and oracle |
| #7075 B4: product of the earlier guesses | `prod_guess_lt` | PROVED |
| #7075 B4: the first sufficient guess | `exists_first_guess` | PROVED |
| #7075 B4, U6: start of a stage, total time | `start_le`, `total_time` | PROVED; hypotheses: `T 0 = 0` and the recursion `T (i + 1) + 1 ≤ guess i ^ e * (T i + 1)` |
| [Dieudonne2014Mischief], Theorem 3.10 (p. 1:14) | none | NOT STATED here |

That a group of agents plays the token, and that the stages of the algorithm satisfy the recursion, is
not part of this file.
-/

namespace MobilityMatters.Survey.GatheringGraphs.FaultBudget.SizeTest
open MobilityMatters.Graphs.AgentsRound
open SizeCertificate

/-! ## The rule -/

/-- what the explorer sees in one round: the degree of its node, the port by which it arrived (read
only in the round after a move), and the token bit -/
structure Obs where
  /-- the degree of the node -/
  deg : ℕ
  /-- the port of arrival -/
  arr : ℕ
  /-- the token bit -/
  tok : Bool

/-- the state of one check -/
structure Probe where
  /-- the edges still to take: port out, and the port of arrival to compare with; `none` marks the
  edge that is examined -/
  todo : List (ℕ × Option ℕ)
  /-- set in the round after a move outwards: the port of arrival to compare with -/
  due : Option (Option ℕ)
  /-- the ports that lead back to the start, the next one first -/
  trail : List ℕ
  /-- the way out is over -/
  fin : Bool
  /-- the last port of arrival was the right one -/
  ok : Bool
  /-- the degree of the end of the path -/
  deg : ℕ
  /-- the port of arrival of the examined edge -/
  port : ℕ
  /-- the comparison ended at the token -/
  hit : Bool

/-- read the port of arrival `p` of a move outwards -/
def absorb (s : Probe) (p : ℕ) : Probe :=
  match s.due with
  | none => s
  | some none => { s with due := none, trail := p :: s.trail, port := p }
  | some (some e) => { s with due := none, trail := p :: s.trail, ok := decide (p = e) }

/-- the action at a node of degree `d` with token bit `b`: the next edge outwards, or the end of the way
out, or the next edge back -/
def act (s : Probe) (d : ℕ) (b : Bool) : Probe × Option ℕ :=
  match s.fin, s.ok, s.todo, s.trail with
  | true, _, _, [] => (s, none)
  | true, _, _, p :: l => if p < d then ({ s with trail := l }, some p) else (s, none)
  | false, false, _, _ => ({ s with fin := true }, none)
  | false, true, [], _ => ({ s with fin := true, hit := b }, none)
  | false, true, (c, some e) :: l, _ =>
      if c < d then ({ s with todo := l, due := some (some e) }, some c)
      else ({ s with fin := true }, none)
  | false, true, (c, none) :: l, _ =>
      if c < d then ({ s with todo := l, due := some none, deg := d }, some c)
      else ({ s with fin := true, deg := d }, none)

/-- one round of a check -/
def probeStep (s : Probe) (o : Obs) : Probe × Option ℕ := act (absorb s o.arr) o.deg o.tok

/-- the edges of a path, with the ports of arrival to compare with -/
def items (q : Word) : List (ℕ × Option ℕ) := q.map fun x => (x.1, some x.2)
/-- the path walked backwards -/
def flip (q : Word) : Word := q.reverse.map Prod.swap

/-- the start of a check: go along `q`, take port `a`, walk `q'` backwards -/
def start (q : Word) (a : ℕ) (q' : Word) : Probe :=
  ⟨items q ++ (a, none) :: items (flip q'), none, [], false, true, 0, 0, false⟩

/-- the state of the explorer -/
structure State where
  /-- the paths found so far -/
  paths : List Word
  /-- the index of the path whose end is examined -/
  i : ℕ
  /-- the port examined -/
  a : ℕ
  /-- the index of the path to compare with -/
  k : ℕ
  /-- the result, once the explorer is finished -/
  res : Option Bool
  /-- the round within the check -/
  clk : ℕ
  /-- the state of the check -/
  probe : Probe

/-- path number `i` -/
def pathAt (Q : List Word) (i : ℕ) : Word := Q.getD i []

/-- the state at the start of a check -/
def begin' (Q : List Word) (i a k : ℕ) : State :=
  ⟨Q, i, a, k, none, 0, start (pathAt Q i) a (pathAt Q k)⟩

/-- the final state with result `b` -/
def stop (Q : List Word) (b : Bool) : State := ⟨Q, 0, 0, 0, some b, 0, start [] 0 []⟩

/-- the state after a check that ended in `p` -/
def next (N : ℕ) (Q : List Word) (i a k : ℕ) (p : Probe) : State :=
  if N ≤ p.deg then stop Q false
  else if p.deg ≤ a then
    if i + 1 < Q.length then begin' Q (i + 1) 0 0 else stop Q true
  else if p.hit = true then begin' Q i (a + 1) 0
  else if k + 1 < Q.length then begin' Q i a (k + 1)
  else if Q.length < N then begin' (Q ++ [pathAt Q i ++ [(a, p.port)]]) i (a + 1) 0
  else stop Q false

/-- the number of rounds of one check -/
def checkLen (N : ℕ) : ℕ := 4 * N + 4
/-- the number of rounds of a turn: `N ^ 3` checks -/
def turnLen (N : ℕ) : ℕ := N ^ 3 * checkLen N

/-- one round of the explorer: the new state, and the port to take -/
def step (N : ℕ) (s : State) (o : Obs) : State × Option ℕ :=
  match s.res with
  | some _ => (s, none)
  | none =>
    if s.clk + 1 < checkLen N then
      (⟨s.paths, s.i, s.a, s.k, none, s.clk + 1, (probeStep s.probe o).1⟩, (probeStep s.probe o).2)
    else (next N s.paths s.i s.a s.k (probeStep s.probe o).1, none)

/-- the first state: only the empty path -/
def init (N : ℕ) : State := if N = 0 then stop [[]] false else begin' [[]] 0 0 0

/-- the rule takes only ports of its node -/
theorem step_port_lt {N : ℕ} {s : State} {o : Obs} {p : ℕ} (h : (step N s o).2 = some p) :
    p < o.deg := by
  have key : ∀ (s : Probe) (d : ℕ) (b : Bool), (act s d b).2 = some p → p < d := by
    intro s d b h
    unfold act at h
    split at h <;> (try split at h) <;> simp_all
  unfold step at h
  split at h
  · simp at h
  · split at h
    · exact key _ _ _ h
    · simp at h

/-- a finished explorer does nothing -/
theorem step_done {N : ℕ} {s : State} (o : Obs) (h : s.res ≠ none) : step N s o = (s, none) := by
  unfold step
  split
  · rfl
  · contradiction

/-! ## The number of rounds -/

theorem turnLen_le (N : ℕ) : turnLen N ≤ 8 * N ^ 4 := by
  rcases Nat.eq_zero_or_pos N with rfl | h
  · simp [turnLen]
  · calc turnLen N ≤ N ^ 3 * (8 * N) := Nat.mul_le_mul_left _ (by unfold checkLen; omega)
      _ = _ := by ring

/-- finished, or `t` rounds are accounted for by the counters -/
def Counted (N t : ℕ) (s : State) : Prop :=
  s.res ≠ none ∨ (s.i < s.paths.length ∧ s.paths.length ≤ N ∧ s.a < N ∧ s.k < s.paths.length ∧
    s.clk < checkLen N ∧ t ≤ (s.i * N ^ 2 + s.a * N + s.k) * checkLen N + s.clk)

theorem counted_next {N t i a k : ℕ} {Q : List Word} (p : Probe) (hi : i < Q.length)
    (hN : Q.length ≤ N) (ha : a < N) (hk : k < Q.length)
    (ht : t ≤ (i * N ^ 2 + a * N + k + 1) * checkLen N) : Counted N t (next N Q i a k p) := by
  have mono : ∀ m, i * N ^ 2 + a * N + k + 1 ≤ m → t ≤ m * checkLen N + 0 := fun m hm =>
    ht.trans (Nat.mul_le_mul_right _ hm)
  have h0 : 0 < checkLen N := by unfold checkLen; omega
  unfold next
  split_ifs with h1 h2 h3 h4 h5 h6
  · exact .inl (by simp [stop])
  · refine .inr ⟨h3, hN, by simp only [begin']; omega, by simp only [begin']; omega, h0, mono _ ?_⟩
    have : (a + 1) * N ≤ N * N := Nat.mul_le_mul_right _ ha
    simp only [begin']
    nlinarith
  · exact .inl (by simp [stop])
  · refine .inr ⟨hi, hN, by simp only [begin']; omega, by simp only [begin']; omega, h0, mono _ ?_⟩
    simp only [begin']
    nlinarith
  · exact .inr ⟨hi, hN, ha, h5, h0, mono _ (by simp only [begin']; omega)⟩
  · refine .inr ⟨by simp only [begin', List.length_append]; omega,
      by simp only [begin', List.length_append, List.length_singleton]; omega,
      by simp only [begin']; omega,
      by simp only [begin', List.length_append, List.length_singleton]; omega, h0, mono _ ?_⟩
    simp only [begin']
    nlinarith
  · exact .inl (by simp [stop])

theorem counted_step {N t : ℕ} {s : State} (o : Obs) (h : Counted N t s) :
    Counted N (t + 1) (step N s o).1 := by
  by_cases hr : s.res = none
  · obtain h | ⟨h1, h2, h3, h4, h5, h6⟩ := h
    · exact absurd hr h
    unfold step
    rw [hr]
    dsimp only
    split_ifs with hc
    · exact .inr ⟨h1, h2, h3, h4, hc, by dsimp only; omega⟩
    · refine counted_next _ h1 h2 h3 h4 ?_
      rw [Nat.succ_mul]
      omega
  · rw [step_done o hr]
    exact .inl hr

/-- **Step bound.** After `turnLen N` rounds the explorer is finished, whatever it saw. -/
theorem finished {N : ℕ} {st : ℕ → State} {o : ℕ → Obs} (h0 : st 0 = init N)
    (h : ∀ t < turnLen N, st (t + 1) = (step N (st t) (o t)).1) : (st (turnLen N)).res ≠ none := by
  have key : ∀ t ≤ turnLen N, Counted N t (st t) := by
    intro t
    induction t with
    | zero =>
      intro _
      rw [h0, init]
      split_ifs with hN
      · exact .inl (by simp [stop])
      · exact .inr ⟨by simp [begin'], by simp [begin']; omega, by simp [begin']; omega,
          by simp [begin'], by simp [begin', checkLen], Nat.zero_le _⟩
    | succ t ih =>
      intro ht
      rw [h t ht]
      exact counted_step _ (ih (Nat.le_of_succ_le ht))
  obtain h | ⟨h1, h2, h3, h4, h5, h6⟩ := key _ le_rfl
  · exact h
  · exfalso
    generalize st (turnLen N) = s at *
    have e1 : (s.a + 1) * N ≤ N * N := Nat.mul_le_mul_right _ h3
    have e2 : (s.i + 1) * N ^ 2 ≤ N * N ^ 2 := Nat.mul_le_mul_right _ (by omega)
    have e3 : s.i * N ^ 2 + s.a * N + s.k + 1 ≤ N ^ 3 := by nlinarith
    have e4 := Nat.mul_le_mul_right (checkLen N) e3
    rw [Nat.succ_mul] at e4
    unfold turnLen at h6
    omega

/-! ## One check on a port graph -/

section
variable {V : Type*} {D : ℕ}

/-- the move `m` from `x` leads to `y`, with port of arrival `b`; without a move `b` is free -/
def MoveTo (G : PortGraph V D) (x : V) (m : Option ℕ) (y : V) (b : ℕ) : Prop :=
  match m with
  | none => y = x
  | some p => ∃ h : p < D, y = G.nbr x ⟨p, h⟩ ∧ b = (G.rev x ⟨p, h⟩).val

/-- the end of the path `q` from `v` -/
abbrev endOf (G : PortGraph V D) (v : V) (q : Word) : V := run G v (fwd q)

theorem back_eq (q : Word) : back q = fwd (flip q) := by
  simp [fwd, back, flip, Function.comp_def]

/-- the ports of the list lead from `x` back to `v` -/
def Home (G : PortGraph V D) (v : V) : V → List ℕ → Prop
  | x, [] => x = v
  | x, p :: l => ∃ h : p < D, p < G.degree x ∧ Home G v (G.nbr x ⟨p, h⟩) l

theorem Home.push {G : PortGraph V D} {v x : V} {l : List ℕ} (h : Home G v x l) (c : Fin D)
    (hc : c.val < G.degree x) : Home G v (G.nbr x c) ((G.rev x c).val :: l) :=
  ⟨(G.rev x c).isLt, G.rev_valid x c hc, by simpa only [Fin.eta, G.rev_spec x c hc] using h⟩

/-- `M` rounds of a check -/
structure ProbeRun (G : PortGraph V D) (M : ℕ) (pos : ℕ → V) (arr : ℕ → ℕ) (tok : ℕ → Bool)
    (pr : ℕ → Probe) : Prop where
  /-- the states follow the rule -/
  state : ∀ t < M, pr (t + 1) = (probeStep (pr t) ⟨G.degree (pos t), arr t, tok t⟩).1
  /-- the nodes follow the rule -/
  move : ∀ t < M, MoveTo G (pos t) (probeStep (pr t) ⟨G.degree (pos t), arr t, tok t⟩).2
    (pos (t + 1)) (arr (t + 1))

/-- in round `t` the explorer is at `x`, and its state is `A` once it has read the port of arrival -/
def Here (pos : ℕ → V) (arr : ℕ → ℕ) (pr : ℕ → Probe) (t : ℕ) (x : V) (A : Probe) : Prop :=
  pos t = x ∧ absorb (pr t) (arr t) = A

variable {G : PortGraph V D} {M : ℕ} {pos : ℕ → V} {arr : ℕ → ℕ} {tok : ℕ → Bool} {pr : ℕ → Probe}

theorem ProbeRun.next (h : ProbeRun G M pos arr tok pr) {t : ℕ} {x : V} {A : Probe} (ht : t < M)
    (hA : Here pos arr pr t x A) : pr (t + 1) = (act A (G.degree x) (tok t)).1 ∧
      MoveTo G x (act A (G.degree x) (tok t)).2 (pos (t + 1)) (arr (t + 1)) := by
  have h1 := h.state t ht
  have h2 := h.move t ht
  obtain ⟨rfl, rfl⟩ := hA
  exact ⟨h1, h2⟩

variable {t : ℕ} {x v : V} {l : List (ℕ × Option ℕ)} {tr : List ℕ} {d p : ℕ} {hb o : Bool}

theorem ProbeRun.go_some (h : ProbeRun G M pos arr tok pr) {c e : ℕ} (ht : t < M)
    (hA : Here pos arr pr t x ⟨(c, some e) :: l, none, tr, false, true, d, p, hb⟩) (hD : c < D)
    (hc : c < G.degree x) : Here pos arr pr (t + 1) (G.nbr x ⟨c, hD⟩)
      ⟨l, none, (G.rev x ⟨c, hD⟩).val :: tr, false, decide ((G.rev x ⟨c, hD⟩).val = e), d, p, hb⟩ := by
  obtain ⟨h1, h2⟩ := h.next ht hA
  simp only [act, hc, ite_true] at h1 h2
  obtain ⟨_, e1, e2⟩ := h2
  exact ⟨e1, by rw [h1, e2]; rfl⟩

theorem ProbeRun.go_none (h : ProbeRun G M pos arr tok pr) {c : ℕ} (ht : t < M)
    (hA : Here pos arr pr t x ⟨(c, none) :: l, none, tr, false, true, d, p, hb⟩) (hD : c < D)
    (hc : c < G.degree x) : Here pos arr pr (t + 1) (G.nbr x ⟨c, hD⟩)
      ⟨l, none, (G.rev x ⟨c, hD⟩).val :: tr, false, true, G.degree x, (G.rev x ⟨c, hD⟩).val, hb⟩ := by
  obtain ⟨h1, h2⟩ := h.next ht hA
  simp only [act, hc, ite_true] at h1 h2
  obtain ⟨_, e1, e2⟩ := h2
  exact ⟨e1, by rw [h1, e2]; rfl⟩

theorem ProbeRun.stuck_some (h : ProbeRun G M pos arr tok pr) {c e : ℕ} (ht : t < M)
    (hA : Here pos arr pr t x ⟨(c, some e) :: l, none, tr, false, true, d, p, hb⟩)
    (hc : ¬ c < G.degree x) : Here pos arr pr (t + 1) x
      ⟨(c, some e) :: l, none, tr, true, true, d, p, hb⟩ := by
  obtain ⟨h1, h2⟩ := h.next ht hA
  simp only [act, hc, ite_false] at h1 h2
  exact ⟨h2, by rw [h1]; rfl⟩

theorem ProbeRun.stuck_none (h : ProbeRun G M pos arr tok pr) {c : ℕ} (ht : t < M)
    (hA : Here pos arr pr t x ⟨(c, none) :: l, none, tr, false, true, d, p, hb⟩)
    (hc : ¬ c < G.degree x) : Here pos arr pr (t + 1) x
      ⟨(c, none) :: l, none, tr, true, true, G.degree x, p, hb⟩ := by
  obtain ⟨h1, h2⟩ := h.next ht hA
  simp only [act, hc, ite_false] at h1 h2
  exact ⟨h2, by rw [h1]; rfl⟩

theorem ProbeRun.bad (h : ProbeRun G M pos arr tok pr) (ht : t < M)
    (hA : Here pos arr pr t x ⟨l, none, tr, false, false, d, p, hb⟩) :
    Here pos arr pr (t + 1) x ⟨l, none, tr, true, false, d, p, hb⟩ := by
  obtain ⟨h1, h2⟩ := h.next ht hA
  exact ⟨h2, by rw [h1]; rfl⟩

theorem ProbeRun.test (h : ProbeRun G M pos arr tok pr) (ht : t < M)
    (hA : Here pos arr pr t x ⟨[], none, tr, false, true, d, p, hb⟩) :
    Here pos arr pr (t + 1) x ⟨[], none, tr, true, true, d, p, tok t⟩ := by
  obtain ⟨h1, h2⟩ := h.next ht hA
  exact ⟨h2, by rw [h1]; rfl⟩

/-- the way back: after at least as many rounds as there are ports in the list, the explorer is at
`v` -/
theorem ProbeRun.go_home (h : ProbeRun G M pos arr tok pr) (m : ℕ) : ∀ {t : ℕ} {x : V} {tr : List ℕ},
    t + m ≤ M → tr.length ≤ m → Home G v x tr →
    Here pos arr pr t x ⟨l, none, tr, true, o, d, p, hb⟩ →
    Here pos arr pr (t + m) v ⟨l, none, [], true, o, d, p, hb⟩ := by
  induction m with
  | zero =>
    intro t x tr _ hl hh hA
    obtain rfl := List.length_eq_zero_iff.1 (Nat.le_zero.1 hl)
    obtain rfl : x = v := hh
    exact hA
  | succ m ih =>
    intro t x tr ht hl hh hA
    obtain ⟨h1, h2⟩ := h.next (by omega) hA
    rw [show t + (m + 1) = t + 1 + m by omega]
    cases tr with
    | nil => exact ih (by omega) (Nat.zero_le _) hh ⟨h2, by rw [h1]; rfl⟩
    | cons c tr =>
      obtain ⟨hD, hc, hh⟩ := hh
      simp only [act, hc, ite_true] at h1 h2
      obtain ⟨_, e1, -⟩ := h2
      exact ih (by omega) (by simpa using hl) hh ⟨e1, by rw [h1]; rfl⟩

/-- a path whose ports of arrival are right is walked to its end -/
theorem ProbeRun.seg_pass (h : ProbeRun G M pos arr tok pr) {r : V} (w : Word) :
    ∀ {t : ℕ} {x : V} {tr : List ℕ}, t + w.length ≤ M → Passes G r x (fwd w) → Home G v x tr →
    Here pos arr pr t x ⟨items w ++ l, none, tr, false, true, d, p, hb⟩ →
    ∃ tr', tr'.length = tr.length + w.length ∧ Home G v (endOf G x w) tr' ∧
      Here pos arr pr (t + w.length) (endOf G x w) ⟨l, none, tr', false, true, d, p, hb⟩ := by
  induction w with
  | nil => exact fun _ _ hh hA => ⟨_, rfl, hh, hA⟩
  | cons c w ih =>
    intro t x tr ht hp hh hA
    simp only [List.length_cons] at ht
    rw [fwd_cons, passes_cons] at hp
    obtain ⟨⟨hc, hD, hr⟩, hp⟩ := hp
    have hm : moveI G x (.go c.1 c.2) = G.nbr x ⟨c.1, hD⟩ := by simp [moveI, hD]
    have h1 := h.go_some (by omega) hA hD hc
    rw [decide_eq_true hr] at h1
    rw [hm] at hp
    obtain ⟨tr', e1, e2, e3⟩ := ih (by omega) hp (hh.push ⟨c.1, hD⟩ hc) h1
    have he : endOf G x (c :: w) = endOf G (G.nbr x ⟨c.1, hD⟩) w := by
      simp only [endOf, fwd_cons, run_cons, hm]
    rw [he, List.length_cons, show t + (w.length + 1) = t + 1 + w.length by omega]
    exact ⟨tr', by simp only [e1, List.length_cons]; omega, e2, e3⟩

/-- a path with a wrong port ends the way out -/
theorem ProbeRun.seg_fail (h : ProbeRun G M pos arr tok pr) {r : V} (w : Word) :
    ∀ {t : ℕ} {x : V} {tr : List ℕ}, t + w.length + 1 ≤ M → ¬ Passes G r x (fwd w) → Home G v x tr →
    Here pos arr pr t x ⟨items w ++ l, none, tr, false, true, d, p, hb⟩ →
    ∃ j ≤ w.length + 1, ∃ y l' tr' o', tr'.length ≤ tr.length + w.length ∧ Home G v y tr' ∧
      Here pos arr pr (t + j) y ⟨l', none, tr', true, o', d, p, hb⟩ := by
  induction w with
  | nil => exact fun _ hp => absurd trivial hp
  | cons c w ih =>
    intro t x tr ht hp hh hA
    simp only [List.length_cons] at ht ⊢
    by_cases hc : c.1 < G.degree x
    · have hD : c.1 < D := hc.trans_le (G.degree_le x)
      have h1 := h.go_some (by omega) hA hD hc
      have hh' := hh.push ⟨c.1, hD⟩ hc
      by_cases hr : (G.rev x ⟨c.1, hD⟩).val = c.2
      · rw [decide_eq_true hr] at h1
        have hm : moveI G x (.go c.1 c.2) = G.nbr x ⟨c.1, hD⟩ := by simp [moveI, hD]
        have hp' : ¬ Passes G r (G.nbr x ⟨c.1, hD⟩) (fwd w) := fun hp' =>
          hp (by rw [fwd_cons, passes_cons, hm]; exact ⟨⟨hc, hD, hr⟩, hp'⟩)
        obtain ⟨j, hj, y, l', tr', o', e1, e2, e3⟩ := ih (by omega) hp' hh' h1
        refine ⟨j + 1, by omega, y, l', tr', o', ?_, e2, ?_⟩
        · simp only [List.length_cons] at e1; omega
        · rwa [show t + (j + 1) = t + 1 + j by omega]
      · rw [decide_eq_false hr] at h1
        exact ⟨2, by omega, _, _, _, _, by simp only [List.length_cons]; omega, hh',
          h.bad (by omega) h1⟩
    · exact ⟨1, by omega, _, _, _, _, by omega, hh, h.stuck_some (by omega) hA hc⟩

/-- **One check.** The explorer goes along `q`, takes port `a` and walks `q'` backwards. After
`4 K + 3` rounds it is back at `v`; it knows the degree of the end of `q`, the port of arrival behind
port `a`, and the token bit at the end of the way out, if all ports of `q'` were right. -/
theorem ProbeRun.result (h : ProbeRun G M pos arr tok pr) {K a : ℕ} {q q' : Word} (h0 : pos 0 = v)
    (hp : pr 0 = start q a q') (hq : Passes G v v (fwd q)) (h1 : q.length ≤ K) (h2 : q'.length ≤ K)
    (hM : 4 * K + 3 ≤ M) :
    ∃ l o p hb, Here pos arr pr M v ⟨l, none, [], true, o, G.degree (endOf G v q), p, hb⟩ ∧
      ∀ b : Fin D, b.val = a → a < G.degree (endOf G v q) →
        p = (G.rev (endOf G v q) b).val ∧
        (hb = true → ∃ t < M, tok t = true ∧ Passes G v (G.nbr (endOf G v q) b) (back q') ∧
          pos t = run G (G.nbr (endOf G v q) b) (back q')) ∧
        (Passes G v (G.nbr (endOf G v q) b) (back q') →
          ∃ t < M, pos t = run G (G.nbr (endOf G v q) b) (back q') ∧ hb = tok t) := by
  have hl : (flip q').length = q'.length := by simp [flip]
  have hA : Here pos arr pr 0 v (start q a q') := ⟨h0, by rw [hp]; rfl⟩
  obtain ⟨tr, e1, e2, e3⟩ := h.seg_pass (v := v) q (by omega) hq (show Home G v v [] from rfl) hA
  simp only [List.length_nil, Nat.zero_add] at e1 e3
  have fin : ∀ {j y l tr o d p hb}, j ≤ 2 * K + 2 → tr.length ≤ 2 * K + 1 → Home G v y tr →
      Here pos arr pr j y ⟨l, none, tr, true, o, d, p, hb⟩ →
      Here pos arr pr M v ⟨l, none, [], true, o, d, p, hb⟩ := by
    intro j y l tr o d p hb hj ht hh hA
    have := h.go_home (M - j) (by omega) (by omega) hh hA
    rwa [Nat.add_sub_cancel' (by omega)] at this
  by_cases ha : a < G.degree (endOf G v q)
  · have hD : a < D := ha.trans_le (G.degree_le _)
    have e4 := h.go_none (by omega) e3 hD ha
    have e5 := e2.push ⟨a, hD⟩ ha
    rw [← List.append_nil (items (flip q'))] at e4
    by_cases hb : Passes G v (G.nbr (endOf G v q) ⟨a, hD⟩) (back q')
    · obtain ⟨tr', f1, f2, f3⟩ := h.seg_pass (flip q') (by omega) (back_eq q' ▸ hb) e5 e4
      have f4 := h.test (by omega) f3
      simp only [List.length_cons] at f1
      refine ⟨_, _, _, _, fin (by omega) (by omega) f2 f4, ?_⟩
      rintro b rfl -
      refine ⟨rfl, fun ht => ⟨_, by omega, ht, hb, ?_⟩, fun _ => ⟨_, by omega, ?_, rfl⟩⟩ <;>
      · rw [back_eq]; exact f3.1
    · obtain ⟨j, hj, y, l', tr', o', f1, f2, f3⟩ :=
        h.seg_fail (flip q') (by omega) (back_eq q' ▸ hb) e5 e4
      simp only [List.length_cons] at f1
      refine ⟨_, _, _, _, fin (by omega) (by omega) f2 f3, ?_⟩
      rintro b rfl -
      exact ⟨rfl, fun h => by simp at h, fun h => absurd h hb⟩
  · have e4 := h.stuck_none (by omega) e3 ha
    exact ⟨_, _, _, _, fin (by omega) (by omega) e2 e4, fun _ _ h => absurd h ha⟩

/-! ## The whole walk -/

/-- `T` rounds of the explorer with guess `N` from the node `v`: in round `t` it is at `pos t`, its
port of arrival is `arr t`, its token bit is `tok t` and its state is `st t`. The token bits are
arbitrary. -/
structure Walk (G : PortGraph V D) (N T : ℕ) (v : V) (pos : ℕ → V) (arr : ℕ → ℕ) (tok : ℕ → Bool)
    (st : ℕ → State) : Prop where
  /-- the start node -/
  pos_zero : pos 0 = v
  /-- the first state -/
  st_zero : st 0 = init N
  /-- the states follow the rule -/
  state : ∀ t < T, st (t + 1) = (step N (st t) ⟨G.degree (pos t), arr t, tok t⟩).1
  /-- the nodes follow the rule -/
  move : ∀ t < T, MoveTo G (pos t) (step N (st t) ⟨G.degree (pos t), arr t, tok t⟩).2
    (pos (t + 1)) (arr (t + 1))

/-- one round in a graph with the oracle `τ`: node, port of arrival, state -/
def walkStep (G : PortGraph V D) (N : ℕ) (τ : V → Bool) (c : V × ℕ × State) : V × ℕ × State :=
  match step N c.2.2 ⟨G.degree c.1, c.2.1, τ c.1⟩ with
  | (s, none) => (c.1, c.2.1, s)
  | (s, some p) =>
    if h : p < D then (G.nbr c.1 ⟨p, h⟩, (G.rev c.1 ⟨p, h⟩).val, s) else (c.1, c.2.1, s)

/-- the explorer in a graph with an oracle that may change with time -/
def conf (G : PortGraph V D) (N : ℕ) (v : V) (τ : ℕ → V → Bool) : ℕ → V × ℕ × State
  | 0 => (v, 0, init N)
  | t + 1 => walkStep G N (τ t) (conf G N v τ t)

/-- for every graph and every oracle there is a walk of any length -/
theorem conf_walk (G : PortGraph V D) (N T : ℕ) (v : V) (τ : ℕ → V → Bool) :
    Walk G N T v (fun t => (conf G N v τ t).1) (fun t => (conf G N v τ t).2.1)
      (fun t => τ t (conf G N v τ t).1) (fun t => (conf G N v τ t).2.2) := by
  have key : ∀ (τ : V → Bool) (c : V × ℕ × State),
      (walkStep G N τ c).2.2 = (step N c.2.2 ⟨G.degree c.1, c.2.1, τ c.1⟩).1 ∧
      MoveTo G c.1 (step N c.2.2 ⟨G.degree c.1, c.2.1, τ c.1⟩).2 (walkStep G N τ c).1
        (walkStep G N τ c).2.1 := by
    intro τ c
    unfold walkStep
    have hlt := @step_port_lt N c.2.2 ⟨G.degree c.1, c.2.1, τ c.1⟩
    generalize step N c.2.2 ⟨G.degree c.1, c.2.1, τ c.1⟩ = r at hlt
    obtain ⟨s, _ | p⟩ := r
    · exact ⟨rfl, rfl⟩
    · have hD : p < D := (hlt rfl).trans_le (G.degree_le _)
      refine ⟨by simp [hD], ?_⟩
      simp only [hD, dite_true]
      exact ⟨hD, rfl, rfl⟩
  exact ⟨rfl, rfl, fun t _ => (key _ _).1, fun t _ => (key _ _).2⟩

variable {N T : ℕ} {st : ℕ → State}

/-- a finished explorer keeps its state and its node -/
theorem Walk.frozen (hw : Walk G N T v pos arr tok st) {t : ℕ} (hr : (st t).res ≠ none) (j : ℕ)
    (hj : t + j ≤ T) : st (t + j) = st t ∧ pos (t + j) = pos t := by
  induction j with
  | zero => exact ⟨rfl, rfl⟩
  | succ j ih =>
    obtain ⟨h1, h2⟩ := ih (by omega)
    have h3 := hw.state (t + j) (by omega)
    have h4 := hw.move (t + j) (by omega)
    rw [step_done _ (h1 ▸ hr)] at h3 h4
    exact ⟨h3.trans h1, Eq.trans h4 h2⟩

/-- the state within a check -/
theorem Walk.within (hw : Walk G N T v pos arr tok st) {t i a k : ℕ} {Q : List Word}
    (hs : st t = begin' Q i a k) (j : ℕ) (hj : j < checkLen N) (hT : t + j ≤ T) :
    st (t + j) = ⟨Q, i, a, k, none, j, (st (t + j)).probe⟩ := by
  induction j with
  | zero => rw [Nat.add_zero, hs]; rfl
  | succ j ih =>
    have h1 := hw.state (t + j) (by omega)
    rw [ih (by omega) (by omega)] at h1
    simp only [step, hj, ite_true] at h1
    rw [← Nat.add_assoc, h1]

/-- what a check of path `q`, port `a` and path `q'` finds, if the token is sound (`S`) or exact (`X`) -/
structure Found (G : PortGraph V D) (v : V) (S X : Prop) (q : Word) (a : ℕ) (q' : Word)
    (p : Probe) : Prop where
  /-- the degree of the end of `q` -/
  deg : p.deg = G.degree (endOf G v q)
  /-- the port of arrival, and the comparison with the end of `q'` -/
  nbr : ∀ b : Fin D, b.val = a → a < G.degree (endOf G v q) →
    p.port = (G.rev (endOf G v q) b).val ∧
    (S → p.hit = true → endOf G v q' = G.nbr (endOf G v q) b) ∧
    (X → endOf G v q' = G.nbr (endOf G v q) b → p.hit = true)

/-- a whole check: the explorer is back, and the next state is computed from what the check found -/
theorem Walk.check (hw : Walk G N T v pos arr tok st) {S X : Prop}
    (hS : S → ∀ t < T, tok t = true → pos t = v) (hX : X → ∀ t < T, pos t = v → tok t = true)
    {t i a k : ℕ} {Q : List Word} (hs : st t = begin' Q i a k) (hv : pos t = v)
    (hT : t + checkLen N ≤ T) (hq : Passes G v v (fwd (pathAt Q i)))
    (hq' : Passes G v v (fwd (pathAt Q k))) (h1 : (pathAt Q i).length ≤ N)
    (h2 : (pathAt Q k).length ≤ N) :
    pos (t + checkLen N) = v ∧ ∃ p, st (t + checkLen N) = next N Q i a k p ∧
      Found G v S X (pathAt Q i) a (pathAt Q k) p := by
  have hL : checkLen N = 4 * N + 3 + 1 := rfl
  have hr : ProbeRun G (4 * N + 3) (fun j => pos (t + j)) (fun j => arr (t + j))
      (fun j => tok (t + j)) (fun j => (st (t + j)).probe) := by
    constructor <;> intro j hj
    · have h3 := hw.state (t + j) (by omega)
      rw [hw.within hs j (by omega) (by omega)] at h3
      simp only [step, show j + 1 < checkLen N by omega, ite_true] at h3
      rw [← Nat.add_assoc, h3]
    · have h3 := hw.move (t + j) (by omega)
      rw [hw.within hs j (by omega) (by omega)] at h3
      simp only [step, show j + 1 < checkLen N by omega, ite_true] at h3
      exact h3
  obtain ⟨l, o, p, hb, ⟨e1, e2⟩, e3⟩ := hr.result (v := v) (q := pathAt Q i) (a := a)
    (q' := pathAt Q k) hv (by simp only [Nat.add_zero, hs]; rfl) hq h1 h2 le_rfl
  have h3 := hw.state (t + (4 * N + 3)) (by omega)
  have h4 := hw.move (t + (4 * N + 3)) (by omega)
  rw [hw.within hs _ (by omega) (by omega)] at h3 h4
  simp only [step, hL, lt_irrefl, ite_false] at h3 h4
  rw [hL, ← Nat.add_assoc]
  refine ⟨Eq.trans h4 e1, _, h3, ?_⟩
  simp only [probeStep, e2, act]
  refine ⟨rfl, fun b hb' ha => ?_⟩
  obtain ⟨f1, f2, f3⟩ := e3 b hb' ha
  refine ⟨f1, fun s ht => ?_, fun x he => ?_⟩
  · obtain ⟨j, hj, g1, g2, g3⟩ := f2 ht
    have g4 := hS s _ (by omega) g1
    have g5 := (passes_fwd (r' := v) g2).2
    rwa [← g3, g4] at g5
  · obtain ⟨g1, g2⟩ := passes_back (r' := v) hq'
    change Passes G v (endOf G v (pathAt Q k)) _ at g1
    change run G (endOf G v (pathAt Q k)) _ = v at g2
    rw [he] at g1 g2
    obtain ⟨j, hj, g3, g4⟩ := f3 g1
    exact g4.trans (hX x _ (by omega) (g3.trans g2))

end

/-! ## The list of paths -/

section
variable {n D : ℕ} {G : PortGraph (Fin n) D} {v : Fin n} {S X : Prop} {N : ℕ}

theorem pathAt_mem {Q : List Word} {i : ℕ} (h : i < Q.length) : pathAt Q i ∈ Q := by
  have e : pathAt Q i = Q[i] := by simp [pathAt, h]
  exact e ▸ List.getElem_mem h

theorem exists_pathAt {Q : List Word} {q : Word} (h : q ∈ Q) : ∃ i < Q.length, pathAt Q i = q := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem h
  exact ⟨i, hi, by simp [pathAt, hi]⟩

theorem nodup_snoc {α : Type*} {l : List α} {a : α} (ha : a ∉ l) (h : l.Nodup) :
    (l ++ [a]).Nodup := by
  rw [← List.concat_eq_append]
  exact (List.nodup_concat _ _).2 ⟨ha, h⟩

/-- the paths start at `v`, and they are short -/
structure Paths (G : PortGraph (Fin n) D) (v : Fin n) (N : ℕ) (Q : List Word) : Prop where
  /-- at most `N` paths -/
  card : Q.length ≤ N
  /-- each path is shorter than the list -/
  len : ∀ q ∈ Q, q.length < Q.length
  /-- the ports of each path are right -/
  pass : ∀ q ∈ Q, Passes G v v (fwd q)

/-- the neighbour behind port `p` of the end of path `j` is the end of a path -/
def Covered (G : PortGraph (Fin n) D) (v : Fin n) (Q : List Word) (j : ℕ) (p : Fin D) : Prop :=
  ∃ q ∈ Q, endOf G v q = G.nbr (endOf G v (pathAt Q j)) p

/-- the invariant at the start of a check -/
structure Inv (G : PortGraph (Fin n) D) (v : Fin n) (S X : Prop) (N : ℕ) (Q : List Word)
    (i a k : ℕ) : Prop extends Paths G v N Q where
  /-- the examined path exists -/
  hi : i < Q.length
  /-- the compared path exists -/
  hk : k < Q.length
  /-- with a sound token all earlier ports are covered -/
  cov : S → ∀ j < Q.length, ∀ p : Fin D, p.val < G.degree (endOf G v (pathAt Q j)) →
    (j < i ∨ j = i ∧ p.val < a) → Covered G v Q j p
  /-- with an exact token the ends are distinct -/
  nd : X → (Q.map (endOf G v)).Nodup
  /-- with an exact token the neighbour differs from the ends compared so far -/
  new : X → ∀ j < k, ∀ p : Fin D, p.val = a → a < G.degree (endOf G v (pathAt Q i)) →
    endOf G v (pathAt Q j) ≠ G.nbr (endOf G v (pathAt Q i)) p

/-- the state at the end of a check -/
inductive Stage (G : PortGraph (Fin n) D) (v : Fin n) (S X : Prop) (N : ℕ) : State → Prop
  | running {Q : List Word} {i a k : ℕ} (h : Inv G v S X N Q i a k) :
      Stage G v S X N (begin' Q i a k)
  | success {Q : List Word} (h : Paths G v N Q) (h0 : 0 < Q.length)
      (hc : S → ∀ j < Q.length, ∀ p : Fin D, p.val < G.degree (endOf G v (pathAt Q j)) →
        Covered G v Q j p) (hd : X → (Q.map (endOf G v)).Nodup) : Stage G v S X N (stop Q true)
  | failure {Q : List Word} (h : ¬ X) : Stage G v S X N (stop Q false)

theorem Stage.next {Q : List Word} {i a k : ℕ} {p : Probe} (h : Inv G v S X N Q i a k)
    (hf : Found G v S X (pathAt Q i) a (pathAt Q k) p)
    (hx : X → n ≤ N ∧ ∀ u, G.degree u < n) : Stage G v S X N (next N Q i a k p) := by
  have hdeg := hf.deg
  unfold SizeTest.next
  split_ifs with h1 h2 h3 h4 h5 h6
  · exact .failure fun x => by have := (hx x).2 (endOf G v (pathAt Q i)); have := (hx x).1; omega
  · refine .running { h.toPaths with hi := h3, hk := by omega, cov := ?_, nd := h.nd, new := ?_ }
    · intro s j hj b hb hjb
      refine h.cov s j hj b hb ?_
      rcases hjb with hjb | hjb
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hjb with hji | rfl
        · exact .inl hji
        · exact .inr ⟨rfl, by omega⟩
      · exact absurd hjb.2 (Nat.not_lt_zero _)
    · exact fun _ j hj => absurd hj (Nat.not_lt_zero _)
  · refine .success h.toPaths (by have := h.hi; omega) (fun s j hj b hb => h.cov s j hj b hb ?_) h.nd
    rcases Nat.lt_or_ge j i with hji | hji
    · exact .inl hji
    · obtain rfl : j = i := by have := h.hi; omega
      exact .inr ⟨rfl, by omega⟩
  all_goals
    have ha : a < G.degree (endOf G v (pathAt Q i)) := by omega
    have hD : a < D := ha.trans_le (G.degree_le _)
    obtain ⟨f1, f2, f3⟩ := hf.nbr ⟨a, hD⟩ rfl ha
  · refine .running ⟨h.toPaths, h.hi, Nat.zero_lt_of_lt h.hi, ?_, h.nd, ?_⟩
    · intro s j hj b hb hjb
      by_cases hba : j = i ∧ b.val = a
      · obtain ⟨rfl, hba⟩ := hba
        obtain rfl : b = ⟨a, hD⟩ := Fin.ext hba
        exact ⟨_, pathAt_mem h.hk, f2 s h4⟩
      · exact h.cov s j hj b hb (by omega)
    · exact fun _ j hj => absurd hj (Nat.not_lt_zero _)
  · refine .running { h.toPaths with hi := h.hi, hk := h5, cov := h.cov, nd := h.nd, new := ?_ }
    intro x j hj b hb hb'
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hjk | rfl
    · exact h.new x j hjk b hb hb'
    · obtain rfl : b = ⟨a, hD⟩ := Fin.ext hb
      exact fun he => h4 (f3 x he)
  all_goals
    have fresh : X → G.nbr (endOf G v (pathAt Q i)) ⟨a, hD⟩ ∉ Q.map (endOf G v) := by
      intro x hm
      obtain ⟨q, hq, he⟩ := List.mem_map.1 hm
      obtain ⟨j, hj, rfl⟩ := exists_pathAt hq
      rcases Nat.lt_or_ge j k with hjk | hjk
      · exact h.new x j hjk ⟨a, hD⟩ rfl ha he
      · obtain rfl : j = k := by omega
        exact h4 (f3 x he)
  · have hE : endOf G v (pathAt Q i ++ [(a, p.port)]) =
        G.nbr (endOf G v (pathAt Q i)) ⟨a, hD⟩ := by
      simp [endOf, fwd, moveI, hD]
    have hat : ∀ j < Q.length, pathAt (Q ++ [pathAt Q i ++ [(a, p.port)]]) j = pathAt Q j :=
      fun j hj => by
        simp only [pathAt, List.getD_eq_getElem?_getD, List.getElem?_append_left hj]
    have hi := h.hi
    refine .running ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [List.length_append, List.length_singleton]; omega
    · intro q hq
      simp only [List.length_append, List.length_singleton]
      rcases List.mem_append.1 hq with hq | hq
      · have := h.len q hq; omega
      · rw [List.mem_singleton.1 hq]
        have := h.len _ (pathAt_mem hi)
        simp only [List.length_append, List.length_singleton]; omega
    · intro q hq
      rcases List.mem_append.1 hq with hq | hq
      · exact h.pass q hq
      · rw [List.mem_singleton.1 hq]
        have e : fwd (pathAt Q i ++ [(a, p.port)]) = fwd (pathAt Q i) ++ [.go a p.port] := by
          simp [fwd]
        rw [e, passes_append]
        exact ⟨h.pass _ (pathAt_mem hi), ⟨ha, hD, f1.symm⟩, trivial⟩
    · simp only [List.length_append]; omega
    · simp only [List.length_append, List.length_singleton]; omega
    · intro s j _ b hb hjb
      have hj : j < Q.length := by omega
      rw [Covered, hat j hj]
      rw [hat j hj] at hb
      by_cases hba : j = i ∧ b.val = a
      · obtain ⟨rfl, hba⟩ := hba
        obtain rfl : b = ⟨a, hD⟩ := Fin.ext hba
        exact ⟨_, List.mem_append_right _ (List.mem_singleton_self _), hE⟩
      · obtain ⟨q, hq, he⟩ := h.cov s j hj b hb (by omega)
        exact ⟨q, List.mem_append_left _ hq, he⟩
    · intro x
      rw [List.map_append, List.map_singleton, hE]
      exact nodup_snoc (fresh x) (h.nd x)
    · exact fun _ j hj => absurd hj (Nat.not_lt_zero _)
  · refine .failure fun x => ?_
    have h7 := (nodup_snoc (fresh x) (h.nd x)).length_le_card
    have h8 := (hx x).1
    simp only [List.length_append, List.length_map, List.length_singleton, Fintype.card_fin] at h7
    omega

variable {T : ℕ} {pos : ℕ → Fin n} {arr : ℕ → ℕ} {tok : ℕ → Bool} {st : ℕ → State}

theorem Stage.init (hx : X → 0 < N) : Stage G v S X N (init N) := by
  unfold SizeTest.init
  split_ifs with h
  · exact .failure fun x => absurd (hx x) (by omega)
  · refine .running ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [List.length_singleton]; omega
    · simp
    · simp [fwd]
    · simp
    · simp
    · exact fun _ j _ p _ hj => absurd hj (by omega)
    · simp
    · exact fun _ j hj => absurd hj (Nat.not_lt_zero _)

/-- after each check the explorer is at `v`, and the list of paths is as it should be -/
theorem Walk.stage (hw : Walk G N T v pos arr tok st)
    (hS : S → ∀ t < T, tok t = true → pos t = v) (hX : X → ∀ t < T, pos t = v → tok t = true)
    (hx : X → n ≤ N ∧ ∀ u, G.degree u < n) (c : ℕ) (hc : c * checkLen N ≤ T) :
    pos (c * checkLen N) = v ∧ Stage G v S X N (st (c * checkLen N)) := by
  induction c with
  | zero =>
    rw [Nat.zero_mul, hw.pos_zero, hw.st_zero]
    exact ⟨rfl, .init fun x => by have := (hx x).1; have := v.isLt; omega⟩
  | succ c ih =>
    rw [Nat.succ_mul] at hc ⊢
    obtain ⟨h1, h2⟩ := ih (by omega)
    generalize hs : st (c * checkLen N) = s at h2
    have rest : s.res ≠ none → Stage G v S X N s → pos (c * checkLen N + checkLen N) = v ∧
        Stage G v S X N (st (c * checkLen N + checkLen N)) := by
      intro hr h
      obtain ⟨h3, h4⟩ := hw.frozen (hs ▸ hr) _ hc
      rw [h3, h4, hs]
      exact ⟨h1, h⟩
    cases h2 with
    | running h =>
      have hl : ∀ {j}, j < _ → (pathAt _ j).length ≤ N := fun hj =>
        (h.len _ (pathAt_mem hj)).le.trans h.card
      obtain ⟨h3, p, h4, h5⟩ := hw.check hS hX hs h1 hc (h.pass _ (pathAt_mem h.hi))
        (h.pass _ (pathAt_mem h.hk)) (hl h.hi) (hl h.hk)
      rw [h4]
      exact ⟨h3, .next h h5 hx⟩
    | success a b c d => exact rest (by simp [stop]) (.success a b c d)
    | failure a => exact rest (by simp [stop]) (.failure a)

/-- **The explorer is back at `v` after each check**, for every token. -/
theorem Walk.back_home (hw : Walk G N T v pos arr tok st) (c : ℕ) (hc : c * checkLen N ≤ T) :
    pos (c * checkLen N) = v :=
  (hw.stage (S := False) (X := False) False.elim False.elim False.elim c hc).1

/-- the state of a finished explorer is the state at the end of a check, and the explorer is at `v` -/
theorem Walk.stage_of_done (hw : Walk G N T v pos arr tok st)
    (hS : S → ∀ t < T, tok t = true → pos t = v) (hX : X → ∀ t < T, pos t = v → tok t = true)
    (hx : X → n ≤ N ∧ ∀ u, G.degree u < n) {t : ℕ} (ht : t ≤ T) (hr : (st t).res ≠ none) :
    pos t = v ∧ Stage G v S X N (st t) := by
  have hL : 0 < checkLen N := by unfold checkLen; omega
  have e : t / checkLen N * checkLen N + t % checkLen N = t := Nat.div_add_mod' _ _
  have hm := Nat.mod_lt t hL
  obtain ⟨h1, h2⟩ := hw.stage hS hX hx (t / checkLen N) (by omega)
  by_cases h3 : (st (t / checkLen N * checkLen N)).res = none
  · generalize hs : st (t / checkLen N * checkLen N) = s at h2 h3
    cases h2 with
    | running h =>
      have := hw.within hs _ hm (by omega)
      rw [e] at this
      rw [this] at hr
      exact absurd rfl hr
    | success => simp [stop] at h3
    | failure => simp [stop] at h3
  · obtain ⟨h4, h5⟩ := hw.frozen h3 (t % checkLen N) (by omega)
    rw [e] at h4 h5
    rw [h4, h5]
    exact ⟨h1, h2⟩

/-- a finished explorer is at `v` and stays there with its state, for every token -/
theorem Walk.at_rest (hw : Walk G N T v pos arr tok st) {t t' : ℕ} (hr : (st t).res ≠ none)
    (h : t ≤ t') (hT : t' ≤ T) : pos t' = v ∧ st t' = st t := by
  obtain ⟨h1, h2⟩ := hw.frozen hr (t' - t) (by omega)
  rw [Nat.add_sub_cancel' h] at h1 h2
  exact ⟨h2.trans (hw.stage_of_done (S := False) (X := False) False.elim False.elim False.elim
    (h.trans hT) hr).1, h1⟩

/-- a nonempty list of nodes that is closed under all ports has at least `n` members -/
theorem card_le_of_closed {H : SimpleGraph (Fin n)}
    (hG : ∀ u w, H.Adj u w ↔ ∃ p : Fin D, p.val < G.degree u ∧ G.nbr u p = w) (hc : H.Connected)
    {Q : List (Fin n)} {u : Fin n} (hu : u ∈ Q)
    (hcl : ∀ u ∈ Q, ∀ p : Fin D, p.val < G.degree u → G.nbr u p ∈ Q) : n ≤ Q.length := by
  have all : ∀ x, x ∈ Q := fun x => by
    obtain ⟨w⟩ := hc.preconnected u x
    induction w with
    | nil => exact hu
    | cons h _ ih =>
      obtain ⟨p, hp, rfl⟩ := (hG _ _).1 h
      exact ih (hcl _ hu p hp)
  have : (Finset.univ : Finset (Fin n)) ⊆ Q.toFinset := fun x _ => List.mem_toFinset.2 (all x)
  simpa using (Finset.card_le_card this).trans (List.toFinset_card_le _)

/-- in a simple graph with `n` nodes every degree is less than `n` -/
theorem degree_lt {H : SimpleGraph (Fin n)}
    (hG : ∀ u w, H.Adj u w ↔ ∃ p : Fin D, p.val < G.degree u ∧ G.nbr u p = w) (u : Fin n) :
    G.degree u < n := by
  have := Fintype.card_lt_of_injective_of_notMem
    (fun p : Fin (G.degree u) => G.nbr u ⟨p.val, p.isLt.trans_le (G.degree_le u)⟩)
    (fun p q h => by
      by_contra hne
      exact G.nbr_inj u _ _ p.isLt q.isLt (fun e => hne (Fin.ext (Fin.mk.inj e))) h)
    (b := u) (by
      rintro ⟨p, hp⟩
      exact H.loopless.irrefl u ((hG u u).2 ⟨_, p.isLt, hp⟩))
  simpa using this

/-- **Soundness.** If the token bit is set only at `v`, then success, at any time, gives `n ≤ N`: the
list has at least `n` and at most `N` paths. The token bit may be missing at `v`, at any time. -/
theorem Walk.sound {H : SimpleGraph (Fin n)}
    (hG : ∀ u w, H.Adj u w ↔ ∃ p : Fin D, p.val < G.degree u ∧ G.nbr u p = w) (hc : H.Connected)
    (hw : Walk G N T v pos arr tok st) (hs : ∀ t < T, tok t = true → pos t = v) {t : ℕ}
    (ht : t ≤ T) (hr : (st t).res = some true) :
    n ≤ (st t).paths.length ∧ (st t).paths.length ≤ N := by
  have h := (hw.stage_of_done (S := True) (X := False) (fun _ => hs) False.elim False.elim ht
    (by simp [hr])).2
  generalize st t = s at h hr
  cases h with
  | running => simp [begin'] at hr
  | failure => simp [stop] at hr
  | @success Q h h0 hcov hd =>
    refine ⟨?_, h.card⟩
    have := card_le_of_closed (Q := Q.map (endOf G v)) hG hc
      (List.mem_map_of_mem (pathAt_mem h0)) (by
        intro u hu p hp
        obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hu
        obtain ⟨j, hj, rfl⟩ := exists_pathAt hq
        obtain ⟨q', hq', he⟩ := hcov trivial j hj p hp
        exact List.mem_map.2 ⟨q', hq', he⟩)
    simpa [stop] using this

/-- **Exactness.** If the token bit is set exactly at `v` and `n ≤ N`, then after `turnLen N` rounds
the explorer has succeeded and is at `v`; the ends of its paths are distinct, and there are `n` of
them. -/
theorem Walk.exact {H : SimpleGraph (Fin n)}
    (hG : ∀ u w, H.Adj u w ↔ ∃ p : Fin D, p.val < G.degree u ∧ G.nbr u p = w) (hc : H.Connected)
    (hw : Walk G N T v pos arr tok st) (hs : ∀ t < T, tok t = true → pos t = v)
    (he : ∀ t < T, pos t = v → tok t = true) (hn : n ≤ N) (hT : turnLen N ≤ T) :
    (st (turnLen N)).res = some true ∧ pos (turnLen N) = v ∧
      ((st (turnLen N)).paths.map (endOf G v)).Nodup ∧ (st (turnLen N)).paths.length = n := by
  have hr := finished hw.st_zero fun t ht => hw.state t (ht.trans_le hT)
  obtain ⟨h1, h⟩ := hw.stage_of_done (S := True) (X := True) (fun _ => hs) (fun _ => he)
    (fun _ => ⟨hn, degree_lt hG⟩) hT hr
  have hsound := hw.sound hG hc hs hT
  generalize st (turnLen N) = s at h hr hsound
  cases h with
  | running => exact absurd rfl hr
  | failure h => exact absurd trivial h
  | success h h0 hcov hd =>
    refine ⟨rfl, h1, hd trivial, le_antisymm ?_ (hsound rfl).1⟩
    simpa [stop] using (hd trivial).length_le_card

end

/-! ## The guesses -/

/-- the guess of stage `i` -/
def guess (i : ℕ) : ℕ := 2 ^ 2 ^ i

theorem guess_succ (i : ℕ) : guess (i + 1) = guess i ^ 2 := by
  rw [guess, guess, pow_succ, pow_mul]

theorem two_le_guess (i : ℕ) : 2 ≤ guess i :=
  Nat.pow_le_pow_right (n := 2) (by norm_num) (Nat.one_le_two_pow (n := i))

/-- the product of the guesses before stage `i` is less than the guess of stage `i` -/
theorem prod_guess_lt (i : ℕ) : ∏ j ∈ Finset.range i, guess j < guess i := by
  induction i with
  | zero => simp [guess]
  | succ i ih =>
    rw [Finset.prod_range_succ, guess_succ, pow_two]
    exact Nat.mul_lt_mul_of_pos_right ih (by have := two_le_guess i; omega)

/-- the first guess that is at least `m` is at most `(m + 2) ^ 2` -/
theorem exists_first_guess (m : ℕ) :
    ∃ i, m ≤ guess i ∧ (∀ j < i, guess j < m) ∧ guess i ≤ (m + 2) ^ 2 := by
  have hex : ∃ i, m ≤ guess i := ⟨m, (Nat.lt_two_pow_self.trans Nat.lt_two_pow_self).le⟩
  refine ⟨Nat.find hex, Nat.find_spec hex, fun j hj => not_le.1 (Nat.find_min hex hj), ?_⟩
  rcases hk : Nat.find hex with _ | k
  · have : guess 0 = 2 := by norm_num [guess]
    rw [this]
    exact (by norm_num : 2 ≤ 2 ^ 2).trans (Nat.pow_le_pow_left (Nat.le_add_left 2 m) 2)
  · have hlt : guess k < m := not_le.1 (Nat.find_min hex (by omega))
    rw [guess_succ]
    exact Nat.pow_le_pow_left (by omega) 2

/-- if each stage multiplies the elapsed time by at most a power of its guess, then the start of a stage
is polynomial in its guess -/
theorem start_le {e : ℕ} {T : ℕ → ℕ} (h0 : T 0 = 0)
    (h : ∀ i, T (i + 1) + 1 ≤ guess i ^ e * (T i + 1)) (i : ℕ) : T i + 1 ≤ guess i ^ e := by
  induction i with
  | zero => rw [h0]; exact Nat.one_le_pow _ _ (by norm_num [guess])
  | succ i ih =>
    calc _ ≤ guess i ^ e * guess i ^ e := (h i).trans (Nat.mul_le_mul_left _ ih)
      _ = _ := by rw [guess_succ, ← pow_mul, ← pow_add, two_mul]

/-- the end of the first stage whose guess is at least `m` is polynomial in `m` -/
theorem total_time {e : ℕ} {T : ℕ → ℕ} (h0 : T 0 = 0)
    (h : ∀ i, T (i + 1) + 1 ≤ guess i ^ e * (T i + 1)) (m : ℕ) :
    ∃ i, m ≤ guess i ∧ (∀ j < i, guess j < m) ∧ T (i + 1) ≤ (m + 2) ^ (4 * e) := by
  obtain ⟨i, h1, h2, h3⟩ := exists_first_guess m
  refine ⟨i, h1, h2, (Nat.le_succ _).trans ((start_le h0 h (i + 1)).trans ?_)⟩
  rw [guess_succ, ← pow_mul]
  calc _ ≤ ((m + 2) ^ 2) ^ (2 * e) := Nat.pow_le_pow_left h3 _
    _ = _ := by rw [← pow_mul]; congr 1; ring

end MobilityMatters.Survey.GatheringGraphs.FaultBudget.SizeTest
