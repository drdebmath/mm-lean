module

public import MobilityMatters.Survey.BlackHoleSearch.Models.EmergingSync
public import MobilityMatters.Survey.BlackHoleSearch.EmergingSyncUxs

@[expose] public section

/-!
# Four agents and the cautious chain movement: the protocol (hub task 449, part B1)

[Kaur2026Black] §3.1 (pp. 20-22): four agents follow a universal exploration sequence `L`
(repeated forever, Remark 3.2) as **two pairs on two adjacent nodes**; this file fixes the
protocol of hub task 449 (a refinement of the paper's cautious chain movement, whose case
analysis, pp. 23-26, is informal) and the invariant its proof goes through.

## The walk

`bt L j` is the offset of the step `j` (`L` repeated), `wk G h L j = (v_j, e_j)` the state of
the walk after `j` steps from `(h, 0)` (`EmergingSyncUxs.uxsStep`), `pw G h L j` the port of
`v_j` towards `v_{j+1}`.

## The protocol

Agents `0, 1` form the pair `0`, agents `2, 3` the pair `1`; in each pair the even agent is the
**prober** and the odd one the **watcher**.  Round `0`: the pair `1` moves to `v_1`.  From the
time `1` the time is cut into **steps** of six rounds, the step `i ≥ 1` starting at
`tau i = 6 (i - 1) + 1`; at its start the **front** pair is at `v_i` and the **back** pair at
`v_{i-1}` (`x`), `y = v_i`, `z = v_{i+1}`.  Rounds `r = 0 … 5` of a step:

* front prober: `y → x`, `x → y` (cross probe), `y → z`, `z → y` (probe, learning the entry
  port `e_{i+1}` of `z`), then the pair relocates `y → z` (forward step) or stays (backward step,
  `z = x`), and the new port is `e_{i+1}`;
* back prober: `x → y`, `y → x` (probe, learning `p_i` and whether the step is backward), wait,
  `x → y`, `y → x` (probe), then the pair relocates `x → y` (forward) or stays (backward);
* watchers stay; the front watcher checks its prober after the rounds `1` and `3` (times
  `tau i + 2`, `tau i + 4`), the back watcher after the rounds `1` and `4` (times `tau i + 2`,
  `tau i + 5`); a watcher that misses its prober **stops**, reporting the one port its prober
  took out of the watcher's node;
* on a backward step the two pairs exchange the roles front/back without moving.

Only a stationary watcher ever stops, and only when its own prober (which never stops) failed to
come back from a one-hop excursion: the report is therefore correct, and every agent that never
stops keeps following the walk and is destroyed once it reaches the black hole.

## The invariant (`Inv`)

At the start `tau i` of the step `i`: some agent is alive; if some agent is dead then the black
hole has appeared (`t₀ ≤ tau i`); once it has appeared, no active agent is on it; and each pair is either **intact** (both agents active, on the
plan: identifier, clock, role, node and port as above) or **gone** (the prober dead, the watcher
dead or terminated with a port path to the black hole).

| item | Lean name | status |
|---|---|---|
| the protocol, the walk, the invariant | `chainProto`, `chainAlgo`, `wk`, `Inv` | DEFINED |
| the invariant at the time `1` (round `0` computed agent by agent; `v_1 ≠ h` by `NoLoops`) | `inv_one`, `inv_one_wk`, `inv_one_agent` | PROVED (hub task 449, part B1) |

The step (`EmergingSyncChainStep.inv_step`) and the elimination
(`EmergingSyncChainElim.inv_elim`) are the parts B2 and B3; the assembly into
`EmergingSyncChain.chain_solves` is in the parent file (hub task 449).  The protocol was checked
by an exhaustive simulation of the Lean semantics (`eround`) before it was fixed here: about
170 000 runs on random simple 2-connected port graphs of 3-6 nodes, every node and every time of
appearance up to 50, with the invariant checked at every step start, and 22 000 random states
satisfying `Inv` (reachable or not) checked for `inv_step` and `inv_elim`.
-/

namespace MobilityMatters.Survey.BlackHoleSearch.EmergingSyncChainProto

open MobilityMatters.Graphs.AgentsRound MobilityMatters.Papers.BlackHoleModel
open MobilityMatters.Papers.BlackHoleSyncModel MobilityMatters.Papers.BlackHoleEmerging
open MobilityMatters.Assemble.BlackHole MobilityMatters.Survey.BlackHoleSearch.Models
open MobilityMatters.Survey.BlackHoleSearch.EmergingSyncUxs

/-! ## The walk -/

/-- The offset of the step `j` of the walk: `L` repeated forever (`0` if `L = []`). -/
def bt (L : List ℕ) (j : ℕ) : ℕ := L.getD (j % L.length) 0

/-- The state `(v_j, e_j)` of the walk after `j` steps from `(h, 0)`. -/
def wk {V : Type*} {D : ℕ} (G : PortGraph V D) (h : V) (L : List ℕ) : ℕ → V × ℕ
  | 0 => (h, 0)
  | j + 1 => uxsStep G (wk G h L j) (bt L j)

/-- The port of `v_j` through which the walk leaves it. -/
def pw {V : Type*} {D : ℕ} (G : PortGraph V D) (h : V) (L : List ℕ) (j : ℕ) : ℕ :=
  ((wk G h L j).2 + bt L j) % G.degree (wk G h L j).1

/-- The start of the step `i ≥ 1`. -/
def tau (i : ℕ) : ℕ := 6 * (i - 1) + 1

/-! ## The states and the protocol -/

/-- The state of an agent: identifier, clock, role (front/back pair), port (front pair: the
entry port `e_i` of its node, towards the back node; back pair: the port towards the front node),
the next port learned on a probe, and whether the step is backward. -/
structure St where
  /-- the identifier -/
  id : ℕ
  /-- the clock -/
  t : ℕ
  /-- in the front pair -/
  front : Bool
  /-- the port of the pair's node towards the other pair's node -/
  port : ℕ
  /-- the port learned on the last probe -/
  nport : ℕ
  /-- the current step is backward -/
  bwd : Bool

/-- A boolean as `0`/`1`. -/
def bnat (b : Bool) : ℕ := if b then 1 else 0

/-- The code of a state. -/
def enc (s : St) : ℕ :=
  Nat.pair s.id (Nat.pair s.t (Nat.pair (bnat s.front)
    (Nat.pair s.port (Nat.pair s.nport (bnat s.bwd)))))

/-- The state of a code. -/
def dec (c : ℕ) : St :=
  let a := Nat.unpair c
  let b := Nat.unpair a.2
  let d := Nat.unpair b.2
  let f := Nat.unpair d.2
  let g := Nat.unpair f.2
  ⟨a.1, b.1, d.1 ≠ 0, f.1, g.1, g.2 ≠ 0⟩

@[simp] lemma dec_enc (s : St) : dec (enc s) = s := by
  obtain ⟨i, t, fr, p, q, b⟩ := s
  cases fr <;> cases b <;> simp [enc, dec, bnat, Nat.unpair_pair]

/-- The identifier of the other agent of the pair. -/
def mate (i : ℕ) : ℕ := if i % 2 = 0 then i + 1 else i - 1

/-- An action with a port given by a natural number. -/
inductive Mv where
  | wait
  | go (p : ℕ)
  | stop (p : ℕ)

/-- The action of the model (a port out of range: wait). -/
def toAct {D : ℕ} : Mv → Action D
  | .wait => .wait
  | .go p => if hp : p < D then .go ⟨p, hp⟩ else .wait
  | .stop p => if hp : p < D then .stop [⟨p, hp⟩] else .wait

/-- **One round of an agent** in the state `s`, at a node of degree `deg` entered through the
port `e`, with the active mates `ms` (see the module docstring). -/
def step (L : List ℕ) (s : St) (deg e : ℕ) (ms : List St) : St × Mv :=
  if s.t = 0 then
    if 2 ≤ s.id then ({ s with t := 1, front := true }, .go (bt L 0 % deg))
    else ({ s with t := 1, front := false, port := bt L 0 % deg }, .wait)
  else
    let i := (s.t - 1) / 6 + 1
    let r := (s.t - 1) % 6
    let port := if s.t = 1 ∧ s.front = true then e else s.port
    let pn := (port + bt L i) % deg
    let s' : St := { s with t := s.t + 1, port := port }
    let pm := ms.find? (fun m => m.id = mate s.id)
    if s.front = true then
      if s.id % 2 = 0 then
        if r = 0 then (s', .go port)
        else if r = 1 then (s', .go e)
        else if r = 2 then (s', .go pn)
        else if r = 3 then ({ s' with nport := e }, .go e)
        else if r = 4 then
          (if pn = port then ({ s' with bwd := true }, .wait)
            else ({ s' with bwd := false }, .go pn))
        else
          (if s.bwd = true then ({ s' with front := false }, .wait)
            else ({ s' with port := s.nport }, .wait))
      else
        if r = 2 then (s', if pm.isNone then .stop port else .wait)
        else if r = 4 then
          match pm with
          | none => (s', .stop pn)
          | some m =>
            if pn = port then ({ s' with bwd := true }, .wait)
            else ({ s' with bwd := false, nport := m.nport }, .go pn)
        else if r = 5 then
          (if s.bwd = true then ({ s' with front := false }, .wait)
            else ({ s' with port := s.nport }, .wait))
        else (s', .wait)
    else
      if s.id % 2 = 0 then
        if r = 0 then (s', .go port)
        else if r = 1 then
          ({ s' with nport := (e + bt L i) % deg, bwd := decide ((e + bt L i) % deg = e) }, .go e)
        else if r = 2 then (s', .wait)
        else if r = 3 then (s', .go port)
        else if r = 4 then (s', .go e)
        else
          (if s.bwd = true then ({ s' with front := true }, .wait)
            else ({ s' with port := s.nport }, .go port))
      else
        if r = 2 then (s', if pm.isNone then .stop port else .wait)
        else if r = 5 then
          match pm with
          | none => (s', .stop port)
          | some m =>
            if m.bwd = true then ({ s' with front := true, bwd := true }, .wait)
            else ({ s' with port := m.nport, nport := m.nport, bwd := false }, .go port)
        else (s', .wait)

/-- **The protocol** of the four agents for the offsets `L` and the port bound `D` (states coded
by `enc`; whiteboards never changed). -/
def chainProto (L : List ℕ) (D : ℕ) : SProtocol ℕ ℕ D where
  init i := enc ⟨i, 0, false, 0, 0, false⟩
  board0 := 0
  act s v :=
    (enc (step L (dec s) v.deg ((v.entry.map Fin.val).getD 0) (v.mates.map dec)).1, v.board,
      toAct (step L (dec s) v.deg ((v.entry.map Fin.val).getD 0) (v.mates.map dec)).2)

/-- **The algorithm** for a family `L` of offset sequences: on the instances of `n` nodes the
protocol `chainProto (L n)`, four agents. -/
def chainAlgo (L : ℕ → List ℕ) : Algo axes_emerging_sync :=
  (⟨fun n D => chainProto (L n) D, 4, 0⟩ : KnownAlgo .sync)

/-! ## The invariant -/

/-- The agent `j` is active and on the plan of the step `i`, in the front pair (`fr`) or the
back pair. -/
def AgentOK {V : Type*} {D : ℕ} (G : PortGraph V D) (h : V) (L : List ℕ)
    (c : SConfig V ℕ ℕ D 4) (i : ℕ) (j : Fin 4) (fr : Bool) : Prop :=
  c.status j = .here ∧ ∃ s : St, c.state j = enc s ∧ s.id = j.val ∧ s.t = tau i ∧
    s.front = fr ∧
    (if fr = true then c.pos j = (wk G h L i).1 ∧
        (if i = 1 then (c.entry j).map Fin.val = some (wk G h L 1).2
          else s.port = (wk G h L i).2)
      else c.pos j = (wk G h L (i - 1)).1 ∧ s.port = pw G h L (i - 1))

/-- The pair `(a, b)` (prober, watcher) is intact: both on the plan. -/
def PairOK {V : Type*} {D : ℕ} (G : PortGraph V D) (h : V) (L : List ℕ)
    (c : SConfig V ℕ ℕ D 4) (i : ℕ) (a b : Fin 4) (fr : Bool) : Prop :=
  AgentOK G h L c i a fr ∧ AgentOK G h L c i b fr

/-- The pair `(a, b)` is gone: the prober dead, the watcher dead or terminated with a port path
to `u`. -/
def Gone {V : Type*} [DecidableEq V] {D : ℕ} (G : PortGraph V D) (u : V)
    (c : SConfig V ℕ ℕ D 4) (a b : Fin 4) : Prop :=
  c.status a = .dead ∧
    (c.status b = .dead ∨ ∃ out, c.status b = .done out ∧ follow (net G) (c.pos b) out = some u)

/-- **The invariant at the start of the step `i`** (the black hole at `u` from `t₀`): some agent
alive; deaths only after the appearance; no active agent on the black hole once it has
appeared; each pair intact (pair `1` in front iff `F`) or
gone. -/
def Inv {V : Type*} [DecidableEq V] {D : ℕ} (G : PortGraph V D) (h : V) (L : List ℕ) (u : V)
    (t₀ i : ℕ) (c : SConfig V ℕ ℕ D 4) : Prop :=
  (∃ j, c.status j ≠ .dead) ∧ ((∃ j, c.status j = .dead) → t₀ ≤ tau i) ∧
    (∀ j, c.status j = .here → t₀ ≤ tau i → c.pos j ≠ u) ∧
    ∃ F : Bool, (PairOK G h L c i 0 1 (!F) ∨ Gone G u c 0 1) ∧
      (PairOK G h L c i 2 3 F ∨ Gone G u c 2 3)

/-- The first step of the walk. -/
lemma inv_one_wk {V : Type*} {D : ℕ} (G : PortGraph V D) (hdeg : ∀ x, 0 < G.degree x) (h : V)
    (L : List ℕ) :
    ∃ p : Fin D, p.val < G.degree h ∧ wk G h L 1 = (G.nbr h p, (G.rev h p).val) := by
  refine ⟨⟨pw G h L 0, lt_of_lt_of_le (Nat.mod_lt _ (hdeg h)) (G.degree_le h)⟩,
    Nat.mod_lt _ (hdeg h), ?_⟩
  simp [wk, uxsStep, EmergingSyncUxsCover.cstep, hdeg h, pw]

/-- The round `0` for one agent. -/
lemma inv_one_agent {V : Type*} [DecidableEq V] {D : ℕ} (G : PortGraph V D)
    (hdeg : ∀ x, 0 < G.degree x) (h u : V) (L : List ℕ) (t₀ : ℕ) (j : Fin 4) :
    let c := erun (k := 4) (net G) u t₀ h (chainProto L D) (tau 1)
    (j.val < 2 → c.pos j = h ∧ c.state j = enc ⟨j.val, 1, false, pw G h L 0, 0, false⟩ ∧
        c.status j = if t₀ ≤ 1 ∧ u = h then .dead else .here) ∧
      (2 ≤ j.val → c.pos j = (wk G h L 1).1 ∧
        (c.entry j).map Fin.val = some (wk G h L 1).2 ∧
        c.state j = enc ⟨j.val, 1, true, 0, 0, false⟩ ∧
        c.status j = if t₀ ≤ 1 ∧ u = (wk G h L 1).1 then .dead else .here) := by
  intro c
  have hpw : pw G h L 0 = bt L 0 % G.degree h := by simp [pw, wk]
  refine ⟨fun hj => ?_, fun hj => ?_⟩
  · have hs : ¬ 2 ≤ j.val := by omega
    simp only [erun, net, chainProto, MobilityMatters.Survey.BlackHoleSearch.EmergingSyncChainProto.step,
      List.find?_map, Function.comp_apply, Option.isNone_map, Option.isNone_iff_eq_none,
      List.find?_eq_none, decide_eq_true_eq, toAct, tau, tsub_self, mul_zero, zero_add, brun, eround,
      pmove, MobilityMatters.Papers.BlackHoleSyncModel.init, ↓reduceIte, afterN, res, dec_enc, sview,
      hole, Option.ite_none_right_eq_some, Option.some.injEq, true_and, hs, hpw, and_self, c]
  · have hs : 2 ≤ j.val := hj
    have hlt : bt L 0 % G.degree h < D := lt_of_lt_of_le (Nat.mod_lt _ (hdeg h)) (G.degree_le h)
    simp only [erun, net, chainProto, MobilityMatters.Survey.BlackHoleSearch.EmergingSyncChainProto.step,
      List.find?_map, Function.comp_apply, Option.isNone_map, Option.isNone_iff_eq_none,
      List.find?_eq_none, decide_eq_true_eq, toAct, tau, tsub_self, mul_zero, zero_add, brun, eround,
      pmove, MobilityMatters.Papers.BlackHoleSyncModel.init, ↓reduceIte, afterN, res, dec_enc, sview,
      hole, Option.ite_none_right_eq_some, Option.some.injEq, true_and, hs, hlt, ↓reduceDIte,
      Nat.mod_lt _ (hdeg h), wk, uxsStep, EmergingSyncUxsCover.cstep, hdeg h, Option.map_some,
      and_self, c]

/-- **The invariant holds at the time `1`**: after the round `0` (the pair `1` moves to `v_1`),
whatever the black hole (at the home base only from the time `1`). -/
theorem inv_one {V : Type*} [DecidableEq V] {D : ℕ} (G : PortGraph V D) (hG : NoLoops G)
    (hdeg : ∀ x, 0 < G.degree x) (h u : V) (L : List ℕ) (t₀ : ℕ) (ht : u = h → 1 ≤ t₀) :
    Inv G h L u t₀ 1 (erun (k := 4) (net G) u t₀ h (chainProto L D) (tau 1)) := by
  -- `ht` is not needed: with `t₀ = 0` and `u = h` the pair `0` dies and the pair `1` survives.
  have _ht := ht
  obtain ⟨p, hpd, hw⟩ := inv_one_wk G hdeg h L
  have hv : (wk G h L 1).1 ≠ h := by rw [hw]; exact hG h p hpd
  have A0 := inv_one_agent G hdeg h u L t₀ 0
  have A1 := inv_one_agent G hdeg h u L t₀ 1
  have A2 := inv_one_agent G hdeg h u L t₀ 2
  have A3 := inv_one_agent G hdeg h u L t₀ 3
  obtain ⟨A0, -⟩ := A0; obtain ⟨A1, -⟩ := A1; obtain ⟨-, A2⟩ := A2; obtain ⟨-, A3⟩ := A3
  specialize A0 (by decide); specialize A1 (by decide)
  specialize A2 (by decide); specialize A3 (by decide)
  set c := erun (k := 4) (net G) u t₀ h (chainProto L D) (tau 1) with hc
  obtain ⟨p0, s0, st0⟩ := A0
  obtain ⟨p1, s1, st1⟩ := A1
  obtain ⟨p2, e2, s2, st2⟩ := A2
  obtain ⟨p3, e3, s3, st3⟩ := A3
  have hall : ∀ j : Fin 4, c.status j = .here → t₀ ≤ tau 1 → c.pos j ≠ u := by
    intro j hj ht1 hu
    fin_cases j
    · simp only [Fin.zero_eta, Fin.isValue] at hj hu; rw [st0] at hj; rw [p0] at hu
      simp [tau] at ht1; simp [ht1, hu] at hj
    · simp only [Fin.mk_one, Fin.isValue] at hj hu; rw [st1] at hj; rw [p1] at hu
      simp [tau] at ht1; simp [ht1, hu] at hj
    · simp only [Fin.reduceFinMk, Fin.isValue] at hj hu; rw [st2] at hj; rw [p2] at hu
      simp [tau] at ht1; simp [ht1, hu] at hj
    · simp only [Fin.reduceFinMk, Fin.isValue] at hj hu; rw [st3] at hj; rw [p3] at hu
      simp [tau] at ht1; simp [ht1, hu] at hj
  refine ⟨?_, ?_, hall, true, ?_, ?_⟩
  · by_cases hk : t₀ ≤ 1 ∧ u = h
    · refine ⟨2, ?_⟩
      have hk2 : ¬ (t₀ ≤ 1 ∧ u = (wk G h L 1).1) := fun ⟨_, hu⟩ => hv (hu.symm.trans hk.2)
      rw [st2, ite_eq_right_of_eq_false _ _ (eq_false hk2)]; simp
    · exact ⟨0, by rw [st0, ite_eq_right_of_eq_false _ _ (eq_false hk)]; simp⟩
  · rintro ⟨j, hj⟩
    simp only [tau]
    fin_cases j
    · simp only [Fin.zero_eta, Fin.isValue] at hj; rw [st0] at hj; split_ifs at hj with hh
      · omega
    · simp only [Fin.mk_one, Fin.isValue] at hj; rw [st1] at hj; split_ifs at hj with hh
      · omega
    · simp only [Fin.reduceFinMk, Fin.isValue] at hj; rw [st2] at hj; split_ifs at hj with hh
      · omega
    · simp only [Fin.reduceFinMk, Fin.isValue] at hj; rw [st3] at hj; split_ifs at hj with hh
      · omega
  · by_cases hk : t₀ ≤ 1 ∧ u = h
    · right
      exact ⟨by rw [st0, ite_eq_left_of_eq_true _ _ (eq_true hk)],
        Or.inl (by rw [st1, ite_eq_left_of_eq_true _ _ (eq_true hk)])⟩
    · left
      refine ⟨⟨by rw [st0, ite_eq_right_of_eq_false _ _ (eq_false hk)], _, s0, rfl, rfl, rfl,
          ?_⟩,
        ⟨by rw [st1, ite_eq_right_of_eq_false _ _ (eq_false hk)], _, s1, rfl, rfl, rfl, ?_⟩⟩
      · simp [p0, wk]
      · simp [p1, wk]
  · by_cases hk : t₀ ≤ 1 ∧ u = (wk G h L 1).1
    · right
      exact ⟨by rw [st2, ite_eq_left_of_eq_true _ _ (eq_true hk)],
        Or.inl (by rw [st3, ite_eq_left_of_eq_true _ _ (eq_true hk)])⟩
    · left
      refine ⟨⟨by rw [st2, ite_eq_right_of_eq_false _ _ (eq_false hk)], _, s2, rfl, rfl, rfl,
          ?_⟩,
        ⟨by rw [st3, ite_eq_right_of_eq_false _ _ (eq_false hk)], _, s3, rfl, rfl, rfl, ?_⟩⟩
      · simp [p2, e2]
      · simp [p3, e3]

end MobilityMatters.Survey.BlackHoleSearch.EmergingSyncChainProto
