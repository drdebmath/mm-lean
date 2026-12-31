module

public import MobilityMatters.Survey.DecidingAgents.Models.KnownTeam

@[expose] public section

/-!
# Deciding agents, variant `known_team`: the agents learn the configuration (subtask of #413)

Fraigniaud & Pelc, "Decidability classes for mobile agents computing", arXiv 1011.2719
(`papers/Fraigniaud2017Decidability`), §4 p.12 ("if the agents know their number k, and this
number is larger than 1, then they can compute both an isomorphic copy of the graph and the
initial positions of all agents"), with Claims 3.1 p.8, 3.3 p.10 and 3.4 p.11.

| source | Lean name | status |
|---|---|---|
| §4 p.12 (map and initial positions, `k ≥ 2` known) | `exists_mapping_protocol` | PROVED |

`exists_mapping_protocol`: one program and one decoding of states such that, on every admitted
instance of `model_known_team` (valid connected port graph, loops and parallel edges allowed by
`InstanceOk`, engine finding D1, so multigraphs are covered; `k ≥ 2` agents told `k`, injective
identifiers), every agent's state eventually decodes to a configuration, and every configuration
it decodes to is port-preservingly isomorphic (`Config.Iso`) to the real one: graph, start nodes
and inputs of all agents, up to a relabelling of the agents (`Config.Iso.σ`, engine task #510,
finding D5).

Restubbed by the #413 holder on 21 Nov 2026 after #510 was accepted (commit `b3de0ff6`): the
statement is unchanged; `Config.Iso` now permutes the agents, which removes the counterexample of
the first attempt (index-preserving iso, recorded as D5; its lemmas are in the file history).

## The protocol (the model's protocol, not the paper's)

The paper gathers the agents by rendezvous (Claim 3.3) and lets the largest identifier map the
graph with the others as a movable token (Claim 3.4). The model starts all agents in round 0, so
we use a simpler **oblivious token protocol** (`mapProg`), in the spirit of Claim 3.4 without the
gathering:

* The state of an agent is the code of (identifier, input, the told `k`, the list of all its
  views so far) (`Rec`); the step appends the view. So the state records every co-located
  agent's state, hence its identifier and input.
* Time is cut into consecutive **jobs** `(y, z, s, s')`, one for each element of
  `ℕ × ℕ × List ℕ × List ℕ` (the job of index `m` is `Encodable.decode m`). In a job the
  *token* `z` walks the port word `s` (a port that is not a port of the node means "stay"),
  then the *explorer* `y` walks `s'`, both wait one round, the explorer retraces its walk
  through the recorded entry ports, then the token does; every other agent stays.
  Moves depend only on the identifier, the round and the agent's own entry ports
  (`actOf`), so every agent is back at its start node at the beginning of each job
  (`home_run`), whatever the others do.
* At the observation round of a job the explorer sees whether the agent with identifier
  `z` (and which input) is at the end of `s'` — i.e. whether `s` from `z`'s start and `s'`
  from its own start end at the same node — together with the degree there and the entry port.

**Decoding** (`decodeC`) is the knowledge-based one: a state decodes to a configuration `c₀`
when every admitted instance in which some agent has this state at some round is isomorphic to
`c₀`; this makes item (2) immediate. **Item (1)** (`learn`): fix a second agent `j₀` as token
and paths `π v` from the agent's start and `ρ v` from `j₀`'s start to every node `v`; after
the finitely many jobs `(y, id j₀, ρ u, π v)`, `(y, id j₀, ρ (nbr v p), π v ++ [p])`,
`(y, id j, [], π (start j))`, `(y, id j₀, ρ (start i), [])`, any instance producing the same
state is isomorphic: `e v :=` the end of `π v` in the other instance is injective (token
meetings), preserves degrees, neighbours and back ports (views), is onto by connectivity, and the
agents correspond by identifiers (the told `k` gives a bijection).
-/

namespace MobilityMatters.Survey.DecidingAgents.KnownTeamMap

open MobilityMatters.Assemble.DecidingAgents
open MobilityMatters.Survey.DecidingAgents.Models

/-! ## Walks in a port graph -/

/-- One move from `u` through `p` (stay when `p` is not a port of `u`): node and entry port. -/
def stepP (g : PGraph) (u : Fin g.n) (p : ℕ) : Fin g.n × Option ℕ :=
  if p < g.deg u then (g.nbr u p, some (g.back u p)) else (u, none)

/-- A move given as an option (`none` = stay). -/
def stepO (g : PGraph) (u : Fin g.n) : Option ℕ → Fin g.n × Option ℕ
  | some p => stepP g u p
  | none => (u, none)

/-- The end node of a port word. -/
def walk (g : PGraph) : Fin g.n → List ℕ → Fin g.n
  | v, [] => v
  | v, p :: w => walk g (stepP g v p).1 w

/-- Walking `w₁ ++ w₂` from `v` is the same as first walking `w₁` from `v`, then walking
`w₂` from the resulting node `walk g v w₁`. -/
theorem walk_append (g : PGraph) (v : Fin g.n) (w₁ w₂ : List ℕ) :
    walk g v (w₁ ++ w₂) = walk g (walk g v w₁) w₂ := by
  induction w₁ generalizing v with
  | nil => rfl
  | cons p w ih => exact ih _

/-- Walking `w ++ [p]` from `v` is one further `stepP` through port `p` from the node
`walk g v w` reached after `w`. -/
theorem walk_concat (g : PGraph) (v : Fin g.n) (w : List ℕ) (p : ℕ) :
    walk g v (w ++ [p]) = (stepP g (walk g v w) p).1 := by
  rw [walk_append]; rfl

/-- Moving back through the entry port undoes a move (valid port graphs). -/
theorem unstep (g : PGraph) (hv : g.Valid) (u : Fin g.n) (p : ℕ) :
    (stepO g (stepP g u p).1 (stepP g u p).2).1 = u := by
  unfold stepP
  split_ifs with h
  · obtain ⟨h1, h2, -⟩ := hv u p h
    simp [stepO, stepP, h1, h2]
  · rfl

/-- In a connected graph every node is the end of a port word from every node. -/
theorem exists_walk (g : PGraph) {u v : Fin g.n} (h : Relation.ReflTransGen g.Adj u v) :
    ∃ w, walk g u w = v := by
  induction h with
  | refl => exact ⟨[], rfl⟩
  | tail _ hbc ih =>
    obtain ⟨w, hw⟩ := ih
    obtain ⟨p, hp, hpc⟩ := hbc
    exact ⟨w ++ [p], by rw [walk_concat, hw]; simp [stepP, hp, hpc]⟩

/-! ## Abstract trajectories: walk, wait, retrace -/

/-- What an agent does in a round: stay, take a port, or take the entry port recorded at a
round. -/
inductive Act where
  | stay
  | port (p : ℕ)
  | back (j : ℕ)

/-- The move of an action, given the recorded entry ports. -/
def actMv : Act → (ℕ → Option ℕ) → Option ℕ
  | .stay, _ => none
  | .port p, _ => some p
  | .back j, f => f j

/-- A trajectory driven by actions. -/
structure Traj (g : PGraph) where
  pos : ℕ → Fin g.n
  en : ℕ → Option ℕ
  act : ℕ → Act
  step : ∀ r, ∃ f : ℕ → Option ℕ, (∀ j ≤ r, f j = en j) ∧
    (pos (r + 1), en (r + 1)) = stepO g (pos r) (actMv (act r) f)

/-- If `τ` stays at round `r` (`τ.act r = .stay`), its position at `r + 1` is the position
at `r`. -/
theorem Traj.stay_step {g : PGraph} (τ : Traj g) {r : ℕ} (h : τ.act r = .stay) : τ.pos (r + 1)
    = τ.pos r := by
  obtain ⟨f, -, hf⟩ := τ.step r
  rw [h] at hf
  exact congrArg Prod.fst hf

/-- If `τ` takes port `p` at round `r` (`τ.act r = .port p`), the next position and entry
port are exactly `stepP g (τ.pos r) p`. -/
theorem Traj.port_step {g : PGraph} (τ : Traj g) {r p : ℕ} (h : τ.act r = .port p) :
    (τ.pos (r + 1), τ.en (r + 1)) = stepP g (τ.pos r) p := by
  obtain ⟨f, -, hf⟩ := τ.step r
  rw [h] at hf
  exact hf

/-- If `τ` goes back through the entry port recorded at round `j` (`τ.act r = .back j`) and
`j ≤ r` (so that entry port is available to the step at `r`), the next position is the
first component of `stepO g (τ.pos r) (τ.en j)`. -/
theorem Traj.back_step {g : PGraph} (τ : Traj g) {r j : ℕ} (h : τ.act r = .back j)
    (hj : j ≤ r) :
    τ.pos (r + 1) = (stepO g (τ.pos r) (τ.en j)).1 := by
  obtain ⟨f, hfe, hf⟩ := τ.step r
  rw [h] at hf
  have : actMv (.back j) f = τ.en j := hfe j hj
  rw [this] at hf
  exact congrArg Prod.fst hf

/-- If `τ` stays at every round `r + o` for `o < d`, its position at `r + d` is its position
at `r`. -/
theorem Traj.stays {g : PGraph} (τ : Traj g) {r d : ℕ} (h : ∀ o < d, τ.act (r + o) = .stay)
    : τ.pos (r + d) = τ.pos r := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [← Nat.add_assoc, τ.stay_step (h d (by omega))]
    exact ih fun o ho => h o (by omega)

/-- If, starting at round `R`, `τ` takes the ports of `w` in order (`τ.act (R + q) =
`.port (w.getD q 0)` for `q < w.length`), then after `q ≤ w.length` steps its position is
`walk g (τ.pos R) (w.take q)`. -/
theorem Traj.walks {g : PGraph} (τ : Traj g) {R : ℕ} {w : List ℕ}
    (h : ∀ q < w.length, τ.act (R + q) = .port (w.getD q 0)) :
    ∀ q ≤ w.length, τ.pos (R + q) = walk g (τ.pos R) (w.take q) := by
  intro q hq
  induction q with
  | zero => simp [walk]
  | succ q ih =>
    have hq' : q < w.length := by omega
    have e1 : τ.pos (R + q + 1) = (stepP g (τ.pos (R + q)) (w.getD q 0)).1 :=
      congrArg Prod.fst (τ.port_step (h q hq'))
    rw [← Nat.add_assoc, e1, ih (by omega), List.take_add_one, List.getElem?_eq_getElem hq',
      Option.toList_some, walk_concat, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hq',
      Option.getD_some]

/-- If `τ` walks `w` from round `R` as in `Traj.walks` and `w` ends with port `p` after the
prefix `w₀` (`w = w₀ ++ [p]`), the entry port recorded at `R + w.length` is the entry-port
component of `stepP` through `p` from `walk g (τ.pos R) w₀`. -/
theorem Traj.walk_entry {g : PGraph} (τ : Traj g) {R : ℕ} {w : List ℕ}
    (h : ∀ q < w.length, τ.act (R + q) = .port (w.getD q 0))
    (w₀ : List ℕ) (p : ℕ) (hw : w = w₀ ++ [p]) :
    τ.en (R + w.length) = (stepP g (walk g (τ.pos R) w₀) p).2 := by
  have hl : w.length = w₀.length + 1 := by simp [hw]
  have hlt : w₀.length < w.length := by omega
  have e : τ.en (R + w₀.length + 1) =
      (stepP g (τ.pos (R + w₀.length)) (w.getD w₀.length 0)).2 :=
    congrArg Prod.snd (τ.port_step (h _ hlt))
  have hpos := τ.walks h w₀.length hlt.le
  have htake : w.take w₀.length = w₀ := by simp [hw]
  have hget : w.getD w₀.length 0 = p := by simp [hw, List.getD_eq_getElem?_getD]
  rw [hl, ← Nat.add_assoc]
  rw [hget] at e
  rw [e, hpos, htake]

/-- In a valid graph, if `τ` walks `w` from round `R` as in `Traj.walks`, is back at the end
of that walk at round `B` (`R + w.length ≤ B` and `τ.pos B = τ.pos (R + w.length)`), and
from `B` goes back through the entry ports in reverse order (`τ.act (B + q) =
`.back (R + w.length - q)` for `q < w.length`), then for `q ≤ w.length` its position at
`B + q` is the position at `R + w.length - q`: the walk is retraced step for step. -/
theorem Traj.retrace {g : PGraph} (τ : Traj g) (hv : g.Valid) {R B : ℕ} {w : List ℕ}
    (hp : ∀ q < w.length, τ.act (R + q) = .port (w.getD q 0))
    (hB : R + w.length ≤ B) (hpB : τ.pos B = τ.pos (R + w.length))
    (hb : ∀ q < w.length, τ.act (B + q) = .back (R + w.length - q)) :
    ∀ q ≤ w.length, τ.pos (B + q) = τ.pos (R + w.length - q) := by
  intro q hq
  induction q with
  | zero => simpa using hpB
  | succ q ih =>
    have hq' : q < w.length := by omega
    rw [← Nat.add_assoc, τ.back_step (hb q hq') (by omega), ih (by omega)]
    obtain ⟨j, hj⟩ : ∃ j, w.length = q + 1 + j := ⟨w.length - (q + 1), by omega⟩
    have e1 : R + w.length - q = R + j + 1 := by omega
    have e2 : R + w.length - (q + 1) = R + j := by omega
    rw [e1, e2]
    have hs := τ.port_step (hp j (by omega))
    rw [show τ.pos (R + j + 1) = (stepP g (τ.pos (R + j)) (w.getD j 0)).1 from
        congrArg Prod.fst hs,
      show τ.en (R + j + 1) = (stepP g (τ.pos (R + j)) (w.getD j 0)).2 from
        congrArg Prod.snd hs]
    exact unstep g hv _ _

/-- The action pattern of one job: stay `d1`, walk `w`, stay `d2`, retrace `w`, stay. -/
def actAt (d1 : ℕ) (w : List ℕ) (d2 base o : ℕ) : Act :=
  if o < d1 then .stay
  else if o < d1 + w.length then .port (w.getD (o - d1) 0)
  else if o < d1 + w.length + d2 then .stay
  else if o < d1 + 2 * w.length + d2 then .back (base + 2 * (d1 + w.length) + d2 - o)
  else .stay

/-- **One job**: the position after the walk, the entry port of its last step, and the return
to the start position. -/
theorem Traj.segment {g : PGraph} (τ : Traj g) (hv : g.Valid) {P D d1 d2 : ℕ} {w : List ℕ}
    (hle : d1 + 2 * w.length + d2 < D)
    (hact : ∀ o < D, τ.act (P + o) = actAt d1 w d2 P o) :
    (∀ q ≤ d2, τ.pos (P + d1 + w.length + q) = walk g (τ.pos P) w) ∧
    (∀ w₀ p, w = w₀ ++ [p] →
      τ.en (P + d1 + w.length) = (stepP g (walk g (τ.pos P) w₀) p).2) ∧
    τ.pos (P + D) = τ.pos P := by
  have hs1 : ∀ o < d1, τ.act (P + o) = .stay := fun o ho => by
    rw [hact o (by omega)]; simp [actAt, ho]
  have hp : ∀ q < w.length, τ.act (P + d1 + q) = .port (w.getD q 0) := fun q hq => by
    rw [Nat.add_assoc, hact _ (by omega)]
    unfold actAt
    split_ifs <;> first | omega | simp
  have hs2 : ∀ q < d2, τ.act (P + d1 + w.length + q) = .stay := fun q hq => by
    rw [show P + d1 + w.length + q = P + (d1 + w.length + q) by omega, hact _ (by omega)]
    unfold actAt
    split_ifs <;> first | omega | rfl
  have hb : ∀ q < w.length,
      τ.act (P + d1 + w.length + d2 + q) = .back (P + d1 + w.length - q) := fun q hq => by
    rw [show P + d1 + w.length + d2 + q = P + (d1 + w.length + d2 + q) by omega,
      hact _ (by omega)]
    unfold actAt
    split_ifs <;> first | omega | (congr 1; omega)
  have hs3 : ∀ o < D - (d1 + 2 * w.length + d2),
      τ.act (P + (d1 + 2 * w.length + d2) + o) = .stay := fun o ho => by
    rw [Nat.add_assoc, hact _ (by omega)]
    unfold actAt
    split_ifs <;> first | omega | rfl
  have hw := τ.walks hp
  have hmid : ∀ q ≤ d2, τ.pos (P + d1 + w.length + q) = walk g (τ.pos P) w := fun q hq => by
    rw [τ.stays (r := P + d1 + w.length) (d := q) (fun o ho => hs2 o (by omega)),
      hw _ le_rfl, List.take_length, τ.stays hs1]
  refine ⟨hmid, fun w₀ p h => ?_, ?_⟩
  · rw [τ.walk_entry hp w₀ p h, τ.stays hs1]
  · have hret := τ.retrace hv hp (B := P + d1 + w.length + d2) (by omega)
      (τ.stays hs2) hb w.length le_rfl
    rw [show P + D = P + (d1 + 2 * w.length + d2) + (D - (d1 + 2 * w.length + d2)) by omega,
      τ.stays hs3, show P + (d1 + 2 * w.length + d2) = P + d1 + w.length + d2 + w.length by omega,
      hret, Nat.add_sub_cancel, τ.stays hs1]

/-! ## The schedule of jobs -/

/-- A job: explorer, token, token word, explorer word. -/
abbrev Job := ℕ × ℕ × List ℕ × List ℕ

/-- The job of index `m`. -/
def jobOf (m : ℕ) : Job := (Encodable.decode m).getD (0, 0, [], [])

/-- `jobOf` decodes an encoded job: the job of index `Encodable.encode τ` is `τ` itself. -/
theorem jobOf_encode (τ : Job) : jobOf (Encodable.encode τ) = τ := by
  unfold jobOf; rw [Encodable.encodek]; rfl

/-- The length of job `m`. -/
def dur (m : ℕ) : ℕ := 2 * ((jobOf m).2.2.1.length + (jobOf m).2.2.2.length) + 1

/-- The first round of job `m`. -/
def tStart : ℕ → ℕ
  | 0 => 0
  | m + 1 => tStart m + dur m

/-- Job start rounds are monotone: `tStart m ≤ tStart m'` whenever `m ≤ m'`, since each
successor start adds the non-negative duration `dur m`. -/
theorem tStart_mono : Monotone tStart :=
  monotone_nat_of_le_succ fun m => by simp only [tStart]; omega

/-- Job index `m` is at most its start round `tStart m`: each job has duration at least one
(`dur m = 2 * (…) + 1`), so the start rounds grow at least as fast as the indices. -/
theorem le_tStart (m : ℕ) : m ≤ tStart m := by
  induction m with
  | zero => simp [tStart]
  | succ m ih => simp only [tStart, dur]; omega

theorem exists_job (r : ℕ) : ∃ m, r < tStart (m + 1) :=
  ⟨r, by have := le_tStart (r + 1); omega⟩

/-- The job running in round `r`. -/
def jobIdx (r : ℕ) : ℕ := Nat.find (exists_job r)

theorem jobIdx_eq {m o : ℕ} (ho : o < dur m) : jobIdx (tStart m + o) = m := by
  unfold jobIdx
  rw [Nat.find_eq_iff]
  refine ⟨by simp only [tStart]; omega, fun n hn => ?_⟩
  have := tStart_mono (show n + 1 ≤ m by omega)
  omega

/-- The role of the agent with identifier `x` in job `m`: (wait, word, wait). -/
def script (x m : ℕ) : ℕ × List ℕ × ℕ :=
  if x = (jobOf m).2.1 ∧ x ≠ (jobOf m).1 then (0, (jobOf m).2.2.1, 2 * (jobOf m).2.2.2.length)
  else if x = (jobOf m).1 ∧ x ≠ (jobOf m).2.1 then
    ((jobOf m).2.2.1.length, (jobOf m).2.2.2, 0)
  else (0, [], 0)

theorem script_le (x m : ℕ) :
    (script x m).1 + 2 * (script x m).2.1.length + (script x m).2.2 < dur m := by
  unfold script dur; split_ifs <;> simp <;> omega

/-- The action of the agent with identifier `x` in round `r`. -/
def actOf (x r : ℕ) : Act :=
  actAt (script x (jobIdx r)).1 (script x (jobIdx r)).2.1 (script x (jobIdx r)).2.2
    (tStart (jobIdx r)) (r - tStart (jobIdx r))

theorem actOf_eq (x m o : ℕ) (ho : o < dur m) :
    actOf x (tStart m + o) =
      actAt (script x m).1 (script x m).2.1 (script x m).2.2 (tStart m) o := by
  simp only [actOf, jobIdx_eq ho, Nat.add_sub_cancel_left]

/-- The observation round of a job. -/
def obsT (τ : Job) : ℕ := tStart (Encodable.encode τ) + τ.2.2.1.length + τ.2.2.2.length

/-! ## The program -/

/-- What a view records. -/
abbrev VRec := ℕ × Option ℕ × Multiset ℕ

/-- The record of a state: identifier, input, told team size, views so far. -/
abbrev Rec := ℕ × List Bool × Option ℕ × List VRec

/-- The record of a view. -/
def vrec (v : View) : VRec := (v.deg, v.entry, v.others)

/-- Decoding a state. -/
def decR (st : ℕ) : Rec := (Encodable.decode st).getD (0, [], none, [])

theorem decR_encode (R : Rec) : decR (Encodable.encode R) = R := by
  unfold decR; rw [Encodable.encodek]; rfl

/-- **The mapping program**: record everything, move by the job schedule. -/
def mapProg : Program where
  init know x inp := Encodable.encode ((x, inp, know.team, []) : Rec)
  step st v :=
    (Encodable.encode
        (((decR st).1, (decR st).2.1, (decR st).2.2.1, (decR st).2.2.2 ++ [vrec v]) : Rec),
      actMv (actOf (decR st).1 (decR st).2.2.2.length)
        (fun j => (((decR st).2.2.2 ++ [vrec v]).getD j (0, none, 0)).2.1),
      none)

theorem mapProg_step (st : ℕ) (v : View) : mapProg.step st v =
    (Encodable.encode
        (((decR st).1, (decR st).2.1, (decR st).2.2.1, (decR st).2.2.2 ++ [vrec v]) : Rec),
      actMv (actOf (decR st).1 (decR st).2.2.2.length)
        (fun j => (((decR st).2.2.2 ++ [vrec v]).getD j (0, none, 0)).2.1),
      none) := rfl

theorem moveAgent_st (g : PGraph) (a : AState g.n) (st : ℕ) (mv : Option ℕ)
    (out : Option Bool) : (moveAgent g a st mv out).st = st := by
  cases mv with
  | none => rfl
  | some p => simp only [moveAgent]; split_ifs <;> rfl

/-- `moveAgent` moves two agents standing at the same node alike (node and entry port). -/
theorem moveAgent_node (g : PGraph) (a b : AState g.n) (h : a.node = b.node) (st : ℕ)
    (mv : Option ℕ) (o o' : Option Bool) :
    (moveAgent g a st mv o).node = (moveAgent g b st mv o').node ∧
      (moveAgent g a st mv o).entry = (moveAgent g b st mv o').entry := by
  unfold moveAgent; cases mv <;> simp [h]; split <;> simp

/-- The view of an agent depends only on the states, nodes and entry ports of the agents. -/
theorem viewOf_congr (c : Config) (s s' : Fin c.k → AState c.g.n)
    (hst : ∀ j, (s j).st = (s' j).st) (hn : ∀ j, (s j).node = (s' j).node)
    (he : ∀ j, (s j).entry = (s' j).entry) (i : Fin c.k) : viewOf c s i = viewOf c s' i := by
  unfold viewOf; simp only [hst, hn, he]

theorem moveAgent_pos (g : PGraph) (a : AState g.n) (st : ℕ) (mv : Option ℕ)
    (out : Option Bool) :
    ((moveAgent g a st mv out).node, (moveAgent g a st mv out).entry) = stepO g a.node mv := by
  cases mv with
  | none => rfl
  | some p => simp only [moveAgent, stepO, stepP]; split_ifs <;> rfl

theorem mem_others (c : Config) (s : Fin c.k → AState c.g.n) (i : Fin c.k) (st : ℕ) :
    st ∈ (viewOf c s i).others ↔
      ∃ j, (j ≠ i ∧ (s j).node = (s i).node) ∧ (s j).st = st := by
  simp [viewOf]

/-- The views recorded before round `t`. -/
def hist (know : Know) (c : Config) (ids : Fin c.k → ℕ) (t : ℕ) (i : Fin c.k) : List VRec :=
  (List.range t).map fun r => vrec (viewOf c (run mapProg know c ids r) i)

theorem hist_succ (know : Know) (c : Config) (ids : Fin c.k → ℕ) (t : ℕ) (i : Fin c.k) :
    hist know c ids (t + 1) i =
      hist know c ids t i ++ [vrec (viewOf c (run mapProg know c ids t) i)] := by
  simp [hist, List.range_succ]

theorem hist_length (know : Know) (c : Config) (ids : Fin c.k → ℕ) (t : ℕ) (i : Fin c.k)
    : (hist know c ids t i).length = t := by
  simp [hist]

theorem decR_run (know : Know) (c : Config) (ids : Fin c.k → ℕ)
    : ∀ t i, decR (run mapProg know c ids t i).st =
    (ids i, c.inputs i, know.team, hist know c ids t i)
  | 0, i => by
    show decR (Encodable.encode ((ids i, c.inputs i, know.team, []) : Rec)) = _
    rw [decR_encode]; rfl
  | t + 1, i => by
    show decR (moveAgent c.g _ _ _ _).st = _
    rw [moveAgent_st, mapProg_step, decR_encode, decR_run know c ids t i, hist_succ]

/-- The trajectory of agent `j` in the run of `mapProg`. -/
def trajOf (know : Know) (c : Config) (ids : Fin c.k → ℕ) (j : Fin c.k) : Traj c.g where
  pos r := (run mapProg know c ids r j).node
  en r := (run mapProg know c ids r j).entry
  act r := actOf (ids j) r
  step r := by
    refine ⟨fun jj => ((hist know c ids (r + 1) j).getD jj (0, none, 0)).2.1,
      fun jj hjj => ?_, ?_⟩
    · simp only [hist, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_range (Nat.lt_succ_of_le hjj), Option.map_some, Option.getD_some]
      rfl
    · refine (moveAgent_pos c.g (run mapProg know c ids r j) _ _ _).trans ?_
      congr 1
      rw [mapProg_step, decR_run, hist_length, ← hist_succ]

theorem home_run (know : Know) (c : Config) (ids : Fin c.k → ℕ) (hv : c.g.Valid) (j : Fin c.k) :
    ∀ m, (trajOf know c ids j).pos (tStart m) = c.start j
  | 0 => rfl
  | m + 1 => by
    have := ((trajOf know c ids j).segment hv (script_le (ids j) m)
      (fun o ho => actOf_eq (ids j) m o ho)).2.2
    rw [show tStart (m + 1) = tStart m + dur m from rfl, this, home_run know c ids hv j m]

theorem token_pos (know : Know) (c : Config) (ids : Fin c.k → ℕ) (hv : c.g.Valid) (j : Fin c.k)
    (τ : Job) (hz : ids j = τ.2.1)
    (hy : ids j ≠ τ.1) :
    (run mapProg know c ids (obsT τ) j).node = walk c.g (c.start j) τ.2.2.1 := by
  have hS : script (ids j) (Encodable.encode τ) = (0, τ.2.2.1, 2 * τ.2.2.2.length) := by
    unfold script; rw [jobOf_encode]; exact ite_eq_left_of_eq_true _ _ (eq_true ⟨hz, hy⟩)
  have h := ((trajOf know c ids j).segment hv (script_le (ids j) (Encodable.encode τ))
    (fun o ho => actOf_eq (ids j) _ o ho)).1 τ.2.2.2.length (by rw [hS]; dsimp only; omega)
  rw [hS, home_run know c ids hv j] at h
  show (trajOf know c ids j).pos (obsT τ) = _
  simpa [obsT] using h

theorem explorer_pos (know : Know) (c : Config) (ids : Fin c.k → ℕ) (hv : c.g.Valid)
    (i : Fin c.k) (τ : Job) (hy : ids i = τ.1)
    (hz : ids i ≠ τ.2.1) :
    (run mapProg know c ids (obsT τ) i).node = walk c.g (c.start i) τ.2.2.2 ∧
    ∀ w₀ p, τ.2.2.2 = w₀ ++ [p] →
      (run mapProg know c ids (obsT τ) i).entry = (stepP c.g (walk c.g (c.start i) w₀) p).2 := by
  have hS : script (ids i) (Encodable.encode τ) = (τ.2.2.1.length, τ.2.2.2, 0) := by
    unfold script; rw [jobOf_encode, ite_eq_right_of_eq_false _ _ (eq_false (fun h => hz h.1)),
      ite_eq_left_of_eq_true _ _ (eq_true ⟨hy, hz⟩)]
  have h := (trajOf know c ids i).segment hv (script_le (ids i) (Encodable.encode τ))
    (fun o ho => actOf_eq (ids i) _ o ho)
  rw [hS, home_run know c ids hv i] at h
  refine ⟨?_, fun w₀ p hw => ?_⟩
  · show (trajOf know c ids i).pos (obsT τ) = _
    simpa [obsT] using h.1 0 le_rfl
  · show (trajOf know c ids i).en (obsT τ) = _
    simpa [obsT] using h.2.1 w₀ p hw

theorem meet_iff (know : Know) (c : Config) (ids : Fin c.k → ℕ) (hv : c.g.Valid)
    (i : Fin c.k) (τ : Job) (hy : ids i = τ.1)
    (hz : τ.2.1 ≠ τ.1) (b : List Bool) :
    (∃ st ∈ (viewOf c (run mapProg know c ids (obsT τ)) i).others,
        (decR st).1 = τ.2.1 ∧ (decR st).2.1 = b) ↔
      ∃ j, ids j = τ.2.1 ∧ c.inputs j = b ∧
        walk c.g (c.start j) τ.2.2.1 = walk c.g (c.start i) τ.2.2.2 := by
  have hpi := (explorer_pos know c ids hv i τ hy (by rw [hy]; exact hz.symm)).1
  constructor
  · rintro ⟨st, hst, h1, h2⟩
    rw [mem_others] at hst
    obtain ⟨j, ⟨-, hnode⟩, rfl⟩ := hst
    simp only [decR_run] at h1 h2
    refine ⟨j, h1, h2, ?_⟩
    rw [← token_pos know c ids hv j τ h1 (by rw [h1]; exact hz), ← hpi]
    exact hnode
  · rintro ⟨j, h1, h2, h3⟩
    refine ⟨_, (mem_others _ _ _ _).2 ⟨j, ⟨fun h => hz (by rw [← h1, h, hy]), ?_⟩, rfl⟩,
      ?_, ?_⟩
    · rw [token_pos know c ids hv j τ h1 (by rw [h1]; exact hz), hpi, h3]
    · simp only [decR_run]; exact h1
    · simp only [decR_run]; exact h2

/-! ## Learning the configuration -/

theorem le_univ_sup {α : Type} [Fintype α] (f : α → ℕ) (a : α) :
    f a ≤ Finset.univ.sup f :=
  Finset.le_sup (Finset.mem_univ a)

/-- **The history determines the configuration**: after finitely many rounds, every admitted
instance in which some agent has the same state is isomorphic to the real one. -/
theorem learn (c : Config) (ids : Fin c.k → ℕ) (hv : c.g.Valid) (hconn : c.g.Connected)
    (hk2 : 2 ≤ c.k) (hinj : Function.Injective ids) (i : Fin c.k) :
    ∃ t, ∀ (c' : Config) (ids' : Fin c'.k → ℕ), c'.g.Valid → c'.g.Connected →
      Function.Injective ids' → ∀ t' (i' : Fin c'.k),
      (run mapProg (knowOf axes_known_team c') c' ids' t' i').st =
        (run mapProg (knowOf axes_known_team c) c ids t i).st →
      Nonempty (Config.Iso c c') := by
  obtain ⟨j0, hj0⟩ : ∃ j0 : Fin c.k, j0 ≠ i := by
    by_cases h : i.val = 0
    · exact ⟨⟨1, by omega⟩, fun e => by have := congrArg Fin.val e; simp at this; omega⟩
    · exact ⟨⟨0, by omega⟩, fun e => h (by rw [← e])⟩
  have hx0 : ids j0 ≠ ids i := fun h => hj0 (hinj h)
  have hpath : ∀ u v : Fin c.g.n, ∃ wd, walk c.g u wd = v :=
    fun u v => exists_walk c.g (hconn.2 u v)
  choose π hπ using hpath (c.start i)
  choose ρ hρ using hpath (c.start j0)
  obtain ⟨t, hA, hB, hC, hD⟩ : ∃ t,
      (∀ u v, obsT (ids i, ids j0, ρ u, π v) < t) ∧
      (∀ v (p : Fin (c.g.deg v)), obsT (ids i, ids j0, ρ (c.g.nbr v p), π v ++ [p.val]) < t) ∧
      (∀ j, obsT (ids i, ids j, [], π (c.start j)) < t) ∧
      obsT (ids i, ids j0, ρ (c.start i), []) < t := by
    refine ⟨(Finset.univ.sup fun uv : Fin c.g.n × Fin c.g.n =>
        obsT (ids i, ids j0, ρ uv.1, π uv.2)) +
      (Finset.univ.sup fun vp : (Σ v : Fin c.g.n, Fin (c.g.deg v)) =>
        obsT (ids i, ids j0, ρ (c.g.nbr vp.1 vp.2), π vp.1 ++ [vp.2.val])) +
      (Finset.univ.sup fun j => obsT (ids i, ids j, [], π (c.start j))) +
      obsT (ids i, ids j0, ρ (c.start i), []) + 1, ?_, ?_, ?_, ?_⟩
    · intro u v
      have := le_univ_sup (fun uv : Fin c.g.n × Fin c.g.n =>
        obsT (ids i, ids j0, ρ uv.1, π uv.2)) (u, v)
      try simp only at this
      omega
    · intro v p
      have := le_univ_sup (fun vp : (Σ v : Fin c.g.n, Fin (c.g.deg v)) =>
        obsT (ids i, ids j0, ρ (c.g.nbr vp.1 vp.2), π vp.1 ++ [vp.2.val])) ⟨v, p⟩
      try simp only at this
      omega
    · intro j
      have := le_univ_sup (fun j => obsT (ids i, ids j, [], π (c.start j))) j
      try simp only at this
      omega
    · omega
  refine ⟨t, fun c' ids' hv' hconn' hinj' t' i' hst => ?_⟩
  have hd := congrArg decR hst
  rw [decR_run, decR_run] at hd
  simp only [Prod.mk.injEq] at hd
  obtain ⟨hid, hinp, hteam, hh⟩ := hd
  have htt : t' = t := by simpa [hist_length] using congrArg List.length hh
  rw [htt] at hh
  have hkk : c'.k = c.k := by simpa [knowOf, axes_known_team] using hteam
  have hobs : ∀ τ : Job, obsT τ < t →
      vrec (viewOf c' (run mapProg (knowOf axes_known_team c') c' ids' (obsT τ)) i') =
        vrec (viewOf c (run mapProg (knowOf axes_known_team c) c ids (obsT τ)) i) := by
    intro τ hτ
    have := congrArg (fun l => l[obsT τ]?) hh
    simpa only [hist, List.getElem?_map, List.getElem?_range hτ, Option.map_some,
      Option.some.injEq] using this
  have hmeet : ∀ τ : Job, obsT τ < t → τ.1 = ids i → τ.2.1 ≠ ids i → ∀ b,
      ((∃ j, ids j = τ.2.1 ∧ c.inputs j = b ∧
          walk c.g (c.start j) τ.2.2.1 = walk c.g (c.start i) τ.2.2.2) ↔
        (∃ j, ids' j = τ.2.1 ∧ c'.inputs j = b ∧
          walk c'.g (c'.start j) τ.2.2.1 = walk c'.g (c'.start i') τ.2.2.2)) := by
    intro τ hτ h1 h2 b
    have hz : τ.2.1 ≠ τ.1 := by rw [h1]; exact h2
    rw [← meet_iff _ c ids hv i τ h1.symm hz b,
      ← meet_iff _ c' ids' hv' i' τ (hid.trans h1.symm) hz b]
    have := congrArg (fun v : VRec => v.2.2) (hobs τ hτ)
    simp only [vrec] at this
    rw [this]
  have hexp : ∀ τ : Job, obsT τ < t → τ.1 = ids i → τ.2.1 ≠ ids i →
      c'.g.deg (walk c'.g (c'.start i') τ.2.2.2) = c.g.deg (walk c.g (c.start i) τ.2.2.2) ∧
      ∀ w₀ p, τ.2.2.2 = w₀ ++ [p] →
        (stepP c'.g (walk c'.g (c'.start i') w₀) p).2 =
          (stepP c.g (walk c.g (c.start i) w₀) p).2 := by
    intro τ hτ h1 h2
    have E := explorer_pos (knowOf axes_known_team c) c ids hv i τ h1.symm (fun h => h2 h.symm)
    have E' := explorer_pos (knowOf axes_known_team c') c' ids' hv' i' τ (hid.trans h1.symm)
      (fun h => h2 (h.symm.trans hid))
    have ho := hobs τ hτ
    simp only [vrec, Prod.mk.injEq] at ho
    refine ⟨?_, fun w₀ p hw => ?_⟩
    · have := ho.1
      change c'.g.deg (run _ _ c' ids' _ i').node = c.g.deg (run _ _ c ids _ i).node at this
      rwa [E.1, E'.1] at this
    · have := ho.2.1
      change (run _ _ c' ids' _ i').entry = (run _ _ c ids _ i).entry at this
      rwa [E.2 w₀ p hw, E'.2 w₀ p hw] at this
  obtain ⟨J0, hJ0, hJb, hJD⟩ := (hmeet (ids i, ids j0, ρ (c.start i), []) hD rfl hx0
    (c.inputs j0)).1 ⟨j0, rfl, rfl, hρ _⟩
  dsimp only at hJ0 hJb hJD
  have key : ∀ s s', obsT (ids i, ids j0, s, s') < t →
      (walk c.g (c.start j0) s = walk c.g (c.start i) s' ↔
        walk c'.g (c'.start J0) s = walk c'.g (c'.start i') s') := by
    intro s s' hτ
    have h := hmeet (ids i, ids j0, s, s') hτ rfl hx0 (c.inputs j0)
    dsimp only at h
    constructor
    · intro hw
      obtain ⟨j', h1, -, h3⟩ := h.1 ⟨j0, rfl, rfl, hw⟩
      rwa [hinj' (h1.trans hJ0.symm)] at h3
    · intro hw
      obtain ⟨j, h1, -, h3⟩ := h.2 ⟨J0, hJ0, hJb, hw⟩
      rwa [hinj h1] at h3
  obtain ⟨e, he_def⟩ : ∃ e : Fin c.g.n → Fin c'.g.n,
      ∀ v, e v = walk c'.g (c'.start i') (π v) := ⟨_, fun _ => rfl⟩
  have he : ∀ u, walk c'.g (c'.start J0) (ρ u) = e u := by
    intro u
    rw [he_def]
    exact (key _ _ (hA u u)).1 (by rw [hρ, hπ])
  have e_inj : Function.Injective e := by
    intro u v huv
    have := (key (ρ u) (π v) (hA u v)).2 (by rw [he, huv, he_def])
    rwa [hρ, hπ] at this
  have hdeg_e : ∀ v, c'.g.deg (e v) = c.g.deg v := by
    intro v
    have := (hexp (ids i, ids j0, ρ v, π v) (hA v v) rfl hx0).1
    dsimp only at this
    rw [hπ, ← he_def] at this
    exact this
  have hnbr : ∀ v p, p < c.g.deg v → c'.g.nbr (e v) p = e (c.g.nbr v p) := by
    intro v p hp
    have hk := (key (ρ (c.g.nbr v p)) (π v ++ [p]) (hB v ⟨p, hp⟩)).1
      (by rw [hρ, walk_concat, hπ]; simp [stepP, hp])
    rw [he, walk_concat, ← he_def] at hk
    have hp' : p < c'.g.deg (e v) := by rw [hdeg_e]; exact hp
    rw [hk]; simp [stepP, hp']
  have hback : ∀ v p, p < c.g.deg v → c'.g.back (e v) p = c.g.back v p := by
    intro v p hp
    have hp' : p < c'.g.deg (e v) := by rw [hdeg_e]; exact hp
    have := (hexp (ids i, ids j0, ρ (c.g.nbr v p), π v ++ [p]) (hB v ⟨p, hp⟩) rfl hx0).2
      (π v) p rfl
    rw [hπ, ← he_def] at this
    simpa [stepP, hp, hp'] using this
  have e_surj : Function.Surjective e := by
    intro u'
    have h := hconn'.2 (e (c.start i)) u'
    induction h with
    | refl => exact ⟨_, rfl⟩
    | tail _ hbc ih =>
      obtain ⟨v, rfl⟩ := ih
      obtain ⟨p, hp, rfl⟩ := hbc
      rw [hdeg_e] at hp
      exact ⟨c.g.nbr v p, (hnbr v p hp).symm⟩
  have hσ : ∀ j, ∃ j', ids' j' = ids j ∧ c'.inputs j' = c.inputs j ∧
      c'.start j' = e (c.start j) := by
    intro j
    by_cases hji : j = i
    · rw [hji]
      refine ⟨i', hid, hinp, ?_⟩
      rw [← he, hJD]
      rfl
    · have hne : ids j ≠ ids i := fun h => hji (hinj h)
      obtain ⟨j', h1, h2, h3⟩ := (hmeet (ids i, ids j, [], π (c.start j)) (hC j) rfl hne
        (c.inputs j)).1 ⟨j, rfl, rfl, (hπ _).symm⟩
      exact ⟨j', h1, h2, by rw [he_def]; exact h3⟩
  choose σf hσf using hσ
  have σ_inj : Function.Injective σf := fun j1 j2 h =>
    hinj (by rw [← (hσf j1).1, ← (hσf j2).1, h])
  have σ_bij : Function.Bijective σf := by
    rw [Fintype.bijective_iff_injective_and_card]
    exact ⟨σ_inj, by simp [hkk]⟩
  exact ⟨{ e := Equiv.ofBijective e ⟨e_inj, e_surj⟩
           deg := hdeg_e
           nbr := hnbr
           back := hback
           σ := Equiv.ofBijective σf σ_bij
           start := fun j => (hσf j).2.2
           inputs := fun j => (hσf j).2.1 }⟩

/-- The decoding: a state decodes to `c₀` when every admitted instance with an agent in this
state (at some round) is isomorphic to `c₀`. -/
noncomputable def decodeC (st : ℕ) : Option Config := by
  classical
  exact if h : ∃ c0 : Config, ∀ w' : DInstance, InstanceOk axes_known_team w' →
      ∀ t' (i' : Fin w'.c.k),
      (run mapProg (knowOf axes_known_team w'.c) w'.c w'.ids t' i').st = st →
        Nonempty (Config.Iso c0 w'.c)
    then some (Classical.choose h) else none

/-- **The agents learn the configuration up to isomorphism** ([Fraigniaud2017Decidability] §4). -/
theorem exists_mapping_protocol :
    ∃ (prog : Program) (decode : ℕ → Option Config),
      ∀ w : DInstance, InstanceOk axes_known_team w → ∀ i : Fin w.c.k,
        (∃ t c', decode (run prog (knowOf axes_known_team w.c) w.c w.ids t i).st = some c') ∧
        ∀ t c', decode (run prog (knowOf axes_known_team w.c) w.c w.ids t i).st = some c' →
          Nonempty (Config.Iso c' w.c) := by
  refine ⟨mapProg, decodeC, fun w hw i => ⟨?_, ?_⟩⟩
  · obtain ⟨t, ht⟩ := learn w.c w.ids hw.1 hw.2.1 hw.2.2.1 hw.2.2.2 i
    refine ⟨t, ?_⟩
    unfold decodeC
    rw [dite_eq_left_of_eq_true (eq_true ⟨w.c, fun w' hw' t' i' h =>
      ht w'.c w'.ids hw'.1 hw'.2.1 hw'.2.2.2 t' i' h⟩)]
    exact ⟨_, rfl⟩
  · intro t c' hc
    unfold decodeC at hc
    split_ifs at hc with h
    cases hc
    exact Classical.choose_spec h w hw t i rfl

end MobilityMatters.Survey.DecidingAgents.KnownTeamMap
