module

public import MobilityMatters.Assemble.GraphAgents.RandomizedProgram
public import MobilityMatters.Assemble.GraphAgents.CommunicationSubrounds
public import MobilityMatters.Survey.ObliviousExploration.ProbabilisticContract
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

/-!
# Randomized synchronous execution of the graph-agent engine (hub task #3108, E-RAND)

**What this file is.**  The engine leaf E-RAND (contract posted on #3108, approved by the
coordinator on 8 Dec 2026): a synchronous execution of the graph-agent engine with private fair
coins, communication subrounds before the move, terminated robots silent and invisible, the
port-access adversary of [Molla2019Randomness], and success and time read as probability-one and
w.h.p. statements.  It is a component: no generated model reads it yet (the generator route for
`dispersion/anonymous-randomized` and `dispersion/more-agents`, #806/#807, is the coordinator's
step 2b), so no survey row changes status here.  No hub file is edited.

**Sources.**
* [Molla2019Randomness] §2 p.6: synchronous rounds; "Each robot has access to a fair coin that be
  used to generate an infinite number of random bits"; the robots read only the ports their memory
  can address (fn. 5: a robot does not know there are more ports); §3 p.7 and Thm 1 p.8: bounded
  but free communication within a round (Local-Leader-Election ends in finitely many subrounds
  w.h.p.); Thm 7 pp.17-18: `Ω(log Δ)` bits are needed.
* [Das2021MemoryOptimal] §2 p.3: each round is a series of synchronous subrounds (messages of
  subround `i` are read in subround `i + 1`), then one move; §3.2 p.4: a robot "cannot distinguish
  between an empty node and a node with a terminated robot" (terminated robots invisible, ruling
  (ii) of 8 Dec 2026, #196 E2 settled as `M_inv`).

**Design (D1-D6 of the contract).**
* D1 `Bits ι = ℕ × ι × ℕ → Bool`, `bitLaw ι = Measure.infinitePi fairCoin` (`fairCoin` reused from
  `Survey/ObliviousExploration/ProbabilisticContract.lean`); robot `a` reads the whole stream
  `stream ω t a` in round `t`.
* D2 `GraphRandomizedSubroundProgram`: a #777 `GraphRandomizedProgram` plus `talk`, `done`, `move`;
  `ofRandomized` embeds #777.  Robots carry bits only in their state and light, so the memory
  charge is unchanged.
* D3 `step`: subrounds of the active robots until every active robot is `done` (the least such
  subround); if none exists the round **stalls** (nobody moves; `stalled`, counted as failure in
  `SucceedsBy`/`StableAS`); then one *Look/Compute/Move*.  Only movement rounds count as time.
* D4 `Access`, `AccessOk`: an **oblivious** adversary (ruling (i)) fixed before the coins shows
  `min (deg v) (2^b)` valid ports, renumbered by rank (`rank`, `portOf`, `rankedEntry`); full access
  is the identity (`fullAccess_eq`).
* D5 `view`: ranked entry port, accessible degree, own light, the lights and the number of the
  co-located **active** robots, no whiteboard, no node label, `arrival := id`.
* D6 `World`, `World.Admitted`, `DispersedAt`, `BalancedAt`, `SucceedsBy`, `SolvesAS`, `TimeWhp`,
  `StableAS`: failure sets are measured by `bitLaw` as an outer measure (a `0` certifies a null set
  with no measurability side condition); the impossibility facts below hold for **every** coin
  outcome.

**Finding on [Molla2019Randomness] Thm 7 (ruling (iii) of 8 Dec 2026).**  The proof needs the
occupied side of the cut to hold the cut node and all its accessible neighbours, so `2^b + 2 ≤ k`;
for `k ≤ 2^b + 1` the robots spread to distinct accessible neighbours.  The faithful form is
`thm7_hidden_port` / `thm7_hidden_port_deg`; the survey reading "on any graph" stays TEXT ONLY.

| source | Lean name | status |
|---|---|---|
| [M] §2 p.6 fair coin, infinitely many bits | `Bits`, `bitLaw`, `stream` | DEFINED |
| same: fair marginals, independence | `bitLaw_coord`, `bitLaw_bit`, `bitLaw_iIndep` | PROVED |
| [DBS] §2 p.3, [M] §3 p.7 subrounds then one move | `subStep`, `phase`, `PhaseDone`, `Stalls`, `step`, `traj` | DEFINED |
| #777 recovered one round at a time | `ofRandomized_move`, `ofRandomized_step` | PROVED |
| #779 recovered on a coin-blind talk | `subStep_coinBlind`, `activeCoLights_allActive` | PROVED |
| [DBS] §3.2 p.4 terminated robots frozen, silent, invisible | `terminated_frozen`, `terminated_forever`, `terminated_silent`, `terminated_uncounted` | PROVED |
| [M] §2 p.6, fn. 5 port access | `AccessOk`, `fullAccess_eq`, `fullAccess_ok`, `prefixAccess_ok` | DEFINED / PROVED |
| goals and semantics | `DispersedAt`, `BalancedAt`, `SucceedsBy`, `SolvesAS`, `TimeWhp`, `StableAS` | DEFINED |
| robots move along accessible ports only | `step_node`, `traj_closed` | PROVED |
| S1 an admitted rooted world | `rootedWorld_admitted` | PROVED |
| S2 a rooted solver with probability one | `lle2_solvesAS` (via `sameCoins_null`, `lle2_succeeds`) | PROVED |
| S3 a two-robot stay failure | `stay_fails`, `coinBlind_noTalk_fails`, `ofRandomized_coinBlind_fails` | PROVED (for every coin outcome) |
| S4 [M] Thm 7 pp.17-18, faithful form `2^b < Δ ≤ k - 1`, `k ≤ n` | `thm7_hidden_port_deg`, `thm7_hidden_port` | PROVED (for every program and coin outcome) |
| [M] Thm 7 as the survey reads it ("on any graph") | none | TEXT ONLY (finding above) |
-/

noncomputable section

namespace MobilityMatters.Assemble.GraphAgents.Randomized

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal
open MobilityMatters.Common
open MobilityMatters.Graphs
open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.ObliviousExploration.ProbabilisticContract (fairCoin fairCoin_true)

/-! ## D1. The bits -/

/-- The coins of a run: the bit `ω (t, a, i)` is the bit number `i` of the private stream of robot
`a` in round `t`. -/
abbrev Bits (ι : Type) : Type := ℕ × ι × ℕ → Bool

/-- The law of the coins: independent fair bits, one per (round, robot, index). -/
def bitLaw (ι : Type) : Measure (Bits ι) :=
  Measure.infinitePi (fun _ : ℕ × ι × ℕ => fairCoin)

instance bitLaw_isProbabilityMeasure (ι : Type) : IsProbabilityMeasure (bitLaw ι) := by
  unfold bitLaw; infer_instance

/-- The private bit stream of robot `a` in round `t` (a whole stream per activation). -/
def stream {ι : Type} (ω : Bits ι) (t : ℕ) (a : ι) : ℕ → Bool := fun i => ω (t, a, i)

theorem fairCoin_false : fairCoin {false} = (1 / 2 : ℝ≥0∞) := by
  have h : ({false} : Set Bool) = ({true} : Set Bool)ᶜ := by
    ext c; cases c <;> simp
  rw [h, prob_compl_eq_one_sub (measurableSet_singleton true), fairCoin_true, one_div,
    ENNReal.one_sub_inv_two]

theorem fairCoin_singleton (c : Bool) : fairCoin {c} = (1 / 2 : ℝ≥0∞) := by
  cases c
  · exact fairCoin_false
  · exact fairCoin_true

/-- **Fair marginals**: every bit has the law of a fair coin. -/
theorem bitLaw_coord (ι : Type) (x : ℕ × ι × ℕ) :
    MeasurePreserving (fun ω : Bits ι => ω x) (bitLaw ι) fairCoin :=
  measurePreserving_eval_infinitePi (fun _ : ℕ × ι × ℕ => fairCoin) x

/-- Every bit is `c` with probability `1/2`. -/
theorem bitLaw_bit (ι : Type) (x : ℕ × ι × ℕ) (c : Bool) :
    bitLaw ι {ω | ω x = c} = (1 / 2 : ℝ≥0∞) := by
  have h := (bitLaw_coord ι x).measure_preimage (measurableSet_singleton c).nullMeasurableSet
  rw [fairCoin_singleton] at h
  exact h

/-- **Independence**: the bits are independent across rounds, robots and indices. -/
theorem bitLaw_iIndep (ι : Type) :
    iIndepFun (fun (x : ℕ × ι × ℕ) (ω : Bits ι) => ω x) (bitLaw ι) :=
  iIndepFun_infinitePi (P := fun _ : ℕ × ι × ℕ => fairCoin) (X := fun _ (c : Bool) => c)
    (fun _ => measurable_id)

/-! ## D2. Programs with subrounds -/

/-- A **randomized program with communication subrounds**: the states, lights, initial values and
output of a #777 randomized program; a `talk` per subround (subround index, own state and light,
the multiset of the lights of the co-located active robots, the private stream); a `done` flag; and
the `move` of the round (state, view, private stream). -/
structure GraphRandomizedSubroundProgram where
  base : GraphRandomizedProgram
  talk : ∀ D : ℕ, ℕ → Fin base.states → base.Mem D → Multiset (base.Mem D) → (ℕ → Bool) →
    Fin base.states × base.Mem D
  done : ∀ _D : ℕ, Fin base.states → Bool
  move : ∀ D : ℕ, Fin base.states → base.View D → (ℕ → Bool) →
    Fin base.states × base.Mem D × AgentAct (Fin D)

namespace GraphRandomizedSubroundProgram

/-- A #777 randomized program as a subround program: no subround, the move reads bit `0`. -/
def ofRandomized (r : GraphRandomizedProgram) : GraphRandomizedSubroundProgram where
  base := r
  talk := fun _ _ s x _ _ => (s, x)
  done := fun _ _ => true
  move := fun D s v w => r.compute D s v (w 0)

theorem ofRandomized_move (r : GraphRandomizedProgram) (D : ℕ) (s : Fin r.states)
    (v : r.View D) (w : ℕ → Bool) : (ofRandomized r).move D s v w = r.compute D s v (w 0) := rfl

end GraphRandomizedSubroundProgram

open GraphRandomizedSubroundProgram

/-! ## D4. Port access -/

/-- A robot record: node, state, light, entry port, and whether it is still active. -/
structure Robot (S M : Type) (n D : ℕ) where
  node : Fin n
  state : S
  light : M
  entry : Option (Fin D)
  active : Bool

/-- An oblivious port-access adversary: in round `t`, robot `a` at node `v` sees the ports
`acc t a v`. -/
abbrev Access (ι : Type) (n D : ℕ) : Type := ℕ → ι → Fin n → Finset (Fin D)

/-- The valid ports of the node `v`. -/
def validPorts {n D : ℕ} (G : PortGraph (Fin n) D) (v : Fin n) : Finset (Fin D) :=
  Finset.univ.filter (fun q : Fin D => q.val < G.degree v)

/-- The access adversary is admitted at allowance `b`: valid ports only, `min (deg v) (2^b)` of
them ([Molla2019Randomness] §2 p.6 and fn. 5). -/
def AccessOk {ι : Type} {n D : ℕ} (G : PortGraph (Fin n) D) (acc : Access ι n D) (b : ℕ) :
    Prop :=
  ∀ t a v, acc t a v ⊆ validPorts G v ∧ (acc t a v).card = min (G.degree v) (2 ^ b)

/-- Full access: every valid port. -/
def fullAccess {ι : Type} {n D : ℕ} (G : PortGraph (Fin n) D) : Access ι n D :=
  fun _ _ v => validPorts G v

/-- Prefix access: the first `min (deg v) (2^b)` ports. -/
def prefixAccess {ι : Type} {n D : ℕ} (G : PortGraph (Fin n) D) (b : ℕ) : Access ι n D :=
  fun _ _ v => Finset.univ.filter (fun q : Fin D => q.val < min (G.degree v) (2 ^ b))

/-- The rank of a port among the accessible ports below it. -/
def rank {D : ℕ} (A : Finset (Fin D)) (q : Fin D) : ℕ := (A.filter (· < q)).card

/-- The accessible port of rank `i` (if any). -/
def portOf {D : ℕ} (A : Finset (Fin D)) (i : Fin D) : Option (Fin D) :=
  if h : ∃ q ∈ A, rank A q = i.val then some (Classical.choose h) else none

/-- The entry port as the robot sees it: its rank, when it is accessible. -/
def rankedEntry {D : ℕ} (A : Finset (Fin D)) : Option (Fin D) → Option (Fin D)
  | none => none
  | some q => if q ∈ A then (if h : rank A q < D then some ⟨rank A q, h⟩ else none) else none

theorem card_validPorts {n D : ℕ} (G : PortGraph (Fin n) D) (v : Fin n) :
    (validPorts G v).card = G.degree v := by
  unfold validPorts
  rw [Fin.card_filter_val_lt]
  exact min_eq_right (G.degree_le v)

theorem fullAccess_ok {ι : Type} {n D : ℕ} (G : PortGraph (Fin n) D) (b : ℕ)
    (hdeg : ∀ v, G.degree v ≤ 2 ^ b) : AccessOk G (fullAccess (ι := ι) G) b :=
  fun _ _ v => ⟨subset_refl _, by
    rw [fullAccess, card_validPorts, min_eq_left (hdeg v)]⟩

theorem prefixAccess_ok {ι : Type} {n D : ℕ} (G : PortGraph (Fin n) D) (b : ℕ) :
    AccessOk G (prefixAccess (ι := ι) G b) b := by
  intro t a v
  refine ⟨?_, ?_⟩
  · intro q hq
    simp only [prefixAccess, validPorts, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
    omega
  · unfold prefixAccess
    rw [Fin.card_filter_val_lt]
    have := G.degree_le v
    omega

theorem portOf_mem {D : ℕ} {A : Finset (Fin D)} {i q : Fin D} (h : portOf A i = some q) :
    q ∈ A := by
  unfold portOf at h
  split_ifs at h with hex
  cases h
  exact (Classical.choose_spec hex).1

theorem rank_validPorts {n D : ℕ} (G : PortGraph (Fin n) D) (v : Fin n) (q : Fin D)
    (hq : q.val < G.degree v) : rank (validPorts G v) q = q.val := by
  unfold rank validPorts
  have h : (Finset.univ.filter (fun r : Fin D => r.val < G.degree v)).filter (· < q) =
      Finset.Iio q := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio]
    constructor
    · exact fun h => h.2
    · intro h
      exact ⟨lt_trans (show r.val < q.val from h) hq, h⟩
  rw [h, Fin.card_Iio]

theorem portOf_validPorts {n D : ℕ} (G : PortGraph (Fin n) D) (v : Fin n) (i : Fin D)
    (hi : i.val < G.degree v) : portOf (validPorts G v) i = some i := by
  have hex : ∃ q ∈ validPorts G v, rank (validPorts G v) q = i.val :=
    ⟨i, by simp [validPorts, hi], rank_validPorts G v i hi⟩
  unfold portOf
  rw [dite_eq_left hex]
  obtain ⟨hm, hr⟩ := Classical.choose_spec hex
  have hm' : (Classical.choose hex).val < G.degree v := by
    simpa [validPorts] using hm
  rw [rank_validPorts G v _ hm'] at hr
  exact congrArg some (Fin.ext hr)

/-- **Full access is the identity renumbering**: with every valid port accessible, the ranked
entry port is the entry port and the port of rank `i` is `i`. -/
theorem fullAccess_eq {n D : ℕ} (G : PortGraph (Fin n) D) (v : Fin n) (q : Fin D)
    (hq : q.val < G.degree v) :
    rankedEntry (validPorts G v) (some q) = some q ∧ portOf (validPorts G v) q = some q := by
  refine ⟨?_, portOf_validPorts G v q hq⟩
  have hm : q ∈ validPorts G v := by simp [validPorts, hq]
  simp only [rankedEntry, ite_eq_left hm, rank_validPorts G v q hq, dite_eq_left q.isLt]

/-! ## Local exchange among the active robots -/

section Local

variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ} {M : Type}

/-- The lights of the **active** robots other than `a` at `a`'s node. -/
def activeCoLights (pos : ι → Fin n) (act : ι → Bool) (L : ι → M) (a : ι) : Multiset M :=
  (Finset.univ.filter fun b => b ≠ a ∧ act b = true ∧ pos b = pos a).val.map L

/-- The number of active robots at `a`'s node. -/
def activeCount (pos : ι → Fin n) (act : ι → Bool) (a : ι) : ℕ :=
  (Finset.univ.filter fun b => act b = true ∧ pos b = pos a).card

/-- With every robot active, the exchange is `Subrounds.coLights` (#779). -/
theorem activeCoLights_allActive (pos : ι → Fin n) (L : ι → M) (a : ι) :
    activeCoLights pos (fun _ => true) L a = Subrounds.coLights pos L a := by
  simp [activeCoLights, Subrounds.coLights]

/-- **Terminated robots are silent** ([Das2021MemoryOptimal] §3.2 p.4): the lights a robot reads
do not depend on the node or light of an inactive robot. -/
theorem terminated_silent (pos pos' : ι → Fin n) (act : ι → Bool) (L L' : ι → M) (a : ι)
    (ha : pos a = pos' a) (h : ∀ b, act b = true → pos b = pos' b ∧ L b = L' b) :
    activeCoLights pos act L a = activeCoLights pos' act L' a := by
  unfold activeCoLights
  have hf : (Finset.univ.filter fun b => b ≠ a ∧ act b = true ∧ pos b = pos a) =
      (Finset.univ.filter fun b => b ≠ a ∧ act b = true ∧ pos' b = pos' a) := by
    ext b
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h1, h2, by rw [← (h b h2).1, ← ha]; exact h3⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h1, h2, by rw [(h b h2).1, ha]; exact h3⟩
  rw [hf]
  apply Multiset.map_congr rfl
  intro b hb
  simp only [Finset.mem_val, Finset.mem_filter] at hb
  exact (h b hb.2.2.1).2

omit [DecidableEq ι] in
/-- **Terminated robots are invisible** in the count of the robots at a node. -/
theorem terminated_uncounted (pos pos' : ι → Fin n) (act : ι → Bool) (a : ι)
    (ha : pos a = pos' a) (h : ∀ b, act b = true → pos b = pos' b) :
    activeCount pos act a = activeCount pos' act a := by
  unfold activeCount
  congr 1
  ext b
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨h2, h3⟩
    exact ⟨h2, by rw [← h b h2, ← ha]; exact h3⟩
  · rintro ⟨h2, h3⟩
    exact ⟨h2, by rw [h b h2, ha]; exact h3⟩

/-- In a configuration where every robot has the same record, the exchange does not depend on
the robot. -/
theorem activeCoLights_const (v : Fin n) (c : Bool) (m : M) (a : ι) :
    activeCoLights (fun _ => v) (fun _ => c) (fun _ => m) a =
      if c then Multiset.replicate (Fintype.card ι - 1) m else 0 := by
  unfold activeCoLights
  rw [Multiset.map_const']
  cases c
  · simp
  · simp [Finset.filter_ne']

theorem activeCoLights_two (pos : Fin 2 → Fin n) (hpos : pos 0 = pos 1) (L : Fin 2 → M) :
    activeCoLights pos (fun _ => true) L 0 = {L 1} ∧
      activeCoLights pos (fun _ => true) L 1 = {L 0} := by
  have h0 : (Finset.univ.filter fun b : Fin 2 => b ≠ 0 ∧ True ∧ pos b = pos 0) = {1} := by
    ext b; fin_cases b <;> simp [hpos]
  have h1 : (Finset.univ.filter fun b : Fin 2 => b ≠ 1 ∧ True ∧ pos b = pos 1) = {0} := by
    ext b; fin_cases b <;> simp [hpos]
  refine ⟨?_, ?_⟩
  · simp only [activeCoLights]
    rw [h0]; rfl
  · simp only [activeCoLights]
    rw [h1]; rfl

end Local

/-! ## D3, D5. The synchronous round -/

/-- The robot records of a program. -/
abbrev RobotOf (p : GraphRandomizedSubroundProgram) (n D : ℕ) : Type :=
  Robot (Fin p.base.states) (p.base.Mem D) n D

/-- A configuration: one record per robot. -/
abbrev Conf (p : GraphRandomizedSubroundProgram) (ι : Type) (n D : ℕ) : Type :=
  ι → RobotOf p n D

/-- One action applied to a robot record: stay, leave by the accessible port of the given rank
(no move when there is none), or terminate (frozen for good). -/
def applyAct {S M : Type} {n D : ℕ} (G : PortGraph (Fin n) D) (A : Finset (Fin D))
    (r : Robot S M n D) (s : S) (l : M) : AgentAct (Fin D) → Robot S M n D
  | .stay => { r with state := s, light := l }
  | .leave i =>
    match portOf A i with
    | some q => { r with node := G.nbr r.node q, entry := some (G.rev r.node q), state := s,
                         light := l }
    | none => { r with state := s, light := l }
  | .terminate => { r with state := s, light := l, active := false }

/-- `applyAct` on a triple (state, light, action). -/
def applyOut {S M : Type} {n D : ℕ} (G : PortGraph (Fin n) D) (A : Finset (Fin D))
    (r : Robot S M n D) (o : S × M × AgentAct (Fin D)) : Robot S M n D :=
  applyAct G A r o.1 o.2.1 o.2.2

theorem applyAct_node {S M : Type} {n D : ℕ} (G : PortGraph (Fin n) D) (A : Finset (Fin D))
    (r : Robot S M n D) (s : S) (l : M) (act : AgentAct (Fin D)) :
    (applyAct G A r s l act).node = r.node ∨
      ∃ q ∈ A, (applyAct G A r s l act).node = G.nbr r.node q := by
  cases act with
  | stay => exact Or.inl rfl
  | terminate => exact Or.inl rfl
  | leave i =>
    simp only [applyAct]
    cases h : portOf A i with
    | none => exact Or.inl rfl
    | some q => exact Or.inr ⟨q, portOf_mem h, rfl⟩

theorem applyAct_node_noLeave {S M : Type} {n D : ℕ} (G : PortGraph (Fin n) D)
    (A : Finset (Fin D)) (r : Robot S M n D) (s : S) (l : M) (act : AgentAct (Fin D))
    (h : ∀ i, act ≠ .leave i) : (applyAct G A r s l act).node = r.node := by
  cases act with
  | stay => rfl
  | terminate => rfl
  | leave i => exact absurd rfl (h i)

section Exec

variable (p : GraphRandomizedSubroundProgram) {ι : Type} [Fintype ι] [DecidableEq ι] {n D : ℕ}

/-- **One communication subround** ([Das2021MemoryOptimal] §2 p.3, [Molla2019Randomness] §3
p.7): every active robot runs `talk` on its state, its light, the lights of the co-located active
robots and its private stream; terminated robots keep their record; nobody moves. -/
def subStep (j : ℕ) (c : Conf p ι n D) (w : ι → ℕ → Bool)
    (x : ι → Fin p.base.states × p.base.Mem D) : ι → Fin p.base.states × p.base.Mem D :=
  fun a => if (c a).active then
      p.talk D j (x a).1 (x a).2
        (activeCoLights (fun b => (c b).node) (fun b => (c b).active) (fun b => (x b).2) a) (w a)
    else x a

/-- The (state, light) of every robot after `j` subrounds. -/
def phase (c : Conf p ι n D) (w : ι → ℕ → Bool) : ℕ → ι → Fin p.base.states × p.base.Mem D
  | 0 => fun a => ((c a).state, (c a).light)
  | j + 1 => subStep p j c w (phase c w j)

/-- After `j` subrounds every active robot is `done`. -/
def PhaseDone (c : Conf p ι n D) (w : ι → ℕ → Bool) (j : ℕ) : Prop :=
  ∀ a, (c a).active = true → p.done D (phase p c w j a).1 = true

/-- The round **stalls**: the subround phase never ends (counted as failure). -/
def Stalls (c : Conf p ι n D) (w : ι → ℕ → Bool) : Prop := ¬ ∃ j, PhaseDone p c w j

open Classical in
/-- The first subround after which every active robot is `done`. -/
def firstDone (c : Conf p ι n D) (w : ι → ℕ → Bool) (h : ∃ j, PhaseDone p c w j) : ℕ :=
  Nat.find h

theorem firstDone_spec (c : Conf p ι n D) (w : ι → ℕ → Bool) (h : ∃ j, PhaseDone p c w j) :
    PhaseDone p c w (firstDone p c w h) := by
  classical
  exact Nat.find_spec h

theorem firstDone_min (c : Conf p ι n D) (w : ι → ℕ → Bool) (h : ∃ j, PhaseDone p c w j)
    {j : ℕ} (hj : j < firstDone p c w h) : ¬ PhaseDone p c w j := by
  classical
  exact Nat.find_min h hj

theorem firstDone_eq_zero (c : Conf p ι n D) (w : ι → ℕ → Bool) (h : ∃ j, PhaseDone p c w j)
    (h0 : PhaseDone p c w 0) : firstDone p c w h = 0 := by
  classical
  exact Nat.le_zero.mp (Nat.find_min' h h0)

/-- **The view** (D5): the ranked entry port (when accessible), the number of accessible ports,
the robot's own light, the lights of the co-located **active** robots, no whiteboard, the number of
co-located active robots, no node label; `arrival := id` carries no information. -/
def view (A : Finset (Fin D)) (c : Conf p ι n D) (x : ι → Fin p.base.states × p.base.Mem D)
    (a : ι) : p.base.View D where
  entry := rankedEntry A (c a).entry
  degree := A.card
  arrival := id
  own := (x a).2
  others := activeCoLights (fun b => (c b).node) (fun b => (c b).active) (fun b => (x b).2) a
  board := 0
  extra := activeCount (fun b => (c b).node) (fun b => (c b).active) a
  node := none

/-- The *Look/Compute/Move* of robot `a` after the subround phase `x`. -/
def moveRobot (G : PortGraph (Fin n) D) (acc : Access ι n D) (ω : Bits ι) (t : ℕ)
    (c : Conf p ι n D) (x : ι → Fin p.base.states × p.base.Mem D) (a : ι) : RobotOf p n D :=
  if (c a).active then
    applyOut G (acc t a (c a).node) (c a)
      (p.move D (x a).1 (view p (acc t a (c a).node) c x a) (stream ω t a))
  else c a

open Classical in
/-- **One synchronous round** (D3): the subround phase, then one move of every active robot; a
round whose phase never ends stalls (nobody moves). -/
def step (G : PortGraph (Fin n) D) (acc : Access ι n D) (ω : Bits ι) (t : ℕ)
    (c : Conf p ι n D) : Conf p ι n D :=
  if h : ∃ j, PhaseDone p c (stream ω t) j then
    moveRobot p G acc ω t c (phase p c (stream ω t) (firstDone p c (stream ω t) h))
  else c

/-- The rooted start: every robot at the root, initial state and light, no entry port, active. -/
def start (root : Fin n) : Conf p ι n D := fun _ =>
  { node := root, state := p.base.init, light := p.base.initLight D, entry := none,
    active := true }

/-- The run for the coins `ω`. -/
def traj (G : PortGraph (Fin n) D) (acc : Access ι n D) (root : Fin n) (ω : Bits ι) :
    ℕ → Conf p ι n D
  | 0 => start p root
  | t + 1 => step p G acc ω t (traj G acc root ω t)

/-- Round `t` of the run stalls. -/
def stalled (G : PortGraph (Fin n) D) (acc : Access ι n D) (root : Fin n) (ω : Bits ι)
    (t : ℕ) : Prop :=
  Stalls p (traj p G acc root ω t) (stream ω t)

theorem step_of_done (G : PortGraph (Fin n) D) (acc : Access ι n D) (ω : Bits ι) (t : ℕ)
    (c : Conf p ι n D) (h : ∃ j, PhaseDone p c (stream ω t) j) :
    step p G acc ω t c =
      moveRobot p G acc ω t c (phase p c (stream ω t) (firstDone p c (stream ω t) h)) := by
  classical
  unfold step
  exact dite_eq_left h

theorem step_of_stalls (G : PortGraph (Fin n) D) (acc : Access ι n D) (ω : Bits ι) (t : ℕ)
    (c : Conf p ι n D) (h : Stalls p c (stream ω t)) : step p G acc ω t c = c := by
  classical
  unfold step
  exact dite_eq_right h

theorem traj_succ (G : PortGraph (Fin n) D) (acc : Access ι n D) (root : Fin n) (ω : Bits ι)
    (t : ℕ) : traj p G acc root ω (t + 1) = step p G acc ω t (traj p G acc root ω t) := rfl

/-- An inactive robot is not changed by a round. -/
theorem step_inactive (G : PortGraph (Fin n) D) (acc : Access ι n D) (ω : Bits ι) (t : ℕ)
    (c : Conf p ι n D) (a : ι) (h : (c a).active = false) : step p G acc ω t c a = c a := by
  by_cases hd : ∃ j, PhaseDone p c (stream ω t) j
  · rw [step_of_done p G acc ω t c hd]
    simp [moveRobot, h]
  · rw [step_of_stalls p G acc ω t c hd]

/-- **Terminated robots are frozen**: a robot that has terminated keeps its record. -/
theorem terminated_frozen (G : PortGraph (Fin n) D) (acc : Access ι n D) (root : Fin n)
    (ω : Bits ι) (t : ℕ) (a : ι) (h : (traj p G acc root ω t a).active = false) :
    traj p G acc root ω (t + 1) a = traj p G acc root ω t a :=
  step_inactive p G acc ω t _ a h

/-- Terminated robots are frozen for good. -/
theorem terminated_forever (G : PortGraph (Fin n) D) (acc : Access ι n D) (root : Fin n)
    (ω : Bits ι) (t : ℕ) (a : ι) (h : (traj p G acc root ω t a).active = false) (s : ℕ) :
    traj p G acc root ω (t + s) a = traj p G acc root ω t a := by
  induction s with
  | zero => rfl
  | succ s ih =>
    rw [← Nat.add_assoc, terminated_frozen p G acc root ω (t + s) a (by rw [ih]; exact h), ih]

/-- A robot moves only along an accessible port. -/
theorem step_node (G : PortGraph (Fin n) D) (acc : Access ι n D) (ω : Bits ι) (t : ℕ)
    (c : Conf p ι n D) (a : ι) :
    (step p G acc ω t c a).node = (c a).node ∨
      ∃ q ∈ acc t a (c a).node, (step p G acc ω t c a).node = G.nbr (c a).node q := by
  by_cases hd : ∃ j, PhaseDone p c (stream ω t) j
  · rw [step_of_done p G acc ω t c hd]
    simp only [moveRobot]
    split_ifs
    · exact applyAct_node G _ _ _ _ _
    · exact Or.inl rfl
  · rw [step_of_stalls p G acc ω t c hd]
    exact Or.inl rfl

/-- **Closed regions trap the robots**: if the root lies in `C` and every accessible port of a
node of `C` leads into `C`, every robot stays in `C` for every coin outcome. -/
theorem traj_closed (G : PortGraph (Fin n) D) (acc : Access ι n D) (root : Fin n) (ω : Bits ι)
    (C : Set (Fin n)) (hroot : root ∈ C)
    (hC : ∀ t a v q, v ∈ C → q ∈ acc t a v → G.nbr v q ∈ C) :
    ∀ t a, (traj p G acc root ω t a).node ∈ C := by
  intro t
  induction t with
  | zero => intro a; exact hroot
  | succ t ih =>
    intro a
    rw [traj_succ]
    rcases step_node p G acc ω t (traj p G acc root ω t) a with h | ⟨q, hq, h⟩
    · rw [h]; exact ih a
    · rw [h]; exact hC t a _ q (ih a) hq

/-- A program that never leaves keeps every robot at its node. -/
theorem step_node_noLeave (G : PortGraph (Fin n) D) (acc : Access ι n D) (ω : Bits ι) (t : ℕ)
    (c : Conf p ι n D) (a : ι) (hp : ∀ D s v w i, (p.move D s v w).2.2 ≠ .leave i) :
    (step p G acc ω t c a).node = (c a).node := by
  by_cases hd : ∃ j, PhaseDone p c (stream ω t) j
  · rw [step_of_done p G acc ω t c hd]
    simp only [moveRobot]
    split_ifs
    · exact applyAct_node_noLeave G _ _ _ _ _ (hp _ _ _ _)
    · rfl
  · rw [step_of_stalls p G acc ω t c hd]

/-- A `talk` that changes nothing leaves the subround phase at its start. -/
theorem phase_of_idle (htalk : ∀ D j s x o w, p.talk D j s x o w = (s, x))
    (c : Conf p ι n D) (w : ι → ℕ → Bool) (j : ℕ) : phase p c w j = phase p c w 0 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    show subStep p j c w (phase p c w j) = _
    rw [ih]
    funext a
    simp only [subStep, htalk]
    split_ifs <;> rfl

/-- **Recovery of #779**: with every robot active and a `talk` that reads neither the subround
index nor the coins, a subround is `Subrounds.subround`. -/
theorem subStep_coinBlind (j : ℕ) (c : Conf p ι n D) (w : ι → ℕ → Bool)
    (hact : ∀ a, (c a).active = true)
    (tk : Fin p.base.states → p.base.Mem D → Multiset (p.base.Mem D) →
      Fin p.base.states × p.base.Mem D)
    (htalk : ∀ s x o w, p.talk D j s x o w = tk s x o) :
    subStep p j c w = Subrounds.subround (fun b => (c b).node) tk := by
  funext x a
  have hA : (fun b => (c b).active) = fun _ => true := funext hact
  simp only [subStep, hact a, ite_true, htalk, Subrounds.subround, hA, activeCoLights_allActive]

/-- **Recovery of #777, one round at a time**: a #777 program run as a subround program does no
subround, and its move is its *Compute* with bit `0` of its private stream. -/
theorem ofRandomized_step (r : GraphRandomizedProgram) (G : PortGraph (Fin n) D)
    (acc : Access ι n D) (ω : Bits ι) (t : ℕ) (c : Conf (ofRandomized r) ι n D) :
    step (ofRandomized r) G acc ω t c = fun a =>
      if (c a).active then
        applyOut G (acc t a (c a).node) (c a)
          (r.compute D (c a).state
            (view (ofRandomized r) (acc t a (c a).node) c
              (phase (ofRandomized r) c (stream ω t) 0) a) (ω (t, a, 0)))
      else c a := by
  have h0 : PhaseDone (ofRandomized r) c (stream ω t) 0 := fun _ _ => rfl
  rw [step_of_done _ G acc ω t c ⟨0, h0⟩, firstDone_eq_zero _ c _ _ h0]
  rfl

end Exec

/-! ## D6. Worlds, goals and probability-one semantics -/

/-- A step along a valid port. -/
def PortStep {n D : ℕ} (G : PortGraph (Fin n) D) (u v : Fin n) : Prop :=
  ∃ q : Fin D, q.val < G.degree u ∧ G.nbr u q = v

/-- The port graph is connected. -/
def PortConnected {n D : ℕ} (G : PortGraph (Fin n) D) : Prop :=
  ∀ u v, Relation.ReflTransGen (PortStep G) u v

theorem portStep_symm {n D : ℕ} (G : PortGraph (Fin n) D) {u v : Fin n} (h : PortStep G u v) :
    PortStep G v u := by
  obtain ⟨q, hq, rfl⟩ := h
  exact ⟨G.rev u q, G.rev_valid u q hq, G.rev_spec u q hq⟩

theorem reach_symm {n D : ℕ} (G : PortGraph (Fin n) D) {u v : Fin n}
    (h : Relation.ReflTransGen (PortStep G) u v) : Relation.ReflTransGen (PortStep G) v u := by
  induction h with
  | refl => exact .refl
  | tail _ hbc ih => exact Relation.ReflTransGen.head (portStep_symm G hbc) ih

/-- A connected graph: every node reaches one node. -/
theorem portConnected_of_reach {n D : ℕ} (G : PortGraph (Fin n) D) (z : Fin n)
    (h : ∀ v, Relation.ReflTransGen (PortStep G) v z) : PortConnected G :=
  fun u v => (h u).trans (reach_symm G (h v))

/-- A **world**: a finite static undirected port graph (`rev`), the root and the number `k` of
robots. -/
structure World where
  n : ℕ
  D : ℕ
  k : ℕ
  G : PortGraph (Fin n) D
  root : Fin n

/-- An admitted world of dispersion: connected, and `k ≤ n`. -/
def World.Admitted (w : World) : Prop := PortConnected w.G ∧ w.k ≤ w.n

/-- The robots sit at pairwise distinct nodes. -/
def DispersedAt {S M : Type} {n D : ℕ} {ι : Type} (c : ι → Robot S M n D) : Prop :=
  Function.Injective fun a => (c a).node

/-- At most `⌈k/n⌉` robots per node. -/
def BalancedAt {S M : Type} {n D : ℕ} {ι : Type} [Fintype ι] (c : ι → Robot S M n D) : Prop :=
  ∀ v : Fin n, (Finset.univ.filter fun a => (c a).node = v).card ≤ (Fintype.card ι + n - 1) / n

/-- Success by round `T`: every robot terminated, dispersed, and no round before `T` stalled. -/
def SucceedsBy (p : GraphRandomizedSubroundProgram) (w : World)
    (acc : Access (Fin w.k) w.n w.D) (ω : Bits (Fin w.k)) (T : ℕ) : Prop :=
  (∀ a, (traj p w.G acc w.root ω T a).active = false) ∧
    DispersedAt (traj p w.G acc w.root ω T) ∧ ∀ t < T, ¬ stalled p w.G acc w.root ω t

/-- **Solves with probability one** (terminating): on every world of `W` and every admitted access
adversary, the coins of failure form a null set (outer measure). -/
def SolvesAS (p : GraphRandomizedSubroundProgram) (b : ℕ) (W : Set World) : Prop :=
  ∀ w ∈ W, ∀ acc : Access (Fin w.k) w.n w.D, AccessOk w.G acc b →
    bitLaw (Fin w.k) {ω | ¬ ∃ T, SucceedsBy p w acc ω T} = 0

/-- **Time `f` with high probability**: failure to finish by round `f w` has probability at most
`n^(-c)`. -/
def TimeWhp (p : GraphRandomizedSubroundProgram) (b : ℕ) (W : Set World) (f : World → ℕ)
    (c : ℝ) : Prop :=
  ∀ w ∈ W, ∀ acc : Access (Fin w.k) w.n w.D, AccessOk w.G acc b →
    bitLaw (Fin w.k) {ω | ¬ ∃ T ≤ f w, SucceedsBy p w acc ω T} ≤ (w.n : ℝ≥0∞) ^ (-c)

/-- **Stabilises with probability one** (non-terminating): no round stalls and from some round
on the configuration is balanced. -/
def StableAS (p : GraphRandomizedSubroundProgram) (b : ℕ) (W : Set World) : Prop :=
  ∀ w ∈ W, ∀ acc : Access (Fin w.k) w.n w.D, AccessOk w.G acc b →
    bitLaw (Fin w.k) {ω | ¬ ((∀ t, ¬ stalled p w.G acc w.root ω t) ∧
      ∃ T, ∀ t ≥ T, BalancedAt (traj p w.G acc w.root ω t))} = 0

/-! ## Sanity facts -/

/-! ### S1. An admitted rooted world -/

/-- The two-node path (#777) with two robots rooted at node `0`. -/
def pathTwoWorld : World where
  n := 2
  D := 1
  k := 2
  G := pathTwo
  root := 0

theorem pathTwo_connected : PortConnected pathTwo := by
  apply portConnected_of_reach pathTwo 0
  intro v
  fin_cases v
  · exact .refl
  · exact .single ⟨0, by decide, by decide⟩

/-- **S1**: the two-node path is an admitted world, with full access at allowance `b = 0`. -/
theorem rootedWorld_admitted :
    pathTwoWorld.Admitted ∧ AccessOk pathTwo (fullAccess (ι := Fin 2) pathTwo) 0 :=
  ⟨⟨pathTwo_connected, le_rfl⟩, fullAccess_ok pathTwo 0 (fun _ => le_rfl)⟩

/-- On the two-node path every admitted access adversary shows the one port. -/
theorem pathTwo_access {ι : Type} {acc : Access ι 2 1} {b : ℕ} (h : AccessOk pathTwo acc b)
    (t : ℕ) (a : ι) (v : Fin 2) : acc t a v = validPorts pathTwo v := by
  have h1 : (acc t a v).card = Fintype.card (Fin 1) := by
    rw [(h t a v).2]
    show min 1 (2 ^ b) = 1
    exact min_eq_left Nat.one_le_two_pow
  have h2 : (validPorts pathTwo v).card = Fintype.card (Fin 1) := card_validPorts pathTwo v
  rw [Finset.eq_univ_of_card _ h1, Finset.eq_univ_of_card _ h2]

/-! ### S3. Two-robot failures -/

/-- The always-stay program. -/
def stayProg : GraphRandomizedSubroundProgram where
  base := coinWalk
  talk := fun _ _ s x _ _ => (s, x)
  done := fun _ _ => true
  move := fun _ s v _ => (s, v.own, AgentAct.stay)

/-- **S3**: the always-stay program never disperses two rooted robots, for every coin outcome. -/
theorem stay_fails {n D : ℕ} (G : PortGraph (Fin n) D) (acc : Access (Fin 2) n D)
    (root : Fin n) (ω : Bits (Fin 2)) (T : ℕ) : ¬ DispersedAt (traj stayProg G acc root ω T) := by
  have hnode : ∀ t a, (traj stayProg G acc root ω t a).node = root := by
    intro t
    induction t with
    | zero => intro a; rfl
    | succ t ih =>
      intro a
      rw [traj_succ, step_node_noLeave stayProg G acc ω t _ a (fun _ _ _ _ _ h => by cases h)]
      exact ih a
  intro hinj
  have := @hinj 0 1 (by simp only [hnode])
  exact absurd this (by decide)

/-- With every robot in the same record, a coin-blind move and an idle talk keep every robot in
the same record. -/
theorem step_const (p : GraphRandomizedSubroundProgram) {ι : Type} [Fintype ι] [DecidableEq ι]
    {n D : ℕ} (htalk : ∀ D j s x o w, p.talk D j s x o w = (s, x))
    (hmove : ∀ D s v w w', p.move D s v w = p.move D s v w')
    (G : PortGraph (Fin n) D) (acc : Access ι n D) (ω : Bits ι) (t : ℕ)
    (hacc : ∀ a a', acc t a = acc t a') (r : RobotOf p n D) (a a' : ι) :
    step p G acc ω t (fun _ => r) a = step p G acc ω t (fun _ => r) a' := by
  have hview : ∀ (A : Finset (Fin D)) (b b' : ι),
      view p A (fun _ => r) (fun _ => (r.state, r.light)) b =
        view p A (fun _ => r) (fun _ => (r.state, r.light)) b' := by
    intro A b b'
    simp only [view, activeCoLights_const, activeCount]
  by_cases hd : ∃ j, PhaseDone p (fun _ => r) (stream ω t) j
  · rw [step_of_done p G acc ω t _ hd, phase_of_idle p htalk]
    simp only [moveRobot]
    show (if r.active = true then applyOut G (acc t a r.node) r (p.move D r.state
        (view p (acc t a r.node) (fun _ => r) (fun _ => (r.state, r.light)) a) (stream ω t a))
        else r) = (if r.active = true then applyOut G (acc t a' r.node) r (p.move D r.state
        (view p (acc t a' r.node) (fun _ => r) (fun _ => (r.state, r.light)) a') (stream ω t a'))
        else r)
    rw [hacc a a', hview _ a a', hmove D _ _ (stream ω t a) (stream ω t a')]
  · rw [step_of_stalls p G acc ω t _ hd]

/-- **S3'**: every program with an idle talk and a coin-blind move fails on the two-node path
with two rooted robots, for every admitted access adversary and every coin outcome. -/
theorem coinBlind_noTalk_fails (p : GraphRandomizedSubroundProgram)
    (htalk : ∀ D j s x o w, p.talk D j s x o w = (s, x))
    (hmove : ∀ D s v w w', p.move D s v w = p.move D s v w') {b : ℕ}
    (acc : Access (Fin 2) 2 1) (hacc : AccessOk pathTwo acc b) (ω : Bits (Fin 2)) (T : ℕ) :
    ¬ DispersedAt (traj p pathTwo acc 0 ω T) := by
  have hsym : ∀ t, traj p pathTwo acc 0 ω t = fun _ => traj p pathTwo acc 0 ω t 0 := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih =>
      funext a
      rw [traj_succ, ih]
      exact step_const p htalk hmove pathTwo acc ω t
        (fun a a' => funext fun v => by rw [pathTwo_access hacc, pathTwo_access hacc]) _ a 0
  intro hinj
  have := @hinj 0 1 (by rw [hsym T])
  exact absurd this (by decide)

/-- The #777 coin-blind programs (the deterministic reading) fail on the two-node path. -/
theorem ofRandomized_coinBlind_fails (r : GraphRandomizedProgram) (hr : r.CoinBlind) {b : ℕ}
    (acc : Access (Fin 2) 2 1) (hacc : AccessOk pathTwo acc b) (ω : Bits (Fin 2)) (T : ℕ) :
    ¬ DispersedAt (traj (ofRandomized r) pathTwo acc 0 ω T) :=
  coinBlind_noTalk_fails (ofRandomized r) (fun _ _ _ _ _ _ => rfl)
    (fun D s v w w' => hr.compute_eq D s v (w 0) (w' 0)) acc hacc ω T

/-! ### S2. A rooted solver with probability one -/

/-- A coin as a datum of the light. -/
def bitData (c : Bool) : Fin 2 := if c then 1 else 0

/-- Replace the datum of a light. -/
def setData {D : ℕ} (x : GraphAgentMem 2 D Unit) (d : Fin 2) : GraphAgentMem 2 D Unit :=
  { x with mem := { x.mem with data := d } }

@[simp] theorem bitData_true : bitData true = 1 := rfl
@[simp] theorem bitData_false : bitData false = 0 := rfl

@[simp] theorem setData_data {D : ℕ} (x : GraphAgentMem 2 D Unit) (d : Fin 2) :
    (setData x d).mem.data = d := rfl

/-- The base of the two-robot local leader election: five states (`0` fresh, `1` published,
`2` stayer, `3` leaver, `4` moved), one bit of data. -/
def lle2Base : GraphRandomizedProgram where
  states := 5
  hstates := by norm_num
  dataStates := 2
  hdata := by norm_num
  init := 0
  initLight := fun _ => { mem := { entry := none, data := 0 }, label := none, reg := () }
  compute := fun _ s v _ => (s, v.own, AgentAct.stay)
  output := fun _ => ⟨fun _ _ => { bfs := none, mst := none, flag := none, count := none }⟩

open Classical in
/-- The subround of the election: a fresh robot publishes the coin of the subround; a published
robot that reads a different coin decides (heads stays, tails leaves), otherwise it publishes the
next coin; a decided robot is idle. -/
def lle2Talk (D : ℕ) (j : ℕ) (s : Fin 5) (x : GraphAgentMem 2 D Unit)
    (o : Multiset (GraphAgentMem 2 D Unit)) (w : ℕ → Bool) : Fin 5 × GraphAgentMem 2 D Unit :=
  if s.val = 0 then (1, setData x (bitData (w j)))
  else if s.val = 1 then
    (if ∃ y ∈ o, y.mem.data ≠ x.mem.data then (if x.mem.data = 1 then 2 else 3, x)
     else (1, setData x (bitData (w j))))
  else (s, x)

/-- The move: the stayer terminates; the leaver leaves by port `0`, then terminates. -/
def lle2Move (D : ℕ) (s : Fin 5) (v : GraphUniformView (GraphAgentMem 2 D Unit) (Fin D) ℕ ℕ)
    (_w : ℕ → Bool) : Fin 5 × GraphAgentMem 2 D Unit × AgentAct (Fin D) :=
  if s.val = 2 then (s, v.own, .terminate)
  else if s.val = 3 then (4, v.own, if h : 0 < D then .leave ⟨0, h⟩ else .stay)
  else if s.val = 4 then (s, v.own, .terminate)
  else (s, v.own, .stay)

/-- The two-robot rooted solver. -/
def lle2 : GraphRandomizedSubroundProgram where
  base := lle2Base
  talk := lle2Talk
  done := fun _ s => decide (2 ≤ s.val)
  move := lle2Move

/-- Two active co-located robots: a subround reads exactly the other robot's light. -/
theorem phase_succ_two (p : GraphRandomizedSubroundProgram) {n D : ℕ} (c : Conf p (Fin 2) n D)
    (w : Fin 2 → ℕ → Bool) (hact : ∀ a, (c a).active = true) (hpos : (c 0).node = (c 1).node)
    (j : ℕ) :
    phase p c w (j + 1) 0 = p.talk D j (phase p c w j 0).1 (phase p c w j 0).2
        {(phase p c w j 1).2} (w 0) ∧
      phase p c w (j + 1) 1 = p.talk D j (phase p c w j 1).1 (phase p c w j 1).2
        {(phase p c w j 0).2} (w 1) := by
  have hA : (fun b => (c b).active) = fun _ => true := funext hact
  have h2 := activeCoLights_two (fun b => (c b).node) hpos (fun b => (phase p c w j b).2)
  refine ⟨?_, ?_⟩
  · show subStep p j c w (phase p c w j) 0 = _
    simp only [subStep, hact 0, ite_true, hA, h2.1]
  · show subStep p j c w (phase p c w j) 1 = _
    simp only [subStep, hact 1, ite_true, hA, h2.2]

/-- The subround phase of `lle2` from the rooted start, in round `0`. -/
abbrev lle2Phase (ω : Bits (Fin 2)) : ℕ → Fin 2 → Fin 5 × GraphAgentMem 2 1 Unit :=
  phase lle2 (start lle2 (0 : Fin 2) : Conf lle2 (Fin 2) 2 1) (stream ω 0)

theorem lle2Phase_succ (ω : Bits (Fin 2)) (j : ℕ) :
    lle2Phase ω (j + 1) 0 = lle2Talk 1 j (lle2Phase ω j 0).1 (lle2Phase ω j 0).2
        {(lle2Phase ω j 1).2} (stream ω 0 0) ∧
      lle2Phase ω (j + 1) 1 = lle2Talk 1 j (lle2Phase ω j 1).1 (lle2Phase ω j 1).2
        {(lle2Phase ω j 0).2} (stream ω 0 1) :=
  phase_succ_two lle2 _ _ (fun _ => rfl) rfl j

/-- The election, subround by subround: either both robots published the coins of subround `j`,
or they have decided differently. -/
theorem lle2Phase_shape (ω : Bits (Fin 2)) (j : ℕ) :
    ((lle2Phase ω (j + 1) 0).1.val = 1 ∧ (lle2Phase ω (j + 1) 1).1.val = 1 ∧
      (lle2Phase ω (j + 1) 0).2.mem.data = bitData (ω (0, 0, j)) ∧
      (lle2Phase ω (j + 1) 1).2.mem.data = bitData (ω (0, 1, j))) ∨
    ((lle2Phase ω (j + 1) 0).1.val = 2 ∧ (lle2Phase ω (j + 1) 1).1.val = 3) ∨
    ((lle2Phase ω (j + 1) 0).1.val = 3 ∧ (lle2Phase ω (j + 1) 1).1.val = 2) := by
  induction j with
  | zero =>
    left
    obtain ⟨h0, h1⟩ := lle2Phase_succ ω 0
    rw [h0, h1]
    refine ⟨rfl, rfl, rfl, rfl⟩
  | succ j ih =>
    obtain ⟨h0, h1⟩ := lle2Phase_succ ω (j + 1)
    rw [h0, h1]
    rcases ih with ⟨s0, s1, d0, d1⟩ | ⟨s0, s1⟩ | ⟨s0, s1⟩
    · simp only [lle2Talk, s0, s1, d0, d1, Multiset.mem_singleton, exists_eq_left]
      cases hb0 : ω (0, 0, j) <;> cases hb1 : ω (0, 1, j) <;>
        simp [stream]
    · have e0 : ¬ (lle2Phase ω (j + 1) 0).1.val = 0 := by omega
      have e0' : ¬ (lle2Phase ω (j + 1) 0).1.val = 1 := by omega
      have e1 : ¬ (lle2Phase ω (j + 1) 1).1.val = 0 := by omega
      have e1' : ¬ (lle2Phase ω (j + 1) 1).1.val = 1 := by omega
      simp only [lle2Talk, e0, e0', e1, e1', ite_false]
      exact Or.inr (Or.inl ⟨s0, s1⟩)
    · have e0 : ¬ (lle2Phase ω (j + 1) 0).1.val = 0 := by omega
      have e0' : ¬ (lle2Phase ω (j + 1) 0).1.val = 1 := by omega
      have e1 : ¬ (lle2Phase ω (j + 1) 1).1.val = 0 := by omega
      have e1' : ¬ (lle2Phase ω (j + 1) 1).1.val = 1 := by omega
      simp only [lle2Talk, e0, e0', e1, e1', ite_false]
      exact Or.inr (Or.inr ⟨s0, s1⟩)

/-- Different coins in some subround end the phase. -/
theorem lle2_phaseDone (ω : Bits (Fin 2)) (j : ℕ) (hj : ω (0, 0, j) ≠ ω (0, 1, j)) :
    ∃ i, PhaseDone lle2 (start lle2 (0 : Fin 2) : Conf lle2 (Fin 2) 2 1) (stream ω 0) i := by
  have hdone : ∀ i, ((lle2Phase ω i 0).1.val = 2 ∧ (lle2Phase ω i 1).1.val = 3 ∨
      (lle2Phase ω i 0).1.val = 3 ∧ (lle2Phase ω i 1).1.val = 2) →
      PhaseDone lle2 (start lle2 (0 : Fin 2) : Conf lle2 (Fin 2) 2 1) (stream ω 0) i := by
    intro i hi a _
    show decide (2 ≤ (lle2Phase ω i a).1.val) = true
    fin_cases a <;> simp <;> omega
  rcases lle2Phase_shape ω j with ⟨s0, s1, d0, d1⟩ | h | h
  · refine ⟨j + 2, hdone _ ?_⟩
    obtain ⟨h0, h1⟩ := lle2Phase_succ ω (j + 1)
    rw [h0, h1]
    simp only [lle2Talk, s0, s1, d0, d1, Multiset.mem_singleton, exists_eq_left]
    cases hb0 : ω (0, 0, j) <;> cases hb1 : ω (0, 1, j) <;> simp_all
  · exact ⟨j + 1, hdone _ (Or.inl h)⟩
  · exact ⟨j + 1, hdone _ (Or.inr h)⟩

/-- At the end of the phase the robots have decided differently. -/
theorem lle2_decided (ω : Bits (Fin 2)) (J : ℕ)
    (hJ : PhaseDone lle2 (start lle2 (0 : Fin 2) : Conf lle2 (Fin 2) 2 1) (stream ω 0) J) :
    ((lle2Phase ω J 0).1.val = 2 ∧ (lle2Phase ω J 1).1.val = 3) ∨
    ((lle2Phase ω J 0).1.val = 3 ∧ (lle2Phase ω J 1).1.val = 2) := by
  have hd : ∀ a, 2 ≤ (lle2Phase ω J a).1.val := fun a => by
    exact of_decide_eq_true (hJ a rfl)
  cases J with
  | zero => exact absurd (hd 0) (by show ¬ 2 ≤ 0; omega)
  | succ J =>
    rcases lle2Phase_shape ω J with ⟨s0, -, -, -⟩ | h | h
    · have := hd 0; omega
    · exact Or.inl h
    · exact Or.inr h

/-- The moves of the decided robots. -/
theorem lle2_move_two (A : Finset (Fin 1)) (r : RobotOf lle2 2 1) (s : Fin 5) (hs : s.val = 2)
    (v : GraphUniformView (GraphAgentMem 2 1 Unit) (Fin 1) ℕ ℕ) (w : ℕ → Bool) :
    (applyOut pathTwo A r (lle2Move 1 s v w)).node = r.node ∧
      (applyOut pathTwo A r (lle2Move 1 s v w)).active = false := by
  rw [lle2Move, ite_eq_left hs]
  exact ⟨rfl, rfl⟩

theorem lle2_move_three (A : Finset (Fin 1)) (hA : A = validPorts pathTwo 0)
    (r : RobotOf lle2 2 1) (hr : r.node = 0) (s : Fin 5) (hs : s.val = 3)
    (v : GraphUniformView (GraphAgentMem 2 1 Unit) (Fin 1) ℕ ℕ) (w : ℕ → Bool) :
    (applyOut pathTwo A r (lle2Move 1 s v w)).node = 1 ∧
      (applyOut pathTwo A r (lle2Move 1 s v w)).active = r.active ∧
      (applyOut pathTwo A r (lle2Move 1 s v w)).state.val = 4 := by
  have hp : portOf A (0 : Fin 1) = some 0 := by
    rw [hA]; exact portOf_validPorts pathTwo 0 _ (by decide)
  rw [lle2Move, ite_eq_right (by omega), ite_eq_left hs, dite_eq_left Nat.one_pos]
  simp [applyOut, applyAct, hp, hr, pathTwo]

theorem lle2_move_four (A : Finset (Fin 1)) (r : RobotOf lle2 2 1) (s : Fin 5) (hs : s.val = 4)
    (v : GraphUniformView (GraphAgentMem 2 1 Unit) (Fin 1) ℕ ℕ) (w : ℕ → Bool) :
    (applyOut pathTwo A r (lle2Move 1 s v w)).node = r.node ∧
      (applyOut pathTwo A r (lle2Move 1 s v w)).active = false := by
  rw [lle2Move, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left hs]
  exact ⟨rfl, rfl⟩

/-- With every active robot decided, the subround phase is idle. -/
theorem lle2_phase_high {ι : Type} [Fintype ι] [DecidableEq ι] {n D : ℕ} (c : Conf lle2 ι n D)
    (w : ι → ℕ → Bool) (hc : ∀ a, (c a).active = true → 2 ≤ (c a).state.val) (j : ℕ) :
    phase lle2 c w j = phase lle2 c w 0 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    show subStep lle2 j c w (phase lle2 c w j) = _
    rw [ih]
    funext a
    simp only [subStep]
    split_ifs with ha
    · have h2 := hc a ha
      have e0 : ¬ (c a).state.val = 0 := by omega
      have e1 : ¬ (c a).state.val = 1 := by omega
      simp only [lle2, lle2Talk, phase, e0, e1, ite_false]
      try rfl
    · rfl

/-- Round `0` of `lle2`: one robot terminates at the root, the other moves to node `1`. -/
theorem lle2_round0 {b : ℕ} (acc : Access (Fin 2) 2 1) (hacc : AccessOk pathTwo acc b)
    (ω : Bits (Fin 2)) (hex : ∃ i,
      PhaseDone lle2 (start lle2 (0 : Fin 2) : Conf lle2 (Fin 2) 2 1) (stream ω 0) i) :
    ∃ s l : Fin 2, s ≠ l ∧
      (traj lle2 pathTwo acc 0 ω 1 s).node = 0 ∧ (traj lle2 pathTwo acc 0 ω 1 s).active = false ∧
      (traj lle2 pathTwo acc 0 ω 1 l).node = 1 ∧ (traj lle2 pathTwo acc 0 ω 1 l).active = true ∧
      (traj lle2 pathTwo acc 0 ω 1 l).state.val = 4 := by
  have h1 : traj lle2 pathTwo acc 0 ω 1 = moveRobot lle2 pathTwo acc ω 0 (start lle2 0)
      (lle2Phase ω (firstDone lle2 (start lle2 0) (stream ω 0) hex)) :=
    step_of_done lle2 pathTwo acc ω 0 _ hex
  have key : ∀ a, traj lle2 pathTwo acc 0 ω 1 a = applyOut pathTwo (acc 0 a 0)
      (start lle2 (0 : Fin 2) a : RobotOf lle2 2 1)
      (lle2Move 1 (lle2Phase ω (firstDone lle2 (start lle2 0) (stream ω 0) hex) a).1
        (view lle2 (acc 0 a 0) (start lle2 0)
          (lle2Phase ω (firstDone lle2 (start lle2 0) (stream ω 0) hex)) a) (stream ω 0 a)) :=
    fun a => by rw [h1]; rfl
  have hdec := lle2_decided ω _ (firstDone_spec lle2 _ _ hex)
  simp only [key]
  rcases hdec with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · refine ⟨0, 1, by decide, ?_⟩
    obtain ⟨n0, a0⟩ := lle2_move_two (acc 0 0 0) (start lle2 (0 : Fin 2) 0) _ h0 _ (stream ω 0 0)
    obtain ⟨n1, a1, s1⟩ := lle2_move_three (acc 0 1 0) (pathTwo_access hacc 0 1 0)
      (start lle2 (0 : Fin 2) 1) rfl _ h1 _ (stream ω 0 1)
    exact ⟨n0, a0, n1, a1, s1⟩
  · refine ⟨1, 0, by decide, ?_⟩
    obtain ⟨n0, a0⟩ := lle2_move_two (acc 0 1 0) (start lle2 (0 : Fin 2) 1) _ h1 _ (stream ω 0 1)
    obtain ⟨n1, a1, s1⟩ := lle2_move_three (acc 0 0 0) (pathTwo_access hacc 0 0 0)
      (start lle2 (0 : Fin 2) 0) rfl _ h0 _ (stream ω 0 0)
    exact ⟨n0, a0, n1, a1, s1⟩

/-- Different coins in some subround of round `0`: `lle2` disperses and terminates by round `2`. -/
theorem lle2_succeeds {b : ℕ} (acc : Access (Fin 2) 2 1) (hacc : AccessOk pathTwo acc b)
    (ω : Bits (Fin 2)) (hω : ∃ j, ω (0, 0, j) ≠ ω (0, 1, j)) :
    SucceedsBy lle2 pathTwoWorld acc ω 2 := by
  show (∀ a, (traj lle2 pathTwo acc 0 ω 2 a).active = false) ∧
    DispersedAt (traj lle2 pathTwo acc 0 ω 2) ∧ ∀ t < 2, ¬ stalled lle2 pathTwo acc 0 ω t
  obtain ⟨j, hj⟩ := hω
  have hex := lle2_phaseDone ω j hj
  obtain ⟨s, l, hsl, ns, as, nl, al, sl⟩ := lle2_round0 acc hacc ω hex
  have hall : ∀ a : Fin 2, a = s ∨ a = l := by
    intro a; have := hsl; omega
  set c1 := traj lle2 pathTwo acc 0 ω 1 with hc1
  have hhigh : ∀ a, (c1 a).active = true → 2 ≤ (c1 a).state.val := by
    intro a ha
    rcases hall a with rfl | rfl
    · rw [as] at ha; exact absurd ha (by decide)
    · omega
  have hex1 : ∃ i, PhaseDone lle2 c1 (stream ω 1) i := by
    refine ⟨0, fun a ha => ?_⟩
    show decide (2 ≤ (c1 a).state.val) = true
    simpa using hhigh a ha
  have h2 : traj lle2 pathTwo acc 0 ω 2 = moveRobot lle2 pathTwo acc ω 1 c1
      (phase lle2 c1 (stream ω 1) 0) := by
    rw [traj_succ, step_of_done lle2 pathTwo acc ω 1 c1 hex1,
      lle2_phase_high c1 _ hhigh]
  have hs2 : traj lle2 pathTwo acc 0 ω 2 s = c1 s := by
    rw [h2]; simp only [moveRobot, as]; rfl
  have hl2 : (traj lle2 pathTwo acc 0 ω 2 l).node = 1 ∧
      (traj lle2 pathTwo acc 0 ω 2 l).active = false := by
    rw [h2]
    simp only [moveRobot, al, ite_true]
    obtain ⟨hn, ha⟩ := lle2_move_four (acc 1 l (c1 l).node) (c1 l) (c1 l).state sl
      (view lle2 (acc 1 l (c1 l).node) c1 (phase lle2 c1 (stream ω 1) 0) l) (stream ω 1 l)
    exact ⟨hn.trans nl, ha⟩
  refine ⟨?_, ?_, ?_⟩
  · intro a
    rcases hall a with rfl | rfl
    · rw [hs2]; exact as
    · exact hl2.2
  · intro a a' h
    rcases hall a with rfl | rfl <;> rcases hall a' with rfl | rfl
    · rfl
    · exfalso; have h' : (c1 a).node = 1 := by simpa [hs2, hl2.1] using h
      rw [ns] at h'; exact absurd h' (by decide)
    · exfalso; have h' : (1 : Fin 2) = (c1 a').node := by simpa [hs2, hl2.1] using h
      rw [ns] at h'; exact absurd h' (by decide)
    · rfl
  · intro t ht hst
    interval_cases t
    · exact hst hex
    · exact hst hex1

/-- Equal coins in every subround of round `0` have probability `0`. -/
theorem sameCoins_null : bitLaw (Fin 2) {ω | ∀ j, ω (0, 0, j) = ω (0, 1, j)} = 0 := by
  have hbound : ∀ m : ℕ,
      bitLaw (Fin 2) {ω | ∀ j, ω (0, 0, j) = ω (0, 1, j)} ≤ (2⁻¹ : ℝ≥0∞) ^ m := by
    intro m
    let I : Finset (ℕ × Fin 2 × ℕ) :=
      (Finset.univ : Finset (Fin m × Fin 2)).image (fun q => (0, q.2, q.1.val))
    let box : (Fin m → Bool) → Set (Bits (Fin 2)) := fun y =>
      (↑I : Set (ℕ × Fin 2 × ℕ)).pi
        (fun x => {if h : x.2.2 < m then y ⟨x.2.2, h⟩ else false})
    have hsub : {ω : Bits (Fin 2) | ∀ j, ω (0, 0, j) = ω (0, 1, j)} ⊆ ⋃ y, box y := by
      intro ω hω
      refine Set.mem_iUnion.2 ⟨fun j => ω (0, 0, j.val), ?_⟩
      rw [Set.mem_pi]
      intro x hx
      obtain ⟨⟨j, a⟩, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
      simp only [Set.mem_singleton_iff, dite_eq_left j.isLt]
      fin_cases a
      · rfl
      · exact (hω j).symm
    have hI : I.card = 2 * m := by
      rw [Finset.card_image_of_injective]
      · simp [Finset.card_univ, Fintype.card_prod, mul_comm]
      · intro q q' h
        simp only [Prod.mk.injEq] at h
        exact Prod.ext (Fin.ext h.2.2) h.2.1
    have hbox : ∀ y, bitLaw (Fin 2) (box y) = (2⁻¹ : ℝ≥0∞) ^ (2 * m) := by
      intro y
      rw [bitLaw, Measure.infinitePi_pi _ (fun _ _ => measurableSet_singleton _)]
      rw [Finset.prod_congr rfl (fun x _ => fairCoin_singleton _), Finset.prod_const, hI,
        one_div]
    calc bitLaw (Fin 2) {ω | ∀ j, ω (0, 0, j) = ω (0, 1, j)}
        ≤ bitLaw (Fin 2) (⋃ y, box y) := measure_mono hsub
      _ ≤ ∑ y, bitLaw (Fin 2) (box y) := measure_iUnion_fintype_le _ _
      _ = 2 ^ m * (2⁻¹ : ℝ≥0∞) ^ (2 * m) := by
        simp only [hbox, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
          Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]
        norm_num
      _ = (2⁻¹ : ℝ≥0∞) ^ m := by
        rw [pow_mul, ← mul_pow]
        congr 1
        rw [pow_two, ← mul_assoc, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top,
          one_mul]
  have ht : Tendsto (fun m : ℕ => (2⁻¹ : ℝ≥0∞) ^ m) atTop (nhds 0) :=
    ENNReal.tendsto_pow_atTop_nhds_zero_iff.2 (ENNReal.inv_lt_one.2 (by norm_num))
  exact nonpos_iff_eq_zero.1 (ge_of_tendsto' ht hbound)

/-- **S2**: `lle2` disperses two rooted robots on the two-node path with probability one, for
every allowance `b` and every admitted access adversary. -/
theorem lle2_solvesAS (b : ℕ) : SolvesAS lle2 b {pathTwoWorld} := by
  intro w hw acc hacc
  rw [Set.mem_singleton_iff] at hw
  subst hw
  apply measure_mono_null _ sameCoins_null
  intro ω hω
  show ∀ j, ω (0, 0, j) = ω (0, 1, j)
  intro j
  by_contra hj
  exact hω ⟨2, lle2_succeeds acc hacc ω ⟨j, hj⟩⟩

/-! ### S4. [Molla2019Randomness] Thm 7: a hidden cut port -/

/-- The **spider** with `L` leaves: node `0` (the root) joined to the leaves `1, …, L` by its ports
`0, …, L - 1`, and by its port `L` to a path `L + 1, …, n - 1` (port `0` towards the root, port
`1` away from it).  The root has degree `L + 1`, every other node degree at most `2`.
Its neighbour, reverse port and degree on node and port numbers. -/
def spiderNbrVal (L n v q : ℕ) : ℕ :=
  if v = 0 then (if q < L then q + 1 else L + 1)
  else if v ≤ L then 0
  else if q = 0 then (if v = L + 1 then 0 else v - 1)
  else min (v + 1) (n - 1)

/-- See `spiderNbrVal`. -/
def spiderRevVal (L v q : ℕ) : ℕ :=
  if v = 0 then 0
  else if v ≤ L then v - 1
  else if q = 0 then (if v = L + 1 then L else 1)
  else 0

/-- See `spiderNbrVal`. -/
def spiderDeg (L n v : ℕ) : ℕ :=
  if v = 0 then L + 1 else if v ≤ L then 1 else if v + 1 < n then 2 else 1

theorem spider_rev_spec (L n v q : ℕ) (hv : v < n)
    (hq : q < spiderDeg L n v) : spiderNbrVal L n (spiderNbrVal L n v q) (spiderRevVal L v q) = v := by
  by_cases h0 : v = 0
  · by_cases hqL : q < L
    · have h1 : ¬ q + 1 = 0 := by omega
      have h2 : q + 1 ≤ L := by omega
      simp only [spiderNbrVal, h0, hqL, h1, h2, ↓reduceIte]
    · have h1 : ¬ L + 1 = 0 := by omega
      have h2 : ¬ L + 1 ≤ L := by omega
      simp only [spiderNbrVal, spiderRevVal, h0, hqL, h1, h2, ↓reduceIte]
  · by_cases hle : v ≤ L
    · have h1 : v - 1 < L := by omega
      simp only [spiderNbrVal, spiderRevVal, h0, hle, h1, ↓reduceIte]
      omega
    · by_cases hq0 : q = 0
      · by_cases hL1 : v = L + 1
        · subst hL1 hq0
          have h3 : ¬ L + 1 ≤ L := by omega
          simp [spiderNbrVal, spiderRevVal, h3]
        · have h1 : ¬ v - 1 = 0 := by omega
          have h2 : ¬ v - 1 ≤ L := by omega
          have h3 : ¬ (1 : ℕ) = 0 := by omega
          simp only [spiderNbrVal, spiderRevVal, h0, hle, hq0, hL1, h1, h2, h3, ↓reduceIte]
          omega
      · have hvn : v + 1 < n := by
          unfold spiderDeg at hq
          split_ifs at hq <;> omega
        have hm : min (v + 1) (n - 1) = v + 1 := by omega
        have h1 : ¬ v + 1 = 0 := by omega
        have h2 : ¬ v + 1 ≤ L := by omega
        have h3 : ¬ v + 1 = L + 1 := by omega
        simp only [spiderNbrVal, spiderRevVal, h0, hle, hq0, hm, h1, h2, h3, ↓reduceIte]
        omega

/-- The spider as a port graph. -/
def spider (L n : ℕ) (hL : 1 ≤ L) (hn : L + 2 ≤ n) : PortGraph (Fin n) (L + 1) where
  degree v := spiderDeg L n v.val
  degree_le v := by unfold spiderDeg; split_ifs <;> omega
  nbr v q := ⟨spiderNbrVal L n v.val q.val, by
    have := v.isLt; have := q.isLt; unfold spiderNbrVal; split_ifs <;> omega⟩
  nbr_inj := by
    intro v p q hp hq hpq h
    apply hpq
    have := p.isLt; have := q.isLt; have := v.isLt
    rw [Fin.ext_iff] at h ⊢
    simp only at h
    unfold spiderNbrVal at h
    unfold spiderDeg at hp hq
    split_ifs at hp hq h <;> omega
  rev v q := ⟨spiderRevVal L v.val q.val, by
    have := v.isLt; have := q.isLt; unfold spiderRevVal; split_ifs <;> omega⟩
  rev_valid := by
    intro v q hq
    have := v.isLt; have := q.isLt
    simp only at hq ⊢
    unfold spiderDeg at hq ⊢
    unfold spiderNbrVal spiderRevVal
    split_ifs at hq ⊢ <;> omega
  rev_spec := by
    intro v q hq
    have := v.isLt; have := q.isLt
    rw [Fin.ext_iff]
    exact spider_rev_spec L n v.val q.val v.isLt hq

theorem spider_reach (L n : ℕ) (hL : 1 ≤ L) (hn : L + 2 ≤ n) (v : Fin n) :
    Relation.ReflTransGen (PortStep (spider L n hL hn)) v ⟨0, by omega⟩ := by
  obtain ⟨m, hm⟩ := v
  revert hm
  induction m with
  | zero => intro _; exact .refl
  | succ m ih =>
    intro hm
    have hstep : PortStep (spider L n hL hn) ⟨m + 1, hm⟩
        (if m + 1 ≤ L + 1 then ⟨0, by omega⟩ else ⟨m, by omega⟩) := by
      refine ⟨⟨0, by omega⟩, ?_, ?_⟩
      · show 0 < spiderDeg L n (m + 1)
        unfold spiderDeg; split_ifs <;> omega
      · rw [Fin.ext_iff]
        show spiderNbrVal L n (m + 1) 0 = _
        unfold spiderNbrVal; split_ifs <;> simp_all <;> omega
    split_ifs at hstep with hle
    · exact .single hstep
    · exact .head hstep (ih (by omega))

/-- **S4, [Molla2019Randomness] Thm 7 in its faithful form** (finding of #3108, ruling of
8 Dec 2026): for every allowance `b` and every `Δ`, `k`, `n` with `2^b < Δ ≤ k - 1` and `k ≤ n`,
there is a connected world on `n` nodes of maximum degree `Δ` (the spider: the root with `Δ - 1`
leaves and one cut port to a path) and an admitted oblivious access adversary (the first
`min (deg v) (2^b)` ports) such that **every** program fails to disperse `k` rooted robots, for
**every** coin outcome: the robots never leave the root and its `2^b` accessible leaves, and
`2^b + 1 < k` (pigeonhole). -/
theorem thm7_hidden_port_deg (b k n Δ : ℕ) (hΔ : 2 ^ b < Δ) (hΔk : Δ + 1 ≤ k) (hkn : k ≤ n) :
    ∃ (G : PortGraph (Fin n) Δ) (root : Fin n) (acc : Access (Fin k) n Δ),
      PortConnected G ∧ (∀ v, G.degree v ≤ Δ) ∧ G.degree root = Δ ∧ AccessOk G acc b ∧
      ∀ (p : GraphRandomizedSubroundProgram) (ω : Bits (Fin k)) (T : ℕ),
        ¬ DispersedAt (traj p G acc root ω T) := by
  have hb1 : 1 ≤ 2 ^ b := Nat.one_le_two_pow
  obtain ⟨L, rfl⟩ : ∃ L, Δ = L + 1 := ⟨Δ - 1, by omega⟩
  have hL : 1 ≤ L := by omega
  have hn : L + 2 ≤ n := by omega
  refine ⟨spider L n hL hn, ⟨0, by omega⟩, prefixAccess (spider L n hL hn) b, ?_, ?_, ?_,
    prefixAccess_ok _ b, ?_⟩
  · exact portConnected_of_reach _ _ (spider_reach L n hL hn)
  · exact (spider L n hL hn).degree_le
  · show spiderDeg L n 0 = L + 1
    simp [spiderDeg]
  · intro p ω T hinj
    have hclosed : ∀ (t : ℕ) (a : Fin k) (v : Fin n) (q : Fin (L + 1)),
        v ∈ {v : Fin n | v.val ≤ 2 ^ b} → q ∈ prefixAccess (spider L n hL hn) b t a v →
        (spider L n hL hn).nbr v q ∈ {v : Fin n | v.val ≤ 2 ^ b} := by
      intro t a v q hv hq
      simp only [prefixAccess, Finset.mem_filter, Finset.mem_univ, true_and] at hq
      simp only [Set.mem_ofPred_eq] at hv ⊢
      show spiderNbrVal L n v.val q.val ≤ 2 ^ b
      change q.val < min (spiderDeg L n v.val) (2 ^ b) at hq
      unfold spiderNbrVal
      unfold spiderDeg at hq
      split_ifs at hq ⊢ <;> omega
    have hC := traj_closed p (spider L n hL hn) (prefixAccess (spider L n hL hn) b)
      ⟨0, by omega⟩ ω {v | v.val ≤ 2 ^ b} (by show 0 ≤ 2 ^ b; omega) hclosed T
    let f : Fin k → Fin (2 ^ b + 1) := fun a =>
      ⟨(traj p (spider L n hL hn) (prefixAccess (spider L n hL hn) b) ⟨0, by omega⟩ ω T a).node.val,
        Nat.lt_succ_of_le (hC a)⟩
    have hf : Function.Injective f := by
      intro a a' h
      have h' := congrArg Fin.val h
      exact hinj (Fin.ext h')
    have := Fintype.card_le_of_injective f hf
    simp only [Fintype.card_fin] at this
    omega

/-- **S4** at the maximum degree `2^b + 1` of the contract: with `2^b + 2 ≤ k ≤ n`, a connected
world of maximum degree `2^b + 1` and an admitted access adversary defeat every program, surely. -/
theorem thm7_hidden_port (b k n : ℕ) (hk : 2 ^ b + 2 ≤ k) (hkn : k ≤ n) :
    ∃ (G : PortGraph (Fin n) (2 ^ b + 1)) (root : Fin n) (acc : Access (Fin k) n (2 ^ b + 1)),
      PortConnected G ∧ (∀ v, G.degree v ≤ 2 ^ b + 1) ∧ G.degree root = 2 ^ b + 1 ∧
      AccessOk G acc b ∧
      ∀ (p : GraphRandomizedSubroundProgram) (ω : Bits (Fin k)) (T : ℕ),
        ¬ DispersedAt (traj p G acc root ω T) :=
  thm7_hidden_port_deg b k n (2 ^ b + 1) (by omega) (by omega) hkn

end MobilityMatters.Assemble.GraphAgents.Randomized
