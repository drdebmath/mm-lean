module

public import MobilityMatters.Survey.Dispersion.GroupDFSRun

@[expose] public section

/-!
# A crash-tolerant group DFS for rooted dispersion: the program and its abstract run

Hub task 418 (split, 20 Nov 2026), for the rows `obligation_Pattanayak2021Tolerating_crash_0` and
`obligation_Chand2023FaultTolerant_crash_1` over `model_crash` (rooted starts, at most one crash).

`cgProgram` is the group DFS of `GroupDFS.lean` ([Augustine2018Tradeoffs] §4,
[Kshemkalyani2019Efficient]) with a **parity heartbeat** for the agents of the group (the device of
`CrashRotor.lean` and `IDDFSRun.probe_res`).  In the engine a crashed agent stays at its node,
visible, with its light frozen (graph-agent finding GA-crash-vis); the sources' crashed robots
vanish ([Chand2023FaultTolerant] p. 5, [Pattanayak2021Tolerating] p. 3).

* A **group** agent (role `probe p` or `explore p`) flips its parity bit `p` in every round, so in
  round `t` every live group agent shows `t mod 2`; a crashed group agent shows the parity of its
  crash round for ever, so it looks *dead* (the other bit) in every other round.  `LiveAt p m`: the
  memory `m` is a group memory with the bit `p`.
* A **settled** agent has no parity bit: it never moves and never changes its memory, so a crashed
  settled agent is indistinguishable from a live one and does the same job (its parent port is
  still readable).
* The rule (`crule`) is the rule of `GroupDFS.rule`, the group agents flipping their bit, with two
  changes: at a node without a settled agent, the agent settles when its label is the smallest
  among the **live-looking** group agents there (`LiveAt p`, `p` its own bit); and an **explore**
  agent at a node without a settled agent does the same (in `GroupDFS.rule` it stays).  The second
  case occurs only after a round in which a crashed group agent with the smallest label looked live
  at a newly reached node: nobody settled then, and in the next round the crashed agent looks dead,
  so a live agent settles (one extra round, at most once).

The theorem `CRun.disperses`: on a connected port-labelled graph with `k ≤ n`, from a rooted start,
with at most one crashed agent (frozen from its crash round on, still visible), the agents that do
not crash are on pairwise distinct nodes for ever from a round `T ≤ 2 B + 8`,
`B = min (∑ deg) (min (k D) (k k))`: the total scan count of the traversal is at most the number of
ordered pairs of adjacent settled nodes (`GroupDFS.Run.EInv.sum_le_pairs` in the fault-free run),
which is at most `∑ deg`, `k D` and `k²`.
-/

namespace MobilityMatters.Survey.Dispersion.CrashGroupDFS

open Classical
open MobilityMatters.Common
open MobilityMatters.Formalization
open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.Dispersion.UniformRotor (moveTo PAdj)
open MobilityMatters.Survey.Dispersion.GroupDFS (nextIdx noOutput)

/-! ## The roles and the memory -/

/-- The role of an agent: a group agent (probe or explore) with its parity bit, or settled. -/
inductive CRole where
  | probe (p : Bool)
  | explore (p : Bool)
  | settled
  deriving DecidableEq

/-- The code of a role in the carried data `Fin 5`. -/
def CRole.code : CRole → Fin 5
  | .probe false => 0
  | .probe true => 1
  | .explore false => 2
  | .explore true => 3
  | .settled => 4

/-- The role a code stands for. -/
def croleOf (x : Fin 5) : CRole :=
  match x.val with
  | 0 => .probe false
  | 1 => .probe true
  | 2 => .explore false
  | 3 => .explore true
  | _ => .settled

@[simp] theorem croleOf_code (r : CRole) : croleOf r.code = r := by
  rcases r with (_ | _) | (_ | _) | _ <;> rfl

/-- The memory of an agent (its light): the port register, the code of its role and its label. -/
abbrev CMem (D : ℕ) := GraphAgentMem 5 D

/-- The role of an agent. -/
def crole {D : ℕ} (m : CMem D) : CRole := croleOf m.mem.data

/-- The port register of an agent. -/
def cent {D : ℕ} (m : CMem D) : Option (Fin D) := m.mem.entry

/-- The label read as a number. -/
def ckey {D : ℕ} (m : CMem D) : ℕ := m.label.getD 0

/-- The memory of role `r`, register `e` and label `l`. -/
def cmk (D : ℕ) (r : CRole) (e : Option (Fin D)) (l : Option ℕ) : CMem D :=
  ⟨⟨e, r.code⟩, l, ()⟩

/-- A **live-looking** group memory for the parity `p`: a probe or explore memory with the bit `p`. -/
def LiveAt {D : ℕ} (p : Bool) (m : CMem D) : Prop :=
  crole m = .probe p ∨ crole m = .explore p

/-- The parent port of a settled agent among the memories `O`, when there is one. -/
noncomputable def csettledPar {D : ℕ} (O : Multiset (CMem D)) : Option (Option (Fin D)) := by
  classical
  exact if h : ∃ m ∈ O, crole m = .settled then some (cent (Classical.choose h)) else none

/-! ## The rule -/

/-- The new memory and the action of a group agent with bit `p` at a node without a settled agent:
settle when its label is the smallest among the live-looking group agents, otherwise wait as an
explore agent (with the other bit). -/
noncomputable def settleOrWait (D : ℕ) (p : Bool) (me : CMem D) (O : Multiset (CMem D)) :
    CMem D × AgentAct (Fin D) := by
  classical
  exact if ∀ m ∈ O, LiveAt p m → ckey me < ckey m then (cmk D .settled (cent me) me.label, .stay)
    else (cmk D (.explore (!p)) (cent me) me.label, .stay)

/-- The **rule** of the program: the new memory and the action, from the degree of the node, its
arrival ports, the agent's own memory and the memories of the co-located agents. -/
noncomputable def crule (D deg : ℕ) (arr : Fin D → Fin D) (me : CMem D) (O : Multiset (CMem D)) :
    CMem D × AgentAct (Fin D) := by
  classical
  exact match crole me with
  | .settled => (me, .stay)
  | .probe p =>
    match csettledPar O with
    | none => settleOrWait D p me O
    | some _ =>
      match cent me with
      | some q => (cmk D (.explore (!p)) (some (arr q)) me.label, .leave q)
      | none => (cmk D (.probe (!p)) none me.label, .stay)
  | .explore p =>
    match csettledPar O with
    | none => settleOrWait D p me O
    | some par =>
      if h : nextIdx deg (cent me) < deg ∧ nextIdx deg (cent me) < D then
        if par = some ⟨nextIdx deg (cent me), h.2⟩ then
          (cmk D (.explore (!p)) (some (arr ⟨nextIdx deg (cent me), h.2⟩)) me.label,
            .leave ⟨nextIdx deg (cent me), h.2⟩)
        else
          (cmk D (.probe (!p)) (some (arr ⟨nextIdx deg (cent me), h.2⟩)) me.label,
            .leave ⟨nextIdx deg (cent me), h.2⟩)
      else (cmk D (.explore (!p)) (cent me) me.label, .stay)

/-! ## The program -/

/-- **The uniform program**: one internal state, five values of carried data (the role with its
parity bit) and the port register.  Every agent starts as a probe with bit `false` and an empty
register. -/
noncomputable def cgProgram : GraphUniformProgram where
  states := 1
  hstates := le_rfl
  dataStates := 5
  hdata := by norm_num
  init := 0
  initLight := fun _ => ⟨⟨none, CRole.code (.probe false)⟩, none, ()⟩
  compute := fun D s v => (s, crule D v.degree v.arrival v.own v.others)
  output := fun _ => ⟨fun _ _ => noOutput⟩

/-- The program reads the co-located agents; it is admissible for every communication model other
than `none`. -/
theorem cgProgram_admissible (axes : GraphAgentAxes) (h : axes.communication ≠ .none) :
    (axes.communication = .none → cgProgram.Silent) := fun hc => absurd hc h

/-! ## The abstract run -/

/-- **A synchronous run of the rule from a rooted start, with at most one crash**: every agent
that has not crashed follows the rule in every round; the crashed agent (if any) follows it until
its crash round `tc` and is frozen afterwards (same node, same memory, still visible to the
others through `O`). -/
structure CRun (n D k : ℕ) where
  G : PortGraph (Fin n) D
  pos : ℕ → Fin k → Fin n
  lt : ℕ → Fin k → CMem D
  O : ℕ → Fin k → Multiset (CMem D)
  hO : ∀ t i m, m ∈ O t i ↔ ∃ a, a ≠ i ∧ pos t a = pos t i ∧ lt t a = m
  crashed : Set (Fin k)
  hsub : crashed.Subsingleton
  tc : Fin k → ℕ
  hstep : ∀ t i, (i ∉ crashed ∨ t < tc i) →
    pos (t + 1) i = moveTo G (pos t i)
      (crule D (G.degree (pos t i)) (G.rev (pos t i)) (lt t i) (O t i)).2 ∧
    lt (t + 1) i = (crule D (G.degree (pos t i)) (G.rev (pos t i)) (lt t i) (O t i)).1
  hfrozen : ∀ t i, i ∈ crashed → tc i ≤ t → pos (t + 1) i = pos t i ∧ lt (t + 1) i = lt t i
  lab : Fin k → ℕ
  hlab : Function.Injective lab
  hlab0 : ∀ i, (lt 0 i).label = some (lab i)
  hinit : ∀ i, crole (lt 0 i) = .probe false ∧ cent (lt 0 i) = none
  root : Fin n
  hroot : ∀ i, pos 0 i = root
  hk : 0 < k
  hconn : ∀ u v, Relation.ReflTransGen (PAdj G) u v

/-! ## Proof of `CRun.disperses` (hub task 498)

| Source | Lean name | Status |
|---|---|---|
| [Augustine2018Tradeoffs] §4, [Kshemkalyani2019Efficient]: group DFS of rooted dispersion, here with at most one crashed agent (frozen, visible: GA-crash-vis) and a parity heartbeat (engine transfer of [Pattanayak2021Tolerating], [Chand2023FaultTolerant]); the non-crashed agents disperse within `2 min (∑ deg) (min (k D) (k k)) + 8` rounds | `CRun.disperses` | PROVED (abstract synchronous run `CRun`; proved bound `2 B + 6`) |

The proof separates the time-free traversal data (`DInv`: stack, parent ports, scan counts, for
a set `S` of settled nodes; copied from `GroupDFS.Run.EInv`) from the agents (`CRun.EInv`: the
live group stands on the current node as explore agents with the bit `bodd t`; settled agents on
distinct nodes; a dead unsettled agent stands on a settled node).  One traversal step takes one,
two or (once in the run: the crashed agent dies on a newly probed node and looks live there with
the smallest label, `settle_round`) three rounds.
-/

/-- `bodd` flips every round. -/
theorem cbodd_succ (t : ℕ) : Nat.bodd (t + 1) = !Nat.bodd t := Nat.bodd_succ t

theorem crole_cmk (D : ℕ) (r : CRole) (e : Option (Fin D)) (l : Option ℕ) :
    crole (cmk D r e l) = r := by
  simp [crole, cmk]

theorem cent_cmk (D : ℕ) (r : CRole) (e : Option (Fin D)) (l : Option ℕ) :
    cent (cmk D r e l) = e := rfl

theorem CRole.explore_ne (b : Bool) : CRole.explore b ≠ CRole.settled := fun h => CRole.noConfusion h

theorem CRole.probe_ne (b : Bool) : CRole.probe b ≠ CRole.settled := fun h => CRole.noConfusion h

/-- A memory does not look live for both bits. -/
theorem liveAt_not {D : ℕ} {p : Bool} {m : CMem D} (h1 : LiveAt p m) (h2 : LiveAt (!p) m) :
    False := by
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rw [h1] at h2 <;> cases p <;> simp at h2

theorem moveTo_stay {n D : ℕ} (G : PortGraph (Fin n) D) (v : Fin n) : moveTo G v .stay = v := rfl

theorem csettledPar_none {D : ℕ} {O : Multiset (CMem D)}
    (h : ¬ ∃ m ∈ O, crole m = .settled) : csettledPar O = none := by
  unfold csettledPar
  simp [h]

theorem csettledPar_some {D : ℕ} {O : Multiset (CMem D)} {x : Option (Fin D)}
    (hex : ∃ m ∈ O, crole m = .settled)
    (hall : ∀ m ∈ O, crole m = .settled → cent m = x) :
    csettledPar O = some x := by
  unfold csettledPar
  rw [dite_eq_left_of_eq_true (eq_true hex)]
  obtain ⟨h1, h2⟩ := Classical.choose_spec hex
  rw [hall _ h1 h2]

/-! ### The cases of the rule -/

theorem settleOrWait_settle {D : ℕ} {p : Bool} {me : CMem D} {O : Multiset (CMem D)}
    (hc : ∀ m ∈ O, LiveAt p m → ckey me < ckey m) :
    settleOrWait D p me O = (cmk D .settled (cent me) me.label, .stay) := by
  unfold settleOrWait
  split
  · rfl
  · contradiction

theorem settleOrWait_wait {D : ℕ} {p : Bool} {me : CMem D} {O : Multiset (CMem D)}
    (hc : ¬ ∀ m ∈ O, LiveAt p m → ckey me < ckey m) :
    settleOrWait D p me O = (cmk D (.explore (!p)) (cent me) me.label, .stay) := by
  unfold settleOrWait
  split
  · contradiction
  · rfl

theorem settleOrWait_snd {D : ℕ} {p : Bool} {me : CMem D} {O : Multiset (CMem D)} :
    (settleOrWait D p me O).2 = .stay := by
  unfold settleOrWait
  split <;> rfl

theorem settleOrWait_label {D : ℕ} {p : Bool} {me : CMem D} {O : Multiset (CMem D)} :
    (settleOrWait D p me O).1.label = me.label := by
  unfold settleOrWait
  split <;> rfl

theorem crule_settled {D deg : ℕ} {arr : Fin D → Fin D} {me : CMem D} {O : Multiset (CMem D)}
    (h : crole me = .settled) : crule D deg arr me O = (me, .stay) := by
  unfold crule
  simp only [h]

theorem crule_free {D deg : ℕ} {arr : Fin D → Fin D} {me : CMem D} {O : Multiset (CMem D)}
    {p : Bool} (h : LiveAt p me) (hs : csettledPar O = none) :
    crule D deg arr me O = settleOrWait D p me O := by
  unfold crule
  rcases h with h | h <;> simp only [h, hs]

theorem crule_probe_back {D deg : ℕ} {arr : Fin D → Fin D} {me : CMem D}
    {O : Multiset (CMem D)} {p : Bool} {x : Option (Fin D)} {q : Fin D}
    (h : crole me = .probe p) (hs : csettledPar O = some x) (hq : cent me = some q) :
    crule D deg arr me O = (cmk D (.explore (!p)) (some (arr q)) me.label, .leave q) := by
  unfold crule
  simp only [h, hs, hq]

theorem crule_probe_none {D deg : ℕ} {arr : Fin D → Fin D} {me : CMem D}
    {O : Multiset (CMem D)} {p : Bool} {x : Option (Fin D)}
    (h : crole me = .probe p) (hs : csettledPar O = some x) (hq : cent me = none) :
    crule D deg arr me O = (cmk D (.probe (!p)) none me.label, .stay) := by
  unfold crule
  simp only [h, hs, hq]

theorem crule_explore {D deg : ℕ} {arr : Fin D → Fin D} {me : CMem D} {O : Multiset (CMem D)}
    {p : Bool} {par : Option (Fin D)} {q : Fin D}
    (h : crole me = .explore p) (hs : csettledPar O = some par)
    (hq : q.val = nextIdx deg (cent me)) (hqd : q.val < deg) :
    crule D deg arr me O =
      (cmk D (if par = some q then CRole.explore (!p) else CRole.probe (!p)) (some (arr q))
        me.label, .leave q) := by
  have h1 : nextIdx deg (cent me) < deg ∧ nextIdx deg (cent me) < D := ⟨hq ▸ hqd, hq ▸ q.isLt⟩
  have hqe : (⟨nextIdx deg (cent me), h1.2⟩ : Fin D) = q := Fin.ext hq.symm
  unfold crule
  simp only [h, hs]
  rw [dite_eq_left_of_eq_true (eq_true h1)]
  simp only [hqe]
  split_ifs <;> rfl

theorem crule_explore_stay {D deg : ℕ} {arr : Fin D → Fin D} {me : CMem D}
    {O : Multiset (CMem D)} {p : Bool} {par : Option (Fin D)}
    (h : crole me = .explore p) (hs : csettledPar O = some par)
    (hq : ¬ (nextIdx deg (cent me) < deg ∧ nextIdx deg (cent me) < D)) :
    crule D deg arr me O = (cmk D (.explore (!p)) (cent me) me.label, .stay) := by
  unfold crule
  simp only [h, hs]
  rw [dite_eq_right_of_eq_false (eq_false hq)]

theorem crule_label (D deg : ℕ) (arr : Fin D → Fin D) (me : CMem D) (O : Multiset (CMem D)) :
    (crule D deg arr me O).1.label = me.label := by
  rcases hr : crole me with p | p | _
  · rcases hs : csettledPar O with _ | x
    · rw [crule_free (Or.inl hr) hs]; exact settleOrWait_label
    · rcases hq : cent me with _ | q
      · rw [crule_probe_none hr hs hq]; rfl
      · rw [crule_probe_back hr hs hq]; rfl
  · rcases hs : csettledPar O with _ | par
    · rw [crule_free (Or.inr hr) hs]; exact settleOrWait_label
    · by_cases hq : nextIdx deg (cent me) < deg ∧ nextIdx deg (cent me) < D
      · rw [crule_explore (q := ⟨nextIdx deg (cent me), hq.2⟩) hr hs rfl hq.1]; rfl
      · rw [crule_explore_stay hr hs hq]; rfl
  · rw [crule_settled hr]

/-! ### The traversal data, independent of time -/

/-- `y` is the child of `x` on the stack (as `GroupDFS.Run.Link`). -/
def CLink {n D : ℕ} (G : PortGraph (Fin n) D) (par : Fin n → Option (Fin D)) (c : Fin n → ℕ)
    (y x : Fin n) : Prop :=
  ∃ b : Fin D, par y = some b ∧ b.val < G.degree y ∧ G.nbr y b = x ∧
    (G.rev y b).val = GroupDFS.idx (par x) (G.degree x) (c x) ∧ 1 ≤ c x

/-- The stack of the traversal (as `GroupDFS.Run.Stk`). -/
def CStk {n D : ℕ} (G : PortGraph (Fin n) D) (root : Fin n) (par : Fin n → Option (Fin D))
    (c : Fin n → ℕ) : List (Fin n) → Prop
  | [] => False
  | [x] => x = root
  | y :: x :: rest => CLink G par c y x ∧ CStk G root par c (x :: rest)

theorem cstk_root_mem {n D : ℕ} {G : PortGraph (Fin n) D} {root : Fin n}
    {par : Fin n → Option (Fin D)} {c : Fin n → ℕ} :
    ∀ L : List (Fin n), CStk G root par c L → root ∈ L
  | [], h => h.elim
  | [x], h => by simp [CStk] at h; simp [h]
  | y :: x :: rest, h => List.mem_cons_of_mem _ (cstk_root_mem (x :: rest) h.2)

theorem cstk_congr {n D : ℕ} {G : PortGraph (Fin n) D} {root : Fin n}
    {par par' : Fin n → Option (Fin D)} {c c' : Fin n → ℕ} :
    ∀ L : List (Fin n), CStk G root par c L → (∀ v ∈ L, par' v = par v) →
      (∀ v ∈ L.tail, c' v = c v) → CStk G root par' c' L
  | [], h, _, _ => h.elim
  | [x], h, _, _ => h
  | y :: x :: rest, h, hp, hc => by
    obtain ⟨⟨b, hb, hbd, hn, hr, h1⟩, h2⟩ := h
    refine ⟨⟨b, ?_, hbd, hn, ?_, ?_⟩, cstk_congr (x :: rest) h2 ?_ ?_⟩
    · rw [hp y (by simp)]; exact hb
    · rw [hp x (by simp), hc x (by simp)]; exact hr
    · rw [hc x (by simp)]; exact h1
    · intro v hv; exact hp v (List.mem_cons_of_mem _ hv)
    · intro v hv; exact hc v (List.mem_cons_of_mem _ hv)

theorem sum_update_succ' {n : ℕ} (c : Fin n → ℕ) (g : Fin n) :
    ∑ v, Function.update c g (c g + 1) v = ∑ v, c v + 1 := by
  rw [Finset.sum_update_of_mem (Finset.mem_univ g), Finset.sdiff_singleton_eq_erase,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ g)]
  ring

/-- **The traversal invariant** of `GroupDFS.Run.EInv`, for a set `S` of settled nodes. -/
structure DInv {n D : ℕ} (G : PortGraph (Fin n) D) (root : Fin n) (S : Fin n → Prop)
    (g : Fin n) (e : Option (Fin D)) (rest : List (Fin n)) (c : Fin n → ℕ)
    (par : Fin n → Option (Fin D)) : Prop where
  parRoot : par root = none
  parSome : ∀ v, S v → v ≠ root → ∃ b : Fin D, par v = some b ∧ b.val < G.degree v
  stk : CStk G root par c (g :: rest)
  nodup : (g :: rest).Nodup
  occL : ∀ v ∈ g :: rest, S v
  eVal : (e = none ∧ g = root ∧ c g = 0) ∨
    (∃ x : Fin D, e = some x ∧ x.val = GroupDFS.idx (par g) (G.degree g) (c g) ∧
      (par g = none → 1 ≤ c g))
  cle : ∀ v, c v ≤ G.degree v
  cStack : ∀ v ∈ g :: rest, v ≠ root → c v < G.degree v
  cFin : ∀ v, S v → v ∉ g :: rest → c v = G.degree v
  cZero : ∀ v, ¬ S v → c v = 0
  clos : ∀ v, S v → ∀ i, 1 ≤ i → i ≤ c v → ∀ p : Fin D,
    p.val = GroupDFS.idx (par v) (G.degree v) i → S (G.nbr v p)
  closPar : ∀ v (b : Fin D), S v → par v = some b → S (G.nbr v b)
  conn : ∀ v, S v → Relation.ReflTransGen (fun x y => S x ∧ S y ∧ PAdj G x y) root v

theorem DInv.congrS {n D : ℕ} {G : PortGraph (Fin n) D} {root : Fin n} {S S' : Fin n → Prop}
    {g : Fin n} {e : Option (Fin D)} {rest : List (Fin n)} {c : Fin n → ℕ}
    {par : Fin n → Option (Fin D)} (hI : DInv G root S g e rest c par)
    (h : ∀ v, S' v ↔ S v) : DInv G root S' g e rest c par := by
  have : S' = S := funext fun v => propext (h v)
  rw [this]; exact hI

theorem dinv_init {n D : ℕ} (G : PortGraph (Fin n) D) (root : Fin n) :
    DInv G root (fun v => v = root) root none [] (fun _ => 0) (fun _ => none) := by
  refine ⟨rfl, ?_, rfl, List.nodup_singleton _, ?_, Or.inl ⟨rfl, rfl, rfl⟩,
    fun _ => Nat.zero_le _, ?_, ?_, fun _ _ => rfl, ?_, ?_, ?_⟩
  · intro v hv hvr; exact absurd hv hvr
  · intro v hv; exact List.mem_singleton.1 hv
  · intro v hv hvr; exact absurd (List.mem_singleton.1 hv) hvr
  · intro v hv hvL; exact absurd (List.mem_singleton.2 hv) hvL
  · intro v _ i hi1 hi; exact absurd (Nat.lt_of_lt_of_le hi1 hi) (Nat.lt_irrefl 0)
  · intro v b _ h; cases h
  · intro v hv
    have hv' : v = root := hv
    subst hv'
    exact Relation.ReflTransGen.refl

/-- **The scan of the root does not end while some node is not settled.** -/
theorem DInv.root_lt {n D : ℕ} {G : PortGraph (Fin n) D} {root : Fin n} {S : Fin n → Prop}
    {g : Fin n} {e : Option (Fin D)} {rest : List (Fin n)} {c : Fin n → ℕ}
    {par : Fin n → Option (Fin D)} (hI : DInv G root S g e rest c par)
    (hconn : ∀ u v, Relation.ReflTransGen (PAdj G) u v)
    (hroom : ∃ v, ¬ S v) (hg : g = root) : c g < G.degree g := by
  by_contra hlt
  have hcg : c g = G.degree g := le_antisymm (hI.cle g) (by omega)
  have hrest : rest = [] := by
    cases rest with
    | nil => rfl
    | cons x rest' =>
      exfalso
      have hm := cstk_root_mem (x :: rest') hI.stk.2
      rw [← hg] at hm
      exact (List.nodup_cons.1 hI.nodup).1 hm
  have hclosed : ∀ v, S v → ∀ p : Fin D, p.val < G.degree v → S (G.nbr v p) := by
    intro v hv p hp
    by_cases hvr : v = root
    · rw [hvr] at hv hp ⊢
      have hcr : c root = G.degree root := by rw [← hg]; exact hcg
      refine hI.clos root hv (p.val + 1) (by omega) ?_ p ?_
      · omega
      · rw [hI.parRoot, GroupDFS.idx_none_cover _ hp]
    · have hvL : v ∉ g :: rest := by
        rw [hrest, hg]; simpa using hvr
      have hcv := hI.cFin v hv hvL
      obtain ⟨b, hb, hbd⟩ := hI.parSome v hv hvr
      rcases GroupDFS.idx_some_cover b hbd p.val hp with h | ⟨i, hi1, hi, hix⟩
      · have : p = b := Fin.ext h
        rw [this]; exact hI.closPar v b hv hb
      · exact hI.clos v hv i hi1 (by omega) p (by rw [hb, hix])
  have hall : ∀ v, S v := by
    intro v
    have hr : S root := hI.occL root (by rw [hg]; simp)
    induction hconn root v with
    | refl => exact hr
    | tail _ hst ih =>
      obtain ⟨p, hp, rfl⟩ := hst
      exact hclosed _ ih p hp
  obtain ⟨v, hv⟩ := hroom
  exact hv (hall v)

theorem DInv.c_lt {n D : ℕ} {G : PortGraph (Fin n) D} {root : Fin n} {S : Fin n → Prop}
    {g : Fin n} {e : Option (Fin D)} {rest : List (Fin n)} {c : Fin n → ℕ}
    {par : Fin n → Option (Fin D)} (hI : DInv G root S g e rest c par)
    (hconn : ∀ u v, Relation.ReflTransGen (PAdj G) u v)
    (hroom : ∃ v, ¬ S v) : c g < G.degree g := by
  by_cases hg : g = root
  · exact hI.root_lt hconn hroom hg
  · exact hI.cStack g (by simp) hg

theorem DInv.next {n D : ℕ} {G : PortGraph (Fin n) D} {root : Fin n} {S : Fin n → Prop}
    {g : Fin n} {e : Option (Fin D)} {rest : List (Fin n)} {c : Fin n → ℕ}
    {par : Fin n → Option (Fin D)} (hI : DInv G root S g e rest c par) :
    nextIdx (G.degree g) e = GroupDFS.idx (par g) (G.degree g) (c g + 1) := by
  rcases hI.eVal with ⟨rfl, hg, hc⟩ | ⟨x, rfl, hx, h1⟩
  · have hp : par g = none := by rw [hg]; exact hI.parRoot
    rw [hp, hc, GroupDFS.idx_none]
    show 0 = _
    rw [show 0 + 1 + G.degree g - 1 = G.degree g by omega, Nat.mod_self]
  · show (x.val + 1) % G.degree g = _
    rw [hx]
    cases hp : par g with
    | none =>
      have := h1 hp
      rw [GroupDFS.idx_none, GroupDFS.idx_none, Nat.mod_add_mod]
      congr 1; omega
    | some b =>
      rw [GroupDFS.idx_some, GroupDFS.idx_some, Nat.mod_add_mod, add_assoc]

theorem DInv.port_lt {n D : ℕ} {G : PortGraph (Fin n) D} {root : Fin n} {S : Fin n → Prop}
    {g : Fin n} {e : Option (Fin D)} {rest : List (Fin n)} {c : Fin n → ℕ}
    {par : Fin n → Option (Fin D)} (hI : DInv G root S g e rest c par)
    (hconn : ∀ u v, Relation.ReflTransGen (PAdj G) u v)
    (hroom : ∃ v, ¬ S v) {p : Fin D}
    (hp : p.val = GroupDFS.idx (par g) (G.degree g) (c g + 1)) : p.val < G.degree g := by
  rw [hp]; exact GroupDFS.idx_lt _ _ (by have := hI.c_lt hconn hroom; omega)

theorem DInv.not_last {n D : ℕ} {G : PortGraph (Fin n) D} {root : Fin n} {S : Fin n → Prop}
    {g : Fin n} {e : Option (Fin D)} {rest : List (Fin n)} {c : Fin n → ℕ}
    {par : Fin n → Option (Fin D)} (hI : DInv G root S g e rest c par)
    (hconn : ∀ u v, Relation.ReflTransGen (PAdj G) u v)
    (hroom : ∃ v, ¬ S v) {p : Fin D}
    (hp : p.val = GroupDFS.idx (par g) (G.degree g) (c g + 1)) (hb : par g ≠ some p)
    (hgr : g ≠ root) : c g + 1 < G.degree g := by
  obtain ⟨b, hb', hbd⟩ := hI.parSome g (hI.occL g (by simp)) hgr
  have hc := hI.c_lt hconn hroom
  by_contra h
  have h' : c g + 1 = G.degree g := by omega
  have := (GroupDFS.idx_some_eq_iff b hbd hc).2 h'
  rw [hb'] at hp
  exact hb (by rw [hb']; congr 1; exact Fin.ext (hp.trans this).symm)

/-- **The backtrack** on the traversal data. -/
theorem DInv.back {n D : ℕ} {G : PortGraph (Fin n) D} {root : Fin n} {S : Fin n → Prop}
    {g : Fin n} {e : Option (Fin D)} {rest : List (Fin n)} {c : Fin n → ℕ}
    {par : Fin n → Option (Fin D)} (hI : DInv G root S g e rest c par)
    (hconn : ∀ u v, Relation.ReflTransGen (PAdj G) u v)
    (hroom : ∃ v, ¬ S v) {p : Fin D}
    (hp : p.val = GroupDFS.idx (par g) (G.degree g) (c g + 1)) (hb : par g = some p) :
    ∃ rest' c', DInv G root S (G.nbr g p) (some (G.rev g p)) rest' c' par ∧
      ∑ v, c' v = ∑ v, c v + 1 := by
  have hgr : g ≠ root := fun h => by rw [h, hI.parRoot] at hb; cases hb
  obtain ⟨b, hb', hbd⟩ := hI.parSome g (hI.occL g (by simp)) hgr
  have hbp : b = p := Option.some.inj (hb'.symm.trans hb)
  subst hbp
  have hcg : c g + 1 = G.degree g := by
    have := hp.symm; rw [hb] at this
    exact (GroupDFS.idx_some_eq_iff b hbd (hI.c_lt hconn hroom)).1 this
  obtain ⟨x, rest', rfl⟩ : ∃ x rest', rest = x :: rest' := by
    cases rest with
    | nil => exact absurd hI.stk hgr
    | cons x rest' => exact ⟨x, rest', rfl⟩
  obtain ⟨⟨b', hb'', -, hn, hr, h1⟩, hstk⟩ := hI.stk
  have hbb : b' = b := Option.some.inj (hb''.symm.trans hb)
  subst hbb
  have hnd := hI.nodup
  have hgx : g ≠ x := fun h => (List.nodup_cons.1 hnd).1 (by simp [h])
  have hgrest : g ∉ rest' := fun h => (List.nodup_cons.1 hnd).1 (by simp [h])
  let c' := Function.update c g (c g + 1)
  have hc'g : c' g = c g + 1 := Function.update_self _ _ _
  have hc'ne : ∀ v, v ≠ g → c' v = c v := fun v hv => Function.update_of_ne hv _ _
  rw [hn]
  refine ⟨rest', c', ⟨hI.parRoot, hI.parSome, ?_, (List.nodup_cons.1 hnd).2,
    fun v hv => hI.occL v (List.mem_cons_of_mem _ hv), ?_, ?_, ?_, ?_, ?_, ?_, hI.closPar,
    hI.conn⟩, sum_update_succ' c g⟩
  · exact cstk_congr _ hstk (fun _ _ => rfl)
      (fun v hv => hc'ne v (fun h => hgrest (h ▸ hv)))
  · right
    refine ⟨G.rev g b', rfl, ?_, ?_⟩
    · rw [hc'ne x (Ne.symm hgx)]; exact hr
    · intro _; rw [hc'ne x (Ne.symm hgx)]; exact h1
  · intro v
    by_cases hv : v = g
    · subst hv; rw [hc'g]; omega
    · rw [hc'ne v hv]; exact hI.cle v
  · intro v hv hvr
    have hvg : v ≠ g := fun h => hgrest (by
      subst h
      exact absurd hv (fun hm => (List.nodup_cons.1 hnd).1 hm))
    rw [hc'ne v hvg]; exact hI.cStack v (List.mem_cons_of_mem _ hv) hvr
  · intro v hv hvL
    by_cases hvg : v = g
    · subst hvg; rw [hc'g, hcg]
    · rw [hc'ne v hvg]
      exact hI.cFin v hv (by simp only [List.mem_cons, not_or] at hvL ⊢; exact ⟨hvg, hvL⟩)
  · intro v hv
    have hvg : v ≠ g := fun h => hv (by rw [h]; exact hI.occL g (by simp))
    rw [hc'ne v hvg]; exact hI.cZero v hv
  · intro v hv i hi1 hi q hq
    by_cases hvg : v = g
    · subst hvg
      rw [hc'g] at hi
      rcases Nat.lt_or_ge i (c v + 1) with hlt' | hge
      · exact hI.clos v hv i hi1 (by omega) q hq
      · have hi' : i = c v + 1 := by omega
        have hqp : q = b' := Fin.ext (by rw [hq, hi', ← hp])
        rw [hqp, hn]
        exact hI.occL x (by simp)
    · rw [hc'ne v hvg] at hi
      exact hI.clos v hv i hi1 hi q hq

/-- **The probe of a settled node** on the traversal data. -/
theorem DInv.visited {n D : ℕ} {G : PortGraph (Fin n) D} {root : Fin n} {S : Fin n → Prop}
    {g : Fin n} {e : Option (Fin D)} {rest : List (Fin n)} {c : Fin n → ℕ}
    {par : Fin n → Option (Fin D)} (hI : DInv G root S g e rest c par)
    (hconn : ∀ u v, Relation.ReflTransGen (PAdj G) u v)
    (hroom : ∃ v, ¬ S v) {p : Fin D}
    (hp : p.val = GroupDFS.idx (par g) (G.degree g) (c g + 1)) (hb : par g ≠ some p)
    (hu : S (G.nbr g p)) :
    ∃ c', DInv G root S g (some p) rest c' par ∧ ∑ v, c' v = ∑ v, c v + 1 := by
  have hnd := hI.nodup
  have hgrest : g ∉ rest := (List.nodup_cons.1 hnd).1
  let c' := Function.update c g (c g + 1)
  have hc'g : c' g = c g + 1 := Function.update_self _ _ _
  have hc'ne : ∀ v, v ≠ g → c' v = c v := fun v hv => Function.update_of_ne hv _ _
  refine ⟨c', ⟨hI.parRoot, hI.parSome, ?_, hnd, hI.occL, ?_, ?_, ?_, ?_, ?_, ?_, hI.closPar,
    hI.conn⟩, sum_update_succ' c g⟩
  · exact cstk_congr _ hI.stk (fun _ _ => rfl)
      (fun v hv => hc'ne v (fun h => hgrest (h ▸ hv)))
  · right
    exact ⟨p, rfl, by rw [hc'g]; exact hp, fun _ => by omega⟩
  · intro v
    by_cases hv : v = g
    · subst hv; rw [hc'g]; exact hI.c_lt hconn hroom
    · rw [hc'ne v hv]; exact hI.cle v
  · intro v hv hvr
    by_cases hvg : v = g
    · subst hvg; rw [hc'g]; exact hI.not_last hconn hroom hp hb hvr
    · rw [hc'ne v hvg]; exact hI.cStack v hv hvr
  · intro v hv hvL
    have hvg : v ≠ g := fun h => hvL (by simp [h])
    rw [hc'ne v hvg]; exact hI.cFin v hv hvL
  · intro v hv
    have hvg : v ≠ g := fun h => hv (by rw [h]; exact hI.occL g (by simp))
    rw [hc'ne v hvg]; exact hI.cZero v hv
  · intro v hv i hi1 hi q hq
    by_cases hvg : v = g
    · subst hvg
      rw [hc'g] at hi
      rcases Nat.lt_or_ge i (c v + 1) with hlt' | hge
      · exact hI.clos v hv i hi1 (by omega) q hq
      · have hi' : i = c v + 1 := by omega
        have hqp : q = p := Fin.ext (by rw [hq, hi', ← hp])
        rw [hqp]; exact hu
    · rw [hc'ne v hvg] at hi
      exact hI.clos v hv i hi1 hi q hq

/-- **The probe of a new node** on the traversal data: the new node is settled and pushed. -/
theorem DInv.new {n D : ℕ} {G : PortGraph (Fin n) D} {root : Fin n} {S : Fin n → Prop}
    {g : Fin n} {e : Option (Fin D)} {rest : List (Fin n)} {c : Fin n → ℕ}
    {par : Fin n → Option (Fin D)} (hI : DInv G root S g e rest c par)
    (hconn : ∀ u v, Relation.ReflTransGen (PAdj G) u v)
    (hroom : ∃ v, ¬ S v) {p : Fin D}
    (hp : p.val = GroupDFS.idx (par g) (G.degree g) (c g + 1)) (hb : par g ≠ some p)
    (hu : ¬ S (G.nbr g p)) :
    ∃ c' par', DInv G root (fun v => S v ∨ v = G.nbr g p) (G.nbr g p) (some (G.rev g p))
        (g :: rest) c' par' ∧ ∑ v, c' v = ∑ v, c v + 1 ∧
      (∀ v, v ≠ G.nbr g p → par' v = par v) ∧ par' (G.nbr g p) = some (G.rev g p) := by
  have hpd := hI.port_lt hconn hroom hp
  have hqd : (G.rev g p).val < G.degree (G.nbr g p) := G.rev_valid g p hpd
  have hocc : S g := hI.occL g (by simp)
  have hroot : S root := hI.occL root (cstk_root_mem _ hI.stk)
  have hug : G.nbr g p ≠ g := fun h => hu (by rw [h]; exact hocc)
  have huL : G.nbr g p ∉ g :: rest := fun h => hu (hI.occL _ h)
  have hur : G.nbr g p ≠ root := fun h => hu (by rw [h]; exact hroot)
  have hnd := hI.nodup
  have hgrest : g ∉ rest := (List.nodup_cons.1 hnd).1
  let c' := Function.update c g (c g + 1)
  have hc'g : c' g = c g + 1 := Function.update_self _ _ _
  have hc'ne : ∀ v, v ≠ g → c' v = c v := fun v hv => Function.update_of_ne hv _ _
  let par' := Function.update par (G.nbr g p) (some (G.rev g p))
  have hp'u : par' (G.nbr g p) = some (G.rev g p) := Function.update_self _ _ _
  have hp'ne : ∀ v, v ≠ G.nbr g p → par' v = par v := fun v hv => Function.update_of_ne hv _ _
  have hcu : c (G.nbr g p) = 0 := hI.cZero _ hu
  refine ⟨c', par', ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, sum_update_succ' c g,
    hp'ne, hp'u⟩
  · rw [hp'ne _ (Ne.symm hur)]; exact hI.parRoot
  · intro v hv hvr
    by_cases hvu : v = G.nbr g p
    · subst hvu; exact ⟨_, hp'u, hqd⟩
    · rw [hp'ne v hvu]
      exact hI.parSome v (hv.resolve_right hvu) hvr
  · refine ⟨⟨G.rev g p, hp'u, hqd, G.rev_spec g p hpd, ?_, ?_⟩, ?_⟩
    · rw [GroupDFS.rev_rev G g p hpd, hp'ne g (Ne.symm hug), hc'g]; exact hp
    · rw [hc'g]; omega
    · exact cstk_congr _ hI.stk (fun v hv => hp'ne v (fun h => huL (h ▸ hv)))
        (fun v hv => hc'ne v (fun h => hgrest (h ▸ hv)))
  · exact List.nodup_cons.2 ⟨huL, hnd⟩
  · intro v hv
    rcases List.mem_cons.1 hv with rfl | hv
    · exact Or.inr rfl
    · exact Or.inl (hI.occL v hv)
  · right
    refine ⟨G.rev g p, rfl, ?_, fun h => by rw [hp'u] at h; cases h⟩
    rw [hp'u, hc'ne _ hug, hcu, GroupDFS.idx_some, Nat.add_zero, Nat.mod_eq_of_lt hqd]
  · intro v
    by_cases hv : v = g
    · subst hv; rw [hc'g]; exact hI.c_lt hconn hroom
    · rw [hc'ne v hv]; exact hI.cle v
  · intro v hv hvr
    rcases List.mem_cons.1 hv with rfl | hv
    · rw [hc'ne _ hug, hcu]; omega
    · by_cases hvg : v = g
      · subst hvg; rw [hc'g]; exact hI.not_last hconn hroom hp hb hvr
      · rw [hc'ne v hvg]; exact hI.cStack v hv hvr
  · intro v hv hvL
    have hvu : v ≠ G.nbr g p := fun h => hvL (by simp [h])
    have hvL' : v ∉ g :: rest := fun h => hvL (List.mem_cons_of_mem _ h)
    have hvg : v ≠ g := fun h => hvL' (by simp [h])
    rw [hc'ne v hvg]; exact hI.cFin v (hv.resolve_right hvu) hvL'
  · intro v hv
    have hvg : v ≠ g := fun h => hv (Or.inl (by rw [h]; exact hocc))
    rw [hc'ne v hvg]; exact hI.cZero v (fun h => hv (Or.inl h))
  · intro v hv i hi1 hi q hq
    by_cases hvu : v = G.nbr g p
    · subst hvu; rw [hc'ne _ hug, hcu] at hi; omega
    · rw [hp'ne v hvu] at hq
      have hv' := hv.resolve_right hvu
      by_cases hvg : v = g
      · subst hvg
        rw [hc'g] at hi
        rcases Nat.lt_or_ge i (c v + 1) with hlt' | hge
        · exact Or.inl (hI.clos v hv' i hi1 (by omega) q hq)
        · have hi' : i = c v + 1 := by omega
          have hqp : q = p := Fin.ext (by rw [hq, hi', ← hp])
          rw [hqp]; exact Or.inr rfl
      · rw [hc'ne v hvg] at hi
        exact Or.inl (hI.clos v hv' i hi1 hi q hq)
  · intro v b hv hpb
    by_cases hvu : v = G.nbr g p
    · subst hvu
      rw [hp'u] at hpb
      cases hpb
      rw [G.rev_spec g p hpd]
      exact Or.inl hocc
    · rw [hp'ne v hvu] at hpb
      exact Or.inl (hI.closPar v b (hv.resolve_right hvu) hpb)
  · have hmono : ∀ v, S v → Relation.ReflTransGen
        (fun x y => (S x ∨ x = G.nbr g p) ∧ (S y ∨ y = G.nbr g p) ∧ PAdj G x y) root v := by
      intro v hv
      refine Relation.ReflTransGen.mono ?_ _ _ (hI.conn v hv)
      intro a b ⟨h1, h2, h3⟩
      exact ⟨Or.inl h1, Or.inl h2, h3⟩
    intro v hv
    rcases hv with hv' | rfl
    · exact hmono v hv'
    · exact (hmono g hocc).tail ⟨Or.inl hocc, Or.inr rfl, p, hpd, rfl⟩

/-- The scan count of a node is at most the number of its ports leading to settled nodes. -/
theorem DInv.c_le_ports {n D : ℕ} {G : PortGraph (Fin n) D} {root : Fin n} {S : Fin n → Prop}
    {g : Fin n} {e : Option (Fin D)} {rest : List (Fin n)} {c : Fin n → ℕ}
    {par : Fin n → Option (Fin D)} (hI : DInv G root S g e rest c par) (v : Fin n) :
    c v ≤ (Finset.univ.filter (fun p : Fin D => p.val < G.degree v ∧ S (G.nbr v p))).card := by
  by_cases hc : c v = 0
  · rw [hc]; exact Nat.zero_le _
  have hv : S v := by
    by_contra h; exact hc (hI.cZero v h)
  have hdeg : 0 < G.degree v := by have := hI.cle v; omega
  have hpar : ∀ b, par v = some b → b.val < G.degree v := by
    intro b hb
    by_cases hvr : v = root
    · rw [hvr, hI.parRoot] at hb; cases hb
    · obtain ⟨b', hb', hbd⟩ := hI.parSome v hv hvr
      rw [hb] at hb'; cases hb'; exact hbd
  let f : ℕ → Fin D := fun i => ⟨GroupDFS.idx (par v) (G.degree v) i,
    lt_of_lt_of_le (GroupDFS.idx_lt _ _ hdeg) (G.degree_le v)⟩
  calc c v = (Finset.Icc 1 (c v)).card := by simp
    _ ≤ _ := by
      apply Finset.card_le_card_of_injOn f
      · intro i hi
        rw [Finset.coe_Icc, Set.mem_Icc] at hi
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
        exact ⟨GroupDFS.idx_lt _ _ hdeg, hI.clos v hv i hi.1 hi.2 (f i) rfl⟩
      · intro i hi j hj hij
        rw [Finset.coe_Icc, Set.mem_Icc] at hi hj
        exact GroupDFS.idx_inj (par v) hpar hi.1 (hi.2.trans (hI.cle v)) hj.1
          (hj.2.trans (hI.cle v)) (congrArg Fin.val hij)

/-- The scan count of a node is at most the number of settled nodes. -/
theorem DInv.c_le_card {n D : ℕ} {G : PortGraph (Fin n) D} {root : Fin n} {S : Fin n → Prop}
    {g : Fin n} {e : Option (Fin D)} {rest : List (Fin n)} {c : Fin n → ℕ}
    {par : Fin n → Option (Fin D)} (hI : DInv G root S g e rest c par) (v : Fin n) :
    c v ≤ (Finset.univ.filter S).card := by
  refine (hI.c_le_ports v).trans ?_
  apply Finset.card_le_card_of_injOn (fun p => G.nbr v p)
  · intro p hp
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    exact hp.2
  · intro p hp q hq h
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hp hq
    by_contra hne
    exact G.nbr_inj v p q hp.1 hq.1 hne h

/-- The total scan count is at most the number of settled nodes times any bound on the counts of
settled nodes. -/
theorem DInv.sum_le_card_mul {n D : ℕ} {G : PortGraph (Fin n) D} {root : Fin n}
    {S : Fin n → Prop} {g : Fin n} {e : Option (Fin D)} {rest : List (Fin n)} {c : Fin n → ℕ}
    {par : Fin n → Option (Fin D)} (hI : DInv G root S g e rest c par) (m : ℕ)
    (hm : ∀ v, S v → c v ≤ m) :
    ∑ v, c v ≤ (Finset.univ.filter S).card * m := by
  calc ∑ v, c v = ∑ v ∈ Finset.univ.filter S, c v := by
        rw [Finset.sum_filter_of_ne]
        intro v _ hv
        by_contra hs
        exact hv (hI.cZero v hs)
    _ ≤ ∑ _v ∈ Finset.univ.filter S, m :=
        Finset.sum_le_sum (fun v hv => hm v (Finset.mem_filter.1 hv).2)
    _ = (Finset.univ.filter S).card * m := by rw [Finset.sum_const, smul_eq_mul]

/-! ### The agents of the run -/

/-- The agent has crashed by round `t` (it does not act in round `t`). -/
def CRun.Dead {n D k : ℕ} (R : CRun n D k) (t : ℕ) (a : Fin k) : Prop :=
  a ∈ R.crashed ∧ R.tc a ≤ t

/-- The agent is settled. -/
def CRun.IsSet {n D k : ℕ} (R : CRun n D k) (t : ℕ) (a : Fin k) : Prop :=
  crole (R.lt t a) = .settled

/-- The agent is in the live group: not settled, not crashed. -/
def CRun.Grp {n D k : ℕ} (R : CRun n D k) (t : ℕ) (a : Fin k) : Prop :=
  ¬ R.IsSet t a ∧ ¬ R.Dead t a

/-- The node holds a settled agent. -/
def CRun.Occ {n D k : ℕ} (R : CRun n D k) (t : ℕ) (v : Fin n) : Prop :=
  ∃ a, R.pos t a = v ∧ R.IsSet t a

/-- The live group is empty and the settled agents are on pairwise distinct nodes. -/
def CRun.Final {n D k : ℕ} (R : CRun n D k) (t : ℕ) : Prop :=
  (∀ a, ¬ R.Grp t a) ∧ ∀ a b, R.IsSet t a → R.IsSet t b → R.pos t a = R.pos t b → a = b

theorem CRun.act_of {n D k : ℕ} (R : CRun n D k) {t : ℕ} {a : Fin k} (h : ¬ R.Dead t a) :
    a ∉ R.crashed ∨ t < R.tc a := by
  by_cases ha : a ∈ R.crashed
  · right; by_contra h2; exact h ⟨ha, by omega⟩
  · left; exact ha

theorem CRun.dead_step {n D k : ℕ} (R : CRun n D k) {t : ℕ} {a : Fin k} (h : R.Dead t a) :
    R.pos (t + 1) a = R.pos t a ∧ R.lt (t + 1) a = R.lt t a :=
  R.hfrozen t a h.1 h.2

theorem CRun.label_eq {n D k : ℕ} (R : CRun n D k) (t : ℕ) (i : Fin k) :
    (R.lt t i).label = some (R.lab i) := by
  induction t with
  | zero => exact R.hlab0 i
  | succ t ih =>
    by_cases hd : R.Dead t i
    · rw [(R.dead_step hd).2, ih]
    · rw [(R.hstep t i (R.act_of hd)).2, crule_label, ih]

theorem CRun.key_eq {n D k : ℕ} (R : CRun n D k) (t : ℕ) (i : Fin k) :
    ckey (R.lt t i) = R.lab i := by
  simp [ckey, R.label_eq]

theorem CRun.forall_O {n D k : ℕ} (R : CRun n D k) {t : ℕ} {i : Fin k} {P : CMem D → Prop} :
    (∀ m ∈ R.O t i, P m) ↔ ∀ a, a ≠ i → R.pos t a = R.pos t i → P (R.lt t a) := by
  constructor
  · intro h a ha hp
    exact h _ ((R.hO t i _).2 ⟨a, ha, hp, rfl⟩)
  · intro h m hm
    obtain ⟨a, ha, hp, rfl⟩ := (R.hO t i m).1 hm
    exact h a ha hp

theorem CRun.settled_step {n D k : ℕ} (R : CRun n D k) {t : ℕ} {a : Fin k} (h : R.IsSet t a) :
    R.pos (t + 1) a = R.pos t a ∧ R.lt (t + 1) a = R.lt t a := by
  by_cases hd : R.Dead t a
  · exact R.dead_step hd
  · obtain ⟨hp, hl⟩ := R.hstep t a (R.act_of hd)
    rw [crule_settled h] at hp hl
    exact ⟨hp, hl⟩

theorem CRun.isSet_succ {n D k : ℕ} (R : CRun n D k) {t : ℕ} {a : Fin k} (h : R.IsSet t a) :
    R.IsSet (t + 1) a := by
  have h2 := (R.settled_step h).2
  unfold CRun.IsSet at h ⊢
  rw [h2]; exact h

theorem CRun.settled_le {n D k : ℕ} (R : CRun n D k) {t : ℕ} {a : Fin k} (h : R.IsSet t a) :
    ∀ s, t ≤ s → R.IsSet s a ∧ R.pos s a = R.pos t a ∧ R.lt s a = R.lt t a := by
  intro s hs
  induction s, hs using Nat.le_induction with
  | base => exact ⟨h, rfl, rfl⟩
  | succ s _ ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    obtain ⟨h4, h5⟩ := R.settled_step h1
    exact ⟨R.isSet_succ h1, h4.trans h2, h5.trans h3⟩

theorem CRun.isSet_of_eq {n D k : ℕ} (R : CRun n D k) {t : ℕ} {a : Fin k}
    {e : Option (Fin D)} {l : Option ℕ} (h : R.lt t a = cmk D .settled e l) : R.IsSet t a := by
  unfold CRun.IsSet; rw [h, crole_cmk]

theorem CRun.not_isSet_of {n D k : ℕ} (R : CRun n D k) {t : ℕ} {a : Fin k} {r : CRole}
    {e : Option (Fin D)} {l : Option ℕ} (h : R.lt t a = cmk D r e l) (hr : r ≠ .settled) :
    ¬ R.IsSet t a := by
  unfold CRun.IsSet; rw [h, crole_cmk]; exact hr

theorem CRun.not_isSet_of_live {n D k : ℕ} (R : CRun n D k) {t : ℕ} {a : Fin k} {p : Bool}
    (h : LiveAt p (R.lt t a)) : ¬ R.IsSet t a := by
  unfold CRun.IsSet
  rcases h with h | h <;> rw [h] <;> exact fun h' => CRole.noConfusion h'

theorem CRun.grp_of_succ {n D k : ℕ} (R : CRun n D k) {s : ℕ} {a : Fin k}
    (h : R.Grp (s + 1) a) : R.Grp s a :=
  ⟨fun hs => h.1 (R.isSet_succ hs), fun hd => h.2 ⟨hd.1, Nat.le_succ_of_le hd.2⟩⟩

theorem CRun.occ_iff_of {n D k : ℕ} (R : CRun n D k) {t t' : ℕ}
    (hset : ∀ a, R.IsSet t' a ↔ R.IsSet t a)
    (hpos : ∀ a, R.IsSet t a → R.pos t' a = R.pos t a) (v : Fin n) :
    R.Occ t' v ↔ R.Occ t v := by
  constructor
  · rintro ⟨a, hp, ha⟩
    have ha' := (hset a).1 ha
    exact ⟨a, (hpos a ha').symm.trans hp, ha'⟩
  · rintro ⟨a, hp, ha⟩
    exact ⟨a, (hpos a ha).trans hp, (hset a).2 ha⟩

/-- A round in which every live group agent moves to `w` without settling. -/
theorem CRun.nosettle {n D k : ℕ} (R : CRun n D k) {s : ℕ} {w : Fin n}
    (hmv : ∀ a, R.Grp s a → R.pos (s + 1) a = w ∧ ¬ R.IsSet (s + 1) a) :
    (∀ a, R.IsSet (s + 1) a ↔ R.IsSet s a) ∧
    (∀ a, R.IsSet s a → R.pos (s + 1) a = R.pos s a ∧ R.lt (s + 1) a = R.lt s a) ∧
    (∀ a, R.Dead (s + 1) a → ¬ R.IsSet (s + 1) a →
      (R.Dead s a ∧ ¬ R.IsSet s a ∧ R.pos (s + 1) a = R.pos s a) ∨ R.pos (s + 1) a = w) := by
  refine ⟨fun a => ⟨fun h => ?_, fun h => R.isSet_succ h⟩, fun a h => R.settled_step h, ?_⟩
  · by_contra hs
    by_cases hd : R.Dead s a
    · apply hs
      have h2 := (R.dead_step hd).2
      unfold CRun.IsSet at h ⊢
      rw [← h2]; exact h
    · exact (hmv a ⟨hs, hd⟩).2 h
  · intro a hd hns
    have hns' : ¬ R.IsSet s a := fun h => hns (R.isSet_succ h)
    by_cases hd0 : R.Dead s a
    · exact Or.inl ⟨hd0, hns', (R.dead_step hd0).1⟩
    · exact Or.inr (hmv a ⟨hns', hd0⟩).1

theorem CRun.sp_none {n D k : ℕ} (R : CRun n D k) {t : ℕ} {a : Fin k}
    (h : ∀ b, b ≠ a → R.pos t b = R.pos t a → ¬ R.IsSet t b) :
    csettledPar (R.O t a) = none := by
  apply csettledPar_none
  rintro ⟨m, hm, hms⟩
  obtain ⟨b, hb, hpb, rfl⟩ := (R.hO t a m).1 hm
  exact h b hb hpb hms

theorem CRun.sp_at {n D k : ℕ} (R : CRun n D k) {t : ℕ} {a : Fin k} {x : Option (Fin D)}
    (hex : ∃ s, s ≠ a ∧ R.pos t s = R.pos t a ∧ R.IsSet t s)
    (hall : ∀ s, s ≠ a → R.pos t s = R.pos t a → R.IsSet t s → cent (R.lt t s) = x) :
    csettledPar (R.O t a) = some x := by
  apply csettledPar_some
  · obtain ⟨s, hs, hps, hss⟩ := hex
    exact ⟨R.lt t s, (R.hO t a _).2 ⟨s, hs, hps, rfl⟩, hss⟩
  · intro m hm hms
    obtain ⟨b, hb, hpb, rfl⟩ := (R.hO t a m).1 hm
    exact hall b hb hpb hms

/-- The agent of smallest label among those of `P`. -/
theorem CRun.exists_min {n D k : ℕ} (R : CRun n D k) (P : Fin k → Prop) (h : ∃ a, P a) :
    ∃ i0, P i0 ∧ ∀ a, P a → a ≠ i0 → R.lab i0 < R.lab a := by
  obtain ⟨i0, hi0, hmin⟩ := (Finset.univ.filter P).exists_min_image R.lab
    (by obtain ⟨a, ha⟩ := h; exact ⟨a, by simp [ha]⟩)
  refine ⟨i0, (Finset.mem_filter.1 hi0).2, fun a ha hne => lt_of_le_of_ne
    (hmin a (by simp [ha])) (fun heq => hne (R.hlab heq).symm)⟩

/-- **The settle round**: the live group stands, live-looking, on a node `u` without a settled
agent.  Either the live agent of smallest label settles and the others wait, or a crashed agent
looking live with a smaller label stands on `u` and everybody waits. -/
theorem CRun.settle_round {n D k : ℕ} (R : CRun n D k) {s : ℕ} {u : Fin n}
    {x : Option (Fin D)}
    (hgrp : ∀ a, R.Grp s a →
      R.pos s a = u ∧ LiveAt (Nat.bodd s) (R.lt s a) ∧ cent (R.lt s a) = x)
    (hfree : ∀ a, R.IsSet s a → R.pos s a ≠ u) (hne : ∃ a, R.Grp s a) :
    (∃ i0, R.Grp s i0 ∧ R.pos (s + 1) i0 = u ∧
      R.lt (s + 1) i0 = cmk D .settled x (some (R.lab i0)) ∧
      ∀ a, R.Grp s a → a ≠ i0 → R.pos (s + 1) a = u ∧
        R.lt (s + 1) a = cmk D (.explore (Nat.bodd (s + 1))) x (some (R.lab a))) ∨
    ((∃ f, R.Dead s f ∧ R.pos s f = u ∧ LiveAt (Nat.bodd s) (R.lt s f)) ∧
      ∀ a, R.Grp s a → R.pos (s + 1) a = u ∧
        R.lt (s + 1) a = cmk D (.explore (Nat.bodd (s + 1))) x (some (R.lab a))) := by
  obtain ⟨i0, hi0, hmin⟩ := R.exists_min (R.Grp s) hne
  have hsp : ∀ a, R.Grp s a → csettledPar (R.O s a) = none := by
    intro a ha
    apply R.sp_none
    intro b _ hpb hbs
    exact hfree b hbs (hpb.trans (hgrp a ha).1)
  have hrule : ∀ a, R.Grp s a → R.pos (s + 1) a = R.pos s a ∧
      R.lt (s + 1) a = (settleOrWait D (Nat.bodd s) (R.lt s a) (R.O s a)).1 := by
    intro a ha
    obtain ⟨h1, h2⟩ := R.hstep s a (R.act_of ha.2)
    rw [crule_free (hgrp a ha).2.1 (hsp a ha)] at h1 h2
    exact ⟨by rw [h1, settleOrWait_snd, moveTo_stay], h2⟩
  by_cases hblk : ∃ f, R.Dead s f ∧ R.pos s f = u ∧ LiveAt (Nat.bodd s) (R.lt s f) ∧
      R.lab f < R.lab i0
  · right
    obtain ⟨f, hfd, hfp, hfl, hflt⟩ := hblk
    refine ⟨⟨f, hfd, hfp, hfl⟩, fun a ha => ?_⟩
    have hn : ¬ ∀ m ∈ R.O s a, LiveAt (Nat.bodd s) m → ckey (R.lt s a) < ckey m := by
      intro h
      rw [R.forall_O] at h
      have h1 := h f (fun hfa => ha.2 (hfa ▸ hfd)) (by rw [hfp, (hgrp a ha).1]) hfl
      rw [R.key_eq, R.key_eq] at h1
      have h2 : R.lab i0 ≤ R.lab a := by
        by_cases hai : a = i0
        · rw [hai]
        · exact (hmin a ha hai).le
      omega
    obtain ⟨h1, h2⟩ := hrule a ha
    rw [settleOrWait_wait hn] at h2
    refine ⟨h1.trans (hgrp a ha).1, ?_⟩
    rw [h2, (hgrp a ha).2.2, R.label_eq, cbodd_succ]
  · left
    have hc0 : ∀ m ∈ R.O s i0, LiveAt (Nat.bodd s) m → ckey (R.lt s i0) < ckey m := by
      rw [R.forall_O]
      intro b hb hpb hlb
      rw [R.key_eq, R.key_eq]
      have hbs : ¬ R.IsSet s b := R.not_isSet_of_live hlb
      by_cases hbd : R.Dead s b
      · have h1 : ¬ R.lab b < R.lab i0 := fun hlt =>
          hblk ⟨b, hbd, hpb.trans (hgrp i0 hi0).1, hlb, hlt⟩
        have h2 : R.lab b ≠ R.lab i0 := fun h => hb (R.hlab h)
        omega
      · exact hmin b ⟨hbs, hbd⟩ hb
    refine ⟨i0, hi0, (hrule i0 hi0).1.trans (hgrp i0 hi0).1, ?_, ?_⟩
    · rw [(hrule i0 hi0).2, settleOrWait_settle hc0, (hgrp i0 hi0).2.2, R.label_eq]
    · intro a ha hai
      have hn : ¬ ∀ m ∈ R.O s a, LiveAt (Nat.bodd s) m → ckey (R.lt s a) < ckey m := by
        intro h
        rw [R.forall_O] at h
        have h1 := h i0 (Ne.symm hai) (by rw [(hgrp i0 hi0).1, (hgrp a ha).1])
          (hgrp i0 hi0).2.1
        rw [R.key_eq, R.key_eq] at h1
        have h2 := hmin a ha hai
        omega
      obtain ⟨h1, h2⟩ := hrule a ha
      rw [settleOrWait_wait hn] at h2
      refine ⟨h1.trans (hgrp a ha).1, ?_⟩
      rw [h2, (hgrp a ha).2.2, R.label_eq, cbodd_succ]

/-! ### The invariant of the rounds at which the live group explores -/

/-- **The invariant**: the traversal data for the settled nodes; the live group on `g` as explore
agents with the bit of the round and the register `e`; the settled agents on pairwise distinct
nodes with the parent ports `par`; a crashed agent that is not settled stands on a settled node. -/
structure CRun.EInv {n D k : ℕ} (R : CRun n D k) (t : ℕ) (g : Fin n) (e : Option (Fin D))
    (rest : List (Fin n)) (c : Fin n → ℕ) (par : Fin n → Option (Fin D)) : Prop where
  dinv : DInv R.G R.root (R.Occ t) g e rest c par
  grp : ∀ a, R.Grp t a →
    R.pos t a = g ∧ crole (R.lt t a) = .explore (Nat.bodd t) ∧ cent (R.lt t a) = e
  uniq : ∀ a b, R.IsSet t a → R.IsSet t b → R.pos t a = R.pos t b → a = b
  parEq : ∀ a, R.IsSet t a → cent (R.lt t a) = par (R.pos t a)
  deadOcc : ∀ a, R.Dead t a → ¬ R.IsSet t a → R.Occ t (R.pos t a)

theorem CRun.EInv.free_of_le {n D k : ℕ} {R : CRun n D k} {t : ℕ} {g : Fin n}
    {e : Option (Fin D)} {rest : List (Fin n)} {c : Fin n → ℕ} {par : Fin n → Option (Fin D)}
    (_hI : R.EInv t g e rest c par) (hkn : k ≤ n) (hne : ∃ a, R.Grp t a) :
    ∃ v, ¬ R.Occ t v := by
  by_contra hcon
  have hall : ∀ v, R.Occ t v := fun v => by
    by_contra hv; exact hcon ⟨v, hv⟩
  obtain ⟨a0, ha0⟩ := hne
  have hex : ∀ v, ∃ a, R.pos t a = v ∧ R.IsSet t a := hall
  let f : Fin n → Fin k := fun v => Classical.choose (hex v)
  have hf : ∀ v, R.pos t (f v) = v ∧ R.IsSet t (f v) := fun v => Classical.choose_spec (hex v)
  have hinj : Function.Injective f := by
    intro u v huv
    rw [← (hf u).1, ← (hf v).1, huv]
  have hsub : Finset.univ.image f ⊆ Finset.univ.erase a0 := by
    intro a ha
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 ha
    refine Finset.mem_erase.2 ⟨?_, Finset.mem_univ _⟩
    intro h
    exact ha0.1 (h ▸ (hf v).2)
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hinj, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, Finset.card_univ, Fintype.card_fin, Fintype.card_fin] at hcard
  have := R.hk
  omega

theorem CRun.EInv.sp {n D k : ℕ} {R : CRun n D k} {t : ℕ} {g : Fin n}
    {e : Option (Fin D)} {rest : List (Fin n)} {c : Fin n → ℕ} {par : Fin n → Option (Fin D)}
    (hI : R.EInv t g e rest c par) {a : Fin k} (ha : R.Grp t a) :
    csettledPar (R.O t a) = some (par g) := by
  obtain ⟨hpa, -, -⟩ := hI.grp a ha
  obtain ⟨s, hs, hsS⟩ := hI.dinv.occL g (by simp)
  apply R.sp_at
  · refine ⟨s, ?_, by rw [hs, hpa], hsS⟩
    rintro rfl; exact ha.1 hsS
  · intro b _ hpb hbs
    rw [hI.parEq b hbs, hpb, hpa]

/-- **The move of a live group agent** at an invariant round. -/
theorem CRun.EInv.move {n D k : ℕ} {R : CRun n D k} {t : ℕ} {g : Fin n}
    {e : Option (Fin D)} {rest : List (Fin n)} {c : Fin n → ℕ} {par : Fin n → Option (Fin D)}
    (hI : R.EInv t g e rest c par) (hroom : ∃ v, ¬ R.Occ t v) {p : Fin D}
    (hp : p.val = GroupDFS.idx (par g) (R.G.degree g) (c g + 1)) {a : Fin k} (ha : R.Grp t a) :
    R.pos (t + 1) a = R.G.nbr g p ∧
    R.lt (t + 1) a = cmk D (if par g = some p then CRole.explore (Nat.bodd (t + 1))
      else CRole.probe (Nat.bodd (t + 1))) (some (R.G.rev g p)) (some (R.lab a)) := by
  obtain ⟨hpa, hr, he⟩ := hI.grp a ha
  have hpd : p.val < R.G.degree (R.pos t a) := by
    rw [hpa]; exact hI.dinv.port_lt R.hconn hroom hp
  have hrule := crule_explore (D := D) (deg := R.G.degree (R.pos t a))
    (arr := R.G.rev (R.pos t a)) (O := R.O t a) hr (hI.sp ha)
    (by rw [hpa, he, hI.dinv.next, hp]) hpd
  obtain ⟨h1, h2⟩ := R.hstep t a (R.act_of ha.2)
  rw [hrule] at h1 h2
  rw [hpa] at h1 h2
  refine ⟨h1, ?_⟩
  rw [h2, R.label_eq, cbodd_succ]

/-- **The backtrack**: one round. -/
theorem CRun.EInv.step_back {n D k : ℕ} {R : CRun n D k} {t : ℕ} {g : Fin n}
    {e : Option (Fin D)} {rest : List (Fin n)} {c : Fin n → ℕ} {par : Fin n → Option (Fin D)}
    (hI : R.EInv t g e rest c par) (hroom : ∃ v, ¬ R.Occ t v) {p : Fin D}
    (hp : p.val = GroupDFS.idx (par g) (R.G.degree g) (c g + 1)) (hb : par g = some p) :
    ∃ g' e' rest' c', R.EInv (t + 1) g' e' rest' c' par ∧ ∑ v, c' v = ∑ v, c v + 1 := by
  obtain ⟨rest', c', hD, hsum⟩ := hI.dinv.back R.hconn hroom hp hb
  have hmv : ∀ a, R.Grp t a → R.pos (t + 1) a = R.G.nbr g p ∧
      R.lt (t + 1) a = cmk D (.explore (Nat.bodd (t + 1))) (some (R.G.rev g p))
        (some (R.lab a)) := by
    intro a ha
    obtain ⟨h1, h2⟩ := hI.move hroom hp ha
    simp only [hb, ↓reduceIte] at h2
    exact ⟨h1, h2⟩
  obtain ⟨hset, hkeep, hdead⟩ := R.nosettle (s := t) (w := R.G.nbr g p)
    (fun a ha => ⟨(hmv a ha).1, R.not_isSet_of (hmv a ha).2 (CRole.explore_ne _)⟩)
  have hocc : ∀ v, R.Occ (t + 1) v ↔ R.Occ t v :=
    R.occ_iff_of hset (fun a ha => (hkeep a ha).1)
  refine ⟨R.G.nbr g p, some (R.G.rev g p), rest', c', ⟨hD.congrS hocc, ?_, ?_, ?_, ?_⟩, hsum⟩
  · intro a ha
    obtain ⟨h1, h2⟩ := hmv a (R.grp_of_succ ha)
    exact ⟨h1, by rw [h2, crole_cmk], by rw [h2, cent_cmk]⟩
  · intro a b ha hb hab
    have ha' := (hset a).1 ha
    have hb' := (hset b).1 hb
    exact hI.uniq a b ha' hb' (by rw [← (hkeep a ha').1, ← (hkeep b hb').1]; exact hab)
  · intro a ha
    have ha' := (hset a).1 ha
    rw [(hkeep a ha').2, (hkeep a ha').1]; exact hI.parEq a ha'
  · intro a hd hns
    rcases hdead a hd hns with ⟨hd0, hns0, hpos⟩ | hpos
    · rw [hocc, hpos]; exact hI.deadOcc a hd0 hns0
    · rw [hpos]; exact (hD.congrS hocc).occL _ (by simp)

/-- **The probe of a settled node**: two rounds. -/
theorem CRun.EInv.step_visited {n D k : ℕ} {R : CRun n D k} {t : ℕ} {g : Fin n}
    {e : Option (Fin D)} {rest : List (Fin n)} {c : Fin n → ℕ} {par : Fin n → Option (Fin D)}
    (hI : R.EInv t g e rest c par) (hroom : ∃ v, ¬ R.Occ t v) {p : Fin D}
    (hp : p.val = GroupDFS.idx (par g) (R.G.degree g) (c g + 1)) (hb : par g ≠ some p)
    (hu : R.Occ t (R.G.nbr g p)) :
    ∃ g' e' rest' c', R.EInv (t + 1 + 1) g' e' rest' c' par ∧ ∑ v, c' v = ∑ v, c v + 1 := by
  obtain ⟨c', hD, hsum⟩ := hI.dinv.visited R.hconn hroom hp hb hu
  have hpd := hI.dinv.port_lt R.hconn hroom hp
  have hmv1 : ∀ a, R.Grp t a → R.pos (t + 1) a = R.G.nbr g p ∧
      R.lt (t + 1) a = cmk D (.probe (Nat.bodd (t + 1))) (some (R.G.rev g p))
        (some (R.lab a)) := by
    intro a ha
    obtain ⟨h1, h2⟩ := hI.move hroom hp ha
    simp only [hb, ↓reduceIte] at h2
    exact ⟨h1, h2⟩
  obtain ⟨hset1, hkeep1, hdead1⟩ := R.nosettle (s := t) (w := R.G.nbr g p)
    (fun a ha => ⟨(hmv1 a ha).1, R.not_isSet_of (hmv1 a ha).2 (CRole.probe_ne _)⟩)
  have hocc1 : ∀ v, R.Occ (t + 1) v ↔ R.Occ t v :=
    R.occ_iff_of hset1 (fun a ha => (hkeep1 a ha).1)
  have hmv2 : ∀ a, R.Grp (t + 1) a → R.pos (t + 1 + 1) a = g ∧
      R.lt (t + 1 + 1) a = cmk D (.explore (Nat.bodd (t + 1 + 1))) (some p)
        (some (R.lab a)) := by
    intro a ha
    have ha0 := R.grp_of_succ ha
    obtain ⟨hpa, hla⟩ := hmv1 a ha0
    have hsp : csettledPar (R.O (t + 1) a) = some (par (R.G.nbr g p)) := by
      obtain ⟨s, hs, hsS⟩ := (hocc1 _).2 hu
      apply R.sp_at
      · refine ⟨s, ?_, by rw [hs, hpa], hsS⟩
        rintro rfl; exact ha.1 hsS
      · intro b _ hpb hbs
        have hb0 := (hset1 b).1 hbs
        rw [(hkeep1 b hb0).2, hI.parEq b hb0, ← (hkeep1 b hb0).1, hpb, hpa]
    have hr : crole (R.lt (t + 1) a) = .probe (Nat.bodd (t + 1)) := by rw [hla, crole_cmk]
    have he : cent (R.lt (t + 1) a) = some (R.G.rev g p) := by rw [hla, cent_cmk]
    obtain ⟨h1, h2⟩ := R.hstep (t + 1) a (R.act_of ha.2)
    rw [crule_probe_back hr hsp he, hpa] at h1 h2
    refine ⟨h1.trans (R.G.rev_spec g p hpd), ?_⟩
    rw [h2, R.label_eq, GroupDFS.rev_rev R.G g p hpd, cbodd_succ (t + 1)]
  obtain ⟨hset2, hkeep2, hdead2⟩ := R.nosettle (s := t + 1) (w := g)
    (fun a ha => ⟨(hmv2 a ha).1, R.not_isSet_of (hmv2 a ha).2 (CRole.explore_ne _)⟩)
  have hocc2 : ∀ v, R.Occ (t + 1 + 1) v ↔ R.Occ t v := fun v =>
    (R.occ_iff_of hset2 (fun a ha => (hkeep2 a ha).1) v).trans (hocc1 v)
  refine ⟨g, some p, rest, c', ⟨hD.congrS hocc2, ?_, ?_, ?_, ?_⟩, hsum⟩
  · intro a ha
    obtain ⟨h1, h2⟩ := hmv2 a (R.grp_of_succ ha)
    exact ⟨h1, by rw [h2, crole_cmk], by rw [h2, cent_cmk]⟩
  · intro a b ha hb hab
    have ha1 := (hset2 a).1 ha
    have hb1 := (hset2 b).1 hb
    have ha0 := (hset1 a).1 ha1
    have hb0 := (hset1 b).1 hb1
    exact hI.uniq a b ha0 hb0 (by
      rw [← (hkeep1 a ha0).1, ← (hkeep1 b hb0).1, ← (hkeep2 a ha1).1, ← (hkeep2 b hb1).1]
      exact hab)
  · intro a ha
    have ha1 := (hset2 a).1 ha
    have ha0 := (hset1 a).1 ha1
    rw [(hkeep2 a ha1).2, (hkeep2 a ha1).1, (hkeep1 a ha0).2, (hkeep1 a ha0).1]
    exact hI.parEq a ha0
  · intro a hd hns
    rcases hdead2 a hd hns with ⟨hd1, hns1, hpos1⟩ | hpos1
    · rw [hocc2, hpos1]
      rcases hdead1 a hd1 hns1 with ⟨hd0, hns0, hpos0⟩ | hpos0
      · rw [hpos0]; exact hI.deadOcc a hd0 hns0
      · rw [hpos0]; exact hu
    · rw [hpos1]; exact (hocc2 g).2 (hI.dinv.occL g (by simp))

/-- **After a settle round** on the newly probed node `u`: the invariant holds again, with `u`
pushed on the stack. -/
theorem CRun.EInv.after_settle {n D k : ℕ} {R : CRun n D k} {t : ℕ} {g : Fin n}
    {e : Option (Fin D)} {rest : List (Fin n)} {c : Fin n → ℕ} {par : Fin n → Option (Fin D)}
    (hI : R.EInv t g e rest c par) {u : Fin n} (hu : ¬ R.Occ t u) {x : Option (Fin D)}
    {rest' : List (Fin n)} {c' : Fin n → ℕ} {par' : Fin n → Option (Fin D)}
    (hD : DInv R.G R.root (fun v => R.Occ t v ∨ v = u) u x rest' c' par')
    (hpne : ∀ v, v ≠ u → par' v = par v) (hpu : par' u = x) {s : ℕ}
    (H1 : ∀ a, R.IsSet s a ↔ R.IsSet t a)
    (H1' : ∀ a, R.IsSet t a → R.pos s a = R.pos t a ∧ R.lt s a = R.lt t a)
    (H2 : ∀ a, R.Dead s a → ¬ R.IsSet s a → R.Occ t (R.pos s a) ∨ R.pos s a = u)
    (HA : ∃ i0, R.Grp s i0 ∧ R.pos (s + 1) i0 = u ∧
      R.lt (s + 1) i0 = cmk D .settled x (some (R.lab i0)) ∧
      ∀ a, R.Grp s a → a ≠ i0 → R.pos (s + 1) a = u ∧
        R.lt (s + 1) a = cmk D (.explore (Nat.bodd (s + 1))) x (some (R.lab a))) :
    R.EInv (s + 1) u x rest' c' par' := by
  obtain ⟨i0, -, hpi0, hli0, hoth⟩ := HA
  have hold : ∀ a, R.IsSet t a →
      R.IsSet (s + 1) a ∧ R.pos (s + 1) a = R.pos t a ∧ R.lt (s + 1) a = R.lt t a := by
    intro a ha
    have has := (H1 a).2 ha
    obtain ⟨h1, h2⟩ := R.settled_step has
    exact ⟨R.isSet_succ has, h1.trans (H1' a ha).1, h2.trans (H1' a ha).2⟩
  have hset2 : ∀ a, R.IsSet (s + 1) a ↔ R.IsSet t a ∨ a = i0 := by
    intro a
    constructor
    · intro h
      by_cases ha : R.IsSet s a
      · exact Or.inl ((H1 a).1 ha)
      · by_cases hd : R.Dead s a
        · exfalso
          apply ha
          have h2 := (R.dead_step hd).2
          unfold CRun.IsSet at h ⊢
          rw [← h2]; exact h
        · by_cases hai : a = i0
          · exact Or.inr hai
          · exact absurd h (R.not_isSet_of (hoth a ⟨ha, hd⟩ hai).2 (CRole.explore_ne _))
    · rintro (h | rfl)
      · exact (hold a h).1
      · exact R.isSet_of_eq hli0
  have hfree : ∀ a, R.IsSet t a → R.pos t a ≠ u := fun a ha h => hu ⟨a, h, ha⟩
  have hocc2 : ∀ v, R.Occ (s + 1) v ↔ (R.Occ t v ∨ v = u) := by
    intro v
    constructor
    · rintro ⟨a, hpa, ha⟩
      rcases (hset2 a).1 ha with ha' | rfl
      · exact Or.inl ⟨a, (hold a ha').2.1.symm.trans hpa, ha'⟩
      · exact Or.inr (hpa.symm.trans hpi0)
    · rintro (⟨a, hpa, ha⟩ | rfl)
      · exact ⟨a, (hold a ha).2.1.trans hpa, (hold a ha).1⟩
      · exact ⟨i0, hpi0, (hset2 i0).2 (Or.inr rfl)⟩
  refine ⟨hD.congrS hocc2, ?_, ?_, ?_, ?_⟩
  · intro a ha
    have hai : a ≠ i0 := fun h => ha.1 ((hset2 a).2 (Or.inr h))
    obtain ⟨h1, h2⟩ := hoth a (R.grp_of_succ ha) hai
    exact ⟨h1, by rw [h2, crole_cmk], by rw [h2, cent_cmk]⟩
  · intro a b ha hb hab
    rcases (hset2 a).1 ha with ha' | rfl <;> rcases (hset2 b).1 hb with hb' | rfl
    · exact hI.uniq a b ha' hb' (by rw [← (hold a ha').2.1, ← (hold b hb').2.1]; exact hab)
    · exact absurd ((hold a ha').2.1.symm.trans (hab.trans hpi0)) (hfree a ha')
    · exact absurd ((hold b hb').2.1.symm.trans (hab.symm.trans hpi0)) (hfree b hb')
    · rfl
  · intro a ha
    rcases (hset2 a).1 ha with ha' | rfl
    · rw [(hold a ha').2.2, (hold a ha').2.1, hpne _ (hfree a ha')]; exact hI.parEq a ha'
    · rw [hli0, hpi0, hpu, cent_cmk]
  · intro a hd hns
    rw [hocc2]
    have hns0 : ¬ R.IsSet s a := fun h => hns (R.isSet_succ h)
    by_cases hd0 : R.Dead s a
    · rw [(R.dead_step hd0).1]
      exact H2 a hd0 hns0
    · have hai : a ≠ i0 := fun h => hns ((hset2 a).2 (Or.inr h))
      exact Or.inr (hoth a ⟨hns0, hd0⟩ hai).1

/-- **The probe of a new node**: two rounds, or three when the crashed agent dies there in the
probe round and looks live with the smallest label (then `tc = t + 1`). -/
theorem CRun.EInv.step_new {n D k : ℕ} {R : CRun n D k} {t : ℕ} {g : Fin n}
    {e : Option (Fin D)} {rest : List (Fin n)} {c : Fin n → ℕ} {par : Fin n → Option (Fin D)}
    (hI : R.EInv t g e rest c par) (hroom : ∃ v, ¬ R.Occ t v) {p : Fin D}
    (hp : p.val = GroupDFS.idx (par g) (R.G.degree g) (c g + 1)) (hb : par g ≠ some p)
    (hu : ¬ R.Occ t (R.G.nbr g p)) :
    R.Final (t + 1) ∨ ∃ t' g' e' rest' c' par',
      (t' = t + 1 + 1 ∨ (t' = t + 1 + 1 + 1 ∧ ∃ f ∈ R.crashed, R.tc f = t + 1)) ∧
      R.EInv t' g' e' rest' c' par' ∧ ∑ v, c' v = ∑ v, c v + 1 := by
  obtain ⟨c', par', hD, hsum, hpne, hpu⟩ := hI.dinv.new R.hconn hroom hp hb hu
  have hmv1 : ∀ a, R.Grp t a → R.pos (t + 1) a = R.G.nbr g p ∧
      R.lt (t + 1) a = cmk D (.probe (Nat.bodd (t + 1))) (some (R.G.rev g p))
        (some (R.lab a)) := by
    intro a ha
    obtain ⟨h1, h2⟩ := hI.move hroom hp ha
    simp only [hb, ↓reduceIte] at h2
    exact ⟨h1, h2⟩
  obtain ⟨hset1, hkeep1, hdead1⟩ := R.nosettle (s := t) (w := R.G.nbr g p)
    (fun a ha => ⟨(hmv1 a ha).1, R.not_isSet_of (hmv1 a ha).2 (CRole.probe_ne _)⟩)
  by_cases hne : ∃ a, R.Grp (t + 1) a
  swap
  · left
    refine ⟨fun a ha => hne ⟨a, ha⟩, ?_⟩
    intro a b ha hb hab
    have ha0 := (hset1 a).1 ha
    have hb0 := (hset1 b).1 hb
    exact hI.uniq a b ha0 hb0 (by rw [← (hkeep1 a ha0).1, ← (hkeep1 b hb0).1]; exact hab)
  right
  have hfree1 : ∀ a, R.IsSet (t + 1) a → R.pos (t + 1) a ≠ R.G.nbr g p := fun a ha h =>
    hu ⟨a, ((hkeep1 a ((hset1 a).1 ha)).1).symm.trans h, (hset1 a).1 ha⟩
  have hgrp1 : ∀ a, R.Grp (t + 1) a → R.pos (t + 1) a = R.G.nbr g p ∧
      LiveAt (Nat.bodd (t + 1)) (R.lt (t + 1) a) ∧
      cent (R.lt (t + 1) a) = some (R.G.rev g p) := by
    intro a ha
    obtain ⟨h1, h2⟩ := hmv1 a (R.grp_of_succ ha)
    exact ⟨h1, Or.inl (by rw [h2, crole_cmk]), by rw [h2, cent_cmk]⟩
  have hD1 : ∀ a, R.Dead (t + 1) a → ¬ R.IsSet (t + 1) a →
      R.Occ t (R.pos (t + 1) a) ∨ R.pos (t + 1) a = R.G.nbr g p := by
    intro a hd hns
    rcases hdead1 a hd hns with ⟨hd0, hns0, hpos⟩ | hpos
    · left; rw [hpos]; exact hI.deadOcc a hd0 hns0
    · right; exact hpos
  rcases R.settle_round hgrp1 hfree1 hne with hA | ⟨⟨f, hfd, hfpos, hflive⟩, hB⟩
  · exact ⟨t + 1 + 1, R.G.nbr g p, some (R.G.rev g p), g :: rest, c', par', Or.inl rfl,
      hI.after_settle hu hD hpne hpu hset1 hkeep1 hD1 hA, hsum⟩
  · have hf0 : ¬ R.Dead t f := by
      intro hd0
      have hns : ¬ R.IsSet (t + 1) f := R.not_isSet_of_live hflive
      have hns0 : ¬ R.IsSet t f := fun h => hns (R.isSet_succ h)
      apply hu
      rw [← hfpos, (R.dead_step hd0).1]
      exact hI.deadOcc f hd0 hns0
    have hftc : R.tc f = t + 1 := by
      have h1 := hfd.2
      have h2 : ¬ R.tc f ≤ t := fun h => hf0 ⟨hfd.1, h⟩
      omega
    have hmv2 : ∀ a, R.Grp (t + 1) a →
        R.pos (t + 1 + 1) a = R.G.nbr g p ∧ ¬ R.IsSet (t + 1 + 1) a :=
      fun a ha => ⟨(hB a ha).1, R.not_isSet_of (hB a ha).2 (CRole.explore_ne _)⟩
    obtain ⟨hset2, hkeep2, hdead2⟩ := R.nosettle hmv2
    have hfree2 : ∀ a, R.IsSet (t + 1 + 1) a → R.pos (t + 1 + 1) a ≠ R.G.nbr g p :=
      fun a ha h => hfree1 a ((hset2 a).1 ha) ((hkeep2 a ((hset2 a).1 ha)).1.symm.trans h)
    have hgrp2 : ∀ a, R.Grp (t + 1 + 1) a → R.pos (t + 1 + 1) a = R.G.nbr g p ∧
        LiveAt (Nat.bodd (t + 1 + 1)) (R.lt (t + 1 + 1) a) ∧
        cent (R.lt (t + 1 + 1) a) = some (R.G.rev g p) := by
      intro a ha
      obtain ⟨h1, h2⟩ := hB a (R.grp_of_succ ha)
      exact ⟨h1, Or.inr (by rw [h2, crole_cmk]), by rw [h2, cent_cmk]⟩
    have hne2 : ∃ a, R.Grp (t + 1 + 1) a := by
      obtain ⟨a, ha⟩ := hne
      refine ⟨a, (hmv2 a ha).2, fun hd => ?_⟩
      have haf : a = f := R.hsub hd.1 hfd.1
      apply ha.2
      rw [haf]; exact hfd
    have hD2 : ∀ a, R.Dead (t + 1 + 1) a → ¬ R.IsSet (t + 1 + 1) a →
        R.Occ t (R.pos (t + 1 + 1) a) ∨ R.pos (t + 1 + 1) a = R.G.nbr g p := by
      intro a hd hns
      rcases hdead2 a hd hns with ⟨hd1, hns1, hpos⟩ | hpos
      · rw [hpos]; exact hD1 a hd1 hns1
      · right; exact hpos
    have hset2' : ∀ a, R.IsSet (t + 1 + 1) a ↔ R.IsSet t a := fun a => (hset2 a).trans (hset1 a)
    have hkeep2' : ∀ a, R.IsSet t a →
        R.pos (t + 1 + 1) a = R.pos t a ∧ R.lt (t + 1 + 1) a = R.lt t a := by
      intro a ha
      have ha1 := (hset1 a).2 ha
      exact ⟨(hkeep2 a ha1).1.trans (hkeep1 a ha).1, (hkeep2 a ha1).2.trans (hkeep1 a ha).2⟩
    rcases R.settle_round hgrp2 hfree2 hne2 with hA2 | ⟨⟨f', hfd', -, hflive'⟩, -⟩
    · exact ⟨t + 1 + 1 + 1, R.G.nbr g p, some (R.G.rev g p), g :: rest, c', par',
        Or.inr ⟨rfl, f, hfd.1, hftc⟩,
        hI.after_settle hu hD hpne hpu hset2' hkeep2' hD2 hA2, hsum⟩
    · exfalso
      have hff : f' = f := R.hsub hfd'.1 hfd.1
      subst hff
      rw [(R.dead_step hfd).2, cbodd_succ] at hflive'
      exact liveAt_not hflive hflive'

/-- **One step of the traversal.** -/
theorem CRun.EInv.step {n D k : ℕ} {R : CRun n D k} {t : ℕ} {g : Fin n}
    {e : Option (Fin D)} {rest : List (Fin n)} {c : Fin n → ℕ} {par : Fin n → Option (Fin D)}
    (hI : R.EInv t g e rest c par) (hroom : ∃ v, ¬ R.Occ t v) :
    R.Final (t + 1) ∨ ∃ t' g' e' rest' c' par',
      (t' = t + 1 ∨ t' = t + 1 + 1 ∨ (t' = t + 1 + 1 + 1 ∧ ∃ f ∈ R.crashed, R.tc f = t + 1)) ∧
      R.EInv t' g' e' rest' c' par' ∧ ∑ v, c' v = ∑ v, c v + 1 := by
  have hdeg : 0 < R.G.degree g := by have := hI.dinv.c_lt R.hconn hroom; omega
  let p : Fin D := ⟨GroupDFS.idx (par g) (R.G.degree g) (c g + 1),
    lt_of_lt_of_le (GroupDFS.idx_lt _ _ hdeg) (R.G.degree_le g)⟩
  have hp : p.val = GroupDFS.idx (par g) (R.G.degree g) (c g + 1) := rfl
  by_cases hb : par g = some p
  · obtain ⟨g', e', rest', c', h1, h2⟩ := hI.step_back hroom hp hb
    exact Or.inr ⟨t + 1, g', e', rest', c', par, Or.inl rfl, h1, h2⟩
  · by_cases hu : R.Occ t (R.G.nbr g p)
    · obtain ⟨g', e', rest', c', h1, h2⟩ := hI.step_visited hroom hp hb hu
      exact Or.inr ⟨t + 1 + 1, g', e', rest', c', par, Or.inr (Or.inl rfl), h1, h2⟩
    · rcases hI.step_new hroom hp hb hu with h | ⟨t', g', e', rest', c', par', ht, h1, h2⟩
      · exact Or.inl h
      · refine Or.inr ⟨t', g', e', rest', c', par', ?_, h1, h2⟩
        rcases ht with h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)

/-- **The first rounds**: the live agent of smallest label settles on the root (one round later
when the crashed agent, dead from round `0`, looks live there with a smaller label). -/
theorem CRun.start {n D k : ℕ} (R : CRun n D k) :
    R.Final 0 ∨ (∃ g e rest c par, R.EInv 1 g e rest c par ∧ ∑ v, c v = 0) ∨
      ((∃ f ∈ R.crashed, R.tc f = 0) ∧
        ∃ g e rest c par, R.EInv 2 g e rest c par ∧ ∑ v, c v = 0) := by
  have hnot : ∀ a, ¬ R.IsSet 0 a := fun a h => by
    unfold CRun.IsSet at h; rw [(R.hinit a).1] at h; exact CRole.noConfusion h
  by_cases hne : ∃ a, R.Grp 0 a
  swap
  · left
    exact ⟨fun a ha => hne ⟨a, ha⟩, fun a _ ha => absurd ha (hnot a)⟩
  have hafter : ∀ s, (∀ a, ¬ R.IsSet s a) → (∀ a, R.Dead s a → R.pos s a = R.root) →
      (∃ i0, R.Grp s i0 ∧ R.pos (s + 1) i0 = R.root ∧
        R.lt (s + 1) i0 = cmk D .settled none (some (R.lab i0)) ∧
        ∀ a, R.Grp s a → a ≠ i0 → R.pos (s + 1) a = R.root ∧
          R.lt (s + 1) a = cmk D (.explore (Nat.bodd (s + 1))) none (some (R.lab a))) →
      R.EInv (s + 1) R.root none [] (fun _ => 0) (fun _ => none) := by
    rintro s hns hdr ⟨i0, -, hpi0, hli0, hoth⟩
    have hset1 : ∀ a, R.IsSet (s + 1) a ↔ a = i0 := by
      intro a
      constructor
      · intro h
        by_contra hai
        by_cases hd : R.Dead s a
        · apply hns a
          have h2 := (R.dead_step hd).2
          unfold CRun.IsSet at h ⊢
          rw [← h2]; exact h
        · exact R.not_isSet_of (hoth a ⟨hns a, hd⟩ hai).2 (CRole.explore_ne _) h
      · rintro rfl; exact R.isSet_of_eq hli0
    have hocc : ∀ v, R.Occ (s + 1) v ↔ v = R.root := by
      intro v
      constructor
      · rintro ⟨a, hpa, ha⟩
        rw [(hset1 a).1 ha] at hpa; exact hpa.symm.trans hpi0
      · rintro rfl; exact ⟨i0, hpi0, (hset1 i0).2 rfl⟩
    refine ⟨(dinv_init R.G R.root).congrS hocc, ?_, ?_, ?_, ?_⟩
    · intro a ha
      have hai : a ≠ i0 := fun h => ha.1 ((hset1 a).2 h)
      obtain ⟨h1, h2⟩ := hoth a (R.grp_of_succ ha) hai
      exact ⟨h1, by rw [h2, crole_cmk], by rw [h2, cent_cmk]⟩
    · intro a b ha hb _
      exact ((hset1 a).1 ha).trans ((hset1 b).1 hb).symm
    · intro a ha
      rw [(hset1 a).1 ha, hli0, cent_cmk]
    · intro a hd hns'
      rw [hocc]
      by_cases hd0 : R.Dead s a
      · rw [(R.dead_step hd0).1]; exact hdr a hd0
      · have hai : a ≠ i0 := fun h => hns' ((hset1 a).2 h)
        exact (hoth a ⟨hns a, hd0⟩ hai).1
  have hgrp0 : ∀ a, R.Grp 0 a →
      R.pos 0 a = R.root ∧ LiveAt (Nat.bodd 0) (R.lt 0 a) ∧ cent (R.lt 0 a) = none := by
    intro a _
    refine ⟨R.hroot a, Or.inl ?_, (R.hinit a).2⟩
    rw [(R.hinit a).1, Nat.bodd_zero]
  rcases R.settle_round hgrp0 (fun a ha => absurd ha (hnot a)) hne with
    hA | ⟨⟨f, hfd, -, hfl⟩, hB⟩
  · right; left
    exact ⟨R.root, none, [], fun _ => 0, fun _ => none,
      hafter 0 hnot (fun a _ => R.hroot a) hA, by simp⟩
  · right; right
    have hf0 : R.tc f = 0 := by have := hfd.2; omega
    have hB' : ∀ a, R.Grp 0 a → R.pos 1 a = R.root ∧
        R.lt 1 a = cmk D (.explore (Nat.bodd 1)) none (some (R.lab a)) := hB
    have hpos1 : ∀ a, R.pos 1 a = R.root ∧ ¬ R.IsSet 1 a := by
      intro a
      by_cases hd : R.Dead 0 a
      · have h1 : R.pos 1 a = R.pos 0 a := (R.dead_step hd).1
        have h2 : R.lt 1 a = R.lt 0 a := (R.dead_step hd).2
        refine ⟨h1.trans (R.hroot a), fun h => hnot a ?_⟩
        unfold CRun.IsSet at h ⊢
        rw [← h2]; exact h
      · obtain ⟨h1, h2⟩ := hB' a ⟨hnot a, hd⟩
        exact ⟨h1, R.not_isSet_of h2 (CRole.explore_ne _)⟩
    have hgrp1 : ∀ a, R.Grp 1 a →
        R.pos 1 a = R.root ∧ LiveAt (Nat.bodd 1) (R.lt 1 a) ∧ cent (R.lt 1 a) = none := by
      intro a ha
      obtain ⟨h1, h2⟩ := hB' a (R.grp_of_succ (s := 0) ha)
      exact ⟨h1, Or.inr (by rw [h2, crole_cmk]), by rw [h2, cent_cmk]⟩
    have hne1 : ∃ a, R.Grp 1 a := by
      obtain ⟨a, ha⟩ := hne
      refine ⟨a, (hpos1 a).2, fun hd => ?_⟩
      have haf : a = f := R.hsub hd.1 hfd.1
      apply ha.2
      rw [haf]; exact hfd
    rcases R.settle_round hgrp1 (fun a ha => absurd ha (hpos1 a).2) hne1 with
      hA1 | ⟨⟨f', hfd', -, hfl'⟩, -⟩
    · exact ⟨⟨f, hfd.1, hf0⟩, R.root, none, [], fun _ => 0, fun _ => none,
        hafter 1 (fun a => (hpos1 a).2) (fun a _ => (hpos1 a).1) hA1, by simp⟩
    · exfalso
      have hff : f' = f := R.hsub hfd'.1 hfd.1
      subst hff
      have h2 : R.lt 1 f' = R.lt 0 f' := (R.dead_step hfd).2
      have h3 : Nat.bodd 1 = !Nat.bodd 0 := rfl
      rw [h2, h3] at hfl'
      exact liveAt_not hfl hfl'

/-- **The live group is empty after at most `2 B + 6` rounds** when `k ≤ n` and `B` bounds the
total scan count of every invariant round. -/
theorem CRun.reach {n D k : ℕ} (R : CRun n D k) (hkn : k ≤ n) (B : ℕ)
    (hB : ∀ t g e rest c par, R.EInv t g e rest c par → ∑ v, c v ≤ B) :
    ∃ T, T ≤ 2 * B + 6 ∧ R.Final T := by
  have key : ∀ s, (∃ T, T ≤ 2 * s + 4 ∧ R.Final T) ∨
      ∃ t, (t ≤ 2 * s + 1 ∨ (t ≤ 2 * s + 2 ∧ ∃ f ∈ R.crashed, R.tc f < t)) ∧
        ∃ g e rest c par, R.EInv t g e rest c par ∧ ∑ v, c v = s := by
    intro s
    induction s with
    | zero =>
      rcases R.start with h | ⟨g, e, rest, c, par, hI, hs⟩ |
        ⟨⟨f, hf, hf0⟩, g, e, rest, c, par, hI, hs⟩
      · exact Or.inl ⟨0, by omega, h⟩
      · exact Or.inr ⟨1, Or.inl (by omega), g, e, rest, c, par, hI, hs⟩
      · exact Or.inr ⟨2, Or.inr ⟨by omega, f, hf, by omega⟩, g, e, rest, c, par, hI, hs⟩
    | succ s ih =>
      rcases ih with ⟨T, hT, hF⟩ | ⟨t, ht, g, e, rest, c, par, hI, hs⟩
      · exact Or.inl ⟨T, by omega, hF⟩
      · have htle : t ≤ 2 * s + 2 := by
          rcases ht with h | ⟨h, -⟩ <;> omega
        by_cases hne : ∃ a, R.Grp t a
        swap
        · exact Or.inl ⟨t, by omega, fun a ha => hne ⟨a, ha⟩, hI.uniq⟩
        have hroom : ∃ v, ¬ R.Occ t v := hI.free_of_le hkn hne
        rcases hI.step hroom with hF | ⟨t', g', e', rest', c', par', ht', hI', hs'⟩
        · exact Or.inl ⟨t + 1, by omega, hF⟩
        · refine Or.inr ⟨t', ?_, g', e', rest', c', par', hI', by omega⟩
          rcases ht' with rfl | rfl | ⟨rfl, f, hf, hft⟩
          · rcases ht with h | ⟨h, f, hf, hft⟩
            · exact Or.inl (by omega)
            · exact Or.inr ⟨by omega, f, hf, by omega⟩
          · rcases ht with h | ⟨h, f, hf, hft⟩
            · exact Or.inl (by omega)
            · exact Or.inr ⟨by omega, f, hf, by omega⟩
          · rcases ht with h | ⟨h, f', hf', hft'⟩
            · exact Or.inr ⟨by omega, f, hf, by omega⟩
            · have hff := R.hsub hf hf'
              subst hff
              omega
  rcases key (B + 1) with ⟨T, hT, hF⟩ | ⟨t, -, g, e, rest, c, par, hI, hs⟩
  · exact ⟨T, by omega, hF⟩
  · have := hB t g e rest c par hI; omega

/-- **Once the live group is empty, the agents that do not crash are on pairwise distinct nodes
and stay there.** -/
theorem CRun.Final.disperses {n D k : ℕ} {R : CRun n D k} {T : ℕ} (hF : R.Final T) :
    (∀ a b, a ∉ R.crashed → b ∉ R.crashed → a ≠ b → R.pos T a ≠ R.pos T b) ∧
    ∀ t, T ≤ t → ∀ a, a ∉ R.crashed → R.pos t a = R.pos T a := by
  have hset : ∀ a, a ∉ R.crashed → R.IsSet T a := fun a ha => by
    by_contra h; exact hF.1 a ⟨h, fun hd => ha hd.1⟩
  exact ⟨fun a b ha hb hab h => hab (hF.2 a b (hset a ha) (hset b hb) h),
    fun t ht a ha => (R.settled_le (hset a ha) t ht).2.1⟩

/-- The settled nodes are at most the agents. -/
theorem CRun.card_occ_le {n D k : ℕ} (R : CRun n D k) (t : ℕ) :
    (Finset.univ.filter (R.Occ t)).card ≤ k := by
  calc (Finset.univ.filter (R.Occ t)).card
      ≤ (Finset.univ.image (R.pos t)).card := by
        apply Finset.card_le_card
        intro v hv
        obtain ⟨a, ha, -⟩ := (Finset.mem_filter.1 hv).2
        exact Finset.mem_image.2 ⟨a, Finset.mem_univ _, ha⟩
    _ ≤ Finset.univ.card := Finset.card_image_le
    _ = k := by simp

/-- **The total scan count is at most `min (∑ deg) (min (k D) (k k))`.** -/
theorem CRun.EInv.sum_le {n D k : ℕ} {R : CRun n D k} {t : ℕ} {g : Fin n}
    {e : Option (Fin D)} {rest : List (Fin n)} {c : Fin n → ℕ} {par : Fin n → Option (Fin D)}
    (hI : R.EInv t g e rest c par) :
    ∑ v, c v ≤ min (∑ v, R.G.degree v) (min (k * D) (k * k)) := by
  have hcard := R.card_occ_le t
  have h1 : ∑ v, c v ≤ ∑ v, R.G.degree v := Finset.sum_le_sum (fun v _ => hI.dinv.cle v)
  have h2 : ∑ v, c v ≤ k * D :=
    (hI.dinv.sum_le_card_mul D (fun v _ => (hI.dinv.cle v).trans (R.G.degree_le v))).trans
      (Nat.mul_le_mul_right _ hcard)
  have h3 : ∑ v, c v ≤ k * k :=
    (hI.dinv.sum_le_card_mul _ (fun v _ => hI.dinv.c_le_card v)).trans
      (Nat.mul_le_mul hcard hcard)
  exact le_min h1 (le_min h2 h3)

/-- **The crash-tolerant group DFS disperses the agents that do not crash**, within
`2 min (∑ deg) (min (k D) (k k)) + 8` rounds, when `k ≤ n`. -/
theorem CRun.disperses {n D k : ℕ} (R : CRun n D k) (hkn : k ≤ n) :
    ∃ T, T ≤ 2 * min (∑ v, R.G.degree v) (min (k * D) (k * k)) + 8 ∧
      (∀ a b, a ∉ R.crashed → b ∉ R.crashed → a ≠ b → R.pos T a ≠ R.pos T b) ∧
      ∀ t, T ≤ t → ∀ a, a ∉ R.crashed → R.pos t a = R.pos T a := by
  obtain ⟨T, hT, hF⟩ := R.reach hkn _ (fun t g e rest c par hI => hI.sum_le)
  exact ⟨T, by omega, hF.disperses⟩

end MobilityMatters.Survey.Dispersion.CrashGroupDFS
