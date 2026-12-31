module

public import MobilityMatters.Assemble.GraphAgents.TemporalBudget
public import MobilityMatters.Formalization.TeamFromInstance.Core
public import MobilityMatters.Formalization.Bound.DynamicExploration.Temporal
public import MobilityMatters.Survey.DynamicExploration.Rows.Temporal
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Logic.Relation

@[expose] public section

/-!
# `2η` agents do not explore every temporal graph of `H(η)` ([Gotoh2021Dynamic] Theorem 3)

Hub task #7678 (29 Dec 2026). Source: [Gotoh2021Dynamic] Theorem 3, p. 5, proof pp. 5-6, Fig. 1:
"There exist temporally connected time-varying graphs G ∈ H(η) that cannot be explored by k = 2η
agents. The result holds even if nodes and/or agents have distinct IDs, the network is always
connected, the agents know n, m and k, and the scheduler is fully-synchronous."

**The instance.** `2η` stars, named by `Fin η × Bool`, each with a centre and three leaves, and a
node `u` (the hub). The leaves `0`, `1` of every star are joined to the hub, and the leaf `2` of the
star `(a, false)` is joined to the leaf `2` of the star `(a, true)`. One agent starts on every
centre. While an agent is on a leaf, the edge from that leaf out of its star is absent.

**The proof.** The agents of the model are anonymous and deterministic, and no two of them are
ever in the same star, so in every round all of them are in the same state: the run on one star,
`soloRun`, which speaks of the leaves by the port of the centre that leads to them and hence does
not depend on the numbering `σ` of the ports of the centres. If this run stays for ever on one
leaf from some round on, then `σ` makes it the leaf `2` (the paper's exchange of the leaves of a
finite agent, p. 6). So the edges between the leaves `0`, `1` and the hub are recurrent, only the
`η` edges between two stars can be transient, and the hub is never visited.

| source | Lean | status |
|---|---|---|
| the graph of Fig. 1, p. 6, with the port numbers | `portsV`, `ports`, `inst` | DEFINED |
| the adversary's snapshots, p. 5 | `snap`, `snaps` | DEFINED |
| the run on one star, p. 5 | `soloRun` | DEFINED |
| the leaf of a finite agent becomes the leaf `2`, p. 6 | `exists_numbering` | PROVED |
| the run of the model is the run on one star, for every order of Look-Compute (`OrderOk`) | `run_rel` | PROVED |
| the hub is never visited, for every order (`OrderOk`), p. 6 | `hub_not_visited` | PROVED |
| the temporal graph is in `H(η)`, p. 6 (hypothesis: `σ` as given by `exists_numbering`) | `snaps_reading` | PROVED |
| Theorem 3, p. 5, for every `η ≥ 1` | `temporalLower_two_eta` | PROVED (anonymous agents and nodes, no knowledge, Fsync) |
| the survey row of Theorem 3, p. 5: `Claims.dynamic_exploration.obligation_lb_Gotoh2021Dynamic_temporal_0_at_model` | `obligation_lb_Gotoh2021Dynamic_temporal_0_at_model` | PROVED (no hypothesis) |
| the survey row of the tight team, `2η` agents do not suffice and `2η + 1` do (Theorems 3 and 5): `Claims.dynamic_exploration.obligation_optimal_agents_temporal_at_model` | `obligation_optimal_agents_temporal_at_model` | PROVED (no hypothesis; Theorem 5 from `Rows/Temporal.lean`) |
| Theorem 3 with identifiers, or with knowledge of `n`, `m`, `k` | | NOT STATED (the model has neither) |
| Theorem 3, "the network is always connected" | | NOT STATED |
| fewer than `2η` agents (Theorem 6, "only if", p. 7) | | NOT STATED |

The only hypothesis of `temporalLower_two_eta` is `1 ≤ eta`. Its statement is the row
`Claims.dynamic_exploration.obligation_lb_Gotoh2021Dynamic_temporal_0_at_model`, written out at
`temporalBudgetModel` and `temporalQuantities`. The class of the statement is met: `TemporalBudget.questionOnT_met`.
-/

namespace MobilityMatters.Survey.DynamicExploration.Rows.TemporalLower

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Assemble.GraphAgents.TemporalBudget
open MobilityMatters.Graphs.AgentsRound

/-! ## The run of one agent on one star -/

/-- The state of one star: the place of its agent (`none`: the centre; `some q`: the leaf behind
the port `q` of the centre), its port, entry port and notebook, and the whiteboards. -/
structure Solo where
  /-- the place of the agent -/
  loc : Option (Fin 3)
  /-- the port the agent holds -/
  port : Option ℕ
  /-- the port the agent entered by -/
  entry : Option ℕ
  /-- the notebook of the agent -/
  notebook : ℕ
  /-- the whiteboards of the star -/
  board : Option (Fin 3) → ℕ

/-- The degree of a place of the star: three at the centre, two at a leaf. -/
def soloDeg : Option (Fin 3) → ℕ
  | none => 3
  | some _ => 2

/-- What the agent of the star sees: it is alone at its node. -/
def soloView (x : Solo) : TBView :=
  ⟨x.notebook, x.board x.loc, soloDeg x.loc, x.entry, x.port, ∅, 1⟩

/-- Look-Compute on one star. -/
def soloLC (u : TBProgram) (x : Solo) : Solo where
  loc := x.loc
  port := grant (soloDeg x.loc) ∅ x.port (u.compute (soloView x)).2.2
  entry := x.entry
  notebook := (u.compute (soloView x)).1
  board := Function.update x.board x.loc (u.compute (soloView x)).2.1

/-- The Move on one star, when the edge out of the star is absent at the leaf of the agent: place,
port and entry port. -/
def soloMv : Option (Fin 3) → Option ℕ → Option ℕ → Option (Fin 3) × Option ℕ × Option ℕ
  | l, none, en => (l, none, en)
  | none, some p, en => if h : p < 3 then (some ⟨p, h⟩, none, some 0) else (none, some p, en)
  | some q, some p, en => if p = 0 then (none, none, some q.val) else (some q, some p, en)

/-- The Move phase on one star. -/
def soloMove (x : Solo) : Solo where
  loc := (soloMv x.loc x.port x.entry).1
  port := (soloMv x.loc x.port x.entry).2.1
  entry := (soloMv x.loc x.port x.entry).2.2
  notebook := x.notebook
  board := x.board

/-- The run on one star, from the centre. -/
def soloRun (u : TBProgram) : ℕ → Solo
  | 0 => ⟨none, none, none, u.notebook0, fun _ => u.board0⟩
  | t + 1 => soloMove (soloLC u (soloRun u t))

/-- **The port numbers of the centres** (p. 6): some numbering `σ` of the leaves is such that the
agent is infinitely often away from the leaf `0`, and infinitely often away from the leaf `1`. -/
theorem exists_numbering (u : TBProgram) : ∃ σ : Equiv.Perm (Fin 3), ∀ j : Fin 3, j ≠ 2 →
    ∀ T, ∃ t, T ≤ t ∧ (soloRun u t).loc ≠ some (σ.symm j) := by
  by_cases h : ∃ q : Fin 3, ∃ T, ∀ t, T ≤ t → (soloRun u t).loc = some q
  · obtain ⟨q, T₀, hq⟩ := h
    refine ⟨Equiv.swap q 2, fun j hj T => ⟨max T T₀, le_max_left _ _, ?_⟩⟩
    rw [hq _ (le_max_right _ _)]
    intro he
    have h1 : q = (Equiv.swap q 2).symm j := Option.some.inj he
    have h2 : Equiv.swap q 2 q = j := (Equiv.eq_symm_apply _).1 h1
    rw [Equiv.swap_apply_left] at h2
    exact hj h2.symm
  · push Not at h
    exact ⟨Equiv.refl _, fun j _ T => h _ T⟩

/-! ## The graph of Fig. 1 -/

/-- The nodes: `none` is the hub `u`, `some (s, none)` the centre of the star `s`, and
`some (s, some j)` its leaf `j`. -/
abbrev Node (η : ℕ) := Option ((Fin η × Bool) × Option (Fin 3))

/-- The ports of the hub: one for each of the leaves `0`, `1` of each star. -/
noncomputable def hubPort (η : ℕ) : Fin (4 * η) ≃ (Fin η × Bool) × Fin 2 :=
  Fintype.equivOfCardEq (by simp; ring)

/-- The neighbour of a leaf outside its star. -/
def out {η : ℕ} (s : Fin η × Bool) (j : Fin 3) : Node η :=
  if j.val < 2 then none else some ((s.1, !s.2), some 2)

/-- The degrees. -/
def degV {η : ℕ} : Node η → ℕ
  | none => 4 * η
  | some (_, none) => 3
  | some (_, some _) => 2

/-- The neighbours: the port `p` of a centre leads to the leaf `σ p`; at a leaf, the port `0` leads to
the centre and the port `1` out of the star. A number that is no port leads nowhere. -/
noncomputable def nbrV {η : ℕ} (σ : Equiv.Perm (Fin 3)) : Node η → Fin (4 * η) → Node η
  | none, p => some ((hubPort η p).1, some (hubPort η p).2.castSucc)
  | some (s, none), p => if h : p.val < 3 then some (s, some (σ ⟨p.val, h⟩)) else some (s, none)
  | some (s, some j), p =>
    if p.val = 0 then some (s, none) else if p.val = 1 then out s j else some (s, some j)

/-- The reverse ports. -/
noncomputable def revV {η : ℕ} (hη : 1 ≤ η) (σ : Equiv.Perm (Fin 3)) :
    Node η → Fin (4 * η) → Fin (4 * η)
  | none, _ => ⟨1, by omega⟩
  | some (_, none), _ => ⟨0, by omega⟩
  | some (s, some j), p =>
    if p.val = 0 then ⟨(σ.symm j).val, by omega⟩
    else if h : j.val < 2 then (hubPort η).symm (s, ⟨j.val, h⟩) else ⟨1, by omega⟩

/-- The port graph on the named nodes. -/
noncomputable def portsV {η : ℕ} (hη : 1 ≤ η) (σ : Equiv.Perm (Fin 3)) :
    PortGraph (Node η) (4 * η) where
  degree := degV
  degree_le := by
    rintro (_ | ⟨s, _ | j⟩) <;> simp only [degV] <;> omega
  nbr := nbrV σ
  nbr_inj := by
    rintro (_ | ⟨s, _ | j⟩) p q hp hq hpq he
    · simp only [nbrV, Option.some.injEq, Prod.mk.injEq] at he
      exact hpq ((hubPort η).injective (Prod.ext he.1 (Fin.castSucc_injective _ he.2)))
    · simp only [degV] at hp hq
      simp only [nbrV, hp, hq, dite_eq_left, Option.some.injEq, Prod.mk.injEq, true_and] at he
      have := σ.injective he
      exact hpq (Fin.ext (by simpa using this))
    · simp only [degV] at hp hq
      have hne : p.val ≠ q.val := fun h => hpq (Fin.ext h)
      have ho : out s j ≠ some (s, none) := by unfold out; split_ifs <;> simp
      rcases (by omega : (p.val = 0 ∧ q.val = 1) ∨ (p.val = 1 ∧ q.val = 0)) with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · simp only [nbrV, h1, h2, ite_true, one_ne_zero, ite_false] at he
        exact ho he.symm
      · simp only [nbrV, h1, h2, ite_true, one_ne_zero, ite_false] at he
        exact ho he
  rev := revV hη σ
  rev_valid := by
    rintro (_ | ⟨s, _ | j⟩) p hp
    · exact Nat.one_lt_two
    · simp only [degV] at hp
      simp [nbrV, revV, degV, hp]
    · simp only [degV] at hp
      rcases (by omega : p.val = 0 ∨ p.val = 1) with h | h
      · simp only [nbrV, revV, h, ite_true, degV]; omega
      · by_cases hj : j.val < 2
        · simp only [nbrV, revV, h, one_ne_zero, ite_false, ite_true, out, hj, dite_eq_left, degV]
          exact Fin.isLt _
        · simp [nbrV, revV, h, out, hj, degV]
  rev_spec := by
    rintro (_ | ⟨s, _ | j⟩) p hp
    · have h2 : (hubPort η p).2.castSucc.val < 2 := (hubPort η p).2.isLt
      simp only [nbrV, revV, one_ne_zero, ite_false, ite_true, out, h2]
    · simp only [degV] at hp
      simp [nbrV, revV, hp]
    · simp only [degV] at hp
      rcases (by omega : p.val = 0 ∨ p.val = 1) with h | h
      · simp [nbrV, revV, h]
      · by_cases hj : j.val < 2
        · simp only [nbrV, revV, h, one_ne_zero, ite_false, ite_true, out, hj, dite_eq_left,
            Equiv.apply_symm_apply]
          rfl
        · have hj2 : j = 2 := by omega
          subst hj2
          simp [nbrV, revV, h, out]

/-- The footprint on the named nodes: two nodes are joined when a port of one leads to the other. -/
noncomputable def footV {η : ℕ} (hη : 1 ≤ η) (σ : Equiv.Perm (Fin 3)) : SimpleGraph (Node η) where
  Adj v w := ∃ p, p.val < (portsV hη σ).degree v ∧ (portsV hη σ).nbr v p = w
  symm := ⟨by
    rintro v w ⟨p, hp, rfl⟩
    exact ⟨_, (portsV hη σ).rev_valid v p hp, (portsV hη σ).rev_spec v p hp⟩⟩
  loopless := ⟨by
    rintro (_ | ⟨s, _ | j⟩) ⟨p, hp, h⟩
    · simp [portsV, nbrV] at h
    · simp only [portsV, degV] at hp
      simp [portsV, nbrV, hp] at h
    · simp only [portsV, degV] at hp h
      rcases (by omega : p.val = 0 ∨ p.val = 1) with h0 | h0
      · simp [nbrV, h0] at h
      · simp only [nbrV, h0, one_ne_zero, ite_false, ite_true, out] at h
        split_ifs at h
        have := congrArg (fun v : Node η => v.map (fun x => x.1.2)) h
        simp at this⟩

/-- A centre. -/
def IsCentre {η : ℕ} : Node η → Prop
  | some (_, none) => True
  | _ => False

/-- A leaf with an agent on it, when the agents are at the place `l` of their stars. -/
def Held {η : ℕ} (σ : Equiv.Perm (Fin 3)) (l : Option (Fin 3)) : Node η → Prop
  | some (_, some j) => l = some (σ.symm j)
  | _ => False

/-- The snapshot when the agents are at the place `l` of their stars: the edges of the centres, and
the other edges with no agent at an end. -/
noncomputable def snapV {η : ℕ} (hη : 1 ≤ η) (σ : Equiv.Perm (Fin 3)) (l : Option (Fin 3)) :
    SimpleGraph (Node η) where
  Adj v w := (footV hη σ).Adj v w ∧ (IsCentre v ∨ IsCentre w ∨ (¬ Held σ l v ∧ ¬ Held σ l w))
  symm := ⟨by
    rintro v w ⟨h, h'⟩
    exact ⟨h.symm, by tauto⟩⟩
  loopless := ⟨fun v h => (footV hη σ).loopless.irrefl v h.1⟩

theorem foot_centre {η : ℕ} (hη : 1 ≤ η) (σ : Equiv.Perm (Fin 3)) (s : Fin η × Bool) (j : Fin 3) :
    (footV hη σ).Adj (some (s, none)) (some (s, some j)) := by
  refine ⟨⟨(σ.symm j).val, by omega⟩, ?_, ?_⟩
  · simp only [portsV, degV]; omega
  · simp [portsV, nbrV]

theorem foot_out {η : ℕ} (hη : 1 ≤ η) (σ : Equiv.Perm (Fin 3)) (s : Fin η × Bool) (j : Fin 3) :
    (footV hη σ).Adj (some (s, some j)) (out s j) :=
  ⟨⟨1, by omega⟩, by simp [portsV, degV], by simp [portsV, nbrV]⟩

theorem snap_centre {η : ℕ} (hη : 1 ≤ η) (σ : Equiv.Perm (Fin 3)) (l : Option (Fin 3))
    (s : Fin η × Bool) (j : Fin 3) :
    (snapV hη σ l).Adj (some (s, none)) (some (s, some j)) :=
  ⟨foot_centre hη σ s j, Or.inl trivial⟩

theorem snap_hub {η : ℕ} (hη : 1 ≤ η) (σ : Equiv.Perm (Fin 3)) (l : Option (Fin 3))
    (s : Fin η × Bool) (j : Fin 3) (hj : j ≠ 2) (hl : l ≠ some (σ.symm j)) :
    (snapV hη σ l).Adj (some (s, some j)) none := by
  have h := foot_out hη σ s j
  have hj' : j.val < 2 := by omega
  simp only [out, hj', ite_true] at h
  exact ⟨h, Or.inr (Or.inr ⟨hl, fun h => h⟩)⟩

theorem snap_out_absent {η : ℕ} (hη : 1 ≤ η) (σ : Equiv.Perm (Fin 3)) (s : Fin η × Bool)
    (q : Fin 3) : ¬ (snapV hη σ (some q)).Adj (some (s, some (σ q))) (out s (σ q)) := by
  rintro ⟨-, h | h | h⟩
  · exact h
  · unfold out at h; split_ifs at h <;> exact h
  · exact h.1 (by simp [Held])

/-! ## The instance on `Fin n` -/

/-- The nodes as numbers. -/
noncomputable def code (η : ℕ) : Node η ≃ Fin (Fintype.card (Node η)) := Fintype.equivFin _

/-- The port graph of the instance. -/
noncomputable def ports {η : ℕ} (hη : 1 ≤ η) (σ : Equiv.Perm (Fin 3)) :
    PortGraph (Fin (Fintype.card (Node η))) (4 * η) where
  degree v := (portsV hη σ).degree ((code η).symm v)
  degree_le v := (portsV hη σ).degree_le _
  nbr v p := code η ((portsV hη σ).nbr ((code η).symm v) p)
  nbr_inj v p q hp hq hpq h := (portsV hη σ).nbr_inj _ p q hp hq hpq ((code η).injective h)
  rev v p := (portsV hη σ).rev ((code η).symm v) p
  rev_valid v p hp := by
    rw [Equiv.symm_apply_apply]; exact (portsV hη σ).rev_valid _ p hp
  rev_spec v p hp := by
    rw [Equiv.symm_apply_apply, (portsV hη σ).rev_spec _ p hp, Equiv.apply_symm_apply]

/-- The star of each agent. -/
noncomputable def starOf (η : ℕ) : Fin (2 * η) ≃ Fin η × Bool :=
  Fintype.equivOfCardEq (by simp; ring)

/-- **The instance of Theorem 3**: `2η` agents, one on the centre of each star, and the budget
`η`. -/
noncomputable def inst {η : ℕ} (hη : 1 ≤ η) (σ : Equiv.Perm (Fin 3)) : TemporalBudgetInstance where
  inst :=
    { n := Fintype.card (Node η)
      D := 4 * η
      G := ports hη σ
      H := (footV hη σ).comap (code η).symm
      hAdj := Classical.decRel _
      compat := by
        intro v w
        change (∃ p, _ ∧ _) ↔ (∃ p, _ ∧ _)
        refine exists_congr fun p => and_congr Iff.rfl ?_
        exact (Equiv.eq_symm_apply (code η))
      team := 2 * η
      hteam := by omega
      start := fun i => code η (some (starOf η i, none))
      labels := fun _ => 0
      blackHole := code η none
      goodCount := 2 * η
      hgoodCount := le_rfl
      weights := fun _ => 0
      treasure := code η none }
  eta := η

/-- The snapshot of the instance when the agents are at the place `l` of their stars. -/
noncomputable def snap {η : ℕ} (hη : 1 ≤ η) (σ : Equiv.Perm (Fin 3)) (l : Option (Fin 3)) :
    SimpleGraph (Fin (Fintype.card (Node η))) :=
  (snapV hη σ l).comap (code η).symm

/-- **The adversary's temporal graph** against the program `u`. -/
noncomputable def snaps (u : TBProgram) {η : ℕ} (hη : 1 ≤ η) (σ : Equiv.Perm (Fin 3)) (t : ℕ) :
    SimpleGraph (Fin (Fintype.card (Node η))) :=
  snap hη σ (soloRun u t).loc

/-! ## The run of the model is the run on one star -/

/-- The node at the place `l` of the star of the agent `i`. -/
noncomputable def at' {η : ℕ} (σ : Equiv.Perm (Fin 3)) (i : Fin (2 * η)) (l : Option (Fin 3)) :
    Fin (Fintype.card (Node η)) :=
  code η (some (starOf η i, l.map σ))

theorem at'_inj {η : ℕ} (σ : Equiv.Perm (Fin 3)) {i j : Fin (2 * η)} {l m : Option (Fin 3)}
    (h : at' σ i l = at' σ j m) : i = j ∧ l = m := by
  have h1 := Option.some.inj ((code η).injective h)
  rw [Prod.mk.injEq] at h1
  exact ⟨(starOf η).injective h1.1, Option.map_injective σ.injective h1.2⟩

/-- The agent `i` and its star are in the state `x`. -/
structure Rel {η : ℕ} (σ : Equiv.Perm (Fin 3)) (s : TBState (Fintype.card (Node η)) (2 * η))
    (x : Solo) (i : Fin (2 * η)) : Prop where
  /-- the place -/
  pos : s.pos i = at' σ i x.loc
  /-- the port -/
  port : s.port i = x.port
  /-- the entry port -/
  entry : s.entry i = x.entry
  /-- the notebook -/
  notebook : s.notebook i = x.notebook
  /-- the whiteboards -/
  board : ∀ l, s.board (at' σ i l) = x.board l

theorem degree_at' {η : ℕ} (hη : 1 ≤ η) (σ : Equiv.Perm (Fin 3)) (i : Fin (2 * η))
    (l : Option (Fin 3)) : (ports hη σ).degree (at' σ i l) = soloDeg l := by
  cases l <;> simp [ports, at', portsV, degV, soloDeg]

/-- When every agent is in its own star, the agent `i` sees what the agent of one star sees. -/
theorem view_eq {η : ℕ} (hη : 1 ≤ η) (σ : Equiv.Perm (Fin 3))
    (s : TBState (Fintype.card (Node η)) (2 * η)) (x : Solo) (i : Fin (2 * η))
    (hpos : ∀ j, ∃ l, s.pos j = at' σ j l) (h : Rel σ s x i) :
    viewOf (ports hη σ) s i = soloView x := by
  have hne : ∀ j, s.pos j = s.pos i ↔ j = i := by
    intro j
    refine ⟨fun hj => ?_, fun hj => by rw [hj]⟩
    obtain ⟨l, hl⟩ := hpos j
    rw [hl, h.pos] at hj
    exact (at'_inj σ hj).1
  have ho : occupiedBy s i = ∅ := by
    unfold occupiedBy
    rw [Finset.filter_false_of_mem, Finset.biUnion_empty]
    intro j _ hj
    exact hj.1 ((hne j).1 hj.2)
  have hh : (Finset.univ.filter (fun j => s.pos j = s.pos i)).card = 1 := by
    rw [Finset.card_eq_one]
    exact ⟨i, by ext j; simp [hne j]⟩
  unfold viewOf soloView
  rw [ho, hh, h.notebook, h.entry, h.port, h.pos, h.board, degree_at']

/-- Look-Compute of the agent `i`, on its own star. -/
theorem lookCompute_self (u : TBProgram) {η : ℕ} (hη : 1 ≤ η) (σ : Equiv.Perm (Fin 3))
    (s : TBState (Fintype.card (Node η)) (2 * η)) (x : Solo) (i : Fin (2 * η))
    (hpos : ∀ j, ∃ l, s.pos j = at' σ j l) (h : Rel σ s x i) :
    Rel σ (lookCompute u (ports hη σ) s i) (soloLC u x) i := by
  have hv := view_eq hη σ s x i hpos h
  refine ⟨h.pos, ?_, h.entry, ?_, fun l => ?_⟩
  · simp only [lookCompute, Function.update_self, hv, h.port, soloLC, soloView]
  · simp only [lookCompute, Function.update_self, hv, soloLC]
  · simp only [lookCompute, hv, h.pos, soloLC]
    by_cases hl : l = x.loc
    · subst hl; simp
    · rw [Function.update_of_ne hl, Function.update_of_ne (fun e => hl (at'_inj σ e).2), h.board]

/-- Look-Compute of another agent changes nothing on the star of `i`. -/
theorem lookCompute_other (u : TBProgram) {η : ℕ} (hη : 1 ≤ η) (σ : Equiv.Perm (Fin 3))
    (s : TBState (Fintype.card (Node η)) (2 * η)) (x : Solo) (i a : Fin (2 * η)) (hia : i ≠ a)
    (hpos : ∀ j, ∃ l, s.pos j = at' σ j l) (h : Rel σ s x i) :
    Rel σ (lookCompute u (ports hη σ) s a) x i := by
  refine ⟨h.pos, ?_, h.entry, ?_, fun l => ?_⟩
  · simp only [lookCompute, Function.update_of_ne hia, h.port]
  · simp only [lookCompute, Function.update_of_ne hia, h.notebook]
  · obtain ⟨m, hm⟩ := hpos a
    simp only [lookCompute, hm]
    rw [Function.update_of_ne (fun e => hia (at'_inj σ e).1), h.board]

/-- The Look-Compute phase, in any order without repetition. -/
theorem lcPhase_rel (u : TBProgram) {η : ℕ} (hη : 1 ≤ η) (σ : Equiv.Perm (Fin 3)) (x : Solo) :
    ∀ (ord : List (Fin (2 * η))) (s : TBState (Fintype.card (Node η)) (2 * η)), ord.Nodup →
      (∀ i, (i ∈ ord → Rel σ s x i) ∧ (i ∉ ord → Rel σ s (soloLC u x) i)) →
      ∀ i, Rel σ (lcPhase u (ports hη σ) ord s) (soloLC u x) i := by
  intro ord
  induction ord with
  | nil => intro s _ h i; exact (h i).2 (by simp)
  | cons a l ih =>
    intro s hnd h
    rw [List.nodup_cons] at hnd
    have hpos : ∀ j, ∃ l, s.pos j = at' σ j l := by
      intro j
      by_cases hj : j ∈ a :: l
      · exact ⟨_, ((h j).1 hj).pos⟩
      · exact ⟨_, ((h j).2 hj).pos⟩
    refine ih (lookCompute u (ports hη σ) s a) hnd.2 fun i => ⟨fun hi => ?_, fun hi => ?_⟩
    · have hia : i ≠ a := fun e => hnd.1 (e ▸ hi)
      exact lookCompute_other u hη σ s _ i a hia hpos ((h i).1 (List.mem_cons_of_mem _ hi))
    · by_cases hia : i = a
      · subst hia
        exact lookCompute_self u hη σ s x i hpos ((h i).1 (by simp))
      · exact lookCompute_other u hη σ s _ i a hia hpos ((h i).2 (by simp [hia, hi]))

/-- The Move of an agent at the place `l` of its star, in the snapshot of `l`. -/
theorem moveAgent_eq {η : ℕ} (hη : 1 ≤ η) (σ : Equiv.Perm (Fin 3)) (i : Fin (2 * η))
    (l : Option (Fin 3)) (port entry : Option ℕ) :
    moveAgent (ports hη σ) (snap hη σ l) (at' σ i l) port entry =
      (at' σ i (soloMv l port entry).1, (soloMv l port entry).2.1, (soloMv l port entry).2.2) := by
  rcases port with _ | p
  · cases l <;> rfl
  have hself : ∀ hp : p < 4 * η, (ports hη σ).nbr (at' σ i l) ⟨p, hp⟩ = at' σ i l →
      crossing (ports hη σ) (snap hη σ l) (at' σ i l) p = none := by
    intro hp h
    unfold crossing
    rw [dite_eq_left hp, h, ite_eq_right ((snap hη σ l).loopless.irrefl _)]
  rcases l with _ | q
  · by_cases h3 : p < 3
    · have hp : p < 4 * η := by omega
      have hn : (ports hη σ).nbr (at' σ i none) ⟨p, hp⟩ = at' σ i (some ⟨p, h3⟩) := by
        simp [ports, at', portsV, nbrV, h3]
      have hr : ((ports hη σ).rev (at' σ i none) ⟨p, hp⟩).val = 0 := by
        simp [ports, at', portsV, revV]
      have ha : (snap hη σ none).Adj (at' σ i none) (at' σ i (some ⟨p, h3⟩)) := by
        simpa [snap, at'] using snap_centre hη σ none (starOf η i) (σ ⟨p, h3⟩)
      have hc : crossing (ports hη σ) (snap hη σ none) (at' σ i none) p =
          some (at' σ i (some ⟨p, h3⟩), 0) := by
        unfold crossing
        rw [dite_eq_left hp, hn, ite_eq_left ha, hr]
      simp only [moveAgent, hc, soloMv, h3, dite_eq_left]
    · have hc : crossing (ports hη σ) (snap hη σ none) (at' σ i none) p = none := by
        by_cases hp : p < 4 * η
        · exact hself hp (by simp [ports, at', portsV, nbrV, h3])
        · unfold crossing; rw [dite_eq_right hp]
      simp only [moveAgent, hc, soloMv, h3, dite_eq_right, not_false_eq_true]
  · by_cases h0 : p = 0
    · subst h0
      have hp : 0 < 4 * η := by omega
      have hn : (ports hη σ).nbr (at' σ i (some q)) ⟨0, hp⟩ = at' σ i none := by
        simp [ports, at', portsV, nbrV]
      have hr : ((ports hη σ).rev (at' σ i (some q)) ⟨0, hp⟩).val = q.val := by
        simp [ports, at', portsV, revV]
      have ha : (snap hη σ (some q)).Adj (at' σ i (some q)) (at' σ i none) := by
        simpa [snap, at'] using (snap_centre hη σ (some q) (starOf η i) (σ q)).symm
      have hc : crossing (ports hη σ) (snap hη σ (some q)) (at' σ i (some q)) 0 =
          some (at' σ i none, q.val) := by
        unfold crossing
        rw [dite_eq_left hp, hn, ite_eq_left ha, hr]
      simp only [moveAgent, hc, soloMv, ite_true]
    · have hc : crossing (ports hη σ) (snap hη σ (some q)) (at' σ i (some q)) p = none := by
        by_cases hp : p < 4 * η
        · by_cases h1 : p = 1
          · subst h1
            unfold crossing
            rw [dite_eq_left hp, ite_eq_right]
            simpa [snap, at', ports, portsV, nbrV] using
              snap_out_absent hη σ (starOf η i) q
          · exact hself hp (by simp [ports, at', portsV, nbrV, h0, h1])
        · unfold crossing; rw [dite_eq_right hp]
      simp only [moveAgent, hc, soloMv, h0, ite_false]

/-- The Move phase, in the snapshot of the place of the agents. -/
theorem movePhase_rel {η : ℕ} (hη : 1 ≤ η) (σ : Equiv.Perm (Fin 3))
    (s : TBState (Fintype.card (Node η)) (2 * η)) (x : Solo) (i : Fin (2 * η)) (h : Rel σ s x i) :
    Rel σ (movePhase (ports hη σ) (snap hη σ x.loc) s) (soloMove x) i := by
  have hm := moveAgent_eq hη σ i x.loc x.port x.entry
  refine ⟨?_, ?_, ?_, h.notebook, h.board⟩
  · simp only [movePhase, h.pos, h.port, h.entry, hm, soloMove]
  · simp only [movePhase, h.pos, h.port, h.entry, hm, soloMove]
  · simp only [movePhase, h.pos, h.port, h.entry, hm, soloMove]

/-- **Every agent of the instance does the run on one star**, whatever the order of Look-Compute. -/
theorem run_rel (u : TBProgram) {η : ℕ} (hη : 1 ≤ η) (σ : Equiv.Perm (Fin 3))
    (ord : ℕ → List (Fin (2 * η))) (hord : OrderOk ord) (t : ℕ) :
    ∀ i, Rel σ (run u (inst hη σ) (snaps u hη σ) ord t) (soloRun u t) i := by
  induction t with
  | zero => intro i; exact ⟨rfl, rfl, rfl, rfl, fun _ => rfl⟩
  | succ t ih =>
    intro i
    have hnd : (ord t).Nodup := (hord t).nodup_iff.2 (List.nodup_finRange _)
    have hmem : ∀ j, j ∈ ord t := fun j => (hord t).mem_iff.2 (List.mem_finRange j)
    exact movePhase_rel hη σ _ (soloLC u (soloRun u t)) i
      (lcPhase_rel u hη σ (soloRun u t) (ord t) _ hnd
        (fun j => ⟨fun _ => ih j, fun hj => absurd (hmem j) hj⟩) i)

/-- **The hub is never visited** (p. 6). -/
theorem hub_not_visited (u : TBProgram) {η : ℕ} (hη : 1 ≤ η) (σ : Equiv.Perm (Fin 3))
    (ord : ℕ → List (Fin (2 * η))) (hord : OrderOk ord) (t : ℕ) (i : Fin (2 * η)) :
    (run u (inst hη σ) (snaps u hη σ) ord t).pos i ≠ code η none := by
  intro h
  have h1 := (run_rel u hη σ ord hord t i).pos.symm.trans h
  exact Option.some_ne_none _ ((code η).injective h1)

/-! ## The temporal graph is in `H(η)` -/

/-- The edge between `a` and `b` is present infinitely often. -/
def Recurs {V : Type*} (G : ℕ → SimpleGraph V) (a b : V) : Prop := ∀ T, ∃ t, T ≤ t ∧ (G t).Adj a b

/-- A path of recurrent edges gives strict journeys from every time on. -/
theorem strictJourney_of_recurs {V : Type*} {G : ℕ → SimpleGraph V} {a b : V}
    (h : Relation.ReflTransGen (Recurs G) a b) : ∀ t, Graphs.StrictJourney G t a b := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact fun t => ⟨0, fun _ => b, fun _ => t, rfl, rfl, fun i hi => absurd hi (by omega),
      fun i hi => absurd hi (by omega)⟩
  | @head a c hac _ ih =>
    intro t
    obtain ⟨s, hs, hadj⟩ := hac t
    obtain ⟨m, p, τ, h0, hm, hw, hmono⟩ := ih (s + 1)
    refine ⟨m + 1, fun i => Nat.casesOn i a p, fun i => Nat.casesOn i s τ, rfl, hm, ?_, ?_⟩
    · rintro (_ | i) hi
      · exact ⟨hs, by simpa [h0] using hadj⟩
      · have := hw i (by omega)
        exact ⟨by have := this.1; simp only; omega, this.2⟩
    · rintro (_ | i) hi
      · have := (hw 0 (by omega)).1
        change s < τ 0
        omega
      · exact hmono i (by omega)

theorem recurs_symm {V : Type*} {G : ℕ → SimpleGraph V} {a b : V} (h : Recurs G a b) :
    Recurs G b a := fun T => let ⟨t, ht, ha⟩ := h T; ⟨t, ht, ha.symm⟩

/-- The property of the numbering given by `exists_numbering`. -/
def Good (u : TBProgram) (σ : Equiv.Perm (Fin 3)) : Prop :=
  ∀ j : Fin 3, j ≠ 2 → ∀ T, ∃ t, T ≤ t ∧ (soloRun u t).loc ≠ some (σ.symm j)

theorem recurs_centre (u : TBProgram) {η : ℕ} (hη : 1 ≤ η) (σ : Equiv.Perm (Fin 3))
    (s : Fin η × Bool) (j : Fin 3) :
    Recurs (snaps u hη σ) (code η (some (s, none))) (code η (some (s, some j))) :=
  fun T => ⟨T, le_rfl, by simpa [snaps, snap] using snap_centre hη σ _ s j⟩

theorem recurs_hub (u : TBProgram) {η : ℕ} (hη : 1 ≤ η) (σ : Equiv.Perm (Fin 3)) (hσ : Good u σ)
    (s : Fin η × Bool) (j : Fin 3) (hj : j ≠ 2) :
    Recurs (snaps u hη σ) (code η (some (s, some j))) (code η none) := by
  intro T
  obtain ⟨t, ht, hl⟩ := hσ j hj T
  exact ⟨t, ht, by simpa [snaps, snap] using snap_hub hη σ _ s j hj hl⟩

/-- Recurrent edges join every node to every node. -/
theorem recurs_path (u : TBProgram) {η : ℕ} (hη : 1 ≤ η) (σ : Equiv.Perm (Fin 3)) (hσ : Good u σ)
    (a b : Fin (Fintype.card (Node η))) :
    Relation.ReflTransGen (Recurs (snaps u hη σ)) a b := by
  have key : ∀ v : Node η, Relation.ReflTransGen (Recurs (snaps u hη σ)) (code η v) (code η none) := by
    have hc : ∀ s, Relation.ReflTransGen (Recurs (snaps u hη σ)) (code η (some (s, none)))
        (code η none) := fun s =>
      (Relation.ReflTransGen.single (recurs_centre u hη σ s 0)).tail
        (recurs_hub u hη σ hσ s 0 (by decide))
    rintro (_ | ⟨s, _ | j⟩)
    · exact .refl
    · exact hc s
    · exact .head (recurs_symm (recurs_centre u hη σ s j)) (hc s)
  have ha := key ((code η).symm a)
  have hb := key ((code η).symm b)
  rw [Equiv.apply_symm_apply] at ha hb
  have : Std.Symm (Recurs (snaps u hη σ)) := ⟨fun _ _ h => recurs_symm h⟩
  exact ha.trans (Relation.ReflTransGen.stdSymm.symm _ _ hb)

theorem snaps_le (u : TBProgram) {η : ℕ} (hη : 1 ≤ η) (σ : Equiv.Perm (Fin 3)) (t : ℕ) :
    snaps u hη σ t ≤ (inst hη σ).inst.H := fun _ _ h => h.1

/-- The footprint is connected. -/
theorem inst_ok (u : TBProgram) {η : ℕ} (hη : 1 ≤ η) (σ : Equiv.Perm (Fin 3)) (hσ : Good u σ) :
    InstanceOk (inst hη σ) := by
  have : Nonempty (Fin (inst hη σ).inst.n) := ⟨code η none⟩
  refine ⟨fun a b => ?_⟩
  have h := recurs_path u hη σ hσ a b
  induction h with
  | refl => exact .refl _
  | tail _ hbc ih =>
    obtain ⟨t, -, ht⟩ := hbc 0
    exact ih.trans (snaps_le u hη σ t ht).reachable

/-- The edge between the two stars of the pair `a`. -/
noncomputable def link {η : ℕ} (a : Fin η) : Sym2 (Fin (Fintype.card (Node η))) :=
  s(code η (some ((a, false), some 2)), code η (some ((a, true), some 2)))

theorem not_transient {V : Type*} {G : ℕ → SimpleGraph V} {a b : V} (h : Recurs G a b) :
    ¬ {t : ℕ | s(a, b) ∈ (G t).edgeSet}.Finite := by
  refine Set.infinite_of_forall_exists_gt fun T => ?_
  obtain ⟨t, ht, ha⟩ := h (T + 1)
  exact ⟨t, ha, by omega⟩

/-- **Only the edges between two stars can be transient** (p. 6). -/
theorem transient_subset (u : TBProgram) {η : ℕ} (hη : 1 ≤ η) (σ : Equiv.Perm (Fin 3))
    (hσ : Good u σ) :
    Assumptions.Model.Dynamics.TemporalBudget.transientEdges (inst hη σ).inst (snaps u hη σ) ⊆
      link '' (Set.univ : Set (Fin η)) := by
  intro e
  induction e using Sym2.ind with
  | _ a b =>
  rintro ⟨hH, hfin⟩
  obtain ⟨a, rfl⟩ := (code η).surjective a
  obtain ⟨b, rfl⟩ := (code η).surjective b
  have hH' : (footV hη σ).Adj a b := by
    have h1 : (footV hη σ).Adj ((code η).symm (code η a)) ((code η).symm (code η b)) := hH
    simpa using h1
  obtain ⟨p, hp, hn⟩ := hH'
  rcases a with _ | ⟨s, _ | j⟩
  · subst hn
    refine absurd hfin (not_transient (recurs_symm (recurs_hub u hη σ hσ _ _ ?_)))
    intro h
    have := congrArg Fin.val h
    simp at this
    omega
  · simp only [portsV, degV] at hp hn
    simp only [nbrV, hp, dite_eq_left] at hn
    subst hn
    exact absurd hfin (not_transient (recurs_centre u hη σ s _))
  · simp only [portsV, degV] at hp hn
    rcases (by omega : p.val = 0 ∨ p.val = 1) with h | h
    · simp only [nbrV, h, ite_true] at hn
      subst hn
      exact absurd hfin (not_transient (recurs_symm (recurs_centre u hη σ s j)))
    · simp only [nbrV, h, one_ne_zero, ite_false, ite_true] at hn
      by_cases hj : j = 2
      · subst hj
        have ho : out s 2 = some ((s.1, !s.2), some 2) := by simp [out]
        rw [ho] at hn
        subst hn
        obtain ⟨a, b⟩ := s
        refine ⟨a, trivial, ?_⟩
        cases b
        · rfl
        · exact Sym2.eq_swap
      · have hj' : j.val < 2 := by omega
        simp only [out, hj', ite_true] at hn
        subst hn
        exact absurd hfin (not_transient (recurs_hub u hη σ hσ s j hj))

/-- **The adversary's temporal graph is in `H(η)`** (p. 6). -/
theorem snaps_reading (u : TBProgram) {η : ℕ} (hη : 1 ≤ η) (σ : Equiv.Perm (Fin 3))
    (hσ : Good u σ) :
    Assumptions.Model.Dynamics.TemporalBudget.reading (inst hη σ).inst (inst hη σ).eta
      (snaps u hη σ) := by
  refine ⟨snaps_le u hη σ, fun a b t => strictJourney_of_recurs (recurs_path u hη σ hσ a b) t, ?_⟩
  refine (Set.ncard_le_ncard (transient_subset u hη σ hσ) (Set.toFinite _)).trans ?_
  refine (Set.ncard_image_le (Set.toFinite _)).trans ?_
  simp [Set.ncard_univ, inst]

/-! ## Theorem 3 -/

/-- No program solves its instance. -/
theorem not_solves (u : TBProgram) {η : ℕ} (hη : 1 ≤ η) (σ : Equiv.Perm (Fin 3)) (hσ : Good u σ) :
    ¬ TBSolves u (inst hη σ) := by
  rintro ⟨-, h⟩
  have hord : OrderOk (fun _ : ℕ => List.finRange (2 * η)) := fun _ => List.Perm.refl _
  obtain ⟨t, -, i, hi⟩ := h (snaps u hη σ) (snaps_reading u hη σ hσ) _ hord (code η none) 0
  exact hub_not_visited u hη σ _ hord t i hi

/-- **[Gotoh2021Dynamic] Theorem 3, p. 5**: for every `η ≥ 1`, no program explores perpetually every
temporal graph with at most `η` transient edges with a team of `2η` agents. -/
theorem temporalLower_two_eta : ∀ eta : ℕ, 1 ≤ eta →
    QuestionOnT temporalBudgetModel (fun w => temporalQuantities.evanescence w ≤ eta)
      (Bound.exact (2 * eta)) Bound.finite Bound.finite Bound.finite := by
  intro eta heta
  refine QuestionOnT.of_forall fun u C _ => ?_
  obtain ⟨σ, hσ⟩ := exists_numbering u
  exact ⟨inst heta σ, ⟨inst_ok u heta σ hσ, rfl⟩, le_refl eta, not_solves u heta σ hσ⟩

/-- **The survey row [Gotoh2021Dynamic] Theorem 3**, p. 5, at the model of the variant. -/
theorem obligation_lb_Gotoh2021Dynamic_temporal_0_at_model :
    Claims.dynamic_exploration.obligation_lb_Gotoh2021Dynamic_temporal_0_at_model :=
  temporalLower_two_eta

/-- **The survey row of the tight team** ([Gotoh2021Dynamic] Theorems 3 and 5): `2η` agents do not
suffice, and `2η + 1` agents do. -/
theorem obligation_optimal_agents_temporal_at_model :
    Claims.dynamic_exploration.obligation_optimal_agents_temporal_at_model :=
  ⟨temporalLower_two_eta, RowsTemporal.obligation_Gotoh2021Dynamic_temporal_0_at_model⟩

end MobilityMatters.Survey.DynamicExploration.Rows.TemporalLower
