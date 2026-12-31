module

public import MobilityMatters.Assemble.GraphAgents.Pebbles
public import MobilityMatters.Survey.Exploration.ChooseNextTree

@[expose] public section

/-!
# Memoryless exploration with pebbles: the DMA of [Pattanayak2024Memoryless] (hub task #808)

NOT GENERATED. The source-facing leaf of the variant `exploration/memoryless-pebbles`, approved by
the coordinator's ruling of 8 Dec 2026 on the #808 source contract. It wraps the pebble engine of
hub task #396 (`Assemble/GraphAgents/Pebbles.lean`) and imports only that file and the tree lemma
file `ChooseNextTree.lean`.

## The source model ([Pattanayak2024Memoryless] §1.2, pp.150–151)

A **deterministic memoryless automaton** (DMA, one state) moves in a simple undirected connected
rooted port-numbered graph. Its first input is `(start, degree)`; every later input is
`(entry port, degree, empty/full)`. It starts carrying its whole budget of identical pebbles; the
budget may parameterise the automaton. It does not see the number of pebbles it carries, the
pebble identities, `n` or `Δ`. Each step attempts one of `abstain`, `drop`, `pick` and leaves by a
port. A drop succeeds only on an empty node while a pebble is carried, a pick only on a marked
node; a failed attempt changes nothing; a node holds at most one pebble.

* `DMA`: the budget, `first : degree → output` and `arrive : entry → degree → occupied → output`.
  It is single-state by construction and reads nothing else. The output port is read modulo the
  degree, so every DMA leaves by a valid port (a DMA of the source, whose ports are valid, is the
  `DMA` with the same outputs).
* `DMA.toProgram`: the embedding into `PebbleProgram` (`states = 1`, `pebbles = budget`, slot
  `pebblesSlot true`: pebbles carried at the start, entry port shown). The program reads the
  numbered pebbles of #396 only to drop one representative (`rep`: the least carried pebble) and
  to pick the pebbles of the node.
* `drun`: the leaf's run on (node, entry, marked nodes, carried count).
  `run_proj`: **the leaf's run is the #396 run of the embedded program** (projected), and every
  node holds at most one pebble in every round (`run_oneEach`); `drun_carried_le` (budget),
  `drop_spec`, `pick_spec` (a drop that changes anything happens on an empty node with a pebble
  carried, a pick on a marked node).
* The goal is **perpetual node coverage** (`Goal .perpetual` of #396; a singleton is covered at
  round 0). `GoalEdgeExploration` (`Survey/Exploration/Goal.lean`) is not used.

## Rows

| source | Lean | status |
|---|---|---|
| Thm 3.1 p.153: ∃ one zero-pebble DMA, ∀ finite trees, roots, port numberings, every node is visited (the basic walk) | `thm_3_1`, `thm_3_1_model` | PROVED |
| Thm 3.2 p.153, Fig. 1: ∃ one finite rooted port-numbered connected graph of maximum degree 3, ∀ zero-pebble DMAs (whatever drop or pick they attempt), some node is not visited | `thm_3_2`, `thm_3_2_model` (`trapW`, node `u₆`) | PROVED |
| survey: 0 bits and 2 pebbles suffice for every connected graph | — | WITHHELD |
| survey: 2 pebbles are necessary | — | WITHHELD |
| survey: memory tight (2 pebbles necessary and sufficient) | — | WITHHELD |
| survey: time optimality | — | unknown (not studied) |

The trap graph is the one of Fig. 1: nodes `uᵢ = i`, `vᵢ = 7 + i` (`i = 0, …, 6`), root `v₀`,
with the port numbering listed on p.153. Theorem 3.2 is proved for every DMA at once: without
pebbles the walk depends only on the port map `σ` at nodes of degree 3 (`sig`, `zlink`), and for
each of the 27 maps the orbit of (node, entry port) from `(v₁, 0)` closes within 12 steps and
never contains `u₆` (`trap_good`, checked by `decide`).

The three WITHHELD rows stay as the ruling says: Theorem 3.2 gives the zero-pebble obstruction
only; [Disser2019Pebbles] Cor. 25 (preprint p.33) rules out a uniform fixed number of pebbles for
all finite sizes under bounded memory, which qualifies the survey's "2 pebbles suffice"; the
source has no clause "one pebble suffices if `n` is known". §1.3 p.151 orders the quantifiers
∀ port numbering of a given rooted graph, ∃ DMA; the locally finite infinite graphs and infinite
budgets of the paper are outside this finite binding.

Sanity (the real engine): the path `0 - 1 - 2` is admitted; the basic walk covers it by round 2
(`basic_solves_path`), the always-port-0 rule stays in `{0, 1}` forever (`bounce_stays`,
`bounce_fails_path`).
-/

namespace MobilityMatters.Survey.Exploration.MemorylessPebblesDMA

open MobilityMatters MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Assemble.GraphAgents (GraphAgentAxes GraphAgentGoal)
open MobilityMatters.Assemble.GraphAgents.Pebbles

inductive PAct where
  | abstain
  | drop
  | pick
  deriving DecidableEq, Repr

structure DOut where
  act : PAct
  port : ℕ
  deriving DecidableEq, Repr

structure DMA where
  budget : ℕ
  first : ℕ → DOut
  arrive : ℕ → ℕ → Bool → DOut

/-- The pebble slot for a DMA: `pebblesSlot true`. Pebbles are not placed at the start, so all of them are carried initially; the number of pebbles is not fixed by the slot (`fixedPebbles = none`); and the entry port is shown in the view. -/
def slot : PebbleSlot := pebblesSlot true

/-- The minimal carried pebbles of `s`: the elements `q` of `s` with `q ≤ r` for every `r ∈ s`. For a nonempty `s` this is the singleton of the least element, as shown by `rep_eq`. -/
def rep {p : ℕ} (s : Finset (Fin p)) : Finset (Fin p) := s.filter fun q => ∀ r ∈ s, q ≤ r

/-- The output of DMA `A` on a pebble view `v` of budget `A.budget`. With no entry port (`v.entry = none`, the first move) it uses `A.first v.deg`; with entry port `e` it uses `A.arrive e v.deg (decide v.here.Nonempty)`, so the occupied flag records only whether some pebble lies on the current node, not which pebbles or how many are carried. -/
def DMA.output (A : DMA) (v : PebbleView A.budget) : DOut :=
  match v.entry with
  | none => A.first v.deg
  | some e => A.arrive e v.deg (decide v.here.Nonempty)

/-- The pebble action for DMA `A` on view `v`. It picks up all pebbles on the node (`v.here`) exactly when the output action is `pick`; it drops `rep v.carried` (the least carried pebble) exactly when the output action is `drop` and the node is empty (`v.here = ∅`), and drops nothing otherwise; it moves by the output port reduced modulo `v.deg` and never halts. -/
def DMA.action (A : DMA) (v : PebbleView A.budget) : PebbleAction A.budget where
  pick := if (A.output v).act = .pick then v.here else ∅
  drop := if (A.output v).act = .drop ∧ v.here = ∅ then rep v.carried else ∅
  move := some ((A.output v).port % v.deg)
  halt := false

abbrev DMA.toProgram (A : DMA) : PebbleProgram where
  pebbles := A.budget
  states := 1
  hstates := le_rfl
  init := 0
  step _ v := (0, A.action v)

@[ext] structure DConf (V : Type) where
  node : V
  entry : Option ℕ
  marked : V → Bool
  carried : ℕ

variable {V : Type} [DecidableEq V]

/-- The leaf analogue of `DMA.output`, computed from a `PortMoves` description `M` and a leaf configuration `c`. With no entry it uses `A.first (M.deg c.node)`; with entry `e` it uses `A.arrive e (M.deg c.node) (c.marked c.node)`, so occupancy is read from `c.marked` rather than from pebble positions. -/
def DMA.input (A : DMA) (M : PortMoves V) (c : DConf V) : DOut :=
  match c.entry with
  | none => A.first (M.deg c.node)
  | some e => A.arrive e (M.deg c.node) (c.marked c.node)

/-- The effect of pebble action `a` on the marked set and carried count of a leaf configuration `c`, at `c.node` only. `abstain` changes nothing; `drop` marks `c.node` and decrements the carried count exactly when `c.node` is unmarked and `0 < c.carried`, otherwise it changes nothing; `pick` unmarks `c.node` and increments the carried count exactly when `c.node` is marked, otherwise it changes nothing. -/
def pebAct (a : PAct) (c : DConf V) : (V → Bool) × ℕ :=
  match a with
  | .abstain => (c.marked, c.carried)
  | .drop => if c.marked c.node = false ∧ 0 < c.carried then
      (Function.update c.marked c.node true, c.carried - 1) else (c.marked, c.carried)
  | .pick => if c.marked c.node = true then
      (Function.update c.marked c.node false, c.carried + 1) else (c.marked, c.carried)

/-- One leaf round of DMA `A` on moves `M`, from configuration `c`. It applies `pebAct` with the action of `A.input M c` to the marked set and carried count, and moves to `M.next c.node ((A.input M c).port % M.deg c.node)` with entry `M.entry c.node …` exactly when that reduced port is `< M.deg c.node`; otherwise the node and entry are unchanged. The pebble update happens either way. -/
def dstep (A : DMA) (M : PortMoves V) (c : DConf V) : DConf V :=
  if (A.input M c).port % M.deg c.node < M.deg c.node then
    ⟨M.next c.node ((A.input M c).port % M.deg c.node),
      M.entry c.node ((A.input M c).port % M.deg c.node),
      (pebAct (A.input M c).act c).1, (pebAct (A.input M c).act c).2⟩
  else ⟨c.node, c.entry, (pebAct (A.input M c).act c).1, (pebAct (A.input M c).act c).2⟩

/-- The initial leaf configuration of DMA `A` at start `s`: no entry port, no node marked, and `A.budget` pebbles carried. -/
def dinit (A : DMA) (s : V) : DConf V := ⟨s, none, fun _ => false, A.budget⟩

/-- The leaf run of DMA `A` on moves `M` from start `s`: round `0` is `dinit A s`, and each later round applies `dstep A M` to the previous round's configuration. -/
def drun (A : DMA) (M : PortMoves V) (s : V) : ℕ → DConf V
  | 0 => dinit A s
  | t + 1 => dstep A M (drun A M s t)

/-- The projection of a pebble configuration `c` of `A.toProgram` to a leaf configuration, forgetting pebble identities and the state. The node and entry port are unchanged, a node `v` is marked exactly when some pebble is at `v`, and the carried count is the number of carried pebbles. -/
def proj {A : DMA} (c : PConf V A.toProgram) : DConf V :=
  ⟨c.node, c.entry, fun v => decide (c.at v).Nonempty, c.carried.card⟩

/-- The invariant that pebble configuration `c` (of `A.toProgram`) holds at most one pebble at every node: for every `v`, `(c.at v).card ≤ 1`. It says nothing about how many pebbles are carried. -/
def OneEach {A : DMA} (c : PConf V A.toProgram) : Prop := ∀ v, (c.at v).card ≤ 1

/-- For a nonempty finset `s` of pebble indices, `rep s` is the singleton containing its least element `s.min' h`. The hypothesis `h : s.Nonempty` is needed to form `s.min' h`. -/
theorem rep_eq {p : ℕ} {s : Finset (Fin p)} (h : s.Nonempty) : rep s = {s.min' h} := by
  ext q
  simp only [rep, Finset.mem_filter, Finset.mem_singleton]
  constructor
  · rintro ⟨hq, hle⟩
    exact le_antisymm (hle _ (Finset.min'_mem s h)) (Finset.min'_le s q hq)
  · rintro rfl
    exact ⟨Finset.min'_mem s h, fun r hr => Finset.min'_le s r hr⟩

/-- The output of `A` on the pebble view `view slot M c` agrees with the leaf input
`A.input M (proj c)`. The view supplies the degree and entry port of `c` and reads
occupancy from pebble positions, while `proj c` marks a node exactly when some pebble
is there; hence both sides use the same `first` or `arrive` branch and the same inputs. -/
theorem output_view (A : DMA) (M : PortMoves V) (c : PConf V A.toProgram) :
    A.output (view slot M c) = A.input M (proj c) := by
  unfold DMA.output DMA.input view proj
  cases c.entry <;> rfl

/-- The pebble part of one round. -/
theorem pebbles_round (A : DMA) (M : PortMoves V) (c : PConf V A.toProgram) (hc : OneEach c) :
    (fun v => decide ((Finset.univ.filter fun q =>
        movePebbles c (A.action (view slot M c)) q = some v)).Nonempty) =
        (pebAct (A.input M (proj c)).act (proj c)).1 ∧
      (Finset.univ.filter fun q => movePebbles c (A.action (view slot M c)) q = none).card =
        (pebAct (A.input M (proj c)).act (proj c)).2 ∧
      ∀ v, (Finset.univ.filter fun q =>
        movePebbles c (A.action (view slot M c)) q = some v).card ≤ 1 := by
  have hpick : (A.action (view slot M c)).pick =
      if (A.input M (proj c)).act = .pick then c.here else ∅ := by
    simp only [DMA.action, output_view]; rfl
  have hdrop : (A.action (view slot M c)).drop =
      if (A.input M (proj c)).act = .drop ∧ c.here = ∅ then rep c.carried else ∅ := by
    simp only [DMA.action, output_view]; rfl
  have hhere : c.here = c.at c.node := rfl
  have hmk : (proj c).marked (proj c).node = decide (c.at c.node).Nonempty := rfl
  have hcar : (proj c).carried = c.carried.card := rfl
  have hpn : (proj c).node = c.node := rfl
  have hunch : (A.action (view slot M c)).pick = ∅ → (A.action (view slot M c)).drop = ∅ →
      movePebbles c (A.action (view slot M c)) = c.pos := by
    intro h1 h2
    funext q
    simp [movePebbles, h1, h2]
  have same : ∀ (r : (V → Bool) × ℕ), r = ((proj c).marked, (proj c).carried) →
      movePebbles c (A.action (view slot M c)) = c.pos →
      (fun v => decide ((Finset.univ.filter fun q =>
        movePebbles c (A.action (view slot M c)) q = some v)).Nonempty) = r.1 ∧
      (Finset.univ.filter fun q => movePebbles c (A.action (view slot M c)) q = none).card =
        r.2 ∧
      ∀ v, (Finset.univ.filter fun q =>
        movePebbles c (A.action (view slot M c)) q = some v).card ≤ 1 := by
    rintro r rfl hm
    rw [hm]
    exact ⟨rfl, rfl, hc⟩
  generalize hact : (A.input M (proj c)).act = act at hpick hdrop
  cases act with
  | abstain =>
    exact same _ rfl (hunch (by rw [hpick]; simp) (by rw [hdrop]; simp))
  | pick =>
    by_cases he : c.here = ∅
    · refine same _ ?_ (hunch (by rw [hpick, he]; simp) (by rw [hdrop]; simp))
      have : (proj c).marked (proj c).node = false := by
        rw [hmk, ← hhere, he]; simp
      simp [pebAct, this]
    · have hne : c.here.Nonempty := Finset.nonempty_iff_ne_empty.2 he
      have hone : c.here.card = 1 := le_antisymm (hhere ▸ hc c.node) hne.card_pos
      have hm : movePebbles c (A.action (view slot M c)) =
          fun q => if c.pos q = some c.node then none else c.pos q := by
        funext q
        simp only [movePebbles, hpick, hdrop, ite_true]
        simp [PConf.here]
      have hmark : (proj c).marked (proj c).node = true := by
        rw [hmk, ← hhere]; simpa using hne
      have hempty : (Finset.univ.filter fun q =>
          (if c.pos q = some c.node then none else c.pos q) = some c.node) = ∅ := by
        ext q
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        split_ifs with h
        · simp
        · exact h
      simp only [pebAct, hmark, ite_true, hm]
      refine ⟨?_, ?_, ?_⟩
      · funext v
        rw [hpn]
        by_cases hv : v = c.node
        · subst hv
          rw [hempty, Function.update_self]
          simp
        · rw [Function.update_of_ne hv]
          show _ = decide (c.at v).Nonempty
          congr 2
          ext q
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, PConf.at]
          split_ifs with h
          · simp only [false_iff]
            rw [h]; intro h'; exact hv (Option.some_injective _ h').symm
          · exact Iff.rfl
      · have hsplit : (Finset.univ.filter fun q =>
            (if c.pos q = some c.node then none else c.pos q) = none) =
            c.carried ∪ c.here := by
          ext q
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
            PConf.carried, PConf.here]
          split_ifs with h <;> simp [h]
        have hdisj : Disjoint c.carried c.here := by
          rw [Finset.disjoint_left]
          intro q h1 h2
          simp only [PConf.carried, PConf.here, Finset.mem_filter] at h1 h2
          rw [h1.2] at h2
          exact absurd h2.2 (by simp)
        rw [hsplit, Finset.card_union_of_disjoint hdisj, hone, hcar]
      · intro v
        by_cases hv : v = c.node
        · subst hv
          rw [hempty]
          simp
        · refine le_trans (Finset.card_le_card ?_) (hc v)
          intro q
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, PConf.at]
          split_ifs <;> simp
  | drop =>
    by_cases he : c.here = ∅
    · by_cases hce : c.carried = ∅
      · refine same _ ?_ (hunch (by rw [hpick]; simp) (by rw [hdrop, he, hce]; simp [rep]))
        have : (proj c).carried = 0 := by rw [hcar, hce]; rfl
        simp [pebAct, this]
      · have hne : c.carried.Nonempty := Finset.nonempty_iff_ne_empty.2 hce
        set m := c.carried.min' hne with hmdef
        have hmc : c.pos m = none := by
          have hm' : m ∈ c.carried := Finset.min'_mem _ _
          exact (Finset.mem_filter.1 hm').2
        have hm : movePebbles c (A.action (view slot M c)) =
            Function.update c.pos m (some c.node) := by
          funext q
          simp only [movePebbles, hpick, hdrop, he, and_self, ite_true, rep_eq hne]
          by_cases hq : q = m
          · subst hq
            simp [hmc]
            exact hmdef
          · rw [Function.update_of_ne hq]
            simp [hq, ← hmdef]
        have hmark : (proj c).marked (proj c).node = false := by
          rw [hmk, ← hhere, he]; simp
        have hpos : 0 < (proj c).carried := by rw [hcar]; exact hne.card_pos
        have hat : ∀ v, v ≠ c.node → (Finset.univ.filter fun q =>
            Function.update c.pos m (some c.node) q = some v) = c.at v := by
          intro v hv
          ext q
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, PConf.at]
          by_cases hq : q = m
          · subst hq
            simp only [Function.update_self, hmc]
            constructor
            · intro h; exact absurd (Option.some_injective _ h).symm hv
            · intro h; exact absurd h (by simp)
          · rw [Function.update_of_ne hq]
        have hatn : (Finset.univ.filter fun q =>
            Function.update c.pos m (some c.node) q = some c.node) = {m} := by
          ext q
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          by_cases hq : q = m
          · subst hq; simp
          · rw [Function.update_of_ne hq]
            simp only [hq, iff_false]
            intro h
            have : q ∈ c.here := by simp [PConf.here, h]
            rw [he] at this
            exact absurd this (by simp)
        simp only [pebAct, hmark, hpos, and_self, ite_true, hm]
        refine ⟨?_, ?_, ?_⟩
        · funext v
          rw [hpn]
          by_cases hv : v = c.node
          · subst hv
            rw [hatn, Function.update_self]
            simp
          · rw [Function.update_of_ne hv, hat v hv]
            rfl
        · have hcarr : (Finset.univ.filter fun q =>
              Function.update c.pos m (some c.node) q = none) = c.carried.erase m := by
            ext q
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
              PConf.carried]
            by_cases hq : q = m
            · subst hq; simp
            · rw [Function.update_of_ne hq]; simp [hq]
          rw [hcarr, Finset.card_erase_of_mem (Finset.min'_mem _ hne), hcar]
        · intro v
          by_cases hv : v = c.node
          · subst hv; rw [hatn]; simp
          · rw [hat v hv]; exact hc v
    · refine same _ ?_ (hunch (by rw [hpick]; simp) (by rw [hdrop]; simp [he]))
      have : (proj c).marked (proj c).node = true := by
        rw [hmk, ← hhere]; simpa using Finset.nonempty_iff_ne_empty.2 he
      simp [pebAct, this]

/-! ## One round and the run -/

/-- One pebble round tracks one leaf round. Given `hh : c.halted = false` (so `step`
actually moves) and `hc : OneEach c` (at most one pebble per node, so the pebble
update is exactly `pebAct`), the projection of `step slot M c` is `dstep A M (proj c)`,
the successor still satisfies `OneEach`, and it is not halted. -/
theorem step_proj (A : DMA) (M : PortMoves V) (c : PConf V A.toProgram) (hh : c.halted = false)
    (hc : OneEach c) :
    proj (step slot M c) = dstep A M (proj c) ∧ OneEach (step slot M c) ∧
      (step slot M c).halted = false := by
  obtain ⟨h1, h2, h3⟩ := pebbles_round A M c hc
  have hmove : (A.action (view slot M c)).move =
      some ((A.input M (proj c)).port % M.deg c.node) := by
    simp only [DMA.action, output_view]; rfl
  have hhalt : (A.action (view slot M c)).halt = false := rfl
  have hs : step slot M c =
      if (A.input M (proj c)).port % M.deg c.node < M.deg c.node then
        (⟨M.next c.node ((A.input M (proj c)).port % M.deg c.node), 0,
          M.entry c.node ((A.input M (proj c)).port % M.deg c.node),
          movePebbles c (A.action (view slot M c)), false⟩ : PConf V A.toProgram)
      else (⟨c.node, 0, c.entry, movePebbles c (A.action (view slot M c)), false⟩ :
          PConf V A.toProgram) := by
    unfold step
    simp only [hh, Bool.false_eq_true, ite_false, DMA.toProgram, hhalt, hmove]
  have hpn : (proj c).node = c.node := rfl
  rw [hs]
  unfold dstep
  rw [hpn]
  by_cases hj : (A.input M (proj c)).port % M.deg c.node < M.deg c.node
  · rw [ite_eq_left hj, ite_eq_left hj]
    exact ⟨DConf.ext rfl rfl h1 h2, h3, rfl⟩
  · rw [ite_eq_right hj, ite_eq_right hj]
    exact ⟨DConf.ext rfl rfl h1 h2, h3, rfl⟩

/-- At round `0` of the pebble run from `s`, no pebble is placed at a node: the
position function is constantly `none`, i.e. every pebble is carried. -/
theorem init_pos (A : DMA) (M : PortMoves V) (s : V) :
    (run slot M A.toProgram s 0).pos = fun _ => none := rfl

/-- **The leaf's run is the #396 run** of the embedded program, and every node holds at most one
pebble, in every round. -/
theorem run_proj (A : DMA) (M : PortMoves V) (s : V) (t : ℕ) :
    proj (run slot M A.toProgram s t) = drun A M s t ∧ OneEach (run slot M A.toProgram s t) ∧
      (run slot M A.toProgram s t).halted = false := by
  induction t with
  | zero =>
    refine ⟨DConf.ext rfl rfl ?_ ?_, ?_, rfl⟩
    · funext v
      show decide (Finset.univ.filter fun q => (run slot M A.toProgram s 0).pos q = some v).Nonempty
        = false
      rw [init_pos]
      simp
    · show (Finset.univ.filter fun q => (run slot M A.toProgram s 0).pos q = none).card = A.budget
      rw [init_pos]
      simp
    · intro v
      show (Finset.univ.filter fun q => (run slot M A.toProgram s 0).pos q = some v).card ≤ 1
      rw [init_pos]
      simp
  | succ t ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    obtain ⟨e1, e2, e3⟩ := step_proj A M _ h3 h2
    refine ⟨?_, e2, e3⟩
    show proj (step slot M (run slot M A.toProgram s t)) = dstep A M (drun A M s t)
    rw [e1, h1]

/-- The walk of the engine is the walk of the leaf. -/
theorem walk_eq (A : DMA) (M : PortMoves V) (s : V) (t : ℕ) :
    walk slot M A.toProgram s t = (drun A M s t).node :=
  congrArg DConf.node (run_proj A M s t).1

/-- **The budget**: the robot never carries more than its budget. -/
theorem drun_carried_le [Fintype V] (A : DMA) (M : PortMoves V) (s : V) (t : ℕ) :
    (drun A M s t).carried ≤ A.budget := by
  rw [← (run_proj A M s t).1]
  exact carried_card_le _

/-- **At most one pebble on every node**, in every round of the engine's run. -/
theorem run_oneEach (A : DMA) (M : PortMoves V) (s : V) (t : ℕ) (v : V) :
    ((run slot M A.toProgram s t).at v).card ≤ 1 :=
  (run_proj A M s t).2.1 v

/-- **A drop that changes something** happens on an empty node with a pebble carried. -/
theorem drop_spec (c : DConf V) (h : pebAct .drop c ≠ (c.marked, c.carried)) :
    c.marked c.node = false ∧ 0 < c.carried := by
  by_contra h'
  exact h (by show (if c.marked c.node = false ∧ 0 < c.carried then _ else _) = _; rw [ite_eq_right h'])

/-- **A pick that changes something** happens on a marked node. -/
theorem pick_spec (c : DConf V) (h : pebAct .pick c ≠ (c.marked, c.carried)) :
    c.marked c.node = true := by
  by_contra h'
  exact h (by show (if c.marked c.node = true then _ else _) = _; rw [ite_eq_right h'])

/-! ## Without pebbles -/

/-- With budget `0` (`hA`), the leaf run never marks a node and never carries a
pebble: for every round `t`, `marked` is constantly `false` and `carried = 0`. There
is no pebble to drop, and a pick on an unmarked node changes nothing. -/
theorem drun_zero {A : DMA} (hA : A.budget = 0) (M : PortMoves V) (s : V) (t : ℕ) :
    (drun A M s t).marked = (fun _ => false) ∧ (drun A M s t).carried = 0 := by
  induction t with
  | zero => exact ⟨rfl, hA⟩
  | succ t ih =>
    obtain ⟨hm, hc⟩ := ih
    show (dstep A M (drun A M s t)).marked = _ ∧ (dstep A M (drun A M s t)).carried = 0
    generalize drun A M s t = c at hm hc
    have hp : ∀ a, pebAct a c = (fun _ => false, 0) := by
      intro a; cases a <;> simp [pebAct, hm, hc]
    unfold dstep
    split_ifs <;> simp [hp]

/-- The zero-budget analogue of `DMA.input` on a bare `(node, entry port)` state `x`:
with no entry it is `A.first (M.deg x.1)`; with entry `e` it is
`A.arrive e (M.deg x.1) false`, since `drun_zero` shows no node is marked when the
budget is `0`, so occupancy is always `false`. -/
def zout (A : DMA) (M : PortMoves V) (x : V × Option ℕ) : DOut :=
  match x.2 with
  | none => A.first (M.deg x.1)
  | some e => A.arrive e (M.deg x.1) false

/-- One round of a DMA without pebbles, on (node, entry port). -/
def zstep (A : DMA) (M : PortMoves V) (x : V × Option ℕ) : V × Option ℕ :=
  if (zout A M x).port % M.deg x.1 < M.deg x.1 then
    (M.next x.1 ((zout A M x).port % M.deg x.1), M.entry x.1 ((zout A M x).port % M.deg x.1))
  else x

omit [DecidableEq V] in
/-- Unfolding one `zstep` when the reduced output port is `j`. Given
`h1 : (zout A M x).port % M.deg x.1 = j` and `h2 : j < M.deg x.1`, the guard in
`zstep` passes, so the next state is `(M.next x.1 j, M.entry x.1 j)`. -/
theorem zstep_eq (A : DMA) (M : PortMoves V) (x : V × Option ℕ) {j : ℕ}
    (h1 : (zout A M x).port % M.deg x.1 = j) (h2 : j < M.deg x.1) :
    zstep A M x = (M.next x.1 j, M.entry x.1 j) := by
  unfold zstep
  rw [h1, ite_eq_left h2]

/-- With budget `0` (`hA`), the `(node, entry)` part of the leaf run is exactly the
`t`-fold iterate of `zstep` from `(s, none)`. The marked set and carried count are
irrelevant here, by `drun_zero`: the whole run is determined by node and entry port. -/
theorem drun_zstep {A : DMA} (hA : A.budget = 0) (M : PortMoves V) (s : V) (t : ℕ) :
    ((drun A M s t).node, (drun A M s t).entry) = (zstep A M)^[t] (s, none) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply', ← ih]
    obtain ⟨hm, -⟩ := drun_zero hA M s t
    show ((dstep A M (drun A M s t)).node, (dstep A M (drun A M s t)).entry) = _
    generalize drun A M s t = c at hm
    have hin : A.input M c = zout A M (c.node, c.entry) := by
      unfold DMA.input zout
      cases c.entry <;> simp [hm]
    unfold dstep zstep
    rw [hin]
    split_ifs <;> rfl

/-- With budget `0` (`hA`), the walk of the embedded program at round `t` is the
node component of `(zstep A M)^[t] (s, none)`. This follows from `walk_eq` (the
engine walk is the leaf run's node) and `drun_zstep`. -/
theorem walk_zero {A : DMA} (hA : A.budget = 0) (M : PortMoves V) (s : V) (t : ℕ) :
    walk slot M A.toProgram s t = ((zstep A M)^[t] (s, none)).1 := by
  rw [walk_eq, ← drun_zstep hA]

/-! ## Orbits -/

/-- The first `n` iterates of `f` from `x`, in order: `orbitList f 0 x = []` and
`orbitList f (n + 1) x = x :: orbitList f n (f x)`. -/
def orbitList {α : Type} (f : α → α) : ℕ → α → List α
  | 0, _ => []
  | n + 1, x => x :: orbitList f n (f x)

/-- Membership in `orbitList f n x` is exactly being an iterate of index below `n`:
`y ∈ orbitList f n x` if and only if there is `k < n` with `f^[k] x = y`. -/
theorem mem_orbitList {α : Type} (f : α → α) (n : ℕ) (x y : α) :
    y ∈ orbitList f n x ↔ ∃ k < n, f^[k] x = y := by
  induction n generalizing x with
  | zero => simp [orbitList]
  | succ n ih =>
    simp only [orbitList, List.mem_cons, ih]
    constructor
    · rintro (rfl | ⟨k, hk, rfl⟩)
      · exact ⟨0, by omega, rfl⟩
      · exact ⟨k + 1, by omega, rfl⟩
    · rintro ⟨k, hk, rfl⟩
      rcases k with _ | k
      · exact Or.inl rfl
      · exact Or.inr ⟨k, by omega, rfl⟩

/-- If the `N`-th iterate `f^[N] x` already occurs among the first `N` iterates
(`h`, i.e. `f^[N] x = f^[k] x` for some `k < N` by `mem_orbitList`), the orbit has
closed up, so every iterate `f^[m] x`, for arbitrary `m`, lies in
`orbitList f N x`. -/
theorem iter_mem {α : Type} (f : α → α) (x : α) (N : ℕ) (h : f^[N] x ∈ orbitList f N x) :
    ∀ m, f^[m] x ∈ orbitList f N x := by
  obtain ⟨k, hk, hkN⟩ := (mem_orbitList f N x _).1 h
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    by_cases hm : m < N
    · exact (mem_orbitList f N x _).2 ⟨m, hm, rfl⟩
    · obtain ⟨r, rfl⟩ : ∃ r, m = r + N := ⟨m - N, by omega⟩
      rw [Function.iterate_add_apply, ← hkN, ← Function.iterate_add_apply]
      exact ih _ (by omega)

/-! ## Port graphs -/

omit [DecidableEq V] in
/-- The `next` move of `PortMoves.ofPortGraph G` at a valid port `j` is the
port-graph neighbour: given `h : j < G.degree u` (hence `j < D` by `G.degree_le u`),
`(PortMoves.ofPortGraph G).next u j = G.nbr u ⟨j, _⟩`. -/
theorem opg_next {D : ℕ} (G : PortGraph V D) {u : V} {j : ℕ} (h : j < G.degree u) :
    (PortMoves.ofPortGraph G).next u j = G.nbr u ⟨j, lt_of_lt_of_le h (G.degree_le u)⟩ := by
  simp [PortMoves.ofPortGraph, h, lt_of_lt_of_le h (G.degree_le u)]

omit [DecidableEq V] in
theorem opg_entry {D : ℕ} (G : PortGraph V D) {u : V} {j : ℕ} (h : j < G.degree u) :
    (PortMoves.ofPortGraph G).entry u j =
      some (G.rev u ⟨j, lt_of_lt_of_le h (G.degree_le u)⟩).val := by
  simp [PortMoves.ofPortGraph, h, lt_of_lt_of_le h (G.degree_le u)]

theorem coversBy_of_visits {n : ℕ} (w : ℕ → Fin n) (h : ∀ v, ∃ t, w t = v) :
    ∃ T, Problems.CoversBy w T := by
  classical
  choose f hf using h
  exact ⟨Finset.univ.sup f, fun v => ⟨f v, Finset.le_sup (Finset.mem_univ v), hf v⟩⟩

/-! ## Theorem 3.1: the basic walk explores every finite tree -/

/-- **The basic walk** ([Pattanayak2024Memoryless] Thm 3.1, p.153): `Φ(⊥, ξ) = (0, abstain)`,
`Φ(p, d, e) = ((p + 1) mod d, abstain)`, no pebble. -/
def basicDMA : DMA := ⟨0, fun _ => ⟨.abstain, 0⟩, fun e _ _ => ⟨.abstain, e + 1⟩⟩

open ChooseNextTree in
theorem basic_visits (w : PebbleInstance) (htree : w.H.IsTree) (v : Fin w.n) :
    ∃ t, walk slot w.moves basicDMA.toProgram w.start t = v := by
  by_cases h0 : w.G.degree w.start = 0
  · refine ⟨0, ?_⟩
    show w.start = v
    obtain ⟨p⟩ := htree.connected.preconnected w.start v
    cases p with
    | nil => rfl
    | cons hadj _ =>
      obtain ⟨q, hq, -⟩ := (w.compat _ _).1 hadj
      omega
  · have hpos : 0 < w.G.degree w.start := Nat.pos_of_ne_zero h0
    have hD : 0 < w.D := lt_of_lt_of_le hpos (w.G.degree_le _)
    let d0 : Dart w.G := ⟨(w.start, ⟨0, hD⟩), hpos⟩
    have key : ∀ k, (zstep basicDMA w.moves)^[k + 1] (w.start, none) =
        ((orb w.G d0 (k + 1)).1.1, some (w.G.rev (orb w.G d0 k).1.1 (orb w.G d0 k).1.2).val) := by
      intro k
      induction k with
      | zero =>
        show zstep basicDMA w.moves (w.start, none) = _
        rw [zstep_eq basicDMA w.moves (w.start, none) (j := 0) (Nat.zero_mod _) hpos]
        unfold PebbleInstance.moves
        rw [opg_next _ hpos, opg_entry _ hpos]
        rfl
      | succ k ih =>
        rw [Function.iterate_succ_apply', ih, orb_succ w.G d0 (k + 1), orb_succ w.G d0 k]
        generalize orb w.G d0 k = d
        have hu := deg_nbr_pos w.G d
        have hj : ((w.G.rev d.1.1 d.1.2).val + 1) % w.G.degree (w.G.nbr d.1.1 d.1.2) <
            w.G.degree (w.G.nbr d.1.1 d.1.2) := Nat.mod_lt _ hu
        rw [zstep_eq basicDMA w.moves ((next w.G d).1.1, some (w.G.rev d.1.1 d.1.2).val)
          (j := ((w.G.rev d.1.1 d.1.2).val + 1) % w.G.degree (w.G.nbr d.1.1 d.1.2)) rfl hj]
        unfold PebbleInstance.moves
        dsimp only
        rw [next_tail, opg_next _ hj, opg_entry _ hj]
        rfl
    obtain ⟨k, hk⟩ := orbit_visits w.G w.H w.compat htree d0 v
    rcases k with _ | k
    · exact ⟨0, hk⟩
    · refine ⟨k + 1, ?_⟩
      rw [walk_zero rfl, key k]
      exact hk

/-- **[Pattanayak2024Memoryless] Theorem 3.1** (p.153): one DMA without pebbles explores every
finite rooted tree, for every port numbering and every root. -/
theorem thm_3_1 : ∃ A : DMA, A.budget = 0 ∧ ∀ w : PebbleInstance, w.H.IsTree →
    Goal .perpetual slot w.moves A.toProgram w.start :=
  ⟨basicDMA, rfl, fun w ht => coversBy_of_visits _ (basic_visits w ht)⟩

/-- Theorem 3.1 in the pebble model of #396: every finite tree is admitted and solved. -/
theorem thm_3_1_model (axes : GraphAgentAxes) (goal : GraphAgentGoal) :
    ∃ A : DMA, A.budget = 0 ∧ ∀ w : PebbleInstance, w.H.IsTree →
      (composePebbles axes goal slot .perpetual).admits A.toProgram w ∧
        (composePebbles axes goal slot .perpetual).Solves A.toProgram w :=
  ⟨basicDMA, rfl, fun w ht => ⟨⟨ht.connected, trivial⟩, coversBy_of_visits _ (basic_visits w ht)⟩⟩

/-! ## Theorem 3.2: the trap graph of Fig. 1 -/

/-- Nodes: `uᵢ = i`, `vᵢ = 7 + i` (`i = 0, …, 6`); the root is `v₀ = 7`. -/
def tDeg : Fin 14 → ℕ := ![1, 3, 3, 3, 3, 3, 1, 1, 3, 3, 3, 3, 3, 1]

def tNbr : Fin 14 → Fin 3 → Fin 14 :=
  ![![1, 0, 0], ![0, 8, 2], ![9, 3, 1], ![4, 2, 10], ![5, 3, 11], ![12, 4, 6], ![5, 0, 0],
    ![8, 0, 0], ![7, 1, 9], ![2, 10, 8], ![11, 9, 3], ![10, 12, 4], ![11, 5, 13], ![12, 0, 0]]

def tRev : Fin 14 → Fin 3 → Fin 3 :=
  ![![0, 0, 0], ![0, 1, 2], ![0, 1, 2], ![1, 1, 2], ![1, 0, 2], ![1, 0, 0], ![2, 0, 0],
    ![0, 0, 0], ![0, 1, 2], ![0, 1, 2], ![0, 1, 2], ![0, 0, 2], ![1, 0, 0], ![2, 0, 0]]

def trapGraph : PortGraph (Fin 14) 3 where
  degree := tDeg
  degree_le := by decide
  nbr := tNbr
  nbr_inj := by decide
  rev := tRev
  rev_valid := by decide
  rev_spec := by decide

def trapAdj (v w : Fin 14) : Prop := ∃ p : Fin 3, p.val < tDeg v ∧ tNbr v p = w

instance (v w : Fin 14) : Decidable (trapAdj v w) := by
  unfold trapAdj; infer_instance

def trapH : SimpleGraph (Fin 14) where
  Adj := trapAdj
  symm := ⟨by
    have h : ∀ v w, trapAdj v w → trapAdj w v := by decide
    exact fun v w => h v w⟩
  loopless := ⟨by
    have h : ∀ v, ¬ trapAdj v v := by decide
    exact h⟩

abbrev trapW : PebbleInstance where
  n := 14
  D := 3
  G := trapGraph
  H := trapH
  hAdj := fun v w => inferInstanceAs (Decidable (trapAdj v w))
  compat := fun _ _ => Iff.rfl
  start := 7

def tPar : Fin 14 → Fin 14 := ![1, 8, 1, 2, 3, 4, 5, 7, 7, 8, 9, 10, 11, 12]
def tDep : Fin 14 → ℕ := ![3, 2, 3, 4, 5, 6, 7, 0, 1, 2, 3, 4, 5, 6]

theorem trap_connected : trapW.H.Connected := by
  have hpar : ∀ v : Fin 14, v ≠ 7 → trapAdj v (tPar v) ∧ tDep (tPar v) < tDep v := by decide
  have hr : ∀ n, ∀ v : Fin 14, tDep v = n → trapH.Reachable 7 v := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro v hv
      by_cases h7 : v = 7
      · subst h7; exact .refl _
      · obtain ⟨hadj, hlt⟩ := hpar v h7
        exact (ih _ (hv ▸ hlt) _ rfl).trans
          (show trapH.Adj v (tPar v) from hadj).symm.reachable
  exact ⟨fun u v => (hr _ u rfl).symm.trans (hr _ v rfl)⟩

theorem trap_maxDegree : trapW.maxDegree = 3 := by decide

/-- The port map at nodes of degree 3 (the paper's `σ`). -/
def sig (A : DMA) (e : Fin 3) : Fin 3 := ⟨(A.arrive e.val 3 false).port % 3, Nat.mod_lt _ (by norm_num)⟩

def tF (σ : Fin 3 → Fin 3) (x : Fin 14 × Fin 3) : Fin 14 × Fin 3 :=
  (tNbr x.1 (if tDeg x.1 = 3 then σ x.2 else 0), tRev x.1 (if tDeg x.1 = 3 then σ x.2 else 0))

theorem zlink (A : DMA) (u : Fin 14) (e : Fin 3) :
    zstep A trapW.moves (u, some e.val) = ((tF (sig A) (u, e)).1, some (tF (sig A) (u, e)).2.val) := by
  have hd : tDeg u = 1 ∨ tDeg u = 3 := by revert u; decide
  rcases hd with hd | hd
  · have hj : 0 < trapGraph.degree u := by show 0 < tDeg u; omega
    have h1 : (zout A trapW.moves (u, some e.val)).port % trapW.moves.deg (u, some e.val).1 = 0 := by
      show (A.arrive e.val (tDeg u) false).port % tDeg u = 0
      rw [hd]; exact Nat.mod_one _
    rw [zstep_eq A trapW.moves _ h1 hj]
    unfold PebbleInstance.moves
    rw [opg_next _ hj, opg_entry _ hj]
    simp only [tF, hd]
    rfl
  · have hj : (sig A e).val < trapGraph.degree u := by
      show _ < tDeg u; rw [hd]; exact (sig A e).isLt
    have h1 : (zout A trapW.moves (u, some e.val)).port % trapW.moves.deg (u, some e.val).1 =
        (sig A e).val := by
      show (A.arrive e.val (tDeg u) false).port % tDeg u = _
      rw [hd]; rfl
    rw [zstep_eq A trapW.moves _ h1 hj]
    unfold PebbleInstance.moves
    rw [opg_next _ hj, opg_entry _ hj]
    simp only [tF, hd, ite_true]
    rfl

theorem key_trap (A : DMA) (k : ℕ) :
    (zstep A trapW.moves)^[k + 1] (7, none) =
      (((tF (sig A))^[k] (8, 0)).1, some ((tF (sig A))^[k] (8, 0)).2.val) := by
  induction k with
  | zero =>
    show zstep A trapW.moves (7, none) = _
    have hj : 0 < trapGraph.degree 7 := by decide
    have h1 : (zout A trapW.moves (7, none)).port % trapW.moves.deg ((7 : Fin 14), (none : Option ℕ)).1 = 0 := by
      show (A.first (tDeg 7)).port % tDeg 7 = 0
      exact Nat.mod_one _
    rw [zstep_eq A trapW.moves _ h1 hj]
    unfold PebbleInstance.moves
    rw [opg_next _ hj, opg_entry _ hj]
    rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply' (zstep A trapW.moves), ih,
      Function.iterate_succ_apply' (tF (sig A))]
    exact zlink A _ _

theorem trap_good : ∀ a b c : Fin 3,
    (tF ![a, b, c])^[12] (8, 0) ∈ orbitList (tF ![a, b, c]) 12 (8, 0) ∧
      ∀ y ∈ orbitList (tF ![a, b, c]) 12 (8, 0), y.1 ≠ 6 := by
  decide

/-- **No DMA without pebbles visits `u₆`** of the trap graph. -/
theorem trap_unvisited (A : DMA) (hA : A.budget = 0) (t : ℕ) :
    walk slot trapW.moves A.toProgram trapW.start t ≠ 6 := by
  rw [walk_zero hA]
  rcases t with _ | t
  · show (7 : Fin 14) ≠ 6
    decide
  · show ((zstep A trapW.moves)^[t + 1] ((7 : Fin 14), (none : Option ℕ))).1 ≠ 6
    rw [key_trap]
    have hσ : sig A = ![sig A 0, sig A 1, sig A 2] := by
      funext e; fin_cases e <;> rfl
    obtain ⟨hN, hall⟩ := trap_good (sig A 0) (sig A 1) (sig A 2)
    rw [← hσ] at hN hall
    exact hall _ (iter_mem _ _ _ hN t)

/-- **[Pattanayak2024Memoryless] Theorem 3.2** (p.153, Fig. 1): one finite rooted port-numbered
connected graph of maximum degree 3 such that every DMA without pebbles (whatever drop or pick it
attempts) misses some node. -/
theorem thm_3_2 : ∃ w : PebbleInstance, w.H.Connected ∧ w.maxDegree = 3 ∧
    ∀ A : DMA, A.budget = 0 → ∃ v, ∀ t, walk slot w.moves A.toProgram w.start t ≠ v :=
  ⟨trapW, trap_connected, trap_maxDegree, fun A hA => ⟨6, trap_unvisited A hA⟩⟩

/-- Theorem 3.2 in the pebble model of #396: the trap graph is admitted, and no DMA without
pebbles solves it. -/
theorem thm_3_2_model (axes : GraphAgentAxes) (goal : GraphAgentGoal) :
    ∃ w : PebbleInstance, w.maxDegree = 3 ∧ ∀ A : DMA, A.budget = 0 →
      (composePebbles axes goal slot .perpetual).admits A.toProgram w ∧
        ¬ (composePebbles axes goal slot .perpetual).Solves A.toProgram w := by
  refine ⟨trapW, trap_maxDegree, fun A hA => ⟨⟨trap_connected, trivial⟩, ?_⟩⟩
  rintro ⟨T, hT⟩
  obtain ⟨t, -, ht⟩ := hT 6
  exact trap_unvisited A hA t ht

/-! ## Sanity: the path `0 - 1 - 2` -/

def pathDegree (v : Fin 3) : ℕ := if v = 1 then 2 else 1

def pathNeighbour (v : Fin 3) (p : Fin 2) : Fin 3 :=
  if v = 1 then (if p = 0 then 0 else 2) else 1

def pathReverse (v : Fin 3) (_ : Fin 2) : Fin 2 := if v = 2 then 1 else 0

def pathGraph : PortGraph (Fin 3) 2 where
  degree := pathDegree
  degree_le := by decide
  nbr := pathNeighbour
  nbr_inj := by decide
  rev := pathReverse
  rev_valid := by decide
  rev_spec := by decide

def pathAdj (v w : Fin 3) : Prop := (v = 1 ∧ w ≠ 1) ∨ (w = 1 ∧ v ≠ 1)

instance (v w : Fin 3) : Decidable (pathAdj v w) := by
  unfold pathAdj; infer_instance

def pathSimple : SimpleGraph (Fin 3) where
  Adj := pathAdj
  symm := ⟨by intro v w h; exact h.elim Or.inr Or.inl⟩
  loopless := ⟨by intro v h; exact h.elim (fun h => h.2 h.1) (fun h => h.2 h.1)⟩

abbrev pathW : PebbleInstance where
  n := 3
  D := 2
  G := pathGraph
  H := pathSimple
  hAdj := fun v w => inferInstanceAs (Decidable (pathAdj v w))
  compat := by
    change ∀ v w, pathAdj v w ↔ ∃ p : Fin 2, p.val < pathDegree v ∧ pathNeighbour v p = w
    decide
  start := 0

theorem path_connected : pathW.H.Connected := by
  have toMiddle (v : Fin 3) : pathW.H.Reachable v 1 := by
    by_cases h : v = 1
    · subst v; exact .refl _
    · exact (show pathW.H.Adj v 1 from Or.inr ⟨rfl, h⟩).reachable
  exact ⟨fun u v => (toMiddle u).trans (toMiddle v).symm⟩

/-- The always-port-0 rule. -/
def bounceDMA : DMA := ⟨0, fun _ => ⟨.abstain, 0⟩, fun _ _ _ => ⟨.abstain, 0⟩⟩

/-- **Sanity 1**: the basic walk is admitted on the path and covers it by round 2. -/
theorem basic_solves_path (axes : GraphAgentAxes) (goal : GraphAgentGoal) :
    (composePebbles axes goal slot .perpetual).admits basicDMA.toProgram pathW ∧
      GoalAt .perpetual slot pathW.moves basicDMA.toProgram pathW.start 2 := by
  refine ⟨⟨path_connected, trivial⟩, ?_⟩
  intro v
  fin_cases v
  · exact ⟨0, by omega, rfl⟩
  · exact ⟨1, by omega, by rw [walk_zero rfl]; decide⟩
  · exact ⟨2, by omega, by rw [walk_zero rfl]; decide⟩

theorem bounce_good : (zstep bounceDMA pathW.moves)^[3] (0, none) ∈
      orbitList (zstep bounceDMA pathW.moves) 3 (0, none) ∧
    ∀ y ∈ orbitList (zstep bounceDMA pathW.moves) 3 (0, none), y.1 = 0 ∨ y.1 = 1 := by
  decide

/-- **Sanity 2**: the always-port-0 rule stays forever in `{0, 1}`. -/
theorem bounce_stays (t : ℕ) :
    walk slot pathW.moves bounceDMA.toProgram pathW.start t = 0 ∨
      walk slot pathW.moves bounceDMA.toProgram pathW.start t = 1 := by
  rw [walk_zero rfl]
  exact bounce_good.2 _ (iter_mem _ _ _ bounce_good.1 t)

/-- **Sanity 2 in the model**: the path is admitted, the always-port-0 rule does not solve it. -/
theorem bounce_fails_path (axes : GraphAgentAxes) (goal : GraphAgentGoal) :
    (composePebbles axes goal slot .perpetual).admits bounceDMA.toProgram pathW ∧
      ¬ (composePebbles axes goal slot .perpetual).Solves bounceDMA.toProgram pathW := by
  refine ⟨⟨path_connected, trivial⟩, ?_⟩
  rintro ⟨T, hT⟩
  obtain ⟨t, -, ht⟩ := hT 2
  rcases bounce_stays t with h | h <;> rw [h] at ht <;> exact absurd ht (by decide)

end MobilityMatters.Survey.Exploration.MemorylessPebblesDMA
