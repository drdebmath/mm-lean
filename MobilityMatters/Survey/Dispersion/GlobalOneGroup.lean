module

public import MobilityMatters.Survey.Dispersion.AsyncLinearTimeSpec
public import MobilityMatters.Survey.Dispersion.Shared.EngineMask
public import MobilityMatters.Survey.Dispersion.Shared.ClogMemLe
public import MobilityMatters.Survey.Dispersion.GraphFacts
public import MobilityMatters.Survey.Dispersion.RingTimeLowerLemmas
public import MobilityMatters.Assemble.GraphAgents.GlobalSync
public import MobilityMatters.Formalization.Bound.Dispersion.Global

@[expose] public section

/-!
# Dispersion when agents read all lights but not who is on their node (hub task 7739)

`model_global`: every agent reads the light of every other agent, wherever it is, and the number of
agents on its own node; the view does not say which lights belong to its own node.

**Co-location.** One agent `a` leaves its node and all others stay (`GW.test`).  The agents whose
count falls were with `a`; those whose count rises are on the node `a` came to; if nobody's count
rises, that node was free.  Each agent says in its light what it saw, so one test takes 3 rounds.

**The program** (`ctl`).  Labels are unique and all lights are public, so the registers are one shared
memory and all agents compute the same choice (`sel`) from it.  A node that holds an agent gets a name
(a label); the agent with that label keeps the node's record, wherever it is.  Named nodes joined by
stored edges form components.
1. **Names.** While some agent does not know its node's name, such an agent `a` steps out by port 0 and
   back; the agents that were with it take its label as the name.
2. **Scans.** While some component has a node with two agents and no candidate is known, all open nodes
   of all such components test their next port in one scan.  A port into the own component is passed, a
   node without a further port is closed, any other node becomes a candidate.
3. **Candidates.** One agent of a candidate node `w` tries its next port.  Occupied: two components are
   joined.  Free: the agent stays, and the agents on the tree path from the double node to `w` all move
   one edge in the same round (**the shift**, `shift_path`, `Inv.good_exists`), so every named node
   stays occupied.

**How the walkers of a scan tell the group what they saw.** An owner has to be at home to be seen, so
every node is served by two agents of different colours at tree distance at most 2 (`Plan`,
`plan_exists`), and a scan has 8 parts: 2 colours, 4 walks.  While the walkers of one colour wait behind
the ports, the owners of the other colour step to a tree neighbour and back, one parity class at a time.
A walker sees its count fall exactly when an owner of that class stepped off the node it visits
(`Dr_iff`).  Components are told apart by the bits of their ranks, one slot for each bit and value, so a
walker recognises its own component (`Res_iff`), and it writes the answer in its light.

**The count.** With `m` components that have a double node a scan takes `50 + 64 * size m` rounds
(`size`: the number of binary digits).  After `j` scans each such component has at least `(j + 1) / 4`
nodes (`Hist.le`, `acts_mul`), so `m ≤ 4 k / (j + 1)`, and the sum over all scans is at most `912 k`
(`size_sum`, `TS_le`).  Each of the other tests names a node or joins two components, so there are at
most `2 k` of them, of 3 rounds each.
This is not the program of [Kshemkalyani2022GlobalJ] or of [Kshemkalyani2025Almost]; only the bounds are
the sources'.

| source | Lean name | status |
|---|---|---|
| global communication, [Kshemkalyani2022GlobalJ] §2 p. 4 | `GW`, `ctl`, `shiftProgram` | DEFINED |
| co-location from one test (hub task 7739, item 2) | `GW.test` | PROVED; hypotheses: a round where a test starts (`GW.Start`), the choice is not a scan (`hns`), only `a` leaves (`hm`) |
| the shift | `shift_path`, `Inv.good_exists` | PROVED; hypotheses of the second: the invariant `Inv`, a candidate `w` (`Cand`), `a` on `w` |
| two servers of different colours for each node of a tree | `plan_exists` | PROVED; hypotheses: a symmetric relation, a finite closed connected set of at least 2 nodes |
| what one scan finds out | `Res_iff`, `eight` | PROVED; hypotheses: `Inv`, all agents know their node's name, `XOk`, no loops; for `eight` also an open node of a component with a double node |
| one test keeps the invariant and makes progress | `GW.oneTest` | PROVED; hypotheses: `GW.Start`, the choice is not a scan, `BI` |
| one scan keeps the invariant | `GW.oneScan` | PROVED; hypotheses: `GW.Start`, the choice is a scan, `BI` (`GW.Start` and `BI` hold at round 0: `GW.inv0`) |
| dispersion within `918 k` rounds, for good | `GW.disperses` | PROVED, no hypothesis on the run |
| [Kshemkalyani2022GlobalJ], row `global_0`: `O(k Δ)` rounds, `O(log (k + Δ))` bits | `obligation_Kshemkalyani2022GlobalJ_global_0_at_model` | PROVED, no hypothesis; by the same program, as `k ≤ k Δ + 1` |
| [Kshemkalyani2025Almost] Thm 8.1 p. 21, row `global_1`: `O(k)` rounds, `O(log (k + Δ))` bits | `obligation_Kshemkalyani2025Almost_global_1_at_model` | PROVED, no hypothesis |
| `Ω(k)` rounds, [Kshemkalyani2022GlobalJ] Thm 2.1 | `time_lower` | PROVED, no hypothesis; the ring argument of `RingTimeLowerGlobalRun`, repeated here because importing that file exceeds the closure limit |
| row `optimal_time_global`: `Θ(k)` | `obligation_optimal_time_global_at_model` | PROVED, no hypothesis |

**Reading of the model** (as in `LinearTimeBridge`): `Δ` is the degree bound `D` of the instance; the
time is the round from which the agents are dispersed and stay so, not a termination time; labels are in
`[0, k)` and the program pays for its label.  The local computation is not counted: the choices of the
program are functions of the public registers, taken with classical choice.

**Not covered**: the other results of [Kshemkalyani2022GlobalJ] named in the text of row `global_0`
(`O(min(m, k Δ))` rounds with `O(Δ + log k)` bits, and the breadth-first algorithm); the algorithm of
[Kshemkalyani2025Almost] itself; termination detection.
-/

namespace MobilityMatters.Survey.Dispersion.GlobalOneGroup

open Classical
open MobilityMatters.Formalization
open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.Dispersion.AsyncLinearTimeSpec
open MobilityMatters.Survey.Dispersion.EngineMask
open MobilityMatters.Survey.Dispersion.Models

/-! ## The shift along a path -/

theorem shift_path (H : SimpleGraph ℕ) {u v0 : ℕ} (p : H.Walk u v0) :
    p.IsPath → ∀ (A N : Finset ℕ) (h : ℕ → ℕ),
      (∀ v ∈ N, v ≠ u → ∃ b ∈ A, h b = v) →
      (u = v0 → ∃ b ∈ A, h b = v0) →
      (u ≠ v0 → ∃ b ∈ A, ∃ b' ∈ A, b ≠ b' ∧ h b = v0 ∧ h b' = v0) →
      (∀ v ∈ p.support, v ∈ N) →
      ∃ h' : ℕ → ℕ, (∀ b, b ∉ A → h' b = h b) ∧ (∀ b, h' b = h b ∨ H.Adj (h b) (h' b)) ∧
        ∀ v ∈ N, ∃ b ∈ A, h' b = v := by
  induction p with
  | @nil u =>
    intro _ A N h h1 h2 _ _
    refine ⟨h, fun _ _ => rfl, fun _ => Or.inl rfl, fun v hv => ?_⟩
    by_cases e : v = u
    · subst e; exact h2 rfl
    · exact h1 v hv e
  | @cons u u' v0 hadj p ih =>
    intro hp A N h h1 _ h3 h4
    rw [SimpleGraph.Walk.cons_isPath_iff] at hp
    have huv : u ≠ v0 := fun e => hp.2 (e ▸ p.end_mem_support)
    obtain ⟨b, hb, b', hb', hbb, e1, e2⟩ := h3 huv
    have hu'N : u' ∈ N := h4 u' (by simp)
    have key : ∃ o ∈ A, h o = u' ∧ (u' = v0 → ∃ b ∈ A.erase o, h b = v0) ∧
        (u' ≠ v0 → ∃ b ∈ A.erase o, ∃ b' ∈ A.erase o, b ≠ b' ∧ h b = v0 ∧ h b' = v0) := by
      by_cases e : u' = v0
      · exact ⟨b, hb, e1.trans e.symm, fun _ => ⟨b', Finset.mem_erase.2 ⟨hbb.symm, hb'⟩, e2⟩,
          fun h => absurd e h⟩
      · obtain ⟨o, ho, ho'⟩ := h1 u' hu'N hadj.ne'
        exact ⟨o, ho, ho', fun h => absurd h e, fun _ =>
          ⟨b, Finset.mem_erase.2 ⟨fun q => e (by rw [← ho', ← q, e1]), hb⟩,
            b', Finset.mem_erase.2 ⟨fun q => e (by rw [← ho', ← q, e2]), hb'⟩, hbb, e1, e2⟩⟩
    obtain ⟨o, ho, ho', c1, c2⟩ := key
    obtain ⟨g, g1, g2, g3⟩ := ih hp.1 (A.erase o) (N.erase u) h
      (fun v hv hne => by
        obtain ⟨b, hb, e⟩ := h1 v (Finset.mem_of_mem_erase hv) (Finset.ne_of_mem_erase hv)
        exact ⟨b, Finset.mem_erase.2 ⟨fun q => hne (by rw [← e, q, ho']), hb⟩, e⟩) c1 c2
      (fun v hv => Finset.mem_erase.2 ⟨fun q => hp.2 (q ▸ hv), h4 v (by simp [hv])⟩)
    refine ⟨Function.update g o u, fun b hb => ?_, fun b => ?_, fun v hv => ?_⟩
    · have : b ≠ o := fun q => hb (q ▸ ho)
      rw [Function.update_of_ne this]
      exact g1 b (fun q => hb (Finset.mem_of_mem_erase q))
    · by_cases e : b = o
      · subst e; right; rw [Function.update_self, ho']; exact hadj.symm
      · rw [Function.update_of_ne e]; exact g2 b
    · by_cases e : v = u
      · exact ⟨o, ho, by rw [Function.update_self, e]⟩
      · obtain ⟨b, hb, e'⟩ := g3 v (Finset.mem_erase.2 ⟨e, hv⟩)
        exact ⟨b, Finset.mem_of_mem_erase hb,
          by rw [Function.update_of_ne (Finset.ne_of_mem_erase hb)]; exact e'⟩

theorem rtg_mono {r s : ℕ → ℕ → Prop} (h : ∀ a b, r a b → s a b) {u v : ℕ}
    (H : Relation.ReflTransGen r u v) : Relation.ReflTransGen s u v := by
  induction H with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hxy ih => exact ih.tail (h _ _ hxy)

theorem reachable_of_rtg {H : SimpleGraph ℕ} {r : ℕ → ℕ → Prop}
    (hr : ∀ x y, r x y → x ≠ y → H.Adj x y) {u v : ℕ} (h : Relation.ReflTransGen r u v) :
    H.Reachable u v := by
  induction h with
  | refl => exact SimpleGraph.Reachable.refl _
  | @tail x y _ hxy ih =>
    by_cases e : x = y
    · subst e; exact ih
    · exact ih.trans (hr x y hxy e).reachable

theorem walk_support {H : SimpleGraph ℕ} {P : ℕ → Prop} (hP : ∀ x y, H.Adj x y → P y) {u v : ℕ}
    (p : H.Walk u v) (hu : P u) : ∀ x ∈ p.support, P x := by
  induction p with
  | nil => intro x hx; simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hx; exact hx ▸ hu
  | cons h p ih =>
    intro x hx
    rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact hu
    · exact ih (hP _ _ h) x hx

/-! ## The public record -/

/-- The part of a register that lasts: whether the agent knows its node's name (`kn`), that name (`hm`);
and the record of the node named by the agent's label: is the name in use (`nm`), its component (`co`),
one stored edge (`he`, from `eu` by port `ep` to `ez`, back by port `er`), the next untested port (`ptr`),
no port left (`dn`), a candidate (`fl`). -/
structure Core where
  kn : Bool
  hm : ℕ
  nm : Bool
  co : ℕ
  he : Bool
  eu : ℕ
  ep : ℕ
  ez : ℕ
  er : ℕ
  ptr : ℕ
  dn : Bool
  fl : Bool

/-- The core at the start: nothing known, no name in use. -/
def Core.zero : Core := ⟨false, 0, false, 0, false, 0, 0, 0, 0, 0, false, false⟩

/-- Two agents are on the node named `v`. -/
def Ext (k : ℕ) (g : ℕ → Core) (v : ℕ) : Prop :=
  ∃ b < k, ∃ b' < k, b ≠ b' ∧ (g b).hm = v ∧ (g b').hm = v

/-- The named node `w` is a candidate, and its component has a node with two agents. -/
def Cand (k : ℕ) (g : ℕ → Core) (w : ℕ) : Prop :=
  w < k ∧ (g w).nm = true ∧ (g w).fl = true ∧
    ∃ v < k, (g v).nm = true ∧ (g v).co = (g w).co ∧ Ext k g v

/-- What the team does next: nothing, a test for the node of an agent, a test of the port of a candidate,
or a scan. -/
inductive Sel where
  | idle
  | probe (a : ℕ)
  | expl (a w : ℕ)
  | scan

/-- The choice, a function of the public cores only, so all agents make the same one. -/
noncomputable def sel (k : ℕ) (g : ℕ → Core) : Sel :=
  if h : ∃ a < k, (g a).kn = false then .probe h.choose
  else if h : ∃ q : ℕ × ℕ, Cand k g q.2 ∧ q.1 < k ∧ (g q.1).hm = q.2 then
    .expl h.choose.1 h.choose.2
  else if ∃ v < k, (g v).nm = true ∧ Ext k g v then .scan
  else .idle

/-- A stored edge, in either direction: from the node named `v` by port `p` to the node named `z`. -/
def E (k : ℕ) (g : ℕ → Core) (v z p : ℕ) : Prop :=
  ∃ s < k, (g s).nm = true ∧ (g s).he = true ∧
    (((g s).eu = v ∧ (g s).ep = p ∧ (g s).ez = z) ∨ ((g s).ez = v ∧ (g s).er = p ∧ (g s).eu = z))

/-- A shift: every agent but `a` stays or takes one stored edge, and every named node stays occupied. -/
def Good (k : ℕ) (g : ℕ → Core) (a : ℕ) (h' : ℕ → ℕ) : Prop :=
  (∀ b < k, b ≠ a → h' b = (g b).hm ∨ ∃ p, E k g (g b).hm (h' b) p) ∧
    (∀ v < k, (g v).nm = true → ∃ b < k, b ≠ a ∧ h' b = v) ∧
    ∀ w, (g a).hm = w → ∀ b < k, (g (g b).hm).co ≠ (g w).co → h' b = (g b).hm

/-- The shift the team uses. -/
noncomputable def rearr (k : ℕ) (g : ℕ → Core) (a : ℕ) : ℕ → ℕ :=
  if h : ∃ h', Good k g a h' then h.choose else fun b => (g b).hm

/-- A name not in use. -/
noncomputable def fresh (k : ℕ) (g : ℕ → Core) : ℕ :=
  if h : ∃ x < k, (g x).nm = false then h.choose else 0

/-- The cores after the test for the node of `a`: `a` and the agents whose count fell know the name `a`. -/
noncomputable def probeC (a : ℕ) (lo : ℕ → Bool) (g : ℕ → Core) (l : ℕ) : Core :=
  if l = a then ⟨true, a, true, a, false, 0, 0, 0, 0, 0, false, false⟩
  else if lo l = true then { g l with kn := true, hm := a } else g l

/-- The cores after `w` turned out to have no untested port. -/
noncomputable def doneC (w : ℕ) (g : ℕ → Core) (l : ℕ) : Core :=
  if l = w then { g l with dn := true } else g l

/-- The cores after the tested port of `w` led to the occupied node `z`: the components are joined. -/
noncomputable def mergeC (D w z q : ℕ) (g : ℕ → Core) (l : ℕ) : Core :=
  { g l with
    co := if (g l).co = (g w).co then (g z).co else (g l).co
    fl := if (g l).co = (g w).co ∨ (g l).co = (g z).co then false else (g l).fl
    ptr := if l = w then min ((g l).ptr + 1) D else (g l).ptr
    he := if l = (g w).co ∧ (g z).co ≠ (g w).co then true else (g l).he
    eu := if l = (g w).co ∧ (g z).co ≠ (g w).co then w else (g l).eu
    ep := if l = (g w).co ∧ (g z).co ≠ (g w).co then (g w).ptr else (g l).ep
    ez := if l = (g w).co ∧ (g z).co ≠ (g w).co then z else (g l).ez
    er := if l = (g w).co ∧ (g z).co ≠ (g w).co then q else (g l).er }

/-- The cores after the tested port of `w` led to a free node, which gets the name `x`. -/
noncomputable def fillC (D a w x q : ℕ) (h' : ℕ → ℕ) (g : ℕ → Core) (l : ℕ) : Core :=
  if l = x then
    ⟨(g l).kn, if l = a then x else h' l, true, (g w).co, true, w, (g w).ptr, x, q, 0, false, false⟩
  else { g l with
    hm := if l = a then x else h' l
    ptr := if l = w then min ((g l).ptr + 1) D else (g l).ptr
    fl := if (g l).co = (g w).co then false else (g l).fl }

/-! ## The invariant -/

section inv
variable {n D : ℕ} (G : PortGraph (Fin n) D)

/-- The port `p` of `v` exists and leads to `z`. -/
def PE (v : Fin n) (p : ℕ) (z : Fin n) : Prop :=
  ∃ h : p < D, p < G.degree v ∧ G.nbr v ⟨p, h⟩ = z

/-- The invariant between two steps; `loc v` is the node named `v`. -/
structure Inv (k : ℕ) (pos : ℕ → Fin n) (g : ℕ → Core) (loc : ℕ → Fin n) : Prop where
  kh : ∀ i < k, (g i).kn = true → (g i).hm < k ∧ (g (g i).hm).nm = true ∧ loc (g i).hm = pos i
  occ : ∀ v < k, (g v).nm = true → ∃ i < k, (g i).kn = true ∧ (g i).hm = v
  inj : ∀ u < k, ∀ v < k, (g u).nm = true → (g v).nm = true → loc u = loc v → u = v
  coh : ∀ i < k, ∀ j < k, pos i = pos j → (g i).kn = true → (g j).kn = true
  nk : ∀ v < k, (g v).nm = true → (g v).kn = true
  edge : ∀ s < k, (g s).nm = true → (g s).he = true →
    ((g s).eu < k ∧ (g (g s).eu).nm = true ∧ (g (g s).eu).co = (g s).co) ∧
    ((g s).ez < k ∧ (g (g s).ez).nm = true ∧ (g (g s).ez).co = (g s).co) ∧
    PE G (loc (g s).eu) (g s).ep (loc (g s).ez) ∧ PE G (loc (g s).ez) (g s).er (loc (g s).eu)
  rep : ∀ v < k, (g v).nm = true → (g v).co < k ∧ (g (g v).co).nm = true ∧
    (g (g v).co).co = (g v).co ∧ (g (g v).co).he = false
  conn : ∀ u < k, ∀ v < k, (g u).nm = true → (g v).nm = true → (g u).co = (g v).co →
    Relation.ReflTransGen (fun a b => ∃ p, E k g a b p) u v
  scan : ∀ v < k, (g v).nm = true → ∀ p < (g v).ptr, ∃ z < k, (g z).nm = true ∧
    (g z).co = (g v).co ∧ PE G (loc v) p (loc z)
  ple : ∀ v < k, (g v).nm = true → (g v).ptr ≤ G.degree (loc v)
  dne : ∀ v < k, (g v).nm = true → (g v).dn = true → G.degree (loc v) ≤ (g v).ptr

variable {G}

theorem E_symm {k : ℕ} {g : ℕ → Core} {u v : ℕ} (h : ∃ p, E k g u v p) : ∃ p, E k g v u p := by
  obtain ⟨p, s, hs, h1, h2, h3 | h3⟩ := h
  · exact ⟨(g s).er, s, hs, h1, h2, Or.inr ⟨h3.2.2, rfl, h3.1⟩⟩
  · exact ⟨(g s).ep, s, hs, h1, h2, Or.inl ⟨h3.2.2, rfl, h3.1⟩⟩

theorem Inv.E_facts {k : ℕ} {pos : ℕ → Fin n} {g : ℕ → Core} {loc : ℕ → Fin n}
    (I : Inv G k pos g loc) {u v p : ℕ} (h : E k g u v p) :
    (u < k ∧ (g u).nm = true) ∧ (v < k ∧ (g v).nm = true) ∧ (g u).co = (g v).co ∧
      PE G (loc u) p (loc v) := by
  obtain ⟨s, hs, h1, h2, h3 | h3⟩ := h
  · obtain ⟨a, b, c, d⟩ := I.edge s hs h1 h2
    obtain ⟨rfl, rfl, rfl⟩ := h3
    exact ⟨⟨a.1, a.2.1⟩, ⟨b.1, b.2.1⟩, a.2.2.trans b.2.2.symm, c⟩
  · obtain ⟨a, b, c, d⟩ := I.edge s hs h1 h2
    obtain ⟨rfl, rfl, rfl⟩ := h3
    exact ⟨⟨b.1, b.2.1⟩, ⟨a.1, a.2.1⟩, b.2.2.trans a.2.2.symm, d⟩

/-- **The shift exists**: with a double node in the component of `w`, the agents other than `a`
(an agent of `w`) can move at most one tree edge each so that every named node stays occupied. -/
theorem Inv.good_exists {k : ℕ} {pos : ℕ → Fin n} {g : ℕ → Core} {loc : ℕ → Fin n}
    (I : Inv G k pos g loc) {a w : ℕ} (hc : Cand k g w)
    (haw : (g a).hm = w) : ∃ h', Good k g a h' := by
  obtain ⟨hw, hwn, -, v, hv, hvn, hco, b, hb, b', hb', hbb, e1, e2⟩ := hc
  let H : SimpleGraph ℕ := SimpleGraph.fromRel fun x y => ∃ p, E k g x y p
  have hH : ∀ x y, H.Adj x y ↔ x ≠ y ∧ ∃ p, E k g x y p := fun x y => by
    rw [SimpleGraph.fromRel_adj]
    exact ⟨fun h => ⟨h.1, h.2.elim id E_symm⟩, fun h => ⟨h.1, Or.inl h.2⟩⟩
  have hr : H.Reachable w v :=
    reachable_of_rtg (fun x y h e => (hH x y).2 ⟨e, h⟩) (I.conn w hw v hv hwn hvn hco.symm)
  obtain ⟨p, hp⟩ := hr.exists_isPath
  have hsup := walk_support (P := fun x => x < k ∧ (g x).nm = true)
    (fun x y h => by obtain ⟨-, p, hp⟩ := (hH x y).1 h; exact (I.E_facts hp).2.1) p ⟨hw, hwn⟩
  obtain ⟨h', -, h2, h3⟩ := shift_path H p hp ((Finset.range k).erase a)
    ((Finset.range k).filter fun x => (g x).nm = true) (fun b => (g b).hm)
    (fun x hx hne => by
      simp only [Finset.mem_filter, Finset.mem_range] at hx
      obtain ⟨i, hi, -, hi'⟩ := I.occ x hx.1 hx.2
      exact ⟨i, by simp only [Finset.mem_erase, Finset.mem_range]; exact
        ⟨fun q => hne (by rw [← hi', q, haw]), hi⟩, hi'⟩)
    (fun e => by
      by_cases q : b = a
      · exact ⟨b', by simp only [Finset.mem_erase, Finset.mem_range]; exact ⟨fun r => hbb (q.trans r.symm), hb'⟩, e2⟩
      · exact ⟨b, by simp only [Finset.mem_erase, Finset.mem_range]; exact ⟨q, hb⟩, e1⟩)
    (fun e => ⟨b, by simp only [Finset.mem_erase, Finset.mem_range]; exact
        ⟨fun q => e (by rw [← haw, ← q, e1]), hb⟩, b',
        by simp only [Finset.mem_erase, Finset.mem_range]; exact
        ⟨fun q => e (by rw [← haw, ← q, e2]), hb'⟩, hbb, e1, e2⟩)
    (fun x hx => by simpa using hsup x hx)
  refine ⟨fun b => if (g (g b).hm).co = (g w).co then h' b else (g b).hm,
    fun b _ _ => ?_, fun v hv hvn => ?_, fun w' hw' b _ hb => ?_⟩
  · (try dsimp only)
    split_ifs
    · rcases h2 b with h | h
      · exact Or.inl h
      · exact Or.inr ((hH _ _).1 h).2
    · exact Or.inl rfl
  · by_cases hvc : (g v).co = (g w).co
    · obtain ⟨b, hb, e⟩ := h3 v (by simp [hv, hvn])
      simp only [Finset.mem_erase, Finset.mem_range] at hb
      refine ⟨b, hb.2, hb.1, ?_⟩
      have : (g (g b).hm).co = (g v).co := by
        rcases h2 b with h | h
        · rw [← e, h]
        · obtain ⟨p, hp⟩ := ((hH _ _).1 h).2
          rw [← e]; exact (I.E_facts hp).2.2.1
      (try dsimp only)
      rw [ite_eq_left (this.trans hvc)]; exact e
    · obtain ⟨i, hi, -, hi'⟩ := I.occ v hv hvn
      refine ⟨i, hi, fun q => hvc (by rw [← hi', q, haw]), ?_⟩
      (try dsimp only)
      rw [hi', ite_eq_right hvc]
  · (try dsimp only)
    rw [ite_eq_right (by rw [← haw, hw']; exact hb)]

theorem Inv.fresh_exists {k : ℕ} {pos : ℕ → Fin n} {g : ℕ → Core} {loc : ℕ → Fin n}
    (I : Inv G k pos g loc) {v : ℕ} (hE : Ext k g v) : ∃ x < k, (g x).nm = false := by
  by_contra hcon
  push Not at hcon
  obtain ⟨b, hb, b', hb', hbb, e1, e2⟩ := hE
  have hs : Set.SurjOn (fun i => (g i).hm) (Finset.range k : Finset ℕ) (Finset.range k : Finset ℕ) := by
    intro x hx
    have hx' : x < k := by simpa using hx
    obtain ⟨i, hi, -, hi'⟩ := I.occ x hx' (by simpa using hcon x hx')
    exact ⟨i, by simpa using hi, hi'⟩
  have := Finset.injOn_of_surjOn_of_card_le _ (fun i hi => by
    have hi' : i < k := by simpa using hi
    have := (I.kh i hi' (I.nk i hi' (by simpa using hcon i hi'))).1
    simpa using this) hs le_rfl
  exact hbb (this (by simpa using hb) (by simpa using hb') (e1.trans e2.symm))

/-! ### The four changes of the record keep the invariant -/

theorem Inv.merge {k : ℕ} {pos : ℕ → Fin n} {g : ℕ → Core} {loc : ℕ → Fin n}
    (I : Inv G k pos g loc) {w z q : ℕ} (hw : w < k) (hwn : (g w).nm = true)
    (hz : z < k) (hzn : (g z).nm = true) (h1 : PE G (loc w) (g w).ptr (loc z))
    (h2 : PE G (loc z) q (loc w)) :
    Inv G k pos (mergeC D w z q g) loc := by
  have hptr : ∀ l, (mergeC D w z q g l).ptr = if l = w then (g l).ptr + 1 else (g l).ptr := by
    intro l
    show (if l = w then min ((g l).ptr + 1) D else (g l).ptr) = _
    split_ifs with e
    · subst e; have := h1.1; omega
    · rfl
  obtain ⟨r1, r2, r3, r4⟩ := I.rep w hw hwn
  obtain ⟨t1, t2, t3, t4⟩ := I.rep z hz hzn
  have hco : ∀ l, (mergeC D w z q g l).co = if (g l).co = (g w).co then (g z).co else (g l).co :=
    fun _ => rfl
  have hold : ∀ s, (g s).he = true → ¬ (s = (g w).co ∧ (g z).co ≠ (g w).co) := by
    rintro s hs ⟨rfl, -⟩; rw [r4] at hs; cases hs
  have hE : ∀ a b p, E k g a b p → E k (mergeC D w z q g) a b p := by
    rintro a b p ⟨s, hs, hn, hh, h⟩
    have := hold s hh
    refine ⟨s, hs, hn, ?_, ?_⟩
    · simp only [mergeC, this, ite_false]; exact hh
    · simpa only [mergeC, this, ite_false] using h
  have hconn : ∀ u < k, ∀ v < k, (g u).nm = true → (g v).nm = true → (g u).co = (g v).co →
      Relation.ReflTransGen (fun a b => ∃ p, E k (mergeC D w z q g) a b p) u v := by
    intro u hu v hv hun hvn h
    exact rtg_mono (fun a b ⟨p, hp⟩ => ⟨p, hE _ _ _ hp⟩)
      (I.conn u hu v hv hun hvn h)
  have hnew : (g z).co ≠ (g w).co → E k (mergeC D w z q g) w z (g w).ptr := by
    intro hne
    refine ⟨(g w).co, r1, r2, ?_, Or.inl ?_⟩ <;> simp [mergeC, hne]
  constructor
  · exact I.kh
  · exact I.occ
  · exact I.inj
  · exact I.coh
  · exact I.nk
  · intro s hs hsn hh
    by_cases hM : s = (g w).co ∧ (g z).co ≠ (g w).co
    · have e1 : (mergeC D w z q g s).eu = w := by simp only [mergeC, ite_eq_left hM]
      have e2 : (mergeC D w z q g s).ep = (g w).ptr := by simp only [mergeC, ite_eq_left hM]
      have e3 : (mergeC D w z q g s).ez = z := by simp only [mergeC, ite_eq_left hM]
      have e4 : (mergeC D w z q g s).er = q := by simp only [mergeC, ite_eq_left hM]
      rw [e1, e2, e3, e4, hco, hco, hco, hM.1, r3]
      refine ⟨⟨hw, hwn, rfl⟩, ⟨hz, hzn, ?_⟩, h1, h2⟩
      simp [hM.2]
    · have e0 : (mergeC D w z q g s).he = (g s).he := by simp only [mergeC, ite_eq_right hM]
      have e1 : (mergeC D w z q g s).eu = (g s).eu := by simp only [mergeC, ite_eq_right hM]
      have e2 : (mergeC D w z q g s).ep = (g s).ep := by simp only [mergeC, ite_eq_right hM]
      have e3 : (mergeC D w z q g s).ez = (g s).ez := by simp only [mergeC, ite_eq_right hM]
      have e4 : (mergeC D w z q g s).er = (g s).er := by simp only [mergeC, ite_eq_right hM]
      rw [e0] at hh
      obtain ⟨a, b, c, d⟩ := I.edge s hs hsn hh
      rw [e1, e2, e3, e4, hco, hco, hco, a.2.2, b.2.2]
      exact ⟨⟨a.1, a.2.1, rfl⟩, ⟨b.1, b.2.1, rfl⟩, c, d⟩
  · intro v hv hvn
    obtain ⟨s1, s2, s3, s4⟩ := I.rep v hv hvn
    have hhe : ∀ s, (g s).he = false → ¬ (s = (g w).co ∧ (g z).co ≠ (g w).co) →
        (mergeC D w z q g s).he = false := by
      intro s hs hM; simp only [mergeC, ite_eq_right hM]; exact hs
    rw [hco v]
    by_cases e : (g v).co = (g w).co
    · rw [ite_eq_left e]
      refine ⟨t1, t2, ?_, hhe _ t4 (fun h => h.2 h.1)⟩
      rw [hco, t3]; simp
    · rw [ite_eq_right e]
      refine ⟨s1, s2, ?_, hhe _ s4 (fun h => e h.1)⟩
      rw [hco, s3, ite_eq_right e]
  · intro u hu v hv hun hvn h
    rw [hco, hco] at h
    by_cases e1 : (g u).co = (g w).co <;> by_cases e2 : (g v).co = (g w).co
    · exact hconn u hu v hv hun hvn (e1.trans e2.symm)
    · rw [ite_eq_left e1, ite_eq_right e2] at h
      have hne : (g z).co ≠ (g w).co := h ▸ e2
      exact ((hconn u hu w hw hun hwn e1).tail ⟨_, hnew hne⟩).trans (hconn z hz v hv hzn hvn h)
    · rw [ite_eq_right e1, ite_eq_left e2] at h
      have hne : (g z).co ≠ (g w).co := h ▸ e1
      exact ((hconn u hu z hz hun hzn h).tail (E_symm ⟨_, hnew hne⟩)).trans
        (hconn w hw v hv hwn hvn e2.symm)
    · rw [ite_eq_right e1, ite_eq_right e2] at h
      exact hconn u hu v hv hun hvn h
  · intro v hv hvn p hp
    rw [hptr] at hp
    by_cases e : v = w ∧ p = (g w).ptr
    · obtain ⟨rfl, rfl⟩ := e
      refine ⟨z, hz, hzn, ?_, h1⟩
      rw [hco, hco]; simp
    · have hp' : p < (g v).ptr := by
        split_ifs at hp with q
        · subst q; have : p ≠ (g v).ptr := fun h => e ⟨rfl, h⟩
          omega
        · exact hp
      obtain ⟨y, hy, hyn, hyc, hyp⟩ := I.scan v hv hvn p hp'
      exact ⟨y, hy, hyn, by rw [hco, hco, hyc], hyp⟩
  · intro v hv hvn
    rw [hptr]
    split_ifs with e
    · subst e; exact h1.2.1
    · exact I.ple v hv hvn
  · intro v hv hvn hd
    have := I.dne v hv hvn hd
    rw [hptr]; split_ifs <;> omega

theorem Inv.probe {k : ℕ} {pos : ℕ → Fin n} {g : ℕ → Core} {loc : ℕ → Fin n}
    (I : Inv G k pos g loc) {a : ℕ} {lo : ℕ → Bool} (ha : a < k) (hka : (g a).kn = false)
    (hlo : ∀ l < k, l ≠ a → (lo l = true ↔ pos l = pos a)) :
    Inv G k pos (probeC a lo g) (Function.update loc a (pos a)) := by
  have hna : ∀ v < k, (g v).nm = true → v ≠ a := by
    rintro v hv hn rfl; rw [I.nk v hv hn] at hka; cases hka
  have hat : ∀ l < k, pos l = pos a → (g l).kn = false := by
    intro l hl h
    by_contra hc
    rw [I.coh l hl a ha h (by simpa using hc)] at hka; cases hka
  have f0 : probeC a lo g a = ⟨true, a, true, a, false, 0, 0, 0, 0, 0, false, false⟩ := by simp [probeC]
  have f1 : ∀ l, l ≠ a → (probeC a lo g l).nm = (g l).nm ∧ (probeC a lo g l).co = (g l).co ∧
      (probeC a lo g l).he = (g l).he ∧ (probeC a lo g l).eu = (g l).eu ∧
      (probeC a lo g l).ep = (g l).ep ∧ (probeC a lo g l).ez = (g l).ez ∧
      (probeC a lo g l).er = (g l).er ∧ (probeC a lo g l).ptr = (g l).ptr ∧
      (probeC a lo g l).dn = (g l).dn := by
    intro l hl; unfold probeC; rw [ite_eq_right hl]; split_ifs <;> simp
  have fk : ∀ l < k, pos l ≠ pos a → probeC a lo g l = g l := by
    intro l hl h
    have hla : l ≠ a := fun e => h (e ▸ rfl)
    unfold probeC
    rw [ite_eq_right hla, ite_eq_right (fun e => h ((hlo l hl hla).1 e))]
  have fp : ∀ l < k, pos l = pos a → (probeC a lo g l).kn = true ∧ (probeC a lo g l).hm = a := by
    intro l hl h
    unfold probeC
    by_cases e : l = a
    · simp [e]
    · rw [ite_eq_right e, ite_eq_left ((hlo l hl e).2 h)]; simp
  have hl' : ∀ l, l ≠ a → Function.update loc a (pos a) l = loc l :=
    fun l h => Function.update_of_ne h _ _
  have hnm : ∀ v, v ≠ a → (probeC a lo g v).nm = true → (g v).nm = true := by
    intro v h; rw [(f1 v h).1]; exact id
  have hlne : ∀ v < k, (g v).nm = true → loc v ≠ pos a := by
    intro v hv hn e
    obtain ⟨i, hi, hik, hih⟩ := I.occ v hv hn
    have := (I.kh i hi hik).2.2
    rw [hih, e] at this
    rw [hat i hi this.symm] at hik; cases hik
  have hE : ∀ x y p, E k g x y p → E k (probeC a lo g) x y p := by
    rintro x y p ⟨s, hs, hn, hh, h⟩
    obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9⟩ := f1 s (hna s hs hn)
    exact ⟨s, hs, by rw [c1, hn], by rw [c3, hh], by rw [c4, c5, c6, c7]; exact h⟩
  constructor
  · intro i hi hk
    by_cases e : pos i = pos a
    · rw [(fp i hi e).2, f0]; exact ⟨ha, rfl, by simp [e]⟩
    · rw [fk i hi e] at hk ⊢
      obtain ⟨c1, c2, c3⟩ := I.kh i hi hk
      have := hna _ c1 c2
      rw [(f1 _ this).1, hl' _ this]; exact ⟨c1, c2, c3⟩
  · intro v hv hn
    by_cases e : v = a
    · subst e; exact ⟨v, hv, (fp v hv rfl)⟩
    · obtain ⟨i, hi, hik, hih⟩ := I.occ v hv (hnm v e hn)
      have : pos i ≠ pos a := fun q => by rw [hat i hi q] at hik; cases hik
      exact ⟨i, hi, by rw [fk i hi this]; exact ⟨hik, hih⟩⟩
  · intro u hu v hv hun hvn h
    by_cases e1 : u = a <;> by_cases e2 : v = a
    · rw [e1, e2]
    · rw [e1, hl' v e2, Function.update_self] at h
      exact absurd h.symm (hlne v hv (hnm v e2 hvn))
    · rw [e2, hl' u e1, Function.update_self] at h
      exact absurd h (hlne u hu (hnm u e1 hun))
    · rw [hl' u e1, hl' v e2] at h
      exact I.inj u hu v hv (hnm u e1 hun) (hnm v e2 hvn) h
  · intro i hi j hj h hk
    by_cases e : pos i = pos a
    · exact (fp j hj (h ▸ e)).1
    · rw [fk i hi e] at hk
      rw [fk j hj (h ▸ e)]; exact I.coh i hi j hj h hk
  · intro v hv hn
    by_cases e : pos v = pos a
    · exact (fp v hv e).1
    · have := fk v hv e
      rw [this] at hn ⊢; exact I.nk v hv hn
  · intro s hs hn hh
    by_cases e : s = a
    · subst e; rw [f0] at hh; cases hh
    · obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9⟩ := f1 s e
      rw [c1] at hn; rw [c3] at hh
      obtain ⟨x, y, z, t⟩ := I.edge s hs hn hh
      have q1 := hna _ x.1 x.2.1
      have q2 := hna _ y.1 y.2.1
      rw [c2, c4, c5, c6, c7, (f1 _ q1).1, (f1 _ q1).2.1, (f1 _ q2).1, (f1 _ q2).2.1,
        hl' _ q1, hl' _ q2]
      exact ⟨x, y, z, t⟩
  · intro v hv hn
    by_cases e : v = a
    · subst e; rw [f0]; exact ⟨hv, by rw [f0]; exact ⟨rfl, rfl, rfl⟩⟩
    · obtain ⟨x, y, z, t⟩ := I.rep v hv (hnm v e hn)
      have q := hna _ x y
      rw [(f1 v e).2.1, (f1 _ q).1, (f1 _ q).2.1, (f1 _ q).2.2.1]; exact ⟨x, y, z, t⟩
  · intro u hu v hv hun hvn h
    by_cases e1 : u = a <;> by_cases e2 : v = a
    · rw [e1, e2]
    · rw [e1, f0, (f1 v e2).2.1] at h
      obtain ⟨x, y, -, -⟩ := I.rep v hv (hnm v e2 hvn)
      exact absurd h.symm (hna _ x y)
    · rw [e2, f0, (f1 u e1).2.1] at h
      obtain ⟨x, y, -, -⟩ := I.rep u hu (hnm u e1 hun)
      exact absurd h (hna _ x y)
    · rw [(f1 u e1).2.1, (f1 v e2).2.1] at h
      exact rtg_mono (fun a b ⟨p, hp⟩ => ⟨p, hE _ _ _ hp⟩)
        (I.conn u hu v hv (hnm u e1 hun) (hnm v e2 hvn) h)
  · intro v hv hn p hp
    by_cases e : v = a
    · subst e; rw [f0] at hp; exact absurd hp (Nat.not_lt_zero _)
    · rw [(f1 v e).2.2.2.2.2.2.2.1] at hp
      obtain ⟨z, hz, hzn, hzc, hzp⟩ := I.scan v hv (hnm v e hn) p hp
      have q := hna z hz hzn
      exact ⟨z, hz, by rw [(f1 z q).1, hzn], by rw [(f1 z q).2.1, (f1 v e).2.1, hzc],
        by rw [hl' _ e, hl' _ q]; exact hzp⟩
  · intro v hv hn
    by_cases e : v = a
    · subst e; rw [f0]; exact Nat.zero_le _
    · rw [(f1 v e).2.2.2.2.2.2.2.1, hl' _ e]; exact I.ple v hv (hnm v e hn)
  · intro v hv hn hd
    by_cases e : v = a
    · subst e; rw [f0] at hd; cases hd
    · rw [(f1 v e).2.2.2.2.2.2.2.1, hl' _ e]
      rw [(f1 v e).2.2.2.2.2.2.2.2] at hd
      exact I.dne v hv (hnm v e hn) hd

theorem Inv.fill {k : ℕ} {pos pos' : ℕ → Fin n} {g : ℕ → Core} {loc : ℕ → Fin n}
    (I : Inv G k pos g loc) (hall : ∀ i < k, (g i).kn = true) {a w x q : ℕ} {y : Fin n}
    {h' : ℕ → ℕ} (ha : a < k) (hw : w < k) (hwn : (g w).nm = true) (hx : x < k)
    (hxn : (g x).nm = false) (hG : Good k g a h') (h1 : PE G (loc w) (g w).ptr y)
    (h2 : PE G y q (loc w)) (hfree : ∀ v < k, (g v).nm = true → loc v ≠ y)
    (hpa : pos' a = y) (hpos : ∀ l < k, l ≠ a → pos' l = loc (h' l)) :
    Inv G k pos' (fillC D a w x q h' g) (Function.update loc x y) := by
  have hne : ∀ v, (g v).nm = true → v ≠ x := by
    rintro v hv rfl; rw [hxn] at hv; cases hv
  have hgood : ∀ l < k, l ≠ a → h' l < k ∧ (g (h' l)).nm = true := by
    intro l hl hla
    rcases hG.1 l hl hla with e | ⟨p, hp⟩
    · rw [e]; have := I.kh l hl (hall l hl); exact ⟨this.1, this.2.1⟩
    · exact (I.E_facts hp).2.1
  have hl' : ∀ l, l ≠ x → Function.update loc x y l = loc l :=
    fun l h => Function.update_of_ne h _ _
  have fkn : ∀ l, (fillC D a w x q h' g l).kn = (g l).kn := by
    intro l; unfold fillC; split_ifs <;> rfl
  have fhm : ∀ l, (fillC D a w x q h' g l).hm = if l = a then x else h' l := by
    intro l; unfold fillC; by_cases e : l = x <;> simp [e]
  have f0 : (fillC D a w x q h' g x).nm = true ∧ (fillC D a w x q h' g x).co = (g w).co ∧
      (fillC D a w x q h' g x).he = true ∧ (fillC D a w x q h' g x).eu = w ∧
      (fillC D a w x q h' g x).ep = (g w).ptr ∧ (fillC D a w x q h' g x).ez = x ∧
      (fillC D a w x q h' g x).er = q ∧ (fillC D a w x q h' g x).ptr = 0 ∧
      (fillC D a w x q h' g x).dn = false := by
    unfold fillC; simp
  have f1 : ∀ l, l ≠ x → (fillC D a w x q h' g l).nm = (g l).nm ∧
      (fillC D a w x q h' g l).co = (g l).co ∧
      (fillC D a w x q h' g l).he = (g l).he ∧ (fillC D a w x q h' g l).eu = (g l).eu ∧
      (fillC D a w x q h' g l).ep = (g l).ep ∧ (fillC D a w x q h' g l).ez = (g l).ez ∧
      (fillC D a w x q h' g l).er = (g l).er ∧
      (fillC D a w x q h' g l).ptr = (if l = w then (g l).ptr + 1 else (g l).ptr) ∧
      (fillC D a w x q h' g l).dn = (g l).dn := by
    intro l hl; unfold fillC; rw [ite_eq_right hl]
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, rfl⟩
    show (if l = w then min ((g l).ptr + 1) D else (g l).ptr) = _
    split_ifs with e
    · subst e; have := h1.1; omega
    · rfl
  have hnm : ∀ v, v ≠ x → (fillC D a w x q h' g v).nm = true → (g v).nm = true := by
    intro v h; rw [(f1 v h).1]; exact id
  have hE : ∀ u v p, E k g u v p → E k (fillC D a w x q h' g) u v p := by
    rintro u v p ⟨s, hs, hn, hh, h⟩
    obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9⟩ := f1 s (hne s hn)
    exact ⟨s, hs, by rw [c1, hn], by rw [c3, hh], by rw [c4, c5, c6, c7]; exact h⟩
  have hnew : E k (fillC D a w x q h' g) w x (g w).ptr :=
    ⟨x, hx, f0.1, f0.2.2.1, Or.inl ⟨f0.2.2.2.1, f0.2.2.2.2.1, f0.2.2.2.2.2.1⟩⟩
  have hwx := hne w hwn
  have hconn : ∀ u < k, ∀ v < k, (g u).nm = true → (g v).nm = true → (g u).co = (g v).co →
      Relation.ReflTransGen (fun c d => ∃ p, E k (fillC D a w x q h' g) c d p) u v := by
    intro u hu v hv hun hvn h
    exact rtg_mono (fun a b ⟨p, hp⟩ => ⟨p, hE _ _ _ hp⟩)
      (I.conn u hu v hv hun hvn h)
  constructor
  · intro i hi _
    rw [fhm]
    by_cases e : i = a
    · rw [ite_eq_left e, f0.1, Function.update_self, e, hpa]; exact ⟨hx, rfl, rfl⟩
    · obtain ⟨c1, c2⟩ := hgood i hi e
      have c3 := hne _ c2
      rw [ite_eq_right e, (f1 _ c3).1, hl' _ c3, hpos i hi e]; exact ⟨c1, c2, rfl⟩
  · intro v hv hn
    by_cases e : v = x
    · exact ⟨a, ha, by rw [fkn]; exact hall a ha, by rw [fhm, ite_eq_left rfl, e]⟩
    · obtain ⟨b, hb, hba, hbv⟩ := hG.2.1 v hv (hnm v e hn)
      exact ⟨b, hb, by rw [fkn]; exact hall b hb, by rw [fhm, ite_eq_right hba, hbv]⟩
  · intro u hu v hv hun hvn h
    by_cases e1 : u = x <;> by_cases e2 : v = x
    · rw [e1, e2]
    · rw [e1, hl' v e2, Function.update_self] at h
      exact absurd h.symm (hfree v hv (hnm v e2 hvn))
    · rw [e2, hl' u e1, Function.update_self] at h
      exact absurd h (hfree u hu (hnm u e1 hun))
    · rw [hl' u e1, hl' v e2] at h
      exact I.inj u hu v hv (hnm u e1 hun) (hnm v e2 hvn) h
  · intro i _ j hj _ _
    rw [fkn]; exact hall j hj
  · intro v hv _
    rw [fkn]; exact hall v hv
  · intro s hs hn hh
    by_cases e : s = x
    · subst e
      obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9⟩ := f0
      rw [c2, c4, c5, c6, c7, (f1 w hwx).1, (f1 w hwx).2.1, hl' _ hwx, Function.update_self, c1, c2]
      exact ⟨⟨hw, hwn, rfl⟩, ⟨hs, rfl, rfl⟩, h1, h2⟩
    · obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9⟩ := f1 s e
      rw [c1] at hn; rw [c3] at hh
      obtain ⟨x, y, z, t⟩ := I.edge s hs hn hh
      have q1 := hne _ x.2.1
      have q2 := hne _ y.2.1
      rw [c2, c4, c5, c6, c7, (f1 _ q1).1, (f1 _ q1).2.1, (f1 _ q2).1, (f1 _ q2).2.1,
        hl' _ q1, hl' _ q2]
      exact ⟨x, y, z, t⟩
  · intro v hv hn
    have key : ∀ v < k, (g v).nm = true → (g v).co < k ∧
        (fillC D a w x q h' g (g v).co).nm = true ∧
        (fillC D a w x q h' g (g v).co).co = (g v).co ∧
        (fillC D a w x q h' g (g v).co).he = false := by
      intro v hv hn
      obtain ⟨x, y, z, t⟩ := I.rep v hv hn
      have q := hne _ y
      rw [(f1 _ q).1, (f1 _ q).2.1, (f1 _ q).2.2.1]; exact ⟨x, y, z, t⟩
    by_cases e : v = x
    · rw [e, f0.2.1]; exact key w hw hwn
    · rw [(f1 v e).2.1]; exact key v hv (hnm v e hn)
  · intro u hu v hv hun hvn h
    by_cases e1 : u = x <;> by_cases e2 : v = x
    · rw [e1, e2]
    · rw [e1, f0.2.1, (f1 v e2).2.1] at h
      rw [e1]
      exact Relation.ReflTransGen.head (E_symm ⟨_, hnew⟩)
        (hconn w hw v hv hwn (hnm v e2 hvn) h)
    · rw [e2, f0.2.1, (f1 u e1).2.1] at h
      rw [e2]
      exact (hconn u hu w hw (hnm u e1 hun) hwn h).tail ⟨_, hnew⟩
    · rw [(f1 u e1).2.1, (f1 v e2).2.1] at h
      exact hconn u hu v hv (hnm u e1 hun) (hnm v e2 hvn) h
  · intro v hv hn p hp
    by_cases e : v = x
    · rw [e, f0.2.2.2.2.2.2.2.1] at hp; exact absurd hp (Nat.not_lt_zero _)
    · rw [(f1 v e).2.2.2.2.2.2.2.1] at hp
      by_cases e' : v = w ∧ p = (g w).ptr
      · obtain ⟨rfl, rfl⟩ := e'
        exact ⟨x, hx, f0.1, by rw [f0.2.1, (f1 v e).2.1],
          by rw [hl' _ e, Function.update_self]; exact h1⟩
      · have hp' : p < (g v).ptr := by
          split_ifs at hp with q
          · subst q; have : p ≠ (g v).ptr := fun h => e' ⟨rfl, h⟩
            omega
          · exact hp
        obtain ⟨z, hz, hzn, hzc, hzp⟩ := I.scan v hv (hnm v e hn) p hp'
        have q := hne z hzn
        exact ⟨z, hz, by rw [(f1 z q).1, hzn], by rw [(f1 z q).2.1, (f1 v e).2.1, hzc],
          by rw [hl' _ e, hl' _ q]; exact hzp⟩
  · intro v hv hn
    by_cases e : v = x
    · rw [e, f0.2.2.2.2.2.2.2.1]; exact Nat.zero_le _
    · rw [(f1 v e).2.2.2.2.2.2.2.1, hl' _ e]
      split_ifs with q
      · subst q; exact h1.2.1
      · exact I.ple v hv (hnm v e hn)
  · intro v hv hn hd
    by_cases e : v = x
    · rw [e, f0.2.2.2.2.2.2.2.2] at hd; cases hd
    · rw [(f1 v e).2.2.2.2.2.2.2.2] at hd
      have := I.dne v hv (hnm v e hn) hd
      rw [(f1 v e).2.2.2.2.2.2.2.1, hl' _ e]; split_ifs <;> omega

/-! ### The end, and the measure -/

/-- A component with a double node has a node whose ports are not used up. -/
theorem Inv.open_node {k : ℕ} {pos : ℕ → Fin n} {g : ℕ → Core} {loc : ℕ → Fin n}
    (I : Inv G k pos g loc) (hkn : k ≤ n) (hconn : ∀ u v, Relation.ReflTransGen (PortAdj G) u v)
    (hall : ∀ i < k, (g i).kn = true) {v : ℕ} (hv : v < k) (hvn : (g v).nm = true)
    (hE : Ext k g v) : ∃ w < k, (g w).nm = true ∧ (g w).co = (g v).co ∧
      (g w).ptr < G.degree (loc w) := by
  by_contra hcon
  push Not at hcon
  obtain ⟨i, hi, j, hj, hij, e1, e2⟩ := hE
  have hcl : ∀ y : Fin n, ∃ w < k, (g w).nm = true ∧ (g w).co = (g v).co ∧ loc w = y := by
    intro y
    induction hconn (loc v) y with
    | refl => exact ⟨_, hv, hvn, rfl, rfl⟩
    | @tail x y _ hxy ih =>
      obtain ⟨w, hw, hwn, hwc, rfl⟩ := ih
      obtain ⟨q, hq, rfl⟩ := hxy
      have hle := hcon w hw hwn hwc
      obtain ⟨z, hz, hzn, hzc, h, -, hzp⟩ := I.scan w hw hwn q.val (by omega)
      exact ⟨z, hz, hzn, hzc.trans hwc, hzp.symm⟩
  have hpi := (I.kh i hi (hall i hi)).2.2
  have hpj := (I.kh j hj (hall j hj)).2.2
  have hsurj : ∀ y : Fin n, ∃ b ∈ (Finset.range k).erase i, pos b = y := by
    intro y
    obtain ⟨w, hw, hwn, -, rfl⟩ := hcl y
    obtain ⟨b, hb, hbk, hbw⟩ := I.occ w hw hwn
    have hb3 := (I.kh b hb hbk).2.2
    rw [hbw] at hb3
    by_cases e : b = i
    · refine ⟨j, by simp [hij.symm, hj], ?_⟩
      rw [← hpj, e2, ← e1, ← e, hbw]
    · exact ⟨b, by simp [e, hb], hb3.symm⟩
  have hc := Finset.card_le_card (s := (Finset.univ : Finset (Fin n)))
    (t := ((Finset.range k).erase i).image pos) (fun v _ => by
      obtain ⟨b, hb, e⟩ := hsurj v; exact Finset.mem_image.2 ⟨b, hb, e⟩)
  have hc2 := hc.trans Finset.card_image_le
  rw [Finset.card_univ, Fintype.card_fin, Finset.card_erase_of_mem (by simpa using hi),
    Finset.card_range] at hc2
  omega

theorem Inv.dispersed {k : ℕ} {pos : ℕ → Fin n} {g : ℕ → Core} {loc : ℕ → Fin n}
    (I : Inv G k pos g loc) (hidle : sel k g = .idle) :
    ∀ i < k, ∀ j < k, i ≠ j → pos i ≠ pos j := by
  unfold sel at hidle
  split_ifs at hidle with h1 h2 h3
  push Not at h1 h3
  have hall : ∀ i < k, (g i).kn = true := fun i hi => by simpa using h1 i hi
  intro i hi j hj hij hp
  obtain ⟨a1, a2, a3⟩ := I.kh i hi (hall i hi)
  obtain ⟨b1, b2, b3⟩ := I.kh j hj (hall j hj)
  have hh : (g i).hm = (g j).hm := I.inj _ a1 _ b1 a2 b2 (by rw [a3, b3, hp])
  exact h3 _ a1 a2 ⟨i, hi, j, hj, hij, rfl, hh.symm⟩

/-! ### The change of the record after a scan -/

/-- The component `ρ` has a double node. -/
def Act (k : ℕ) (g : ℕ → Core) (ρ : ℕ) : Prop :=
  ∃ v < k, (g v).nm = true ∧ (g v).co = ρ ∧ Ext k g v

/-- After a scan: a node of an active component whose ports are used up is closed, a port into the
own component is passed, any other port makes the node a candidate. -/
noncomputable def scanC (D k : ℕ) (ex ok : ℕ → Bool) (g : ℕ → Core) (l : ℕ) : Core :=
  if Act k g (g l).co ∧ (g l).nm = true ∧ (g l).dn = false then
    { g l with
      dn := ex l
      ptr := if ex l = false ∧ ok l = true then min ((g l).ptr + 1) D else (g l).ptr
      fl := !ex l && !ok l }
  else g l

theorem Inv.scanned {k : ℕ} {pos : ℕ → Fin n} {g : ℕ → Core} {loc : ℕ → Fin n}
    (I : Inv G k pos g loc) {ex ok : ℕ → Bool}
    (hex : ∀ v < k, (g v).nm = true → (ex v = true ↔ G.degree (loc v) ≤ (g v).ptr))
    (hok : ∀ v < k, (g v).nm = true → ok v = true → ex v = false → Act k g (g v).co →
      ∃ z < k, (g z).nm = true ∧ (g z).co = (g v).co ∧ PE G (loc v) (g v).ptr (loc z)) :
    Inv G k pos (scanC D k ex ok g) loc := by
  have f : ∀ l, (scanC D k ex ok g l).kn = (g l).kn ∧ (scanC D k ex ok g l).hm = (g l).hm ∧
      (scanC D k ex ok g l).nm = (g l).nm ∧ (scanC D k ex ok g l).co = (g l).co ∧
      (scanC D k ex ok g l).he = (g l).he ∧ (scanC D k ex ok g l).eu = (g l).eu ∧
      (scanC D k ex ok g l).ep = (g l).ep ∧ (scanC D k ex ok g l).ez = (g l).ez ∧
      (scanC D k ex ok g l).er = (g l).er := by
    intro l; unfold scanC; split_ifs <;> simp
  have hE : ∀ a b p, E k (scanC D k ex ok g) a b p ↔ E k g a b p := by
    intro a b p; unfold E; simp only [f]
  constructor
  · simpa only [f] using I.kh
  · simpa only [f] using I.occ
  · simpa only [f] using I.inj
  · simpa only [f] using I.coh
  · simpa only [f] using I.nk
  · simpa only [f] using I.edge
  · simpa only [f] using I.rep
  · simpa only [f, hE] using I.conn
  · intro v hv hn p hp
    simp only [f] at hn ⊢
    by_cases h : p < (g v).ptr
    · exact I.scan v hv hn p h
    · unfold scanC at hp
      split_ifs at hp with h1 h2
      · have : p = (g v).ptr := by (try dsimp only at hp); omega
        subst this
        exact hok v hv hn h2.2 h2.1 h1.1
      · exact absurd hp h
      · exact absurd hp h
  · intro v hv hn
    simp only [f] at hn
    unfold scanC
    split_ifs with h1 h2
    · have : ¬ G.degree (loc v) ≤ (g v).ptr := fun q => by
        rw [(hex v hv hn).2 q] at h2; cases h2.1
      (try dsimp only)
      omega
    · exact I.ple v hv hn
    · exact I.ple v hv hn
  · intro v hv hn hd
    simp only [f] at hn
    by_cases h1 : Act k g (g v).co ∧ (g v).nm = true ∧ (g v).dn = false
    · unfold scanC at hd ⊢
      rw [ite_eq_left h1] at hd ⊢
      have := (hex v hv hn).1 hd
      show G.degree (loc v) ≤ if ex v = false ∧ ok v = true then _ else (g v).ptr
      rw [ite_eq_right (fun q => by have := q.1; rw [show ex v = true from hd] at this; cases this)]
      exact this
    · unfold scanC at hd ⊢
      rw [ite_eq_right h1] at hd ⊢
      exact I.dne v hv hn hd

/-! ### The measure of the single tests -/

/-- What a name counts for in the measure: 1, and 1 more when it stores an edge. -/
def wt (c : Core) : ℕ := if c.nm = true then 1 + c.he.toNat else 0

/-- The measure of the single tests: names in use and stored edges. -/
def Phi (k : ℕ) (g : ℕ → Core) : ℕ := ∑ v ∈ Finset.range k, wt (g v)

theorem Phi_lt {k : ℕ} {g g' : ℕ → Core} (h : ∀ v < k, wt (g v) ≤ wt (g' v)) {w : ℕ} (hw : w < k)
    (hlt : wt (g w) < wt (g' w)) : Phi k g < Phi k g' :=
  Finset.sum_lt_sum (fun v hv => h v (by simpa using hv)) ⟨w, by simpa using hw, hlt⟩

theorem Phi_le (k : ℕ) (g : ℕ → Core) : Phi k g ≤ 2 * k := by
  have : ∀ v ∈ Finset.range k, wt (g v) ≤ 2 := by
    intro v _; unfold wt
    have := (g v).he.toNat_le
    split_ifs <;> omega
  have := Finset.sum_le_card_nsmul _ _ _ this
  rw [Finset.card_range, smul_eq_mul] at this
  unfold Phi; omega

end inv

/-! ## Counting the scans: the chain of oldest open nodes -/

/-- The history of the scans of a set `K` of nodes, `m` scans long: `b v` is the scan at which `v`
joined, `e v` the scan at which it was closed (`dn v`), `N v u` says that `v` has passed a port to
`u`, `A v u` that they are adjacent. -/
structure Hist (K : Finset ℕ) (dn : ℕ → Prop) (N A : ℕ → ℕ → Prop) (b e : ℕ → ℕ) (m : ℕ) : Prop where
  bm : ∀ v ∈ K, b v ≤ m
  em : ∀ v ∈ K, dn v → e v ≤ m
  be : ∀ v ∈ K, dn v → b v ≤ e v
  grow : ∀ v ∈ K, ∀ β ≤ m, b v ≤ β → (dn v → β ≤ e v) →
    β ≤ b v + (K.filter fun u => N v u ∧ b u < β).card
  shut : ∀ v ∈ K, dn v → ∀ u ∈ K, A v u → b u ≤ e v
  busy : ∀ β < m, ∃ v ∈ K, b v ≤ β ∧ (dn v → β < e v)

theorem Hist.le {K : Finset ℕ} {dn : ℕ → Prop} {N A : ℕ → ℕ → Prop} {b e : ℕ → ℕ} {m : ℕ}
    (H : Hist K dn N A b e m) (hNA : ∀ v ∈ K, ∀ u ∈ K, N v u → A u v) : m ≤ 2 * K.card := by
  have key : ∀ c ≤ m, ∃ U W : Finset ℕ, U ⊆ K ∧ W ⊆ K ∧ c ≤ U.card + W.card ∧
      (∀ u ∈ U, dn u ∧ e u < c) ∧ ∀ u ∈ W, b u < c := by
    intro c
    induction c using Nat.strong_induction_on with
    | _ c ih =>
      intro hc
      rcases Nat.eq_zero_or_pos c with rfl | hpos
      · exact ⟨∅, ∅, by simp, by simp, by simp, by simp, by simp⟩
      · obtain ⟨v0, h0⟩ := H.busy (c - 1) (by omega)
        obtain ⟨v, hv, hmin⟩ := Finset.exists_min_image
          (K.filter fun v => b v ≤ c - 1 ∧ (dn v → c - 1 < e v)) b
          ⟨v0, Finset.mem_filter.2 h0⟩
        obtain ⟨hvK, hvb, hve⟩ := Finset.mem_filter.1 hv
        obtain ⟨U, W, hU, hW, hcard, hUe, hWb⟩ := ih (b v) (by omega) (by omega)
        have hg := H.grow v hvK c hc (by omega) (fun h => by have := hve h; omega)
        refine ⟨W, U ∪ (K.filter fun u => N v u ∧ b u < c), hW,
          Finset.union_subset hU (Finset.filter_subset _ _), ?_, ?_, ?_⟩
        · rw [Finset.card_union_of_disjoint]
          · omega
          · rw [Finset.disjoint_left]
            intro u hu hu'
            obtain ⟨h1, h2, -⟩ := Finset.mem_filter.1 hu'
            obtain ⟨h3, h4⟩ := hUe u hu
            have := H.shut u h1 h3 v hvK (hNA v hvK u h1 h2)
            omega
        · intro u hu
          have h1 := hWb u hu
          by_contra hcon
          have h2 : dn u → c - 1 < e u := fun hd => by
            by_contra h3; exact hcon ⟨hd, by omega⟩
          have := hmin u (Finset.mem_filter.2 ⟨hW hu, by omega, h2⟩)
          omega
        · intro u hu
          rcases Finset.mem_union.1 hu with hu | hu
          · have h1 := hUe u hu
            have h2 := H.be u (hU hu) h1.1
            omega
          · exact (Finset.mem_filter.1 hu).2.2
  obtain ⟨U, W, hU, hW, hcard, -, -⟩ := key m le_rfl
  have := Finset.card_le_card hU
  have := Finset.card_le_card hW
  omega

/-- The empty history. -/
theorem Hist.zero {K : Finset ℕ} {dn : ℕ → Prop} {N A : ℕ → ℕ → Prop} :
    Hist K dn N A (fun _ => 0) (fun _ => 0) 0 := by
  constructor <;> intros <;> omega

/-- New nodes join; ports may be passed, and nodes may be closed, without a scan being counted. -/
theorem Hist.join {K K' : Finset ℕ} {dn dn' : ℕ → Prop} {N N' A A' : ℕ → ℕ → Prop} {b e : ℕ → ℕ}
    {m : ℕ} (H : Hist K dn N A b e m) (hK : K ⊆ K') (hdn : ∀ v ∈ K, dn v → dn' v)
    (hN : ∀ v ∈ K, ∀ u ∈ K, N v u → N' v u)
    (hA : ∀ v ∈ K, dn v → ∀ u ∈ K', A' v u → u ∈ K ∧ A v u) :
    Hist K' dn' N' A' (fun v => if v ∈ K then b v else m)
      (fun v => if v ∈ K ∧ dn v then e v else m) m := by
  constructor
  · intro v hv; split_ifs with h
    · exact H.bm v h
    · exact le_rfl
  · intro v hv _
    split_ifs with h
    · exact H.em v h.1 h.2
    · exact le_rfl
  · intro v hv hd
    by_cases h : v ∈ K
    · by_cases h' : dn v
      · rw [ite_eq_left h, ite_eq_left ⟨h, h'⟩]; exact H.be v h h'
      · rw [ite_eq_left h, ite_eq_right (fun q => h' q.2)]; exact H.bm v h
    · rw [ite_eq_right h, ite_eq_right (fun q => h q.1)]
  · intro v hv β hβ hb hd
    try dsimp only at hb hd ⊢
    by_cases h : v ∈ K
    · rw [ite_eq_left h] at hb ⊢
      refine (H.grow v h β hβ hb (fun h' => ?_)).trans (Nat.add_le_add_left (Finset.card_le_card ?_) _)
      · have := hd (hdn v h h'); rwa [ite_eq_left ⟨h, h'⟩] at this
      · intro u hu
        obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.1 hu
        exact Finset.mem_filter.2 ⟨hK h1, hN v h u h1 h2, by rw [ite_eq_left h1]; exact h3⟩
    · rw [ite_eq_right h] at hb ⊢; omega
  · intro v hv hd u hu ha
    have hbu : (if u ∈ K then b u else m) ≤ m := by
      split_ifs with q
      · exact H.bm u q
      · exact le_rfl
    by_cases h : v ∈ K ∧ dn v
    · obtain ⟨h1, h2⟩ := hA v h.1 h.2 u hu ha
      rw [ite_eq_left h, ite_eq_left h1]; exact H.shut v h.1 h.2 u h1 h2
    · rw [ite_eq_right h]; exact hbu
  · intro β hβ
    obtain ⟨v, hv, h1, h2⟩ := H.busy β hβ
    refine ⟨v, hK hv, by rw [ite_eq_left hv]; exact h1, fun _ => ?_⟩
    by_cases h' : dn v
    · rw [ite_eq_left ⟨hv, h'⟩]; exact h2 h'
    · rw [ite_eq_right (fun q => h' q.2)]; exact hβ

/-- One more scan in which every open node passes a port to a node of `K` or is closed, and some
node stays open. -/
theorem Hist.scan {K : Finset ℕ} {dn dn' : ℕ → Prop} {N N' A : ℕ → ℕ → Prop} {b e : ℕ → ℕ} {m : ℕ}
    (H : Hist K dn N A b e m) (hdn : ∀ v ∈ K, dn v → dn' v)
    (hN : ∀ v ∈ K, ∀ u ∈ K, N v u → N' v u)
    (hstep : ∀ v ∈ K, ¬ dn' v → ∃ u ∈ K, N' v u ∧ ¬ N v u)
    (hopen : ∃ v ∈ K, ¬ dn' v) :
    Hist K dn' N' A b (fun v => if dn v then e v else m) (m + 1) := by
  have hsub : ∀ v ∈ K, ∀ β, (K.filter fun u => N v u ∧ b u < β) ⊆
      (K.filter fun u => N' v u ∧ b u < β) := by
    intro v hv β u hu
    obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.1 hu
    exact Finset.mem_filter.2 ⟨h1, hN v hv u h1 h2, h3⟩
  constructor
  · intro v hv; have := H.bm v hv; omega
  · intro v hv _
    split_ifs with h
    · have := H.em v hv h; omega
    · omega
  · intro v hv hd; split_ifs with h
    · exact H.be v hv h
    · exact H.bm v hv
  · intro v hv β hβ hb hd
    try dsimp only at hd
    rcases Nat.lt_or_ge m β with hlt | hle
    · have hβe : β = m + 1 := by omega
      subst hβe
      have hnd : ¬ dn' v := fun h => by
        have h1 := hd h
        split_ifs at h1 with h2
        · have := H.em v hv h2; omega
        · omega
      obtain ⟨u, hu, hu1, hu2⟩ := hstep v hv hnd
      have h1 := H.grow v hv m le_rfl (H.bm v hv) (fun h => absurd (hdn v hv h) hnd)
      have h2 : insert u (K.filter fun u => N v u ∧ b u < m) ⊆
          (K.filter fun u => N' v u ∧ b u < m + 1) := by
        intro x hx
        rcases Finset.mem_insert.1 hx with rfl | hx
        · exact Finset.mem_filter.2 ⟨hu, hu1, by have := H.bm x hu; omega⟩
        · obtain ⟨q1, q2, q3⟩ := Finset.mem_filter.1 hx
          exact Finset.mem_filter.2 ⟨q1, hN v hv x q1 q2, by omega⟩
      have h3 := Finset.card_le_card h2
      rw [Finset.card_insert_of_notMem (fun h => hu2 (Finset.mem_filter.1 h).2.1)] at h3
      omega
    · refine (H.grow v hv β hle hb (fun h => ?_)).trans
        (Nat.add_le_add_left (Finset.card_le_card (hsub v hv β)) _)
      have := hd (hdn v hv h); rwa [ite_eq_left h] at this
  · intro v hv hd u hu ha
    split_ifs with h
    · exact H.shut v hv h u hu ha
    · exact H.bm u hu
  · intro β hβ
    rcases Nat.lt_or_ge β m with hlt | hge
    · obtain ⟨v, hv, h1, h2⟩ := H.busy β hlt
      refine ⟨v, hv, h1, fun _ => ?_⟩
      split_ifs with h
      · exact h2 h
      · exact hlt
    · obtain ⟨v, hv, h⟩ := hopen
      exact ⟨v, hv, by have := H.bm v hv; omega, fun h' => absurd h' h⟩

/-! ## The sum of the logarithms -/

theorem size_sum (N : ℕ) : ∑ j ∈ Finset.range N, Nat.size (N / (j + 1)) ≤ 2 * N := by
  have h1 : ∀ j ∈ Finset.range N, Nat.size (N / (j + 1)) ≤
      ∑ i ∈ Finset.range (N + 1), if 2 ^ i * (j + 1) ≤ N then 1 else 0 := by
    intro j _
    rw [← Finset.card_filter]
    have : Finset.range (Nat.size (N / (j + 1))) ⊆
        (Finset.range (N + 1)).filter fun i => 2 ^ i * (j + 1) ≤ N := by
      intro i hi
      have h2 : 2 ^ i ≤ N / (j + 1) := Nat.lt_size.1 (Finset.mem_range.1 hi)
      have h3 : 2 ^ i * (j + 1) ≤ N := (Nat.le_div_iff_mul_le (Nat.succ_pos j)).1 h2
      have h4 : i < 2 ^ i := Nat.lt_two_pow_self
      have h5 : 2 ^ i ≤ 2 ^ i * (j + 1) := Nat.le_mul_of_pos_right (2 ^ i) (Nat.succ_pos j)
      exact Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), h3⟩
    simpa using Finset.card_le_card this
  refine (Finset.sum_le_sum h1).trans ?_
  rw [Finset.sum_comm]
  have h2 : ∀ i ∈ Finset.range (N + 1),
      (∑ j ∈ Finset.range N, if 2 ^ i * (j + 1) ≤ N then 1 else 0) ≤ N / 2 ^ i := by
    intro i _
    rw [← Finset.card_filter]
    have : (Finset.range N).filter (fun j => 2 ^ i * (j + 1) ≤ N) ⊆ Finset.range (N / 2 ^ i) := by
      intro j hj
      have h3 := (Finset.mem_filter.1 hj).2
      have h4 : j + 1 ≤ N / 2 ^ i :=
        (Nat.le_div_iff_mul_le (Nat.two_pow_pos i)).2 (by rw [Nat.mul_comm]; exact h3)
      exact Finset.mem_range.2 (by omega)
    simpa using Finset.card_le_card this
  refine (Finset.sum_le_sum h2).trans ?_
  have h3 := Nat.geom_sum_le (b := 2) le_rfl N (N + 1)
  simpa [Nat.mul_comm] using h3

/-! ## Two servers of different colours for every node of a tree -/

/-- The working plan on a set `K` of nodes with the edges `Ad`: colours `χ`, classes `δ`, a
neighbour `σ`, and for each role `r < 4` a walk of two steps `s, h1 r s, h2 r s`.  Every node is
reached, in some role, by a node of each colour. -/
structure Plan (Ad : ℕ → ℕ → Prop) (K : ℕ → Prop) (χ δ : ℕ → Bool) (σ : ℕ → ℕ)
    (h1 h2 : ℕ → ℕ → ℕ) : Prop where
  st : ∀ v, K v → Ad v (σ v) ∧ δ (σ v) ≠ δ v
  w1 : ∀ r s, K s → h1 r s = s ∨ Ad s (h1 r s)
  w2 : ∀ r s, K s → h2 r s = h1 r s ∨ Ad (h1 r s) (h2 r s)
  srv : ∀ v, K v → ∀ c : Bool, ∃ r < 4, ∃ s, K s ∧ χ s = c ∧ h2 r s = v

/-- What the construction keeps: `pr` the parent, `π` the server of the other colour, `la v` the node
that will serve the next child of `v`. -/
structure Grow (Ad : ℕ → ℕ → Prop) (K : Finset ℕ) (r0 : ℕ) (pr π la : ℕ → ℕ) (χ δ : ℕ → Bool) :
    Prop where
  root : r0 ∈ K
  prK : ∀ v ∈ K, v ≠ r0 → pr v ∈ K ∧ Ad v (pr v) ∧ δ (pr v) ≠ δ v ∧ pr v ≠ v
  piK : ∀ v ∈ K, v ≠ r0 → π v ∈ K ∧ χ (π v) ≠ χ v ∧
    (π v = pr v ∨ (π v ≠ r0 ∧ π v ≠ pr v ∧ pr (π v) = pr v))
  inj1 : ∀ v ∈ K, ∀ u ∈ K, v ≠ r0 → u ≠ r0 → π v = pr v → π u = pr u → pr v = pr u → v = u
  inj2 : ∀ v ∈ K, ∀ u ∈ K, v ≠ r0 → u ≠ r0 → π v ≠ pr v → π u ≠ pr u → π v = π u → v = u
  laK : ∀ v ∈ K, la v ∈ K ∧ (la v = v ∧ (∀ u ∈ K, u ≠ r0 → pr u ≠ v) ∨
    (la v ≠ r0 ∧ la v ≠ v ∧ pr (la v) = v ∧ ∀ u ∈ K, u ≠ r0 → π u = la v → π u = pr u))
  fst : 2 ≤ K.card → ∃ u ∈ K, u ≠ r0 ∧ pr u = r0 ∧ π u = r0

theorem Grow.one (Ad : ℕ → ℕ → Prop) (r0 : ℕ) :
    Grow Ad {r0} r0 id id id (fun _ => false) (fun _ => false) := by
  constructor <;> simp

theorem Grow.add {Ad : ℕ → ℕ → Prop} {K : Finset ℕ} {r0 : ℕ} {pr π la : ℕ → ℕ} {χ δ : ℕ → Bool}
    (H : Grow Ad K r0 pr π la χ δ) {x v : ℕ} (hx : x ∉ K) (hv : v ∈ K) (had : Ad x v) :
    Grow Ad (insert x K) r0 (Function.update pr x v) (Function.update π x (la v))
      (Function.update (Function.update la v x) x x) (Function.update χ x (!χ (la v)))
      (Function.update δ x (!δ v)) := by
  have ne : ∀ u ∈ K, u ≠ x := fun u hu e => hx (e ▸ hu)
  have hr := ne _ H.root
  have hvx := ne _ hv
  obtain ⟨hla, hlc⟩ := H.laK v hv
  have hlx := ne _ hla
  constructor
  · exact Finset.mem_insert_of_mem H.root
  · intro u hu hur
    rcases Finset.mem_insert.1 hu with rfl | hu
    · simp only [Function.update_self, Function.update_of_ne hvx]
      exact ⟨Finset.mem_insert_of_mem hv, had, by simp, hvx⟩
    · obtain ⟨a, b, c, d⟩ := H.prK u hu hur
      simp only [Function.update_of_ne (ne u hu), Function.update_of_ne (ne _ a)]
      exact ⟨Finset.mem_insert_of_mem a, b, c, d⟩
  · intro u hu hur
    rcases Finset.mem_insert.1 hu with rfl | hu
    · simp only [Function.update_self, Function.update_of_ne hlx]
      refine ⟨Finset.mem_insert_of_mem hla, by simp, ?_⟩
      rcases hlc with ⟨h, -⟩ | ⟨h1, h2, h3, -⟩
      · exact Or.inl h
      · exact Or.inr ⟨h1, h2, h3⟩
    · obtain ⟨a, b, c⟩ := H.piK u hu hur
      simp only [Function.update_of_ne (ne u hu), Function.update_of_ne (ne _ a)]
      exact ⟨Finset.mem_insert_of_mem a, b, c⟩
  · intro u hu0 w hw0 hur hwr h1 h2 h3
    rcases Finset.mem_insert.1 hu0 with e | hu <;> rcases Finset.mem_insert.1 hw0 with e' | hw
    · rw [e, e']
    · clear hu0 hw0
      subst e
      simp only [Function.update_self, Function.update_of_ne (ne w hw)] at h1 h2 h3
      rcases hlc with ⟨-, h⟩ | ⟨-, h, -, -⟩
      · exact absurd h3.symm (h w hw hwr)
      · exact absurd h1 h
    · clear hu0 hw0
      subst e'
      simp only [Function.update_self, Function.update_of_ne (ne u hu)] at h1 h2 h3
      rcases hlc with ⟨-, h⟩ | ⟨-, h, -, -⟩
      · exact absurd h3 (h u hu hur)
      · exact absurd h2 h
    · simp only [Function.update_of_ne (ne w hw), Function.update_of_ne (ne u hu)] at h1 h2 h3
      exact H.inj1 u hu w hw hur hwr h1 h2 h3
  · intro u hu0 w hw0 hur hwr h1 h2 h3
    rcases Finset.mem_insert.1 hu0 with e | hu <;> rcases Finset.mem_insert.1 hw0 with e' | hw
    · rw [e, e']
    · clear hu0 hw0
      subst e
      simp only [Function.update_self, Function.update_of_ne (ne w hw)] at h1 h2 h3
      rcases hlc with ⟨h, -⟩ | ⟨-, -, -, h⟩
      · exact absurd h h1
      · exact absurd (h w hw hwr h3.symm) h2
    · clear hu0 hw0
      subst e'
      simp only [Function.update_self, Function.update_of_ne (ne u hu)] at h1 h2 h3
      rcases hlc with ⟨h, -⟩ | ⟨-, -, -, h⟩
      · exact absurd h h2
      · exact absurd (h u hu hur h3) h1
    · simp only [Function.update_of_ne (ne w hw), Function.update_of_ne (ne u hu)] at h1 h2 h3
      exact H.inj2 u hu w hw hur hwr h1 h2 h3
  · intro u hu
    rcases Finset.mem_insert.1 hu with rfl | hu
    · refine ⟨by simp, Or.inl ⟨by simp, fun w hw hwr => ?_⟩⟩
      rcases Finset.mem_insert.1 hw with rfl | hw
      · simpa using hvx
      · rw [Function.update_of_ne (ne w hw)]; exact ne _ (H.prK w hw hwr).1
    · by_cases e : u = v
      · subst e
        rw [Function.update_of_ne hvx, Function.update_self]
        refine ⟨Finset.mem_insert_self _ _, Or.inr ⟨hr.symm, hvx.symm, by simp, fun w hw hwr h => ?_⟩⟩
        rcases Finset.mem_insert.1 hw with rfl | hw
        · rw [Function.update_self] at h; exact absurd h hlx
        · rw [Function.update_of_ne (ne w hw)] at h
          exact absurd h (ne _ (H.piK w hw hwr).1)
      · rw [Function.update_of_ne (ne u hu), Function.update_of_ne e]
        obtain ⟨a, b⟩ := H.laK u hu
        refine ⟨Finset.mem_insert_of_mem a, ?_⟩
        rcases b with ⟨b1, b2⟩ | ⟨b1, b2, b3, b4⟩
        · refine Or.inl ⟨b1, fun w hw hwr => ?_⟩
          rcases Finset.mem_insert.1 hw with rfl | hw
          · rw [Function.update_self]; exact fun q => e q.symm
          · rw [Function.update_of_ne (ne w hw)]; exact b2 w hw hwr
        · refine Or.inr ⟨b1, b2, by rw [Function.update_of_ne (ne _ a)]; exact b3, fun w hw hwr h => ?_⟩
          rcases Finset.mem_insert.1 hw with rfl | hw
          · rw [Function.update_self] at h ⊢
            rw [Function.update_self]
            -- the server of `x` is `la v`, a child of `v` or `v` itself
            rcases hlc with ⟨c1, -⟩ | ⟨-, -, c3, -⟩
            · exact c1
            · rw [h, b3] at c3; exact absurd c3 e
          · rw [Function.update_of_ne (ne w hw)] at h ⊢
            rw [Function.update_of_ne (ne w hw)]; exact b4 w hw hwr h
  · intro _
    by_cases h : 2 ≤ K.card
    · obtain ⟨u, hu, h1, h2, h3⟩ := H.fst h
      exact ⟨u, Finset.mem_insert_of_mem hu, h1, by rw [Function.update_of_ne (ne u hu)]; exact h2,
        by rw [Function.update_of_ne (ne u hu)]; exact h3⟩
    · have hc : K.card = 1 := by
        have := Finset.card_pos.2 ⟨r0, H.root⟩; omega
      obtain ⟨y, hy⟩ := Finset.card_eq_one.1 hc
      have hvr : v = r0 := by
        have h1 := H.root; rw [hy] at hv h1
        rw [Finset.mem_singleton.1 hv, Finset.mem_singleton.1 h1]
      have hlr : la v = r0 := by
        have h1 := H.root; rw [hy] at hla h1
        rw [Finset.mem_singleton.1 hla, Finset.mem_singleton.1 h1]
      exact ⟨x, Finset.mem_insert_self _ _, hr.symm, by simp [hvr], by simp [hlr]⟩

/-- Every finite connected set of nodes can be built up leaf by leaf. -/
theorem grow_all {Ad : ℕ → ℕ → Prop} (hsym : ∀ a b, Ad a b → Ad b a) {F : Finset ℕ} {r0 : ℕ}
    (hr : r0 ∈ F) (hcl : ∀ a ∈ F, ∀ b, Ad a b → b ∈ F)
    (hconn : ∀ v ∈ F, Relation.ReflTransGen Ad r0 v) :
    ∃ pr π la χ δ, Grow Ad F r0 pr π la χ δ := by
  have key : ∀ j < F.card, ∃ K ⊆ F, K.card = j + 1 ∧ ∃ pr π la χ δ, Grow Ad K r0 pr π la χ δ := by
    intro j
    induction j with
    | zero => intro _; exact ⟨{r0}, by simpa using hr, by simp, _, _, _, _, _, Grow.one Ad r0⟩
    | succ j ih =>
      intro hj
      obtain ⟨K, hKF, hKc, pr, π, la, χ, δ, H⟩ := ih (by omega)
      have hout : ∃ v ∈ K, ∃ x, x ∉ K ∧ Ad v x := by
        by_contra hcon
        push Not at hcon
        have hall : ∀ v ∈ F, v ∈ K := by
          intro v hv
          induction hconn v hv with
          | refl => exact H.root
          | @tail y z hyz hz ih =>
            have hyF : y ∈ F := hcl z hv y (hsym _ _ hz)
            have hyK := ih hyF
            by_contra hc
            exact hcon y hyK z hc hz
        have := Finset.card_le_card hall
        omega
      obtain ⟨v, hv, x, hx, had⟩ := hout
      refine ⟨insert x K, ?_, by rw [Finset.card_insert_of_notMem hx, hKc], _, _, _, _, _,
        H.add hx hv (hsym _ _ had)⟩
      intro y hy
      rcases Finset.mem_insert.1 hy with rfl | hy
      · exact hcl v (hKF hv) _ had
      · exact hKF hy
  have hpos := Finset.card_pos.2 ⟨r0, hr⟩
  obtain ⟨K, hKF, hKc, h⟩ := key (F.card - 1) (by omega)
  rw [Finset.eq_of_subset_of_card_le hKF (by omega)] at h
  exact h

/-- **The plan exists** on every connected set of at least two nodes. -/
theorem plan_exists {Ad : ℕ → ℕ → Prop} (hsym : ∀ a b, Ad a b → Ad b a) {F : Finset ℕ}
    (h2 : 2 ≤ F.card) (hcl : ∀ a ∈ F, ∀ b, Ad a b → b ∈ F)
    (hconn : ∀ u ∈ F, ∀ v ∈ F, Relation.ReflTransGen Ad u v) :
    ∃ χ δ σ h1 h2, Plan Ad (· ∈ F) χ δ σ h1 h2 := by
  obtain ⟨r0, hr⟩ := Finset.card_pos.1 (by omega : 0 < F.card)
  obtain ⟨pr, π, la, χ, δ, H⟩ := grow_all hsym hr hcl (fun v hv => hconn r0 hr v hv)
  obtain ⟨u0, hu0, hur, hup, hupi⟩ := H.fst h2
  -- role 0: the node itself; role 1: the first child; role 2: the next sibling; role 3: the root
  let P1 : ℕ → ℕ → Prop := fun s v => v ∈ F ∧ v ≠ r0 ∧ π v = s ∧ π v = pr v
  let P2 : ℕ → ℕ → Prop := fun s v => v ∈ F ∧ v ≠ r0 ∧ π v = s ∧ π v ≠ pr v
  let a1 : ℕ → ℕ → ℕ := fun r s =>
    if r = 1 then (if h : ∃ v, P1 s v then h.choose else s)
    else if r = 2 then (if ∃ v, P2 s v then pr s else s)
    else if r = 3 then (if s = u0 then r0 else s) else s
  let a2 : ℕ → ℕ → ℕ := fun r s =>
    if r = 2 then (if h : ∃ v, P2 s v then h.choose else s) else a1 r s
  refine ⟨χ, δ, fun v => if v = r0 then u0 else pr v, a1, a2, ?_, ?_, ?_, ?_⟩
  · intro v hv
    try dsimp only
    split_ifs with e
    · obtain ⟨-, a, b, -⟩ := H.prK u0 hu0 hur
      rw [hup] at a b
      rw [e]; exact ⟨hsym _ _ a, b.symm⟩
    · obtain ⟨-, a, b, -⟩ := H.prK v hv e
      exact ⟨a, b⟩
  · intro r s hs
    dsimp only [a1]
    split_ifs with e1 e2 e3 e4 e5 e6
    · obtain ⟨c1, c2, c3, c4⟩ := e2.choose_spec
      right
      have := (H.prK _ c1 c2).2.1
      rw [← c4, c3] at this
      exact hsym _ _ this
    · exact Or.inl rfl
    · obtain ⟨v, c1, c2, c3, c4⟩ := e4
      obtain ⟨-, -, d | ⟨d1, -, -⟩⟩ := H.piK v c1 c2
      · exact absurd d c4
      · rw [c3] at d1; exact Or.inr (H.prK s hs d1).2.1
    · exact Or.inl rfl
    · right
      rw [e6, ← hup]; exact (H.prK u0 hu0 hur).2.1
    · exact Or.inl rfl
    · exact Or.inl rfl
  · intro r s hs
    dsimp only [a2]
    split_ifs with e1 e2
    · obtain ⟨c1, c2, c3, c4⟩ := e2.choose_spec
      have hh : a1 r s = pr s := by simp only [a1, e1]; simp [e2]
      rw [hh]
      obtain ⟨-, -, d | ⟨d1, -, d3⟩⟩ := H.piK _ c1 c2
      · exact absurd d c4
      · rw [c3] at d3; rw [d3]; exact Or.inr (hsym _ _ (H.prK _ c1 c2).2.1)
    · left; simp only [a1, e1]; simp [e2]
    · exact Or.inl rfl
  · intro v hv c
    by_cases hc : χ v = c
    · exact ⟨0, by omega, v, hv, hc, by simp [a2, a1]⟩
    · have flip : ∀ b : Bool, b ≠ χ v → b = c := by
        intro b hb; cases b <;> cases c <;> cases h : χ v <;> simp_all
      by_cases e : v = r0
      · refine ⟨3, by omega, u0, hu0, flip _ ?_, by simp [a2, a1, e]⟩
        have := (H.piK u0 hu0 hur).2.1
        rw [hupi, ← e] at this; exact this.symm
      · obtain ⟨d1, d2, -⟩ := H.piK v hv e
        by_cases q : π v = pr v
        · have hex : ∃ u, P1 (π v) u := ⟨v, hv, e, rfl, q⟩
          refine ⟨1, by omega, π v, d1, flip _ d2, ?_⟩
          have : a2 1 (π v) = hex.choose := by simp only [a2, a1]; simp [hex]
          rw [this]
          obtain ⟨c1, c2, c3, c4⟩ := hex.choose_spec
          exact H.inj1 _ c1 v hv c2 e c4 q (by rw [← c4, c3, q])
        · have hex : ∃ u, P2 (π v) u := ⟨v, hv, e, rfl, q⟩
          refine ⟨2, by omega, π v, d1, flip _ d2, ?_⟩
          have : a2 2 (π v) = hex.choose := by simp only [a2]; simp [hex]
          rw [this]
          obtain ⟨c1, c2, c3, c4⟩ := hex.choose_spec
          exact H.inj2 _ c1 v hv c2 e c4 q c3

/-! ## The number of scans -/

/-- The nodes of the component `ρ`. -/
noncomputable def KK (k : ℕ) (g : ℕ → Core) (ρ : ℕ) : Finset ℕ :=
  (Finset.range k).filter fun v => (g v).nm = true ∧ (g v).co = ρ

theorem mem_KK {k : ℕ} {g : ℕ → Core} {ρ v : ℕ} :
    v ∈ KK k g ρ ↔ v < k ∧ (g v).nm = true ∧ (g v).co = ρ := by simp [KK]

/-- One when the component `ρ` has a candidate. -/
noncomputable def flg (k : ℕ) (g : ℕ → Core) (ρ : ℕ) : ℕ :=
  if ∃ v ∈ KK k g ρ, (g v).fl = true then 1 else 0

theorem flg_le (k : ℕ) (g : ℕ → Core) (ρ : ℕ) : flg k g ρ ≤ 1 := by
  unfold flg; split_ifs <;> omega

section hist
variable {n D : ℕ} (G : PortGraph (Fin n) D)

/-- The node named `v` has passed a port to the node named `u`. -/
def NN (g : ℕ → Core) (loc : ℕ → Fin n) (v u : ℕ) : Prop := ∃ p < (g v).ptr, PE G (loc v) p (loc u)

/-- The nodes named `v` and `u` are adjacent. -/
def AA (loc : ℕ → Fin n) (v u : ℕ) : Prop := ∃ p, PE G (loc v) p (loc u)

/-- After `j` scans every component with a double node has a history that accounts for them. -/
def HI (k : ℕ) (g : ℕ → Core) (loc : ℕ → Fin n) (j : ℕ) : Prop :=
  ∀ v < k, (g v).nm = true → Ext k g v → ∃ b e m,
    Hist (KK k g (g v).co) (fun u => (g u).dn = true) (NN G g loc) (AA G loc) b e m ∧
      j ≤ m + (KK k g (g v).co).card + flg k g (g v).co

/-- A candidate has a port, and it does not lead into its own component. -/
def FL (k : ℕ) (g : ℕ → Core) (loc : ℕ → Fin n) : Prop :=
  ∀ w < k, (g w).nm = true → (g w).fl = true → (g w).ptr < G.degree (loc w) ∧
    ∀ z < k, (g z).nm = true → (g z).co = (g w).co → ¬ PE G (loc w) (g w).ptr (loc z)

variable {G}

theorem PE.symm {u v : Fin n} {p : ℕ} (h : PE G u p v) : ∃ q, PE G v q u := by
  obtain ⟨h1, h2, rfl⟩ := h
  exact ⟨_, Fin.is_lt _, G.rev_valid _ _ h2, G.rev_spec _ _ h2⟩

theorem PE.inj {u v : Fin n} {p q : ℕ} (h : PE G u p v) (h' : PE G u q v) : p = q := by
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨h1', h2', h3'⟩ := h'
  by_contra hne
  exact G.nbr_inj u ⟨p, h1⟩ ⟨q, h1'⟩ h2 h2' (fun e => hne (congrArg Fin.val e)) (h3.trans h3'.symm)

theorem PE.tgt {u v v' : Fin n} {p : ℕ} (h : PE G u p v) (h' : PE G u p v') : v = v' := by
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨h1', h2', h3'⟩ := h'
  exact h3.symm.trans h3'

theorem HI.zero (k : ℕ) (g : ℕ → Core) (loc : ℕ → Fin n) : HI G k g loc 0 :=
  fun _ _ _ _ => ⟨_, _, 0, Hist.zero, Nat.zero_le _⟩

theorem HI.step {k : ℕ} {pos : ℕ → Fin n} {g g' : ℕ → Core} {loc loc' : ℕ → Fin n} {j : ℕ}
    (H : HI G k g loc j) (I : Inv G k pos g loc)
    (hdn : ∀ v < k, (g v).nm = true → (g v).dn = true → (g' v).dn = true)
    (hptr : ∀ v < k, (g v).nm = true → (g v).ptr ≤ (g' v).ptr)
    (hloc : ∀ v < k, (g v).nm = true → loc' v = loc v)
    (hinj : ∀ u < k, ∀ v < k, (g' u).nm = true → (g' v).nm = true → loc' u = loc' v → u = v)
    (hact : ∀ v' < k, (g' v').nm = true → Ext k g' v' → ∃ v < k, (g v).nm = true ∧ Ext k g v ∧
      KK k g (g v).co ⊆ KK k g' (g' v').co ∧
      (KK k g (g v).co).card + flg k g (g v).co ≤
        (KK k g' (g' v').co).card + flg k g' (g' v').co) : HI G k g' loc' j := by
  intro v' hv' hn' hE'
  obtain ⟨v, hv, hn, hE, hsub, hcard⟩ := hact v' hv' hn' hE'
  obtain ⟨b, e, m, HH, hj⟩ := H v hv hn hE
  refine ⟨_, _, m, HH.join hsub ?_ ?_ ?_, by omega⟩
  · intro u hu h
    obtain ⟨h1, h2, -⟩ := mem_KK.1 hu
    exact hdn u h1 h2 h
  · rintro u hu x hx ⟨p, hp, h⟩
    obtain ⟨h1, h2, -⟩ := mem_KK.1 hu
    obtain ⟨h1', h2', -⟩ := mem_KK.1 hx
    exact ⟨p, lt_of_lt_of_le hp (hptr u h1 h2), by rw [hloc u h1 h2, hloc x h1' h2']; exact h⟩
  · rintro u hu hd x hx ⟨p, h⟩
    obtain ⟨h1, h2, h3⟩ := mem_KK.1 hu
    rw [hloc u h1 h2] at h
    have h4 := I.dne u h1 h2 hd
    obtain ⟨z, hz, hzn, hzc, hzp⟩ := I.scan u h1 h2 p (lt_of_lt_of_le h.2.1 h4)
    have hzK : z ∈ KK k g (g v).co := mem_KK.2 ⟨hz, hzn, hzc.trans h3⟩
    obtain ⟨a1, a2, -⟩ := mem_KK.1 hx
    obtain ⟨a3, a4, -⟩ := mem_KK.1 (hsub hzK)
    have : x = z := hinj x a1 z a3 a2 a4 (by rw [hloc z hz hzn]; exact h.tgt hzp)
    subst this
    exact ⟨hzK, p, hzp⟩

/-! ### What the four changes do to the count and to the candidates -/

theorem HI.merge {k : ℕ} {pos : ℕ → Fin n} {g : ℕ → Core} {loc : ℕ → Fin n} {j : ℕ}
    (H : HI G k g loc j) (I : Inv G k pos g loc) {w z q : ℕ} (hw : w < k)
    (hwn : (g w).nm = true) (hz : z < k) (hzn : (g z).nm = true) (hne : (g z).co ≠ (g w).co)
    (hp : (g w).ptr < D) : HI G k (mergeC D w z q g) loc j := by
  have hco : ∀ l, (mergeC D w z q g l).co = if (g l).co = (g w).co then (g z).co else (g l).co :=
    fun _ => rfl
  refine H.step I (fun _ _ _ h => h) (fun v _ _ => ?_) (fun _ _ _ => rfl) I.inj ?_
  · show (g v).ptr ≤ if v = w then min ((g v).ptr + 1) D else (g v).ptr
    split_ifs with e
    · subst e; omega
    · exact le_rfl
  · intro v hv hvn hE
    have hlt : ∀ y < k, (g y).nm = true → (g y).co ≠ (g v).co →
        (mergeC D w z q g y).co = (mergeC D w z q g v).co →
        KK k g (g v).co ⊆ KK k (mergeC D w z q g) (mergeC D w z q g v).co →
        (KK k g (g v).co).card + flg k g (g v).co ≤
        (KK k (mergeC D w z q g) (mergeC D w z q g v).co).card +
          flg k (mergeC D w z q g) (mergeC D w z q g v).co := by
      intro y hy hyn hyc hyc' hsub
      have h1 : KK k g (g v).co ⊂ KK k (mergeC D w z q g) (mergeC D w z q g v).co :=
        Finset.ssubset_iff_subset_ne.2 ⟨hsub, fun h => by
          have : y ∈ KK k g (g v).co := by rw [h]; exact mem_KK.2 ⟨hy, hyn, hyc'⟩
          exact hyc (mem_KK.1 this).2.2⟩
      have := Finset.card_lt_card h1
      have := flg_le k g (g v).co
      omega
    have hsub : KK k g (g v).co ⊆ KK k (mergeC D w z q g) (mergeC D w z q g v).co := by
      intro y hy
      obtain ⟨a, b, c⟩ := mem_KK.1 hy
      exact mem_KK.2 ⟨a, b, by rw [hco, hco, c]⟩
    refine ⟨v, hv, hvn, hE, hsub, ?_⟩
    by_cases e1 : (g v).co = (g w).co
    · exact hlt z hz hzn (by rw [e1]; exact hne) (by rw [hco, hco]; simp [e1]) hsub
    · by_cases e2 : (g v).co = (g z).co
      · exact hlt w hw hwn (fun h => e1 h.symm) (by rw [hco, hco]; simp [e2]) hsub
      · have h1 : flg k g (g v).co ≤ flg k (mergeC D w z q g) (mergeC D w z q g v).co := by
          unfold flg
          split_ifs with h1 h2
          · exact le_rfl
          · exfalso; apply h2
            obtain ⟨u, hu, hf⟩ := h1
            have hc := (mem_KK.1 hu).2.2
            refine ⟨u, hsub hu, ?_⟩
            show (if (g u).co = (g w).co ∨ (g u).co = (g z).co then false else (g u).fl) = true
            rw [ite_eq_right (by rw [hc]; exact fun h => h.elim e1 e2)]; exact hf
          · exact Nat.zero_le _
          · exact le_rfl
        have := Finset.card_le_card hsub
        omega

theorem FL.merge {k : ℕ} {g : ℕ → Core} {loc : ℕ → Fin n} (F : FL G k g loc) {w z q : ℕ} :
    FL G k (mergeC D w z q g) loc := by
  intro v hv hvn hf
  change (if (g v).co = (g w).co ∨ (g v).co = (g z).co then false else (g v).fl) = true at hf
  split_ifs at hf with h1
  push Not at h1
  obtain ⟨a, b⟩ := F v hv hvn hf
  have hvw : v ≠ w := fun h => h1.1 (by rw [h])
  have hp : (mergeC D w z q g v).ptr = (g v).ptr := by simp only [mergeC, ite_eq_right hvw]
  rw [hp]
  refine ⟨a, fun y hy hyn hyc => b y hy hyn ?_⟩
  change (if (g y).co = (g w).co then (g z).co else (g y).co) =
    if (g v).co = (g w).co then (g z).co else (g v).co at hyc
  rw [ite_eq_right h1.1] at hyc
  split_ifs at hyc with h
  · exact absurd hyc.symm h1.2
  · exact hyc

theorem HI.fill {k : ℕ} {pos : ℕ → Fin n} {g : ℕ → Core} {loc : ℕ → Fin n} {j : ℕ}
    (H : HI G k g loc j) (I : Inv G k pos g loc)
    {a w x q : ℕ} {y : Fin n} {h' : ℕ → ℕ} (hc : Cand k g w) (haw : (g a).hm = w)
    (hx : x < k) (hxn : (g x).nm = false) (hG : Good k g a h') (hp : (g w).ptr < D)
    (hinj : ∀ u < k, ∀ v < k, (fillC D a w x q h' g u).nm = true →
      (fillC D a w x q h' g v).nm = true →
      Function.update loc x y u = Function.update loc x y v → u = v) :
    HI G k (fillC D a w x q h' g) (Function.update loc x y) j := by
  have hnx : ∀ v, (g v).nm = true → v ≠ x := by
    rintro v hv rfl; rw [hxn] at hv; cases hv
  have f1 : ∀ v, v ≠ x → (fillC D a w x q h' g v).nm = (g v).nm ∧
      (fillC D a w x q h' g v).co = (g v).co ∧ (fillC D a w x q h' g v).dn = (g v).dn ∧
      (fillC D a w x q h' g v).ptr = (if v = w then min ((g v).ptr + 1) D else (g v).ptr) ∧
      (fillC D a w x q h' g v).fl = (if (g v).co = (g w).co then false else (g v).fl) := by
    intro v h; unfold fillC; rw [ite_eq_right h]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  have f0 : (fillC D a w x q h' g x).nm = true ∧ (fillC D a w x q h' g x).co = (g w).co := by
    unfold fillC; simp
  have fhm : ∀ l, (fillC D a w x q h' g l).hm = if l = a then x else h' l := by
    intro l; unfold fillC; by_cases e : l = x <;> simp [e]
  refine H.step I (fun v _ hn h => ?_) (fun v _ hn => ?_) (fun v _ hn => ?_) hinj ?_
  · rw [(f1 v (hnx v hn)).2.2.1]; exact h
  · rw [(f1 v (hnx v hn)).2.2.2.1]
    split_ifs with e
    · subst e; omega
    · exact le_rfl
  · exact Function.update_of_ne (hnx v hn) _ _
  · intro v hv hvn hE
    obtain ⟨hw, hwn, -, v0, hv0, hv0n, hv0c, hv0E⟩ := hc
    have hsub : ∀ ρ, KK k g ρ ⊆ KK k (fillC D a w x q h' g) ρ := by
      intro ρ u hu
      obtain ⟨c1, c2, c3⟩ := mem_KK.1 hu
      have := f1 u (hnx u c2)
      exact mem_KK.2 ⟨c1, by rw [this.1, c2], by rw [this.2.1, c3]⟩
    by_cases e : (fillC D a w x q h' g v).co = (g w).co
    · refine ⟨v0, hv0, hv0n, hv0E, ?_⟩
      rw [e, hv0c]
      refine ⟨hsub _, ?_⟩
      have h1 : KK k g (g w).co ⊂ KK k (fillC D a w x q h' g) (g w).co :=
        Finset.ssubset_iff_subset_ne.2 ⟨hsub _, fun h => by
          have : x ∈ KK k g (g w).co := by rw [h]; exact mem_KK.2 ⟨hx, f0⟩
          exact hnx x (mem_KK.1 this).2.1 rfl⟩
      have := Finset.card_lt_card h1
      have := flg_le k g (g w).co
      omega
    · have hvx : v ≠ x := fun h => e (by rw [h, f0.2])
      obtain ⟨c1, c2, c3, c4, c5⟩ := f1 v hvx
      rw [c2] at e ⊢
      rw [c1] at hvn
      have hback : ∀ b < k, (fillC D a w x q h' g b).hm = v → (g b).hm = v := by
        intro b hb h
        rw [fhm] at h
        split_ifs at h with hba
        · exact absurd h.symm hvx
        · by_cases hcb : (g (g b).hm).co = (g w).co
          · exfalso
            rcases hG.1 b hb hba with h2 | ⟨p, hp⟩
            · rw [← h2, h] at hcb; exact e hcb
            · have := (I.E_facts hp).2.2.1
              rw [h] at this; exact e (this.symm.trans hcb)
          · rw [← h]; exact (hG.2.2 w haw b hb hcb).symm
      obtain ⟨b, hb, b', hb', hbb, e1, e2⟩ := hE
      refine ⟨v, hv, hvn, ⟨b, hb, b', hb', hbb, hback b hb e1, hback b' hb' e2⟩, hsub _, ?_⟩
      have h1 : flg k g (g v).co ≤ flg k (fillC D a w x q h' g) (g v).co := by
        unfold flg
        split_ifs with h1 h2
        · exact le_rfl
        · exfalso; apply h2
          obtain ⟨u, hu, hf⟩ := h1
          have hcu := (mem_KK.1 hu).2
          refine ⟨u, hsub _ hu, ?_⟩
          rw [(f1 u (hnx u hcu.1)).2.2.2.2, ite_eq_right (by rw [hcu.2]; exact e)]; exact hf
        · exact Nat.zero_le _
        · exact le_rfl
      have := Finset.card_le_card (hsub (g v).co)
      omega

theorem FL.fill {k : ℕ} {g : ℕ → Core} {loc : ℕ → Fin n} (F : FL G k g loc)
    {a w x q : ℕ} {y : Fin n} {h' : ℕ → ℕ} (hxn : (g x).nm = false) :
    FL G k (fillC D a w x q h' g) (Function.update loc x y) := by
  intro v hv hvn hf
  have hvx : v ≠ x := by rintro rfl; simp [fillC] at hf
  have hfv : (if (g v).co = (g w).co then false else (g v).fl) = true := by
    simpa only [fillC, ite_eq_right hvx] using hf
  split_ifs at hfv with h1
  have hvw : v ≠ w := fun h => h1 (by rw [h])
  have hvn' : (g v).nm = true := by simpa only [fillC, ite_eq_right hvx] using hvn
  have hp : (fillC D a w x q h' g v).ptr = (g v).ptr := by
    simp only [fillC, ite_eq_right hvx, ite_eq_right hvw]
  have hcv : (fillC D a w x q h' g v).co = (g v).co := by simp only [fillC, ite_eq_right hvx]
  obtain ⟨c, d⟩ := F v hv hvn' hfv
  rw [hp, hcv, Function.update_of_ne hvx]
  refine ⟨c, fun z hz hzn hzc => ?_⟩
  by_cases e : z = x
  · subst e
    have : (fillC D a w z q h' g z).co = (g w).co := by simp [fillC]
    exact absurd (hzc.symm.trans this) h1
  · rw [Function.update_of_ne e]
    simp only [fillC, ite_eq_right e] at hzn hzc
    exact d z hz hzn hzc

theorem FL.probe {k : ℕ} {pos : ℕ → Fin n} {g : ℕ → Core} {loc : ℕ → Fin n} (F : FL G k g loc)
    (I : Inv G k pos g loc) {a : ℕ} {lo : ℕ → Bool} {y : Fin n} (hka : (g a).kn = false) :
    FL G k (probeC a lo g) (Function.update loc a y) := by
  have hna : ∀ v < k, (g v).nm = true → v ≠ a := by
    rintro v hv hn rfl; rw [I.nk v hv hn] at hka; cases hka
  have f1 : ∀ l, l ≠ a → (probeC a lo g l).nm = (g l).nm ∧ (probeC a lo g l).co = (g l).co ∧
      (probeC a lo g l).ptr = (g l).ptr ∧ (probeC a lo g l).fl = (g l).fl := by
    intro l hl; unfold probeC; rw [ite_eq_right hl]; split_ifs <;> simp
  intro v hv hvn hf
  have hva : v ≠ a := by rintro rfl; simp [probeC] at hf
  obtain ⟨c1, c2, c3, c4⟩ := f1 v hva
  rw [c1] at hvn; rw [c4] at hf
  obtain ⟨c, d⟩ := F v hv hvn hf
  rw [c3, c2, Function.update_of_ne hva]
  refine ⟨c, fun z hz hzn hzc => ?_⟩
  by_cases e : z = a
  · subst e
    have h0 : (probeC z lo g z).co = z := by simp [probeC]
    obtain ⟨r1, r2, -⟩ := I.rep v hv hvn
    exact absurd (hzc.symm.trans h0) (hna _ r1 r2)
  · obtain ⟨d1, d2, d3, d4⟩ := f1 z e
    rw [Function.update_of_ne e]
    rw [d1] at hzn; rw [d2] at hzc
    exact d z hz hzn hzc

/-! ### One scan -/

/-- What a scan finds out: `ex v` that the ports of `v` are used up, `ok v` that its next port leads
into its own component. -/
structure Found (G : PortGraph (Fin n) D) (k : ℕ) (g : ℕ → Core) (loc : ℕ → Fin n)
    (ex ok : ℕ → Bool) : Prop where
  hex : ∀ v < k, (g v).nm = true → (ex v = true ↔ G.degree (loc v) ≤ (g v).ptr)
  hok : ∀ v < k, (g v).nm = true → (g v).dn = false → ex v = false → Act k g (g v).co →
    (ok v = true ↔ ∃ z < k, (g z).nm = true ∧ (g z).co = (g v).co ∧
      PE G (loc v) (g v).ptr (loc z))

theorem scanC_fields {k : ℕ} (ex ok : ℕ → Bool) (g : ℕ → Core) (l : ℕ) :
    (scanC D k ex ok g l).hm = (g l).hm ∧ (scanC D k ex ok g l).nm = (g l).nm ∧
      (scanC D k ex ok g l).co = (g l).co ∧ (scanC D k ex ok g l).kn = (g l).kn ∧
      (scanC D k ex ok g l).he = (g l).he := by
  unfold scanC; split_ifs <;> simp

theorem scanC_KK {k : ℕ} (ex ok : ℕ → Bool) (g : ℕ → Core) (ρ : ℕ) :
    KK k (scanC D k ex ok g) ρ = KK k g ρ := by
  unfold KK; simp only [(scanC_fields ex ok g _).2.1, (scanC_fields ex ok g _).2.2.1]

theorem scanC_Ext {k : ℕ} (ex ok : ℕ → Bool) (g : ℕ → Core) (v : ℕ) :
    Ext k (scanC D k ex ok g) v ↔ Ext k g v := by
  unfold Ext; simp only [(scanC_fields ex ok g _).1]

theorem Found.inv {k : ℕ} {pos : ℕ → Fin n} {g : ℕ → Core} {loc : ℕ → Fin n} {ex ok : ℕ → Bool}
    (S : Found G k g loc ex ok) (I : Inv G k pos g loc) :
    Inv G k pos (scanC D k ex ok g) loc := by
  have key : ∀ v < k, (g v).nm = true → ex v = false → (g v).dn = false := by
    intro v hv hn he
    by_contra hd
    rw [(S.hex v hv hn).2 (I.dne v hv hn (by simpa using hd))] at he; cases he
  exact I.scanned S.hex fun v hv hn ho he ha => (S.hok v hv hn (key v hv hn he) he ha).1 ho

theorem Found.fl {k : ℕ} {g : ℕ → Core} {loc : ℕ → Fin n} {ex ok : ℕ → Bool}
    (S : Found G k g loc ex ok) (F : FL G k g loc) : FL G k (scanC D k ex ok g) loc := by
  intro v hv hvn hf
  rw [(scanC_fields ex ok g v).2.1] at hvn
  simp only [(scanC_fields ex ok g _).2.1, (scanC_fields ex ok g _).2.2.1]
  by_cases h : Act k g (g v).co ∧ (g v).nm = true ∧ (g v).dn = false
  · have hf' : (!ex v && !ok v) = true := by
      simpa only [scanC, ite_eq_left h] using hf
    have hexf : ex v = false := by revert hf'; cases ex v <;> simp
    have hokf : ok v = false := by revert hf'; cases ok v <;> simp
    have hp : (scanC D k ex ok g v).ptr = (g v).ptr := by
      simp only [scanC, ite_eq_left h, hokf, Bool.false_eq_true, and_false, ite_false]
    rw [hp]
    refine ⟨?_, fun z hz hzn hzc hP => ?_⟩
    · by_contra hc
      rw [(S.hex v hv hvn).2 (by omega)] at hexf; cases hexf
    · rw [(S.hok v hv hvn h.2.2 hexf h.1).2 ⟨z, hz, hzn, hzc, hP⟩] at hokf; cases hokf
  · have : scanC D k ex ok g v = g v := by unfold scanC; rw [ite_eq_right h]
    rw [this] at hf ⊢
    exact F v hv hvn hf

/-- No component with a double node has a candidate. -/
def NoCand (k : ℕ) (g : ℕ → Core) : Prop :=
  ∀ v < k, (g v).nm = true → Act k g (g v).co → (g v).fl = false

theorem Found.hist {k : ℕ} {pos : ℕ → Fin n} {g : ℕ → Core} {loc : ℕ → Fin n} {ex ok : ℕ → Bool}
    {j : ℕ} (S : Found G k g loc ex ok) (I : Inv G k pos g loc) (hkn : k ≤ n)
    (hconn : ∀ u v, Relation.ReflTransGen (PortAdj G) u v) (hall : ∀ i < k, (g i).kn = true)
    (hno : NoCand k g) (H : HI G k g loc j) : HI G k (scanC D k ex ok g) loc (j + 1) := by
  have I' := S.inv I
  have hptr : ∀ v < k, (g v).nm = true → (g v).ptr ≤ (scanC D k ex ok g v).ptr := by
    intro v hv hn
    unfold scanC
    split_ifs with h1 h2
    · have : ¬ G.degree (loc v) ≤ (g v).ptr := fun q => by
        rw [(S.hex v hv hn).2 q] at h2; cases h2.1
      have := G.degree_le (loc v)
      show (g v).ptr ≤ min ((g v).ptr + 1) D
      omega
    · exact le_rfl
    · exact le_rfl
  have hdn : ∀ v < k, (g v).nm = true → (g v).dn = true → (scanC D k ex ok g v).dn = true := by
    intro v hv hn hd
    unfold scanC
    rw [ite_eq_right (fun h => by rw [hd] at h; cases h.2.2)]; exact hd
  intro v hv hvn hE
  rw [(scanC_fields ex ok g v).2.1] at hvn
  rw [scanC_Ext] at hE
  obtain ⟨b, e, m, HH, hj⟩ := H v hv hvn hE
  rw [(scanC_fields ex ok g v).2.2.1, scanC_KK]
  have hact : Act k g (g v).co := ⟨v, hv, hvn, rfl, hE⟩
  have hfl0 : flg k g (g v).co = 0 := by
    unfold flg
    rw [ite_eq_right]
    rintro ⟨u, hu, hf⟩
    obtain ⟨a1, a2, a3⟩ := mem_KK.1 hu
    rw [hno u a1 a2 (a3 ▸ hact)] at hf; cases hf
  by_cases hfl : ∃ u ∈ KK k g (g v).co, (scanC D k ex ok g u).fl = true
  · refine ⟨_, _, m, HH.join (dn' := fun u => (scanC D k ex ok g u).dn = true)
      (N' := NN G (scanC D k ex ok g) loc) (A' := AA G loc) (Finset.Subset.refl _) ?_ ?_ ?_, ?_⟩
    · intro u hu h
      obtain ⟨a1, a2, -⟩ := mem_KK.1 hu
      exact hdn u a1 a2 h
    · rintro u hu x hx ⟨p, hp, h⟩
      obtain ⟨a1, a2, -⟩ := mem_KK.1 hu
      exact ⟨p, lt_of_lt_of_le hp (hptr u a1 a2), h⟩
    · intro u hu _ x hx h
      exact ⟨hx, h⟩
    · have : flg k (scanC D k ex ok g) (g v).co = 1 := by
        unfold flg; rw [scanC_KK, ite_eq_left hfl]
      omega
  · refine ⟨_, _, m + 1, HH.scan (dn' := fun u => (scanC D k ex ok g u).dn = true)
      (N' := NN G (scanC D k ex ok g) loc) ?_ ?_ ?_ ?_, by omega⟩
    · intro u hu h
      obtain ⟨a1, a2, -⟩ := mem_KK.1 hu
      exact hdn u a1 a2 h
    · rintro u hu x hx ⟨p, hp, h⟩
      obtain ⟨a1, a2, -⟩ := mem_KK.1 hu
      exact ⟨p, lt_of_lt_of_le hp (hptr u a1 a2), h⟩
    · intro u hu hd
      obtain ⟨a1, a2, a3⟩ := mem_KK.1 hu
      have hd0 : (g u).dn = false := by
        by_contra hc; exact hd (hdn u a1 a2 (by simpa using hc))
      have hc : Act k g (g u).co ∧ (g u).nm = true ∧ (g u).dn = false := ⟨a3 ▸ hact, a2, hd0⟩
      have hexf : ex u = false := by
        by_contra hx
        exact hd (by simpa only [scanC, ite_eq_left hc] using (by simpa using hx : ex u = true))
      have hokt : ok u = true := by
        by_contra hx
        refine hfl ⟨u, hu, ?_⟩
        have hx' : ok u = false := by simpa using hx
        simp only [scanC, ite_eq_left hc, hexf, hx']; rfl
      obtain ⟨z, hz, hzn, hzc, hP⟩ := (S.hok u a1 a2 hd0 hexf hc.1).1 hokt
      refine ⟨z, mem_KK.2 ⟨hz, hzn, hzc.trans a3⟩, ⟨(g u).ptr, ?_, hP⟩, ?_⟩
      · have : (scanC D k ex ok g u).ptr = min ((g u).ptr + 1) D := by
          simp only [scanC, ite_eq_left hc, hexf, hokt, and_self, ite_true]
        rw [this]
        have := hP.1
        omega
      · rintro ⟨p, hp, h⟩
        have := h.inj hP
        omega
    · obtain ⟨w, hw, hwn, hwc, hwd⟩ := I.open_node hkn hconn hall hv hvn hE
      refine ⟨w, mem_KK.2 ⟨hw, hwn, hwc⟩, fun hd => ?_⟩
      have h1 := I'.dne w hw (by rw [(scanC_fields ex ok g w).2.1]; exact hwn) hd
      have hd0 : (g w).dn = false := by
        by_contra hc; have := I.dne w hw hwn (by simpa using hc); omega
      have hc : Act k g (g w).co ∧ (g w).nm = true ∧ (g w).dn = false := ⟨hwc ▸ hact, hwn, hd0⟩
      have hx : ex w = true := by simpa only [scanC, ite_eq_left hc] using hd
      have := (S.hex w hw hwn).1 hx
      omega

/-! ### The number of components with a double node -/

/-- The components with a double node. -/
noncomputable def acts (k : ℕ) (g : ℕ → Core) : Finset ℕ := (Finset.range k).filter (Act k g)

theorem acts_mul {k : ℕ} {g : ℕ → Core} {loc : ℕ → Fin n} {j : ℕ}
    (hno : NoCand k g) (H : HI G k g loc j) :
    (acts k g).card * (j + 1) ≤ 4 * k := by
  have h1 : ∀ ρ ∈ acts k g, j + 1 ≤ 4 * (KK k g ρ).card := by
    intro ρ hρ
    obtain ⟨-, v, hv, hvn, rfl, hE⟩ := Finset.mem_filter.1 hρ
    obtain ⟨b, e, m, HH, hj⟩ := H v hv hvn hE
    have hfl0 : flg k g (g v).co = 0 := by
      unfold flg
      rw [ite_eq_right]
      rintro ⟨u, hu, hf⟩
      obtain ⟨a1, a2, a3⟩ := mem_KK.1 hu
      rw [hno u a1 a2 ⟨v, hv, hvn, a3.symm, hE⟩] at hf; cases hf
    have h2 := HH.le (by
      rintro x _ y _ ⟨p, _, hP⟩
      exact hP.symm)
    have h3 : 0 < (KK k g (g v).co).card := Finset.card_pos.2 ⟨v, mem_KK.2 ⟨hv, hvn, rfl⟩⟩
    omega
  have h2 : ∑ ρ ∈ acts k g, (KK k g ρ).card ≤ k := by
    rw [← Finset.card_biUnion]
    · refine (Finset.card_le_card (t := Finset.range k) ?_).trans (by simp)
      intro v hv
      obtain ⟨ρ, -, h⟩ := Finset.mem_biUnion.1 hv
      exact Finset.mem_range.2 (mem_KK.1 h).1
    · intro ρ _ ρ' _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro v hv hv'
      exact hne ((mem_KK.1 hv).2.2.symm.trans (mem_KK.1 hv').2.2)
  have h3 := Finset.sum_le_sum h1
  rw [Finset.sum_const, smul_eq_mul, ← Finset.mul_sum] at h3
  omega

end hist

/-! ## The program on the public registers -/

/-- The part of a register used by the scans: the number `i` of the part of the scan, the round `p`
of the part, and four marks. -/
structure Sc where
  i : ℕ
  p : ℕ
  ex : Bool
  ok : Bool
  a0 : Bool
  a1 : Bool

/-- The scan part at the start. -/
def Sc.zero : Sc := ⟨0, 0, false, false, false, false⟩

/-- The register: the core, the round of the test (`s`), the count before the test, the return port,
three flags: the agent left (`out`), its count fell (`lo`), its count rose (`hi`); and the part for scans. -/
structure Reg where
  c : Core
  s : ℕ
  cnt : ℕ
  ret : ℕ
  out : Bool
  lo : Bool
  hi : Bool
  sc : Sc

/-- The register at the start. -/
def Reg.zero : Reg := ⟨Core.zero, 0, 0, 0, false, false, false, Sc.zero⟩

/-- The cores of the public registers. -/
def cores (f : ℕ → Reg) : ℕ → Core := fun l => (f l).c

/-- The port by which the agent `l` leaves in this test, if it is the tester. -/
noncomputable def mine (k : ℕ) (g : ℕ → Core) (l : ℕ) : Option ℕ :=
  match sel k g with
  | .idle => none
  | .scan => none
  | .probe a => if l = a then some 0 else none
  | .expl a w => if l = a then some (g w).ptr else none

/-- The cores after the test. -/
noncomputable def newC (D k : ℕ) (f : ℕ → Reg) : ℕ → Core :=
  match sel k (cores f) with
  | .idle => cores f
  | .scan => cores f
  | .probe a => probeC a (fun l => (f l).lo) (cores f)
  | .expl a w =>
    if (f a).out = true then
      if h : ∃ b < k, b ≠ a ∧ (f b).hi = true then
        mergeC D w (cores f h.choose).hm (f a).ret (cores f)
      else fillC D a w (fresh k (cores f)) (f a).ret (rearr k (cores f) a) (cores f)
    else doneC w (cores f)

/-- Leave by the port with this number. -/
def lvN (D p : ℕ) : AgentAct (Fin D) := if h : p < D then .leave ⟨p, h⟩ else .stay

/-- The move at the end of the test: the tester returns or stays, the others shift. -/
noncomputable def mv (D k : ℕ) (f : ℕ → Reg) (l : ℕ) : AgentAct (Fin D) :=
  match sel k (cores f) with
  | .idle => .stay
  | .scan => .stay
  | .probe a => if l = a ∧ (f a).out = true then lvN D (f a).ret else .stay
  | .expl a _ =>
    if (f a).out = true then
      if ∃ b < k, b ≠ a ∧ (f b).hi = true then
        if l = a then lvN D (f a).ret else .stay
      else if l = a then .stay
      else if rearr k (cores f) a l = (cores f l).hm then .stay
      else if h : ∃ p, E k (cores f) (cores f l).hm (rearr k (cores f) a l) p then lvN D h.choose
      else .stay
    else .stay

/-! ### The scan: who walks, who steps aside, and when -/

/-- Colours, classes, neighbours and walks (`Plan`). -/
structure PD where
  χ : ℕ → Bool
  δ : ℕ → Bool
  σ : ℕ → ℕ
  h1 : ℕ → ℕ → ℕ
  h2 : ℕ → ℕ → ℕ

/-- A stored edge joins `a` and `b`. -/
def Ad (k : ℕ) (g : ℕ → Core) (a b : ℕ) : Prop := ∃ p, E k g a b p

/-- `d` is a working plan for the component `ρ`. -/
def IsPlan (k : ℕ) (g : ℕ → Core) (ρ : ℕ) (d : PD) : Prop :=
  Plan (Ad k g) (· ∈ KK k g ρ) d.χ d.δ d.σ d.h1 d.h2

/-- The working plan the team uses for the component `ρ`. -/
noncomputable def plan (k : ℕ) (g : ℕ → Core) (ρ : ℕ) : PD :=
  if h : ∃ d, IsPlan k g ρ d then h.choose
  else ⟨fun _ => false, fun _ => false, id, fun _ => id, fun _ => id⟩

/-- The components that take part. -/
def Par (k : ℕ) (g : ℕ → Core) (ρ : ℕ) : Prop := Act k g ρ ∧ ∃ d, IsPlan k g ρ d

/-- The agent that owns the node `v`. -/
noncomputable def own (k : ℕ) (g : ℕ → Core) (v : ℕ) : ℕ :=
  if h : ∃ i < k, (g i).hm = v then h.choose else 0

/-- The rank of a component among those with a double node. -/
noncomputable def rank (k : ℕ) (g : ℕ → Core) (ρ : ℕ) : ℕ := ((acts k g).filter (· < ρ)).card

/-- The number of bits of the ranks. -/
noncomputable def nS (k : ℕ) (g : ℕ → Core) : ℕ := Nat.size (acts k g).card

theorem nS_le (k : ℕ) (g : ℕ → Core) : nS k g ≤ k := by
  have h1 : (acts k g).card ≤ k := (Finset.card_filter_le _ _).trans (by simp)
  exact (Nat.size_le.2 Nat.lt_two_pow_self).trans h1

/-- The plan of the component of the agent `l`. -/
noncomputable def pl (k : ℕ) (g : ℕ → Core) (l : ℕ) : PD := plan k g (g (g l).hm).co

/-- The first node on the walk of `l` in part `i`. -/
noncomputable def md (k : ℕ) (g : ℕ → Core) (i l : ℕ) : ℕ := (pl k g l).h1 (i / 2) (g l).hm

/-- The node whose port `l` tests in part `i`. -/
noncomputable def tg (k : ℕ) (g : ℕ → Core) (i l : ℕ) : ℕ := (pl k g l).h2 (i / 2) (g l).hm

/-- In part `i` the agent `l` walks. -/
def Wk (k : ℕ) (g : ℕ → Core) (x : ℕ → Bool) (i l : ℕ) : Prop :=
  own k g (g l).hm = l ∧ Par k g (g (g l).hm).co ∧ (pl k g l).χ (g l).hm = decide (i % 2 = 1) ∧
    (g (tg k g i l)).dn = false ∧ x (own k g (tg k g i l)) = false

/-- The slot `q` is one of the slots of the component of `l`. -/
def Mt (k : ℕ) (g : ℕ → Core) (q l : ℕ) : Prop :=
  (rank k g (g (g l).hm).co).testBit (q / 4) = decide (q / 2 % 2 = 1)

/-- In part `i` the agent `l` steps aside in slot `q`. -/
def Sp (k : ℕ) (g : ℕ → Core) (i q l : ℕ) : Prop :=
  own k g (g l).hm = l ∧ Par k g (g (g l).hm).co ∧ (pl k g l).χ (g l).hm ≠ decide (i % 2 = 1) ∧
    (pl k g l).δ (g l).hm = decide (q % 2 = 1) ∧ Mt k g q l

/-- The move from the node named `a` to its tree neighbour named `b`. -/
noncomputable def go (D k : ℕ) (g : ℕ → Core) (a b : ℕ) : AgentAct (Fin D) :=
  if a = b then .stay else if h : ∃ p, E k g a b p then lvN D h.choose else .stay

/-- The move of the agent `l` in a round of a scan. -/
noncomputable def scM (D k : ℕ) (f : ℕ → Reg) (l : ℕ) : AgentAct (Fin D) :=
  let g := cores f
  let i := (f l).sc.i
  let p := (f l).sc.p
  if Wk k g (fun l => (f l).sc.ex) i l then
    if p = 0 then go D k g (g l).hm (md k g i l)
    else if p = 1 then go D k g (md k g i l) (tg k g i l)
    else if p = 2 then lvN D (g (tg k g i l)).ptr
    else if p = 3 + 8 * nS k g then lvN D (f l).ret
    else if p = 4 + 8 * nS k g then go D k g (tg k g i l) (md k g i l)
    else if p = 5 + 8 * nS k g then go D k g (md k g i l) (g l).hm
    else .stay
  else if 3 ≤ p ∧ p < 3 + 8 * nS k g ∧ Sp k g i ((p - 3) / 2) l then
    if (p - 3) % 2 = 0 then go D k g (g l).hm ((pl k g l).σ (g l).hm)
    else go D k g ((pl k g l).σ (g l).hm) (g l).hm
  else .stay

/-- The mark for the class `d` after round `p`: it stays true while each slot of the own component showed
a fall. -/
noncomputable def accN (k : ℕ) (g : ℕ → Core) (d p l : ℕ) (a b : Bool) : Bool :=
  if p < 3 then true
  else if p < 3 + 8 * nS k g ∧ (p - 3) % 2 = 1 ∧ (p - 3) / 2 % 2 = d ∧ Mt k g ((p - 3) / 2) l then
    a && b
  else a

/-- The register of the agent `l` after a round of a scan. -/
noncomputable def scR (D k : ℕ) (f : ℕ → Reg) (l : ℕ) (arr : Fin D → Fin D) (x : ℕ) : Reg :=
  let g := cores f
  let i := (f l).sc.i
  let p := (f l).sc.p
  ⟨(f l).c, if p = 5 + 8 * nS k g ∧ i = 7 then 4 else 3, x,
    if h : p = 2 ∧ (g (tg k g i l)).ptr < D then (arr ⟨(g (tg k g i l)).ptr, h.2⟩).val
      else (f l).ret, false, false, false,
    ⟨if p = 5 + 8 * nS k g then min (i + 1) 8 else i,
      if p = 5 + 8 * nS k g then 0 else min (p + 1) (5 + 8 * k),
      (f l).sc.ex,
      if p = 5 + 8 * nS k g then (f l).sc.ok || decide (∃ s < k,
        Wk k g (fun l => (f l).sc.ex) i s ∧ tg k g i s = l ∧
          ((f s).sc.a0 = true ∨ (f s).sc.a1 = true)) else (f l).sc.ok,
      accN k g 0 p l (f l).sc.a0 (decide (x < (f l).cnt)),
      accN k g 1 p l (f l).sc.a1 (decide (x < (f l).cnt))⟩⟩

/-- **The program**: from the public registers, the own label, the degree, the arrival ports and the
own count, the new register and the move. -/
noncomputable def ctl (D k : ℕ) (f : ℕ → Reg) (l d : ℕ) (arr : Fin D → Fin D) (x : ℕ) :
    Reg × AgentAct (Fin D) :=
  if (f l).s = 0 then
    if sel k (cores f) = .scan then
      (⟨(f l).c, 3, x, 0, false, false, false,
        ⟨0, 0, decide (d ≤ (cores f (cores f l).hm).ptr), false, true, true⟩⟩, .stay)
    else if h : ∃ p, mine k (cores f) l = some p ∧ p < d ∧ p < D then
      (⟨(f l).c, 1, x, (arr ⟨h.choose, h.choose_spec.2.2⟩).val, true, false, false, Sc.zero⟩,
        .leave ⟨h.choose, h.choose_spec.2.2⟩)
    else (⟨(f l).c, 1, x, 0, false, false, false, Sc.zero⟩, .stay)
  else if (f l).s = 1 then
    ({ f l with s := 2, lo := decide (x < (f l).cnt), hi := decide ((f l).cnt < x) }, .stay)
  else if (f l).s = 3 then (scR D k f l arr x, scM D k f l)
  else if (f l).s = 4 then
    (⟨scanC D k (fun v => (f (own k (cores f) v)).sc.ex) (fun v => (f v).sc.ok) (cores f) l,
      0, 0, 0, false, false, false, Sc.zero⟩, .stay)
  else (⟨newC D k f l, 0, 0, 0, false, false, false, Sc.zero⟩, mv D k f l)

/-- The number of agents on the node of `l`. -/
def cntN {n : ℕ} (k : ℕ) (pos : ℕ → Fin n) (l : ℕ) : ℕ :=
  ((Finset.range k).filter fun m => pos m = pos l).card

/-- **A run on the global synchronous step**, the agents indexed by their labels. -/
structure GW (n D k : ℕ) where
  G : PortGraph (Fin n) D
  pos : ℕ → ℕ → Fin n
  f : ℕ → ℕ → Reg
  hstep : ∀ t, ∀ l < k,
    f (t + 1) l = (ctl D k (f t) l (G.degree (pos t l)) (G.rev (pos t l)) (cntN k (pos t) l)).1 ∧
    pos (t + 1) l = stepTo G (pos t l)
      (ctl D k (f t) l (G.degree (pos t l)) (G.rev (pos t l)) (cntN k (pos t) l)).2
  hjunk : ∀ t l, k ≤ l → f t l = Reg.zero
  h0 : ∀ l < k, f 0 l = Reg.zero
  hk : 1 ≤ k
  hkn : k ≤ n
  hloop : ∀ v (q : Fin D), q.val < G.degree v → G.nbr v q ≠ v
  hconn : ∀ u v, Relation.ReflTransGen (PortAdj G) u v

theorem Inv.congr {n D k : ℕ} {G : PortGraph (Fin n) D} {pos pos' : ℕ → Fin n} {g g' : ℕ → Core}
    {loc : ℕ → Fin n} (I : Inv G k pos g loc) (hg : ∀ l < k, g' l = g l)
    (hp : ∀ l < k, pos' l = pos l) : Inv G k pos' g' loc := by
  have hE : ∀ a b p, E k g a b p → E k g' a b p := by
    rintro a b p ⟨s, hs, h⟩; exact ⟨s, hs, by rw [hg s hs]; exact h⟩
  constructor
  · intro i hi h
    rw [hg i hi] at h ⊢
    obtain ⟨a, b, c⟩ := I.kh i hi h
    rw [hg _ a, hp i hi]; exact ⟨a, b, c⟩
  · intro v hv h
    rw [hg v hv] at h
    obtain ⟨i, hi, h'⟩ := I.occ v hv h
    exact ⟨i, hi, by rw [hg i hi]; exact h'⟩
  · intro u hu v hv h1 h2
    rw [hg u hu] at h1; rw [hg v hv] at h2; exact I.inj u hu v hv h1 h2
  · intro i hi j hj h1 h2
    rw [hp i hi, hp j hj] at h1; rw [hg i hi] at h2; rw [hg j hj]; exact I.coh i hi j hj h1 h2
  · intro v hv h
    rw [hg v hv] at h ⊢; exact I.nk v hv h
  · intro s hs h1 h2
    rw [hg s hs] at h1 h2 ⊢
    obtain ⟨a, b, c⟩ := I.edge s hs h1 h2
    rw [hg _ a.1, hg _ b.1]; exact ⟨a, b, c⟩
  · intro v hv h
    rw [hg v hv] at h ⊢
    obtain ⟨a, b⟩ := I.rep v hv h
    rw [hg _ a]; exact ⟨a, b⟩
  · intro u hu v hv h1 h2 h3
    rw [hg u hu] at h1 h3; rw [hg v hv] at h2 h3
    exact rtg_mono (fun a b ⟨p, h⟩ => ⟨p, hE _ _ _ h⟩) (I.conn u hu v hv h1 h2 h3)
  · intro v hv h p hp
    rw [hg v hv] at h hp ⊢
    obtain ⟨z, hz, h'⟩ := I.scan v hv h p hp
    exact ⟨z, hz, by rw [hg z hz]; exact h'⟩
  · intro v hv h
    rw [hg v hv] at h ⊢; exact I.ple v hv h
  · intro v hv h1 h2
    rw [hg v hv] at h1 h2 ⊢; exact I.dne v hv h1 h2

theorem Phi_congr {k : ℕ} {g g' : ℕ → Core} (h : ∀ l < k, g' l = g l) : Phi k g' = Phi k g :=
  Finset.sum_congr rfl fun v hv => by rw [h v (by simpa using hv)]

theorem sel_probe {k a : ℕ} {g : ℕ → Core} (h : sel k g = .probe a) :
    a < k ∧ (g a).kn = false := by
  unfold sel at h
  split_ifs at h with h1 h2 h3
  · cases h; exact h1.choose_spec

theorem sel_expl {k a w : ℕ} {g : ℕ → Core} (h : sel k g = .expl a w) :
    (∀ i < k, (g i).kn = true) ∧ Cand k g w ∧ a < k ∧ (g a).hm = w := by
  unfold sel at h
  split_ifs at h with h1 h2 h3
  · cases h
    push Not at h1
    exact ⟨fun i hi => by simpa using h1 i hi, h2.choose_spec⟩

namespace GW
variable {n D k : ℕ} (R : GW n D k)

/-- The state at the start of a test. -/
def Start (t : ℕ) : Prop := ∀ l < k, (R.f t l).s = 0

theorem round0 {t : ℕ} (hs : R.Start t) (hns : sel k (cores (R.f t)) ≠ .scan)
    {l : ℕ} (hl : l < k) :
    (∀ p, mine k (cores (R.f t)) l = some p → p < R.G.degree (R.pos t l) →
      ∃ h : p < D, R.f (t + 1) l = ⟨cores (R.f t) l, 1, cntN k (R.pos t) l,
          (R.G.rev (R.pos t l) ⟨p, h⟩).val, true, false, false, Sc.zero⟩ ∧
        R.pos (t + 1) l = R.G.nbr (R.pos t l) ⟨p, h⟩) ∧
    ((∀ p, mine k (cores (R.f t)) l = some p → R.G.degree (R.pos t l) ≤ p) →
      R.f (t + 1) l = ⟨cores (R.f t) l, 1, cntN k (R.pos t) l, 0, false, false, false, Sc.zero⟩ ∧
        R.pos (t + 1) l = R.pos t l) := by
  obtain ⟨h1, h2⟩ := R.hstep t l hl
  constructor
  · intro p hp hd
    have hD : p < D := lt_of_lt_of_le hd (R.G.degree_le _)
    have hex : ∃ p, mine k (cores (R.f t)) l = some p ∧ p < R.G.degree (R.pos t l) ∧ p < D :=
      ⟨p, hp, hd, hD⟩
    have hpe : hex.choose = p := by
      exact Option.some_injective _ (hex.choose_spec.1.symm.trans hp)
    refine ⟨hD, ?_, ?_⟩
    · rw [h1, ctl, ite_eq_left (hs l hl), ite_eq_right hns, dite_eq_left hex]
      simp only [hpe]; rfl
    · rw [h2, ctl, ite_eq_left (hs l hl), ite_eq_right hns, dite_eq_left hex]
      simp only [hpe]; rfl
  · intro hp
    have hex : ¬ ∃ p, mine k (cores (R.f t)) l = some p ∧ p < R.G.degree (R.pos t l) ∧ p < D := by
      rintro ⟨p, h, h', -⟩; have := hp p h; omega
    rw [h1, h2, ctl, ite_eq_left (hs l hl), ite_eq_right hns, dite_eq_right hex]
    exact ⟨rfl, rfl⟩

theorem round1 {t : ℕ} {l : ℕ} (hl : l < k) (hs : (R.f t l).s = 1) :
    R.f (t + 1) l = ⟨(R.f t l).c, 2, (R.f t l).cnt, (R.f t l).ret, (R.f t l).out,
      decide (cntN k (R.pos t) l < (R.f t l).cnt), decide ((R.f t l).cnt < cntN k (R.pos t) l), (R.f t l).sc⟩ ∧
      R.pos (t + 1) l = R.pos t l := by
  obtain ⟨h1, h2⟩ := R.hstep t l hl
  rw [h1, h2, ctl, ite_eq_right (by omega), ite_eq_left hs]
  exact ⟨rfl, rfl⟩

theorem round2 {t : ℕ} {l : ℕ} (hl : l < k) (hs : (R.f t l).s = 2) :
    R.f (t + 1) l = ⟨newC D k (R.f t) l, 0, 0, 0, false, false, false, Sc.zero⟩ ∧
      R.pos (t + 1) l = stepTo R.G (R.pos t l) (mv D k (R.f t) l) := by
  obtain ⟨h1, h2⟩ := R.hstep t l hl
  rw [h1, h2, ctl, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega)]
  exact ⟨rfl, rfl⟩

/-- The first two rounds change no core. -/
theorem two_rounds {t : ℕ} (hs : R.Start t) (hns : sel k (cores (R.f t)) ≠ .scan) :
    (∀ l < k, (R.f (t + 1) l).s = 1 ∧ (R.f (t + 1) l).cnt = cntN k (R.pos t) l ∧
      (R.f (t + 2) l).s = 2 ∧ R.pos (t + 2) l = R.pos (t + 1) l ∧
      (R.f (t + 2) l).out = (R.f (t + 1) l).out ∧ (R.f (t + 2) l).ret = (R.f (t + 1) l).ret ∧
      ((R.f (t + 2) l).lo = true ↔ cntN k (R.pos (t + 1)) l < cntN k (R.pos t) l) ∧
      ((R.f (t + 2) l).hi = true ↔ cntN k (R.pos t) l < cntN k (R.pos (t + 1)) l)) ∧
    cores (R.f (t + 2)) = cores (R.f t) := by
  have a1 : ∀ l < k, (R.f (t + 1) l).s = 1 ∧ (R.f (t + 1) l).cnt = cntN k (R.pos t) l ∧
      (R.f (t + 1) l).c = (R.f t l).c := by
    intro l hl
    obtain ⟨h1, h2⟩ := R.round0 hs hns hl
    by_cases h : ∃ p, mine k (cores (R.f t)) l = some p ∧ p < R.G.degree (R.pos t l)
    · obtain ⟨p, hp, hd⟩ := h
      obtain ⟨_, h, -⟩ := h1 p hp hd
      rw [h]; exact ⟨rfl, rfl, rfl⟩
    · push Not at h
      rw [(h2 h).1]; exact ⟨rfl, rfl, rfl⟩
  refine ⟨fun l hl => ?_, ?_⟩
  · obtain ⟨b1, b2, b3⟩ := a1 l hl
    obtain ⟨c1, c2⟩ := R.round1 hl b1
    refine ⟨b1, b2, ?_, c2, ?_, ?_, ?_, ?_⟩ <;>
      rw [show t + 2 = t + 1 + 1 from rfl, c1] <;> simp [b2]
  · funext l
    unfold cores
    by_cases hl : l < k
    · obtain ⟨b1, b2, b3⟩ := a1 l hl
      rw [show t + 2 = t + 1 + 1 from rfl, (R.round1 hl b1).1]; exact b3
    · rw [R.hjunk _ l (by omega), R.hjunk _ l (by omega)]

/-- **What one test shows** (the co-location lemma): the agent `a` leaves by the port `p`, all
others stay; then those whose count falls were on the node of `a`, and those whose count rises are
on the node `a` came to. -/
theorem test {t : ℕ} (hs : R.Start t) (hns : sel k (cores (R.f t)) ≠ .scan) {a p : ℕ} (ha : a < k)
    (hm : ∀ l, mine k (cores (R.f t)) l = if l = a then some p else none) :
    (∀ l < k, l ≠ a → R.pos (t + 2) l = R.pos t l) ∧
    ((R.f (t + 2) a).out = true ↔ p < R.G.degree (R.pos t a)) ∧
    (R.G.degree (R.pos t a) ≤ p → R.pos (t + 2) a = R.pos t a ∧
      ∀ l < k, (R.f (t + 2) l).lo = false ∧ (R.f (t + 2) l).hi = false) ∧
    (p < R.G.degree (R.pos t a) → PE R.G (R.pos t a) p (R.pos (t + 2) a) ∧
      PE R.G (R.pos (t + 2) a) (R.f (t + 2) a).ret (R.pos t a) ∧
      ∀ l < k, l ≠ a → ((R.f (t + 2) l).lo = true ↔ R.pos t l = R.pos t a) ∧
        ((R.f (t + 2) l).hi = true ↔ R.pos t l = R.pos (t + 2) a)) := by
  obtain ⟨T, -⟩ := R.two_rounds hs hns
  have hst : ∀ l < k, l ≠ a → R.pos (t + 1) l = R.pos t l := by
    intro l hl hla
    exact ((R.round0 hs hns hl).2 (fun q hq => by rw [hm, ite_eq_right hla] at hq; cases hq)).2
  have hma : mine k (cores (R.f t)) a = some p := by rw [hm]; simp
  refine ⟨fun l hl hla => (T l hl).2.2.2.1.trans (hst l hl hla), ?_, ?_, ?_⟩
  · rw [(T a ha).2.2.2.2.1]
    by_cases hd : p < R.G.degree (R.pos t a)
    · obtain ⟨_, h, -⟩ := (R.round0 hs hns ha).1 p hma hd
      rw [h]; simp [hd]
    · have := ((R.round0 hs hns ha).2 (fun q hq => by
        rw [hma] at hq; cases hq; omega)).1
      rw [this]; simp [hd]
  · intro hd
    have h2 := ((R.round0 hs hns ha).2 (fun q hq => by rw [hma] at hq; cases hq; exact hd)).2
    refine ⟨(T a ha).2.2.2.1.trans h2, fun l hl => ?_⟩
    have hall : ∀ m < k, R.pos (t + 1) m = R.pos t m := fun m hm => by
      by_cases e : m = a
      · rw [e]; exact h2
      · exact hst m hm e
    have hc : cntN k (R.pos (t + 1)) l = cntN k (R.pos t) l := by
      unfold cntN
      congr 1
      refine Finset.filter_congr fun m hm => ?_
      rw [hall m (by simpa using hm), hall l hl]
    have h3 := (T l hl).2.2.2.2.2.2
    rw [hc] at h3
    exact ⟨by simpa using h3.1, by simpa using h3.2⟩
  · intro hd
    obtain ⟨hD, h1, h2⟩ := (R.round0 hs hns ha).1 p hma hd
    have e2 : R.pos (t + 2) a = R.G.nbr (R.pos t a) ⟨p, hD⟩ := (T a ha).2.2.2.1.trans h2
    have hne : R.pos (t + 1) a ≠ R.pos t a := by rw [h2]; exact R.hloop _ _ hd
    refine ⟨⟨hD, hd, e2.symm⟩, ?_, fun l hl hla => ?_⟩
    · rw [(T a ha).2.2.2.2.2.1, h1, e2]
      exact ⟨Fin.is_lt _, R.G.rev_valid _ _ hd, R.G.rev_spec _ _ hd⟩
    · have h3 := (T l hl).2.2.2.2.2.2
      rw [h3.1, h3.2, (T a ha).2.2.2.1]
      have hpl := hst l hl hla
      by_cases e : R.pos t l = R.pos t a
      · have hc : (Finset.range k).filter (fun m => R.pos (t + 1) m = R.pos (t + 1) l) =
            ((Finset.range k).filter (fun m => R.pos t m = R.pos t l)).erase a := by
          ext m
          simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_erase, hpl]
          constructor
          · rintro ⟨hm, h⟩
            have hma : m ≠ a := by rintro rfl; exact hne (h.trans e)
            exact ⟨hma, hm, by rw [← hst m hm hma]; exact h⟩
          · rintro ⟨hma, hm, h⟩; exact ⟨hm, by rw [hst m hm hma]; exact h⟩
        have hmem : a ∈ (Finset.range k).filter (fun m => R.pos t m = R.pos t l) := by
          simp [ha, e]
        have hlt := Finset.card_erase_lt_of_mem hmem
        have hlt' : cntN k (R.pos (t + 1)) l < cntN k (R.pos t) l := by
          unfold cntN; rw [hc]; exact hlt
        refine ⟨⟨fun _ => e, fun _ => hlt'⟩, ⟨fun h => absurd h (by omega), fun h => ?_⟩⟩
        exact absurd (h.symm.trans e) hne
      · by_cases e' : R.pos t l = R.pos (t + 1) a
        · have hc : (Finset.range k).filter (fun m => R.pos (t + 1) m = R.pos (t + 1) l) =
              insert a ((Finset.range k).filter (fun m => R.pos t m = R.pos t l)) := by
            ext m
            simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, hpl]
            constructor
            · rintro ⟨hm, h⟩
              by_cases hma : m = a
              · exact Or.inl hma
              · exact Or.inr ⟨hm, by rw [← hst m hm hma]; exact h⟩
            · rintro (rfl | ⟨hm, h⟩)
              · exact ⟨ha, e'.symm⟩
              · refine ⟨hm, ?_⟩
                have hma : m ≠ a := by rintro rfl; exact e h.symm
                rw [hst m hm hma]; exact h
          have hmem : a ∉ (Finset.range k).filter (fun m => R.pos t m = R.pos t l) := by
            simp only [Finset.mem_filter, not_and]; exact fun _ h => e h.symm
          have hlt' : cntN k (R.pos t) l < cntN k (R.pos (t + 1)) l := by
            unfold cntN; rw [hc, Finset.card_insert_of_notMem hmem]; omega
          exact ⟨⟨fun h => absurd h (by omega), fun h => absurd h e⟩, ⟨fun _ => e', fun _ => hlt'⟩⟩
        · have hc : cntN k (R.pos (t + 1)) l = cntN k (R.pos t) l := by
            unfold cntN
            congr 1
            refine Finset.filter_congr fun m hm => ?_
            by_cases hma : m = a
            · subst hma; rw [hpl]
              exact ⟨fun h => absurd h.symm e', fun h => absurd h.symm e⟩
            · rw [hst m (by simpa using hm) hma, hpl]
          rw [hc]
          exact ⟨⟨fun h => absurd h (lt_irrefl _), fun h => absurd h e⟩,
            ⟨fun h => absurd h (lt_irrefl _), fun h => absurd h e'⟩⟩

theorem step_lvN {G : PortGraph (Fin n) D} {v z : Fin n} {p : ℕ} (h : PE G v p z) :
    stepTo G v (lvN D p) = z := by
  obtain ⟨h1, -, h3⟩ := h
  unfold lvN; rw [dite_eq_left h1]; exact h3

end GW

/-- The invariant of the run after `j` scans. -/
structure BI {n D : ℕ} (G : PortGraph (Fin n) D) (k : ℕ) (pos : ℕ → Fin n) (g : ℕ → Core)
    (loc : ℕ → Fin n) (j : ℕ) : Prop where
  inv : Inv G k pos g loc
  fl : FL G k g loc
  hi : HI G k g loc j
  first : (∃ i < k, (g i).kn = false) → j = 0

theorem BI.congr {n D k : ℕ} {G : PortGraph (Fin n) D} {pos pos' : ℕ → Fin n} {g g' : ℕ → Core}
    {loc : ℕ → Fin n} {j : ℕ} (B : BI G k pos g loc j) (hg : ∀ l < k, g' l = g l)
    (hp : ∀ l < k, pos' l = pos l) : BI G k pos' g' loc j := by
  have hK : ∀ ρ, KK k g' ρ = KK k g ρ := fun ρ => Finset.filter_congr fun v hv => by
    rw [hg v (by simpa using hv)]
  have hE : ∀ v, Ext k g' v → Ext k g v := by
    rintro v ⟨b, hb, b', hb', h⟩
    rw [hg b hb, hg b' hb'] at h
    exact ⟨b, hb, b', hb', h⟩
  refine ⟨B.inv.congr hg hp, ?_, ?_, ?_⟩
  · intro w hw h1 h2
    rw [hg w hw] at h1 h2 ⊢
    obtain ⟨a, b⟩ := B.fl w hw h1 h2
    exact ⟨a, fun z hz h3 h4 => by rw [hg z hz] at h3 h4; exact b z hz h3 h4⟩
  · refine B.hi.step B.inv (fun v hv _ h => by rw [hg v hv]; exact h)
      (fun v hv _ => by rw [hg v hv]) (fun _ _ _ => rfl)
      (fun u hu v hv h1 h2 => by rw [hg u hu] at h1; rw [hg v hv] at h2; exact B.inv.inj u hu v hv h1 h2)
      (fun v hv h1 h2 => ?_)
    rw [hg v hv] at h1 ⊢
    refine ⟨v, hv, h1, hE v h2, by rw [hK], ?_⟩
    have : flg k g' (g v).co = flg k g (g v).co := by
      unfold flg
      rw [hK]
      congr 1
      refine propext ⟨fun ⟨u, hu, h⟩ => ⟨u, hu, ?_⟩, fun ⟨u, hu, h⟩ => ⟨u, hu, ?_⟩⟩
      · rwa [hg u (mem_KK.1 hu).1] at h
      · rwa [hg u (mem_KK.1 hu).1]
    rw [hK, this]
  · rintro ⟨i, hi, h⟩
    rw [hg i hi] at h
    exact B.first ⟨i, hi, h⟩

theorem wt_mono {c c' : Core} (h1 : c.nm = true → c'.nm = true) (h2 : c.he = true → c'.he = true) :
    wt c ≤ wt c' := by
  obtain ⟨_, _, nm, _, he, _⟩ := c
  obtain ⟨_, _, nm', _, he', _⟩ := c'
  revert h1 h2
  cases nm <;> cases nm' <;> cases he <;> cases he' <;> simp [wt]

namespace GW
variable {n D k : ℕ} (R : GW n D k)

/-- **One test keeps the invariant** and, unless the program has nothing left to do, makes
progress. -/
theorem oneTest {t j : ℕ} (hs : R.Start t) (hns : sel k (cores (R.f t)) ≠ .scan) {loc : ℕ → Fin n}
    (B : BI R.G k (R.pos t) (cores (R.f t)) loc j) :
    R.Start (t + 3) ∧ (∃ loc', BI R.G k (R.pos (t + 3)) (cores (R.f (t + 3))) loc' j) ∧
    ((sel k (cores (R.f t)) = .idle ∧ ∀ l < k, R.pos (t + 1) l = R.pos t l ∧
        R.pos (t + 2) l = R.pos t l ∧ R.pos (t + 3) l = R.pos t l ∧
        cores (R.f (t + 3)) l = cores (R.f t) l) ∨
      Phi k (cores (R.f t)) < Phi k (cores (R.f (t + 3)))) := by
  obtain ⟨T, hcore⟩ := R.two_rounds hs hns
  have h3 : ∀ l < k, R.f (t + 3) l = ⟨newC D k (R.f (t + 2)) l, 0, 0, 0, false, false, false, Sc.zero⟩ ∧
      R.pos (t + 3) l = stepTo R.G (R.pos (t + 2) l) (mv D k (R.f (t + 2)) l) :=
    fun l hl => R.round2 hl (T l hl).2.2.1
  have hC : ∀ l < k, cores (R.f (t + 3)) l = newC D k (R.f (t + 2)) l := fun l hl => by
    unfold cores; rw [(h3 l hl).1]
  refine ⟨fun l hl => by rw [(h3 l hl).1], ?_⟩
  obtain ⟨I, F, H, hj0⟩ := B
  have hns' := hns
  generalize hg : cores (R.f t) = g at I F H hj0 hcore hns ⊢
  cases hsel : sel k g with
  | scan => exact absurd hsel hns
  | idle =>
    have hn : newC D k (R.f (t + 2)) = g := by unfold newC; rw [hcore, hsel]
    have hmv : ∀ l, mv D k (R.f (t + 2)) l = .stay := by intro l; unfold mv; rw [hcore, hsel]
    have hp1 : ∀ l < k, R.pos (t + 1) l = R.pos t l := fun l hl =>
      ((R.round0 hs hns' hl).2 (fun p hp => by
        rw [hg] at hp; unfold mine at hp; rw [hsel] at hp; cases hp)).2
    have hp2 : ∀ l < k, R.pos (t + 2) l = R.pos t l := fun l hl =>
      (T l hl).2.2.2.1.trans (hp1 l hl)
    have hp3 : ∀ l < k, R.pos (t + 3) l = R.pos t l := fun l hl => by
      rw [(h3 l hl).2, hmv]; exact hp2 l hl
    have hc3 : ∀ l < k, cores (R.f (t + 3)) l = g l := fun l hl => by rw [hC l hl, hn]
    exact ⟨⟨loc, BI.congr ⟨I, F, H, hj0⟩ hc3 hp3⟩, Or.inl ⟨rfl, fun l hl => ⟨hp1 l hl, hp2 l hl, hp3 l hl, hc3 l hl⟩⟩⟩
  | probe a =>
    obtain ⟨ha, hka⟩ := sel_probe hsel
    have hmine : ∀ l, mine k (cores (R.f t)) l = if l = a then some 0 else none := by
      intro l; rw [hg]; unfold mine; rw [hsel]
    obtain ⟨t1, t2, t3, t4⟩ := R.test hs hns' ha hmine
    have hn : newC D k (R.f (t + 2)) = probeC a (fun l => (R.f (t + 2) l).lo) g := by
      unfold newC; rw [hcore, hsel]
    have hmv : ∀ l, mv D k (R.f (t + 2)) l =
        if l = a ∧ (R.f (t + 2) a).out = true then lvN D (R.f (t + 2) a).ret else .stay := by
      intro l; unfold mv; rw [hcore, hsel]
    have hp3 : ∀ l < k, R.pos (t + 3) l = R.pos t l := by
      intro l hl
      rw [(h3 l hl).2, hmv]
      by_cases e : l = a
      · subst e
        by_cases hd : 0 < R.G.degree (R.pos t l)
        · rw [ite_eq_left ⟨rfl, t2.2 hd⟩]; exact step_lvN (t4 hd).2.1
        · rw [ite_eq_right (fun h => hd (t2.1 h.2))]; exact (t3 (by omega)).1
      · rw [ite_eq_right (fun h => e h.1)]; exact t1 l hl e
    have hlo : ∀ l < k, l ≠ a → ((R.f (t + 2) l).lo = true ↔ R.pos t l = R.pos t a) := by
      intro l hl hla
      by_cases hd : 0 < R.G.degree (R.pos t a)
      · exact ((t4 hd).2.2 l hl hla).1
      · -- a node of degree 0 is the whole graph, so `k = 1`
        exfalso
        have hall : ∀ u, u = R.pos t a := by
          intro u
          rcases Relation.ReflTransGen.cases_head (R.hconn (R.pos t a) u) with h | ⟨x, ⟨q, hq, -⟩, -⟩
          · exact h.symm
          · omega
        have hn : n ≤ 1 := by
          have := Fintype.card_le_one_iff.2 (fun a b => (hall a).trans (hall b).symm)
          simpa using this
        have := R.hkn
        omega
    have hj : j = 0 := hj0 ⟨a, ha, hka⟩
    subst hj
    have B' : BI R.G k (R.pos t) (probeC a (fun l => (R.f (t + 2) l).lo) g)
        (Function.update loc a (R.pos t a)) 0 :=
      ⟨I.probe ha hka hlo, F.probe I hka, HI.zero _ _ _, fun _ => rfl⟩
    refine ⟨⟨_, B'.congr (fun l hl => by rw [hC l hl, hn]) hp3⟩, Or.inr ?_⟩
    rw [Phi_congr (g' := cores (R.f (t + 3))) (g := probeC a (fun l => (R.f (t + 2) l).lo) g) (fun l hl => by rw [hC l hl, hn])]
    have hna : (g a).nm = false := by
      by_contra hc; rw [I.nk a ha (by simpa using hc)] at hka; cases hka
    refine Phi_lt (fun v _ => ?_) ha ?_
    · by_cases e : v = a
      · subst e; simp [wt, hna]
      · unfold probeC; rw [ite_eq_right e]; split_ifs <;> simp [wt]
    · simp [wt, hna, probeC]
  | expl a w =>
    obtain ⟨hall, hcand, ha, haw⟩ := sel_expl hsel
    have hmine : ∀ l, mine k (cores (R.f t)) l = if l = a then some (g w).ptr else none := by
      intro l; rw [hg]; unfold mine; rw [hsel]
    obtain ⟨t1, t2, t3, t4⟩ := R.test hs hns' ha hmine
    obtain ⟨hw, hwn, hwf, v0, hv0, hv0n, hv0c, hExt⟩ := id hcand
    have hlw : loc w = R.pos t a := by rw [← haw]; exact (I.kh a ha (hall a ha)).2.2
    rw [← hlw] at t2 t3 t4
    have hd : (g w).ptr < R.G.degree (loc w) := (F w hw hwn hwf).1
    have hkn : ∀ i < k, (g i).kn = false → j = 0 := fun i hi h => by rw [hall i hi] at h; cases h
    · obtain ⟨p1, p2, p3⟩ := t4 hd
      have hout := t2.2 hd
      by_cases hhit : ∃ b < k, b ≠ a ∧ (R.f (t + 2) b).hi = true
      · -- the node is occupied
        obtain ⟨hb, hba, hbh⟩ := hhit.choose_spec
        set b := hhit.choose with hbdef
        obtain ⟨z1, z2, z3⟩ := I.kh b hb (hall b hb)
        have hz : loc (g b).hm = R.pos (t + 2) a := z3.trans (((p3 b hb hba).2).1 hbh)
        have hn : newC D k (R.f (t + 2)) = mergeC D w (g b).hm (R.f (t + 2) a).ret g := by
          unfold newC; rw [hcore, hsel]
          simp only [hout, ite_true]
          rw [dite_eq_left hhit]
        have hmv : ∀ l, mv D k (R.f (t + 2)) l =
            if l = a then lvN D (R.f (t + 2) a).ret else .stay := by
          intro l; unfold mv; rw [hcore, hsel]
          simp only [hout, ite_true]
          rw [ite_eq_left hhit]
        have hp3 : ∀ l < k, R.pos (t + 3) l = R.pos t l := by
          intro l hl
          rw [(h3 l hl).2, hmv]
          by_cases e : l = a
          · subst e; rw [ite_eq_left rfl, ← hlw]; exact step_lvN p2
          · rw [ite_eq_right e]; exact t1 l hl e
        rw [← hz] at p1 p2
        have hne : (g (g b).hm).co ≠ (g w).co := fun h => (F w hw hwn hwf).2 _ z1 z2 h p1
        have B' : BI R.G k (R.pos t) (mergeC D w (g b).hm (R.f (t + 2) a).ret g) loc j :=
          ⟨I.merge hw hwn z1 z2 p1 p2, F.merge, H.merge I hw hwn z1 z2 hne p1.1,
            fun ⟨i, hi, h⟩ => hkn i hi h⟩
        refine ⟨⟨_, B'.congr (fun l hl => by rw [hC l hl, hn]) hp3⟩, Or.inr ?_⟩
        rw [Phi_congr (g' := cores (R.f (t + 3))) (g := mergeC D w (g b).hm (R.f (t + 2) a).ret g)
          (fun l hl => by rw [hC l hl, hn])]
        obtain ⟨r1, r2, -, r4⟩ := I.rep w hw hwn
        refine Phi_lt (fun v _ => ?_) r1 ?_
        · show wt (g v) ≤ wt (mergeC D w (g b).hm (R.f (t + 2) a).ret g v)
          refine wt_mono (fun h => h) (fun h => ?_)
          show (if v = (g w).co ∧ (g (g b).hm).co ≠ (g w).co then true else (g v).he) = true
          split_ifs
          · rfl
          · exact h
        · simp [wt, mergeC, r2, r4, hne]
      · -- the node is free
        have hfr := I.fresh_exists hExt
        have hx := hfr.choose_spec
        have hxe : fresh k g = hfr.choose := by unfold fresh; rw [dite_eq_left hfr]
        rw [← hxe] at hx
        have hgd := I.good_exists hcand haw
        have hG : Good k g a (rearr k g a) := by
          have : rearr k g a = hgd.choose := by unfold rearr; rw [dite_eq_left hgd]
          rw [this]; exact hgd.choose_spec
        have hn : newC D k (R.f (t + 2)) =
            fillC D a w (fresh k g) (R.f (t + 2) a).ret (rearr k g a) g := by
          unfold newC; rw [hcore, hsel]
          simp only [hout, ite_true]
          rw [dite_eq_right hhit]
        have hmv : ∀ l, mv D k (R.f (t + 2)) l =
            if l = a then .stay else if rearr k g a l = (g l).hm then .stay
              else if h : ∃ p, E k g (g l).hm (rearr k g a l) p then lvN D h.choose else .stay := by
          intro l; unfold mv; rw [hcore, hsel]
          simp only [hout, ite_true]
          rw [ite_eq_right hhit]
        have hpa : R.pos (t + 3) a = R.pos (t + 2) a := by
          rw [(h3 a ha).2, hmv, ite_eq_left rfl]; rfl
        have hpos : ∀ l < k, l ≠ a → R.pos (t + 3) l = loc (rearr k g a l) := by
          intro l hl hla
          have hk := (I.kh l hl (hall l hl)).2.2
          rw [(h3 l hl).2, hmv, ite_eq_right hla, t1 l hl hla]
          by_cases e : rearr k g a l = (g l).hm
          · rw [ite_eq_left e, e, hk]; rfl
          · have hex := (hG.1 l hl hla).resolve_left e
            rw [ite_eq_right e, dite_eq_left hex, ← hk]
            exact step_lvN (I.E_facts hex.choose_spec).2.2.2
        have hfree : ∀ v < k, (g v).nm = true → loc v ≠ R.pos (t + 2) a := by
          intro v hv hvn e
          obtain ⟨i, hi, hik, hih⟩ := I.occ v hv hvn
          have h5 := (I.kh i hi hik).2.2
          rw [hih, e] at h5
          have hia : i ≠ a := by
            rintro rfl
            rw [← hlw] at h5
            obtain ⟨h6, h7, h8⟩ := p1
            rw [h5] at h8
            exact R.hloop _ _ h7 h8
          exact hhit ⟨i, hi, hia, (p3 i hi hia).2.2 h5.symm⟩
        have I' := I.fill (x := fresh k g) (q := (R.f (t + 2) a).ret) hall ha hw hwn hx.1 hx.2 hG
          p1 p2 hfree hpa hpos
        have B' : BI R.G k (R.pos (t + 3)) (fillC D a w (fresh k g) (R.f (t + 2) a).ret
            (rearr k g a) g) (Function.update loc (fresh k g) (R.pos (t + 2) a)) j :=
          ⟨I', F.fill hx.2, H.fill I hcand haw hx.1 hx.2 hG p1.1 I'.inj, fun ⟨i, hi, h⟩ => by
            refine hkn i hi ?_
            unfold fillC at h; split_ifs at h <;> exact h⟩
        refine ⟨⟨_, B'.congr (fun l hl => by rw [hC l hl, hn]) (fun _ _ => rfl)⟩, Or.inr ?_⟩
        rw [Phi_congr (g' := cores (R.f (t + 3))) (g := fillC D a w (fresh k g) (R.f (t + 2) a).ret (rearr k g a) g)
          (fun l hl => by rw [hC l hl, hn])]
        refine Phi_lt (fun v _ => ?_) hx.1 ?_
        · by_cases e : v = fresh k g
          · rw [e]; simp [wt, hx.2]
          · unfold fillC; rw [ite_eq_right e]; exact le_rfl
        · simp [wt, hx.2, fillC]

end GW

/-! ## What the scan sees -/

section scan
variable {n D k : ℕ} {G : PortGraph (Fin n) D} {pos : ℕ → Fin n} {g : ℕ → Core} {loc : ℕ → Fin n}

theorem plan_spec {ρ : ℕ} (h : Par k g ρ) : IsPlan k g ρ (plan k g ρ) := by
  unfold plan; rw [dite_eq_left h.2]; exact h.2.choose_spec

theorem own_spec (I : Inv G k pos g loc) {v : ℕ} (hv : v < k) (hn : (g v).nm = true) :
    own k g v < k ∧ (g (own k g v)).hm = v := by
  have h : ∃ i < k, (g i).hm = v := by
    obtain ⟨i, hi, -, h⟩ := I.occ v hv hn; exact ⟨i, hi, h⟩
  unfold own; rw [dite_eq_left h]; exact h.choose_spec

theorem rank_lt {ρ : ℕ} (h : ρ ∈ acts k g) : rank k g ρ < (acts k g).card :=
  Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨Finset.filter_subset _ _, fun e => by
    rw [← e] at h; exact lt_irrefl _ (Finset.mem_filter.1 h).2⟩)

theorem rank_strict {ρ ρ' : ℕ} (h : ρ ∈ acts k g) (hlt : ρ < ρ') : rank k g ρ < rank k g ρ' := by
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨fun y hy => ?_, fun e => ?_⟩)
  · obtain ⟨a, b⟩ := Finset.mem_filter.1 hy
    exact Finset.mem_filter.2 ⟨a, b.trans hlt⟩
  · have : ρ ∈ (acts k g).filter (· < ρ') := Finset.mem_filter.2 ⟨h, hlt⟩
    rw [← e] at this; exact lt_irrefl _ (Finset.mem_filter.1 this).2

theorem rank_inj {ρ ρ' : ℕ} (h : ρ ∈ acts k g) (h' : ρ' ∈ acts k g)
    (e : rank k g ρ = rank k g ρ') : ρ = ρ' := by
  rcases lt_trichotomy ρ ρ' with q | q | q
  · have := rank_strict h q; omega
  · exact q
  · have := rank_strict h' q; omega

theorem Act.mem (I : Inv G k pos g loc) {ρ : ℕ} (h : Act k g ρ) : ρ ∈ acts k g := by
  obtain ⟨v, hv, hn, rfl, hE⟩ := id h
  exact Finset.mem_filter.2 ⟨Finset.mem_range.2 (I.rep v hv hn).1, h⟩

theorem plan_ex (I : Inv G k pos g loc) {v z : ℕ} (hv : v < k) (hvn : (g v).nm = true)
    (hz : z < k) (hzn : (g z).nm = true) (hco : (g z).co = (g v).co) (hne : v ≠ z) :
    ∃ d, IsPlan k g (g v).co d := by
  obtain ⟨χ, δ, σ, h1, h2, h⟩ := plan_exists (Ad := Ad k g) (F := KK k g (g v).co)
    (fun a b h => E_symm h)
    (Finset.one_lt_card.2 ⟨v, mem_KK.2 ⟨hv, hvn, rfl⟩, z, mem_KK.2 ⟨hz, hzn, hco⟩, hne⟩)
    (fun a ha b ⟨p, hp⟩ => by
      obtain ⟨-, h2, h3, -⟩ := I.E_facts hp
      exact mem_KK.2 ⟨h2.1, h2.2, h3.symm.trans (mem_KK.1 ha).2.2⟩)
    (fun a ha b hb => by
      obtain ⟨a1, a2, a3⟩ := mem_KK.1 ha
      obtain ⟨b1, b2, b3⟩ := mem_KK.1 hb
      exact I.conn a a1 b b1 a2 b2 (a3.trans b3.symm))
  exact ⟨⟨χ, δ, σ, h1, h2⟩, h⟩

theorem go_step (I : Inv G k pos g loc) {a b : ℕ} (h : b = a ∨ Ad k g a b) :
    stepTo G (loc a) (go D k g a b) = loc b := by
  unfold go
  by_cases e : a = b
  · rw [ite_eq_left e, e]; rfl
  · have h' : ∃ p, E k g a b p := h.resolve_left (fun q => e q.symm)
    rw [ite_eq_right e, dite_eq_left h']
    exact GW.step_lvN (I.E_facts h'.choose_spec).2.2.2

theorem or_symm {a b : ℕ} (h : b = a ∨ Ad k g a b) : a = b ∨ Ad k g b a :=
  h.imp Eq.symm E_symm

/-- The node behind the next port of `v`. -/
def nb (G : PortGraph (Fin n) D) (g : ℕ → Core) (loc : ℕ → Fin n) (v : ℕ) : Fin n :=
  if h : (g v).ptr < D then G.nbr (loc v) ⟨(g v).ptr, h⟩ else loc v

/-- What `x` knows: whether the ports of the home are used up. -/
def XOk (G : PortGraph (Fin n) D) (k : ℕ) (g : ℕ → Core) (loc : ℕ → Fin n) (x : ℕ → Bool) : Prop :=
  ∀ l < k, x l = true ↔ G.degree (loc (g l).hm) ≤ (g (g l).hm).ptr

theorem home (I : Inv G k pos g loc) (hall : ∀ i < k, (g i).kn = true) {l : ℕ} (hl : l < k) :
    (g l).hm ∈ KK k g (g (g l).hm).co := by
  obtain ⟨a, b, -⟩ := I.kh l hl (hall l hl)
  exact mem_KK.2 ⟨a, b, rfl⟩

theorem Wk.facts (I : Inv G k pos g loc) (hall : ∀ i < k, (g i).kn = true) {x : ℕ → Bool}
    (hx : XOk G k g loc x) {i l : ℕ} (hl : l < k) (h : Wk k g x i l) :
    (md k g i l = (g l).hm ∨ Ad k g (g l).hm (md k g i l)) ∧
    (tg k g i l = md k g i l ∨ Ad k g (md k g i l) (tg k g i l)) ∧
    (tg k g i l < k ∧ (g (tg k g i l)).nm = true ∧ (g (tg k g i l)).co = (g (g l).hm).co) ∧
    PE G (loc (tg k g i l)) (g (tg k g i l)).ptr (nb G g loc (tg k g i l)) := by
  obtain ⟨-, h2, -, -, h5⟩ := h
  have P := plan_spec h2
  have hs := home I hall hl
  have w1 := P.w1 (i / 2) _ hs
  have w2 := P.w2 (i / 2) _ hs
  have hstep : ∀ a b, (b = a ∨ Ad k g a b) → a ∈ KK k g (g (g l).hm).co →
      b ∈ KK k g (g (g l).hm).co := by
    rintro a b (rfl | ⟨p, hp⟩) ha
    · exact ha
    · obtain ⟨-, q2, q3, -⟩ := I.E_facts hp
      exact mem_KK.2 ⟨q2.1, q2.2, q3.symm.trans (mem_KK.1 ha).2.2⟩
  have hv : tg k g i l < k ∧ (g (tg k g i l)).nm = true ∧
      (g (tg k g i l)).co = (g (g l).hm).co := mem_KK.1 (hstep _ _ w2 (hstep _ _ w1 hs))
  refine ⟨w1, w2, hv, ?_⟩
  obtain ⟨o1, o2⟩ := own_spec I hv.1 hv.2.1
  have hd : ¬ G.degree (loc (tg k g i l)) ≤ (g (tg k g i l)).ptr := fun q => by
    have := (hx _ o1).2 (by rw [o2]; exact q)
    rw [h5] at this; cases this
  have hD : (g (tg k g i l)).ptr < D := lt_of_lt_of_le (not_le.1 hd) (G.degree_le _)
  exact ⟨hD, not_le.1 hd, by unfold nb; rw [dite_eq_left hD]⟩

theorem Sp.facts (I : Inv G k pos g loc) (hall : ∀ i < k, (g i).kn = true) {i q l : ℕ}
    (hl : l < k) (h : Sp k g i q l) :
    Ad k g (g l).hm ((pl k g l).σ (g l).hm) ∧
      (pl k g l).δ ((pl k g l).σ (g l).hm) ≠ (pl k g l).δ (g l).hm :=
  (plan_spec h.2.1).st _ (home I hall hl)

/-- The places of the agents in round `p` of part `i`. -/
noncomputable def PosS (G : PortGraph (Fin n) D) (k : ℕ) (g : ℕ → Core) (loc : ℕ → Fin n)
    (x : ℕ → Bool) (i p l : ℕ) : Fin n :=
  if Wk k g x i l then
    if p = 0 then loc (g l).hm
    else if p = 1 then loc (md k g i l)
    else if p = 2 then loc (tg k g i l)
    else if p ≤ 3 + 8 * nS k g then nb G g loc (tg k g i l)
    else if p = 4 + 8 * nS k g then loc (tg k g i l)
    else if p = 5 + 8 * nS k g then loc (md k g i l)
    else loc (g l).hm
  else if 3 ≤ p ∧ p < 3 + 8 * nS k g ∧ (p - 3) % 2 = 1 ∧ Sp k g i ((p - 3) / 2) l then
    loc ((pl k g l).σ (g l).hm)
  else loc (g l).hm

/-- In slot `q` the agent `l` sees its count fall. -/
def Dr (G : PortGraph (Fin n) D) (k : ℕ) (g : ℕ → Core) (loc : ℕ → Fin n)
    (x : ℕ → Bool) (i q l : ℕ) : Prop :=
  cntN k (PosS G k g loc x i (4 + 2 * q)) l < cntN k (PosS G k g loc x i (3 + 2 * q)) l

theorem not_both {x : ℕ → Bool} {i q l : ℕ} (h : Wk k g x i l) : ¬ Sp k g i q l :=
  fun h' => h'.2.2.1 h.2.2.1

theorem Dr_iff (I : Inv G k pos g loc) (hall : ∀ i < k, (g i).kn = true) {x : ℕ → Bool}
    {i q l : ℕ} (hq : q < 4 * nS k g) (hw : Wk k g x i l) :
    Dr G k g loc x i q l ↔ ∃ m < k, Sp k g i q m ∧ loc (g m).hm = nb G g loc (tg k g i l) := by
  set P := PosS G k g loc x i (3 + 2 * q) with hP
  set P' := PosS G k g loc x i (4 + 2 * q) with hP'
  have e1 : ∀ m, ¬ Wk k g x i m → P m = loc (g m).hm := by
    intro m h; rw [hP]; unfold PosS
    rw [ite_eq_right h, ite_eq_right (by omega)]
  have e2 : ∀ m, Wk k g x i m → P' m = P m := by
    intro m h; rw [hP, hP']; unfold PosS
    rw [ite_eq_left h, ite_eq_left h]
    simp only [show ¬ (4 + 2 * q = 0) by omega, show ¬ (4 + 2 * q = 1) by omega,
      show ¬ (4 + 2 * q = 2) by omega, show ¬ (3 + 2 * q = 0) by omega,
      show ¬ (3 + 2 * q = 1) by omega, show ¬ (3 + 2 * q = 2) by omega, ite_false,
      show 4 + 2 * q ≤ 3 + 8 * nS k g by omega, show 3 + 2 * q ≤ 3 + 8 * nS k g by omega, ite_true]
  have e3 : ∀ m, Sp k g i q m → P' m = loc ((pl k g m).σ (g m).hm) := by
    intro m h; rw [hP']; unfold PosS
    rw [ite_eq_right (fun h' => not_both h' h), ite_eq_left ⟨by omega, by omega, by omega, by
      rw [show (4 + 2 * q - 3) / 2 = q by omega]; exact h⟩]
  have e4 : ∀ m, ¬ Wk k g x i m → ¬ Sp k g i q m → P' m = P m := by
    intro m h h'; rw [e1 m h, hP']; unfold PosS
    rw [ite_eq_right h, ite_eq_right (fun c => h' (by
      have := c.2.2.2; rwa [show (4 + 2 * q - 3) / 2 = q by omega] at this))]
  have e5 : P l = nb G g loc (tg k g i l) := by
    rw [hP]; unfold PosS
    rw [ite_eq_left hw]
    simp only [show ¬ (3 + 2 * q = 0) by omega, show ¬ (3 + 2 * q = 1) by omega,
      show ¬ (3 + 2 * q = 2) by omega, ite_false, show 3 + 2 * q ≤ 3 + 8 * nS k g by omega,
      ite_true]
  have e6 : P' l = P l := e2 l hw
  show ((Finset.range k).filter fun m => P' m = P' l).card <
    ((Finset.range k).filter fun m => P m = P l).card ↔ _
  rw [e6, e5]
  constructor
  · intro hlt
    by_contra hcon
    push Not at hcon
    refine absurd (Finset.card_le_card ?_) (not_le.2 hlt)
    intro m hm
    obtain ⟨m1, m2⟩ := Finset.mem_filter.1 hm
    refine Finset.mem_filter.2 ⟨m1, ?_⟩
    by_cases h1 : Wk k g x i m
    · rw [e2 m h1, m2]
    · by_cases h2 : Sp k g i q m
      · rw [e1 m h1] at m2; exact absurd m2 (hcon m (by simpa using m1) h2)
      · rw [e4 m h1 h2, m2]
  · rintro ⟨m0, hm0, hs0, hy⟩
    have hK0 := mem_KK.1 (home I hall hm0)
    have hnot : ∀ m < k, Sp k g i q m → loc ((pl k g m).σ (g m).hm) ≠ loc (g m0).hm := by
      intro m hm hs e
      obtain ⟨⟨p, hp⟩, f2⟩ := hs.facts I hall hm
      obtain ⟨-, q2, q3, -⟩ := I.E_facts hp
      have h1 := I.inj _ q2.1 _ hK0.1 q2.2 hK0.2.1 e
      have h2 : pl k g m = pl k g m0 := by unfold pl; rw [q3, h1]
      rw [h1, hs.2.2.2.1, h2] at f2
      exact f2 hs0.2.2.2.1
    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨fun m hm => ?_, fun h => ?_⟩)
    · obtain ⟨m1, m2⟩ := Finset.mem_filter.1 hm
      refine Finset.mem_filter.2 ⟨m1, ?_⟩
      by_cases h1 : Wk k g x i m
      · rw [← e2 m h1, m2]
      · by_cases h2 : Sp k g i q m
        · rw [e3 m h2, ← hy] at m2; exact absurd m2 (hnot m (by simpa using m1) h2)
        · rw [← e4 m h1 h2, m2]
    · have h1 : m0 ∈ (Finset.range k).filter fun m => P m = nb G g loc (tg k g i l) :=
        Finset.mem_filter.2 ⟨by simpa using hm0, by
          rw [e1 m0 (fun h' => not_both h' hs0)]; exact hy⟩
      rw [← h] at h1
      have h2 := (Finset.mem_filter.1 h1).2
      rw [e3 m0 hs0, ← hy] at h2
      exact hnot m0 hm0 hs0 h2

/-- All slots of the class `d` that belong to the component of `l`, before round `p`, showed a
fall. -/
def AccB (G : PortGraph (Fin n) D) (k : ℕ) (g : ℕ → Core) (loc : ℕ → Fin n)
    (x : ℕ → Bool) (i d p l : ℕ) : Prop :=
  ∀ q < 4 * nS k g, 4 + 2 * q < p → q % 2 = d → Mt k g q l → Dr G k g loc x i q l

/-- The walker `l` recognised its own component, in one of the two classes. -/
def Res (G : PortGraph (Fin n) D) (k : ℕ) (g : ℕ → Core) (loc : ℕ → Fin n)
    (x : ℕ → Bool) (i l : ℕ) : Prop :=
  AccB G k g loc x i 0 (5 + 8 * nS k g) l ∨ AccB G k g loc x i 1 (5 + 8 * nS k g) l

/-- **What a walker learns**: the falls in the slots of its component show exactly an owner of its
own component, of the other colour, on the node it visits. -/
theorem Res_iff (I : Inv G k pos g loc) (hall : ∀ i < k, (g i).kn = true) {x : ℕ → Bool}
    (hx : XOk G k g loc x) {i l : ℕ} (hl : l < k) (hw : Wk k g x i l) :
    Res G k g loc x i l ↔ ∃ z < k, (g z).nm = true ∧ (g z).co = (g (tg k g i l)).co ∧
      loc z = nb G g loc (tg k g i l) ∧ (pl k g l).χ z ≠ decide (i % 2 = 1) := by
  have hco := (hw.facts I hall hx hl).2.2.1.2.2
  have hact := hw.2.1.1.mem I
  have hJ : (acts k g).card < 2 ^ nS k g := Nat.lt_size_self _
  have hJ1 : 1 ≤ nS k g := by
    have : 0 < (acts k g).card := Finset.card_pos.2 ⟨_, hact⟩
    exact Nat.size_pos.2 this
  constructor
  · intro h
    obtain ⟨d, hd, h⟩ : ∃ d < 2, AccB G k g loc x i d (5 + 8 * nS k g) l :=
      h.elim (fun h => ⟨0, by omega, h⟩) (fun h => ⟨1, by omega, h⟩)
    -- the slot of the class `d` for the bit `j`
    have key : ∀ j < nS k g, ∃ m < k, own k g (g m).hm = m ∧ Par k g (g (g m).hm).co ∧
        (pl k g m).χ (g m).hm ≠ decide (i % 2 = 1) ∧ loc (g m).hm = nb G g loc (tg k g i l) ∧
        (rank k g (g (g m).hm).co).testBit j = (rank k g (g (g l).hm).co).testBit j := by
      intro j hj
      let b := ((rank k g (g (g l).hm).co).testBit j).toNat
      have hb : b ≤ 1 := Bool.toNat_le _
      have hbt : decide (b = 1) = (rank k g (g (g l).hm).co).testBit j := by
        show decide (((rank k g (g (g l).hm).co).testBit j).toNat = 1) = _
        cases (rank k g (g (g l).hm).co).testBit j <;> rfl
      have hq : 4 * j + 2 * b + d < 4 * nS k g := by omega
      have a1 : (4 * j + 2 * b + d) / 4 = j := by omega
      have a2 : (4 * j + 2 * b + d) / 2 % 2 = b := by omega
      obtain ⟨m, hm, hs, hy⟩ := (Dr_iff I hall hq hw).1 (h _ hq (by omega) (by omega) (by
        unfold Mt; rw [a1, a2, hbt]))
      refine ⟨m, hm, hs.1, hs.2.1, hs.2.2.1, hy, ?_⟩
      have := hs.2.2.2.2
      unfold Mt at this
      rw [a1, a2, hbt] at this; exact this
    obtain ⟨m, hm, m1, m2, m3, m4, -⟩ := key 0 (by omega)
    have hK := mem_KK.1 (home I hall hm)
    have hrk : rank k g (g (g m).hm).co = rank k g (g (g l).hm).co := by
      refine Nat.eq_of_testBit_eq fun j => ?_
      by_cases hj : j < nS k g
      · obtain ⟨m', hm', -, -, -, m4', m5'⟩ := key j hj
        have hK' := mem_KK.1 (home I hall hm')
        have := I.inj _ hK.1 _ hK'.1 hK.2.1 hK'.2.1 (m4.trans m4'.symm)
        rw [this]; exact m5'
      · have hp : 2 ^ nS k g ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) (by omega)
        rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le ((rank_lt (m2.1.mem I)).trans hJ) hp),
          Nat.testBit_lt_two_pow (lt_of_lt_of_le ((rank_lt hact).trans hJ) hp)]
    have hcc := rank_inj (m2.1.mem I) hact hrk
    refine ⟨(g m).hm, hK.1, hK.2.1, hcc.trans hco.symm, m4, ?_⟩
    have : pl k g l = pl k g m := by unfold pl; rw [hcc]
    rw [this]; exact m3
  · rintro ⟨z, hz, hzn, hzc, hzl, hzx⟩
    obtain ⟨o1, o2⟩ := own_spec I hz hzn
    have hcc : (g (g (own k g z)).hm).co = (g (g l).hm).co := by rw [o2, hzc, hco]
    have hpl : pl k g (own k g z) = pl k g l := by unfold pl; rw [hcc]
    have key : ∀ d < 2, (pl k g l).δ z = decide (d = 1) → AccB G k g loc x i d (5 + 8 * nS k g) l := by
      intro d hd hdz q hq _ hqd hM
      refine (Dr_iff I hall hq hw).2 ⟨own k g z, o1, ⟨?_, ?_, ?_, ?_, ?_⟩, by rw [o2]; exact hzl⟩
      · rw [o2]
      · rw [hcc]; exact hw.2.1
      · rw [hpl, o2]; exact hzx
      · rw [hpl, o2, hdz, hqd]
      · unfold Mt at hM ⊢; rw [hcc]; exact hM
    cases hd : (pl k g l).δ z
    · exact Or.inl (key 0 (by omega) (by rw [hd]; rfl))
    · exact Or.inr (key 1 (by omega) (by rw [hd]; rfl))

/-- **What the eight parts find out**: exactly the nodes whose next port leads into their own
component. -/
theorem eight (I : Inv G k pos g loc) (hall : ∀ i < k, (g i).kn = true) {x : ℕ → Bool}
    (hx : XOk G k g loc x) (hloop : ∀ v (q : Fin D), q.val < G.degree v → G.nbr v q ≠ v)
    {v : ℕ} (hv : v < k) (hvn : (g v).nm = true) (hvd : (g v).dn = false)
    (hvx : x (own k g v) = false) (hact : Act k g (g v).co) :
    (∃ i < 8, ∃ s < k, Wk k g x i s ∧ tg k g i s = v ∧ Res G k g loc x i s) ↔
      ∃ z < k, (g z).nm = true ∧ (g z).co = (g v).co ∧ PE G (loc v) (g v).ptr (loc z) := by
  constructor
  · rintro ⟨i, -, s, hs, hw, rfl, hr⟩
    obtain ⟨z, hz, hzn, hzc, hzl, -⟩ := (Res_iff I hall hx hs hw).1 hr
    exact ⟨z, hz, hzn, hzc, by rw [hzl]; exact (hw.facts I hall hx hs).2.2.2⟩
  · rintro ⟨z, hz, hzn, hzc, hP⟩
    have hne : v ≠ z := by
      rintro rfl
      obtain ⟨a, b, c⟩ := hP
      exact hloop _ _ b c
    have hpar : Par k g (g v).co := ⟨hact, plan_ex I hv hvn hz hzn hzc hne⟩
    have P := plan_spec hpar
    obtain ⟨r, hr, s, hs, hχ, hh⟩ := P.srv v (mem_KK.2 ⟨hv, hvn, rfl⟩) (!(plan k g (g v).co).χ z)
    obtain ⟨s1, s2, s3⟩ := mem_KK.1 hs
    obtain ⟨o1, o2⟩ := own_spec I s1 s2
    let c := (!(plan k g (g v).co).χ z).toNat
    have hc : c ≤ 1 := Bool.toNat_le _
    have hct : decide (c = 1) = !(plan k g (g v).co).χ z := by
      show decide ((!(plan k g (g v).co).χ z).toNat = 1) = _
      cases (plan k g (g v).co).χ z <;> rfl
    have i1 : (2 * r + c) / 2 = r := by omega
    have i2 : (2 * r + c) % 2 = c := by omega
    have hpl : pl k g (own k g s) = plan k g (g v).co := by unfold pl; rw [o2, s3]
    have htg : tg k g (2 * r + c) (own k g s) = v := by unfold tg; rw [hpl, i1, o2]; exact hh
    have hw : Wk k g x (2 * r + c) (own k g s) := by
      refine ⟨by rw [o2], by rw [o2, s3]; exact hpar, ?_, by rw [htg]; exact hvd,
        by rw [htg]; exact hvx⟩
      rw [hpl, o2, i2, hct]; exact hχ
    refine ⟨2 * r + c, by omega, own k g s, o1, hw, htg, (Res_iff I hall hx o1 hw).2
      ⟨z, hz, hzn, by rw [htg]; exact hzc, ?_, ?_⟩⟩
    · rw [htg]
      obtain ⟨a, b, c⟩ := hP
      unfold nb; rw [dite_eq_left a]; exact c.symm
    · rw [hpl, i2, hct]; cases (plan k g (g v).co).χ z <;> simp

end scan

/-! ## The rounds of a scan -/

theorem cntN_congr {n k : ℕ} {pos pos' : ℕ → Fin n} (h : ∀ l < k, pos l = pos' l) {l : ℕ}
    (hl : l < k) : cntN k pos l = cntN k pos' l := by
  unfold cntN
  congr 1
  refine Finset.filter_congr fun m hm => ?_
  rw [h m (by simpa using hm), h l hl]

namespace GW
variable {n D k : ℕ} (R : GW n D k)

/-- The state before round `p` of part `i` of a scan. -/
structure SS (g : ℕ → Core) (loc : ℕ → Fin n) (x : ℕ → Bool) (t i p : ℕ) : Prop where
  core : cores (R.f t) = g
  ex : (fun l => (R.f t l).sc.ex) = x
  st : ∀ l < k, (R.f t l).s = 3 ∧ (R.f t l).sc.i = i ∧ (R.f t l).sc.p = p
  plc : ∀ l < k, R.pos t l = PosS R.G k g loc x i p l
  ret : ∀ l < k, Wk k g x i l → 3 ≤ p → p ≤ 3 + 8 * nS k g →
    PE R.G (nb R.G g loc (tg k g i l)) (R.f t l).ret (loc (tg k g i l))
  cnt : ∀ l < k, 1 ≤ p → (R.f t l).cnt = cntN k (PosS R.G k g loc x i (p - 1)) l
  a0 : ∀ l < k, 1 ≤ p → ((R.f t l).sc.a0 = true ↔ AccB R.G k g loc x i 0 p l)
  a1 : ∀ l < k, 1 ≤ p → ((R.f t l).sc.a1 = true ↔ AccB R.G k g loc x i 1 p l)
  ok : ∀ l < k, (R.f t l).sc.ok = true ↔
    ∃ i' < i, ∃ s < k, Wk k g x i' s ∧ tg k g i' s = l ∧ Res R.G k g loc x i' s

theorem scan_move {pos : ℕ → Fin n} {G : PortGraph (Fin n) D} {f : ℕ → Reg} {g : ℕ → Core}
    {loc : ℕ → Fin n} {x : ℕ → Bool} (I : Inv G k pos g loc)
    (hall : ∀ i < k, (g i).kn = true) (hx : XOk G k g loc x) (hc : cores f = g)
    (he : (fun l => (f l).sc.ex) = x) {i p l : ℕ} (hl : l < k) (hi : (f l).sc.i = i)
    (hp : (f l).sc.p = p) (hp5 : p ≤ 5 + 8 * nS k g)
    (hret : Wk k g x i l → p = 3 + 8 * nS k g →
      PE G (nb G g loc (tg k g i l)) (f l).ret (loc (tg k g i l))) :
    stepTo G (PosS G k g loc x i p l) (scM D k f l) = PosS G k g loc x i (p + 1) l := by
  unfold scM
  simp only [hc, he, hi, hp]
  by_cases hw : Wk k g x i l
  · obtain ⟨w1, w2, -, w4⟩ := hw.facts I hall hx hl
    unfold PosS
    simp only [ite_eq_left hw]
    rcases Nat.lt_or_ge p 3 with h3 | h3
    · interval_cases p
      · simp only [ite_true, Nat.zero_add, Nat.one_ne_zero, ite_false]
        exact go_step I w1
      · simp only [ite_true, Nat.one_ne_zero, ite_false, Nat.reduceAdd, Nat.reduceEqDiff]
        exact go_step I w2
      · simp only [ite_true, ite_false, Nat.reduceAdd, Nat.reduceEqDiff, OfNat.ofNat_ne_zero,
          OfNat.ofNat_ne_one, show 3 ≤ 3 + 8 * nS k g by omega]
        exact step_lvN w4
    · simp only [show ¬ p = 0 by omega, show ¬ p = 1 by omega, show ¬ p = 2 by omega,
        show ¬ p + 1 = 0 by omega, show ¬ p + 1 = 1 by omega, show ¬ p + 1 = 2 by omega, ite_false]
      rcases Nat.lt_or_ge p (3 + 8 * nS k g) with h4 | h4
      · simp only [show ¬ p = 3 + 8 * nS k g by omega, show ¬ p = 4 + 8 * nS k g by omega,
          show ¬ p = 5 + 8 * nS k g by omega, show p ≤ 3 + 8 * nS k g by omega,
          show p + 1 ≤ 3 + 8 * nS k g by omega, ite_true, ite_false]
        rfl
      · obtain h | h | h : p = 3 + 8 * nS k g ∨ p = 4 + 8 * nS k g ∨ p = 5 + 8 * nS k g := by omega
        · simp only [show p ≤ 3 + 8 * nS k g by omega, show p + 1 = 4 + 8 * nS k g by omega,
            show ¬ 4 + 8 * nS k g ≤ 3 + 8 * nS k g by omega, ite_true, ite_false, ite_eq_left h]
          exact step_lvN (hret hw h)
        · simp only [show ¬ p ≤ 3 + 8 * nS k g by omega, show p + 1 = 5 + 8 * nS k g by omega,
            show ¬ 5 + 8 * nS k g ≤ 3 + 8 * nS k g by omega,
            show ¬ 5 + 8 * nS k g = 4 + 8 * nS k g by omega,
            show ¬ p = 3 + 8 * nS k g by omega, ite_true, ite_false, ite_eq_left h]
          exact go_step I (or_symm w2)
        · simp only [show ¬ p ≤ 3 + 8 * nS k g by omega, show ¬ p + 1 ≤ 3 + 8 * nS k g by omega,
            show ¬ p + 1 = 4 + 8 * nS k g by omega, show ¬ p + 1 = 5 + 8 * nS k g by omega,
            show ¬ p = 3 + 8 * nS k g by omega, show ¬ p = 4 + 8 * nS k g by omega,
            ite_false, ite_eq_left h]
          exact go_step I (or_symm w1)
  · unfold PosS
    simp only [ite_eq_right hw]
    by_cases hs : 3 ≤ p ∧ p < 3 + 8 * nS k g ∧ Sp k g i ((p - 3) / 2) l
    · obtain ⟨h1, h2, h3⟩ := hs
      have hA := (h3.facts I hall hl).1
      rw [ite_eq_left (show 3 ≤ p ∧ p < 3 + 8 * nS k g ∧ Sp k g i ((p - 3) / 2) l from
        ⟨h1, h2, h3⟩)]
      by_cases h0 : (p - 3) % 2 = 0
      · rw [ite_eq_left h0, ite_eq_right (by omega), ite_eq_left ⟨by omega, by omega, by omega, by
          rw [show (p + 1 - 3) / 2 = (p - 3) / 2 by omega]; exact h3⟩]
        exact go_step I (Or.inr hA)
      · rw [ite_eq_right h0, ite_eq_left ⟨h1, h2, by omega, h3⟩, ite_eq_right (by omega)]
        exact go_step I (Or.inr (E_symm hA))
    · rw [ite_eq_right hs, ite_eq_right (fun h => hs ⟨h.1, h.2.1, h.2.2.2⟩)]
      have : ¬ (3 ≤ p + 1 ∧ p + 1 < 3 + 8 * nS k g ∧ (p + 1 - 3) % 2 = 1 ∧
          Sp k g i ((p + 1 - 3) / 2) l) := by
        rintro ⟨h1, h2, h3, h4⟩
        rw [show (p + 1 - 3) / 2 = (p - 3) / 2 by omega] at h4
        exact hs ⟨by omega, by omega, h4⟩
      rw [ite_eq_right this]; rfl

theorem accN_iff {G : PortGraph (Fin n) D} {g : ℕ → Core} {loc : ℕ → Fin n} {x : ℕ → Bool}
    {i p l d c y : ℕ} {a : Bool}
    (ha : 1 ≤ p → (a = true ↔ AccB G k g loc x i d p l))
    (hc : 1 ≤ p → c = cntN k (PosS G k g loc x i (p - 1)) l)
    (hy : y = cntN k (PosS G k g loc x i p) l) :
    accN k g d p l a (decide (y < c)) = true ↔ AccB G k g loc x i d (p + 1) l := by
  unfold accN
  split_ifs with h1 h2
  · simp only [true_iff]
    intro q _ h; omega
  · obtain ⟨h2, h3, h4, h5⟩ := h2
    obtain ⟨q, hq⟩ : ∃ q, p = 4 + 2 * q := ⟨(p - 4) / 2, by omega⟩
    have hq' : (p - 3) / 2 = q := by omega
    rw [hq'] at h4 h5
    have hdr : y < c ↔ Dr G k g loc x i q l := by
      rw [hy, hc (by omega)]
      unfold Dr
      rw [hq, show 4 + 2 * q - 1 = 3 + 2 * q by omega]
    rw [Bool.and_eq_true, decide_eq_true_iff, ha (by omega), hdr]
    constructor
    · rintro ⟨a1, a2⟩ q' b1 b2 b3 b4
      by_cases e : q' = q
      · rw [e]; exact a2
      · exact a1 q' b1 (by omega) b3 b4
    · intro H
      exact ⟨fun q' b1 b2 b3 b4 => H q' b1 (by omega) b3 b4, H q (by omega) (by omega) h4 h5⟩
  · rw [ha (by omega)]
    constructor
    · intro H q b1 b2 b3 b4
      by_cases e : p = 4 + 2 * q
      · exfalso
        have hq' : (p - 3) / 2 = q := by omega
        exact h2 ⟨by omega, by omega, by rw [hq']; exact b3, by rw [hq']; exact b4⟩
      · exact H q b1 (by omega) b3 b4
    · intro H q b1 b2 b3 b4
      exact H q b1 (by omega) b3 b4

variable {R}
variable {g : ℕ → Core} {loc : ℕ → Fin n} {x : ℕ → Bool} {pos0 : ℕ → Fin n}

theorem round3 {t l : ℕ} (hl : l < k) (hs : (R.f t l).s = 3) :
    R.f (t + 1) l = scR D k (R.f t) l (R.G.rev (R.pos t l)) (cntN k (R.pos t) l) ∧
      R.pos (t + 1) l = stepTo R.G (R.pos t l) (scM D k (R.f t) l) := by
  obtain ⟨h1, h2⟩ := R.hstep t l hl
  rw [h1, h2, ctl, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left hs]
  exact ⟨rfl, rfl⟩

/-- What one round of a scan does to the registers and the places. -/
theorem SS.common {t i p : ℕ} (S : R.SS g loc x t i p) (I : Inv R.G k pos0 g loc)
    (hall : ∀ i < k, (g i).kn = true) (hx : XOk R.G k g loc x) (hp5 : p ≤ 5 + 8 * nS k g) :
    cores (R.f (t + 1)) = g ∧ (fun l => (R.f (t + 1) l).sc.ex) = x ∧
      (∀ l < k, R.pos (t + 1) l = PosS R.G k g loc x i (p + 1) l) ∧
      (∀ l < k, R.f (t + 1) l =
        scR D k (R.f t) l (R.G.rev (R.pos t l)) (cntN k (R.pos t) l)) ∧
      (∀ l < k, ((R.f (t + 1) l).sc.a0 = true ↔ AccB R.G k g loc x i 0 (p + 1) l) ∧
        ((R.f (t + 1) l).sc.a1 = true ↔ AccB R.G k g loc x i 1 (p + 1) l)) := by
  have hr := fun l (hl : l < k) => R.round3 hl (S.st l hl).1
  have hcnt : ∀ l < k, cntN k (R.pos t) l = cntN k (PosS R.G k g loc x i p) l :=
    fun l hl => cntN_congr S.plc hl
  refine ⟨?_, ?_, ?_, fun l hl => (hr l hl).1, ?_⟩
  · funext l
    rw [← S.core]
    unfold cores
    by_cases hl : l < k
    · rw [(hr l hl).1]; rfl
    · rw [R.hjunk _ l (by omega), R.hjunk _ l (by omega)]
  · funext l
    rw [← S.ex]
    by_cases hl : l < k
    · show (R.f (t + 1) l).sc.ex = _
      rw [(hr l hl).1]; rfl
    · show (R.f (t + 1) l).sc.ex = (R.f t l).sc.ex
      rw [R.hjunk _ l (by omega), R.hjunk _ l (by omega)]
  · intro l hl
    obtain ⟨-, s2, s3⟩ := S.st l hl
    rw [(hr l hl).2, S.plc l hl]
    exact scan_move I hall hx S.core S.ex hl s2 s3 hp5
      (fun hw h => S.ret l hl hw (by omega) (by omega))
  · intro l hl
    obtain ⟨-, s2, s3⟩ := S.st l hl
    rw [(hr l hl).1]
    constructor
    · show accN k (cores (R.f t)) 0 (R.f t l).sc.p l _ _ = true ↔ _
      rw [S.core, s3]
      exact accN_iff (S.a0 l hl) (S.cnt l hl) (hcnt l hl)
    · show accN k (cores (R.f t)) 1 (R.f t l).sc.p l _ _ = true ↔ _
      rw [S.core, s3]
      exact accN_iff (S.a1 l hl) (S.cnt l hl) (hcnt l hl)

theorem SS.next {t i p : ℕ} (S : R.SS g loc x t i p) (I : Inv R.G k pos0 g loc)
    (hall : ∀ i < k, (g i).kn = true) (hx : XOk R.G k g loc x) (hp5 : p < 5 + 8 * nS k g) :
    R.SS g loc x (t + 1) i (p + 1) := by
  obtain ⟨c1, c2, c3, c4, c5⟩ := S.common I hall hx hp5.le
  have hne : p ≠ 5 + 8 * nS k g := by omega
  refine ⟨c1, c2, fun l hl => ?_, c3, fun l hl hw h3 h4 => ?_, fun l hl _ => ?_,
    fun l hl _ => (c5 l hl).1, fun l hl _ => (c5 l hl).2, fun l hl => ?_⟩
  · obtain ⟨-, s2, s3⟩ := S.st l hl
    rw [c4 l hl]
    unfold scR
    have := nS_le k g
    simp only [S.core, s2, s3, hne, false_and, ite_false, true_and]
    omega
  · obtain ⟨-, s2, s3⟩ := S.st l hl
    rw [c4 l hl]
    unfold scR
    simp only [S.core, s2, s3]
    by_cases h2 : p = 2
    · obtain ⟨q1, q2, q3⟩ := (hw.facts I hall hx hl).2.2.2
      have hpos : R.pos t l = loc (tg k g i l) := by
        rw [S.plc l hl, h2]; unfold PosS; rw [ite_eq_left hw]; simp
      rw [dite_eq_left ⟨h2, q1⟩, hpos, ← q3]
      exact ⟨Fin.is_lt _, R.G.rev_valid _ _ q2, R.G.rev_spec _ _ q2⟩
    · rw [dite_eq_right (fun h => h2 h.1)]
      exact S.ret l hl hw (by omega) (by omega)
  · rw [c4 l hl]
    show cntN k (R.pos t) l = _
    rw [Nat.add_sub_cancel]; exact cntN_congr S.plc hl
  · obtain ⟨-, s2, s3⟩ := S.st l hl
    rw [c4 l hl]
    unfold scR
    simp only [S.core, s2, s3, hne, ite_false]
    exact S.ok l hl

/-- The end of part `i`. -/
theorem SS.last {t i : ℕ} (hi7 : i ≤ 7) (S : R.SS g loc x t i (5 + 8 * nS k g)) (I : Inv R.G k pos0 g loc)
    (hall : ∀ i < k, (g i).kn = true) (hx : XOk R.G k g loc x) :
    cores (R.f (t + 1)) = g ∧ (fun l => (R.f (t + 1) l).sc.ex) = x ∧
      (∀ l < k, R.pos (t + 1) l = loc (g l).hm) ∧
      (∀ l < k, (R.f (t + 1) l).s = (if i = 7 then 4 else 3) ∧ (R.f (t + 1) l).sc.i = i + 1 ∧
        (R.f (t + 1) l).sc.p = 0) ∧
      ∀ l < k, (R.f (t + 1) l).sc.ok = true ↔
        ∃ i' < i + 1, ∃ s < k, Wk k g x i' s ∧ tg k g i' s = l ∧ Res R.G k g loc x i' s := by
  obtain ⟨c1, c2, c3, c4, -⟩ := S.common I hall hx le_rfl
  refine ⟨c1, c2, fun l hl => ?_, fun l hl => ?_, fun l hl => ?_⟩
  · rw [c3 l hl]
    unfold PosS
    split_ifs <;> first | rfl | omega
  · obtain ⟨-, s2, s3⟩ := S.st l hl
    rw [c4 l hl]
    unfold scR
    simp only [S.core, s2, s3, true_and, ite_true, and_true]
    omega
  · obtain ⟨-, s2, s3⟩ := S.st l hl
    have key : (∃ s < k, Wk k g x i s ∧ tg k g i s = l ∧
        ((R.f t s).sc.a0 = true ∨ (R.f t s).sc.a1 = true)) ↔
        ∃ s < k, Wk k g x i s ∧ tg k g i s = l ∧ Res R.G k g loc x i s := by
      refine exists_congr fun s => and_congr_right fun hs => and_congr_right fun _ =>
        and_congr_right fun _ => ?_
      exact or_congr (S.a0 s hs (by omega)) (S.a1 s hs (by omega))
    rw [c4 l hl]
    unfold scR
    simp only [S.core, S.ex, s2, s3, ite_true]
    rw [Bool.or_eq_true, decide_eq_true_iff, S.ok l hl, key]
    constructor
    · rintro (⟨i', h, h'⟩ | h)
      · exact ⟨i', by omega, h'⟩
      · exact ⟨i, by omega, h⟩
    · rintro ⟨i', h, h'⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 h with h | rfl
      · exact Or.inl ⟨i', h, h'⟩
      · exact Or.inr h'

theorem SS.restart {t i : ℕ} (hi : i < 7) (S : R.SS g loc x t i (5 + 8 * nS k g))
    (I : Inv R.G k pos0 g loc) (hall : ∀ i < k, (g i).kn = true) (hx : XOk R.G k g loc x) :
    R.SS g loc x (t + 1) (i + 1) 0 := by
  obtain ⟨c1, c2, c3, c4, c5⟩ := S.last hi.le I hall hx
  refine ⟨c1, c2, fun l hl => ?_, fun l hl => ?_, fun _ _ _ h => by omega, fun _ _ h => by omega,
    fun _ _ h => by omega, fun _ _ h => by omega, c5⟩
  · have := c4 l hl
    rwa [ite_eq_right (by omega)] at this
  · rw [c3 l hl]
    unfold PosS
    split_ifs <;> first | rfl | omega

/-- One whole part. -/
theorem SS.part {t i : ℕ} (S : R.SS g loc x t i 0) (I : Inv R.G k pos0 g loc)
    (hall : ∀ i < k, (g i).kn = true) (hx : XOk R.G k g loc x) :
    ∀ p ≤ 5 + 8 * nS k g, R.SS g loc x (t + p) i p := by
  intro p
  induction p with
  | zero => intro _; exact S
  | succ p ih => intro hp; exact (ih (by omega)).next I hall hx (by omega)

theorem SS.parts {t : ℕ} (S : R.SS g loc x t 0 0) (I : Inv R.G k pos0 g loc)
    (hall : ∀ i < k, (g i).kn = true) (hx : XOk R.G k g loc x) :
    ∀ i ≤ 7, R.SS g loc x (t + i * (6 + 8 * nS k g)) i 0 := by
  intro i
  induction i with
  | zero => intro _; rw [Nat.zero_mul]; exact S
  | succ i ih =>
    intro hi
    have := ((ih (by omega)).part I hall hx _ le_rfl).restart (by omega) I hall hx
    rw [show t + (i + 1) * (6 + 8 * nS k g) =
      t + i * (6 + 8 * nS k g) + (5 + 8 * nS k g) + 1 by ring]
    exact this

end GW

/-! ## The whole run -/

namespace GW
variable {n D k : ℕ} (R : GW n D k)

theorem sel_scan {pos : ℕ → Fin n} {g : ℕ → Core} {loc : ℕ → Fin n} (I : Inv R.G k pos g loc)
    (h : sel k g = .scan) :
    (∀ i < k, (g i).kn = true) ∧ NoCand k g ∧ (acts k g).Nonempty := by
  unfold sel at h
  split_ifs at h with h1 h2 h3
  push Not at h1
  refine ⟨fun i hi => by simpa using h1 i hi, fun v hv hvn ⟨u, hu, hun, huc, huE⟩ => ?_, ?_⟩
  · by_contra hf
    obtain ⟨i, hi, -, hih⟩ := I.occ v hv hvn
    exact h2 ⟨(i, v), ⟨hv, hvn, by simpa using hf, u, hu, hun, huc, huE⟩, hi, hih⟩
  · obtain ⟨v, hv, hvn, hE⟩ := h3
    exact ⟨_, Act.mem I ⟨v, hv, hvn, rfl, hE⟩⟩

/-- **One whole scan.** -/
theorem oneScan {t j : ℕ} (hs : R.Start t) (hsc : sel k (cores (R.f t)) = .scan)
    {loc : ℕ → Fin n} (B : BI R.G k (R.pos t) (cores (R.f t)) loc j) :
    ∃ L, L = 50 + 64 * nS k (cores (R.f t)) ∧ R.Start (t + L) ∧
      BI R.G k (R.pos (t + L)) (cores (R.f (t + L))) loc (j + 1) ∧
      Phi k (cores (R.f (t + L))) = Phi k (cores (R.f t)) := by
  obtain ⟨hall, hno, -⟩ := R.sel_scan B.inv hsc
  generalize hg : cores (R.f t) = g at *
  have I := B.inv
  have h1 : ∀ l < k, R.f (t + 1) l = ⟨g l, 3, cntN k (R.pos t) l, 0, false, false, false,
      ⟨0, 0, decide (R.G.degree (R.pos t l) ≤ (g (g l).hm).ptr), false, true, true⟩⟩ ∧
      R.pos (t + 1) l = R.pos t l := by
    intro l hl
    obtain ⟨a, b⟩ := R.hstep t l hl
    rw [a, b, ctl, ite_eq_left (hs l hl), ite_eq_left (by rw [hg]; exact hsc)]
    exact ⟨by rw [← hg]; rfl, rfl⟩
  have hhome : ∀ l < k, R.pos t l = loc (g l).hm := fun l hl => (I.kh l hl (hall l hl)).2.2.symm
  let x : ℕ → Bool := fun l => (R.f (t + 1) l).sc.ex
  have hx : XOk R.G k g loc x := by
    intro l hl
    show (R.f (t + 1) l).sc.ex = true ↔ _
    rw [(h1 l hl).1, ← hhome l hl]
    exact decide_eq_true_iff
  have S0 : R.SS g loc x (t + 1) 0 0 := by
    refine ⟨?_, rfl, fun l hl => ?_, fun l hl => ?_, fun _ _ _ h => by omega,
      fun _ _ h => by omega, fun _ _ h => by omega, fun _ _ h => by omega, fun l hl => ?_⟩
    · funext l
      by_cases hl : l < k
      · show (R.f (t + 1) l).c = _
        rw [(h1 l hl).1]
      · rw [← hg]; unfold cores
        rw [R.hjunk _ l (by omega), R.hjunk _ l (by omega)]
    · rw [(h1 l hl).1]; exact ⟨rfl, rfl, rfl⟩
    · rw [(h1 l hl).2, hhome l hl]
      unfold PosS
      split_ifs <;> first | rfl | omega
    · rw [(h1 l hl).1]
      refine ⟨fun h => (by cases h), fun ⟨i, hi, _⟩ => by omega⟩
  obtain ⟨c1, c2, c3, c4, c5⟩ :=
    ((S0.parts I hall hx 7 le_rfl).part I hall hx _ le_rfl).last le_rfl I hall hx
  generalize ht : t + 1 + 7 * (6 + 8 * nS k g) + (5 + 8 * nS k g) + 1 = t1 at c1 c2 c3 c4 c5
  let ex' : ℕ → Bool := fun v => x (own k g v)
  let ok' : ℕ → Bool := fun v => (R.f t1 v).sc.ok
  have h2 : ∀ l < k, R.f (t1 + 1) l =
      ⟨scanC D k ex' ok' g l, 0, 0, 0, false, false, false, Sc.zero⟩ ∧
      R.pos (t1 + 1) l = R.pos t1 l := by
    intro l hl
    obtain ⟨a, b⟩ := R.hstep t1 l hl
    have hs4 : (R.f t1 l).s = 4 := (c4 l hl).1
    have he : ∀ v, (R.f t1 v).sc.ex = x v := fun v => congrFun c2 v
    rw [a, b, ctl, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_left hs4, c1]
    refine ⟨?_, rfl⟩
    simp only [he]; rfl
  have F : Found R.G k g loc ex' ok' := by
    refine ⟨fun v hv hvn => ?_, fun v hv hvn hvd hvx hact => ?_⟩
    · obtain ⟨o1, o2⟩ := own_spec I hv hvn
      have := hx _ o1
      rwa [o2] at this
    · exact (c5 v hv).trans (eight I hall hx R.hloop hv hvn hvd hvx hact)
  have hC : ∀ l < k, cores (R.f (t1 + 1)) l = scanC D k ex' ok' g l := fun l hl => by
    unfold cores; rw [(h2 l hl).1]
  have hP : ∀ l < k, R.pos (t1 + 1) l = R.pos t l := fun l hl => by
    rw [(h2 l hl).2, c3 l hl, hhome l hl]
  have B' : BI R.G k (R.pos t) (scanC D k ex' ok' g) loc (j + 1) :=
    ⟨F.inv I, F.fl B.fl, F.hist I R.hkn R.hconn hall hno B.hi, fun ⟨i, hi, h⟩ => by
      rw [(scanC_fields ex' ok' g i).2.2.2.1, hall i hi] at h; cases h⟩
  refine ⟨50 + 64 * nS k g, rfl, ?_⟩
  rw [show t + (50 + 64 * nS k g) = t1 + 1 by omega]
  refine ⟨fun l hl => by rw [(h2 l hl).1], B'.congr hC hP, ?_⟩
  rw [Phi_congr (g := scanC D k ex' ok' g) hC]
  refine Finset.sum_congr rfl fun v _ => ?_
  unfold wt
  rw [(scanC_fields ex' ok' g v).2.1, (scanC_fields ex' ok' g v).2.2.2.2]

theorem inv0 : BI R.G k (R.pos 0) (cores (R.f 0)) (fun _ => R.pos 0 0) 0 := by
  have h : ∀ l, cores (R.f 0) l = Core.zero := by
    intro l; unfold cores
    by_cases hl : l < k
    · rw [R.h0 l hl]; rfl
    · rw [R.hjunk 0 l (by omega)]; rfl
  refine ⟨?_, ?_, HI.zero _ _ _, fun _ => rfl⟩
  · constructor <;> simp [h, Core.zero]
  · intro w _ hn; simp [h, Core.zero] at hn

/-- The rounds that `j` scans may take. -/
def TS (k j : ℕ) : ℕ := ∑ i ∈ Finset.range j, 114 * Nat.size (4 * k / (i + 1))

theorem TS_le {k j : ℕ} (hj : j ≤ 4 * k) : TS k j ≤ 912 * k := by
  have h1 : TS k j ≤ TS k (4 * k) := Finset.sum_le_sum_of_subset
    (Finset.range_subset_range.2 hj)
  have h2 := size_sum (4 * k)
  have h3 : TS k (4 * k) = 114 * ∑ i ∈ Finset.range (4 * k), Nat.size (4 * k / (i + 1)) := by
    unfold TS; rw [Finset.mul_sum]
  omega

/-- The state between two steps of the program, with the time it took to come there. -/
def At (t j : ℕ) : Prop := R.Start t ∧ (∃ loc, BI R.G k (R.pos t) (cores (R.f t)) loc j) ∧
  j ≤ 4 * k ∧ t ≤ 3 * Phi k (cores (R.f t)) + TS k j

/-- One step: a test or a scan. -/
theorem At.step {t j : ℕ} (A : R.At t j) (hni : sel k (cores (R.f t)) ≠ .idle) :
    ∃ t' j', R.At t' j' ∧ Phi k (cores (R.f t)) + j < Phi k (cores (R.f t')) + j' := by
  obtain ⟨hs, ⟨loc, B⟩, hj, ht⟩ := A
  by_cases hsc : sel k (cores (R.f t)) = .scan
  · obtain ⟨L, hL, a1, a2, a3⟩ := R.oneScan hs hsc B
    obtain ⟨-, hno, hne⟩ := R.sel_scan B.inv hsc
    have hm := acts_mul hno B.hi
    have hc : 1 ≤ (acts k (cores (R.f t))).card := Finset.card_pos.2 hne
    have hJ : nS k (cores (R.f t)) ≤ Nat.size (4 * k / (j + 1)) :=
      Nat.size_le_size ((Nat.le_div_iff_mul_le (Nat.succ_pos j)).2 hm)
    have hJ1 : 1 ≤ nS k (cores (R.f t)) := Nat.size_pos.2 hc
    have hTS : TS k (j + 1) = TS k j + 114 * Nat.size (4 * k / (j + 1)) := Finset.sum_range_succ _ _
    have hj1 : 1 * (j + 1) ≤ (acts k (cores (R.f t))).card * (j + 1) := Nat.mul_le_mul_right _ hc
    refine ⟨t + L, j + 1, ⟨a1, ⟨loc, a2⟩, by omega, ?_⟩, ?_⟩
    · rw [a3, hTS]; omega
    · rw [a3]; omega
  · obtain ⟨a1, a2, a3 | a3⟩ := R.oneTest hs hsc B
    · exact absurd a3.1 hni
    · exact ⟨t + 3, j, ⟨a1, a2, hj, by omega⟩, by omega⟩

theorem idle_exists : ∃ t ≤ 918 * k, R.Start t ∧ sel k (cores (R.f t)) = .idle ∧
    ∃ loc j, BI R.G k (R.pos t) (cores (R.f t)) loc j := by
  have key : ∀ m t j, R.At t j → 6 * k ≤ Phi k (cores (R.f t)) + j + m →
      ∃ t' j', R.At t' j' ∧ sel k (cores (R.f t')) = .idle := by
    intro m
    induction m with
    | zero =>
      intro t j A h
      by_contra hcon
      push Not at hcon
      obtain ⟨t', j', A', h'⟩ := A.step R (hcon t j A)
      have := Phi_le k (cores (R.f t'))
      have := A'.2.2.1
      omega
    | succ m ih =>
      intro t j A h
      by_cases hi : sel k (cores (R.f t)) = .idle
      · exact ⟨t, j, A, hi⟩
      · obtain ⟨t', j', A', h'⟩ := A.step R hi
        exact ih t' j' A' (by omega)
  obtain ⟨t, j, ⟨a1, ⟨loc, a2⟩, a3, a4⟩, h⟩ := key (6 * k) 0 0
    ⟨fun l hl => by rw [R.h0 l hl]; rfl, ⟨_, R.inv0⟩, Nat.zero_le _, Nat.zero_le _⟩ (by omega)
  have h1 := Phi_le k (cores (R.f t))
  have h2 := TS_le a3
  exact ⟨t, by omega, a1, h, loc, j, a2⟩

/-- **The run is dispersed after `918 k` rounds and nobody moves any more.** -/
theorem disperses : ∃ r ≤ 918 * k, (∀ i < k, ∀ j < k, i ≠ j → R.pos r i ≠ R.pos r j) ∧
    ∀ t, r ≤ t → ∀ i < k, R.pos t i = R.pos r i := by
  obtain ⟨r, hr, hs, hidle, loc, j, B⟩ := R.idle_exists
  have hstay : ∀ m, R.Start (r + 3 * m) ∧ (∃ loc, BI R.G k (R.pos (r + 3 * m))
      (cores (R.f (r + 3 * m))) loc j) ∧ cores (R.f (r + 3 * m)) = cores (R.f r) ∧
      ∀ l < k, R.pos (r + 3 * m) l = R.pos r l := by
    intro m
    induction m with
    | zero => exact ⟨hs, ⟨loc, B⟩, rfl, fun _ _ => rfl⟩
    | succ m ih =>
      obtain ⟨a1, ⟨loc', a2⟩, a3, a4⟩ := ih
      obtain ⟨b1, b2, b3⟩ := R.oneTest a1 (by rw [a3, hidle]; exact fun h => by cases h) a2
      have hC : ∀ l < k, cores (R.f (r + 3 * m + 3)) l = cores (R.f (r + 3 * m)) l := by
        obtain ⟨T, hcore⟩ := R.two_rounds a1 (by rw [a3, hidle]; exact fun h => by cases h)
        intro l hl
        unfold cores
        rw [(R.round2 hl (T l hl).2.2.1).1]
        show newC D k _ l = _
        unfold newC
        rw [hcore, a3, hidle]
        exact (congrFun a3 l).symm
      rcases b3 with h | h
      · refine ⟨b1, b2, ?_, fun l hl => (h.2 l hl).2.2.1.trans (a4 l hl)⟩
        rw [← a3]
        funext l
        by_cases hl : l < k
        · exact hC l hl
        · unfold cores
          rw [R.hjunk _ l (by omega), R.hjunk _ l (by omega)]
      · rw [Phi_congr hC] at h; exact absurd h (lt_irrefl _)
  refine ⟨r, hr, B.inv.dispersed hidle, fun t ht l hl => ?_⟩
  obtain ⟨m, i, hi, rfl⟩ : ∃ m i, i < 3 ∧ t = r + 3 * m + i :=
    ⟨(t - r) / 3, (t - r) % 3, Nat.mod_lt _ (by norm_num), by omega⟩
  obtain ⟨a1, ⟨loc', a2⟩, a3, a4⟩ := hstay m
  obtain ⟨-, -, b3⟩ := R.oneTest a1 (by rw [a3, hidle]; exact fun h => by cases h) a2
  rcases b3 with h | h
  · obtain ⟨q1, q2, -, -⟩ := h.2 l hl
    rw [← a4 l hl]
    interval_cases i
    · rfl
    · exact q1
    · exact q2
  · have h5 := (hstay (m + 1)).2.2.1
    rw [← a3] at h5
    change Phi k _ < Phi k (cores (R.f (r + 3 * (m + 1)))) at h
    rw [h5] at h
    exact absurd h (lt_irrefl _)

end GW

namespace GW
variable {n D k : ℕ} (R : GW n D k)

/-! ### The numbers in the registers are small -/

/-- Every number of the register is at most `B`. -/
def _root_.MobilityMatters.Survey.Dispersion.GlobalOneGroup.Reg.Bd (B : ℕ) (r : Reg) : Prop :=
  (r.c.hm ≤ B ∧ r.c.co ≤ B ∧ r.c.eu ≤ B ∧ r.c.ep ≤ B ∧ r.c.ez ≤ B ∧ r.c.er ≤ B ∧ r.c.ptr ≤ B) ∧
    r.s ≤ B ∧ r.cnt ≤ B ∧ r.ret ≤ B ∧ r.sc.i ≤ B ∧ r.sc.p ≤ B

theorem _root_.MobilityMatters.Survey.Dispersion.GlobalOneGroup.newC_bd {D k B : ℕ}
    {f : ℕ → Reg} (h : ∀ l, (f l).Bd B) (hB : k + D ≤ B) {l : ℕ} (hl : l < k) :
    (newC D k f l).hm ≤ B ∧ (newC D k f l).co ≤ B ∧ (newC D k f l).eu ≤ B ∧
      (newC D k f l).ep ≤ B ∧ (newC D k f l).ez ≤ B ∧ (newC D k f l).er ≤ B ∧
      (newC D k f l).ptr ≤ B := by
  have hg : ∀ l, (cores f l).hm ≤ B ∧ (cores f l).co ≤ B ∧ (cores f l).eu ≤ B ∧
      (cores f l).ep ≤ B ∧ (cores f l).ez ≤ B ∧ (cores f l).er ≤ B ∧ (cores f l).ptr ≤ B :=
    fun l => (h l).1
  unfold newC
  cases hsel : sel k (cores f) with
  | idle => exact hg l
  | scan => exact hg l
  | probe a =>
    have ha := (sel_probe hsel).1
    have := hg l
    simp only [probeC]
    split_ifs <;> (try simp only []) <;> refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
  | expl a w =>
    obtain ⟨-, hc, ha, -⟩ := sel_expl hsel
    have hw := hc.1
    have hgl := hg l
    have hgw := hg w
    have hret := (h a).2.2.2.1
    (try simp only [])
    split_ifs with h1 h2
    · have hz := hg h2.choose
      have hzc := hg (cores f h2.choose).hm
      simp only [mergeC]
      refine ⟨by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> split_ifs <;> omega
    · have hx : fresh k (cores f) ≤ B := by
        unfold fresh; split_ifs with hx
        · have := hx.choose_spec.1; omega
        · exact Nat.zero_le _
      have hr : l ≠ a → rearr k (cores f) a l ≤ B := by
        intro hla
        unfold rearr; split_ifs with hx
        · rcases hx.choose_spec.1 l hl hla with e | ⟨p, s, hs, -, -, h3 | h3⟩
          · rw [e]; omega
          · rw [← h3.2.2]; exact (hg s).2.2.2.2.1
          · rw [← h3.2.2]; exact (hg s).2.2.1
        · exact hgl.1
      have hhm : (if l = a then fresh k (cores f) else rearr k (cores f) a l) ≤ B := by
        split_ifs with e
        · exact hx
        · exact hr e
      simp only [fillC]
      split_ifs with e1 <;> (try simp only []) <;> refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        first | exact hhm | omega
    · simp only [doneC]
      split_ifs <;> exact hgl

theorem _root_.MobilityMatters.Survey.Dispersion.GlobalOneGroup.scanC_bd {D k B : ℕ}
    {ex ok : ℕ → Bool} {g : ℕ → Core} {l : ℕ} (hB : D ≤ B)
    (h : (g l).hm ≤ B ∧ (g l).co ≤ B ∧ (g l).eu ≤ B ∧ (g l).ep ≤ B ∧ (g l).ez ≤ B ∧ (g l).er ≤ B ∧
      (g l).ptr ≤ B) :
    (scanC D k ex ok g l).hm ≤ B ∧ (scanC D k ex ok g l).co ≤ B ∧ (scanC D k ex ok g l).eu ≤ B ∧
      (scanC D k ex ok g l).ep ≤ B ∧ (scanC D k ex ok g l).ez ≤ B ∧
      (scanC D k ex ok g l).er ≤ B ∧ (scanC D k ex ok g l).ptr ≤ B := by
  unfold scanC
  split_ifs
  · exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
      (Nat.min_le_right _ _).trans hB⟩
  · exact h
  · exact h

theorem reg_bd (t l : ℕ) : (R.f t l).Bd (8 * (k + D) + 8) := by
  have hz : Reg.zero.Bd (8 * (k + D) + 8) := by simp [Reg.Bd, Reg.zero, Core.zero, Sc.zero]
  induction t generalizing l with
  | zero =>
    by_cases hl : l < k
    · rw [R.h0 l hl]; exact hz
    · rw [R.hjunk 0 l (by omega)]; exact hz
  | succ t ih =>
    by_cases hl : l < k
    · rw [(R.hstep t l hl).1]
      have hcnt : cntN k (R.pos t) l ≤ k := by
        unfold cntN; exact (Finset.card_filter_le _ _).trans (by simp)
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ih l
      unfold ctl
      split_ifs with a1 a2 a3 a4 a5 a6
      · exact ⟨h1, by (try simp only []); omega, by (try simp only []); omega, Nat.zero_le _,
          Nat.zero_le _, Nat.zero_le _⟩
      · refine ⟨h1, by (try simp only []); omega, by (try simp only []); omega, ?_,
          Nat.zero_le _, Nat.zero_le _⟩
        (try simp only [])
        have := (R.G.rev (R.pos t l) ⟨a3.choose, a3.choose_spec.2.2⟩).isLt
        omega
      · exact ⟨h1, by (try simp only []); omega, by (try simp only []); omega, Nat.zero_le _,
          Nat.zero_le _, Nat.zero_le _⟩
      · exact ⟨h1, by (try simp only []); omega, h3, h4, h5, h6⟩
      · refine ⟨h1, ?_, by (try simp only [scR]); omega, ?_, ?_, ?_⟩
        · simp only [scR]; split_ifs <;> omega
        · simp only [scR]
          split_ifs with q
          · exact le_trans (Fin.is_lt _).le (by omega)
          · exact h4
        · simp only [scR]; split_ifs <;> omega
        · simp only [scR]; split_ifs <;> omega
      · exact ⟨scanC_bd (by omega) (ih l).1, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _,
          Nat.zero_le _, Nat.zero_le _⟩
      · exact ⟨newC_bd ih (by omega) hl, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _,
          Nat.zero_le _, Nat.zero_le _⟩
    · rw [R.hjunk _ l (by omega)]; exact hz

end GW

/-! ## The register as one number -/

/-- The register as one number. -/
def Reg.enc (r : Reg) : ℕ :=
  Nat.pair (Nat.pair (Nat.pair
    (Nat.pair (Nat.pair r.c.hm r.c.co) (Nat.pair r.c.eu r.c.ep))
    (Nat.pair (Nat.pair r.c.ez r.c.er) (Nat.pair r.c.ptr r.s)))
  (Nat.pair
    (Nat.pair (Nat.pair r.cnt r.ret) (Nat.pair r.c.kn.toNat r.c.nm.toNat))
    (Nat.pair (Nat.pair r.c.he.toNat r.c.dn.toNat)
      (Nat.pair r.out.toNat (Nat.pair r.lo.toNat r.hi.toNat)))))
  (Nat.pair (Nat.pair (Nat.pair r.sc.i r.sc.p) (Nat.pair r.sc.ex.toNat r.sc.ok.toNat))
    (Nat.pair (Nat.pair r.sc.a0.toNat r.sc.a1.toNat) (Nat.pair r.c.fl.toNat 0)))

/-- The register read off its number. -/
def Reg.dec (y : ℕ) : Reg :=
  let x := y.unpair.1
  let z := y.unpair.2
  let a := x.unpair.1
  let b := x.unpair.2
  ⟨⟨b.unpair.1.unpair.2.unpair.1 != 0, a.unpair.1.unpair.1.unpair.1,
      b.unpair.1.unpair.2.unpair.2 != 0, a.unpair.1.unpair.1.unpair.2,
      b.unpair.2.unpair.1.unpair.1 != 0, a.unpair.1.unpair.2.unpair.1,
      a.unpair.1.unpair.2.unpair.2, a.unpair.2.unpair.1.unpair.1, a.unpair.2.unpair.1.unpair.2,
      a.unpair.2.unpair.2.unpair.1, b.unpair.2.unpair.1.unpair.2 != 0,
      z.unpair.2.unpair.2.unpair.1 != 0⟩,
    a.unpair.2.unpair.2.unpair.2, b.unpair.1.unpair.1.unpair.1, b.unpair.1.unpair.1.unpair.2,
    b.unpair.2.unpair.2.unpair.1 != 0, b.unpair.2.unpair.2.unpair.2.unpair.1 != 0,
    b.unpair.2.unpair.2.unpair.2.unpair.2 != 0,
    ⟨z.unpair.1.unpair.1.unpair.1, z.unpair.1.unpair.1.unpair.2,
      z.unpair.1.unpair.2.unpair.1 != 0, z.unpair.1.unpair.2.unpair.2 != 0,
      z.unpair.2.unpair.1.unpair.1 != 0, z.unpair.2.unpair.1.unpair.2 != 0⟩⟩

theorem Reg.dec_enc (r : Reg) : Reg.dec r.enc = r := by
  obtain ⟨⟨kn, hm, nm, co, he, eu, ep, ez, er, ptr, dn, fl⟩, s, cnt, ret, out, lo, hi,
    ⟨i, p, ex, ok, a0, a1⟩⟩ := r
  have hb : ∀ b : Bool, (b.toNat != 0) = b := by decide
  simp only [Reg.enc, Reg.dec, Nat.unpair_pair, hb]

theorem pair_lt_pow {a b e : ℕ} (ha : a < 2 ^ e) (hb : b < 2 ^ e) : Nat.pair a b < 2 ^ (2 * e) := by
  refine lt_of_lt_of_le (Nat.pair_lt_max_add_one_sq a b) ?_
  have h : max a b + 1 ≤ 2 ^ e := Nat.succ_le_of_lt (max_lt ha hb)
  calc (max a b + 1) ^ 2 ≤ (2 ^ e) ^ 2 := Nat.pow_le_pow_left h 2
    _ = 2 ^ (2 * e) := by rw [← pow_mul, Nat.mul_comm]

theorem Reg.enc_lt {B e : ℕ} {r : Reg} (h : r.Bd B) (hB : B < 2 ^ e) (he : 1 ≤ e) :
    r.enc < 2 ^ (64 * e) := by
  obtain ⟨⟨h1, h2, h3, h4, h5, h6, h7⟩, h8, h9, h10, h11, h12⟩ := h
  have hb : ∀ b : Bool, b.toNat < 2 ^ e := fun b => by
    have : 2 ^ 1 ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) he
    have := b.toNat_lt
    omega
  have hup : ∀ {a : ℕ}, a < 2 ^ e → a < 2 ^ (2 * e) := fun h =>
    lt_of_lt_of_le h (Nat.pow_le_pow_right (by norm_num) (by omega))
  have q : ∀ {a}, a ≤ B → a < 2 ^ e := fun h => lt_of_le_of_lt h hB
  have L := pair_lt_pow (pair_lt_pow (pair_lt_pow (q h1) (q h2)) (pair_lt_pow (q h3) (q h4)))
    (pair_lt_pow (pair_lt_pow (q h5) (q h6)) (pair_lt_pow (q h7) (q h8)))
  have M1 := pair_lt_pow (pair_lt_pow (q h9) (q h10)) (pair_lt_pow (hb r.c.kn) (hb r.c.nm))
  have M3 : Nat.pair (Nat.pair r.c.he.toNat r.c.dn.toNat)
      (Nat.pair r.out.toNat (Nat.pair r.lo.toNat r.hi.toNat)) < 2 ^ (2 * (2 * (2 * e))) :=
    pair_lt_pow (lt_of_lt_of_le (pair_lt_pow (hb _) (hb _))
        (Nat.pow_le_pow_right (by norm_num) (by omega)))
      (pair_lt_pow (hup (hb _)) (pair_lt_pow (hb _) (hb _)))
  have M4 := pair_lt_pow (lt_of_lt_of_le M1
    (Nat.pow_le_pow_right (n := 2) (by norm_num) (show 2 * (2 * e) ≤ 2 * (2 * (2 * e)) by omega))) M3
  have M5 := pair_lt_pow (lt_of_lt_of_le L
    (Nat.pow_le_pow_right (n := 2) (by norm_num)
      (show 2 * (2 * (2 * e)) ≤ 2 * (2 * (2 * (2 * e))) by omega))) M4
  have h0 : 0 < 2 ^ e := Nat.two_pow_pos e
  have Z := pair_lt_pow (pair_lt_pow (pair_lt_pow (q h11) (q h12))
      (pair_lt_pow (hb r.sc.ex) (hb r.sc.ok)))
    (pair_lt_pow (pair_lt_pow (hb r.sc.a0) (hb r.sc.a1)) (pair_lt_pow (hb r.c.fl) h0))
  have := pair_lt_pow M5 (lt_of_lt_of_le Z
    (Nat.pow_le_pow_right (n := 2) (by norm_num)
      (show 2 * (2 * (2 * e)) ≤ 2 * (2 * (2 * (2 * (2 * e)))) by omega)))
  rw [show 64 * e = 2 * (2 * (2 * (2 * (2 * (2 * e))))) by ring]
  exact this

/-! ## The program -/

/-- The light of an agent of the program. -/
abbrev GM (D : ℕ) : Type := GraphAgentMem 1 D ℕ

/-- The public registers, read off the own light and the lights of all others by their labels. -/
noncomputable def pubf {D : ℕ} (own : GM D) (others : Multiset (GM D)) : ℕ → Reg := fun l =>
  if h : ∃ m ∈ own ::ₘ others, m.label = some l then Reg.dec h.choose.reg else Reg.zero

/-- The rule on the global view. -/
noncomputable def gRule (D : ℕ) (v : GraphUniformView (GM D) (Fin D) ℕ ℕ) :
    GM D × AgentAct (Fin D) :=
  let o := ctl D (Multiset.card v.others + 1) (pubf v.own v.others) (v.own.label.getD 0)
    v.degree v.arrival v.extra
  (⟨v.own.mem, v.own.label, o.1.enc⟩, o.2)

/-- **The uniform program of the global view.** -/
noncomputable def shiftProgram : GraphUniformProgram where
  states := 1
  hstates := le_rfl
  dataStates := 1
  hdata := le_rfl
  usesReg := true
  init := 0
  initLight := fun _ => (⟨⟨none, 0⟩, none, Reg.zero.enc⟩ : GM _)
  compute := fun D s v => (s, gRule D v)
  output := fun _ => ⟨fun _ _ => ⟨none, none, none, none⟩⟩

/-- The program run by a team of `k` agents. -/
noncomputable abbrev SP (k : ℕ) : GraphAgentProgram := shiftProgram.runProgram k

/-! ## The engine run -/

/-- The number of agents on the node of `i`. -/
def cntOf {n m : ℕ} (pos : Fin m → Fin n) (i : Fin m) : ℕ :=
  (Finset.univ.filter fun a => pos a = pos i).card

theorem others_eq {k : ℕ} {L : Type} (lt : Fin k → L) (i : Fin k)
    (inst : ∀ a : Fin k, Decidable (a = i)) :
    ((Finset.univ.val.map fun a => @ite _ (a = i) (inst a) none (some (lt a))).filterMap id) =
      ((Finset.univ.erase i).val.map lt) := by
  have : ∀ s : Multiset (Fin k),
      ((s.map fun a => @ite _ (a = i) (inst a) none (some (lt a))).filterMap id) =
        (s.filter (fun a => a ≠ i)).map lt := by
    intro s
    induction s using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      by_cases h : a = i
      · rw [Multiset.map_cons, ite_eq_left h, Multiset.filterMap_cons_none _ _ rfl, ih]
        simp [h]
      · rw [Multiset.map_cons, ite_eq_right h, Multiset.filterMap_cons_some id _ _ rfl, ih]
        simp [h]
  rw [this]
  congr 1
  rw [← Finset.filter_val]
  exact congrArg Finset.val (by ext; simp)

theorem gRule_congr {D : ℕ} {v v' : GraphUniformView (GM D) (Fin D) ℕ ℕ}
    (h1 : v.degree = v'.degree) (h2 : v.arrival = v'.arrival) (h3 : v.own = v'.own)
    (h4 : v.others = v'.others) (h5 : v.extra = v'.extra) : gRule D v = gRule D v' := by
  unfold gRule
  rw [h1, h2, h3, h4, h5]

theorem gRule_eq {D K : ℕ} (v : GraphUniformView (GM D) (Fin D) ℕ ℕ) {l : ℕ}
    (hK : Multiset.card v.others + 1 = K) (hl : v.own.label = some l) :
    gRule D v = (⟨v.own.mem, v.own.label,
      (ctl D K (pubf v.own v.others) l v.degree v.arrival v.extra).1.enc⟩,
      (ctl D K (pubf v.own v.others) l v.degree v.arrival v.extra).2) := by
  subst hK
  unfold gRule
  rw [hl]
  rfl

/-- What the rule answers to the agent `i` in the configuration `c`. -/
noncomputable def answer (w : GraphAgentInstance) (k : ℕ)
    (c : Common.Configuration (graphAgentSystemG true w (SP k)) (SP k).stateType)
    (i : Fin (SP k).agents) : GM w.D × AgentAct (Fin w.D) :=
  gRule w.D ⟨(c i).1.2.mem.entry, w.G.degree (c i).1.1, (maskG w.G).rev (c i).1.1,
    (c i).1.2, (Finset.univ.erase i).val.map (fun a => (c a).1.2), 0,
    cntOf (n := w.n) (fun a => (c a).1.1) i, none⟩

/-- One engine round of the program on the global synchronous step. -/
theorem engine_round (w : GraphAgentInstance) (k : ℕ)
    (c : Common.Configuration (graphAgentSystemG true w (SP k)) (SP k).stateType)
    (env : (graphAgentSystemG true w (SP k)).Adv) (i : Fin (SP k).agents) :
    (Common.step (graphAgentSystemG true w (SP k)) ((SP k).toAlgorithmG w true) Set.univ env c i).1 =
      (stepTo (maskG w.G) (c i).1.1 (answer w k c i).2,
        ({ (answer w k c i).1 with label := (c i).1.2.label } : GM w.D)) := by
  have hv : gRule w.D (collapseView ((graphAgentSystemG true w (SP k)).look env
      (fun j => (c j).1) i)) = answer w k c i := by
    have hO : (collapseView ((graphAgentSystemG true w (SP k)).look env
        (fun j => (c j).1) i)).others = (Finset.univ.erase i).val.map (fun a => (c a).1.2) :=
      others_eq (fun a => (c a).1.2) i _
    exact gRule_congr rfl rfl rfl hO rfl
  unfold Common.step
  simp only [Set.mem_univ, ite_true]
  refine Prod.ext ?_ ?_
  · dsimp only
    have : ∀ act : AgentAct (Fin w.D), (graphAgentSystemG true w (SP k)).move env
        (fun j => (c j).1) i act = stepTo (maskG w.G) (c i).1.1 act := by
      intro act; cases act <;> rfl
    refine (this _).trans ?_
    exact congrArg (stepTo (maskG w.G) _) (congrArg Prod.snd hv)
  · dsimp only
    exact (congrArg (fun x : GM w.D × AgentAct (Fin w.D) =>
      ({ x.1 with label := (c i).1.2.label } : GM w.D)) hv)

/-- The answer of the program to the agent `i`, read off the public registers. -/
noncomputable def out {n D k : ℕ} (G : PortGraph (Fin n) D) (pos : Fin k → Fin n)
    (lt : Fin k → GM D) (lab : Fin k → ℕ) (i : Fin k) : Reg × AgentAct (Fin D) :=
  ctl D k (pubf (lt i) ((Finset.univ.erase i).val.map lt)) (lab i) (G.degree (pos i))
    (G.rev (pos i)) (cntOf pos i)

/-- What the run of the abstract program needs to know of an engine run. -/
structure ERun (n D k : ℕ) where
  G : PortGraph (Fin n) D
  pos : ℕ → Fin k → Fin n
  lt : ℕ → Fin k → GM D
  lab : Fin k → ℕ
  hstep : ∀ t i, pos (t + 1) i = stepTo G (pos t i) (out G (pos t) (lt t) lab i).2 ∧
    (lt (t + 1) i).reg = (out G (pos t) (lt t) lab i).1.enc
  hlabel : ∀ t i, (lt t i).label = some (lab i)
  hlab : Function.Injective lab
  hlabk : ∀ i, lab i < k
  hlt0 : ∀ i, (lt 0 i).reg = Reg.zero.enc
  hk : 1 ≤ k
  hkn : k ≤ n
  hloop : ∀ v (q : Fin D), q.val < G.degree v → G.nbr v q ≠ v
  hconn : ∀ u v, Relation.ReflTransGen (PortAdj G) u v

namespace ERun
variable {n D k : ℕ} (R : ERun n D k)

theorem lab_surj {l : ℕ} (hl : l < k) : ∃ i, R.lab i = l := by
  have h : Function.Injective (fun i => (⟨R.lab i, R.hlabk i⟩ : Fin k)) := fun a b h =>
    R.hlab (by simpa using h)
  obtain ⟨i, hi⟩ := (Finite.injective_iff_surjective.1 h) ⟨l, hl⟩
  exact ⟨i, by simpa using hi⟩

/-- The agent with the label `l`. -/
noncomputable def idx (l : ℕ) : Fin k :=
  if h : ∃ i, R.lab i = l then h.choose else ⟨0, R.hk⟩

theorem idx_lab (i : Fin k) : R.idx (R.lab i) = i := by
  have h : ∃ j, R.lab j = R.lab i := ⟨i, rfl⟩
  unfold idx; rw [dite_eq_left h]; exact R.hlab h.choose_spec

theorem lab_idx {l : ℕ} (hl : l < k) : R.lab (R.idx l) = l := by
  obtain ⟨i, rfl⟩ := R.lab_surj hl; rw [R.idx_lab]

noncomputable def fL (t l : ℕ) : Reg := if l < k then Reg.dec (R.lt t (R.idx l)).reg else Reg.zero

theorem pub_eq (t : ℕ) (i : Fin k) :
    pubf (R.lt t i) ((Finset.univ.erase i).val.map (R.lt t)) = R.fL t := by
  have hmem : ∀ m, m ∈ R.lt t i ::ₘ (Finset.univ.erase i).val.map (R.lt t) ↔
      ∃ a, R.lt t a = m := by
    intro m
    simp only [Multiset.mem_cons, Multiset.mem_map, Finset.mem_val, Finset.mem_erase,
      Finset.mem_univ, and_true]
    constructor
    · rintro (h | ⟨a, -, h⟩)
      · exact ⟨i, h.symm⟩
      · exact ⟨a, h⟩
    · rintro ⟨a, h⟩
      by_cases e : a = i
      · exact Or.inl (by rw [← h, e])
      · exact Or.inr ⟨a, e, h⟩
  funext l
  unfold pubf fL
  by_cases hl : l < k
  · have hex : ∃ m ∈ R.lt t i ::ₘ (Finset.univ.erase i).val.map (R.lt t), m.label = some l :=
      ⟨R.lt t (R.idx l), (hmem _).2 ⟨_, rfl⟩, by rw [R.hlabel, R.lab_idx hl]⟩
    rw [dite_eq_left hex, ite_eq_left hl]
    obtain ⟨h1, h2⟩ := hex.choose_spec
    obtain ⟨a, ha⟩ := (hmem _).1 h1
    rw [← ha, R.hlabel] at h2
    have h3 : R.lab a = l := by simpa using h2
    rw [← ha, ← h3, R.idx_lab]
  · rw [ite_eq_right hl, dite_eq_right]
    rintro ⟨m, hm, h2⟩
    obtain ⟨a, rfl⟩ := (hmem _).1 hm
    rw [R.hlabel] at h2
    have h3 : R.lab a = l := by simpa using h2
    exact hl (h3 ▸ R.hlabk a)

theorem cnt_eq (t : ℕ) (i : Fin k) :
    cntOf (R.pos t) i =
      cntN k (fun l => R.pos t (R.idx l)) (R.lab i) := by
  unfold cntN cntOf
  refine Finset.card_bij (fun a _ => R.lab a) ?_ ?_ ?_
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
    simp only [Finset.mem_filter, Finset.mem_range, R.idx_lab]
    exact ⟨R.hlabk a, ha⟩
  · intro a _ b _ h; exact R.hlab h
  · intro l hl
    simp only [Finset.mem_filter, Finset.mem_range, R.idx_lab] at hl
    exact ⟨R.idx l, by simpa using hl.2, R.lab_idx hl.1⟩

/-- **An engine run is a run of the program on the public registers.** -/
noncomputable def toGW : GW n D k where
  G := R.G
  pos := fun t l => R.pos t (R.idx l)
  f := R.fL
  hstep := by
    intro t l hl
    obtain ⟨h1, h2⟩ := R.hstep t (R.idx l)
    unfold out at h1 h2
    rw [R.pub_eq, R.cnt_eq, R.lab_idx hl] at h1 h2
    refine ⟨?_, h1⟩
    show R.fL (t + 1) l = _
    unfold fL at h2 ⊢
    rw [ite_eq_left hl, h2, Reg.dec_enc]
  hjunk := fun t l hl => by unfold fL; rw [ite_eq_right (by omega)]
  h0 := fun l hl => by unfold fL; rw [ite_eq_left hl, R.hlt0, Reg.dec_enc]
  hk := R.hk
  hkn := R.hkn
  hloop := R.hloop
  hconn := R.hconn

theorem disperses : ∃ r ≤ 918 * k, (∀ i j, i ≠ j → R.pos r i ≠ R.pos r j) ∧
    ∀ t, r ≤ t → ∀ i, R.pos t i = R.pos r i := by
  obtain ⟨r, hr, h1, h2⟩ := R.toGW.disperses
  refine ⟨r, hr, fun i j hij => ?_, fun t ht i => ?_⟩
  · have := h1 (R.lab i) (R.hlabk i) (R.lab j) (R.hlabk j) (fun h => hij (R.hlab h))
    change R.pos r (R.idx _) ≠ R.pos r (R.idx _) at this
    rwa [R.idx_lab, R.idx_lab] at this
  · have := h2 t ht (R.lab i) (R.hlabk i)
    change R.pos t (R.idx _) = R.pos r (R.idx _) at this
    rwa [R.idx_lab] at this

theorem reg_size (t : ℕ) (i : Fin k) :
    Nat.size (R.lt t i).reg ≤ 64 * Nat.log2 (k + D) + 320 := by
  have hbd := R.toGW.reg_bd t (R.lab i)
  have hf : R.toGW.f t (R.lab i) = Reg.dec (R.lt t i).reg := by
    show R.fL t _ = _
    unfold fL; rw [ite_eq_left (R.hlabk i), R.idx_lab]
  have henc : (R.lt t i).reg = (R.toGW.f t (R.lab i)).enc := by
    rw [hf]
    cases t with
    | zero => rw [R.hlt0, Reg.dec_enc]
    | succ t => rw [(R.hstep t i).2, Reg.dec_enc]
  rw [henc, Nat.size_le]
  have hk := R.hk
  have h1 : k + D < 2 ^ (Nat.log2 (k + D) + 1) := by
    rw [Nat.log2_eq_log_two]; exact Nat.lt_pow_succ_log_self (by norm_num) _
  have h2 : 8 * (k + D) + 8 < 2 ^ (Nat.log2 (k + D) + 5) := by
    rw [show Nat.log2 (k + D) + 5 = Nat.log2 (k + D) + 1 + 4 by ring, pow_add]; omega
  have := Reg.enc_lt hbd h2 (by omega)
  rwa [show 64 * (Nat.log2 (k + D) + 5) = 64 * Nat.log2 (k + D) + 320 by ring] at this

end ERun

theorem portAdj (w : GraphAgentInstance) (hc : w.H.Connected) (u v : Fin w.n) :
    Relation.ReflTransGen (PortAdj (maskG w.G)) u v := by
  obtain ⟨p⟩ := hc.preconnected u v
  induction p with
  | nil => exact Relation.ReflTransGen.refl
  | cons h _ ih =>
    obtain ⟨q, hq, hnbr⟩ := (w.compat _ _).1 h
    exact Relation.ReflTransGen.head ⟨q, hq, by rw [maskG_nbr _ _ _ hq]; exact hnbr⟩ ih

/-- The parts of `model_global`. -/
noncomputable abbrev PG : Compose.Parts := Compose.partsOf axes_global familyGoal

/-- **An admitted run of `model_global` is an `ERun`.** -/
noncomputable def toERun (w : GraphAgentInstance) (hw : PG.instanceOk axes_global w)
    (h : (SP w.team).agents = w.team)
    (e : Common.RelaxedExecution (graphAgentSystem w (SP w.team)) ((SP w.team).toAlgorithm w))
    (hs : ∀ t, e.sched t = Set.univ) (h0 : e.conf 0 = PG.initialConf w (SP w.team) h)
    (hnf : Common.NoFaults (e.viewAs true)) : ERun w.n w.D (SP w.team).agents :=
  have hst : ∀ t i, (e.conf (t + 1) i).1 =
      (stepTo (maskG w.G) (e.conf t i).1.1 (answer w w.team (e.conf t) i).2,
        ({ (answer w w.team (e.conf t) i).1 with label := (e.conf t i).1.2.label } : GM w.D)) :=
      fun t i => by
    have hf := hnf t i
    change e.conf (t + 1) i = Common.step (graphAgentSystemG true w (SP w.team))
      ((SP w.team).toAlgorithmG w true) (e.sched t) (e.adv t) (e.conf t) i at hf
    rw [hs t] at hf
    exact (congrArg Prod.fst hf).trans (engine_round w w.team (e.conf t) (e.adv t) i)
  have hl : ∀ t i, (e.conf t i).1.2.label = some (w.labels (Fin.cast h i)) := fun t i => by
    induction t with
    | zero => rw [h0]; rfl
    | succ t ih => rw [hst t i]; exact ih
  { G := maskG w.G
    pos := fun t i => (e.conf t i).1.1
    lt := fun t i => (e.conf t i).1.2
    lab := fun i => w.labels (Fin.cast h i)
    hstep := by
      intro t i
      have hcard : Multiset.card ((Finset.univ.erase i).val.map (fun a => (e.conf t a).1.2)) + 1 =
          (SP w.team).agents := by
        rw [Multiset.card_map]
        change (Finset.univ.erase i).card + 1 = _
        rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
        have := i.isLt
        omega
      have h1 := hst t i
      unfold answer at h1
      rw [gRule_eq _ hcard (hl t i)] at h1
      exact ⟨congrArg Prod.fst h1, congrArg (fun x => x.2.reg) h1⟩
    hlabel := hl
    hlab := fun a b hab => Fin.cast_injective h ((show Function.Injective w.labels from hw.2.1) hab)
    hlabk := fun i => by
      have h1 := Compose.Parts.instanceOk_labels_lt_team hw rfl (Fin.cast h i)
      omega
    hlt0 := fun i => by rw [h0]; rfl
    hk := Nat.le_max_left 1 _
    hkn := by
      have : (Compose.countOf axes_global.count).ok w.team w.n := hw.1
      rw [h]; exact this.2
    hloop := fun v q hq heq => ((w.compat v _).2 ⟨q, hq, rfl⟩).ne
      (by rw [maskG_nbr w.G _ _ hq] at heq; exact heq.symm)
    hconn := portAdj w (hw.2.2.2.2.2.2.1 trivial) }

theorem runFacts {w : GraphAgentInstance} {h : (SP w.team).agents = w.team}
    {e : Common.RelaxedExecution (graphAgentSystem w (SP w.team)) ((SP w.team).toAlgorithm w)}
    (htime : PG.timing.predicate e.sched) (hok : PG.execOk axes_global w h e) :
    (∀ t, e.sched t = Set.univ) ∧ Common.NoFaults (e.viewAs true) :=
  ⟨fun t => htime t, ((Compose.Parts.execOk_of_glob_true _ axes_global rfl).1 hok).1⟩

/-- The program as an algorithm of the parts of `model_global`. -/
noncomputable def shiftAlg : PG.UniformAlgo :=
  ⟨shiftProgram, fun hc => absurd (cast (Compose.communicationOf_isNone _) hc) (by decide)⟩

theorem reg_bound (w : GraphAgentInstance) (hw : PG.instanceOk axes_global w) :
    PG.RegBoundedOn axes_global w (SP w.team) ∧
      PG.registerBits axes_global w (SP w.team) ≤ 64 * Nat.log2 (w.team + w.D) + 320 := by
  have hb : ∀ z ∈ (SP w.team).regBits '' PG.usedRegs axes_global w (SP w.team),
      z ≤ 64 * Nat.log2 (w.team + w.D) + 320 := by
    rintro _ ⟨r, ⟨h, e, t, i, htime, h0, hok, -, -, hr⟩, rfl⟩
    obtain ⟨hs, hnf⟩ := runFacts htime hok
    have h1 : Nat.size (e.conf t i).1.2.reg ≤ 64 * Nat.log2 ((SP w.team).agents + w.D) + 320 :=
      (toERun w hw h e hs h0 hnf).reg_size t i
    have h2 : 64 * Nat.log2 ((SP w.team).agents + w.D) + 320 =
        64 * Nat.log2 (w.team + w.D) + 320 := by rw [h]
    change Nat.size r ≤ _
    rw [← hr]
    exact h1.trans h2.le
  exact ⟨⟨_, hb⟩, csSup_le' hb⟩

theorem time_bound (w : GraphAgentInstance) (hw : PG.instanceOk axes_global w)
    (h : (SP w.team).agents = w.team) :
    PG.TimeBound axes_global (shiftProgram.runAlgorithm w.team) w h
      (918 * w.team) := by
  intro e htime h0 hok
  obtain ⟨hs, hnf⟩ := runFacts htime hok
  obtain ⟨r, hr, h1, h2⟩ := (toERun w hw h e hs h0 hnf).disperses
  rw [h] at hr
  exact ⟨r, by omega, fun a b _ _ hab => h1 a b hab, fun t ht a _ => h2 t ht a⟩

theorem solves (w : GraphAgentInstance) (hw : PG.instanceOk axes_global w) :
    (Compose.composeU axes_global familyGoal false PG).Solves shiftAlg w := by
  have hag : (SP w.team).agents = w.team := Nat.max_eq_right w.hteam
  change PG.graphTask axes_global
    (PG.uniformRun (axes := axes_global) (goal := familyGoal) (epochs := false) shiftAlg ()
      w.team).1 w _
  refine ⟨hag, ⟨Compose.runProgram_silent _ shiftAlg.2 w.team, (reg_bound w hw).1⟩,
    fun h => ((by decide : GraphAgentFamily.dispersion ≠ .exploration) h).elim,
    fun h => ((by decide : GraphAgentFamily.dispersion ≠ .rendezvous) h).elim, ?_⟩
  intro h e htime h0 hok
  obtain ⟨hs, hnf⟩ := runFacts htime hok
  obtain ⟨r, -, h1, h2⟩ := (toERun w hw h e hs h0 hnf).disperses
  exact ⟨r, fun a b _ _ hab => h1 a b hab, fun t ht a _ => h2 t ht a⟩

theorem time_le (w : GraphAgentInstance) (hw : PG.instanceOk axes_global w) :
    (Compose.composeU axes_global familyGoal false PG).time shiftAlg w ≤
        918 * w.team ∧
      (Compose.composeU axes_global familyGoal false PG).timeBounded shiftAlg w := by
  have hag : (SP w.team).agents = w.team := Nat.max_eq_right w.hteam
  have hTB := time_bound w hw hag
  exact ⟨Compose.leastTime_le hag _ hTB, ⟨hag, _, hTB⟩⟩

theorem bits_le (w : GraphAgentInstance) (hw : PG.instanceOk axes_global w) :
    (Compose.composeTCounted axes_global familyGoal false PG).bits shiftAlg w ≤
      400 * Nat.log2 (w.team + w.D) + 400 := by
  have h1 := Compose.composeTCounted_bits_le axes_global familyGoal false PG shiftAlg w
  have h2 : (Compose.composeU axes_global familyGoal false PG).bits shiftAlg w ≤
      Nat.clog 2 (1 * (1 * (w.D + 1))) + (64 * Nat.log2 (w.team + w.D) + 320) := by
    change PG.instanceBits axes_global w (SP w.team) ≤ _
    unfold Compose.Parts.instanceBits
    change Nat.clog 2 _ + _ ≤ _
    have h3 := (reg_bound w hw).2
    have h4 : (PG.usedMemory axes_global w (SP w.team)).card ≤ 1 * (1 * (w.D + 1)) := by
      refine (Finset.card_le_univ _).trans ?_
      rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
        Fintype.card_option, Fintype.card_fin]
      exact le_rfl
    have h5 := Nat.clog_mono_right 2 h4
    omega
  have h6 := MobilityMatters.Survey.Dispersion.Shared.clog_mem_le 1 w.team w.D w.hteam
  have h7 := Compose.clog_le_log2_add w.team w.D
  have h8 : Nat.clog 2 1 = 0 := by simp
  change (Compose.composeTCounted axes_global familyGoal false PG).bits shiftAlg w ≤ _ at h1
  omega

theorem oneInst_ok : PG.instanceOk axes_global GraphFacts.oneDispInst := by
  refine ⟨⟨le_rfl, le_rfl⟩, ?_, ?_, ⟨le_rfl, le_rfl, fun _ => rfl⟩, trivial,
    GraphFacts.oneDispInst_connected, fun _ => GraphFacts.oneDispInst_connected,
    fun _ u v huv => huv.symm, ?_, ?_⟩
  · intro a b _; exact Subsingleton.elim (α := Fin 1) a b
  · intro i; show 0 < 1; omega
  · show 1 ≤ 1; exact le_rfl
  · exact ⟨Compose.partsOf_graphSize_ok _ _ _, rfl, LabelSpaceOk.of_zero _ _ rfl⟩

/-- With two agents or more some node has a port, so `1 ≤ D`. -/
theorem team_le (w : GraphAgentInstance) (hw : PG.instanceOk axes_global w) :
    w.team ≤ w.team * w.D + 1 := by
  by_cases hD : w.D = 0
  · have hconn := portAdj w (hw.2.2.2.2.2.2.1 trivial)
    have hall : ∀ u v : Fin w.n, u = v := by
      intro u v
      rcases Relation.ReflTransGen.cases_head (hconn u v) with h | ⟨x, ⟨q, -⟩, -⟩
      · exact h
      · exact absurd q.isLt (by omega)
    have hn : w.n ≤ 1 := by simpa using Fintype.card_le_one_iff.2 hall
    have : w.team ≤ w.n := (show (Compose.countOf axes_global.count).ok w.team w.n from hw.1).2
    omega
  · have := Nat.le_mul_of_pos_right w.team (Nat.pos_of_ne_zero hD)
    omega

/-- **Row `global_0`**: `O(k Δ)` rounds with `O(log (k + Δ))` bits. -/
theorem obligation_Kshemkalyani2022GlobalJ_global_0_at_model :
    Claims.dispersion.obligation_Kshemkalyani2022GlobalJ_global_0_at_model := by
  unfold Claims.dispersion.obligation_Kshemkalyani2022GlobalJ_global_0_at_model
  unfold Claims.dispersion.obligation_Kshemkalyani2022GlobalJ_global_0
  rw [show model_global = Compose.composeTCounted axes_global familyGoal false PG from rfl]
  have hadm : ∀ w, Covers (Compose.composeTCounted axes_global familyGoal false PG) .finite 0
      shiftAlg w → PG.instanceOk axes_global w :=
    fun w hw => (Compose.composeU_admits _ _ _ _ _ _).1 ((Covers_finite _ _ _ _).1 hw)
  refine ⟨shiftAlg, 0, ⟨⟨GraphFacts.oneDispInst, ?_⟩, trivial, ⟨400, fun w hw => ?_⟩,
    ⟨⟨918, fun w hw => ?_⟩, fun w hw => ?_⟩, fun w hw => ?_⟩⟩
  · exact (Covers_finite _ _ _ _).2 ((Compose.composeU_admits _ _ _ _ _ _).2 oneInst_ok)
  · exact bits_le w (hadm w hw)
  · refine (time_le w (hadm w hw)).1.trans ?_
    have h1 := team_le w (hadm w hw)
    change 918 * w.team ≤ 918 * (w.team * w.D) + 918
    omega
  · exact (time_le w (hadm w hw)).2
  · exact solves w (hadm w hw)

/-- **Row `global_1`**: `O(k)` rounds with `O(log (k + Δ))` bits. -/
theorem obligation_Kshemkalyani2025Almost_global_1_at_model :
    Claims.dispersion.obligation_Kshemkalyani2025Almost_global_1_at_model := by
  unfold Claims.dispersion.obligation_Kshemkalyani2025Almost_global_1_at_model
  unfold Claims.dispersion.obligation_Kshemkalyani2025Almost_global_1
  rw [show model_global = Compose.composeTCounted axes_global familyGoal false PG from rfl]
  have hadm : ∀ w, Covers (Compose.composeTCounted axes_global familyGoal false PG) .finite 0
      shiftAlg w → PG.instanceOk axes_global w :=
    fun w hw => (Compose.composeU_admits _ _ _ _ _ _).1 ((Covers_finite _ _ _ _).1 hw)
  refine ⟨shiftAlg, 0, ⟨⟨GraphFacts.oneDispInst, ?_⟩, trivial, ⟨400, fun w hw => ?_⟩,
    ⟨⟨918, fun w hw => ?_⟩, fun w hw => ?_⟩, fun w hw => ?_⟩⟩
  · exact (Covers_finite _ _ _ _).2 ((Compose.composeU_admits _ _ _ _ _ _).2 oneInst_ok)
  · exact bits_le w (hadm w hw)
  · refine (time_le w (hadm w hw)).1.trans ?_
    change 918 * w.team ≤ 918 * w.team + 918
    omega
  · exact (time_le w (hadm w hw)).2
  · exact solves w (hadm w hw)

/-! ## The lower half of the optimality row -/

section lower
open MobilityMatters.Formalization
open MobilityMatters.Survey.Dispersion.Models
open MobilityMatters.Common MobilityMatters.Graphs MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Assemble.GraphAgents MobilityMatters.Assemble.GraphAgents.Compose
open MobilityMatters.Assemble.GraphAgents.GlobalSync
open MobilityMatters.Survey.Dispersion.RingTimeLower Fin.CommRing

/-- After `t` rounds of the global synchronous run on a ring, from node `0`, every agent is at most
`t` edges away from node `0`. -/
theorem ring_near (p : GraphAgentProgram) (m k : ℕ) (hk : 1 ≤ k)
    (h : p.agents = (ringInst m k hk).team) (t : ℕ) (i : Fin p.agents) :
    ∃ j ∈ Finset.Icc (-(t : ℤ)) t, ((j : ℤ) : Fin (m + 3)) =
      (runG (ringInst m k hk) p (PG.initialConf (ringInst m k hk) p h) t i).1.1 := by
  induction t with
  | zero =>
    refine ⟨0, by simp, ?_⟩
    change ((0 : ℤ) : Fin (m + 3)) = (0 : Fin (m + 3))
    simp
  | succ t ih =>
    obtain ⟨j, hj, hpos⟩ := ih
    rw [Finset.mem_Icc] at hj
    rw [show runG (ringInst m k hk) p (PG.initialConf (ringInst m k hk) p h) (t + 1) =
      roundG (ringInst m k hk) p (runG (ringInst m k hk) p
        (PG.initialConf (ringInst m k hk) p h) t) from rfl]
    rcases roundG_pos (ringInst m k hk) p
        (runG (ringInst m k hk) p (PG.initialConf (ringInst m k hk) p h) t) i with hs | ⟨q, hq⟩
    · exact ⟨j, Finset.mem_Icc.2 (by push_cast; omega), by rw [hs, hpos]⟩
    · rw [hq, ← hpos]
      change ∃ j' ∈ Finset.Icc (-((t + 1 : ℕ) : ℤ)) ((t + 1 : ℕ) : ℤ), ((j' : ℤ) : Fin (m + 3)) =
        if q.val = 0 then ((j : ℤ) : Fin (m + 3)) + 1 else ((j : ℤ) : Fin (m + 3)) - 1
      split
      · exact ⟨j + 1, Finset.mem_Icc.2 (by push_cast; omega), by push_cast; ring⟩
      · exact ⟨j - 1, Finset.mem_Icc.2 (by push_cast; omega), by push_cast; ring⟩

/-- If the agents are dispersed after `r` rounds of that run, then `k ≤ 2 r + 1`. -/
theorem ring_card (p : GraphAgentProgram) (m k : ℕ) (hk : 1 ≤ k)
    (h : p.agents = (ringInst m k hk).team) (r : ℕ)
    (hd : ∀ a b : Fin p.agents, a ≠ b →
      (runG (ringInst m k hk) p (PG.initialConf (ringInst m k hk) p h) r a).1.1 ≠
      (runG (ringInst m k hk) p (PG.initialConf (ringInst m k hk) p h) r b).1.1) :
    k ≤ 2 * r + 1 := by
  choose f hf hfe using fun i => ring_near p m k hk h r i
  have hinj : Function.Injective f := fun a b hab => by
    by_contra hne
    exact hd a b hne (by rw [← hfe a, ← hfe b, hab])
  have h1 := Finset.card_le_card_of_injOn (s := (Finset.univ : Finset (Fin p.agents))) f
    (fun i _ => hf i) (fun a _ b _ hab => hinj hab)
  rw [Int.card_Icc, Finset.card_univ, Fintype.card_fin] at h1
  have : p.agents = k := h
  omega

/-- **`Ω(k)` rounds with global communication**: `k` agents on one node of a ring. -/
theorem time_lower : NeedsOmegaTimeT (composeTCounted axes_global familyGoal false PG)
    (fun w => (composeTCounted axes_global familyGoal false PG).team w) := by
  classical
  intro u _
  refine ⟨2, by norm_num, fun N => ?_⟩
  set k := max 1 N with hkdef
  have hk : 1 ≤ k := Nat.le_max_left 1 N
  let w := ringInst k k hk
  have hok : PG.instanceOk axes_global w :=
    ringInst_ok axes_global k k hk (by omega) rfl rfl rfl (Or.inl rfl) (Or.inl rfl) rfl rfl
  refine ⟨w, (composeU_admits _ _ _ _ _ _).2 hok, trivial, Nat.le_max_right 1 N, ?_⟩
  let a := (PG.uniformRun (axes := axes_global) (goal := familyGoal) (epochs := false) u () k)
  by_cases hb : (composeTCounted axes_global familyGoal false PG).timeBounded u w
  · right
    change ∃ h : a.1.program.agents = w.team, ∃ t, PG.TimeBound axes_global a.1 w h t at hb
    obtain ⟨h, hex⟩ := hb
    change k ≤ 2 * leastTime (PG.TimeBound axes_global a.1 w) + 2
    have hL : leastTime (PG.TimeBound axes_global a.1 w) = Nat.find hex := by
      unfold leastTime
      rw [dite_eq_left h, dite_eq_left hex]
    rw [hL]
    obtain ⟨hT, h0, hokr, hd⟩ := canonG_admitted PG axes_global rfl rfl rfl (by decide) w
      a.1.program h
    obtain ⟨r, hr, hhold⟩ := Nat.find_spec hex (canonG PG w a.1.program h) hT h0 hokr
    rw [hd, zero_add] at hr
    have hgood : ∀ b : Fin a.1.program.agents, b ∈ goodTeamOf (p := a.1.program) (w := w) := by
      intro b
      simp only [goodTeamOf, w, ringInst, Finset.mem_filter, Finset.mem_univ, true_and]
      exact lt_of_lt_of_eq b.isLt h
    have := ring_card a.1.program k k hk h r
      (fun b c hbc => hhold.1 b c (hgood b) (hgood c) hbc)
    omega
  · left; exact hb

/-- **Row `optimal_time_global`**: the time of dispersion with global communication is `Θ(k)`. -/
theorem obligation_optimal_time_global_at_model :
    Claims.dispersion.obligation_optimal_time_global_at_model :=
  ⟨obligation_Kshemkalyani2025Almost_global_1_at_model, time_lower⟩

end lower

end MobilityMatters.Survey.Dispersion.GlobalOneGroup
