module

public import MobilityMatters.Formalization.Bound.BlackHoleSearch.DynamicWhiteboards
public import Mathlib.Logic.Equiv.List
public import Mathlib.Tactic.DeriveCountable
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Black hole search in dynamic graphs with whiteboards: six agents, `O(|E|^2)` rounds

Hub task 6385.  The variant `dynamic_whiteboards` (synchronous agents that know neither the graph nor
its size, whiteboards, at most one edge missing per round, every snapshot connected, missing edges
learnt only by a failed move), model `Models.model_dynamic_whiteboards`, engine
`Assemble/BlackHoleDynamic.lean`; readings D1-D7 of the accepted audits, hub tasks 171 and 340.

| source | Lean name | status |
|---|---|---|
| [Kaur2026Dynamic] Thm 6.3 (p. 31): six co-located agents locate the black hole in `O(\|E\|^2)` rounds | `six_solve`, `algo_cost` | PROVED (for the algorithm below, which is not the paper's) |
| the row `Kaur2026Dynamic_dynamic_whiteboards_0` of that theorem | `obligation_Kaur2026Dynamic_dynamic_whiteboards_0` | PROVED |
| Thm 6.2 (p. 31): one of the two groups explores the graph in `O(\|E\|^2)` rounds | `good_nx`, `ends_run` | PROVED for the algorithm below, as a potential that falls until a leader terminates |
| Thm 6.3: `O(log n)` bits per agent and per node | | NOT FORMALISED (the model does not measure memory; the agents below keep a map) |
| Thm 3.1 (three agents explore a graph without a black hole) | | NOT STATED (not needed) |

**The algorithm.**  Two triples, each a leader and two scouts.  A triple crosses an edge by a cautious
walk: the first scout goes; it returns while the second scout goes (the same edge in the same round, so
both moves succeed or both fail); a leader left alone knows that the scouts died and terminates with
the port; otherwise the second scout returns and the triple walks.  A cycle has three rounds: act,
record the outcome and name the node, look who is back.  The whiteboard of a node holds its name, the
ports of a path from the home base.
* The **persistent** triple runs Tarry's traversal (each directed edge at most once) and tries a
  missing edge again and again.
* The **roaming** triple keeps a map, walks to the nearest port that it has not traversed, and when it
  is blocked it replans without the last two blocked ports.
* When the persistent triple wants the edge on which the roaming one is split, the triples exchange
  their data, at the leader or through the scout.  When the two first scouts cross each other on an
  edge, each of them joins the leader that it finds, and both triples know that the edge is safe.

**The proof.**  `Good` is the invariant of the pair.  The potential `pot` is
`15 (n + 1)` times the work left to the persistent triple (`ph`) plus the work left to the roaming one
(`rh`), where the latter counts how many ends of the edge of the persistent triple are not yet avoided.
If the persistent triple is not blocked, `ph` falls.  If it is blocked, its edge is the missing one, so
the roaming triple moves or learns to avoid this edge, and `rh` falls; the snapshot is connected, so a
port to traverse can be reached without the missing edge (`feas`).  The potential starts at `O(n |E|)`,
which is `O(|E|^2)` (`card_le_Et`).

**Declared deviations from the paper's algorithm.**  The row claims that an algorithm exists and does
not depend on them.
* The paper's groups run depth-first searches with labels (Sections 3 and 6); here one triple runs
  Tarry's traversal and the other one plans on a map.
* Agents and whiteboards use unbounded memory, which the model allows (reading E2).

[Kaur2026Dynamic]: the survey record `black-hole-search/dynamic-whiteboards`
-/

namespace MobilityMatters.Survey.BlackHoleSearch.Rows.DynamicWhiteboardsUpper

open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Papers.BlackHoleModel (Net net follow Action NoLoops)
open MobilityMatters.Papers.BlackHoleSyncModel (SStatus SConfig mateIds writers)
open MobilityMatters.Assemble.BlackHoleDynamic
open scoped Classical

set_option linter.unusedSectionVars false

section

/-! ## Names of nodes, and the data of the two triples -/

/-- The name of a node: the ports of a path from the home base. -/
abbrev Nm (D : ℕ) := List (Fin D)

/-- A directed edge: a name and a port. -/
abbrev En (D : ℕ) := Nm D × Fin D

/-- The data of a triple: `P`, a Tarry traversal; `R`, a map with the ports to avoid. -/
inductive Dt (D : ℕ) where
  | P (cur : Nm D) (deg : ℕ) (used : List (En D)) (par : List (Nm D × Fin D))
  | R (cur : Nm D) (degs : List (Nm D × ℕ)) (K : List (En D × Nm D)) (av : List (En D))
  deriving Countable

variable {D : ℕ}

/-- The data is a Tarry traversal (the persistent triple). -/
def Dt.isP : Dt D → Bool
  | .P .. => true
  | .R .. => false

/-- A target of the map: a known port, never traversed and not avoided. -/
def Tg (degs : List (Nm D × ℕ)) (K : List (En D × Nm D)) (av : List (En D)) (π : Nm D)
    (p : Fin D) : Prop :=
  (∃ k, (π, k) ∈ degs ∧ p.val < k) ∧ (∀ π', ((π, p), π') ∉ K) ∧ (π, p) ∉ av

/-- A target is traversed within `k` steps from `π`, on known edges that are not avoided. -/
def Rc (degs : List (Nm D × ℕ)) (K : List (En D × Nm D)) (av : List (En D)) : ℕ → Nm D → Prop
  | 0, _ => False
  | k + 1, π => (∃ p, Tg degs K av π p) ∨
      ∃ p π', ((π, p), π') ∈ K ∧ (π, p) ∉ av ∧ Rc degs K av k π'

/-- Some target can be reached. -/
def Fs (degs : List (Nm D × ℕ)) (K : List (En D × Nm D)) (av : List (En D)) (π : Nm D) : Prop :=
  ∃ k, Rc degs K av k π

/-- The least number of steps to a target. -/
noncomputable def dst (degs : List (Nm D × ℕ)) (K : List (En D × Nm D)) (av : List (En D))
    (π : Nm D) : ℕ := sInf {k | Rc degs K av k π}

/-- A port that starts a shortest path to a target. -/
def Gd (degs : List (Nm D × ℕ)) (K : List (En D × Nm D)) (av : List (En D)) (π : Nm D)
    (p : Fin D) : Prop :=
  Tg degs K av π p ∨ ∃ π', ((π, p), π') ∈ K ∧ (π, p) ∉ av ∧ Rc degs K av (dst degs K av π - 1) π'

/-- Keep the ports to avoid if a target can still be reached, else the last one, else none. -/
noncomputable def nrm (degs : List (Nm D × ℕ)) (K : List (En D × Nm D)) (π : Nm D)
    (l : List (En D)) : List (En D) :=
  if Fs degs K l π then l else if Fs degs K (l.take 1) π then l.take 1 else []

/-- The next port of a triple. -/
noncomputable def want : Dt D → Option (Fin D)
  | .P cur deg used par =>
    if h : ∃ p : Fin D, p.val < deg ∧ (cur, p) ∉ used ∧ (cur, p) ∉ par then some h.choose
    else if h : ∃ p : Fin D, p.val < deg ∧ (cur, p) ∉ used then some h.choose else none
  | .R cur degs K av => if h : ∃ p, Gd degs K av cur p then some h.choose else none

/-- The data after traversing the port `p`: arrival at the node named `nm` through its port `q`,
with `dg` ports. -/
noncomputable def adv (p : Fin D) (nm : Nm D) (q : Fin D) (dg : ℕ) : Dt D → Dt D
  | .P cur _ used par =>
    .P nm dg ((cur, p) :: used) (if nm = [] ∨ ∃ q', (nm, q') ∈ par then par else (nm, q) :: par)
  | .R cur degs K av =>
    let K' := if ((cur, p), nm) ∈ K then K else ((cur, p), nm) :: K
    let degs' := if (nm, dg) ∈ degs then degs else (nm, dg) :: degs
    .R nm degs' K' (nrm degs' K' nm av)

/-- The data after the port `p` was found blocked: the roaming triple avoids it. -/
noncomputable def blk (p : Fin D) : Dt D → Dt D
  | .P cur deg used par => .P cur deg used par
  | .R cur degs K av => .R cur degs K (nrm degs K cur ((cur, p) :: av.take 1))

/-- The next port of a Tarry traversal, unfolded: an unused port that is not the parent port, else
an unused port. -/
theorem want_P_eq (cur : Nm D) (deg : ℕ) (used : List (En D)) (par : List (Nm D × Fin D)) :
    want (.P cur deg used par) =
    if h : ∃ p : Fin D, p.val < deg ∧ (cur, p) ∉ used ∧ (cur, p) ∉ par then some h.choose
    else if h : ∃ p : Fin D, p.val < deg ∧ (cur, p) ∉ used then some h.choose else none := rfl

/-- The next port of a roaming triple, unfolded: a port that starts a shortest path to a target. -/
theorem want_R_eq (cur : Nm D) (degs : List (Nm D × ℕ)) (K : List (En D × Nm D))
    (av : List (En D)) : want (.R cur degs K av) =
    if h : ∃ p, Gd degs K av cur p then some h.choose else none := rfl

/-- Moving the data over an edge does not change its kind. -/
@[simp] theorem isP_adv (p : Fin D) (nm q dg) (d : Dt D) : (adv p nm q dg d).isP = d.isP := by
  cases d <;> rfl

/-- Recording a blocked port does not change the kind of the data. -/
@[simp] theorem isP_blk (p : Fin D) (d : Dt D) : (blk p d).isP = d.isP := by
  cases d <;> rfl

/-! ## Boards -/

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The boards are correct: names are paths from the home base, the black hole has none. -/
structure BOK (G : PortGraph V D) (h b : V) (bd : V → Option (Nm D)) : Prop where
  root : bd h = some []
  fol : ∀ x π, bd x = some π → follow (net G) h π = some x
  bb : bd b = none

omit [Fintype V] [DecidableEq V] in
/-- Two nodes with the same name are equal. -/
theorem BOK.inj {G : PortGraph V D} {h b : V} {bd : V → Option (Nm D)} (H : BOK G h b bd)
    {x y : V} {π : Nm D} (hx : bd x = some π) (hy : bd y = some π) : x = y := by
  have h1 := H.fol x π hx
  have h2 := H.fol y π hy
  rw [h1] at h2; exact Option.some.inj h2

/-- Boards only grow. -/
def Ext (bd bd' : V → Option (Nm D)) : Prop := ∀ x π, bd x = some π → bd' x = some π

/-- The node of a name. -/
noncomputable def nd (G : PortGraph V D) (h : V) (π : Nm D) : V := (follow (net G) h π).getD h

omit [Fintype V] [DecidableEq V] in
/-- The node of the name on the board of `x` is `x`. -/
theorem BOK.nd {G : PortGraph V D} {h b : V} {bd : V → Option (Nm D)} (H : BOK G h b bd)
    {x : V} {π : Nm D} (hx : bd x = some π) : nd G h π = x := by
  simp [DynamicWhiteboardsUpper.nd, H.fol x π hx]

/-- The number of directed edges. -/
def Et (G : PortGraph V D) : ℕ := ∑ x, G.degree x

/-- The directed edges. -/
def Ds (G : PortGraph V D) : Finset (V × Fin D) := Finset.univ.filter fun e => e.2.val < G.degree e.1

omit [DecidableEq V] in
omit [Fintype V] in
/-- A node has as many valid ports as its degree. -/
theorem card_ports (G : PortGraph V D) (y : V) :
    (Finset.univ.filter fun p : Fin D => p.val < G.degree y).card = G.degree y := by
  have h := G.degree_le y
  have : (Finset.univ.filter fun p : Fin D => p.val < G.degree y)
      = (Finset.univ : Finset (Fin (G.degree y))).map (Fin.castLEEmb h) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    exact ⟨fun hp => ⟨⟨p, hp⟩, rfl⟩, fun ⟨q, hq⟩ => by rw [← hq]; exact q.isLt⟩
  rw [this, Finset.card_map, Finset.card_univ, Fintype.card_fin]

/-- The directed edges that leave `y` are as many as its degree. -/
theorem card_out (G : PortGraph V D) (y : V) :
    ((Ds G).filter fun e => e.1 = y).card = G.degree y := by
  rw [← card_ports G y]
  refine Finset.card_bij (fun e _ => e.2) ?_ ?_ ?_
  · rintro ⟨a, p⟩ he
    simp only [Ds, Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
    rw [← he.2]; exact he.1
  · rintro ⟨a, p⟩ ha ⟨c, q⟩ hc hpq
    simp only [Finset.mem_filter] at ha hc
    exact Prod.ext (ha.2.trans hc.2.symm) hpq
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    exact ⟨(y, p), by simp [Ds, hp], rfl⟩

/-- The number of directed edges is the sum of the degrees. -/
theorem card_Ds (G : PortGraph V D) : (Ds G).card = Et G := by
  rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := Finset.univ) (by simp)]
  exact Finset.sum_congr rfl fun y _ => card_out G y

omit [Fintype V] [DecidableEq V] in
/-- The reverse of the reverse port is the port itself. -/
theorem rev_rev (G : PortGraph V D) (x : V) (p : Fin D) (hp : p.val < G.degree x) :
    G.rev (G.nbr x p) (G.rev x p) = p := by
  by_contra hne
  have h1 := G.rev_valid x p hp
  have h2 := G.rev_valid (G.nbr x p) (G.rev x p) h1
  have h3 := G.rev_spec (G.nbr x p) (G.rev x p) h1
  rw [G.rev_spec x p hp] at h2 h3
  exact G.nbr_inj x _ _ h2 hp hne h3

/-- The directed edges that enter `y` are as many as its degree. -/
theorem card_in (G : PortGraph V D) (y : V) :
    ((Ds G).filter fun e => G.nbr e.1 e.2 = y).card = G.degree y := by
  rw [← card_out G y]
  refine Finset.card_bij (fun e _ => (G.nbr e.1 e.2, G.rev e.1 e.2)) ?_ ?_ ?_
  · rintro ⟨a, p⟩ he
    simp only [Ds, Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
    exact ⟨G.rev_valid _ _ he.1, he.2⟩
  · rintro ⟨a, p⟩ ha ⟨c, q⟩ hc hpq
    simp only [Ds, Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq] at ha hc hpq
    have e1 := G.rev_spec _ _ ha.1
    have e2 := G.rev_spec _ _ hc.1
    have e3 := rev_rev G _ _ ha.1
    have e4 := rev_rev G _ _ hc.1
    rw [hpq.1, hpq.2] at e1 e3
    exact Prod.ext (e1.symm.trans e2) (e3.symm.trans e4)
  · rintro ⟨a, p⟩ he
    simp only [Ds, Finset.mem_filter, Finset.mem_univ, true_and] at he
    refine ⟨(G.nbr a p, G.rev a p), ?_, ?_⟩
    · simp only [Ds, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨G.rev_valid _ _ he.1, by rw [G.rev_spec _ _ he.1]; exact he.2⟩
    · simp only [G.rev_spec _ _ he.1, rev_rev G _ _ he.1]

end

section

variable {D : ℕ} {V : Type*} [Fintype V] [DecidableEq V]

/-! ## Tarry's traversal -/

/-- The visited nodes, latest first: every node but the home base was entered from an earlier one,
through its parent port. -/
inductive Anc (G : PortGraph V D) (h : V) (pr : V → Option (Fin D)) : List V → Prop
  | base : Anc G h pr [h]
  | cons {l : List V} {y : V} {q : Fin D} : Anc G h pr l → y ∉ l → pr y = some q →
      q.val < G.degree y → G.nbr y q ∈ l → Anc G h pr (y :: l)

/-- The invariant of Tarry's traversal at the node `x`: used directed edges `U`, visited nodes `L`,
parent ports `pr`. -/
structure Tar (G : PortGraph V D) (h x : V) (U : Finset (V × Fin D)) (L : List V)
    (pr : V → Option (Fin D)) : Prop where
  anc : Anc G h pr L
  val : ∀ e ∈ U, e.2.val < G.degree e.1 ∧ e.1 ∈ L ∧ G.nbr e.1 e.2 ∈ L
  bal : ∀ y, (U.filter fun e => G.nbr e.1 e.2 = y).card + (if y = h then 1 else 0) =
    (U.filter fun e => e.1 = y).card + (if y = x then 1 else 0)
  xL : x ∈ L
  last : ∀ y p, pr y = some p → (y, p) ∈ U → ∀ p' : Fin D, p'.val < G.degree y → (y, p') ∈ U
  prn : ∀ y p, pr y = some p → y ∈ L ∧ y ≠ h

/-- The home base is visited. -/
theorem Anc.mem_h {G : PortGraph V D} {h : V} {pr : V → Option (Fin D)} {L : List V}
    (H : Anc G h pr L) : h ∈ L := by
  induction H with
  | base => simp
  | cons _ _ _ _ _ ih => exact List.mem_cons_of_mem _ ih

/-- Every visited node is the home base or has a parent port. -/
theorem Anc.mem {G : PortGraph V D} {h : V} {pr : V → Option (Fin D)} {L : List V}
    (H : Anc G h pr L) : ∀ y ∈ L, y = h ∨ ∃ q, pr y = some q := by
  induction H with
  | base => simp
  | cons _ _ h3 _ _ ih =>
    intro z hz
    rcases List.mem_cons.1 hz with rfl | hz
    · exact Or.inr ⟨_, h3⟩
    · exact ih z hz

/-- A new parent port at a node that is not visited keeps the order of the visits. -/
theorem Anc.update {G : PortGraph V D} {h : V} {pr : V → Option (Fin D)} {L : List V}
    (H : Anc G h pr L) (v : V) (q : Option (Fin D)) (hv : v ∉ L) :
    Anc G h (Function.update pr v q) L := by
  induction H with
  | base => exact .base
  | @cons l y q' _ h2 h3 h4 h5 ih =>
    have hy : y ≠ v := fun e => hv (by simp [e])
    exact .cons (ih fun e => hv (List.mem_cons_of_mem _ e)) h2
      (by rw [Function.update_of_ne hy]; exact h3) h4 h5

/-- The used directed edges are directed edges of the graph. -/
theorem Tar.sub {G : PortGraph V D} {h x : V} {U : Finset (V × Fin D)} {L : List V}
    {pr : V → Option (Fin D)} (T : Tar G h x U L pr) : U ⊆ Ds G := fun e he => by
  simp [Ds, (T.val e he).1]

/-- When the traversal is stuck, every port of every visited node is used. -/
theorem Tar.stuck {G : PortGraph V D} {h x : V} {U : Finset (V × Fin D)} {L : List V}
    {pr : V → Option (Fin D)} (T : Tar G h x U L pr)
    (hx : ∀ p : Fin D, p.val < G.degree x → (x, p) ∈ U) :
    ∀ y ∈ L, ∀ p : Fin D, p.val < G.degree y → (y, p) ∈ U := by
  have hin : ∀ y, (U.filter fun e => G.nbr e.1 e.2 = y).card ≤ G.degree y := fun y => by
    rw [← card_in G y]; exact Finset.card_le_card (Finset.filter_subset_filter _ T.sub)
  have hfull : ∀ y, (∀ p : Fin D, p.val < G.degree y → (y, p) ∈ U) →
      G.degree y ≤ (U.filter fun e => e.1 = y).card := fun y hy => by
    rw [← card_out G y]
    refine Finset.card_le_card ?_
    rintro ⟨a, p⟩ he
    simp only [Ds, Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
    obtain ⟨h1, rfl⟩ := he
    exact ⟨hy p h1, rfl⟩
  have hxh : x = h := by
    by_contra hne
    have h1 := T.bal x
    have h2 := hin x
    have h3 := hfull x hx
    simp only [hne, ite_false, ite_true] at h1
    omega
  subst hxh
  have key : ∀ y, (∀ p : Fin D, p.val < G.degree y → (y, p) ∈ U) →
      ∀ z (q : Fin D), q.val < G.degree z → G.nbr z q = y → (z, q) ∈ U := by
    intro y hy z q hq hz
    have h1 := T.bal y
    have h3 := hfull y hy
    have h4 : (U.filter fun e => G.nbr e.1 e.2 = y) = (Ds G).filter fun e => G.nbr e.1 e.2 = y := by
      refine Finset.eq_of_subset_of_card_le (Finset.filter_subset_filter _ T.sub) ?_
      rw [card_in]; omega
    have h5 : (z, q) ∈ (Ds G).filter fun e => G.nbr e.1 e.2 = y := by simp [Ds, hq, hz]
    rw [← h4] at h5
    exact (Finset.mem_filter.1 h5).1
  have main : ∀ l, Anc G x pr l → ∀ y ∈ l, ∀ p : Fin D, p.val < G.degree y → (y, p) ∈ U := by
    intro l hl
    induction hl with
    | base => intro y hy; simp only [List.mem_singleton] at hy; subst hy; exact hx
    | @cons l y q _ _ h3 h4 h5 ih =>
      intro z hz
      rcases List.mem_cons.1 hz with rfl | hz
      · exact T.last _ _ h3 (key _ (ih _ h5) _ _ h4 rfl)
      · exact ih z hz
  exact main L T.anc

omit [Fintype V] in
/-- Counting the elements with a property after one insertion. -/
theorem card_filter_ins (U : Finset (V × Fin D)) (e : V × Fin D) (he : e ∉ U)
    (P : V × Fin D → Prop) [DecidablePred P] :
    ((insert e U).filter P).card = (U.filter P).card + if P e then 1 else 0 := by
  rw [Finset.filter_insert]
  split_ifs with hp
  · rw [Finset.card_insert_of_notMem (by simp [he])]
  · rfl

/-- One step of the traversal. -/
theorem Tar.step {G : PortGraph V D} {h x : V} {U : Finset (V × Fin D)} {L : List V}
    {pr : V → Option (Fin D)} (T : Tar G h x U L pr) {p : Fin D} (hp : p.val < G.degree x)
    (hU : (x, p) ∉ U)
    (hl : pr x = some p → ∀ p' : Fin D, p'.val < G.degree x → p' ≠ p → (x, p') ∈ U) :
    Tar G h (G.nbr x p) (insert (x, p) U)
      (if G.nbr x p ∈ L then L else G.nbr x p :: L)
      (if G.nbr x p ∈ L then pr else Function.update pr (G.nbr x p) (some (G.rev x p))) := by
  have hsub : ∀ y ∈ L, y ∈ (if G.nbr x p ∈ L then L else G.nbr x p :: L) := by
    intro y hy; split_ifs
    · exact hy
    · exact List.mem_cons_of_mem _ hy
  have hv : G.nbr x p ∈ (if G.nbr x p ∈ L then L else G.nbr x p :: L) := by
    split_ifs with h1
    · exact h1
    · simp
  have hlast : ∀ y p₀, pr y = some p₀ → (y, p₀) ∈ insert (x, p) U →
      ∀ p' : Fin D, p'.val < G.degree y → (y, p') ∈ insert (x, p) U := by
    intro y p₀ h1 h2 p' hp'
    rcases Finset.mem_insert.1 h2 with h2 | h2
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2
      by_cases hpp : p' = p₀
      · subst hpp; exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (hl h1 p' hp' hpp)
    · exact Finset.mem_insert_of_mem (T.last y p₀ h1 h2 p' hp')
  refine ⟨?_, ?_, ?_, hv, ?_, ?_⟩
  · split_ifs with h1
    · exact T.anc
    · refine .cons (q := G.rev x p) (T.anc.update _ _ h1) h1 (by simp) (G.rev_valid _ _ hp) ?_
      rw [G.rev_spec _ _ hp]; exact T.xL
  · intro e he
    rcases Finset.mem_insert.1 he with rfl | he
    · exact ⟨hp, hsub _ T.xL, hv⟩
    · obtain ⟨h1, h2, h3⟩ := T.val e he
      exact ⟨h1, hsub _ h2, hsub _ h3⟩
  · intro y
    rw [card_filter_ins _ _ hU, card_filter_ins _ _ hU]
    have h1 := T.bal y
    simp only [eq_comm (a := G.nbr x p) (b := y), eq_comm (a := x) (b := y)]
    omega
  · split_ifs with h1
    · exact hlast
    · intro y p₀ h2 h3
      by_cases hy : y = G.nbr x p
      · subst hy
        exfalso
        rcases Finset.mem_insert.1 h3 with h3 | h3
        · have := (Prod.mk.inj h3).1
          rw [this] at h1; exact h1 T.xL
        · exact h1 (T.val _ h3).2.1
      · rw [Function.update_of_ne hy] at h2
        exact hlast y p₀ h2 h3
  · split_ifs with h1
    · exact T.prn
    · intro y p₀ h2
      by_cases hy : y = G.nbr x p
      · subst hy
        exact ⟨by simp, fun e => h1 (e ▸ T.anc.mem_h)⟩
      · rw [Function.update_of_ne hy] at h2
        exact ⟨List.mem_cons_of_mem _ (T.prn y p₀ h2).1, (T.prn y p₀ h2).2⟩

/-- The data `P cur deg used par` is a correct traversal at `x`. -/
def PV (G : PortGraph V D) (h : V) (bd : V → Option (Nm D)) (x : V) (cur : Nm D) (deg : ℕ)
    (used : List (En D)) (par : List (Nm D × Fin D)) : Prop :=
  bd x = some cur ∧ deg = G.degree x ∧
  ∃ (U : Finset (V × Fin D)) (L : List V) (pr : V → Option (Fin D)), Tar G h x U L pr ∧
    used.length = U.card ∧
    (∀ e ∈ used, ∃ y, bd y = some e.1 ∧ (y, e.2) ∈ U) ∧
    (∀ e ∈ U, ∃ π, bd e.1 = some π ∧ (π, e.2) ∈ used) ∧
    (∀ e ∈ par, ∃ y, bd y = some e.1 ∧ pr y = some e.2) ∧
    (∀ y q, pr y = some q → ∃ π, bd y = some π ∧ (π, q) ∈ par) ∧
    ∀ y ∈ L, bd y ≠ none

/-- A correct traversal stays correct when boards get names. -/
theorem PV.mono {G : PortGraph V D} {h : V} {bd bd' : V → Option (Nm D)} (hE : Ext bd bd')
    {x : V} {cur deg used par} (H : PV G h bd x cur deg used par) :
    PV G h bd' x cur deg used par := by
  obtain ⟨h1, h2, U, L, pr, h3, h4, h5, h6, h7, h8, h9⟩ := H
  refine ⟨hE _ _ h1, h2, U, L, pr, h3, h4, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun e he => (h5 e he).imp fun y hy => ⟨hE _ _ hy.1, hy.2⟩
  · exact fun e he => (h6 e he).imp fun y hy => ⟨hE _ _ hy.1, hy.2⟩
  · exact fun e he => (h7 e he).imp fun y hy => ⟨hE _ _ hy.1, hy.2⟩
  · exact fun y q hq => (h8 y q hq).imp fun π hy => ⟨hE _ _ hy.1, hy.2⟩
  · intro y hy
    obtain ⟨π, hπ⟩ := Option.ne_none_iff_exists'.1 (h9 y hy)
    rw [hE _ _ hπ]; simp

/-- The next port of a traversal is valid and unused, and it is the parent port only when no other
port is left. -/
theorem want_P {cur : Nm D} {deg : ℕ} {used : List (En D)} {par : List (Nm D × Fin D)} {p : Fin D}
    (hw : want (.P cur deg used par) = some p) :
    p.val < deg ∧ (cur, p) ∉ used ∧
      ((cur, p) ∈ par → ∀ p' : Fin D, p'.val < deg → (cur, p') ∉ used → (cur, p') ∈ par) := by
  rw [want_P_eq] at hw
  split_ifs at hw with h1 h2
  · obtain rfl := Option.some.inj hw
    exact ⟨h1.choose_spec.1, h1.choose_spec.2.1, fun h => absurd h h1.choose_spec.2.2⟩
  · obtain rfl := Option.some.inj hw
    refine ⟨h2.choose_spec.1, h2.choose_spec.2, fun _ p' hp' hu => ?_⟩
    by_contra hc
    exact h1 ⟨p', hp', hu, hc⟩

/-- The persistent triple always has a next port. -/
theorem PV.want {G : PortGraph V D} {h b : V} {bd : V → Option (Nm D)} (hB : BOK G h b bd)
    (hG : (footprint G).Connected) {x : V} {cur deg used par} (H : PV G h bd x cur deg used par) :
    ∃ p, want (.P cur deg used par) = some p := by
  obtain ⟨h1, h2, U, L, pr, h3, h4, h5, h6, h7, h8, h9⟩ := H
  by_contra hc
  have hn : ∀ p : Fin D, p.val < deg → (cur, p) ∈ used := by
    intro p hp
    by_contra hu
    apply hc
    rw [want_P_eq]
    split_ifs with a1 a2
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
    · exact absurd ⟨p, hp, hu⟩ a2
  have hfull := h3.stuck (fun p hp => by
    obtain ⟨y, hy, hyU⟩ := h5 _ (hn p (h2 ▸ hp))
    rwa [hB.inj h1 hy])
  have hcl : ∀ y z, (footprint G).Adj y z → y ∈ L → z ∈ L := by
    intro y z hyz hy
    rw [footprint, snap, SimpleGraph.fromRel_adj] at hyz
    rcases hyz.2 with ⟨p, hp, -, rfl⟩ | ⟨p, hp, -, rfl⟩
    · exact (h3.val _ (hfull y hy p hp)).2.2
    · have := (h3.val _ (hfull _ hy _ (G.rev_valid _ _ hp))).2.2
      rwa [G.rev_spec _ _ hp] at this
  have hall : ∀ y, Relation.ReflTransGen (footprint G).Adj h y → y ∈ L := by
    intro y hy
    induction hy with
    | refl => exact h3.anc.mem_h
    | tail _ h' ih => exact hcl _ _ h' ih
  have := hall b ((SimpleGraph.reachable_iff_reflTransGen _ _).1 (hG.preconnected h b))
  exact h9 b this hB.bb

/-- Crossing the next port keeps the traversal correct and uses one more directed edge. -/
theorem PV.adv {G : PortGraph V D} {h b : V} {bd : V → Option (Nm D)} (hB : BOK G h b bd)
    {x : V} {cur deg used par} (H : PV G h bd x cur deg used par) {p : Fin D}
    (hw : DynamicWhiteboardsUpper.want (.P cur deg used par) = some p) {nm : Nm D}
    (hnm : bd (G.nbr x p) = some nm) :
    used.length < Et G ∧ PV G h bd (G.nbr x p) nm (G.degree (G.nbr x p)) ((cur, p) :: used)
      (if nm = [] ∨ ∃ q', (nm, q') ∈ par then par else (nm, G.rev x p) :: par) := by
  obtain ⟨h1, h2, U, L, pr, h3, h4, h5, h6, h7, h8, h9⟩ := H
  obtain ⟨w1, w2, w3⟩ := want_P hw
  subst h2
  have hU : (x, p) ∉ U := by
    intro hu
    obtain ⟨π, hπ, hu'⟩ := h6 _ hu
    rw [h1] at hπ; obtain rfl := Option.some.inj hπ
    exact w2 hu'
  have hl : pr x = some p → ∀ p' : Fin D, p'.val < G.degree x → p' ≠ p → (x, p') ∈ U := by
    intro hp p' hp' hne
    by_contra hu
    obtain ⟨π, hπ, hm⟩ := h8 _ _ hp
    rw [h1] at hπ; obtain rfl := Option.some.inj hπ
    have h10 : (cur, p') ∉ used := fun hu' => by
      obtain ⟨y, hy, hyU⟩ := h5 _ hu'
      rw [← hB.inj h1 hy] at hyU; exact hu hyU
    obtain ⟨y, hy, hy2⟩ := h7 _ (w3 hm p' hp' h10)
    rw [← hB.inj h1 hy, hp] at hy2
    exact hne (Option.some.inj hy2).symm
  have hT := h3.step w1 hU hl
  have hiff : (nm = [] ∨ ∃ q', (nm, q') ∈ par) ↔ G.nbr x p ∈ L := by
    constructor
    · rintro (rfl | ⟨q', hq⟩)
      · rw [hB.inj hnm hB.root]; exact h3.anc.mem_h
      · obtain ⟨y, hy, hy2⟩ := h7 _ hq
        rw [hB.inj hnm hy]; exact (h3.prn _ _ hy2).1
    · intro hL
      rcases h3.anc.mem _ hL with he | ⟨q, hq⟩
      · left; rw [he, hB.root] at hnm; exact (Option.some.inj hnm).symm
      · right
        obtain ⟨π, hπ, hm⟩ := h8 _ _ hq
        rw [hnm] at hπ; obtain rfl := Option.some.inj hπ
        exact ⟨q, hm⟩
  refine ⟨?_, hnm, rfl, _, _, _, hT, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h11 := Finset.card_le_card hT.sub
    rw [Finset.card_insert_of_notMem hU, card_Ds] at h11
    omega
  · rw [Finset.card_insert_of_notMem hU, List.length_cons, h4]
  · intro e he
    rcases List.mem_cons.1 he with rfl | he
    · exact ⟨x, h1, Finset.mem_insert_self _ _⟩
    · exact (h5 e he).imp fun y hy => ⟨hy.1, Finset.mem_insert_of_mem hy.2⟩
  · intro e he
    rcases Finset.mem_insert.1 he with rfl | he
    · exact ⟨cur, h1, by simp⟩
    · exact (h6 e he).imp fun y hy => ⟨hy.1, List.mem_cons_of_mem _ hy.2⟩
  · by_cases hL : G.nbr x p ∈ L
    · rw [ite_eq_left (hiff.2 hL), ite_eq_left hL]; exact h7
    · rw [ite_eq_right (fun hh => hL (hiff.1 hh)), ite_eq_right hL]
      intro e he
      rcases List.mem_cons.1 he with rfl | he
      · exact ⟨_, hnm, by simp⟩
      · obtain ⟨y, hy, hy2⟩ := h7 e he
        refine ⟨y, hy, ?_⟩
        rw [Function.update_of_ne (fun e => hL (by rw [← e]; exact (h3.prn _ _ hy2).1))]; exact hy2
  · by_cases hL : G.nbr x p ∈ L
    · rw [ite_eq_left (hiff.2 hL), ite_eq_left hL]; exact h8
    · rw [ite_eq_right (fun hh => hL (hiff.1 hh)), ite_eq_right hL]
      intro y q hq
      by_cases hy : y = G.nbr x p
      · subst hy
        rw [Function.update_self] at hq
        obtain rfl := Option.some.inj hq
        exact ⟨nm, hnm, by simp⟩
      · rw [Function.update_of_ne hy] at hq
        exact (h8 y q hq).imp fun π hπ => ⟨hπ.1, List.mem_cons_of_mem _ hπ.2⟩
  · intro y hy
    split_ifs at hy with hL
    · exact h9 y hy
    · rcases List.mem_cons.1 hy with rfl | hy
      · rw [hnm]; simp
      · exact h9 y hy

/-- The traversal at the home base, with nothing used, is correct. -/
theorem PV.init {G : PortGraph V D} {h b : V} {bd : V → Option (Nm D)} (hB : BOK G h b bd) :
    PV G h bd h [] (G.degree h) [] [] := by
  refine ⟨hB.root, rfl, ∅, [h], fun _ => none, ⟨.base, by simp, by simp, by simp, by simp, by simp⟩,
    by simp, by simp, by simp, by simp, by simp, ?_⟩
  intro y hy
  simp only [List.mem_singleton] at hy
  subst hy; rw [hB.root]; simp

end

section

variable {D : ℕ} {V : Type*} [Fintype V] [DecidableEq V]

/-! ## The planner of the roaming triple -/

/-- A target within `k` steps is within `k + 1` steps. -/
theorem Rc.succ {degs : List (Nm D × ℕ)} {K : List (En D × Nm D)} {av : List (En D)} :
    ∀ {k : ℕ} {π : Nm D}, Rc degs K av k π → Rc degs K av (k + 1) π
  | 0, _, h => absurd h id
  | k + 1, π, h => by
    rcases h with h | ⟨p, π', h1, h2, h3⟩
    · exact Or.inl h
    · exact Or.inr ⟨p, π', h1, h2, h3.succ⟩

/-- The distance to a target is attained. -/
theorem dst_spec {degs : List (Nm D × ℕ)} {K : List (En D × Nm D)} {av : List (En D)} {π : Nm D}
    (h : Fs degs K av π) : Rc degs K av (dst degs K av π) π := Nat.sInf_mem h

/-- The distance to a target is at most the length of any path to one. -/
theorem dst_le {degs : List (Nm D × ℕ)} {K : List (En D × Nm D)} {av : List (En D)} {π : Nm D}
    {k : ℕ} (h : Rc degs K av k π) : dst degs K av π ≤ k := Nat.sInf_le h

/-- The distance to a target is positive. -/
theorem dst_pos {degs : List (Nm D × ℕ)} {K : List (En D × Nm D)} {av : List (En D)} {π : Nm D}
    (h : Fs degs K av π) : 0 < dst degs K av π := by
  rcases Nat.eq_zero_or_pos (dst degs K av π) with h0 | h0
  · have := dst_spec h; rw [h0] at this; exact absurd this id
  · exact h0

/-- If a target can be reached, some port starts a shortest path to one. -/
theorem Gd_ex {degs : List (Nm D × ℕ)} {K : List (En D × Nm D)} {av : List (En D)} {π : Nm D}
    (h : Fs degs K av π) : ∃ p, Gd degs K av π p := by
  have h1 := dst_spec h
  have h2 := dst_pos h
  obtain ⟨k, hk⟩ : ∃ k, dst degs K av π = k + 1 := ⟨_, (Nat.succ_pred_eq_of_pos h2).symm⟩
  rw [hk] at h1
  rcases h1 with ⟨p, hp⟩ | ⟨p, π', a, b, c⟩
  · exact ⟨p, Or.inl hp⟩
  · exact ⟨p, Or.inr ⟨π', a, b, by rw [hk]; exact c⟩⟩

/-- The next port of a roaming triple starts a shortest path to a target. -/
theorem want_R {cur : Nm D} {degs : List (Nm D × ℕ)} {K : List (En D × Nm D)} {av : List (En D)}
    {p : Fin D} (hw : want (.R cur degs K av) = some p) : Gd degs K av cur p := by
  rw [want_R_eq] at hw
  split_ifs at hw with h
  obtain rfl := Option.some.inj hw
  exact h.choose_spec

/-- If a target can be reached, a roaming triple has a next port. -/
theorem want_R_ex {cur : Nm D} {degs : List (Nm D × ℕ)} {K : List (En D × Nm D)}
    {av : List (En D)} (h : Fs degs K av cur) : ∃ p, want (.R cur degs K av) = some p := by
  rw [want_R_eq, dite_eq_left (Gd_ex h)]; exact ⟨_, rfl⟩

/-- The map `degs`, `K` is correct for the boards. -/
structure MOK (G : PortGraph V D) (bd : V → Option (Nm D)) (degs : List (Nm D × ℕ))
    (K : List (En D × Nm D)) : Prop where
  dg : ∀ e ∈ degs, ∃ y, bd y = some e.1 ∧ e.2 = G.degree y
  ed : ∀ e ∈ K, ∃ y, bd y = some e.1.1 ∧ e.1.2.val < G.degree y ∧
    bd (G.nbr y e.1.2) = some e.2 ∧ ∃ k, (e.2, k) ∈ degs
  nodup : (K.map Prod.fst).Nodup

/-- A correct map stays correct when boards get names. -/
theorem MOK.mono {G : PortGraph V D} {bd bd' : V → Option (Nm D)} (hE : Ext bd bd') {degs K}
    (H : MOK G bd degs K) : MOK G bd' degs K where
  dg := fun e he => (H.dg e he).imp fun _ hy => ⟨hE _ _ hy.1, hy.2⟩
  ed := fun e he => (H.ed e he).imp fun _ hy => ⟨hE _ _ hy.1, hy.2.1, hE _ _ hy.2.2.1, hy.2.2.2⟩
  nodup := H.nodup

/-- A target can be reached when only edges missing from a connected snapshot are avoided. -/
theorem feas {G : PortGraph V D} {h b : V} {bd : V → Option (Nm D)} (hB : BOK G h b bd)
    {degs K} (H : MOK G bd degs K) {x : V} {cur : Nm D} (hx : bd x = some cur)
    (hd : ∃ k, (cur, k) ∈ degs) {m : V → Fin D → Bool} (hm : (snap G m).Connected)
    (hs : ∀ x p, p.val < G.degree x → m (G.nbr x p) (G.rev x p) = m x p) {av : List (En D)}
    (ha : ∀ e ∈ av, m (nd G h e.1) e.2 = true) : Fs degs K av cur := by
  by_contra hc
  let S : V → Prop := fun y => ∃ π, bd y = some π ∧ (∃ k, (π, k) ∈ degs) ∧ ¬ Fs degs K av π
  have hcl : ∀ y (p : Fin D), p.val < G.degree y → m y p = false → S y → S (G.nbr y p) := by
    rintro y p hp hmp ⟨π, h1, ⟨k, hk⟩, h3⟩
    have hav : (π, p) ∉ av := fun hh => by
      have := ha _ hh
      simp only [hB.nd h1] at this
      rw [this] at hmp; cases hmp
    obtain ⟨y', hy', hk'⟩ := H.dg _ hk
    obtain rfl := hB.inj h1 hy'
    by_cases hK : ∃ π', ((π, p), π') ∈ K
    · obtain ⟨π', hπ'⟩ := hK
      obtain ⟨z, hz, -, hz2, hz3⟩ := H.ed _ hπ'
      obtain rfl := hB.inj h1 hz
      refine ⟨π', hz2, hz3, fun ⟨k', hk'⟩ => h3 ⟨k' + 1, Or.inr ⟨p, π', hπ', hav, hk'⟩⟩⟩
    · push Not at hK
      exact absurd ⟨1, Or.inl ⟨p, ⟨k, hk, by simp only at hk'; omega⟩, hK, hav⟩⟩ h3
  have hall : ∀ y, Relation.ReflTransGen (snap G m).Adj x y → S y := by
    intro y hy
    induction hy with
    | refl => exact ⟨cur, hx, hd, hc⟩
    | tail _ h' ih =>
      rw [snap, SimpleGraph.fromRel_adj] at h'
      rcases h'.2 with ⟨p, hp, hmp, rfl⟩ | ⟨p, hp, hmp, rfl⟩
      · exact hcl _ p hp hmp ih
      · have := hcl _ (G.rev _ p) (G.rev_valid _ _ hp) (by rw [hs _ _ hp]; exact hmp) ih
        rwa [G.rev_spec _ _ hp] at this
  obtain ⟨π, hπ, -⟩ := hall b ((SimpleGraph.reachable_iff_reflTransGen _ _).1 (hm.preconnected x b))
  rw [hB.bb] at hπ; cases hπ

/-- With nothing to avoid, a target can always be reached. -/
theorem feas_nil {G : PortGraph V D} {h b : V} {bd : V → Option (Nm D)} (hB : BOK G h b bd)
    (hG : (footprint G).Connected) {degs K} (H : MOK G bd degs K) {x : V} {cur : Nm D}
    (hx : bd x = some cur) (hd : ∃ k, (cur, k) ∈ degs) : Fs degs K [] cur :=
  feas hB H hx hd (m := fun _ _ => false) hG (fun _ _ _ => rfl) (by simp)

/-- After `nrm` a target can be reached. -/
theorem nrm_feas {degs : List (Nm D × ℕ)} {K : List (En D × Nm D)} {π : Nm D} (l : List (En D))
    (h : Fs degs K [] π) : Fs degs K (nrm degs K π l) π := by
  unfold nrm; split_ifs with h1 h2
  · exact h1
  · exact h2
  · exact h

/-- The kept ports to avoid are among the given ones. -/
theorem nrm_sub {degs : List (Nm D × ℕ)} {K : List (En D × Nm D)} {π : Nm D} (l : List (En D)) :
    ∀ e ∈ nrm degs K π l, e ∈ l := by
  intro e he
  unfold nrm at he
  split_ifs at he with h1 h2
  · exact he
  · exact List.mem_of_mem_take he
  · simp at he

/-- Distances are at most the number of nodes. -/
theorem dst_card {G : PortGraph V D} {bd : V → Option (Nm D)} {degs K} (H : MOK G bd degs K)
    {av : List (En D)} {x : V} {cur : Nm D} (hx : bd x = some cur) (hf : Fs degs K av cur) :
    dst degs K av cur ≤ Fintype.card V := by
  have key : ∀ k x cur, bd x = some cur → Fs degs K av cur → dst degs K av cur = k →
      ∀ i, 1 ≤ i → i ≤ k → ∃ y π, bd y = some π ∧ dst degs K av π = i := by
    intro k
    induction k with
    | zero => intro x cur _ _ _ i h1 h2; omega
    | succ k ih =>
      intro x cur hx hf hk i h1 h2
      rcases Nat.lt_or_ge k i with h3 | h3
      · exact ⟨x, cur, hx, by omega⟩
      · have hs := dst_spec hf
        rw [hk] at hs
        rcases hs with ⟨p, hp⟩ | ⟨p, π', a, c, d⟩
        · have := dst_le (k := 1) (degs := degs) (K := K) (av := av) (π := cur) (Or.inl ⟨p, hp⟩)
          omega
        · obtain ⟨y, -, -, hy, -⟩ := H.ed _ a
          refine ih _ _ hy ⟨k, d⟩ ?_ i h1 h3
          have h4 := dst_le d
          have h5 : dst degs K av cur ≤ dst degs K av π' + 1 :=
            dst_le (Or.inr ⟨p, π', a, c, dst_spec ⟨k, d⟩⟩)
          simp only at h4 h5 ⊢
          omega
  have h1 := key _ x cur hx hf rfl
  let f : Fin (dst degs K av cur) → V := fun i => (h1 (i.val + 1) (by omega) i.isLt).choose
  have hf' : Function.Injective f := by
    intro i j hij
    obtain ⟨π, a1, a2⟩ := (h1 (i.val + 1) (by omega) i.isLt).choose_spec
    obtain ⟨π', c1, c2⟩ := (h1 (j.val + 1) (by omega) j.isLt).choose_spec
    have : (h1 (i.val + 1) (by omega) i.isLt).choose = (h1 (j.val + 1) (by omega) j.isLt).choose :=
      hij
    rw [this, c1] at a1
    obtain rfl := Option.some.inj a1
    ext; omega
  simpa using Fintype.card_le_of_injective f hf'

/-- The map has at most as many edges as the graph has directed edges. -/
theorem MOK.len {G : PortGraph V D} {h b : V} {bd : V → Option (Nm D)} (hB : BOK G h b bd)
    {degs K} (H : MOK G bd degs K) : K.length ≤ Et G := by
  have h1 : (K.map fun e => (nd G h e.1.1, e.1.2)).Nodup := by
    rw [show (fun e : En D × Nm D => (nd G h e.1.1, e.1.2)) =
      (fun e : En D => (nd G h e.1, e.2)) ∘ Prod.fst from rfl, ← List.map_map]
    refine List.Nodup.map_on ?_ H.nodup
    intro e he e' he' hee
    obtain ⟨f, hf, rfl⟩ := List.mem_map.1 he
    obtain ⟨f', hf', rfl⟩ := List.mem_map.1 he'
    obtain ⟨y, hy, -⟩ := H.ed f hf
    obtain ⟨y', hy', -⟩ := H.ed f' hf'
    simp only [hB.nd hy, hB.nd hy', Prod.mk.injEq] at hee
    obtain ⟨rfl, h2⟩ := hee
    rw [hy] at hy'
    exact Prod.ext (Option.some.inj hy') h2
  have h2 := List.toFinset_card_of_nodup h1
  rw [List.length_map] at h2
  rw [← h2, ← card_Ds]
  refine Finset.card_le_card fun e he => ?_
  obtain ⟨f, hf, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 he)
  obtain ⟨y, hy, hy2, -⟩ := H.ed f hf
  simp only [Ds, Finset.mem_filter, Finset.mem_univ, true_and, hB.nd hy]
  exact hy2

/-- The data `R cur degs K av` is a correct map at `x`. -/
def RV (G : PortGraph V D) (bd : V → Option (Nm D)) (x : V) (cur : Nm D)
    (degs : List (Nm D × ℕ)) (K : List (En D × Nm D)) (av : List (En D)) : Prop :=
  bd x = some cur ∧ (cur, G.degree x) ∈ degs ∧ MOK G bd degs K ∧ Fs degs K av cur ∧
    ∀ e ∈ av, ∃ y, bd y = some e.1

/-- The number of ends of the edge `e` (a set of ports) that are avoided, counted down from 2. -/
noncomputable def bet (G : PortGraph V D) (h : V) (E : V → Fin D → Prop) (av : List (En D)) : ℕ :=
  match av with
  | [] => 2
  | [a] => if E (nd G h a.1) a.2 then 1 else 2
  | a :: c :: _ => if E (nd G h a.1) a.2 then
      (if E (nd G h c.1) c.2 ∧ a ≠ c then 0 else 1) else 2

/-- The potential of the roaming triple against the edge `E`. -/
noncomputable def psi (G : PortGraph V D) (h : V) (E : V → Fin D → Prop) : Dt D → ℕ
  | .P .. => 0
  | .R cur degs K av => 3 * (Fintype.card V + 1) * (Et G - K.length) +
      (Fintype.card V + 1) * bet G h E av + dst degs K av cur

/-- The count of ends that are not avoided is at most `2`. -/
theorem bet_le (G : PortGraph V D) (h : V) (E : V → Fin D → Prop) (av : List (En D)) :
    bet G h E av ≤ 2 := by
  unfold bet; split
  · exact le_rfl
  · split_ifs <;> omega
  · split_ifs <;> omega

/-- Crossing the next port keeps the map correct and lowers the potential against every edge. -/
theorem RV.adv {G : PortGraph V D} {h b : V} {bd : V → Option (Nm D)} (hB : BOK G h b bd)
    (hG : (footprint G).Connected) {x : V} {cur degs K av} (H : RV G bd x cur degs K av)
    {p : Fin D} (hw : want (.R cur degs K av) = some p) {nm : Nm D}
    (hnm : bd (G.nbr x p) = some nm) (q : Fin D) :
    (∃ degs' K' av', DynamicWhiteboardsUpper.adv p nm q (G.degree (G.nbr x p)) (.R cur degs K av) =
        .R nm degs' K' av' ∧ RV G bd (G.nbr x p) nm degs' K' av') ∧
    ∀ E, psi G h E (DynamicWhiteboardsUpper.adv p nm q (G.degree (G.nbr x p)) (.R cur degs K av)) <
      psi G h E (.R cur degs K av) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := H
  have hg := want_R hw
  have hpd : p.val < G.degree x := by
    rcases hg with ⟨⟨k, hk, hk2⟩, -⟩ | ⟨π', hk, -⟩
    · obtain ⟨y, hy, hy2⟩ := h3.dg _ hk
      obtain rfl := hB.inj h1 hy
      simp only at hy2; omega
    · obtain ⟨y, hy, hy2, -⟩ := h3.ed _ hk
      obtain rfl := hB.inj h1 hy
      exact hy2
  by_cases hK : ((cur, p), nm) ∈ K
  · -- a known edge: the distance falls
    have hdeg : (nm, G.degree (G.nbr x p)) ∈ degs := by
      obtain ⟨y, hy, -, hy3, k, hk⟩ := h3.ed _ hK
      obtain rfl := hB.inj h1 hy
      obtain ⟨z, hz, hz2⟩ := h3.dg _ hk
      obtain rfl := hB.inj hy3 hz
      rw [← hz2]; exact hk
    have hR : Rc degs K av (dst degs K av cur - 1) nm := by
      rcases hg with ⟨-, hn, -⟩ | ⟨π', a, c, d⟩
      · exact absurd hK (hn _)
      · obtain ⟨y, hy, -, hy3, -⟩ := h3.ed _ a
        obtain rfl := hB.inj h1 hy
        rw [hnm] at hy3; obtain rfl := Option.some.inj hy3
        exact d
    have hf : Fs degs K av nm := ⟨_, hR⟩
    have he : DynamicWhiteboardsUpper.adv p nm q (G.degree (G.nbr x p)) (.R cur degs K av) =
        .R nm degs K av := by
      simp only [DynamicWhiteboardsUpper.adv, ite_eq_left hK, ite_eq_left hdeg, nrm, ite_eq_left hf]
    rw [he]
    refine ⟨⟨_, _, _, rfl, hnm, hdeg, h3, hf, h5⟩, fun E => ?_⟩
    have := dst_le hR
    have := dst_pos h4
    simp only [psi]; omega
  · -- a new edge
    have hnew : ∀ π', ((cur, p), π') ∉ K := by
      intro π' hπ
      obtain ⟨y, hy, -, hy3, -⟩ := h3.ed _ hπ
      obtain rfl := hB.inj h1 hy
      rw [hnm] at hy3; obtain rfl := Option.some.inj hy3
      exact hK hπ
    set degs' := if (nm, G.degree (G.nbr x p)) ∈ degs then degs
      else (nm, G.degree (G.nbr x p)) :: degs with hdegs
    have hsub : ∀ e ∈ degs, e ∈ degs' := by
      intro e he; rw [hdegs]; split_ifs
      · exact he
      · exact List.mem_cons_of_mem _ he
    have hin : (nm, G.degree (G.nbr x p)) ∈ degs' := by
      rw [hdegs]; split_ifs with hc
      · exact hc
      · simp
    have hM : MOK G bd degs' (((cur, p), nm) :: K) := by
      refine ⟨?_, ?_, ?_⟩
      · intro e he
        rw [hdegs] at he
        split_ifs at he
        · exact h3.dg e he
        · rcases List.mem_cons.1 he with rfl | he
          · exact ⟨_, hnm, rfl⟩
          · exact h3.dg e he
      · intro e he
        rcases List.mem_cons.1 he with rfl | he
        · exact ⟨x, h1, hpd, hnm, _, hin⟩
        · obtain ⟨y, a1, a2, a3, k, a4⟩ := h3.ed e he
          exact ⟨y, a1, a2, a3, k, hsub _ a4⟩
      · rw [List.map_cons, List.nodup_cons]
        refine ⟨fun hc => ?_, h3.nodup⟩
        obtain ⟨⟨e, π'⟩, he, hee⟩ := List.mem_map.1 hc
        simp only at hee; subst hee
        exact hnew _ he
    have hf := nrm_feas av (feas_nil hB hG hM hnm ⟨_, hin⟩)
    have he : DynamicWhiteboardsUpper.adv p nm q (G.degree (G.nbr x p)) (.R cur degs K av) =
        .R nm degs' (((cur, p), nm) :: K) (nrm degs' (((cur, p), nm) :: K) nm av) := by
      simp only [DynamicWhiteboardsUpper.adv, ite_eq_right hK, hdegs]
    rw [he]
    refine ⟨⟨_, _, _, rfl, hnm, hin, hM, hf, fun e he => h5 e (nrm_sub _ e he)⟩, fun E => ?_⟩
    have a1 := dst_card hM hnm hf
    have a2 := bet_le G h E (nrm degs' (((cur, p), nm) :: K) nm av)
    have a3 := hM.len hB
    simp only [psi, List.length_cons] at a3 ⊢
    obtain ⟨r, hr⟩ : ∃ r, Et G - K.length = r + 1 := ⟨Et G - K.length - 1, by omega⟩
    have hr' : Et G - (K.length + 1) = r := by omega
    rw [hr, hr']
    have a4 := Nat.mul_le_mul_left (Fintype.card V + 1) a2
    have a5 : 3 * (Fintype.card V + 1) * (r + 1) =
      3 * (Fintype.card V + 1) * r + 3 * (Fintype.card V + 1) := by ring
    omega

/-- Changing the edge and the ports to avoid changes the potential by less than `3 (n + 1)`. -/
theorem RV.psi_lt {G : PortGraph V D} {h : V} {bd : V → Option (Nm D)}
    {x : V} {cur degs K av av'} (H : RV G bd x cur degs K av) (E E' : V → Fin D → Prop) :
    psi G h E' (.R cur degs K av) < psi G h E (.R cur degs K av') + 3 * (Fintype.card V + 1) := by
  have a1 := dst_card H.2.2.1 H.1 H.2.2.2.1
  have a4 := Nat.mul_le_mul_left (Fintype.card V + 1) (bet_le G h E' av)
  simp only [psi]; omega

/-- Recording a blocked port keeps the map correct. -/
theorem RV.blk {G : PortGraph V D} {h b : V} {bd : V → Option (Nm D)} (hB : BOK G h b bd)
    (hG : (footprint G).Connected) {x : V} {cur degs K av} (H : RV G bd x cur degs K av)
    (p : Fin D) : RV G bd x cur degs K (nrm degs K cur ((cur, p) :: av.take 1)) :=
  ⟨H.1, H.2.1, H.2.2.1, nrm_feas _ (feas_nil hB hG H.2.2.1 H.1 ⟨_, H.2.1⟩), fun e he => by
    rcases List.mem_cons.1 (nrm_sub _ e he) with rfl | he
    · exact ⟨x, H.1⟩
    · exact H.2.2.2.2 e (List.mem_of_mem_take he)⟩

/-- Blocked at an end of the missing edge `E`: the potential falls. -/
theorem RV.blk_lt {G : PortGraph V D} {h b : V} {bd : V → Option (Nm D)} (hB : BOK G h b bd)
    (hG : (footprint G).Connected) {x : V} {cur degs K av} (H : RV G bd x cur degs K av)
    {p : Fin D} (hw : want (.R cur degs K av) = some p) {E : V → Fin D → Prop} (hE : E x p)
    (hE2 : ∀ a c d : V × Fin D, E a.1 a.2 → E c.1 c.2 → E d.1 d.2 → a = c ∨ a = d ∨ c = d)
    {m : V → Fin D → Bool} (hm : (snap G m).Connected)
    (hs : ∀ x p, p.val < G.degree x → m (G.nbr x p) (G.rev x p) = m x p)
    (hEm : ∀ y q, E y q → m y q = true) :
    psi G h E (.R cur degs K (nrm degs K cur ((cur, p) :: av.take 1))) <
      psi G h E (.R cur degs K av) := by
  have a1 := dst_card (H.blk hB hG p).2.2.1 (H.blk hB hG p).1 (H.blk hB hG p).2.2.2.1
  have a0 := dst_pos H.2.2.2.1
  have hnx := hB.nd H.1
  have hpav : (cur, p) ∉ av := by
    rcases want_R hw with ⟨-, -, h1⟩ | ⟨_, -, h1, -⟩ <;> exact h1
  have hEx : E (nd G h (cur, p).1) (cur, p).2 := by simp only [hnx]; exact hE
  have hf1 : Fs degs K [(cur, p)] cur :=
    feas hB H.2.2.1 H.1 ⟨_, H.2.1⟩ hm hs (by
      intro e he; simp only [List.mem_singleton] at he; subst he; exact hEm _ _ hEx)
  suffices hbet : bet G h E (nrm degs K cur ((cur, p) :: av.take 1)) + 1 ≤ bet G h E av by
    have a4 := Nat.mul_le_mul_left (Fintype.card V + 1) hbet
    simp only [psi]
    rw [Nat.mul_add] at a4
    omega
  have hle1 : ∀ l, bet G h E ((cur, p) :: l) ≤ 1 := by
    intro l; cases l <;> simp only [bet, ite_eq_left hEx]
    · exact le_rfl
    · split_ifs <;> omega
  have hnr : bet G h E (nrm degs K cur ((cur, p) :: av.take 1)) ≤ 1 := by
    unfold nrm
    split_ifs with c1 c2
    · exact hle1 _
    · exact hle1 _
    · exact absurd hf1 c2
  cases av with
  | nil => simp only [bet] at hnr ⊢; omega
  | cons a rest =>
    by_cases ha : E (nd G h a.1) a.2
    · have hne : (cur, p) ≠ a := fun e => hpav (by simp [e])
      have hf2 : Fs degs K [(cur, p), a] cur :=
        feas hB H.2.2.1 H.1 ⟨_, H.2.1⟩ hm hs (by
          intro e he
          simp only [List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with rfl | rfl
          · exact hEm _ _ hEx
          · exact hEm _ _ ha)
      have h0 : bet G h E (nrm degs K cur ((cur, p) :: (a :: rest).take 1)) = 0 := by
        have : (a :: rest).take 1 = [a] := rfl
        rw [this, nrm, ite_eq_left hf2]
        simp only [bet, ite_eq_left hEx, ite_eq_left (And.intro ha hne)]
      rw [h0]
      cases rest with
      | nil => simp only [bet, ite_eq_left ha]; omega
      | cons c rest =>
        simp only [bet, ite_eq_left ha]
        split_ifs with hc
        · exfalso
          have hcn : (cur, p) ≠ c := fun e => hpav (by simp [e])
          have inj : ∀ e e' : En D, (∃ y, bd y = some e.1) → (∃ y, bd y = some e'.1) →
              (nd G h e.1, e.2) = (nd G h e'.1, e'.2) → e = e' := by
            rintro ⟨e, r⟩ ⟨e', r'⟩ ⟨y, hy⟩ ⟨y', hy'⟩ hh
            simp only [hB.nd hy, hB.nd hy', Prod.mk.injEq] at hh hy hy'
            obtain ⟨rfl, rfl⟩ := hh
            rw [hy] at hy'; rw [Option.some.inj hy']
          have na := H.2.2.2.2 a (by simp)
          have nc := H.2.2.2.2 c (by simp)
          have nx : ∃ y, bd y = some (cur, p).1 := ⟨x, H.1⟩
          rcases hE2 (nd G h (cur, p).1, (cur, p).2) (nd G h a.1, a.2) (nd G h c.1, c.2)
            hEx ha hc.1 with e | e | e
          · exact hne (inj _ _ nx na e)
          · exact hcn (inj _ _ nx nc e)
          · exact hc.2 (inj _ _ na nc e)
        · omega
    · have : bet G h E (a :: rest) = 2 := by
        cases rest <;> simp only [bet, ite_eq_right ha]
      omega

end

section

variable {D : ℕ}

/-! ## The program -/

/-- The mode of an agent.  `F`: its triple is together (`c`: the next edge is known to be safe).
`G1`, `G2`: it waits at the near end of the port `p` while the first, the second scout is out.
`Sc`: it is the scout at the far end, to return through `q`, with a copy of the data and perhaps the
data of the other triple as a message.  The other modes last one round: `X0`, `X`, `Rt`, `W` after an
attempt to move, `Fl`, `Hm`, `Ar` after its outcome was seen, `I` at the start. -/
inductive Md (D : ℕ) where
  | I
  | F (c : Bool) (d : Dt D)
  | G1 (p : Fin D) (d : Dt D)
  | G2 (p : Fin D) (c : Bool) (d : Dt D)
  | Sc (q : Fin D) (d : Dt D) (m : Option (Dt D))
  | X0 (p : Fin D) (d : Dt D)
  | X (p : Fin D) (d : Dt D)
  | Rt (q : Fin D) (d : Dt D) (m : Option (Dt D))
  | W (p : Fin D) (d : Dt D)
  | Fl (p : Fin D) (d : Dt D)
  | Hm (m : Option (Dt D))
  | Ar (p q : Fin D) (d : Dt D)
  deriving Countable

/-- A seat: the triple, and the leader `0`, the first scout `1`, the second scout `2`. -/
abbrev Seat := Bool × Fin 3

/-- The state of an agent: seat, phase of the cycle, mode. -/
abbrev St (D : ℕ) := Seat × Fin 3 × Md D

/-- The current name of the data. -/
def Dt.cur : Dt D → Nm D
  | .P cur .. => cur
  | .R cur .. => cur

/-- The outcome of a blocked port: the persistent triple tries again, the roaming one replans. -/
noncomputable def bkF (p : Fin D) (c : Bool) (d : Dt D) : Bool × Dt D :=
  if d.isP then (c, d) else (false, blk p d)

/-- The data arrives through `p` at the node named `nu` with `du` ports. -/
noncomputable def arr (p : Fin D) (nu : Nm D) (du : ℕ) (d : Dt D) : Dt D :=
  match want d with
  | some q => adv q nu p du d
  | none => d

/-- A scout returned through `p` with the message `m`. -/
noncomputable def resT (p : Fin D) (nu : Nm D) (du : ℕ) (c : Bool) (d : Dt D)
    (m : Option (Dt D)) : Bool × Dt D :=
  match m with
  | none => (c, d)
  | some e => (false, arr p nu du e)

/-- What an agent sees of a leader waiting at the port `p`. -/
def stn (l0 : Option (Md D)) (p : Fin D) : Option (Dt D) :=
  match l0 with
  | some (.G1 p' d) => if p' = p then some d else none
  | some (.G2 p' _ d) => if p' = p then some d else none
  | _ => none

/-- A scout that came through the port `p`. -/
def sc1 (l : Option (Md D)) (p : Fin D) : Option (Dt D) :=
  match l with
  | some (.Sc q d _) => if q = p then some d else none
  | _ => none

/-- The leader of the persistent triple, together and wanting the port `p`. -/
noncomputable def per (l0 : Option (Md D)) (p : Fin D) : Option (Dt D) :=
  match l0 with
  | some (.F _ d) => if d.isP = true ∧ want d = some p then some d else none
  | _ => none

/-- A leader whose first scout is out through `p`. -/
def exs (l0 : Option (Md D)) (p : Fin D) : Option (Dt D) :=
  match l0 with
  | some (.G1 p' d) => if p' = p then some d else none
  | _ => none

/-- The rule of the first round of a cycle; `l0 l1 l2` are the visible agents of the other
triple. -/
noncomputable def act0 (σ : Seat) (l0 l1 l2 : Option (Md D)) (dg : ℕ) (nm : Nm D) :
    Md D → Seat × Md D × Action D
  | .F c d =>
    match want d with
    | none => (σ, .F c d, .wait)
    | some p =>
      if d.isP then
        match stn l0 p, (sc1 l1 p).or (sc1 l2 p) with
        | some e, _ => (σ, .F false (blk p e), .wait)
        | none, some e => (σ, .F false (arr p nm dg e), .wait)
        | none, none =>
          if c then (σ, .W p d, .go p)
          else if σ.2 = 1 then (σ, .X0 p d, .go p) else (σ, .G1 p d, .wait)
      else if (stn l0 p).isSome ∨ ((sc1 l1 p).or (sc1 l2 p)).isSome ∨ (per l0 p).isSome then
        (σ, .F false (blk p d), .wait)
      else if c then (σ, .W p d, .go p)
      else if σ.2 = 1 then (σ, .X0 p d, .go p) else (σ, .G1 p d, .wait)
  | .G1 p d =>
    if (sc1 l1 p).isSome then (σ, .F true d, .wait)
    else if σ.2 = 2 then (σ, .X p ((per l0 p).getD d), .go p)
    else (σ, .G1 p ((per l0 p).getD d), .wait)
  | .G2 p c d => (σ, .G2 p c ((per l0 p).getD d), .wait)
  | .Sc q d m =>
    match (if σ.2 = 1 then exs l0 q else none) with
    | some e => ((!σ.1, 1), .F true e, .wait)
    | none => (σ, .Rt q d ((per l0 q).or m), .go q)
  | md => (σ, md, .wait)

/-- The name proposed for a node without a name. -/
def cand : Md D → Option (Nm D)
  | .I => some []
  | .X0 p d => some (d.cur ++ [p])
  | .X p d => some (d.cur ++ [p])
  | .W p d => some (d.cur ++ [p])
  | _ => none

/-- The second round: the agent records whether its move failed and its entry port. -/
noncomputable def act1 (en : Option (Fin D)) (fl : Bool) : Md D → Md D
  | .X0 p d => if fl then .Fl p d else match en with | some q => .Sc q d none | none => .Fl p d
  | .X p d => if fl then .G1 p d else match en with | some q => .Sc q d none | none => .G1 p d
  | .Rt q d m => if fl then .Sc q d m else .Hm m
  | .W p d => if fl then .F (bkF p true d).1 (bkF p true d).2
      else match en with | some q => .Ar p q d | none => .F false d
  | md => md

/-- The first data of the triples. -/
def ini (t : Bool) (dg : ℕ) : Dt D := if t then .R [] [([], dg)] [] [] else .P [] dg [] []

/-- The third round: the agents of a triple at the node `(nm, dg)` see who came back;
`o0 o1 o2` are the visible agents of the own triple. -/
noncomputable def act2 (σ : Seat) (o0 o1 o2 : Option (Md D)) (dg : ℕ) (nm : Nm D) :
    Md D → Md D × Action D
  | .I => (.F false (ini σ.1 dg), .wait)
  | .Ar p q d => (.F false (adv p nm q dg d), .wait)
  | .Fl p d => (.F (bkF p false d).1 (bkF p false d).2, .wait)
  | .Hm m =>
    match o0 with
    | some (.G1 p d) => (.G2 p (resT p nm dg true d m).1 (resT p nm dg true d m).2, .wait)
    | some (.G2 p c d) => (.F (resT p nm dg c d m).1 (resT p nm dg c d m).2, .wait)
    | _ => (.Hm m, .wait)
  | .G1 p d =>
    match o1 with
    | some (.Fl _ _) => (.F (bkF p false d).1 (bkF p false d).2, .wait)
    | some (.Hm m) => (.G2 p (resT p nm dg true d m).1 (resT p nm dg true d m).2, .wait)
    | _ => if σ.2 = 0 ∧ o2 = none then (.G1 p d, .stop [p]) else (.G1 p d, .wait)
  | .G2 p c d =>
    match o2 with
    | some (.Hm m) => (.F (resT p nm dg c d m).1 (resT p nm dg c d m).2, .wait)
    | _ => (.G2 p c d, .wait)
  | md => (md, .wait)

/-- **The rule**: new seat, mode, name of the node, action. -/
noncomputable def rule (ph : Fin 3) (σ : Seat) (md : Md D) (l : Seat → Option (Md D)) (dg : ℕ)
    (nm : Option (Nm D)) (en : Option (Fin D)) (fl : Bool) :
    Seat × Md D × Option (Nm D) × Action D :=
  match ph with
  | 0 => let r := act0 σ (l (!σ.1, 0)) (l (!σ.1, 1)) (l (!σ.1, 2)) dg (nm.getD []) md
    (r.1, r.2.1, nm, r.2.2)
  | 1 => (σ, act1 en fl md, nm.or (cand md), .wait)
  | 2 => let r := act2 σ (l (σ.1, 0)) (l (σ.1, 1)) (l (σ.1, 2)) dg (nm.getD []) md
    (σ, r.1, nm, r.2)

/-! ### Coding by natural numbers -/

/-- A code of a countable type. -/
noncomputable def enc {α : Type} [Countable α] : α → ℕ := (Countable.exists_injective_nat α).choose

/-- The code is injective. -/
theorem enc_inj {α : Type} [Countable α] : Function.Injective (enc (α := α)) :=
  (Countable.exists_injective_nat α).choose_spec

/-- The decoding. -/
noncomputable def dec {α : Type} [Countable α] [Nonempty α] : ℕ → α := Function.invFun enc

/-- Decoding a code gives the value back. -/
@[simp] theorem dec_enc {α : Type} [Countable α] [Nonempty α] (a : α) : dec (enc a) = a :=
  Function.leftInverse_invFun enc_inj a

/-- There is a state. -/
instance : Nonempty (St D) := ⟨((false, 0), 0, .I)⟩

/-- The visible agent on a seat. -/
noncomputable def seen (L : List (St D)) (σ : Seat) : Option (Md D) :=
  (L.find? fun s => decide (s.1 = σ)).map fun s => s.2.2

/-- **The protocol**: six agents, two triples. -/
noncomputable def prot (D : ℕ) : DProtocol ℕ D where
  init i := enc (((decide (3 ≤ i), ⟨i % 3, Nat.mod_lt _ (by norm_num)⟩), 1, Md.I) : St D)
  board0 := enc (none : Option (Nm D))
  act s v :=
    let a : St D := dec s
    let r := rule a.2.1 a.1 a.2.2 (seen (v.mates.map dec)) v.deg (dec v.board) v.entry v.failed
    (enc ((r.1, a.2.1 + 1, r.2.1) : St D), enc r.2.2.1, .keep, r.2.2.2)

/-! ## Triples -/

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The state of a triple between cycles: together at `x`; the first scout behind the port `p`
of `x`; the second scout behind it; finished. -/
inductive Tr (V : Type*) (D : ℕ) where
  | fr (x : V) (c : Bool) (d : Dt D)
  | s1 (x : V) (p : Fin D) (d d' : Dt D) (m : Option (Dt D))
  | s2 (x : V) (p : Fin D) (c : Bool) (d d' : Dt D) (m : Option (Dt D))
  | fin

/-- The data the other triple reads from a leader waiting at `(y, r)`. -/
def stnO (O : Tr V D) (y : V) (r : Fin D) : Option (Dt D) :=
  match O with
  | .s1 x p d _ _ => if x = y ∧ p = r then some d else none
  | .s2 x p _ d _ _ => if x = y ∧ p = r then some d else none
  | _ => none

/-- The data the other triple reads from a scout at `y` that came through `r`. -/
def scoO (G : PortGraph V D) (b : V) (O : Tr V D) (y : V) (r : Fin D) : Option (Dt D) :=
  match O with
  | .s1 x p _ d' _ => if G.nbr x p ≠ b ∧ G.nbr x p = y ∧ G.rev x p = r then some d' else none
  | .s2 x p _ _ d' _ => if G.nbr x p = y ∧ G.rev x p = r then some d' else none
  | _ => none

/-- The data of the persistent triple, together at `y` and wanting `r`. -/
noncomputable def perO (O : Tr V D) (y : V) (r : Fin D) : Option (Dt D) :=
  match O with
  | .fr x _ d => if x = y ∧ d.isP = true ∧ want d = some r then some d else none
  | _ => none

/-- The first scouts of `T` and `O` crossed the same edge in opposite directions. -/
def crs (G : PortGraph V D) (T O : Tr V D) : Prop :=
  match T, O with
  | .s1 x p _ _ _, .s1 x' p' _ _ _ => x' = G.nbr x p ∧ p' = G.rev x p
  | _, _ => False

/-- What a triple does in a cycle, after the exchange of data: `st`, it stays; `mv`, it tries to
cross its edge. -/
inductive In (V : Type*) (D : ℕ) where
  | st (T : Tr V D)
  | mv (T : Tr V D)

/-- The decision of the triple `T` next to the other triple `O`. -/
noncomputable def int (G : PortGraph V D) (b : V) (bd : V → Option (Nm D)) (T O : Tr V D) :
    In V D :=
  match T with
  | .fr x c d =>
    match want d with
    | none => .st (.fr x c d)
    | some p =>
      if d.isP then
        match stnO O x p, scoO G b O x p with
        | some e, _ => .st (.fr x false (blk p e))
        | none, some e => .st (.fr x false (arr p ((bd x).getD []) (G.degree x) e))
        | none, none => .mv (.fr x c d)
      else if (stnO O x p).isSome ∨ (scoO G b O x p).isSome ∨ (perO O x p).isSome then
        .st (.fr x false (blk p d))
      else .mv (.fr x c d)
  | .s1 x p d d' m =>
    if crs G (.s1 x p d d' m) O then .st (.fr x true d)
    else .mv (.s1 x p ((perO O x p).getD d) d' ((perO O (G.nbr x p) (G.rev x p)).or m))
  | .s2 x p c d d' m =>
    .mv (.s2 x p c ((perO O x p).getD d) d' ((perO O (G.nbr x p) (G.rev x p)).or m))
  | .fin => .st .fin

/-- The triple after its attempt; `f`: its edge was missing.  `none`: the leader terminates. -/
noncomputable def nxt (G : PortGraph V D) (b : V) (bd : V → Option (Nm D)) (f : Bool) :
    Tr V D → Option (Tr V D)
  | .fr x c d =>
    match want d with
    | none => some (.fr x c d)
    | some p =>
      if f then some (.fr x (bkF p c d).1 (bkF p c d).2)
      else if c then some (.fr (G.nbr x p) false
        (adv p ((bd (G.nbr x p)).getD []) (G.rev x p) (G.degree (G.nbr x p)) d))
      else some (.s1 x p d d none)
  | .s1 x p d d' m =>
    if f then some (.s1 x p d d' m)
    else if G.nbr x p = b then none
    else some (.s2 x p (resT p ((bd x).getD []) (G.degree x) true d m).1
      (resT p ((bd x).getD []) (G.degree x) true d m).2 d none)
  | .s2 x p c d d' m =>
    if f then some (.s2 x p c d d' m)
    else some (.fr x (resT p ((bd x).getD []) (G.degree x) c d m).1
      (resT p ((bd x).getD []) (G.degree x) c d m).2)
  | .fin => some .fin

/-- The edge of a triple is missing. -/
noncomputable def fe (m : V → Fin D → Bool) : Tr V D → Bool
  | .fr x _ d => match want d with | some p => m x p | none => false
  | .s1 x p .. => m x p
  | .s2 x p .. => m x p
  | .fin => false

/-- The triple after a cycle. -/
noncomputable def aft (G : PortGraph V D) (b : V) (bd : V → Option (Nm D)) (m : V → Fin D → Bool) :
    In V D → Option (Tr V D)
  | .st T => some T
  | .mv T => nxt G b bd (fe m T) T

end

section

variable {D : ℕ} {V : Type*} [Fintype V] [DecidableEq V]

/-! ## One round, seat by seat -/

/-- What is known of the last move of an agent. -/
inductive Ef (D : ℕ) where
  | nk
  | fd
  | mvd (q : Fin D)

/-- An active agent: node, last move, mode. -/
structure Ag (V : Type*) (D : ℕ) where
  pos : V
  ef : Ef D
  md : Md D

/-- The entry port and the failure flag agree with what is known. -/
def Ef.ok : Ef D → Option (Fin D) → Bool → Prop
  | .nk, _, _ => True
  | .fd, _, f => f = true
  | .mvd q, e, f => e = some q ∧ f = false

/-- The active agents by seat. -/
abbrev Sp (V : Type*) (D : ℕ) := Seat → Option (Ag V D)

/-- What the agent on the seat `σ` at `y` sees. -/
def lk (S : Sp V D) (y : V) (σ σ' : Seat) : Option (Md D) :=
  if σ' = σ then none else
  match S σ' with
  | some a => if a.pos = y then some a.md else none
  | none => none

/-- The configuration `c` has the active agents `S`, in the phase `ph`, with the names `bd`; every
terminated agent is right. -/
def Rel (G : PortGraph V D) (b : V) (c : DConfig V ℕ D 6) (S : Sp V D) (ph : Fin 3)
    (bd : V → Option (Nm D)) : Prop :=
  (∃ ag : Seat ≃ Fin 6, ∀ σ, match S σ with
    | some a => c.base.status (ag σ) = .here ∧ c.base.pos (ag σ) = a.pos ∧
        c.base.state (ag σ) = enc ((σ, ph, a.md) : St D) ∧
        a.ef.ok (c.base.entry (ag σ)) (c.failed (ag σ))
    | none => c.base.status (ag σ) ≠ .here) ∧
  (∀ x, c.base.board x = enc (bd x)) ∧
  ∀ i out, c.base.status i = .done out → follow (net G) (c.base.pos i) out = some b

/-- The new agent matches its description. -/
def Mat (a : Option (Ag V D)) (md : Md D) (r : V × Option (Fin D) × SStatus D × Bool) : Prop :=
  match a with
  | some a => r.2.2.1 = .here ∧ a.pos = r.1 ∧ a.md = md ∧ a.ef.ok r.2.1 r.2.2.2
  | none => r.2.2.1 ≠ .here

/-- What is found in the list of mates on each seat is the given description `f` of the visible
seats. -/
theorem seen_eq (L : List (St D)) (f : Seat → Option (Md D)) (h1 : ∀ s ∈ L, f s.1 = some s.2.2)
    (h2 : ∀ σ md, f σ = some md → ∃ s ∈ L, s.1 = σ) (σ : Seat) : seen L σ = f σ := by
  unfold seen
  cases h : L.find? fun s => decide (s.1 = σ) with
  | none =>
    rw [List.find?_eq_none] at h
    cases hf : f σ with
    | none => rfl
    | some md =>
      obtain ⟨s, hs, hs2⟩ := h2 σ md hf
      exact absurd (by simp [hs2]) (h s hs)
  | some s =>
    have a1 := List.mem_of_find?_eq_some h
    have a2 := List.find?_some h
    simp only [decide_eq_true_eq] at a2
    rw [← a2, h1 s a1]; rfl

/-- The result of the rule for the agent `a` on the seat `σ`. -/
noncomputable def rl (G : PortGraph V D) (S : Sp V D) (ph : Fin 3) (bd : V → Option (Nm D))
    (σ : Seat) (a : Ag V D) (en : Option (Fin D)) (fl : Bool) :
    Seat × Md D × Option (Nm D) × Action D :=
  rule ph σ a.md (lk S a.pos σ) (G.degree a.pos) (bd a.pos) en fl

/-- **One round.** -/
theorem round_rel {G : PortGraph V D} {b : V} {c : DConfig V ℕ D 6} {S : Sp V D} {ph : Fin 3}
    {bd : V → Option (Nm D)} (R : Rel G b c S ph bd) (m : V → Fin D → Bool) (S' : Sp V D)
    (ρ : Seat ≃ Seat) (h0 : ∀ σ, S σ = none → S' (ρ σ) = none)
    (h1 : ∀ σ a, S σ = some a → ∀ en fl, a.ef.ok en fl →
      (rl G S ph bd σ a en fl).1 = ρ σ ∧
      Mat (S' (ρ σ)) (rl G S ph bd σ a en fl).2.1
        (dafter G b a.pos en (m a.pos) (rl G S ph bd σ a en fl).2.2.2) ∧
      ∀ out, (rl G S ph bd σ a en fl).2.2.2 = .stop out → follow (net G) a.pos out = some b) :
    ∃ bd', Rel G b (dround G b m .whiteboards .blind (prot D) c) S' (ph + 1) bd' ∧
      (∀ x, bd' x = bd x ∨ ∃ σ a en fl, S σ = some a ∧ a.pos = x ∧ a.ef.ok en fl ∧
        bd' x = (rl G S ph bd σ a en fl).2.2.1) ∧
      (∀ σ a, S σ = some a → ∃ σ' a' en fl, S σ' = some a' ∧ a'.pos = a.pos ∧ a'.ef.ok en fl ∧
        bd' a.pos = (rl G S ph bd σ' a' en fl).2.2.1) ∧
      ((∃ σ a, S σ = some a ∧ ∀ en fl, a.ef.ok en fl →
          ∃ out, (rl G S ph bd σ a en fl).2.2.2 = .stop out) →
        WSolved G b (dround G b m .whiteboards .blind (prot D) c)) := by
  obtain ⟨⟨ag, hag⟩, hb, hd⟩ := R
  -- the active agents
  have act : ∀ σ a, S σ = some a → c.base.status (ag σ) = .here ∧ c.base.pos (ag σ) = a.pos ∧
      c.base.state (ag σ) = enc ((σ, ph, a.md) : St D) ∧
      a.ef.ok (c.base.entry (ag σ)) (c.failed (ag σ)) := by
    intro σ a h; have := hag σ; rw [h] at this; exact this
  have ina : ∀ σ, S σ = none → c.base.status (ag σ) ≠ .here := by
    intro σ h; have := hag σ; rw [h] at this; exact this
  have acte : ∀ i, c.base.status i = .here → ∃ σ a, ag σ = i ∧ S σ = some a := by
    intro i hi
    cases hS : S (ag.symm i) with
    | none => exact absurd (by rw [Equiv.apply_symm_apply]; exact hi) (ina _ hS)
    | some a => exact ⟨_, a, ag.apply_symm_apply i, hS⟩
  have hres : ∀ σ a, S σ = some a → dres G m .blind (prot D) c (ag σ) =
      (enc (((rl G S ph bd σ a (c.base.entry (ag σ)) (c.failed (ag σ))).1, ph + 1,
        (rl G S ph bd σ a (c.base.entry (ag σ)) (c.failed (ag σ))).2.1) : St D),
       enc (rl G S ph bd σ a (c.base.entry (ag σ)) (c.failed (ag σ))).2.2.1, .keep,
       (rl G S ph bd σ a (c.base.entry (ag σ)) (c.failed (ag σ))).2.2.2) := by
    intro σ a h
    obtain ⟨a1, a2, a3, a4⟩ := act σ a h
    have hseen : seen (((mateIds c.base (ag σ)).map c.base.state).map dec) = lk S a.pos σ := by
      funext σ'
      apply seen_eq
      · intro s hs
        obtain ⟨n, hn, rfl⟩ := List.mem_map.1 hs
        obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hn
        simp only [mateIds, List.mem_filter, decide_eq_true_eq] at hj
        obtain ⟨-, hj1, hj2, hj3⟩ := hj
        obtain ⟨σj, aj, rfl, hσj⟩ := acte j hj2
        obtain ⟨c1, c2, c3, c4⟩ := act σj aj hσj
        rw [c3, dec_enc]
        have hne : σj ≠ σ := fun e => hj1 (by rw [e])
        simp only [lk, ite_eq_right hne, hσj]
        rw [ite_eq_left (by rw [← c2, hj3, a2])]
      · intro σ2 md hmd
        simp only [lk] at hmd
        split_ifs at hmd with hne
        cases hS2 : S σ2 with
        | none => rw [hS2] at hmd; cases hmd
        | some a' =>
          rw [hS2] at hmd
          simp only at hmd
          split_ifs at hmd with hp
          obtain ⟨c1, c2, c3, c4⟩ := act σ2 a' hS2
          refine ⟨dec (c.base.state (ag σ2)), List.mem_map.2 ⟨_, List.mem_map.2 ⟨ag σ2, ?_, rfl⟩, rfl⟩, ?_⟩
          · simp only [mateIds, List.mem_filter, decide_eq_true_eq]
            exact ⟨List.mem_finRange _, fun e => hne (ag.injective e), c1, by rw [c2, hp, a2]⟩
          · rw [c3, dec_enc]
    simp only [dres, dview, prot, rl]
    rw [a3, dec_enc, hseen, hb, dec_enc, a2]
  set c' := dround G b m .whiteboards .blind (prot D) c with hc'
  have hmove : ∀ σ a, S σ = some a → dmoveOf G b m .blind (prot D) c (ag σ) =
      dafter G b a.pos (c.base.entry (ag σ)) (m a.pos)
        (rl G S ph bd σ a (c.base.entry (ag σ)) (c.failed (ag σ))).2.2.2 := by
    intro σ a h
    obtain ⟨a1, a2, a3, a4⟩ := act σ a h
    unfold dmoveOf
    rw [ite_eq_left a1, hres σ a h, a2]
  have hmove0 : ∀ i, c.base.status i ≠ .here → dmoveOf G b m .blind (prot D) c i =
      (c.base.pos i, c.base.entry i, c.base.status i, c.failed i) := by
    intro i h; unfold dmoveOf; rw [ite_eq_right h]
  -- the boards
  let bd' : V → Option (Nm D) := fun x =>
    match (writers c.base x).getLast? with
    | none => bd x
    | some j => match S (ag.symm j) with
      | some a => (rl G S ph bd (ag.symm j) a (c.base.entry j) (c.failed j)).2.2.1
      | none => bd x
  have hw : ∀ x j, (writers c.base x).getLast? = some j →
      ∃ σ a, ag σ = j ∧ S σ = some a ∧ a.pos = x := by
    intro x j hj
    have hj := List.mem_of_getLast? hj
    simp only [writers, List.mem_filter, decide_eq_true_eq] at hj
    obtain ⟨σ, a, rfl, h⟩ := acte j hj.2.1
    exact ⟨σ, a, rfl, h, by rw [← (act σ a h).2.1]; exact hj.2.2⟩
  have hbd' : ∀ x j, (writers c.base x).getLast? = some j → ∃ σ a, S σ = some a ∧ a.pos = x ∧
      a.ef.ok (c.base.entry j) (c.failed j) ∧ ag σ = j ∧
      bd' x = (rl G S ph bd σ a (c.base.entry j) (c.failed j)).2.2.1 := by
    intro x j hj
    obtain ⟨σ, a, rfl, h, hx⟩ := hw x j hj
    refine ⟨σ, a, h, hx, (act σ a h).2.2.2, rfl, ?_⟩
    simp only [bd', hj, Equiv.symm_apply_apply, h]
  refine ⟨bd', ⟨⟨ρ.symm.trans ag, ?_⟩, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro σ'
    obtain ⟨σ, rfl⟩ := ρ.surjective σ'
    simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
    cases hS : S σ with
    | none =>
      rw [h0 σ hS]
      show (dmoveOf G b m .blind (prot D) c (ag σ)).2.2.1 ≠ _
      rw [hmove0 _ (ina σ hS)]; exact ina σ hS
    | some a =>
      obtain ⟨a1, a2, a3, a4⟩ := act σ a hS
      obtain ⟨b1, b2, -⟩ := h1 σ a hS _ _ a4
      have hst : c'.base.state (ag σ) = enc ((ρ σ, ph + 1,
          (rl G S ph bd σ a (c.base.entry (ag σ)) (c.failed (ag σ))).2.1) : St D) := by
        show (if c.base.status (ag σ) = .here then _ else _) = _
        rw [ite_eq_left a1, hres σ a hS, b1]
      have hp1 : c'.base.pos (ag σ) = (dmoveOf G b m .blind (prot D) c (ag σ)).1 := rfl
      have hp2 : c'.base.entry (ag σ) = (dmoveOf G b m .blind (prot D) c (ag σ)).2.1 := rfl
      have hp3 : c'.base.status (ag σ) = (dmoveOf G b m .blind (prot D) c (ag σ)).2.2.1 := rfl
      have hp4 : c'.failed (ag σ) = (dmoveOf G b m .blind (prot D) c (ag σ)).2.2.2 := rfl
      rw [hmove σ a hS] at hp1 hp2 hp3 hp4
      cases hS' : S' (ρ σ) with
      | none => rw [hS'] at b2; simp only [Mat] at b2 ⊢; rw [hp3]; exact b2
      | some a' =>
        rw [hS'] at b2
        simp only [Mat] at b2 ⊢
        obtain ⟨e1, e2, e3, e4⟩ := b2
        exact ⟨by rw [hp3]; exact e1, by rw [hp1]; exact e2.symm, by rw [hst, e3],
          by rw [hp2, hp4]; exact e4⟩
  · intro x
    show newBoard .whiteboards c (fun j => (dres G m .blind (prot D) c j).2.2.1)
      (fun j => (dres G m .blind (prot D) c j).2.1) x = _
    simp only [newBoard]
    cases hl : (writers c.base x).getLast? with
    | none => simp only [bd', hl]; exact hb x
    | some j =>
      obtain ⟨σ, a, h, hx, -, rfl, hb'⟩ := hbd' x j hl
      simp only
      rw [hres σ a h, hb']
  · intro i out hdone
    have hdone : (dmoveOf G b m .blind (prot D) c i).2.2.1 = .done out := hdone
    show follow (net G) (dmoveOf G b m .blind (prot D) c i).1 out = some b
    by_cases hi : c.base.status i = .here
    · obtain ⟨σ, a, rfl, h⟩ := acte i hi
      obtain ⟨a1, a2, a3, a4⟩ := act σ a h
      obtain ⟨-, -, b3⟩ := h1 σ a h _ _ a4
      rw [hmove σ a h] at hdone ⊢
      cases hr : (rl G S ph bd σ a (c.base.entry (ag σ)) (c.failed (ag σ))).2.2.2 with
      | wait => rw [hr] at hdone; simp [dafter] at hdone
      | go p =>
        rw [hr] at hdone; simp only [dafter] at hdone
        split_ifs at hdone
      | stop out' =>
        rw [hr] at hdone
        simp only [dafter, SStatus.done.injEq] at hdone ⊢
        subst hdone; exact b3 _ hr
    · rw [hmove0 i hi] at hdone ⊢; exact hd i out hdone
  · intro x
    cases hl : (writers c.base x).getLast? with
    | none => left; simp only [bd', hl]
    | some j =>
      obtain ⟨σ, a, h, hx, hok, rfl, hb'⟩ := hbd' x j hl
      exact Or.inr ⟨σ, a, _, _, h, hx, hok, hb'⟩
  · intro σ a h
    cases hl : (writers c.base a.pos).getLast? with
    | none =>
      rw [List.getLast?_eq_none_iff] at hl
      have : ag σ ∈ writers c.base a.pos := by
        simp only [writers, List.mem_filter, decide_eq_true_eq]
        exact ⟨List.mem_finRange _, (act σ a h).1, (act σ a h).2.1⟩
      rw [hl] at this; cases this
    | some j =>
      obtain ⟨σ', a', h', hx, hok, rfl, hb'⟩ := hbd' _ j hl
      exact ⟨σ', a', _, _, h', hx, hok, hb'⟩
  · rintro ⟨σ, a, h, hst⟩
    obtain ⟨a1, a2, a3, a4⟩ := act σ a h
    obtain ⟨out, ho⟩ := hst _ _ a4
    obtain ⟨-, -, b3⟩ := h1 σ a h _ _ a4
    refine ⟨ag σ, out, ?_, ?_⟩
    · show (dmoveOf G b m .blind (prot D) c (ag σ)).2.2.1 = _
      rw [hmove σ a h, ho]; rfl
    · show follow (net G) (dmoveOf G b m .blind (prot D) c (ag σ)).1 out = some b
      rw [hmove σ a h, ho]; exact b3 _ ho

end

section

variable {D : ℕ} {V : Type*} [Fintype V] [DecidableEq V]

/-! ## The three rounds of a cycle -/

/-- The agents of a triple between cycles. -/
noncomputable def ag0 (G : PortGraph V D) (b : V) : Tr V D → Fin 3 → Option (Ag V D)
  | .fr x c d, _ => some ⟨x, .nk, .F c d⟩
  | .s1 x p d d' m, j =>
    if j = 1 then (if G.nbr x p = b then none else some ⟨G.nbr x p, .nk, .Sc (G.rev x p) d' m⟩)
    else some ⟨x, .nk, .G1 p d⟩
  | .s2 x p c d d' m, j =>
    if j = 2 then some ⟨G.nbr x p, .nk, .Sc (G.rev x p) d' m⟩ else some ⟨x, .nk, .G2 p c d⟩
  | .fin, _ => none

/-- An agent after its attempt to leave `x` through `p`. -/
noncomputable def gone (G : PortGraph V D) (b : V) (f : Bool) (x : V) (p : Fin D) (md : Md D) :
    Option (Ag V D) :=
  if f then some ⟨x, .fd, md⟩ else if G.nbr x p = b then none
  else some ⟨G.nbr x p, .mvd (G.rev x p), md⟩

/-- A scout after its attempt to return to `x` over the port `p` of `x`. -/
noncomputable def back (G : PortGraph V D) (f : Bool) (x : V) (p : Fin D) (md : Md D) :
    Option (Ag V D) :=
  if f then some ⟨G.nbr x p, .fd, md⟩ else some ⟨x, .mvd p, md⟩

/-- The agents of a triple after the first round. -/
noncomputable def ag1 (G : PortGraph V D) (b : V) (f : Bool) : In V D → Fin 3 → Option (Ag V D)
  | .st T, j => ag0 G b T j
  | .mv (.fr x c d), j =>
    match want d with
    | none => some ⟨x, .nk, .F c d⟩
    | some p => if c then gone G b f x p (.W p d) else if j = 1 then gone G b f x p (.X0 p d)
      else some ⟨x, .nk, .G1 p d⟩
  | .mv (.s1 x p d d' m), j =>
    if j = 1 then (if G.nbr x p = b then none else back G f x p (.Rt (G.rev x p) d' m))
    else if j = 2 then gone G b f x p (.X p d) else some ⟨x, .nk, .G1 p d⟩
  | .mv (.s2 x p c d d' m), j =>
    if j = 2 then back G f x p (.Rt (G.rev x p) d' m) else some ⟨x, .nk, .G2 p c d⟩
  | .mv .fin, _ => none

/-- An agent after the second round. -/
noncomputable def up (a : Ag V D) : Ag V D :=
  match a.ef with
  | .nk => ⟨a.pos, .nk, a.md⟩
  | .fd => ⟨a.pos, .nk, act1 none true a.md⟩
  | .mvd q => ⟨a.pos, .nk, act1 (some q) false a.md⟩

/-- The mode does not change in the second round. -/
def stay (md : Md D) : Prop := ∀ en fl, act1 en fl md = md

/-- What is seen of the agents `A` at `y`. -/
def look (A : Fin 3 → Option (Ag V D)) (y : V) (j : Fin 3) : Option (Md D) :=
  match A j with
  | some a => if a.pos = y then some a.md else none
  | none => none

/-- A node has a name. -/
def nmd (bd : V → Option (Nm D)) (x : V) : Prop := ∃ π, bd x = some π

/-- The triple is well placed. -/
def SV (G : PortGraph V D) (b : V) (bd : V → Option (Nm D)) : Tr V D → Prop
  | .fr x c d => bd x = some d.cur ∧ ∀ p, want d = some p → p.val < G.degree x ∧
      (c = true → G.nbr x p ≠ b ∧ nmd bd (G.nbr x p))
  | .s1 x p _ _ _ => p.val < G.degree x ∧ nmd bd x ∧ (G.nbr x p ≠ b → nmd bd (G.nbr x p))
  | .s2 x p _ _ _ _ => p.val < G.degree x ∧ nmd bd x ∧ G.nbr x p ≠ b ∧ nmd bd (G.nbr x p)
  | .fin => True

/-- A named node is not the black hole. -/
theorem BOK.ne {G : PortGraph V D} {h b : V} {bd : V → Option (Nm D)} (H : BOK G h b bd) {x : V}
    (hx : nmd bd x) : x ≠ b := by
  rintro rfl; obtain ⟨π, hπ⟩ := hx; rw [H.bb] at hπ; cases hπ

/-- What an agent sees of the other triple. -/
theorem lk_oth (A : Bool → Fin 3 → Option (Ag V D)) (y : V) (t : Bool) (j j' : Fin 3) :
    lk (fun σ => A σ.1 σ.2) y (t, j) (!t, j') = look (A (!t)) y j' := by
  have : ((!t, j') : Seat) ≠ (t, j) := by intro e; cases t <;> simp at e
  simp only [lk, ite_eq_right this, look]

/-- What an agent sees of its own triple. -/
theorem lk_own (A : Bool → Fin 3 → Option (Ag V D)) (y : V) (t : Bool) (j j' : Fin 3) :
    lk (fun σ => A σ.1 σ.2) y (t, j) (t, j') = if j' = j then none else look (A t) y j' := by
  by_cases h : j' = j
  · simp [lk, h]
  · have : ((t, j') : Seat) ≠ (t, j) := by simp [h]
    simp only [lk, ite_eq_right this, look, ite_eq_right h]

/-! ### What the other triple shows -/

/-- The leader waiting at `(y, p)` is seen as `stnO` says. -/
theorem stn_eq (G : PortGraph V D) (b : V) (O : Tr V D) (y : V) (p : Fin D) :
    stn (look (ag0 G b O) y 0) p = stnO O y p := by
  cases O with
  | fr x c d => by_cases h : x = y <;> simp [look, ag0, stn, stnO, h]
  | s1 x p' d d' m => by_cases h : x = y <;> simp [look, ag0, stn, stnO, h]
  | s2 x p' c d d' m => by_cases h : x = y <;> simp [look, ag0, stn, stnO, h]
  | fin => simp [look, ag0, stn, stnO]

/-- The persistent leader that wants `(y, p)` is seen as `perO` says. -/
theorem per_eq (G : PortGraph V D) (b : V) (O : Tr V D) (y : V) (p : Fin D) :
    per (look (ag0 G b O) y 0) p = perO O y p := by
  cases O with
  | fr x c d => by_cases h : x = y <;> simp [look, ag0, per, perO, h]
  | s1 x p' d d' m => by_cases h : x = y <;> simp [look, ag0, per, perO, h]
  | s2 x p' c d d' m => by_cases h : x = y <;> simp [look, ag0, per, perO, h]
  | fin => simp [look, ag0, per, perO]

/-- The scouts at `y` that came through `p` are seen as `scoO` says. -/
theorem sc_eq (G : PortGraph V D) (b : V) (O : Tr V D) (y : V) (p : Fin D) :
    (sc1 (look (ag0 G b O) y 1) p).or (sc1 (look (ag0 G b O) y 2) p) = scoO G b O y p := by
  cases O with
  | fr x c d => by_cases h : x = y <;> simp [look, ag0, sc1, scoO, h]
  | s1 x p' d d' m =>
    by_cases h0 : G.nbr x p' = b <;> by_cases h : G.nbr x p' = y <;> by_cases h' : x = y <;>
      by_cases h2 : G.rev x p' = p <;> simp_all [look, ag0, sc1, scoO]
  | s2 x p' c d d' m =>
    by_cases h : G.nbr x p' = y <;> by_cases h' : x = y <;>
      by_cases h2 : G.rev x p' = p <;> simp_all [look, ag0, sc1, scoO]
  | fin => simp [look, ag0, sc1, scoO]

/-- Crossing is symmetric. -/
theorem crs_symm {G : PortGraph V D} {b : V} {bd : V → Option (Nm D)} {T O : Tr V D}
    (hT : SV G b bd T) (h : crs G T O) : crs G O T := by
  cases T <;> cases O <;> simp only [crs] at h ⊢
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨(G.rev_spec _ _ hT.1).symm, (rev_rev G _ _ hT.1).symm⟩

/-- The leader sees the first scout of the other triple at its port exactly when the scouts
crossed. -/
theorem crs_scout {G : PortGraph V D} {b : V} {bd : V → Option (Nm D)} {O : Tr V D}
    (hO : SV G b bd O) {x : V} {p : Fin D} {d d' : Dt D} {m : Option (Dt D)} (hx : x ≠ b)
    (hp : p.val < G.degree x) :
    (sc1 (look (ag0 G b O) x 1) p).isSome = true ↔ crs G (.s1 x p d d' m) O := by
  cases O with
  | fr x' c e => by_cases h : x' = x <;> simp [look, ag0, sc1, crs, h]
  | s1 x' p' e e' m' =>
    simp only [crs]
    constructor
    · intro h
      by_cases h0 : G.nbr x' p' = b
      · simp [look, ag0, sc1, h0] at h
      by_cases h1 : G.nbr x' p' = x
      · by_cases h2 : G.rev x' p' = p
        · subst h1 h2; exact ⟨(G.rev_spec _ _ hO.1).symm, (rev_rev G _ _ hO.1).symm⟩
        · simp [look, ag0, sc1, h2, h1, hx] at h
      · simp [look, ag0, sc1, h0, h1] at h
    · rintro ⟨rfl, rfl⟩
      simp [look, ag0, sc1, G.rev_spec _ _ hp, rev_rev G _ _ hp, hx]
  | s2 x' p' c e e' m' => by_cases h : x' = x <;> simp [look, ag0, sc1, crs, h]
  | fin => simp [look, ag0, sc1, crs]

/-- Without a crossing, the first scout does not find a leader of the other triple waiting at its
return port. -/
theorem exs_eq (G : PortGraph V D) (b : V) (O : Tr V D) {x : V} {p : Fin D} {d d' : Dt D}
    {m : Option (Dt D)} (h : ¬ crs G (.s1 x p d d' m) O) :
    exs (look (ag0 G b O) (G.nbr x p) 0) (G.rev x p) = none := by
  cases O with
  | fr x' c e => by_cases h : x' = G.nbr x p <;> simp [look, ag0, exs, h]
  | s1 x' p' e e' m' =>
    simp only [crs, not_and] at h
    by_cases h1 : x' = G.nbr x p
    · simp [look, ag0, exs, h1, h h1]
    · simp [look, ag0, exs, h1]
  | s2 x' p' c e e' m' => by_cases h : x' = G.nbr x p <;> simp [look, ag0, exs, h]
  | fin => simp [look, ag0, exs]

/-! ### The first round -/

/-- An agent that waits is described by its node and its new mode. -/
theorem mat_wait (G : PortGraph V D) (b x : V) (en : Option (Fin D)) (m : Fin D → Bool)
    (md : Md D) : Mat (some ⟨x, .nk, md⟩) md (dafter G b x en m .wait) := by
  simp [Mat, dafter, Ef.ok]

/-- An agent that goes through `p` is described by `gone`. -/
theorem mat_go (G : PortGraph V D) (b x : V) (en : Option (Fin D)) (m : Fin D → Bool)
    (md : Md D) {p : Fin D} (hp : p.val < G.degree x) :
    Mat (gone G b (m p) x p md) md (dafter G b x en m (.go p)) := by
  cases hm : m p <;> by_cases h : G.nbr x p = b <;> simp [gone, Mat, dafter, Ef.ok, hp, hm, h]

/-- A scout that returns is described by `back`. -/
theorem mat_back (G : PortGraph V D) (b x : V) (en : Option (Fin D)) (m : V → Fin D → Bool)
    (hs : ∀ x p, p.val < G.degree x → m (G.nbr x p) (G.rev x p) = m x p)
    (md : Md D) {p : Fin D} (hp : p.val < G.degree x) (hx : x ≠ b) :
    Mat (back G (m x p) x p md) md
      (dafter G b (G.nbr x p) en (m (G.nbr x p)) (.go (G.rev x p))) := by
  have := mat_go G b (G.nbr x p) en (m (G.nbr x p)) md (G.rev_valid x p hp)
  rw [gone, G.rev_spec x p hp, rev_rev G x p hp, hs x p hp, ite_eq_right hx] at this
  exact this

/-- The seats of the cycle: the first scouts change the triple when they cross. -/
noncomputable def sw (C : Prop) : Seat ≃ Seat where
  toFun σ := if C ∧ σ.2 = 1 then (!σ.1, σ.2) else σ
  invFun σ := if C ∧ σ.2 = 1 then (!σ.1, σ.2) else σ
  left_inv σ := by
    obtain ⟨t, j⟩ := σ
    by_cases h : C ∧ j = 1 <;> simp [h]
  right_inv σ := by
    obtain ⟨t, j⟩ := σ
    by_cases h : C ∧ j = 1 <;> simp [h]

/-- **The first round**, for one agent: its new seat, mode, node and failure flag are those of the
decision of its triple, and it does not terminate. -/
theorem act0_ok {G : PortGraph V D} {b : V} {bd : V → Option (Nm D)} {T O : Tr V D}
    (hbb : bd b = none) (hT : SV G b bd T) (hO : SV G b bd O) (m : V → Fin D → Bool)
    (hs : ∀ x p, p.val < G.degree x → m (G.nbr x p) (G.rev x p) = m x p)
    (t : Bool) (j : Fin 3)
    (a : Ag V D) (ha : ag0 G b T j = some a) (en : Option (Fin D)) (S' : Seat → Option (Ag V D))
    (hS1 : ∀ j, S' (t, j) = ag1 G b (fe m T) (int G b bd T O) j)
    (hS2 : ∀ j, S' (!t, j) = ag1 G b (fe m O) (int G b bd O T) j) :
    let r := act0 (t, j) (look (ag0 G b O) a.pos 0) (look (ag0 G b O) a.pos 1)
      (look (ag0 G b O) a.pos 2) (G.degree a.pos) ((bd a.pos).getD []) a.md
    r.1 = sw (crs G T O) (t, j) ∧
      Mat (S' (sw (crs G T O) (t, j))) r.2.1 (dafter G b a.pos en (m a.pos) r.2.2) ∧
      ∀ out, r.2.2 ≠ .stop out := by
  have hnb : ∀ x, nmd bd x → x ≠ b := by
    rintro x ⟨π, hπ⟩ rfl; rw [hbb] at hπ; cases hπ
  cases T with
  | fin => simp [ag0] at ha
  | fr x c d =>
    have hc : ¬ crs G (.fr x c d) O := by cases O <;> simp [crs]
    have e1 : sw (crs G (.fr x c d) O) (t, j) = (t, j) := by simp [sw, hc]
    rw [e1, hS1]
    simp only [ag0, Option.some.injEq] at ha
    subst ha
    simp only [act0, stn_eq, sc_eq, per_eq, int]
    cases hw : want d with
    | none => simp only [ag1, ag0]; exact ⟨trivial, mat_wait .., by simp⟩
    | some p =>
      have hp := (hT.2 p hw).1
      have hfe : fe m (.fr x c d) = m x p := by simp [fe, hw]
      have key : ∀ I : Seat × Md D × Action D,
          I = (if c then ((t, j), .W p d, .go p) else if j = 1 then ((t, j), .X0 p d, .go p)
            else ((t, j), .G1 p d, .wait)) →
          I.1 = (t, j) ∧ Mat (ag1 G b (fe m (.fr x c d)) (.mv (.fr x c d)) j) I.2.1
            (dafter G b x en (m x) I.2.2) ∧ ∀ out, I.2.2 ≠ .stop out := by
        rintro I rfl
        simp only [ag1, hw, hfe]
        by_cases h1 : c = true
        · simp only [ite_eq_left h1]; exact ⟨trivial, mat_go _ _ _ _ _ _ hp, by simp⟩
        · simp only [ite_eq_right h1]
          by_cases h2 : j = 1
          · simp only [ite_eq_left h2]; exact ⟨trivial, mat_go _ _ _ _ _ _ hp, by simp⟩
          · simp only [ite_eq_right h2]; exact ⟨trivial, mat_wait .., by simp⟩
      simp only
      by_cases hP : d.isP = true
      · simp only [ite_eq_left hP]
        cases h1 : stnO O x p with
        | some e => simp only [ag1, ag0]; exact ⟨trivial, mat_wait .., by simp⟩
        | none =>
          cases h2 : scoO G b O x p with
          | some e => simp only [ag1, ag0]; exact ⟨trivial, mat_wait .., by simp⟩
          | none => exact key _ rfl
      · simp only [ite_eq_right hP]
        by_cases h1 : (stnO O x p).isSome = true ∨ (scoO G b O x p).isSome = true ∨
            (perO O x p).isSome = true
        · simp only [ite_eq_left h1, ag1, ag0]; exact ⟨trivial, mat_wait .., by simp⟩
        · simp only [ite_eq_right h1]; exact key _ rfl
  | s1 x p d d' mm =>
    have hp := hT.1
    have hx := hnb x hT.2.1
    have hsc := crs_scout (d := d) (d' := d') (m := mm) hO hx hp
    by_cases hc : crs G (.s1 x p d d' mm) O
    · -- crossing
      have hc' := crs_symm hT hc
      have hi : int G b bd (.s1 x p d d' mm) O = .st (.fr x true d) := by
        simp only [int, ite_eq_left hc]
      by_cases hj : j = 1
      · subst hj
        have e1 : sw (crs G (.s1 x p d d' mm) O) (t, 1) = (!t, 1) := by simp [sw, hc]
        rw [e1, hS2]
        cases O with
        | s1 x' p' e e' m' =>
          have hi' : int G b bd (.s1 x' p' e e' m') (.s1 x p d d' mm) = .st (.fr x' true e) := by
            simp only [int, ite_eq_left hc']
          rw [hi']
          obtain ⟨rfl, rfl⟩ := hc
          have hy := hnb _ hO.2.1
          simp only [ag0, ite_true, ite_eq_right hy, Option.some.injEq] at ha
          subst ha
          simp only [act0, look, ag0, exs, ag1]
          simp only [show ((0 : Fin 3) = 1) = False by decide, ite_false, ite_true]
          exact ⟨trivial, mat_wait .., by simp⟩
        | _ => simp [crs] at hc
      · have e1 : sw (crs G (.s1 x p d d' mm) O) (t, j) = (t, j) := by simp [sw, hj]
        rw [e1, hS1, hi]
        simp only [ag0, ite_eq_right hj, Option.some.injEq] at ha
        subst ha
        simp only [act0, ite_eq_left (hsc.2 hc), ag1, ag0]
        exact ⟨trivial, mat_wait .., by simp⟩
    · have e1 : sw (crs G (.s1 x p d d' mm) O) (t, j) = (t, j) := by simp [sw, hc]
      have hi : int G b bd (.s1 x p d d' mm) O = .mv (.s1 x p ((perO O x p).getD d) d'
          ((perO O (G.nbr x p) (G.rev x p)).or mm)) := by simp only [int, ite_eq_right hc]
      rw [e1, hS1, hi]
      by_cases hj : j = 1
      · subst hj
        by_cases hy : G.nbr x p = b
        · simp [ag0, hy] at ha
        simp only [ag0, ite_true, ite_eq_right hy, Option.some.injEq] at ha
        subst ha
        simp only [act0, ite_true, exs_eq G b O hc, per_eq, ag1, ite_eq_right hy, fe]
        exact ⟨trivial, mat_back _ _ _ _ _ hs _ hp hx, by simp⟩
      · simp only [ag0, ite_eq_right hj, Option.some.injEq] at ha
        subst ha
        simp only [act0, ite_eq_right (fun h => hc (hsc.1 h)), per_eq, ag1, ite_eq_right hj, fe]
        by_cases hj2 : j = 2
        · simp only [ite_eq_left hj2]; exact ⟨trivial, mat_go _ _ _ _ _ _ hp, by simp⟩
        · simp only [ite_eq_right hj2]; exact ⟨trivial, mat_wait .., by simp⟩
  | s2 x p c d d' mm =>
    have hp := hT.1
    have hx := hnb x hT.2.1
    have hc : ¬ crs G (.s2 x p c d d' mm) O := by cases O <;> simp [crs]
    have e1 : sw (crs G (.s2 x p c d d' mm) O) (t, j) = (t, j) := by simp [sw, hc]
    rw [e1, hS1]
    simp only [int]
    by_cases hj : j = 2
    · subst hj
      simp only [ag0, ite_true, Option.some.injEq] at ha
      subst ha
      simp only [act0, show ((2 : Fin 3) = 1) = False by decide, ite_false, per_eq, ag1, ite_true,
        fe]
      exact ⟨trivial, mat_back _ _ _ _ _ hs _ hp hx, by simp⟩
    · simp only [ag0, ite_eq_right hj, Option.some.injEq] at ha
      subst ha
      simp only [act0, per_eq, ag1, ite_eq_right hj]
      exact ⟨trivial, mat_wait .., by simp⟩

/-! ### The second round -/

/-- After the first round only an agent that tried to move is in a mode that changes. -/
theorem ag1_stay {G : PortGraph V D} {b : V} {f : Bool} {I : In V D} {j : Fin 3} {a : Ag V D}
    (h : ag1 G b f I j = some a) (he : a.ef = .nk) : stay a.md := by
  have h0 : ∀ T, ag0 G b T j = some a → stay a.md := by
    intro T h
    cases T <;> simp only [ag0] at h <;> (try split_ifs at h) <;> cases h <;> intro en fl <;> rfl
  have hg : ∀ f x p md, gone G b f x p md = some a → a.ef ≠ .nk := by
    intro f x p md h
    unfold gone at h
    split_ifs at h <;> cases h <;> simp
  have hk : ∀ f x p md, back G f x p md = some a → a.ef ≠ .nk := by
    intro f x p md h
    unfold back at h
    split_ifs at h <;> cases h <;> simp
  cases I with
  | st T => exact h0 T h
  | mv T =>
    cases T with
    | fin => simp [ag1] at h
    | fr x c d =>
      simp only [ag1] at h
      cases hw : want d with
      | none => rw [hw] at h; cases h; intro en fl; rfl
      | some p =>
        rw [hw] at h
        simp only at h
        split_ifs at h
        · exact absurd he (hg _ _ _ _ h)
        · exact absurd he (hg _ _ _ _ h)
        · cases h; intro en fl; rfl
    | s1 x p d d' m =>
      simp only [ag1] at h
      split_ifs at h
      · exact absurd he (hk _ _ _ _ h)
      · exact absurd he (hg _ _ _ _ h)
      · cases h; intro en fl; rfl
    | s2 x p c d d' m =>
      simp only [ag1] at h
      split_ifs at h
      · exact absurd he (hk _ _ _ _ h)
      · cases h; intro en fl; rfl

/-- The second round gives the mode `up`. -/
theorem act1_up {a : Ag V D} (h : a.ef = .nk → stay a.md) {en : Option (Fin D)} {fl : Bool}
    (hok : a.ef.ok en fl) : act1 en fl a.md = (up a).md := by
  obtain ⟨x, ef, md⟩ := a
  cases ef with
  | nk => exact h rfl en fl
  | fd =>
    simp only [Ef.ok] at hok; subst hok
    cases md <;> rfl
  | mvd q => simp only [Ef.ok] at hok; obtain ⟨rfl, rfl⟩ := hok; rfl

/-- The second round moves nobody. -/
theorem up_pos (a : Ag V D) : (up a).pos = a.pos := by
  obtain ⟨x, ef, md⟩ := a; cases ef <;> rfl

/-- After the second round nothing about the last move is kept. -/
theorem up_ef (a : Ag V D) : (up a).ef = .nk := by
  obtain ⟨x, ef, md⟩ := a; cases ef <;> rfl

/-- The names written in the second round are right. -/
def NOK (G : PortGraph V D) (h b : V) (bd : V → Option (Nm D)) (S : Sp V D) : Prop :=
  ∀ σ a, S σ = some a → a.pos ≠ b ∧
    (bd a.pos = none → ∃ π, cand a.md = some π ∧ follow (net G) h π = some a.pos)

/-- **The second round.** -/
theorem round2 {G : PortGraph V D} {h b : V} {c : DConfig V ℕ D 6} {S : Sp V D}
    {bd : V → Option (Nm D)} (R : Rel G b c S 1 bd) (m : V → Fin D → Bool)
    (hst : ∀ σ a, S σ = some a → a.ef = .nk → stay a.md) (hN : NOK G h b bd S)
    (hf : ∀ x π, bd x = some π → follow (net G) h π = some x) (hbb : bd b = none) :
    ∃ bd', Rel G b (dround G b m .whiteboards .blind (prot D) c) (fun σ => (S σ).map up) 2 bd' ∧
      (∀ x, bd' x = bd x ∨ ∃ σ a, S σ = some a ∧ a.pos = x ∧
        bd' x = (bd a.pos).or (cand a.md)) ∧
      Ext bd bd' ∧ (∀ x π, bd' x = some π → follow (net G) h π = some x) ∧ bd' b = none ∧
      ∀ σ a, S σ = some a → nmd bd' a.pos := by
  obtain ⟨bd', R', h1, h2, -⟩ := round_rel R m (fun σ => (S σ).map up) (Equiv.refl _)
    (fun σ hσ => by simp [hσ]) (fun σ a hσ en fl hok => by
      simp only [rl, rule, Equiv.refl_apply, hσ, Option.map_some]
      refine ⟨trivial, ?_, by simp⟩
      simp only [Mat, dafter]
      refine ⟨trivial, up_pos a, (act1_up (hst σ a hσ) hok).symm, ?_⟩
      rw [up_ef]; trivial)
  have hw : ∀ σ a en fl, (rl G S 1 bd σ a en fl).2.2.1 = (bd a.pos).or (cand a.md) :=
    fun _ _ _ _ => rfl
  refine ⟨bd', R', ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    rcases h1 x with e | ⟨σ, a, en, fl, hσ, e', -, e⟩
    · exact Or.inl e
    · exact Or.inr ⟨σ, a, hσ, e', e⟩
  · intro x π hx
    rcases h1 x with e | ⟨σ, a, en, fl, hσ, rfl, -, e⟩
    · rw [e, hx]
    · rw [e, hw, hx]; rfl
  · intro x π hx
    rcases h1 x with e | ⟨σ, a, en, fl, hσ, rfl, -, e⟩
    · rw [e] at hx; exact hf x π hx
    · rw [e, hw] at hx
      cases hb : bd a.pos with
      | some π' => rw [hb] at hx; cases hx; exact hf _ _ hb
      | none =>
        obtain ⟨π', c1, c2⟩ := (hN σ a hσ).2 hb
        rw [hb, c1] at hx; cases hx; exact c2
  · rcases h1 b with e | ⟨σ, a, en, fl, hσ, e', -, -⟩
    · rw [e, hbb]
    · exact absurd e' (hN σ a hσ).1
  · intro σ a hσ
    obtain ⟨σ', a', en, fl, hσ', e', -, e⟩ := h2 σ a hσ
    rw [hw, e'] at e
    cases hb : bd a.pos with
    | some π => rw [hb] at e; exact ⟨π, e⟩
    | none =>
      obtain ⟨π, c1, -⟩ := (hN σ' a' hσ').2 (by rw [e', hb])
      rw [hb, c1] at e; exact ⟨π, e⟩

end

section

variable {D : ℕ} {V : Type*} [Fintype V] [DecidableEq V]

/-! ### The third round -/

/-- The decision of a triple is well placed. -/
def SVI (G : PortGraph V D) (b : V) (bd : V → Option (Nm D)) : In V D → Prop
  | .st (.fr x _ _) => nmd bd x
  | .st .fin => True
  | .st _ => False
  | .mv T => SV G b bd T

/-- The decision of a well-placed triple is well placed. -/
theorem int_svi {G : PortGraph V D} {b : V} {bd : V → Option (Nm D)} {T : Tr V D} (O : Tr V D)
    (hT : SV G b bd T) : SVI G b bd (int G b bd T O) := by
  cases T with
  | fin => exact trivial
  | fr x c d =>
    have hx : nmd bd x := ⟨_, hT.1⟩
    simp only [int]
    cases want d with
    | none => exact hx
    | some p =>
      simp only
      split_ifs
      · cases stnO O x p with
        | some e => exact hx
        | none => cases scoO G b O x p with
          | some e => exact hx
          | none => exact hT
      · exact hx
      · exact hT
  | s1 x p d d' m =>
    simp only [int]
    split_ifs
    · exact hT.2.1
    · exact hT
  | s2 x p c d d' m => exact hT

/-- The triple after a cycle, from its decision and the failure of its edge. -/
noncomputable def aftf (G : PortGraph V D) (b : V) (bd : V → Option (Nm D)) (f : Bool) :
    In V D → Option (Tr V D)
  | .st T => some T
  | .mv T => nxt G b bd f T

/-- **The third round**, for one agent: either it waits in the seat of the next triple, or it is
the leader, terminates, and its port leads to the black hole. -/
theorem act2_ok {G : PortGraph V D} {b : V} {bd : V → Option (Nm D)} (hG : NoLoops G) {I : In V D}
    (hI : SVI G b bd I) (f : Bool) (t : Bool) (j : Fin 3) :
    let A := fun j => (ag1 G b f I j).map up
    (A j = none → ag0 G b ((aftf G b bd f I).getD .fin) j = none) ∧
    ∀ a, A j = some a →
      let r := act2 (t, j) (if 0 = j then none else look A a.pos 0)
        (if 1 = j then none else look A a.pos 1) (if 2 = j then none else look A a.pos 2)
        (G.degree a.pos) ((bd a.pos).getD []) a.md
      (r.2 = .wait ∧ ag0 G b ((aftf G b bd f I).getD .fin) j = some ⟨a.pos, .nk, r.1⟩ ∧
        (j = 0 → aftf G b bd f I ≠ none)) ∨
      (aftf G b bd f I = none ∧ ∃ p, r.2 = .stop [p] ∧ p.val < G.degree a.pos ∧ G.nbr a.pos p = b)
    := by
  intro A
  cases I with
  | st T =>
    cases T with
    | fin => simp [A, ag1, ag0, aftf]
    | fr x c d =>
      refine ⟨by simp [A, ag1, ag0], fun a ha => ?_⟩
      simp only [A, ag1, ag0, Option.map_some, Option.some.injEq, up] at ha
      subst ha
      left; simp [act2, aftf, ag0]
    | s1 x p d d' m => exact hI.elim
    | s2 x p c d d' m => exact hI.elim
  | mv T =>
    cases T with
    | fin => simp [A, ag1, ag0, aftf, nxt]
    | fr x c d =>
      cases hw : want d with
      | none =>
        refine ⟨by simp [A, ag1, hw], fun a ha => ?_⟩
        simp only [A, ag1, hw, Option.map_some, Option.some.injEq, up] at ha
        subst ha
        left; simp [act2, aftf, ag0, nxt, hw]
      | some p =>
        obtain ⟨hp, hc⟩ := hI.2 p hw
        have hne := hG x p hp
        have hne' := hne.symm
        by_cases hy : G.nbr x p = b
        · have hcf : c = false := by
            cases c with
            | false => rfl
            | true => exact absurd hy (hc rfl).1
          subst hcf
          refine ⟨?_, fun a ha => ?_⟩
          · intro h; revert h
            cases f <;> fin_cases j <;>
              simp [A, ag1, hw, gone, hy, aftf, nxt, ag0]
          · revert ha
            cases f <;> fin_cases j <;>
              simp [A, ag1, hw, gone, hy, aftf, nxt, ag0, up, act1] <;> rintro rfl <;>
              simp [up, act1, act2, look]
        · refine ⟨?_, fun a ha => ?_⟩
          · intro h; revert h
            cases c <;> cases f <;> fin_cases j <;>
              simp [A, ag1, hw, gone, hy, aftf, nxt, ag0]
          · revert ha
            cases c <;> cases f <;> fin_cases j <;>
              simp [A, ag1, hw, gone, hy, aftf, nxt, ag0, up, act1] <;> rintro rfl <;>
              simp [up, act1, act2, look, hne]
    | s1 x p d d' m =>
      have hp := hI.1
      have hne := hG x p hp
      have hne' := hne.symm
      by_cases hy : G.nbr x p = b
      · have hxb : x ≠ b := fun e => hne (hy.trans e.symm)
        refine ⟨?_, fun a ha => ?_⟩
        · intro h; revert h
          cases f <;> fin_cases j <;>
            simp [A, ag1, gone, hy, aftf, nxt, ag0]
        · revert ha
          cases f <;> fin_cases j <;>
            simp [A, ag1, gone, hy, aftf, nxt, ag0, up, act1] <;> rintro rfl <;>
            simp [up, act1, act2, look, hy, hp]
      · refine ⟨?_, fun a ha => ?_⟩
        · intro h; revert h
          cases f <;> fin_cases j <;>
            simp [A, ag1, gone, back, hy, aftf, nxt, ag0]
        · revert ha
          cases f <;> fin_cases j <;>
            simp [A, ag1, gone, back, hy, aftf, nxt, ag0, up, act1] <;> rintro rfl <;>
            simp [up, act1, act2, look, hne]
    | s2 x p c d d' m =>
      have hp := hI.1
      have hne := hG x p hp
      have hne' := hne.symm
      refine ⟨?_, fun a ha => ?_⟩
      · intro h; revert h
        cases f <;> fin_cases j <;>
          simp [A, ag1, back, aftf, nxt, ag0]
      · revert ha
        cases f <;> fin_cases j <;>
          simp [A, ag1, back, aftf, nxt, ag0, up, act1] <;> rintro rfl <;>
          simp [up, act1, act2, look, hne]

/-! ### The names after the first round -/

/-- A path followed by one more port. -/
theorem follow_snoc (G : PortGraph V D) {x : V} {p : Fin D} (hp : p.val < G.degree x) :
    ∀ (π : Nm D) (h : V), follow (net G) h π = some x →
      follow (net G) h (π ++ [p]) = some (G.nbr x p)
  | [], h, e => by
    simp only [follow, Option.some.injEq] at e; subst e
    simp [follow, net, hp]
  | q :: π, h, e => by
    simp only [follow, List.cons_append] at e ⊢
    split_ifs at e ⊢ with hq
    exact follow_snoc G hp π _ e

/-- After the first round every agent is off the black hole, and at a node without a name it
proposes a right name. -/
theorem ag1_nok {G : PortGraph V D} {h b : V} {bd : V → Option (Nm D)} (hB : BOK G h b bd)
    {I : In V D} (hI : SVI G b bd I) (f : Bool) (j : Fin 3) (a : Ag V D)
    (ha : ag1 G b f I j = some a) : a.pos ≠ b ∧
      (bd a.pos = none → ∃ π, cand a.md = some π ∧ follow (net G) h π = some a.pos) := by
  have key : ∀ y, nmd bd y → a.pos = y → a.pos ≠ b ∧
      (bd a.pos = none → ∃ π, cand a.md = some π ∧ follow (net G) h π = some a.pos) := by
    rintro y hy e
    rw [e]
    refine ⟨hB.ne hy, fun h0 => ?_⟩
    obtain ⟨π, hπ⟩ := hy; rw [hπ] at h0; cases h0
  have hg : ∀ f x p md, nmd bd x → (G.nbr x p ≠ b → nmd bd (G.nbr x p)) →
      gone G b f x p md = some a → a.pos ≠ b ∧
      (bd a.pos = none → ∃ π, cand a.md = some π ∧ follow (net G) h π = some a.pos) := by
    intro f x p md h1 h2 h
    unfold gone at h
    split_ifs at h with c1 c2 <;> cases h
    · exact key x h1 rfl
    · exact key _ (h2 c2) rfl
  have hk : ∀ f x p md, nmd bd x → nmd bd (G.nbr x p) →
      back G f x p md = some a → a.pos ≠ b ∧
      (bd a.pos = none → ∃ π, cand a.md = some π ∧ follow (net G) h π = some a.pos) := by
    intro f x p md h1 h2 h
    unfold back at h
    split_ifs at h with c1 <;> cases h
    · exact key _ h2 rfl
    · exact key x h1 rfl
  cases I with
  | st T =>
    cases T with
    | fin => simp [ag1, ag0] at ha
    | fr x c d => simp only [ag1, ag0] at ha; cases ha; exact key x hI rfl
    | s1 x p d d' m => exact hI.elim
    | s2 x p c d d' m => exact hI.elim
  | mv T =>
    cases T with
    | fin => simp [ag1] at ha
    | fr x c d =>
      have hx : nmd bd x := ⟨_, hI.1⟩
      simp only [ag1] at ha
      cases hw : want d with
      | none => rw [hw] at ha; cases ha; exact key x hx rfl
      | some p =>
        obtain ⟨hp, hc⟩ := hI.2 p hw
        rw [hw] at ha
        simp only at ha
        split_ifs at ha with c1 c2
        · exact hg _ _ _ _ hx (fun _ => (hc c1).2) ha
        · unfold gone at ha
          split_ifs at ha with c3 c4 <;> cases ha
          · exact key x hx rfl
          · exact ⟨c4, fun _ => ⟨_, rfl, follow_snoc G hp _ _ (hB.fol _ _ hI.1)⟩⟩
        · cases ha; exact key x hx rfl
    | s1 x p d d' m =>
      simp only [ag1] at ha
      split_ifs at ha with c1 c2 c3
      · exact hk _ _ _ _ hI.2.1 (hI.2.2 c2) ha
      · exact hg _ _ _ _ hI.2.1 hI.2.2 ha
      · cases ha; exact key x hI.2.1 rfl
    | s2 x p c d d' m =>
      simp only [ag1] at ha
      split_ifs at ha with c1
      · exact hk _ _ _ _ hI.2.1 hI.2.2.2 ha
      · cases ha; exact key x hI.2.1 rfl

/-- The decision does not depend on names written later. -/
theorem int_ext {G : PortGraph V D} {b : V} {bd bd' : V → Option (Nm D)} (hE : Ext bd bd')
    {T : Tr V D} (O : Tr V D) (hT : SV G b bd T) : int G b bd' T O = int G b bd T O := by
  cases T with
  | fr x c d => simp only [int, hE _ _ hT.1, hT.1]
  | _ => rfl

/-! ### The cycle -/

/-- The next pair of triples. -/
noncomputable def nx (G : PortGraph V D) (b : V) (bd : V → Option (Nm D)) (m : V → Fin D → Bool)
    (T O : Tr V D) : Option (Tr V D) := aftf G b bd (fe m T) (int G b bd T O)

/-- One round of the protocol. -/
noncomputable abbrev rd (G : PortGraph V D) (b : V) (m : V → Fin D → Bool) (c : DConfig V ℕ D 6) :
    DConfig V ℕ D 6 := dround G b m .whiteboards .blind (prot D) c

/-- **A cycle of three rounds**: the configuration of the pair `T` becomes that of the next pair,
names are only added, everything that terminates is right, and the goal is met when a leader
terminates. -/
theorem cycle_round {G : PortGraph V D} {h b : V} {c : DConfig V ℕ D 6} {bd : V → Option (Nm D)}
    (hG : NoLoops G) (hB : BOK G h b bd) (T : Bool → Tr V D) (hT : ∀ t, SV G b bd (T t))
    (R : Rel G b c (fun σ => ag0 G b (T σ.1) σ.2) 0 bd) (m m1 m2 : V → Fin D → Bool)
    (hs : ∀ x p, p.val < G.degree x → m (G.nbr x p) (G.rev x p) = m x p) :
    ∃ bd', BOK G h b bd' ∧ Ext bd bd' ∧
      (∀ t x c d p, int G b bd' (T t) (T (!t)) = .mv (.fr x c d) → want d = some p →
        fe m (T t) = false → G.nbr x p ≠ b → nmd bd' (G.nbr x p)) ∧
      Rel G b (rd G b m2 (rd G b m1 (rd G b m c)))
        (fun σ => ag0 G b ((nx G b bd' m (T σ.1) (T (!σ.1))).getD .fin) σ.2) 0 bd' ∧
      Sound G b (fun i => match i with
        | 0 => c | 1 => rd G b m c | 2 => rd G b m1 (rd G b m c)
        | _ => rd G b m2 (rd G b m1 (rd G b m c))) ∧
      ((∃ t, nx G b bd' m (T t) (T (!t)) = none) →
        WSolved G b (rd G b m2 (rd G b m1 (rd G b m c)))) := by
  -- first round
  let A1 : Bool → Fin 3 → Option (Ag V D) := fun t j =>
    ag1 G b (fe m (T t)) (int G b bd (T t) (T (!t))) j
  have hcs : ∀ t, crs G (T (!t)) (T t) ↔ crs G (T t) (T (!t)) := fun t =>
    ⟨crs_symm (hT _), crs_symm (hT _)⟩
  have hcs' : crs G (T true) (T false) ↔ crs G (T false) (T true) := hcs false
  obtain ⟨bd1, R1, h1, -, -⟩ := round_rel R m (fun σ => A1 σ.1 σ.2)
    (sw (crs G (T false) (T true)))
    (by
      rintro ⟨t, j⟩ h0
      -- an empty seat stays empty
      have hc0 : ∀ t, crs G (T t) (T (!t)) → ag0 G b (T t) j = none → False := by
        intro t hc h0
        have a1 := hT t
        have a2 := hT (!t)
        cases h3 : T t <;> cases h4 : T (!t) <;> rw [h3, h4] at hc <;> simp only [crs] at hc
        rw [h3] at h0 a1; rw [h4] at a2
        have := hB.ne a2.2.1
        rw [hc.1] at this
        simp only [ag0, ite_eq_right this] at h0
        split_ifs at h0
      by_cases hc : crs G (T t) (T (!t))
      · exact (hc0 t hc h0).elim
      · have e : sw (crs G (T false) (T true)) (t, j) = (t, j) := by
          have : ¬ crs G (T false) (T true) := by
            cases t
            · exact hc
            · exact fun h => hc (hcs'.2 h)
          simp [sw, this]
        rw [e]
        show ag1 _ _ _ _ j = none
        change ag0 G b (T t) j = none at h0
        have a1 := hT t
        cases h3 : T t with
        | fr x c d => rw [h3] at h0; simp [ag0] at h0
        | fin => simp [int, ag1, ag0]
        | s1 x p d d' m' =>
          rw [h3] at h0 hc
          simp only [int, ite_eq_right hc, ag1]
          simp only [ag0] at h0
          split_ifs at h0 with c1 c2
          simp [c1, c2]
        | s2 x p c d d' m' => rw [h3] at h0; simp only [ag0] at h0; split_ifs at h0)
    (by
      rintro ⟨t, j⟩ a ha en fl -
      have hcc : crs G (T false) (T true) = crs G (T t) (T (!t)) := by
        cases t
        · rfl
        · exact propext hcs'.symm
      have := act0_ok hB.bb (hT t) (hT (!t)) m hs t j a ha en (fun σ => A1 σ.1 σ.2)
        (fun _ => rfl) (fun j => by simp only [A1, Bool.not_not])
      rw [hcc]
      simp only [rl, rule, lk_oth (fun t j => ag0 G b (T t) j)]
      exact ⟨this.1, this.2.1, fun out h => absurd h (this.2.2 out)⟩)
  have hbd1 : bd1 = bd := by
    funext x
    rcases h1 x with e | ⟨σ, a, en, fl, -, rfl, -, e⟩
    · exact e
    · exact e
  subst hbd1
  have hSI : ∀ t, SVI G b bd1 (int G b bd1 (T t) (T (!t))) := fun t => int_svi _ (hT t)
  -- second round
  obtain ⟨bd', R2, -, hE, hf, hbb, hn⟩ := round2 R1 m1 (fun σ a h => ag1_stay h)
    (fun σ a h => ag1_nok hB (hSI σ.1) _ _ a h) hB.fol hB.bb
  have hB' : BOK G h b bd' := ⟨hE _ _ hB.root, hf, hbb⟩
  have hT' : ∀ t, SV G b bd' (T t) := by
    intro t
    have := hT t
    have hE' : ∀ x, nmd bd1 x → nmd bd' x := fun x ⟨π, h⟩ => ⟨π, hE _ _ h⟩
    revert this
    cases T t with
    | fin => exact id
    | fr x c d => exact fun h => ⟨hE _ _ h.1, fun p hp => ⟨(h.2 p hp).1, fun hc =>
        ⟨((h.2 p hp).2 hc).1, hE' _ ((h.2 p hp).2 hc).2⟩⟩⟩
    | s1 x p d d' m' => exact fun h => ⟨h.1, hE' _ h.2.1, fun e => hE' _ (h.2.2 e)⟩
    | s2 x p c d d' m' => exact fun h => ⟨h.1, hE' _ h.2.1, h.2.2.1, hE' _ h.2.2.2⟩
  have hI' : ∀ t, int G b bd' (T t) (T (!t)) = int G b bd1 (T t) (T (!t)) := fun t =>
    int_ext hE _ (hT t)
  have hA2 : ∀ t j, (fun σ : Seat => (A1 σ.1 σ.2).map up) (t, j) =
      (ag1 G b (fe m (T t)) (int G b bd' (T t) (T (!t))) j).map up := by
    intro t j; simp only [A1, hI']
  -- third round
  have h3 := fun t j => act2_ok (bd := bd') hG (int_svi (T (!t)) (hT' t)) (fe m (T t)) t j
  have hown : ∀ y t j j', lk (fun σ : Seat => (A1 σ.1 σ.2).map up) y (t, j) (t, j') =
      if j' = j then none else look (fun j =>
        (ag1 G b (fe m (T t)) (int G b bd' (T t) (T (!t))) j).map up) y j' := by
    intro y t j j'
    rw [lk_own (fun t j => (A1 t j).map up)]
    simp only [A1, hI']
  have hmat : ∀ σ a, (A1 σ.1 σ.2).map up = some a → ∀ en fl,
      Mat (ag0 G b ((nx G b bd' m (T σ.1) (T (!σ.1))).getD .fin) σ.2)
        (rl G (fun σ : Seat => (A1 σ.1 σ.2).map up) 2 bd' σ a en fl).2.1
        (dafter G b a.pos en (m2 a.pos)
          (rl G (fun σ : Seat => (A1 σ.1 σ.2).map up) 2 bd' σ a en fl).2.2.2) ∧
      ∀ out, (rl G (fun σ : Seat => (A1 σ.1 σ.2).map up) 2 bd' σ a en fl).2.2.2 = .stop out →
        follow (net G) a.pos out = some b := by
    rintro ⟨t, j⟩ a ha en fl
    have ha' := ha
    change (fun σ : Seat => (A1 σ.1 σ.2).map up) (t, j) = _ at ha'
    rw [hA2] at ha'
    simp only [rl, rule, hown]
    rcases (h3 t j).2 a ha' with ⟨e1, e2, -⟩ | ⟨e1, p, e2, e3, e4⟩
    · rw [e1]
      refine ⟨?_, fun out h => by cases h⟩
      simp only [nx]; rw [e2]; exact mat_wait ..
    · rw [e2]
      refine ⟨?_, fun out h => ?_⟩
      · simp only [nx]; rw [e1]; simp [Mat, dafter, ag0]
      · cases h; simp [follow, net, e3, e4]
  obtain ⟨bd2, R3, h1', -, hW⟩ := round_rel R2 m2
    (fun σ => ag0 G b ((nx G b bd' m (T σ.1) (T (!σ.1))).getD .fin) σ.2) (Equiv.refl _)
    (by
      rintro ⟨t, j⟩ h0
      change (fun σ : Seat => (A1 σ.1 σ.2).map up) (t, j) = _ at h0
      rw [hA2] at h0; exact (h3 t j).1 h0)
    (fun σ a ha en fl _ => ⟨rfl, hmat σ a ha en fl⟩)
  have hbd2 : bd2 = bd' := by
    funext x
    rcases h1' x with e | ⟨σ, a, en, fl, -, rfl, -, e⟩
    · exact e
    · exact e
  subst hbd2
  refine ⟨bd2, hB', hE, ?_, R3, ?_, ?_⟩
  · intro t x c d p hi hw hfe hy
    have h5 : A1 t 1 = some ⟨G.nbr x p, .mvd (G.rev x p), if c then .W p d else .X0 p d⟩ := by
      simp only [A1, ← hI', hi, ag1, hw, hfe]
      cases c <;> simp [gone, hy]
    exact hn (t, 1) _ h5
  · intro i j out hd
    match i with
    | 0 => exact R.2.2 _ _ hd
    | 1 => exact R1.2.2 _ _ hd
    | 2 => exact R2.2.2 _ _ hd
    | _ + 3 => exact R3.2.2 _ _ hd
  · rintro ⟨t, hnone⟩
    apply hW
    -- the leader is there and terminates
    cases h6 : (A1 t 0).map up with
    | none =>
      exfalso
      have h7 : A1 t 0 = none := by simpa using h6
      simp only [A1, ← hI'] at h7
      simp only [nx] at hnone
      cases hi : int G b bd2 (T t) (T (!t)) with
      | st T' => rw [hi] at hnone; cases hnone
      | mv T' =>
        rw [hi] at hnone h7
        have := int_svi (T (!t)) (hT' t)
        rw [hi] at this
        cases T' with
        | fin => simp [aftf, nxt] at hnone
        | fr x c d =>
          simp only [aftf, nxt] at hnone
          cases hw : want d with
          | none => rw [hw] at hnone; cases hnone
          | some p => rw [hw] at hnone; simp only at hnone; split_ifs at hnone
        | s1 x p d d' m' => simp [ag1] at h7
        | s2 x p c d d' m' => simp [ag1] at h7
    | some a =>
      refine ⟨(t, 0), a, h6, fun en fl _ => ?_⟩
      have h6' := h6
      change (fun σ : Seat => (A1 σ.1 σ.2).map up) (t, 0) = _ at h6'
      rw [hA2] at h6'
      simp only [rl, rule, hown]
      rcases (h3 t 0).2 a h6' with ⟨-, -, e⟩ | ⟨-, p, e2, -, -⟩
      · exact absurd hnone (e rfl)
      · exact ⟨_, e2⟩

/-! ### The start -/

/-- The seats of the agents. -/
def seat : Seat ≃ Fin 6 where
  toFun σ := ⟨(if σ.1 then 3 else 0) + σ.2.val, by have := σ.2.isLt; split_ifs <;> omega⟩
  invFun i := (decide (3 ≤ i.val), ⟨i.val % 3, Nat.mod_lt _ (by norm_num)⟩)
  left_inv := by decide
  right_inv := by decide

/-- The first two rounds: the home base gets its name and the two triples get their data. -/
theorem start {G : PortGraph V D} {h b : V} (hb : b ≠ h) (m0 m1 : V → Fin D → Bool) :
    ∃ bd, BOK G h b bd ∧
      Rel G b (rd G b m1 (rd G b m0 (dinit (prot D) h .whiteboards 1)))
        (fun σ => ag0 G b (.fr h false (ini σ.1 (G.degree h))) σ.2) 0 bd ∧
      Rel G b (rd G b m0 (dinit (prot D) h .whiteboards 1)) (fun _ => some ⟨h, .nk, .I⟩) 2 bd := by
  have R0 : Rel G b (dinit (prot D) h .whiteboards 1) (fun _ => some ⟨h, .nk, .I⟩) 1
      (fun _ => none) := by
    refine ⟨⟨seat, fun σ => ⟨rfl, rfl, ?_, trivial⟩⟩, fun x => rfl, fun i out h => by cases h⟩
    exact congrArg (fun s : Seat => enc ((s, 1, Md.I) : St D)) (seat.left_inv σ)
  obtain ⟨bd, R1, h1, -, hf, hbb, hn⟩ := round2 (h := h) R0 m0 (fun σ a h _ => by
      cases h; intro en fl; rfl)
    (fun σ a h' => by cases h'; exact ⟨hb.symm, fun _ => ⟨[], rfl, rfl⟩⟩) (fun _ _ h => by cases h)
    rfl
  have hroot : bd h = some [] := by
    obtain ⟨π, hπ⟩ := hn (false, 0) _ rfl
    rcases h1 h with e | ⟨σ, a, ha, -, e⟩
    · rw [hπ] at e; cases e
    · cases ha; exact e
  obtain ⟨bd2, R2, h2, -, -⟩ := round_rel R1 m1
    (fun σ => ag0 G b (.fr h false (ini σ.1 (G.degree h))) σ.2) (Equiv.refl _)
    (fun σ h => by cases h) (fun σ a ha en fl _ => by
      cases ha
      exact ⟨rfl, mat_wait .., fun out h => by cases h⟩)
  have : bd2 = bd := by
    funext x
    rcases h2 x with e | ⟨σ, a, en, fl, -, rfl, -, e⟩
    · exact e
    · exact e
  subst this
  exact ⟨bd2, ⟨hroot, hf, hbb⟩, R2, R1⟩

end

section

variable {D : ℕ} {V : Type*} [Fintype V] [DecidableEq V]

/-! ## Correct data -/

/-- The data is correct at `x`. -/
def DV (G : PortGraph V D) (h : V) (bd : V → Option (Nm D)) (x : V) : Dt D → Prop
  | .P cur deg used par => PV G h bd x cur deg used par
  | .R cur degs K av => RV G bd x cur degs K av

/-- The number of directed edges used by a traversal. -/
def ul : Dt D → ℕ
  | .P _ _ used _ => used.length
  | .R .. => 0

/-- Correct data knows the name of its node. -/
theorem DV.name {G : PortGraph V D} {h : V} {bd : V → Option (Nm D)} {x : V} {d : Dt D}
    (H : DV G h bd x d) : bd x = some d.cur := by
  cases d <;> exact H.1

/-- Correct data stays correct when boards get names. -/
theorem DV.mono {G : PortGraph V D} {h : V} {bd bd' : V → Option (Nm D)} (hE : Ext bd bd')
    {x : V} {d : Dt D} (H : DV G h bd x d) : DV G h bd' x d := by
  cases d with
  | P cur deg used par => exact PV.mono hE H
  | R cur degs K av =>
    obtain ⟨h1, h2, h3, h4, h5⟩ := H
    exact ⟨hE _ _ h1, h2, h3.mono hE, h4, fun e he => (h5 e he).imp fun _ hy => hE _ _ hy⟩

/-- The next port is valid. -/
theorem DV.lt {G : PortGraph V D} {h b : V} {bd : V → Option (Nm D)} (hB : BOK G h b bd) {x : V}
    {d : Dt D} (H : DV G h bd x d) {p : Fin D} (hw : want d = some p) : p.val < G.degree x := by
  cases d with
  | P cur deg used par => have := (want_P hw).1; rw [H.2.1] at this; exact this
  | R cur degs K av =>
    obtain ⟨h1, h2, h3, h4, h5⟩ := H
    rcases want_R hw with ⟨⟨k, hk, hp⟩, -, -⟩ | ⟨π', hk, -, -⟩
    · obtain ⟨y, e1, e2⟩ := h3.dg _ hk
      have := hB.inj h1 e1; subst this
      simp only at e2; rw [e2] at hp; exact hp
    · obtain ⟨y, e1, e2, -⟩ := h3.ed _ hk
      have := hB.inj h1 e1; subst this; exact e2

/-- Correct data always has a next port, because the black hole has not been visited. -/
theorem DV.want {G : PortGraph V D} {h b : V} {bd : V → Option (Nm D)} (hB : BOK G h b bd)
    (hG : (footprint G).Connected) {x : V} {d : Dt D} (H : DV G h bd x d) :
    ∃ p, DynamicWhiteboardsUpper.want d = some p := by
  cases d with
  | P cur deg used par => exact PV.want hB hG H
  | R cur degs K av => exact want_R_ex H.2.2.2.1

/-- The bound `3 (n + 1)` on the change of the potential by a new edge. -/
def N3 (V : Type*) [Fintype V] : ℕ := 3 * (Fintype.card V + 1)

/-- `d'` is not much worse than `d`. -/
def nw (G : PortGraph V D) (h : V) (d' d : Dt D) : Prop :=
  ∀ E E' : V → Fin D → Prop, psi G h E' d' < psi G h E d + N3 V

/-- Changing the edge of the potential costs less than `N3`. -/
theorem DV.nw_self {G : PortGraph V D} {h : V} {bd : V → Option (Nm D)} {x : V} {d : Dt D}
    (H : DV G h bd x d) : nw G h d d := by
  intro E E'
  cases d with
  | P cur deg used par => simp only [psi, N3]; omega
  | R cur degs K av => exact H.psi_lt E E'

/-- The data after crossing the port that it wants. -/
theorem DV.adv {G : PortGraph V D} {h b : V} {bd : V → Option (Nm D)} (hB : BOK G h b bd)
    (hG : (footprint G).Connected) {x : V} {d : Dt D} (H : DV G h bd x d) {p : Fin D}
    (hw : DynamicWhiteboardsUpper.want d = some p) (hn : nmd bd (G.nbr x p)) :
    let d' := DynamicWhiteboardsUpper.adv p ((bd (G.nbr x p)).getD []) (G.rev x p)
      (G.degree (G.nbr x p)) d
    DV G h bd (G.nbr x p) d' ∧ (d.isP = true → ul d < Et G ∧ ul d' = ul d + 1) ∧
      (d.isP = false → ∀ E, psi G h E d' < psi G h E d) := by
  obtain ⟨nm, hnm⟩ := hn
  simp only [hnm, Option.getD_some]
  cases d with
  | P cur deg used par =>
    obtain ⟨h1, h2⟩ := PV.adv hB H hw hnm
    exact ⟨h2, fun _ => ⟨h1, rfl⟩, fun h => by cases h⟩
  | R cur degs K av =>
    obtain ⟨⟨degs', K', av', e, h1⟩, h2⟩ := RV.adv hB hG H hw hnm (G.rev x p)
    refine ⟨?_, fun h => (by cases h), fun _ => h2⟩
    rw [e]; exact h1

/-- The data arriving at `x` from the far end of the port `p`. -/
theorem DV.arr {G : PortGraph V D} {h b : V} {bd : V → Option (Nm D)} (hB : BOK G h b bd)
    (hG : (footprint G).Connected) {x : V} {p : Fin D} (hp : p.val < G.degree x) {d : Dt D}
    (H : DV G h bd (G.nbr x p) d) (hw : DynamicWhiteboardsUpper.want d = some (G.rev x p))
    (hn : nmd bd x) :
    let d' := DynamicWhiteboardsUpper.arr p ((bd x).getD []) (G.degree x) d
    DV G h bd x d' ∧ d'.isP = d.isP ∧ (d.isP = true → ul d < Et G ∧ ul d' = ul d + 1) ∧
      (d.isP = false → ∀ E, psi G h E d' < psi G h E d) := by
  have := H.adv hB hG hw (by rw [G.rev_spec _ _ hp]; exact hn)
  simp only [G.rev_spec _ _ hp, rev_rev G _ _ hp] at this
  simp only [DynamicWhiteboardsUpper.arr, hw, isP_adv]
  exact ⟨this.1, trivial, this.2⟩

/-- Recording a blocked port keeps the data correct and costs less than `N3`. -/
theorem DV.blk {G : PortGraph V D} {h b : V} {bd : V → Option (Nm D)} (hB : BOK G h b bd)
    (hG : (footprint G).Connected) {x : V} {d : Dt D} (H : DV G h bd x d) (p : Fin D) :
    DV G h bd x (blk p d) ∧ nw G h (blk p d) d := by
  cases d with
  | P cur deg used par => exact ⟨H, H.nw_self⟩
  | R cur degs K av =>
    have := RV.blk hB hG H p
    exact ⟨this, fun E E' => this.psi_lt E E'⟩

/-! ## The pair of triples -/

/-- The data that crosses the edge `(x, p)`: at `x`, or at the far end as a message. -/
def WQ (G : PortGraph V D) (h b : V) (bd : V → Option (Nm D)) (tp : Bool) (x : V) (p : Fin D)
    (d d' : Dt D) : Option (Dt D) → Prop
  | none => d.isP = tp ∧ DV G h bd x d ∧ want d = some p ∧ (tp = false → d' = d)
  | some e => tp = true ∧ G.nbr x p ≠ b ∧ e.isP = true ∧ DV G h bd (G.nbr x p) e ∧
      want e = some (G.rev x p)

/-- A correct triple; `tp`: it is the persistent one. -/
def TV (G : PortGraph V D) (h b : V) (bd : V → Option (Nm D)) (tp : Bool) : Tr V D → Prop
  | .fr x c d => d.isP = tp ∧ DV G h bd x d ∧
      (c = true → ∀ p, want d = some p → G.nbr x p ≠ b ∧ nmd bd (G.nbr x p))
  | .s1 x p d d' m => p.val < G.degree x ∧ nmd bd x ∧ (G.nbr x p ≠ b → nmd bd (G.nbr x p)) ∧
      WQ G h b bd tp x p d d' m
  | .s2 x p c d d' m => p.val < G.degree x ∧ nmd bd x ∧ (G.nbr x p ≠ b ∧ nmd bd (G.nbr x p)) ∧
      (if c = true then WQ G h b bd tp x p d d' m
        else tp = true ∧ m = none ∧ d.isP = true ∧ DV G h bd x d)
  | .fin => True

/-- A correct triple is well placed. -/
theorem TV.sv {G : PortGraph V D} {h b : V} {bd : V → Option (Nm D)} (hB : BOK G h b bd)
    {tp : Bool} {T : Tr V D} (H : TV G h b bd tp T) : SV G b bd T := by
  cases T with
  | fr x c d => exact ⟨H.2.1.name, fun p hp => ⟨H.2.1.lt hB hp, fun hc => H.2.2 hc p hp⟩⟩
  | s1 x p d d' m => exact ⟨H.1, H.2.1, H.2.2.1⟩
  | s2 x p c d d' m => exact ⟨H.1, H.2.1, H.2.2.1.1, H.2.2.1.2⟩
  | fin => trivial

/-- A correct triple stays correct when boards get names. -/
theorem TV.mono {G : PortGraph V D} {h b : V} {bd bd' : V → Option (Nm D)} (hE : Ext bd bd')
    {tp : Bool} {T : Tr V D} (H : TV G h b bd tp T) : TV G h b bd' tp T := by
  have hn : ∀ x, nmd bd x → nmd bd' x := fun x ⟨π, h⟩ => ⟨π, hE _ _ h⟩
  have hq : ∀ x p d d' m, WQ G h b bd tp x p d d' m → WQ G h b bd' tp x p d d' m := by
    intro x p d d' m H
    cases m with
    | none => exact ⟨H.1, H.2.1.mono hE, H.2.2⟩
    | some e => exact ⟨H.1, H.2.1, H.2.2.1, H.2.2.2.1.mono hE, H.2.2.2.2⟩
  cases T with
  | fr x c d => exact ⟨H.1, H.2.1.mono hE, fun hc p hp => ⟨(H.2.2 hc p hp).1, hn _ (H.2.2 hc p hp).2⟩⟩
  | s1 x p d d' m => exact ⟨H.1, hn _ H.2.1, fun e => hn _ (H.2.2.1 e), hq _ _ _ _ _ H.2.2.2⟩
  | s2 x p c d d' m =>
    refine ⟨H.1, hn _ H.2.1, ⟨H.2.2.1.1, hn _ H.2.2.1.2⟩, ?_⟩
    have := H.2.2.2
    cases c with
    | true => exact hq _ _ _ _ _ this
    | false => exact ⟨this.1, this.2.1, this.2.2.1, this.2.2.2.mono hE⟩
  | fin => trivial

/-- `(y, q)` is an end of the edge `(x, p)`. -/
def ends (G : PortGraph V D) (x : V) (p : Fin D) (y : V) (q : Fin D) : Prop :=
  (y = x ∧ q = p) ∨ (y = G.nbr x p ∧ q = G.rev x p)

/-- Being an end of an edge is symmetric. -/
theorem ends_symm {G : PortGraph V D} {x : V} {p : Fin D} (hp : p.val < G.degree x) {y : V}
    {q : Fin D} (h : ends G x p y q) : ends G y q x p := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨(G.rev_spec _ _ hp).symm, (rev_rev G _ _ hp).symm⟩

/-- The ends of an edge are valid ports. -/
theorem ends_lt {G : PortGraph V D} {x : V} {p : Fin D} (hp : p.val < G.degree x) {y : V}
    {q : Fin D} (h : ends G x p y q) : q.val < G.degree y := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hp
  · exact G.rev_valid _ _ hp

/-- Two ends of the same edge are ends of each other. -/
theorem ends_trans {G : PortGraph V D} {x : V} {p : Fin D} (hp : p.val < G.degree x) {y z : V}
    {q r : Fin D} (h : ends G x p y q) (h' : ends G y q z r) : ends G x p z r := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact h'
  · rcases h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · exact Or.inl ⟨G.rev_spec _ _ hp, rev_rev G _ _ hp⟩

/-- The triple is split on the edge with the end `(y, q)`. -/
def oc (G : PortGraph V D) (T : Tr V D) (y : V) (q : Fin D) : Prop :=
  match T with
  | .s1 x p _ _ _ => ends G x p y q
  | .s2 x p _ _ _ _ => ends G x p y q
  | _ => False

/-- The two first scouts have just crossed the same edge, without messages. -/
def crn (G : PortGraph V D) (T O : Tr V D) : Prop :=
  crs G T O ∧ (match T with | .s1 _ _ _ _ m => m = none | _ => False) ∧
    match O with | .s1 _ _ _ _ m => m = none | _ => False

/-- The triples are not in each other's way. -/
structure Dis (G : PortGraph V D) (T O : Tr V D) : Prop where
  j1 : ∀ y q, oc G T y q → oc G O y q → crn G T O
  j2 : ∀ x d p, T = .fr x true d → want d = some p → ¬ oc G O x p
  j3 : ∀ x d p, O = .fr x true d → want d = some p → ¬ oc G T x p

/-- The invariant: `P` persists, `R` roams. -/
def Good (G : PortGraph V D) (h b : V) (bd : V → Option (Nm D)) (P R : Tr V D) : Prop :=
  TV G h b bd true P ∧ TV G h b bd false R ∧ Dis G P R

/-- Not being in each other's way is symmetric. -/
theorem Dis.symm {G : PortGraph V D} {h b : V} {bd : V → Option (Nm D)} {tp : Bool} {T O : Tr V D}
    (hB : BOK G h b bd) (hT : TV G h b bd tp T) (H : Dis G T O) : Dis G O T where
  j1 := fun y q h1 h2 => by
    obtain ⟨a, b, c⟩ := H.j1 y q h2 h1
    exact ⟨crs_symm (hT.sv hB) a, c, b⟩
  j2 := H.j3
  j3 := H.j2

/-! ### The potential -/

/-- The data that a triple carries. -/
def eff : Tr V D → Option (Dt D)
  | .fr _ _ d => some d
  | .s1 _ _ d _ m => some (m.getD d)
  | .s2 _ _ _ d _ m => some (m.getD d)
  | .fin => none

/-- The stage of a triple on its edge. -/
def stg : Tr V D → ℕ
  | .fr _ c _ => if c then 1 else 4
  | .s1 .. => 3
  | .s2 _ _ c _ _ _ => if c then 2 else 5
  | .fin => 0

/-- The potential of the persistent triple. -/
def ph (G : PortGraph V D) (T : Tr V D) : ℕ :=
  5 * (Et G - ((eff T).map ul).getD 0) + stg T

/-- The potential of the roaming triple. -/
noncomputable def rh (G : PortGraph V D) (h : V) (E : V → Fin D → Prop) (T : Tr V D) : ℕ :=
  5 * ((eff T).map (psi G h E)).getD 0 + stg T

/-- The edge of a triple. -/
def ed (G : PortGraph V D) (T : Tr V D) (y : V) (q : Fin D) : Prop :=
  match T with
  | .fr x _ d => ∃ p, want d = some p ∧ ends G x p y q
  | T => oc G T y q

/-- The potential of the pair. -/
noncomputable def pot (G : PortGraph V D) (h : V) (P R : Tr V D) : ℕ :=
  5 * N3 V * ph G P + rh G h (ed G P) R

/-! ### One triple alone -/

/-- The conclusion for a persistent triple that tried to move. -/
theorem nxt_P {G : PortGraph V D} {h b : V} {bd : V → Option (Nm D)} (hB : BOK G h b bd)
    (hG : (footprint G).Connected) {T : Tr V D} (H : TV G h b bd true T) (f : Bool)
    (hN : ∀ x c d p, T = .fr x c d → want d = some p → f = false → G.nbr x p ≠ b →
      nmd bd (G.nbr x p)) {T' : Tr V D} (h' : nxt G b bd f T = some T') :
    TV G h b bd true T' ∧ (T ≠ .fin → ph G T' < ph G T ∨ (f = true ∧ T' = T)) := by
  cases T with
  | fin => cases h'; exact ⟨trivial, fun h => absurd rfl h⟩
  | fr x c d =>
    obtain ⟨h1, h2, h3⟩ := H
    obtain ⟨p, hw⟩ := h2.want hB hG
    have hp := h2.lt hB hw
    simp only [nxt, hw] at h'
    cases f with
    | true =>
      simp only [ite_true, bkF, h1, Option.some.injEq] at h'
      subst h'; exact ⟨⟨h1, h2, h3⟩, fun _ => Or.inr ⟨rfl, rfl⟩⟩
    | false =>
      cases c with
      | true =>
        simp only [Bool.false_eq_true, ite_false, ite_true, Option.some.injEq] at h'
        subst h'
        obtain ⟨a1, a2⟩ := h3 rfl p hw
        obtain ⟨b1, b2, -⟩ := h2.adv hB hG hw a2
        obtain ⟨b2, b3⟩ := b2 h1
        refine ⟨⟨by simp [h1], b1, fun h => by cases h⟩, fun _ => Or.inl ?_⟩
        simp only [ph, eff, stg, Option.map_some, Option.getD_some, b3, ite_true,
          Bool.false_eq_true, ite_false]
        omega
      | false =>
        simp only [Bool.false_eq_true, ite_false, Option.some.injEq] at h'
        subst h'
        refine ⟨⟨hp, ⟨_, h2.name⟩, fun hy => hN x _ d p rfl hw rfl hy, h1, h2, hw, fun h => by cases h⟩,
          fun _ => Or.inl ?_⟩
        simp [ph, eff, stg]
  | s1 x p d d' m =>
    obtain ⟨h1, h2, h3, h4⟩ := H
    simp only [nxt] at h'
    cases f with
    | true =>
      simp only [ite_true, Option.some.injEq] at h'
      subst h'; exact ⟨⟨h1, h2, h3, h4⟩, fun _ => Or.inr ⟨rfl, rfl⟩⟩
    | false =>
      simp only [Bool.false_eq_true, ite_false] at h'
      split_ifs at h' with hy
      cases h'
      cases m with
      | none =>
        refine ⟨⟨h1, h2, ⟨hy, h3 hy⟩, ?_⟩, fun _ => Or.inl ?_⟩
        · simp only [resT, ite_true]; exact ⟨h4.1, h4.2.1, h4.2.2.1, fun _ => rfl⟩
        · simp [ph, eff, stg, resT]
      | some e =>
        obtain ⟨-, h5, h6, h7, h8⟩ := h4
        obtain ⟨b1, b2, b3, -⟩ := h7.arr hB hG h1 h8 h2
        obtain ⟨b3, b4⟩ := b3 h6
        refine ⟨⟨h1, h2, ⟨hy, h3 hy⟩, ?_⟩, fun _ => Or.inl ?_⟩
        · simp only [resT, Bool.false_eq_true, ite_false]; exact ⟨trivial, trivial, b2.trans h6, b1⟩
        · simp only [ph, eff, stg, resT, Option.map_some, Option.getD_some, Option.getD_none, b4,
            Bool.false_eq_true, ite_false]
          omega
  | s2 x p c d d' m =>
    obtain ⟨h1, h2, h3, h4⟩ := H
    simp only [nxt] at h'
    cases f with
    | true =>
      simp only [ite_true, Option.some.injEq] at h'
      subst h'; exact ⟨⟨h1, h2, h3, h4⟩, fun _ => Or.inr ⟨rfl, rfl⟩⟩
    | false =>
      simp only [Bool.false_eq_true, ite_false, Option.some.injEq] at h'
      subst h'
      cases c with
      | false =>
        simp only [Bool.false_eq_true, ite_false] at h4
        obtain ⟨-, rfl, h5, h6⟩ := h4
        refine ⟨⟨h5, h6, fun h => by simp [resT] at h⟩, fun _ => Or.inl ?_⟩
        simp [ph, eff, stg, resT]
      | true =>
        simp only [ite_true] at h4
        cases m with
        | none =>
          refine ⟨⟨h4.1, h4.2.1, fun _ q hq => ?_⟩, fun _ => Or.inl ?_⟩
          · simp only [resT] at hq
            rw [h4.2.2.1] at hq; cases hq; exact h3
          · simp [ph, eff, stg, resT]
        | some e =>
          obtain ⟨-, h5, h6, h7, h8⟩ := h4
          obtain ⟨b1, b2, b3, -⟩ := h7.arr hB hG h1 h8 h2
          obtain ⟨b3, b4⟩ := b3 h6
          refine ⟨⟨b2.trans h6, b1, fun h => by simp [resT] at h⟩, fun _ => Or.inl ?_⟩
          simp only [ph, eff, stg, resT, Option.map_some, Option.getD_some, b4,
            Bool.false_eq_true, ite_false, ite_true]
          omega

/-- The conclusion for a roaming triple: `T'` is not much worse than `T`. -/
def nwT (G : PortGraph V D) (h : V) (T' T : Tr V D) : Prop :=
  ∀ E E' : V → Fin D → Prop, rh G h E' T' < rh G h E T + 5 * N3 V

/-- A triple that carries data which is not much worse is not much worse. -/
theorem nwT_of {G : PortGraph V D} {h : V} {T T' : Tr V D} {d d' : Dt D} (e : eff T = some d)
    (e' : eff T' = some d') (hn : nw G h d' d) (hs : stg T' ≤ 4) (hs' : 1 ≤ stg T) :
    nwT G h T' T := by
  intro E E'
  have := hn E E'
  simp only [rh, e, e', Option.map_some, Option.getD_some]
  omega

/-- One attempt of a roaming triple keeps it correct; a crossing lowers its potential against every
edge, and a failure leaves it as it is or makes it avoid the port. -/
theorem nxt_R {G : PortGraph V D} {h b : V} {bd : V → Option (Nm D)} (hB : BOK G h b bd)
    (hG : (footprint G).Connected) {T : Tr V D} (H : TV G h b bd false T) (f : Bool)
    (hN : ∀ x c d p, T = .fr x c d → want d = some p → f = false → G.nbr x p ≠ b →
      nmd bd (G.nbr x p)) {T' : Tr V D} (h' : nxt G b bd f T = some T') :
    TV G h b bd false T' ∧ (T ≠ .fin → nwT G h T' T ∧
      (f = false → ∀ E, rh G h E T' < rh G h E T) ∧
      (f = true → (T' = T ∧ ∀ x c d, T ≠ .fr x c d) ∨ ∃ x c d p, T = .fr x c d ∧ want d = some p ∧
        T' = .fr x false (blk p d))) := by
  cases T with
  | fin => cases h'; exact ⟨trivial, fun h => absurd rfl h⟩
  | fr x c d =>
    obtain ⟨h1, h2, h3⟩ := H
    obtain ⟨p, hw⟩ := h2.want hB hG
    have hp := h2.lt hB hw
    simp only [nxt, hw] at h'
    cases f with
    | true =>
      simp only [ite_true, bkF, h1, Bool.false_eq_true, ite_false, Option.some.injEq] at h'
      subst h'
      obtain ⟨b1, b2⟩ := h2.blk hB hG p
      refine ⟨⟨by simp [h1], b1, fun h => by cases h⟩, fun _ => ⟨?_, fun h => (by cases h),
        fun _ => Or.inr ⟨x, c, d, p, rfl, hw, rfl⟩⟩⟩
      exact nwT_of rfl rfl b2 (by simp [stg]) (by cases c <;> simp [stg])
    | false =>
      cases c with
      | true =>
        simp only [Bool.false_eq_true, ite_false, ite_true, Option.some.injEq] at h'
        subst h'
        obtain ⟨a1, a2⟩ := h3 rfl p hw
        obtain ⟨b1, -, b2⟩ := h2.adv hB hG hw a2
        have b2 := b2 h1
        refine ⟨⟨by simp [h1], b1, fun h => by cases h⟩, fun _ => ⟨?_, fun _ E => ?_,
          fun h => by cases h⟩⟩
        · refine nwT_of rfl rfl (fun E E' => ?_) (by simp [stg]) (by simp [stg])
          have := h2.nw_self E E'
          have := b2 E'
          omega
        · have := b2 E
          simp only [rh, eff, stg, Option.map_some, Option.getD_some, ite_true,
            Bool.false_eq_true, ite_false]
          omega
      | false =>
        simp only [Bool.false_eq_true, ite_false, Option.some.injEq] at h'
        subst h'
        refine ⟨⟨hp, ⟨_, h2.name⟩, fun hy => hN x _ d p rfl hw rfl hy, h1, h2, hw, fun _ => rfl⟩,
          fun _ => ⟨nwT_of rfl rfl h2.nw_self (by simp [stg]) (by simp [stg]), fun _ E => ?_,
            fun h => by cases h⟩⟩
        simp [rh, eff, stg]
  | s1 x p d d' m =>
    obtain ⟨h1, h2, h3, h4⟩ := H
    cases m with
    | some e => exact absurd h4.1 (by simp)
    | none =>
    simp only [nxt] at h'
    cases f with
    | true =>
      simp only [ite_true, Option.some.injEq] at h'
      subst h'
      exact ⟨⟨h1, h2, h3, h4⟩, fun _ => ⟨nwT_of rfl rfl h4.2.1.nw_self (by simp [stg])
        (by simp [stg]), fun h => (by cases h), fun _ => Or.inl ⟨rfl, by simp⟩⟩⟩
    | false =>
      simp only [Bool.false_eq_true, ite_false] at h'
      split_ifs at h' with hy
      cases h'
      refine ⟨⟨h1, h2, ⟨hy, h3 hy⟩, ?_⟩, fun _ => ⟨nwT_of rfl rfl h4.2.1.nw_self (by simp [stg, resT])
        (by simp [stg]), fun _ E => ?_, fun h => by cases h⟩⟩
      · simp only [resT, ite_true]; exact ⟨h4.1, h4.2.1, h4.2.2.1, fun _ => rfl⟩
      · simp [rh, eff, stg, resT]
  | s2 x p c d d' m =>
    obtain ⟨h1, h2, h3, h4⟩ := H
    cases c with
    | false => exact absurd h4 (by simp)
    | true =>
    simp only [ite_true] at h4
    cases m with
    | some e => exact absurd h4.1 (by simp)
    | none =>
    simp only [nxt] at h'
    cases f with
    | true =>
      simp only [ite_true, Option.some.injEq] at h'
      subst h'
      exact ⟨⟨h1, h2, h3, by simpa using h4⟩, fun _ => ⟨nwT_of rfl rfl h4.2.1.nw_self (by simp [stg])
        (by simp [stg]), fun h => (by cases h), fun _ => Or.inl ⟨rfl, by simp⟩⟩⟩
    | false =>
      simp only [Bool.false_eq_true, ite_false, Option.some.injEq] at h'
      subst h'
      refine ⟨⟨h4.1, h4.2.1, fun _ q hq => ?_⟩, fun _ => ⟨nwT_of rfl rfl h4.2.1.nw_self
        (by simp [stg, resT]) (by simp [stg]), fun _ E => ?_, fun h => by cases h⟩⟩
      · simp only [resT] at hq
        rw [h4.2.2.1] at hq; cases hq; exact h3
      · simp [rh, eff, stg, resT]

end

section

variable {D : ℕ} {V : Type*} [Fintype V] [DecidableEq V]

/-! ### The triples do not disturb each other -/

/-- A triple occupies both ends of its edge. -/
theorem oc_ends {G : PortGraph V D} {b : V} {bd : V → Option (Nm D)} {O : Tr V D}
    (hO : SV G b bd O) {x y : V} {p q : Fin D} (hp : p.val < G.degree x) (h : oc G O y q)
    (he : ends G x p y q) : oc G O x p := by
  cases O with
  | fr x' c d => exact h
  | fin => exact h
  | s1 x' p' d d' m => exact ends_trans hO.1 h (ends_symm hp he)
  | s2 x' p' c d d' m => exact ends_trans hO.1 h (ends_symm hp he)

/-- Seeing a waiting leader or a scout at a port means that the edge is occupied. -/
theorem sees_iff {G : PortGraph V D} {b : V} {O : Tr V D} {x : V} {p : Fin D} (hx : x ≠ b) :
    ((stnO O x p).isSome = true ∨ (scoO G b O x p).isSome = true) ↔ oc G O x p := by
  cases O with
  | fr x' c d => simp [stnO, scoO, oc]
  | fin => simp [stnO, scoO, oc]
  | s1 x' p' d d' m =>
    simp only [stnO, scoO, oc, ends]
    constructor
    · rintro (h | h)
      · split_ifs at h with h1
        · exact Or.inl ⟨h1.1.symm, h1.2.symm⟩
        · cases h
      · split_ifs at h with h1
        · exact Or.inr ⟨h1.2.1.symm, h1.2.2.symm⟩
        · cases h
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · left; simp
      · right; simp [hx]
  | s2 x' p' c d d' m =>
    simp only [stnO, scoO, oc, ends]
    constructor
    · rintro (h | h)
      · split_ifs at h with h1
        · exact Or.inl ⟨h1.1.symm, h1.2.symm⟩
        · cases h
      · split_ifs at h with h1
        · exact Or.inr ⟨h1.1.symm, h1.2.symm⟩
        · cases h
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · left; simp
      · right; simp

/-- What `perO` shows is a persistent triple that is together and wants this port. -/
theorem perO_some {O : Tr V D} {x : V} {p : Fin D} {e : Dt D} (h : perO O x p = some e) :
    ∃ c, O = .fr x c e ∧ e.isP = true ∧ want e = some p := by
  cases O with
  | fr x' c d =>
    simp only [perO] at h
    split_ifs at h with h1
    cases h; obtain ⟨rfl, h2, h3⟩ := h1; exact ⟨c, rfl, h2, h3⟩
  | _ => simp [perO] at h

/-- What a triple that is together decides. -/
theorem int_fr (G : PortGraph V D) (b : V) (bd : V → Option (Nm D)) {O : Tr V D} {x : V} {c : Bool}
    {d : Dt D} {p : Fin D} (hx : x ≠ b) (hw : want d = some p) :
    (int G b bd (.fr x c d) O = .mv (.fr x c d) ∧ ¬ oc G O x p ∧
      (d.isP = false → perO O x p = none)) ∨
    ((∃ d', int G b bd (.fr x c d) O = .st (.fr x false d')) ∧
      (d.isP = false → int G b bd (.fr x c d) O = .st (.fr x false (blk p d)) ∧
        (oc G O x p ∨ (perO O x p).isSome = true)) ∧ (d.isP = true → oc G O x p)) := by
  have hs := sees_iff (G := G) (O := O) (p := p) hx
  simp only [int, hw]
  by_cases hP : d.isP = true
  · simp only [ite_eq_left hP]
    cases h1 : stnO O x p with
    | some e =>
      right
      exact ⟨⟨_, rfl⟩, fun h => (by rw [hP] at h; cases h), fun _ => hs.1 (Or.inl (by simp [h1]))⟩
    | none =>
      cases h2 : scoO G b O x p with
      | some e =>
        right
        exact ⟨⟨_, rfl⟩, fun h => (by rw [hP] at h; cases h), fun _ => hs.1 (Or.inr (by simp [h2]))⟩
      | none =>
        left
        refine ⟨rfl, fun h => ?_, fun h => by rw [hP] at h; cases h⟩
        rcases hs.2 h with h | h
        · simp [h1] at h
        · simp [h2] at h
  · simp only [ite_eq_right hP]
    by_cases h1 : (stnO O x p).isSome = true ∨ (scoO G b O x p).isSome = true ∨
        (perO O x p).isSome = true
    · right
      simp only [ite_eq_left h1]
      refine ⟨⟨_, rfl⟩, fun _ => ⟨trivial, ?_⟩, fun h => absurd h hP⟩
      rcases h1 with h | h | h
      · exact Or.inl (hs.1 (Or.inl h))
      · exact Or.inl (hs.1 (Or.inr h))
      · exact Or.inr h
    · left
      simp only [ite_eq_right h1]
      push Not at h1
      refine ⟨trivial, fun h => ?_, fun _ => ?_⟩
      · rcases hs.2 h with h | h
        · exact h1.1 h
        · exact h1.2.1 h
      · simpa using h1.2.2

/-- The two ends of an edge are missing together. -/
theorem ends_m {G : PortGraph V D} {m : V → Fin D → Bool}
    (hs : ∀ x p, p.val < G.degree x → m (G.nbr x p) (G.rev x p) = m x p) {x y : V} {p q : Fin D}
    (hp : p.val < G.degree x) (h : ends G x p y q) : m y q = m x p := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact hs _ _ hp

/-- A correct triple is not at the black hole. -/
theorem TV.nb {G : PortGraph V D} {h b : V} {bd : V → Option (Nm D)} (hB : BOK G h b bd)
    {tp : Bool} {x : V} {c : Bool} {d : Dt D} (H : TV G h b bd tp (.fr x c d)) : x ≠ b :=
  hB.ne ⟨_, H.2.1.name⟩

/-- Where a split triple comes from. -/
theorem oc_nx {G : PortGraph V D} {h b : V} {bd : V → Option (Nm D)} (hB : BOK G h b bd)
    (hG : (footprint G).Connected) {tp : Bool} {T O T' : Tr V D} (hT : TV G h b bd tp T)
    {m : V → Fin D → Bool} (h' : nx G b bd m T O = some T') {y : V} {q : Fin D}
    (ho : oc G T' y q) :
    (oc G T y q ∧ ¬ crs G T O) ∨ ∃ x c d p, T = .fr x c d ∧ want d = some p ∧
      ¬ oc G O x p ∧ (tp = false → perO O x p = none) ∧ m x p = false ∧ ends G x p y q ∧
      T' = .s1 x p d d none := by
  cases T with
  | fin => simp only [nx, int, aftf] at h'; cases h'; exact ho.elim
  | fr x c d =>
    obtain ⟨p, hw⟩ := hT.2.1.want hB hG
    rcases int_fr G b bd (O := O) (c := c) (hT.nb hB) hw with ⟨e, h1, h2⟩ | ⟨⟨d', e⟩, -, -⟩
    · right
      simp only [nx, e, aftf, nxt, hw, fe] at h'
      split_ifs at h' with h3 h4 <;> cases h'
      · exact ho.elim
      · exact ho.elim
      · exact ⟨x, c, d, p, rfl, hw, h1, fun h => h2 (by rw [hT.1, h]), by simpa using h3, ho, rfl⟩
    · simp only [nx, e, aftf] at h'; cases h'; exact ho.elim
  | s1 x p d d' mm =>
    left
    by_cases hc : crs G (.s1 x p d d' mm) O
    · simp only [nx, int, ite_eq_left hc, aftf] at h'; cases h'; exact ho.elim
    · refine ⟨?_, hc⟩
      simp only [nx, int, ite_eq_right hc, aftf, nxt] at h'
      split_ifs at h' <;> cases h' <;> exact ho
  | s2 x p c d d' mm =>
    left
    refine ⟨?_, by cases O <;> simp [crs]⟩
    simp only [nx, int, aftf, nxt] at h'
    split_ifs at h' <;> cases h'
    · exact ho
    · exact ho.elim

/-- Where a triple with a safe next edge comes from. -/
theorem tt_nx {G : PortGraph V D} {h b : V} {bd : V → Option (Nm D)} (hB : BOK G h b bd)
    (hG : (footprint G).Connected) {tp : Bool} {T O : Tr V D} (hT : TV G h b bd tp T)
    {m : V → Fin D → Bool} {x : V} {d : Dt D} (h' : nx G b bd m T O = some (.fr x true d))
    {p : Fin D} (hw : want d = some p) :
    (oc G T x p ∧ ¬ crs G T O) ∨ crs G T O ∨ (T = .fr x true d ∧ m x p = true) := by
  cases T with
  | fin => simp only [nx, int, aftf] at h'; cases h'
  | fr x' c' d' =>
    right; right
    obtain ⟨p', hw'⟩ := hT.2.1.want hB hG
    rcases int_fr G b bd (O := O) (c := c') (hT.nb hB) hw' with ⟨e, -, -⟩ | ⟨⟨d'', e⟩, -, -⟩
    · simp only [nx, e, aftf, nxt, hw', fe] at h'
      split_ifs at h' with h3 h4
      · simp only [bkF] at h'
        split_ifs at h' with h5
        · simp only [Option.some.injEq, Tr.fr.injEq] at h'
          obtain ⟨rfl, rfl, rfl⟩ := h'
          rw [hw] at hw'; cases hw'; exact ⟨rfl, h3⟩
        · simp at h'
      · simp at h'
      · cases h'
    · simp only [nx, e, aftf] at h'; simp at h'
  | s1 x' p' e e' mm =>
    by_cases hc : crs G (.s1 x' p' e e' mm) O
    · exact Or.inr (Or.inl hc)
    · simp only [nx, int, ite_eq_right hc, aftf, nxt] at h'
      split_ifs at h' <;> cases h'
  | s2 x' p' c e e' mm =>
    left
    refine ⟨?_, by cases O <;> simp [crs]⟩
    simp only [nx, int, aftf, nxt] at h'
    split_ifs at h'
    · cases h'
    simp only [Option.some.injEq, Tr.fr.injEq] at h'
    obtain ⟨rfl, h1, h2⟩ := h'
    cases h3 : (perO O (G.nbr x' p') (G.rev x' p')).or mm with
    | some e2 => rw [h3] at h1; simp [resT] at h1
    | none =>
      rw [h3] at h1 h2
      simp only [resT] at h1 h2
      subst h1 h2
      have hmm : mm = none := (Option.or_eq_none_iff.1 h3).2
      subst hmm
      have h4 := hT.2.2.2
      simp only [ite_true] at h4
      have : want ((perO O x' p').getD e) = some p' := by
        cases h5 : perO O x' p' with
        | none => exact h4.2.2.1
        | some e3 => obtain ⟨_, -, -, h6⟩ := perO_some h5; exact h6
      rw [this] at hw; cases hw
      exact Or.inl ⟨rfl, rfl⟩

/-- Triples whose scouts crossed occupy the same edge. -/
theorem crs_oc {G : PortGraph V D} {b : V} {bd : V → Option (Nm D)} {T O : Tr V D}
    (hT : SV G b bd T) (h : crs G T O) : ∃ y q, oc G T y q ∧ oc G O y q := by
  cases T <;> cases O <;> simp only [crs] at h
  rename_i x p _ _ _ x' p' _ _ _
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨G.nbr x p, G.rev x p, Or.inr ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩⟩

/-- After a cycle, a triple whose next edge is known to be safe finds this edge free. -/
theorem dis_j2 {G : PortGraph V D} {h b : V} {bd : V → Option (Nm D)} (hB : BOK G h b bd)
    (hG : (footprint G).Connected) {tp tp' : Bool} {T O T' O' : Tr V D}
    (hT : TV G h b bd tp T) (hO : TV G h b bd tp' O) (H : Dis G T O) {m : V → Fin D → Bool}
    (hs : ∀ x p, p.val < G.degree x → m (G.nbr x p) (G.rev x p) = m x p)
    (h1 : nx G b bd m T O = some T') (h2 : nx G b bd m O T = some O') {x : V} {d : Dt D}
    {p : Fin D} (e : T' = .fr x true d) (hw : want d = some p) : ¬ oc G O' x p := by
  subst e
  intro ho
  rcases oc_nx hB hG hO h2 ho with ⟨a1, a2⟩ | ⟨x', c', d', p', rfl, hw', b1, b2, b3, b4, -⟩
  · rcases tt_nx hB hG hT h1 hw with ⟨c1, c2⟩ | c | ⟨rfl, -⟩
    · exact c2 (H.j1 _ _ c1 a1).1
    · exact a2 (crs_symm (hT.sv hB) c)
    · exact H.j2 _ _ _ rfl hw a1
  · have hp' := hO.2.1.lt hB hw'
    rcases tt_nx hB hG hT h1 hw with ⟨c1, c2⟩ | c | ⟨rfl, c⟩
    · exact b1 (oc_ends (hT.sv hB) hp' c1 b4)
    · cases T <;> simp [crs] at c
    · rw [ends_m hs hp' b4, b3] at c; cases c

/-- The triples stay out of each other's way. -/
theorem dis_nx {G : PortGraph V D} {h b : V} {bd : V → Option (Nm D)} (hB : BOK G h b bd)
    (hG : (footprint G).Connected) {T O T' O' : Tr V D}
    (hT : TV G h b bd true T) (hO : TV G h b bd false O) (H : Dis G T O) {m : V → Fin D → Bool}
    (hs : ∀ x p, p.val < G.degree x → m (G.nbr x p) (G.rev x p) = m x p)
    (h1 : nx G b bd m T O = some T') (h2 : nx G b bd m O T = some O') : Dis G T' O' where
  j2 := fun x d p e hw => dis_j2 hB hG hT hO H hs h1 h2 e hw
  j3 := fun x d p e hw => dis_j2 hB hG hO hT (H.symm hB hT) hs h2 h1 e hw
  j1 := by
    intro y q o1 o2
    rcases oc_nx hB hG hT h1 o1 with ⟨a1, a2⟩ | ⟨x1, c1, d1, p1, rfl, hw1, b1, b2, b3, b4, rfl⟩ <;>
      rcases oc_nx hB hG hO h2 o2 with
        ⟨a1', a2'⟩ | ⟨x2, c2, d2, p2, rfl, hw2, b1', b2', b3', b4', rfl⟩
    · exact absurd (H.j1 _ _ a1 a1').1 a2
    · exact absurd (oc_ends (hT.sv hB) (hO.2.1.lt hB hw2) a1 b4') b1'
    · exact absurd (oc_ends (hO.sv hB) (hT.2.1.lt hB hw1) a1' b4) b1
    · have hp1 := hT.2.1.lt hB hw1
      have hp2 := hO.2.1.lt hB hw2
      rcases ends_trans hp1 b4 (ends_symm hp2 b4') with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have := b2' rfl
        simp [perO, hT.1, hw1] at this
      · exact ⟨⟨rfl, rfl⟩, rfl, rfl⟩

/-- A finished triple is in nobody's way. -/
theorem dis_fin_l (G : PortGraph V D) (O : Tr V D) : Dis G .fin O where
  j1 := fun _ _ h => h.elim
  j2 := fun _ _ _ h => by cases h
  j3 := fun _ _ _ _ _ h => h

/-- Nobody is in the way of a finished triple. -/
theorem dis_fin_r (G : PortGraph V D) (T : Tr V D) : Dis G T .fin where
  j1 := fun _ _ _ h => h.elim
  j2 := fun _ _ _ _ _ h => h
  j3 := fun _ _ _ h => by cases h

/-! ### The step of the pair -/

/-- Two missing port ends are the two ends of one edge. -/
theorem same_edge {G : PortGraph V D} (hL : NoLoops G) {m : V → Fin D → Bool}
    (hs : ∀ x p, p.val < G.degree x → m (G.nbr x p) (G.rev x p) = m x p)
    (hc : (missingEnds G m).ncard ≤ 2) {x y : V} {p q : Fin D} (hp : p.val < G.degree x)
    (hq : q.val < G.degree y) (h1 : m x p = true) (h2 : m y q = true) : ends G x p y q := by
  by_contra hne
  simp only [ends, not_or] at hne
  have hsub : ({(x, p), (G.nbr x p, G.rev x p), (y, q)} : Finset (V × Fin D)) ⊆
      (missingEnds G m).toFinite.toFinset := by
    intro e he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    simp only [Set.Finite.mem_toFinset, missingEnds, Set.mem_ofPred_eq]
    rcases he with rfl | rfl | rfl
    · exact ⟨hp, h1⟩
    · exact ⟨G.rev_valid _ _ hp, by rw [hs _ _ hp]; exact h1⟩
    · exact ⟨hq, h2⟩
  have h3 := Finset.card_le_card hsub
  rw [← Set.ncard_eq_toFinset_card] at h3
  have h4 : ({(x, p), (G.nbr x p, G.rev x p), (y, q)} : Finset (V × Fin D)).card = 3 := by
    rw [Finset.card_eq_three]
    refine ⟨_, _, _, ?_, ?_, ?_, rfl⟩
    · intro e; exact hL x p hp (Prod.mk.inj e).1.symm
    · intro e; exact hne.1 ⟨(Prod.mk.inj e).1.symm, (Prod.mk.inj e).2.symm⟩
    · intro e; exact hne.2 ⟨(Prod.mk.inj e).1.symm, (Prod.mk.inj e).2.symm⟩
  omega

/-- The edge of a triple has two ends. -/
theorem ed_base {G : PortGraph V D} {h b : V} {bd : V → Option (Nm D)} (hB : BOK G h b bd)
    (hG : (footprint G).Connected) {tp : Bool} {T : Tr V D} (hT : TV G h b bd tp T)
    (hf : T ≠ .fin) (m : V → Fin D → Bool) :
    ∃ x p, p.val < G.degree x ∧ fe m T = m x p ∧ ed G T x p ∧ ∀ y q, ed G T y q → ends G x p y q := by
  cases T with
  | fin => exact absurd rfl hf
  | fr x c d =>
    obtain ⟨p, hw⟩ := hT.2.1.want hB hG
    refine ⟨x, p, hT.2.1.lt hB hw, by simp [fe, hw], ⟨p, hw, Or.inl ⟨rfl, rfl⟩⟩, ?_⟩
    rintro y q ⟨p', hw', he⟩
    rw [hw] at hw'; cases hw'; exact he
  | s1 x p d d' mm => exact ⟨x, p, hT.1, rfl, Or.inl ⟨rfl, rfl⟩, fun _ _ h => h⟩
  | s2 x p c d d' mm => exact ⟨x, p, hT.1, rfl, Or.inl ⟨rfl, rfl⟩, fun _ _ h => h⟩

/-- Progress of the persistent triple lowers the potential of the pair, whatever the roaming one
loses. -/
theorem pot_lt1 {G : PortGraph V D} {h : V} {P R A B : Tr V D} (h1 : ph G A < ph G P)
    (h2 : nwT G h B R) : pot G h A B < pot G h P R := by
  have h3 := h2 (ed G P) (ed G A)
  have h4 := Nat.mul_le_mul_left (5 * N3 V) h1
  rw [Nat.mul_succ] at h4
  unfold pot; omega

/-- The outcome of a cycle for the pair. -/
def Out (G : PortGraph V D) (h b : V) (bd : V → Option (Nm D)) (P R : Tr V D)
    (P' R' : Option (Tr V D)) : Prop :=
  ∃ A B, ((A = P'.getD .fin ∧ B = R'.getD .fin) ∨ (A = R'.getD .fin ∧ B = P'.getD .fin)) ∧
    TV G h b bd true A ∧ TV G h b bd false B ∧
    (P ≠ .fin → R ≠ .fin → P' ≠ none → R' ≠ none → pot G h A B < pot G h P R)

/-- The exchange: the roaming triple becomes the persistent one. -/
theorem exch {G : PortGraph V D} {h b : V} {bd : V → Option (Nm D)} (hB : BOK G h b bd)
    (hG : (footprint G).Connected) {x y : V} {dP dR dB : Dt D} {R R1 : Tr V D}
    {P' R' : Option (Tr V D)} (f : Bool)
    (hR1 : TV G h b bd true R1) (e1 : eff R1 = some dP) (s1 : stg R1 ≤ 3)
    (nf : ∀ x c d, R1 ≠ .fr x c d) (eR : eff R = some dR) (sR : 1 ≤ stg R)
    (hdB : dB.isP = false) (hB1 : DV G h bd y dB) (hn : nw G h dB dR)
    (hP' : P' = some (.fr y false dB)) (hR' : R' = nxt G b bd f R1) :
    Out G h b bd (.fr x false dP) R P' R' := by
  subst hP'
  have hB2 : TV G h b bd false (.fr y false dB) := ⟨hdB, hB1, fun h => by cases h⟩
  have hf : R1 ≠ .fin := by rintro rfl; cases e1
  cases hR : nxt G b bd f R1 with
  | none =>
    refine ⟨.fin, _, Or.inr ⟨by rw [hR', hR]; rfl, rfl⟩, trivial, hB2, fun _ _ _ h => ?_⟩
    exact absurd (hR'.trans hR) h
  | some A =>
    obtain ⟨a1, a2⟩ := nxt_P hB hG hR1 f (fun x c d p e => absurd e (nf x c d)) hR
    refine ⟨A, _, Or.inr ⟨by rw [hR', hR]; rfl, rfl⟩, a1, hB2, fun _ _ _ _ => ?_⟩
    refine pot_lt1 ?_ (nwT_of eR rfl hn (by simp [stg]) sR)
    have h1 : ph G R1 < ph G (.fr x false dP) := by
      have e2 : ph G R1 = 5 * (Et G - ul dP) + stg R1 := by simp [ph, e1]
      have e3 : ph G (.fr x false dP) = 5 * (Et G - ul dP) + 4 := by simp [ph, eff, stg]
      omega
    rcases a2 hf with a2 | ⟨-, a2⟩
    · omega
    · rw [a2]; exact h1

/-- **One cycle for the pair**: exchange of the data, crossing, or free moves; the result is
correct and the potential falls unless a leader terminates. -/
theorem out_nx {G : PortGraph V D} {h b : V} {bd : V → Option (Nm D)} (hB : BOK G h b bd)
    (hL : NoLoops G) (hG : (footprint G).Connected) {P R : Tr V D} (H : Good G h b bd P R)
    {m : V → Fin D → Bool}
    (hs : ∀ x p, p.val < G.degree x → m (G.nbr x p) (G.rev x p) = m x p)
    (hc : (missingEnds G m).ncard ≤ 2) (hm : (snap G m).Connected)
    (hNP : ∀ x c d p, int G b bd P R = .mv (.fr x c d) → want d = some p → fe m P = false →
      G.nbr x p ≠ b → nmd bd (G.nbr x p))
    (hNR : ∀ x c d p, int G b bd R P = .mv (.fr x c d) → want d = some p → fe m R = false →
      G.nbr x p ≠ b → nmd bd (G.nbr x p)) :
    Out G h b bd P R (nx G b bd m P R) (nx G b bd m R P) := by
  obtain ⟨hP, hR, hD⟩ := H
  -- the exchange
  by_cases hX : ∃ x c d p, P = .fr x c d ∧ want d = some p ∧ oc G R x p
  · obtain ⟨x, c, dP, p, rfl, hw, ho⟩ := hX
    have hcf : c = false := by
      cases c with
      | false => rfl
      | true => exact absurd ho (hD.j2 _ _ _ rfl hw)
    subst hcf
    obtain ⟨hP1, hP2, -⟩ := hP
    have hxb : x ≠ b := hB.ne ⟨_, hP2.name⟩
    cases R with
    | fr _ _ _ => exact ho.elim
    | fin => exact ho.elim
    | s1 x' p' dR d' mm =>
      obtain ⟨r1, r2, r3, r4⟩ := hR
      cases mm with
      | some e => exact absurd r4.1 (by simp)
      | none =>
      obtain ⟨r4, r5, r6, r7⟩ := r4
      have r7 := r7 rfl
      subst r7
      have hne := hL x' p' r1
      rcases ho with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · refine exch hB hG (R1 := .s1 x p dP d' none) (dB := blk p d') (y := x) (fe m (.s1 x p d' d' none))
          ⟨r1, r2, r3, hP1, hP2, hw, fun h => (by cases h)⟩ rfl (by simp [stg]) (by simp) rfl
          (by simp [stg]) (by simp [r4]) (r5.blk hB hG p).1 (r5.blk hB hG p).2 ?_ ?_
        · simp [nx, int, hw, hP1, stnO, aftf]
        · simp [nx, int, perO, hw, hP1, aftf, crs, hne.symm]
      · have hyb := hxb
        have ha := r5.adv hB hG r6 ⟨_, hP2.name⟩
        refine exch hB hG (R1 := .s1 x' p' d' d' (some dP))
          (dB := arr (G.rev x' p') ((bd (G.nbr x' p')).getD []) (G.degree (G.nbr x' p')) d')
          (y := G.nbr x' p') (fe m (.s1 x' p' d' d' none))
          ⟨r1, r2, r3, rfl, hyb, hP1, hP2, hw⟩ rfl (by simp [stg]) (by simp) rfl
          (by simp [stg]) (by simp [arr, r6, r4]) (by simp only [arr, r6]; exact ha.1) ?_ ?_ ?_
        · intro E E'
          have h1 := ha.2.2 r4 E'
          have h2 := r5.nw_self E E'
          simp only [arr, r6, Option.getD_none]; omega
        · simp [nx, int, hw, hP1, stnO, scoO, aftf, hne.symm, hyb]
        · simp [nx, int, perO, hw, hP1, aftf, crs, hne]
    | s2 x' p' c' dR d' mm =>
      obtain ⟨r1, r2, r3, r4⟩ := hR
      cases c' with
      | false => exact absurd r4 (by simp)
      | true =>
      simp only [ite_true] at r4
      cases mm with
      | some e => exact absurd r4.1 (by simp)
      | none =>
      obtain ⟨r4, r5, r6, r7⟩ := r4
      have r7 := r7 rfl
      subst r7
      have hne := hL x' p' r1
      rcases ho with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · refine exch hB hG (R1 := .s2 x p true dP d' none) (dB := blk p d') (y := x)
          (fe m (.s2 x p true d' d' none))
          ⟨r1, r2, r3, by simp only [ite_true]; exact ⟨hP1, hP2, hw, fun h => (by cases h)⟩⟩ rfl
          (by simp [stg]) (by simp) rfl
          (by simp [stg]) (by simp [r4]) (r5.blk hB hG p).1 (r5.blk hB hG p).2 ?_ ?_
        · simp [nx, int, hw, hP1, stnO, aftf]
        · simp [nx, int, perO, hw, hP1, aftf, hne.symm]
      · have hyb := hxb
        have ha := r5.adv hB hG r6 ⟨_, hP2.name⟩
        refine exch hB hG (R1 := .s2 x' p' true d' d' (some dP))
          (dB := arr (G.rev x' p') ((bd (G.nbr x' p')).getD []) (G.degree (G.nbr x' p')) d')
          (y := G.nbr x' p') (fe m (.s2 x' p' true d' d' none))
          ⟨r1, r2, r3, by simp only [ite_true]; exact ⟨rfl, hyb, hP1, hP2, hw⟩⟩ rfl
          (by simp [stg]) (by simp) rfl
          (by simp [stg]) (by simp [arr, r6, r4]) (by simp only [arr, r6]; exact ha.1) ?_ ?_ ?_
        · intro E E'
          have h1 := ha.2.2 r4 E'
          have h2 := r5.nw_self E E'
          simp only [arr, r6, Option.getD_none]; omega
        · simp [nx, int, hw, hP1, stnO, scoO, aftf, hne.symm]
        · simp [nx, int, perO, hw, hP1, aftf, hne]
  -- the crossing
  by_cases hC : crs G P R
  · obtain ⟨y0, q0, o1, o2⟩ := crs_oc (hP.sv hB) hC
    obtain ⟨-, c1, c2⟩ := hD.j1 _ _ o1 o2
    have hC' := crs_symm (hP.sv hB) hC
    cases P with
    | fr _ _ _ => exact c1.elim
    | fin => exact c1.elim
    | s2 _ _ _ _ _ _ => exact c1.elim
    | s1 x p dP d1 m1 =>
    cases R with
    | fr _ _ _ => exact c2.elim
    | fin => exact c2.elim
    | s2 _ _ _ _ _ _ => exact c2.elim
    | s1 y q dR d2 m2 =>
    simp only at c1 c2
    subst c1 c2
    obtain ⟨p1, p2, p3, p4, p5, p6, -⟩ := hP
    obtain ⟨r1, r2, r3, r4, r5, r6, -⟩ := hR
    have e1 : nx G b bd m (.s1 x p dP d1 none) (.s1 y q dR d2 none) = some (.fr x true dP) := by
      simp only [nx, int, ite_eq_left hC, aftf]
    have e2 : nx G b bd m (.s1 y q dR d2 none) (.s1 x p dP d1 none) = some (.fr y true dR) := by
      simp only [nx, int, ite_eq_left hC', aftf]
    obtain ⟨rfl, rfl⟩ := hC
    rw [e1, e2]
    refine ⟨_, _, Or.inl ⟨rfl, rfl⟩, ⟨p4, p5, fun _ p' hp' => ?_⟩, ⟨r4, r5, fun _ p' hp' => ?_⟩,
      fun _ _ _ _ => pot_lt1 ?_ (nwT_of rfl rfl r5.nw_self (by simp [stg]) (by simp [stg]))⟩
    · rw [p6] at hp'; cases hp'; exact ⟨hB.ne r2, r2⟩
    · rw [r6] at hp'; cases hp'; rw [G.rev_spec _ _ p1]; exact ⟨hB.ne p2, p2⟩
    · simp [ph, eff, stg]
  -- the free moves
  have hperR : ∀ y q, perO R y q = none := by
    intro y q
    cases h1 : perO R y q with
    | none => rfl
    | some e =>
      obtain ⟨c, rfl, h2, -⟩ := perO_some h1
      rw [hR.1] at h2; cases h2
  have hperP : ∀ y q, oc G R y q → perO P y q = none := by
    intro y q ho
    cases h1 : perO P y q with
    | none => rfl
    | some e =>
      obtain ⟨c, rfl, h2, h3⟩ := perO_some h1
      exact absurd ⟨y, c, e, q, rfl, h3, ho⟩ hX
  have hexcl : P ≠ .fin → ∀ y q, ed G P y q → ¬ oc G R y q := by
    intro hf y q h1 h2
    cases P with
    | fin => exact hf rfl
    | fr x c d =>
      obtain ⟨p, hw, he⟩ := h1
      exact hX ⟨x, c, d, p, rfl, hw, oc_ends (hR.sv hB) (hP.2.1.lt hB hw) h2 he⟩
    | s1 x p d d' mm => exact hC (hD.j1 y q h1 h2).1
    | s2 x p c d d' mm => exact hC (hD.j1 y q h1 h2).1
  have eP : nx G b bd m P R = nxt G b bd (fe m P) P ∧
      ∀ x c d, P = .fr x c d → int G b bd P R = .mv P := by
    cases P with
    | fin => exact ⟨rfl, by simp⟩
    | fr x c d =>
      obtain ⟨p, hw⟩ := hP.2.1.want hB hG
      rcases int_fr G b bd (O := R) (c := c) (hP.nb hB) hw with ⟨e, -, -⟩ | ⟨-, -, e⟩
      · exact ⟨by simp only [nx, e, aftf], fun _ _ _ _ => e⟩
      · exact absurd ⟨x, c, d, p, rfl, hw, e hP.1⟩ hX
    | s1 x p d d' mm =>
      refine ⟨?_, by simp⟩
      simp only [nx, int, ite_eq_right hC, hperR, Option.getD_none, Option.none_or, aftf]
    | s2 x p c d d' mm =>
      refine ⟨?_, by simp⟩
      simp only [nx, int, hperR, Option.getD_none, Option.none_or, aftf]
  have hC' : ¬ crs G R P := fun h => hC (crs_symm (hR.sv hB) h)
  have eR : (nx G b bd m R P = nxt G b bd (fe m R) R ∧
      ∀ x c d, R = .fr x c d → int G b bd R P = .mv R) ∨
      ∃ x c d p, R = .fr x c d ∧ want d = some p ∧ ed G P x p ∧
        nx G b bd m R P = some (.fr x false (blk p d)) := by
    cases R with
    | fin => exact Or.inl ⟨rfl, by simp⟩
    | fr x c d =>
      obtain ⟨p, hw⟩ := hR.2.1.want hB hG
      rcases int_fr G b bd (O := P) (c := c) (hR.nb hB) hw with ⟨e, -, -⟩ | ⟨-, e, -⟩
      · exact Or.inl ⟨by simp only [nx, e, aftf], fun _ _ _ _ => e⟩
      · right
        obtain ⟨e, e2⟩ := e hR.1
        refine ⟨x, c, d, p, rfl, hw, ?_, by simp only [nx, e, aftf]⟩
        rcases e2 with e2 | e2
        · cases P with
          | fr _ _ _ => exact e2.elim
          | fin => exact e2.elim
          | s1 _ _ _ _ _ => exact e2
          | s2 _ _ _ _ _ _ => exact e2
        · obtain ⟨e3, he3⟩ := Option.isSome_iff_exists.1 e2
          obtain ⟨c', rfl, -, h4⟩ := perO_some he3
          exact ⟨p, h4, Or.inl ⟨rfl, rfl⟩⟩
    | s1 x p d d' mm =>
      refine Or.inl ⟨?_, by simp⟩
      simp only [nx, int, ite_eq_right hC', hperP x p (Or.inl ⟨rfl, rfl⟩),
        hperP _ _ (Or.inr ⟨rfl, rfl⟩), Option.getD_none, Option.none_or, aftf]
    | s2 x p c d d' mm =>
      refine Or.inl ⟨?_, by simp⟩
      simp only [nx, int, hperP x p (Or.inl ⟨rfl, rfl⟩),
        hperP _ _ (Or.inr ⟨rfl, rfl⟩), Option.getD_none, Option.none_or, aftf]
  -- the persistent triple
  have cP : TV G h b bd true ((nx G b bd m P R).getD .fin) ∧ (P ≠ .fin → nx G b bd m P R ≠ none →
      ph G ((nx G b bd m P R).getD .fin) < ph G P ∨
        (fe m P = true ∧ (nx G b bd m P R).getD .fin = P)) := by
    rw [eP.1]
    cases h1 : nxt G b bd (fe m P) P with
    | none => exact ⟨trivial, fun _ h => absurd rfl h⟩
    | some A =>
      obtain ⟨a1, a2⟩ := nxt_P hB hG hP _ (fun x c d p e hw hf hy =>
        hNP x c d p (by rw [eP.2 x c d e, e]) hw hf hy) h1
      exact ⟨a1, fun h _ => a2 h⟩
  -- blocked at the edge of the persistent triple
  have hblk : ∀ x c d p, R = .fr x c d → want d = some p → ed G P x p → P ≠ .fin → fe m P = true →
      rh G h (ed G P) (.fr x false (blk p d)) < rh G h (ed G P) R := by
    rintro x c d p rfl hw he hf hfe
    obtain ⟨x0, p0, b1, b2, b3, b4⟩ := ed_base hB hG hP hf m
    have hlt : psi G h (ed G P) (blk p d) < psi G h (ed G P) d := by
      obtain ⟨r1, r2, -⟩ := hR
      cases d with
      | P _ _ _ _ => cases r1
      | R cur degs K av =>
        refine RV.blk_lt hB hG r2 hw he ?_ hm hs ?_
        · intro a c d ha hc hd
          have key : ∀ e : V × Fin D, ed G P e.1 e.2 → e = (x0, p0) ∨ e = (G.nbr x0 p0, G.rev x0 p0) := by
            rintro ⟨e1, e2⟩ he
            rcases b4 _ _ he with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact Or.inl (Prod.ext h1 h2)
            · exact Or.inr (Prod.ext h1 h2)
          rcases key a ha with h1 | h1 <;> rcases key c hc with h2 | h2 <;>
            rcases key d hd with h3 | h3 <;> simp [h1, h2, h3]
        · intro y q hyq
          rw [ends_m hs b1 (b4 _ _ hyq), ← b2]; exact hfe
    have : 1 ≤ stg (.fr x c d : Tr V D) := by cases c <;> simp [stg]
    have h4 : stg (.fr x false (blk p d) : Tr V D) = 4 := by simp [stg]
    simp only [rh, eff, Option.map_some, Option.getD_some, h4]
    omega
  -- the roaming triple
  have cR : TV G h b bd false ((nx G b bd m R P).getD .fin) ∧ (P ≠ .fin → R ≠ .fin →
      nx G b bd m R P ≠ none → nwT G h ((nx G b bd m R P).getD .fin) R ∧
      (fe m P = true → rh G h (ed G P) ((nx G b bd m R P).getD .fin) < rh G h (ed G P) R)) := by
    rcases eR with ⟨e, e'⟩ | ⟨x, c, d, p, rfl, hw, he, e⟩
    · rw [e]
      cases h1 : nxt G b bd (fe m R) R with
      | none => exact ⟨trivial, fun _ _ h => absurd rfl h⟩
      | some B =>
        obtain ⟨a1, a2⟩ := nxt_R hB hG hR _ (fun x c d p e hw hf hy =>
          hNR x c d p (by rw [e' x c d e, e]) hw hf hy) h1
        refine ⟨a1, fun hfP hf _ => ?_⟩
        obtain ⟨a2, a3, a4⟩ := a2 hf
        refine ⟨a2, fun hfe => ?_⟩
        cases hfR : fe m R with
        | false => exact a3 hfR _
        | true =>
          obtain ⟨x0, p0, b1, b2, b3, b4⟩ := ed_base hB hG hP hfP m
          obtain ⟨x1, p1, c1, c2, c3, c4⟩ := ed_base hB hG hR hf m
          have hse := same_edge hL hs hc b1 c1 (b2.symm.trans hfe) (c2.symm.trans hfR)
          have hedP : ed G P x1 p1 := by
            cases P with
            | fin => exact absurd rfl hfP
            | fr x c d =>
              obtain ⟨p, hw, he⟩ := b3
              exact ⟨p, hw, ends_trans (hP.2.1.lt hB hw) he hse⟩
            | s1 x p d d' mm => exact ends_trans hP.1 b3 hse
            | s2 x p c d d' mm => exact ends_trans hP.1 b3 hse
          rcases a4 hfR with ⟨-, a4⟩ | ⟨x, c, d, p, rfl, hw, rfl⟩
          · exfalso
            cases R with
            | fin => exact hf rfl
            | fr x c d => exact a4 x c d rfl
            | s1 x p d d' mm => exact hexcl hfP _ _ hedP c3
            | s2 x p c d d' mm => exact hexcl hfP _ _ hedP c3
          · refine hblk x c d p rfl hw ?_ hfP hfe
            obtain ⟨p', hw', he'⟩ := c3
            rw [hw] at hw'; cases hw'
            have hp := hR.2.1.lt hB hw
            cases P with
            | fin => exact absurd rfl hfP
            | fr x2 c d =>
              obtain ⟨p2, hw2, he2⟩ := hedP
              exact ⟨p2, hw2, ends_trans (hP.2.1.lt hB hw2) he2 (ends_symm hp he')⟩
            | s1 x2 p2 d d' mm => exact ends_trans hP.1 hedP (ends_symm hp he')
            | s2 x2 p2 c d d' mm => exact ends_trans hP.1 hedP (ends_symm hp he')
    · rw [e]
      obtain ⟨r1, r2, -⟩ := hR
      refine ⟨⟨by simp [r1], (r2.blk hB hG p).1, fun h => (by cases h)⟩, fun hfP _ _ =>
        ⟨nwT_of rfl rfl (r2.blk hB hG p).2 (by simp [stg]) (by cases c <;> simp [stg]),
          fun hfe => hblk x c d p rfl hw he hfP hfe⟩⟩
  refine ⟨_, _, Or.inl ⟨rfl, rfl⟩, cP.1, cR.1, fun h1 h2 h3 h4 => ?_⟩
  obtain ⟨c1, c2⟩ := cR.2 h1 h2 h4
  rcases cP.2 h1 h3 with h5 | ⟨h5, h6⟩
  · exact pot_lt1 h5 c1
  · rw [h6]; have := c2 h5; unfold pot; omega

/-- **The step of the pair.** -/
theorem good_nx {G : PortGraph V D} {h b : V} {bd : V → Option (Nm D)} (hB : BOK G h b bd)
    (hL : NoLoops G) (hG : (footprint G).Connected) {P R : Tr V D} (H : Good G h b bd P R)
    {m : V → Fin D → Bool}
    (hs : ∀ x p, p.val < G.degree x → m (G.nbr x p) (G.rev x p) = m x p)
    (hc : (missingEnds G m).ncard ≤ 2) (hm : (snap G m).Connected)
    (hNP : ∀ x c d p, int G b bd P R = .mv (.fr x c d) → want d = some p → fe m P = false →
      G.nbr x p ≠ b → nmd bd (G.nbr x p))
    (hNR : ∀ x c d p, int G b bd R P = .mv (.fr x c d) → want d = some p → fe m R = false →
      G.nbr x p ≠ b → nmd bd (G.nbr x p)) :
    ∃ A B, ((A = (nx G b bd m P R).getD .fin ∧ B = (nx G b bd m R P).getD .fin) ∨
        (A = (nx G b bd m R P).getD .fin ∧ B = (nx G b bd m P R).getD .fin)) ∧
      Good G h b bd A B ∧ (P ≠ .fin → R ≠ .fin → nx G b bd m P R ≠ none →
        nx G b bd m R P ≠ none → pot G h A B < pot G h P R) := by
  obtain ⟨A, B, h1, h2, h3, h4⟩ := out_nx hB hL hG H hs hc hm hNP hNR
  have hd : Dis G ((nx G b bd m P R).getD .fin) ((nx G b bd m R P).getD .fin) := by
    cases e1 : nx G b bd m P R with
    | none => exact dis_fin_l G _
    | some P' =>
      cases e2 : nx G b bd m R P with
      | none => exact dis_fin_r G _
      | some R' => exact dis_nx hB hG H.1 H.2.1 H.2.2 hs e1 e2
  refine ⟨A, B, h1, ⟨h2, h3, ?_⟩, h4⟩
  rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hd
  · exact hd.symm hB h3

end

section

variable {D : ℕ} {V : Type*} [Fintype V] [DecidableEq V]

/-! ## The run -/

/-- A triple becomes finished only by a termination. -/
theorem nx_ne_fin {G : PortGraph V D} {b : V} {bd : V → Option (Nm D)} {m : V → Fin D → Bool}
    {T O : Tr V D} (hT : T ≠ .fin) : nx G b bd m T O ≠ some .fin := by
  intro h
  cases T with
  | fin => exact hT rfl
  | fr x c d =>
    simp only [nx, int] at h
    repeat' split at h
    all_goals simp only [aftf, nxt] at h
    all_goals (repeat' split at h)
    all_goals simp at h
  | s1 x p d d' mm =>
    simp only [nx, int] at h
    repeat' split at h
    all_goals simp only [aftf, nxt] at h
    all_goals (repeat' split at h)
    all_goals simp at h
  | s2 x p c d d' mm =>
    simp only [nx, int, aftf, nxt] at h
    split at h <;> simp at h

/-- The state between cycles: the pair, one of them persistent (`t0`), is correct. -/
def InvC (G : PortGraph V D) (h b : V) (c : DConfig V ℕ D 6) (T : Bool → Tr V D) (t0 : Bool) :
    Prop :=
  ∃ bd, BOK G h b bd ∧ Good G h b bd (T t0) (T (!t0)) ∧ Rel G b c (fun σ => ag0 G b (T σ.1) σ.2) 0 bd

/-- **One cycle of the run**: the invariant is kept, everything that terminates is right, and
either the goal is met or the potential falls. -/
theorem step {G : PortGraph V D} {h b : V} (hL : NoLoops G) (hG : (footprint G).Connected)
    {c : DConfig V ℕ D 6} {T : Bool → Tr V D} {t0 : Bool} (H : InvC G h b c T t0)
    (m m1 m2 : V → Fin D → Bool)
    (hs : ∀ x p, p.val < G.degree x → m (G.nbr x p) (G.rev x p) = m x p)
    (hc : (missingEnds G m).ncard ≤ 2) (hm : (snap G m).Connected) :
    (∃ T' t1, InvC G h b (rd G b m2 (rd G b m1 (rd G b m c))) T' t1 ∧
      ((∀ t, T t ≠ .fin) → WSolved G b (rd G b m2 (rd G b m1 (rd G b m c))) ∨
        ((∀ t, T' t ≠ .fin) ∧ pot G h (T' t1) (T' (!t1)) < pot G h (T t0) (T (!t0))))) ∧
    Sound G b (fun i => match i with
        | 0 => c | 1 => rd G b m c | 2 => rd G b m1 (rd G b m c)
        | _ => rd G b m2 (rd G b m1 (rd G b m c))) := by
  obtain ⟨bd, hB, ⟨g1, g2, g3⟩, R⟩ := H
  have hSV : ∀ t, SV G b bd (T t) := by
    intro t
    by_cases ht : t = t0
    · rw [ht]; exact g1.sv hB
    · have : t = !t0 := by cases t <;> cases t0 <;> simp_all
      rw [this]; exact g2.sv hB
  obtain ⟨bd', hB', hE, hN, R', hS, hW⟩ := cycle_round hL hB T hSV R m m1 m2 hs
  refine ⟨?_, hS⟩
  have hN1 := hN t0
  have hN2 := hN (!t0)
  rw [Bool.not_not] at hN2
  obtain ⟨A, B, e, gA, hp⟩ := good_nx hB' hL hG ⟨g1.mono hE, g2.mono hE, g3⟩ hs hc hm
    (fun x c d p => hN1 x c d p) (fun x c d p => hN2 x c d p)
  let T' : Bool → Tr V D := fun t => (nx G b bd' m (T t) (T (!t))).getD .fin
  have fin' : (∀ t, T t ≠ .fin) → (∀ t, nx G b bd' m (T t) (T (!t)) ≠ none) → ∀ t, T' t ≠ .fin := by
    intro h1 h2 t h3
    obtain ⟨X, hX⟩ := Option.ne_none_iff_exists'.1 (h2 t)
    simp only [T', hX, Option.getD_some] at h3
    subst h3
    exact nx_ne_fin (h1 t) hX
  have main : ∀ t1, A = T' t1 → B = T' (!t1) →
      ∃ T' t1, InvC G h b (rd G b m2 (rd G b m1 (rd G b m c))) T' t1 ∧
      ((∀ t, T t ≠ .fin) → WSolved G b (rd G b m2 (rd G b m1 (rd G b m c))) ∨
        ((∀ t, T' t ≠ .fin) ∧ pot G h (T' t1) (T' (!t1)) < pot G h (T t0) (T (!t0)))) := by
    rintro t1 rfl rfl
    refine ⟨T', t1, ⟨bd', hB', gA, R'⟩, fun h1 => ?_⟩
    by_cases h2 : ∃ t, nx G b bd' m (T t) (T (!t)) = none
    · exact Or.inl (hW h2)
    · push Not at h2
      have h4 := h2 (!t0)
      rw [Bool.not_not] at h4
      exact Or.inr ⟨fin' h1 h2, hp (h1 _) (h1 _) (h2 t0) h4⟩
  rcases e with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · exact main t0 e1 (by simp only [T', Bool.not_not]; exact e2)
  · refine main (!t0) ?_ ?_
    · simp only [T', Bool.not_not]; exact e1
    · simp only [T', Bool.not_not]; exact e2

/-- The run of the protocol. -/
noncomputable abbrev rn (G : PortGraph V D) (h b : V) (miss : ℕ → V → Fin D → Bool) (t : ℕ) :
    DConfig V ℕ D 6 := drun G b h miss .whiteboards 1 .blind (prot D) t

/-- The first pair of triples. -/
noncomputable def T0 (G : PortGraph V D) (h : V) (t : Bool) : Tr V D :=
  .fr h false (ini t (G.degree h))

/-- The invariant holds after two rounds, with a potential of order `n E`. -/
theorem inv0 {G : PortGraph V D} {h b : V} (hG : (footprint G).Connected) (hb : b ≠ h)
    (miss : ℕ → V → Fin D → Bool) :
    InvC G h b (rn G h b miss 2) (T0 G h) false ∧
      (∀ i out, (rn G h b miss 1).base.status i = .done out →
        follow (net G) ((rn G h b miss 1).base.pos i) out = some b) ∧
      pot G h (T0 G h false) (T0 G h true) ≤
        5 * N3 V * (5 * Et G + 4) + 5 * (N3 V * Et G + 3 * (Fintype.card V + 1)) + 4 := by
  obtain ⟨bd, hB, R2, R1⟩ := start (G := G) hb (miss 0) (miss 1)
  have hM : MOK G bd [([], G.degree h)] [] := by
    refine ⟨fun e he => ?_, fun e he => (by cases he), List.nodup_nil⟩
    simp only [List.mem_singleton] at he; subst he; exact ⟨h, hB.root, rfl⟩
  have hF : Fs [([], G.degree h)] ([] : List (En D × Nm D)) [] [] :=
    feas_nil hB hG hM hB.root ⟨_, List.mem_singleton.2 rfl⟩
  refine ⟨⟨bd, hB, ⟨⟨rfl, PV.init hB, fun h => (by cases h)⟩, ⟨rfl, ⟨hB.root, by simp, hM, hF,
    fun e he => by cases he⟩, fun h => (by cases h)⟩, ?_⟩, R2⟩, R1.2.2, ?_⟩
  · exact ⟨fun _ _ h => h.elim, fun _ _ _ _ _ h => h, fun _ _ _ _ _ h => h⟩
  · have h1 := dst_card hM hB.root hF
    simp only [pot, ph, rh, T0, ini, eff, stg, psi, bet, Option.map_some, Option.getD_some, ul,
      Bool.false_eq_true, ite_false, ite_true, List.length_nil, Nat.sub_zero, N3]
    omega

/-- The invariant holds after every cycle. -/
theorem inv_all {G : PortGraph V D} {h b : V} (hL : NoLoops G) (hG : (footprint G).Connected)
    (hb : b ≠ h) {miss : ℕ → V → Fin D → Bool} (hm : Admissible 1 G miss) (k : ℕ) :
    ∃ T t0, InvC G h b (rn G h b miss (2 + 3 * k)) T t0 := by
  induction k with
  | zero => exact ⟨_, _, (inv0 hG hb miss).1⟩
  | succ k ih =>
    obtain ⟨T, t0, H⟩ := ih
    obtain ⟨⟨T', t1, H', -⟩, -⟩ := step hL hG H (miss (2 + 3 * k)) (miss (2 + 3 * k + 1))
      (miss (2 + 3 * k + 2)) (hm.symm _) (hm.count _) (hm.connected _)
    exact ⟨T', t1, H'⟩

/-- Every agent that terminates, at any time, outputs the port to the black hole. -/
theorem sound {G : PortGraph V D} {h b : V} (hL : NoLoops G) (hG : (footprint G).Connected)
    (hb : b ≠ h) {miss : ℕ → V → Fin D → Bool} (hm : Admissible 1 G miss) :
    Sound G b (rn G h b miss) := by
  intro t i out hd
  match t with
  | 0 => cases hd
  | 1 => exact (inv0 hG hb miss).2.1 i out hd
  | t + 2 =>
    obtain ⟨T, t0, H⟩ := inv_all hL hG hb hm (t / 3)
    obtain ⟨-, hS⟩ := step hL hG H (miss (2 + 3 * (t / 3))) (miss (2 + 3 * (t / 3) + 1))
      (miss (2 + 3 * (t / 3) + 2)) (hm.symm _) (hm.count _) (hm.connected _)
    have h3 : t % 3 = 0 ∨ t % 3 = 1 ∨ t % 3 = 2 := by omega
    rcases h3 with h3 | h3 | h3
    · have e : t + 2 = 2 + 3 * (t / 3) := by omega
      rw [e] at hd ⊢; exact hS 0 i out hd
    · have e : t + 2 = 2 + 3 * (t / 3) + 1 := by omega
      rw [e] at hd ⊢; exact hS 1 i out hd
    · have e : t + 2 = 2 + 3 * (t / 3) + 2 := by omega
      rw [e] at hd ⊢; exact hS 2 i out hd

/-- With potential below `n`, the goal is met within `n` cycles. -/
theorem ends_run {G : PortGraph V D} {h b : V} (hL : NoLoops G) (hG : (footprint G).Connected)
    {miss : ℕ → V → Fin D → Bool} (hm : Admissible 1 G miss) : ∀ (n k : ℕ) (T : Bool → Tr V D)
    (t0 : Bool), InvC G h b (rn G h b miss (2 + 3 * k)) T t0 → (∀ t, T t ≠ .fin) →
    pot G h (T t0) (T (!t0)) < n → ∃ k' ≤ k + n, WSolved G b (rn G h b miss (2 + 3 * k'))
  | 0, _, _, _, _, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, k, T, t0, H, hf, hp => by
    obtain ⟨⟨T', t1, H', h1⟩, -⟩ := step hL hG H (miss (2 + 3 * k)) (miss (2 + 3 * k + 1))
      (miss (2 + 3 * k + 2)) (hm.symm _) (hm.count _) (hm.connected _)
    rcases h1 hf with h1 | ⟨h1, h2⟩
    · exact ⟨k + 1, by omega, h1⟩
    · obtain ⟨k', h3, h4⟩ := ends_run hL hG hm n (k + 1) T' t1 H' h1 (by omega)
      exact ⟨k', by omega, h4⟩

/-- A connected footprint with two nodes has at least as many directed edges as nodes. -/
theorem card_le_Et {G : PortGraph V D} (hG : (footprint G).Connected) {b h : V} (hb : b ≠ h) :
    Fintype.card V ≤ Et G ∧ 2 ≤ Fintype.card V := by
  refine ⟨?_, ?_⟩
  · have hdeg : ∀ x, 1 ≤ G.degree x := by
      intro x
      obtain ⟨y, hy⟩ : ∃ y, y ≠ x := by
        by_cases e : b = x
        · exact ⟨h, fun h' => hb (e.trans h'.symm)⟩
        · exact ⟨b, e⟩
      obtain ⟨w⟩ := hG.preconnected x y
      cases w with
      | nil => exact absurd rfl hy
      | cons ha _ =>
        rw [footprint, snap, SimpleGraph.fromRel_adj] at ha
        rcases ha.2 with ⟨p, hp, -, -⟩ | ⟨p, hp, -, e⟩
        · omega
        · have := G.rev_valid _ _ hp
          rw [e] at this; omega
    calc Fintype.card V = ∑ _x : V, 1 := by simp
      _ ≤ Et G := Finset.sum_le_sum fun x _ => hdeg x
  · exact Fintype.one_lt_card_iff.2 ⟨b, h, hb⟩

/-- **[Kaur2026Dynamic] Theorem 6.3, for one graph**: six agents solve it within
`1000 E ^ 2` rounds, `E` the number of directed edges. -/
theorem six_solve {G : PortGraph V D} {h : V} (hL : NoLoops G) (hG : (footprint G).Connected) :
    RoundBound 1 G h .whiteboards 1 .blind (prot D) 6 (1000 * (2 * (Et G / 2) + 1) ^ 2) := by
  intro b hb miss hm
  obtain ⟨h0, -, h1⟩ := inv0 hG hb miss
  obtain ⟨k, h2, h3⟩ := ends_run hL hG hm _ 0 _ _ h0 (fun t => by simp [T0]) (Nat.lt_succ_self _)
  refine ⟨2 + 3 * k, ?_, h3, sound hL hG hb hm⟩
  obtain ⟨h4, h5⟩ := card_le_Et hG hb
  have h6 : Et G ≤ 2 * (Et G / 2) + 1 := by omega
  generalize 2 * (Et G / 2) + 1 = F at h6 ⊢
  have h7 : N3 V ≤ 5 * F := by unfold N3; omega
  have h8 : N3 V * Et G ≤ 5 * F * F := Nat.mul_le_mul h7 h6
  have h9 : 5 * N3 V * (5 * Et G + 4) = 25 * (N3 V * Et G) + 20 * N3 V := by ring
  have h10 : 2 * F ≤ F * F := Nat.mul_le_mul_right _ (by omega)
  have h11 : 5 * F * F = 5 * (F * F) := by ring
  have h12 : 1000 * F ^ 2 = 1000 * (F * F) := by ring
  change k ≤ 0 + (pot G h (T0 G h false) (T0 G h true) + 1) at h2
  omega

/-! ## The row -/

/-- **The algorithm**: six agents. -/
noncomputable def algo : NoneAlgo where
  P D := prot D
  k := 6

/-- The axes of the variant's model. -/
abbrev wbAxes : DynAxes where
  knowledge := .none
  marking := .whiteboards
  sensing := .blind
  topology := .arbitrary
  missing := 1

/-- The algorithm needs `O(m^2)` rounds on every admitted graph. -/
theorem algo_cost (w : DGraphInst) (hw : (footprint w.G).Connected) :
    CostBound wbAxes algo w (1000 * (2 * ((∑ x, w.G.degree x) / 2) + 1) ^ 2) := by
  intro b hb miss hm
  exact six_solve (V := Fin w.n) w.noLoops hw b hb miss hm

/-- The graph with one edge. -/
def edgeG : PortGraph (Fin 2) 1 where
  degree := fun _ => 1
  degree_le := fun _ => le_rfl
  nbr := fun x _ => 1 - x
  nbr_inj := fun _ p q _ _ h => absurd (Subsingleton.elim p q) h
  rev := fun _ p => p
  rev_valid := fun _ p _ => p.isLt
  rev_spec := fun x _ _ => by revert x; decide

/-- The footprint of the graph with one edge is connected. -/
theorem edgeG_connected : (footprint edgeG).Connected := by
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨0, fun v => ?_⟩
  by_cases hv : v = 0
  · subst hv; exact SimpleGraph.Reachable.refl _
  · refine SimpleGraph.Adj.reachable ?_
    rw [footprint, snap, SimpleGraph.fromRel_adj]
    refine ⟨fun h => hv h.symm, Or.inl ⟨0, Nat.one_pos, rfl, ?_⟩⟩
    show (1 : Fin 2) - 0 = v
    revert hv; revert v; decide

/-- The graph with one edge has no loop. -/
theorem edgeG_noLoops : NoLoops edgeG := fun x _ _ =>
  (by decide : ∀ x : Fin 2, (1 : Fin 2) - x ≠ x) x

/-- The graph with one edge, an admitted instance. -/
def edgeInst : DGraphInst where
  n := 2
  D := 1
  G := edgeG
  h := 0
  noLoops := edgeG_noLoops

/-- **[Kaur2026Dynamic] Theorem 6.3 (p. 31)**: on every 1-interval connected graph with whiteboards,
six co-located agents that know neither the graph nor its size locate the black hole in `O(|E|^2)`
rounds. -/
theorem obligation_Kaur2026Dynamic_dynamic_whiteboards_0 :
    Claims.black_hole_search.obligation_Kaur2026Dynamic_dynamic_whiteboards_0_at_model := by
  refine ⟨algo, 0, ⟨edgeInst, edgeG_connected, le_rfl⟩,
    trivial, trivial, ⟨⟨9000, fun w hw => ?_⟩, fun w hw => ⟨_, algo_cost w hw.1⟩⟩, fun w hw => ?_⟩
  · refine (cost_le wbAxes algo w _ (algo_cost w hw.1)).trans ?_
    show 1000 * (2 * ((∑ x, (w : DGraphInst).G.degree x) / 2) + 1) ^ 2 ≤
      9000 * ((∑ x, (w : DGraphInst).G.degree x) / 2) ^ 2 + 9000
    generalize (∑ x, (w : DGraphInst).G.degree x) / 2 = e
    rcases Nat.eq_zero_or_pos e with rfl | he
    · norm_num
    · have : (2 * e + 1) ^ 2 ≤ (3 * e) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      have h2 : (3 * e) ^ 2 = 9 * e ^ 2 := by ring
      omega
  · intro b hb miss hm
    obtain ⟨T, -, h⟩ := algo_cost w hw.1 b hb miss hm
    exact ⟨T, h⟩

end

end MobilityMatters.Survey.BlackHoleSearch.Rows.DynamicWhiteboardsUpper
