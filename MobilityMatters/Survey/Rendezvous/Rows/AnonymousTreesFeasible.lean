module

public import MobilityMatters.Formalization.Bound.Rendezvous.AnonymousTreesSimultaneous
public import MobilityMatters.Techniques.GraphInstances.PathInstance
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Logic.Equiv.List

@[expose] public section

/-!
# Rendezvous in trees from every feasible start, simultaneous start (hub task #6713)

[Fraigniaud2013Delays] Sect. 1.1 and Fact 1.1 (PDF p.2): two identical agents that start in the same
round can meet in a tree whenever their start nodes are not perfectly symmetrizable (Definition 1.2).
The row is read on `model_anonymous_trees_simultaneous_feasible`; one program meets on all its
instances.

**The algorithm** (not the paper's; it needs no centre of the tree and never learns the tree).  The
pairs `(s, o)` of a port sequence `s` and a list `o` of observations (degree, arrival port) are
enumerated.  Phase `k` has two blocks of `2 |s| + 1` rounds each, for the `k`-th pair `(s, o)`: the agent
follows `s` and returns home along the arrival ports; then it does so again if it observed exactly
`o`, and otherwise waits at home as long.  The phases of the two agents are aligned (simultaneous
start).  If some port sequence gives different observations from the two start nodes, extend it to a
sequence `s` that leads from the first start to the second; in the phase of `s` and the first agent's
observations, the first agent walks to the home of the second while the second waits there.
**Trees are used once**: if every port sequence gives the same observations from the two start
nodes, then following the ports of the tree paths is an automorphism that preserves the instance's
port labelling and carries one start to the other, so the starts are perfectly symmetrizable.

| source | Lean | status |
|---|---|---|
| tree step of the proof: equal observations from both starts imply perfectly symmetrizable ([Fraigniaud2013Delays] Def. 1.2, p.2) | `perfectlySymmetrizable_of_sim` | PROVED |
| the solo runs of the program from distinguishable starts are at a common node in some round | `solo_meet` | PROVED |
| [Fraigniaud2013Delays] Sect. 1.1 and Fact 1.1 (p.2), feasible direction: one algorithm meets, with simultaneous start, from every start that is not perfectly symmetrizable | `obligation_Fraigniaud2013Delays_anonymous_trees_simultaneous_0` | PROVED |
| the meeting round is bounded on every admitted instance (not asked by the row) | `time_bounded` | PROVED |
| non-vacuity: an admitted instance (path of three nodes, leaf and centre) | `leafCentre_ok`, `leafCentre_feasible` | PROVED |
| [Fraigniaud2013Delays] Theorem 4.1, memory `O(log ℓ + log log n)` | -- | NOT STATED |

**Declared deviations.** The row asks only for finite measures: the memory bound of the source is
NOT STATED, and the register of this program (bounded on each instance) is much larger.  The program
is not the source's algorithm.  An agent that sees the other agent at its node stays there.  The
view of the engine shows the arrival port of a port before the move; the program records it only for
the port it takes, where the source's agent learns it on entering the next node.
-/

namespace MobilityMatters.Survey.Rendezvous.Rows.AnonymousTreesFeasible

open MobilityMatters.Graphs.AgentsRound

/-! ## Port sequences: end node, observations, return ports -/

section walks

variable {V : Type*} {D : ℕ} (G : PortGraph V D)

/-- The node reached from `x` by the instruction `o`: a port, or `none` to stay; a port the node
does not have is a stay. -/
def stp (x : V) : Option ℕ → V
  | some p => if h : p < G.degree x then G.nbr x ⟨p, h.trans_le (G.degree_le x)⟩ else x
  | none => x

/-- The instruction that undoes `o` taken at `x`: the arrival port, or `none` after a stay. -/
def back (x : V) : Option ℕ → Option ℕ
  | some p => if h : p < G.degree x then some (G.rev x ⟨p, h.trans_le (G.degree_le x)⟩).val else none
  | none => none

/-- The last node of the walk that follows the instructions `l` from `x`. -/
def wend : V → List (Option ℕ) → V
  | x, [] => x
  | x, o :: l => wend (stp G x o) l

/-- The observations of that walk: at every instruction the degree and the arrival port. -/
def obs : V → List (Option ℕ) → List (ℕ × Option ℕ)
  | _, [] => []
  | x, o :: l => (G.degree x, back G x o) :: obs (stp G x o) l

/-- The stack of return instructions after that walk, on top of `st`. -/
def bks : V → List (Option ℕ) → List (Option ℕ) → List (Option ℕ)
  | _, [], st => st
  | x, o :: l, st => bks (stp G x o) l (back G x o :: st)

/-- A port the node has leads to its neighbour. -/
theorem stp_lt {x : V} {p : ℕ} (h : p < G.degree x) :
    stp G x (some p) = G.nbr x ⟨p, h.trans_le (G.degree_le x)⟩ := dite_eq_left h

/-- A port the node does not have is a stay. -/
theorem stp_ge {x : V} {p : ℕ} (h : ¬ p < G.degree x) : stp G x (some p) = x := dite_eq_right h

/-- The return instruction leads back. -/
theorem stp_back (x : V) (o : Option ℕ) : stp G (stp G x o) (back G x o) = x := by
  rcases o with _ | p
  · rfl
  · by_cases h : p < G.degree x
    · have h1 := G.rev_valid x ⟨p, h.trans_le (G.degree_le x)⟩ h
      have h2 := G.rev_spec x ⟨p, h.trans_le (G.degree_le x)⟩ h
      simp only [stp, back, h, dite_true, h1]
      exact h2
    · simp [stp, back, h]

/-- The walk along `a ++ b` is the walk along `b` from the end of the walk along `a`. -/
theorem wend_append (x : V) (a b : List (Option ℕ)) :
    wend G x (a ++ b) = wend G (wend G x a) b := by
  induction a generalizing x with
  | nil => rfl
  | cons o a ih => exact ih _

/-- The observations along `a ++ b` are those along `a`, then those along `b`. -/
theorem obs_append (x : V) (a b : List (Option ℕ)) :
    obs G x (a ++ b) = obs G x a ++ obs G (wend G x a) b := by
  induction a generalizing x with
  | nil => rfl
  | cons o a ih => exact congrArg _ (ih _)

/-- There is one observation for every instruction. -/
theorem obs_length (x : V) (a : List (Option ℕ)) : (obs G x a).length = a.length := by
  induction a generalizing x with
  | nil => rfl
  | cons o a ih => exact congrArg Nat.succ (ih _)

/-- Waiting instructions do not move the agent. -/
theorem wend_wait (x : V) (n : ℕ) : wend G x (List.replicate n none) = x := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

/-! ## The program on the graph: the solo run -/

/-- The state: block, instructions still to follow, stack of return instructions, observations. -/
abbrev St : Type := ℕ × List (Option ℕ) × List (Option ℕ) × List (ℕ × Option ℕ)

/-- The `k`-th pair of a port sequence and a list of observations. -/
@[irreducible] def ph (k : ℕ) : List (Option ℕ) × List (ℕ × Option ℕ) := Denumerable.ofNat _ k

/-- The instructions of the block after block `m`, given the observations `tr` of block `m`: block
`2 k` follows the sequence of phase `k`; block `2 k + 1` follows it again if the observations are those
of phase `k`, and waits as long otherwise. -/
@[irreducible] def nxt (m : ℕ) (tr : List (ℕ × Option ℕ)) : List (Option ℕ) :=
  if m % 2 = 0 then
    if tr = (ph (m / 2)).2 then (ph (m / 2)).1 else List.replicate (ph (m / 2)).1.length none
  else (ph (m / 2 + 1)).1

/-- The state before the first round. -/
def ini : St := (0, (ph 0).1, [], [])

/-- The instruction of the round. -/
def cur : St → Option ℕ
  | (_, o :: _, _, _) => o
  | (_, [], o :: _, _) => o
  | (_, [], [], _) => none

/-- The next state, from the degree `d` and the arrival port `bk` of the instruction. -/
def upd (d : ℕ) (bk : Option ℕ) : St → St
  | (m, _ :: l, st, tr) => (m, l, bk :: st, tr ++ [(d, bk)])
  | (m, [], _ :: st, tr) => (m, [], st, tr)
  | (m, [], [], tr) => (m + 1, nxt m tr, [], [])

/-- One round of the solo run. -/
def sstep (x : V × St) : V × St :=
  (stp G x.1 (cur x.2), upd (G.degree x.1) (back G x.1 (cur x.2)) x.2)

/-- The way out of a block: the agent follows `l`, stacks the return ports and records
the observations. -/
theorem run_fwd (l : List (Option ℕ)) (x : V) (m : ℕ) (st : List (Option ℕ))
    (tr : List (ℕ × Option ℕ)) :
    (sstep G)^[l.length] (x, (m, l, st, tr)) =
      (wend G x l, (m, [], bks G x l st, tr ++ obs G x l)) := by
  induction l generalizing x st tr with
  | nil => simp [wend, bks, obs]
  | cons o l ih =>
    rw [List.length_cons, Function.iterate_succ_apply]
    refine (ih (stp G x o) (back G x o :: st) (tr ++ [(G.degree x, back G x o)])).trans ?_
    simp [wend, bks, obs]

/-- The way home of a block: the agent empties the stack of return ports. -/
theorem run_bwd (l : List (Option ℕ)) (x : V) (m : ℕ) (st : List (Option ℕ))
    (tr : List (ℕ × Option ℕ)) :
    (sstep G)^[l.length] (wend G x l, (m, [], bks G x l st, tr)) = (x, (m, [], st, tr)) := by
  induction l generalizing x st with
  | nil => rfl
  | cons o l ih =>
    rw [List.length_cons, Function.iterate_succ_apply']
    refine (congrArg (sstep G) (ih (stp G x o) (back G x o :: st))).trans ?_
    exact Prod.ext (stp_back G x o) rfl

/-- **One block**: out along `l`, home, and on to the next block. -/
theorem run_block (l : List (Option ℕ)) (x : V) (m : ℕ) :
    (sstep G)^[1 + (l.length + l.length)] (x, (m, l, [], [])) =
      (x, (m + 1, nxt m (obs G x l), [], [])) := by
  rw [Function.iterate_add_apply, Function.iterate_add_apply, run_fwd, run_bwd]
  rfl

/-- The second block of a phase is as long as the first, whether the agent walks or waits. -/
theorem nxt_even_length (k : ℕ) (tr : List (ℕ × Option ℕ)) :
    (nxt (2 * k) tr).length = (ph k).1.length := by
  have h1 : 2 * k % 2 = 0 := by omega
  have h2 : 2 * k / 2 = k := by omega
  unfold nxt
  rw [ite_eq_left h1, h2]
  split_ifs <;> simp

/-- After the second block of phase `k` comes the first block of phase `k + 1`. -/
theorem nxt_odd (k : ℕ) (tr : List (ℕ × Option ℕ)) : nxt (2 * k + 1) tr = (ph (k + 1)).1 := by
  have h1 : ¬ (2 * k + 1) % 2 = 0 := by omega
  have h2 : (2 * k + 1) / 2 = k := by omega
  unfold nxt
  rw [ite_eq_right h1, h2]

/-- **The phases are aligned**: from every start node phase `k` begins at home in the same round. -/
theorem run_phase (k : ℕ) :
    ∃ T, ∀ x : V, (sstep G)^[T] (x, ini) = (x, (2 * k, (ph k).1, [], [])) := by
  induction k with
  | zero => exact ⟨0, fun _ => rfl⟩
  | succ k ih =>
    obtain ⟨T, hT⟩ := ih
    refine ⟨(1 + ((ph k).1.length + (ph k).1.length)) +
      ((1 + ((ph k).1.length + (ph k).1.length)) + T), fun x => ?_⟩
    rw [Function.iterate_add_apply (sstep G) (1 + _), Function.iterate_add_apply (sstep G) (1 + _),
      hT, run_block]
    have h := run_block G (nxt (2 * k) (obs G x (ph k).1)) x (2 * k + 1)
    rw [nxt_even_length, nxt_odd] at h
    exact h

/-- **The solo runs meet** from two start nodes that some port sequence tells apart, when the
second can be reached from every node. -/
theorem solo_meet (u v : V) (hreach : ∀ x, ∃ t, wend G x t = v) (s : List (Option ℕ))
    (hs : obs G u s ≠ obs G v s) :
    ∃ r, ((sstep G)^[r] (u, ini)).1 = ((sstep G)^[r] (v, ini)).1 := by
  obtain ⟨t, ht⟩ := hreach (wend G u s)
  have hl : wend G u (s ++ t) = v := by rw [wend_append, ht]
  have ho : obs G v (s ++ t) ≠ obs G u (s ++ t) := by
    intro h
    rw [obs_append, obs_append] at h
    exact hs (List.append_inj h (by rw [obs_length, obs_length])).1.symm
  generalize s ++ t = l at hl ho
  obtain ⟨k, hk⟩ : ∃ k, ph k = (l, obs G u l) :=
    ⟨Encodable.encode (l, obs G u l), by unfold ph; exact Denumerable.ofNat_encode _⟩
  obtain ⟨T, hT⟩ := run_phase G k
  have h1 : 2 * k % 2 = 0 := by omega
  have h2 : 2 * k / 2 = k := by omega
  have hu : nxt (2 * k) (obs G u l) = l := by
    unfold nxt; rw [ite_eq_left h1, h2, hk]; exact ite_eq_left rfl
  have hv : nxt (2 * k) (obs G v l) = List.replicate l.length none := by
    unfold nxt; rw [ite_eq_left h1, h2, hk]; exact ite_eq_right ho
  refine ⟨l.length + ((1 + (l.length + l.length)) + T), ?_⟩
  have key : ∀ x, (sstep G)^[l.length + ((1 + (l.length + l.length)) + T)] (x, ini) =
      (sstep G)^[l.length] (x, (2 * k + 1, nxt (2 * k) (obs G x l), [], [])) := by
    intro x
    rw [Function.iterate_add_apply (sstep G) l.length,
      Function.iterate_add_apply (sstep G) (1 + _), hT, hk, run_block]
  rw [key, key, hu, hv, run_fwd, hl]
  have h := run_fwd G (List.replicate l.length none) v (2 * k + 1) [] []
  rw [List.length_replicate] at h
  rw [h, wend_wait]

/-! ## Equal observations in a tree: perfectly symmetrizable -/

/-- Every port sequence gives the same observations from `a` and from `y`. -/
def Sim (a y : V) : Prop := ∀ s, obs G a s = obs G y s

variable {G}

/-- Nodes with equal observations have equal degrees. -/
theorem Sim.deg {a y : V} (h : Sim G a y) : G.degree a = G.degree y := by
  have := h [none]
  simp only [obs, List.cons.injEq, Prod.mk.injEq] at this
  exact this.1.1

/-- Nodes with equal observations have equal arrival ports. -/
theorem Sim.back {a y : V} (h : Sim G a y) (o : Option ℕ) : back G a o = back G y o := by
  have := h [o]
  simp only [obs, List.cons.injEq, Prod.mk.injEq] at this
  exact this.1.2

/-- Equal observations are preserved along a port sequence. -/
theorem Sim.wend {a y : V} (h : Sim G a y) (s : List (Option ℕ)) :
    Sim G (wend G a s) (wend G y s) := by
  induction s generalizing a y with
  | nil => exact h
  | cons o s ih => exact ih fun t => (List.cons.inj (h (o :: t))).2

variable (G) in
open Classical in
/-- The port of `x` that leads to `y`. -/
noncomputable def portOf (x y : V) : Option ℕ :=
  if h : ∃ p : Fin D, p.val < G.degree x ∧ G.nbr x p = y then some h.choose.val else none

/-- A port that leads to `y` is the port that leads to `y`. -/
theorem portOf_eq {x y : V} {p : Fin D} (hp : p.val < G.degree x) (hy : G.nbr x p = y) :
    portOf G x y = some p.val := by
  have h : ∃ p : Fin D, p.val < G.degree x ∧ G.nbr x p = y := ⟨p, hp, hy⟩
  unfold portOf
  rw [dite_eq_left h]
  by_contra hne
  exact G.nbr_inj x _ p h.choose_spec.1 hp (fun he => hne (by rw [he]))
    (h.choose_spec.2.trans hy.symm)

/-- The step through a valid port of type `Fin D`. -/
theorem stp_some {x : V} {p : Fin D} (hp : p.val < G.degree x) :
    stp G x (some p.val) = G.nbr x p := by
  simp [stp, hp]

/-- The arrival port of a valid port of type `Fin D`. -/
theorem back_some {x : V} {p : Fin D} (hp : p.val < G.degree x) :
    back G x (some p.val) = some (G.rev x p).val := by
  simp [back, hp]

variable {H : SimpleGraph V}
  (compat : ∀ v w, H.Adj v w ↔ ∃ p : Fin D, p.val < G.degree v ∧ G.nbr v p = w)

include compat

/-- The port of `x` that leads to a neighbour `y` leads to `y`. -/
theorem stp_portOf {x y : V} (h : H.Adj x y) : stp G x (portOf G x y) = y := by
  obtain ⟨p, hp, hy⟩ := (compat x y).1 h
  rw [portOf_eq hp hy, stp_some hp, hy]

/-- The arrival port of the edge from `x` to `y` is the port of `y` that leads to `x`. -/
theorem back_portOf {x y : V} (h : H.Adj x y) : back G x (portOf G x y) = portOf G y x := by
  obtain ⟨p, hp, rfl⟩ := (compat x y).1 h
  rw [portOf_eq hp rfl, back_some hp, portOf_eq (G.rev_valid x p hp) (G.rev_spec x p hp)]

omit compat in
variable (G) in
/-- The ports along a walk of the underlying graph. -/
noncomputable def plist : ∀ {a b : V}, H.Walk a b → List (Option ℕ)
  | _, _, .nil => []
  | a, _, .cons (v := c) _ q => portOf G a c :: plist q

omit compat in
/-- The ports along a walk extended by one edge. -/
theorem plist_concat {a b c : V} (W : H.Walk a b) (h : H.Adj b c) :
    plist G (W.concat h) = plist G W ++ [portOf G b c] := by
  induction W with
  | nil => rfl
  | cons h' q ih => exact congrArg _ (ih h)

/-- Following the ports along a walk leads to its end. -/
theorem wend_plist {a b : V} (W : H.Walk a b) : wend G a (plist G W) = b := by
  induction W with
  | nil => rfl
  | cons h q ih =>
    change wend G (stp G _ (portOf G _ _)) (plist G q) = _
    rw [stp_portOf compat h, ih]

/-- **Equal observations from two nodes of a finite tree imply that they are perfectly
symmetrizable** ([Fraigniaud2013Delays] Definition 1.2), with the instance's own port labelling. -/
theorem perfectlySymmetrizable_of_sim [Finite V] [∀ v, Fintype (H.neighborSet v)]
    (hT : H.IsTree) {u v : V} (huv : Sim G u v) :
    Assemble.GraphAgents.PerfectlySymmetrizableNodes H u v := by
  classical
  choose P hP hPu using fun x => hT.existsUnique_path u x
  let f : V → V := fun x => wend G v (plist G (P x))
  have hsim : ∀ x, Sim G x (f x) := fun x => by
    have h := huv.wend (plist G (P x))
    rwa [wend_plist compat] at h
  have hfu : f u = v := by
    have : P u = .nil := (hPu u .nil SimpleGraph.Walk.IsPath.nil).symm
    change wend G v (plist G (P u)) = v
    rw [this]; rfl
  -- `f` follows the ports
  have hext : ∀ {x y} (h : H.Adj x y), y ∉ (P x).support → f y = stp G (f x) (portOf G x y) := by
    intro x y h hy
    have : P y = (P x).concat h := (hPu y _ ((hP x).concat hy h)).symm
    change wend G v (plist G (P y)) = _
    rw [this, plist_concat, wend_append]
    rfl
  have hf : ∀ {x y}, H.Adj x y → f y = stp G (f x) (portOf G x y) := by
    intro x y h
    by_cases hy : y ∈ (P x).support
    · have hx : x ∉ (P y).support := by
        have : P y = (P x).takeUntil y hy := (hPu y _ ((hP x).takeUntil hy)).symm
        rw [this]
        exact SimpleGraph.Walk.endpoint_notMem_support_takeUntil (hP x) hy h.ne
      have h1 := hext h.symm hx
      have h2 := stp_back G (f y) (portOf G y x)
      rw [← h1, ← (hsim y).back, back_portOf compat h.symm] at h2
      exact h2.symm
    · exact hext h hy
  have hport : ∀ {x y}, H.Adj x y → H.Adj (f x) (f y) ∧ portOf G (f x) (f y) = portOf G x y := by
    intro x y h
    obtain ⟨p, hp, hy⟩ := (compat x y).1 h
    have hp' : p.val < G.degree (f x) := (hsim x).deg ▸ hp
    have h1 := hf h
    rw [portOf_eq hp hy, stp_some hp'] at h1
    exact ⟨(compat _ _).2 ⟨p, hp', h1.symm⟩, by rw [portOf_eq hp hy, portOf_eq hp' h1.symm]⟩
  have hlift : ∀ {x y'}, H.Adj (f x) y' → ∃ y, H.Adj x y ∧ f y = y' := by
    intro x y' h
    obtain ⟨p, hp, hy⟩ := (compat _ _).1 h
    have hp' : p.val < G.degree x := (hsim x).deg.symm ▸ hp
    have ha : H.Adj x (G.nbr x p) := (compat _ _).2 ⟨p, hp', rfl⟩
    exact ⟨_, ha, by rw [hf ha, portOf_eq hp' rfl, stp_some hp, hy]⟩
  have hsurj : Function.Surjective f := by
    intro y
    obtain ⟨W⟩ := hT.1.preconnected v y
    have : ∀ {a b : V}, H.Walk a b → (∃ x, f x = a) → ∃ x, f x = b := by
      intro a b W
      induction W with
      | nil => exact id
      | cons h q ih =>
        rintro ⟨x, rfl⟩
        obtain ⟨y, -, hy⟩ := hlift h
        exact ih ⟨y, hy⟩
    exact this W ⟨u, hfu⟩
  have hinj : Function.Injective f := Finite.injective_iff_surjective.2 hsurj
  have hbij : ∀ x, Set.BijOn (fun y => (portOf G x y).getD 0) (H.neighborSet x)
      (Set.Iio (G.degree x)) := by
    intro x
    refine ⟨?_, ?_, ?_⟩
    · intro y hy
      obtain ⟨p, hp, h⟩ := (compat x y).1 hy
      simpa [portOf_eq hp h] using hp
    · intro y hy z hz hyz
      obtain ⟨p, hp, h⟩ := (compat x y).1 hy
      obtain ⟨q, hq, h'⟩ := (compat x z).1 hz
      simp only [portOf_eq hp h, portOf_eq hq h', Option.getD_some] at hyz
      rw [← h, ← h', Fin.ext hyz]
    · intro p hp
      have hp : p < G.degree x := hp
      let q : Fin D := ⟨p, hp.trans_le (G.degree_le x)⟩
      exact ⟨G.nbr x q, (compat _ _).2 ⟨q, hp, rfl⟩, by simp [portOf_eq (p := q) hp rfl, q]⟩
  have hdeg : ∀ x, H.degree x = G.degree x := by
    intro x
    have h := (hbij x).ncard_eq
    rw [Set.ncard_eq_toFinset_card', Set.ncard_eq_toFinset_card'] at h
    simpa using h
  refine ⟨fun x y => (portOf G x y).getD 0, fun x => by rw [hdeg]; exact hbij x,
    { Equiv.ofBijective f ⟨hinj, hsurj⟩ with
      map_rel_iff' := fun {x y} => ⟨fun h => ?_, fun h => (hport h).1⟩ }, fun x y h => ?_, hfu⟩
  · obtain ⟨z, hz, he⟩ := hlift (x := x) h
    exact hinj he ▸ hz
  · exact congrArg (Option.getD · 0) (hport h).2

/-- In a connected graph every node is reached by a port sequence. -/
theorem exists_wend (hc : H.Connected) (x y : V) : ∃ t, wend G x t = y := by
  obtain ⟨W⟩ := hc.preconnected x y
  exact ⟨_, wend_plist compat W⟩

end walks

/-! ## The program in the engine -/

open MobilityMatters.Common MobilityMatters.Formalization MobilityMatters.Graphs
open MobilityMatters.Assemble.GraphAgents MobilityMatters.Assemble.GraphAgents.Compose
open MobilityMatters.Survey.Rendezvous.Models MobilityMatters.Schedule

/-- The action of an instruction at a node of degree `d`. -/
def mkAct (D d : ℕ) : Option ℕ → AgentAct (Fin D)
  | some p => if h : p < d ∧ p < D then .leave ⟨p, h.2⟩ else .stay
  | none => .stay

/-- The arrival port of an instruction, read from the view. -/
def rdBack (D d : ℕ) (arr : Fin D → Fin D) : Option ℕ → Option ℕ
  | some p => if h : p < d ∧ p < D then some (arr ⟨p, h.2⟩).val else none
  | none => none

/-- **The program**: two agents, one control state, the state `St` in the register; an agent that
sees the other one stays. -/
def prog : GraphAgentProgram where
  agents := 2
  hagents := by omega
  states := 1
  hstates := le_rfl
  dataStates := 1
  hdata := le_rfl
  usesReg := true
  init := 0
  initLight := fun _ => ⟨⟨none, 0⟩, none, (Encodable.encode ini : ℕ)⟩
  compute := fun D _ snap =>
    if 2 ≤ snap.extra then (0, snap.own, .stay)
    else
      (0, { snap.own with
          reg := (Encodable.encode (upd snap.degree
            (rdBack D snap.degree snap.arrival (cur (Denumerable.ofNat St snap.own.reg)))
            (Denumerable.ofNat St snap.own.reg)) : ℕ) },
        mkAct D snap.degree (cur (Denumerable.ofNat St snap.own.reg)))

/-- The program, with an output channel that produces nothing. -/
def algo : GraphAgentAlgorithm where
  program := prog
  output := fun _ => ⟨fun _ _ => ⟨none, none, none, none⟩⟩

/-- The program does not read the other agent's memory. -/
theorem prog_silent : prog.Silent := fun _ _ _ => rfl

/-- The node and the state of an agent. -/
def pOf {w : GraphAgentInstance} (c : Common.Configuration (graphAgentSystem w prog) prog.stateType)
    (i : Fin prog.agents) : Fin w.n × St :=
  ((c i).1.1, Denumerable.ofNat St (c i).1.2.reg)

/-- The view shows the number of agents at the node. -/
theorem look_extra_eq {w : GraphAgentInstance} (adv : (graphAgentSystem w prog).Adv)
    (c : Common.Configuration (graphAgentSystem w prog) prog.stateType) (i : Fin prog.agents) :
    ((graphAgentSystem w prog).look adv (fun j => (c j).1) i).extra =
      (@Finset.filter _ (fun a => @Eq (Fin w.n) (c a).1.1 (c i).1.1)
        (fun _ => instDecidableEqFin w.n _ _) Finset.univ).card := rfl

/-- An agent that sees the other one keeps its node and its register. -/
theorem step_still {w : GraphAgentInstance} (adv : (graphAgentSystem w prog).Adv)
    (c : Common.Configuration (graphAgentSystem w prog) prog.stateType) (i : Fin prog.agents)
    (hs : 2 ≤ ((graphAgentSystem w prog).look adv (fun j => (c j).1) i).extra) :
    pOf (Common.step (graphAgentSystem w prog) (prog.toAlgorithm w) Set.univ adv c) i =
      pOf c i := by
  unfold pOf Common.step
  simp only [Set.mem_univ, ite_true]
  have hc : prog.compute w.D (c i).2
      ((graphAgentSystem w prog).look adv (fun j => (c j).1) i) =
      (⟨0, prog.hstates⟩,
        ((graphAgentSystem w prog).look adv (fun j => (c j).1) i).own, .stay) := ite_eq_left hs
  simp only [GraphAgentProgram.toAlgorithm, GraphAgentProgram.computeFixed, hc]
  rfl

/-- The move of the engine is the step of the solo run. -/
theorem move_mkAct {w : GraphAgentInstance} (adv : (graphAgentSystem w prog).Adv)
    (pos : Fin prog.agents → (graphAgentSystem w prog).Pos × (graphAgentSystem w prog).Light)
    (i : Fin prog.agents) (o : Option ℕ) :
    (graphAgentSystem w prog).move adv pos i (mkAct w.D (w.G.degree (pos i).1) o) =
      stp w.G (pos i).1 o := by
  rcases o with _ | p
  · rfl
  · by_cases h : p < w.G.degree (pos i).1
    · have h' : p < w.G.degree (pos i).1 ∧ p < w.D := ⟨h, h.trans_le (w.G.degree_le _)⟩
      have ha : mkAct w.D (w.G.degree (pos i).1) (some p) = .leave ⟨p, h'.2⟩ := dite_eq_left h'
      rw [ha]
      exact (ite_eq_left (c := p < w.G.degree (pos i).1) h).trans (stp_lt w.G h).symm
    · have h' : ¬ (p < w.G.degree (pos i).1 ∧ p < w.D) := fun hh => h hh.1
      have ha : mkAct w.D (w.G.degree (pos i).1) (some p) = .stay := dite_eq_right h'
      rw [ha]
      exact (stp_ge w.G h).symm

/-- The arrival port read from the view is the one of the graph. -/
theorem rdBack_eq {w : GraphAgentInstance} (x : Fin w.n) (o : Option ℕ) :
    rdBack w.D (w.G.degree x) (fun p => if p.val < w.G.degree x then w.G.rev x p else p) o =
      back w.G x o := by
  rcases o with _ | p
  · rfl
  · by_cases h : p < w.G.degree x
    · have h' : p < w.G.degree x ∧ p < w.D := ⟨h, h.trans_le (w.G.degree_le _)⟩
      simp only [rdBack, back, dite_eq_left h', dite_eq_left h, ite_eq_left h]
    · have h' : ¬ (p < w.G.degree x ∧ p < w.D) := fun hh => h hh.1
      simp only [rdBack, back, dite_eq_right h', dite_eq_right h]

/-- An agent that is alone makes one round of its solo run. -/
theorem step_walk {w : GraphAgentInstance} (adv : (graphAgentSystem w prog).Adv)
    (c : Common.Configuration (graphAgentSystem w prog) prog.stateType) (i : Fin prog.agents)
    (hx : ((graphAgentSystem w prog).look adv (fun j => (c j).1) i).extra < 2) :
    pOf (Common.step (graphAgentSystem w prog) (prog.toAlgorithm w) Set.univ adv c) i =
      sstep w.G (pOf c i) := by
  unfold pOf Common.step
  simp only [Set.mem_univ, ite_true]
  have hc : prog.compute w.D (c i).2
      ((graphAgentSystem w prog).look adv (fun j => (c j).1) i) =
      (⟨0, prog.hstates⟩, { (c i).1.2 with
          reg := (Encodable.encode (upd (w.G.degree (c i).1.1)
            (back w.G (c i).1.1 (cur (Denumerable.ofNat St (c i).1.2.reg)))
            (Denumerable.ofNat St (c i).1.2.reg)) : ℕ) },
        mkAct w.D (w.G.degree (c i).1.1) (cur (Denumerable.ofNat St (c i).1.2.reg))) := by
    refine (ite_eq_right (by omega)).trans ?_
    exact congrArg (fun b => ((⟨0, prog.hstates⟩ : Fin prog.states), { (c i).1.2 with
        reg := (Encodable.encode (upd (w.G.degree (c i).1.1) b
          (Denumerable.ofNat St (c i).1.2.reg)) : ℕ) },
      mkAct w.D (w.G.degree (c i).1.1) (cur (Denumerable.ofNat St (c i).1.2.reg))))
      (rdBack_eq (w := w) (c i).1.1 (cur (Denumerable.ofNat St (c i).1.2.reg)))
  simp only [GraphAgentProgram.toAlgorithm, GraphAgentProgram.computeFixed, hc]
  unfold sstep
  rw [Denumerable.ofNat_encode]
  exact Prod.ext (move_mkAct adv (fun j => (c j).1) i _) rfl

/-- **The run follows the solo runs until their first common node, and stays there.** -/
theorem run_eq {w : GraphAgentInstance}
    (e : Common.RelaxedExecution (graphAgentSystem w prog) (prog.toAlgorithm w))
    (hfol : ∀ t i, e.FollowsStep t i) (hT : ∀ t, e.sched t = Set.univ)
    (x : Fin prog.agents → Fin w.n) (h0 : ∀ i, pOf (e.conf 0) i = (x i, ini)) (r0 : ℕ)
    (hr0 : ∀ i j, ((sstep w.G)^[r0] (x i, ini)).1 = ((sstep w.G)^[r0] (x j, ini)).1)
    (hmin : ∀ r < r0, ∀ i j, i ≠ j →
      ((sstep w.G)^[r] (x i, ini)).1 ≠ ((sstep w.G)^[r] (x j, ini)).1) (t : ℕ)
    (i : Fin prog.agents) : pOf (e.conf t) i = (sstep w.G)^[min t r0] (x i, ini) := by
  induction t generalizing i with
  | zero => simpa using h0 i
  | succ t ih =>
    have hs : e.conf (t + 1) = Common.step (graphAgentSystem w prog) (prog.toAlgorithm w)
        Set.univ (e.adv t) (e.conf t) := by
      rw [← hT t]; exact funext (hfol t)
    have hpos : ∀ j, (e.conf t j).1.1 = ((sstep w.G)^[min t r0] (x j, ini)).1 :=
      fun j => congrArg Prod.fst (ih j)
    rw [hs]
    by_cases ht : t < r0
    · rw [step_walk, ih, min_eq_left ht.le, min_eq_left (Nat.succ_le_of_lt ht),
        Function.iterate_succ_apply']
      have : ∀ a, (e.conf t a).1.1 = (e.conf t i).1.1 → a = i := by
        intro a ha
        by_contra hne
        rw [hpos, hpos, min_eq_left ht.le] at ha
        exact hmin t ht a i hne ha
      rw [look_extra_eq]
      refine Nat.lt_succ_iff.2 (Finset.card_le_one.2 fun a ha b hb => ?_)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      rw [this a ha, this b hb]
    · rw [step_still, ih, min_eq_right (by omega), min_eq_right (by omega)]
      have hall : ∀ a, (e.conf t a).1.1 = (e.conf t i).1.1 := by
        intro a
        rw [hpos, hpos, min_eq_right (by omega)]
        exact hr0 a i
      rw [look_extra_eq]
      refine le_trans (le_of_eq (Finset.card_fin 2).symm) (Finset.card_le_card fun a _ => ?_)
      exact (@Finset.mem_filter _ _ (fun _ => instDecidableEqFin w.n _ _) _ _).2
        ⟨Finset.mem_univ _, hall a⟩

/-! ## The row -/

/-- The algorithm, in the model. -/
def algoM : model_anonymous_trees_simultaneous_feasible.Algo := ⟨algo, fun _ => prog_silent⟩

/-- **The facts of an admitted instance**: the first round in which the solo runs from the two
start nodes are at a common node. -/
theorem instance_facts (w : GraphAgentInstance)
    (hw : model_anonymous_trees_simultaneous_feasible.admits algoM w) :
    ∃ (h : prog.agents = w.team) (r0 : ℕ), w.goodCount = w.team ∧
      (∀ i j : Fin prog.agents, ((sstep w.G)^[r0] (w.start (Fin.cast h i), ini)).1 =
        ((sstep w.G)^[r0] (w.start (Fin.cast h j), ini)).1) ∧
      ∀ r < r0, ∀ i j : Fin prog.agents, i ≠ j →
        ((sstep w.G)^[r] (w.start (Fin.cast h i), ini)).1 ≠
          ((sstep w.G)^[r] (w.start (Fin.cast h j), ini)).1 := by
  classical
  obtain ⟨⟨hteam, hinst⟩, hps⟩ := hw
  obtain ⟨-, -, -, hgood, -, htree, hconn, -⟩ := hinst
  have h : prog.agents = w.team := hteam.symm
  have h2 : 2 ≤ w.team := h.le
  have htree' : w.H.IsTree := htree
  let u := w.start ⟨0, by omega⟩
  let v := w.start ⟨1, h2⟩
  have hns : ¬ Sim w.G u v := fun hs => hps (by
    let _ := w.hAdj
    exact ⟨h2, perfectlySymmetrizable_of_sim w.compat htree' hs⟩)
  obtain ⟨s, hs⟩ := not_forall.1 hns
  have hex := solo_meet w.G u v (fun x => exists_wend w.compat htree'.1 x v) s hs
  have hcase : ∀ i : Fin prog.agents, w.start (Fin.cast h i) = u ∧ i.val = 0 ∨
      w.start (Fin.cast h i) = v ∧ i.val = 1 := by
    intro i
    have hi : i.val < 2 := i.isLt
    rcases Nat.lt_or_ge i.val 1 with h1 | h1
    · have h3 : i.val = 0 := by omega
      exact Or.inl ⟨congrArg w.start (Fin.ext h3), h3⟩
    · have h3 : i.val = 1 := by omega
      exact Or.inr ⟨congrArg w.start (Fin.ext h3), h3⟩
  refine ⟨h, Nat.find hex, hgood.2.2 rfl, fun i j => ?_, fun r hr i j hij => ?_⟩
  · have := Nat.find_spec hex
    rcases hcase i with ⟨hi, -⟩ | ⟨hi, -⟩ <;> rcases hcase j with ⟨hj, -⟩ | ⟨hj, -⟩ <;>
      rw [hi, hj]
    · exact this
    · exact this.symm
  · have := Nat.find_min hex hr
    rcases hcase i with ⟨hi, hi'⟩ | ⟨hi, hi'⟩ <;> rcases hcase j with ⟨hj, hj'⟩ | ⟨hj, hj'⟩
    · exact absurd (Fin.ext (hi'.trans hj'.symm)) hij
    · rw [hi, hj]; exact this
    · rw [hi, hj]; exact fun hh => this hh.symm
    · exact absurd (Fin.ext (hi'.trans hj'.symm)) hij

/-- Every admitted run is the solo runs up to the first common node. -/
theorem admitted_run (w : GraphAgentInstance) (h : prog.agents = w.team) (r0 : ℕ)
    (hr0 : ∀ i j : Fin prog.agents, ((sstep w.G)^[r0] (w.start (Fin.cast h i), ini)).1 =
        ((sstep w.G)^[r0] (w.start (Fin.cast h j), ini)).1)
    (hmin : ∀ r < r0, ∀ i j : Fin prog.agents, i ≠ j →
        ((sstep w.G)^[r] (w.start (Fin.cast h i), ini)).1 ≠
          ((sstep w.G)^[r] (w.start (Fin.cast h j), ini)).1)
    (e : Common.RelaxedExecution (graphAgentSystem w prog) (prog.toAlgorithm w))
    (hT : IsFSync e.sched)
    (h0 : e.conf 0 = parts_anonymous_trees_simultaneous.initialConf w prog h)
    (hok : parts_anonymous_trees_simultaneous.execOk axes_anonymous_trees_simultaneous w h e)
    (t : ℕ) (i : Fin prog.agents) :
    pOf (e.conf t) i = (sstep w.G)^[min t r0] (w.start (Fin.cast h i), ini) := by
  refine run_eq e (fun t i => hok.1 t i) hT (fun i => w.start (Fin.cast h i)) (fun i => ?_) r0
    hr0 hmin t i
  rw [h0]
  exact Prod.ext rfl (Denumerable.ofNat_encode ini)

/-- **The program meets on every admitted instance.** -/
theorem solves (w : GraphAgentInstance)
    (hw : model_anonymous_trees_simultaneous_feasible.admits algoM w) :
    model_anonymous_trees_simultaneous_feasible.Solves algoM w := by
  obtain ⟨h, r0, -, hr0, hmin⟩ := instance_facts w hw
  refine ⟨⟨h, ⟨fun _ => prog_silent, ?_⟩,
    fun h => absurd (h : GraphAgentFamily.rendezvous = .exploration) (by decide),
    fun _ => h.symm, ?_⟩, hw.2⟩
  · refine ⟨Finset.univ.sup fun i : Fin prog.agents => (Finset.range (r0 + 1)).sup fun j =>
      prog.regBits (Encodable.encode
        ((sstep w.G)^[j] (w.start (Fin.cast h i), ini)).2 : ℕ), ?_⟩
    rintro _ ⟨r, ⟨h', e, t, i, hT, h0, hok, -, -, rfl⟩, rfl⟩
    have hrun := congrArg Prod.snd (admitted_run w h r0 hr0 hmin e hT h0 hok t i)
    have hreg : (e.conf t i).1.2.reg = (Encodable.encode
        ((sstep w.G)^[min t r0] (w.start (Fin.cast h i), ini)).2 : ℕ) := by
      rw [← hrun]; exact (Denumerable.encode_ofNat _).symm
    rw [hreg]
    refine le_trans ?_ (Finset.le_sup (f := fun i : Fin prog.agents =>
      (Finset.range (r0 + 1)).sup fun j => prog.regBits (Encodable.encode
        ((sstep w.G)^[j] (w.start (Fin.cast h i), ini)).2 : ℕ)) (Finset.mem_univ i))
    exact Finset.le_sup (f := fun j => prog.regBits (Encodable.encode
        ((sstep w.G)^[j] (w.start (Fin.cast h i), ini)).2 : ℕ))
      (Finset.mem_range.2 (by omega))
  · intro h' e hT h0 hok
    have hrun := admitted_run w h r0 hr0 hmin e hT h0 hok r0
    let a : Fin prog.agents := ⟨0, by decide⟩
    let b : Fin prog.agents := ⟨1, by decide⟩
    refine ⟨r0, a, b, Fin.ne_of_val_ne Nat.zero_ne_one, ?_⟩
    have ha := congrArg Prod.fst (hrun a)
    have hb := congrArg Prod.fst (hrun b)
    rw [min_self] at ha hb
    exact ha.trans ((hr0 a b).trans hb.symm)

/-- **The meeting round is bounded on every admitted instance.** -/
theorem time_bounded (w : GraphAgentInstance)
    (hw : model_anonymous_trees_simultaneous_feasible.admits algoM w) :
    model_anonymous_trees_simultaneous_feasible.timeBounded algoM w := by
  obtain ⟨h, r0, hgood, hr0, hmin⟩ := instance_facts w hw
  refine ⟨h, r0, fun e hT h0 hok => ⟨r0, Nat.le_add_left _ _, ?_⟩⟩
  have hrun := admitted_run w h r0 hr0 hmin e hT h0 hok r0
  let a : Fin prog.agents := ⟨0, by decide⟩
  let b : Fin prog.agents := ⟨1, by decide⟩
  have ha := congrArg Prod.fst (hrun a)
  have hb := congrArg Prod.fst (hrun b)
  rw [min_self] at ha hb
  have hg : ∀ i : Fin prog.agents, i ∈ goodTeamOf (p := prog) (w := w) := by
    intro i
    simp only [goodTeamOf]
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [hgood, ← h]; exact i.isLt⟩
  exact ⟨a, b, hg a, hg b, Fin.ne_of_val_ne Nat.zero_ne_one,
    ha.trans ((hr0 a b).trans hb.symm)⟩

/-- The witness of non-vacuity: the path of three nodes with one agent at a leaf and one at the
centre (the instance of `FeasibleStartsTrees.lean`, built here on the shared `pathInst`, because that
file takes the import closure over its budget). -/
noncomputable def leafCentre : GraphAgentInstance :=
  { Survey.Dispersion.PathInstance.pathInst 1 2 (by decide) with
    start := fun i => (⟨i.val, i.isLt.trans (by decide)⟩ : Fin 3)
    labels := fun _ => 0 }

/-- `leafCentre` is a well-formed instance of the variant. -/
theorem leafCentre_ok :
    parts_anonymous_trees_simultaneous.instanceOk axes_anonymous_trees_simultaneous leafCentre :=
  ⟨(by decide : 1 ≤ 2), trivial, fun _ => Nat.zero_lt_two,
    ⟨(by decide : 1 ≤ 2), le_rfl, fun _ => rfl⟩, trivial,
    Survey.Dispersion.PathInstance.pathGraph_isTree 2,
    fun _ => SimpleGraph.pathGraph_connected 2, fun _ _ _ huv => huv.symm,
    (by decide : 1 ≤ 2), (inferInstance : Finite (Fin 3)), rfl, LabelSpaceOk.of_zero _ _ rfl⟩

/-- An automorphism does not carry a leaf of the path to its centre: the centre would go to a leaf,
and the other leaf to the only neighbour of that leaf, which is the centre again. -/
theorem leafCentre_feasible : ¬ PerfectlySymmetrizable leafCentre := by
  rintro ⟨_, _, _, f, _, hf⟩
  have hadj : ∀ x y : Fin 3, leafCentre.H.Adj x y ↔ (x.val + 1 = y.val ∨ y.val + 1 = x.val) :=
    fun _ _ => SimpleGraph.pathGraph_adj
  let g : Fin 3 → Fin 3 := f
  have hg : Function.Injective g := f.injective
  have h0 : (g 0).val = 1 := congrArg Fin.val hf
  have h01 := (hadj (g 0) (g 1)).1 (f.map_adj_iff.2 ((hadj 0 1).2 (Or.inl rfl)))
  have h12 := (hadj (g 1) (g 2)).1 (f.map_adj_iff.2 ((hadj 1 2).2 (Or.inl rfl)))
  have h20 : (g 2).val ≠ (g 0).val := fun h => absurd (hg (Fin.ext h)) (by decide)
  have := (g 1).isLt
  have := (g 2).isLt
  omega

/-- **Rendezvous in trees from every feasible start** ([Fraigniaud2013Delays] Sect. 1.1 and
Fact 1.1, PDF p.2): one algorithm meets, with simultaneous start, in every tree from every two start
nodes that are not perfectly symmetrizable.  The memory bound of the source is NOT STATED. -/
theorem obligation_Fraigniaud2013Delays_anonymous_trees_simultaneous_0 :
    Claims.rendezvous.obligation_Fraigniaud2013Delays_anonymous_trees_simultaneous_0_at_model :=
  ⟨algoM, trivial, trivial, trivial, trivial,
    ⟨leafCentre, ⟨rfl, leafCentre_ok⟩, leafCentre_feasible⟩, solves⟩

end MobilityMatters.Survey.Rendezvous.Rows.AnonymousTreesFeasible
