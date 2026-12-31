module

public import MobilityMatters.Survey.ExplorationRecolourable.PortColourModel
public import MobilityMatters.Formalization.Framework.NodeColours
public import MobilityMatters.Formalization.Claims.ExplorationRecolourable.RotorRouter

@[expose] public section

/-!
# The rotor-router: model, cover and lock-in within `2mD` moves (hub task #6791)

HAND-WRITTEN.  The variant `rotor-router` of the family `exploration-recolourable`: every node has a
pointer to one of its ports, and the agent leaves by the pointer and advances it ([Yanovski2003Ant],
rule Edge-Ant-Walk, p. 168).

## The model `model_rotor_router`

* `World = PortWorld`: a finite connected simple graph, any port numbers, any start node.
* `Algo = ObliviousPortAgent`: one state, no entry port, always leaves; the number of colours of a
  node may depend on its degree ([Menc2017Rotor] p. 2).
* `Solves` (= `goal`): from **every** initial colouring every node is visited infinitely often.  For
  an algorithm that solves all instances this is the same as visiting every node once
  (`solves_all_iff_covered`).
* `time`: the **node cover time** for the worst initial colouring: the first `T` such that every node
  is visited within `T` moves.  It is **not** the lock-in time.  `timeBounded` says that it exists.
  A step is a move, because the agents of the class always leave (on one node there is no move and
  the time is `0`).
* `size = n`, `edges = m` (undirected edges), `degree`, `diameter`: of the graph.
  `team = agents = 1`: the problem has one agent.
* `bits = ⌈log₂ (number of states)⌉`, which is `0` because the class has one state (`bits_eq_zero`).
* `coloursAt`: the largest number of colours of a node of the instance.  `colours` is
  `PortAgent.palette`, the junk value `0` for the rotor-router, whose palette grows with the degree.
  **No row of this variant reads `colours`**; none may be stated on it here.
* `model_rotor_router_nodeColours` adds the nodes, their degrees and the agent's own number of
  colours at each degree.

## Rows and theorems

`m` is the number of undirected edges, `D` the diameter.

| Source | Lean name | Status |
|---|---|---|
| generated row `obligation_Yanovski2003Ant_rotor_router_0` | `Yanovski2003Ant_rotor_router_0_at_model` | PROVED; the row leaves colours and time `finite` |
| generated row `obligation_optimal_memory_rotor_router` | `optimal_memory_rotor_router_at_model` | PROVED (same statement) |
| the claim with its bounds: time `≤ 2mD`, colours `≤ max(Δ, 1)`, `0` bits | `rotor_router_mD_at_model` | PROVED, same algorithm |
| [Yanovski2003Ant] Cor. 7 and Thm 3, p. 177: every arc within `2|E|D = 4mD` moves | `Yanovski2003Ant_arcs` | PROVED (undirected simple graphs; any pointers and ports) |
| [Yanovski2003Ant] Thm 3: the walk enters an Euler tour of the arcs, within `2mD` moves | `rotor_lockin` | PROVED (undirected simple graphs) |
| every node within `2mD` moves | `rotor_covered`, `rotorRouter_time` | PROVED |
| every arc within `2m(D+1)` moves | `rotor_arcs` | PROVED |
| `2mD` is not a bound for all arcs (`K₄`) | `two_mD_not_enough_for_arcs` | PROVED |
| `deg v` colours at a node with a port | `rotorRouter_states` | PROVED |
| upper half of `obligation_optimal_time_rotor_router`: time `≤ n³` | `rotorRouter_time_cube` | PROVED |
| `obligation_lb_Menc2017Rotor_rotor_router_1` and the row `optimal_time` | none here | NOT STATED here; hub task #6792 |
| [Yanovski2003Ant] Thm 3 for directed Eulerian graphs; teams of `k` agents (Cor. 7, Thm 4) | none here | NOT FORMALISED |
| an instance; the rotor-router solves every instance | `pathThree`, `rotorRouter_solves` | PROVED |
| an algorithm that fails (always port `0`) | `firstPort_fails` | PROVED |

## Whose proof this is

The proof follows the phases of [Bampas2009LockIn] Lemma 1 (p. 426), not the flow argument of
[Yanovski2003Ant].  A phase ends when an arc would be used a second time.
1. That arc leaves the start node, so a phase is a closed walk without a repeated arc, of at most
   `2m` moves, and it leaves the start node by every port (`Phase.pos_eq`, `Phase.base_full`).
2. Every node visited in a phase is left by every port in the next one (`Phase.next_full`, by the
   last exits of the nodes).
3. So phase `i` (from `0`) leaves every node within distance `i` by every port (`ball_full`), and
   phase `D` is an Euler tour that restores every pointer (`Phase.periodic`).

## Two remarks on [Yanovski2003Ant]

* **The constant.**  The introduction announces an Euler cycle within `|E|D` (pp. 166, 167), and the
  proof of Theorem 3 gives `2|E|D` (p. 177).  The analysis is for directed graphs, an undirected edge
  being a pair of arcs (p. 167), so these are `2mD` and `4mD`.  For node cover and for lock-in `2mD`
  holds (above); for the first traversal of every arc it does not (`two_mD_not_enough_for_arcs`).
* **A gap in Corollary 7** (p. 177).  Its proof takes `dmax - dmin ≤ D(k+1)` over all edges from
  Corollary 6, which bounds the differences of the node minima `d_t(u)`.  An edge can exceed the
  minimum of its node by one, so Corollary 6 gives `D(k+1) + 1` only.  We know no counterexample to
  the inequality.  The bound `2|E|D` for one agent on undirected graphs is proved here in another way.
-/

namespace MobilityMatters.Survey.ExplorationRecolourable

open MobilityMatters.Formalization

/-! ## The rotor walk -/

/-- **A rotor walk**: move `t` leaves the node `pos t` by the port `ptr t (pos t)`, and advances the
pointer of that node to the next port, cyclically. -/
structure RotorWalk (w : PortWorld) where
  /-- the node before move `t` -/
  pos : ℕ → Fin w.n
  /-- the pointers before move `t` -/
  ptr : ℕ → Fin w.n → ℕ
  /-- a pointer is a port -/
  lt : ∀ t v, ptr t v < w.deg v
  /-- the move -/
  move : ∀ t, pos (t + 1) = w.next (pos t) ⟨ptr t (pos t), lt t _⟩
  /-- the pointer of the node that is left advances -/
  turn : ∀ t, ptr (t + 1) (pos t) = (ptr t (pos t) + 1) % w.deg (pos t)
  /-- the other pointers stay -/
  keep : ∀ t v, v ≠ pos t → ptr (t + 1) v = ptr t v

namespace RotorWalk

variable {w : PortWorld} (R : RotorWalk w)

/-- the arc of move `t`: the node that is left and the port -/
def arc (t : ℕ) : Fin w.n × ℕ := (R.pos t, R.ptr t (R.pos t))

/-- how often `v` is left in the moves `a, …, b - 1` -/
def exits (a b : ℕ) (v : Fin w.n) : ℕ := ∑ r ∈ Finset.Ico a b, if R.pos r = v then 1 else 0

/-- how often `v` is entered in the moves `a, …, b - 1` -/
def entries (a b : ℕ) (v : Fin w.n) : ℕ :=
  ∑ r ∈ Finset.Ico a b, if R.pos (r + 1) = v then 1 else 0

theorem exits_succ {a b : ℕ} (h : a ≤ b) (v : Fin w.n) :
    R.exits a (b + 1) v = R.exits a b v + if R.pos b = v then 1 else 0 :=
  Finset.sum_Ico_succ_top h _

theorem exits_add {a b c : ℕ} (h : a ≤ b) (h' : b ≤ c) (v : Fin w.n) :
    R.exits a c v = R.exits a b v + R.exits b c v :=
  (Finset.sum_Ico_consecutive _ h h').symm

theorem exits_card (a b : ℕ) (v : Fin w.n) :
    R.exits a b v = ((Finset.Ico a b).filter fun r => R.pos r = v).card :=
  (Finset.card_filter _ _).symm

theorem entries_card (a b : ℕ) (v : Fin w.n) :
    R.entries a b v = ((Finset.Ico a b).filter fun r => R.pos (r + 1) = v).card :=
  (Finset.card_filter _ _).symm

theorem exits_pos {a b r : ℕ} (h : a ≤ r) (h' : r < b) : 0 < R.exits a b (R.pos r) := by
  rw [exits_card, Finset.card_pos]
  exact ⟨r, by simp [h, h']⟩

/-- The pointer counts the exits. -/
theorem ptr_eq {a b : ℕ} (h : a ≤ b) (v : Fin w.n) :
    R.ptr b v = (R.ptr a v + R.exits a b v) % w.deg v := by
  induction b, h using Nat.le_induction with
  | base => simp [exits, Nat.mod_eq_of_lt (R.lt a v)]
  | succ b hab ih =>
    rw [R.exits_succ hab]
    by_cases hv : R.pos b = v
    · subst hv
      rw [R.turn, ih, ite_eq_left rfl, Nat.mod_add_mod, add_assoc]
    · rw [R.keep b v (Ne.symm hv), ih, ite_eq_right hv, add_zero]

/-- A pointer that is back at the same port has made a full turn. -/
theorem deg_le_exits {a b : ℕ} (h : a ≤ b) {v : Fin w.n} (hp : R.ptr b v = R.ptr a v)
    (h0 : 0 < R.exits a b v) : w.deg v ≤ R.exits a b v := by
  have h1 := R.ptr_eq h v
  rw [hp] at h1
  have h2 : R.ptr a v + R.exits a b v ≡ R.ptr a v + 0 [MOD w.deg v] := by
    unfold Nat.ModEq
    rw [← h1, add_zero, Nat.mod_eq_of_lt (R.lt a v)]
  exact Nat.le_of_dvd h0 ((Nat.modEq_zero_iff_dvd).1 (Nat.ModEq.add_left_cancel' _ h2))

/-- Exits and entries balance, up to the two ends of the walk. -/
theorem balance {a b : ℕ} (h : a ≤ b) (v : Fin w.n) :
    R.exits a b v + (if R.pos b = v then 1 else 0) =
      R.entries a b v + if R.pos a = v then 1 else 0 := by
  induction b, h using Nat.le_induction with
  | base => simp [exits, entries]
  | succ b hab ih =>
    have h2 : R.entries a (b + 1) v = R.entries a b v + if R.pos (b + 1) = v then 1 else 0 :=
      Finset.sum_Ico_succ_top hab _
    rw [R.exits_succ hab, h2]
    omega

/-- The two ends of an arc determine the port. -/
theorem arc_eq {r s : ℕ} (h : R.pos r = R.pos s) (h' : R.pos (r + 1) = R.pos (s + 1)) :
    R.arc r = R.arc s := by
  rw [R.move, R.move] at h'
  exact Prod.ext h (w.port_eq h h')

private theorem entries_inj {a b : ℕ} (hi : Set.InjOn R.arc (Set.Ico a b)) (v : Fin w.n) :
    Set.InjOn R.pos ((Finset.Ico a b).filter fun r => R.pos (r + 1) = v : Finset ℕ) := by
  intro r hr s hs hrs
  simp only [Finset.coe_filter, Finset.mem_Ico, Set.mem_ofPred_eq] at hr hs
  exact hi hr.1 hs.1 (R.arc_eq hrs (hr.2.trans hs.2.symm))

private theorem entries_maps (a b : ℕ) (v : Fin w.n) :
    Set.MapsTo R.pos ((Finset.Ico a b).filter fun r => R.pos (r + 1) = v : Finset ℕ)
      (w.G.neighborFinset v : Finset (Fin w.n)) := by
  intro r hr
  simp only [Finset.coe_filter, Finset.mem_Ico, Set.mem_ofPred_eq] at hr
  rw [Finset.mem_coe, SimpleGraph.mem_neighborFinset, ← hr.2, R.move]
  exact (w.next_adj _ _).symm

private theorem exits_inj {a b : ℕ} (hi : Set.InjOn R.arc (Set.Ico a b)) (v : Fin w.n) :
    Set.InjOn (fun r => R.ptr r v) ((Finset.Ico a b).filter fun r => R.pos r = v : Finset ℕ) := by
  intro r hr s hs hrs
  simp only [Finset.coe_filter, Finset.mem_Ico, Set.mem_ofPred_eq] at hr hs
  refine hi hr.1 hs.1 (Prod.ext (hr.2.trans hs.2.symm) ?_)
  change R.ptr r (R.pos r) = R.ptr s (R.pos s)
  rw [hr.2, hs.2]; exact hrs

private theorem exits_maps (a b : ℕ) (v : Fin w.n) :
    Set.MapsTo (fun r => R.ptr r v) ((Finset.Ico a b).filter fun r => R.pos r = v : Finset ℕ)
      (Finset.range (w.deg v) : Finset ℕ) := by
  intro r _
  simpa using R.lt r v

/-- Without a repeated arc a node is entered at most `deg v` times. -/
theorem entries_le {a b : ℕ} (hi : Set.InjOn R.arc (Set.Ico a b)) (v : Fin w.n) :
    R.entries a b v ≤ w.deg v := by
  rw [entries_card]
  exact Finset.card_le_card_of_injOn _ (R.entries_maps a b v) (R.entries_inj hi v)

/-- Without a repeated arc a node is left at most `deg v` times. -/
theorem exits_le {a b : ℕ} (hi : Set.InjOn R.arc (Set.Ico a b)) (v : Fin w.n) :
    R.exits a b v ≤ w.deg v := by
  rw [exits_card]
  simpa using Finset.card_le_card_of_injOn _ (R.exits_maps a b v) (R.exits_inj hi v)

/-! ### Phases -/

/-- **A phase** `[a, b)`: move `b` is the first one after `a` that repeats an arc used since `a`. -/
structure Phase (a b : ℕ) : Prop where
  /-- a phase has a move -/
  lt : a < b
  /-- no arc is used twice in the phase -/
  inj : Set.InjOn R.arc (Set.Ico a b)
  /-- move `b` repeats an arc -/
  rep : ∃ r, a ≤ r ∧ r < b ∧ R.arc r = R.arc b

/-- **From every move a phase starts, and it has at most `2m` moves**, as there are `2m` arcs. -/
theorem exists_phase (a : ℕ) : ∃ b ≤ a + 2 * w.m, R.Phase a b := by
  classical
  have hex : ∃ b, b ≤ a + 2 * w.m ∧ a < b ∧ ∃ r, a ≤ r ∧ r < b ∧ R.arc r = R.arc b := by
    let f : Fin (2 * w.m + 1) → Σ v : Fin w.n, Fin (w.deg v) :=
      fun x => ⟨R.pos (a + x), ⟨R.ptr (a + x) (R.pos (a + x)), R.lt _ _⟩⟩
    have hcard : Fintype.card (Σ v : Fin w.n, Fin (w.deg v)) <
        Fintype.card (Fin (2 * w.m + 1)) := by
      simp only [Fintype.card_sigma, Fintype.card_fin]
      rw [w.sum_deg]; omega
    obtain ⟨x, y, hxy, hf⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
    have harc : R.arc (a + x) = R.arc (a + y) :=
      congrArg (fun s : Σ v : Fin w.n, Fin (w.deg v) => (s.1, s.2.1)) hf
    have hne : x.1 ≠ y.1 := fun h => hxy (Fin.ext h)
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨a + y, by omega, by omega, a + x, by omega, by omega, harc⟩
    · exact ⟨a + x, by omega, by omega, a + y, by omega, by omega, harc.symm⟩
  obtain ⟨h1, h2, h3⟩ := Nat.find_spec hex
  have hmin : ∀ r s, a ≤ r → r < s → s < Nat.find hex → R.arc r ≠ R.arc s :=
    fun r s har hrs hs h => Nat.find_min hex hs ⟨by omega, by omega, r, har, hrs, h⟩
  refine ⟨Nat.find hex, h1, h2, fun r hr s hs hrs => ?_, h3⟩
  rcases lt_trichotomy r s with h | h | h
  · exact (hmin r s hr.1 h hs.2 hrs).elim
  · exact h
  · exact (hmin s r hs.1 h hr.2 hrs.symm).elim

variable {R}

private theorem Phase.end_full {a b : ℕ} (h : R.Phase a b) :
    w.deg (R.pos b) ≤ R.exits a b (R.pos b) := by
  obtain ⟨r, har, hrb, hr⟩ := h.rep
  have h1 : R.pos r = R.pos b := congrArg Prod.fst hr
  have h2 : R.ptr r (R.pos r) = R.ptr b (R.pos b) := congrArg Prod.snd hr
  rw [h1] at h2
  have h3 : 0 < R.exits r b (R.pos b) := h1 ▸ R.exits_pos le_rfl hrb
  have h4 := R.deg_le_exits hrb.le h2.symm h3
  rw [R.exits_add har hrb.le]
  omega

/-- **A phase ends where it started.**  The first repeated arc leaves a node all of whose ports were
used; another node than the first one would have been entered `deg + 1` times. -/
theorem Phase.pos_eq {a b : ℕ} (h : R.Phase a b) : R.pos b = R.pos a := by
  by_contra hne
  have h1 := h.end_full
  have h2 := R.balance h.lt.le (R.pos b)
  have h3 := R.entries_le h.inj (R.pos b)
  rw [ite_eq_left rfl, ite_eq_right (Ne.symm hne)] at h2
  omega

/-- Its start node is left by every port. -/
theorem Phase.base_full {a b : ℕ} (h : R.Phase a b) :
    w.deg (R.pos a) ≤ R.exits a b (R.pos a) := h.pos_eq ▸ h.end_full

/-- **A node that is left by every port is entered from every neighbour.** -/
theorem Phase.entered {a b : ℕ} (h : R.Phase a b) {v u : Fin w.n}
    (hv : w.deg v ≤ R.exits a b v) (hu : w.G.Adj v u) :
    ∃ r, a ≤ r ∧ r < b ∧ R.pos r = u ∧ R.pos (r + 1) = v := by
  have h1 := R.balance h.lt.le v
  rw [h.pos_eq] at h1
  have h2 : w.deg v ≤ R.entries a b v := by omega
  rw [entries_card] at h2
  obtain ⟨r, hr, hru⟩ := Finset.surjOn_of_injOn_of_card_le _ (R.entries_maps a b v)
    (R.entries_inj h.inj v) h2 (Finset.mem_coe.2 ((SimpleGraph.mem_neighborFinset _ _ _).2 hu))
  simp only [Finset.coe_filter, Finset.mem_Ico, Set.mem_ofPred_eq] at hr
  exact ⟨r, hr.1.1, hr.1.2, hru, hr.2⟩

/-- A node that is left `deg v` times is left by every port. -/
theorem Phase.used {a b : ℕ} (h : R.Phase a b) {v : Fin w.n}
    (hv : w.deg v ≤ R.exits a b v) {p : ℕ} (hp : p < w.deg v) :
    ∃ r, a ≤ r ∧ r < b ∧ R.arc r = (v, p) := by
  rw [exits_card] at hv
  obtain ⟨r, hr, hrp⟩ := Finset.surjOn_of_injOn_of_card_le _ (R.exits_maps a b v)
    (R.exits_inj h.inj v) (by simpa using hv) (Finset.mem_coe.2 (Finset.mem_range.2 hp))
  simp only [Finset.coe_filter, Finset.mem_Ico, Set.mem_ofPred_eq] at hr
  refine ⟨r, hr.1.1, hr.1.2, Prod.ext hr.2 ?_⟩
  change R.ptr r (R.pos r) = p
  rw [hr.2]; exact hrp

/-- **Every node visited in a phase is left by every port in the next one.**  Take its last exit in
the phase: it leads to the start node or to a node whose last exit is later, so by induction to a
node that is left by every port, hence entered from every neighbour, in the next phase.  So this
last arc is used again, and before that the pointer makes a full turn. -/
theorem Phase.next_full {a b c : ℕ} (_h : R.Phase a b) (h' : R.Phase b c) :
    ∀ k t, a ≤ t → t < b → b - t = k → w.deg (R.pos t) ≤ R.exits b c (R.pos t) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro t hat htb hk
    by_cases hlast : ∃ s, t < s ∧ s < b ∧ R.pos s = R.pos t
    · obtain ⟨s, hts, hsb, hs⟩ := hlast
      rw [← hs]
      exact ih (b - s) (by omega) s (by omega) hsb rfl
    · have hfull : w.deg (R.pos (t + 1)) ≤ R.exits b c (R.pos (t + 1)) := by
        rcases Nat.lt_or_ge (t + 1) b with h1 | h1
        · exact ih (b - (t + 1)) (by omega) (t + 1) (by omega) h1 rfl
        · have : t + 1 = b := by omega
          rw [this]; exact h'.base_full
      have hadj : w.G.Adj (R.pos (t + 1)) (R.pos t) := by
        rw [R.move]; exact (w.next_adj _ _).symm
      obtain ⟨r, hbr, hrc, hr, hr'⟩ := h'.entered hfull hadj
      have hp : R.ptr r (R.pos t) = R.ptr t (R.pos t) := by
        have := congrArg Prod.snd (R.arc_eq hr hr')
        change R.ptr r (R.pos r) = R.ptr t (R.pos t) at this
        rwa [hr] at this
      have h1 := R.deg_le_exits (by omega : t ≤ r) hp (R.exits_pos le_rfl (by omega))
      have h2 : R.exits t b (R.pos t) = 1 := by
        rw [R.exits_add (Nat.le_succ t) (by omega : t + 1 ≤ b), R.exits_succ le_rfl, ite_eq_left rfl]
        have h3 : R.exits (t + 1) b (R.pos t) = 0 := by
          refine Finset.sum_eq_zero fun s hs => ite_eq_right fun he => hlast ?_
          rw [Finset.mem_Ico] at hs
          exact ⟨s, by omega, hs.2, he⟩
        rw [h3]; simp [exits]
      have h4 : 0 < R.exits r c (R.pos t) := hr ▸ R.exits_pos le_rfl hrc
      rw [R.exits_add htb.le hbr, h2] at h1
      rw [R.exits_add hbr hrc.le]
      omega

variable (R)

/-- Consecutive phases from move `0`, each of at most `2m` moves. -/
theorem exists_phases : ∃ T : ℕ → ℕ, T 0 = 0 ∧ (∀ i, T i ≤ 2 * w.m * i) ∧
    ∀ i, R.Phase (T i) (T (i + 1)) := by
  choose f hf hp using R.exists_phase
  have hs : ∀ i, f^[i + 1] 0 = f (f^[i] 0) := fun i => Function.iterate_succ_apply' _ _ _
  refine ⟨fun i => f^[i] 0, rfl, fun i => ?_, fun i => ?_⟩
  · induction i with
    | zero => simp
    | succ i ih =>
      change f^[i + 1] 0 ≤ _
      rw [hs, Nat.mul_succ]
      exact (hf _).trans (Nat.add_le_add_right ih _)
  · change R.Phase (f^[i] 0) (f^[i + 1] 0)
    rw [hs]; exact hp _

variable {R}

/-- **In phase `i` (counted from `0`) every node within distance `i` of the start is left by every
port.** -/
theorem ball_full {T : ℕ → ℕ} (hT : ∀ i, R.Phase (T i) (T (i + 1))) (i : ℕ) :
    ∀ v, w.G.dist v (R.pos (T 0)) ≤ i → w.deg v ≤ R.exits (T i) (T (i + 1)) v := by
  have hbase : ∀ i, R.pos (T i) = R.pos (T 0) := fun i => by
    induction i with
    | zero => rfl
    | succ i ih => exact (hT i).pos_eq.trans ih
  induction i with
  | zero =>
    intro v hv
    have : v = R.pos (T 0) :=
      (w.conn.preconnected v _).dist_eq_zero_iff.1 (Nat.le_zero.1 hv)
    rw [this]; exact (hT 0).base_full
  | succ i ih =>
    intro v hv
    obtain ⟨p, hp⟩ := (w.conn.preconnected v (R.pos (T 0))).exists_walk_length_eq_dist
    rw [← hp] at hv
    cases p with
    | nil =>
      have := (hT (i + 1)).base_full
      rwa [hbase] at this
    | @cons _ u _ hvu q =>
      rw [SimpleGraph.Walk.length_cons] at hv
      have hu := ih u ((SimpleGraph.dist_le q).trans (by omega))
      obtain ⟨r, h1, h2, h3, -⟩ := (hT i).entered hu hvu.symm
      have := (hT i).next_full (hT (i + 1)) _ r h1 h2 rfl
      rwa [h3] at this

/-- **When every node is left by every port, the phase is an Euler tour**: it has `2m` moves. -/
theorem Phase.length {a b : ℕ} (h : R.Phase a b) (hf : ∀ v, w.deg v ≤ R.exits a b v) :
    b = a + 2 * w.m := by
  have h1 : ∑ v, R.exits a b v = b - a := by
    unfold exits
    rw [Finset.sum_comm]
    simp
  have h2 : ∑ v, R.exits a b v = 2 * w.m := by
    rw [← w.sum_deg]
    exact Finset.sum_congr rfl fun v _ => le_antisymm (R.exits_le h.inj v) (hf v)
  have := h.lt
  omega

/-- After such a phase the walk is periodic. -/
theorem Phase.periodic {a b : ℕ} (h : R.Phase a b) (hf : ∀ v, w.deg v ≤ R.exits a b v) :
    ∀ t ≥ a, R.pos (t + 2 * w.m) = R.pos t ∧ ∀ v, R.ptr (t + 2 * w.m) v = R.ptr t v := by
  intro t ht
  induction t, ht using Nat.le_induction with
  | base =>
    rw [← h.length hf]
    refine ⟨h.pos_eq, fun v => ?_⟩
    rw [R.ptr_eq h.lt.le v, le_antisymm (R.exits_le h.inj v) (hf v), Nat.add_mod_right,
      Nat.mod_eq_of_lt (R.lt a v)]
  | succ t _ ih =>
    obtain ⟨ih1, ih2⟩ := ih
    have e : t + 1 + 2 * w.m = t + 2 * w.m + 1 := by omega
    rw [e]
    refine ⟨?_, fun v => ?_⟩
    · rw [R.move, R.move]
      refine w.next_congr ih1 ?_
      change R.ptr _ (R.pos _) = R.ptr _ (R.pos _)
      rw [ih1, ih2]
    · by_cases hv : v = R.pos t
      · have hv' : v = R.pos (t + 2 * w.m) := hv.trans ih1.symm
        have h1 := R.turn (t + 2 * w.m)
        have h2 := R.turn t
        rw [← hv'] at h1
        rw [← hv] at h2
        rw [h1, h2, ih2]
      · rw [R.keep _ v hv, R.keep _ v (by rwa [ih1]), ih2]

end RotorWalk

/-! ## The model -/

/-- **The algorithms**: the oblivious agents without the entry port that always leave
([Menc2017Rotor] p. 2: `f : S_w × ℕ → S_w × {1, …, d}`). -/
def ObliviousPortAgent := {a : PortAgent false // a.Oblivious ∧ a.AlwaysMoves}

/-- **The model of the variant `rotor-router`.**  See the module docstring for the fields. -/
noncomputable def model_rotor_router : Model where
  assumptions := [("colouring", "adversarial"), ("direction", "undirected"), ("dynamics", "static"),
    ("memory", "oblivious"), ("ports", "ports"), ("recolouring", "unrestricted"),
    ("termination", "perpetual"), ("view", "own")]
  World := PortWorld
  Algo := ObliviousPortAgent
  goal a w := ∀ c₀, a.1.Perpetual w c₀
  Solves a w := ∀ c₀, a.1.Perpetual w c₀
  team _ := 1
  size w := w.n
  edges w := w.m
  degree w := w.G.maxDegree
  agents _ := 1
  colours a := a.1.palette
  coloursAt a w := a.1.paletteAt w
  bits a _ := Nat.clog 2 a.1.mem
  time a w := Finset.univ.sup fun c₀ => a.1.coverTime w c₀
  timeBounded a w := ∀ c₀, ∃ T, a.1.CoveredBy w c₀ T
  diameter w := w.D

theorem model_rotor_router_assumptions : model_rotor_router.assumptions = Claims.exploration_recolourable.assumptions_rotor_router := rfl

/-- **The same model with its nodes, their degrees and the agent's own node states.** -/
noncomputable def model_rotor_router_nodeColours : ModelWithNodeColours where
  toModel := model_rotor_router
  Node w := Fin w.n
  deg w v := GraphWorld.deg w.toGraphWorld v
  states a d := a.1.states d
  deg_le := fun (w : PortWorld) v => w.G.degree_le_maxDegree v
  degree_attained := fun (w : PortWorld) _ => by
    have : Nonempty (Fin w.n) := w.conn.nonempty
    obtain ⟨v, hv⟩ := w.G.exists_maximal_degree_vertex
    exact ⟨v, hv.symm⟩

/-- **In this model exploring every instance once and exploring it for ever agree.** -/
theorem solves_all_iff_covered (a : ObliviousPortAgent) :
    (∀ w, model_rotor_router.Solves a w) ↔ ∀ w c₀, ∃ T, a.1.CoveredBy w c₀ T :=
  a.1.perpetual_iff_covered a.2.1

/-! ## The rotor-router -/

/-- **The rotor-router** (Edge-Ant-Walk, [Yanovski2003Ant] p. 168): a node of degree `d` has `d`
colours (one at a node without a port), the agent leaves by the port that the colour names and
advances the colour by one modulo `d`. -/
def rotorRouter : ObliviousPortAgent :=
  ⟨{ mem := 1
     init := 0
     states := fun d => max d 1
     states_pos := fun d => by omega
     step := fun d q s _ => if h : 0 < d then
        (q, ⟨(s.1 + 1) % d, lt_of_lt_of_le (Nat.mod_lt _ h) (le_max_left _ _)⟩,
          some ⟨s.1, by omega⟩)
       else (q, s, none) }, rfl, by intro d h q s e; simp [h]⟩

/-- **The arc of move `t`**: the node that is left and the port. -/
noncomputable def rotorArc (w : PortWorld) (c₀ : rotorRouter.1.Colouring w) (t : ℕ) :
    Fin w.n × ℕ :=
  ((rotorRouter.1.run w c₀ t).pos,
    ((rotorRouter.1.run w c₀ t).col (rotorRouter.1.run w c₀ t).pos).1)

private theorem rotor_next (w : PortWorld) (c : rotorRouter.1.Conf w) (h : 0 < w.deg c.pos)
    (hl : (c.col c.pos).1 < w.deg c.pos) :
    (rotorRouter.1.next w c).pos = w.next c.pos ⟨(c.col c.pos).1, hl⟩ ∧
    ((rotorRouter.1.next w c).col c.pos).1 = ((c.col c.pos).1 + 1) % w.deg c.pos ∧
    ∀ v, v ≠ c.pos → (rotorRouter.1.next w c).col v = c.col v := by
  have h1 : (rotorRouter.1.act w c).2.2 = some ⟨(c.col c.pos).1, hl⟩ := by
    simp [PortAgent.act, rotorRouter, h]
  have h2 : ((rotorRouter.1.act w c).2.1).1 = ((c.col c.pos).1 + 1) % w.deg c.pos := by
    simp [PortAgent.act, rotorRouter, h]
  rw [PortAgent.next_of_some _ _ _ h1]
  refine ⟨rfl, ?_, fun v hv => Function.update_of_ne hv _ _⟩
  change ((Function.update c.col c.pos _) c.pos).1 = _
  rw [Function.update_self, h2]

/-- With positive degrees every colour names a port. -/
theorem rotor_col_lt (w : PortWorld) (hd : ∀ v, 0 < w.deg v)
    (c : rotorRouter.1.Colouring w) (v : Fin w.n) : (c v).1 < w.deg v := by
  have h1 : (c v).1 < max (w.deg v) 1 := (c v).2
  have := hd v
  omega

/-- The run of the rotor-router is a rotor walk. -/
noncomputable def rotorWalk (w : PortWorld) (hd : ∀ v, 0 < w.deg v)
    (c₀ : rotorRouter.1.Colouring w) : RotorWalk w where
  pos t := (rotorRouter.1.run w c₀ t).pos
  ptr t v := ((rotorRouter.1.run w c₀ t).col v).1
  lt t v := rotor_col_lt w hd _ v
  move t := by
    rw [PortAgent.run_succ]
    exact (rotor_next w _ (hd _) (rotor_col_lt w hd _ _)).1
  turn t := by
    rw [PortAgent.run_succ]
    exact (rotor_next w _ (hd _) (rotor_col_lt w hd _ _)).2.1
  keep t v hv := by
    rw [PortAgent.run_succ]
    exact congrArg Fin.val ((rotor_next w _ (hd _) (rotor_col_lt w hd _ _)).2.2 v hv)

/-- **Locked in from move `T`**: from then on the walk repeats one Euler tour of the `2m` arcs. -/
def LockedIn (w : PortWorld) (c₀ : rotorRouter.1.Colouring w) (T : ℕ) : Prop :=
  (∀ t ≥ T, rotorArc w c₀ (t + 2 * w.m) = rotorArc w c₀ t) ∧
  ∀ v, ∀ p < w.deg v, ∃! t, T ≤ t ∧ t < T + 2 * w.m ∧ rotorArc w c₀ t = (v, p)

/-- All bounds at once, for a graph with two nodes or more. -/
private theorem rotor_core (w : PortWorld) [Nontrivial (Fin w.n)]
    (c₀ : rotorRouter.1.Colouring w) :
    ∃ T ≤ 2 * w.m * w.D, LockedIn w c₀ T ∧
      ∀ v, ∃ t ≤ T, (rotorRouter.1.run w c₀ t).pos = v := by
  let R := rotorWalk w w.deg_pos c₀
  obtain ⟨T, h0, hle, hT⟩ := R.exists_phases
  have hD := w.D_pos
  have hfull : ∀ v, w.deg v ≤ R.exits (T w.D) (T (w.D + 1)) v := fun v =>
    RotorWalk.ball_full hT _ v (dist_le_graphDiameter w.conn _ _)
  have hlen := (hT w.D).length hfull
  refine ⟨T w.D, hle _, ⟨fun t ht => ?_, fun v p hp => ?_⟩, fun v => ?_⟩
  · obtain ⟨h1, h2⟩ := (hT w.D).periodic hfull t ht
    refine Prod.ext h1 ?_
    change R.ptr _ (R.pos _) = R.ptr _ (R.pos _)
    rw [h1, h2]
  · obtain ⟨r, h1, h2, h3⟩ := (hT w.D).used (hfull v) hp
    refine ⟨r, ⟨h1, by omega, h3⟩, ?_⟩
    rintro s ⟨hs1, hs2, hs3⟩
    exact (hT w.D).inj ⟨hs1, by omega⟩ ⟨h1, h2⟩ (hs3.trans h3.symm)
  · obtain ⟨p, hp⟩ := (w.conn.preconnected v (R.pos (T 0))).exists_walk_length_eq_dist
    have hd := dist_le_graphDiameter w.conn v (R.pos (T 0))
    rw [← hp] at hd
    cases p with
    | nil => exact ⟨T 0, by omega, rfl⟩
    | @cons _ u _ hvu q =>
      rw [SimpleGraph.Walk.length_cons] at hd
      change q.length + 1 ≤ w.D at hd
      have hu := RotorWalk.ball_full hT (w.D - 1) u ((SimpleGraph.dist_le q).trans (by omega))
      obtain ⟨r, -, h2, h3, -⟩ := (hT (w.D - 1)).entered hu hvu.symm
      rw [Nat.sub_add_cancel hD] at h2
      exact ⟨r, h2.le, h3⟩

/-- **Lock-in within `2mD` moves**: from some move `T ≤ 2mD` on, the walk repeats one Euler tour of
all arcs.  ([Yanovski2003Ant] Theorem 3, p. 177, with the constant announced on p. 166; the proof is
the phase argument of [Bampas2009LockIn] Lemma 1, p. 426.) -/
theorem rotor_lockin (w : PortWorld) (c₀ : rotorRouter.1.Colouring w) :
    ∃ T ≤ 2 * w.m * w.D, LockedIn w c₀ T := by
  rcases subsingleton_or_nontrivial (Fin w.n) with h | h
  · refine ⟨0, Nat.zero_le _, fun t _ => ?_, fun v p hp => ?_⟩
    · rw [w.m_eq_zero]; rfl
    · rw [w.deg_eq_zero] at hp; omega
  · obtain ⟨T, h1, h2, -⟩ := rotor_core w c₀
    exact ⟨T, h1, h2⟩

/-- **Every node is visited within `2mD` moves**, from every initial colouring. -/
theorem rotor_covered (w : PortWorld) (c₀ : rotorRouter.1.Colouring w) :
    rotorRouter.1.CoveredBy w c₀ (2 * w.m * w.D) := by
  rcases subsingleton_or_nontrivial (Fin w.n) with h | h
  · exact fun v => ⟨0, Nat.zero_le _, Subsingleton.elim _ _⟩
  · obtain ⟨T, h1, -, h3⟩ := rotor_core w c₀
    intro v
    obtain ⟨t, ht, hv⟩ := h3 v
    exact ⟨t, ht.trans h1, hv⟩

/-- **Every arc is traversed within `2m(D + 1)` moves.** -/
theorem rotor_arcs (w : PortWorld) (c₀ : rotorRouter.1.Colouring w) (v : Fin w.n) (p : ℕ)
    (hp : p < w.deg v) : ∃ t < 2 * w.m * (w.D + 1), rotorArc w c₀ t = (v, p) := by
  obtain ⟨T, h1, -, h2⟩ := rotor_lockin w c₀
  obtain ⟨t, ⟨-, h3, h4⟩, -⟩ := h2 v p hp
  exact ⟨t, by rw [Nat.mul_succ]; omega, h4⟩

/-- **The bound the source proves** ([Yanovski2003Ant] Corollary 7 and Theorem 3, p. 177): every arc
is traversed within `2|E|D` moves, where `E` is the set of the `2m` arcs. -/
theorem Yanovski2003Ant_arcs (w : PortWorld) (c₀ : rotorRouter.1.Colouring w) (v : Fin w.n)
    (p : ℕ) (hp : p < w.deg v) : ∃ t < 2 * (2 * w.m) * w.D, rotorArc w c₀ t = (v, p) := by
  obtain ⟨t, h1, h2⟩ := rotor_arcs w c₀ v p hp
  have : Nontrivial (Fin w.n) := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    rw [w.deg_eq_zero] at hp; omega
  have hD := w.D_pos
  refine ⟨t, h1.trans_le ?_, h2⟩
  calc 2 * w.m * (w.D + 1) ≤ 2 * w.m * (2 * w.D) := Nat.mul_le_mul_left _ (by omega)
    _ = 2 * (2 * w.m) * w.D := by ring

/-- **The rotor-router explores every instance for ever.** -/
theorem rotorRouter_solves (w : PortWorld) : model_rotor_router.Solves rotorRouter w :=
  (solves_all_iff_covered rotorRouter).2 (fun w c₀ => ⟨_, rotor_covered w c₀⟩) w

/-- **Its time (node cover time, worst initial colouring) is at most `2mD`.** -/
theorem rotorRouter_time (w : PortWorld) :
    model_rotor_router.time rotorRouter w ≤ 2 * w.m * w.D :=
  Finset.sup_le fun c₀ _ => PortAgent.coverTime_le (rotor_covered w c₀)

/-- The time is not the junk value. -/
theorem rotorRouter_timeBounded (w : PortWorld) : model_rotor_router.timeBounded rotorRouter w :=
  fun c₀ => ⟨_, rotor_covered w c₀⟩

/-- **Its time is at most `n³`**, the upper half of the row `optimal_time`. -/
theorem rotorRouter_time_cube (w : PortWorld) : model_rotor_router.time rotorRouter w ≤ w.n ^ 3 :=
  (rotorRouter_time w).trans w.two_mD_le

/-- **A node of degree `d ≥ 1` has `d` colours.** -/
theorem rotorRouter_states {d : ℕ} (hd : 0 < d) : rotorRouter.1.states d = d :=
  max_eq_left hd

/-- The colours used on an instance: at most the maximum degree (one on the one-node graph). -/
theorem rotorRouter_coloursAt (w : PortWorld) :
    model_rotor_router.coloursAt rotorRouter w ≤ max w.G.maxDegree 1 := by
  change (Finset.univ.sup fun v => max (w.G.degree v) 1) ≤ _
  exact Finset.sup_le fun v _ => max_le_max (w.G.degree_le_maxDegree v) le_rfl

/-- **No algorithm of the model has memory**: `0` bits, because it has one state. -/
theorem bits_eq_zero (a : ObliviousPortAgent) (w : PortWorld) : model_rotor_router.bits a w = 0 := by
  change Nat.clog 2 a.1.mem = 0
  rw [show a.1.mem = 1 from a.2.1]
  exact Nat.clog_one_right 2

/-! ## An instance, and an algorithm that fails on it -/

/-- **The path on three nodes** `0 - 1 - 2`, started at the end node `0`; port `0` of the middle
node leads to `0` and port `1` to `2`. -/
def pathThree : PortWorld where
  n := 3
  G := SimpleGraph.fromRel fun u v => v.1 = u.1 + 1
  dec := fun u v => by unfold SimpleGraph.fromRel; infer_instance
  conn := by
    have h01 : (SimpleGraph.fromRel fun u v : Fin 3 => v.1 = u.1 + 1).Adj 0 1 := by
      simp [SimpleGraph.fromRel_adj]
    have h12 : (SimpleGraph.fromRel fun u v : Fin 3 => v.1 = u.1 + 1).Adj 1 2 := by
      simp [SimpleGraph.fromRel_adj]
    refine (SimpleGraph.connected_iff_exists_forall_reachable _).2 ⟨1, fun v => ?_⟩
    fin_cases v
    · exact h01.symm.reachable
    · exact SimpleGraph.Reachable.refl _
    · exact h12.reachable
  start := (0 : Fin 3)
  ports :=
    { neighbour := fun v p => if v.1 = 1 then (if p.1 = 0 then 0 else 2) else 1
      injective := by unfold Function.Injective; decide +kernel
      adj := by decide +kernel
      surjective := by decide +kernel }

/-- **The agent that always leaves by port `0`** and never recolours. -/
def firstPort : ObliviousPortAgent :=
  ⟨{ mem := 1
     init := 0
     states := fun _ => 1
     states_pos := fun _ => Nat.one_pos
     step := fun d q s _ => (q, s, if h : 0 < d then some ⟨0, h⟩ else none) },
    rfl, by intro d h q s e; simp [h]⟩

/-- On the path it goes back and forth between `0` and `1`, so **it fails**. -/
theorem firstPort_fails : ¬ model_rotor_router.Solves firstPort pathThree := by
  intro h
  have key : ∀ x : Fin pathThree.n, x.1 ≠ 2 → ∀ hx : 0 < pathThree.deg x,
      (pathThree.next x ⟨0, hx⟩).1 ≠ 2 := by decide +kernel
  have hinv : ∀ t, ((firstPort.1.run pathThree (firstPort.1.uniform _) t).pos).1 ≠ 2 := by
    intro t
    induction t with
    | zero => change (0 : ℕ) ≠ 2; decide
    | succ t ih =>
      rw [PortAgent.run_succ]
      generalize firstPort.1.run pathThree (firstPort.1.uniform _) t = c at ih
      have : Nontrivial (Fin pathThree.n) := inferInstanceAs (Nontrivial (Fin 3))
      have hd := pathThree.deg_pos c.pos
      rw [PortAgent.next_of_some _ _ c (p := ⟨0, hd⟩) (by simp [PortAgent.act, firstPort, hd])]
      exact key _ ih hd
  obtain ⟨t, -, ht⟩ := h (firstPort.1.uniform _) (2 : Fin 3) 0
  exact hinv t (congrArg Fin.val ht)

/-! ## `2mD` moves are not enough for every arc -/

/-- **The complete graph on four nodes**, ports in increasing order of the neighbours, start `0`. -/
def completeFour : PortWorld where
  n := 4
  G := ⊤
  dec := inferInstance
  conn := SimpleGraph.connected_top
  start := (0 : Fin 4)
  ports :=
    { neighbour := fun v p =>
        v.succAbove ⟨p.1, lt_of_lt_of_eq p.2 (SimpleGraph.complete_graph_degree v)⟩
      injective := by unfold Function.Injective; decide +kernel
      adj := by decide +kernel
      surjective := by decide +kernel }

/-- **On this graph `2mD = 12`, and an arc is not traversed in the first `12` moves**: from
pointers at the first port, port `2` of node `3` is first used by the fifteenth move.  So the `2mD`
that [Yanovski2003Ant] announces (pp. 166, 167, 169) is not a bound for the traversal of all arcs. -/
theorem two_mD_not_enough_for_arcs :
    2 * completeFour.m * completeFour.D = 12 ∧
    (∀ t < 14, rotorArc completeFour (rotorRouter.1.uniform _) t ≠ ((3 : Fin 4), 2)) ∧
    rotorArc completeFour (rotorRouter.1.uniform _) 14 = ((3 : Fin 4), 2) := by
  refine ⟨?_, ?_, ?_⟩
  · have h1 : completeFour.m = 6 := by decide +kernel
    have h2 : completeFour.D = 1 := SimpleGraph.diam_top (α := Fin 4)
    rw [h1, h2]
  · have key : ∀ t < 14, ¬ ((rotorArc completeFour (rotorRouter.1.uniform _) t).1.1 = 3 ∧
        (rotorArc completeFour (rotorRouter.1.uniform _) t).2 = 2) := by decide +kernel
    exact fun t ht h => key t ht ⟨congrArg (fun x => x.1.1) h, congrArg Prod.snd h⟩
  · have key : (rotorArc completeFour (rotorRouter.1.uniform _) 14).1.1 = 3 ∧
        (rotorArc completeFour (rotorRouter.1.uniform _) 14).2 = 2 := by decide +kernel
    exact Prod.ext (Fin.ext key.1) key.2

/-! ## The survey rows -/

/-- **[Yanovski2003Ant]**, the generated row.  Its colours and time are `finite`; the bounds of the
source are in `rotorRouter_time`, `rotorRouter_states` and `Yanovski2003Ant_arcs`, at the same
algorithm. -/
theorem Yanovski2003Ant_rotor_router_0_at_model :
    Claims.exploration_recolourable.obligation_Yanovski2003Ant_rotor_router_0
      model_rotor_router model_rotor_router_assumptions :=
  ⟨rotorRouter, 0, ⟨pathThree, trivial, trivial⟩, trivial, fun w _ => bits_eq_zero rotorRouter w,
    trivial, fun w _ => rotorRouter_solves w⟩

/-- **The memory row**: zero bits are enough. -/
theorem optimal_memory_rotor_router_at_model :
    Claims.exploration_recolourable.obligation_optimal_memory_rotor_router
      model_rotor_router model_rotor_router_assumptions :=
  Yanovski2003Ant_rotor_router_0_at_model

/-- **The claim with the source's time bound**: `O(mD)` moves and `max(Δ, 1)` colours, zero bits. -/
theorem rotor_router_mD_at_model :
    ClaimT model_rotor_router Bound.finite (Bound.atMost fun w => max (model_rotor_router.degree w) 1)
      (Bound.exact 0)
      (Bound.atMost fun w => 2 * model_rotor_router.edges w * model_rotor_router.diameter w) :=
  ⟨rotorRouter, 0, ⟨pathThree, trivial, trivial⟩, fun w _ => rotorRouter_coloursAt w,
    fun w _ => bits_eq_zero rotorRouter w,
    ⟨fun w _ => rotorRouter_time w, fun w _ => rotorRouter_timeBounded w⟩,
    fun w _ => rotorRouter_solves w⟩

end MobilityMatters.Survey.ExplorationRecolourable
