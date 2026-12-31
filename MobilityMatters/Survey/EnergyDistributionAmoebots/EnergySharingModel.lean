module

public import MobilityMatters.Formalization.Claims.EnergyDistributionAmoebots.Unfair
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Nat.Log

@[expose] public section

/-!
# Algorithm Energy-Sharing as a local rule over the energy layer (hub task #7068)

HAND-WRITTEN leaf model over `MobilityMatters.Matter.Energy`. Pages are PDF pages of
[Daymude2021Energy].

**Source.** Theorem 8 (p. 12): "Algorithm Energy-Sharing solves the energy distribution problem in
O(n) asynchronous rounds." Algorithm 1 and Tables 1-2: p. 22. Instance, validity, "solves": pp. 4-5.

## The model `model_energySharing`

* `World = SharingWorld`: `n` particles at distinct nodes of the triangular lattice, one private
  labelling of the six edges per particle (p. 3), and an `EnergyInstance` whose neighbour relation
  is lattice adjacency. Admitted: connected (p. 4). At least one root and `δ ≤ κ` are fields of
  `EnergyInstance`. Batteries start empty (Table 2).
* `Algo = SharingAlgo`: finitely many states (`Fin k`), an initial state for roots and for
  non-roots, and a local rule: a nonempty set of allowed outputs for each view ("arbitrary",
  Algorithm 1 l. 2 and 20). The rule is told `κ` and `α`.
* `View` (p. 3: a particle reads its neighbours' memories and knows a neighbour by the label of
  the edge): own state, battery, root bit, demand of the next action; behind each port the
  neighbour's state, battery, root bit and its label of the shared edge.
* `Output`: the new own state, the harvest, the energy sent through each port, act or not.
* `SharingRun`: a fair sequential order (p. 4) with an allowed output in every activation. Every
  activation becomes an `Energy.Activation`, so `LegalRun`, `RoundsIn`, `SolvesIn` are the layer's.
* `SolvesAt T`: in every run all activations are legal, no particle stays stressed for more than
  `T` rounds (`SolvesIn`) and every `T + 1` rounds hold an action (`ActsEvery`), p. 5. `Solves` is
  `∃ T, SolvesAt T`. The second clause is read with "every particle always has a next enabled
  action" (`δ` is total). For this clause p. 5 says "performs", while p. 12 says "is able to
  perform"; the model follows p. 5.
* `time`: the least such `T`; `timeBounded` says there is one (otherwise `time` is the junk value 0).
* `size = team = teamAt = n`; `bits = ⌈log₂ k⌉`; `colours = 0`: there are no lights, the flags are
  states and are counted in `bits`. `agents = 0` is unused, `teamAt` carries the team.
* "Unfair" is only the survey's name of the variant. The source assumes a fair order (p. 4), and
  so does the model.

## Rows

| Source | Lean name | Status |
|---|---|---|
| row `obligation_Daymude2021Energy_unfair_0` as generated until 25 Dec 2026, one class of all `κ`, `α` | `not_Daymude2021Energy_unfair_0_every_ratio` | REFUTED: a missing quantifier. One constant for all `κ/α` is impossible, for every algorithm |
| Theorem 8 (p. 12), constant after `κ`, `α`, and `α ≤ κ` | `DaymudeTheorem8` | PROVED in `EnergySharingTime.lean` (#7088) |
| the same as a family of claims, one class for each `κ`, `α` | `DaymudeTheorem8Indexed` | PROVED in `EnergySharingTime.lean` (#7088); the row since 25 Dec 2026 |
| the family follows from Theorem 8 | `indexed_of_theorem8` | PROVED |
| every class of the family has an admitted world | `indexed_class_inhabited` | PROVED |
| Theorem 8 for `κ < α` | `energySharing_fails_of_lt`, `pair_fails` | REFUTED: the hypothesis `α ≤ κ` is needed |
| every run of Energy-Sharing is legal | `energySharing_legalRun` | PROVED |
| Lemma 1 (p. 6) | `lemma1` | PROVED |
| DEVIATION: battery (a real number) and demand | fields of `View` | physical quantities that a particle reads; NOT counted in `bits` |
| [Weber2023Energy] Theorem 4 | none | NOT STATED (out of scope) |

Hypotheses: `Admitted` in `energySharing_legalRun` and `lemma1`; `κ < α` and a non-root with positive
demands in `energySharing_fails_of_lt`; `DaymudeTheorem8` in `indexed_of_theorem8`.

The instance of the paper is `(P, κ, δ)` (p. 4), so `κ` is a free parameter there and the `O(n)` of Theorem 8 hides
`κ/α`. This is a missing quantifier, not an error of the algorithm.

Sanity: `single_admitted`, `pair_admitted`; `energySharing_solves_single` (`α = κ`);
`lazy_fails_single`.
-/

namespace MobilityMatters.Survey.EnergyDistributionAmoebots.EnergySharing

open MobilityMatters.Formalization
open MobilityMatters.Matter (Node lattice dirVec LocalOrientation dirVec_add_three)
open MobilityMatters.Matter.Energy

noncomputable section

/-! ## Worlds -/

/-- A world: particles at nodes of the triangular lattice, their edge labels, the instance. -/
structure SharingWorld where
  /-- the number of particles -/
  n : ℕ
  /-- the node of each particle -/
  pos : Fin n → Node
  /-- the private labelling of the six edges -/
  orient : Fin n → LocalOrientation
  /-- the instance of energy distribution -/
  inst : EnergyInstance n

/-- The neighbour graph of the particles. -/
def SharingWorld.graph (w : SharingWorld) : SimpleGraph (Fin w.n) := lattice.comap w.pos

/-- The admitted worlds: distinct nodes, neighbours are lattice neighbours, connected (p. 4). -/
structure SharingWorld.Admitted (w : SharingWorld) : Prop where
  inj : Function.Injective w.pos
  adj_iff : ∀ i j, w.inst.adj i j ↔ lattice.Adj (w.pos i) (w.pos j)
  conn : w.graph.Connected

/-- The local label of a global direction. -/
def toLocal (o : LocalOrientation) (g : ZMod 6) : ZMod 6 :=
  if o.flip then o.rot - g else g - o.rot

theorem toGlobal_toLocal (o : LocalOrientation) (g : ZMod 6) : o.toGlobal (toLocal o g) = g := by
  unfold LocalOrientation.toGlobal toLocal
  cases o.flip <;> simp

open Classical in
/-- The particle behind port `p` of particle `i`, if any. -/
def SharingWorld.nbrAt (w : SharingWorld) (i : Fin w.n) (p : ZMod 6) : Option (Fin w.n) :=
  if h : ∃ j, w.pos j = w.pos i + dirVec ((w.orient i).toGlobal p) then some h.choose else none

theorem nbrAt_pos {w : SharingWorld} {i j : Fin w.n} {p : ZMod 6} (h : w.nbrAt i p = some j) :
    w.pos j = w.pos i + dirVec ((w.orient i).toGlobal p) := by
  unfold SharingWorld.nbrAt at h
  split_ifs at h with hx
  obtain rfl := Option.some.inj h
  exact hx.choose_spec

theorem nbrAt_adj {w : SharingWorld} {i j : Fin w.n} {p : ZMod 6} (h : w.nbrAt i p = some j) :
    lattice.Adj (w.pos i) (w.pos j) := ⟨_, nbrAt_pos h⟩

theorem exists_port {w : SharingWorld} (hw : w.Admitted) {i j : Fin w.n}
    (h : lattice.Adj (w.pos i) (w.pos j)) : ∃ p, w.nbrAt i p = some j := by
  obtain ⟨d, hd⟩ := h
  refine ⟨toLocal (w.orient i) d, ?_⟩
  have hx : ∃ j, w.pos j = w.pos i +
      dirVec ((w.orient i).toGlobal (toLocal (w.orient i) d)) := ⟨j, by rw [toGlobal_toLocal, hd]⟩
  unfold SharingWorld.nbrAt
  rw [dite_eq_left hx]
  congr 1
  apply hw.inj
  rw [hx.choose_spec, toGlobal_toLocal, hd]

/-! ## Local rules -/

/-- What a particle reads of a neighbour. -/
structure NbrView (S : Type) where
  state : S
  bat : ℝ
  isRoot : Prop
  /-- the neighbour's own label of the shared edge -/
  back : ZMod 6

/-- What an activated particle reads. -/
structure View (S : Type) where
  state : S
  bat : ℝ
  isRoot : Prop
  /-- the demand `δ(P)` of its next action -/
  demand : ℝ
  nbr : ZMod 6 → Option (NbrView S)

/-- What an activated particle does. -/
structure Output (S : Type) where
  state : S
  harvest : ℝ
  send : ZMod 6 → ℝ
  act : Prop

/-- A local algorithm with finitely many states. -/
structure SharingAlgo where
  /-- the number of states -/
  k : ℕ
  /-- the initial state of a root (`true`) and of another particle -/
  init : Bool → Fin k
  /-- the allowed outputs -/
  rule : EnergyParams → View (Fin k) → Set (Output (Fin k))
  rule_nonempty : ∀ P v, (rule P v).Nonempty

/-- The states, the batteries and the numbers of actions performed. -/
structure SConf (w : SharingWorld) (k : ℕ) where
  st : Fin w.n → Fin k
  bat : EnergyConf w.n
  cnt : Fin w.n → ℕ

/-- The view of particle `i`. -/
def view {w : SharingWorld} {k : ℕ} (c : SConf w k) (i : Fin w.n) : View (Fin k) where
  state := c.st i
  bat := c.bat i
  isRoot := i ∈ w.inst.sources
  demand := w.inst.demand i (c.cnt i)
  nbr p := (w.nbrAt i p).map fun j =>
    ⟨c.st j, c.bat j, j ∈ w.inst.sources, toLocal (w.orient j) ((w.orient i).toGlobal p + 3)⟩

open Classical in
/-- The activation of the energy layer that an output stands for. -/
def toAct {w : SharingWorld} {k : ℕ} (c : SConf w k) (i : Fin w.n) (o : Output (Fin k)) :
    Activation w.n where
  active := i
  harvest := o.harvest
  out j := ∑ p, if w.nbrAt i p = some j then o.send p else 0
  use := if o.act then some (c.cnt i) else none

open Classical in
/-- The configuration after particle `i` performed output `o`. -/
def next {w : SharingWorld} {k : ℕ} (c : SConf w k) (i : Fin w.n) (o : Output (Fin k)) :
    SConf w k where
  st := Function.update c.st i o.state
  bat := step w.inst c.bat (toAct c i o)
  cnt := Function.update c.cnt i (if o.act then c.cnt i + 1 else c.cnt i)

open Classical in
/-- The start: initial states, empty batteries (Table 2). -/
def start (A : SharingAlgo) (w : SharingWorld) : SConf w A.k where
  st i := A.init (decide (i ∈ w.inst.sources))
  bat _ := 0
  cnt _ := 0

/-- The configurations along an order and a sequence of outputs. -/
def confOf (A : SharingAlgo) (w : SharingWorld) (σ : ℕ → Fin w.n) (o : ℕ → Output (Fin A.k)) :
    ℕ → SConf w A.k
  | 0 => start A w
  | t + 1 => next (confOf A w σ o t) (σ t) (o t)

/-- **A run**: a fair sequential order (p. 4) and an allowed output in every activation. -/
structure SharingRun (A : SharingAlgo) (w : SharingWorld) where
  order : ℕ → Fin w.n
  out : ℕ → Output (Fin A.k)
  fair : ∀ i t, ∃ u, t ≤ u ∧ order u = i
  allowed : ∀ t, out t ∈ A.rule w.inst.params (view (confOf A w order out t) (order t))

namespace SharingRun

variable {A : SharingAlgo} {w : SharingWorld} (R : SharingRun A w)

/-- The configuration before activation `t`. -/
def conf (t : ℕ) : SConf w A.k := confOf A w R.order R.out t

/-- The activations of the run in the energy layer. -/
def acts (t : ℕ) : Activation w.n := toAct (R.conf t) (R.order t) (R.out t)

/-- The index of the next action of each particle. -/
def nextAct (t : ℕ) (i : Fin w.n) : ℕ := (R.conf t).cnt i

theorem conf_succ (t : ℕ) : R.conf (t + 1) = next (R.conf t) (R.order t) (R.out t) := rfl

theorem acts_active (t : ℕ) : (R.acts t).active = R.order t := rfl

theorem acts_fair : Fair R.acts := R.fair

/-- The batteries are those of the energy layer. -/
theorem bat_eq : ∀ t, (R.conf t).bat = MobilityMatters.Matter.Energy.conf w.inst (fun _ => 0) R.acts t
  | 0 => rfl
  | t + 1 => by
    show step w.inst (R.conf t).bat (R.acts t) = step w.inst _ (R.acts t)
    rw [bat_eq t]

end SharingRun

/-- Every order is the order of some run. -/
theorem exists_run (A : SharingAlgo) (w : SharingWorld) (σ : ℕ → Fin w.n)
    (hσ : ∀ i t, ∃ u, t ≤ u ∧ σ u = i) : ∃ R : SharingRun A w, R.order = σ := by
  choose f hf using fun v => A.rule_nonempty w.inst.params v
  let c : ℕ → SConf w A.k := fun t =>
    Nat.rec (start A w) (fun t c => next c (σ t) (f (view c (σ t)))) t
  have hc : ∀ t, confOf A w σ (fun t => f (view (c t) (σ t))) t = c t := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih => simp only [confOf, ih]; rfl
  exact ⟨⟨σ, fun t => f (view (c t) (σ t)), hσ, fun t => by rw [hc]; exact hf _⟩, rfl⟩

/-- A fair order on a nonempty team. -/
theorem exists_order {n : ℕ} (hn : 0 < n) : ∃ σ : ℕ → Fin n, ∀ i t, ∃ u, t ≤ u ∧ σ u = i :=
  ⟨fun t => (idleRun hn t).active, idleRun_fair hn⟩

/-- In a fair run any number of rounds fits after any time. -/
theorem exists_roundsIn {n : ℕ} {r : ℕ → Activation n} (hr : Fair r) :
    ∀ k t, ∃ t', RoundsIn r k t t'
  | 0, t => ⟨t, le_rfl⟩
  | k + 1, t => by
    choose u hu hui using fun i => hr i t
    obtain ⟨t', h⟩ := exists_roundsIn hr k (Finset.univ.sup u + 1)
    exact ⟨t', _, fun i => ⟨u i, hu i, Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ i)),
      hui i⟩, h⟩

/-! ## Solving, and the time -/

/-- The second clause of "solves in time `T`" (p. 5): every `T + 1` rounds hold an action. -/
def ActsEvery {n : ℕ} (r : ℕ → Activation n) (T : ℕ) : Prop :=
  ∀ t₁ t₂, RoundsIn r (T + 1) t₁ t₂ → ∃ s, t₁ ≤ s ∧ s < t₂ ∧ (r s).use ≠ none

/-- **Solves in time `T`** (p. 5), in every run. -/
def SolvesAt (A : SharingAlgo) (w : SharingWorld) (T : ℕ) : Prop :=
  ∀ R : SharingRun A w, LegalRun w.inst (fun _ => 0) R.acts ∧
    SolvesIn w.inst (fun _ => 0) R.acts R.nextAct T ∧ ActsEvery R.acts T

open Classical in
/-- **The model** (module docstring). -/
def model_energySharing : Model where
  assumptions := [("memory", "constant"), ("scheduler", "sequential")]
  World := SharingWorld
  Algo := SharingAlgo
  goal A w := ∃ T, SolvesAt A w T
  Solves A w := ∃ T, SolvesAt A w T
  team w := w.n
  size w := w.n
  edges w := (Finset.univ.filter fun e : Fin w.n × Fin w.n => e.1 < e.2 ∧ w.inst.adj e.1 e.2).card
  degree w := Finset.univ.sup fun i => (Finset.univ.filter fun j => w.inst.adj i j).card
  agents _ := 0
  colours _ := 0
  bits A _ := Nat.clog 2 A.k
  time A w := sInf {T | SolvesAt A w T}
  admits _ w := w.Admitted
  timeBounded A w := ∃ T, SolvesAt A w T
  teamAt _ w := w.n

/-- The model has the assumptions the survey records for the variant. -/
theorem model_energySharing_assumptions : model_energySharing.assumptions = Claims.energy_distribution_amoebots.assumptions_unfair := rfl

/-! ## Two small worlds -/

/-- Particles on a horizontal line; particle `0` is the only root, every demand is `κ`. -/
def lineWorld (P : EnergyParams) (n : ℕ) (hn : 0 < n) : SharingWorld where
  n := n
  pos i := ((i.val : ℤ), 0)
  orient _ := ⟨0, false⟩
  inst :=
    { params := P
      adj := fun i j => lattice.Adj ((i.val : ℤ), 0) ((j.val : ℤ), 0)
      adj_symm := fun _ _ h => h.symm
      adj_irrefl := fun _ h => lattice.irrefl h
      sources := {⟨0, hn⟩}
      sources_nonempty := ⟨_, Finset.mem_singleton_self _⟩
      demand := fun _ _ => P.kappa
      demand_nonneg := fun _ _ => P.kappa_pos.le
      demand_le := fun _ _ => le_rfl }

/-- One root alone. -/
abbrev single (P : EnergyParams) : SharingWorld := lineWorld P 1 one_pos

/-- Two particles, one of them a root. -/
abbrev pair (P : EnergyParams) : SharingWorld := lineWorld P 2 two_pos

theorem lineWorld_inj (P : EnergyParams) (n : ℕ) (hn : 0 < n) :
    Function.Injective (lineWorld P n hn).pos := fun i j h => by
  have h1 : ((i.val : ℤ)) = j.val := congrArg Prod.fst h
  exact Fin.ext (by exact_mod_cast h1)

theorem single_admitted (P : EnergyParams) : (single P).Admitted where
  inj := lineWorld_inj P 1 one_pos
  adj_iff _ _ := Iff.rfl
  conn :=
    haveI : Subsingleton (Fin (single P).n) := inferInstanceAs (Subsingleton (Fin 1))
    { preconnected := fun i j => by rw [Subsingleton.elim i j]
      nonempty := ⟨(0 : Fin 1)⟩ }

theorem pair_admitted (P : EnergyParams) : (pair P).Admitted where
  inj := lineWorld_inj P 2 two_pos
  adj_iff _ _ := Iff.rfl
  conn := by
    have h01 : (pair P).graph.Adj (0 : Fin 2) (1 : Fin 2) := ⟨0, by simp [pair, lineWorld, dirVec]⟩
    have key : ∀ i : Fin 2, (pair P).graph.Reachable (0 : Fin 2) i := by
      intro i
      fin_cases i
      · exact SimpleGraph.Reachable.refl _
      · exact h01.reachable
    exact { preconnected := fun i j => (key i).symm.trans (key j), nonempty := ⟨(0 : Fin 2)⟩ }

/-! ## The generated row is false: one constant for all `κ/α` -/

/-- With one particle every activation is a round. -/
theorem roundsIn_one {r : ℕ → Activation 1} : ∀ k t, RoundsIn r k t (t + k)
  | 0, _ => le_rfl
  | k + 1, t => ⟨t + 1, fun _ => ⟨t, le_rfl, Nat.lt_succ_self t, Subsingleton.elim _ _⟩, by
      rw [show t + (k + 1) = t + 1 + k by omega]; exact roundsIn_one k (t + 1)⟩

/-- The parameters `κ = 1`, `α = 1 / m`. -/
def slowParams (m : ℕ) (hm : 0 < m) : EnergyParams where
  kappa := 1
  alpha := 1 / m
  kappa_pos := one_pos
  alpha_pos := by positivity

/-- A lone root with `κ = 1`, `α = 1/m` is stressed for `m - 1` rounds, for every algorithm. -/
theorem single_slow (A : SharingAlgo) (m : ℕ) (hm : 0 < m) {T : ℕ}
    (h : SolvesAt A (single (slowParams m hm)) T) : m ≤ T + 1 := by
  obtain ⟨σ, hσ⟩ := exists_order (n := 1) one_pos
  obtain ⟨R, -⟩ := exists_run A (single (slowParams m hm)) σ hσ
  obtain ⟨hL, hS, -⟩ := h R
  obtain ⟨s, -, hs, hns⟩ := hS (0 : Fin 1) 0 (0 + (T + 1)) (roundsIn_one (T + 1) 0)
  have hE := total_energy_le hL s
  have hcard : (((Finset.range s).filter fun t =>
      (R.acts t).active ∈ (single (slowParams m hm)).inst.sources).card : ℝ) ≤ s := by
    exact_mod_cast (Finset.card_filter_le _ _).trans (Finset.card_range s).le
  have hsum : ∑ j, MobilityMatters.Matter.Energy.conf (single (slowParams m hm)).inst (fun _ => 0) R.acts s j =
      MobilityMatters.Matter.Energy.conf (single (slowParams m hm)).inst (fun _ => 0) R.acts s (0 : Fin 1) :=
    Fin.sum_univ_one (f := fun j : Fin 1 =>
      MobilityMatters.Matter.Energy.conf (single (slowParams m hm)).inst (fun _ => 0) R.acts s j)
  have h1 : (1 : ℝ) ≤ MobilityMatters.Matter.Energy.conf (single (slowParams m hm)).inst (fun _ => 0) R.acts s (0 : Fin 1) :=
    not_lt.1 hns
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hα : (single (slowParams m hm)).inst.params.alpha = 1 / (m : ℝ) := rfl
  rw [hsum, hα, Finset.sum_const_zero, zero_add] at hE
  have h2 : (1 : ℝ) ≤ 1 / (m : ℝ) * s :=
    h1.trans (hE.trans (mul_le_mul_of_nonneg_left hcard (by positivity)))
  have h3 : (m : ℝ) ≤ s := by
    rw [one_div, inv_mul_eq_div, le_div_iff₀ hmR, one_mul] at h2
    exact h2
  have h4 : m ≤ s := by exact_mod_cast h3
  omega

/-- **The row as generated until 25 Dec 2026 is false at the model**: its constant is chosen before
`κ` and `α`. This refutes the quantifier order, not the algorithm; the row now has one class for each
`(κ, α)`. -/
theorem not_Daymude2021Energy_unfair_0_every_ratio :
    ¬ ClaimT model_energySharing .finite .finite .finite
      (.bigO fun w => model_energySharing.size w) := by
  rintro ⟨A, C, -, -, -, ⟨⟨D, hD⟩, hB⟩, -⟩
  have hw : Covers model_energySharing .finite C A (single (slowParams (D + D + 2) (by omega))) :=
    ⟨single_admitted _, trivial⟩
  have h1 : sInf {T | SolvesAt A (single (slowParams (D + D + 2) (by omega))) T} ≤ D * 1 + D :=
    hD _ hw
  have h2 : SolvesAt A (single (slowParams (D + D + 2) (by omega)))
      (sInf {T | SolvesAt A (single (slowParams (D + D + 2) (by omega))) T}) := Nat.sInf_mem (hB _ hw)
  have h3 := single_slow A _ _ h2
  omega

/-! ## Algorithm Energy-Sharing (Algorithm 1, p. 22) -/

/-- The local variables of Table 2 (p. 22): active, parent pointer, stress flag, inhibit flag. A
root is recognised by its root bit. The battery is part of the energy layer. -/
abbrev PState := Bool × Option (ZMod 6) × Bool × Bool

/-- The code of a local state. -/
def enc : PState ≃ Fin (Fintype.card PState) := Fintype.equivFin PState

/-- The local state of a code. -/
abbrev dec (x : Fin (Fintype.card PState)) : PState := enc.symm x

/-- the particle has joined a tree -/
abbrev PState.active (s : PState) : Bool := s.1
/-- the parent pointer -/
abbrev PState.parent (s : PState) : Option (ZMod 6) := s.2.1
/-- the stress flag -/
abbrev PState.stress (s : PState) : Bool := s.2.2.1
/-- the inhibit flag -/
abbrev PState.inhibit (s : PState) : Bool := s.2.2.2

/-- The views of Energy-Sharing. -/
abbrev ESView := View (Fin (Fintype.card PState))

/-- The neighbour behind port `p` is a child: its parent pointer is its label of the shared edge. -/
def IsChild (v : ESView) (p : ZMod 6) (b : NbrView (Fin (Fintype.card PState))) : Prop :=
  v.nbr p = some b ∧ (dec b.state).parent = some b.back

/-- The neighbour behind port `p` is a root or active (l. 2). -/
def IsJoined (v : ESView) (p : ZMod 6) (b : NbrView (Fin (Fintype.card PState))) : Prop :=
  v.nbr p = some b ∧ (b.isRoot ∨ (dec b.state).active = true)

/-- The test of l. 11 and 15: stressed, or a child has its stress flag set. -/
def Needs (v : ESView) : Prop :=
  v.bat < v.demand ∨ ∃ p b, IsChild v p b ∧ (dec b.state).stress = true

/-- The parent has its inhibit flag set (l. 13). -/
def ParentInhibits (v : ESView) : Prop :=
  ∃ p b, (dec v.state).parent = some p ∧ v.nbr p = some b ∧ (dec b.state).inhibit = true

/-- The inhibit flag after `Communicate` (l. 13, 15, 16). -/
def Inhibited (v : ESView) : Prop := (v.isRoot ∧ Needs v) ∨ (¬ v.isRoot ∧ ParentInhibits v)

open Classical in
/-- The state after `Communicate` (l. 9-16). -/
def commState (v : ESView) : PState :=
  ((dec v.state).active, (dec v.state).parent,
    if v.isRoot then (dec v.state).stress else decide (Needs v), decide (Inhibited v))

open Classical in
/-- The harvest of l. 18. -/
def harvestOf (P : EnergyParams) (v : ESView) : ℝ :=
  if v.isRoot then min P.alpha (P.kappa - v.bat) else 0

/-- The energy sent in `ShareEnergy` (l. 19-22). -/
inductive Shares (P : EnergyParams) (v : ESView) : (ZMod 6 → ℝ) → Prop
  | send (p : ZMod 6) (b) (hc : IsChild v p b) (hb : b.bat < P.kappa)
      (he : P.alpha ≤ v.bat + harvestOf P v) :
      Shares P v (Pi.single p (min P.alpha (P.kappa - b.bat)))
  | none (h : ¬ (P.alpha ≤ v.bat + harvestOf P v ∧ ∃ p b, IsChild v p b ∧ b.bat < P.kappa)) :
      Shares P v 0

/-- **Algorithm 1** as the set of allowed outputs. -/
inductive ESRule (P : EnergyParams) (v : ESView) : Output (Fin (Fintype.card PState)) → Prop
  /-- l. 1-4 -/
  | join (hr : ¬ v.isRoot) (ha : (dec v.state).active = false) (p b) (hj : IsJoined v p b) :
      ESRule P v ⟨enc (true, some p, false, false), 0, 0, False⟩
  /-- l. 1-2, the test fails -/
  | wait (hr : ¬ v.isRoot) (ha : (dec v.state).active = false) (h : ∀ p b, ¬ IsJoined v p b) :
      ESRule P v ⟨v.state, 0, 0, False⟩
  /-- l. 5-8 -/
  | work (h : v.isRoot ∨ (dec v.state).active = true) (s) (hs : Shares P v s) :
      ESRule P v ⟨enc (commState v), harvestOf P v, s,
        v.demand ≤ v.bat + harvestOf P v - ∑ p, s p ∧ ¬ Inhibited v⟩

theorem shares_nonempty (P : EnergyParams) (v : ESView) : ∃ s, Shares P v s := by
  by_cases h : P.alpha ≤ v.bat + harvestOf P v ∧ ∃ p b, IsChild v p b ∧ b.bat < P.kappa
  · obtain ⟨he, p, b, hc, hb⟩ := h
    exact ⟨_, .send p b hc hb he⟩
  · exact ⟨_, .none h⟩

/-- **Algorithm Energy-Sharing.** -/
abbrev energySharing : SharingAlgo where
  k := Fintype.card PState
  init _ := enc (false, none, false, false)
  rule P v := {o | ESRule P v o}
  rule_nonempty P v := by
    by_cases h : v.isRoot ∨ (dec v.state).active = true
    · obtain ⟨s, hs⟩ := shares_nonempty P v
      exact ⟨_, .work h s hs⟩
    · have hr : ¬ v.isRoot := fun hr => h (.inl hr)
      have ha : (dec v.state).active = false := by simpa using fun ha => h (.inr ha)
      by_cases hj : ∃ p b, IsJoined v p b
      · obtain ⟨p, b, hj⟩ := hj
        exact ⟨_, .join hr ha p b hj⟩
      · exact ⟨_, .wait hr ha fun p b hb => hj ⟨p, b, hb⟩⟩

/-- Its memory is constant: 6 bits, the 56 values of Table 2. -/
theorem energySharing_bits (w : SharingWorld) : model_energySharing.bits energySharing w = 6 := by
  have h : Fintype.card PState = 56 := by
    simp [PState, Fintype.card_prod, Fintype.card_option, ZMod.card]
  show Nat.clog 2 (Fintype.card PState) = 6
  rw [h]
  norm_num [Nat.clog]

/-! ## Energy-Sharing gives only legal runs -/

section Legality

variable {w : SharingWorld}

theorem toAct_out_zero {k : ℕ} (c : SConf w k) (i : Fin w.n) (x : Fin k) (h : ℝ) (a : Prop) :
    (toAct c i ⟨x, h, 0, a⟩).out = 0 := by
  funext j; simp [toAct]

theorem toAct_out_single {k : ℕ} (c : SConf w k) {i j : Fin w.n} {p : ZMod 6}
    (hp : w.nbrAt i p = some j) (x : Fin k) (h y : ℝ) (a : Prop) :
    (toAct c i ⟨x, h, Pi.single p y, a⟩).out = Pi.single j y := by
  classical
  funext l
  simp only [toAct]
  rw [Finset.sum_eq_single p]
  · by_cases hl : l = j
    · subst hl; simp [hp]
    · have : ¬ (some j = some l) := fun h => hl (Option.some.inj h).symm
      simp [hp, this, Pi.single_eq_of_ne hl]
  · intro q _ hq
    simp [Pi.single_eq_of_ne hq]
  · intro h; exact (h (Finset.mem_univ p)).elim

theorem harvestOf_bounds {P : EnergyParams} {v : ESView} (h0 : v.bat ≤ P.kappa) :
    0 ≤ harvestOf P v ∧ harvestOf P v ≤ P.alpha ∧ v.bat + harvestOf P v ≤ P.kappa := by
  unfold harvestOf
  have hα := P.alpha_pos
  split_ifs
  · refine ⟨le_min hα.le (by linarith), min_le_left _ _, ?_⟩
    linarith [min_le_right P.alpha (P.kappa - v.bat)]
  · exact ⟨le_rfl, hα.le, by linarith⟩

/-- An allowed output in a bounded configuration is a legal activation. -/
theorem legal_of_rule (hw : w.Admitted) {c : SConf w (Fintype.card PState)}
    (hc : Bounded w.inst c.bat) {i : Fin w.n} {o : Output (Fin (Fintype.card PState))}
    (ho : ESRule w.inst.params (view c i) o) : Legal w.inst c.bat (toAct c i o) := by
  have hidle : ∀ x, Legal w.inst c.bat (toAct c i ⟨x, 0, 0, False⟩) := by
    intro x
    have h1 := toAct_out_zero c i x 0 False
    have h2 : (toAct c i ⟨x, 0, 0, False⟩).use = none := by simp [toAct]
    have h3 : toAct c i ⟨x, 0, 0, False⟩ = idle i := by
      calc toAct c i ⟨x, 0, 0, False⟩ = ⟨i, 0, (toAct c i ⟨x, 0, 0, False⟩).out,
            (toAct c i ⟨x, 0, 0, False⟩).use⟩ := rfl
        _ = idle i := by rw [h1, h2]; rfl
    rw [h3]; exact legal_idle hc i
  cases ho with
  | join => exact hidle _
  | wait => exact hidle _
  | work h s hs =>
    obtain ⟨b1, b2, b3⟩ := harvestOf_bounds (P := w.inst.params) (v := view c i) (hc i).2
    have hα := w.inst.params.alpha_pos
    have hsrc : i ∉ w.inst.sources → harvestOf w.inst.params (view c i) = 0 := by
      intro hi
      have : ¬ (view c i).isRoot := hi
      unfold harvestOf
      exact ite_eq_right this
    have hbi : (view c i).bat = c.bat i := rfl
    replace b3 : c.bat i + harvestOf w.inst.params (view c i) ≤ w.inst.params.kappa := b3
    cases hs with
    | none hno =>
      have hout := toAct_out_zero c i (enc (commState (view c i)))
        (harvestOf w.inst.params (view c i))
        ((view c i).demand ≤ (view c i).bat + harvestOf w.inst.params (view c i) -
          ∑ p, (0 : ZMod 6 → ℝ) p ∧ ¬ Inhibited (view c i))
      refine ⟨b1, b2, hsrc, b3, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro j; rw [hout]; exact le_rfl
      · intro j hj; rw [hout] at hj; exact (hj rfl).elim
      · rw [hout]; simpa using hα.le
      · rw [hout]
        show ∑ j, (0 : Fin w.n → ℝ) j ≤ c.bat i + harvestOf w.inst.params (view c i)
        simpa using add_nonneg (hc i).1 b1
      · intro j _; rw [hout]; simpa using (hc j).2
      · intro a ha
        rw [hout]
        simp only [toAct] at ha
        split_ifs at ha with hact
        obtain rfl := Option.some.inj ha
        simpa [view, toAct] using hact.1
    | send p b hch hb he =>
      obtain ⟨j, hj, rfl⟩ : ∃ j, w.nbrAt i p = some j ∧ _ = b := Option.map_eq_some_iff.1 hch.1
      simp only at hb
      set y := min w.inst.params.alpha (w.inst.params.kappa - c.bat j) with hy
      have hy0 : 0 ≤ y := le_min hα.le (by linarith)
      have hyα : y ≤ w.inst.params.alpha := min_le_left _ _
      have hyκ : c.bat j + y ≤ w.inst.params.kappa := by
        linarith [min_le_right w.inst.params.alpha (w.inst.params.kappa - c.bat j)]
      rw [hbi] at he
      have hout := toAct_out_single c hj (enc (commState (view c i)))
        (harvestOf w.inst.params (view c i)) y
        ((view c i).demand ≤ (view c i).bat + harvestOf w.inst.params (view c i) -
          ∑ q, (Pi.single p y : ZMod 6 → ℝ) q ∧ ¬ Inhibited (view c i))
      have hsum : ∑ l, (Pi.single j y : Fin w.n → ℝ) l = y := by simp
      refine ⟨b1, b2, hsrc, b3, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro l; rw [hout, Pi.single_apply]; split_ifs <;> [exact hy0; exact le_rfl]
      · intro l hl
        rw [hout, Pi.single_apply] at hl
        split_ifs at hl with h'
        · subst h'; exact (hw.adj_iff _ _).2 (nbrAt_adj hj)
        · exact (hl rfl).elim
      · rw [hout, hsum]; exact hyα
      · rw [hout, hsum]
        show y ≤ c.bat i + harvestOf w.inst.params (view c i)
        linarith
      · intro l _
        rw [hout, Pi.single_apply]
        split_ifs with h'
        · subst h'; exact hyκ
        · simpa using (hc l).2
      · intro a ha
        rw [hout, hsum]
        simp only [toAct] at ha
        split_ifs at ha with hact
        obtain rfl := Option.some.inj ha
        simpa [view, toAct] using hact.1

theorem energySharing_bounded_legal (hw : w.Admitted) (R : SharingRun energySharing w) :
    ∀ t, Bounded w.inst (R.conf t).bat ∧ Legal w.inst (R.conf t).bat (R.acts t)
  | 0 => by
    have h0 : Bounded w.inst (R.conf 0).bat := fun _ => ⟨le_rfl, w.inst.params.kappa_pos.le⟩
    exact ⟨h0, legal_of_rule hw h0 (R.allowed 0)⟩
  | t + 1 => by
    obtain ⟨hb, hl⟩ := energySharing_bounded_legal hw R t
    have h1 : Bounded w.inst (R.conf (t + 1)).bat := step_bounded hb hl
    exact ⟨h1, legal_of_rule hw h1 (R.allowed (t + 1))⟩

/-- **Every run of Energy-Sharing is a legal run of the energy layer.** -/
theorem energySharing_legalRun (hw : w.Admitted) (R : SharingRun energySharing w) :
    LegalRun w.inst (fun _ => 0) R.acts := fun t => by
  rw [← R.bat_eq]; exact (energySharing_bounded_legal hw R t).2

end Legality

/-! ## Lemma 1 (p. 6): every particle joins within `n` rounds -/

section Join

variable {w : SharingWorld} (R : SharingRun energySharing w)

/-- Particle `i` is a root or active before activation `t`. -/
def Joined (t : ℕ) (i : Fin w.n) : Prop :=
  i ∈ w.inst.sources ∨ (dec ((R.conf t).st i)).active = true

theorem st_succ_of_ne {t : ℕ} {i : Fin w.n} (h : i ≠ R.order t) :
    (R.conf (t + 1)).st i = (R.conf t).st i := Function.update_of_ne h _ _

theorem st_succ_self (t : ℕ) : (R.conf (t + 1)).st (R.order t) = (R.out t).state :=
  Function.update_self _ _ _

theorem Joined.succ {t : ℕ} {i : Fin w.n} (h : Joined R t i) : Joined R (t + 1) i := by
  rcases h with h | h
  · exact .inl h
  · refine .inr ?_
    by_cases hi : i = R.order t
    · subst hi
      rw [st_succ_self]
      have ho : ESRule w.inst.params (view (R.conf t) (R.order t)) (R.out t) := R.allowed t
      generalize R.out t = o at ho
      cases ho with
      | join => simp [dec]
      | wait => exact h
      | work =>
        show (enc.symm (enc (commState (view (R.conf t) (R.order t))))).active = true
        rw [Equiv.symm_apply_apply]
        exact h
    · rw [st_succ_of_ne R hi]; exact h

theorem Joined.mono {t t' : ℕ} (ht : t ≤ t') {i : Fin w.n} (h : Joined R t i) : Joined R t' i := by
  induction t', ht using Nat.le_induction with
  | base => exact h
  | succ t' _ ih => exact ih.succ R

/-- An activated particle with a joined neighbour joins. -/
theorem joined_of_active (hw : w.Admitted) {t : ℕ} {u : Fin w.n}
    (hadj : lattice.Adj (w.pos (R.order t)) (w.pos u)) (hu : Joined R t u) :
    Joined R (t + 1) (R.order t) := by
  by_cases hj : Joined R t (R.order t)
  · exact hj.succ R
  obtain ⟨p, hp⟩ := exists_port hw hadj
  refine .inr ?_
  rw [st_succ_self]
  have ho : ESRule w.inst.params (view (R.conf t) (R.order t)) (R.out t) := R.allowed t
  generalize R.out t = o at ho
  cases ho with
  | join => simp [dec]
  | wait hr ha h => exact 
    (h p ⟨(R.conf t).st u, (R.conf t).bat u, u ∈ w.inst.sources,
      toLocal (w.orient u) ((w.orient (R.order t)).toGlobal p + 3)⟩
      ⟨by simp only [view, hp]; rfl, hu⟩).elim
  | work h => exact (hj h).elim

open Classical in
/-- The particles that have joined. -/
def joinedSet (t : ℕ) : Finset (Fin w.n) := Finset.univ.filter (Joined R t)

theorem mem_joinedSet {t : ℕ} {i : Fin w.n} : i ∈ joinedSet R t ↔ Joined R t i := by
  simp [joinedSet]

theorem joinedSet_mono {t t' : ℕ} (h : t ≤ t') : joinedSet R t ⊆ joinedSet R t' := fun _ hi =>
  (mem_joinedSet R).2 (((mem_joinedSet R).1 hi).mono R h)

/-- In each round one more particle joins, until all have joined. -/
theorem round_joins (hw : w.Admitted) {t m : ℕ} (hc : CoversRound R.acts t m) :
    (joinedSet R t).card + 1 ≤ (joinedSet R m).card ∨ ∀ i, Joined R m i := by
  have hpos : 0 < w.n := (w.inst.sources_nonempty.choose).pos
  have htm : t ≤ m := by obtain ⟨s, h1, h2, -⟩ := hc ⟨0, hpos⟩; omega
  by_cases hall : ∀ i, Joined R t i
  · exact .inr fun i => (hall i).mono R htm
  left
  push Not at hall
  obtain ⟨v, hv⟩ := hall
  obtain ⟨r, hr⟩ := w.inst.sources_nonempty
  obtain ⟨p⟩ := hw.conn.preconnected r v
  obtain ⟨d, -, h1, h2⟩ := p.exists_boundary_dart {i | Joined R t i} (Or.inl hr) hv
  obtain ⟨s, hs1, hs2, hs3⟩ := hc d.snd
  have hs3' : R.order s = d.snd := hs3
  have hadj : lattice.Adj (w.pos (R.order s)) (w.pos d.fst) := by
    rw [hs3']; exact SimpleGraph.Adj.symm d.adj
  have hj := joined_of_active R hw hadj (Joined.mono R hs1 h1)
  rw [hs3'] at hj
  refine Finset.card_lt_card (Finset.ssubset_iff_of_subset (joinedSet_mono R htm) |>.2
    ⟨d.snd, (mem_joinedSet R).2 (hj.mono R hs2), fun h => h2 ((mem_joinedSet R).1 h)⟩)

theorem rounds_join (hw : w.Admitted) : ∀ k t t', RoundsIn R.acts k t t' →
    (joinedSet R t).card + k ≤ (joinedSet R t').card ∨ ∀ i, Joined R t' i
  | 0, t, t', h => .inl (by simpa using Finset.card_le_card (joinedSet_mono R h))
  | k + 1, t, t', ⟨m, hc, h⟩ => by
    have hpos : 0 < w.n := (w.inst.sources_nonempty.choose).pos
    have hle := RoundsIn.le hpos k m t' h
    rcases round_joins R hw hc with h1 | h1
    · rcases rounds_join hw k m t' h with h2 | h2
      · left; omega
      · exact .inr h2
    · exact .inr fun i => (h1 i).mono R (by omega)

/-- **Lemma 1** (p. 6): after `n` rounds every particle is a root or active. -/
theorem lemma1 (hw : w.Admitted) {t : ℕ} (h : RoundsIn R.acts w.n 0 t) : ∀ i, Joined R t i := by
  rcases rounds_join R hw w.n 0 t h with h1 | h1
  · obtain ⟨r, hr⟩ := w.inst.sources_nonempty
    have h0 : 0 < (joinedSet R 0).card :=
      Finset.card_pos.2 ⟨r, (mem_joinedSet R).2 (Or.inl hr)⟩
    have h2 := Finset.card_le_univ (joinedSet R t)
    rw [Fintype.card_fin] at h2
    omega
  · exact h1

end Join

/-! ## Energy-Sharing fails when `κ < α` -/

/-- When `κ < α` no energy is ever shared: a non-root stays empty. -/
theorem nonroot_empty {w : SharingWorld} (hw : w.Admitted)
    (hlt : w.inst.params.kappa < w.inst.params.alpha) (R : SharingRun energySharing w)
    {i : Fin w.n} (hi : i ∉ w.inst.sources) : ∀ t, (R.conf t).bat i = 0
  | 0 => rfl
  | t + 1 => by
    have ih := nonroot_empty hw hlt R hi t
    obtain ⟨hb, hl⟩ := energySharing_bounded_legal hw R t
    have hout : (R.acts t).out = 0 := by
      have ho : ESRule w.inst.params (view (R.conf t) (R.order t)) (R.out t) := R.allowed t
      show (toAct (R.conf t) (R.order t) (R.out t)).out = 0
      generalize R.out t = o at ho
      cases ho with
      | join => exact toAct_out_zero _ _ _ _ _
      | wait => exact toAct_out_zero _ _ _ _ _
      | work h s hs =>
        cases hs with
        | none _ => exact toAct_out_zero _ _ _ _ _
        | send p b hch hb' he =>
          have := (harvestOf_bounds (P := w.inst.params) (v := view (R.conf t) (R.order t))
            (hb (R.order t)).2).2.2
          linarith
    show step w.inst (R.conf t).bat (R.acts t) i = 0
    by_cases hia : i = (R.acts t).active
    · have hh := hl.harvest_source (hia ▸ hi)
      have hsp := hl.spent_le
      have hs0 := spent_nonneg w.inst (R.acts t)
      rw [hh, hout, ← hia, ih] at hsp
      simp only [Pi.zero_apply, Finset.sum_const_zero, add_zero, sub_zero] at hsp
      have hs : spent w.inst (R.acts t) = 0 := le_antisymm hsp hs0
      simp [step, ih, hout, hh, hs]
    · simp [step, ih, hout, hia]

/-- **Theorem 8 fails when `κ < α`**, at every admitted world with a non-root of positive demand:
a particle shares only when its battery holds `α` (l. 19), which exceeds the capacity. -/
theorem energySharing_fails_of_lt {w : SharingWorld} (hw : w.Admitted)
    (hlt : w.inst.params.kappa < w.inst.params.alpha) {i : Fin w.n} (hi : i ∉ w.inst.sources)
    (hd : ∀ a, 0 < w.inst.demand i a) : ¬ model_energySharing.Solves energySharing w := by
  rintro ⟨T, hT⟩
  obtain ⟨σ, hσ⟩ := exists_order i.pos
  obtain ⟨R, -⟩ := exists_run energySharing w σ hσ
  obtain ⟨t', ht'⟩ := exists_roundsIn R.acts_fair (T + 1) 0
  obtain ⟨s, -, -, hs⟩ := (hT R).2.1 i 0 t' ht'
  apply hs
  show MobilityMatters.Matter.Energy.conf w.inst (fun _ => 0) R.acts s i < _
  rw [← R.bat_eq, nonroot_empty hw hlt R hi]
  exact hd _

/-- The smallest case: two particles, one root. -/
theorem pair_fails (P : EnergyParams) (h : P.kappa < P.alpha) :
    ¬ model_energySharing.Solves energySharing (pair P) :=
  energySharing_fails_of_lt (pair_admitted P) h (i := (1 : Fin 2))
    (fun h1 => Nat.one_ne_zero (congrArg Fin.val (Finset.mem_singleton.1 h1))) fun _ => P.kappa_pos

/-! ## Sanity: a solver and a failing algorithm on one particle -/

/-- A lone particle has no neighbour. -/
theorem single_nbrAt (P : EnergyParams) (i : Fin (single P).n) (p : ZMod 6) :
    (single P).nbrAt i p = none := by
  cases h : (single P).nbrAt i p with
  | none => rfl
  | some j =>
    have : Subsingleton (Fin (single P).n) := inferInstanceAs (Subsingleton (Fin 1))
    have := nbrAt_adj h
    rw [Subsingleton.elim j i] at this
    exact (lattice.irrefl this).elim

/-- One activation of a lone root with `α = κ`: an empty battery becomes full; a full one is spent on
an action. -/
theorem single_step (P : EnergyParams) (hP : P.alpha = P.kappa)
    (c : SConf (single P) (Fintype.card PState)) (i : Fin (single P).n)
    {o : Output (Fin (Fintype.card PState))} (ho : ESRule (single P).inst.params (view c i) o) :
    (c.bat i = 0 → step (single P).inst c.bat (toAct c i o) i = P.kappa) ∧
      (c.bat i = P.kappa →
        step (single P).inst c.bat (toAct c i o) i = 0 ∧ (toAct c i o).use ≠ none) := by
  classical
  have : Subsingleton (Fin (single P).n) := inferInstanceAs (Subsingleton (Fin 1))
  have hκ := P.kappa_pos
  have hroot : i ∈ (single P).inst.sources := by
    rw [Subsingleton.elim i ⟨0, one_pos⟩]; exact Finset.mem_singleton_self _
  have hnb : ∀ p, (view c i).nbr p = none := fun p => by simp [view, single_nbrAt]
  have hr : (view c i).isRoot := hroot
  have hnc : ∀ p b, ¬ IsChild (view c i) p b := fun p b h => by
    have := h.1; rw [hnb p] at this; cases this
  have hneed : Inhibited (view c i) ↔ c.bat i < P.kappa := by
    constructor
    · rintro (⟨-, h | ⟨p, b, h, -⟩⟩ | ⟨h, -⟩)
      · exact h
      · exact (hnc p b h).elim
      · exact (h hr).elim
    · exact fun h => .inl ⟨hr, .inl h⟩
  have hh : harvestOf (single P).inst.params (view c i) = min P.kappa (P.kappa - c.bat i) := by
    rw [harvestOf, ite_eq_left hr]
    show min P.alpha _ = _
    rw [hP]; rfl
  cases ho with
  | join h => exact (h hr).elim
  | wait h => exact (h hr).elim
  | work _ s hs =>
    cases hs with
    | send p b hc => exact (hnc p b hc).elim
    | none _ =>
      constructor
      · intro h0
        have hin : Inhibited (view c i) := hneed.2 (by rw [h0]; exact hκ)
        simp [step, toAct, spent, hin, hh, h0]
      · intro h1
        have hin : ¬ Inhibited (view c i) := fun h => by
          have := hneed.1 h; rw [h1] at this; exact lt_irrefl _ this
        have hd : (view c i).demand = P.kappa := rfl
        have hb : (view c i).bat = P.kappa := h1
        have hh0 : harvestOf (single P).inst.params (view c i) = 0 := by
          rw [hh, h1, sub_self]; exact min_eq_right hκ.le
        have hdem : ∀ a, (single P).inst.demand i a = P.kappa := fun _ => rfl
        refine ⟨?_, ?_⟩
        · simp [step, toAct, spent, hin, hh0, h1, hd, hb, hdem]
        · simp [toAct, hin, hh0, hd, hb]

/-- With `α = κ` a lone root is full after every odd and empty after every even activation, and
acts exactly in the even ones. -/
theorem single_cycle (P : EnergyParams) (hP : P.alpha = P.kappa)
    (R : SharingRun energySharing (single P)) (t : ℕ) (i : Fin (single P).n) :
    ((R.conf t).bat i = 0 → (R.conf (t + 1)).bat i = P.kappa) ∧
      ((R.conf t).bat i = P.kappa →
        (R.conf (t + 1)).bat i = 0 ∧ (R.acts t).use ≠ none) := by
  have : Subsingleton (Fin (single P).n) := inferInstanceAs (Subsingleton (Fin 1))
  obtain rfl : R.order t = i := Subsingleton.elim _ _
  exact single_step P hP (R.conf t) (R.order t) (R.allowed t)

/-- **Energy-Sharing solves the one-particle world** when `α = κ`, in time 1. -/
theorem energySharing_solves_single (P : EnergyParams) (hP : P.alpha = P.kappa) :
    SolvesAt energySharing (single P) 1 := by
  intro R
  have hall : ∀ t (i : Fin (single P).n),
      (R.conf t).bat i = 0 ∨ (R.conf t).bat i = P.kappa := by
    intro t i
    induction t with
    | zero => exact .inl rfl
    | succ t ih =>
      rcases ih with h | h
      · exact .inr ((single_cycle P hP R t i).1 h)
      · exact .inl ((single_cycle P hP R t i).2 h).1
  refine ⟨energySharing_legalRun (single_admitted P) R, fun i t₁ t₂ h => ?_, fun t₁ t₂ h => ?_⟩
  · have hle := RoundsIn.le (n := 1) one_pos _ _ _ h
    have hfull : ∀ s, (R.conf s).bat i = P.kappa →
        ¬ Stressed (single P).inst (MobilityMatters.Matter.Energy.conf (single P).inst (fun _ => 0) R.acts s) i
          (R.nextAct s i) := fun s hs => by
      unfold Stressed
      rw [← R.bat_eq, hs]
      exact lt_irrefl _
    rcases hall t₁ i with h0 | h0
    · exact ⟨t₁ + 1, by omega, by omega, hfull _ ((single_cycle P hP R t₁ i).1 h0)⟩
    · exact ⟨t₁, le_rfl, by omega, hfull _ h0⟩
  · have hle := RoundsIn.le (n := 1) one_pos _ _ _ h
    rcases hall t₁ (0 : Fin 1) with h0 | h0
    · exact ⟨t₁ + 1, by omega, by omega,
        ((single_cycle P hP R (t₁ + 1) _).2 ((single_cycle P hP R t₁ _).1 h0)).2⟩
    · exact ⟨t₁, le_rfl, by omega, ((single_cycle P hP R t₁ _).2 h0).2⟩

/-- The algorithm that does nothing. -/
abbrev lazy : SharingAlgo where
  k := 1
  init _ := 0
  rule _ _ := {⟨0, 0, 0, False⟩}
  rule_nonempty _ _ := ⟨_, rfl⟩

/-- **The algorithm that never harvests fails** on the one-particle world. -/
theorem lazy_fails_single (P : EnergyParams) : ¬ model_energySharing.Solves lazy (single P) := by
  rintro ⟨T, hT⟩
  obtain ⟨σ, hσ⟩ := exists_order (n := 1) one_pos
  obtain ⟨R, -⟩ := exists_run lazy (single P) σ hσ
  obtain ⟨s, -, hs, hu⟩ := (hT R).2.2 0 (0 + (T + 1)) (roundsIn_one (T + 1) 0)
  have ho : R.out s = (⟨(0 : Fin 1), 0, 0, False⟩ : Output (Fin 1)) := R.allowed s
  exact hu (by simp [SharingRun.acts, toAct, ho])

/-! ## Theorem 8 -/

/-- **Theorem 8** (p. 12), proved in `EnergySharingTime.lean`. The constant may depend on `κ` and `α`
(`not_Daymude2021Energy_unfair_0_every_ratio`), and `α ≤ κ` is needed (`pair_fails`). -/
def DaymudeTheorem8 : Prop :=
  ∀ P : EnergyParams, P.alpha ≤ P.kappa → ∃ C : ℕ, ∀ w : SharingWorld, w.Admitted →
    w.inst.params = P → ∃ T, T ≤ C * w.n ∧ SolvesAt energySharing w T

/-- The parameters `(κ, α)` of the classes: `0 < α ≤ κ`. -/
abbrev ParamIndex := {p : ℝ × ℝ // 0 < p.2 ∧ p.2 ≤ p.1}

/-- The class of the worlds with the parameters `(κ, α)`. -/
def InClass (i : ParamIndex) (w : SharingWorld) : Prop :=
  w.inst.params.kappa = i.1.1 ∧ w.inst.params.alpha = i.1.2

/-- **Theorem 8 as a family of claims**, one for each `(κ, α)`. Proved in `EnergySharingTime.lean`. -/
def DaymudeTheorem8Indexed : Prop :=
  ∀ i : ParamIndex, ClaimTOn model_energySharing (InClass i) .finite .finite .finite
    (.bigO fun w => model_energySharing.size w)

/-- The energy parameters of an index. -/
def ParamIndex.params (i : ParamIndex) : EnergyParams where
  kappa := i.1.1
  alpha := i.1.2
  kappa_pos := i.2.1.trans_le i.2.2
  alpha_pos := i.2.1

theorem params_eq {i : ParamIndex} {w : SharingWorld} (h : InClass i w) :
    w.inst.params = ParamIndex.params i := by
  obtain ⟨h1, h2⟩ := h
  generalize w.inst.params = Q at h1 h2
  cases Q
  simp only at h1 h2
  subst h1 h2
  rfl

/-- Every class of the family has an admitted world. -/
theorem indexed_class_inhabited (i : ParamIndex) :
    ∃ w : SharingWorld, model_energySharing.admits energySharing w ∧ InClass i w :=
  ⟨single (ParamIndex.params i), single_admitted _, rfl, rfl⟩

/-- Theorem 8 gives the family of claims. -/
theorem indexed_of_theorem8 (h : DaymudeTheorem8) : DaymudeTheorem8Indexed := by
  intro i
  obtain ⟨C, hC⟩ := h (ParamIndex.params i) i.2.2
  refine ⟨energySharing, 0, ⟨single (ParamIndex.params i), ⟨single_admitted _, trivial⟩, rfl, rfl⟩,
    trivial, trivial, ⟨⟨C, fun w hw => ?_⟩, fun w hw => ?_⟩, fun w hw => ?_⟩
  · obtain ⟨T, hT, hs⟩ := hC w hw.1.1 (params_eq hw.2)
    exact ((Nat.sInf_le hs : sInf {T | SolvesAt energySharing w T} ≤ T).trans hT).trans
      (Nat.le_add_right _ _)
  · obtain ⟨T, -, hs⟩ := hC w hw.1.1 (params_eq hw.2)
    exact ⟨T, hs⟩
  · obtain ⟨T, -, hs⟩ := hC w hw.1.1 (params_eq hw.2)
    exact ⟨T, hs⟩

end

end MobilityMatters.Survey.EnergyDistributionAmoebots.EnergySharing
