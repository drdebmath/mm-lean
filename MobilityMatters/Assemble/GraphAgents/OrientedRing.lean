module

public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Topology.Ring
public import MobilityMatters.Formalization.TeamFromInstance.Core
public import Mathlib.Dynamics.PeriodicPts.Defs

@[expose] public section

/-!
# Oriented rings for graph agents (hub task #382; ruling of audit #214, R-R1)

The graph-agent engine numbers the ports of a ring adversarially (engine finding GA-ports).
[Das2025SilentRing] §2, p. 2, assumes an **oriented** ring: "The ring is oriented ... the
labeling of the ports has the same orientation", and (p. 3) robots that know the label space `L`.
This file gives both readings, as instance classes (coordinator ruling of 6 Dec 2026, Q1: no
survey-data change; the generator routes rows through them, step 2b).

* **Orientation.** A value of the existing axis value `Orientation.oriented` for the topology
  `ring` (the grid reading is task #354; both read the same axis value): `OrientedPorts` says
  that port `0` of every node enters its neighbour through port `1` and port `1` through port
  `0`, so following port `0` always goes the same way round the ring (clockwise, `cw`) and port
  `1` the other way (`ccw`). `meaning` is a `Topology.Meaning` of the same shape as
  `Topology.Ring.meaning`, so it can replace it in a composition.
* **Known `L`.** `ClaimTKnown M q P a c b t`: for every value `L` of the instance quantity `q`
  (the label space), the robots may run an algorithm chosen for `L` (they know `L`), but the
  team constant `C`, the `O`-constants of the colours, memory and time bounds and the
  inhabitation guard are **one for all `L`** (a uniform `O`). `ClaimTOn → ClaimTKnown` is proved:
  knowing `L` only helps.

  Deviation from the posted Step-1 formula (`∃ C, ∀ L, ∃ alg, MeetsOn …`): that formula puts the
  `O`-constant of `Bound.holdsOn (.bigO _)` and the inhabitation guard of `MeetsOn` inside
  `∀ L`, so the `O`-constant could depend on `L` (non-uniform, weaker than [Das2025SilentRing])
  and every `L`, even one with no instance, would need a covered instance (so `ClaimTOn` would
  not imply it). The definition below keeps the approved intent (one constant for all `L`,
  algorithm per `L`) with an algorithm family `alg : ℕ → M.Algo` read at `q w`.
* **Sensing (Q3, declared deviation as #214 N1).** The engine's robots sense the exact number of
  robots at their node (GA-silent-count); [Das2025SilentRing] robots sense only count changes.
  For the upper bound R-R1 this makes the model stronger than the paper's; programs are not
  restricted (ruling Q3).

| Source | Lean name | Status |
|---|---|---|
| [Das2025SilentRing] §2 p. 2, oriented ring | `OrientedPorts`, `meaning` | DEFINED |
| an oriented ring is a ring | `meaning_ok_ring` | PROVED (model sanity) |
| every node has two ports | `H_degree_eq`, `degree_eq_two`, `two_le_D` | PROVED |
| port 0 / port 1 go round in opposite directions | `cw`, `ccw`, `ccw_cw`, `cw_ccw`, `cw_injective` | PROVED |
| following port 0 visits the whole ring, period `n` | `exists_iterate_cw`, `exists_iterate_cw_lt`, `minimalPeriod_cw`, `iterate_cw_n` | PROVED |
| non-vacuity: the oriented `n`-ring, `3 ≤ n` | `orientedRingInstance`, `orientedRingInstance_ok` | PROVED |
| sanity: one node with ports swapped is a ring, not oriented | `swappedRingInstance_ring`, `swappedRingInstance_not_oriented` | PROVED |
| [Das2025SilentRing] p. 3, `L` known to the robots | `ClaimTKnown` | DEFINED |
| knowing `L` only helps | `claimTKnown_of_claimTOn` | PROVED |
| [Das2025SilentRing] Thm 14 p. 22 (R-R1) | — | NOT STATED here (generator patch, step 2b) |
-/

namespace MobilityMatters.Assemble.GraphAgents.OrientedRing

open MobilityMatters.Graphs
open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Assemble.GraphAgents.Assumptions.Model

/-! ## The oriented reading -/

/-- **Consistent orientation** of the ports ([Das2025SilentRing] §2, p. 2): port `0` of every node
enters its neighbour through port `1`, and port `1` through port `0`. -/
def OrientedPorts (w : GraphAgentInstance) : Prop :=
  ∀ (v : Fin w.n) (p : Fin w.D), p.val < 2 → (w.G.rev v p).val = 1 - p.val

/-- **Topology `ring`, oriented**: a ring whose ports have the same orientation at every node. -/
def meaning : Topology.Meaning where
  ok := fun w => (letI := w.hAdj; Graphs.IsRing w.H) ∧ OrientedPorts w
  connected := True
  bipartite := false

/-- An oriented ring is a ring. -/
theorem meaning_ok_ring {w : GraphAgentInstance} (h : meaning.ok w) :
    Topology.Ring.meaning.ok w := h.1

/-! ## The degree of a node -/

/-- The degree of a node in the underlying graph is its number of ports. -/
theorem H_degree_eq (w : GraphAgentInstance) (v : Fin w.n) :
    (letI := w.hAdj; w.H.degree v) = w.G.degree v := by
  let _ := w.hAdj
  have hset : w.H.neighborFinset v = Finset.univ.image
      (fun q : Fin (w.G.degree v) => w.G.nbr v (Fin.castLE (w.G.degree_le v) q)) := by
    ext u
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_image, Finset.mem_univ, true_and,
      w.compat]
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨⟨p.val, hp⟩, rfl⟩
    · rintro ⟨q, rfl⟩
      exact ⟨Fin.castLE (w.G.degree_le v) q, q.isLt, rfl⟩
  show w.H.degree v = _
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hset, Finset.card_image_of_injective,
    Finset.card_univ, Fintype.card_fin]
  intro a b hab
  by_contra hne
  refine w.G.nbr_inj v _ _ a.isLt b.isLt (fun h => hne (Fin.ext ?_)) hab
  have := congrArg Fin.val h
  simpa using this

/-- Every node of an oriented ring has two ports. -/
theorem degree_eq_two {w : GraphAgentInstance} (h : meaning.ok w) (v : Fin w.n) :
    w.G.degree v = 2 :=
  (H_degree_eq w v).symm.trans (h.1.2 v)

/-- An oriented ring has at least the two ports `0` and `1`. -/
theorem two_le_D {w : GraphAgentInstance} (h : meaning.ok w) : 2 ≤ w.D := by
  obtain ⟨v⟩ := h.1.1.nonempty
  have := w.G.degree_le v
  rw [degree_eq_two h v] at this
  exact this

/-! ## Clockwise and counter-clockwise -/

/-- The port `0`. -/
def port0 {w : GraphAgentInstance} (hD : 2 ≤ w.D) : Fin w.D := ⟨0, by omega⟩

/-- The port `1`. -/
def port1 {w : GraphAgentInstance} (hD : 2 ≤ w.D) : Fin w.D := ⟨1, by omega⟩

/-- The neighbour through port `0` (clockwise). -/
def cw {w : GraphAgentInstance} (hD : 2 ≤ w.D) (v : Fin w.n) : Fin w.n := w.G.nbr v (port0 hD)

/-- The neighbour through port `1` (counter-clockwise). -/
def ccw {w : GraphAgentInstance} (hD : 2 ≤ w.D) (v : Fin w.n) : Fin w.n := w.G.nbr v (port1 hD)

/-- Going clockwise and back. -/
theorem ccw_cw {w : GraphAgentInstance} (h : meaning.ok w) (v : Fin w.n) :
    ccw (two_le_D h) (cw (two_le_D h) v) = v := by
  have hr : w.G.rev v (port0 (two_le_D h)) = port1 (two_le_D h) :=
    Fin.ext (by simpa [port0, port1] using h.2 v (port0 (two_le_D h)) (by simp [port0]))
  unfold ccw cw
  rw [← hr]
  exact w.G.rev_spec v _ (by rw [degree_eq_two h]; simp [port0])

/-- Going counter-clockwise and back. -/
theorem cw_ccw {w : GraphAgentInstance} (h : meaning.ok w) (v : Fin w.n) :
    cw (two_le_D h) (ccw (two_le_D h) v) = v := by
  have hr : w.G.rev v (port1 (two_le_D h)) = port0 (two_le_D h) :=
    Fin.ext (by simpa [port0, port1] using h.2 v (port1 (two_le_D h)) (by simp [port1]))
  unfold ccw cw
  rw [← hr]
  exact w.G.rev_spec v _ (by rw [degree_eq_two h]; simp [port1])

/-- Clockwise is injective (a permutation of the nodes). -/
theorem cw_injective {w : GraphAgentInstance} (h : meaning.ok w) :
    Function.Injective (cw (two_le_D h)) :=
  Function.LeftInverse.injective (g := ccw (two_le_D h)) (ccw_cw h)

/-- Every node is periodic for clockwise. -/
theorem exists_period {w : GraphAgentInstance} (h : meaning.ok w) (v : Fin w.n) :
    ∃ p, 0 < p ∧ (cw (two_le_D h))^[p] v = v := by
  obtain ⟨a, b, hab, he⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun k : ℕ => (cw (two_le_D h))^[k] v)
  have key : ∀ a b, a < b → (cw (two_le_D h))^[a] v = (cw (two_le_D h))^[b] v →
      ∃ p, 0 < p ∧ (cw (two_le_D h))^[p] v = v := by
    intro a b hlt he
    refine ⟨b - a, by omega, ?_⟩
    apply (cw_injective h).iterate a
    rw [← Function.iterate_add_apply, show a + (b - a) = b by omega]
    exact he.symm
  rcases Nat.lt_or_gt_of_ne hab with hlt | hlt
  · exact key a b hlt he
  · exact key b a hlt he.symm

/-- **Following port `0` reaches every node** (connectivity). -/
theorem exists_iterate_cw {w : GraphAgentInstance} (h : meaning.ok w) (v u : Fin w.n) :
    ∃ j, (cw (two_le_D h))^[j] v = u := by
  let _ := w.hAdj
  obtain ⟨p, hp, hpv⟩ := exists_period h v
  have hreach : w.H.Reachable v u := h.1.1.preconnected v u
  rw [SimpleGraph.reachable_iff_reflTransGen] at hreach
  induction hreach with
  | refl => exact ⟨0, rfl⟩
  | tail _ hab ih =>
    obtain ⟨j, rfl⟩ := ih
    obtain ⟨q, hq, rfl⟩ := (w.compat _ _).1 hab
    rw [degree_eq_two h] at hq
    have hq01 : q = port0 (two_le_D h) ∨ q = port1 (two_le_D h) := by
      rcases q with ⟨_ | _ | q, hq'⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
      · simp at hq
    rcases hq01 with rfl | rfl
    · exact ⟨j + 1, Function.iterate_succ_apply' _ _ _⟩
    · refine ⟨j + p - 1, ?_⟩
      have hk : (cw (two_le_D h))^[j] v =
          cw (two_le_D h) ((cw (two_le_D h))^[j + p - 1] v) := by
        rw [← Function.iterate_succ_apply' (cw (two_le_D h)),
          show (j + p - 1).succ = j + p by omega, Function.iterate_add_apply, hpv]
      change _ = ccw (two_le_D h) _
      rw [hk, ccw_cw h]

/-- **Clockwise is one cycle through all `n` nodes**: the minimal period of every node is `n`. -/
theorem minimalPeriod_cw {w : GraphAgentInstance} (h : meaning.ok w) (v : Fin w.n) :
    Function.minimalPeriod (cw (two_le_D h)) v = w.n := by
  obtain ⟨p, hp, hpv⟩ := exists_period h v
  have hmem : v ∈ Function.periodicPts (cw (two_le_D h)) := ⟨p, hp, hpv⟩
  have hpos := Function.minimalPeriod_pos_of_mem_periodicPts hmem
  set m := Function.minimalPeriod (cw (two_le_D h)) v
  let f : Fin m → Fin w.n := fun i => (cw (two_le_D h))^[i.val] v
  have hinj : Function.Injective f := by
    intro i j hij
    exact Fin.ext (Function.iterate_injOn_Iio_minimalPeriod i.isLt j.isLt hij)
  have hsurj : Function.Surjective f := by
    intro u
    obtain ⟨j, hj⟩ := exists_iterate_cw h v u
    refine ⟨⟨j % m, Nat.mod_lt _ hpos⟩, ?_⟩
    simp only [f]
    rw [Function.iterate_mod_minimalPeriod_eq, hj]
  have h1 := Fintype.card_le_of_injective f hinj
  have h2 := Fintype.card_le_of_surjective f hsurj
  simp only [Fintype.card_fin] at h1 h2
  omega

/-- After `n` clockwise steps a robot is back at its node. -/
theorem iterate_cw_n {w : GraphAgentInstance} (h : meaning.ok w) (v : Fin w.n) :
    (cw (two_le_D h))^[w.n] v = v := by
  have := Function.iterate_minimalPeriod (f := cw (two_le_D h)) (x := v)
  rwa [minimalPeriod_cw h v] at this

/-- Every node is reached clockwise from `v` in fewer than `n` steps. -/
theorem exists_iterate_cw_lt {w : GraphAgentInstance} (h : meaning.ok w) (v u : Fin w.n) :
    ∃ i < w.n, (cw (two_le_D h))^[i] v = u := by
  obtain ⟨j, hj⟩ := exists_iterate_cw h v u
  have hpos : 0 < w.n := Fin.pos v
  refine ⟨j % w.n, Nat.mod_lt _ hpos, ?_⟩
  have e := Function.iterate_mod_minimalPeriod_eq (f := cw (two_le_D h)) (x := v) (n := j)
  rw [minimalPeriod_cw h v] at e
  exact e.trans hj

/-! ## The oriented `n`-ring (non-vacuity) -/

/-- The clockwise neighbour `v + 1 mod n`. -/
def succR {n : ℕ} (v : Fin n) : Fin n :=
  ⟨if v.val + 1 = n then 0 else v.val + 1, by have := v.isLt; split_ifs <;> omega⟩

/-- The counter-clockwise neighbour `v - 1 mod n`. -/
def predR {n : ℕ} (v : Fin n) : Fin n :=
  ⟨if v.val = 0 then n - 1 else v.val - 1, by have := v.isLt; split_ifs <;> omega⟩

/-- The value of the clockwise neighbour: `v + 1`, wrapping to `0` when `v + 1 = n` (holds by `rfl`). -/
theorem succR_val {n : ℕ} (v : Fin n) :
    (succR v).val = if v.val + 1 = n then 0 else v.val + 1 := rfl

/-- The value of the counter-clockwise neighbour: `v - 1`, wrapping to `n - 1` when `v = 0` (holds by `rfl`). -/
theorem predR_val {n : ℕ} (v : Fin n) :
    (predR v).val = if v.val = 0 then n - 1 else v.val - 1 := rfl

/-- `predR` undoes `succR`: `predR (succR v) = v` for every node `v` of `Fin n`. -/
theorem predR_succR {n : ℕ} (v : Fin n) : predR (succR v) = v := by
  have := v.isLt
  apply Fin.ext
  rw [predR_val, succR_val]
  split_ifs <;> first | omega | contradiction

/-- `succR` undoes `predR`: `succR (predR v) = v` for every node `v` of `Fin n`. -/
theorem succR_predR {n : ℕ} (v : Fin n) : succR (predR v) = v := by
  have := v.isLt
  apply Fin.ext
  rw [succR_val, predR_val]
  split_ifs <;> omega

/-- For `3 ≤ n`, the two neighbours of a node differ: `succR v ≠ predR v`. -/
theorem succR_ne_predR {n : ℕ} (hn : 3 ≤ n) (v : Fin n) : succR v ≠ predR v := by
  have := v.isLt
  intro he
  have := congrArg Fin.val he
  simp only [succR, predR] at this
  split_ifs at this <;> omega

/-- For `3 ≤ n`, the clockwise neighbour is not the node itself: `succR v ≠ v`. -/
theorem succR_ne_self {n : ℕ} (hn : 3 ≤ n) (v : Fin n) : succR v ≠ v := by
  have := v.isLt
  intro he
  have := congrArg Fin.val he
  simp only [succR] at this
  split_ifs at this <;> omega

/-- For `3 ≤ n`, the counter-clockwise neighbour is not the node itself: `predR v ≠ v`. -/
theorem predR_ne_self {n : ℕ} (hn : 3 ≤ n) (v : Fin n) : predR v ≠ v := by
  have := v.isLt
  intro he
  have := congrArg Fin.val he
  simp only [predR] at this
  split_ifs at this <;> omega

/-- The port of the other end: `0 ↦ 1`, `1 ↦ 0`. -/
def flip2 (p : Fin 2) : Fin 2 := if p.val = 0 then 1 else 0

/-- The oriented ports of the `n`-ring: port `0` clockwise, port `1` counter-clockwise. -/
def ringPorts (n : ℕ) (hn : 3 ≤ n) : PortGraph (Fin n) 2 where
  degree := fun _ => 2
  degree_le := fun _ => le_rfl
  nbr := fun v p => if p.val = 0 then succR v else predR v
  nbr_inj := by
    intro v p q _ _ hpq
    fin_cases p <;> fin_cases q <;> simp_all [succR_ne_predR hn, (succR_ne_predR hn v).symm]
  rev := fun _ p => flip2 p
  rev_valid := fun _ p _ => (flip2 p).isLt
  rev_spec := by
    intro v p _
    fin_cases p <;> simp [flip2, predR_succR, succR_predR]

/-- The `n`-ring as a simple graph. -/
def ringGraph (n : ℕ) (hn : 3 ≤ n) : SimpleGraph (Fin n) where
  Adj u v := succR u = v ∨ predR u = v
  symm := ⟨by
    intro u v huv
    rcases huv with rfl | rfl
    · exact Or.inr (predR_succR u)
    · exact Or.inl (succR_predR u)⟩
  loopless := ⟨by
    intro u hu
    rcases hu with hu | hu
    · exact succR_ne_self hn u hu
    · exact predR_ne_self hn u hu⟩

instance ringGraph_decRel (n : ℕ) (hn : 3 ≤ n) : DecidableRel (ringGraph n hn).Adj :=
  fun u v => inferInstanceAs (Decidable (succR u = v ∨ predR u = v))

/-- For `3 ≤ n`, two nodes `v`, `u` are adjacent in `ringGraph n hn` iff some port `p < degree v` of `ringPorts n hn` at `v` leads to `u`. This is the `compat` field of `orientedRingInstance`. -/
theorem ringPorts_compat (n : ℕ) (hn : 3 ≤ n) (v u : Fin n) :
    (ringGraph n hn).Adj v u ↔ ∃ p : Fin 2, p.val < (ringPorts n hn).degree v ∧
      (ringPorts n hn).nbr v p = u := by
  constructor
  · rintro (h | h)
    · exact ⟨0, by show (0:ℕ) < 2; omega, by simpa [ringPorts] using h⟩
    · exact ⟨1, by show (1:ℕ) < 2; omega, by simpa [ringPorts] using h⟩
  · rintro ⟨p, -, rfl⟩
    fin_cases p
    · exact Or.inl (by simp [ringPorts])
    · exact Or.inr (by simp [ringPorts])

/-- Every node of the `n`-ring is reached from the node `0`. -/
theorem ringGraph_reach0 (n : ℕ) (hn : 3 ≤ n) :
    ∀ k (hk : k < n), (ringGraph n hn).Reachable ⟨0, by omega⟩ ⟨k, hk⟩
  | 0, _ => SimpleGraph.Reachable.refl _
  | k + 1, hk =>
    (ringGraph_reach0 n hn k (by omega)).trans
      (SimpleGraph.Adj.reachable (Or.inl (Fin.ext (by simp only [succR_val]; split_ifs <;> omega))))

/-- **The oriented `n`-ring** (`3 ≤ n`), one robot. -/
def orientedRingInstance (n : ℕ) (hn : 3 ≤ n) : GraphAgentInstance where
  n := n
  D := 2
  G := ringPorts n hn
  H := ringGraph n hn
  hAdj := ringGraph_decRel n hn
  compat := ringPorts_compat n hn
  team := 1
  hteam := le_rfl
  start := fun _ => ⟨0, by omega⟩
  labels := fun _ => 0
  blackHole := ⟨0, by omega⟩
  goodCount := 1
  hgoodCount := le_rfl
  weights := fun _ => 0
  treasure := ⟨0, by omega⟩

theorem orientedRingInstance_isRing (n : ℕ) (hn : 3 ≤ n) :
    Topology.Ring.meaning.ok (orientedRingInstance n hn) := by
  refine ⟨(SimpleGraph.connected_iff _).2 ⟨fun u v => ?_, ⟨⟨0, by show 0 < n; omega⟩⟩⟩, fun v => ?_⟩
  · exact (ringGraph_reach0 n hn u.val u.isLt).symm.trans (ringGraph_reach0 n hn v.val v.isLt)
  · exact H_degree_eq (orientedRingInstance n hn) v

/-- **Non-vacuity**: the oriented `n`-ring satisfies the oriented reading. -/
theorem orientedRingInstance_ok (n : ℕ) (hn : 3 ≤ n) :
    meaning.ok (orientedRingInstance n hn) := by
  refine ⟨orientedRingInstance_isRing n hn, ?_⟩
  intro v p hp
  change (flip2 p).val = 1 - p.val
  fin_cases p <;> simp [flip2]

/-! ## Sanity: one node with its ports swapped -/

/-- Swap the two ports at the node `0`. -/
def swapAt0 {n : ℕ} (v : Fin n) (p : Fin 2) : Fin 2 := if v.val = 0 then flip2 p else p

theorem swapAt0_swapAt0 {n : ℕ} (v : Fin n) (p : Fin 2) : swapAt0 v (swapAt0 v p) = p := by
  unfold swapAt0
  split_ifs <;> fin_cases p <;> rfl

/-- The ports of the `n`-ring with ports `0` and `1` swapped at the node `0`. -/
def swappedRingPorts (n : ℕ) (hn : 3 ≤ n) : PortGraph (Fin n) 2 where
  degree := fun _ => 2
  degree_le := fun _ => le_rfl
  nbr := fun v p => (ringPorts n hn).nbr v (swapAt0 v p)
  nbr_inj := by
    intro v p q _ _ hpq
    refine (ringPorts n hn).nbr_inj v _ _ (swapAt0 v p).isLt (swapAt0 v q).isLt ?_
    intro he
    apply hpq
    rw [← swapAt0_swapAt0 v p, he, swapAt0_swapAt0]
  rev := fun v p => swapAt0 ((ringPorts n hn).nbr v (swapAt0 v p))
    ((ringPorts n hn).rev v (swapAt0 v p))
  rev_valid := fun _ _ _ => Fin.isLt _
  rev_spec := by
    intro v p _
    simp only [swapAt0_swapAt0]
    exact (ringPorts n hn).rev_spec v _ (swapAt0 v p).isLt

theorem swappedRingPorts_compat (n : ℕ) (hn : 3 ≤ n) (v u : Fin n) :
    (ringGraph n hn).Adj v u ↔ ∃ p : Fin 2, p.val < (swappedRingPorts n hn).degree v ∧
      (swappedRingPorts n hn).nbr v p = u := by
  rw [ringPorts_compat]
  constructor
  · rintro ⟨p, -, rfl⟩
    exact ⟨swapAt0 v p, (swapAt0 v p).isLt, by simp [swappedRingPorts, swapAt0_swapAt0]⟩
  · rintro ⟨p, -, rfl⟩
    exact ⟨swapAt0 v p, (swapAt0 v p).isLt, rfl⟩

/-- The `n`-ring with ports swapped at the node `0`. -/
def swappedRingInstance (n : ℕ) (hn : 3 ≤ n) : GraphAgentInstance :=
  { orientedRingInstance n hn with
    G := swappedRingPorts n hn
    compat := swappedRingPorts_compat n hn }

/-- **Sanity**: it is a ring ... -/
theorem swappedRingInstance_ring (n : ℕ) (hn : 3 ≤ n) :
    Topology.Ring.meaning.ok (swappedRingInstance n hn) :=
  orientedRingInstance_isRing n hn

/-- ... **but not an oriented one**: port `0` of the node `0` enters its neighbour `n - 1`
through port `0`. -/
theorem swappedRingInstance_not_oriented (n : ℕ) (hn : 3 ≤ n) :
    ¬ OrientedPorts (swappedRingInstance n hn) := by
  intro h
  have h0 := h (⟨0, by omega⟩ : Fin n) (0 : Fin 2) (by show (0:ℕ) < 2; omega)
  change ((swappedRingPorts n hn).rev ⟨0, by omega⟩ 0).val = 1 - 0 at h0
  have hn1 : ¬ (n - 1 = 0) := by omega
  simp [swappedRingPorts, ringPorts, swapAt0, flip2, predR, hn1] at h0

theorem not_meaning_ok_swapped (n : ℕ) (hn : 3 ≤ n) :
    ¬ meaning.ok (swappedRingInstance n hn) :=
  fun h => swappedRingInstance_not_oriented n hn h.2

/-! ## Known `L` -/

/-- The covered instances of an algorithm family read at the instance quantity `q`. -/
def KnownCovers (M : Model) (q : M.World → ℕ) (P : M.World → Prop) (a : Bound M.World) (C : ℕ)
    (alg : ℕ → M.Algo) (w : M.World) : Prop :=
  Covers M a C (alg (q w)) w ∧ P w

/-- The time bound of an algorithm family on a class (as `TimeHoldsOn`). -/
def TimeHoldsKnown (M : Model) (q : M.World → ℕ) (S : M.World → Prop) (t : Bound M.World)
    (alg : ℕ → M.Algo) : Prop :=
  match t with
  | .finite => True
  | t => t.holdsOn S (fun w => M.time (alg (q w)) w) ∧ ∀ w : M.World, S w → M.timeBounded (alg (q w)) w

/-- **A claim with the quantity `q` known to the robots** ([Das2025SilentRing] p. 3, "L is known
to all the robots"): an algorithm for each value `L = q w` (the robots may use `L`), but one team
constant `C` and one `O`-constant per measure for all `L`; the class has a covered instance; on
every covered instance the measures meet their bounds and the goal is met. -/
def ClaimTKnown (M : Model) (q : M.World → ℕ) (P : M.World → Prop) (a c b t : Bound M.World) :
    Prop :=
  ∃ alg : ℕ → M.Algo, ∃ C : ℕ,
    (∃ w, KnownCovers M q P a C alg w) ∧
    c.holdsOn (KnownCovers M q P a C alg) (fun w => M.coloursAt (alg (q w)) w) ∧
    b.holdsOn (KnownCovers M q P a C alg) (fun w => M.bits (alg (q w)) w) ∧
    TimeHoldsKnown M q (KnownCovers M q P a C alg) t alg ∧
    ∀ w, KnownCovers M q P a C alg w → M.Solves (alg (q w)) w

/-- **Knowing `L` only helps**: a claim on the class is a claim with `L` known (the constant
family). -/
theorem claimTKnown_of_claimTOn {M : Model} {P : M.World → Prop} {a c b t : Bound M.World}
    (q : M.World → ℕ) (h : ClaimTOn M P a c b t) : ClaimTKnown M q P a c b t := by
  obtain ⟨alg, C, hw, hc, hb, ht, hs⟩ := h
  refine ⟨fun _ => alg, C, hw, hc, hb, ?_, hs⟩
  cases t <;> exact ht

end MobilityMatters.Assemble.GraphAgents.OrientedRing
