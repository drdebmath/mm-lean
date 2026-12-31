module

public import MobilityMatters.Formalization.Bound.Rendezvous.Anonymous
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Nat.Size
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Prod

@[expose] public section

/-!
# Rendezvous of anonymous agents: `Ω(log n)` memory bits from nonsymmetric starts (hub task #6710)

The lower-bound row of [Czyzowicz2012Forget] at the reviewed model `model_anonymous_nonsym`: two
anonymous silent agents, synchronous rounds, every start delay, every port-labelled graph, and
nonsymmetric start nodes.  `NeedsOmega` asks, for every algorithm that solves all admitted
instances, for a constant `c > 0` and admitted instances of unbounded size `n` with
`log₂ n ≤ c · bits + c`.  Here `bits` is `⌈log₂ |used|⌉` plus the largest register size, where `used`
is the set of the triples (state, data, entry port) that occur in the delayed runs on that instance.

**The proof** (not the source's: the source argues on rings).  The instance `markedCube` is the
hypercube with `2^d` nodes, port `p` flipping bit `p`, and one pendant node (the mark) at a node `z`.
The agents start at the nodes `0` and `1`, both in round `0`.

1. Away from `z` every node looks the same, so both agents have the same memory content in every
   round and their nodes differ by the bit `0` (`conf_eq`): they do not meet before one is at `z`.
2. Crossing a port is a translation of order two.  If a memory content repeats before round `K`,
   the walk is periodic and visits only the nodes of its first `2K` rounds (`offsets_recur`).
3. For `4K < 2^d` some `z` is avoided by both agents in the first `2K` rounds (`exists_unvisited`).
   With this `z`, a repetition before round `K` would keep the agents apart for ever.  So the first
   `K = 2^(d-3)` memory contents are distinct, and the memory has at least `d - 3` bits
   (`le_bits`).
4. The starts are not symmetric: one port sequence leads from `0` to `z` and from `1` to another
   node, and `z` has one more port (`markedCube_nonsym`).

| source | Lean | status |
|---|---|---|
| [Czyzowicz2012Forget] abstract p.165, sect. 1.1 p.166, Theorem 2 p.173: `Ω(log n)` bits are necessary for rendezvous from nonsymmetric starts | `obligation_lb_Czyzowicz2012Forget_anonymous_0_at_model` | PROVED |
| Theorem 2, p.173: the bound holds already for rings with at most `n` nodes | — | NOT FORMALISED (the witnesses here are hypercubes with a pendant node) |
| abstract, p.165: the bound holds even for simultaneous start | — | NOT FORMALISED as a statement (ruling Q2 of #105: no delay-0 model) |

**Declared deviations.**
* The row bounds the algorithms that solve every admitted instance under **every** delay.  The run
  used in the proof has delay `0`, but the row does not say so.
* The source bounds agents that solve rendezvous for at most `n` nodes, for each `n` separately; the
  row bounds one algorithm that solves the instances of all sizes, on instances of unbounded size.
* The witnesses have degree `log₂ n + O(1)`, and the agents know the degree bound `D` of the instance
  (`D = d + 1`).  The class of rings is not in the row.
* The entry port is counted in the memory (engine finding E6); the bound is for this count.
* **Non-vacuity is not proved here.**  That some algorithm solves every admitted instance is the
  upper row of the source (hub task #6709).  Nothing in this file shows that there is none; the
  obstruction of `model_anonymous` (`Rows/Anonymous.lean`) uses a symmetric start, which this
  model excludes.  `AnonymousMemoryTight.lower_half_nonvacuous` (`Rows/AnonymousMemoryTight.lean`,
  hub task #6711) proves it; this file does not import that one.
-/

namespace MobilityMatters.Survey.Rendezvous.Rows.AnonymousMemoryLower

open MobilityMatters.Formalization
open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.Rendezvous.Models
open MobilityMatters.Survey.Rendezvous.FeasibleStarts

/-! ## The hypercube with a pendant node -/

/-- Flipping a bit below `d` keeps a number below `2 ^ d`. -/
theorem flip_lt {d v q : ℕ} (hv : v < 2 ^ d) (hq : q < d) : v ^^^ 2 ^ q < 2 ^ d :=
  Nat.xor_lt_two_pow hv (Nat.pow_lt_pow_right (by decide) hq)

/-- Flipping the same bits twice changes nothing. -/
theorem flip_flip (a b : ℕ) : a ^^^ b ^^^ b = a := by
  rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]

/-- Two flips commute. -/
theorem flip_right_comm (a b c : ℕ) : a ^^^ b ^^^ c = a ^^^ c ^^^ b := by
  rw [Nat.xor_assoc, Nat.xor_comm b c, Nat.xor_assoc]

/-- Flipping bits is injective in the bits flipped. -/
theorem flip_inj {a b c : ℕ} (h : a ^^^ b = a ^^^ c) : b = c := by
  have h' := congrArg (fun x => a ^^^ x) h
  simpa only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] using h'

/-- **The marked cube**: the nodes below `2 ^ d` form the hypercube, port `p < d` flips bit `p`; the
node `2 ^ d` is a pendant node attached to `z`, whose port `d` leads to it. -/
def cubePorts (d z : ℕ) (hz : z < 2 ^ d) : PortGraph (Fin (2 ^ d + 1)) (d + 1) where
  degree := fun v => if v.val = 2 ^ d then 1 else if v.val = z then d + 1 else d
  degree_le := fun v => by split_ifs <;> omega
  nbr := fun v p =>
    if hv : v.val = 2 ^ d then ⟨z, by omega⟩
    else if hp : p.val = d then ⟨2 ^ d, by omega⟩
    else ⟨v.val ^^^ 2 ^ p.val,
      Nat.lt_succ_of_lt (flip_lt (by have := v.isLt; omega) (by have := p.isLt; omega))⟩
  nbr_inj := by
    intro v p q hp hq hpq h
    have hpq' : p.val ≠ q.val := fun h => hpq (Fin.ext h)
    have hpl := p.isLt
    have hql := q.isLt
    have hvl := v.isLt
    by_cases hv : v.val = 2 ^ d
    · simp only [hv, ↓reduceIte] at hp hq
      omega
    · have hv' : v.val < 2 ^ d := by omega
      by_cases h1 : p.val = d
      · have h2 : q.val ≠ d := by omega
        have := flip_lt hv' (show q.val < d by omega)
        simp only [hv, h1, h2, ↓reduceDIte, Fin.mk.injEq] at h
        omega
      · by_cases h2 : q.val = d
        · have := flip_lt hv' (show p.val < d by omega)
          simp only [hv, h1, h2, ↓reduceDIte, Fin.mk.injEq] at h
          omega
        · simp only [hv, h1, h2, ↓reduceDIte, Fin.mk.injEq] at h
          exact hpq' (Nat.pow_right_injective (le_refl 2) (flip_inj h))
  rev := fun v p =>
    if v.val = 2 ^ d then ⟨d, by omega⟩ else if p.val = d then ⟨0, by omega⟩ else p
  rev_valid := by
    intro v p hp
    have hpl := p.isLt
    have hvl := v.isLt
    by_cases hv : v.val = 2 ^ d
    · have hz' : z ≠ 2 ^ d := by omega
      simp only [hv, hz', ↓reduceDIte, ↓reduceIte]
      omega
    · by_cases h1 : p.val = d
      · simp only [hv, h1, ↓reduceDIte, ↓reduceIte]
        omega
      · have := flip_lt (show v.val < 2 ^ d by omega) (show p.val < d by omega)
        have h3 : v.val ^^^ 2 ^ p.val ≠ 2 ^ d := by omega
        simp only [hv, h1, h3, ↓reduceDIte, ↓reduceIte]
        split_ifs <;> omega
  rev_spec := by
    intro v p hp
    have hpl := p.isLt
    have hvl := v.isLt
    apply Fin.ext
    by_cases hv : v.val = 2 ^ d
    · have hz' : z ≠ 2 ^ d := by omega
      simp only [hv, hz', ↓reduceDIte, ↓reduceIte]
    · by_cases h1 : p.val = d
      · have hvz : v.val = z := by
          by_contra hne
          simp only [hv, hne, ↓reduceIte] at hp
          omega
        simp only [hv, h1, ↓reduceDIte]
        exact hvz.symm
      · have := flip_lt (show v.val < 2 ^ d by omega) (show p.val < d by omega)
        have h3 : v.val ^^^ 2 ^ p.val ≠ 2 ^ d := by omega
        simp only [hv, h1, h3, ↓reduceDIte, ↓reduceIte]
        exact flip_flip _ _

section Cube

variable {d z : ℕ} {hz : z < 2 ^ d}

/-- The degree of a cube node other than `z` is `d`. -/
theorem degree_plain {v : Fin (2 ^ d + 1)} (hv : v.val < 2 ^ d) (hvz : v.val ≠ z) :
    (cubePorts d z hz).degree v = d := by
  have h : v.val ≠ 2 ^ d := by omega
  simp only [cubePorts, h, hvz, ↓reduceIte]

/-- The degree of `z` is `d + 1`. -/
theorem degree_mark {v : Fin (2 ^ d + 1)} (hvz : v.val = z) :
    (cubePorts d z hz).degree v = d + 1 := by
  have h : z ≠ 2 ^ d := by omega
  simp only [cubePorts, hvz, h, ↓reduceIte]

/-- A cube node has all the ports below `d`. -/
theorem lt_degree {v : Fin (2 ^ d + 1)} (hv : v.val < 2 ^ d) {q : ℕ} (hq : q < d) :
    q < (cubePorts d z hz).degree v := by
  by_cases hvz : v.val = z
  · rw [degree_mark hvz]; omega
  · rwa [degree_plain hv hvz]

/-- The port `q < d` of a cube node flips the bit `q`. -/
theorem nbr_val {v : Fin (2 ^ d + 1)} (hv : v.val < 2 ^ d) {q : Fin (d + 1)} (hq : q.val < d) :
    ((cubePorts d z hz).nbr v q).val = v.val ^^^ 2 ^ q.val := by
  have h : v.val ≠ 2 ^ d := by omega
  have h' : q.val ≠ d := by omega
  simp only [cubePorts, h, h', ↓reduceDIte]

/-- At a cube node other than `z` every arrival port is the port itself. -/
theorem arrival_plain {v : Fin (2 ^ d + 1)} (hv : v.val < 2 ^ d) (hvz : v.val ≠ z)
    (q : Fin (d + 1)) :
    (if q.val < (cubePorts d z hz).degree v then (cubePorts d z hz).rev v q else q) = q := by
  rw [degree_plain hv hvz]
  split_ifs with hq
  · have h : v.val ≠ 2 ^ d := by omega
    have h' : q.val ≠ d := by omega
    simp only [cubePorts, h, h', ↓reduceIte]
  · rfl

/-- Leaving a cube node other than `z` by the port `q` flips the bit `q`, if the port exists. -/
theorem move_plain {v : Fin (2 ^ d + 1)} (hv : v.val < 2 ^ d) (hvz : v.val ≠ z)
    (q : Fin (d + 1)) :
    (if q.val < (cubePorts d z hz).degree v then (cubePorts d z hz).nbr v q else v).val =
      v.val ^^^ (if q.val < d then 2 ^ q.val else 0) := by
  rw [degree_plain hv hvz]
  split_ifs with hq
  · exact nbr_val hv hq
  · exact (Nat.xor_zero _).symm

/-- Every translation of the cube is a port sequence, the same from every cube node. -/
theorem exists_word (k : ℕ) (hk : k ≤ d) : ∀ y < 2 ^ k, ∃ α : List ℕ,
    ∀ v : Fin (2 ^ d + 1), v.val < 2 ^ d →
      (portWalk (cubePorts d z hz) v α).val = v.val ^^^ y := by
  induction k with
  | zero =>
    intro y hy
    refine ⟨[], fun v _ => ?_⟩
    have : y = 0 := by simpa using hy
    rw [this, Nat.xor_zero]
    rfl
  | succ k ih =>
    intro y hy
    by_cases hyk : y < 2 ^ k
    · exact ih (by omega) y hyk
    · have hlt : y ^^^ 2 ^ k < 2 ^ k := by
        apply Nat.lt_pow_two_of_testBit
        intro i hi
        rw [Nat.testBit_xor]
        rcases Nat.eq_or_lt_of_le hi with rfl | hi
        · have h1 : y / 2 ^ k = 1 := by
            apply Nat.div_eq_of_lt_le
            · omega
            · rw [pow_succ] at hy; omega
          have h2 : y.testBit k = true := by
            rw [Nat.testBit_eq_decide_div_mod_eq, h1]; rfl
          rw [h2, Nat.testBit_two_pow_self]; rfl
        · have h1 : y.testBit i = false :=
            Nat.testBit_lt_two_pow (lt_of_lt_of_le hy (Nat.pow_le_pow_right (by decide) hi))
          rw [h1, Nat.testBit_two_pow_of_ne (by omega)]; rfl
      obtain ⟨α, hα⟩ := ih (by omega) _ hlt
      refine ⟨k :: α, fun v hv => ?_⟩
      have hstep : (portStep (cubePorts d z hz) v k).val = v.val ^^^ 2 ^ k := by
        have hd : k < (cubePorts d z hz).degree v := lt_degree hv (by omega)
        simp only [portStep, hd, ↓reduceDIte]
        exact nbr_val hv (show k < d by omega)
      show (portWalk _ (portStep _ v k) α).val = _
      rw [hα _ (by rw [hstep]; exact flip_lt hv (by omega)), hstep, Nat.xor_comm y, Nat.xor_assoc,
        ← Nat.xor_assoc (2 ^ k), Nat.xor_self, Nat.zero_xor]

/-- The underlying graph of the marked cube. -/
def cubeGraph (d z : ℕ) (hz : z < 2 ^ d) : SimpleGraph (Fin (2 ^ d + 1)) :=
  SimpleGraph.fromRel fun v w =>
    ∃ p : Fin (d + 1), p.val < (cubePorts d z hz).degree v ∧ (cubePorts d z hz).nbr v p = w

/-- No port leads back to its own node. -/
theorem nbr_ne (v : Fin (2 ^ d + 1)) (p : Fin (d + 1)) : (cubePorts d z hz).nbr v p ≠ v := by
  intro h
  have h := congrArg Fin.val h
  have hpl := p.isLt
  by_cases hv : v.val = 2 ^ d
  · simp only [cubePorts, hv, ↓reduceDIte] at h
    omega
  · by_cases h1 : p.val = d
    · simp only [cubePorts, hv, h1, ↓reduceDIte] at h
      omega
    · simp only [cubePorts, hv, h1, ↓reduceDIte] at h
      have h0 : 2 ^ p.val = 0 := flip_inj (h.trans (Nat.xor_zero _).symm)
      exact absurd h0 (by positivity)

/-- Adjacency in the marked cube is given by the ports. -/
theorem cubeGraph_adj (v w : Fin (2 ^ d + 1)) : (cubeGraph d z hz).Adj v w ↔
    ∃ p : Fin (d + 1), p.val < (cubePorts d z hz).degree v ∧ (cubePorts d z hz).nbr v p = w := by
  rw [cubeGraph, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨-, h | ⟨p, hp, rfl⟩⟩
    · exact h
    · exact ⟨_, (cubePorts d z hz).rev_valid w p hp, (cubePorts d z hz).rev_spec w p hp⟩
  · rintro ⟨p, hp, rfl⟩
    exact ⟨(nbr_ne v p).symm, Or.inl ⟨p, hp, rfl⟩⟩

/-- A port sequence leads to a reachable node. -/
theorem reachable_walk (α : List ℕ) : ∀ v : Fin (2 ^ d + 1),
    (cubeGraph d z hz).Reachable v (portWalk (cubePorts d z hz) v α) := by
  induction α with
  | nil => exact fun v => SimpleGraph.Reachable.refl v
  | cons p α ih =>
    intro v
    refine SimpleGraph.Reachable.trans ?_ (ih _)
    unfold portStep
    split_ifs with h
    · exact ((cubeGraph_adj v _).2 ⟨_, h, rfl⟩).reachable
    · exact SimpleGraph.Reachable.refl v

/-- The marked cube is connected. -/
theorem cube_connected : (cubeGraph d z hz).Connected := by
  have hpos : 0 < 2 ^ d := by positivity
  have hcube : ∀ v : Fin (2 ^ d + 1), v.val < 2 ^ d →
      (cubeGraph d z hz).Reachable ⟨0, by omega⟩ v := by
    intro v hv
    obtain ⟨α, hα⟩ := exists_word (hz := hz) d le_rfl v.val hv
    have h := reachable_walk (hz := hz) α ⟨0, by omega⟩
    have he : portWalk (cubePorts d z hz) ⟨0, by omega⟩ α = v :=
      Fin.ext ((hα ⟨0, by omega⟩ hpos).trans (Nat.zero_xor _))
    rwa [he] at h
  have hall : ∀ v : Fin (2 ^ d + 1), (cubeGraph d z hz).Reachable ⟨0, by omega⟩ v := by
    intro v
    by_cases hv : v.val < 2 ^ d
    · exact hcube v hv
    · refine (hcube ⟨z, by omega⟩ hz).trans (SimpleGraph.Adj.reachable ?_)
      rw [cubeGraph_adj]
      refine ⟨⟨d, by omega⟩, ?_, Fin.ext ?_⟩
      · rw [degree_mark (v := ⟨z, by omega⟩) rfl]; exact Nat.lt_succ_self d
      · have h : z ≠ 2 ^ d := by omega
        have hvl := v.isLt
        simp only [cubePorts, h, ↓reduceDIte]
        omega
  exact (SimpleGraph.connected_iff _).2 ⟨fun u v => (hall u).symm.trans (hall v), ⟨⟨0, by omega⟩⟩⟩

end Cube

/-- The bit by which the start of agent `i` differs from node `0`. -/
def side (i : ℕ) : ℕ := if i = 0 then 0 else 1

/-- `side` is at most one. -/
theorem side_le (i : ℕ) : side i ≤ 1 := by unfold side; split_ifs <;> omega

/-- **The instance**: the marked cube, agent `0` at node `0` and the other agents at node `1`. -/
noncomputable def markedCube (d z : ℕ) (hz : z < 2 ^ d) (k : ℕ) (hk : 1 ≤ k) :
    GraphAgentInstance where
  n := 2 ^ d + 1
  D := d + 1
  G := cubePorts d z hz
  H := cubeGraph d z hz
  hAdj := Classical.decRel _
  compat := cubeGraph_adj
  team := k
  hteam := hk
  start := fun i => ⟨side i.val, by
    have := side_le i.val
    have : 0 < 2 ^ d := by positivity
    omega⟩
  labels := fun i => i.val
  blackHole := ⟨0, by omega⟩
  goodCount := k
  hgoodCount := le_refl k
  weights := fun _ => 0
  treasure := ⟨0, by omega⟩

/-- The marked cube is a well-formed instance of the variant. -/
theorem markedCube_ok (d z : ℕ) (hz : z < 2 ^ d) (k : ℕ) (hk : 1 ≤ k) :
    parts_anonymous.instanceOk axes_anonymous (markedCube d z hz k hk) :=
  ⟨hk, trivial, fun i => i.isLt, ⟨hk, le_refl k, fun _ => rfl⟩,
    trivial, cube_connected, fun _ => cube_connected,
    fun _ _ _ huv => huv.symm, hk, (inferInstance : Finite (Fin (2 ^ d + 1))), rfl,
    LabelSpaceOk.of_zero _ _ rfl⟩

/-- **The starts of the marked cube are not symmetric.** -/
theorem markedCube_nonsym (d z : ℕ) (hd : 1 ≤ d) (hz : z < 2 ^ d) (k : ℕ) (hk : 1 ≤ k) :
    ¬ SymmetricStarts (markedCube d z hz k hk) := by
  rintro ⟨h2, h⟩
  have hone : 1 < 2 ^ d := Nat.one_lt_two_pow (by omega)
  obtain ⟨α, hα⟩ := exists_word (hz := hz) d le_rfl z hz
  have h' : EqualViews (cubePorts d z hz) ⟨0, by omega⟩ ⟨1, by omega⟩ := h
  have hdeg := (h'.walk α).degree_eq
  have h0 := hα ⟨0, by omega⟩ (by show 0 < 2 ^ d; omega)
  have h1 := hα ⟨1, by omega⟩ hone
  rw [degree_mark (h0.trans (Nat.zero_xor z)), degree_plain] at hdeg
  · omega
  · rw [h1]; exact Nat.xor_lt_two_pow hone hz
  · rw [h1]
    intro he
    have : (1 : ℕ) = 0 := by
      apply flip_inj (a := z)
      rw [Nat.xor_comm z 1, Nat.xor_zero]; exact he
    omega

/-! ## Walks driven by a deterministic memory -/

section Offsets

variable {S : Type*} (F : S → S) (g : S → ℕ) (σ : ℕ → S) (x : ℕ → ℕ)

/-- **A repeated memory content confines the walk.**  If the memory `σ` evolves by `F`, the position
`x` is translated by `g (σ t)` in round `t`, and `σ a = σ b` with `a < b`, then every position is one
of the first `2 b` positions: two periods translate by the same amount twice, that is, not at all. -/
theorem offsets_recur (hσ : ∀ t, σ (t + 1) = F (σ t)) (hx : ∀ t, x (t + 1) = x t ^^^ g (σ t))
    {a b : ℕ} (hab : a < b) (h : σ a = σ b) (t : ℕ) : ∃ s < 2 * b, x t = x s := by
  have hper : ∀ i, σ (a + i) = σ (b + i) := by
    intro i
    induction i with
    | zero => exact h
    | succ i ih => rw [← Nat.add_assoc, ← Nat.add_assoc, hσ, hσ, ih]
  have hshift : ∀ i, x (b + i) = x (a + i) ^^^ (x a ^^^ x b) := by
    intro i
    induction i with
    | zero => rw [Nat.add_zero, Nat.add_zero, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
    | succ i ih =>
      rw [← Nat.add_assoc, ← Nat.add_assoc, hx, hx, ih, hper i, flip_right_comm]
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    by_cases ht : t < 2 * b
    · exact ⟨t, ht, rfl⟩
    · obtain ⟨s, hs, hxs⟩ := ih (t - 2 * (b - a)) (by omega)
      refine ⟨s, hs, ?_⟩
      have h1 := hshift (t - b)
      have h2 := hshift (t - b - (b - a))
      rw [show b + (t - b) = t by omega] at h1
      rw [show b + (t - b - (b - a)) = a + (t - b) by omega,
        show a + (t - b - (b - a)) = t - 2 * (b - a) by omega] at h2
      rw [h1, h2, flip_flip, hxs]

end Offsets

/-- **An unvisited node**: two walks of `m` rounds miss a node of the cube when `2 m < 2 ^ d`. -/
theorem exists_unvisited {d m : ℕ} (hm : 2 * m < 2 ^ d) (x y : ℕ → ℕ) :
    ∃ z < 2 ^ d, ∀ t < m, x t ≠ z ∧ y t ≠ z := by
  classical
  by_contra hcon
  push Not at hcon
  have hsub : Finset.range (2 ^ d) ⊆
      (Finset.range m).image x ∪ (Finset.range m).image y := by
    intro z hz
    obtain ⟨t, ht, h⟩ := hcon z (Finset.mem_range.1 hz)
    rw [Finset.mem_union, Finset.mem_image, Finset.mem_image]
    by_cases hxz : x t = z
    · exact Or.inl ⟨t, Finset.mem_range.2 ht, hxz⟩
    · exact Or.inr ⟨t, Finset.mem_range.2 ht, h hxz⟩
  have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have h2 := Finset.card_image_le (s := Finset.range m) (f := x)
  have h3 := Finset.card_image_le (s := Finset.range m) (f := y)
  rw [Finset.card_range] at h1 h2 h3
  omega

/-! ## The run away from the mark -/

section Run

variable (p : GraphAgentProgram) (d : ℕ)

/-- What an agent alone at a cube node other than `z` sees when its light is `m` (the lights of
the others are left out: the agents are silent). -/
def plainSnap (m : p.Mem (d + 1)) :
    AgentSnap (Fin p.agents) (p.Mem (d + 1)) (Fin (d + 1)) ℕ ℕ where
  entry := m.mem.entry
  degree := d
  arrival := fun q => q
  own := m
  others := fun _ => none
  board := 0
  extra := 1

/-- One round of the memory (state and light) away from the mark. -/
def memStep (s : Fin p.states × p.Mem (d + 1)) : Fin p.states × p.Mem (d + 1) :=
  ((p.computeFixed (d + 1) s.1 (plainSnap p d s.2)).1,
    (p.computeFixed (d + 1) s.1 (plainSnap p d s.2)).2.1)

/-- The bits an action flips at a cube node other than `z`. -/
def actFlip : AgentAct (Fin (d + 1)) → ℕ
  | .stay => 0
  | .leave q => if q.val < d then 2 ^ q.val else 0
  | .terminate => 0

/-- The bits of the node flipped in one round away from the mark. -/
def memFlip (s : Fin p.states × p.Mem (d + 1)) : ℕ :=
  actFlip d (p.computeFixed (d + 1) s.1 (plainSnap p d s.2)).2.2

/-- The memory (state and light) in round `t` away from the mark; the agents have no label. -/
def memAt : ℕ → Fin p.states × p.Mem (d + 1)
  | 0 => (p.init, ⟨(p.initLight (d + 1)).mem, none, (p.initLight (d + 1)).reg⟩)
  | t + 1 => memStep p d (memAt t)

/-- The bits of the node flipped since the start, in round `t` away from the mark. -/
def offAt : ℕ → ℕ
  | 0 => 0
  | t + 1 => offAt t ^^^ memFlip p d (memAt p d t)

/-- The agents never get a label. -/
theorem memAt_label (t : ℕ) : (memAt p d t).2.label = none := by
  induction t with
  | zero => rfl
  | succ t ih => exact ih

/-- An action flips bits below `d` only. -/
theorem actFlip_lt (a : AgentAct (Fin (d + 1))) : actFlip d a < 2 ^ d := by
  have hpos : 0 < 2 ^ d := by positivity
  cases a with
  | stay => exact hpos
  | terminate => exact hpos
  | leave q =>
    show (if q.val < d then 2 ^ q.val else 0) < 2 ^ d
    split_ifs with h
    · exact Nat.pow_lt_pow_right (by decide) h
    · exact hpos

/-- The offsets stay in the cube. -/
theorem offAt_lt (t : ℕ) : offAt p d t < 2 ^ d := by
  induction t with
  | zero => exact Nat.two_pow_pos d
  | succ t ih => exact Nat.xor_lt_two_pow ih (actFlip_lt d _)

variable {p} {d} {z : ℕ} {hz : z < 2 ^ d} {k : ℕ} {hk : 1 ≤ k}

/-- The environment of every round: empty whiteboards. -/
def env0 : (graphAgentSystem (markedCube d z hz k hk) p).Adv := ⟨fun _ => 0, ()⟩

/-- The configurations of the run in which all agents start in round `0`. -/
noncomputable def syncConf (h : p.agents = (markedCube d z hz k hk).team) :
    ℕ → MobilityMatters.Common.Configuration (graphAgentSystem (markedCube d z hz k hk) p)
      p.stateType
  | 0 => parts_anonymous.initialConf (markedCube d z hz k hk) p h
  | t + 1 => MobilityMatters.Common.step _ (p.toAlgorithm (markedCube d z hz k hk)) Set.univ
      env0 (syncConf h t)

/-- The run in which all agents start in round `0`. -/
noncomputable def syncExec (h : p.agents = (markedCube d z hz k hk).team) :
    MobilityMatters.Common.Execution (graphAgentSystem (markedCube d z hz k hk) p)
      (p.toAlgorithm (markedCube d z hz k hk)) where
  conf := syncConf h
  sched := fun _ => Set.univ
  adv := fun _ => env0
  step_eq := fun _ => rfl

/-- The configuration `c` has every agent `i` at the node `x` with the bits `side i` flipped, with
the state and the light `s`. -/
def Parallel (c : MobilityMatters.Common.Configuration
    (graphAgentSystem (markedCube d z hz k hk) p) p.stateType)
    (x : ℕ) (s : Fin p.states × p.Mem (d + 1)) : Prop :=
  ∀ i : Fin p.agents, Fin.val (n := 2 ^ d + 1) (c i).1.1 = x ^^^ side i.val ∧
    (c i).1.2 = s.2 ∧ (c i).2 = s.1

/-- With two agents, parallel agents stand on distinct nodes. -/
theorem Parallel.ne {c : MobilityMatters.Common.Configuration
    (graphAgentSystem (markedCube d z hz k hk) p) p.stateType}
    {x : ℕ} {s : Fin p.states × p.Mem (d + 1)} (hc : Parallel c x s) (h2 : p.agents = 2)
    {i j : Fin p.agents} (hij : i ≠ j) : (c i).1.1 ≠ (c j).1.1 := by
  intro h
  have h' : x ^^^ side i.val = x ^^^ side j.val :=
    (hc i).1.symm.trans ((congrArg (fun v : Fin (2 ^ d + 1) => v.val) h).trans (hc j).1)
  have h'' := flip_inj h'
  have hi := i.isLt
  have hj := j.isLt
  have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
  unfold side at h''
  split_ifs at h'' <;> omega

/-- Away from the mark an agent sees `plainSnap`. -/
theorem look_plain {c : MobilityMatters.Common.Configuration
    (graphAgentSystem (markedCube d z hz k hk) p) p.stateType}
    {x : ℕ} {s : Fin p.states × p.Mem (d + 1)} (hc : Parallel c x s) (h2 : p.agents = 2)
    (i : Fin p.agents) (hx : x ^^^ side i.val < 2 ^ d) (hxz : x ^^^ side i.val ≠ z) :
    forgetOthers ((graphAgentSystem (markedCube d z hz k hk) p).look env0 (fun a => (c a).1) i) =
      plainSnap p d s.2 := by
  classical
  obtain ⟨hpos, hl, -⟩ := hc i
  have hcard : (Finset.univ.filter fun a => (c a).1.1 = (c i).1.1).card = 1 := by
    rw [Finset.card_eq_one]
    refine ⟨i, ?_⟩
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun ha => by_contra fun hai => hc.ne h2 hai ha, fun h => h ▸ rfl⟩
  unfold forgetOthers plainSnap
  congr 1
  · exact congrArg (fun l => l.mem.entry) hl
  · exact degree_plain (hz := hz) (hpos ▸ hx) (hpos ▸ hxz)
  · funext q
    exact arrival_plain (hz := hz) (hpos ▸ hx) (hpos ▸ hxz) q
  · refine Eq.trans ?_ hcard
    simp only [graphAgentSystem, labelledAgentSystem]
    congr

/-- A silent program computes the same from a view with the others forgotten. -/
theorem computeFixed_forget (hp : p.Silent) (D : ℕ) (s : Fin p.states)
    (v : AgentSnap (Fin p.agents) (p.Mem D) (Fin D) ℕ ℕ) :
    p.computeFixed D s v = p.computeFixed D s (forgetOthers v) := by
  unfold GraphAgentProgram.computeFixed
  rw [← hp D s v]
  rfl

/-- **One round away from the mark**: parallel agents stay parallel. -/
theorem Parallel.step {c : MobilityMatters.Common.Configuration
    (graphAgentSystem (markedCube d z hz k hk) p) p.stateType}
    {x : ℕ} {s : Fin p.states × p.Mem (d + 1)} (hc : Parallel c x s) (hp : p.Silent)
    (h2 : p.agents = 2) (hx : ∀ i : ℕ, x ^^^ side i < 2 ^ d ∧ x ^^^ side i ≠ z) :
    Parallel (MobilityMatters.Common.step _ (p.toAlgorithm (markedCube d z hz k hk)) Set.univ
      env0 c) (x ^^^ memFlip p d s) (memStep p d s) := by
  intro i
  have hi := Set.mem_univ i
  have hout : (p.toAlgorithm (markedCube d z hz k hk)).compute (c i).2
      ((graphAgentSystem (markedCube d z hz k hk) p).look env0 (fun a => (c a).1) i) =
      p.computeFixed (d + 1) s.1 (plainSnap p d s.2) := by
    rw [← look_plain hc h2 i (hx i).1 (hx i).2, ← (hc i).2.2]
    exact computeFixed_forget hp _ _ _
  refine ⟨?_, ?_, ?_⟩
  · rw [MobilityMatters.Common.step_active_position _ _ _ _ _ hi, hout]
    unfold memFlip
    generalize (p.computeFixed (d + 1) s.1 (plainSnap p d s.2)).2.2 = act
    have hpos := (hc i).1
    have hlt : Fin.val (n := 2 ^ d + 1) (c i).1.1 < 2 ^ d := hpos ▸ (hx i).1
    cases act with
    | stay => rw [actFlip, Nat.xor_zero]; exact hpos
    | terminate => rw [actFlip, Nat.xor_zero]; exact hpos
    | leave q =>
      refine (move_plain (hz := hz) hlt (hpos ▸ (hx i).2) q).trans ?_
      rw [hpos, flip_right_comm]
      rfl
  · rw [MobilityMatters.Common.step_active_light _ _ _ _ _ hi, hout]
    rfl
  · rw [MobilityMatters.Common.step_active _ _ _ _ _ hi, hout]
    rfl

/-- **The run until the mark is reached**: as long as neither walk has been at `z`, the agents are
parallel, with the memory `memAt` and the offset `offAt`. -/
theorem conf_eq (hp : p.Silent) (h : p.agents = (markedCube d z hz k hk).team)
    (h2 : p.agents = 2) (hd : 1 ≤ d) (T : ℕ)
    (hT : ∀ t < T, offAt p d t ≠ z ∧ offAt p d t ^^^ 1 ≠ z) :
    ∀ t ≤ T, Parallel (syncConf h t) (offAt p d t) (memAt p d t) := by
  intro t
  induction t with
  | zero =>
    intro _ i
    refine ⟨?_, rfl, rfl⟩
    rw [offAt, Nat.zero_xor]
    rfl
  | succ t ih =>
    intro ht
    refine (ih (by omega)).step hp h2 fun i => ?_
    obtain ⟨h0, h1⟩ := hT t (by omega)
    have hlt := offAt_lt p d t
    unfold side
    split_ifs
    · rw [Nat.xor_zero]; exact ⟨hlt, h0⟩
    · exact ⟨Nat.xor_lt_two_pow hlt (Nat.one_lt_two_pow (by omega)), h1⟩

/-- The run is an admitted delayed run. -/
theorem syncExec_ok (h : p.agents = (markedCube d z hz k hk).team) :
    MobilityMatters.Assemble.GraphAgentsDelay.IsDelayedFSync (syncExec h).toRelaxed.sched ∧
      (syncExec h).toRelaxed.conf 0 =
        parts_anonymous.initialConf (markedCube d z hz k hk) p h ∧
      parts_anonymous.execOk axes_anonymous (markedCube d z hz k hk) h
        (syncExec h).toRelaxed :=
  ⟨⟨fun _ => 0, fun _ _ => iff_of_true (Set.mem_univ _) (Nat.zero_le _)⟩, rfl,
    ⟨MobilityMatters.Common.Execution.noFaults _, fun _ _ _ => rfl,
      fun h => absurd (h : Start.delay = .simultaneous) (by decide),
      fun h => absurd (h : GraphAgentFamily.rendezvous = .blackHoleSearch) (by decide)⟩⟩

/-- A state and a light are determined by the counted memory, the register and the label. -/
theorem mem_ext {D : ℕ} {A B : Fin p.states × p.Mem D} (hl : A.2.label = B.2.label)
    (h1 : A.1 = B.1) (h2 : A.2.mem.data = B.2.mem.data) (h3 : A.2.mem.entry = B.2.mem.entry)
    (h4 : A.2.reg = B.2.reg) : A = B := by
  obtain ⟨sa, ⟨⟨ea, da⟩, la, ra⟩⟩ := A
  obtain ⟨sb, ⟨⟨eb, db⟩, lb, rb⟩⟩ := B
  dsimp only at hl h1 h2 h3 h4
  subst hl h1 h2 h3 h4
  rfl

/-- **Distinct memory contents cost bits.**  If the memory contents of the first `2 ^ e` rounds are
distinct and are those of the run on the instance, the memory measure is at least `e`. -/
theorem le_bits (h : p.agents = (markedCube d z hz k hk).team) (e : ℕ)
    (hbdd : parts_anonymous.RegBoundedOnD axes_anonymous (markedCube d z hz k hk) p)
    (hconf : ∀ t < 2 ^ e, Parallel (syncConf h t) (offAt p d t) (memAt p d t))
    (hinj : ∀ a < 2 ^ e, ∀ b < 2 ^ e, memAt p d a = memAt p d b → a = b) :
    e ≤ parts_anonymous.instanceBitsD axes_anonymous (markedCube d z hz k hk) p := by
  classical
  set w := markedCube d z hz k hk with hw
  set U := parts_anonymous.usedMemoryD axes_anonymous w p with hU
  set R := parts_anonymous.registerBitsD axes_anonymous w p with hR
  have hcov : ¬ parts_anonymous.coverage := fun hc =>
    absurd (hc.1 : GraphAgentFamily.rendezvous = .exploration) (by decide)
  obtain ⟨hsched, hinit, hok⟩ := syncExec_ok h
  let i0 : Fin p.agents := ⟨0, p.hagents⟩
  have hmem : ∀ t < 2 ^ e,
      ((memAt p d t).1, (memAt p d t).2.mem.data, (memAt p d t).2.mem.entry) ∈ U := by
    intro t ht
    obtain ⟨-, hl, hs⟩ := hconf t ht i0
    rw [hU]
    unfold Compose.Parts.usedMemoryD
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, h, (syncExec h).toRelaxed, t, i0, hsched, hinit, hok,
      fun hc => absurd hc hcov, ?_⟩
    show ((syncConf h t i0).2, (syncConf h t i0).1.2.mem.data,
      (syncConf h t i0).1.2.mem.entry) = _
    rw [hl, hs]
    rfl
  have hreg : ∀ t < 2 ^ e, regCode p.usesReg (memAt p d t).2.reg < 2 ^ R := by
    intro t ht
    obtain ⟨-, hl, -⟩ := hconf t ht i0
    apply regCode_lt_of_regSize_le
    refine le_csSup hbdd ⟨(memAt p d t).2.reg, ?_, rfl⟩
    refine ⟨h, (syncExec h).toRelaxed, t, i0, hsched, hinit, hok, fun _ _ => rfl,
      fun hc => absurd hc hcov, ?_⟩
    show (syncConf h t i0).1.2.reg = _
    rw [hl]
  have hle : (Finset.range (2 ^ e)).card ≤ (U ×ˢ Finset.range (2 ^ R)).card := by
    refine Finset.card_le_card_of_injOn
      (fun t => (((memAt p d t).1, (memAt p d t).2.mem.data, (memAt p d t).2.mem.entry),
        regCode p.usesReg (memAt p d t).2.reg)) ?_ ?_
    · intro t ht
      have ht' : t < 2 ^ e := by simpa using ht
      exact Finset.mem_coe.2 (Finset.mem_product.2 ⟨hmem t ht', Finset.mem_range.2 (hreg t ht')⟩)
    · intro a ha b hb hab
      have ha' : a < 2 ^ e := by simpa using ha
      have hb' : b < 2 ^ e := by simpa using hb
      apply hinj a ha' b hb'
      have hla := memAt_label p d a
      have hlb := memAt_label p d b
      exact mem_ext (hla.trans hlb.symm) (congrArg (fun q => q.1.1) hab)
        (congrArg (fun q => q.1.2.1) hab) (congrArg (fun q => q.1.2.2) hab)
        (regCode_injective _ (congrArg (fun q => q.2) hab))
  rw [Finset.card_product, Finset.card_range, Finset.card_range] at hle
  have hclog : U.card ≤ 2 ^ Nat.clog 2 U.card := Nat.le_pow_clog (by decide) _
  have hpow : 2 ^ e ≤ 2 ^ (Nat.clog 2 U.card + R) := by
    rw [pow_add]
    exact hle.trans (Nat.mul_le_mul_right _ hclog)
  exact (Nat.pow_le_pow_iff_right (by decide)).1 hpow

end Run

/-! ## The row -/

/-- **Every algorithm that solves all admitted instances uses `e` bits on some instance with
`2 ^ (e + 3) + 1` nodes.** -/
theorem exists_hard_instance (alg : model_anonymous_nonsym.Algo)
    (hall : ∀ w, model_anonymous_nonsym.admits alg w → model_anonymous_nonsym.Solves alg w)
    (e : ℕ) : ∃ w, model_anonymous_nonsym.admits alg w ∧
      model_anonymous_nonsym.size w = 2 ^ (e + 3) + 1 ∧
      e ≤ model_anonymous_nonsym.bits alg w := by
  have hpow : 2 ^ (e + 3) = 8 * 2 ^ e := by rw [pow_add]; omega
  have hepos : 0 < 2 ^ e := by positivity
  obtain ⟨z, hz, hzv⟩ := exists_unvisited (d := e + 3) (m := 2 * 2 ^ e) (by omega)
    (offAt alg.1.program (e + 3)) (fun t => offAt alg.1.program (e + 3) t ^^^ 1)
  let w := markedCube (e + 3) z hz alg.1.program.agents alg.1.program.hagents
  have hadm : model_anonymous_nonsym.admits alg w :=
    ⟨⟨rfl, markedCube_ok _ _ _ _ _⟩, markedCube_nonsym _ _ (by omega) _ _ _⟩
  refine ⟨w, hadm, rfl, ?_⟩
  obtain ⟨hag, ⟨hsil, hbdd⟩, -, hteam, hread⟩ := (show _ ∧ _ ∧ _ ∧ _ ∧ _ from (hall w hadm).1)
  have hp : alg.1.program.Silent := hsil rfl
  have h2 : alg.1.program.agents = 2 := hteam rfl
  refine le_bits hag e hbdd
    (fun t ht => conf_eq hp hag h2 (by omega) (2 * 2 ^ e) hzv t (by omega)) ?_
  -- a repetition keeps both agents off the mark, so they never meet
  have hrep : ∀ a b, a < b → b < 2 ^ e →
      memAt alg.1.program (e + 3) a ≠ memAt alg.1.program (e + 3) b := by
    intro a b hab hb heq
    have hoff : ∀ t, offAt alg.1.program (e + 3) t ≠ z ∧
        offAt alg.1.program (e + 3) t ^^^ 1 ≠ z := by
      intro t
      obtain ⟨s, hs, hxs⟩ := offsets_recur (memStep alg.1.program (e + 3))
        (memFlip alg.1.program (e + 3)) (memAt alg.1.program (e + 3))
        (offAt alg.1.program (e + 3)) (fun _ => rfl) (fun _ => rfl) hab heq t
      rw [hxs]
      exact hzv s (by omega)
    obtain ⟨hsched, hinit, hok⟩ := syncExec_ok hag
    obtain ⟨t, i, j, hij, hpos⟩ := hread hag (syncExec hag).toRelaxed hsched hinit hok
    exact (conf_eq hp hag h2 (by omega) t (fun s _ => hoff s) t le_rfl).ne h2 hij hpos
  intro a ha b hb heq
  rcases Nat.lt_trichotomy a b with h | h | h
  · exact absurd heq (hrep a b h hb)
  · exact h
  · exact absurd heq.symm (hrep b a h ha)

/-- **The lower-bound row of [Czyzowicz2012Forget]** (abstract, p.165, and Theorem 2, p.173, there for
rings): an algorithm that makes two
anonymous agents meet from all nonsymmetric starts, under every delay, needs `Ω(log n)` bits of
memory. -/
theorem obligation_lb_Czyzowicz2012Forget_anonymous_0_at_model :
    Claims.rendezvous.obligation_lb_Czyzowicz2012Forget_anonymous_0_at_model := by
  intro alg hall
  refine ⟨3, by decide, fun N => ?_⟩
  obtain ⟨w, hadm, hsize, hbits⟩ := exists_hard_instance alg hall N
  refine ⟨w, hadm, ?_, ?_⟩
  · rw [hsize]
    have h1 : N < 2 ^ N := Nat.lt_two_pow_self
    have h2 : 2 ^ N ≤ 2 ^ (N + 3) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  · have hlog : Nat.log2 (model_anonymous_nonsym.size w) < N + 4 := by
      rw [hsize, Nat.log2_lt (Nat.succ_ne_zero _)]
      have h1 : 1 < 2 ^ (N + 3) := Nat.one_lt_two_pow (by omega)
      have h2 : 2 ^ (N + 4) = 2 ^ (N + 3) * 2 := pow_succ 2 (N + 3)
      omega
    show Nat.log2 (model_anonymous_nonsym.size w) ≤ 3 * model_anonymous_nonsym.bits alg w + 3
    omega

end MobilityMatters.Survey.Rendezvous.Rows.AnonymousMemoryLower
