module

public import MobilityMatters.Graphs.AgentsRound
public import Mathlib.Data.Nat.Log

@[expose] public section

/-!
# Memory-limited port access (graph-agent finding E5, hub task #781)

Additive: no existing model, field or declaration changes.

**The finding** (audit #196, engine finding E5). In the graph-agent engine a program outputs any
port of `Fin D` whatever its memory (`AgentAct (Fin D)`, the `compute` field of
`GraphUniformProgram` in `Assemble/GraphAgents/Core.lean`). The only link from ports to memory is
the entry-port charge in the counted memory (`Parts.usedMemory`, `Assemble/GraphAgents/Compose.lean`).

**The source.** [Molla2019Randomness] §2 p.6: "A robot with x bits of memory has access to 2^x
ports of that node. For a given node with y ports, if 2^x ≥ y, then the robot has access to all
ports of the node. When 2^x < y, the robot only has access to a subset of the ports, where the
exact subset of ports is chosen arbitrarily by nature." Footnote 5: the robot does not know that
there are more ports than it sees, so it cannot choose the subset. Footnote 6: the axiom alone is
not an `Ω(log Δ)` lower bound for dispersion. [M] Thm 7 p.17 (`Ω(log Δ)` bits for every randomized
algorithm, all robots with the same memory) rests on this axiom.

**What this file gives.**

* `accessCount x y = min (2^x) y`, `Admissible x y S` (nature's access sets at a node with `y`
  ports for a robot with `x` bits), `Respects S act` (a move leaves only through an accessible
  port) and `SourceMove` (a move rule that sees only the access set, footnote 5).
* The older reading is recovered on its subcase: if `y ≤ 2^x` (equivalently `Nat.clog 2 y ≤ x`)
  the only admissible set is `univ`, so every engine act respects it (`full_access`,
  `respects_of_full_access`, `all_ports_iff`).
* Below the threshold nature can hide **any** port (`exists_hiding`), so every source move can be
  kept off any given port (`source_avoids`); one separating execution: `x = 0`, two ports, nature
  shows port `0`, and the engine act `leave 1` is not admissible (`separation`).

**Rows.** dispersion / anonymous-randomized has no model (#196, E1: no random source). [M] Thm 7
stays NOT STATED (withheld): #196 R4 ruled that a future randomized model must read this axiom,
with no conditional booking. No generator or engine edit here.
-/

namespace MobilityMatters.Assemble.GraphAgents.MemoryLimitedPortAccess

open MobilityMatters.Graphs.AgentsRound

/-- The number of ports a robot with `x` bits accesses at a node with `y` ports ([M] §2 p.6). -/
def accessCount (x y : ℕ) : ℕ := min (2 ^ x) y

/-- Nature's admissible access sets: any set of `min (2^x) y` ports of the node. -/
def Admissible (x y : ℕ) (S : Finset (Fin y)) : Prop := S.card = accessCount x y

/-- An act respects the access set `S` when it leaves only through a port of `S`. -/
def Respects {y : ℕ} (S : Finset (Fin y)) : AgentAct (Fin y) → Prop
  | .leave p => p ∈ S
  | _ => True

/-- A source move rule: it sees only the access set and leaves through one of its ports
(footnote 5 of [M] §2: the robot cannot know or choose the hidden ports). -/
structure SourceMove (y : ℕ) where
  move : Finset (Fin y) → AgentAct (Fin y)
  respects : ∀ S, Respects S (move S)

/-- With `y ≤ 2^x` the only admissible access set is the whole port set. -/
theorem full_access {x y : ℕ} (h : y ≤ 2 ^ x) {S : Finset (Fin y)} (hS : Admissible x y S) :
    S = Finset.univ := by
  apply Finset.eq_univ_of_card
  rw [hS, accessCount, min_eq_right h, Fintype.card_fin]

/-- The older engine reading is recovered when `y ≤ 2^x`: every act (any port of `Fin y`)
respects every admissible access set. -/
theorem respects_of_full_access {x y : ℕ} (h : y ≤ 2 ^ x) {S : Finset (Fin y)}
    (hS : Admissible x y S) (a : AgentAct (Fin y)) : Respects S a := by
  rw [full_access h hS]
  cases a <;> simp [Respects]

/-- The whole port set is admissible when `y ≤ 2^x`. -/
theorem univ_admissible {x y : ℕ} (h : y ≤ 2 ^ x) : Admissible x y Finset.univ := by
  rw [Admissible, accessCount, min_eq_right h, Finset.card_univ, Fintype.card_fin]

/-- Admissible access sets exist at every node. -/
theorem exists_admissible (x y : ℕ) : ∃ S : Finset (Fin y), Admissible x y S := by
  obtain ⟨t, -, ht⟩ := Finset.exists_subset_card_eq
    (s := (Finset.univ : Finset (Fin y))) (n := accessCount x y)
    (by rw [Finset.card_univ, Fintype.card_fin]; exact min_le_right _ _)
  exact ⟨t, ht⟩

/-- Below the threshold nature can hide any given port. -/
theorem exists_hiding {x y : ℕ} (h : 2 ^ x < y) (p : Fin y) :
    ∃ S : Finset (Fin y), Admissible x y S ∧ p ∉ S := by
  have hc : (Finset.univ.erase p).card = y - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ p), Finset.card_univ, Fintype.card_fin]
  obtain ⟨t, ht, htc⟩ := Finset.exists_subset_card_eq
    (s := Finset.univ.erase p) (n := 2 ^ x) (by rw [hc]; omega)
  refine ⟨t, ?_, fun hp => ?_⟩
  · rw [Admissible, accessCount, min_eq_left h.le, htc]
  · exact (Finset.notMem_erase p _) (ht hp)

/-- Every admissible access set is full iff `y ≤ 2^x`. -/
theorem all_ports_iff (x y : ℕ) :
    (∀ S : Finset (Fin y), Admissible x y S → ∀ p, p ∈ S) ↔ y ≤ 2 ^ x := by
  constructor
  · intro hall
    by_contra hle
    have hlt : 2 ^ x < y := Nat.lt_of_not_le hle
    have hy : 0 < y := lt_of_le_of_lt (Nat.zero_le _) hlt
    obtain ⟨S, hS, hp⟩ := exists_hiding hlt ⟨0, hy⟩
    exact hp (hall S hS _)
  · intro h S hS p
    rw [full_access h hS]
    exact Finset.mem_univ p

/-- The threshold in bits: every admissible set is full iff `Nat.clog 2 y ≤ x`. -/
theorem all_ports_iff_clog (x y : ℕ) :
    (∀ S : Finset (Fin y), Admissible x y S → ∀ p, p ∈ S) ↔ Nat.clog 2 y ≤ x := by
  rw [all_ports_iff, Nat.clog_le_iff_le_pow (by norm_num)]

/-- Below the threshold, nature keeps every source move off any given port. -/
theorem source_avoids {x y : ℕ} (h : 2 ^ x < y) (f : SourceMove y) (p : Fin y) :
    ∃ S : Finset (Fin y), Admissible x y S ∧ f.move S ≠ .leave p := by
  obtain ⟨S, hS, hp⟩ := exists_hiding h p
  refine ⟨S, hS, fun he => hp ?_⟩
  have := f.respects S
  rw [he] at this
  exact this

/-- The separating execution: a robot with `0` bits at a node with two ports; nature shows
port `0`. The engine lets the robot leave by port `1`; the source reading does not. -/
theorem separation :
    Admissible 0 2 {0} ∧ ¬ Respects ({0} : Finset (Fin 2)) (.leave 1) := by
  refine ⟨rfl, ?_⟩
  simp [Respects]

/-- Every engine act at a two-port node is admissible for a robot with `1` bit. -/
theorem separation_recovered (S : Finset (Fin 2)) (hS : Admissible 1 2 S)
    (a : AgentAct (Fin 2)) : Respects S a :=
  respects_of_full_access (by norm_num) hS a

end MobilityMatters.Assemble.GraphAgents.MemoryLimitedPortAccess
