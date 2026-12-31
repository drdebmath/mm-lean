module

public import MobilityMatters.Survey.BlackHoleSearch.Models.EmergingSync
public import MobilityMatters.Survey.BlackHoleSearch.EmergingSyncUxs
public import MobilityMatters.Survey.BlackHoleSearch.EmergingSyncChainElim

@[expose] public section

/-!
# Four agents and the cautious chain movement (stub of hub task 400)

[Kaur2026Black] §3 (pp. 19-27): four co-located agents follow a universal exploration sequence
(`EmergingSyncUxs.Universal`), repeated forever (Remark 3.2: `n` is known), and replace each
move by the **cautious chain movement** of §3.1 (two pairs on two adjacent nodes, each absence
detected by a waiting agent, which reports the port to the black hole).  The paper's movement
takes 4 sub-rounds for a backward move and 7 for a forward one; the protocol formalised here
(`EmergingSyncChainProto.chainProto`) uses steps of 6 rounds for both kinds of move (step `i`
starts at `tau i = 6 (i - 1) + 1`).  Theorem 3.1: the black hole is located by a surviving agent;
the time after the appearance is proportional to the length of the sequence (Remark 3.2); here
`chain_solves` proves the bound `t₀ + 20 (|L| + 1)` (constant `C = 20`, from
`tau (j + 2) ≤ t₀ + 12 |L| + 19`).

The statement is over the generated model `model_emerging_sync`: the protocol is run unmarked
(no whiteboards, `Assemble.BlackHole.unmark`), on every simple 2-connected port graph
(`GraphInst`), and the goal is `BlackHoleEmerging.ESolves` with `SSolved`: some agent alive and
**every** agent alive terminated with a port path to the black hole; a view lists only the
active (not terminated) agents at the node (E8 of hub task 172).  These are stricter than the
paper's goal; the protocol may refine the paper's (for example delay a termination until the
other survivors know the black hole).
-/

namespace MobilityMatters.Survey.BlackHoleSearch.EmergingSyncChain

open MobilityMatters.Assemble.BlackHole MobilityMatters.Survey.BlackHoleSearch.Models
open MobilityMatters.Survey.BlackHoleSearch.EmergingSyncUxs

/-! ## The proof (hub task 449)

The algorithm is `EmergingSyncChainProto.chainAlgo L` (two pairs, each a prober and a watcher,
moving along the walk ruled by `L` repeated; see that file) and `C = 20`.

| source | Lean name | status |
|---|---|---|
| [Kaur2026Black] Theorem 3.1 with Remark 3.2 | `chain_solves` | PROVED (from the subtask lemmas `EmergingSyncChainProto.inv_one` (hub task 458), `EmergingSyncChainStep.inv_step` (459), `EmergingSyncChainElim.inv_elim` (460), all proved) |
| Remark 3.2 (a copy of `L` covers every node) | `wk_covers` | PROVED |
| the end of the run | `solved_of_inv`, `inv_all`, `located` | PROVED (from the subtask lemmas) |
| 2-connected graphs have no node without ports | `EmergingSyncUxsCover.cdeg_pos` (used by `located`) | PROVED |

`located`: on an instance of `n` nodes, let `i₀ = t₀ / 6 + 2` (so `t₀ ≤ tau i₀`); the walk reaches
`u` at some `j ∈ [i₀, i₀ + 2 |L|]` (`wk_covers`, from the universality of `L` on each copy); then
no agent is active at `tau (j + 2)` (`inv_elim`) and the invariant there (`inv_all`) makes the
configuration solved (`solved_of_inv`); `tau (j + 2) ≤ t₀ + 12 |L| + 19 ≤ t₀ + 20 (|L| + 1)`.
Deviations of the model (audit of hub task 173, cited): E7/ES1 (simple 2-connected graphs only),
E2 (memory not measured), E8 (views list only active mates; the protocol never relies on seeing a
terminated agent: only a watcher stops, and only its own prober, which never stops, is awaited).
-/
/-! ## The walk covers every node within two copies of the sequence -/


open MobilityMatters.Graphs.AgentsRound MobilityMatters.Papers.BlackHoleModel
  MobilityMatters.Papers.BlackHoleSyncModel MobilityMatters.Papers.BlackHoleEmerging
  MobilityMatters.Survey.BlackHoleSearch.EmergingSyncChainProto
  MobilityMatters.Survey.BlackHoleSearch.EmergingSyncChainStep
  MobilityMatters.Survey.BlackHoleSearch.EmergingSyncChainElim in
/-- A block of the walk that starts where the offsets agree with the list `M` is the walk ruled
by `M`. -/
theorem uxsWalk_wk {V : Type*} {D : ℕ} (G : PortGraph V D) (h : V) (L : List ℕ) :
    ∀ (M : List ℕ) (k : ℕ), (∀ m (hm : m < M.length), bt L (k + m) = M[m]) →
      ∀ s ∈ uxsWalk G (wk G h L k) M, ∃ m ≤ M.length, s = wk G h L (k + m) := by
  intro M
  induction M with
  | nil =>
    intro k _ s hs
    simp only [uxsWalk, EmergingSyncUxsCover.cwalk, List.mem_singleton] at hs
    exact ⟨0, le_rfl, by simpa using hs⟩
  | cons b M ih =>
    intro k hM s hs
    have hb : bt L k = b := by
      have h0 := hM 0 (by simp)
      simp only [Nat.add_zero, List.getElem_cons_zero] at h0
      exact h0
    have hstep : EmergingSyncUxsCover.cstep G (wk G h L k) b = wk G h L (k + 1) := by
      rw [← hb]; rfl
    simp only [uxsWalk, EmergingSyncUxsCover.cwalk, List.mem_cons] at hs
    rcases hs with rfl | hs
    · exact ⟨0, Nat.zero_le _, by simp⟩
    · rw [hstep] at hs
      have hM' : ∀ m (hm : m < M.length), bt L (k + 1 + m) = M[m] := by
        intro m hm
        have := hM (m + 1) (by simp; omega)
        rw [show k + 1 + m = k + (m + 1) by omega, this]
        simp
      obtain ⟨m, hm, rfl⟩ := ih (k + 1) hM' s hs
      exact ⟨m + 1, by simp; omega, by rw [show k + 1 + m = k + (m + 1) by omega]⟩


open MobilityMatters.Graphs.AgentsRound MobilityMatters.Papers.BlackHoleModel
  MobilityMatters.Papers.BlackHoleSyncModel MobilityMatters.Papers.BlackHoleEmerging
  MobilityMatters.Survey.BlackHoleSearch.EmergingSyncChainProto
  MobilityMatters.Survey.BlackHoleSearch.EmergingSyncChainStep
  MobilityMatters.Survey.BlackHoleSearch.EmergingSyncChainElim in
/-- The offsets of a block of the repeated sequence. -/
theorem bt_block (L : List ℕ) (q m : ℕ) (hm : m < L.length) :
    bt L (q * L.length + m) = L[m] := by
  unfold bt
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hm]
  simp [List.getElem?_eq_getElem hm]


open MobilityMatters.Graphs.AgentsRound MobilityMatters.Papers.BlackHoleModel
  MobilityMatters.Papers.BlackHoleSyncModel MobilityMatters.Papers.BlackHoleEmerging
  MobilityMatters.Survey.BlackHoleSearch.EmergingSyncChainProto
  MobilityMatters.Survey.BlackHoleSearch.EmergingSyncChainStep
  MobilityMatters.Survey.BlackHoleSearch.EmergingSyncChainElim in
/-- A universal sequence for at least three nodes is not empty. -/
theorem length_pos_of_universal {n D : ℕ} (G : PortGraph (Fin n) D) (hG : NoLoops G)
    (h2 : TwoConnected G) (L : List ℕ) (hL : Universal n L) : 0 < L.length := by
  rcases Nat.eq_zero_or_pos L.length with h0 | h0
  · exfalso
    have hn : 3 ≤ n := by simpa using h2.1
    have hL0 : L = [] := List.eq_nil_of_length_eq_zero h0
    obtain ⟨s, hs, hy⟩ := hL D G hG h2 ⟨0, by omega⟩ 0 ⟨1, by omega⟩
    rw [hL0] at hs
    simp only [uxsWalk, EmergingSyncUxsCover.cwalk, List.mem_singleton] at hs
    subst hs
    simp at hy
  · exact h0


open MobilityMatters.Graphs.AgentsRound MobilityMatters.Papers.BlackHoleModel
  MobilityMatters.Papers.BlackHoleSyncModel MobilityMatters.Papers.BlackHoleEmerging
  MobilityMatters.Survey.BlackHoleSearch.EmergingSyncChainProto
  MobilityMatters.Survey.BlackHoleSearch.EmergingSyncChainStep
  MobilityMatters.Survey.BlackHoleSearch.EmergingSyncChainElim in
/-- **The walk visits every node** within any `2 |L|` consecutive steps. -/
theorem wk_covers {n D : ℕ} (G : PortGraph (Fin n) D) (hG : NoLoops G) (h2 : TwoConnected G)
    (h : Fin n) (L : List ℕ) (hL : Universal n L) (u : Fin n) (j₀ : ℕ) :
    ∃ j, j₀ ≤ j ∧ j ≤ j₀ + 2 * L.length ∧ (wk G h L j).1 = u := by
  have hlen := length_pos_of_universal G hG h2 L hL
  set k := (j₀ / L.length + 1) * L.length with hk
  have hk1 : j₀ ≤ k := by
    have := Nat.lt_div_mul_add (a := j₀) hlen
    rw [hk, Nat.add_mul, one_mul]; omega
  have hk2 : k ≤ j₀ + L.length := by
    have := Nat.div_mul_le_self j₀ L.length
    rw [hk, Nat.add_mul, one_mul]; omega
  obtain ⟨s, hs, hsu⟩ := hL D G hG h2 (wk G h L k).1 (wk G h L k).2 u
  have hblock : ∀ m (hm : m < L.length), bt L (k + m) = L[m] := fun m hm => bt_block L _ m hm
  obtain ⟨m, hm, rfl⟩ := uxsWalk_wk G h L L k hblock s (by simpa using hs)
  exact ⟨k + m, by omega, by omega, hsu⟩

/-! ## The end of the run -/


open MobilityMatters.Graphs.AgentsRound MobilityMatters.Papers.BlackHoleModel
  MobilityMatters.Papers.BlackHoleSyncModel MobilityMatters.Papers.BlackHoleEmerging
  MobilityMatters.Survey.BlackHoleSearch.EmergingSyncChainProto
  MobilityMatters.Survey.BlackHoleSearch.EmergingSyncChainStep
  MobilityMatters.Survey.BlackHoleSearch.EmergingSyncChainElim in
/-- With no active agent, the invariant gives a solved configuration. -/
theorem solved_of_inv {V : Type*} [DecidableEq V] {D : ℕ} (G : PortGraph V D) (h u : V)
    (L : List ℕ) (t₀ i : ℕ) (c : SConfig V ℕ ℕ D 4) (hc : Inv G h L u t₀ i c)
    (hnh : ∀ j, c.status j ≠ .here) : SSolved (net G) u c := by
  obtain ⟨halive, -, -, F, h01, h23⟩ := hc
  refine ⟨halive, fun j hj => ?_⟩
  have g01 : Gone G u c 0 1 := h01.resolve_left fun hp => hnh 0 hp.1.1
  have g23 : Gone G u c 2 3 := h23.resolve_left fun hp => hnh 2 hp.1.1
  fin_cases j
  · exact absurd g01.1 hj
  · rcases g01.2 with hd | hd
    · exact absurd hd hj
    · exact hd
  · exact absurd g23.1 hj
  · rcases g23.2 with hd | hd
    · exact absurd hd hj
    · exact hd


open MobilityMatters.Graphs.AgentsRound MobilityMatters.Papers.BlackHoleModel
  MobilityMatters.Papers.BlackHoleSyncModel MobilityMatters.Papers.BlackHoleEmerging
  MobilityMatters.Survey.BlackHoleSearch.EmergingSyncChainProto
  MobilityMatters.Survey.BlackHoleSearch.EmergingSyncChainStep
  MobilityMatters.Survey.BlackHoleSearch.EmergingSyncChainElim in
/-- The invariant at the start of every step. -/
theorem inv_all {V : Type*} [DecidableEq V] {D : ℕ} (G : PortGraph V D) (hG : NoLoops G)
    (hdeg : ∀ x, 0 < G.degree x) (h u : V) (L : List ℕ) (t₀ : ℕ) (ht : u = h → 1 ≤ t₀) :
    ∀ i, 1 ≤ i → Inv G h L u t₀ i (erun (k := 4) (net G) u t₀ h (chainProto L D) (tau i)) := by
  intro i hi
  induction i, hi using Nat.le_induction with
  | base => exact inv_one G hG hdeg h u L t₀ ht
  | succ i hi ih => exact inv_step G hG hdeg h u L t₀ i hi ih


open MobilityMatters.Graphs.AgentsRound MobilityMatters.Papers.BlackHoleModel
  MobilityMatters.Papers.BlackHoleSyncModel MobilityMatters.Papers.BlackHoleEmerging
  MobilityMatters.Survey.BlackHoleSearch.EmergingSyncChainProto
  MobilityMatters.Survey.BlackHoleSearch.EmergingSyncChainStep
  MobilityMatters.Survey.BlackHoleSearch.EmergingSyncChainElim in
/-- **The bound on one instance**: the black hole at `u` from `t₀` is located by the time
`t₀ + 20 (|L| + 1)`. -/
theorem located {n D : ℕ} (G : PortGraph (Fin n) D) (hG : NoLoops G) (h2 : TwoConnected G)
    (h : Fin n) (L : List ℕ) (hL : Universal n L) (u : Fin n) (t₀ : ℕ) (ht : u = h → 1 ≤ t₀) :
    ∃ T, T ≤ t₀ + 20 * (L.length + 1) ∧
      SSolved (net G) u (erun (k := 4) (net G) u t₀ h (chainProto L D) T) := by
  have hdeg := EmergingSyncUxsCover.cdeg_pos G hG h2
  have hinv := inv_all G hG hdeg h u L t₀ ht
  obtain ⟨j, hj1, hj2, hju⟩ := wk_covers G hG h2 h L hL u (t₀ / 6 + 2)
  have hj : 1 ≤ j := by omega
  have htj : t₀ ≤ tau j := by
    have := Nat.lt_div_mul_add (a := t₀) (show 0 < 6 by norm_num)
    unfold tau; omega
  have hnh := inv_elim G hG hdeg h u L t₀ j hj (hinv j hj) htj (Or.inl hju)
  refine ⟨tau (j + 2), ?_, solved_of_inv G h u L t₀ (j + 2) _ (hinv (j + 2) (by omega)) hnh⟩
  have := Nat.div_mul_le_self t₀ 6
  unfold tau; omega

/-- Discarding the writes changes nothing: the protocol writes back the whiteboard it read. -/
theorem unmark_chain (L : List ℕ) (D : ℕ) :
    unmark .sync (EmergingSyncChainProto.chainProto L D) = EmergingSyncChainProto.chainProto L D := by
  simp only [unmark, EmergingSyncChainProto.chainProto]
  congr

/-- **Four agents locate an eventually-emerging black hole, given universal exploration
sequences** ([Kaur2026Black], Theorem 3.1 with Remark 3.2: the agents know `n` and repeat the
sequence for `n` forever, each move replaced by the cautious chain movement of §3.1): for every
family `L` of universal exploration sequences there are an algorithm of the variant
`emerging-sync` with four agents and a constant `C` such that, on every instance, the algorithm
solves the problem (`SolvesAt`: `BlackHoleEmerging.ESolves` of the unmarked protocol) and every
black hole, wherever and whenever it appears (the home base from time `1`), is located by the
time `t₀ + C * (|L n| + 1)` (`CostBound`: `EventualCostBound`). -/
theorem chain_solves (L : ℕ → List ℕ) (hL : ∀ n, Universal n (L n)) :
    ∃ alg : Algo axes_emerging_sync, team axes_emerging_sync alg = 4 ∧ ∃ C : ℕ,
      ∀ w : World axes_emerging_sync.topology,
        SolvesAt axes_emerging_sync alg w ∧
          CostBound axes_emerging_sync alg w
            (C * ((L (size axes_emerging_sync.topology w)).length + 1)) := by
  refine ⟨EmergingSyncChainProto.chainAlgo L, rfl, 20, fun w => ?_⟩
  have key := located (w : GraphInst).G (w : GraphInst).noLoops (w : GraphInst).twoConnected
    (w : GraphInst).h (L (w : GraphInst).n) (hL _) (D := (w : GraphInst).D)
  refine ⟨?_, ?_⟩
  · show Papers.BlackHoleEmerging.ESolves (w : GraphInst).G (w : GraphInst).h
      (unmark .sync (EmergingSyncChainProto.chainProto (L (w : GraphInst).n) (w : GraphInst).D)) 4
    rw [unmark_chain]
    exact ⟨by norm_num, fun u t₀ hu => let ⟨T, _, hT⟩ := key u t₀ hu; ⟨T, hT⟩⟩
  · show ∀ u t₀, (u = (w : GraphInst).h → 1 ≤ t₀) → ∃ T,
      T ≤ t₀ + 20 * ((L (w : GraphInst).n).length + 1) ∧
      Papers.BlackHoleSyncModel.SSolved (Papers.BlackHoleModel.net (w : GraphInst).G) u
        (Papers.BlackHoleEmerging.erun (k := 4) (Papers.BlackHoleModel.net (w : GraphInst).G) u t₀
        (w : GraphInst).h
        (unmark .sync (EmergingSyncChainProto.chainProto (L (w : GraphInst).n) (w : GraphInst).D)) T)
    rw [unmark_chain]
    exact key

end MobilityMatters.Survey.BlackHoleSearch.EmergingSyncChain
