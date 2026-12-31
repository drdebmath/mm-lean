module

public import MobilityMatters.Survey.TreasureHunt.Advice.Walk
public import MobilityMatters.Survey.TreasureHunt.Advice.GraphDfs
public import MobilityMatters.Survey.TreasureHunt.Advice.Scheme

@[expose] public section

/-!
# Treasure hunt with advice on arbitrary graphs: the advice scheme (hub task #2977, piece R1)

The engine-free core of [Miller2015Tradeoffs] Thm 3.1 (p.11): one decoder family
`S : List Bool → Walker`, fixed before the instance, and for every connected instance `(w, C)`
with `3 ≤ D ≤ C ≤ e` an advice string of length `O(millerGraphBound)` whose walker hits the
treasure within `C` edge traversals (cost exactly `C`, no constant).

The scheme is the fixed-width one of the FINDING note of #2977 (7 Dec 2026; the cost bound of
Lemma 3.7 never certifies cost `≤ C` for `β < 1`): `b = Nat.log 2 (D e / C) + 5` in unary, then
one block per level of a shortest path `v_0, …, v_D` with ports `p_i`: on a node of degree
`≥ 2 ^ b` the flag and the sector `p_i / ⌈deg v_i / 2 ^ b⌉` (`blockOf`), otherwise the exact
port.  The decoder runs the level DFS of `Advice/GraphDfs.lean` with the selector `selOf`; the
encoding, the sector arithmetic and the graph facts are in `Advice/Scheme.lean`.  The advice
constant is `K = 14`.

| Source | Lean | Status |
|---|---|---|
| the selector of a block; the oracle's block | `selBlk`, `selOf`, `blockOf` | DEFINED |
| the block's number fits, selects the path port, and the level bound | `blockOf_lt`, `mem_selBlk`, `selBlk_level` | PROVED |
| Thm 3.1 p.11, FindTreasure (pp.6-9), read on the walk | `graph_core` | PROVED (from `dfs_core`, #3097, and `Advice/Scheme.lean`, #3098, both proved) |
-/

namespace MobilityMatters.Survey.TreasureHunt.AdviceGraphCore

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.TreasureHunt.Models
open MobilityMatters.Survey.TreasureHunt.AdviceWalk

open MobilityMatters.Survey.TreasureHunt.AdviceSector in
/-- The ports a block selects on a node of degree `d`: the sector of a flagged block (on a node
of degree at least `2 ^ b`), the exact port of an unflagged one. -/
def selBlk (b : ℕ) (x : Bool × ℕ) (d : ℕ) : List ℕ :=
  if x.1 then (if 2 ^ b ≤ d then sector b x.2 d else []) else [x.2]

open MobilityMatters.Survey.TreasureHunt.AdviceEncoding in
/-- The selector of an advice string: block `i` read at level `i`. -/
def selOf (s : List Bool) (i : ℕ) : ℕ → List ℕ := selBlk (advB s) (advBlock s i)

open MobilityMatters.Survey.TreasureHunt.AdviceSector in
/-- The oracle's block for the port `p` of a path node of degree `d`. -/
def blockOf (b d p : ℕ) : Bool × ℕ := if 2 ^ b ≤ d then (true, p / width b d) else (false, p)

open MobilityMatters.Survey.TreasureHunt.AdviceSector in
/-- The number of a block is below `2 ^ b`. -/
theorem blockOf_lt {b d p : ℕ} (hp : p < d) : (blockOf b d p).2 < 2 ^ b := by
  unfold blockOf
  split_ifs with h
  · exact sector_index_lt hp
  · exact lt_of_lt_of_le hp (le_of_lt (not_le.mp h))

open MobilityMatters.Survey.TreasureHunt.AdviceSector in
/-- The block of a port selects it. -/
theorem mem_selBlk {b d p : ℕ} (hp : p < d) : p ∈ selBlk b (blockOf b d p) d := by
  unfold selBlk blockOf
  by_cases h : 2 ^ b ≤ d
  · simp only [h, ite_true]
    exact mem_sector hp
  · simp [h]

open MobilityMatters.Survey.TreasureHunt.AdviceSector in
/-- A block selects at most one port per node, or at most `4 e / 2 ^ b` ports over the nodes. -/
theorem selBlk_level (w : GraphAgentInstance) (b : ℕ) (x : Bool × ℕ) :
    (∀ d, (selBlk b x d).length ≤ 1) ∨
      ∑ v : Fin w.n, (selBlk b x (w.G.degree v)).length ≤ 4 * instanceEdges w / 2 ^ b := by
  rcases x with ⟨f, a⟩
  cases f
  · left
    intro d
    simp [selBlk]
  · right
    have h1 : ∀ v : Fin w.n, (selBlk b (true, a) (w.G.degree v)).length =
        if 2 ^ b ≤ w.G.degree v then width b (w.G.degree v) else 0 := by
      intro v
      simp only [selBlk, ite_true]
      split_ifs <;> simp [sector_length]
    rw [Finset.sum_congr rfl (fun v _ => h1 v)]
    refine (sum_width_le Finset.univ (fun v => w.G.degree v) b).trans (le_of_eq ?_)
    rw [AdviceGraphFacts.degree_sum, ← mul_assoc]
    norm_num

/-- A hit within `c` traversals is a hit within every larger budget. -/
theorem hits_mono {S : Walker} {w : GraphAgentInstance} {c c' : ℕ} (h : S.Hits w c)
    (hc : c ≤ c') : S.Hits w c' :=
  ⟨h.1, let ⟨j, hj, hm⟩ := h.2; ⟨j, hj, hm.trans hc⟩⟩

/-- Advice scheme for treasure hunt on arbitrary graphs ([Miller2015Tradeoffs] Thm 3.1, p.11). There are one decoder family `S : List Bool → Walker` and a constant `K` (here `14`), fixed before the instance, such that every instance `(w, C)` with connected `w.1.H` and `MillerRange` (`3 ≤ D ≤ C ≤ e`) has an advice string `s` of length at most `K * millerGraphBound w + K` whose walker `S s` hits the treasure within `C` traversals (`Walker.Hits w.1 w.2`). The decoder runs the level DFS of `dfs_core` with the selector `selOf s`. The proof encodes one `blockOf` block per level of a shortest start-to-treasure path with width `b = Nat.log 2 (D e / C) + 5`. It bounds the length with `AdviceSector.bits_le` and the cost with `AdviceSector.cost_le` (weakened by `hits_mono`). -/
theorem graph_core : ∃ (S : List Bool → Walker) (K : ℕ), ∀ w : GraphAgentInstance × ℕ,
    w.1.H.Connected → MillerRange w →
    ∃ s : List Bool, s.length ≤ K * millerGraphBound w + K ∧ (S s).Hits w.1 w.2 := by
  obtain ⟨Dfs, hDfs⟩ := AdviceDfs.dfs_core
  refine ⟨fun s => Dfs (AdviceEncoding.advL s) (selOf s), 14, ?_⟩
  intro w hconn hR
  obtain ⟨hD3, hDC, hCe⟩ := hR
  obtain ⟨path, port, h0, hL, hdist, hport⟩ := AdviceGraphFacts.shortest_ports w.1
    (w.1.start ⟨0, w.1.hteam⟩) w.1.treasure (hconn.preconnected _ _)
    (lt_of_lt_of_le (by norm_num : 0 < 3) hD3)
  have hDdef : w.1.H.dist (w.1.start ⟨0, w.1.hteam⟩) w.1.treasure = millerD w := rfl
  rw [hDdef] at hL hdist hport
  let b := Nat.log 2 (millerD w * millerE w / w.2) + 5
  let blocks : List (Bool × ℕ) := (List.range (millerD w)).map
    (fun i => blockOf b (w.1.G.degree (path i)) (port i).val)
  have hlen : blocks.length = millerD w := by simp [blocks]
  have hlt : ∀ x ∈ blocks, x.2 < 2 ^ b := by
    intro x hx
    simp only [blocks, List.mem_map, List.mem_range] at hx
    obtain ⟨i, hi, rfl⟩ := hx
    exact blockOf_lt (hport i hi).1
  refine ⟨AdviceEncoding.encode b blocks, ?_, ?_⟩
  · rw [AdviceEncoding.encode_length, hlen]
    exact AdviceSector.bits_le (millerD w) (millerE w) w.2 hD3 hDC hCe
  · have hsel : ∀ i < millerD w, selOf (AdviceEncoding.encode b blocks) i =
        selBlk b (blockOf b (w.1.G.degree (path i)) (port i).val) := by
      intro i hi
      unfold selOf
      rw [AdviceEncoding.advB_encode,
        AdviceEncoding.advBlock_encode b blocks hlt i (by rw [hlen]; exact hi)]
      simp [blocks]
    have hH := hDfs (millerD w) (4 * millerE w / 2 ^ b) (selOf (AdviceEncoding.encode b blocks))
      w.1 path port h0 hL hdist
      (fun i hi => ⟨(hport i hi).1, by rw [hsel i hi]; exact mem_selBlk (hport i hi).1,
        (hport i hi).2⟩)
      (fun i hi => by rw [hsel i hi]; exact selBlk_level w.1 b _)
    show (Dfs (AdviceEncoding.advL (AdviceEncoding.encode b blocks)) _).Hits _ _
    rw [AdviceEncoding.advL_encode, hlen]
    exact hits_mono hH (AdviceSector.cost_le (millerD w) (millerE w) w.2 hD3 hDC hCe)

end MobilityMatters.Survey.TreasureHunt.AdviceGraphCore
