module

public import MobilityMatters.Survey.TreasureHunt.Advice.GraphDfs
public import MobilityMatters.Survey.TreasureHunt.Advice.Scheme

@[expose] public section

/-!
# Exact port advice for budgets below four times the distance

Part of the shared coloring proof for hub task #3180.

When `C < 4D` the advice is: `b = log₂(e/C) + 5` in unary (`b` ones and a zero), then for each
port `p_i` of a shortest path `v_0, …, v_D` (`AdviceGraphFacts.shortest_ports`) its quotient
`p_i / 2^b` in unary terminated by a zero and its remainder in `b` bits
(`AdviceEncoding.bitsOf`, read back by `bitsVal`).  The number `D` of ports is the number of
encoded ports, so it is not sent.  The walker is the level DFS `AdviceDfs.dfs_core` with the
singleton selector `[p_i]` at level `i` (`M = 0`), so it walks the path itself: cost `D ≤ C`.
Length: the path nodes are distinct, so `Σ p_i ≤ Σ deg v_i ≤ 2e`
(`AdviceGraphFacts.degree_sum`), hence `2^b Σ ⌊p_i / 2^b⌋ ≤ 2e < 2^b C / 8`, and the quotients
take fewer than `C / 8 < D` bits; the whole advice has at most
`(b + 1)(D + 1) + D ≤ 64 (D (log₂(e/C) + 1) + log₂ log₂ e) + 64` bits.  Acyclicity is not used.

| Source | Lean | Status |
|---|---|---|
| unary reader, port code, decoder | `xqUnary`, `xqNum`, `xqNums`, `xqAdv`, `xqDecode` | DEFINED |
| decoding the encoding; lengths | `xqUnary_rep`, `xqNums_enc`, `xqDecode_adv`, `xqNum_length`, `xqNums_len_le`, `xq_len` | PROVED |
| [Miller2015Tradeoffs] Thm 4.1 p.14, alternative argument (case `C < 4D`) | `exact_tree_search` | PROVED (from `dfs_core`, #3097, and `Advice/Scheme.lean`, #3098) |
-/

namespace MobilityMatters.Survey.TreasureHunt.AdviceTreeCore

open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.TreasureHunt.Models
open MobilityMatters.Survey.TreasureHunt.AdviceWalk

/-- Read a unary number terminated by `false`; return it and the rest. -/
def xqUnary : List Bool → ℕ × List Bool
  | [] => (0, [])
  | true :: l => ((xqUnary l).1 + 1, (xqUnary l).2)
  | false :: l => (0, l)

/-- The unary reader inverts the unary code: `n` ones followed by the terminator `false`
read back as `n`, and the list after the terminator comes back unchanged.  No side
condition is needed, so the header of the advice `xqAdv b ps` decodes exactly. -/
theorem xqUnary_rep (n : ℕ) (l : List Bool) :
    xqUnary (List.replicate n true ++ false :: l) = (n, l) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, xqUnary, ih]

/-- The code of a port `p`: its quotient by `2 ^ b` in terminated unary, then `b` low bits. -/
def xqNum (b p : ℕ) : List Bool :=
  List.replicate (p / 2 ^ b) true ++ false :: AdviceEncoding.bitsOf b p

/-- Decode at most `f` port codes of width `b`. -/
def xqNums (b : ℕ) : ℕ → List Bool → List ℕ
  | 0, _ => []
  | f + 1, l => if l = [] then [] else
      ((xqUnary l).1 * 2 ^ b + AdviceEncoding.bitsVal ((xqUnary l).2.take b)) ::
        xqNums b f ((xqUnary l).2.drop b)

/-- Decoding inverts the port encoding: the ports `ps`, each written by `xqNum b`, read
back as `ps` itself, provided the decoder is allowed at least `ps.length` codes.  The
quotient and the `b` remainder bits of every port are recovered by `xqUnary_rep`,
`AdviceEncoding.bitsVal_bitsOf` and `Nat.div_add_mod'`. -/
theorem xqNums_enc (b : ℕ) : ∀ (ps : List ℕ) (f : ℕ), ps.length ≤ f →
    xqNums b f (ps.flatMap (xqNum b)) = ps
  | [], f, _ => by cases f <;> simp [xqNums]
  | p :: ps, f, h => by
    obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp at h; omega⟩
    have e1 : (p :: ps).flatMap (xqNum b) = List.replicate (p / 2 ^ b) true ++
        false :: (AdviceEncoding.bitsOf b p ++ ps.flatMap (xqNum b)) := by
      simp [xqNum]
    have hne : (p :: ps).flatMap (xqNum b) ≠ [] := by rw [e1]; simp
    rw [xqNums, ite_eq_right hne, e1, xqUnary_rep,
      List.take_left' (AdviceEncoding.bitsOf_length b p),
      List.drop_left' (AdviceEncoding.bitsOf_length b p),
      AdviceEncoding.bitsVal_bitsOf, Nat.div_add_mod', xqNums_enc b ps f (by simp at h; omega)]

/-- The code of a port `p` at width `b` has `p / 2 ^ b + 1 + b` bits: the quotient in
terminated unary, the terminator `false`, and the `b` remainder bits of
`AdviceEncoding.bitsOf`.  In particular every code is nonempty, which `xqNums_len_le`
counts. -/
theorem xqNum_length (b p : ℕ) : (xqNum b p).length = p / 2 ^ b + 1 + b := by
  simp [xqNum, AdviceEncoding.bitsOf_length]
  omega

/-- There are at most as many ports as bits in their encoding,
`ps.length ≤ (ps.flatMap (xqNum b)).length`, because each code `xqNum b p` is nonempty
(`xqNum_length`).  This is the length bound that `xqNums_enc` needs, and `xqDecode`
supplies it from the length of the decoded advice. -/
theorem xqNums_len_le (b : ℕ) : ∀ ps : List ℕ, ps.length ≤ (ps.flatMap (xqNum b)).length
  | [] => by simp
  | p :: ps => by
    have := xqNums_len_le b ps
    rw [List.flatMap_cons, List.length_append, xqNum_length, List.length_cons]
    generalize p / 2 ^ b = q
    omega

/-- The advice: `b` in unary, then the port codes. -/
def xqAdv (b : ℕ) (ps : List ℕ) : List Bool :=
  List.replicate b true ++ false :: ps.flatMap (xqNum b)

/-- The decoder: read `b`, then the port codes up to the end. -/
def xqDecode (s : List Bool) : List ℕ :=
  xqNums (xqUnary s).1 (xqUnary s).2.length (xqUnary s).2

/-- The decoder inverts the advice `xqAdv b ps`: the header of `b` ones and its
terminator is read by the unary reader (`xqUnary_rep`) and the remaining bits are the port
codes (`xqNums_enc`, with the bound `xqNums_len_le`).  Hence a walker that decodes its
advice reads exactly the ports that were sent; this is the rewrite that produces the
selector of the walk in `exact_tree_search`. -/
theorem xqDecode_adv (b : ℕ) (ps : List ℕ) : xqDecode (xqAdv b ps) = ps := by
  unfold xqDecode xqAdv
  rw [xqUnary_rep]
  exact xqNums_enc b ps _ (xqNums_len_le b ps)

/-- The length of the encoded ports of the advice, after its header: the ports
`f 0, …, f (D - 1)` at width `b` take `∑ i ∈ Finset.range D, (f i / 2 ^ b + 1 + b)` bits.
`exact_tree_search` applies it to `f i = (port i).val` to bound the whole advice by
`64 * millerTreeBound w + 64`. -/
theorem xq_len (b D : ℕ) (f : ℕ → ℕ) :
    (((List.range D).map f).flatMap (xqNum b)).length =
      ∑ i ∈ Finset.range D, (f i / 2 ^ b + 1 + b) := by
  induction D with
  | zero => simp
  | succ D ih =>
    rw [List.range_succ, List.map_append, List.flatMap_append, List.length_append, ih,
      Finset.sum_range_succ]
    simp [xqNum_length]

/-- When `C < 4D`, send the port quotients in unary and remainders in fixed width.
No wrong port is taken. -/
theorem exact_tree_search : ∃ S : List Bool → Walker, ∀ w : GraphAgentInstance × ℕ,
    w.1.H.Connected → MillerTreeRange w → w.2 < 4 * millerD w →
    ∃ l : List Bool, l.length ≤ 64 * millerTreeBound w + 64 ∧ (S l).Hits w.1 w.2 := by
  obtain ⟨Dfs, hDfs⟩ := AdviceDfs.dfs_core
  refine ⟨fun l => Dfs (xqDecode l).length (fun i _ => [(xqDecode l).getD i 0]), ?_⟩
  intro w hconn hR hC4
  obtain ⟨⟨hD3, hDC, hCe⟩, -⟩ := hR
  obtain ⟨path, port, h0, hL, hdist, hport⟩ := AdviceGraphFacts.shortest_ports w.1
    (w.1.start ⟨0, w.1.hteam⟩) w.1.treasure (hconn.preconnected _ _)
    (lt_of_lt_of_le (by norm_num : 0 < 3) hD3)
  have hDdef : w.1.H.dist (w.1.start ⟨0, w.1.hteam⟩) w.1.treasure = millerD w := rfl
  rw [hDdef] at hL hdist hport
  obtain ⟨L, hLdef⟩ : ∃ L, Nat.log 2 (millerE w / w.2) = L := ⟨_, rfl⟩
  obtain ⟨ps, hpsdef⟩ : ∃ ps : List ℕ, (List.range (millerD w)).map (fun i => (port i).val) = ps :=
    ⟨_, rfl⟩
  have hps : ps.length = millerD w := by rw [← hpsdef]; simp
  have hget : ∀ i < millerD w, ps.getD i 0 = (port i).val := by
    intro i hi
    rw [← hpsdef]
    simp [List.getD_eq_getElem?_getD, hi]
  -- the path nodes are distinct, so their degrees sum to at most `2e`
  have hsumdeg : ∑ i ∈ Finset.range (millerD w), w.1.G.degree (path i) ≤ 2 * millerE w := by
    rw [← Finset.sum_image (f := fun v => w.1.G.degree v) (by
      intro x hx y hy hxy
      have h1 := hdist x (by simp at hx; omega)
      have h2 := hdist y (by simp at hy; omega)
      rw [hxy] at h1
      omega)]
    refine (Finset.sum_le_sum_of_subset (Finset.subset_univ _)).trans ?_
    rw [AdviceGraphFacts.degree_sum]
    exact le_rfl
  have hQ : (∑ i ∈ Finset.range (millerD w), (port i).val / 2 ^ (L + 5)) * 2 ^ (L + 5) ≤
      2 * millerE w := by
    rw [Finset.sum_mul]
    refine le_trans (Finset.sum_le_sum fun i hi => ?_) hsumdeg
    exact (Nat.div_mul_le_self _ _).trans (le_of_lt (hport i (Finset.mem_range.1 hi)).1)
  have hC : 0 < w.2 := by omega
  have h16 : 16 * millerE w < 2 ^ (L + 5) * w.2 := by
    have h1 : millerE w / w.2 < 2 ^ (L + 1) := by
      rw [← hLdef]; exact Nat.lt_pow_succ_log_self (by norm_num) _
    have h2 : millerE w < millerE w / w.2 * w.2 + w.2 := Nat.lt_div_mul_add hC
    have h3 : millerE w < 2 ^ (L + 1) * w.2 := by
      calc millerE w < millerE w / w.2 * w.2 + w.2 := h2
        _ = (millerE w / w.2 + 1) * w.2 := by ring
        _ ≤ 2 ^ (L + 1) * w.2 := Nat.mul_le_mul_right _ h1
    have h4 : 2 ^ (L + 5) = 2 ^ (L + 1) * 16 := by
      rw [show L + 5 = (L + 1) + 4 by omega, pow_add]; norm_num
    rw [h4]
    calc 16 * millerE w < 16 * (2 ^ (L + 1) * w.2) := by omega
      _ = 2 ^ (L + 1) * 16 * w.2 := by ring
  have hQD : ∑ i ∈ Finset.range (millerD w), (port i).val / 2 ^ (L + 5) < millerD w := by
    generalize (∑ i ∈ Finset.range (millerD w), (port i).val / 2 ^ (L + 5)) = Q at hQ ⊢
    have h5 : (8 * Q) * 2 ^ (L + 5) < w.2 * 2 ^ (L + 5) := by
      calc (8 * Q) * 2 ^ (L + 5) = 8 * (Q * 2 ^ (L + 5)) := by ring
        _ ≤ 8 * (2 * millerE w) := Nat.mul_le_mul_left _ hQ
        _ = 16 * millerE w := by ring
        _ < 2 ^ (L + 5) * w.2 := h16
        _ = w.2 * 2 ^ (L + 5) := by ring
    have := Nat.lt_of_mul_lt_mul_right h5
    omega
  refine ⟨xqAdv (L + 5) ps, ?_, ?_⟩
  · have hlen : (xqAdv (L + 5) ps).length = L + 5 + 1 +
        ∑ i ∈ Finset.range (millerD w), ((port i).val / 2 ^ (L + 5) + 1 + (L + 5)) := by
      simp only [xqAdv, List.length_append, List.length_replicate, List.length_cons]
      rw [← hpsdef, xq_len]
      omega
    have hmb : millerTreeBound w =
        millerD w * (L + 1) + Nat.log 2 (Nat.log 2 (millerE w)) := by
      unfold millerTreeBound; rw [hLdef]
    rw [hlen, hmb]
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul]
    have hDL : L ≤ millerD w * L := Nat.le_mul_of_pos_left L (by omega)
    generalize (∑ i ∈ Finset.range (millerD w), (port i).val / 2 ^ (L + 5)) = Q at hQD ⊢
    nlinarith
  · show (Dfs (xqDecode (xqAdv (L + 5) ps)).length
      (fun i _ => [(xqDecode (xqAdv (L + 5) ps)).getD i 0])).Hits w.1 w.2
    rw [xqDecode_adv, hps]
    obtain ⟨hB, j, hj, hm⟩ := hDfs (millerD w) 0 (fun i _ => [ps.getD i 0]) w.1 path port h0 hL
      hdist (fun i hi => ⟨(hport i hi).1, by simp only [List.mem_singleton]; exact (hget i hi).symm, (hport i hi).2⟩)
      (fun i _ => Or.inl fun d => by simp)
    refine ⟨hB, j, hj, hm.trans ?_⟩
    simp only [max_eq_left (Nat.zero_le 1), Nat.mul_one]
    omega

end MobilityMatters.Survey.TreasureHunt.AdviceTreeCore
