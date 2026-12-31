module

public import MobilityMatters.Survey.Rendezvous.Rows.LabelledTaShmaDefs
public import MobilityMatters.Survey.Rendezvous.Rows.UTSHitHalf
public import MobilityMatters.Survey.Rendezvous.Rows.UTSTransport

@[expose] public section

/-! Hub task #2137 piece: universal traversal sequences of length `C (N + 1)^5 (log₂ N + 1)` exist ([Aleliunas1979Random]).

Proof (hub task #2302): ports are drawn uniformly from `Fin N!`, so `p mod d` is uniform for every
degree `d ≤ N`. A walk of `T = 2 (N + 1)^3` steps misses a given node for at most half of the port
sequences (`hit_half`, cover-time bound `2|E|(n-1) < n^3` and Markov), so `k = 3 (N + 1)^2 (log₂ N + 1)`
consecutive blocks miss it for at most a `2^{-k}` fraction (`amplify`). A union bound over the fewer
than `2^k` codes of port graphs with at most `N` nodes and pairs of nodes gives one sequence that works
for all of them (`exists_good_seq`), and `transport` carries an arbitrary connected port graph to a
code on `Fin n`.

| source | Lean name | status |
|---|---|---|
| [Aleliunas1979Random]: a walk of `2 (N+1)^3` steps misses a node for at most half of the port sequences (cover time `2m(n-1) < (N+1)^3`, Markov) | `bad_le` | PROVED |
| fewer than `2^(3 (N+1)^2 (log₂ N + 1))` port-labelled graphs with at most `N` nodes and pairs of nodes | `card_index_lt` | PROVED |
| one port sequence of length `6 (N+1)^5 (log₂ N + 1)` traverses all of them | `exists_good_seq`, `useq_spec` | PROVED |
| [TaShma2014Deterministic] / [Aleliunas1979Random]: universal traversal sequences of length `C (N+1)^5 (log₂ N + 1)` exist | `TaShmaUTS.exists_uts5` | PROVED |

The constants (`C = 6`, `k = 3 (N+1)^2 (log₂ N + 1)` blocks of `2 (N+1)^3` steps) are not optimised;
the row bound `O(n^5 (log₂ λ + 1) (log₂ n + 1)^p)` uses this family only through `IsUTS5`. -/

namespace MobilityMatters.Survey.Rendezvous.Rows.TaShmaUTS

open MobilityMatters.Survey.Rendezvous.Rows.TaShmaDefs

/-! ## The union bound -/

open MobilityMatters.Survey.Rendezvous.Rows.UTSWalk in
/-- Each good code, pair of nodes: few bad sequences. -/
theorem bad_le (N : ℕ) {n : ℕ} (hn : n ≤ N) (c : Code n N) (hc : Good (Nat.factorial N) c)
    (x u : Fin n) :
    2 ^ (3 * (N + 1) ^ 2 * (Nat.log2 N + 1)) *
        avoidCount (stCode (M := Nat.factorial N) c) x u (6 * ((N + 1) ^ 5 * (Nat.log2 N + 1))) ≤
      Nat.factorial N ^ (6 * ((N + 1) ^ 5 * (Nat.log2 N + 1))) := by
  obtain ⟨A, _, hA, hst⟩ := hc
  refine amplify _ x (2 * (N + 1) ^ 3) (fun v => hit_half A hA _ hst x v _ ?_) _ _ ?_ u
  · have : n ^ 3 ≤ (N + 1) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    omega
  · apply le_of_eq; ring

open MobilityMatters.Survey.Rendezvous.Rows.UTSWalk in
/-- The number of (size, code, pair of nodes). -/
theorem card_index_lt (N : ℕ) :
    Fintype.card (Σ n : Fin (N + 1), Code n N × Fin n × Fin n) <
      2 ^ (3 * (N + 1) ^ 2 * (Nat.log2 N + 1)) := by
  have hterm : ∀ n : Fin (N + 1),
      Fintype.card (Code n N × Fin n × Fin n) ≤ (N + 1) ^ (N * N + 2 * N + 2) := by
    intro n
    have hn : (n : ℕ) ≤ N + 1 := n.isLt.le
    have hnN : (n : ℕ) ≤ N := Nat.lt_succ_iff.1 n.isLt
    simp only [Code, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
    have h1 : (N + 1) ^ (n : ℕ) ≤ (N + 1) ^ N := Nat.pow_le_pow_right (by omega) hnN
    have h2 : ((n : ℕ) ^ (N + 1)) ^ (n : ℕ) ≤ ((N + 1) ^ (N + 1)) ^ N :=
      (Nat.pow_le_pow_left (Nat.pow_le_pow_left hn _) _).trans
        (Nat.pow_le_pow_right (Nat.pow_pos (by omega)) hnN)
    have h3 : (n : ℕ) * (n : ℕ) ≤ (N + 1) * (N + 1) := Nat.mul_le_mul hn hn
    calc (N + 1) ^ (n : ℕ) * ((n : ℕ) ^ (N + 1)) ^ (n : ℕ) * ((n : ℕ) * (n : ℕ))
        ≤ (N + 1) ^ N * ((N + 1) ^ (N + 1)) ^ N * ((N + 1) * (N + 1)) := by gcongr
      _ = (N + 1) ^ (N * N + 2 * N + 2) := by
        rw [← pow_mul, ← sq, ← pow_add, ← pow_add]; congr 1; ring
  have hcard : Fintype.card (Σ n : Fin (N + 1), Code n N × Fin n × Fin n) ≤
      (N + 1) ^ (N * N + 2 * N + 3) := by
    rw [Fintype.card_sigma]
    calc ∑ n : Fin (N + 1), Fintype.card (Code n N × Fin n × Fin n)
        ≤ ∑ _n : Fin (N + 1), (N + 1) ^ (N * N + 2 * N + 2) := Finset.sum_le_sum fun n _ => hterm n
      _ = (N + 1) ^ (N * N + 2 * N + 3) := by simp; ring
  have hlog : N + 1 ≤ 2 ^ (Nat.log2 N + 1) := Nat.lt_log2_self
  refine lt_of_le_of_lt hcard ?_
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · norm_num
  calc (N + 1) ^ (N * N + 2 * N + 3) ≤ (2 ^ (Nat.log2 N + 1)) ^ (N * N + 2 * N + 3) :=
        Nat.pow_le_pow_left hlog _
    _ = 2 ^ ((Nat.log2 N + 1) * (N * N + 2 * N + 3)) := by rw [← pow_mul]
    _ < 2 ^ (3 * (N + 1) ^ 2 * (Nat.log2 N + 1)) := by
        apply Nat.pow_lt_pow_right (by norm_num)
        have : N * N + 2 * N + 3 < 3 * (N + 1) ^ 2 := by nlinarith
        nlinarith

open MobilityMatters.Survey.Rendezvous.Rows.UTSWalk in
/-- Union bound: for every `N` there is one port sequence `f` of length `6 (N + 1)^5 (log₂ N + 1)` over `Fin N!` such that, for every `n ≤ N`, every good code `c` of a port graph on `Fin n` and all nodes `x u`, the walk driven by `f` from `x` does not avoid `u` (it reaches `u`). Proved by counting: each (size, code, pair) index has at most a `2^{-K}` fraction of bad sequences (`bad_le`), and there are fewer than `2^K` indices (`card_index_lt`). -/
theorem exists_good_seq (N : ℕ) :
    ∃ f : Fin (6 * ((N + 1) ^ 5 * (Nat.log2 N + 1))) → Fin (Nat.factorial N),
      ∀ n ≤ N, ∀ c : Code n N, Good (Nat.factorial N) c →
        ∀ x u : Fin n, ¬ Avoids (stCode c) x u (List.ofFn f) := by
  classical
  set L := 6 * ((N + 1) ^ 5 * (Nat.log2 N + 1))
  set K := 3 * (N + 1) ^ 2 * (Nat.log2 N + 1)
  set I := Σ n : Fin (N + 1), Code n N × Fin n × Fin n
  let bad : I → Finset (Fin L → Fin (Nat.factorial N)) := fun i =>
    Finset.univ.filter (fun f => Good (Nat.factorial N) i.2.1 ∧
      Avoids (stCode i.2.1) i.2.2.1 i.2.2.2 (List.ofFn f))
  have hbad : ∀ i, 2 ^ K * (bad i).card ≤ Nat.factorial N ^ L := by
    intro i
    by_cases hg : Good (Nat.factorial N) i.2.1
    · refine le_trans (Nat.mul_le_mul_left _ (Finset.card_le_card ?_))
        (bad_le N (Nat.lt_succ_iff.1 i.1.isLt) i.2.1 hg i.2.2.1 i.2.2.2)
      intro f hf
      simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
      exact hf.2
    · have : bad i = ∅ := by
        ext f; simp [bad, hg]
      rw [this]; simp
  have hsum : (Finset.univ.biUnion bad).card < Fintype.card (Fin L → Fin (Nat.factorial N)) := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    have hM : 0 < Nat.factorial N ^ L := Nat.pow_pos (Nat.factorial_pos N)
    have h1 : 2 ^ K * (Finset.univ.biUnion bad).card ≤ Fintype.card I * Nat.factorial N ^ L := by
      calc 2 ^ K * (Finset.univ.biUnion bad).card ≤ 2 ^ K * ∑ i, (bad i).card :=
            Nat.mul_le_mul_left _ Finset.card_biUnion_le
        _ = ∑ i, 2 ^ K * (bad i).card := Finset.mul_sum _ _ _
        _ ≤ ∑ _i : I, Nat.factorial N ^ L := Finset.sum_le_sum fun i _ => hbad i
        _ = Fintype.card I * Nat.factorial N ^ L := by simp
    have h2 : Fintype.card I * Nat.factorial N ^ L < 2 ^ K * Nat.factorial N ^ L :=
      Nat.mul_lt_mul_of_pos_right (card_index_lt N) hM
    exact Nat.lt_of_mul_lt_mul_left (h1.trans_lt h2)
  obtain ⟨f, -, hf⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (t := Finset.univ) (s := Finset.univ.biUnion bad) (by simpa using hsum)
  refine ⟨f, fun n hn c hc x u hav => hf ?_⟩
  refine Finset.mem_biUnion.2 ⟨⟨⟨n, Nat.lt_succ_of_le hn⟩, c, x, u⟩, Finset.mem_univ _, ?_⟩
  simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨hc, hav⟩

open MobilityMatters.Survey.Rendezvous.Rows.UTSWalk in
/-- The sequence of the length `6 (N + 1)^5 (log₂ N + 1)` chosen by the union bound. -/
noncomputable def useq (N : ℕ) : Fin (6 * ((N + 1) ^ 5 * (Nat.log2 N + 1))) → Fin (Nat.factorial N) :=
  Classical.choose (exists_good_seq N)

open MobilityMatters.Survey.Rendezvous.Rows.UTSWalk in
/-- The chosen sequence `useq N` works for every good code of a port graph with `n ≤ N` nodes and every pair of nodes `x u`: the walk it drives from `x` reaches `u`. This is the specification of `useq`, read off `exists_good_seq`. -/
theorem useq_spec (N : ℕ) : ∀ n ≤ N, ∀ c : Code n N, Good (Nat.factorial N) c →
    ∀ x u : Fin n, ¬ Avoids (stCode c) x u (List.ofFn (useq N)) :=
  Classical.choose_spec (exists_good_seq N)

/-- **Universal traversal sequences of length `C (N + 1)^5 (log₂ N + 1)` exist.** -/
theorem exists_uts5 : ∃ (U : ℕ → List ℕ) (C : ℕ), IsUTS5 U C := by
  refine ⟨fun N => (List.ofFn (useq N)).map Fin.val, 6, by norm_num, fun N => by simp, ?_⟩
  intro N V _ D G H compat hconn hN s v
  obtain ⟨e, c, hc, hf⟩ := UTSWalk.transport G H compat hconn N hN (Nat.factorial N)
    (fun d hd hdN => Nat.dvd_factorial hd hdN)
  have hgood := useq_spec N _ hN c hc (e v) (e s)
  simp only [UTSWalk.Avoids, not_forall, not_not] at hgood
  obtain ⟨j, hj, hw⟩ := hgood
  refine ⟨j, by simpa using hj, ?_⟩
  rw [← List.map_take, hf]
  exact (congrArg e.symm hw).trans (e.symm_apply_apply v)

end MobilityMatters.Survey.Rendezvous.Rows.TaShmaUTS
