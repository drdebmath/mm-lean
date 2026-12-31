module

public import MobilityMatters.Theorems.UniversalExploration.Definitions
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section

/-! Hub task #2138 piece: the union bound over port graphs with at most `N` nodes turns the
per-graph cover bound into one exploration sequence of length `O((N + 1)^6)` ([Aleliunas1979Random]). -/

namespace MobilityMatters.Survey.Rendezvous.Rows.KowalskiUXSUnion

open MobilityMatters.Graphs.AgentsRound

/-!
## Status

| source | Lean name | status |
|---|---|---|
| [Aleliunas1979Random], union bound over graphs of at most `N` nodes (given the per-graph cover bound) | `short_uxs_of_cover` | PROVED (CONDITIONAL: the cover bound `hcov`, the statement of sibling `cover_count`) |

Route: a walk depends only on the *behaviour* of the graph (after `V ≃ Fin n`: the degrees, at
most `n` by `nbr_inj`, and the ports); there are fewer than `2 ^ r` behaviours with a start for
`r = (N + 1)(N² + N + 2)`; with `L = N!` each realised behaviour has fewer than `L^M / 2^r` bad
sequences of length `M = r · 2N³ ≤ 4 (N + 1)^6`; so some sequence is good for all of them.
-/

/-- A behaviour on `n` nodes, with a start: the degrees, the port map and the start node. -/
abbrev Beh (n : ℕ) : Type := (Fin n → Fin (n + 1)) × (Fin n → Fin n → Fin n) × Fin n

/-- The behaviours on at most `N` nodes. -/
abbrev Idx (N : ℕ) : Type := Σ n : Fin (N + 1), Beh n

/-- One step of a behaviour on the port `q` (read modulo the degree). -/
def stepB {n : ℕ} (deg : Fin n → Fin (n + 1)) (t : Fin n → Fin n → Fin n) (u : Fin n) (q : ℕ) :
    Fin n :=
  if h : 0 < (deg u : ℕ) then
    t u ⟨q % (deg u : ℕ), lt_of_lt_of_le (Nat.mod_lt _ h) (Nat.lt_succ_iff.mp (deg u).isLt)⟩
  else u

/-- The node a list of ports leads to, in a behaviour. -/
def walkB {n : ℕ} (deg : Fin n → Fin (n + 1)) (t : Fin n → Fin n → Fin n) : Fin n → List ℕ → Fin n
  | u, [] => u
  | u, q :: l => walkB deg t (stepB deg t u q) l

/-- The degrees of a port graph, transported along `e`. -/
def degOf {V : Type} {n D : ℕ} (G : PortGraph V D) (e : V ≃ Fin n) (hdeg : ∀ w, G.degree w ≤ n)
    (i : Fin n) : Fin (n + 1) :=
  ⟨G.degree (e.symm i), Nat.lt_succ_of_le (hdeg _)⟩

/-- The port map of a port graph, transported along `e` (invalid ports stay). -/
def portOf {V : Type} {n D : ℕ} (G : PortGraph V D) (e : V ≃ Fin n) (i j : Fin n) : Fin n :=
  if h : j.val < G.degree (e.symm i) then
    e (G.nbr (e.symm i) ⟨j.val, lt_of_lt_of_le h (G.degree_le _)⟩)
  else i

/-- A node has at most `card V` ports (distinct ports lead to distinct neighbours). -/
theorem degree_le_card {V : Type} [Fintype V] {D : ℕ} (G : PortGraph V D) (w : V) :
    G.degree w ≤ Fintype.card V := by
  have h := Fintype.card_le_of_injective
    (fun i : Fin (G.degree w) => G.nbr w ⟨i.val, lt_of_lt_of_le i.isLt (G.degree_le w)⟩) (by
      intro i j hij
      by_contra hne
      exact G.nbr_inj w _ _ i.isLt j.isLt (fun h => hne (Fin.ext (Fin.mk.inj_iff.1 h))) hij)
  simpa using h

/-- **Following ports in the graph is walking in its behaviour.** -/
theorem follow_eq_walkB {V : Type} {n D : ℕ} (G : PortGraph V D) (e : V ≃ Fin n)
    (hdeg : ∀ w, G.degree w ≤ n) : ∀ (l : List ℕ) (i : Fin n),
    e (DelayRows.follow G (e.symm i) l) = walkB (degOf G e hdeg) (portOf G e) i l
  | [], i => by simp [DelayRows.follow, walkB]
  | p :: l, i => by
    by_cases h0 : 0 < G.degree (e.symm i)
    · have h1 : p % G.degree (e.symm i) < G.degree (e.symm i) := Nat.mod_lt p h0
      have h : p % G.degree (e.symm i) < G.degree (e.symm i) ∧ p % G.degree (e.symm i) < D :=
        ⟨h1, lt_of_lt_of_le h1 (G.degree_le _)⟩
      have hs : stepB (degOf G e hdeg) (portOf G e) i p =
          e (G.nbr (e.symm i) ⟨p % G.degree (e.symm i), h.2⟩) := by
        simp [stepB, degOf, portOf, h0, h1]
      rw [DelayRows.follow, dite_eq_left h, walkB, hs, ← follow_eq_walkB G e hdeg l, Equiv.symm_apply_apply]
    · have h : ¬ (p % G.degree (e.symm i) < G.degree (e.symm i) ∧
          p % G.degree (e.symm i) < D) :=
        fun h => h0 (lt_of_le_of_lt (Nat.zero_le _) h.1)
      have hs : stepB (degOf G e hdeg) (portOf G e) i p = i := by
        simp [stepB, degOf, h0]
      rw [DelayRows.follow, dite_eq_right h, walkB, hs, follow_eq_walkB G e hdeg l]

/-- The prefixes of length `j ≤ m` of a sequence of length `M` are those of its first `m` terms. -/
theorem take_ofFn_pre {M m L : ℕ} (h : m ≤ M) (x : Fin M → Fin L) (j : ℕ) (hj : j ≤ m) :
    (List.ofFn (fun i => (x i : ℕ))).take j =
      (List.ofFn (fun i : Fin m => (x (Fin.castLE h i) : ℕ))).take j := by
  apply List.ext_getElem
  · simp only [List.length_take, List.length_ofFn]; omega
  · intro k h1 h2
    simp

/-- Counting sequences of length `M` by their first `m` terms. -/
theorem card_ext_le {L M m : ℕ} (hm : m ≤ M) (S : Finset (Fin M → Fin L))
    (P : (Fin m → Fin L) → Prop) (hS : ∀ x ∈ S, P (fun i => x (Fin.castLE hm i))) :
    S.card ≤ Nat.card {y // P y} * L ^ (M - m) := by
  classical
  rw [Nat.card_eq_fintype_card, ← Fintype.card_coe S]
  have hL : Fintype.card (Fin (M - m) → Fin L) = L ^ (M - m) := by simp
  rw [← hL, ← Fintype.card_prod]
  refine Fintype.card_le_of_injective
    (fun x => (⟨fun i => x.1 (Fin.castLE hm i), hS x.1 x.2⟩,
      fun i => x.1 ⟨m + i.val, by have := i.isLt; omega⟩)) ?_
  intro x y hxy
  simp only [Prod.mk.injEq, Subtype.mk.injEq] at hxy
  obtain ⟨h1, h2⟩ := hxy
  apply Subtype.ext
  funext k
  have hkM := k.isLt
  by_cases hk : k.val < m
  · exact congrFun h1 ⟨k.val, hk⟩
  · have hk2 : k = ⟨m + (k.val - m), by omega⟩ :=
      Fin.ext (by show k.val = m + (k.val - m); omega)
    rw [hk2]
    exact congrFun h2 ⟨k.val - m, by omega⟩

/-- Every natural number is strictly smaller than `2` raised to itself: `n < 2 ^ n`. -/
theorem lt_two_pow' : ∀ n : ℕ, n < 2 ^ n
  | 0 => by norm_num
  | n + 1 => by rw [pow_succ]; have := lt_two_pow' n; omega

/-- A strict inequality of bases `a < b` yields a strict inequality of positive powers: `a ^ (k + 1) < b ^ (k + 1)` for every `k`. -/
theorem pow_lt_pow_succ' {a b : ℕ} (h : a < b) : ∀ k : ℕ, a ^ (k + 1) < b ^ (k + 1)
  | 0 => by simpa using h
  | k + 1 => by
    rw [pow_succ a (k + 1), pow_succ b (k + 1)]
    calc a ^ (k + 1) * a ≤ a ^ (k + 1) * b := Nat.mul_le_mul le_rfl h.le
      _ < b ^ (k + 1) * b := Nat.mul_lt_mul_of_pos_right (pow_lt_pow_succ' h k) (by omega)

/-- Monotonicity of powers in both the base and the exponent: if `a ≤ b`, `m ≤ n` and `1 ≤ b`, then `a ^ m ≤ b ^ n`. -/
theorem pow_le_both {a b m n : ℕ} (hab : a ≤ b) (hmn : m ≤ n) (hb : 1 ≤ b) : a ^ m ≤ b ^ n :=
  (Nat.pow_le_pow_left hab m).trans (Nat.pow_le_pow_right hb hmn)

/-- **Fewer than `2 ^ r` behaviours with a start.** -/
theorem card_idx_lt (N : ℕ) : Fintype.card (Idx N) < 2 ^ ((N + 1) * (N * N + N + 1 + 1)) := by
  rw [Fintype.card_sigma]
  have hb : ∀ n : Fin (N + 1), Fintype.card (Beh n) ≤ (N + 1) ^ (N * N + N + 1) := by
    intro n
    have hn : (n : ℕ) ≤ N := Nat.lt_succ_iff.mp n.isLt
    simp only [Beh, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
    have h1 : ((n : ℕ) + 1) ^ (n : ℕ) ≤ (N + 1) ^ N := pow_le_both (by omega) hn (by omega)
    have h2 : ((n : ℕ) ^ (n : ℕ)) ^ (n : ℕ) ≤ ((N + 1) ^ N) ^ N :=
      pow_le_both (pow_le_both (by omega) hn (by omega)) hn (Nat.one_le_pow _ _ (Nat.succ_pos N))
    have h3 : (n : ℕ) ≤ N + 1 := by omega
    calc _ ≤ (N + 1) ^ N * (((N + 1) ^ N) ^ N * (N + 1)) := Nat.mul_le_mul h1 (Nat.mul_le_mul h2 h3)
      _ = (N + 1) ^ (N * N + N + 1) := by
        rw [← pow_mul, ← pow_succ, ← pow_add]; ring_nf
  calc ∑ n : Fin (N + 1), Fintype.card (Beh n)
      ≤ ∑ _n : Fin (N + 1), (N + 1) ^ (N * N + N + 1) := Finset.sum_le_sum (fun n _ => hb n)
    _ = (N + 1) * (N + 1) ^ (N * N + N + 1) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    _ = (N + 1) ^ (N * N + N + 1 + 1) := (pow_succ' _ _).symm
    _ < (2 ^ (N + 1)) ^ (N * N + N + 1 + 1) := pow_lt_pow_succ' (lt_two_pow' (N + 1)) _
    _ = 2 ^ ((N + 1) * (N * N + N + 1 + 1)) := (pow_mul _ _ _).symm

/-- Bound on the sequence-length budget used by `short_uxs_of_cover`: `(N + 1) * (N * N + N + 1 + 1) * (2 * N ^ 3) ≤ 4 * (N + 1) ^ 6`. -/
theorem len_bound (N : ℕ) : (N + 1) * (N * N + N + 1 + 1) * (2 * N ^ 3) ≤ 4 * (N + 1) ^ 6 := by
  have h1 : N * N + N + 1 + 1 ≤ 2 * (N + 1) ^ 2 := by nlinarith
  have h2 : N ^ 3 ≤ (N + 1) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  calc (N + 1) * (N * N + N + 1 + 1) * (2 * N ^ 3)
      ≤ (N + 1) * (2 * (N + 1) ^ 2) * (2 * (N + 1) ^ 3) := by gcongr
    _ = 4 * (N + 1) ^ 6 := by ring

open Classical in
/-- The sequences of length `M` that miss a node of the behaviour `b` within the prefix length
`r · 2 n³`. -/
noncomputable def badB (N L M r : ℕ) (b : Idx N) : Finset (Fin M → Fin L) :=
  Finset.univ.filter (fun x => ∃ v : Fin (b.1 : ℕ), ∀ j ≤ r * (2 * (b.1 : ℕ) ^ 3),
    walkB b.2.1 b.2.2.1 b.2.2.2 ((List.ofFn (fun i => (x i : ℕ))).take j) ≠ v)

/-- Arithmetic of the union bound: if `m ≤ M`, `2 ^ a * K ≤ L ^ m` and `c ≤ K * L ^ (M - m)`, then `2 ^ a * c ≤ L ^ M`. -/
theorem mul_bound {a c K L m M : ℕ} (hmM : m ≤ M) (hc : 2 ^ a * K ≤ L ^ m)
    (hcard : c ≤ K * L ^ (M - m)) : 2 ^ a * c ≤ L ^ M := by
  calc 2 ^ a * c ≤ 2 ^ a * (K * L ^ (M - m)) := Nat.mul_le_mul le_rfl hcard
    _ = (2 ^ a * K) * L ^ (M - m) := by ring
    _ ≤ L ^ m * L ^ (M - m) := Nat.mul_le_mul hc le_rfl
    _ = L ^ M := by rw [← pow_add, Nat.add_sub_cancel' hmM]

/-- **Short universal exploration sequences from the cover bound.** -/
theorem short_uxs_of_cover
    (hcov : ∀ {V : Type} [Fintype V] {D : ℕ} (G : PortGraph V D) (H : SimpleGraph V),
      (∀ v w, H.Adj v w ↔ ∃ p : Fin D, p.val < G.degree v ∧ G.nbr v p = w) → H.Connected →
      ∀ (L : ℕ), (∀ d, 1 ≤ d → d ≤ Fintype.card V → d ∣ L) → ∀ (r : ℕ) (s : V),
      2 ^ r * Nat.card {x : Fin (r * (2 * Fintype.card V ^ 3)) → Fin L //
        ∃ v : V, ∀ j ≤ r * (2 * Fintype.card V ^ 3),
          DelayRows.follow G s ((List.ofFn (fun i => (x i : ℕ))).take j) ≠ v}
        ≤ L ^ (r * (2 * Fintype.card V ^ 3))) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ N : ℕ, ∃ u : List ℕ, u.length ≤ C * (N + 1) ^ 6 ∧
      ∀ {V : Type} [Fintype V] {D : ℕ} (G : PortGraph V D) (H : SimpleGraph V),
        (∀ v w, H.Adj v w ↔ ∃ p : Fin D, p.val < G.degree v ∧ G.nbr v p = w) → H.Connected →
        Fintype.card V ≤ N → ∀ s v : V, ∃ j ≤ u.length, DelayRows.follow G s (u.take j) = v := by
  classical
  refine ⟨4, by norm_num, fun N => ?_⟩
  obtain ⟨L, hL, hLpos⟩ : ∃ L : ℕ, (∀ d, 1 ≤ d → d ≤ N → d ∣ L) ∧ 0 < L :=
    ⟨N.factorial, fun d h1 h2 => Nat.dvd_factorial h1 h2, Nat.factorial_pos N⟩
  obtain ⟨r, hI, hlen⟩ : ∃ r, Fintype.card (Idx N) < 2 ^ r ∧ r * (2 * N ^ 3) ≤ 4 * (N + 1) ^ 6 :=
    ⟨_, card_idx_lt N, len_bound N⟩
  obtain ⟨M, hM⟩ : ∃ M, M = r * (2 * N ^ 3) := ⟨_, rfl⟩
  have hLM : 0 < L ^ M := pow_pos hLpos M
  let R : Finset (Idx N) := Finset.univ.filter (fun b => 2 ^ r * (badB N L M r b).card ≤ L ^ M)
  -- the union bound
  obtain ⟨x, hx⟩ : ∃ x : Fin M → Fin L, ∀ b ∈ R, x ∉ badB N L M r b := by
    by_contra hne
    push Not at hne
    have hsub : (Finset.univ : Finset (Fin M → Fin L)) ⊆ R.biUnion (badB N L M r) := by
      intro x _
      obtain ⟨b, hb, hxb⟩ := hne x
      exact Finset.mem_biUnion.2 ⟨b, hb, hxb⟩
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_biUnion_le (s := R) (t := badB N L M r)
    have h3 : 2 ^ r * ∑ b ∈ R, (badB N L M r b).card ≤ R.card * L ^ M := by
      rw [Finset.mul_sum]
      calc ∑ b ∈ R, 2 ^ r * (badB N L M r b).card ≤ ∑ _b ∈ R, L ^ M :=
            Finset.sum_le_sum (fun b hb => (Finset.mem_filter.1 hb).2)
        _ = R.card * L ^ M := by rw [Finset.sum_const, smul_eq_mul]
    have h4 : R.card ≤ Fintype.card (Idx N) := Finset.card_le_univ R
    simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin] at h1
    have h5 : R.card * L ^ M < 2 ^ r * L ^ M :=
      Nat.mul_lt_mul_of_pos_right (lt_of_le_of_lt h4 hI) hLM
    have h6 : 2 ^ r * L ^ M ≤ 2 ^ r * ∑ b ∈ R, (badB N L M r b).card :=
      Nat.mul_le_mul le_rfl (h1.trans h2)
    exact absurd (lt_of_le_of_lt (h6.trans h3) h5) (lt_irrefl _)
  refine ⟨List.ofFn (fun i => (x i : ℕ)), ?_, ?_⟩
  · rw [List.length_ofFn, hM]; exact hlen
  · intro V _ D G H compat conn hVN s v
    have hdeg : ∀ w, G.degree w ≤ Fintype.card V := degree_le_card G
    let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
    let b : Idx N := ⟨⟨Fintype.card V, Nat.lt_succ_of_le hVN⟩, (degOf G e hdeg, portOf G e, e s)⟩
    have hmM : r * (2 * Fintype.card V ^ 3) ≤ M := by
      rw [hM]; exact Nat.mul_le_mul le_rfl (Nat.mul_le_mul le_rfl (Nat.pow_le_pow_left hVN 3))
    have hbR : b ∈ R := by
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
      have hc := hcov G H compat conn L (fun d hd1 hd2 => hL d hd1 (hd2.trans hVN)) r s
      have hS : ∀ x ∈ badB N L M r b,
          (fun y : Fin (r * (2 * Fintype.card V ^ 3)) → Fin L =>
            ∃ v : V, ∀ j ≤ r * (2 * Fintype.card V ^ 3),
              DelayRows.follow G s ((List.ofFn (fun i => (y i : ℕ))).take j) ≠ v)
            (fun i => x (Fin.castLE hmM i)) := by
        intro x hx'
        obtain ⟨w, hw⟩ := (Finset.mem_filter.1 hx').2
        refine ⟨e.symm w, fun j hj heq => hw j hj ?_⟩
        have hl := take_ofFn_pre hmM x j hj
        have h1 := follow_eq_walkB G e hdeg ((List.ofFn fun i => (x i : ℕ)).take j) (e s)
        rw [Equiv.symm_apply_apply] at h1
        exact h1.symm.trans ((congrArg (fun l => e (DelayRows.follow G s l)) hl).trans
          ((congrArg e heq).trans (e.apply_symm_apply w)))
      exact mul_bound hmM hc (card_ext_le hmM _ _ hS)
    have hxb : ∀ w : Fin (Fintype.card V), ∃ j ≤ r * (2 * Fintype.card V ^ 3),
        walkB (degOf G e hdeg) (portOf G e) (e s) ((List.ofFn fun i => (x i : ℕ)).take j) = w := by
      intro w
      by_contra hcon
      push Not at hcon
      exact hx b hbR (Finset.mem_filter.2 ⟨Finset.mem_univ _, w, hcon⟩)
    obtain ⟨j, hj, hjv⟩ := hxb (e v)
    refine ⟨j, ?_, ?_⟩
    · rw [List.length_ofFn]; exact hj.trans hmM
    · have h1 := follow_eq_walkB G e hdeg ((List.ofFn fun i => (x i : ℕ)).take j) (e s)
      rw [Equiv.symm_apply_apply] at h1
      exact e.injective (h1.trans hjv)

end MobilityMatters.Survey.Rendezvous.Rows.KowalskiUXSUnion
