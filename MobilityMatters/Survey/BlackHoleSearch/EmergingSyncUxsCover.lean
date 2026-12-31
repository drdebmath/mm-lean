module

public import MobilityMatters.Papers.BlackHoleModel

@[expose] public section

/-!
# Offset sequences that miss a node (stub of hub task 448 A1)

`cstep` and `cwalk` are the one definition of the walk ruled by the offsets (the offset rule
`(e + β) mod degree`, [Kaur2026Black] §3, p. 19); `EmergingSyncUxs.uxsStep` and
`EmergingSyncUxs.uxsWalk` are abbreviations of them (hub task 489), so that the counting files
need not import the parent file.  `CUniversal` is `EmergingSyncUxs.Universal` stated with them.

| source | Lean name | status |
|---|---|---|
| Aleliunas et al. 1979 (cover time `2m(n-1)`), via [Kaur2026Black] p. 20 | `hit_count` | PROVED |

Proof route (counting, no measure theory): `ccnt_eq` shows that the number of failing offset
sequences of length `L` is `(n!)^L * cq L x`, where `cq` is the survival probability of the simple
random walk on nodes (`d ∣ n!`, so an offset uniform in `[0, n!)` gives a uniform port, whatever the
entry port is: `csum_step`). The truncated hitting time `cH T v = ∑_{t<T} cq t v` satisfies the
neighbour identity (`cH_nbr_sum`, by double counting over darts `cdc`), the triangle inequality
(`cH_tri`) and, along a path of length `< n` (`cH_walk`), the bound `n³` (`cH_le`). Markov gives
`cq (2 n³) ≤ 1/2` (`cq_half`) and the recursion gives `cq (2 n³ r) ≤ 2^-r` (`cq_shift`,
`cq_blocks`).
-/

namespace MobilityMatters.Survey.BlackHoleSearch.EmergingSyncUxsCover

open MobilityMatters.Graphs.AgentsRound MobilityMatters.Papers.BlackHoleModel

/-- One step of the walk ruled by the offset `β`. -/
def cstep {V : Type*} {D : ℕ} (G : PortGraph V D) (s : V × ℕ) (β : ℕ) : V × ℕ :=
  if h : 0 < G.degree s.1 then
    (G.nbr s.1 ⟨(s.2 + β) % G.degree s.1,
        lt_of_lt_of_le (Nat.mod_lt _ h) (G.degree_le s.1)⟩,
      (G.rev s.1 ⟨(s.2 + β) % G.degree s.1,
        lt_of_lt_of_le (Nat.mod_lt _ h) (G.degree_le s.1)⟩).val)
  else s

/-- The states of the walk from `s` ruled by the offsets `L`. -/
def cwalk {V : Type*} {D : ℕ} (G : PortGraph V D) : V × ℕ → List ℕ → List (V × ℕ)
  | s, [] => [s]
  | s, β :: L => s :: cwalk G (cstep G s β) L

/-- `L` is universal for `n` nodes: it visits every node of every simple 2-connected port graph
on `Fin n`, from every node and every entry port. -/
def CUniversal (n : ℕ) (L : List ℕ) : Prop :=
  ∀ (D : ℕ) (G : PortGraph (Fin n) D), NoLoops G → TwoConnected G →
    ∀ (x : Fin n) (e : ℕ) (y : Fin n), ∃ s ∈ cwalk G (x, e) L, s.1 = y

/-! ### Ports, darts and the graph of adjacencies -/

/-- The port `p < degree v` as an element of `Fin D`. -/
def cpt {V : Type*} {D : ℕ} (G : PortGraph V D) (v : V) (p : Fin (G.degree v)) : Fin D :=
  ⟨p.val, lt_of_lt_of_le p.isLt (G.degree_le v)⟩

/-- The neighbour reached through the port `p < degree v`. -/
def cnb {V : Type*} {D : ℕ} (G : PortGraph V D) (v : V) (p : Fin (G.degree v)) : V :=
  G.nbr v (cpt G v p)

/-- Starting from `(x, e)`, one `cstep` with offset `b` moves to the neighbour reached through the port `(e + b) % G.degree x` (as a `Fin (G.degree x)`, via `cnb`). The hypothesis `hd : 0 < G.degree x` makes the modulus nonzero, so the port index is well defined. -/
theorem cstep_fst {V : Type*} {D : ℕ} (G : PortGraph V D) (x : V) (e b : ℕ)
    (hd : 0 < G.degree x) :
    (cstep G (x, e) b).1 = cnb G x ⟨(e + b) % G.degree x, Nat.mod_lt _ hd⟩ := by
  simp [cstep, hd, cnb, cpt]

/-- Every node of a port graph on `Fin n` has degree at most `n`: distinct ports of `v` lead to distinct neighbours (`G.nbr_inj`, via `cnb`/`cpt`), so the degree counts injectively into the `n` nodes. -/
theorem cdeg_le {n D : ℕ} (G : PortGraph (Fin n) D) (v : Fin n) : G.degree v ≤ n := by
  have hinj : Function.Injective (fun p : Fin (G.degree v) => cnb G v p) := by
    intro p q h
    by_contra hne
    have hne' : cpt G v p ≠ cpt G v q := fun h' =>
      hne (Fin.ext (by have := congrArg Fin.val h'; simpa [cpt] using this))
    have h' : cnb G v p = cnb G v q := h
    exact G.nbr_inj v (cpt G v p) (cpt G v q) p.isLt q.isLt hne' h'
  simpa using Fintype.card_le_of_injective _ hinj

/-- If `v` has positive degree, `G.degree v` divides `n!`. This follows from `cdeg_le` (the degree is at most `n`) and positivity, since every positive integer at most `n` divides `n!`. -/
theorem cdeg_dvd {n D : ℕ} (G : PortGraph (Fin n) D) (v : Fin n) (hd : 0 < G.degree v) :
    G.degree v ∣ Nat.factorial n :=
  Nat.dvd_factorial hd (cdeg_le G v)

/-- Adjacency is symmetric: if `h : Adj G a b`, witnessed by a port `p` at `a`, then the reverse port `G.rev a p` witnesses `Adj G b a`. -/
theorem cadj_symm {V : Type*} {D : ℕ} (G : PortGraph V D) {a b : V} (h : Adj G a b) :
    Adj G b a := by
  obtain ⟨p, hp, hab⟩ := h
  subst hab
  exact ⟨G.rev a p, G.rev_valid a p hp, G.rev_spec a p hp⟩

/-- If `h : Adj G w v`, then `v` is the neighbour of `w` through some port `p : Fin (G.degree w)`, namely the witness port of `h` reindexed as a `Fin (G.degree w)` and read through `cnb`. -/
theorem cadj_port {V : Type*} {D : ℕ} (G : PortGraph V D) {w v : V} (h : Adj G w v) :
    ∃ p : Fin (G.degree w), cnb G w p = v := by
  obtain ⟨p, hp, h⟩ := h
  exact ⟨⟨p.val, hp⟩, by simpa [cnb, cpt] using h⟩

/-- The simple graph of the adjacencies. -/
abbrev cgr {n D : ℕ} (G : PortGraph (Fin n) D) : SimpleGraph (Fin n) :=
  SimpleGraph.fromRel fun a b => Adj G a b

/-- An edge of the simple graph `cgr G` is exactly a `G`-adjacency in both directions: `(cgr G).Adj a b` holds when `Adj G a b` or `Adj G b a` holds, and `cadj_symm` turns either into the pair `Adj G a b ∧ Adj G b a`. -/
theorem cgr_adj {n D : ℕ} (G : PortGraph (Fin n) D) {a b : Fin n} (h : (cgr G).Adj a b) :
    Adj G a b ∧ Adj G b a := by
  rcases (SimpleGraph.fromRel_adj _ a b).1 h with ⟨_, h1 | h1⟩
  · exact ⟨h1, cadj_symm G h1⟩
  · exact ⟨cadj_symm G h1, h1⟩

/-- A chain of `Adj G`-steps between nodes all distinct from `z` (each step `a ≠ z ∧ c ≠ z ∧ Adj G a c`, i.e. a path in `G` with `z` removed) gives reachability in the simple graph `cgr G`, for any endpoints `a b`. Uses `NoLoops G` only to rule out a one-step chain ending at its own start, so each step is a genuine `cgr`-edge. -/
theorem cgr_reach_aux {n D : ℕ} (G : PortGraph (Fin n) D) (hnl : NoLoops G) (z a : Fin n) :
    ∀ b, Relation.ReflTransGen (fun a c => a ≠ z ∧ c ≠ z ∧ Adj G a c) a b →
      (cgr G).Reachable a b := by
  intro b hr
  induction hr with
  | refl => exact SimpleGraph.Reachable.refl _
  | @tail b' c _ hstep ih =>
    obtain ⟨_, _, hadj⟩ := hstep
    have hne : b' ≠ c := by
      obtain ⟨p, hp, h⟩ := hadj
      intro hbc
      exact hnl b' p hp (h.trans hbc.symm)
    exact ih.trans (SimpleGraph.Adj.reachable ((SimpleGraph.fromRel_adj _ b' c).2 ⟨hne, Or.inl hadj⟩))

/-- In a loopless 2-connected port graph on `Fin n`, every two nodes `a b` are reachable from each other in the simple graph `cgr G`. For `a = b` this is reflexivity; otherwise `TwoConnected G` supplies a third node `z` distinct from both (using the `3 ≤ n` part) and a `z`-avoiding adjacency chain, which `cgr_reach_aux` converts to reachability. -/
theorem cgr_reach {n D : ℕ} (G : PortGraph (Fin n) D) (hnl : NoLoops G) (h2 : TwoConnected G)
    (a b : Fin n) : (cgr G).Reachable a b := by
  by_cases hab : a = b
  · subst hab
    exact SimpleGraph.Reachable.refl _
  · obtain ⟨z, hza, hzb⟩ : ∃ z : Fin n, z ≠ a ∧ z ≠ b := by
      by_contra hcon
      push Not at hcon
      have hsub : (Finset.univ : Finset (Fin n)) ⊆ {a, b} := by
        intro z _
        by_cases h : z = a
        · simp [h]
        · simp [hcon z h]
      have h1 := Finset.card_le_card hsub
      have h3 : ({a, b} : Finset (Fin n)).card ≤ 2 := Finset.card_le_two
      have h4 := h2.1
      rw [Finset.card_univ, Fintype.card_fin] at h1
      rw [Fintype.card_fin] at h4
      omega
    exact cgr_reach_aux G hnl z a b (h2.2 z a b (Ne.symm hza) (Ne.symm hzb))

/-- Every node of a loopless 2-connected port graph has positive degree: pick `w ≠ v` (possible since `TwoConnected G` gives `3 ≤ n`), take a `cgr`-path from `v` to `w`, and its first edge is a `G`-adjacency out of `v`, witnessed by a port with value below `G.degree v`. -/
theorem cdeg_pos {n D : ℕ} (G : PortGraph (Fin n) D) (hnl : NoLoops G) (h2 : TwoConnected G)
    (v : Fin n) : 0 < G.degree v := by
  obtain ⟨w, hw⟩ : ∃ w : Fin n, w ≠ v := by
    apply Fintype.exists_ne_of_one_lt_card
    have h4 := h2.1
    rw [Fintype.card_fin] at h4 ⊢
    omega
  obtain ⟨p⟩ := cgr_reach G hnl h2 v w
  cases p with
  | nil => exact absurd rfl hw
  | cons h _ =>
    obtain ⟨h1, _⟩ := cgr_adj G h
    obtain ⟨q, hq, _⟩ := h1
    exact lt_of_le_of_lt (Nat.zero_le _) hq

/-! ### The survival probability of the walk on nodes -/

/-- The probability that the simple random walk on nodes from `v` has not visited `y` during `L`
steps (the state is only a node: the offset makes the port uniform). -/
noncomputable def cq {n D : ℕ} (G : PortGraph (Fin n) D) (y : Fin n) : ℕ → Fin n → ℝ
  | 0, v => if v = y then 0 else 1
  | L + 1, v => if v = y then 0 else
      (1 / (G.degree v : ℝ)) * ∑ p : Fin (G.degree v), cq G y L (cnb G v p)

/-- Unfolding one step of the survival probability `cq G y` at `(L + 1, v)`: it is `0` if `v = y`, and otherwise the average, over all ports `p : Fin (G.degree v)`, of `cq G y L (cnb G v p)` — the probability of still avoiding `y` after one uniform-port step. -/
theorem cq_succ {n D : ℕ} (G : PortGraph (Fin n) D) (y : Fin n) (L : ℕ) (v : Fin n) :
    cq G y (L + 1) v =
      if v = y then 0 else
        (1 / (G.degree v : ℝ)) * ∑ p : Fin (G.degree v), cq G y L (cnb G v p) := by
  rfl

/-- The survival probability starting at the target itself is `0` at every length `L`: `cq G y L y = 0`, since the walk has already visited `y`. -/
theorem cq_y {n D : ℕ} (G : PortGraph (Fin n) D) (y : Fin n) (L : ℕ) : cq G y L y = 0 := by
  cases L <;> simp [cq]

/-- At length `0`, starting from `v ≠ y` the walk has not visited `y`, so the survival probability is `1`: `cq G y 0 v = 1`. -/
theorem cq_zero_ne {n D : ℕ} (G : PortGraph (Fin n) D) (y v : Fin n) (h : v ≠ y) :
    cq G y 0 v = 1 := by
  simp [cq, h]

theorem cq_bounds {n D : ℕ} (G : PortGraph (Fin n) D) (y : Fin n) :
    ∀ (L : ℕ) (v : Fin n), 0 ≤ cq G y L v ∧ cq G y L v ≤ 1 := by
  intro L
  induction L with
  | zero =>
    intro v
    by_cases hv : v = y
    · simp [cq, hv]
    · simp [cq, hv]
  | succ L ih =>
    intro v
    rw [cq_succ G y L v]
    by_cases hv : v = y
    · simp [hv]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hv)]
      have hsum0 : 0 ≤ ∑ p : Fin (G.degree v), cq G y L (cnb G v p) :=
        Finset.sum_nonneg fun p _ => (ih _).1
      have hsum1 : ∑ p : Fin (G.degree v), cq G y L (cnb G v p) ≤ G.degree v := by
        calc ∑ p : Fin (G.degree v), cq G y L (cnb G v p)
            ≤ ∑ p : Fin (G.degree v), (1 : ℝ) := Finset.sum_le_sum fun p _ => (ih _).2
          _ = G.degree v := by simp
      constructor
      · exact mul_nonneg (by positivity) hsum0
      · rcases Nat.eq_zero_or_pos (G.degree v) with h0 | hpos
        · have : (1 / (G.degree v : ℝ)) = 0 := by rw [h0]; simp
          rw [this]; simp
        · have hd : (0 : ℝ) < G.degree v := by exact_mod_cast hpos
          calc 1 / (G.degree v : ℝ) * ∑ p : Fin (G.degree v), cq G y L (cnb G v p)
              ≤ 1 / (G.degree v : ℝ) * (G.degree v : ℝ) :=
                mul_le_mul_of_nonneg_left hsum1 (by positivity)
            _ = 1 := by field_simp

theorem cq_succ_le {n D : ℕ} (G : PortGraph (Fin n) D) (y : Fin n) :
    ∀ (L : ℕ) (v : Fin n), cq G y (L + 1) v ≤ cq G y L v := by
  intro L
  induction L with
  | zero =>
    intro v
    by_cases hv : v = y
    · simp [hv, cq_y]
    · rw [cq_zero_ne G y v hv]
      exact (cq_bounds G y 1 v).2
  | succ L ih =>
    intro v
    rw [cq_succ G y (L + 1) v, cq_succ G y L v]
    by_cases hv : v = y
    · simp [hv]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hv), ite_eq_right_of_eq_false _ _ (eq_false hv)]
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ => ih _) (by positivity)

theorem cq_anti {n D : ℕ} (G : PortGraph (Fin n) D) (y v : Fin n) :
    Antitone fun L => cq G y L v :=
  antitone_nat_of_succ_le fun L => cq_succ_le G y L v

/-- Block lemma: if `M` steps from every node survive with probability at most `c`, then
`L + M` steps survive with probability at most `c` times that of `L` steps. -/
theorem cq_shift {n D : ℕ} (G : PortGraph (Fin n) D) (y : Fin n) (M : ℕ) (c : ℝ)
    (hc : ∀ v, cq G y M v ≤ c) : ∀ (L : ℕ) (v : Fin n), cq G y (L + M) v ≤ c * cq G y L v := by
  intro L
  induction L with
  | zero =>
    intro v
    rw [Nat.zero_add]
    by_cases hv : v = y
    · simp [hv, cq_y]
    · rw [cq_zero_ne G y v hv, mul_one]
      exact hc v
  | succ L ih =>
    intro v
    have e : L + 1 + M = (L + M) + 1 := by omega
    rw [e, cq_succ G y (L + M) v, cq_succ G y L v]
    by_cases hv : v = y
    · simp [hv]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hv), ite_eq_right_of_eq_false _ _ (eq_false hv)]
      calc 1 / (G.degree v : ℝ) * ∑ p : Fin (G.degree v), cq G y (L + M) (cnb G v p)
          ≤ 1 / (G.degree v : ℝ) * ∑ p : Fin (G.degree v), c * cq G y L (cnb G v p) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ => ih _) (by positivity)
        _ = c * (1 / (G.degree v : ℝ) * ∑ p : Fin (G.degree v), cq G y L (cnb G v p)) := by
            rw [← Finset.mul_sum]; ring

theorem cq_blocks {n D : ℕ} (G : PortGraph (Fin n) D) (y : Fin n) (M : ℕ) (c : ℝ)
    (hc0 : 0 ≤ c) (hc : ∀ v, cq G y M v ≤ c) :
    ∀ (r : ℕ) (v : Fin n), cq G y (M * r) v ≤ c ^ r := by
  intro r
  induction r with
  | zero =>
    intro v
    rw [Nat.mul_zero, pow_zero]
    exact (cq_bounds G y 0 v).2
  | succ r ih =>
    intro v
    rw [Nat.mul_succ, pow_succ]
    calc cq G y (M * r + M) v ≤ c * cq G y (M * r) v := cq_shift G y M c hc _ v
      _ ≤ c * c ^ r := mul_le_mul_of_nonneg_left (ih v) hc0
      _ = c ^ r * c := mul_comm _ _

/-! ### The truncated hitting time -/

/-- The expected number of steps before the first visit of `y`, truncated at `T`. -/
noncomputable def cH {n D : ℕ} (G : PortGraph (Fin n) D) (y : Fin n) (T : ℕ) (v : Fin n) : ℝ :=
  ∑ t ∈ Finset.range T, cq G y t v

theorem cH_nonneg {n D : ℕ} (G : PortGraph (Fin n) D) (y : Fin n) (T : ℕ) (v : Fin n) :
    0 ≤ cH G y T v :=
  Finset.sum_nonneg fun t _ => (cq_bounds G y t v).1

theorem cH_y {n D : ℕ} (G : PortGraph (Fin n) D) (y : Fin n) (T : ℕ) : cH G y T y = 0 :=
  Finset.sum_eq_zero fun t _ => cq_y G y t

theorem cH_mono {n D : ℕ} (G : PortGraph (Fin n) D) (y : Fin n) (T : ℕ) (v : Fin n) :
    cH G y T v ≤ cH G y (T + 1) v := by
  unfold cH
  rw [Finset.sum_range_succ]
  linarith [(cq_bounds G y T v).1]

theorem cH_succ {n D : ℕ} (G : PortGraph (Fin n) D) (y : Fin n) (T : ℕ) (v : Fin n) :
    cH G y (T + 1) v =
      if v = y then 0 else
        1 + (1 / (G.degree v : ℝ)) * ∑ p : Fin (G.degree v), cH G y T (cnb G v p) := by
  unfold cH
  rw [Finset.sum_range_succ']
  by_cases h : v = y
  · simp [h, cq_y]
  · have e1 : ∀ t, cq G y (t + 1) v =
        (1 / (G.degree v : ℝ)) * ∑ p : Fin (G.degree v), cq G y t (cnb G v p) :=
      fun t => by rw [cq_succ, ite_eq_right_of_eq_false _ _ (eq_false h)]
    have e0 : cq G y 0 v = 1 := cq_zero_ne G y v h
    simp only [e1, e0, h, ↓reduceIte]
    rw [← Finset.mul_sum, Finset.sum_comm]
    ring

theorem cH_tri {n D : ℕ} (G : PortGraph (Fin n) D) (hpos : ∀ v, 0 < G.degree v) (y w : Fin n) :
    ∀ (T : ℕ) (v : Fin n), cH G y T v ≤ cH G w T v + cH G y T w := by
  intro T
  induction T with
  | zero => intro v; simp [cH]
  | succ T ih =>
    intro v
    by_cases hvy : v = y
    · have a1 := cH_y G y (T + 1)
      have a2 := cH_nonneg G w (T + 1) y
      have a3 := cH_nonneg G y (T + 1) w
      rw [hvy]
      linarith
    · by_cases hvw : v = w
      · have a1 := cH_y G w (T + 1)
        rw [hvw]
        linarith
      · rw [cH_succ G y T v, ite_eq_right_of_eq_false _ _ (eq_false hvy), cH_succ G w T v, ite_eq_right_of_eq_false _ _ (eq_false hvw)]
        have hd : (0 : ℝ) < G.degree v := by exact_mod_cast hpos v
        have hs : ∑ p : Fin (G.degree v), cH G y T (cnb G v p)
            ≤ ∑ p : Fin (G.degree v), (cH G w T (cnb G v p) + cH G y T w) :=
          Finset.sum_le_sum fun p _ => ih _
        rw [Finset.sum_add_distrib] at hs
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
        have h1 := mul_le_mul_of_nonneg_left hs (le_of_lt (one_div_pos.2 hd))
        have h2 : 1 / (G.degree v : ℝ) *
            (∑ p : Fin (G.degree v), cH G w T (cnb G v p) + (G.degree v : ℝ) * cH G y T w)
            = 1 / (G.degree v : ℝ) * ∑ p : Fin (G.degree v), cH G w T (cnb G v p)
              + cH G y T w := by
          field_simp
        have h3 := cH_mono G y T w
        linarith

/-! ### Double counting over darts -/

/-- The dart `(v, p)` goes to the opposite dart `(nbr v p, rev v p)`. -/
def cdart {n D : ℕ} (G : PortGraph (Fin n) D) :
    (Σ v : Fin n, Fin (G.degree v)) → (Σ v : Fin n, Fin (G.degree v)) :=
  fun x => ⟨cnb G x.1 x.2,
    ⟨(G.rev x.1 (cpt G x.1 x.2)).val, G.rev_valid x.1 (cpt G x.1 x.2) x.2.isLt⟩⟩

theorem cdart_inj {n D : ℕ} (G : PortGraph (Fin n) D) : Function.Injective (cdart G) := by
  rintro ⟨v, p⟩ ⟨v', p'⟩ h
  simp only [cdart, Sigma.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  have h3 : G.rev v (cpt G v p) = G.rev v' (cpt G v' p') := by
    apply Fin.ext
    have := (Fin.heq_ext_iff (by rw [h1])).1 h2
    simpa using this
  have hv : v = v' := by
    have a1 := G.rev_spec v (cpt G v p) p.isLt
    have a2 := G.rev_spec v' (cpt G v' p') p'.isLt
    have h1' : G.nbr v (cpt G v p) = G.nbr v' (cpt G v' p') := h1
    calc v = G.nbr (G.nbr v (cpt G v p)) (G.rev v (cpt G v p)) := a1.symm
      _ = G.nbr (G.nbr v' (cpt G v' p')) (G.rev v' (cpt G v' p')) := by rw [h3, h1']
      _ = v' := a2
  subst hv
  have hp : p = p' := by
    by_contra hne
    have hne' : cpt G v p ≠ cpt G v p' := fun h' =>
      hne (Fin.ext (by have := congrArg Fin.val h'; simpa [cpt] using this))
    exact G.nbr_inj v _ _ p.isLt p'.isLt hne' h1
  subst hp
  rfl

theorem cdc {n D : ℕ} (G : PortGraph (Fin n) D) (g : Fin n → ℝ) :
    ∑ v : Fin n, ∑ p : Fin (G.degree v), g (cnb G v p)
      = ∑ v : Fin n, (G.degree v : ℝ) * g v := by
  have e1 : ∀ f : (Σ v : Fin n, Fin (G.degree v)) → ℝ,
      ∑ v : Fin n, ∑ p : Fin (G.degree v), f ⟨v, p⟩ = ∑ x : (Σ v : Fin n, Fin (G.degree v)), f x := by
    intro f
    exact (Finset.sum_sigma Finset.univ (fun v => (Finset.univ : Finset (Fin (G.degree v)))) f).symm
  have hbij : Function.Bijective (cdart G) := Finite.injective_iff_bijective.1 (cdart_inj G)
  have hR : ∀ v : Fin n, (G.degree v : ℝ) * g v = ∑ _p : Fin (G.degree v), g v := by
    intro v; simp
  calc ∑ v : Fin n, ∑ p : Fin (G.degree v), g (cnb G v p)
      = ∑ x : (Σ v : Fin n, Fin (G.degree v)), g (cnb G x.1 x.2) :=
        e1 (fun x => g (cnb G x.1 x.2))
    _ = ∑ x : (Σ v : Fin n, Fin (G.degree v)), g x.1 :=
        Fintype.sum_bijective (cdart G) hbij _ _ (fun x => rfl)
    _ = ∑ v : Fin n, ∑ _p : Fin (G.degree v), g v := (e1 (fun x => g x.1)).symm
    _ = ∑ v : Fin n, (G.degree v : ℝ) * g v := Finset.sum_congr rfl fun v _ => (hR v).symm

theorem cdeg_sum_le {n D : ℕ} (G : PortGraph (Fin n) D) :
    ∑ v : Fin n, (G.degree v : ℝ) ≤ n * n := by
  calc ∑ v : Fin n, (G.degree v : ℝ) ≤ ∑ _v : Fin n, (n : ℝ) :=
        Finset.sum_le_sum fun v _ => by exact_mod_cast cdeg_le G v
    _ = n * n := by simp

/-- Neighbour identity (as an inequality), truncated: the hitting times of the neighbours of `y`
add up to at most the sum of the degrees. -/
theorem cH_nbr_sum {n D : ℕ} (G : PortGraph (Fin n) D) (hpos : ∀ v, 0 < G.degree v) (y : Fin n)
    (T : ℕ) :
    ∑ p : Fin (G.degree y), cH G y T (cnb G y p) ≤ ∑ v : Fin n, (G.degree v : ℝ) := by
  obtain ⟨F, hF⟩ : ∃ F : Fin n → ℝ,
      ∀ v, F v = ∑ p : Fin (G.degree v), cH G y T (cnb G v p) := ⟨_, fun v => rfl⟩
  have hdc : ∑ v : Fin n, F v = ∑ v : Fin n, (G.degree v : ℝ) * cH G y T v := by
    simp only [hF]
    exact cdc G (cH G y T)
  have hle : ∑ v : Fin n, (G.degree v : ℝ) * cH G y T v
      ≤ ∑ v : Fin n, (G.degree v : ℝ) * cH G y (T + 1) v :=
    Finset.sum_le_sum fun v _ =>
      mul_le_mul_of_nonneg_left (cH_mono G y T v) (Nat.cast_nonneg _)
  have hrel : ∀ v ∈ (Finset.univ : Finset (Fin n)).erase y,
      (G.degree v : ℝ) * cH G y (T + 1) v = G.degree v + F v := by
    intro v hv
    have hvy : v ≠ y := Finset.ne_of_mem_erase hv
    have hd : (0 : ℝ) < G.degree v := by exact_mod_cast hpos v
    rw [cH_succ G y T v, ite_eq_right_of_eq_false _ _ (eq_false hvy), hF v, mul_add, mul_one, ← mul_assoc,
      mul_one_div_cancel hd.ne', one_mul]
  have hy : (G.degree y : ℝ) * cH G y (T + 1) y = 0 := by rw [cH_y]; ring
  have hA : ∑ v : Fin n, (G.degree v : ℝ) * cH G y (T + 1) v
      = ∑ v ∈ (Finset.univ : Finset (Fin n)).erase y, ((G.degree v : ℝ) + F v) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ y), hy, zero_add]
    exact Finset.sum_congr rfl hrel
  have hB : ∑ v : Fin n, F v
      = F y + ∑ v ∈ (Finset.univ : Finset (Fin n)).erase y, F v :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ y)).symm
  have hC : ∑ v ∈ (Finset.univ : Finset (Fin n)).erase y, ((G.degree v : ℝ) + F v)
      = ∑ v ∈ (Finset.univ : Finset (Fin n)).erase y, (G.degree v : ℝ)
        + ∑ v ∈ (Finset.univ : Finset (Fin n)).erase y, F v := Finset.sum_add_distrib
  have hD : ∑ v ∈ (Finset.univ : Finset (Fin n)).erase y, (G.degree v : ℝ)
      ≤ ∑ v : Fin n, (G.degree v : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
      (fun _ _ _ => Nat.cast_nonneg _)
  linarith [hF y]

theorem cH_adj_le {n D : ℕ} (G : PortGraph (Fin n) D) (hpos : ∀ v, 0 < G.degree v)
    (y v : Fin n) (hv : Adj G y v) (T : ℕ) : cH G y T v ≤ n * n := by
  obtain ⟨p, hp⟩ := cadj_port G hv
  have h1 : cH G y T (cnb G y p) ≤ ∑ q : Fin (G.degree y), cH G y T (cnb G y q) :=
    Finset.single_le_sum (f := fun q => cH G y T (cnb G y q))
      (fun q _ => cH_nonneg G y T _) (Finset.mem_univ p)
  rw [hp] at h1
  exact h1.trans ((cH_nbr_sum G hpos y T).trans (cdeg_sum_le G))

theorem cH_walk {n D : ℕ} (G : PortGraph (Fin n) D) (hpos : ∀ v, 0 < G.degree v) (T : ℕ) :
    ∀ {a b : Fin n} (p : (cgr G).Walk a b), cH G b T a ≤ p.length * ((n : ℝ) * n) := by
  intro a b p
  induction p with
  | nil => simp [cH_y]
  | cons h p ih =>
    rename_i u v w
    have hadj : Adj G v u := (cgr_adj G h).2
    have h1 := cH_adj_le G hpos v u hadj T
    have h2 := cH_tri G hpos w v T u
    simp only [SimpleGraph.Walk.length_cons]
    push_cast
    linarith

theorem cH_le {n D : ℕ} (G : PortGraph (Fin n) D) (hnl : NoLoops G) (h2 : TwoConnected G)
    (hpos : ∀ v, 0 < G.degree v) (y x : Fin n) (T : ℕ) : cH G y T x ≤ (n : ℝ) ^ 3 := by
  obtain ⟨p⟩ := cgr_reach G hnl h2 x y
  have hlen : p.bypass.length < n := by
    simpa using p.bypass_isPath.length_lt
  have hw := cH_walk G hpos T p.bypass
  have hlen' : (p.bypass.length : ℝ) ≤ n := by exact_mod_cast hlen.le
  calc cH G y T x ≤ p.bypass.length * ((n : ℝ) * n) := hw
    _ ≤ n * ((n : ℝ) * n) := by gcongr
    _ = (n : ℝ) ^ 3 := by ring

theorem cq_half {n D : ℕ} (G : PortGraph (Fin n) D) (hnl : NoLoops G) (h2 : TwoConnected G)
    (hpos : ∀ v, 0 < G.degree v) (y v : Fin n) : cq G y (2 * n ^ 3) v ≤ 1 / 2 := by
  have h3 : 3 ≤ n := by
    have := h2.1
    rwa [Fintype.card_fin] at this
  have hn : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn3 : (0 : ℝ) < (n : ℝ) ^ 3 := by positivity
  have hH := cH_le G hnl h2 hpos y v (2 * n ^ 3)
  have hs := Finset.card_nsmul_le_sum (Finset.range (2 * n ^ 3)) (fun t => cq G y t v)
    (cq G y (2 * n ^ 3) v)
    (fun t ht => cq_anti G y v (le_of_lt (Finset.mem_range.1 ht)))
  simp only [Finset.card_range, nsmul_eq_mul] at hs
  have hs' : (2 * (n : ℝ) ^ 3) * cq G y (2 * n ^ 3) v ≤ cH G y (2 * n ^ 3) v := by
    have : ((2 * n ^ 3 : ℕ) : ℝ) = 2 * (n : ℝ) ^ 3 := by push_cast; ring
    rw [this] at hs
    exact hs
  nlinarith

/-! ### Counting -/

/-- The number of offset sequences of length `L` in `[0, n!)` whose walk from `s` avoids `y`. -/
noncomputable def ccnt {n D : ℕ} (G : PortGraph (Fin n) D) (y : Fin n) (L : ℕ)
    (s : Fin n × ℕ) : ℕ :=
  Nat.card {f : Fin L → Fin (Nat.factorial n) //
    ∀ t ∈ cwalk G s (List.ofFn fun i => (f i).val), t.1 ≠ y}

theorem ccnt_zero {n D : ℕ} (G : PortGraph (Fin n) D) (y : Fin n) (s : Fin n × ℕ) :
    ccnt G y 0 s = if s.1 = y then 0 else 1 := by
  by_cases hs : s.1 = y
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hs)]
    unfold ccnt
    have : IsEmpty {f : Fin 0 → Fin (Nat.factorial n) //
        ∀ t ∈ cwalk G s (List.ofFn fun i => (f i).val), t.1 ≠ y} :=
      ⟨fun ⟨f, hf⟩ => hf s (by simp [cwalk]) hs⟩
    exact Nat.card_of_isEmpty
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hs)]
    unfold ccnt
    apply Nat.card_eq_one_iff_unique.2
    refine ⟨⟨fun a b => Subtype.ext (Subsingleton.elim _ _)⟩,
      ⟨⟨fun i => i.elim0, ?_⟩⟩⟩
    intro t ht
    simp [cwalk] at ht
    rw [ht]
    exact hs

theorem ccnt_succ {n D : ℕ} (G : PortGraph (Fin n) D) (y : Fin n) (L : ℕ) (s : Fin n × ℕ) :
    ccnt G y (L + 1) s =
      if s.1 = y then 0 else ∑ b : Fin (Nat.factorial n), ccnt G y L (cstep G s b.val) := by
  have hP : ∀ f : Fin (L + 1) → Fin (Nat.factorial n), s.1 ≠ y →
      ((∀ t ∈ cwalk G s (List.ofFn fun i => (f i).val), t.1 ≠ y) ↔
        ∀ t ∈ cwalk G (cstep G s (f 0).val) (List.ofFn fun i : Fin L => (f i.succ).val),
          t.1 ≠ y) := by
    intro f hs
    rw [List.ofFn_succ]
    simp [cwalk, hs]
  by_cases hs : s.1 = y
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hs)]
    unfold ccnt
    have : IsEmpty {f : Fin (L + 1) → Fin (Nat.factorial n) //
        ∀ t ∈ cwalk G s (List.ofFn fun i => (f i).val), t.1 ≠ y} :=
      ⟨fun ⟨f, hf⟩ => hf s (by simp [List.ofFn_succ, cwalk]) hs⟩
    exact Nat.card_of_isEmpty
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hs)]
    unfold ccnt
    let e1 : (Fin (L + 1) → Fin (Nat.factorial n)) ≃
        Fin (Nat.factorial n) × (Fin L → Fin (Nat.factorial n)) :=
      { toFun := fun f => (f 0, Fin.tail f)
        invFun := fun q => Fin.cons q.1 q.2
        left_inv := fun f => Fin.cons_self_tail f
        right_inv := fun q => by simp }
    let e2 := Equiv.subtypeEquiv e1
      (p := fun f => ∀ t ∈ cwalk G s (List.ofFn fun i => (f i).val), t.1 ≠ y)
      (q := fun c => ∀ t ∈ cwalk G (cstep G s c.1.val)
        (List.ofFn fun i : Fin L => (c.2 i).val), t.1 ≠ y)
      (fun f => hP f hs)
    let e3 := Equiv.subtypeProdEquivSigmaSubtype
      (fun (b : Fin (Nat.factorial n)) (g : Fin L → Fin (Nat.factorial n)) =>
        ∀ t ∈ cwalk G (cstep G s b.val) (List.ofFn fun i => (g i).val), t.1 ≠ y)
    exact (Nat.card_congr (e2.trans e3)).trans Nat.card_sigma

/-- Offsets uniform in `[0, n!)` make the port uniform: the sum over offsets of a function of the
node reached is `n!/d` times the sum over ports. -/
theorem sum_rot (d m e : ℕ) (hd : 0 < d) (g : ℕ → ℝ) :
    ∑ b ∈ Finset.range (d * m), g ((e + b) % d) = m * ∑ k ∈ Finset.range d, g k := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih]
    have hperm : ∑ j ∈ Finset.range d, g ((e + (d * m + j)) % d)
        = ∑ k ∈ Finset.range d, g k := by
      have hmod : ∀ j, (e + (d * m + j)) % d = (e + j) % d := by
        intro j
        have : e + (d * m + j) = (e + j) + d * m := by ring
        rw [this, Nat.add_mul_mod_self_left]
      simp only [hmod]
      have hinj : Set.InjOn (fun j => (e + j) % d) (Finset.range d : Set ℕ) := by
        intro j hj j' hj' hjj
        have hj1 : j < d := Finset.mem_range.1 hj
        have hj2 : j' < d := Finset.mem_range.1 hj'
        have h1 : (e + j) ≡ (e + j') [MOD d] := hjj
        have h2 := Nat.ModEq.add_left_cancel' e h1
        have h3 : j % d = j' % d := h2
        rwa [Nat.mod_eq_of_lt hj1, Nat.mod_eq_of_lt hj2] at h3
      have himg : (Finset.range d).image (fun j => (e + j) % d) = Finset.range d := by
        apply Finset.eq_of_subset_of_card_le
        · intro k hk
          obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 hk
          exact Finset.mem_range.2 (Nat.mod_lt _ hd)
        · rw [Finset.card_image_of_injOn hinj]
      have h5 : ∑ x ∈ (Finset.range d).image (fun j => (e + j) % d), g x
          = ∑ x ∈ Finset.range d, g ((e + x) % d) := Finset.sum_image hinj
      rw [himg] at h5
      exact h5.symm
    rw [hperm]
    push_cast
    ring

theorem csum_step {n D : ℕ} (G : PortGraph (Fin n) D) (hpos : ∀ v, 0 < G.degree v)
    (g : Fin n → ℝ) (x : Fin n) (e : ℕ) :
    ∑ b : Fin (Nat.factorial n), g (cstep G (x, e) b.val).1
      = ((Nat.factorial n : ℕ) : ℝ) / (G.degree x : ℝ) * ∑ p : Fin (G.degree x), g (cnb G x p) := by
  have hd := hpos x
  obtain ⟨m, hm⟩ := cdeg_dvd G x hd
  have h1 : ∑ b : Fin (Nat.factorial n), g (cstep G (x, e) b.val).1
      = ∑ b ∈ Finset.range (Nat.factorial n), g (cstep G (x, e) b).1 :=
    Fin.sum_univ_eq_sum_range (fun b => g (cstep G (x, e) b).1) _
  obtain ⟨h, hh⟩ : ∃ h : ℕ → ℝ, ∀ k (hk : k < G.degree x), h k = g (cnb G x ⟨k, hk⟩) :=
    ⟨fun k => if hk : k < G.degree x then g (cnb G x ⟨k, hk⟩) else 0,
      fun k hk => by simp [hk]⟩
  have h2 : ∀ b : ℕ, g (cstep G (x, e) b).1 = h ((e + b) % G.degree x) := by
    intro b
    rw [hh ((e + b) % G.degree x) (Nat.mod_lt _ hd), cstep_fst G x e b hd]
  have h3 : ∑ k ∈ Finset.range (G.degree x), h k = ∑ p : Fin (G.degree x), g (cnb G x p) := by
    rw [← Fin.sum_univ_eq_sum_range h]
    exact Finset.sum_congr rfl fun p _ => by rw [hh p.val p.isLt]
  have hdR : (G.degree x : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  rw [h1, Finset.sum_congr rfl (fun b _ => h2 b), hm, sum_rot _ _ e hd h, h3, Nat.cast_mul,
    mul_div_cancel_left₀ _ hdR]

theorem ccnt_eq {n D : ℕ} (G : PortGraph (Fin n) D) (hpos : ∀ v, 0 < G.degree v) (y : Fin n) :
    ∀ (L : ℕ) (s : Fin n × ℕ),
      (ccnt G y L s : ℝ) = ((Nat.factorial n : ℕ) : ℝ) ^ L * cq G y L s.1 := by
  intro L
  induction L with
  | zero =>
    intro s
    rw [ccnt_zero]
    by_cases hs : s.1 = y
    · simp [hs, cq]
    · simp [hs, cq]
  | succ L ih =>
    rintro ⟨x, e⟩
    show (ccnt G y (L + 1) (x, e) : ℝ) = _ * cq G y (L + 1) x
    by_cases hs : x = y
    · have hs' : (x, e).1 = y := hs
      rw [ccnt_succ, ite_eq_left_of_eq_true _ _ (eq_true hs'), cq_succ,
        ite_eq_left_of_eq_true _ _ (eq_true hs)]
      simp
    · have hs' : ¬ ((x, e).1 = y) := hs
      rw [ccnt_succ, ite_eq_right_of_eq_false _ _ (eq_false hs')]
      push_cast
      rw [Finset.sum_congr rfl (fun b _ => ih (cstep G (x, e) b.val)), ← Finset.mul_sum,
        csum_step G hpos (cq G y L) x e, cq_succ G y L x, ite_eq_right_of_eq_false _ _ (eq_false hs), pow_succ]
      ring

/-- **Hitting bound, counting form.** In a simple 2-connected port graph on `Fin n`, among the
sequences of `2 n³ r` offsets in `[0, n!)`, at most a `2^-r` fraction fails to visit the node `y`
from the state `(x, e)`. -/
theorem hit_count (n D : ℕ) (G : PortGraph (Fin n) D) (hnl : NoLoops G) (h2 : TwoConnected G)
    (x : Fin n) (e : ℕ) (y : Fin n) (r : ℕ) :
    Nat.card {f : Fin (2 * n ^ 3 * r) → Fin (Nat.factorial n) //
        ∀ s ∈ cwalk G (x, e) (List.ofFn fun i => (f i).val), s.1 ≠ y} * 2 ^ r
      ≤ Nat.factorial n ^ (2 * n ^ 3 * r) := by
  have hpos := cdeg_pos G hnl h2
  have hq : cq G y (2 * n ^ 3 * r) x ≤ (1 / 2 : ℝ) ^ r :=
    cq_blocks G y (2 * n ^ 3) (1 / 2) (by norm_num) (cq_half G hnl h2 hpos y) r x
  have hcnt := ccnt_eq G hpos y (2 * n ^ 3 * r) (x, e)
  show ccnt G y (2 * n ^ 3 * r) (x, e) * 2 ^ r ≤ _
  have hN : (0 : ℝ) ≤ ((Nat.factorial n : ℕ) : ℝ) ^ (2 * n ^ 3 * r) := by positivity
  have key : ((ccnt G y (2 * n ^ 3 * r) (x, e) * 2 ^ r : ℕ) : ℝ)
      ≤ ((Nat.factorial n ^ (2 * n ^ 3 * r) : ℕ) : ℝ) := by
    push_cast
    rw [hcnt]
    calc ((Nat.factorial n : ℕ) : ℝ) ^ (2 * n ^ 3 * r) * cq G y (2 * n ^ 3 * r) (x, e).1 * 2 ^ r
        ≤ ((Nat.factorial n : ℕ) : ℝ) ^ (2 * n ^ 3 * r) * (1 / 2 : ℝ) ^ r * 2 ^ r :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq hN) (by positivity)
      _ = ((Nat.factorial n : ℕ) : ℝ) ^ (2 * n ^ 3 * r) := by
          rw [mul_assoc, ← mul_pow]; norm_num
  exact_mod_cast key

end MobilityMatters.Survey.BlackHoleSearch.EmergingSyncUxsCover
