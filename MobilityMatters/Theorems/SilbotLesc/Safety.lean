module

public import MobilityMatters.Theorems.SilbotLesc.Defs

@[expose] public section

/-!
# LESC over SILBOT: the stale-view trace keeps the contracted nodes simply connected

Hub task #940 (leader-election-amoebots / silbot), split piece "Safety".

[DAngelo2020Silent] Theorem 1 (p. 207624), property P2: "Each expansion dictated by Algorithm
LESC corresponds to an edge in H, that is the configuration obtained by any expansion dictated
by LESC is deeply simply connected", including the pending expansions (decisions taken on an
older configuration and executed after other particles expanded; proof of P2, pp. 207625-6,
Figure 5, the cases of two particles `p1, p2` deciding at `t1, t2`).

Over the SILBOT engine the occupied nodes never change under LESC (it only expands toward
contracted nodes, and no contraction ever happens), so only the contracted part matters: the
statement is about the abstract trace `StaleTrace` of the contracted sets (`Defs.lean`), in which
each step removes one node `p` by an expansion toward a target of `p` in some earlier view `C s`
that is not blocked by the target having expanded toward `p`.

A brute-force check over every hole-free start of at most 6 nodes and every interleaving
(posted on #940) found no counterexample.

## Status

| Source | Lean | Status |
|---|---|---|
| [DAngelo2020Silent] Thm 1 (p. 207624), P2 with pending expansions (proof pp. 207625-7) | `stale_safe` | PROVED |

## Proof (hub task #1986)

The paper's case analysis of two neighbours `p1, p2` (pp. 207626-7) is replaced by local facts.

* `sf_arc`: if `q` is a target of `p` in `C`, every contracted neighbour of `p` is `q` or
  adjacent to `q` (an arc of size one or two, or a 3-arc with `q` central).
* `sf_no_k4`: the triangular lattice has no four mutually adjacent nodes.
* A step removes `p` toward `q`, decided on `C s` with `s ≤ t` (the trace is antitone).
  Holes: the node opposite `q` is empty (`sf_empty_nbr`), so `p` joins an infinite empty
  component (`sf_holes_remove`). Connectivity (`sf_conn_remove`): if `q ∈ C t`, reroute through
  `q`; if `q` was removed toward `z` (`z ≠ p` by the blocking clause), every contracted neighbour
  of `p` is `z` (else a K4), so reroute through `z`; if `p` has no contracted neighbour left, then
  `C t = {p}`, and `sf_no_last` refutes it: the last removal before `t` left `{p, x}`, and the
  decisions force either a triangle `a → b → w → a` (`sf_no_triangle`: at the latest decision the
  whole contracted set lies in the triangle, so the decider saw a configuration in `5`) or the two
  decisions `p → q`, `x → y` toward the two distinct common neighbours of `p, x`
  (`sf_no_rhombus`: each excludes the other's target from its own view).

The degree test of line 6 of Algorithm 1 is not needed for P2.
-/

namespace MobilityMatters.Survey.LeaderElectionAmoebots.SilbotLesc

open MobilityMatters MobilityMatters.Matter MobilityMatters.Assemble.Matter
open scoped Classical
noncomputable section

/-! ### Lattice facts -/

theorem sf_dir_succ : ∀ a : ZMod 6, dirVec a + dirVec (a + 2) = dirVec (a + 1) := by decide

/-- The direction `i + 3` is opposite `i`, so its unit vector `dirVec (i + 3)` is not `dirVec i`. -/
theorem sf_dir_opp_ne : ∀ i : ZMod 6, dirVec (i + 3) ≠ dirVec i := by decide

/-- The opposite unit vector `dirVec (i + 3)` is never `dirVec i + dirVec m` for any direction `m`: a step in direction `i` followed by a step in any direction `m` does not land on the node opposite direction `i`. -/
theorem sf_dir_opp_far : ∀ i m : ZMod 6, dirVec (i + 3) ≠ dirVec i + dirVec m := by decide

/-- If `dirVec j` is one unit step from `dirVec i`, that is, `dirVec j = dirVec i + dirVec l` for some direction `l`, then `j` is a neighbouring direction of `i`: `j = i + 1` or `j = i - 1`. -/
theorem sf_cn_dir : ∀ i j : ZMod 6, (∃ l, dirVec j = dirVec i + dirVec l) →
    j = i + 1 ∨ j = i - 1 := by decide

/-- The unit vector `dirVec (i - 1)` is never `dirVec (i + 1) + dirVec n` for any direction `n`: the directions `i - 1` and `i + 1` are two steps apart, so one is not one unit step from the other. -/
theorem sf_far_dir : ∀ i n : ZMod 6, dirVec (i - 1) ≠ dirVec (i + 1) + dirVec n := by decide

/-- The unit vector `dirVec (i + 1)` is never `dirVec (i - 1) + dirVec n` for any direction `n`: the directions `i + 1` and `i - 1` are two steps apart, so one is not one unit step from the other. -/
theorem sf_far_dir' : ∀ i n : ZMod 6, dirVec (i + 1) ≠ dirVec (i - 1) + dirVec n := by decide

/-- Every direction `n` has a nonzero unit vector: `dirVec n ≠ 0`. -/
theorem sf_dir_ne_zero : ∀ n : ZMod 6, dirVec n ≠ 0 := by decide

/-- Neighbours of `p` in consecutive directions are adjacent. -/
theorem sf_adj_succ (p : Node) (d : ZMod 6) : lattice.Adj (p + dirVec d) (p + dirVec (d + 1)) :=
  (vb_adj_iff _ _).2 ⟨d + 2, by rw [add_assoc, sf_dir_succ]⟩

/-- The triangular lattice has no four mutually adjacent nodes. -/
theorem sf_no_k4 {a b c d : Node} (hab : lattice.Adj a b) (hac : lattice.Adj a c)
    (hbc : lattice.Adj b c) (had : lattice.Adj a d) (hbd : lattice.Adj b d)
    (hcd : lattice.Adj c d) : False := by
  obtain ⟨i, rfl⟩ := (vb_adj_iff _ _).1 hab
  obtain ⟨j, rfl⟩ := (vb_adj_iff _ _).1 hac
  obtain ⟨k, rfl⟩ := (vb_adj_iff _ _).1 had
  obtain ⟨l, hl⟩ := (vb_adj_iff _ _).1 hbc
  obtain ⟨m, hm⟩ := (vb_adj_iff _ _).1 hbd
  obtain ⟨n, hn⟩ := (vb_adj_iff _ _).1 hcd
  rw [add_assoc] at hl hm hn
  have hl' := add_left_cancel hl
  have hm' := add_left_cancel hm
  have hn' := add_left_cancel hn
  have hz : ∀ e, dirVec e = dirVec e + dirVec n → False := fun e h =>
    sf_dir_ne_zero n (add_left_cancel (h.symm.trans (add_zero _).symm))
  rcases sf_cn_dir i j ⟨l, hl'⟩ with rfl | rfl <;>
    rcases sf_cn_dir i k ⟨m, hm'⟩ with rfl | rfl
  · exact hz _ hn'
  · exact sf_far_dir i n hn'
  · exact sf_far_dir' i n hn'
  · exact hz _ hn'

/-! ### The rule `targets` -/

/-- A target is a contracted neighbour. -/
theorem sf_target_mem {C : Set Node} {p q : Node} (hq : q ∈ targets C p) :
    q ∈ C ∧ lattice.Adj p q := by
  rcases hq with ⟨-, -, ⟨d, -, hqN⟩ | ⟨d, hN, rfl, -⟩⟩
  · exact hqN
  · have h : p + dirVec d ∈ N1 C p := by rw [hN]; simp
    exact h

/-- A particle with a target does not see a configuration in `5`. -/
theorem sf_target_not_final {C : Set Node} {p q : Node} (hq : q ∈ targets C p) :
    ¬ LocFinal C p := by
  rcases hq with ⟨-, h, -⟩
  exact h

/-- **The arc lemma**: every contracted neighbour of `p` is the target `q` or adjacent to it. -/
theorem sf_arc {C : Set Node} {p q x : Node} (hq : q ∈ targets C p) (hx : x ∈ N1 C p) :
    x = q ∨ lattice.Adj q x := by
  rcases hq with ⟨-, -, ⟨d, hN | hN, hqN⟩ | ⟨d, hN, rfl, -⟩⟩
  · rw [hN, Set.mem_singleton_iff] at hqN hx
    exact Or.inl (hx.trans hqN.symm)
  · rw [hN] at hqN hx
    rcases hqN with rfl | hqN <;> rcases hx with rfl | hx
    · exact Or.inl rfl
    · rw [Set.mem_singleton_iff] at hx
      subst hx
      exact Or.inr (sf_adj_succ p d)
    · rw [Set.mem_singleton_iff] at hqN
      subst hqN
      exact Or.inr (sf_adj_succ p d).symm
    · rw [Set.mem_singleton_iff] at hqN hx
      exact Or.inl (hx.trans hqN.symm)
  · rw [hN] at hx
    rcases hx with rfl | rfl | hx
    · right
      have h := sf_adj_succ p (d - 1)
      rw [sub_add_cancel] at h
      exact h.symm
    · exact Or.inl rfl
    · rw [Set.mem_singleton_iff] at hx
      subst hx
      exact Or.inr (sf_adj_succ p d)

/-- A particle with a target has an empty neighbour: the node opposite its target. -/
theorem sf_empty_nbr {C : Set Node} {p q : Node} (hq : q ∈ targets C p) :
    ∃ o, lattice.Adj p o ∧ o ∉ C := by
  obtain ⟨-, hpq⟩ := sf_target_mem hq
  obtain ⟨i, rfl⟩ := (vb_adj_iff _ _).1 hpq
  have hpo : lattice.Adj p (p + dirVec (i + 3)) := (vb_adj_iff _ _).2 ⟨i + 3, rfl⟩
  refine ⟨p + dirVec (i + 3), hpo, fun ho => ?_⟩
  rcases sf_arc hq ((vb_mem_N1 _ _ _).2 ⟨ho, hpo⟩) with h | h
  · exact sf_dir_opp_ne i (add_left_cancel h)
  · obtain ⟨m, hm⟩ := (vb_adj_iff _ _).1 h
    rw [add_assoc] at hm
    exact sf_dir_opp_far i m (add_left_cancel hm)

/-! ### Connectivity and holes -/

/-- In a connected set, a set `K` that contains a node of `S` and is closed under adjacency
inside `S` contains `S`. -/
theorem sf_closed {S K : Set Node} (hS : ConnectedShape S) {a : Node} (ha : a ∈ S) (haK : a ∈ K)
    (hcl : ∀ x y, x ∈ S → y ∈ S → x ∈ K → lattice.Adj x y → y ∈ K) : S ⊆ K := by
  have hc : (lattice.induce S).Connected := hS
  have hall : ∀ z : S, z.1 ∈ K := by
    intro z
    have hr : (lattice.induce S).Reachable ⟨a, ha⟩ z := hc.preconnected _ _
    rw [SimpleGraph.reachable_iff_reflTransGen] at hr
    induction hr with
    | refl => exact haK
    | tail _ hbc ih =>
      exact hcl _ _ (Subtype.prop _) (Subtype.prop _) ih (SimpleGraph.induce_adj.mp hbc)
  exact fun y hy => hall ⟨y, hy⟩

/-- Removing `p` keeps a connected set connected when some `r ≠ p` of the set is equal or
adjacent to every neighbour of `p` in the set. -/
theorem sf_conn_remove {S : Set Node} (hS : ConnectedShape S) {p r : Node} (hr : r ∈ S)
    (hrp : r ≠ p) (hN : ∀ y ∈ S, lattice.Adj p y → y = r ∨ lattice.Adj r y) :
    ConnectedShape (S \ {p}) := by
  have hrS : r ∈ S \ {p} := ⟨hr, hrp⟩
  have hKS : S ⊆ {y | y = p ∨ ∃ hy : y ∈ S \ {p},
      (lattice.induce (S \ {p})).Reachable ⟨r, hrS⟩ ⟨y, hy⟩} := by
    apply sf_closed hS hr
    · exact Or.inr ⟨hrS, SimpleGraph.Reachable.refl _⟩
    · intro x y _ hy hxK hxy
      by_cases hyp : y = p
      · exact Or.inl hyp
      · refine Or.inr ⟨⟨hy, hyp⟩, ?_⟩
        rcases hxK with hxp | ⟨hx', hrx⟩
        · rw [hxp] at hxy
          rcases hN y hy hxy with hyr | hry
          · subst hyr
            exact SimpleGraph.Reachable.refl _
          · exact SimpleGraph.Adj.reachable (SimpleGraph.induce_adj.mpr hry)
        · exact hrx.trans (SimpleGraph.Adj.reachable (SimpleGraph.induce_adj.mpr hxy))
  have hreach : ∀ z : ↥(S \ {p}), (lattice.induce (S \ {p})).Reachable ⟨r, hrS⟩ z := by
    rintro ⟨z, hz⟩
    rcases hKS hz.1 with hzp | ⟨_, hrz⟩
    · exact absurd hzp hz.2
    · exact hrz
  show (lattice.induce (S \ {p})).Connected
  exact (SimpleGraph.connected_iff_exists_forall_reachable _).2 ⟨⟨r, hrS⟩, hreach⟩

/-- A connected set whose node `p` has no neighbour in it is `{p}`. -/
theorem sf_singleton {S : Set Node} (hS : ConnectedShape S) {p : Node} (hp : p ∈ S)
    (hN : ∀ y ∈ S, ¬ lattice.Adj p y) : S = {p} := by
  refine Set.Subset.antisymm ?_ (Set.singleton_subset_iff.2 hp)
  refine sf_closed hS hp (Set.mem_singleton p) ?_
  intro a b _ hb haK hab
  rw [Set.mem_singleton_iff] at haK
  rw [haK] at hab
  exact absurd hab (hN b hb)

/-- A connected set of two nodes is an edge. -/
theorem sf_pair_adj {S : Set Node} (hS : ConnectedShape S) {p x : Node} (hp : p ∈ S) (hx : x ∈ S)
    (hpx : p ≠ x) (h2 : ∀ z ∈ S, z = p ∨ z = x) : lattice.Adj p x := by
  by_contra hna
  have hsub : S ⊆ {p} := by
    refine sf_closed hS hp (Set.mem_singleton p) ?_
    intro a b _ hb haK hab
    rw [Set.mem_singleton_iff] at haK
    rw [haK] at hab
    rcases h2 b hb with hb' | hb'
    · rw [hb'] at hab
      exact (hab.ne rfl).elim
    · rw [hb'] at hab
      exact absurd hab hna
  exact hpx (hsub hx).symm

/-- Reachability inside a set of nodes survives enlarging the set. -/
theorem sf_reach_mono {A B : Set Node} (hAB : A ⊆ B) (x y : A)
    (h : (lattice.induce A).Reachable x y) :
    (lattice.induce B).Reachable ⟨x.1, hAB x.2⟩ ⟨y.1, hAB y.2⟩ := by
  rw [SimpleGraph.reachable_iff_reflTransGen] at h
  induction h with
  | refl => exact SimpleGraph.Reachable.refl _
  | tail _ hbc ih =>
    exact ih.trans (SimpleGraph.Adj.reachable
      (SimpleGraph.induce_adj.mpr (SimpleGraph.induce_adj.mp hbc)))

/-- Removing a node with an empty neighbour from a hole-free set leaves it hole-free. -/
theorem sf_holes_remove {S : Set Node} {p o : Node} (hS : ∀ x, ¬ IsHoleNode S x)
    (hpo : lattice.Adj p o) (ho : o ∉ S) : ∀ x, ¬ IsHoleNode (S \ {p}) x := by
  have hsub : Sᶜ ⊆ (S \ {p})ᶜ := fun y hy hy' => hy hy'.1
  rintro x ⟨hx, hfin⟩
  by_cases hxS : x ∈ S
  · have hxp : x = p := by
      by_contra hne
      exact hx ⟨hxS, hne⟩
    have hxo : lattice.Adj x o := by rw [hxp]; exact hpo
    have hoc : o ∈ (S \ {p})ᶜ := fun h => ho h.1
    apply hS o (And.intro ho ?_)
    apply hfin.subset
    rintro y ⟨h, hy, hr⟩
    refine ⟨hx, hsub hy, ?_⟩
    have h1 : (lattice.induce (S \ {p})ᶜ).Reachable ⟨x, hx⟩ ⟨o, hoc⟩ :=
      SimpleGraph.Adj.reachable (SimpleGraph.induce_adj.mpr hxo)
    exact h1.trans (sf_reach_mono hsub ⟨o, h⟩ ⟨y, hy⟩ hr)
  · apply hS x (And.intro hxS ?_)
    apply hfin.subset
    rintro y ⟨h, hy, hr⟩
    exact ⟨hx, hsub hy, sf_reach_mono hsub ⟨x, h⟩ ⟨y, hy⟩ hr⟩

/-! ### The trace -/

theorem sf_succ_sub {C : ℕ → Set Node} {T : Node → Option Node} (hC : StaleTrace C T) (t : ℕ) :
    C (t + 1) ⊆ C t := by
  intro x hx
  rcases hC t with h | ⟨p, q, s, -, -, h, -⟩
  · rw [h] at hx
    exact hx
  · rw [h] at hx
    exact hx.1

/-- The contracted sets only shrink. -/
theorem sf_anti {C : ℕ → Set Node} {T : Node → Option Node} (hC : StaleTrace C T) {a b : ℕ}
    (hab : a ≤ b) : C b ⊆ C a := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hab
  clear hab
  induction n with
  | zero => exact Set.Subset.rfl
  | succ n ih => exact (sf_succ_sub hC (a + n)).trans ih

/-- A node that leaves the contracted set was removed by one step, with its decision. -/
theorem sf_removed {C : ℕ → Set Node} {T : Node → Option Node} (hC : StaleTrace C T) {x : Node}
    {a b : ℕ} (hab : a ≤ b) (hxa : x ∈ C a) (hxb : x ∉ C b) :
    ∃ k z s', a ≤ k ∧ k < b ∧ s' ≤ k ∧ x ∈ C k ∧ T x = some z ∧ z ∈ targets (C s') x ∧
      ¬ (z ∉ C k ∧ T z = some x) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hab
  clear hab
  induction n with
  | zero => exact absurd hxa hxb
  | succ n ih =>
    by_cases hxm : x ∈ C (a + n)
    · rcases hC (a + n) with h | ⟨p, q, s, hsm, -, h, hTp, hq, hnb⟩
      · exact (hxb (show x ∈ C (a + n + 1) by rw [h]; exact hxm)).elim
      · have hxp : x = p := by
          by_contra hne
          exact hxb (show x ∈ C (a + n + 1) by rw [h]; exact ⟨hxm, hne⟩)
        subst hxp
        exact ⟨a + n, q, s, Nat.le_add_right a n, by omega, hsm, hxm, hTp, hq, hnb⟩
    · obtain ⟨k, z, s', h1, h2, h3, h4, h5, h6, h7⟩ := ih hxm
      exact ⟨k, z, s', h1, by omega, h3, h4, h5, h6, h7⟩

/-- Between a time where the contracted set is not `{p}` and a later time where it is, some step
goes from a set other than `{p}` to `{p}`. -/
theorem sf_last {C : ℕ → Set Node} {p : Node} {a b : ℕ} (hab : a ≤ b) (ha : C a ≠ {p})
    (hb : C b = {p}) : ∃ k, a ≤ k ∧ k < b ∧ C k ≠ {p} ∧ C (k + 1) = {p} := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hab
  clear hab
  induction n with
  | zero => exact absurd hb ha
  | succ n ih =>
    by_cases h : C (a + n) = {p}
    · obtain ⟨k, h1, h2, h3, h4⟩ := ih h
      exact ⟨k, h1, by omega, h3, h4⟩
    · exact ⟨a + n, Nat.le_add_right a n, by omega, h, hb⟩

/-! ### The two forbidden patterns -/

/-- **No triangle of decisions** `a → b → w → a`: at the latest of the three decisions the
contracted set lies in the triangle (an outside neighbour would form a K4 with it), so the
deciding particle saw a configuration in `5`. -/
theorem sf_no_triangle {C : ℕ → Set Node} {T : Node → Option Node} (hC : StaleTrace C T)
    {t : ℕ} (IH : ∀ k ≤ t, Good (C k)) {a b w : Node} {sa sb sw : ℕ} (hsa : sa ≤ t)
    (hsb : sb ≤ t) (hsw : sw ≤ t) (ha : a ∈ C t) (hab : b ∈ targets (C sa) a)
    (hbw : w ∈ targets (C sb) b) (hwa : a ∈ targets (C sw) w) : False := by
  obtain ⟨-, hAB⟩ := sf_target_mem hab
  obtain ⟨-, hBW⟩ := sf_target_mem hbw
  obtain ⟨-, hWA⟩ := sf_target_mem hwa
  have hBA := hAB.symm
  have hWB := hBW.symm
  have hAW := hWA.symm
  obtain ⟨M, hM⟩ : ∃ M, M = max sa (max sb sw) := ⟨_, rfl⟩
  have hMt : M ≤ t := by rw [hM]; exact max_le hsa (max_le hsb hsw)
  have hMa : C M ⊆ C sa := sf_anti hC (by rw [hM]; exact le_max_left _ _)
  have hMb : C M ⊆ C sb :=
    sf_anti hC (by rw [hM]; exact le_trans (le_max_left sb sw) (le_max_right sa _))
  have hMw : C M ⊆ C sw :=
    sf_anti hC (by rw [hM]; exact le_trans (le_max_right sb sw) (le_max_right sa _))
  have haM : a ∈ C M := sf_anti hC hMt ha
  have hconn : ConnectedShape (C M) := (IH M hMt).2.2.1
  have hK : C M ⊆ {a, b, w} := by
    refine sf_closed hconn haM (Set.mem_insert a _) ?_
    intro x y _ hy hxK hxy
    by_contra hyK
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hyK
    obtain ⟨hya, hyb, hyw⟩ := hyK
    have k1 : ∀ {u v : Node} {s' : ℕ}, v ∈ targets (C s') u → C M ⊆ C s' →
        lattice.Adj u y → y ≠ v → lattice.Adj v y := by
      intro u v s' huv hsub huy hyv
      rcases sf_arc huv ((vb_mem_N1 _ _ _).2 ⟨hsub hy, huy⟩) with h | h
      · exact absurd h hyv
      · exact h
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hxK
    rcases hxK with hxa | hxb | hxw
    · rw [hxa] at hxy
      have hby := k1 hab hMa hxy hyb
      have hwy := k1 hbw hMb hby hyw
      exact sf_no_k4 hAB hAW hBW hxy hby hwy
    · rw [hxb] at hxy
      have hwy := k1 hbw hMb hxy hyw
      have hay := k1 hwa hMw hwy hya
      exact sf_no_k4 hAB hAW hBW hay hxy hwy
    · rw [hxw] at hxy
      have hay := k1 hwa hMw hxy hya
      have hby := k1 hab hMa hay hyb
      exact sf_no_k4 hAB hAW hBW hay hby hxy
  have hLF : ∀ z, LocFinal (C M) z := by
    intro z x hx y hy hxy
    have hx' := hK hx.1
    have hy' := hK hy.1
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx' hy'
    rcases hx' with hx' | hx' | hx' <;> rcases hy' with hy' | hy' | hy' <;>
      rw [hx', hy'] at hxy ⊢ <;> first | exact (hxy rfl).elim | assumption
  rcases max_choice sa (max sb sw) with h1 | h1
  · rw [h1] at hM
    have h := hLF a
    rw [hM] at h
    exact sf_target_not_final hab h
  · rcases max_choice sb sw with h2 | h2
    · rw [h1, h2] at hM
      have h := hLF b
      rw [hM] at h
      exact sf_target_not_final hbw h
    · rw [h1, h2] at hM
      have h := hLF w
      rw [hM] at h
      exact sf_target_not_final hwa h

/-- **No rhombus of decisions**: two adjacent particles `a, b` cannot decide toward the two
distinct common neighbours `u` (from `a`) and `v` (from `b`): each decision needs the other
target out of its view, but the views are nested. -/
theorem sf_no_rhombus {C : ℕ → Set Node} {T : Node → Option Node} (hC : StaleTrace C T)
    {a b u v : Node} {sa sb : ℕ} (hab : lattice.Adj a b) (hu : u ∈ targets (C sa) a)
    (hv : v ∈ targets (C sb) b) (hbu : lattice.Adj b u) (hav : lattice.Adj a v)
    (huv : u ≠ v) : False := by
  obtain ⟨huC, hau⟩ := sf_target_mem hu
  obtain ⟨hvC, hbv⟩ := sf_target_mem hv
  have hv' : v ∉ C sa := by
    intro hvs
    rcases sf_arc hu ((vb_mem_N1 _ _ _).2 ⟨hvs, hav⟩) with h | h
    · exact huv h.symm
    · exact sf_no_k4 hab hau hbu hav hbv h
  have hu' : u ∉ C sb := by
    intro hus
    rcases sf_arc hv ((vb_mem_N1 _ _ _).2 ⟨hus, hbu⟩) with h | h
    · exact huv h
    · exact sf_no_k4 hab hau hbu hav hbv h.symm
  rcases le_total sa sb with h | h
  · exact hv' (sf_anti hC h hvC)
  · exact hu' (sf_anti hC h huC)

/-! ### The last contracted particle never expands -/

/-- If the contracted set is `{p}` at `t`, the particle `p` has no unblocked pending decision. -/
theorem sf_no_last {C : ℕ → Set Node} {T : Node → Option Node} (hC : StaleTrace C T) {t : ℕ}
    (IH : ∀ k ≤ t, Good (C k)) {p q : Node} {s : ℕ} (hst : s ≤ t) (hCt : C t = {p})
    (hq : q ∈ targets (C s) p) (hTq : T q ≠ some p) : False := by
  obtain ⟨hqs, hpq⟩ := sf_target_mem hq
  have hqp : q ≠ p := hpq.ne.symm
  have hs_ne : C s ≠ {p} := fun h => hqp (by rw [h] at hqs; exact hqs)
  obtain ⟨t', hst', ht't, hne', hpt'⟩ := sf_last hst hs_ne hCt
  have IH' : ∀ k ≤ t', Good (C k) := fun k hk => IH k (hk.trans ht't.le)
  rcases hC t' with h | ⟨x, y, sx, hsx, hxt', hrem, hTx, hy, hnbx⟩
  · exact hne' (h.symm.trans hpt')
  · have hset : C t' \ {x} = {p} := hrem.symm.trans hpt'
    have hpmem : p ∈ C t' \ {x} := by rw [hset]; exact Set.mem_singleton p
    have hpt'' : p ∈ C t' := hpmem.1
    have hpx : p ≠ x := hpmem.2
    have h2 : ∀ z ∈ C t', z = p ∨ z = x := by
      intro z hz
      by_cases hzx : z = x
      · exact Or.inr hzx
      · left
        have hz' : z ∈ C t' \ {x} := ⟨hz, hzx⟩
        rw [hset] at hz'
        exact hz'
    have hadj : lattice.Adj p x := sf_pair_adj (IH' t' le_rfl).2.2.1 hpt'' hxt' hpx h2
    have hCs : C t' ⊆ C s := sf_anti hC hst'
    have hCsx : C t' ⊆ C sx := sf_anti hC hsx
    obtain ⟨hysx, hxy⟩ := sf_target_mem hy
    have hpNx : p ∈ N1 (C sx) x := (vb_mem_N1 _ _ _).2 ⟨hCsx hpt'', hadj.symm⟩
    rcases sf_arc hq ((vb_mem_N1 _ _ _).2 ⟨hCs hxt', hadj⟩) with hxq | hqx
    · -- `p` decided toward `x`: a triangle `p → x → y → p`
      have hyp : y ≠ p := fun h' => hTq (by rw [← hxq, hTx, h'])
      have hyt' : y ∉ C t' := by
        intro hyt
        rcases h2 y hyt with h' | h'
        · exact hyp h'
        · exact hxy.ne h'.symm
      have hTyx : T y ≠ some x := fun h' => hnbx ⟨hyt', h'⟩
      have hyadj : lattice.Adj y p := by
        rcases sf_arc hy hpNx with h' | h'
        · exact absurd h'.symm hyp
        · exact h'
      obtain ⟨k, z, sy, -, hk2, hsy, -, hTy, hz, -⟩ := sf_removed hC hsx hysx hyt'
      have hzx : z ≠ x := fun h' => hTyx (by rw [hTy, h'])
      have hCsy : C t' ⊆ C sy := sf_anti hC (by omega)
      obtain ⟨-, hyz⟩ := sf_target_mem hz
      have hzxadj : lattice.Adj z x := by
        rcases sf_arc hz ((vb_mem_N1 _ _ _).2 ⟨hCsy hxt', hxy.symm⟩) with h' | h'
        · exact absurd h'.symm hzx
        · exact h'
      have hzp : p = z := by
        rcases sf_arc hz ((vb_mem_N1 _ _ _).2 ⟨hCsy hpt'', hyadj⟩) with h' | h'
        · exact h'
        · exact (sf_no_k4 hadj.symm hxy hyadj.symm hzxadj.symm h'.symm hyz).elim
      have hpx' : x ∈ targets (C s) p := by rw [hxq]; exact hq
      have hyp' : p ∈ targets (C sy) y := by rw [hzp]; exact hz
      exact sf_no_triangle hC IH' hst' hsx (by omega) hpt'' hpx' hy hyp'
    · -- `p` decided toward a common neighbour `q` of `p` and `x`, which went toward `x`
      have hqx' : q ≠ x := hqx.ne
      have hqt' : q ∉ C t' := by
        intro hqt
        rcases h2 q hqt with h' | h'
        · exact hqp h'
        · exact hqx' h'
      obtain ⟨k, z, sq, -, hk2, hsq, -, hTqz, hz, -⟩ := sf_removed hC hst' hqs hqt'
      have hzp : z ≠ p := fun h' => hTq (by rw [hTqz, h'])
      have hCsq : C t' ⊆ C sq := sf_anti hC (by omega)
      obtain ⟨-, hqz⟩ := sf_target_mem hz
      have hzpadj : lattice.Adj z p := by
        rcases sf_arc hz ((vb_mem_N1 _ _ _).2 ⟨hCsq hpt'', hpq.symm⟩) with h' | h'
        · exact absurd h'.symm hzp
        · exact h'
      have hzx : x = z := by
        rcases sf_arc hz ((vb_mem_N1 _ _ _).2 ⟨hCsq hxt', hqx⟩) with h' | h'
        · exact h'
        · exact (sf_no_k4 hadj hpq hqx.symm hzpadj.symm h'.symm hqz).elim
      have hqx_t : x ∈ targets (C sq) q := by rw [hzx]; exact hz
      by_cases hyp : y = p
      · -- a triangle `x → p → q → x`
        have hxp' : p ∈ targets (C sx) x := by rw [← hyp]; exact hy
        exact sf_no_triangle hC IH' hsx hst' (by omega) hxt' hxp' hq hqx_t
      · -- a rhombus: `p → q` and `x → y`, the two common neighbours of `p` and `x`
        have hyadj : lattice.Adj y p := by
          rcases sf_arc hy hpNx with h' | h'
          · exact absurd h'.symm hyp
          · exact h'
        have hyt' : y ∉ C t' := by
          intro hyt
          rcases h2 y hyt with h' | h'
          · exact hyp h'
          · exact hxy.ne h'.symm
        have hTyx : T y ≠ some x := fun h' => hnbx ⟨hyt', h'⟩
        have hqy : q ≠ y := by
          intro h'
          apply hTyx
          rw [← h', hTqz, hzx]
        exact sf_no_rhombus hC hadj hq hy hqx.symm hyadj.symm hqy

/-! ### One step of the trace -/

theorem sf_step {C : ℕ → Set Node} {T : Node → Option Node} (hC : StaleTrace C T) (t : ℕ)
    (IH : ∀ k ≤ t, Good (C k)) : Good (C (t + 1)) := by
  rcases hC t with h | ⟨p, q, s, hst, hpt, h, -, hq, hnb⟩
  · rw [h]
    exact IH t le_rfl
  · obtain ⟨hfin, -, hconn, hhole⟩ := IH t le_rfl
    rw [h]
    have hsub : C t ⊆ C s := sf_anti hC hst
    obtain ⟨o, hpo, hos⟩ := sf_empty_nbr hq
    have hholes := sf_holes_remove hhole hpo (fun h' => hos (hsub h'))
    obtain ⟨hqs, hpq⟩ := sf_target_mem hq
    obtain ⟨r, hr, hrp, hN⟩ : ∃ r ∈ C t, r ≠ p ∧
        ∀ y ∈ C t, lattice.Adj p y → y = r ∨ lattice.Adj r y := by
      by_cases hqt : q ∈ C t
      · exact ⟨q, hqt, hpq.ne.symm,
          fun y hy hpy => sf_arc hq ((vb_mem_N1 _ _ _).2 ⟨hsub hy, hpy⟩)⟩
      · have hTq : T q ≠ some p := fun h' => hnb ⟨hqt, h'⟩
        by_cases hN : ∃ y ∈ C t, lattice.Adj p y
        · obtain ⟨y1, hy1, hpy1⟩ := hN
          obtain ⟨k, z, sq, -, hk2, hsq, -, hTqz, hz, -⟩ := sf_removed hC hst hqs hqt
          have hzp : z ≠ p := fun h' => hTq (by rw [hTqz, h'])
          have hsq' : C t ⊆ C sq := sf_anti hC (by omega)
          obtain ⟨-, hqz⟩ := sf_target_mem hz
          have hzpadj : lattice.Adj z p := by
            rcases sf_arc hz ((vb_mem_N1 _ _ _).2 ⟨hsq' hpt, hpq.symm⟩) with h' | h'
            · exact absurd h'.symm hzp
            · exact h'
          have hall : ∀ y ∈ C t, lattice.Adj p y → y = z := by
            intro y hy hpy
            have hqy : lattice.Adj q y := by
              rcases sf_arc hq ((vb_mem_N1 _ _ _).2 ⟨hsub hy, hpy⟩) with h' | h'
              · exact (hqt (by rw [← h']; exact hy)).elim
              · exact h'
            rcases sf_arc hz ((vb_mem_N1 _ _ _).2 ⟨hsq' hy, hqy⟩) with h' | h'
            · exact h'
            · exact (sf_no_k4 hpq hzpadj.symm hqz hpy hqy h').elim
          have hzt : z ∈ C t := by rw [← hall y1 hy1 hpy1]; exact hy1
          exact ⟨z, hzt, hzp, fun y hy hpy => Or.inl (hall y hy hpy)⟩
        · have hN' : ∀ y ∈ C t, ¬ lattice.Adj p y := fun y hy hpy => hN ⟨y, hy, hpy⟩
          exact (sf_no_last hC IH hst (sf_singleton hconn hpt hN') hq hTq).elim
    exact ⟨hfin.subset (fun y hy => hy.1), ⟨r, hr, hrp⟩, sf_conn_remove hconn hr hrp hN, hholes⟩

/-- **P2 under stale views**: along a stale-view LESC trace from a good start, every contracted
set is good (finite, nonempty, simply connected). -/
theorem stale_safe {C : ℕ → Set Node} {T : Node → Option Node} (h0 : Good (C 0))
    (hC : StaleTrace C T) : ∀ t, Good (C t) := by
  have key : ∀ t, ∀ k ≤ t, Good (C k) := by
    intro t
    induction t with
    | zero =>
      intro k hk
      rw [Nat.le_zero.1 hk]
      exact h0
    | succ t ih =>
      intro k hk
      rcases Nat.lt_or_ge k (t + 1) with hlt | hge
      · exact ih k (Nat.lt_succ_iff.1 hlt)
      · rw [le_antisymm hk hge]
        exact sf_step hC t ih
  exact fun t => key t t le_rfl

end

end MobilityMatters.Survey.LeaderElectionAmoebots.SilbotLesc
