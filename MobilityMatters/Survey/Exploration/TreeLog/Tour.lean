module

public import MobilityMatters.Survey.Exploration.TreeLog.Sound
public import MobilityMatters.Survey.Exploration.TreeStopOrbit

@[expose] public section

/-!
# The Euler tour of a tree and its true pairing

On a tree, the walk from `δ = (s, 0)` has minimal period `L` (`tourLen`), every dart occurs exactly
once in `d₀, …, d_{L-1}` (`idx`), and pairing each step with the step crossing its reverse dart
(`μT`) passes all the checks of the certificate (`checks_true`).

`bal_return` (any port graph): a balanced interval whose pairs close through their entry ports is
a closed walk.
-/

namespace MobilityMatters.Survey.Exploration.TreeLog

open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Survey.Exploration.ChooseNextTree
open MobilityMatters.Survey.Exploration.TreePolylog

variable {V : Type*} {D : ℕ} {G : PortGraph V D}

/-- **A balanced interval is a closed walk** when its pairs close through their entry ports. -/
theorem bal_return (δ : Dart G) (μ : ℕ → ℕ)
    (hv2 : ∀ k, 1 ≤ k → k < μ k → (pd G δ (μ k - 1)).val = (ar G δ k).val) :
    ∀ a b, Bal μ a b → 1 ≤ a → nd G δ (b - 1) = nd G δ (a - 1) := by
  intro a b h
  induction h with
  | nil => intro _; rfl
  | cons a b hac hin hrest ih1 ih2 =>
    intro ha
    obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
    obtain ⟨c', hc'⟩ : ∃ c', μ (a' + 1) = c' + 1 := ⟨μ (a' + 1) - 1, by omega⟩
    rw [hc'] at hin hrest ih1 ih2 hac
    simp only [Nat.add_sub_cancel] at ih1 ih2 ⊢
    have h1 := ih1 (by omega)
    have h2 := ih2 (by omega)
    have hv := hv2 (a' + 1) (by omega) (by rw [hc']; omega)
    rw [hc', Nat.add_sub_cancel] at hv
    have hpv := pd_valid δ a'
    have hpc : pd G δ c' = ar G δ (a' + 1) := Fin.ext hv
    have hnc : nd G δ (c' + 1) = nd G δ a' := by
      rw [nd_succ, h1, hpc, nd_succ, ar_succ, G.rev_spec _ _ hpv]
    rw [h2, hnc]

/-! ## The tour of a tree -/

/-- The reverse of a dart. -/
def revD (d : Dart G) : Dart G := ⟨(G.nbr d.1.1 d.1.2, G.rev d.1.1 d.1.2), G.rev_valid _ _ d.2⟩

/-- Reversing a dart twice returns the original dart: `revD (revD d) = d` for every `d : Dart G`. The proof uses `G.rev_spec` and `ChooseNextTree.rev_rev` on the underlying port graph; no hypothesis on `G` beyond the membership of `d` is needed. -/
theorem revD_revD (d : Dart G) : revD (revD d) = d := by
  apply Subtype.ext
  show (G.nbr (G.nbr d.1.1 d.1.2) (G.rev d.1.1 d.1.2),
    G.rev (G.nbr d.1.1 d.1.2) (G.rev d.1.1 d.1.2)) = d.1
  rw [G.rev_spec _ _ d.2, ChooseNextTree.rev_rev G d.2]

section tour

variable [Fintype V] [DecidableEq V] (s : V) (h0 : 0 < G.degree s)

/-- The first dart of the tour. -/
def dart0 : Dart G := ⟨(s, ⟨0, lt_of_lt_of_le h0 (G.degree_le s)⟩), h0⟩

/-- The length of the tour: the minimal period of the first dart. -/
noncomputable def tourLen : ℕ := Function.minimalPeriod (next G) (dart0 s h0)

/-- The tour length is positive: `0 < tourLen s h0`. Here `tourLen s h0` is the minimal period of `next G` at `dart0 s h0` (the first dart, which needs `h0 : 0 < G.degree s`); positivity follows because `dart0 s h0` has some period (`exists_period`), so its minimal period is a member of the set of periods and hence positive. -/
theorem tourLen_pos : 0 < tourLen s h0 := by
  obtain ⟨N, hN, hp⟩ := exists_period G (dart0 s h0)
  exact Function.minimalPeriod_pos_of_mem_periodicPts ⟨N, hN, hp⟩

/-- The tour walk is periodic with period `tourLen s h0`: for every `i`, the dart at index `i + tourLen s h0` is the same as the dart at index `i`. This is `Function.iterate_minimalPeriod` applied to `wk G (dart0 s h0)`, since `wk` is iteration of `next G` and `tourLen s h0` is its minimal period at `dart0 s h0`. -/
theorem wk_periodic (i : ℕ) : wk G (dart0 s h0) (i + tourLen s h0) = wk G (dart0 s h0) i := by
  unfold wk tourLen
  rw [Function.iterate_add_apply, Function.iterate_minimalPeriod]

/-- The tour walk depends only on the index modulo the tour length: for every `i`, `wk G (dart0 s h0) (i % tourLen s h0) = wk G (dart0 s h0) i`. Each full period of `i` is removed with `wk_periodic`, leaving the remainder `i % tourLen s h0`. -/
theorem wk_mod (i : ℕ) : wk G (dart0 s h0) (i % tourLen s h0) = wk G (dart0 s h0) i := by
  conv_rhs => rw [← Nat.mod_add_div i (tourLen s h0)]
  induction i / tourLen s h0 with
  | zero => rfl
  | succ m ih => rw [Nat.mul_succ, ← Nat.add_assoc, wk_periodic, ih]

/-- Within a period, the darts are distinct. -/
theorem wk_inj {i j : ℕ} (hi : i < tourLen s h0) (hj : j < tourLen s h0)
    (h : wk G (dart0 s h0) i = wk G (dart0 s h0) j) : i = j := by
  by_contra hne
  wlog hij : i < j generalizing i j
  · exact this hj hi h.symm (Ne.symm hne) (by omega)
  have hp : Function.IsPeriodicPt (next G) (j - i) (dart0 s h0) := by
    have hinj := (next_injective G).iterate i
    apply hinj
    show (next G)^[i] ((next G)^[j - i] (dart0 s h0)) = (next G)^[i] (dart0 s h0)
    rw [← Function.iterate_add_apply, show i + (j - i) = j by omega]
    exact h.symm
  have := hp.minimalPeriod_le (by omega)
  unfold tourLen at hj
  omega

variable {H : SimpleGraph V} (ht : H.IsTree)
  (compat : ∀ v w, H.Adj v w ↔ ∃ p : Fin D, p.val < G.degree v ∧ G.nbr v p = w)

include ht compat in
/-- Every dart occurs in one period of the tour: for every `d : Dart G` there is an index `i < tourLen s h0` with `wk G (dart0 s h0) i = d`. The hypotheses are `ht : H.IsTree` and `compat : ∀ v w, H.Adj v w ↔ ∃ p : Fin D, p.val < G.degree v ∧ G.nbr v p = w`, which say that the port graph `G` realizes the adjacency of the tree `H`; the conclusion is the covering property of the minimal period (`TreeStopOrbit.period_covers_darts`), using `tourLen_pos` and `Function.iterate_minimalPeriod`. -/
theorem exists_idx (d : Dart G) : ∃ i < tourLen s h0, wk G (dart0 s h0) i = d := by
  have := TreeStopOrbit.period_covers_darts G H compat ht (dart0 s h0) (tourLen s h0)
    (tourLen_pos s h0) (Function.iterate_minimalPeriod) d
  exact this

/-- The time of a dart in the tour. -/
noncomputable def idx (d : Dart G) : ℕ := by
  classical
  exact if h : ∃ i < tourLen s h0, wk G (dart0 s h0) i = d then Nat.find h else 0

include ht compat in
/-- The time `idx s h0 d` of a dart `d` lies in one period and indeed names `d`: `idx s h0 d < tourLen s h0` and `wk G (dart0 s h0) (idx s h0 d) = d`. Here `idx` is the least such index (`Nat.find` of `exists_idx`), so the hypotheses `ht : H.IsTree` and `compat` (the port graph `G` realizes the adjacency of `H`) are needed for `exists_idx`; the two conclusions are exactly `Nat.find_spec`. -/
theorem idx_spec (d : Dart G) : idx s h0 d < tourLen s h0 ∧ wk G (dart0 s h0) (idx s h0 d) = d := by
  classical
  have h := exists_idx s h0 ht compat d
  unfold idx
  rw [dif_pos h]
  exact (Nat.find_spec h)

include ht compat in
/-- The index of a dart is unique within one period: if `i < tourLen s h0` and `wk G (dart0 s h0) i = d`, then `idx s h0 d = i`. It follows from `idx_spec` (which gives a witness below `tourLen s h0` for `d`) and injectivity of the walk below the period (`wk_inj`). -/
theorem idx_eq {d : Dart G} {i : ℕ} (hi : i < tourLen s h0) (h : wk G (dart0 s h0) i = d) :
    idx s h0 d = i :=
  wk_inj s h0 (idx_spec s h0 ht compat d).1 hi ((idx_spec s h0 ht compat d).2.trans h.symm)

/-- **The true pairing**: step `k` with the step crossing its reverse dart. -/
noncomputable def μT (k : ℕ) : ℕ := idx s h0 (revD (wk G (dart0 s h0) (k - 1))) + 1

include ht compat in
/-- The dart of step `μT k` is the reverse of the dart of step `k`. -/
theorem wk_μT (k : ℕ) : wk G (dart0 s h0) (μT s h0 k - 1) = revD (wk G (dart0 s h0) (k - 1)) := by
  unfold μT; rw [Nat.add_sub_cancel]; exact (idx_spec s h0 ht compat _).2

include ht compat in
/-- The true pairing stays in the range of steps `1, …, tourLen s h0`: for every `k`, `1 ≤ μT s h0 k ∧ μT s h0 k ≤ tourLen s h0`. By definition `μT s h0 k = idx s h0 (revD (wk G (dart0 s h0) (k - 1))) + 1`, so the lower bound is the `+ 1` and the upper bound is `idx_spec` applied to the reversed dart, which needs `ht : H.IsTree` and `compat`. -/
theorem μT_le (k : ℕ) : 1 ≤ μT s h0 k ∧ μT s h0 k ≤ tourLen s h0 := by
  have := (idx_spec s h0 ht compat (revD (wk G (dart0 s h0) (k - 1)))).1
  unfold μT; omega

include compat in
/-- No dart is its own reverse: `revD d ≠ d` for every `d : Dart G`. If `revD d = d`, the first components would give `H.Adj d.1.1 (G.nbr d.1.1 d.1.2)` via `compat`, but the endpoints of an adjacent pair are distinct (`H.ne_of_adj`), a contradiction; only `compat` is used. -/
theorem revD_ne (d : Dart G) : revD d ≠ d := by
  intro h
  have h1 := congrArg (fun x : Dart G => x.1.1) h
  simp only [revD] at h1
  have hadj : H.Adj d.1.1 (G.nbr d.1.1 d.1.2) := (compat _ _).2 ⟨d.1.2, d.2, rfl⟩
  rw [h1] at hadj
  exact H.ne_of_adj hadj rfl

include ht compat in
/-- The true pairing is an involution on the steps `1, …, tourLen s h0`: for `1 ≤ k` and `k ≤ tourLen s h0`, `μT s h0 (μT s h0 k) = k`. The proof uses `wk_μT` (the dart of step `μT s h0 k` is the reverse of the dart of step `k`), `revD_revD` (reversing twice is the identity), and `idx_eq` at `k - 1`, which is below `tourLen s h0` by `k ≤ tourLen s h0`; the hypotheses `ht` and `compat` enter through those lemmas. -/
theorem μT_invol (k : ℕ) (hk : 1 ≤ k) (hkL : k ≤ tourLen s h0) : μT s h0 (μT s h0 k) = k := by
  have h := wk_μT s h0 ht compat k
  show idx s h0 (revD (wk G (dart0 s h0) (μT s h0 k - 1))) + 1 = k
  rw [h, revD_revD, idx_eq s h0 ht compat (i := k - 1) (by omega) rfl]
  omega

/-- The dart of a time as a pair. -/
theorem wk_val (δ : Dart G) (i : ℕ) : (wk G δ i).1 = (nd G δ i, pd G δ i) := rfl

include ht compat in
/-- **The true pairing is non-crossing** (each edge is a bridge). -/
theorem μT_noncross (k k' : ℕ) (hk : 1 ≤ k) (hk'L : k' ≤ tourLen s h0) (h1 : k < k')
    (h2 : k' < μT s h0 k) (h3 : μT s h0 k < μT s h0 k') : False := by
  classical
  set δ := dart0 s h0
  set L := tourLen s h0
  set j := μT s h0 k
  set j' := μT s h0 k'
  have hj'L := (μT_le s h0 ht compat k').2
  set x := nd G δ (k - 1)
  set p := pd G δ (k - 1)
  have hpv : p.val < G.degree x := pd_valid δ (k - 1)
  have hk1 : k - 1 + 1 = k := by omega
  set y := nd G δ k
  have hy : y = G.nbr x p := by
    have := nd_succ δ (k - 1); rw [hk1] at this; exact this
  have hadj : H.Adj x y := by rw [hy]; exact (compat _ _).2 ⟨p, hpv, rfl⟩
  set Hm := H.deleteEdges {s(x, y)}
  -- the walk crosses `{x, y}` only at the steps `k` and `j`
  have hwj : wk G δ (j - 1) = revD (wk G δ (k - 1)) := wk_μT s h0 ht compat k
  have hstep : ∀ i, i < L → i ≠ k - 1 → i ≠ j - 1 → Hm.Adj (nd G δ i) (nd G δ (i + 1)) := by
    intro i hi hik hij
    rw [SimpleGraph.deleteEdges_adj]
    have hpi := pd_valid δ i
    refine ⟨by rw [nd_succ]; exact (compat _ _).2 ⟨_, hpi, rfl⟩, ?_⟩
    intro hmem
    rw [Set.mem_singleton_iff, Sym2.eq_iff] at hmem
    rcases hmem with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · -- the dart `x → y`
      apply hik
      apply wk_inj s h0 hi (by omega)
      apply Subtype.ext
      rw [wk_val, wk_val]
      refine Prod.ext ha ?_
      by_contra hne
      rw [nd_succ, hy] at hb
      have : G.nbr (nd G δ i) (pd G δ i) = G.nbr (nd G δ i) p := by rw [hb, ha]
      exact G.nbr_inj _ _ _ hpi (by rw [ha]; exact hpv) hne this
    · -- the dart `y → x`
      apply hij
      apply wk_inj s h0 hi (by have := (μT_le s h0 ht compat k).2; omega)
      rw [hwj]
      apply Subtype.ext
      rw [wk_val]
      show (nd G δ i, pd G δ i) = (G.nbr x p, G.rev x p)
      rw [← hy]
      refine Prod.ext ha ?_
      by_contra hne
      have hrv := G.rev_valid x p hpv
      rw [nd_succ] at hb
      have : G.nbr (nd G δ i) (pd G δ i) = G.nbr (nd G δ i) (G.rev x p) := by
        rw [hb, ha, hy, G.rev_spec x p hpv]
      exact G.nbr_inj _ _ _ hpi (by rw [ha, hy]; exact hrv) hne this
  -- inside the pair: reachable from `y`
  have hin : ∀ i, k ≤ i → i ≤ j - 1 → Hm.Reachable y (nd G δ i) := by
    intro i hi1 hi2
    induction i, hi1 using Nat.le_induction with
    | base => exact SimpleGraph.Reachable.refl _
    | succ i hi ih =>
      exact (ih (by omega)).trans (hstep i (by omega) (by omega) (by omega)).reachable
  -- after the pair: reachable from `x`
  have hjx : nd G δ j = x := by
    have hj1 : j - 1 + 1 = j := by have := (μT_le s h0 ht compat k).1; omega
    have hnd : nd G δ (j - 1) = G.nbr x p := congrArg (fun d : Dart G => d.1.1) hwj
    have hpd : pd G δ (j - 1) = G.rev x p := congrArg (fun d : Dart G => d.1.2) hwj
    have := nd_succ δ (j - 1)
    rw [hj1, hnd, hpd, G.rev_spec x p hpv] at this
    exact this
  have hout : ∀ i, j ≤ i → i ≤ L - 1 → Hm.Reachable x (nd G δ i) := by
    intro i hi1 hi2
    induction i, hi1 using Nat.le_induction with
    | base => rw [hjx]
    | succ i hi ih =>
      exact (ih (by omega)).trans (hstep i (by omega) (by omega) (by omega)).reachable
  -- the reverse of the dart of step `k'` is crossed at `j'`, after the pair
  have hwj' : wk G δ (j' - 1) = revD (wk G δ (k' - 1)) := wk_μT s h0 ht compat k'
  have hnode : nd G δ (j' - 1) = nd G δ k' := by
    have hn : nd G δ (j' - 1) = G.nbr (nd G δ (k' - 1)) (pd G δ (k' - 1)) :=
      congrArg (fun d : Dart G => d.1.1) hwj'
    have hk'1 : k' - 1 + 1 = k' := by omega
    have := nd_succ δ (k' - 1)
    rw [hk'1] at this
    rw [hn, this]
  have hr : Hm.Reachable x y := by
    have h4 := hout (j' - 1) (by omega) (by omega)
    have h5 := hin k' (by omega) (by omega)
    rw [hnode] at h4
    exact h4.trans h5.symm
  exact (SimpleGraph.isAcyclic_iff_forall_adj_isBridge.1 ht.isAcyclic hadj) hr

include ht compat in
/-- The paired step leaves by the entry port of the original step: for `1 ≤ k`, `(pd G (dart0 s h0) (μT s h0 k - 1)).val = (ar G (dart0 s h0) k).val`. By `wk_μT`, the port of the dart at `μT s h0 k - 1` is the reverse port of the dart at `k - 1`, which is exactly `ar G (dart0 s h0) k` (the reverse of the port left at `k - 1`); only the lower bound `1 ≤ k` is needed, and `ht`/`compat` enter through `wk_μT`. -/
theorem μT_v2 (k : ℕ) (hk : 1 ≤ k) :
    (pd G (dart0 s h0) (μT s h0 k - 1)).val = (ar G (dart0 s h0) k).val := by
  have h : pd G (dart0 s h0) (μT s h0 k - 1) = (revD (wk G (dart0 s h0) (k - 1))).1.2 :=
    congrArg (fun d : Dart G => d.1.2) (wk_μT s h0 ht compat k)
  rw [h]; rfl

include ht compat in
/-- The true pairing `μT s h0` is a `Pairing` of the steps `1, …, tourLen s h0`: it maps each step into that range (`μT_le`), has no fixed point (`revD_ne`, since `μT s h0 k = k` would give a dart equal to its reverse), is an involution (`μT_invol`), and is non-crossing (`μT_noncross`). The hypotheses `ht : H.IsTree` and `compat` (the port graph `G` realizes the adjacency of `H`) are used by those ingredients. -/
theorem μT_pairing : Pairing (tourLen s h0) (μT s h0) := by
  refine ⟨fun k _ _ => μT_le s h0 ht compat k, fun k hk hkL h => ?_,
    fun k hk hkL => μT_invol s h0 ht compat k hk hkL,
    fun k k' hk hk' h1 h2 h3 => μT_noncross s h0 ht compat k k' hk hk' h1 h2 h3⟩
  have := wk_μT s h0 ht compat k
  rw [h] at this
  exact revD_ne compat _ this.symm

include ht compat in
/-- **The true pairing passes the checks.** -/
theorem checks_true : Checks G (dart0 s h0) (tourLen s h0) (μT s h0) := by
  have hp := μT_pairing s h0 ht compat
  have hv2 : ∀ k, 1 ≤ k → k < μT s h0 k →
      (pd G (dart0 s h0) (μT s h0 k - 1)).val = (ar G (dart0 s h0) k).val :=
    fun k hk _ => μT_v2 s h0 ht compat k hk
  refine ⟨hp, fun k hk _ _ => μT_v2 s h0 ht compat k hk, ?_, ?_, ?_⟩
  · -- (V3)
    intro k c hk hc hen hcμ heq
    obtain ⟨h1, h2, h3⟩ := hen
    have hμk := μT_le s h0 ht compat k
    have hbal : Bal (μT s h0) (k + 1) c := by
      apply bal_of_pairing hp (c - (k + 1)) (k + 1) c rfl (by omega) (by omega) (by omega)
      intro i hi1 hi2
      have hr := hp.range i (by omega) (by omega)
      have hne := hp.ne i (by omega) (by omega)
      rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
      · -- a closing step: its partner is after `k`
        refine ⟨?_, by omega⟩
        by_contra hle
        have hinv := hp.invol i (by omega) (by omega)
        rcases Nat.lt_or_ge (μT s h0 i) k with h4 | h4
        · exact hp.noncross (μT s h0 i) k hr.1 (by omega) h4 (by omega) (by rw [hinv]; omega)
        · have : μT s h0 i = k := by omega
          rw [this] at hinv; omega
      · exact ⟨by omega, h3 i (by omega) hi2 hgt⟩
    have hret := bal_return (dart0 s h0) (μT s h0) hv2 (k + 1) c hbal (by omega)
    rw [Nat.add_sub_cancel] at hret
    apply ne_of_lt h2
    have hc1 : c - 1 < tourLen s h0 := by omega
    have heq' : wk G (dart0 s h0) (c - 1) = wk G (dart0 s h0) (μT s h0 k - 1) := by
      rw [wk_μT s h0 ht compat k]
      apply Subtype.ext
      rw [wk_val]
      show (nd G (dart0 s h0) (c - 1), pd G (dart0 s h0) (c - 1)) =
        (G.nbr (nd G (dart0 s h0) (k - 1)) (pd G (dart0 s h0) (k - 1)),
          G.rev (nd G (dart0 s h0) (k - 1)) (pd G (dart0 s h0) (k - 1)))
      have hk1 : k - 1 + 1 = k := by omega
      have hn := nd_succ (dart0 s h0) (k - 1)
      rw [hk1] at hn
      refine Prod.ext (hret.trans hn) (Fin.ext heq)
    have := wk_inj s h0 hc1 (by omega) heq'
    omega
  · -- (V4)
    intro c hc1 hcL hcμ hno heq
    have hbal : Bal (μT s h0) 1 c := by
      apply bal_of_pairing hp (c - 1) 1 c rfl le_rfl (by omega) (by omega)
      intro i hi1 hi2
      have hr := hp.range i hi1 (by omega)
      have hne := hp.ne i hi1 (by omega)
      rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
      · exact ⟨hr.1, by omega⟩
      · exact ⟨hr.1, hno i hi1 hi2 hgt⟩
    have hret := bal_return (dart0 s h0) (μT s h0) hv2 1 c hbal le_rfl
    have heq' : wk G (dart0 s h0) (c - 1) = wk G (dart0 s h0) 0 := by
      apply Subtype.ext
      rw [wk_val, wk_val]
      exact Prod.ext hret (Fin.ext heq)
    have := wk_inj s h0 (by omega) (tourLen_pos s h0) heq'
    omega
  · -- (V5)
    have := wk_periodic s h0 0
    rw [zero_add] at this
    have h := congrArg (fun d : Dart G => d.1.2.val) this
    exact h

include ht compat in
/-- The inside of a true pair is balanced. -/
theorem bal_inner (k : ℕ) (hk : 1 ≤ k) (hkL : k ≤ tourLen s h0) (hko : k < μT s h0 k) :
    Bal (μT s h0) (k + 1) (μT s h0 k) := by
  have hp := μT_pairing s h0 ht compat
  have hμk := μT_le s h0 ht compat k
  apply bal_of_pairing hp (μT s h0 k - (k + 1)) (k + 1) (μT s h0 k) rfl (by omega) (by omega)
    (by omega)
  intro i hi1 hi2
  have hr := hp.range i (by omega) (by omega)
  have hne := hp.ne i (by omega) (by omega)
  have hinv := hp.invol i (by omega) (by omega)
  have hinvk := hp.invol k hk hkL
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · refine ⟨?_, by omega⟩
    by_contra hle
    rcases Nat.lt_or_ge (μT s h0 i) k with h4 | h4
    · exact hp.noncross (μT s h0 i) k hr.1 hkL h4 (by omega) (by rw [hinv]; omega)
    · have : μT s h0 i = k := by omega
      rw [this] at hinv; omega
  · refine ⟨by omega, ?_⟩
    by_contra hle
    have h5 : μT s h0 i ≠ μT s h0 k := fun h => by
      have := congrArg (μT s h0) h; rw [hinv, hinvk] at this; omega
    exact hp.noncross k i hk (by omega) (by omega) hi2 (by omega)

end tour

end MobilityMatters.Survey.Exploration.TreeLog
