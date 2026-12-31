module

public import MobilityMatters.Survey.Dispersion.DirectedDeficiency

@[expose] public section

/-!
# Dispersion on simple directed graphs in `O(max(φ, 1) k²)` rounds, without the number of arcs (hub task #7407)

**Row.** `Claims.dispersion.obligation_Italiano2022Directed_directed_1` over `model_directed`.  Source bounds, with
`φ` the deficiency (p. 4; the paper writes `d`): `O(φ k²)` rounds and `O(k log (k + Δ_out))` bits
([Italiano2022Directed] Theorem 1(a), p. 2), and `O(φ k² + m)` rounds (Corollary 2, p. 5).

**Graphs.** The paper's graphs are `G = (V, E)` with `m = |E|` (p. 3 and 4), which we read as directed graphs without loops
and parallel arcs (`Simple`).  The engine's `DiGraph` admits both, and with parallel arcs `O(max(φ, 1) k²)` rounds
are not possible (`DirectedEulerian.not_max_deficiency_only`; the witness there has loops and parallel arcs).

**Result.** Without parallel arcs the term `m` is not needed: the program of `DirectedDeficiency` (OURS, not
the paper's Kwek exploration of §4), unchanged, disperses from EVERY start in at most `80 (φ k² + 5 k²)` rounds.
The reason: a used port of a claimed node leads to a claimed node or to the node of the group, and different ports
lead to different nodes; so a search with `c` claimed nodes has used at most `c (c + 1)` arcs (`used_le`).
For `φ ≥ 1` this is Theorem 1(a).  For `φ = 0` Theorem 1(a) as printed is false also on simple graphs: the
directed cycle (Theorem 3, p. 4).

| statement | Lean name | status |
|---|---|---|
| at most `c + 1` used ports per node; hypothesis `NoParallel` | `cu_le` | PROVED |
| a search with `c` claimed nodes makes at most `3 c² + 2 c + φ_C c²` steps; hypothesis `NoParallel` | `steps_simple` | PROVED |
| `u` searches out of time: `u N ≤ φ k² + 5 k²`; hypothesis `NoParallel` | `late_simple` | PROVED |
| dispersed after at most `80 (φ k² + 5 k²)` rounds, every start; hypotheses `InstanceOk`, `NoParallel` | `simple_time` | PROVED (by our program) |
| Theorem 1(a), simple graphs with `φ ≥ 1`: `O(φ k²)` rounds and `O(k log (k + Δ_out))` bits, one program | `Theorem1aPos`, `theorem1a_pos` | PROVED (by our program) |
| all simple graphs: `O(max(φ, 1) k²)` rounds, same bits, one program | `Theorem1aMax`, `theorem1a_max` | PROVED (by our program) |
| Theorem 1(a) as printed, all simple graphs, `φ = 0` included | `Theorem1aPrinted`, `not_theorem1a_printed` | REFUTED (directed cycle, `φ = 0`) |
| Theorem 1(a) for Kwek's exploration itself; the crash bound `O(f φ k²)` | — | NOT FORMALISED |

`InstanceOk` (strongly connected, `k ≤ n`, distinct labels below `k + k²`) is the class of the model.
-/

namespace MobilityMatters.Survey.Dispersion.DirectedSimple

open MobilityMatters.Formalization
open MobilityMatters.Assemble.DirectedAgents
open MobilityMatters.Survey.Dispersion.DirectedRows (cycleGraph cycleInst cycleInst_ok cycle_lower deg_pos)
open MobilityMatters.Survey.Dispersion.DirectedTime (hd hd_port)
open MobilityMatters.Survey.Dispersion.DirectedDeficiency

/-! ## Simple directed graphs -/

/-- No two ports of a node lead to the same node. -/
def NoParallel {n : ℕ} (G : DiGraph n) : Prop := ∀ v, Function.Injective (G.head v)

/-- A **simple** directed graph: no loops and no parallel arcs. -/
def Simple {n : ℕ} (G : DiGraph n) : Prop := (∀ v p, G.head v p ≠ v) ∧ NoParallel G

/-! ## The used arcs of one search -/

section
variable {n : ℕ} {G : DiGraph n}

/-- **At most `c + 1` ports of a node are used** while `c` nodes are claimed. -/
theorem cu_le (hp : NoParallel G) {S : SS n} (hI : Inv G S) (u : Fin n) : cu S u ≤ S.V.card + 1 := by
  have h1 : (Finset.range (cu S u)).card ≤ (insert S.y S.V).card := by
    refine Finset.card_le_card_of_injOn (fun p => hd G u p) (fun p h => ?_) (fun p h p' h' e => ?_)
    · have hlt : p < (S.reg u).cur := Finset.mem_range.1 (Finset.mem_coe.1 h)
      show hd G u p ∈ insert S.y S.V
      rcases hI.cmp u p hlt with ⟨h2, -⟩ | ⟨h2, -⟩
      · exact Finset.mem_insert.2 (Or.inl h2)
      · exact Finset.mem_insert.2 (Or.inr h2)
    · have a : p < G.deg u := lt_of_lt_of_le (Finset.mem_range.1 (Finset.mem_coe.1 h)) (hI.cdeg u)
      have a' : p' < G.deg u := lt_of_lt_of_le (Finset.mem_range.1 (Finset.mem_coe.1 h')) (hI.cdeg u)
      have e' : hd G u p = hd G u p' := e
      have e1 : hd G u p = G.head u ⟨p, a⟩ := hd_port G u ⟨p, a⟩
      have e2 : hd G u p' = G.head u ⟨p', a'⟩ := hd_port G u ⟨p', a'⟩
      exact congrArg Fin.val (hp u (e1.symm.trans (e'.trans e2)))
  rw [Finset.card_range] at h1
  exact h1.trans (Finset.card_insert_le _ _)

/-- **A search with `c` claimed nodes has used at most `c (c + 1)` arcs.** -/
theorem used_le (hp : NoParallel G) {S : SS n} (hI : Inv G S) :
    ∑ v, cu S v ≤ S.V.card * (S.V.card + 1) := by
  rw [← Finset.sum_subset (f := cu S) (Finset.subset_univ S.V) fun v _ hv => hI.cz v hv]
  have h := Finset.sum_le_card_nsmul S.V (cu S) (S.V.card + 1) fun v _ => cu_le hp hI v
  rwa [smul_eq_mul] at h

/-- The steps are paid for by the used arcs (`steps_le` before the used arcs are counted as all arcs). -/
theorem steps_used {S : SS n} {a : ℕ} (hI : Inv G S) (h : Good G S a) :
    a ≤ ∑ v, cu S v + S.V.card + (phiS G S + 2) * S.V.card * S.V.card := by
  have hfull : ∀ v ∈ exh G S, (cu S v : ℤ) = G.deg v := fun v hv => by
    have h1 := (Finset.mem_filter.1 hv).2
    have h2 : cu S v ≤ G.deg v := hI.cdeg v
    exact_mod_cast le_antisymm h2 h1
  have hsub : ∀ v, (uin G (cu S) v : ℤ) - G.deg v ≤ ((uin G (cu S) v - G.deg v : ℕ) : ℤ) := fun v => by
    omega
  have key : ∃ T, T ≤ (phiS G S + 2) * (exh G S).card ∧ a ≤ budget S T := by
    rcases h with ⟨β, w, T, es, x, h⟩ | ⟨β, w, T, h⟩
    · refine ⟨T, core_bound h.core h.les x fun v hv => ?_, h.time⟩
      have h1 := h.bal v
      have h2 := hfull v hv
      have h3 := hsub v
      have h4 : (0 : ℤ) ≤ if v = S.y then 1 else 0 := by split_ifs <;> norm_num
      linarith
    · obtain ⟨ρ, -, h2⟩ := h.time
      refine ⟨T, core_bound h.core le_rfl S.y fun v hv => ?_, by omega⟩
      have h1 := h.bal v
      have h2 := hfull v hv
      have h3 := hsub v
      have h4 : (0 : ℤ) ≤ if v = S.y then 1 else 0 := by split_ifs <;> norm_num
      linarith
  obtain ⟨T, h1, h2⟩ := key
  have h4 : (exh G S).card ≤ S.V.card := Finset.card_filter_le _ _
  have h5 : T * S.V.card ≤ (phiS G S + 2) * S.V.card * S.V.card :=
    Nat.mul_le_mul_right _ (h1.trans (Nat.mul_le_mul_left _ h4))
  unfold budget at h2
  rw [hI.c_eq] at h2
  omega

/-- **The step bound without the arcs.** -/
theorem steps_simple (hp : NoParallel G) {S : SS n} {a : ℕ} (hI : Inv G S) (h : Good G S a) :
    a ≤ 3 * (S.V.card * S.V.card) + 2 * S.V.card + phiS G S * (S.V.card * S.V.card) := by
  have h1 := steps_used hI h
  have h2 := used_le hp hI
  have e1 : S.V.card * (S.V.card + 1) = S.V.card * S.V.card + S.V.card := by ring
  have e2 : (phiS G S + 2) * S.V.card * S.V.card =
      phiS G S * (S.V.card * S.V.card) + 2 * (S.V.card * S.V.card) := by ring
  rw [e1] at h2
  rw [e2] at h1
  omega

end

/-! ## One stage -/

section
variable {k n : ℕ} {G : DiGraph n} {lab : Fin k → ℕ} {j : ℕ}

/-- **The searches that ran out of time**, without the arcs. -/
theorem late_simple (hp : NoParallel G) {x : Cf k n} {τ : ℕ} (hx : RF x j τ) {Q : Finset ℕ} {S : ℕ → SS n}
    {N : ℕ} (h : EX G j Q S N x) (T : Finset ℕ)
    (hT : ∀ q ∈ T, ∃ i j' τ' σ mx, (x i).2 = .U j' τ' q σ mx true) :
    T.card * N ≤ deficiency G * k ^ 2 + 5 * k ^ 2 := by
  classical
  have hTQ : ∀ q ∈ T, q ∈ Q ∧ Good G (S q) N := fun q hq => by
    obtain ⟨i, j', τ', σ, mx, h1⟩ := hT q hq
    obtain ⟨h2, -, -, h3⟩ := h.al _ _ _ _ _ _ h1
    exact ⟨h2, h3⟩
  have hocc : ∀ q ∈ T, ∀ v ∈ (S q).V, ∃ i, (x i).1 = v := fun q hq v hv => by
    obtain ⟨i, h3, -⟩ := h.own q (hTQ q hq).1 v hv
    exact ⟨i, h3⟩
  have hdis : Set.PairwiseDisjoint (↑T : Set ℕ) fun q => (S q).V := by
    intro q hq q' hq' hne
    rw [Function.onFun, Finset.disjoint_left]
    intro v h2 h3
    obtain ⟨i, e1, e2⟩ := h.own q (hTQ q hq).1 v h2
    obtain ⟨i', e3, e4⟩ := h.own q' (hTQ q' hq').1 v h3
    have := hx.uniq i i' ⟨_, _, _, e2⟩ ⟨_, _, _, e4⟩ (e1.trans e3.symm)
    subst this
    rw [e2] at e4
    injection e4 with _ e
    exact hne e
  set U := T.biUnion fun q => (S q).V with hU
  have hUk : U.card ≤ k := card_le_of_occ x U fun v hv => by
    obtain ⟨q, hq, hv⟩ := Finset.mem_biUnion.1 hv
    exact hocc q hq v hv
  have hsum : ∀ f : Fin n → ℕ, ∑ q ∈ T, ∑ v ∈ (S q).V, f v = ∑ v ∈ U, f v := fun f =>
    (Finset.sum_biUnion hdis).symm
  have hone : ∀ q ∈ T, N ≤ phiS G (S q) * k ^ 2 + 5 * k * ∑ _v ∈ (S q).V, 1 := by
    intro q hq
    obtain ⟨h1, h2⟩ := hTQ q hq
    have h3 := steps_simple hp (h.inv q h1) h2
    have h4 : (S q).V.card ≤ k := card_le_of_occ x _ (hocc q hq)
    rw [← Finset.card_eq_sum_ones]
    set c := (S q).V.card
    set P := phiS G (S q)
    have e2 : P * (c * c) ≤ P * k ^ 2 := by
      rw [pow_two]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul h4 h4)
    have e3 : c * c ≤ k * c := Nat.mul_le_mul_right _ h4
    have e4 : c ≤ k * c := by
      rcases Nat.eq_zero_or_pos c with h5 | h5
      · rw [h5]; exact Nat.zero_le _
      · exact Nat.le_mul_of_pos_left _ (by omega)
    have e5 : 5 * k * c = 5 * (k * c) := by ring
    rw [e5]
    omega
  have hall := Finset.sum_le_sum hone
  rw [Finset.sum_const, smul_eq_mul, Finset.sum_add_distrib, ← Finset.sum_mul,
    ← Finset.mul_sum, hsum, ← Finset.card_eq_sum_ones] at hall
  have h1 : 5 * k * U.card ≤ 5 * k ^ 2 := by
    calc 5 * k * U.card ≤ 5 * k * k := Nat.mul_le_mul_left _ hUk
      _ = 5 * k ^ 2 := by ring
  have hphi1 : ∑ q ∈ T, phiS G (S q) ≤ deficiency G := by
    refine (Finset.sum_le_sum fun q hq => phiS_le_def (h.inv q (hTQ q hq).1)).trans ?_
    rw [hsum]
    exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  have h2 := Nat.mul_le_mul_right (k ^ 2) hphi1
  omega

/-- **One stage with its searches**: as `DirectedDeficiency.stage`, but the searches that ran out of time are
named, so that their steps can be counted in another way. -/
theorem stage_searches (hl : Function.Injective lab) (hsc : G.StronglyConnected) (hdeg : ∀ v, 0 < G.deg v)
    (hkn : k ≤ n) (v₀ : Fin n) (i₀ : Fin k) {x : Cf k n} (hx : RF x j 0)
    (hle : ∀ i mk r g, (x i).2 = .S mk r g → mk ≤ j) (hk : k ≤ NN j) :
    ∃ (z : Cf k n) (Q T : Finset ℕ) (S : ℕ → SS n), RF z j (NN j + 1) ∧ EX G j Q S (NN j) z ∧
      (∀ q ∈ T, ∃ i j' τ' σ mx, (z i).2 = .U j' τ' q σ mx true) ∧
      2 * (multi ((nx G lab)^[4 * NN j + 1] x)).card ≤ (multi x).card + T.card := by
  classical
  have hN := NN_pos j
  have h1 := nz_NF (lab := lab) hl hx
  obtain ⟨Q, S₀, h2, h3⟩ := root_round (G := G) hl hdeg h1 v₀ fun i mk r g hi => by
    rcases nz_cases (lab := lab) x i with h | ⟨h, -⟩
    · rw [h] at hi; exact hle i mk r g hi
    · rw [h] at hi; injection hi with e; omega
  have h3' : Q.card ≤ (multi x).card := h3
  have h4 := mvR_RF (G := G) (lab := lab) h1
  rw [tick_lt (by omega)] at h4
  obtain ⟨S, h5, h6⟩ := explore hl hsc hdeg hkn h4 h2 (NN j) le_rfl
  set z := (nx G lab)^[NN j] (mvR G lab (nz lab x)) with hz
  have h6 : RF z j (NN j + 1) := by rw [Nat.add_comm (NN j) 1]; exact h6
  have hZ : (nx G lab)^[4 * NN j + 1] x = (nx G lab)^[3 * NN j] z := by
    have h7 : (nx G lab)^[3 * NN j + (NN j + 1)] x = (nx G lab)^[3 * NN j] z := by
      rw [hz, ← Function.iterate_add_apply, ← Nat.add_assoc, Function.iterate_succ_apply]
      rfl
    rw [← h7]; congr 1; omega
  obtain ⟨h7, -, h8⟩ := walk_inv (G := G) hl h6 h5.le (3 * NN j) le_rfl
  have h8 := h8 rfl
  let T : Finset ℕ := Q.filter fun q => ∃ i j' τ' σ mx, (z i).2 = .U j' τ' q σ mx true
  refine ⟨z, Q, T, S, h6, h5, fun q hq => (Finset.mem_filter.1 hq).2, ?_⟩
  rw [hZ]
  -- an unsettled robot on every node with two robots
  have hex : ∀ v, ∃ i, v ∈ multi ((nx G lab)^[3 * NN j] z) →
      ((nx G lab)^[3 * NN j] z i).1 = v ∧ ¬ ((nx G lab)^[3 * NN j] z i).2.IsS := by
    intro v
    by_cases hv : v ∈ multi ((nx G lab)^[3 * NN j] z)
    · have hv' := hv
      simp only [multi, Finset.mem_filter, Finset.mem_univ, true_and] at hv'
      obtain ⟨i, i', hne, e1, e2⟩ := hv'
      by_cases hs : ((nx G lab)^[3 * NN j] z i).2.IsS
      · by_cases hs' : ((nx G lab)^[3 * NN j] z i').2.IsS
        · exact absurd (h8.uniq i i' hs hs' (e1.trans e2.symm)) hne
        · exact ⟨i', fun _ => ⟨e2, hs'⟩⟩
      · exact ⟨i, fun _ => ⟨e1, hs⟩⟩
    · exact ⟨i₀, fun h => absurd h hv⟩
  choose c hc using hex
  have hrob : ∀ v ∈ multi ((nx G lab)^[3 * NN j] z), ¬ (z (c v)).2.IsS := fun v hv hs => by
    have := h7.keep _ hs
    exact (hc v hv).2 (by rw [this]; exact hs)
  refine le_trans (DirectedTime.count_two (multi ((nx G lab)^[3 * NN j] z)) Q T (Finset.filter_subset _ _)
    (fun v q => DirectedTime.Conn (ptr G j z) (S q).y (z (c v)).1) ?_ ?_) (Nat.add_le_add_right h3' _)
  · intro v hv v' hv' q _ r1 r2
    have := walk_meet hl h6 h5.le hk (hc v hv).2 (hc v' hv').2 (r1.symm.trans r2)
    rw [(hc v hv).1, (hc v' hv').1] at this
    exact this
  · intro v hv
    rcases (z (c v)).2.isS_or with hs | ⟨a, b, r, σ, mx, al, hs⟩
    · exact absurd hs (hrob v hv)
    cases al with
    | true =>
      obtain ⟨g1, g2, -⟩ := h5.al _ _ _ _ _ _ hs
      refine Or.inl ⟨r, Finset.mem_filter.2 ⟨g1, _, _, _, _, _, hs⟩, ?_⟩
      rw [g2]; exact DirectedTime.Conn.refl _
    | false =>
      obtain ⟨g1, g2, -, i', r', g, g3, g4, g5⟩ := h5.dd _ _ _ _ _ _ hs
      obtain ⟨m1, m2, -⟩ := h5.mark _ _ _ g4
      refine Or.inr ⟨r, g1, r', m1, g5.symm, ?_, ?_⟩
      · rw [g2]; exact DirectedTime.Conn.refl _
      · rw [g3] at m2
        exact (search_conn h6 h5 m1 m2).symm

end

/-! ## The time -/

/-- The robots are on distinct nodes by round `80 (φ k² + 5 k²)`. -/
theorem simple_dispersed {w : DInstance} (hw : InstanceOk w) (hp : NoParallel w.G) :
    ∃ T, T ≤ 80 * (deficiency w.G * w.team ^ 2 + 5 * w.team ^ 2) ∧
      Function.Injective fun i => (tr w T i).1 := by
  classical
  by_cases hn : 2 ≤ w.n
  · have hst := stage_start hw hn
    obtain ⟨hsc, hkn, hl, -⟩ := hw
    have hk := w.hteam
    let i₀ : Fin w.team := ⟨0, hk⟩
    have hsq : w.team * w.team ≤ deficiency w.G * w.team ^ 2 + 5 * w.team ^ 2 := by
      have e : w.team ^ 2 = w.team * w.team := pow_two _
      omega
    obtain ⟨J, h1, h2⟩ := halving (a := fun j => (multi (tr w (TT j))).card) hk hsq
      (fun j => multi_card_le _) (fun j hj => by
        obtain ⟨i1, i2, -⟩ := hst j
        obtain ⟨z, Q, T, S, h3, h4, h5, h6⟩ := stage_searches hl hsc (fun v => deg_pos hsc hn v) hkn
          (w.start i₀) i₀ i1 i2 hj
        have hrun : tr w (TT (j + 1)) = (nx w.G w.labels)^[4 * NN j + 1] (tr w (TT j)) := tr_add w _ _
        rw [← hrun] at h6
        exact ⟨T.card, h6, late_simple hp h3 h4 T h5⟩)
    refine ⟨TT J, h2, fun i i' he => ?_⟩
    by_contra hne
    have h3 : (tr w (TT J) i).1 ∈ multi (tr w (TT J)) := by
      simp only [multi, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨i, i', hne, rfl, he.symm⟩
    rw [Finset.card_eq_zero.1 h1] at h3
    exact absurd h3 (Finset.notMem_empty _)
  · exact ⟨0, Nat.zero_le _, inj_of_small hw hn 0⟩

/-- **The time without parallel arcs**: `80 (φ k² + 5 k²)` rounds from every start.  Loops are allowed. -/
theorem simple_time {w : DInstance} (hop : Bool) (hw : InstanceOk w) (hp : NoParallel w.G) :
    DTimeBound hop prog w (80 * (deficiency w.G * w.team ^ 2 + 5 * w.team ^ 2)) := by
  obtain ⟨T, hT, hinj⟩ := simple_dispersed hw hp
  obtain ⟨h1, h2⟩ := tr_static w hinj
  refine ⟨T, hT, ?_, fun t' ht' i => ?_⟩
  · rw [run_eq]; exact hinj
  · rw [run_eq, run_eq]
    show (tr w t' i).1 = (tr w T i).1
    rcases Nat.eq_or_lt_of_le ht' with rfl | hlt
    · rfl
    · obtain ⟨s, rfl⟩ : ∃ s, t' = T + 1 + s := ⟨t' - (T + 1), by omega⟩
      rw [h1 s]; exact h2.2 i

/-! ## Theorem 1(a) -/

/-- Deterministic dispersion from every start on the instances of the class `P`, by one program, with
`O(k log (k + Δ_out))` bits and `O(f)` rounds at the same time. -/
def DispersesIn (P : DInstance → Prop) (f : DInstance → ℕ) : Prop :=
  ClaimTOn MobilityMatters.Survey.Dispersion.Models.model_directed (fun w => P w) .finite .finite
    (.bigO (fun w => MobilityMatters.Survey.Dispersion.Models.model_directed.team w *
      Nat.log2 (MobilityMatters.Survey.Dispersion.Models.model_directed.team w +
        MobilityMatters.Survey.Dispersion.Models.model_directed.degree w)))
    (.bigO (fun w => f w))

/-- **[Italiano2022Directed] Theorem 1(a) as printed** (p. 2), on all simple graphs: `O(φ k²)` rounds. -/
def Theorem1aPrinted : Prop :=
  DispersesIn (fun w => Simple w.G) fun w => deficiency w.G * w.team ^ 2

/-- **Theorem 1(a) on the simple graphs with `φ ≥ 1`.** -/
def Theorem1aPos : Prop :=
  DispersesIn (fun w => Simple w.G ∧ 1 ≤ deficiency w.G) fun w => deficiency w.G * w.team ^ 2

/-- Theorem 1(a) with `max(φ, 1)` in place of `φ`, on all simple graphs. -/
def Theorem1aMax : Prop :=
  DispersesIn (fun w => Simple w.G) fun w => max (deficiency w.G) 1 * w.team ^ 2

/-- The program meets the bounds on every class without parallel arcs on which `f` is at least `φ k²` and `k²`. -/
theorem dispersesIn_of {P : DInstance → Prop} {f : DInstance → ℕ} (w₀ : DInstance) (h₀ : InstanceOk w₀)
    (hP₀ : P w₀) (hP : ∀ w, P w → NoParallel w.G)
    (hf : ∀ w, P w → deficiency w.G * w.team ^ 2 ≤ f w ∧ w.team ^ 2 ≤ f w) : DispersesIn P f := by
  refine ⟨prog, 0, ⟨w₀, ⟨h₀, trivial⟩, hP₀⟩, trivial,
    ⟨500, fun w hw => ?_⟩, ⟨⟨480, fun w hw => ?_⟩, fun w hw => ⟨_, simple_time _ hw.1.1 (hP w hw.2)⟩⟩,
    fun w hw => ⟨?_, _, deficiency_mem _ hw.1.1⟩⟩
  · change DInstance at w
    exact deficiency_bits_bigO (w := w)
      MobilityMatters.Survey.Dispersion.Models.parts_directed.communication.hHop hw.1.1
  · change DInstance at w
    show dTime _ prog w ≤ 480 * f w + 480
    have h1 := dTime_le (simple_time
      MobilityMatters.Survey.Dispersion.Models.parts_directed.communication.hHop hw.1.1 (hP w hw.2))
    obtain ⟨h2, h3⟩ := hf w hw.2
    refine h1.trans ?_
    omega
  · obtain ⟨t, -, ht⟩ := simple_time
      MobilityMatters.Survey.Dispersion.Models.parts_directed.communication.hHop hw.1.1 (hP w hw.2)
    exact ⟨t, ht⟩

/-! ### A simple graph with deficiency at least `1` -/

/-- The arcs `0 → 1`, `1 → 0`, `1 → 2`, `2 → 0`. -/
def triG : DiGraph 3 where
  deg v := if v = 1 then 2 else 1
  head v p := if v = 1 then (if p.val = 0 then 0 else 2) else if v = 0 then 1 else 0

theorem tri_simple : Simple triG := by
  have h1 : ∀ v : Fin 3, ∀ p : Fin (triG.deg v), triG.head v p ≠ v := by decide
  have h2 : ∀ v : Fin 3, ∀ p q : Fin (triG.deg v), triG.head v p = triG.head v q → p = q := by decide
  exact ⟨h1, fun v p q e => h2 v p q e⟩

theorem tri_deficiency : 1 ≤ deficiency triG := by
  by_contra h
  have h0 : deficiency triG = 0 := by omega
  have h1 := (deficiency_eq_zero_iff triG).1 h0 0
  have h2 : indeg triG 0 = 2 := by decide
  have h3 : triG.deg 0 = 1 := by decide
  omega

/-- Three robots on node `0`. -/
def triInst : DInstance := ⟨3, triG, 3, by norm_num, fun _ => 0, fun i => i.val⟩

theorem tri_ok : InstanceOk triInst := by
  have d0 : 0 < triG.deg 0 := by decide
  have d1 : 0 < triG.deg 1 := by decide
  have d1' : 1 < triG.deg 1 := by decide
  have d2 : 0 < triG.deg 2 := by decide
  have e01 : triG.head 0 ⟨0, d0⟩ = 1 := by decide +revert
  have e10 : triG.head 1 ⟨0, d1⟩ = 0 := by decide +revert
  have e12 : triG.head 1 ⟨1, d1'⟩ = 2 := by decide +revert
  have e20 : triG.head 2 ⟨0, d2⟩ = 0 := by decide +revert
  have s01 : ∀ u, triG.Reach 1 u → triG.Reach 0 u := fun u h => .step 0 ⟨0, d0⟩ u (by rw [e01]; exact h)
  have s10 : ∀ u, triG.Reach 0 u → triG.Reach 1 u := fun u h => .step 1 ⟨0, d1⟩ u (by rw [e10]; exact h)
  have s12 : ∀ u, triG.Reach 2 u → triG.Reach 1 u := fun u h => .step 1 ⟨1, d1'⟩ u (by rw [e12]; exact h)
  have s20 : ∀ u, triG.Reach 0 u → triG.Reach 2 u := fun u h => .step 2 ⟨0, d2⟩ u (by rw [e20]; exact h)
  have h0 : ∀ u : Fin 3, triG.Reach 0 u := by
    intro u
    have hu : u = 0 ∨ u = 1 ∨ u = 2 := by revert u; decide
    rcases hu with rfl | rfl | rfl
    · exact .refl _
    · exact s01 _ (.refl _)
    · exact s01 _ (s12 _ (.refl _))
  refine ⟨?_, le_rfl, fun i i' h => Fin.ext h, fun i => ?_⟩
  · show ∀ v u : Fin 3, triG.Reach v u
    intro v u
    have hv : v = 0 ∨ v = 1 ∨ v = 2 := by revert v; decide
    rcases hv with rfl | rfl | rfl
    · exact h0 u
    · exact s10 _ (h0 u)
    · exact s20 _ (h0 u)
  · have h : i.val < 3 := i.isLt
    show i.val < 3 + 3 ^ 2
    omega

/-! ### The theorem and its limits -/

/-- **[Italiano2022Directed] Theorem 1(a) on simple graphs with `φ ≥ 1`**, by our program. -/
theorem theorem1a_pos : Theorem1aPos :=
  dispersesIn_of triInst tri_ok ⟨tri_simple, tri_deficiency⟩ (fun _ h => h.1.2)
    fun w h => ⟨le_rfl, Nat.le_mul_of_pos_left (w.team ^ 2) h.2⟩

/-- **`O(max(φ, 1) k²)` rounds on all simple graphs**, by our program. -/
theorem theorem1a_max : Theorem1aMax :=
  dispersesIn_of triInst tri_ok tri_simple (fun _ h => h.2)
    fun w _ => ⟨Nat.mul_le_mul_right (w.team ^ 2) (le_max_left _ _),
      Nat.le_mul_of_pos_left (w.team ^ 2) (lt_of_lt_of_le Nat.one_pos (le_max_right _ _))⟩

theorem cycle_simple (k : ℕ) (hk : 1 ≤ k) (h2 : 2 ≤ k) : Simple (cycleGraph k hk) := by
  refine ⟨fun v p e => ?_, fun v p q _ => ?_⟩
  · have e' : (v.val + 1) % k = v.val := congrArg Fin.val e
    have hv := v.isLt
    rcases Nat.lt_or_ge (v.val + 1) k with h | h
    · rw [Nat.mod_eq_of_lt h] at e'; omega
    · have h3 : v.val + 1 = k := by omega
      rw [h3, Nat.mod_self] at e'; omega
  · have h3 : p.val < 1 := p.isLt
    have h4 : q.val < 1 := q.isLt
    exact Fin.ext (by omega)

/-- **Theorem 1(a) as printed fails at `φ = 0`, on a simple graph**: `k` robots on one node of the directed cycle of
`k` nodes need `k - 1` rounds. -/
theorem not_theorem1a_printed : ¬ Theorem1aPrinted := by
  rintro ⟨alg, C, -, -, -, ⟨⟨C', ht⟩, -⟩, hs⟩
  have hk : 1 ≤ C' + 2 := by omega
  have hS := cycle_simple (C' + 2) hk (by omega)
  obtain ⟨⟨t, h1⟩, -⟩ := hs (cycleInst (C' + 2) hk) ⟨⟨cycleInst_ok _ hk, trivial⟩, hS⟩
  have h2 := ht (cycleInst (C' + 2) hk) ⟨⟨cycleInst_ok _ hk, trivial⟩, hS⟩
  have hb : ∃ T, DTimeBound _ alg (cycleInst (C' + 2) hk) T := ⟨t, t, le_rfl, h1⟩
  have h3 := dTime_ge hb (fun t' h => Nat.sub_le_of_le_add (cycle_lower _ alg (C' + 2) hk t' h))
  have h4 : dTime MobilityMatters.Survey.Dispersion.Models.parts_directed.communication.hHop alg
      (cycleInst (C' + 2) hk) ≤ C' * (deficiency (cycleGraph (C' + 2) hk) * (C' + 2) ^ 2) + C' := h2
  rw [deficiency_cycle, Nat.zero_mul, Nat.mul_zero, Nat.zero_add] at h4
  have h5 := h3.trans h4
  omega

end MobilityMatters.Survey.Dispersion.DirectedSimple
