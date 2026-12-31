module

public import MobilityMatters.Techniques.ParentTreeAdversary.RevealState

@[expose] public section

/-!
# Collaborative exploration, `tree_global`: one stage of the revealer of [Disser2020General] Lemma 4.1 (subtask of hub task 481)

Stage `i` (`1 ≤ i ≤ m - 2`) of Algorithm 1 (p.7), with Claim 2 (p.8), in the integer form of
`TreeGlobal/RevealState.lean` (`RevealState`, `ancAt`): from the state at `t_i = L i(i+1)/2` to the
state at `t_{i+1} = t_i + L(i+1)`.
* The load `a(v)` of `v ∈ K_i`: the agents `j` whose node at `t_i` is a non-root node with
  `ancAt par 1` equal to `ancAt par 1 v`; the branches are pairwise different, so
  `∑_{K_i} a ≤ k` (the team has `max 1 k = k` agents).
* `S_i ⊆ K_i`: `s_i = r^(m-1-i)` nodes of least load, so `r ∑_{S_i} a ≤ k`
  (`|K_i| = r s_i`; take the `s_i` least loaded — the statement of
  `TreeNAgentsRevealAdversary.exists_least_loaded`, hub task 476; prove a local copy, do not
  import another row's proof file).
* Below each `v ∈ S_i` attach a path of `L - 1` new nodes ending in `L (i+1) a(v) + 1` new leaves
  (depth `L(i+1)`; new indices after `N`, so `ParentOk` holds).  PAPER FIX (as hub task 471): the
  paper attaches `L(i+1) a(v)` leaves, none when `a(v) = 0`.
* By `ptPosK_extend` (`S = S_i`, `T = t_i`) the run is unchanged up to `t_i`.  Claim 2: an agent
  outside the branch of `v` (or at the root) at `t_i` is at distance `≥ L(i+1)` from the new
  leaves (through the root), so reaches none before `t_{i+1}`; each of the `a(v)` agents inside
  visits at most `L(i+1) - 1` nodes in the rounds `t_i + 1, …, t_{i+1} - 1`.  So one new leaf
  below each `v ∈ S_i` is unvisited before `t_{i+1}`: these form `K_{i+1}` (same branches as
  `S_i`, depth `L(i+1)`).
* Size: `r N' ≤ r N + r L s_i + L (i+1) k`, the `j = i` terms of the accounting; `N' ≤ n` from
  `hn` (`∑_{j<m} r^j ≤ 2 r^(m-1)`, `∑_{j ≤ i} (j+1) ≤ m²`).  Height `≤ L(i+1)`.
-/

namespace MobilityMatters.Survey.CollaborativeExploration.TreeGlobalReveal

open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.CollaborativeExploration.TreeNAgentsParentTree
open MobilityMatters.Survey.CollaborativeExploration.TreeGlobalParentTree

/-- Helper (hub task 488, debasish).  Status of this file ([Disser2020General] Lemma 4.1 pp.6-9,
Algorithm 1 p.7, Claim 2 p.8):

| source | Lean name | status |
|---|---|---|
| Algorithm 1 p.7 with Claim 2 p.8, one stage `i → i + 1` (`1 ≤ i ≤ m - 2`) | `reveal_stage` | PROVED |
| proof p.8, bound (2): `s` least-loaded nodes carry at most the fraction `s/|K|` of the load | `rst_least_loaded` | PROVED |
| loads of different root branches sum to at most `k` | `rstIn`, `rst_load_sum` | PROVED |
| Algorithm 1: a path of `L - 1` nodes and `L(i+1) a(v) + 1` leaves below each `v ∈ S_i` (PAPER FIX `+1`) | `rst_attach` (via `rst_fin_iter`, `rst_iter_ext`, `rst_anc_ext`) | PROVED |
| Claim 2 p.8: distance through the root, one edge per round, the `a(v)` inside agents | `rst_leaf` (via `rstPot`, `rst_pot_step`, `rst_child`) | PROVED |
| size accounting of the stage, `N' ≤ n` | `rst_stage_size`, `rst_tri_step` | PROVED |

Least-loaded subsets (local copy of the statement of `exists_least_loaded`, hub task 476):
remove a most-loaded node and induct. -/
theorem rst_least_loaded (ℓ : ℕ → ℕ) (s : ℕ) :
    ∀ K : Finset ℕ, s ≤ K.card →
      ∃ S ⊆ K, S.card = s ∧ K.card * (∑ x ∈ S, ℓ x) ≤ s * (∑ x ∈ K, ℓ x) := by
  intro K
  induction K using Finset.strongInduction with
  | H K ih =>
    intro hs
    rcases Nat.eq_or_lt_of_le hs with h | h
    · exact ⟨K, subset_rfl, h.symm, by rw [h]⟩
    · have hne : K.Nonempty := Finset.card_pos.1 (by omega)
      obtain ⟨x, hxK, hxmax⟩ := Finset.exists_max_image K ℓ hne
      have hc : (K.erase x).card + 1 = K.card := Finset.card_erase_add_one hxK
      obtain ⟨S, hSK, hSc, hSb⟩ := ih (K.erase x) (Finset.erase_ssubset hxK) (by omega)
      refine ⟨S, hSK.trans (Finset.erase_subset x K), hSc, ?_⟩
      have h1 : ∑ y ∈ S, ℓ y ≤ s * ℓ x := by
        calc ∑ y ∈ S, ℓ y ≤ ∑ _y ∈ S, ℓ x :=
              Finset.sum_le_sum (fun y hy => hxmax y (Finset.mem_of_mem_erase (hSK hy)))
          _ = s * ℓ x := by rw [Finset.sum_const, hSc, smul_eq_mul]
      have h2 : ∑ y ∈ K, ℓ y = ∑ y ∈ K.erase x, ℓ y + ℓ x :=
        (Finset.sum_erase_add K ℓ hxK).symm
      rw [← hc, h2, add_mul, one_mul, mul_add]
      omega

/-- Levels and iterates of the parent array agree below `M` after an extension. -/
theorem rst_iter_ext {M : ℕ} {p p' : ℕ → ℕ} (hp : ParentOk M p)
    (hag : ∀ x, 1 ≤ x → x < M → p' x = p x) :
    ∀ j x, x < M → j ≤ lvl p x → p'^[j] x = p^[j] x := by
  intro j
  induction j with
  | zero => intro x _ _; rfl
  | succ j ih =>
    intro x hx hj
    have hx1 : 1 ≤ x := by
      rcases Nat.eq_zero_or_pos x with h0 | h0
      · subst h0; rw [lvl_zero] at hj; omega
      · exact h0
    have hlt := hp x hx1 hx
    have hl := lvl_of_lt hx1 hlt
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, hag x hx1 hx]
    exact ih (p x) (lt_trans hlt hx) (by omega)

/-- Root-branch ancestors are unchanged by an extension: if `par` is `ParentOk` below `M` and `p'` agrees with it on the nodes `1 ≤ x < M`, then `ancAt p' d x = ancAt p d x` for every `x < M`. Used by `rst_attach` and `rst_leaf`. -/
theorem rst_anc_ext {M : ℕ} {p p' : ℕ → ℕ} (hp : ParentOk M p)
    (hag : ∀ x, 1 ≤ x → x < M → p' x = p x) (d x : ℕ) (hx : x < M) :
    ancAt p' d x = ancAt p d x := by
  unfold ancAt
  rw [rs_lvl_ext hp hag x hx]
  exact rst_iter_ext hp hag _ x hx (Nat.sub_le _ _)

/-- A child is one level deeper and (off the root) in its parent's root branch. -/
theorem rst_child {M : ℕ} {p : ℕ → ℕ} (hp : ParentOk M p) {y : ℕ} (hy1 : 1 ≤ y)
    (hyM : y < M) :
    lvl p y = lvl p (p y) + 1 ∧ (p y ≠ 0 → ancAt p 1 y = ancAt p 1 (p y)) := by
  have hlt := hp y hy1 hyM
  have hl := lvl_of_lt hy1 hlt
  refine ⟨hl, fun hx0 => ?_⟩
  have hxl : 1 ≤ lvl p (p y) := by
    have := lvl_of_lt (Nat.one_le_iff_ne_zero.mpr hx0) (hp _ (Nat.one_le_iff_ne_zero.mpr hx0)
      (lt_trans hlt hyM))
    omega
  unfold ancAt
  rw [hl, show lvl p (p y) + 1 - 1 = (lvl p (p y) - 1) + 1 by omega,
    Function.iterate_succ_apply]

/-- The branch potential: the level inside the root branch `B`, else `0`. -/
noncomputable def rstPot (p : ℕ → ℕ) (B x : ℕ) : ℕ :=
  if x ≠ 0 ∧ ancAt p 1 x = B then lvl p x else 0

/-- One move changes the branch potential `rstPot p B` by at most `1`: for `x, y < M` that are equal, or one is the parent of the other (a stay or one edge step), `rstPot p B y ≤ rstPot p B x + 1`. Used in `rst_leaf` to bound how fast an agent outside the branch `B` can climb into it. -/
theorem rst_pot_step {M : ℕ} {p : ℕ → ℕ} (hp : ParentOk M p) (B : ℕ) {x y : ℕ}
    (hxM : x < M) (hyM : y < M)
    (h : y = x ∨ (1 ≤ y ∧ p y = x) ∨ (1 ≤ x ∧ p x = y)) :
    rstPot p B y ≤ rstPot p B x + 1 := by
  rcases h with h | ⟨hy1, hyx⟩ | ⟨hx1, hxy⟩
  · subst h; omega
  · obtain ⟨hl, ha⟩ := rst_child hp hy1 hyM
    rw [hyx] at hl ha
    unfold rstPot
    by_cases hyB : y ≠ 0 ∧ ancAt p 1 y = B
    · rw [ite_eq_left hyB]
      by_cases hx0 : x = 0
      · subst hx0; rw [hl, lvl_zero]; omega
      · have hxB : x ≠ 0 ∧ ancAt p 1 x = B := ⟨hx0, (ha hx0).symm.trans hyB.2⟩
        rw [ite_eq_left hxB]; omega
    · rw [ite_eq_right hyB]; omega
  · obtain ⟨hl, ha⟩ := rst_child hp hx1 hxM
    rw [hxy] at hl ha
    unfold rstPot
    by_cases hyB : y ≠ 0 ∧ ancAt p 1 y = B
    · rw [ite_eq_left hyB, ite_eq_left ⟨by omega, (ha hyB.1).trans hyB.2⟩]; omega
    · rw [ite_eq_right hyB]; omega

/-- In the path-and-leaves gadget `rsFinParent M L v p` (new nodes from index `M`, hanging below the old node `v < M`, `1 ≤ L`), iterating the parent map `min (x - M + 1) L` times from any new node `x ≥ M` reaches `v`. Used in `rst_attach`. -/
theorem rst_fin_iter {M L v : ℕ} {p : ℕ → ℕ} (hvM : v < M) (hL : 1 ≤ L) :
    ∀ x, M ≤ x → (rsFinParent M L v p)^[min (x - M + 1) L] x = v := by
  intro x
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    intro hxM
    have hxN' : ¬ x < M := by omega
    by_cases hmin : min x (M + L - 1) = M
    · have e : rsFinParent M L v p x = v := by
        unfold rsFinParent
        rw [ite_eq_right hxN', ite_eq_left hmin]
      rw [show min (x - M + 1) L = 0 + 1 by omega, Function.iterate_succ_apply, e]
      rfl
    · have e : rsFinParent M L v p x = min x (M + L - 1) - 1 := by
        unfold rsFinParent
        rw [ite_eq_right hxN', ite_eq_right hmin]
      rw [show min (x - M + 1) L = min (min x (M + L - 1) - 1 - M + 1) L + 1 by omega,
        Function.iterate_succ_apply, e]
      exact ih _ (by omega) (by omega)

/-- **Gadgets.** Below every node `v ∈ T` (old, at level `A`), a path of `L - 1` new nodes and
`c v` new leaves at level `A + L`, all new indices after `N`. -/
theorem rst_attach {N : ℕ} {par : ℕ → ℕ} (hpar : ParentOk N par) (L A : ℕ) (hL : 1 ≤ L)
    (hA : 1 ≤ A) (c : ℕ → ℕ) (hlv : ∀ x, x < N → lvl par x ≤ A + L) :
    ∀ T : Finset ℕ, (∀ v ∈ T, v < N ∧ lvl par v = A) →
      ∃ M : ℕ, ∃ p : ℕ → ℕ, ParentOk M p ∧ M = N + ∑ v ∈ T, (L - 1 + c v) ∧
        (∀ x, 1 ≤ x → x < N → p x = par x) ∧
        (∀ x, N ≤ x → x < M → p x < N → p x ∈ T) ∧
        (∀ x, x < M → lvl p x ≤ A + L) ∧
        ∀ v ∈ T, ∃ F : Finset ℕ, F.card = c v ∧ ∀ x ∈ F,
          N ≤ x ∧ x < M ∧ lvl p x = A + L ∧ ancAt p 1 x = ancAt par 1 v := by
  intro T
  induction T using Finset.induction_on with
  | empty =>
    intro _
    refine ⟨N, par, hpar, by simp, fun _ _ _ => rfl, fun x h1 h2 _ => absurd h2 (by omega),
      hlv, fun v hv => absurd hv (Finset.notMem_empty v)⟩
  | @insert v T hvT ih =>
    intro hT
    obtain ⟨M, p, hp, hM, hag, hnew, hlvp, hF⟩ :=
      ih (fun w hw => hT w (Finset.mem_insert_of_mem hw))
    obtain ⟨hvN, hvl⟩ := hT v (Finset.mem_insert_self v T)
    have hNM : N ≤ M := by rw [hM]; omega
    have hvM : v < M := by omega
    have hvlp : lvl p v = A := by rw [rs_lvl_ext hpar hag v hvN, hvl]
    have hag' := rsFin_agree M L v p
    refine ⟨M + (L - 1 + c v), rsFinParent M L v p, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x hx1 hxM'
      by_cases hxM : x < M
      · rw [hag' x hx1 hxM]; exact hp x hx1 hxM
      · exact rsFin_lt_of_ge hvM (by omega)
    · rw [Finset.sum_insert hvT, hM]; ring
    · intro x hx1 hxN
      rw [hag' x hx1 (by omega)]; exact hag x hx1 hxN
    · intro x hxN hxM' hpx
      by_cases hxM : x < M
      · rw [hag' x (by omega) hxM] at hpx ⊢
        exact Finset.mem_insert_of_mem (hnew x hxN hxM hpx)
      · have hx' : ¬ x < M := hxM
        unfold rsFinParent at hpx ⊢
        rw [ite_eq_right hx'] at hpx ⊢
        by_cases h : min x (M + L - 1) = M
        · rw [ite_eq_left h]; exact Finset.mem_insert_self v T
        · rw [ite_eq_right h] at hpx; omega
    · intro x hx
      by_cases hxM : x < M
      · rw [rs_lvl_ext hp hag' x hxM]; exact hlvp x hxM
      · rw [rsFin_lvl hp hvM hL hvlp x (by omega)]; omega
    · intro w hw
      rcases Finset.mem_insert.1 hw with rfl | hwT
      · refine ⟨Finset.Ico (M + L - 1) (M + L - 1 + c w), by simp, ?_⟩
        intro x hx
        rw [Finset.mem_Ico] at hx
        have hlx : lvl (rsFinParent M L w p) x = A + L := by
          rw [rsFin_lvl hp hvM hL hvlp x (by omega)]; omega
        refine ⟨by omega, by omega, hlx, ?_⟩
        have hit := rst_fin_iter (p := p) hvM hL x (by omega)
        rw [show min (x - M + 1) L = L by omega] at hit
        unfold ancAt
        rw [hlx, show A + L - 1 = (A - 1) + L by omega, Function.iterate_add_apply, hit]
        have e1 := rst_anc_ext hp hag' 1 w hvM
        have e2 := rst_anc_ext hpar hag 1 w hvN
        unfold ancAt at e1 e2
        rw [rs_lvl_ext hp hag' w hvM, hvlp] at e1
        rw [hvlp] at e2
        rw [e1, e2]
      · obtain ⟨F, hFc, hFx⟩ := hF w hwT
        refine ⟨F, hFc, fun x hx => ?_⟩
        obtain ⟨h1, h2, h3, h4⟩ := hFx x hx
        refine ⟨h1, by omega, by rw [rs_lvl_ext hp hag' x h2, h3], ?_⟩
        rw [rst_anc_ext hp hag' 1 x h2, h4]

/-- Triangular-number step: `L * ((i+1)(i+2)/2) = L * (i(i+1)/2) + L * (i+1)`, i.e. `t_{i+1} = t_i + L(i+1)`. Used in `reveal_stage`. -/
theorem rst_tri_step (L i : ℕ) :
    L * ((i + 1) * (i + 1 + 1) / 2) = L * (i * (i + 1) / 2) + L * (i + 1) := by
  have e : (i + 1) * (i + 1 + 1) = i * (i + 1) + 2 * (i + 1) := by ring
  rw [e, Nat.add_mul_div_left _ _ (by norm_num : 0 < 2), mul_add]

/-- The agents in the root branch of `v` at the round `T` (the load `a(v)`). -/
noncomputable def rstIn (u : GraphUniformProgram) (n N k : ℕ) (par : ℕ → ℕ) (hpar : ParentOk N par)
    (hN : 1 ≤ N) (hNn : N ≤ n) (hk : 1 ≤ k) (T v : ℕ) :
    Finset (Fin (u.runProgram k).agents) :=
  Finset.univ.filter (fun j => (ptPosK u n N k par hpar hN hNn hk T j).val ≠ 0 ∧
    ancAt par 1 (ptPosK u n N k par hpar hN hNn hk T j).val = ancAt par 1 v)

/-- The loads of nodes in pairwise different root branches sum to at most `k`. -/
theorem rst_load_sum (u : GraphUniformProgram) (n N k : ℕ) (par : ℕ → ℕ)
    (hpar : ParentOk N par) (hN : 1 ≤ N) (hNn : N ≤ n) (hk : 1 ≤ k) (T : ℕ) (K : Finset ℕ)
    (hdist : ∀ v ∈ K, ∀ w ∈ K, ancAt par 1 v = ancAt par 1 w → v = w) :
    ∑ v ∈ K, (rstIn u n N k par hpar hN hNn hk T v).card ≤ k := by
  have hdisj : ∀ v ∈ K, ∀ w ∈ K, v ≠ w →
      Disjoint (rstIn u n N k par hpar hN hNn hk T v) (rstIn u n N k par hpar hN hNn hk T w) := by
    intro v hv w hw hvw
    rw [Finset.disjoint_left]
    intro j hjv hjw
    simp only [rstIn, Finset.mem_filter, Finset.mem_univ, true_and] at hjv hjw
    exact hvw (hdist v hv w hw (hjv.2.symm.trans hjw.2))
  calc ∑ v ∈ K, (rstIn u n N k par hpar hN hNn hk T v).card
        = (K.biUnion (rstIn u n N k par hpar hN hNn hk T)).card :=
          (Finset.card_biUnion hdisj).symm
    _ ≤ Finset.univ.card := Finset.card_le_univ _
    _ = k := by rw [Finset.card_univ, Fintype.card_fin]; exact Nat.max_eq_right hk

/-- **Claim 2** for one node `v`: an agent outside the branch of `v` at `T` needs `D` rounds to
reach a node of level `D` in that branch, and the `a(v)` agents inside visit at most `D a(v)` nodes
in the rounds `T + 1, …, T + D - 1`; so one of `D a(v) + 1` such nodes is unvisited before
`T + D`. -/
theorem rst_leaf (u : GraphUniformProgram) (n N N' k : ℕ) (par p : ℕ → ℕ)
    (hpar : ParentOk N par) (hp : ParentOk N' p) (hN : 1 ≤ N) (hNn : N ≤ n) (hN'1 : 1 ≤ N')
    (hN'n : N' ≤ n) (hk : 1 ≤ k) (hag : ∀ x, 1 ≤ x → x < N → p x = par x) (T D : ℕ)
    (hext : ∀ t ≤ T, ∀ j, (ptPosK u n N' k p hp hN'1 hN'n hk t j).val =
      (ptPosK u n N k par hpar hN hNn hk t j).val)
    (v : ℕ) (F : Finset ℕ)
    (hFc : D * (rstIn u n N k par hpar hN hNn hk T v).card < F.card)
    (hFx : ∀ x ∈ F, N ≤ x ∧ lvl p x = D ∧ ancAt p 1 x = ancAt par 1 v) :
    ∃ x ∈ F, ∀ t, t < T + D → ∀ j, (ptPosK u n N' k p hp hN'1 hN'n hk t j).val ≠ x := by
  have hVis : ((Finset.Ico (T + 1) (T + D) ×ˢ rstIn u n N k par hpar hN hNn hk T v).image
      (fun q => (ptPosK u n N' k p hp hN'1 hN'n hk q.1 q.2).val)).card < F.card := by
    calc _ ≤ (Finset.Ico (T + 1) (T + D) ×ˢ rstIn u n N k par hpar hN hNn hk T v).card :=
          Finset.card_image_le
      _ = (T + D - (T + 1)) * (rstIn u n N k par hpar hN hNn hk T v).card := by
          rw [Finset.card_product, Nat.card_Ico]
      _ ≤ D * (rstIn u n N k par hpar hN hNn hk T v).card := Nat.mul_le_mul_right _ (by omega)
      _ < F.card := hFc
  by_contra hno
  push Not at hno
  refine absurd (Finset.card_le_card ?_) (not_le.2 hVis)
  intro x hx
  obtain ⟨hxN, hxl, hxB⟩ := hFx x hx
  obtain ⟨t, ht, j, hj⟩ := hno x hx
  have htT : T < t := by
    by_contra h
    push Not at h
    have e := hext t h j
    have hlt := (ptPosK u n N k par hpar hN hNn hk t j).isLt
    omega
  have hjin : j ∈ rstIn u n N k par hpar hN hNn hk T v := by
    by_contra hjn
    simp only [rstIn, Finset.mem_filter, Finset.mem_univ, true_and] at hjn
    have hp0 : rstPot p (ancAt par 1 v) (ptPosK u n N' k p hp hN'1 hN'n hk T j).val = 0 := by
      have e := hext T le_rfl j
      have hlt := (ptPosK u n N k par hpar hN hNn hk T j).isLt
      unfold rstPot
      rw [ite_eq_right]
      rintro ⟨h0, hB⟩
      apply hjn
      rw [e] at h0 hB
      rw [rst_anc_ext hpar hag 1 _ hlt] at hB
      exact ⟨h0, hB⟩
    have hd : ∀ d, rstPot p (ancAt par 1 v)
        (ptPosK u n N' k p hp hN'1 hN'n hk (T + d) j).val ≤ d := by
      intro d
      induction d with
      | zero => rw [Nat.add_zero, hp0]
      | succ d ih =>
        have hs := rst_pot_step hp (ancAt par 1 v)
          (ptPosK u n N' k p hp hN'1 hN'n hk (T + d) j).isLt
          (ptPosK u n N' k p hp hN'1 hN'n hk (T + d + 1) j).isLt
          (ptPosK_step u n N' k p hp hN'1 hN'n hk (T + d) j)
        rw [← Nat.add_assoc]
        omega
    have h1 := hd (t - T)
    rw [Nat.add_sub_cancel' htT.le, hj] at h1
    have h2 : rstPot p (ancAt par 1 v) x = D := by
      unfold rstPot
      rw [ite_eq_left ⟨by omega, hxB⟩, hxl]
    omega
  exact Finset.mem_image.2 ⟨(t, j), Finset.mem_product.2
    ⟨Finset.mem_Ico.2 ⟨htT, ht⟩, hjin⟩, hj⟩

/-- The size accounting of one stage. -/
theorem rst_stage_size {n k L m r i N N' s A : ℕ} (hr : 2 ≤ r) (him : i + 2 ≤ m)
    (hn : r * (1 + 2 * L * r ^ (m - 1)) + L * k * m ^ 2 ≤ r * n)
    (hs : s = r ^ (m - 1 - i)) (hrA : r * A ≤ k)
    (hsize : r * N ≤ r * (1 + L * ∑ j ∈ Finset.range i, r ^ (m - 1 - j)) +
      L * k * ∑ j ∈ Finset.range i, (j + 1))
    (hN' : N' = N + (s * L + L * (i + 1) * A)) :
    (r * N' ≤ r * (1 + L * ∑ j ∈ Finset.range (i + 1), r ^ (m - 1 - j)) +
      L * k * ∑ j ∈ Finset.range (i + 1), (j + 1)) ∧ N' ≤ n := by
  have hsize' : r * N' ≤ r * (1 + L * ∑ j ∈ Finset.range (i + 1), r ^ (m - 1 - j)) +
      L * k * ∑ j ∈ Finset.range (i + 1), (j + 1) := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, hN', ← hs]
    have hb : L * (i + 1) * (r * A) ≤ L * (i + 1) * k := Nat.mul_le_mul_left _ hrA
    nlinarith [hb, hsize]
  refine ⟨hsize', ?_⟩
  have h1 : ∑ j ∈ Finset.range (i + 1), r ^ (m - 1 - j) ≤
      ∑ j ∈ Finset.range (m - 1), r ^ (m - 1 - j) :=
    Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
  have h2 : ∑ j ∈ Finset.range (i + 1), (j + 1) ≤ ∑ j ∈ Finset.range (m - 1), (j + 1) :=
    Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
  have h3 := Nat.mul_le_mul_left (r * L) h1
  have h4 := Nat.mul_le_mul_left (L * k) h2
  have hsm : r * N' ≤ r * (1 + L * ∑ j ∈ Finset.range (m - 1), r ^ (m - 1 - j)) +
      L * k * ∑ j ∈ Finset.range (m - 1), (j + 1) := by
    nlinarith [hsize', h3, h4]
  have := rs_size hr hn hsm
  omega

/-- **One stage of the revealer** ([Disser2020General] Algorithm 1 p.7, Claim 2 p.8): the state at
`t_i` gives the state at `t_{i+1}`. -/
theorem reveal_stage (u : GraphUniformProgram) (n k L m r i : ℕ) (hk : 1 ≤ k)
    (hL : 1 ≤ L) (hr : 2 ≤ r) (hi : 1 ≤ i) (him : i + 2 ≤ m)
    (hn : r * (1 + 2 * L * r ^ (m - 1)) + L * k * m ^ 2 ≤ r * n)
    (hst : RevealState u n k L m r i hk) :
    RevealState u n k L m r (i + 1) hk := by
  obtain ⟨N, par, hpar, hN, hNn, K, hK, hlvl, hsize, hKv, hdist⟩ := hst
  have hsumK := rst_load_sum u n N k par hpar hN hNn hk (L * (i * (i + 1) / 2)) K hdist
  have hs1 : 1 ≤ r ^ (m - 1 - i) := Nat.one_le_pow _ _ (by omega)
  have hKs : K.card = r * r ^ (m - 1 - i) := by
    rw [hK, ← pow_succ']; congr 1; omega
  obtain ⟨S, hSK, hSc, hSb⟩ := rst_least_loaded
    (fun v => (rstIn u n N k par hpar hN hNn hk (L * (i * (i + 1) / 2)) v).card)
    (r ^ (m - 1 - i)) K (by rw [hKs]; nlinarith)
  have hrS : r * ∑ v ∈ S, (rstIn u n N k par hpar hN hNn hk (L * (i * (i + 1) / 2)) v).card
      ≤ k := by
    have h1 : r ^ (m - 1 - i) *
        (r * ∑ v ∈ S, (rstIn u n N k par hpar hN hNn hk (L * (i * (i + 1) / 2)) v).card) ≤
        r ^ (m - 1 - i) * k := by
      calc _ = K.card * ∑ v ∈ S,
              (rstIn u n N k par hpar hN hNn hk (L * (i * (i + 1) / 2)) v).card := by
            rw [hKs]; ring
        _ ≤ _ := hSb
        _ ≤ _ := Nat.mul_le_mul_left _ hsumK
    exact Nat.le_of_mul_le_mul_left h1 (by omega)
  have hLi : 1 ≤ L * i := Nat.one_le_iff_ne_zero.mpr (by positivity)
  obtain ⟨N', p, hp, hN'eq, hag, hnew, hlvp, hF⟩ :=
    rst_attach hpar L (L * i) hL hLi
      (fun v => (L * i + L) * (rstIn u n N k par hpar hN hNn hk (L * (i * (i + 1) / 2)) v).card
        + 1)
      (fun x hx => le_trans (hlvl x hx) (Nat.le_add_right _ _)) S
      (fun v hv => ⟨(hKv v (hSK hv)).1, (hKv v (hSK hv)).2.1⟩)
  have hsumS : ∑ v ∈ S, (L - 1 + ((L * i + L) *
      (rstIn u n N k par hpar hN hNn hk (L * (i * (i + 1) / 2)) v).card + 1)) =
      r ^ (m - 1 - i) * L + L * (i + 1) *
        ∑ v ∈ S, (rstIn u n N k par hpar hN hNn hk (L * (i * (i + 1) / 2)) v).card := by
    rw [Finset.sum_congr rfl (fun v _ => show L - 1 + ((L * i + L) *
      (rstIn u n N k par hpar hN hNn hk (L * (i * (i + 1) / 2)) v).card + 1) =
      L + L * (i + 1) * (rstIn u n N k par hpar hN hNn hk (L * (i * (i + 1) / 2)) v).card by
        rw [show L * (i + 1) = L * i + L by ring]; omega),
      Finset.sum_add_distrib, Finset.sum_const, hSc, smul_eq_mul, ← Finset.mul_sum]
  have hNN' : N ≤ N' := by rw [hN'eq]; omega
  obtain ⟨hsize', hN'n⟩ := rst_stage_size (N' := N') hr him hn rfl hrS hsize (by rw [hN'eq, hsumS])
  have hN'1 : 1 ≤ N' := le_trans hN hNN'
  have hext := ptPosK_extend u n N N' k par p hpar hp hN hNN' hN'n hk hag S hnew
    (L * (i * (i + 1) / 2)) (fun t ht j hmem => (hKv _ (hSK hmem)).2.2 t ht j rfl)
  have hLi1 : L * (i + 1) = L * i + L := by ring
  have hTT : L * ((i + 1) * (i + 1 + 1) / 2) = L * (i * (i + 1) / 2) + (L * i + L) := by
    rw [rst_tri_step, hLi1]
  have hleaf : ∀ v ∈ S, ∃ x, (N ≤ x ∧ x < N' ∧ lvl p x = L * i + L ∧
      ancAt p 1 x = ancAt par 1 v) ∧
      ∀ t, t < L * ((i + 1) * (i + 1 + 1) / 2) → ∀ j,
        (ptPosK u n N' k p hp hN'1 hN'n hk t j).val ≠ x := by
    intro v hv
    obtain ⟨F, hFc, hFx⟩ := hF v hv
    obtain ⟨x, hxF, hx⟩ := rst_leaf u n N N' k par p hpar hp hN hNn hN'1 hN'n hk hag
      (L * (i * (i + 1) / 2)) (L * i + L) hext v F (by rw [hFc]; omega)
      (fun x hx => ⟨(hFx x hx).1, (hFx x hx).2.2.1, (hFx x hx).2.2.2⟩)
    exact ⟨x, hFx x hxF, by rw [hTT]; exact hx⟩
  classical
  have hg := fun v (hv : v ∈ S) => Classical.choose_spec (hleaf v hv)
  let g : ℕ → ℕ := fun v => if h : v ∈ S then Classical.choose (hleaf v h) else 0
  have hgv : ∀ v (hv : v ∈ S), g v = Classical.choose (hleaf v hv) := fun v hv => by
    simp [g, hv]
  have hganc : ∀ v ∈ S, ancAt p 1 (g v) = ancAt par 1 v := fun v hv => by
    rw [hgv v hv]; exact (hg v hv).1.2.2.2
  have hinj : Set.InjOn g S := by
    intro v hv w hw hvw
    exact hdist v (hSK hv) w (hSK hw)
      ((hganc v hv).symm.trans ((congrArg (ancAt p 1) hvw).trans (hganc w hw)))
  refine ⟨N', p, hp, hN'1, hN'n, S.image g, ?_, ?_, hsize', ?_, ?_⟩
  · rw [Finset.card_image_of_injOn hinj, hSc]
    congr 1; omega
  · intro x hx
    rw [hLi1]; exact hlvp x hx
  · intro v' hv'
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hv'
    rw [hgv v hv, hLi1]
    exact ⟨(hg v hv).1.2.1, (hg v hv).1.2.2.1, (hg v hv).2⟩
  · intro v' hv' w' hw' hvw
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hv'
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hw'
    rw [hganc v hv, hganc w hw] at hvw
    rw [hdist v (hSK hv) w (hSK hw) hvw]


end MobilityMatters.Survey.CollaborativeExploration.TreeGlobalReveal
