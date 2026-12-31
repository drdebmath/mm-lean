module

public import MobilityMatters.Techniques.ParentTreeAdversary.RevealStateN

@[expose] public section

/-!
# Collaborative exploration, `tree_n_agents`: one stage of the revealer of [Disser2020General] Lemma 4.1 with `L = 1` (subtask of hub task 476)

Stage `i` (`1 ≤ i ≤ m - 2`) of Algorithm 1 (p.7), with Claim 2 (p.8), `L = 1`, team `n`, in the
integer form of `TreeNAgents/RevealStateN.lean` (`RevealStateN`, `ancN`): from the state at
`t_i = i(i+1)/2` to the state at `t_{i+1} = t_i + i + 1`.
* The load `a(v)` of `v ∈ K_i`: the agents whose node at `t_i` is a non-root node in the root branch
  of `v`; `∑_{K_i} a ≤ n`.  `S_i ⊆ K_i`: `s_i = r^(m-1-i)` nodes with `r ∑_{S_i} a ≤ ∑_{K_i} a`.
* Below each `v ∈ S_i` attach `i a(v) + 1` new leaves (PAPER FIX: the paper attaches
  `L(i+1) a(v)`, none when `a(v) = 0`).  The run is unchanged up to `t_i` (`ptPos_extend`).
* Claim 2: agents outside the branch of `v` at `t_i` reach no new leaf below `v` before `t_{i+1}`;
  the `a(v)` agents inside visit at most `i a(v)` nodes in the rounds `t_i + 1, …, t_{i+1} - 1`, so
  one new leaf below each `v ∈ S_i` is unvisited before `t_{i+1}`: these form `K_{i+1}`.
* Size: `r N' ≤ r N + r s_i + i n`, the `j = i` terms of the accounting.
-/

namespace MobilityMatters.Survey.CollaborativeExploration.TreeNAgentsRevealAdversary

open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.CollaborativeExploration.TreeNAgentsParentTree

/-- Helper (hub task 491, niketan; the route follows the general-`L` sibling, hub task 488,
`TreeGlobal/RevealStage.lean`, adapted to `L = 1`, team `n`, `i a(v) + 1` leaves).  Status of this
file ([Disser2020General] Lemma 4.1, `L = 1`):

| source | Lean name | status |
|---|---|---|
| Algorithm 1 p.7 with Claim 2 p.8, one stage `i → i + 1` (`1 ≤ i ≤ m - 2`) | `revealN_stage` | PROVED |
| proof p.8, bound (2): `s` least-loaded nodes carry at most the fraction `s/|K|` of the load | `rsg_least_loaded` | PROVED |
| loads of different root branches sum to at most `n` | `rsgIn`, `rsg_load_sum` | PROVED |
| Algorithm 1 (`L = 1`): `i a(v) + 1` new leaves below each `v ∈ S_i` (PAPER FIX `+1`) | `rsg_attach` | PROVED |
| Claim 2 p.8: distance through the root, one edge per round, the `a(v)` inside agents | `rsg_leaf` (via `rsgPot`, `rsg_pot_step`, `rsg_child`) | PROVED |
| size accounting of the stage, `N' ≤ n` | `rsg_stage_size`, `rsg_tri_step` | PROVED |

Least-loaded subsets (local copy of `exists_least_loaded`, hub task 476): remove a most-loaded
node and induct. -/
theorem rsg_least_loaded (ℓ : ℕ → ℕ) (s : ℕ) :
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

/-- Iterates of the parent array agree below `M` after an extension. -/
theorem rsg_iter_ext {M : ℕ} {p p' : ℕ → ℕ} (hp : ParentOk M p)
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

/-- Root-branch ancestors are unchanged by an extension of the parent array. If `p'` agrees with `p` on every non-root index below `M` and `p` is a valid parent array on `M`, then for every node `x < M` the depth-`d` ancestor `ancN p' d x` equals `ancN p d x`. The proof combines the level agreement `rn_lvl_ext` with `rsg_iter_ext`. -/
theorem rsg_anc_ext {M : ℕ} {p p' : ℕ → ℕ} (hp : ParentOk M p)
    (hag : ∀ x, 1 ≤ x → x < M → p' x = p x) (d x : ℕ) (hx : x < M) :
    ancN p' d x = ancN p d x := by
  unfold ancN
  rw [rn_lvl_ext hp hag x hx]
  exact rsg_iter_ext hp hag _ x hx (Nat.sub_le _ _)

/-- A child is one level deeper and (off the root) in its parent's root branch. -/
theorem rsg_child {M : ℕ} {p : ℕ → ℕ} (hp : ParentOk M p) {y : ℕ} (hy1 : 1 ≤ y)
    (hyM : y < M) :
    lvl p y = lvl p (p y) + 1 ∧ (p y ≠ 0 → ancN p 1 y = ancN p 1 (p y)) := by
  have hlt := hp y hy1 hyM
  have hl := lvl_of_lt hy1 hlt
  refine ⟨hl, fun hx0 => ?_⟩
  have hxl : 1 ≤ lvl p (p y) := by
    have := lvl_of_lt (Nat.one_le_iff_ne_zero.mpr hx0) (hp _ (Nat.one_le_iff_ne_zero.mpr hx0)
      (lt_trans hlt hyM))
    omega
  unfold ancN
  rw [hl, show lvl p (p y) + 1 - 1 = (lvl p (p y) - 1) + 1 by omega,
    Function.iterate_succ_apply]

/-- The branch potential: the level inside the root branch `B`, else `0`. -/
noncomputable def rsgPot (p : ℕ → ℕ) (B x : ℕ) : ℕ :=
  if x ≠ 0 ∧ ancN p 1 x = B then lvl p x else 0

/-- The branch potential `rsgPot p B` grows by at most one per move. For nodes `x, y < M` of a valid parent array `p` that are equal, or related as child and parent in either direction (`p y = x` or `p x = y`), `rsgPot p B y ≤ rsgPot p B x + 1`. This is the one-edge-per-round step of Claim 2: an agent outside the root branch `B` starts at potential `0` and needs `D` rounds to reach level `D` inside it. -/
theorem rsg_pot_step {M : ℕ} {p : ℕ → ℕ} (hp : ParentOk M p) (B : ℕ) {x y : ℕ}
    (hxM : x < M) (hyM : y < M)
    (h : y = x ∨ (1 ≤ y ∧ p y = x) ∨ (1 ≤ x ∧ p x = y)) :
    rsgPot p B y ≤ rsgPot p B x + 1 := by
  rcases h with h | ⟨hy1, hyx⟩ | ⟨hx1, hxy⟩
  · subst h; omega
  · obtain ⟨hl, ha⟩ := rsg_child hp hy1 hyM
    rw [hyx] at hl ha
    unfold rsgPot
    by_cases hyB : y ≠ 0 ∧ ancN p 1 y = B
    · rw [ite_eq_left hyB]
      by_cases hx0 : x = 0
      · subst hx0; rw [hl, lvl_zero]; omega
      · have hxB : x ≠ 0 ∧ ancN p 1 x = B := ⟨hx0, (ha hx0).symm.trans hyB.2⟩
        rw [ite_eq_left hxB]; omega
    · rw [ite_eq_right hyB]; omega
  · obtain ⟨hl, ha⟩ := rsg_child hp hx1 hxM
    rw [hxy] at hl ha
    unfold rsgPot
    by_cases hyB : y ≠ 0 ∧ ancN p 1 y = B
    · rw [ite_eq_left hyB, ite_eq_left ⟨by omega, (ha hyB.1).trans hyB.2⟩]; omega
    · rw [ite_eq_right hyB]; omega

/-- **Gadgets** (`L = 1`).  Below every node `v ∈ T` (old, at level `A ≥ 1`), `c v` new leaves at
level `A + 1`, all new indices after `N`. -/
theorem rsg_attach {N : ℕ} {par : ℕ → ℕ} (hpar : ParentOk N par) (A : ℕ) (hA : 1 ≤ A)
    (c : ℕ → ℕ) (hlv : ∀ x, x < N → lvl par x ≤ A + 1) :
    ∀ T : Finset ℕ, (∀ v ∈ T, v < N ∧ lvl par v = A) →
      ∃ M : ℕ, ∃ p : ℕ → ℕ, ParentOk M p ∧ M = N + ∑ v ∈ T, c v ∧
        (∀ x, 1 ≤ x → x < N → p x = par x) ∧
        (∀ x, N ≤ x → x < M → p x < N → p x ∈ T) ∧
        (∀ x, x < M → lvl p x ≤ A + 1) ∧
        ∀ v ∈ T, ∃ F : Finset ℕ, F.card = c v ∧ ∀ x ∈ F,
          N ≤ x ∧ x < M ∧ lvl p x = A + 1 ∧ ancN p 1 x = ancN par 1 v := by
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
    have hvlp : lvl p v = A := by rw [rn_lvl_ext hpar hag v hvN, hvl]
    have hag' : ∀ x, 1 ≤ x → x < M → rnFinParent M v p x = p x := by
      intro x _ hx
      unfold rnFinParent
      rw [ite_eq_left hx]
    have hnewp : ∀ x, M ≤ x → rnFinParent M v p x = v := by
      intro x hx
      unfold rnFinParent
      rw [ite_eq_right (show ¬ x < M by omega)]
    have hp' : ParentOk (M + c v) (rnFinParent M v p) := by
      intro x hx1 hxM'
      by_cases hxM : x < M
      · rw [hag' x hx1 hxM]; exact hp x hx1 hxM
      · rw [hnewp x (by omega)]; omega
    have hlvnew : ∀ x, M ≤ x → lvl (rnFinParent M v p) x = A + 1 := by
      intro x hx
      have hx1 : 1 ≤ x := by omega
      rw [lvl_of_lt (par := rnFinParent M v p) hx1 (by rw [hnewp x hx]; omega), hnewp x hx,
        rn_lvl_ext hp hag' v hvM, hvlp]
    refine ⟨M + c v, rnFinParent M v p, hp', ?_, ?_, ?_, ?_, ?_⟩
    · rw [Finset.sum_insert hvT, hM]; omega
    · intro x hx1 hxN
      rw [hag' x hx1 (by omega)]; exact hag x hx1 hxN
    · intro x hxN hxM' hpx
      by_cases hxM : x < M
      · rw [hag' x (by omega) hxM] at hpx ⊢
        exact Finset.mem_insert_of_mem (hnew x hxN hxM hpx)
      · rw [hnewp x (by omega)]; exact Finset.mem_insert_self v T
    · intro x hx
      by_cases hxM : x < M
      · rw [rn_lvl_ext hp hag' x hxM]; exact hlvp x hxM
      · rw [hlvnew x (by omega)]
    · intro w hw
      rcases Finset.mem_insert.1 hw with rfl | hwT
      · refine ⟨Finset.Ico M (M + c w), by simp, ?_⟩
        intro x hx
        rw [Finset.mem_Ico] at hx
        refine ⟨by omega, hx.2, hlvnew x hx.1, ?_⟩
        have hv0 : w ≠ 0 := by
          intro h0
          rw [h0, lvl_zero] at hvl
          omega
        have hch := (rsg_child hp' (y := x) (by omega) hx.2).2
        rw [hnewp x hx.1] at hch
        rw [hch hv0, rsg_anc_ext hp hag' 1 w hvM, rsg_anc_ext hpar hag 1 w hvN]
      · obtain ⟨F, hFc, hFx⟩ := hF w hwT
        refine ⟨F, hFc, fun x hx => ?_⟩
        obtain ⟨h1, h2, h3, h4⟩ := hFx x hx
        refine ⟨h1, by omega, by rw [rn_lvl_ext hp hag' x h2, h3], ?_⟩
        rw [rsg_anc_ext hp hag' 1 x h2, h4]

/-- `t_{i+1} = t_i + (i + 1)`. -/
theorem rsg_tri_step (i : ℕ) : (i + 1) * (i + 1 + 1) / 2 = i * (i + 1) / 2 + (i + 1) := by
  have e1 : (i + 1) * (i + 1 + 1) = (i + 1) * i + (i + 1) + (i + 1) := by
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]
  rw [e1, show (i + 1) * i + (i + 1) + (i + 1) = (i + 1) * i + 2 * (i + 1) by omega,
    Nat.add_mul_div_left _ _ (by omega : 0 < 2), Nat.mul_comm (i + 1) i]

/-- The agents in the root branch of `v` at the round `T` (the load `a(v)`). -/
noncomputable def rsgIn (u : GraphUniformProgram) (n N : ℕ) (par : ℕ → ℕ)
    (hpar : ParentOk N par) (hN : 1 ≤ N) (hNn : N ≤ n) (T v : ℕ) :
    Finset (Fin (u.runProgram n).agents) :=
  Finset.univ.filter (fun j => (ptPos u n N par hpar hN hNn T j).val ≠ 0 ∧
    ancN par 1 (ptPos u n N par hpar hN hNn T j).val = ancN par 1 v)

/-- The loads of nodes in pairwise different root branches sum to at most `n`. -/
theorem rsg_load_sum (u : GraphUniformProgram) (n N : ℕ) (par : ℕ → ℕ)
    (hpar : ParentOk N par) (hN : 1 ≤ N) (hNn : N ≤ n) (T : ℕ) (K : Finset ℕ)
    (hdist : ∀ v ∈ K, ∀ w ∈ K, ancN par 1 v = ancN par 1 w → v = w) :
    ∑ v ∈ K, (rsgIn u n N par hpar hN hNn T v).card ≤ n := by
  have hdisj : ∀ v ∈ K, ∀ w ∈ K, v ≠ w →
      Disjoint (rsgIn u n N par hpar hN hNn T v) (rsgIn u n N par hpar hN hNn T w) := by
    intro v hv w hw hvw
    rw [Finset.disjoint_left]
    intro j hjv hjw
    simp only [rsgIn, Finset.mem_filter, Finset.mem_univ, true_and] at hjv hjw
    exact hvw (hdist v hv w hw (hjv.2.symm.trans hjw.2))
  calc ∑ v ∈ K, (rsgIn u n N par hpar hN hNn T v).card
        = (K.biUnion (rsgIn u n N par hpar hN hNn T)).card :=
          (Finset.card_biUnion hdisj).symm
    _ ≤ Finset.univ.card := Finset.card_le_univ _
    _ = n := by
      rw [Finset.card_univ, Fintype.card_fin]
      exact Nat.max_eq_right (le_trans hN hNn)

/-- **Claim 2** for one node `v`: an agent outside the branch of `v` at `T` needs `D` rounds to
reach a node of level `D` in that branch, and the `a(v)` agents inside visit at most `(D - 1) a(v)`
nodes in the rounds `T + 1, …, T + D - 1`; so one of more than `(D - 1) a(v)` such nodes is
unvisited before `T + D`. -/
theorem rsg_leaf (u : GraphUniformProgram) (n N N' : ℕ) (par p : ℕ → ℕ)
    (hpar : ParentOk N par) (hp : ParentOk N' p) (hN : 1 ≤ N) (hNn : N ≤ n) (hN'1 : 1 ≤ N')
    (hN'n : N' ≤ n) (hag : ∀ x, 1 ≤ x → x < N → p x = par x) (T D : ℕ)
    (hext : ∀ t ≤ T, ∀ j, (ptPos u n N' p hp hN'1 hN'n t j).val =
      (ptPos u n N par hpar hN hNn t j).val)
    (v : ℕ) (F : Finset ℕ)
    (hFc : (D - 1) * (rsgIn u n N par hpar hN hNn T v).card < F.card)
    (hFx : ∀ x ∈ F, N ≤ x ∧ lvl p x = D ∧ ancN p 1 x = ancN par 1 v) :
    ∃ x ∈ F, ∀ t, t < T + D → ∀ j, (ptPos u n N' p hp hN'1 hN'n t j).val ≠ x := by
  have hVis : ((Finset.Ico (T + 1) (T + D) ×ˢ rsgIn u n N par hpar hN hNn T v).image
      (fun q => (ptPos u n N' p hp hN'1 hN'n q.1 q.2).val)).card < F.card := by
    calc _ ≤ (Finset.Ico (T + 1) (T + D) ×ˢ rsgIn u n N par hpar hN hNn T v).card :=
          Finset.card_image_le
      _ = (T + D - (T + 1)) * (rsgIn u n N par hpar hN hNn T v).card := by
          rw [Finset.card_product, Nat.card_Ico]
      _ ≤ (D - 1) * (rsgIn u n N par hpar hN hNn T v).card :=
          Nat.mul_le_mul_right _ (by omega)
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
    have hlt := (ptPos u n N par hpar hN hNn t j).isLt
    omega
  have hjin : j ∈ rsgIn u n N par hpar hN hNn T v := by
    by_contra hjn
    simp only [rsgIn, Finset.mem_filter, Finset.mem_univ, true_and] at hjn
    have hp0 : rsgPot p (ancN par 1 v) (ptPos u n N' p hp hN'1 hN'n T j).val = 0 := by
      have e := hext T le_rfl j
      have hlt := (ptPos u n N par hpar hN hNn T j).isLt
      unfold rsgPot
      rw [ite_eq_right]
      rintro ⟨h0, hB⟩
      apply hjn
      rw [e] at h0 hB
      rw [rsg_anc_ext hpar hag 1 _ hlt] at hB
      exact ⟨h0, hB⟩
    have hd : ∀ d, rsgPot p (ancN par 1 v)
        (ptPos u n N' p hp hN'1 hN'n (T + d) j).val ≤ d := by
      intro d
      induction d with
      | zero => rw [Nat.add_zero, hp0]
      | succ d ih =>
        have hs := rsg_pot_step hp (ancN par 1 v)
          (ptPos u n N' p hp hN'1 hN'n (T + d) j).isLt
          (ptPos u n N' p hp hN'1 hN'n (T + d + 1) j).isLt
          (ptPos_step u n N' p hp hN'1 hN'n (T + d) j)
        rw [← Nat.add_assoc]
        omega
    have h1 := hd (t - T)
    rw [Nat.add_sub_cancel' htT.le, hj] at h1
    have h2 : rsgPot p (ancN par 1 v) x = D := by
      unfold rsgPot
      rw [ite_eq_left ⟨by omega, hxB⟩, hxl]
    omega
  exact Finset.mem_image.2 ⟨(t, j), Finset.mem_product.2
    ⟨Finset.mem_Ico.2 ⟨htT, ht⟩, hjin⟩, hj⟩

/-- The size accounting of one stage. -/
theorem rsg_stage_size {n m r i N N' s A : ℕ} (hr : 2 ≤ r) (him : i + 2 ≤ m)
    (hn : r * (2 + 4 * r ^ (m - 1)) + n * m ^ 2 ≤ 2 * r * n)
    (hs : s = r ^ (m - 1 - i)) (hrA : r * A ≤ n)
    (hsize : r * N ≤ r * (1 + ∑ j ∈ Finset.range i, r ^ (m - 1 - j)) +
      n * ∑ j ∈ Finset.range i, j)
    (hN' : N' = N + (i * A + s)) :
    (r * N' ≤ r * (1 + ∑ j ∈ Finset.range (i + 1), r ^ (m - 1 - j)) +
      n * ∑ j ∈ Finset.range (i + 1), j) ∧ N' ≤ n := by
  have hsize' : r * N' ≤ r * (1 + ∑ j ∈ Finset.range (i + 1), r ^ (m - 1 - j)) +
      n * ∑ j ∈ Finset.range (i + 1), j := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, hN', ← hs]
    generalize ∑ j ∈ Finset.range i, r ^ (m - 1 - j) = X at hsize ⊢
    generalize ∑ j ∈ Finset.range i, j = Y at hsize ⊢
    have e1 : r * (1 + (X + s)) = r * (1 + X) + r * s := by
      rw [← Nat.add_assoc, Nat.mul_add]
    have e2 : n * (Y + i) = n * Y + n * i := Nat.mul_add _ _ _
    have e3 : r * (N + (i * A + s)) = r * N + i * (r * A) + r * s := by
      rw [Nat.mul_add, Nat.mul_add, Nat.mul_left_comm r i A, Nat.add_assoc]
    have hb : i * (r * A) ≤ i * n := Nat.mul_le_mul_left i hrA
    have e4 : i * n = n * i := Nat.mul_comm i n
    rw [e1, e2, e3]
    omega
  refine ⟨hsize', ?_⟩
  have h1 : ∑ j ∈ Finset.range (i + 1), r ^ (m - 1 - j) ≤
      ∑ j ∈ Finset.range (m - 1), r ^ (m - 1 - j) :=
    Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
  have h2 : ∑ j ∈ Finset.range (i + 1), j ≤ ∑ j ∈ Finset.range (m - 1), j :=
    Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
  have h3 := Nat.mul_le_mul_left r (Nat.add_le_add_left h1 1)
  have h4 := Nat.mul_le_mul_left n h2
  have hsm : r * N' ≤ r * (1 + ∑ j ∈ Finset.range (m - 1), r ^ (m - 1 - j)) +
      n * ∑ j ∈ Finset.range (m - 1), j := by
    omega
  have := rn_size hr hn hsm
  omega

/-- **One stage of the revealer** ([Disser2020General] Algorithm 1 p.7, Claim 2 p.8, `L = 1`): the
state at `t_i` gives the state at `t_{i+1}`. -/
theorem revealN_stage (u : GraphUniformProgram) (n m r i : ℕ) (hr : 2 ≤ r) (hi : 1 ≤ i)
    (him : i + 2 ≤ m) (hn1 : 1 ≤ n)
    (hn : r * (2 + 4 * r ^ (m - 1)) + n * m ^ 2 ≤ 2 * r * n)
    (hst : RevealStateN u n m r i) :
    RevealStateN u n m r (i + 1) := by
  obtain ⟨N, par, hpar, hN, hNn, K, hK, hlvl, hsize, hKv, hdist⟩ := hst
  have hsumK := rsg_load_sum u n N par hpar hN hNn (i * (i + 1) / 2) K hdist
  have hs1 : 1 ≤ r ^ (m - 1 - i) := Nat.one_le_pow _ _ (by omega)
  have hKs : K.card = r * r ^ (m - 1 - i) := by
    rw [hK, ← pow_succ']; congr 1; omega
  obtain ⟨S, hSK, hSc, hSb⟩ := rsg_least_loaded
    (fun v => (rsgIn u n N par hpar hN hNn (i * (i + 1) / 2) v).card)
    (r ^ (m - 1 - i)) K (by
      rw [hKs]
      calc r ^ (m - 1 - i) ≤ 2 * r ^ (m - 1 - i) := by omega
        _ ≤ r * r ^ (m - 1 - i) := Nat.mul_le_mul_right _ hr)
  have hrS : r * ∑ v ∈ S, (rsgIn u n N par hpar hN hNn (i * (i + 1) / 2) v).card ≤ n := by
    have h1 : r ^ (m - 1 - i) *
        (r * ∑ v ∈ S, (rsgIn u n N par hpar hN hNn (i * (i + 1) / 2) v).card) ≤
        r ^ (m - 1 - i) * n := by
      calc _ = K.card * ∑ v ∈ S, (rsgIn u n N par hpar hN hNn (i * (i + 1) / 2) v).card := by
            rw [hKs, Nat.mul_left_comm, Nat.mul_assoc]
        _ ≤ _ := hSb
        _ ≤ _ := Nat.mul_le_mul_left _ hsumK
    exact Nat.le_of_mul_le_mul_left h1 (by omega)
  obtain ⟨N', p, hp, hN'eq, hag, hnew, hlvp, hF⟩ :=
    rsg_attach hpar i hi
      (fun v => i * (rsgIn u n N par hpar hN hNn (i * (i + 1) / 2) v).card + 1)
      (fun x hx => le_trans (hlvl x hx) (Nat.le_add_right _ _)) S
      (fun v hv => ⟨(hKv v (hSK hv)).1, (hKv v (hSK hv)).2.1⟩)
  have hsumS : ∑ v ∈ S, (i * (rsgIn u n N par hpar hN hNn (i * (i + 1) / 2) v).card + 1) =
      i * ∑ v ∈ S, (rsgIn u n N par hpar hN hNn (i * (i + 1) / 2) v).card +
        r ^ (m - 1 - i) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, hSc, smul_eq_mul,
      Nat.mul_one]
  have hNN' : N ≤ N' := by rw [hN'eq]; omega
  obtain ⟨hsize', hN'n⟩ := rsg_stage_size (N' := N') hr him hn rfl hrS hsize
    (by rw [hN'eq, hsumS])
  have hN'1 : 1 ≤ N' := le_trans hN hNN'
  have hext := ptPos_extend u n N N' par p hpar hp hN hNN' hN'n hag S hnew
    (i * (i + 1) / 2) (fun t ht j hmem => (hKv _ (hSK hmem)).2.2 t ht j rfl)
  have hTT := rsg_tri_step i
  have hleaf : ∀ v ∈ S, ∃ x, (N ≤ x ∧ x < N' ∧ lvl p x = i + 1 ∧
      ancN p 1 x = ancN par 1 v) ∧
      ∀ t, t < (i + 1) * (i + 1 + 1) / 2 → ∀ j,
        (ptPos u n N' p hp hN'1 hN'n t j).val ≠ x := by
    intro v hv
    obtain ⟨F, hFc, hFx⟩ := hF v hv
    obtain ⟨x, hxF, hx⟩ := rsg_leaf u n N N' par p hpar hp hN hNn hN'1 hN'n hag
      (i * (i + 1) / 2) (i + 1) hext v F (by rw [hFc, Nat.add_sub_cancel]; omega)
      (fun x hx => ⟨(hFx x hx).1, (hFx x hx).2.2.1, (hFx x hx).2.2.2⟩)
    exact ⟨x, hFx x hxF, by rw [hTT]; exact hx⟩
  classical
  have hg := fun v (hv : v ∈ S) => Classical.choose_spec (hleaf v hv)
  let g : ℕ → ℕ := fun v => if h : v ∈ S then Classical.choose (hleaf v h) else 0
  have hgv : ∀ v (hv : v ∈ S), g v = Classical.choose (hleaf v hv) := fun v hv => by
    simp [g, hv]
  have hganc : ∀ v ∈ S, ancN p 1 (g v) = ancN par 1 v := fun v hv => by
    rw [hgv v hv]; exact (hg v hv).1.2.2.2
  have hinj : Set.InjOn g S := by
    intro v hv w hw hvw
    exact hdist v (hSK hv) w (hSK hw)
      ((hganc v hv).symm.trans ((congrArg (ancN p 1) hvw).trans (hganc w hw)))
  refine ⟨N', p, hp, hN'1, hN'n, S.image g, ?_, ?_, hsize', ?_, ?_⟩
  · rw [Finset.card_image_of_injOn hinj, hSc]
    congr 1; omega
  · exact hlvp
  · intro v' hv'
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hv'
    rw [hgv v hv]
    exact ⟨(hg v hv).1.2.1, (hg v hv).1.2.2.1, (hg v hv).2⟩
  · intro v' hv' w' hw' hvw
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hv'
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hw'
    rw [hganc v hv, hganc w hw] at hvw
    rw [hdist v (hSK hv) w (hSK hw) hvw]

end MobilityMatters.Survey.CollaborativeExploration.TreeNAgentsRevealAdversary
