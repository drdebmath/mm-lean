module

public import MobilityMatters.Formalization.Bound.Dispersion.Directed
public import MobilityMatters.Formalization.Bound.Dispersion.DirectedHop
public import MobilityMatters.Assemble.GraphAgents.DirectedInView
public import MobilityMatters.Survey.Dispersion.Shared.TwoMulSqLe
public import MobilityMatters.Techniques.ParentTreeAdversary.RevealAdversary

@[expose] public section

/-!
# Directed dispersion with `k = n`: time `Ω(D²)` (variants `directed`, `directed_hop`)

Hub task #6378 (audits #204, #205).  [Italiano2022Directed] Theorem 4 (p. 5): "For `k = n`, there
exists a directed graph `G` with `n` nodes and diameter `D` with `D = ω(1)` such that any
deterministic algorithm for Dispersion requires `Ω(D²)` rounds."  The proof takes the exploration
bound of [Disser2020General] Theorem 2.5 (p. 5; proof p. 10 from Lemma 4.1, pp. 6-9, with `L = 1`)
and replaces each edge of the tree by two arcs.

| Source | Lean name | Status |
|---|---|---|
| [Italiano2022Directed] Theorem 4 (p. 5), local communication | `obligation_lb_Italiano2022Directed_directed_1_at_model` | PROVED |
| [Italiano2022Directed] Theorem 4 (p. 5), 1-hop communication | `obligation_lb_Italiano2022Directed_directed_hop_1_at_model` | PROVED (outgoing 1-hop view, see below) |
| the same with incoming 1-hop visibility | `needsOmega_inView` | PROVED (companion, not a survey row) |
| [Disser2020General] Lemma 4.1 (pp. 6-9), `L = 1`, model-free | `game_bound` | PROVED |
| the runs on the digraphs are local (the premise of the game) | `treeRuns`, `agree_round` | PROVED |
| exploration to dispersion for `k = n` | `hard_instance` | PROVED |
| height `≤ D ≤` 2 · height for the digraph with arcs both ways | `height_le_diameter`, `diameter_le` | PROVED |
| the classes of the rows are inhabited | `..._at_model_inhabited` | PROVED |

**The proof.**  `LocalRuns n` is what the game needs from a model: the positions of `n` robots on
every parent-array tree with at most `n` nodes, which start at the root, move along one edge per
round, and do not change when the tree grows below nodes no robot has visited yet.  Against every
such family `game_bound` builds a tree with `n` nodes and height `m` in which some node is unvisited
in every round before `m(m-1)/2`.  With `k = n`, robots on distinct nodes occupy every node, so no
round before `m(m-1)/2` is dispersed.  The tree, the attaching of leaves and the size count are those
of `Techniques/ParentTreeAdversary/` (hub tasks 471, 474-476, 490, 491).

**Where the bound comes from.**  Locality is proved once, for the engine in which a robot reads the
robots on its out- and in-neighbours (`InView.run`).  A program of either row is such a program that
ignores part of its view (`toInView`, `run_toInView`), so both rows follow from the same instance.

**Reading.**  The row is existential in the digraph, as the source is: for each program there are
rooted instances with `k = n` and unbounded `D` whose time is at least `(D² - 12) / 12` or unbounded.
Here `m = N + 3`, `n = 4 (m²)^m` (so `log₂ n = 2 + 2 m log₂ m`) and `m ≤ D ≤ 2m`: `D` is unbounded
in `n`, the source's `D = ω(1)`.  It is not a bound for every pair `(n, D)`.

**Non-vacuity.**  The hypothesis of each row, a program that solves every admitted instance, is met by
the rotor program: `RowsDirected.directed_4_not_vacuous` (`Rows/Directed.lean`) for `model_directed`,
and the second half of `DirectedModelRows.obligation_lb_Italiano2022Directed_directed_hop_0_directed`
for `model_directed_hop`.  They are cited and not imported (import budget).

**Declared deviations.**
* Audit #205 DM6 (engine finding GA-dir-in): `model_directed_hop` shows a robot the registers on its
  out-neighbours only, while the paper's 1-hop model is symmetric.  `needsOmega_inView` proves the
  same bound with the in-neighbours visible.
* Audit #204 M2: identifiers from `[0, k + k²)` for the paper's `[1, k^O(1)]`; the instances use
  `0, …, k - 1`.
* The explorers of [Disser2020General] communicate globally; here only the views of the directed
  engines are covered, which is all the rows need.
* The changes to the source's tree are those recorded in `RevealAdversary.lean` (`i · a(v) + 1` new
  leaves, and padding to exactly `n` nodes).
-/

namespace MobilityMatters.Survey.Dispersion.Rows.DirectedDiameterSquared

open MobilityMatters.Formalization
open MobilityMatters.Assemble.DirectedAgents
open MobilityMatters.Survey.Dispersion.Models
open MobilityMatters.Survey.CollaborativeExploration.TreeNAgentsParentTree
open MobilityMatters.Survey.CollaborativeExploration.TreeNAgentsRevealAdversary

/-! ## The game, model-free -/

/-- **Local runs of `n` robots** on the parent-array trees with at most `n` nodes: all start at the
root, a robot stays or moves to a child or to the parent, and extending the tree below nodes of `S`
(and below new nodes) does not change the positions before a robot has been on `S`. -/
structure LocalRuns (n : ℕ) where
  /-- the node of robot `i` in round `t` on the tree `par` with `N` nodes -/
  pos : ∀ (N : ℕ) (par : ℕ → ℕ), ParentOk N par → 1 ≤ N → N ≤ n → ℕ → Fin n → Fin N
  start : ∀ (N : ℕ) (par : ℕ → ℕ) (hpar : ParentOk N par) (hN : 1 ≤ N) (hNn : N ≤ n) (i : Fin n),
    (pos N par hpar hN hNn 0 i).val = 0
  move : ∀ (N : ℕ) (par : ℕ → ℕ) (hpar : ParentOk N par) (hN : 1 ≤ N) (hNn : N ≤ n) (t : ℕ)
    (i : Fin n),
    (pos N par hpar hN hNn (t + 1) i).val = (pos N par hpar hN hNn t i).val ∨
      (1 ≤ (pos N par hpar hN hNn (t + 1) i).val ∧
        par (pos N par hpar hN hNn (t + 1) i).val = (pos N par hpar hN hNn t i).val) ∨
      (1 ≤ (pos N par hpar hN hNn t i).val ∧
        par (pos N par hpar hN hNn t i).val = (pos N par hpar hN hNn (t + 1) i).val)
  extend : ∀ (N N' : ℕ) (par par' : ℕ → ℕ) (hpar : ParentOk N par) (hpar' : ParentOk N' par')
    (hN : 1 ≤ N) (hNN' : N ≤ N') (hN'n : N' ≤ n) (_ : ∀ x, 1 ≤ x → x < N → par' x = par x)
    (S : Finset ℕ) (_ : ∀ x, N ≤ x → x < N' → par' x < N → par' x ∈ S) (T : ℕ)
    (_ : ∀ t < T, ∀ i, (pos N par hpar hN (le_trans hNN' hN'n) t i).val ∉ S),
    ∀ t ≤ T, ∀ i, (pos N' par' hpar' (le_trans hN hNN') hN'n t i).val =
      (pos N par hpar hN (le_trans hNN' hN'n) t i).val

/-- The revealer's state at the round `t_i = i(i+1)/2` ([Disser2020General] Lemma 4.1, `L = 1`,
team `n`). -/
def GameState {n : ℕ} (R : LocalRuns n) (m r i : ℕ) : Prop :=
  ∃ N : ℕ, ∃ par : ℕ → ℕ, ∃ hpar : ParentOk N par, ∃ hN : 1 ≤ N, ∃ hNn : N ≤ n,
    ∃ K : Finset ℕ,
      K.card = r ^ (m - i) ∧
      (∀ x, x < N → lvl par x ≤ i) ∧
      r * N ≤ r * (1 + ∑ j ∈ Finset.range i, r ^ (m - 1 - j)) + n * ∑ j ∈ Finset.range i, j ∧
      (∀ v ∈ K, v < N ∧ lvl par v = i ∧
        ∀ t, t < i * (i + 1) / 2 → ∀ j,
          (R.pos N par hpar hN hNn t j).val ≠ v) ∧
      (∀ v ∈ K, ∀ w ∈ K, ancN par 1 v = ancN par 1 w → v = w)

/-- **Stage 0** ([Disser2020General] Algorithm 1 p.7 with `L = 1`): the state at `t_1 = 1`. -/
theorem game_base {n : ℕ} (R : LocalRuns n) (m r : ℕ) (_hm : 2 ≤ m) (hr : 2 ≤ r)
    (hn : 1 + r ^ (m - 1) ≤ n) :
    GameState R m r 1 := by
  have hR : 1 ≤ r ^ (m - 1) := Nat.one_le_pow _ _ (by omega)
  have hpar : ParentOk (1 + r ^ (m - 1)) rnStar := by
    unfold ParentOk
    intro x hx _
    unfold rnStar
    omega
  have hN1 : 1 ≤ 1 + r ^ (m - 1) := by omega
  unfold GameState
  refine ⟨1 + r ^ (m - 1), rnStar, hpar, hN1, hn, Finset.Icc 1 (r ^ (m - 1)),
    ?_, ?_, ?_, ?_, ?_⟩
  · rw [Nat.card_Icc]
    omega
  · intro x _
    rcases Nat.eq_zero_or_pos x with h0 | hx1
    · subst h0
      rw [lvl_zero]
      omega
    · rw [rnStar_lvl hx1]
  · simp only [Finset.sum_range_one, Nat.sub_zero, Nat.mul_zero, Nat.add_zero]
    exact le_rfl
  · intro v hv
    rw [Finset.mem_Icc] at hv
    refine ⟨by omega, rnStar_lvl hv.1, ?_⟩
    intro t ht j heq
    have ht0 : t = 0 := by omega
    subst ht0
    rw [R.start] at heq
    omega
  · intro v hv w hw hvw
    rw [Finset.mem_Icc] at hv hw
    unfold ancN at hvw
    rw [rnStar_lvl hv.1, rnStar_lvl hw.1] at hvw
    simpa using hvw

/-- **The last stage** ([Disser2020General] Lemma 4.1, Claims 1 and 3, `L = 1`): from the state
at `t_{m-1}`, a tree on exactly `n` nodes of height `m` with a node unvisited before `t_{m-1}`. -/
theorem game_final {n : ℕ} (R : LocalRuns n) (m r : ℕ) (hm : 2 ≤ m) (hr : 2 ≤ r)
    (hn1 : 1 ≤ n) (hn : r * (2 + 4 * r ^ (m - 1)) + n * m ^ 2 ≤ 2 * r * n)
    (hst : GameState R m r (m - 1)) :
    ∃ par : ℕ → ℕ, ∃ hpar : ParentOk n par,
      Finset.univ.sup (fun v : Fin n => lvl par v.val) = m ∧
      ∃ v : ℕ, v < n ∧ ∀ t, t < m * (m - 1) / 2 → ∀ i,
        (R.pos n par hpar hn1 le_rfl t i).val ≠ v := by
  obtain ⟨N, par, hpar, hN, hNn, K, hK, hlvl, hsize, hKv, -⟩ := hst
  rw [show m - (m - 1) = 1 by omega, pow_one] at hK
  obtain ⟨v, hv⟩ : K.Nonempty := Finset.card_pos.1 (by omega)
  obtain ⟨hvN, hvl, hvis⟩ := hKv v hv
  have hN1 : N + 1 ≤ n := rn_size hr hn hsize
  have hagree : ∀ x, 1 ≤ x → x < N → rnFinParent N v par x = par x := by
    intro x _ hx
    unfold rnFinParent
    rw [ite_eq_left hx]
  have hpar' : ParentOk n (rnFinParent N v par) := by
    unfold ParentOk
    intro x hx1 _
    by_cases hxN : x < N
    · rw [hagree x hx1 hxN]
      exact hpar x hx1 hxN
    · unfold rnFinParent
      rw [ite_eq_right hxN]
      omega
  have hnewlvl : ∀ x, N ≤ x → lvl (rnFinParent N v par) x = m := by
    intro x hx
    have hx1 : 1 ≤ x := by omega
    have hp : rnFinParent N v par x = v := by
      unfold rnFinParent
      rw [ite_eq_right (show ¬ x < N by omega)]
    rw [lvl_of_lt (par := rnFinParent N v par) hx1 (by rw [hp]; omega), hp,
      rn_lvl_ext hpar hagree v hvN, hvl]
    omega
  have hT : m * (m - 1) / 2 = (m - 1) * (m - 1 + 1) / 2 := by
    rw [Nat.sub_add_cancel (show 1 ≤ m by omega), Nat.mul_comm]
  refine ⟨rnFinParent N v par, hpar', ?_, v, by omega, ?_⟩
  · apply le_antisymm
    · apply Finset.sup_le
      intro w _
      show lvl (rnFinParent N v par) w.val ≤ m
      by_cases hw : w.val < N
      · rw [rn_lvl_ext hpar hagree w.val hw]
        have := hlvl w.val hw
        omega
      · exact (hnewlvl w.val (by omega)).le
    · apply Finset.le_sup_of_le (Finset.mem_univ (⟨N, by omega⟩ : Fin n))
      show m ≤ lvl (rnFinParent N v par) N
      exact (hnewlvl N le_rfl).ge
  · intro t ht i heq
    have hext := R.extend N n par (rnFinParent N v par) hpar hpar' hN (by omega) le_rfl
      hagree {v}
      (fun x hxN _ _ => by
        rw [Finset.mem_singleton]
        unfold rnFinParent
        rw [ite_eq_right (show ¬ x < N by omega)])
      (m * (m - 1) / 2)
      (fun t ht i => by
        rw [Finset.mem_singleton]
        exact hvis t (by rw [← hT]; exact ht) i)
      t ht.le i
    exact hvis t (by rw [← hT]; exact ht) i (hext.symm.trans heq)

/-- The agents in the root branch of `v` at the round `T` (the load `a(v)`). -/
noncomputable def branchLoad {n : ℕ} (R : LocalRuns n) (N : ℕ) (par : ℕ → ℕ)
    (hpar : ParentOk N par) (hN : 1 ≤ N) (hNn : N ≤ n) (T v : ℕ) :
    Finset (Fin n) :=
  Finset.univ.filter (fun j => (R.pos N par hpar hN hNn T j).val ≠ 0 ∧
    ancN par 1 (R.pos N par hpar hN hNn T j).val = ancN par 1 v)

/-- The loads of nodes in pairwise different root branches sum to at most `n`. -/
theorem branchLoad_sum {n : ℕ} (R : LocalRuns n) (N : ℕ) (par : ℕ → ℕ)
    (hpar : ParentOk N par) (hN : 1 ≤ N) (hNn : N ≤ n) (T : ℕ) (K : Finset ℕ)
    (hdist : ∀ v ∈ K, ∀ w ∈ K, ancN par 1 v = ancN par 1 w → v = w) :
    ∑ v ∈ K, (branchLoad R N par hpar hN hNn T v).card ≤ n := by
  have hdisj : ∀ v ∈ K, ∀ w ∈ K, v ≠ w →
      Disjoint (branchLoad R N par hpar hN hNn T v) (branchLoad R N par hpar hN hNn T w) := by
    intro v hv w hw hvw
    rw [Finset.disjoint_left]
    intro j hjv hjw
    simp only [branchLoad, Finset.mem_filter, Finset.mem_univ, true_and] at hjv hjw
    exact hvw (hdist v hv w hw (hjv.2.symm.trans hjw.2))
  calc ∑ v ∈ K, (branchLoad R N par hpar hN hNn T v).card
        = (K.biUnion (branchLoad R N par hpar hN hNn T)).card :=
          (Finset.card_biUnion hdisj).symm
    _ ≤ Finset.univ.card := Finset.card_le_univ _
    _ = n := by
      rw [Finset.card_univ, Fintype.card_fin]

/-- **Claim 2** for one node `v`: an agent outside the branch of `v` at `T` needs `D` rounds to
reach a node of level `D` in that branch, and the `a(v)` agents inside visit at most `(D - 1) a(v)`
nodes in the rounds `T + 1, …, T + D - 1`; so one of more than `(D - 1) a(v)` such nodes is
unvisited before `T + D`. -/
theorem exists_unvisited_leaf {n : ℕ} (R : LocalRuns n) (N N' : ℕ) (par p : ℕ → ℕ)
    (hpar : ParentOk N par) (hp : ParentOk N' p) (hN : 1 ≤ N) (hNn : N ≤ n) (hN'1 : 1 ≤ N')
    (hN'n : N' ≤ n) (hag : ∀ x, 1 ≤ x → x < N → p x = par x) (T D : ℕ)
    (hext : ∀ t ≤ T, ∀ j, (R.pos N' p hp hN'1 hN'n t j).val =
      (R.pos N par hpar hN hNn t j).val)
    (v : ℕ) (F : Finset ℕ)
    (hFc : (D - 1) * (branchLoad R N par hpar hN hNn T v).card < F.card)
    (hFx : ∀ x ∈ F, N ≤ x ∧ lvl p x = D ∧ ancN p 1 x = ancN par 1 v) :
    ∃ x ∈ F, ∀ t, t < T + D → ∀ j, (R.pos N' p hp hN'1 hN'n t j).val ≠ x := by
  have hVis : ((Finset.Ico (T + 1) (T + D) ×ˢ branchLoad R N par hpar hN hNn T v).image
      (fun q => (R.pos N' p hp hN'1 hN'n q.1 q.2).val)).card < F.card := by
    calc _ ≤ (Finset.Ico (T + 1) (T + D) ×ˢ branchLoad R N par hpar hN hNn T v).card :=
          Finset.card_image_le
      _ = (T + D - (T + 1)) * (branchLoad R N par hpar hN hNn T v).card := by
          rw [Finset.card_product, Nat.card_Ico]
      _ ≤ (D - 1) * (branchLoad R N par hpar hN hNn T v).card :=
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
    have hlt := (R.pos N par hpar hN hNn t j).isLt
    omega
  have hjin : j ∈ branchLoad R N par hpar hN hNn T v := by
    by_contra hjn
    simp only [branchLoad, Finset.mem_filter, Finset.mem_univ, true_and] at hjn
    have hp0 : rsgPot p (ancN par 1 v) (R.pos N' p hp hN'1 hN'n T j).val = 0 := by
      have e := hext T le_rfl j
      have hlt := (R.pos N par hpar hN hNn T j).isLt
      unfold rsgPot
      rw [ite_eq_right]
      rintro ⟨h0, hB⟩
      apply hjn
      rw [e] at h0 hB
      rw [rsg_anc_ext hpar hag 1 _ hlt] at hB
      exact ⟨h0, hB⟩
    have hd : ∀ d, rsgPot p (ancN par 1 v)
        (R.pos N' p hp hN'1 hN'n (T + d) j).val ≤ d := by
      intro d
      induction d with
      | zero => rw [Nat.add_zero, hp0]
      | succ d ih =>
        have hs := rsg_pot_step hp (ancN par 1 v)
          (R.pos N' p hp hN'1 hN'n (T + d) j).isLt
          (R.pos N' p hp hN'1 hN'n (T + d + 1) j).isLt
          (R.move N' p hp hN'1 hN'n (T + d) j)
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

/-- **One stage of the revealer** ([Disser2020General] Algorithm 1 p.7, Claim 2 p.8, `L = 1`): the
state at `t_i` gives the state at `t_{i+1}`. -/
theorem game_stage {n : ℕ} (R : LocalRuns n) (m r i : ℕ) (hr : 2 ≤ r) (hi : 1 ≤ i)
    (him : i + 2 ≤ m) (_hn1 : 1 ≤ n)
    (hn : r * (2 + 4 * r ^ (m - 1)) + n * m ^ 2 ≤ 2 * r * n)
    (hst : GameState R m r i) :
    GameState R m r (i + 1) := by
  obtain ⟨N, par, hpar, hN, hNn, K, hK, hlvl, hsize, hKv, hdist⟩ := hst
  have hsumK := branchLoad_sum R N par hpar hN hNn (i * (i + 1) / 2) K hdist
  have hs1 : 1 ≤ r ^ (m - 1 - i) := Nat.one_le_pow _ _ (by omega)
  have hKs : K.card = r * r ^ (m - 1 - i) := by
    rw [hK, ← pow_succ']; congr 1; omega
  obtain ⟨S, hSK, hSc, hSb⟩ := rsg_least_loaded
    (fun v => (branchLoad R N par hpar hN hNn (i * (i + 1) / 2) v).card)
    (r ^ (m - 1 - i)) K (by
      rw [hKs]
      calc r ^ (m - 1 - i) ≤ 2 * r ^ (m - 1 - i) := by omega
        _ ≤ r * r ^ (m - 1 - i) := Nat.mul_le_mul_right _ hr)
  have hrS : r * ∑ v ∈ S, (branchLoad R N par hpar hN hNn (i * (i + 1) / 2) v).card ≤ n := by
    have h1 : r ^ (m - 1 - i) *
        (r * ∑ v ∈ S, (branchLoad R N par hpar hN hNn (i * (i + 1) / 2) v).card) ≤
        r ^ (m - 1 - i) * n := by
      calc _ = K.card * ∑ v ∈ S, (branchLoad R N par hpar hN hNn (i * (i + 1) / 2) v).card := by
            rw [hKs, Nat.mul_left_comm, Nat.mul_assoc]
        _ ≤ _ := hSb
        _ ≤ _ := Nat.mul_le_mul_left _ hsumK
    exact Nat.le_of_mul_le_mul_left h1 (by omega)
  obtain ⟨N', p, hp, hN'eq, hag, hnew, hlvp, hF⟩ :=
    rsg_attach hpar i hi
      (fun v => i * (branchLoad R N par hpar hN hNn (i * (i + 1) / 2) v).card + 1)
      (fun x hx => le_trans (hlvl x hx) (Nat.le_add_right _ _)) S
      (fun v hv => ⟨(hKv v (hSK hv)).1, (hKv v (hSK hv)).2.1⟩)
  have hsumS : ∑ v ∈ S, (i * (branchLoad R N par hpar hN hNn (i * (i + 1) / 2) v).card + 1) =
      i * ∑ v ∈ S, (branchLoad R N par hpar hN hNn (i * (i + 1) / 2) v).card +
        r ^ (m - 1 - i) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, hSc, smul_eq_mul,
      Nat.mul_one]
  have hNN' : N ≤ N' := by rw [hN'eq]; omega
  obtain ⟨hsize', hN'n⟩ := rsg_stage_size (N' := N') hr him hn rfl hrS hsize
    (by rw [hN'eq, hsumS])
  have hN'1 : 1 ≤ N' := le_trans hN hNN'
  have hext := R.extend N N' par p hpar hp hN hNN' hN'n hag S hnew
    (i * (i + 1) / 2) (fun t ht j hmem => (hKv _ (hSK hmem)).2.2 t ht j rfl)
  have hTT := rsg_tri_step i
  have hleaf : ∀ v ∈ S, ∃ x, (N ≤ x ∧ x < N' ∧ lvl p x = i + 1 ∧
      ancN p 1 x = ancN par 1 v) ∧
      ∀ t, t < (i + 1) * (i + 1 + 1) / 2 → ∀ j,
        (R.pos N' p hp hN'1 hN'n t j).val ≠ x := by
    intro v hv
    obtain ⟨F, hFc, hFx⟩ := hF v hv
    obtain ⟨x, hxF, hx⟩ := exists_unvisited_leaf R N N' par p hpar hp hN hNn hN'1 hN'n hag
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

/-- **The game bound, model-free** ([Disser2020General] Lemma 4.1 with `L = 1`): against every family of
local runs of `n` robots there is a tree with exactly `n` nodes and height `m` in which some node is
unvisited in every round before `m(m-1)/2`. -/
theorem game_bound {n : ℕ} (R : LocalRuns n) (m : ℕ) (hm : 3 ≤ m)
    (hn : 4 * (m ^ 2) ^ m ≤ n) (hn1 : 1 ≤ n) :
    ∃ par : ℕ → ℕ, ∃ hpar : ParentOk n par,
      Finset.univ.sup (fun v : Fin n => lvl par v.val) = m ∧
      ∃ v : ℕ, v < n ∧ ∀ t, t < m * (m - 1) / 2 → ∀ i,
        (R.pos n par hpar hn1 le_rfl t i).val ≠ v := by
  obtain ⟨hbase, hstage⟩ := reveal_hyp m n hm hn
  have hr2 : 2 ≤ m ^ 2 := by
    have := Nat.pow_le_pow_left hm 2
    simp at this
    omega
  have hall : ∀ i, 1 ≤ i → i ≤ m - 1 → GameState R m (m ^ 2) i := by
    intro i
    induction i with
    | zero => intro h; omega
    | succ i ih =>
      intro _ him
      rcases Nat.eq_zero_or_pos i with h0 | hpos
      · subst h0
        exact game_base R m (m ^ 2) (by omega) hr2 hbase
      · exact game_stage R m (m ^ 2) i hr2 hpos (by omega) hn1 hstage
          (ih hpos (by omega))
  exact game_final R m (m ^ 2) (by omega) hr2 hn1 hstage (hall (m - 1) (by omega) le_rfl)

/-! ## The digraph with arcs both ways -/

/-- **The digraph of a parent-array tree**: every edge is a pair of opposite arcs; port `0` of a
non-root node leads to its parent, the other ports to its children. -/
def treeDi (N : ℕ) (par : ℕ → ℕ) (hpar : ParentOk N par) : DiGraph N where
  deg v := ptDeg N par v.val
  head v p := ⟨ptNbr N par v.val p.val, ptNbr_lt hpar v.isLt p.val⟩

/-- **The instance**: `n` robots with identifiers `0, …, n - 1` at the root of the tree. -/
abbrev treeInst (n N : ℕ) (par : ℕ → ℕ) (hpar : ParentOk N par) (hN : 1 ≤ N) (hNn : N ≤ n) :
    DInstance where
  n := N
  G := treeDi N par hpar
  team := n
  hteam := le_trans hN hNn
  start _ := ⟨0, hN⟩
  labels i := i.val

/-- The move by a named port, unfolded. -/
theorem moveBy_some {N : ℕ} (G : DiGraph N) (v : Fin N) (p : ℕ) :
    moveBy G v (some p) = if h : p < G.deg v then G.head v ⟨p, h⟩ else v := rfl

/-- One movement command: stay, move to a child, or move to the parent. -/
theorem moveBy_cases {N : ℕ} {par : ℕ → ℕ} (hpar : ParentOk N par) (v : Fin N) (o : Option ℕ) :
    (moveBy (treeDi N par hpar) v o).val = v.val ∨
      (1 ≤ (moveBy (treeDi N par hpar) v o).val ∧
        par (moveBy (treeDi N par hpar) v o).val = v.val) ∨
      (1 ≤ v.val ∧ par v.val = (moveBy (treeDi N par hpar) v o).val) := by
  cases o with
  | none => left; rfl
  | some p =>
    rw [moveBy_some]
    split
    · exact ptNbr_cases N par v.val p
    · left; rfl

/-- Walks compose. -/
theorem reachIn_trans {N : ℕ} {G : DiGraph N} {a b : ℕ} {v w u : Fin N}
    (h1 : G.ReachIn a v w) (h2 : G.ReachIn b w u) : G.ReachIn (a + b) v u := by
  induction h1 with
  | refl v => rw [Nat.zero_add]; exact h2
  | step d v p w _ ih =>
    rw [Nat.add_right_comm]
    exact DiGraph.ReachIn.step _ _ p _ (ih h2)

theorem reach_of_reachIn {N : ℕ} {G : DiGraph N} {d : ℕ} {v u : Fin N}
    (h : G.ReachIn d v u) : G.Reach v u := by
  induction h with
  | refl v => exact .refl v
  | step d v p u _ ih => exact .step v p u ih

/-- From a node the root is reached by as many arcs as the level of the node. -/
theorem reachIn_root {N : ℕ} {par : ℕ → ℕ} (hpar : ParentOk N par) (hN : 1 ≤ N) :
    ∀ x (hx : x < N), (treeDi N par hpar).ReachIn (lvl par x) ⟨x, hx⟩ ⟨0, hN⟩ := by
  intro x
  induction x using Nat.strong_induction_on with
  | _ x ih =>
  intro hx
  rcases Nat.eq_zero_or_pos x with rfl | h1
  · rw [lvl_zero]; exact .refl _
  · have hlt := hpar x h1 hx
    have hdeg : 0 < ptDeg N par x := by
      unfold ptDeg
      rw [ite_eq_right (by omega)]
      omega
    have e : (treeDi N par hpar).head ⟨x, hx⟩ ⟨0, hdeg⟩ = ⟨par x, hlt.trans hx⟩ :=
      Fin.ext (ptNbr_parent (v := x) (by omega))
    rw [lvl_of_lt h1 hlt]
    refine .step _ _ ⟨0, hdeg⟩ _ ?_
    rw [e]
    exact ih _ hlt _

/-- From the root a node is reached by as many arcs as its level. -/
theorem reachIn_of_root {N : ℕ} {par : ℕ → ℕ} (hpar : ParentOk N par) (hN : 1 ≤ N) :
    ∀ x (hx : x < N), (treeDi N par hpar).ReachIn (lvl par x) ⟨0, hN⟩ ⟨x, hx⟩ := by
  intro x
  induction x using Nat.strong_induction_on with
  | _ x ih =>
  intro hx
  rcases Nat.eq_zero_or_pos x with rfl | h1
  · rw [lvl_zero]; exact .refl _
  · have hlt := hpar x h1 hx
    have hdeg : 0 < ptDeg N par x := by
      unfold ptDeg
      rw [ite_eq_right (by omega)]
      omega
    have hval := ptRev_valid hpar hx hdeg
    have hspec := ptRev_spec hpar hx hdeg
    rw [ptNbr_parent (v := x) (by omega)] at hval hspec
    have e : (treeDi N par hpar).head ⟨par x, hlt.trans hx⟩ ⟨ptRev N par x 0, hval⟩ = ⟨x, hx⟩ :=
      Fin.ext hspec
    rw [lvl_of_lt h1 hlt]
    refine reachIn_trans (ih _ hlt (hlt.trans hx)) (.step 0 _ ⟨ptRev N par x 0, hval⟩ _ ?_)
    rw [e]
    exact .refl _

/-- An arc changes the level by at most one, so a walk of `d` arcs climbs at most `d` levels. -/
theorem lvl_le_of_reachIn {N : ℕ} {par : ℕ → ℕ} (hpar : ParentOk N par) {d : ℕ} {v u : Fin N}
    (h : (treeDi N par hpar).ReachIn d v u) : lvl par u.val ≤ lvl par v.val + d := by
  induction h with
  | refl v => omega
  | step d v p u _ ih =>
    have hlt : ptNbr N par v.val p.val < N := ptNbr_lt hpar v.isLt p.val
    have ih' : lvl par u.val ≤ lvl par (ptNbr N par v.val p.val) + d := ih
    rcases ptNbr_cases N par v.val p.val with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h] at ih'; omega
    · have := lvl_of_lt h1 (hpar _ h1 hlt)
      rw [h2] at this
      omega
    · have := lvl_of_lt h1 (hpar _ h1 v.isLt)
      rw [h2] at this
      omega

/-- The digraph is strongly connected. -/
theorem treeDi_strong {N : ℕ} {par : ℕ → ℕ} (hpar : ParentOk N par) (hN : 1 ≤ N) :
    (treeDi N par hpar).StronglyConnected := fun u v =>
  reach_of_reachIn (reachIn_trans (reachIn_root hpar hN u.val u.isLt)
    (reachIn_of_root hpar hN v.val v.isLt))

/-- The diameter is at most twice the height. -/
theorem diameter_le {N : ℕ} {par : ℕ → ℕ} (hpar : ParentOk N par) (hN : 1 ≤ N) {m : ℕ}
    (hm : Finset.univ.sup (fun v : Fin N => lvl par v.val) = m) :
    (treeDi N par hpar).diameter ≤ 2 * m := by
  classical
  have hle : ∀ x : Fin N, lvl par x.val ≤ m := fun x =>
    hm ▸ Finset.le_sup (f := fun v : Fin N => lvl par v.val) (Finset.mem_univ x)
  refine Finset.sup_le fun v _ => Finset.sup_le fun u _ => ?_
  have h := reachIn_trans (reachIn_root hpar hN v.val v.isLt) (reachIn_of_root hpar hN u.val u.isLt)
  have h1 : (treeDi N par hpar).dist v u ≤ lvl par v.val + lvl par u.val := by
    unfold DiGraph.dist
    rw [dite_eq_left ⟨_, h⟩]
    exact Nat.find_min' _ h
  have := hle v
  have := hle u
  omega

/-- The height is at most the diameter. -/
theorem height_le_diameter {N : ℕ} {par : ℕ → ℕ} (hpar : ParentOk N par) (hN : 1 ≤ N) {m : ℕ}
    (hm : Finset.univ.sup (fun v : Fin N => lvl par v.val) = m) :
    m ≤ (treeDi N par hpar).diameter := by
  classical
  obtain ⟨u, -, hu⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin N))
    ⟨⟨0, hN⟩, Finset.mem_univ _⟩ (fun v : Fin N => lvl par v.val)
  have h1 : lvl par u.val ≤ (treeDi N par hpar).dist ⟨0, hN⟩ u := by
    have hex : ∃ d, (treeDi N par hpar).ReachIn d ⟨0, hN⟩ u :=
      ⟨_, reachIn_of_root hpar hN u.val u.isLt⟩
    unfold DiGraph.dist
    rw [dite_eq_left hex]
    have := lvl_le_of_reachIn hpar (Nat.find_spec hex)
    rw [show lvl par (⟨0, hN⟩ : Fin N).val = 0 from lvl_zero par, Nat.zero_add] at this
    exact this
  have h2 : (treeDi N par hpar).dist ⟨0, hN⟩ u ≤ (treeDi N par hpar).diameter :=
    (Finset.le_sup (f := fun u => (treeDi N par hpar).dist ⟨0, hN⟩ u) (Finset.mem_univ u)).trans
      (Finset.le_sup (f := fun v => Finset.univ.sup fun u => (treeDi N par hpar).dist v u)
        (Finset.mem_univ (⟨0, hN⟩ : Fin N)))
  omega

/-! ## The runs on the digraphs are local -/

/-- The tree `par'` on `N'` nodes extends the tree `par` on `N` nodes below nodes of `S` (and below
new nodes). -/
structure Extends (n N N' : ℕ) (par par' : ℕ → ℕ) (S : Finset ℕ) : Prop where
  hpar : ParentOk N par
  hpar' : ParentOk N' par'
  hN : 1 ≤ N
  hNN' : N ≤ N'
  hN'n : N' ≤ n
  hagree : ∀ x, 1 ≤ x → x < N → par' x = par x
  hnew : ∀ x, N ≤ x → x < N' → par' x < N → par' x ∈ S

namespace Extends

variable {n N N' : ℕ} {par par' : ℕ → ℕ} {S : Finset ℕ}

/-- The instance on the smaller tree. -/
abbrev old (E : Extends n N N' par par' S) : DInstance :=
  treeInst n N par E.hpar E.hN (le_trans E.hNN' E.hN'n)

/-- The instance on the extended tree. -/
abbrev new (E : Extends n N N' par par' S) : DInstance :=
  treeInst n N' par' E.hpar' (le_trans E.hN E.hNN') E.hN'n

/-- Two configurations agree: every robot has the same node and the same register. -/
def Agree (E : Extends n N N' par par' S) (c : DConf E.old) (c' : DConf E.new) : Prop :=
  ∀ i : Fin n, (c' i).1.val = (c i).1.val ∧ (c' i).2 = (c i).2

theorem deg_eq (E : Extends n N N' par par' S) {v : ℕ} (hv : v < N) (hvS : v ∉ S) :
    ptDeg N' par' v = ptDeg N par v :=
  ptDeg_extend_off E.hNN' E.hagree E.hnew hv hvS

theorem nbr_eq (E : Extends n N N' par par' S) {v : ℕ} (hv : v < N) (hvS : v ∉ S) (p : ℕ) :
    ptNbr N' par' v p = ptNbr N par v p :=
  ptNbr_extend_off E.hNN' E.hagree E.hnew hv hvS p

end Extends

/-- A register group that is not empty belongs to an occupied node. -/
theorem occupied_of_agentsAt {w : DInstance} {c : DConf w} {u : Fin w.n}
    (h : agentsAt w c u none ≠ 0) : ∃ j, (c j).1 = u := by
  classical
  obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero h
  simp only [agentsAt, Multiset.mem_map, Finset.mem_val, Finset.mem_filter] at hx
  obtain ⟨j, ⟨_, hj, _⟩, _⟩ := hx
  exact ⟨j, hj⟩

/-- Two maps over the ports of a node agree when the degrees and the values do. -/
theorem finRange_map_congr {α : Type*} {d d' : ℕ} (h : d' = d) (f' : Fin d' → α) (f : Fin d → α)
    (hf : ∀ p (hp' : p < d') (hp : p < d), f' ⟨p, hp'⟩ = f ⟨p, hp⟩) :
    (List.finRange d').map f' = (List.finRange d).map f := by
  subst h
  exact List.map_congr_left fun p _ => hf p.val p.isLt p.isLt

/-- Two maps over sets of nodes with the same values agree when the maps do. -/
theorem map_val_congr {α : Type*} {N N' : ℕ} (hNN' : N ≤ N') {F : Finset (Fin N)}
    {F' : Finset (Fin N')} {f : Fin N → α} {f' : Fin N' → α}
    (hmem : ∀ u', u' ∈ F' ↔ ∃ u ∈ F, u.val = u'.val)
    (hf : ∀ u ∈ F, ∀ u' : Fin N', u'.val = u.val → f' u' = f u) :
    F'.val.map f' = F.val.map f := by
  have hF : F' = F.map (Fin.castLEEmb hNN') := by
    ext u'
    rw [hmem, Finset.mem_map]
    exact ⟨fun ⟨u, hu, e⟩ => ⟨u, hu, Fin.ext e⟩, fun ⟨u, hu, e⟩ => ⟨u, hu, congrArg Fin.val e⟩⟩
  rw [hF, Finset.map_val, Multiset.map_map]
  exact Multiset.map_congr rfl fun u hu => hf u hu _ rfl

section Locality

variable {n N N' : ℕ} {par par' : ℕ → ℕ} {S : Finset ℕ} (E : Extends n N N' par par' S)
  {c : DConf E.old} {c' : DConf E.new}

/-- In agreeing configurations a node holds the same labels and registers. -/
theorem agentsAt_agree (h : E.Agree c c') {v : Fin N} {v' : Fin N'} (hv : v'.val = v.val)
    (s : Option (Fin n)) : agentsAt E.new c' v' s = agentsAt E.old c v s := by
  classical
  unfold agentsAt
  refine Multiset.map_congr (congrArg Finset.val ?_)
    (fun j _ => congrArg (Prod.mk j.val) (h j).2)
  ext j
  have e : (c' j).1 = v' ↔ (c j).1 = v := by
    rw [Fin.ext_iff, Fin.ext_iff, (h j).1, hv]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, e]

/-- In agreeing configurations with no robot on `S` the occupied in-neighbours are the same. -/
theorem incoming_agree (h : E.Agree c c') (hoff : ∀ i, (c i).1.val ∉ S) {v : Fin N}
    {v' : Fin N'} (hv : v'.val = v.val) :
    InView.incomingAgents E.new c' v' = InView.incomingAgents E.old c v := by
  classical
  unfold InView.incomingAgents
  refine map_val_congr E.hNN' (fun u' => ?_) (fun u _ u' hu => agentsAt_agree E h hu none)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨p, hp⟩, hne⟩
    obtain ⟨j, hj⟩ := occupied_of_agentsAt hne
    have hu : u'.val = (c j).1.val := by rw [← hj]; exact (h j).1
    have hp1 : p.val < ptDeg N' par' u'.val := p.isLt
    have hp2 : ptNbr N' par' u'.val p.val = v'.val := congrArg Fin.val hp
    rw [hu, E.deg_eq (c j).1.isLt (hoff j)] at hp1
    rw [hu, E.nbr_eq (c j).1.isLt (hoff j), hv] at hp2
    refine ⟨(c j).1, ⟨⟨⟨p.val, hp1⟩, Fin.ext hp2⟩, ?_⟩, hu.symm⟩
    rw [← agentsAt_agree E h hu none]
    exact hne
  · rintro ⟨u, ⟨⟨p, hp⟩, hne⟩, hu⟩
    obtain ⟨j, hj⟩ := occupied_of_agentsAt hne
    have huS : u.val ∉ S := by rw [← hj]; exact hoff j
    have hp1 : p.val < ptDeg N par u.val := p.isLt
    have hp2 : ptNbr N par u.val p.val = v.val := congrArg Fin.val hp
    rw [← E.deg_eq u.isLt huS, hu] at hp1
    rw [← E.nbr_eq u.isLt huS, hu, ← hv] at hp2
    refine ⟨⟨⟨p.val, hp1⟩, Fin.ext hp2⟩, ?_⟩
    rw [agentsAt_agree E h hu.symm none]
    exact hne

/-- In agreeing configurations with no robot on `S` every robot has the same view. -/
theorem view_agree (h : E.Agree c c') (hoff : ∀ i, (c i).1.val ∉ S) (i : Fin n) :
    InView.view E.new c' i = InView.view E.old c i := by
  have hv := (h i).1
  have hdeg : ptDeg N' par' (c' i).1.val = ptDeg N par (c i).1.val := by
    rw [hv]; exact E.deg_eq (c i).1.isLt (hoff i)
  have h1 : Assemble.DirectedAgents.view true E.new c' i = Assemble.DirectedAgents.view true E.old c i := by
    unfold Assemble.DirectedAgents.view
    simp only [↓reduceIte]
    rw [DView.mk.injEq]
    refine ⟨hdeg, rfl, (h i).2, agentsAt_agree E h hv (some i),
      finRange_map_congr hdeg _ _ fun p hp' hp => agentsAt_agree E h ?_ none⟩
    show ptNbr N' par' (c' i).1.val p = ptNbr N par (c i).1.val p
    rw [hv]; exact E.nbr_eq (c i).1.isLt (hoff i) p
  unfold InView.view
  rw [h1, incoming_agree E h hoff hv]

/-- The same command moves a robot off `S` to the same node in both trees. -/
theorem moveBy_agree {v : Fin N} {v' : Fin N'} (hv : v'.val = v.val) (hvS : v.val ∉ S)
    (o : Option ℕ) :
    (moveBy (treeDi N' par' E.hpar') v' o).val = (moveBy (treeDi N par E.hpar) v o).val := by
  cases o with
  | none => exact hv
  | some p =>
    have hdeg : ptDeg N' par' v'.val = ptDeg N par v.val := by
      rw [hv]; exact E.deg_eq v.isLt hvS
    rw [moveBy_some, moveBy_some]
    by_cases hp : p < ptDeg N par v.val
    · have hp' : p < ptDeg N' par' v'.val := hdeg ▸ hp
      refine (congrArg Fin.val (dite_eq_left hp')).trans
        (Eq.trans ?_ (congrArg Fin.val (dite_eq_left hp)).symm)
      show ptNbr N' par' v'.val p = ptNbr N par v.val p
      rw [hv]; exact E.nbr_eq v.isLt hvS p
    · have hp' : ¬ p < ptDeg N' par' v'.val := hdeg ▸ hp
      have hq : ¬ p < (treeDi N par E.hpar).deg v := hp
      have hq' : ¬ p < (treeDi N' par' E.hpar').deg v' := hp'
      rw [dite_eq_right hq, dite_eq_right hq']
      exact hv

/-- **One round is local**: agreeing configurations with no robot on `S` agree after the round. -/
theorem agree_round (alg : DInProgram) (h : E.Agree c c') (hoff : ∀ i, (c i).1.val ∉ S) :
    E.Agree (InView.round alg E.old c) (InView.round alg E.new c') := by
  intro i
  have hv := view_agree E h hoff i
  show (moveBy (treeDi N' par' E.hpar') (c' i).1 (alg.step (InView.view E.new c' i)).2).val =
      (moveBy (treeDi N par E.hpar) (c i).1 (alg.step (InView.view E.old c i)).2).val ∧
    (alg.step (InView.view E.new c' i)).1 = (alg.step (InView.view E.old c i)).1
  rw [hv]
  exact ⟨moveBy_agree E (h i).1 (hoff i) _, rfl⟩

end Locality

/-- **The runs of a program are local runs**, also when the robots read both their out-neighbours
and their occupied in-neighbours. -/
noncomputable def treeRuns (alg : DInProgram) (n : ℕ) : LocalRuns n where
  pos N par hpar hN hNn t i := (InView.run alg (treeInst n N par hpar hN hNn) t i).1
  start _ _ _ _ _ _ := rfl
  move _ _ hpar _ _ _ _ := moveBy_cases hpar _ _
  extend N N' par par' hpar hpar' hN hNN' hN'n hagree S hnew T havoid := by
    have E : Extends n N N' par par' S := ⟨hpar, hpar', hN, hNN', hN'n, hagree, hnew⟩
    have key : ∀ t ≤ T, E.Agree (InView.run alg E.old t) (InView.run alg E.new t) := by
      intro t
      induction t with
      | zero => exact fun _ _ => ⟨rfl, rfl⟩
      | succ t ih =>
        exact fun ht => agree_round E alg (ih (by omega)) (havoid t (by omega))
    exact fun t ht i => (key t ht i).1

/-! ## From exploration to dispersion -/

/-- **The hard instance** ([Italiano2022Directed] Theorem 4, p. 5): for every program and every `N`
there is a rooted instance with `k = n` and `N ≤ D²`, and a round `L ≥ D² / 12` before which the
robots are never on distinct nodes. -/
theorem hard_instance (alg : DInProgram) (N : ℕ) :
    ∃ w : DInstance, InstanceOk w ∧ w.team = w.n ∧ MobilityMatters.Graphs.Rooted w.start ∧
      N ≤ w.G.diameter ^ 2 ∧ ∃ L, w.G.diameter ^ 2 ≤ 12 * L ∧
        ∀ t, Function.Injective (fun i => (InView.run alg w t i).1) → L ≤ t := by
  obtain ⟨m, hmN⟩ : ∃ m, m = N + 3 := ⟨_, rfl⟩
  have hm : 3 ≤ m := by omega
  obtain ⟨n, hn⟩ : ∃ n, n = 4 * (m ^ 2) ^ m := ⟨_, rfl⟩
  have hn1 : 1 ≤ n := by
    have : 0 < (m ^ 2) ^ m := by positivity
    omega
  obtain ⟨par, hpar, hdep, v, hv, hmiss⟩ := game_bound (treeRuns alg n) m hm hn.ge hn1
  have hlo := height_le_diameter hpar hn1 hdep
  have hhi := diameter_le hpar hn1 hdep
  refine ⟨treeInst n n par hpar hn1 le_rfl,
    ⟨treeDi_strong hpar hn1, le_rfl, fun a b hab => Fin.ext hab, fun i => ?_⟩, rfl,
    fun _ _ => rfl, ?_, m * (m - 1) / 2, ?_, fun t ht => ?_⟩
  · have : i.val < n := i.isLt
    show i.val < n + n ^ 2
    omega
  · show N ≤ (treeDi n par hpar).diameter ^ 2
    have := Nat.le_self_pow (n := 2) (by norm_num) (treeDi n par hpar).diameter
    omega
  · exact (Nat.pow_le_pow_left hhi 2).trans (Shared.TwoMulSqLe.two_mul_sq_le m hm)
  · by_contra hlt
    let f : Fin n → Fin n := fun i => (InView.run alg (treeInst n n par hpar hn1 le_rfl) t i).1
    have hf : Function.Injective f := ht
    obtain ⟨i, hi⟩ := (Finite.injective_iff_surjective.1 hf) ⟨v, hv⟩
    exact hmiss t (by omega) i (congrArg Fin.val hi)

/-! ## The rows -/

/-- A program of the outgoing-view engine as a program that also could read the in-neighbours: it
ignores them, and without 1-hop communication (`hop = false`) it ignores the out-neighbours too. -/
def toInView (hop : Bool) (alg : DProgram) : DInProgram where
  init := alg.init
  step v := alg.step (if hop then v.toDView else { v.toDView with hop := [] })

/-- `toInView` has the run of the program. -/
theorem run_toInView (hop : Bool) (alg : DProgram) (w : DInstance) (t : ℕ) :
    InView.run (toInView hop alg) w t = Assemble.DirectedAgents.run hop alg w t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    show InView.round (toInView hop alg) w (InView.run (toInView hop alg) w t) =
      Assemble.DirectedAgents.round hop alg w (Assemble.DirectedAgents.run hop alg w t)
    rw [ih]
    cases hop <;> rfl

/-- A round before which the in-view reading of a program is never on distinct nodes bounds the
dispersed rounds of the program from below. -/
theorem dispersed_ge {hop : Bool} {alg : DProgram} {w : DInstance} {L : ℕ}
    (h : ∀ t, Function.Injective (fun i => (InView.run (toInView hop alg) w t i).1) → L ≤ t) :
    ∀ t, DispersedAt hop alg w t → L ≤ t := fun t ht =>
  h t (by simpa only [run_toInView] using ht.1)

/-- **`Ω(D²)` over the directed engine**, on the rooted instances with `k = n`, for either
communication model. -/
theorem needsOmega_directed (axes : Assemble.GraphAgents.GraphAgentAxes)
    (goal : Assemble.GraphAgents.GraphAgentGoal)
    (comm : Assemble.GraphAgents.Assumptions.Model.Communication.Meaning) :
    NeedsOmegaTimeT (composeDirected axes goal comm)
      (fun w => (composeDirected axes goal comm).diameter w ^ 2)
      (fun w => (composeDirected axes goal comm).team w = (composeDirected axes goal comm).size w ∧
        MobilityMatters.Graphs.Rooted (DInstance.start w)) := by
  intro alg _
  refine ⟨12, by norm_num, fun N => ?_⟩
  obtain ⟨w, hok, hk, hroot, hN, L, hL, hlate⟩ := hard_instance (toInView comm.hHop alg) N
  refine ⟨w, hok, ⟨hk, hroot⟩, hN, ?_⟩
  by_cases hb : ∃ T, DTimeBound comm.hHop alg w T
  · right
    have h := dTime_ge hb (t₀ := L) (dispersed_ge hlate)
    show w.G.diameter ^ 2 ≤ 12 * dTime comm.hHop alg w + 12
    omega
  · exact Or.inl hb

/-- **`Ω(D²)` with incoming 1-hop visibility**, the symmetric 1-hop model of the source, on the
rooted instances with `k = n`. -/
theorem needsOmega_inView (axes : Assemble.GraphAgents.GraphAgentAxes)
    (goal : Assemble.GraphAgents.GraphAgentGoal) :
    NeedsOmegaTimeT (composeDirectedInView axes goal
        Assemble.GraphAgents.Assumptions.Model.Communication.HHop.meaning)
      (fun w : DInstance => w.G.diameter ^ 2)
      (fun w : DInstance => w.team = w.n ∧ MobilityMatters.Graphs.Rooted w.start) := by
  classical
  intro alg _
  refine ⟨12, by norm_num, fun N => ?_⟩
  obtain ⟨w, hok, hk, hroot, hN, L, hL, hlate⟩ := hard_instance alg N
  refine ⟨w, hok, ⟨hk, hroot⟩, hN, ?_⟩
  by_cases hb : ∃ T, InView.DTimeBound alg w T
  · right
    have h : L ≤ InView.dTime alg w := by
      unfold InView.dTime
      rw [dite_eq_left hb]
      obtain ⟨t, ht, hd⟩ := Nat.find_spec hb
      exact (hlate t hd.1).trans ht
    show w.G.diameter ^ 2 ≤ 12 * InView.dTime alg w + 12
    omega
  · exact Or.inl hb

/-- **Row `lb_directed_1`** ([Italiano2022Directed] Theorem 4, p. 5), local communication: time
`Ω(D²)` on the rooted instances with `k = n`. -/
theorem obligation_lb_Italiano2022Directed_directed_1_at_model :
    Claims.dispersion.obligation_lb_Italiano2022Directed_directed_1_at_model :=
  needsOmega_directed axes_directed familyGoal parts_directed.communication

/-- **Row `lb_directed_hop_1`** ([Italiano2022Directed] Theorem 4, p. 5), 1-hop communication: time
`Ω(D²)` on the rooted instances with `k = n`. -/
theorem obligation_lb_Italiano2022Directed_directed_hop_1_at_model :
    Claims.dispersion.obligation_lb_Italiano2022Directed_directed_hop_1_at_model :=
  needsOmega_directed axes_directed_hop familyGoal parts_directed_hop.communication

/-! ## Non-vacuity -/

/-- The program whose robots never move; the classes do not depend on the program. -/
def stayProgram : DProgram where
  init := 0
  step v := (v.own, none)

/-- The class of the row `lb_directed_1` has an admitted instance. -/
theorem obligation_lb_Italiano2022Directed_directed_1_at_model_inhabited :
    Claims.dispersion.obligation_lb_Italiano2022Directed_directed_1_at_model_inhabited :=
  let ⟨w, hok, _, hroot, _⟩ := hard_instance (toInView false stayProgram) 0
  ⟨stayProgram, w, hok, hroot⟩

/-- The class of the row `lb_directed_hop_1` has an admitted instance. -/
theorem obligation_lb_Italiano2022Directed_directed_hop_1_at_model_inhabited :
    Claims.dispersion.obligation_lb_Italiano2022Directed_directed_hop_1_at_model_inhabited :=
  let ⟨w, hok, _, hroot, _⟩ := hard_instance (toInView true stayProgram) 0
  ⟨stayProgram, w, hok, hroot⟩

end MobilityMatters.Survey.Dispersion.Rows.DirectedDiameterSquared

#print axioms MobilityMatters.Survey.Dispersion.Rows.DirectedDiameterSquared.obligation_lb_Italiano2022Directed_directed_1_at_model
#print axioms MobilityMatters.Survey.Dispersion.Rows.DirectedDiameterSquared.obligation_lb_Italiano2022Directed_directed_hop_1_at_model
#print axioms MobilityMatters.Survey.Dispersion.Rows.DirectedDiameterSquared.needsOmega_inView
