module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverSixRule
public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverAperiodicFinite

@[expose] public section

/-!
# Uniform circle formation in ASYNC, n = 6 companion completions: the edges of the six points

Source: [Flocchini2017Uniform] (arXiv version), Lemma 5.2.30 pp. 53-54 (the movers are companions
on one marked edge of a supporting hexagon; the other four points fill the other two marked edges,
two on each). Subtask of #1203 (`sixFamily_ratio`, pairing step).

| Source | Lean name | Status |
| --- | --- | --- |
| Lemma 5.2.30: movers on one marked edge, still points two by two on the other two | `sixPair_edges` | PROVED |

Proof. `T = S.image g` with `g` injective on `S`, so `|T| = 6`, and the still points `S \ M`
(four of them) lie in `T`. The movers' images lie on the marked edge `2j' + p`, which is the edge
`2k + p` with `k = j' % 3` (`supUnique_edge_mod`). A point on two marked edges `2a + p`, `2b + p`
of a hexagon has `a ≡ b (mod 3)` (`sixPair_idx`, from `supUnique_idx`). Hence the two points of
each other marked edge `2i + p`, `2j + p` (`EdgePair`) are still points, the two edges share no
point, and `2 + 2 = 4 = |S \ M|` gives `S \ M` as their union. Axioms: propext,
Classical.choice, Quot.sound.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

noncomputable section

/-- On six points, a point on the marked edges `2a + p` and `2b + p` has `a ≡ b (mod 3)`. -/
theorem sixPair_idx {T : Finset P} (hT6 : T.card = 6) {o : P} {ρ φ : ℝ} {p a b : ℕ}
    (hρ : 0 < ρ) {q : P} (ha : q ∈ supEdge o ρ φ T.card (2 * a + p))
    (hb : q ∈ supEdge o ρ φ T.card (2 * b + p)) : a % 3 = b % 3 := by
  have h := supUnique_idx o φ (n := T.card) (by omega) (by rw [hT6]; norm_num) hρ
    (k := 2 * a + p) (l := 2 * b + p) (by omega) ha hb
  rw [hT6] at h
  omega

theorem sixPair_edges {S M T : Finset P} {a b : P} (h6 : S.card = 6) (hMS : M ⊆ S) (hab : a ≠ b)
    (hM : M = {a, b}) (hT : T ∈ sixCompanion S M) :
    ∃ (o : P) (ρ φ : ℝ) (p i j k : ℕ) (t1 t2 t3 t4 : P), IsMarkedSupporting T o ρ φ p ∧
      T.card = 6 ∧ i < 3 ∧ j < 3 ∧ k < 3 ∧ i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
      S \ M = {t1, t2, t3, t4} ∧ t1 ≠ t2 ∧ t3 ≠ t4 ∧
      t1 ∈ supEdge o ρ φ T.card (2 * i + p) ∧ t2 ∈ supEdge o ρ φ T.card (2 * i + p) ∧
      t3 ∈ supEdge o ρ φ T.card (2 * j + p) ∧ t4 ∈ supEdge o ρ φ T.card (2 * j + p) ∧
      ∀ q ∈ T \ (S \ M), q ∈ supEdge o ρ φ T.card (2 * k + p) := by
  obtain ⟨⟨-, g, hinj, hTg, hfix, -⟩, o, ρ, φ, p, j', hMk, hmov⟩ := hT
  have hT6 : T.card = 6 := by rw [hTg, Finset.card_image_of_injOn hinj, h6]
  have hρ : 0 < ρ := hMk.1
  have hM2 : M.card = 2 := by rw [hM]; exact Finset.card_pair hab
  have hSM4 : (S \ M).card = 4 := by
    have := Finset.card_sdiff_add_card_eq_card hMS
    omega
  obtain ⟨k, hk⟩ : ∃ k, k = j' % 3 := ⟨_, rfl⟩
  have hmovk : ∀ q ∈ T \ (S \ M), q ∈ supEdge o ρ φ T.card (2 * k + p) := by
    intro q hq
    have h : q ∈ supEdge o ρ φ T.card (2 * j' + p) := hmov q hq
    rwa [supUnique_edge_mod o ρ φ (n := T.card) (by omega) (k := 2 * k + p) (l := 2 * j' + p)
      (by rw [hT6]; omega)] at h
  have hF : ∀ e : ℕ, (T.filter fun w => w ∈ supEdge o ρ φ T.card (2 * e + p)).card = 2 :=
    fun e => (hMk.2.2 e).1
  have hsub : ∀ e : ℕ, e % 3 ≠ k →
      (T.filter fun w => w ∈ supEdge o ρ φ T.card (2 * e + p)) ⊆ S \ M := by
    intro e he w hw
    rw [Finset.mem_filter] at hw
    by_contra hn
    have := sixPair_idx hT6 hρ hw.2 (hmovk w (Finset.mem_sdiff.2 ⟨hw.1, hn⟩))
    omega
  have hdisj : Disjoint (T.filter fun w => w ∈ supEdge o ρ φ T.card (2 * ((k + 1) % 3) + p))
      (T.filter fun w => w ∈ supEdge o ρ φ T.card (2 * ((k + 2) % 3) + p)) := by
    refine Finset.disjoint_left.2 fun w h1 h2 => ?_
    have := sixPair_idx hT6 hρ (Finset.mem_filter.1 h1).2 (Finset.mem_filter.1 h2).2
    omega
  have hU : (T.filter fun w => w ∈ supEdge o ρ φ T.card (2 * ((k + 1) % 3) + p)) ∪
      (T.filter fun w => w ∈ supEdge o ρ φ T.card (2 * ((k + 2) % 3) + p)) = S \ M := by
    refine Finset.eq_of_subset_of_card_le
      (Finset.union_subset (hsub _ (by omega)) (hsub _ (by omega))) ?_
    rw [Finset.card_union_of_disjoint hdisj, hF, hF, hSM4]
  obtain ⟨t1, t2, h12, hFi⟩ := Finset.card_eq_two.1 (hF ((k + 1) % 3))
  obtain ⟨t3, t4, h34, hFj⟩ := Finset.card_eq_two.1 (hF ((k + 2) % 3))
  have mi : ∀ w ∈ ({t1, t2} : Finset P), w ∈ supEdge o ρ φ T.card (2 * ((k + 1) % 3) + p) :=
    fun w hw => (Finset.mem_filter.1 (hFi ▸ hw)).2
  have mj : ∀ w ∈ ({t3, t4} : Finset P), w ∈ supEdge o ρ φ T.card (2 * ((k + 2) % 3) + p) :=
    fun w hw => (Finset.mem_filter.1 (hFj ▸ hw)).2
  refine ⟨o, ρ, φ, p, (k + 1) % 3, (k + 2) % 3, k, t1, t2, t3, t4, hMk, hT6, by omega,
    by omega, by omega, by omega, by omega, by omega, ?_, h12, h34, mi t1 (by simp),
    mi t2 (by simp), mj t3 (by simp), mj t4 (by simp), hmovk⟩
  rw [← hU, hFi, hFj]
  ext w
  simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, or_assoc]

end

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
