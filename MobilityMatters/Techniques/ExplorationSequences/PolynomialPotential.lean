module

public import MobilityMatters.Techniques.ExplorationSequences.PolynomialCover
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

@[expose] public section

/-! Finite cut identities for the polynomial universal schedule. -/

namespace MobilityMatters.Survey.CollisionFreeExploration.PolynomialPotential

open scoped BigOperators

/-- In an involutive transition, the potential differences on edges with both
endpoints in a finite set cancel. -/
theorem internal_cut_sum_eq_zero {V : Type*} [DecidableEq V]
    (s : Finset V) (step : V → V) (hstep : Function.Involutive step)
    (f : V → ℚ) :
    (∑ x ∈ s, if step x ∈ s then f x - f (step x) else 0) = 0 := by
  classical
  apply Finset.sum_involution (fun x _ => if step x ∈ s then step x else x)
  · intro x hx
    by_cases h : step x ∈ s
    · simp [h, hx, hstep x]
    · simp [h]
  · intro x hx hn
    by_cases h : step x ∈ s
    · simp only [h, ↓reduceIte]
      intro he
      apply hn
      simp [he]
    · simp [h] at hn
  · intro x hx
    split_ifs <;> assumption
  · intro x hx
    by_cases h : step x ∈ s
    · simp [h, hx, hstep x]
    · simp [h]

/-- The sum of the discrete Laplacian over a set is its outgoing cut flux. -/
theorem cut_flux_eq {V A : Type*} [DecidableEq V] [Fintype A]
    (s : Finset V) (step : A → V → V)
    (hstep : ∀ c, Function.Involutive (step c)) (f : V → ℚ) :
    (∑ x ∈ s, ∑ c, (f x - f (step c x))) =
      ∑ c, ∑ x ∈ s, if step c x ∈ s then 0 else f x - f (step c x) := by
  classical
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro c _
  have hz := internal_cut_sum_eq_zero s (step c) (hstep c) f
  calc
    (∑ x ∈ s, (f x - f (step c x))) =
        (∑ x ∈ s, ((if step c x ∈ s then f x - f (step c x) else 0) +
          (if step c x ∈ s then 0 else f x - f (step c x)))) := by
            apply Finset.sum_congr rfl
            intro x _
            split_ifs <;> simp
    _ = _ := by rw [Finset.sum_add_distrib, hz, zero_add]

/-- One outgoing edge is bounded by the sum of the Laplacian on an upper set. -/
theorem cut_edge_le {V A : Type*} [DecidableEq V] [Fintype A]
    (s : Finset V) (step : A → V → V)
    (hstep : ∀ c, Function.Involutive (step c)) (f : V → ℚ) (D : ℚ)
    (hupper : ∀ x ∈ s, ∀ c, step c x ∉ s → f (step c x) ≤ f x)
    (hlap : ∀ x ∈ s, (∑ c, (f x - f (step c x))) ≤ D)
    (x : V) (hx : x ∈ s) (c : A) (hout : step c x ∉ s) :
    f x - f (step c x) ≤ D * s.card := by
  classical
  have hn : ∀ c y, y ∈ s → 0 ≤ (if step c y ∈ s then 0 else f y - f (step c y)) := by
    intro c y hy
    split_ifs with h
    · exact le_rfl
    · exact sub_nonneg.mpr (hupper y hy c h)
  have hone : f x - f (step c x) ≤
      ∑ y ∈ s, if step c y ∈ s then 0 else f y - f (step c y) := by
    have := Finset.single_le_sum (fun y hy => hn c y hy) hx
    simpa [hout] using this
  have hall : (∑ y ∈ s, if step c y ∈ s then 0 else f y - f (step c y)) ≤
      ∑ c, ∑ y ∈ s, if step c y ∈ s then 0 else f y - f (step c y) := by
    apply Finset.single_le_sum (s := Finset.univ) _ (Finset.mem_univ c)
    intro c _
    exact Finset.sum_nonneg (fun y hy => hn c y hy)
  calc
    f x - f (step c x) ≤ _ := hone.trans hall
    _ = ∑ x ∈ s, ∑ c, (f x - f (step c x)) := (cut_flux_eq s step hstep f).symm
    _ ≤ ∑ _ ∈ s, D := Finset.sum_le_sum hlap
    _ = D * s.card := by simp [mul_comm]

/-- Reachability by a sequence of one-step transitions: `a` reaches `x` when there is
a reflexive-transitive chain of controls `c` with `step c u = v`. The graph
`stepGraph` is the simple-graph analogue used for walk-based potential bounds. -/
def stepReach {V A : Type*} (step : A → V → V) (a x : V) : Prop :=
  Relation.ReflTransGen (fun u v => ∃ c, step c u = v) a x

/-- Every transition in the target's component changes the potential by at most
the Laplacian bound times the number of vertices other than the target. -/
theorem component_edge_le {V A : Type*} [Fintype V] [DecidableEq V] [Fintype A]
    (step : A → V → V) (hstep : ∀ c, Function.Involutive (step c))
    (f : V → ℚ) (a : V) (D : ℚ) (hD : 0 ≤ D)
    (hf : ∀ x, 0 ≤ f x) (ha : f a = 0)
    (hlap : ∀ x, stepReach step a x → x ≠ a →
      (∑ c, (f x - f (step c x))) ≤ D)
    (x : V) (hx : stepReach step a x) (c : A) :
    f x - f (step c x) ≤ D * (Fintype.card V - 1 : ℕ) := by
  classical
  by_cases h : f x ≤ f (step c x)
  · have : 0 ≤ D * (Fintype.card V - 1 : ℕ) := mul_nonneg hD (Nat.cast_nonneg _)
    linarith
  · have hlt : f (step c x) < f x := lt_of_not_ge h
    let s : Finset V := Finset.univ.filter fun z => stepReach step a z ∧ f x ≤ f z
    have hs : ∀ z, z ∈ s ↔ stepReach step a z ∧ f x ≤ f z := by simp [s]
    have hxs : x ∈ s := (hs x).mpr ⟨hx, le_rfl⟩
    have hout : step c x ∉ s := by
      intro hz
      exact (not_le_of_gt hlt) ((hs _).mp hz).2
    have haout : a ∉ s := by
      intro hz
      have := ((hs a).mp hz).2
      rw [ha] at this
      linarith [hf (step c x)]
    have hcard : s.card ≤ Fintype.card V - 1 := by
      have hsub : s ⊆ Finset.univ.erase a := by
        intro z hz
        simp only [Finset.mem_erase, Finset.mem_univ, and_true]
        intro he
        subst z
        exact haout hz
      simpa using Finset.card_le_card hsub
    have hu : ∀ z ∈ s, ∀ k, step k z ∉ s → f (step k z) ≤ f z := by
      intro z hz k hk
      have hz' := (hs z).mp hz
      have hr : stepReach step a (step k z) := hz'.1.tail ⟨k, rfl⟩
      have hn : ¬ f x ≤ f (step k z) := by
        intro hf'
        exact hk ((hs _).mpr ⟨hr, hf'⟩)
      exact (lt_of_not_ge hn).le.trans hz'.2
    have hl : ∀ z ∈ s, (∑ k, (f z - f (step k z))) ≤ D := by
      intro z hz
      apply hlap z ((hs z).mp hz).1
      intro he
      subst z
      exact haout hz
    calc
      f x - f (step c x) ≤ D * s.card := cut_edge_le s step hstep f D hu hl x hxs c hout
      _ ≤ D * (Fintype.card V - 1 : ℕ) := mul_le_mul_of_nonneg_left (by exact_mod_cast hcard) hD

/-- The simple graph of one-step transitions: `u` is adjacent to `v` when `u ≠ v`
and some control `c` sends one of them to the other (`step c u = v` or `step c v = u`;
`SimpleGraph.fromRel` symmetrises the relation). Built from the transition relation
as a graph, so edges record one-step transitions, used for walk-based potential bounds. -/
def stepGraph {V A : Type*} (step : A → V → V) : SimpleGraph V :=
  SimpleGraph.fromRel (fun u v => ∃ c, step c u = v)

/-- Under involutivity, an edge of `stepGraph step` gives a one-step transition in
the forward direction: if `u` is adjacent to `v` (so `u ≠ v`), some control `c` sends `u`
to `v`. Because `fromRel` symmetrises the relation, the edge may come from `step c v = u`;
involutivity (`step c (step c v) = v`) is used exactly to flip that reverse case into
`step c u = v`. This is the direction that lets downstream proofs turn a graph edge
into a concrete step `c`. -/
theorem stepGraph_adj {V A : Type*} (step : A → V → V)
    (hstep : ∀ c, Function.Involutive (step c)) {u v : V}
    (h : (stepGraph step).Adj u v) : ∃ c, step c u = v := by
  rcases (SimpleGraph.fromRel_adj _ _ _).mp h with ⟨_, h | h⟩
  · exact h
  · obtain ⟨c, hc⟩ := h
    exact ⟨c, by rw [← hc, hstep c]⟩

/-- Reachability by a sequence of one-step transitions is graph reachability: if `a`
reaches `x` through a sequence of controls, then `x` is reachable from `a` in
`stepGraph step` (`(stepGraph step).Reachable a x`). No involutivity hypothesis is
needed. Self-loops (`step c u = u`) contribute no graph edge and are dropped (the proof
handles them in the `u = v` branch); reachability is symmetric, so the direction
stated here is harmless but matches the statement. This is the bridge used to turn
`stepReach` hypotheses into `Walk`s/`Path`s for the potential bounds (`potential_le`),
where a graph path supplies a bounded-length sequence of one-step transitions. -/
theorem stepGraph_reachable {V A : Type*} (step : A → V → V) {a x : V}
    (h : stepReach step a x) : (stepGraph step).Reachable a x := by
  rw [SimpleGraph.reachable_iff_reflTransGen]
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail u v hreach hedge ih =>
    obtain ⟨c, hc⟩ := hedge
    by_cases huv : u = v
    · simpa [← huv] using ih
    · exact ih.tail ((SimpleGraph.fromRel_adj _ _ _).mpr ⟨huv, Or.inl ⟨c, hc⟩⟩)

/-- Finite potential bound for a component of involutive transitions. -/
theorem potential_le {V A : Type*} [Fintype V] [DecidableEq V] [Fintype A]
    (step : A → V → V) (hstep : ∀ c, Function.Involutive (step c))
    (f : V → ℚ) (a : V) (D : ℚ) (hD : 0 ≤ D)
    (hf : ∀ x, 0 ≤ f x) (ha : f a = 0)
    (hlap : ∀ x, stepReach step a x → x ≠ a →
      (∑ c, (f x - f (step c x))) ≤ D)
    (x : V) (hx : stepReach step a x) :
    f x ≤ D * (Fintype.card V - 1 : ℕ) ^ 2 := by
  classical
  let E : ℚ := D * (Fintype.card V - 1 : ℕ)
  have hE : 0 ≤ E := mul_nonneg hD (Nat.cast_nonneg _)
  have hw : ∀ {u v : V} (p : (stepGraph step).Walk u v), stepReach step a u →
      f v ≤ f u + p.length * E := by
    intro u v p
    induction p with
    | nil => intro _; simp
    | @cons u v w huv p ih =>
      intro hu
      obtain ⟨c, hc⟩ := stepGraph_adj step hstep huv
      have hv : stepReach step a v := hu.tail ⟨c, hc⟩
      have hedge := component_edge_le step hstep f a D hD hf ha hlap v hv c
      rw [← hc, hstep c] at hedge
      rw [hc] at hedge
      change f v - f u ≤ E at hedge
      have hp := ih hv
      simp only [SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one]
      nlinarith
  obtain ⟨p⟩ := stepGraph_reachable step hx
  let q := p.toPath
  have hlen : q.val.length ≤ Fintype.card V - 1 := by
    have h := q.property.length_lt
    omega
  have hq := hw q.val Relation.ReflTransGen.refl
  rw [ha, zero_add] at hq
  have hq' : (q.val.length : ℚ) * E ≤ (Fintype.card V - 1 : ℕ) * E :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hlen) hE
  dsimp [E] at hq hq'
  nlinarith

end MobilityMatters.Survey.CollisionFreeExploration.PolynomialPotential
