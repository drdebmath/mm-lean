module

public import MobilityMatters.Survey.CentralisedTransformations.SlidingParallel.Schedule

@[expose] public section

/-!
# Centralised transformations, variant `sliding`, parallel time: good runs and skylines

Hub task #1752 split (bookkeeping), proved in hub task #1763. A **good run** (`GoodRun n x T F G`) of `n` modules is a
schedule `x k t` (cell of module `k < n` at time `t`, Schedule.lean) that starts in the shape `F`,
ends in the shape `G` after `T` steps, keeps the modules in distinct cells at every time `t ≤ T`
and makes a good step (`GoodStep`, Schedule.lean) at every time `t < T`. A **skyline**
(`Skyline G`) is a shape made of `W ≥ 1` consecutive columns `x₀ ≤ c < x₀ + W`, each a vertical
segment of `h c ≥ 1` cells resting on the common base row `b`. `goodRun_append`: good runs compose
(the second run is relabelled so that its modules start where the first run's modules end).

| Source | Lean name | Status |
|---|---|---|
| bookkeeping for [Michail2019Transformation] Thm 19 p. 32 (concatenation of pipelined schedules) | `goodRun_append` | PROVED |
| helper: shapes are invariant under relabelling by a bijection of the modules | `shapeAt_relabel` | PROVED |
| helper: good steps are invariant under relabelling and time shift | `goodStep_relabel` | PROVED |

Proof: the cells of the first run at `T₁` form `G = shapeAt n x₂ 0`, so each module `i < n` gets the
module `σ i < n` of the second run starting at its cell; `σ` is injective (distinct cells at `T₁`)
and onto `{k | k < n}` (distinct cells of the second run at `0`). The composed run is `x₁ i t` for
`t ≤ T₁` and `x₂ (σ i) (t - T₁)` after. Axioms: propext, Classical.choice, Quot.sound.
-/

namespace MobilityMatters.Survey.CentralisedTransformations.SlidingParallel

open MobilityMatters.Assemble.Matter.Centralised.Parallel

/-- A **good run** of `n` modules from the shape `F` to the shape `G` in `T` steps. -/
def GoodRun (n : ℕ) (x : ℕ → ℕ → Cell) (T : ℕ) (F G : Set Cell) : Prop :=
  shapeAt n x 0 = F ∧ shapeAt n x T = G ∧
    (∀ t ≤ T, ∀ i < n, ∀ j < n, x i t = x j t → i = j) ∧ ∀ t < T, GoodStep n x t

/-- A **skyline**: `W ≥ 1` consecutive columns, column `c` the `h c ≥ 1` cells `b ≤ y < b + h c`. -/
def Skyline (G : Set Cell) : Prop :=
  ∃ (b x₀ : ℤ) (W : ℕ) (h : ℤ → ℕ), 0 < W ∧ (∀ c : ℤ, x₀ ≤ c → c < x₀ + W → 0 < h c) ∧
    G = {p : Cell | x₀ ≤ p.1 ∧ p.1 < x₀ + W ∧ b ≤ p.2 ∧ p.2 < b + h p.1}

/-- The shape is unchanged by a relabelling of the modules onto `{k | k < n}`. -/
theorem shapeAt_relabel {n : ℕ} (x x' : ℕ → ℕ → Cell) (t t' : ℕ) (τ : ℕ → ℕ)
    (hlt : ∀ k < n, τ k < n) (hsurj : ∀ m < n, ∃ k < n, τ k = m)
    (h0 : ∀ k < n, x k t = x' (τ k) t') : shapeAt n x t = shapeAt n x' t' := by
  ext c
  constructor
  · rintro ⟨k, hk, rfl⟩
    exact ⟨τ k, hlt k hk, (h0 k hk).symm⟩
  · rintro ⟨m, hm, rfl⟩
    obtain ⟨k, hk, rfl⟩ := hsurj m hm
    exact ⟨k, hk, h0 k hk⟩

/-- A good step stays good under a relabelling of the modules (a bijection of `{k | k < n}`) and a
shift of time. -/
theorem goodStep_relabel {n : ℕ} (x x' : ℕ → ℕ → Cell) (t t' : ℕ) (τ : ℕ → ℕ)
    (hlt : ∀ k < n, τ k < n) (hinj : ∀ i < n, ∀ j < n, τ i = τ j → i = j)
    (hsurj : ∀ m < n, ∃ k < n, τ k = m)
    (h0 : ∀ k < n, x k t = x' (τ k) t') (h1 : ∀ k < n, x k (t + 1) = x' (τ k) (t' + 1))
    (h : GoodStep n x' t') : GoodStep n x t := by
  have hst : staticAt n x t = staticAt n x' t' := by
    ext c
    constructor
    · rintro ⟨k, ⟨hk, hs⟩, rfl⟩
      exact ⟨τ k, ⟨hlt k hk, (h1 k hk).symm.trans (hs.trans (h0 k hk))⟩, (h0 k hk).symm⟩
    · rintro ⟨m, ⟨hm, hs⟩, rfl⟩
      obtain ⟨k, hk, rfl⟩ := hsurj m hm
      exact ⟨k, ⟨hk, (h1 k hk).trans (hs.trans (h0 k hk).symm)⟩, h0 k hk⟩
  obtain ⟨hd, hmv, hdisj, hconn⟩ := h
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i hi j hj hij
    rw [h0 i hi, h0 j hj] at hij
    exact hinj i hi j hj (hd _ (hlt i hi) _ (hlt j hj) hij)
  · intro k hk hmk
    rw [h0 k hk, h1 k hk] at hmk
    rw [hst, h0 k hk, h1 k hk]
    exact hmv _ (hlt k hk) hmk
  · intro i hi j hj hij hmi hmj
    rw [h0 i hi, h1 i hi] at hmi
    rw [h0 j hj, h1 j hj] at hmj
    rw [hst, h0 i hi, h1 i hi, h0 j hj, h1 j hj]
    exact hdisj _ (hlt i hi) _ (hlt j hj) (fun e => hij (hinj i hi j hj e)) hmi hmj
  · rw [hst]
    exact hconn

/-- **Good runs compose**: a good run from `F` to `G` followed by a good run from `G` to `H` (same
number of modules) gives a good run from `F` to `H` whose length is the sum of the lengths. -/
theorem goodRun_append {n : ℕ} {x₁ x₂ : ℕ → ℕ → Cell} {T₁ T₂ : ℕ} {F G H : Set Cell}
    (h₁ : GoodRun n x₁ T₁ F G) (h₂ : GoodRun n x₂ T₂ G H) :
    ∃ x : ℕ → ℕ → Cell, GoodRun n x (T₁ + T₂) F H := by
  obtain ⟨hF, hG, hd₁, hs₁⟩ := h₁
  obtain ⟨hG₂, hH, hd₂, hs₂⟩ := h₂
  -- the relabelling `σ`: module `i` of the first run continues as module `σ i` of the second
  have hex : ∀ i, ∃ m, i < n → m < n ∧ x₂ m 0 = x₁ i T₁ := by
    intro i
    by_cases hi : i < n
    · have hmem : x₁ i T₁ ∈ shapeAt n x₂ 0 := by
        rw [hG₂, ← hG]
        exact ⟨i, hi, rfl⟩
      obtain ⟨m, hm, hmx⟩ := hmem
      exact ⟨m, fun _ => ⟨hm, hmx⟩⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose σ hσ using hex
  have hσlt : ∀ i < n, σ i < n := fun i hi => (hσ i hi).1
  have hσeq : ∀ i < n, x₂ (σ i) 0 = x₁ i T₁ := fun i hi => (hσ i hi).2
  have hσinj : ∀ i < n, ∀ j < n, σ i = σ j → i = j := by
    intro i hi j hj h
    apply hd₁ T₁ le_rfl i hi j hj
    rw [← hσeq i hi, ← hσeq j hj, h]
  have hσsurj : ∀ m < n, ∃ k < n, σ k = m := by
    intro m hm
    have hmem : x₂ m 0 ∈ shapeAt n x₁ T₁ := by
      rw [hG, ← hG₂]
      exact ⟨m, hm, rfl⟩
    obtain ⟨k, hk, hkx⟩ := hmem
    refine ⟨k, hk, hd₂ 0 (Nat.zero_le _) _ (hσlt k hk) _ hm ?_⟩
    rw [hσeq k hk]
    exact hkx
  -- the composed run
  obtain ⟨x, hx⟩ : ∃ x : ℕ → ℕ → Cell,
      ∀ i t, x i t = if t ≤ T₁ then x₁ i t else x₂ (σ i) (t - T₁) :=
    ⟨fun i t => if t ≤ T₁ then x₁ i t else x₂ (σ i) (t - T₁), fun _ _ => rfl⟩
  have hxa : ∀ i t, t ≤ T₁ → x i t = x₁ i t := by
    intro i t ht
    rw [hx]
    simp [ht]
  have hxb : ∀ i t, i < n → T₁ ≤ t → x i t = x₂ (σ i) (t - T₁) := by
    intro i t hi ht
    by_cases h : t ≤ T₁
    · have e : t = T₁ := le_antisymm h ht
      rw [hxa i t h, e, Nat.sub_self, hσeq i hi]
    · rw [hx]
      simp [h]
  refine ⟨x, ?_, ?_, ?_, ?_⟩
  · rw [← hF]
    exact shapeAt_relabel x x₁ 0 0 id (fun k hk => hk) (fun m hm => ⟨m, hm, rfl⟩)
      (fun k _ => hxa k 0 (Nat.zero_le _))
  · rw [← hH]
    refine shapeAt_relabel x x₂ (T₁ + T₂) T₂ σ hσlt hσsurj (fun k hk => ?_)
    rw [hxb k _ hk (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
  · intro t ht i hi j hj hij
    by_cases h : t ≤ T₁
    · rw [hxa i t h, hxa j t h] at hij
      exact hd₁ t h i hi j hj hij
    · have h' : T₁ ≤ t := by omega
      rw [hxb i t hi h', hxb j t hj h'] at hij
      exact hσinj i hi j hj (hd₂ (t - T₁) (by omega) _ (hσlt i hi) _ (hσlt j hj) hij)
  · intro t ht
    by_cases h : t < T₁
    · exact goodStep_relabel x x₁ t t id (fun k hk => hk) (fun i _ j _ e => e)
        (fun m hm => ⟨m, hm, rfl⟩) (fun k _ => hxa k t h.le)
        (fun k _ => hxa k (t + 1) (by omega)) (hs₁ t h)
    · have h' : T₁ ≤ t := by omega
      have e1 : t + 1 - T₁ = (t - T₁) + 1 := by omega
      refine goodStep_relabel x x₂ t (t - T₁) σ hσlt hσinj hσsurj
        (fun k hk => hxb k t hk h') (fun k hk => ?_) (hs₂ (t - T₁) (by omega))
      rw [hxb k (t + 1) hk (by omega), e1]

end MobilityMatters.Survey.CentralisedTransformations.SlidingParallel
