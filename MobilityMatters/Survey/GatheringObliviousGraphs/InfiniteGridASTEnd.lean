module

public import MobilityMatters.Survey.GatheringObliviousGraphs.InfiniteGridASTRun

@[expose] public section

/-!
# Infinite grid, round robin: the final epoch of `A_ST`

Source: [Cicerone2025Gathering] Task 4 p.21 and the proof of Theorem 5 pp.22-23: from the nice star
(a `(2×2)`-configuration with two non-adjacent occupied corners) the first active robot moves to a
centre, the robots on the two ends follow, and the robots finish gathering within one epoch.
Subtask of #1155 (`grid_AST_claim`).

The argument (the two-block property, as `HypercubeAH.gathers_of_P2`): if the star is seen in round
`t₀`, the centre `c` is empty at `t₀`, so in every round `t` of `(t₀, t₀ + k]` the robots on `c` are
exactly the robots active in `[t₀, t)`, and every other robot is still on its end; an end robot
sees an `L` (three corners of a unit square, centre `c`) or two adjacent nodes, and moves to `c`.

Helpers: `mem_occupied`; `rrAct_inj_window`, `rrAct_cover'` (copied from `HypercubeAHRun`, not
imported); `stays_forever` (one occupied node stays one node); `lands_centre` (an end robot of
the star's remnants lands on the centre).

| Source | Lean name | Status |
| --- | --- | --- |
| Task 4 p.21, proof p.22-23 | `endgame` | PROVED (for every target relation with `EndRules`) |
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.InfiniteGridASTEnd

open MobilityMatters.Formalization
open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs.InfiniteGridASTRun

/-- Two nodes are **opposite corners** of a unit square. -/
def DiagAdj (a b : ℤ × ℤ) : Prop := (a.1 - b.1).natAbs = 1 ∧ (a.2 - b.2).natAbs = 1

/-- The **endgame rules** of a target relation ([Cicerone2025Gathering] Task 4 p.21): on one
node, stay; on two adjacent nodes, move to the other one; on three corners of a unit square
(centre `c`, ends `a`, `b`), an end moves to the centre; on two opposite corners of a unit square
(the nice star), move to one of the two other corners. -/
structure EndRules (T : Targets) : Prop where
  single : ∀ x, T {x} x ⊆ {x}
  pair : ∀ x y, gridGraph.Adj x y → T {x, y} x ⊆ {y}
  ell : ∀ a c b, gridGraph.Adj a c → gridGraph.Adj c b → DiagAdj a b → T {a, c, b} a ⊆ {c}
  star : ∀ a b, DiagAdj a b → T {a, b} a ⊆ {x | gridGraph.Adj a x ∧ gridGraph.Adj x b}

theorem mem_occupied {k : ℕ} {s : Fin k → ℤ × ℤ} {z : ℤ × ℤ} :
    z ∈ occupied s ↔ ∃ j, s j = z := by
  simp [occupied]

/-- Round robin: no robot is active twice in a window of `k` rounds. -/
theorem rrAct_inj_window {k : ℕ} (σ : Equiv.Perm (Fin k)) (hk : 0 < k) {s t t' : ℕ} (ht : s ≤ t)
    (ht' : t < s + k) (hu : s ≤ t') (hu' : t' < s + k) (h : rrAct σ hk t = rrAct σ hk t') :
    t = t' := by
  have hm : t % k = t' % k := Fin.mk.inj_iff.1 (σ.injective h)
  rcases le_total t t' with hle | hle
  · have h0 : (t' - t) % k = 0 := Nat.sub_mod_eq_zero_of_mod_eq hm.symm
    rw [Nat.mod_eq_of_lt (by omega)] at h0
    omega
  · have h0 : (t - t') % k = 0 := Nat.sub_mod_eq_zero_of_mod_eq hm
    rw [Nat.mod_eq_of_lt (by omega)] at h0
    omega

/-- Every robot is active in every window of `k` rounds. -/
theorem rrAct_cover' {k : ℕ} (σ : Equiv.Perm (Fin k)) (hk : 0 < k) (s : ℕ) (r : Fin k) :
    ∃ t, s ≤ t ∧ t < s + k ∧ rrAct σ hk t = r := by
  let f : Fin k → Fin k := fun i => rrAct σ hk (s + i)
  have hf : Function.Injective f := fun i j hij => by
    have := rrAct_inj_window σ hk (s := s) (t := s + i) (t' := s + j) (by omega)
      (by have := i.isLt; omega) (by omega) (by have := j.isLt; omega) hij
    exact Fin.ext (by omega)
  obtain ⟨i, hi⟩ := Finite.surjective_of_injective hf r
  exact ⟨s + i, by omega, by have := i.isLt; omega, hi⟩

/-- Robots on one node stay there. -/
theorem stays_forever (T : Targets) (hE : EndRules T) {k : ℕ} (act : ℕ → Fin k)
    (pos : ℕ → Fin k → ℤ × ℤ) (hrun : IsTRun T pos act) (t : ℕ) (x : ℤ × ℤ)
    (hx : ∀ j, pos t j = x) : ∀ n j, pos (t + n) j = x := by
  intro n
  induction n with
  | zero => exact hx
  | succ n ih =>
    have hocc : occupied (pos (t + n)) = {x} := by
      apply Finset.eq_singleton_iff_unique_mem.2
      refine ⟨mem_occupied.2 ⟨act (t + n), ih _⟩, fun z hz => ?_⟩
      obtain ⟨j, rfl⟩ := mem_occupied.1 hz
      exact ih j
    intro j
    show pos (t + n + 1) j = x
    by_cases hj : j = act (t + n)
    · subst hj
      have h1 := hrun.lands (t + n)
      rw [hocc, ih (act (t + n))] at h1
      exact Set.mem_singleton_iff.1 (hE.single x h1)
    · rw [hrun.stays _ _ hj]
      exact ih j

/-- An end robot of the star's remnants (occupied nodes among the ends `a`, `b` and the centre
`c`, with `c` occupied) has the centre as its only target. -/
theorem lands_centre (T : Targets) (hE : EndRules T) {a b c p : ℤ × ℤ} (hab : DiagAdj a b)
    (hac : gridGraph.Adj a c) (hcb : gridGraph.Adj c b) {S : Finset (ℤ × ℤ)}
    (hS : ∀ z ∈ S, z = a ∨ z = b ∨ z = c) (hc : c ∈ S) (hpS : p ∈ S) (hp : p = a ∨ p = b) :
    T S p ⊆ {c} := by
  have hba : DiagAdj b a := by
    obtain ⟨h1, h2⟩ := hab
    exact ⟨by omega, by omega⟩
  rcases hp with hp | hp
  · have ha : a ∈ S := hp ▸ hpS
    rw [hp]
    by_cases hb : b ∈ S
    · have hSeq : S = {a, c, b} := by
        apply Finset.Subset.antisymm
        · intro z hz
          rcases hS z hz with h | h | h <;> simp [h]
        · simp [Finset.insert_subset_iff, ha, hc, hb]
      rw [hSeq]
      exact hE.ell a c b hac hcb hab
    · have hSeq : S = {a, c} := by
        apply Finset.Subset.antisymm
        · intro z hz
          rcases hS z hz with h | h | h
          · simp [h]
          · exact (hb (by rw [← h]; exact hz)).elim
          · simp [h]
        · simp [Finset.insert_subset_iff, ha, hc]
      rw [hSeq]
      exact hE.pair a c hac
  · have hb : b ∈ S := hp ▸ hpS
    rw [hp]
    by_cases ha : a ∈ S
    · have hSeq : S = {b, c, a} := by
        apply Finset.Subset.antisymm
        · intro z hz
          rcases hS z hz with h | h | h <;> simp [h]
        · simp [Finset.insert_subset_iff, ha, hc, hb]
      rw [hSeq]
      exact hE.ell b c a hcb.symm hac.symm hba
    · have hSeq : S = {b, c} := by
        apply Finset.Subset.antisymm
        · intro z hz
          rcases hS z hz with h | h | h
          · exact (ha (by rw [← h]; exact hz)).elim
          · simp [h]
          · simp [h]
        · simp [Finset.insert_subset_iff, hb, hc]
      rw [hSeq]
      exact hE.pair b c hcb.symm

/-- **The final epoch**: if in round `t₀` the robots are on one node, or on two opposite corners
of a unit square, then from round `t₀ + k` on they are all on one node. -/
theorem endgame (T : Targets) (hE : EndRules T) {k : ℕ} (π : Equiv.Perm (Fin k)) (hk : 0 < k)
    (pos : ℕ → Fin k → ℤ × ℤ) (hrun : IsTRun T pos (rrAct π hk)) (t₀ : ℕ)
    (h : (occupied (pos t₀)).card = 1 ∨ ∃ a b, DiagAdj a b ∧ occupied (pos t₀) = {a, b}) :
    ∃ x : ℤ × ℤ, ∀ t, t₀ + k ≤ t → ∀ j, pos t j = x := by
  rcases h with h1 | ⟨a, b, hab, hS⟩
  · obtain ⟨x, hx⟩ := Finset.card_eq_one.1 h1
    have hx' : ∀ j, pos t₀ j = x := fun j => by
      have : pos t₀ j ∈ occupied (pos t₀) := mem_occupied.2 ⟨j, rfl⟩
      rw [hx] at this
      simpa using this
    refine ⟨x, fun t ht j => ?_⟩
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le (le_trans (Nat.le_add_right t₀ k) ht)
    exact stays_forever T hE _ pos hrun t₀ x hx' n j
  · have hpos0 : ∀ j, pos t₀ j = a ∨ pos t₀ j = b := fun j => by
      have : pos t₀ j ∈ occupied (pos t₀) := mem_occupied.2 ⟨j, rfl⟩
      rw [hS] at this
      simpa using this
    obtain ⟨c, hc⟩ : ∃ c, pos (t₀ + 1) (rrAct π hk t₀) = c := ⟨_, rfl⟩
    have hcadj : gridGraph.Adj a c ∧ gridGraph.Adj c b := by
      have hl := hrun.lands t₀
      rw [hc, hS] at hl
      rcases hpos0 (rrAct π hk t₀) with h0 | h0
      · rw [h0] at hl
        exact hE.star a b hab hl
      · rw [h0, Finset.pair_comm] at hl
        have hba : DiagAdj b a := by
          obtain ⟨h1, h2⟩ := hab
          exact ⟨by omega, by omega⟩
        obtain ⟨h1, h2⟩ := hE.star b a hba hl
        exact ⟨h2.symm, h1.symm⟩
    have inv : ∀ n, n ≤ k → ∀ j,
        ((∃ i, i < n ∧ rrAct π hk (t₀ + i) = j) → pos (t₀ + n) j = c) ∧
        ((¬ ∃ i, i < n ∧ rrAct π hk (t₀ + i) = j) → pos (t₀ + n) j = pos t₀ j) := by
      intro n
      induction n with
      | zero =>
        intro _ j
        exact ⟨fun ⟨i, hi, _⟩ => absurd hi (Nat.not_lt_zero i), fun _ => rfl⟩
      | succ n ih =>
        intro hn j
        have ih' := ih (by omega)
        have hr : pos (t₀ + n + 1) (rrAct π hk (t₀ + n)) = c := by
          rcases Nat.eq_zero_or_pos n with h0 | h0
          · subst h0
            exact hc
          · have hfresh : ¬ ∃ i, i < n ∧ rrAct π hk (t₀ + i) = rrAct π hk (t₀ + n) := by
              rintro ⟨i, hi, he⟩
              have := rrAct_inj_window π hk (s := t₀) (t := t₀ + i) (t' := t₀ + n)
                (by omega) (by omega) (by omega) (by omega) he
              omega
            have hp0 := (ih' (rrAct π hk (t₀ + n))).2 hfresh
            have hcS : c ∈ occupied (pos (t₀ + n)) :=
              mem_occupied.2 ⟨rrAct π hk t₀, (ih' _).1 ⟨0, h0, rfl⟩⟩
            have hsub : ∀ z ∈ occupied (pos (t₀ + n)), z = a ∨ z = b ∨ z = c := by
              intro z hz
              obtain ⟨j', rfl⟩ := mem_occupied.1 hz
              by_cases hj' : ∃ i, i < n ∧ rrAct π hk (t₀ + i) = j'
              · exact Or.inr (Or.inr ((ih' j').1 hj'))
              · rw [(ih' j').2 hj']
                rcases hpos0 j' with h | h
                · exact Or.inl h
                · exact Or.inr (Or.inl h)
            have hl := hrun.lands (t₀ + n)
            have hpe : pos (t₀ + n) (rrAct π hk (t₀ + n)) = a ∨
                pos (t₀ + n) (rrAct π hk (t₀ + n)) = b := by
              rw [hp0]
              exact hpos0 _
            exact Set.mem_singleton_iff.1
              (lands_centre T hE hab hcadj.1 hcadj.2 hsub hcS (mem_occupied.2 ⟨_, rfl⟩) hpe hl)
        refine ⟨fun hex => ?_, fun hnex => ?_⟩
        · show pos (t₀ + n + 1) j = c
          by_cases hj : j = rrAct π hk (t₀ + n)
          · rw [hj]
            exact hr
          · rw [hrun.stays _ _ hj]
            obtain ⟨i, hi, he⟩ := hex
            have hin : i ≠ n := by
              rintro rfl
              exact hj he.symm
            exact (ih' j).1 ⟨i, by omega, he⟩
        · show pos (t₀ + n + 1) j = pos t₀ j
          have hj : j ≠ rrAct π hk (t₀ + n) := fun hj => hnex ⟨n, by omega, hj.symm⟩
          rw [hrun.stays _ _ hj]
          exact (ih' j).2 (fun ⟨i, hi, he⟩ => hnex ⟨i, by omega, he⟩)
    have hall : ∀ j, pos (t₀ + k) j = c := fun j => by
      obtain ⟨t, ht1, ht2, ht⟩ := rrAct_cover' π hk t₀ j
      exact (inv k le_rfl j).1 ⟨t - t₀, by omega, by rw [Nat.add_sub_cancel' ht1]; exact ht⟩
    refine ⟨c, fun t ht j => ?_⟩
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le ht
    exact stays_forever T hE _ pos hrun (t₀ + k) c hall n j

end MobilityMatters.Survey.GatheringObliviousGraphs.InfiniteGridASTEnd
