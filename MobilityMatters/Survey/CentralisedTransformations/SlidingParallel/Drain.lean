module

public import MobilityMatters.Survey.CentralisedTransformations.SlidingParallel.Runs
public import MobilityMatters.Survey.CentralisedTransformations.SlidingParallel.Drain.Defs
public import MobilityMatters.Survey.CentralisedTransformations.SlidingParallel.Drain.Distinct
public import MobilityMatters.Survey.CentralisedTransformations.SlidingParallel.Drain.Moves
public import MobilityMatters.Survey.CentralisedTransformations.SlidingParallel.Drain.Sweeps
public import MobilityMatters.Survey.CentralisedTransformations.SlidingParallel.Drain.Connected
public import MobilityMatters.Survey.CentralisedTransformations.SlidingParallel.Drain.Final

@[expose] public section

/-!
# Centralised transformations, variant `sliding`, parallel time: draining a skyline into a line

Hub task #1752 split, proved in hub task #1764. [Michail2019Transformation] Proposition 14 (p. 32)
generalised from the ladder to skylines (`Skyline`, Runs.lean): the modules leave the columns one
after the other (right column first, top module first), walk down the right side of their column
and right along the top of the base row, and extend the base row to the right; once started a
module moves every step, the next module starts 8 steps later, so a skyline of `n` modules becomes
the horizontal line of `n` cells (placed) within `10 n + 10` good steps.

The schedule is explicit (`Drain.Sky.traj`, Drain/Defs.lean): the walker of rank `r` departs at
time `8 r`, follows the corridor of its column indexed by `x - y`, and rotates into the cell
`(x₀ + W + r, b)`. The four conditions of `GoodStep` and the final line are the lemmas of the
subtasks of #1764 (Drain/Distinct, Moves, Sweeps, Connected, Final; rank arithmetic in Drain/Defs);
this file labels the modules by an enumeration of the skyline (`drain_enum`) and assembles the run.

| Source | Lean name | Status |
|---|---|---|
| [Michail2019Transformation] Prop 14 p. 32 (pipelining), for skylines | `skyline_drain` | PROVED (with the lemmas of Drain/*.lean, subtasks 1779-1784 of hub task 1764) |
| helper: enumeration of a finite set of cells | `drain_enum` | PROVED |
-/

namespace MobilityMatters.Survey.CentralisedTransformations.SlidingParallel

open MobilityMatters.Assemble.Matter.Centralised.Parallel

/-- An enumeration of a finite set by the labels `k < ncard`. -/
theorem drain_enum {S : Set Cell} (hS : S.Finite) :
    ∃ e : ℕ → Cell, (∀ k < S.ncard, e k ∈ S) ∧
      (∀ i < S.ncard, ∀ j < S.ncard, e i = e j → i = j) ∧
      ∀ p ∈ S, ∃ k < S.ncard, e k = p := by
  classical
  set s := hS.toFinset with hs
  have hcard : S.ncard = s.card := Set.ncard_eq_toFinset_card S hS
  refine ⟨fun k => if hk : k < s.card then (s.equivFin.symm ⟨k, hk⟩ : Cell) else (0, 0),
    ?_, ?_, ?_⟩
  · intro k hk
    rw [hcard] at hk
    dsimp only
    simp only [hk, ↓reduceDIte]
    exact (Set.Finite.mem_toFinset hS).mp (s.equivFin.symm ⟨k, hk⟩).2
  · intro i hi j hj hij
    rw [hcard] at hi hj
    dsimp only at hij
    simp only [hi, hj, ↓reduceDIte] at hij
    have := s.equivFin.symm.injective (Subtype.ext hij)
    simpa using congrArg Fin.val this
  · intro p hp
    have hp' : p ∈ s := (Set.Finite.mem_toFinset hS).mpr hp
    refine ⟨(s.equivFin ⟨p, hp'⟩ : ℕ), ?_, ?_⟩
    · rw [hcard]; exact (s.equivFin ⟨p, hp'⟩).2
    · have hlt : ((s.equivFin ⟨p, hp'⟩ : Fin s.card) : ℕ) < s.card := (s.equivFin ⟨p, hp'⟩).2
      dsimp only
      simp only [hlt, ↓reduceDIte, Fin.eta, Equiv.symm_apply_apply]

/-- **Draining a skyline**: a skyline `G` of `n` modules reaches a placed line of `n` cells by a
good run of at most `K n + K` steps, for one constant `K`. -/
theorem skyline_drain : ∃ K : ℕ, ∀ G : Set Cell, Skyline G →
    ∃ (x : ℕ → ℕ → Cell) (T : ℕ) (H : Set Cell), GoodRun G.ncard x T G H ∧
      Placed (LadderLower.line G.ncard) H ∧ T ≤ K * G.ncard + K := by
  refine ⟨10, ?_⟩
  rintro G ⟨b, x₀, W, h, hW, hh, rfl⟩
  set P : Drain.Sky := ⟨b, x₀, W, h⟩ with hPdef
  have hP : P.Good := ⟨hW, hh⟩
  have hG : {p : Cell | x₀ ≤ p.1 ∧ p.1 < x₀ + W ∧ b ≤ p.2 ∧ p.2 < b + h p.1} = P.cells := rfl
  rw [hG]
  set n := P.cells.ncard with hn
  obtain ⟨e, he, heinj, hesurj⟩ := drain_enum P.finite
  set x : ℕ → ℕ → Cell := fun k t => P.traj (e k) t with hx
  have hshape : ∀ t, shapeAt n x t = (fun p => P.traj p t) '' P.cells := by
    intro t
    ext c
    constructor
    · rintro ⟨k, hk, rfl⟩
      exact ⟨e k, he k hk, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      obtain ⟨k, hk, rfl⟩ := hesurj p hp
      exact ⟨k, hk, rfl⟩
  have hstat : ∀ t, staticAt n x t = P.stat t := by
    intro t
    ext c
    constructor
    · rintro ⟨k, ⟨hk, hs⟩, rfl⟩
      exact ⟨e k, ⟨he k hk, hs⟩, rfl⟩
    · rintro ⟨p, ⟨hp, hs⟩, rfl⟩
      obtain ⟨k, hk, rfl⟩ := hesurj p hp
      exact ⟨k, ⟨hk, hs⟩, rfl⟩
  have hdist : ∀ t, ∀ i < n, ∀ j < n, x i t = x j t → i = j := fun t i hi j hj hij =>
    heinj i hi j hj (P.traj_injective hP t (he i hi) (he j hj) hij)
  refine ⟨x, 10 * n + 10, shapeAt n x (10 * n + 10), ⟨?_, rfl, fun t _ => hdist t, ?_⟩, ?_, le_rfl⟩
  · rw [hshape 0]
    ext c
    constructor
    · rintro ⟨p, hp, rfl⟩
      have : P.traj p 0 = p := by simp [Drain.Sky.traj]
      show P.traj p 0 ∈ P.cells
      rw [this]; exact hp
    · intro hc
      refine ⟨c, hc, ?_⟩
      simp [Drain.Sky.traj]
  · intro t _
    refine ⟨hdist t, ?_, ?_, ?_⟩
    · intro k hk hmk
      rw [hstat t]
      exact P.traj_move hP t (he k hk) hmk
    · intro i hi j hj hij hmi hmj
      rw [hstat t]
      exact P.traj_sweep_disjoint hP t (he i hi) (he j hj)
        (fun h => hij (heinj i hi j hj h)) hmi hmj
    · rw [hstat t]
      exact P.stat_connected hP t
  · rw [hshape, P.traj_final hP le_rfl]
    change Placed (LadderLower.line n) {q : Cell | q.2 = b ∧ x₀ ≤ q.1 ∧ q.1 < x₀ + (n : ℤ)}
    refine ⟨0, by norm_num, ((x₀, b) : Cell), ?_⟩
    ext ⟨u, v⟩
    simp only [Set.mem_ofPred_eq, Set.mem_image, LadderLower.line, LadderLower.lineCell,
      Set.mem_Iio, rotQ]
    constructor
    · rintro ⟨hv, h1, h2⟩
      refine ⟨((((u - x₀).toNat : ℕ) : ℤ), 0), ⟨(u - x₀).toNat, by omega, rfl⟩, ?_⟩
      simp only [Prod.mk_add_mk, Prod.mk.injEq]
      constructor <;> omega
    · rintro ⟨_, ⟨k, hk, rfl⟩, he'⟩
      simp only [Prod.mk_add_mk, Prod.mk.injEq] at he'
      obtain ⟨rfl, rfl⟩ := he'
      refine ⟨by simp, by omega, by omega⟩

end MobilityMatters.Survey.CentralisedTransformations.SlidingParallel
