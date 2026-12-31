module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.Common
public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.ThreeConsecutiveOutCore

@[expose] public section

/-!
# Five-ring round-robin adversary: no canonical inward end move and distance-two view not forced toward

| source | Lean name | status |
|---|---|---|
| Navarra2025Oblivious, Thm III.3, case lemma | `fiveTower_moveT_towardOneDistanceEscape` | PROVED |
| invariant step (generalizes `oc_core2`: `E ≠ fwd` instead of `E = bwd`) | `fdte_core` | PROVED |

Proof.  The adversary of `oc_exec` (round robin `0, 1, …, k − 1`, each activated robot given an
orientation that keeps the configuration off two adjacent nodes when one exists) keeps the
invariant `¬ onTwoAdjacent`, which holds at the start and excludes gathered configurations.  If
both orientations of the active robot `a` entered two adjacent nodes, `oc_side` gives for each a
direction `ε`, `ε'` with `a` moving to `c a + sign ε` and a robot at `c a + 2 sign ε`; on the
5-ring the two cones have no common non-origin node, so `ε' = ε` and `a` moves toward `c a + sign ε`
in both orientations.  If `c a + sign ε` is occupied, `a` sees the end view `E` in orientation `ε`
and moves `fwd`, excluded by `hE`.  Otherwise it sees the distance-two views `D`, `D'` and both
move toward, excluded by `hd`.
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC

open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs

/-- The invariant step: `oc_core2` with `E ≠ fwd` in place of `E = bwd`. -/
theorem fdte_core {n : ℕ} (h5 : 5 ≤ n) (alg : RingProgram)
    (hE : alg.move n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 then 1 else 0) ≠ .fwd)
    (hD : ¬ (alg.move n (fun z => if z = 0 ∨ z = 2 then 1 else 0) = .fwd ∧
      alg.move n (fun z => if z = 0 ∨ z = -2 then 1 else 0) = .bwd))
    (c : Fin alg.robots → ZMod n) (hc : ¬ Models.onTwoAdjacent c) (a : Fin alg.robots) :
    ¬ (Models.onTwoAdjacent (oc_new alg c true a) ∧
      Models.onTwoAdjacent (oc_new alg c false a)) := by
  rintro ⟨g1, g2⟩
  obtain ⟨h1, h2, h3, h4⟩ := oc_lit_ne h5
  have st : (sign true : ZMod n) = 1 := rfl
  have sf : (sign false : ZMod n) = -1 := rfl
  obtain ⟨ε, hdt, hoth, ⟨b, hba, hb⟩⟩ := oc_side h5 alg c hc a true g1
  obtain ⟨ε', hdf, hoth', -⟩ := oc_side h5 alg c hc a false g2
  have hee : ε' = ε := by
    rcases hoth' b hba with h | h <;> rw [hb] at h <;> cases ε <;> cases ε' <;>
      simp only [st, sf] at h <;>
      first
      | rfl
      | exact (h3 (by linear_combination h)).elim
      | exact (h3 (by linear_combination -h)).elim
      | exact (h4 (by linear_combination h)).elim
      | exact (h4 (by linear_combination -h)).elim
  rw [hee] at hdf
  have hd : ∀ o, dest .none alg c o a = c a + sign ε := fun o => by
    cases o
    · exact hdf
    · exact hdt
  have hs : (sign ε : ZMod n) * sign ε = 1 := sign_mul_self ε
  by_cases hmid : ∃ j, j ≠ a ∧ c j = c a + sign ε
  · obtain ⟨m, hma, hm⟩ := hmid
    have hocc : ∀ y, (∃ l, c l = y) ↔
        (y = c a ∨ y = c a + sign ε ∨ y = c a + 2 * sign ε) := by
      intro y
      constructor
      · rintro ⟨l, rfl⟩
        by_cases hl : l = a
        · left; rw [hl]
        · right; exact hoth l hl
      · rintro (h | h | h)
        · exact ⟨a, h.symm⟩
        · exact ⟨m, hm.trans h.symm⟩
        · exact ⟨b, hb.trans h.symm⟩
    have hv := (oc_view3 c (c a) ε hocc).1
    have e1 : (sign ε : ZMod n) *
        (alg.move n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 then 1 else 0)).delta = sign ε := by
      have h := hd ε
      unfold dest at h
      rw [hv] at h
      linear_combination h
    exact hE ((oc_dir h1 h2 _ hs _).1 e1)
  · push Not at hmid
    have hocc : ∀ y, (∃ l, c l = y) ↔ (y = c a ∨ y = c a + 2 * sign ε) := by
      intro y
      constructor
      · rintro ⟨l, rfl⟩
        by_cases hl : l = a
        · left; rw [hl]
        · right; exact (hoth l hl).resolve_left (hmid l hl)
      · rintro (h | h)
        · exact ⟨a, h.symm⟩
        · exact ⟨b, hb.trans h.symm⟩
    obtain ⟨hv1, hv2⟩ := oc_viewD c (c a) ε hocc
    have e1 : (sign ε : ZMod n) *
        (alg.move n (fun z => if z = 0 ∨ z = 2 then 1 else 0)).delta = sign ε := by
      have h := hd ε
      unfold dest at h
      rw [hv1] at h
      linear_combination h
    have e2 : (sign ε : ZMod n) *
        (alg.move n (fun z => if z = 0 ∨ z = -2 then 1 else 0)).delta = -sign ε := by
      have h := hd (!ε)
      unfold dest at h
      rw [hv2, sign_not] at h
      linear_combination -h
    exact hD ⟨(oc_dir h1 h2 _ hs _).1 e1, (oc_dir h1 h2 _ hs _).2 e2⟩

theorem fiveTower_moveT_towardOneDistanceEscape (axes : GatherAxes) (hm : axes.multiplicity = .none)
    (hs : axes.scheduler = .sequential) (ho : axes.order = .roundRobin)
    (alg : RingProgram) (w : RingInstance) (h5 : w.n = 5)
    (hstart : ¬ Models.onTwoAdjacent (w.start alg.robots))
    (hE : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 then 1 else 0) ≠ .fwd)
    (hd : ¬ (alg.move w.n (fun z => if z = 0 ∨ z = 2 then 1 else 0) = .fwd ∧
      alg.move w.n (fun z => if z = 0 ∨ z = -2 then 1 else 0) = .bwd)) :
    ∃ e : Execution axes w alg, ¬ Gathers e.pos := by
  have h5' : 5 ≤ w.n := le_of_eq h5.symm
  have hk : 0 < alg.robots := by
    by_contra h0
    have h0' : alg.robots = 0 := by omega
    exact hstart ⟨0, fun j => absurd j.isLt (by omega)⟩
  exact oc_exec axes hm hs ho alg w hk (fun c => Models.onTwoAdjacent c) hstart
    (fun c a hc => fdte_core h5' alg hE hd c hc a)
    (fun c hc hg => hc ⟨c ⟨0, hk⟩, fun j => Or.inl (hg j ⟨0, hk⟩)⟩)

end MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC
