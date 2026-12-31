module

public import MobilityMatters.Techniques.CompleteVisibility.Phase1Rules
public import MobilityMatters.Techniques.CompleteVisibility.Phase1Look
public import MobilityMatters.Techniques.CompleteVisibility.Phase1ShiftExist
public import MobilityMatters.Techniques.CompleteVisibility.Phase1ShiftAffine
public import MobilityMatters.Techniques.CompleteVisibility.Phase1Extreme
public import MobilityMatters.Techniques.CompleteVisibility.Phase1Reveal

@[expose] public section

/-!
# Round one establishes the marked-and-visible invariant

| Source | Lean declarations | Status |
| --- | --- | --- |
| Sharma2016Complete, Phase 1; two-round endpoint construction in #1944 | Phase1First | Proof obligations for the construction |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.OpaqueLightsFsync.Solver.CV

open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane

theorem p1_first_round (E : P1Code) {k : ℕ} (r : ClockedRun (p1Algo E) k)
    (h : Spread k (fun i => (r.conf 0 i).1)) : P1AfterFirst (r.conf 1) := by
  classical
  let x : Fin k → P × Fin 2 := r.conf 1
  change P1AfterFirst x
  let p : Fin k → P := fun i => (r.conf 0 i).1
  let q : Fin k → P := fun i => (x i).1
  let marked : Fin k → Prop := fun i => (x i).2 = 1
  have hp : Function.Injective p := h.1.1
  have hm : P1Moves p q marked := by
    intro i
    let F := r.frames 0 i
    let v : CView 2 := viewOf F (r.conf 0) i
    let S : Set P := p1Seen v
    have hs : S = F.toLocal '' p1Sight p i := p1_view_positions F (r.conf 0) i
    have hv : v.own = F.toLocal (p i) := rfl
    obtain ⟨e, he⟩ := p1_frame_affine F
    have hs' : S = e '' p1Sight p i := by
      rw [hs]
      exact congrArg (fun f : P → P => f '' p1Sight p i) (funext he).symm
    have hv' : v.own = e (p i) := hv.trans (he _).symm
    have htransport (z : P) : P1Eligible S v.own z ↔
        P1Eligible (p1Sight p i) (p i) (F.toGlobal z) := by
      have hz : e (F.toGlobal z) = z := (he _).trans (Frame.toLocal_toGlobal F z)
      rw [hs', hv']
      simpa only [hz] using p1_eligible_image_iff e (p1Sight p i) (p i) (F.toGlobal z)
    have hexposed : (∃ z, P1Eligible S v.own z) ↔ P1Exposed (Set.range p) (p i) := by
      constructor
      · rintro ⟨z, hz⟩
        obtain ⟨-, ⟨L, hL, -⟩, -⟩ := (htransport z).1 hz
        exact (p1_exposed_sight_iff p hp i).1 ⟨L, hL⟩
      · intro hi
        have hfin : (p1Sight p i).Finite :=
          (Set.finite_range p).subset (p1Sight_subset_range p i)
        have hnc : ¬ Collinear ℝ (p1Sight p i) :=
          fun hc => h.2 ((collinear_iff_sight p hp i).2 hc)
        obtain ⟨y, hy⟩ := p1_eligible_exists hfin
          (p1Sight_mem p i i (Or.inl rfl)) hnc ((p1_exposed_sight_iff p hp i).2 hi)
        refine ⟨F.toLocal y, (htransport (F.toLocal y)).2 ?_⟩
        rwa [Frame.toGlobal_toLocal]
    have ht : 0 < (p1Algo E).T := by
      change 0 < 2
      decide
    have hrun : x i = (F.toGlobal (p1Step0 v).1, (p1Step0 v).2) :=
      r.follows 0 ht i
    by_cases hd : ∃ z, P1Eligible S v.own z
    · have hstep : p1Step0 v = (Classical.choose hd, 1) := by
        unfold p1Step0
        exact dif_pos hd
      rw [hstep] at hrun
      have hmark : marked i := congrArg Prod.snd hrun
      have hdst : q i = F.toGlobal (Classical.choose hd) := congrArg Prod.fst hrun
      refine ⟨fun _ => ?_, fun hi => (hi hmark).elim,
        ⟨fun _ => hexposed.1 hd, fun _ => hmark⟩⟩
      rw [hdst]
      exact (htransport _).1 (Classical.choose_spec hd)
    · have hstep : p1Step0 v = (v.own, 0) := by
        unfold p1Step0
        exact dif_neg hd
      rw [hstep] at hrun
      have hzero : (x i).2 = 0 := congrArg Prod.snd hrun
      have hmark : ¬ marked i := by
        intro hi
        exact (by decide : (0 : Fin 2) ≠ 1) (hzero.symm.trans hi)
      have hdst : q i = F.toGlobal v.own := congrArg Prod.fst hrun
      refine ⟨fun hi => (hmark hi).elim, fun _ => ?_,
        ⟨fun hi => (hmark hi).elim, fun hi => (hd (hexposed.2 hi)).elim⟩⟩
      rw [hdst, hv, Frame.toGlobal_toLocal]
  have hmarked : (p1Marked x : Set P) = q '' {i | marked i} := by
    ext z
    rw [Finset.mem_coe]
    unfold p1Marked
    rw [Finset.mem_image, Set.mem_image]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq, q, marked]
  have hq := p1_shift_injective hp hm
  have he := p1_shift_exposes hp hm
  refine ⟨hq, h.1.2, p1_shift_reveals hp hq hm he, ?_, ?_⟩
  · rw [hmarked]
    exact p1_shift_marked_noncollinear h hm
  · rw [hmarked]
    rintro _ ⟨i, hi, rfl⟩
    exact p1_exposed_mono (Set.image_subset_range q _) (he i hi)

end MobilityMatters.Survey.UniformCircleFormation.OpaqueLightsFsync.Solver.CV
