module

public import MobilityMatters.Survey.BfsAgents.Dispersed.GuessVisitStepDefs
public import Mathlib.Data.Finset.Card

@[expose] public section

/-!
# bfs-agents / dispersed: the merge at least halves the number of fragments (GuessVisitStepHalve.lean, gvStep_halve) (subtask of hub task 3177)

[Chand2025Trees] Alg. 2-6, one phase of gvProg; definitions in GuessVisitStepDefs.lean and GuessVisitDefs.lean (stages S1-S6 in its docstring).

| source | Lean name | status |
|---|---|---|
| Alg. 2-6, one phase | `gvStep_halve` | PROVED |
-/

namespace MobilityMatters.Survey.BfsAgents.DispersedAbs

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents

/-- A new root (a root at the end of phase `ph`) has a partner across its chosen edge: in
another old fragment, both fragments choosing the same weight, whose first component is the
label of the new root. -/
theorem gvStep_halve_partner (w : GraphAgentInstance) (L B ph : ℕ) (hc : GvPhCtx w L B ph)
    (rt : Fin w.team → Fin w.team) (dd : Fin w.team → ℕ) (hf : GvFrag w L B ph rt dd)
    (h1 : GvAtS1 w L B ph rt dd) (lb : Fin w.team → WithTop ℕ) (lp : Fin w.team → ℕ)
    (hm : GvMwoe w rt lb lp) (h2 : GvAtS2 w L B ph lb lp) (aw ap : Fin w.team → WithTop ℕ)
    (ao : Fin w.team → Bool)
    (h3 : GvAtS3 w L B ph aw ap ao)
    (hr : ∀ i : Fin w.team, (gvSt w L B (ph * gvPhi B) i).par = none → aw i ≠ ⊤ ∧ ao i = true)
    (h4 : GvAtS4 w L B ph rt aw) (h5 : GvAtS5 w L B ph rt lb lp aw ap) (h6 : GvAtS6 w L B ph)
    (i : Fin w.team) (hi : (gvSt w L B ((ph + 1) * gvPhi B) i).par = none) :
    ∃ j, rt j ≠ rt i ∧ WithTop.untopD 0 (aw (rt j)) = WithTop.untopD 0 (aw (rt i)) ∧
      w.labels i = (WithTop.untopD 0 (aw (rt i))).unpair.1 := by
  have hsinj : Function.Injective w.start := hc.1.1.2.2.2.2.1
  obtain ⟨c, sd, md, ml, h3i⟩ := h3 i
  have hx := h5 i
  rw [h4 i, h3i, h2 i, h1 i] at hx
  rw [h6 i] at hi
  have hxdst : (gvSt w L B (ph * gvPhi B + gvE5 L B) i).dst = ph + 1 := by rw [hx]
  have hxdec : (gvSt w L B (ph * gvPhi B + gvE5 L B) i).dec = 1 := by rw [hx]
  have hxaw : (gvSt w L B (ph * gvPhi B + gvE5 L B) i).aw = aw i := by rw [hx]
  have hxdw : (gvSt w L B (ph * gvPhi B + gvE5 L B) i).dw = WithTop.untopD 0 (aw (rt i)) := by
    rw [hx]
  have hxpar : (gvSt w L B (ph * gvPhi B + gvE5 L B) i).par =
      (gvSt w L B (ph * gvPhi B) i).par := by rw [hx]
  have hxmtl : (gvSt w L B (ph * gvPhi B + gvE5 L B) i).mtl =
      decide (ap i = ⊤ ∧ lb i = ((WithTop.untopD 0 (aw (rt i)) : ℕ) : WithTop ℕ) ∧
        ∃ (p : Fin w.D) (j : Fin w.team), p.val = lp i ∧ p.val < w.G.degree (w.start i) ∧
          w.G.nbr (w.start i) p = w.start j ∧
          WithTop.untopD 0 (aw (rt j)) = WithTop.untopD 0 (aw (rt i))) := by rw [hx]
  unfold gvS6 at hi
  by_cases hcond : (gvSt w L B (ph * gvPhi B + gvE5 L B) i).dst = ph + 1 ∧
      (gvSt w L B (ph * gvPhi B + gvE5 L B) i).dec = 1 ∧
      (gvSt w L B (ph * gvPhi B + gvE5 L B) i).aw =
        (((gvSt w L B (ph * gvPhi B + gvE5 L B) i).dw : ℕ) : WithTop ℕ)
  · rw [ite_eq_left hcond] at hi
    by_cases hap : (gvSt w L B (ph * gvPhi B + gvE5 L B) i).aport ≠ ⊤
    · rw [ite_eq_left hap] at hi
      exact absurd hi (by simp)
    rw [ite_eq_right hap] at hi
    by_cases hmt : (gvSt w L B (ph * gvPhi B + gvE5 L B) i).mtl = true ∧
        w.labels i = (gvSt w L B (ph * gvPhi B + gvE5 L B) i).dw.unpair.1
    · obtain ⟨hmtl, hl⟩ := hmt
      rw [hxmtl, decide_eq_true_eq] at hmtl
      rw [hxdw] at hl
      obtain ⟨-, hlb, p, j, hp, -, hpj, hdw⟩ := hmtl
      have hne : lb i ≠ ⊤ := by rw [hlb]; exact WithTop.coe_ne_top
      obtain ⟨p', j', hp', -, hpj', hrt, -⟩ := (hm i).2 hne
      have hpp : p = p' := Fin.ext (by rw [hp, hp'])
      subst hpp
      have hjj : j = j' := hsinj (hpj.symm.trans hpj')
      subst hjj
      exact ⟨j, hrt, hdw, hl⟩
    · rw [ite_eq_right hmt] at hi
      exact absurd hi (by simp)
  · exfalso
    apply hcond
    rw [ite_eq_right hcond, hxpar] at hi
    obtain ⟨hrti, -⟩ := (hf i).2.2.1 hi
    obtain ⟨hawt, -⟩ := hr i hi
    rw [hxdst, hxdec, hxaw, hxdw, hrti]
    obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.mp hawt
    rw [← ha]
    exact ⟨rfl, rfl, rfl⟩

/-- The merge at least halves the number of fragments. -/
theorem gvStep_halve (w : GraphAgentInstance) (L B ph : ℕ) (hc : GvPhCtx w L B ph)
    (rt : Fin w.team → Fin w.team) (dd : Fin w.team → ℕ) (hf : GvFrag w L B ph rt dd)
    (h1 : GvAtS1 w L B ph rt dd) (lb : Fin w.team → WithTop ℕ) (lp : Fin w.team → ℕ)
    (hm : GvMwoe w rt lb lp) (h2 : GvAtS2 w L B ph lb lp) (aw ap : Fin w.team → WithTop ℕ)
    (ao : Fin w.team → Bool) (hca : GvCast w L B ph lb aw ap ao)
    (h3 : GvAtS3 w L B ph aw ap ao)
    (hr : ∀ i : Fin w.team, (gvSt w L B (ph * gvPhi B) i).par = none → aw i ≠ ⊤ ∧ ao i = true)
    (h4 : GvAtS4 w L B ph rt aw) (h5 : GvAtS5 w L B ph rt lb lp aw ap) (h6 : GvAtS6 w L B ph) :
    2 * (gvRoots w L B ((ph + 1) * gvPhi B)).card ≤ (gvRoots w L B (ph * gvPhi B)).card := by
  have hlinj : Function.Injective w.labels := hc.1.1.2.1
  have hP : ∀ i, ∃ j, i ∈ gvRoots w L B ((ph + 1) * gvPhi B) →
      rt j ≠ rt i ∧ WithTop.untopD 0 (aw (rt j)) = WithTop.untopD 0 (aw (rt i)) ∧
      w.labels i = (WithTop.untopD 0 (aw (rt i))).unpair.1 := by
    intro i
    by_cases hi : i ∈ gvRoots w L B ((ph + 1) * gvPhi B)
    · obtain ⟨j, hj⟩ := gvStep_halve_partner w L B ph hc rt dd hf h1 lb lp hm h2 aw ap ao h3 hr
        h4 h5 h6 i (Finset.mem_filter.mp hi).2
      exact ⟨j, fun _ => hj⟩
    · exact ⟨i, fun h => absurd h hi⟩
  choose J hJ using hP
  set N := gvRoots w L B ((ph + 1) * gvPhi B) with hN
  -- distinct new roots have distinct weights
  have hdist : ∀ i ∈ N, ∀ i' ∈ N, WithTop.untopD 0 (aw (rt i)) = WithTop.untopD 0 (aw (rt i')) → i = i' := by
    intro i hi i' hi' h
    apply hlinj
    rw [(hJ i hi).2.2, (hJ i' hi').2.2]
    exact congrArg (fun d => (Nat.unpair d).1) h
  have hinjA : Set.InjOn rt N := fun i hi i' hi' h => hdist i hi i' hi' (by rw [h])
  have hinjB : Set.InjOn (fun i => rt (J i)) N := fun i hi i' hi' h => by
    apply hdist i hi i' hi'
    rw [← (hJ i hi).2.1, ← (hJ i' hi').2.1]
    exact congrArg (fun r => WithTop.untopD 0 (aw r)) h
  have hdisj : Disjoint (N.image rt) (N.image fun i => rt (J i)) := by
    rw [Finset.disjoint_left]
    intro r hr1 hr2
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hr1
    obtain ⟨i', hi', hii⟩ := Finset.mem_image.mp hr2
    have he : i' = i := hdist i' hi' i hi (by rw [← (hJ i' hi').2.1]; exact congrArg (fun r => WithTop.untopD 0 (aw r)) hii)
    subst he
    exact (hJ i' hi').1 hii
  have hsub : N.image rt ∪ N.image (fun i => rt (J i)) ⊆ gvRoots w L B (ph * gvPhi B) := by
    intro r hr'
    rcases Finset.mem_union.mp hr' with h | h
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp h
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hf i).1⟩
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp h
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hf (J i)).1⟩
  have hc1 := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injOn hinjA,
    Finset.card_image_of_injOn hinjB] at hc1
  omega

end MobilityMatters.Survey.BfsAgents.DispersedAbs
