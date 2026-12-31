module

public import MobilityMatters.Techniques.CompleteVisibility.Phase1Rules
public import Mathlib.Analysis.Convex.Between

@[expose] public section

/-!
# No shifted corner is occluded from a stationary robot

| Source | Lean declarations | Status |
| --- | --- | --- |
| Sharma2016Complete, Phase 1; two-round endpoint construction in #1944 | Phase1Reveal | Proof obligations for the construction |
| #1944 construction, Phase 1 visibility after the first round | `p1_shift_reveals` | PROVED (CONDITIONAL: exposure `he`, established in `p1_first_round`) |

Proof: let `i` stay and `j` move. A blocker `l` that moves is exposed in the new set, so it cannot
lie strictly between two other new positions (`p1_exposed_not_between`). A stationary blocker
and the stationary observer lie on seen rays from the old corner `p j` (`exists_seen_ray`);
the endpoints of the rays are seen and differ from `p j`, so `P1Clear` of the shifted corner
rules out their collinearity.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.OpaqueLightsFsync.Solver.CV

open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane

/-- An exposed point of a set is not strictly between two other points of the set. -/
theorem p1_exposed_not_between {S : Set P} {x y z : P} (hx : x ∈ S) (hy : y ∈ S)
    (hxz : x ≠ z) (hyz : y ≠ z) (hz : P1Exposed S z) : z ∉ openSegment ℝ x y := by
  rintro ⟨a, b, ha, hb, hab, h⟩
  obtain ⟨L, hL⟩ := hz
  have h0 : a • (x - z) + b • (y - z) = 0 := by
    calc a • (x - z) + b • (y - z) = (a • x + b • y) - (a + b) • z := by
          simp only [smul_sub, add_smul]; abel
      _ = 0 := by rw [h, hab, one_smul, sub_self]
  have h1 := hL x hx hxz
  have h2 := hL y hy hyz
  have h3 := congrArg L h0
  rw [map_add, map_smul, map_smul, map_zero, smul_eq_mul, smul_eq_mul] at h3
  nlinarith

theorem p1_shift_reveals {k : ℕ} {p q : Fin k → P} {marked : Fin k → Prop}
    (hp : Function.Injective p) (hq : Function.Injective q) (hm : P1Moves p q marked)
    (he : ∀ j, marked j → P1Exposed (Set.range q) (q j)) :
    ∀ i j, ¬ marked i → marked j → SeesOpaque q i j := by
  intro i j hi hj l hli hlj hl
  by_cases hlm : marked l
  · exact p1_exposed_not_between (Set.mem_range_self i) (Set.mem_range_self j)
      (fun e => hli (hq e).symm) (fun e => hlj (hq e).symm) (he l hlm) hl
  · have hqi : q i = p i := (hm i).2.1 hi
    have hql : q l = p l := (hm l).2.1 hlm
    rw [hqi, hql] at hl
    have hel := (hm j).1 hj
    obtain ⟨-, -, hcl⟩ := hel
    have hij : i ≠ j := fun e => hi (e ▸ hj)
    have hpij : p i ≠ p j := fun e => hij (hp e)
    have hplj : p l ≠ p j := fun e => hlj (hp e)
    have hpil : p i ≠ p l := fun e => hli (hp e).symm
    obtain ⟨a1, ha1, r, hr, hra⟩ := exists_seen_ray p hp j i
    obtain ⟨b1, hb1, s, hs, hsb⟩ := exists_seen_ray p hp j l
    have ha1j : a1 ≠ j := by
      rintro rfl
      exact hpij (sub_eq_zero.1 (by rw [hra, sub_self, smul_zero]))
    have hb1j : b1 ≠ j := by
      rintro rfl
      exact hplj (sub_eq_zero.1 (by rw [hsb, sub_self, smul_zero]))
    have ha1s : SeesOpaque p j a1 := ha1.resolve_left ha1j
    have hb1s : SeesOpaque p j b1 := hb1.resolve_left hb1j
    have hSa : p a1 ∈ p1Sight p j := ⟨a1, Or.inr ha1s, rfl⟩
    have hSb : p b1 ∈ p1Sight p j := ⟨b1, Or.inr hb1s, rfl⟩
    have hna : p a1 ≠ p j := fun e => ha1j (hp e)
    have hnb : p b1 ≠ p j := fun e => hb1j (hp e)
    have eA : p j + r • (p a1 - p j) = p i := by rw [← hra]; abel
    have eB : p j + s • (p b1 - p j) = p l := by rw [← hsb]; abel
    have hne : p j + r • (p a1 - p j) ≠ p j + s • (p b1 - p j) := by
      rw [eA, eB]; exact hpil
    have hnc := hcl (p a1) hSa hna (p b1) hSb hnb r s hr hs hne
    apply hnc
    rw [eA, eB]
    have hw : Wbtw ℝ (p i) (p l) (q j) := mem_segment_iff_wbtw.1 (openSegment_subset_segment _ _ _ hl)
    have hc := hw.collinear
    have hset : ({q j, p i, p l} : Set P) = {p i, p l, q j} := by
      ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    rw [hset]; exact hc

end MobilityMatters.Survey.UniformCircleFormation.OpaqueLightsFsync.Solver.CV
