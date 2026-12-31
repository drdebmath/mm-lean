module

public import MobilityMatters.Techniques.CompleteVisibility.Phase1Rules
public import Mathlib.Analysis.Real.Cardinality

@[expose] public section

/-!
# Injectively encode real pair coordinates into an open interval

| Source | Lean declarations | Status |
| --- | --- | --- |
| Sharma2016Complete, Phase 1; two-round endpoint construction in #1944 | Phase1Code | Proof obligations for the construction |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.OpaqueLightsFsync.Solver.CV

open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane

theorem p1_code_exists : Nonempty P1Code := by
  have hpos : (0 : ℝ) < 1 / 3 := by norm_num
  have hcard : Cardinal.mk (ℝ × ℝ) = Cardinal.mk (Set.Ioo (0 : ℝ) (1 / 3)) := by
    simp only [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.mk_real,
      Cardinal.continuum_mul_self, Cardinal.mk_Ioo_real hpos]
  obtain ⟨e⟩ := (Cardinal.le_def _ _).mp hcard.le
  exact ⟨⟨fun uv => (e uv).val, fun _ _ h => e.injective (Subtype.ext h),
    fun uv => (e uv).property⟩⟩

end MobilityMatters.Survey.UniformCircleFormation.OpaqueLightsFsync.Solver.CV
