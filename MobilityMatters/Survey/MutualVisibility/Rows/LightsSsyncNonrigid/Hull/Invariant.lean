module

public import MobilityMatters.Survey.MutualVisibility.Rows.LightsAsyncTime.Sharma2015Optimal.Program
public import MobilityMatters.Survey.MutualVisibility.Rows.LightsSsyncNonrigid.Hull.ViewExt
public import MobilityMatters.Survey.MutualVisibility.Rows.LightsSsyncNonrigid.Hull.MoverInside
public import MobilityMatters.Survey.MutualVisibility.Rows.LightsSsyncNonrigid.Hull.CornerWedge
public import MobilityMatters.Survey.MutualVisibility.Rows.LightsSsyncNonrigid.Hull.TargetSafe
public import MobilityMatters.Survey.MutualVisibility.Rows.LightsSsyncNonrigid.Hull.RoundInjective
public import MobilityMatters.Survey.MutualVisibility.Rows.LightsSsyncNonrigid.Hull.CornerPersist

@[expose] public section

/-!
# hullProg (hub task #1844): one round keeps the invariant; corners stay corners

Status: PROVED, from the #1923 pieces `MoverInside.mover_inside` (#1925),
`CornerWedge.corner_wedge` (#1926), `TargetSafe.target_safe` (#1927),
`RoundInjective.round_injective` (#1928), `CornerPersist.corner_persists` (#1929) and the lemma
`ViewExt.view_ext`, all proved (standard axioms only). New program (#1844), no paper attribution, no row credit (coordinator ruling 28 Nov 2026).

A corner is extreme in its view (`ViewExt.view_ext`), so R1 keeps it (`ext_fixed`); a robot
coloured `Ext` after the round kept its colour or took it by R1, so it was extreme
(`ext_of_col`); no collision (`round_injective`) and corners stay corners (`corner_persists`)
give the invariant.

| source | Lean name | status |
|---|---|---|
| a corner does not move (new program, #1844) | `ext_fixed` | PROVED |
| an `Ext` robot after a round was extreme | `ext_of_col` | PROVED |
| one round keeps the invariant; corners stay corners | `round_inv` | PROVED |
-/

namespace MobilityMatters.Survey.MutualVisibility.LightsSsyncNonrigid.Hull.Invariant

open MobilityMatters.Survey.MutualVisibility.LightsAsyncTime.Sharma2015Optimal.Program

/-- **A corner does not move**: an extreme robot is extreme in its view (`view_ext`), so the
rules keep it at its point (R1). -/
theorem ext_fixed {k : ℕ} {c c' : MobilityMatters.Plane.Config k} {l l' : Fin k → Fin 2}
    (hR : RoundRel c l c' l') (hI : Inv c l) {i : Fin k} (hi : ExtIn c i) : c' i = c i := by
  have hv : IsExt (c i) (pts (gview c l i)) := (ViewExt.view_ext k c hI.1 l i).2 hi
  rcases hR i with h | ⟨D, θ, hA, -, -, hc, -⟩
  · exact h.1
  · rcases hA with h1 | h1 | h1 | h1
    · have hD : D = c i := (Prod.mk.inj h1.2).2
      rw [hc, hD, sub_self, smul_zero, add_zero]
    · exact absurd hv h1.1
    · exact absurd hv h1.1
    · exact absurd hv h1.1

/-- **An `Ext` robot after the round was extreme before it**: it kept its colour (the invariant)
or took `Ext` by R1 (extreme in its view, `view_ext`). -/
theorem ext_of_col {k : ℕ} {c c' : MobilityMatters.Plane.Config k} {l l' : Fin k → Fin 2}
    (hR : RoundRel c l c' l') (hI : Inv c l) {i : Fin k} (hi : l' i = cExt) : ExtIn c i := by
  have hne : cOff ≠ cExt := by decide
  rcases hR i with h | ⟨D, θ, hA, -⟩
  · exact hI.2 i (h.2 ▸ hi)
  · rcases hA with h1 | h1 | h1 | h1
    · exact (ViewExt.view_ext k c hI.1 l i).1 h1.1
    · obtain ⟨-, a, b, n, -, h2⟩ := h1
      exact absurd ((Prod.mk.inj h2).1 ▸ hi) hne
    · exact absurd (h1.2.2.2 ▸ hi) hne
    · exact absurd ((Prod.mk.inj h1.2.2.2).1 ▸ hi) hne

theorem round_inv : RoundInvStmt := by
  intro k c c' l l' hR hI
  have hcp : CornerPersist.CornerPersistStmt :=
    CornerPersist.corner_persists MoverInside.mover_inside CornerWedge.corner_wedge
  have hinj : RoundInjective.RoundInjStmt :=
    RoundInjective.round_injective MoverInside.mover_inside TargetSafe.target_safe
  refine ⟨⟨hinj k c c' l l' hR hI, fun i hi => hcp k c c' l l' hR hI i (ext_of_col hR hI hi)⟩,
    fun i hi => ⟨ext_fixed hR hI hi, hcp k c c' l l' hR hI i hi⟩⟩

end MobilityMatters.Survey.MutualVisibility.LightsSsyncNonrigid.Hull.Invariant
