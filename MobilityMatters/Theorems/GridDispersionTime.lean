module

public import MobilityMatters.Graphs.Dynamics

@[expose] public section

/-!
# A geometric lower bound for dispersion from a grid corner

Linkage (audit task 327): class (b), a supporting lemma file. The bridge to the generated
dispersion rows is `Survey/Dispersion/GridTimeBridge.lean`; it is also imported by
`Survey/Dispersion/GridTimeLower.lean`. Catalogue records of the bridge's
`obligation_lb_Kshemkalyani2020Grids_{grid,crash_grid,crash_grid_oriented}_0_sourceMovement`
(over the movement relaxation):
`dispersion/grid/lower_bound/Kshemkalyani2020Grids#20bd37b394b989cbd9ab3977716ee9bc71cac4e2d3d3eb78dd83802448ed4548`,
`dispersion/crash-grid/lower_bound/Kshemkalyani2020Grids#56f136487243e9312f3c4e651910542238d78f9b35ba166ffcd018d7f53e4adc`,
`dispersion/crash-grid-oriented/lower_bound/Kshemkalyani2020Grids#56f136487243e9312f3c4e651910542238d78f9b35ba166ffcd018d7f53e4adc`.

These statements quantify over arbitrary trajectories, independently of any
algorithm, scheduler, memory, or communication model. A round permits a stay
or one edge of the project's `Graphs.gridGraph`. Injectivity is dispersion.
-/

namespace MobilityMatters.GridDispersionTime

open MobilityMatters.Graphs

/-- The exact grid edge-or-stay condition implies a one-round upper bound on
both coordinates. No wraparound edge is available in `gridGraph`. -/
theorem grid_step_coordinate_bounds {s : ℕ} {u v : Fin s × Fin s}
    (h : u = v ∨ (gridGraph s s).Adj u v) :
    v.1.val ≤ u.1.val + 1 ∧ v.2.val ≤ u.2.val + 1 := by
  rcases h with h | h
  · subst v
    constructor <;> omega
  · change
      (u.1.val = v.1.val ∧
        (u.2.val + 1 = v.2.val ∨ v.2.val + 1 = u.2.val)) ∨
      (u.2.val = v.2.val ∧
        (u.1.val + 1 = v.1.val ∨ v.1.val + 1 = u.1.val)) at h
    constructor <;> omega

/-- Every robot starting at the corner has both coordinates at most the
elapsed number of rounds. Expressing the corner by coordinate values avoids
requiring a positive grid side when the team is empty. -/
theorem coordinates_le_time {k s : ℕ}
    (x : ℕ → Fin k → Fin s × Fin s)
    (hcorner : ∀ i, (x 0 i).1.val = 0 ∧ (x 0 i).2.val = 0)
    (hstep : ∀ t i, x t i = x (t + 1) i ∨
      (gridGraph s s).Adj (x t i) (x (t + 1) i))
    (t : ℕ) (i : Fin k) :
    (x t i).1.val ≤ t ∧ (x t i).2.val ≤ t := by
  induction t with
  | zero =>
      obtain ⟨h₁, h₂⟩ := hcorner i
      constructor <;> omega
  | succ t ih =>
      obtain ⟨h₁, h₂⟩ := grid_step_coordinate_bounds (hstep t i)
      obtain ⟨ih₁, ih₂⟩ := ih
      constructor <;> omega

/-- An injective configuration at time `T` embeds the whole team into
`Fin (T + 1) × Fin (T + 1)`, so at most `(T + 1)^2` robots can disperse. -/
theorem card_le_square_time {k s T : ℕ}
    (x : ℕ → Fin k → Fin s × Fin s)
    (hcorner : ∀ i, (x 0 i).1.val = 0 ∧ (x 0 i).2.val = 0)
    (hstep : ∀ t i, x t i = x (t + 1) i ∨
      (gridGraph s s).Adj (x t i) (x (t + 1) i))
    (hdisp : Function.Injective (x T)) :
    k ≤ (T + 1) ^ 2 := by
  have hbound := coordinates_le_time x hcorner hstep T
  let f : Fin k → Fin (T + 1) × Fin (T + 1) := fun i =>
    (⟨(x T i).1.val, Nat.lt_succ_of_le (hbound i).1⟩,
     ⟨(x T i).2.val, Nat.lt_succ_of_le (hbound i).2⟩)
  have hf : Function.Injective f := by
    intro i j hij
    apply hdisp
    apply Prod.ext
    · apply Fin.ext
      exact congrArg (fun p : Fin (T + 1) × Fin (T + 1) => p.1.val) hij
    · apply Fin.ext
      exact congrArg (fun p : Fin (T + 1) × Fin (T + 1) => p.2.val) hij
  have hcard := Fintype.card_le_of_injective f hf
  simpa only [Fintype.card_prod, Fintype.card_fin, pow_two] using hcard

/-- The square-root lower bound, with an explicit constant and the small-team
exception excluded: every dispersed trajectory with `k ≥ 4` takes at least
`Nat.sqrt k / 2` rounds (expressed without natural-number division). -/
theorem sqrt_le_two_mul_time {k s T : ℕ}
    (x : ℕ → Fin k → Fin s × Fin s)
    (hcorner : ∀ i, (x 0 i).1.val = 0 ∧ (x 0 i).2.val = 0)
    (hstep : ∀ t i, x t i = x (t + 1) i ∨
      (gridGraph s s).Adj (x t i) (x (t + 1) i))
    (hdisp : Function.Injective (x T))
    (hk : 4 ≤ k) :
    Nat.sqrt k ≤ 2 * T := by
  have hcard := card_le_square_time x hcorner hstep hdisp
  have hsqrt : Nat.sqrt k ≤ T + 1 := by
    simpa only [Nat.sqrt_eq'] using Nat.sqrt_le_sqrt hcard
  have hT : 1 ≤ T := by
    by_contra h
    have hz : T = 0 := by omega
    have hkone : k ≤ 1 := by simpa [hz] using hcard
    omega
  omega

/-- In the full square instance `k = s*s`, dispersion from the corner needs
` s ≤ 2*T` whenever the side has length at least two. -/
theorem square_instance_lower_bound {s T : ℕ}
    (x : ℕ → Fin (s * s) → Fin s × Fin s)
    (hcorner : ∀ i, (x 0 i).1.val = 0 ∧ (x 0 i).2.val = 0)
    (hstep : ∀ t i, x t i = x (t + 1) i ∨
      (gridGraph s s).Adj (x t i) (x (t + 1) i))
    (hdisp : Function.Injective (x T))
    (hs : 2 ≤ s) :
    s ≤ 2 * T := by
  have hk : 4 ≤ s * s := by nlinarith
  simpa only [Nat.sqrt_eq] using
    sqrt_le_two_mul_time x hcorner hstep hdisp hk

/-- A literal `(0,0)` start on a nonempty grid supplies the coordinate-corner
hypothesis of the counting theorem. This is the graph-step formulation with
an explicit corner node, for direct use by execution models. -/
theorem card_le_square_time_of_corner {k s T : ℕ} (hs : 0 < s)
    (x : ℕ → Fin k → Fin s × Fin s)
    (hcorner : ∀ i, x 0 i = (⟨0, hs⟩, ⟨0, hs⟩))
    (hstep : ∀ t i, x t i = x (t + 1) i ∨
      (gridGraph s s).Adj (x t i) (x (t + 1) i))
    (hdisp : Function.Injective (x T)) :
    k ≤ (T + 1) ^ 2 := by
  apply card_le_square_time x ?_ hstep hdisp
  intro i
  rw [hcorner i]
  exact ⟨rfl, rfl⟩

end MobilityMatters.GridDispersionTime
