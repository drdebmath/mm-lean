module

public import MobilityMatters.Survey.UniformCircleFormation.Shared.CautiousRadialDisk

@[expose] public section

/-!
# Disk and rays during a radial cautious move

| Source | Lean name | Status |
| --- | --- | --- |
| Flocchini2017Uniform, Lemmas 5.3.3, 5.3.8–5.3.9 | `cautious_radial_disk` | PROVED |

Proof notes. `cautious_job_cases` gives the two branches. Outward (Move All to SEC): external
points stay (their foot is themselves), so `ft_sed_super` fixes the disk. Inward (walkers to
`SEC/3`): every internal point is a walker, so the non-moving points are the footprints outside the
walker class `W (footSet I)`; that class is movable (`RulesOk.walker_movable`, or empty by
`walker_none`), so the non-moving points already have the disk of `I`. Each point moves on its own
ray by a positive factor, with distance a convex combination of values in `[R/3, R]`.

The proof is `cautious_radial_disk_shared` in `Shared/CautiousRadialDisk` (task #7057);
this is a thin application.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

noncomputable section

/-- Radial motion on the entry tracks fixes the smallest enclosing disk, the feet and the rays. -/
theorem cautious_radial_disk {n : ℕ} (hn : 5 ≤ n) {W : WalkerRule} {Fs : FinishRule}
    (hR : RulesOk W Fs n) (a b : Fin n → P) (dir : Bool) (movers : Finset (Fin n))
    (hai : Function.Injective a)
    (hjob : cautiousJob W Fs (Finset.univ.image a) = some (dir, movers.image a))
    (htrack : ∀ i, b i ∈ cautiousTrack (Finset.univ.image a) a dir movers i) :
    let I := Finset.univ.image a
    let S := Finset.univ.image b
    center S = center I ∧ radius S = radius I ∧
      (∀ i ∈ movers, foot S (b i) = foot I (a i) ∧ antiFoot S (b i) = antiFoot I (a i)) ∧
      (∀ i ∉ movers, b i = a i) ∧
      ¬ IsCentral S ∧ ¬ IsHalfDisk S ∧ ¬ IsCoRadial S ∧
      (∀ i j, i ≠ j → ¬ SameRay ℝ (b i - center S) (b j - center S)) ∧
      Function.Injective b ∧
      (∀ i, ∃ t : ℝ, 0 < t ∧ b i - center I = t • (a i - center I)) ∧
      (∀ i, radius I / 3 ≤ dist (b i) (center I) ∧ dist (b i) (center I) ≤ radius I) :=
  cautious_radial_disk_shared hn hR a b dir movers hai hjob htrack

end

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
