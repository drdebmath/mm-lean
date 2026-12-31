module

public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.PhaseCertificateCore
public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.Bridge
public import MobilityMatters.Survey.MutualVisibility.Shared.LdBHmove
public import MobilityMatters.Survey.MutualVisibility.Shared.DupLdSeg

@[expose] public section

/-!
# Mutual visibility, fat robots ([Bhagat2024Fat]): `horizontal move` in global coordinates

Shared by `PhaseCertLookS1Lead.ld_hm_glob` and `PhaseCertS2LookPreLead.lp_hm_glob`, which had the
same proof.

| source | Lean name | status |
|---|---|---|
| [Bhagat2024Fat] §3.2, `horizontal move` goes only up to a higher seen `pivot` (global coordinates) | `hm_glob` | PROVED |

Imports: `PhaseCertificateCore`, `Bridge`, `Shared.LdBHmove`, `Shared.DupLdSeg`.
-/

namespace MobilityMatters.Survey.MutualVisibility.Shared

open MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Common MobilityMatters.Plane
open MobilityMatters.Survey.MutualVisibility.Models
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Program
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PhaseCertificate

/-- `horizontal move` moves only towards a higher seen `pivot`, in global coordinates. -/
theorem hm_glob {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (p : P) (V : Finset (P × Col))
    (h : (gRule σ p cHmove V).2 ≠ p) : ∃ x ∈ oth p V, x.2 = cPivot ∧ p 1 < x.1 1 := by
  change flipX σ (bRule (flipX σ p) cHmove (flipO σ V)).2 ≠ p at h
  rw [b_hmove] at h
  have h2 : (hmoveRule (flipX σ p) (flipO σ V)).2 ≠ flipX σ p := by
    intro he
    apply h
    rw [he, Bridge.fb_flip_flip hσ]
  obtain ⟨x, hx, hxc, hxy⟩ := ld_hm_move _ _ h2
  obtain ⟨x', hx', rfl⟩ := oth_flip hσ hx
  refine ⟨x', hx', hxc, ?_⟩
  have h3 : (flipX σ p) 1 < (flipX σ x'.1) 1 := hxy
  rwa [flip_apply1, flip_apply1] at h3

end MobilityMatters.Survey.MutualVisibility.Shared
