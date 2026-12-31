module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhases
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleLookCentral
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleLookHalfDisk
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleLookCoRadial
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleLookDefs

@[expose] public section

/-!
# ASYNC uniform circle formation: Central, Half-disk and Co-radial paths

| Source | Lean name | Status |
| --- | --- | --- |
| Flocchini2017Uniform, Lemmas 5.3.5–5.3.6, pp. 59–63 | `early_look_or_entry` | PROVED |

The proof is the case analysis at the all-idle start (time 0, frozen, distinct positions by the
disjoint paths): a Regular or Pre-regular start is a `MatchingEntry` at 0; a start that is not
Central, Half-disk or Co-radial is an `InnerDiskEntry` at 0 (all paths are points, on distinct
rays because the set is not Co-radial); the Central, Half-disk and Co-radial starts are
`central_look_or_entry` (#988, Lemma 5.3.6), `halfDisk_look_or_entry` (#987, Lemma 5.3.6) and
`coRadial_look_or_entry` (#986, Lemma 5.3.5), still stubs.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

noncomputable section

/-- Before the first entry to the inner-disk or matching phase, early moves are safe. -/
theorem early_look_or_entry {n : ℕ} (hn : 5 ≤ n) {W : WalkerRule} {Fs : FinishRule}
    {Cr : CritRule} {tg : View .none → P} (r : PlaneEventRun axes_async (localAlgo n tg))
    (path : ℕ → Fin n → Set P) (hpath : LookPathLaws r W Fs Cr path)
    (t : ℕ) (hD : ∀ s ≤ t, ∀ i j, i ≠ j → Disjoint (path s i) (path s j)) :
    LookPathsSafe r path t ∨ ∃ u ≤ t, InnerDiskEntry r path u ∨ MatchingEntry r u := by
  have hidle0 : ∀ i, (r.state 0).phase i = .idle := fun _ => rfl
  have hF0 : FrozenAt r 0 := by
    intro i
    rw [hidle0 i]
    trivial
  have hsing0 : ∀ i, path 0 i = {r.posAt 0 i} := fun i => hpath.idle 0 i (hidle0 i)
  have hne0 : ∀ i j, i ≠ j → r.posAt 0 i ≠ r.posAt 0 j := by
    intro i j hij heq
    have h := hD 0 (Nat.zero_le t) i j hij
    rw [hsing0 i, hsing0 j, heq] at h
    exact Set.disjoint_singleton.mp h rfl
  by_cases hreg : IsRegular (cfgAt r 0)
  · exact Or.inr ⟨0, Nat.zero_le t, Or.inr ⟨hF0, Or.inl hreg⟩⟩
  by_cases hpre : IsPreRegular (cfgAt r 0)
  · exact Or.inr ⟨0, Nat.zero_le t, Or.inr ⟨hF0, Or.inr hpre⟩⟩
  by_cases hcen : IsCentral (cfgAt r 0)
  · exact central_look_or_entry hn r path hpath.pos_mem hpath.idle hpath.frozen hpath.shrink
      hpath.fresh hpath.moving hpath.looked 0 t (Nat.zero_le t) hF0 hreg hpre hcen hD
  by_cases hhalf : IsHalfDisk (cfgAt r 0)
  · exact halfDisk_look_or_entry hn r path hpath.pos_mem hpath.idle hpath.frozen hpath.shrink
      hpath.fresh hpath.moving hpath.looked 0 t (Nat.zero_le t) hF0 hreg hpre hcen hhalf hD
  by_cases hco : IsCoRadial (cfgAt r 0)
  · exact coRadial_look_or_entry hn r path hpath.pos_mem hpath.idle hpath.frozen hpath.shrink
      hpath.fresh hpath.moving hpath.looked 0 t (Nat.zero_le t) hF0 hreg hpre hcen hhalf hco hD
  refine Or.inr ⟨0, Nat.zero_le t, Or.inl ⟨hreg, hpre, hcen, hhalf, hco,
    fun i => Or.inl (hsing0 i), ?_⟩⟩
  intro i j hij x hx y hy
  rw [hsing0 i, Set.mem_singleton_iff] at hx
  rw [hsing0 j, Set.mem_singleton_iff] at hy
  subst hx
  subst hy
  intro hray
  exact hco ⟨r.posAt 0 i, Finset.mem_image_of_mem _ (Finset.mem_univ i),
    r.posAt 0 j, Finset.mem_image_of_mem _ (Finset.mem_univ j), hne0 i j hij, hray⟩

end

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
