module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleLookCentralHalfGeometry
public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularSED3
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleCoRadialResidual
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleCentralHalfCoRadialRadialStep

@[expose] public section

/-!
| Source | Lean name | Status |
| --- | --- | --- |
| Flocchini2017Uniform, Lemma 5.3.5, pp. 59–60 | `centralHalf_coRadial_radial_prefix` | PROVED (via subtasks #1301, #1302, both proved) |

Proof notes. Induction from the exit on the invariant `CHRInv`
(`AsyncCircleCentralHalfCoRadialRadialInv`): it holds at the exit (`chr_inv_start`), each event
keeps it or produces an entry (`chr_inv_step`), and at time `t` the next Look is safe or the turn
is ready (`chr_inv_safe`). The invariant covers the radial transfer in flight that #1037 added to
`CentralHalfExit` and the second-gate transfers it can overlap with.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

noncomputable section

/-- Geometry of the side into which the unstarted Half-disk turn was sent. -/
def CentralHalfTurnSide {n : ℕ} (S : Finset P) (x : Fin n → P) (s : Fin n) (A : Set P) : Prop :=
  ∃ w : P, w ≠ 0 ∧ cross w (x s - center S) = 0 ∧
    (∃ a b, Antipodal S (x a) (x b) ∧ cross w (x a - center S) = 0) ∧
    (∃ k, 0 < cross w (x k - center S) ∧ ∀ j, 0 < cross w (x j - center S) → j = k) ∧
    ∀ q ∈ A, SameRay ℝ (x s - center S) (q - center S) ∨
      (0 < cross w (q - center S) ∧ theta S (x s) q ≤ Real.pi / 3)

/-- The Co-radial configuration after private paths cease to require the first gate.
The possible original turn is still waiting at its original endpoint. -/
def CentralHalfTurnReady {n : ℕ} {tg : View .none → P}
    (r : PlaneEventRun axes_async (localAlgo n tg)) (path : ℕ → Fin n → Set P) (u : ℕ) : Prop :=
  let S := cfgAt r u
  let x := r.posAt u
  let p := path u
  IsCoRadial S ∧ ¬ IsHalfDisk S ∧ 0 < radius S ∧
    (∃ i, InSED3 S (x i)) ∧
    (∃ a b, Antipodal S (x a) (x b)) ∧
    (∀ i q, q ∈ p i → q ≠ center S) ∧
    (∀ i j, i ≠ j → ∀ q ∈ p i, ∀ z ∈ p j,
      SameRay ℝ (q - center S) (z - center S) →
      SameRay ℝ (x i - center S) (q - center S) ∧
      SameRay ℝ (x j - center S) (z - center S)) ∧
    ((∀ i, p i = {x i}) ∨
      ∃ s, (∀ i, i ≠ s → p i = {x i}) ∧ ClosestCoRadial S (x s) ∧
        p s ⊆ {q | InSED3 S q} ∧ CentralHalfTurnSide S x s (p s) ∧
        ∀ q ∈ p s, SameRay ℝ (x s - center S) (q - center S) → q = x s)

/-- Before ordinary Co-radial turns are needed, Looks are safe, an entry has occurred,
or a Co-radial configuration with just the possible unstarted Half-disk turn is available. -/
theorem centralHalf_coRadial_radial_prefix {n : ℕ} (hn : 5 ≤ n) {W : WalkerRule} {Fs : FinishRule}
    {Cr : CritRule} {tg : View .none → P} (r : PlaneEventRun axes_async (localAlgo n tg))
    (path : ℕ → Fin n → Set P) (laws : CentralHalfPathLaws r W Fs Cr path)
    (start t : ℕ) (hst : start ≤ t)
    (hD : ∀ u ≤ t, ∀ i j, i ≠ j → Disjoint (path u i) (path u j))
    (hstart : CentralHalfExit r path start) (hco : IsCoRadial (cfgAt r start))
    (regular_onSEC : ∀ {S : Finset P} {a b : P},
      a ∈ S → b ∈ S → Antipodal S a b → ¬ IsHalfDisk S → IsRegular S →
        ∀ q ∈ S, OnSEC S q) :
    centralHalfSafe r path t ∨
      (∃ u ≤ t, centralHalfEntry r path u) ∨
      ∃ u, start ≤ u ∧ u ≤ t ∧ CentralHalfTurnReady r path u := by
  have key : ∀ k, start + k ≤ t →
      (∃ u ≤ start + k, centralHalfEntry r path u) ∨
        (∃ u, start ≤ u ∧ u ≤ start + k ∧ CentralHalfTurnReady r path u) ∨
        CHRInv r path (start + k) := by
    intro k
    induction k with
    | zero =>
      intro _
      exact Or.inr (Or.inr (chr_inv_start laws (hD start hst) hstart hco))
    | succ k ih =>
      intro hk
      rcases ih (by omega) with ⟨u, hu, he⟩ | ⟨u, hu1, hu2, hR⟩ | hI
      · exact Or.inl ⟨u, by omega, he⟩
      · exact Or.inr (Or.inl ⟨u, hu1, by omega, hR⟩)
      · rcases chr_inv_step hn laws (hD (start + k) (by omega)) (hD (start + k + 1) (by omega))
          hI regular_onSEC with hI' | he | hR
        · exact Or.inr (Or.inr hI')
        · exact Or.inl ⟨start + k + 1, le_rfl, he⟩
        · exact Or.inr (Or.inl ⟨start + k, by omega, by omega, hR⟩)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hst
  rcases key k le_rfl with ⟨u, hu, he⟩ | hR | hI
  · exact Or.inr (Or.inl ⟨u, hu, he⟩)
  · exact Or.inr (Or.inr hR)
  · rcases chr_inv_safe hn laws (hD _ le_rfl) hI regular_onSEC with hs | hR
    · exact Or.inl hs
    · exact Or.inr (Or.inr ⟨start + k, by omega, le_rfl, hR⟩)

end

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
