module

public import MobilityMatters.Techniques.GraphDFS.CoverDFSSim4

@[expose] public section

/-!
# The covering DFS, simulation (5): the decision of a free agent in the round `≡ 3`
-/

namespace MobilityMatters.Survey.Dispersion.CoverSim

open Classical
open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Survey.Dispersion.CoverDFS
open MobilityMatters.Survey.Dispersion.CoverAbs

variable {n D k : ℕ}

section r3
variable (C : Ctx n D k) (σ : LS n D k)

/-- All the fields of a free record in the round `≡ 3` but the probe fields. -/
theorem recR3_free_rest {a : Fin k} (h : σ.home a = none) :
    (recR C σ 3 a).clk = 3 ∧ (recR C σ 3 a).par = none ∧ (recR C σ 3 a).ps = none ∧
    (recR C σ 3 a).lc = none ∧ (recR C σ 3 a).cov = none ∧ (recR C σ 3 a).lcu = none ∧
    (recR C σ 3 a).pu = none ∧ (recR C σ 3 a).stp = false ∧ (recR C σ 3 a).dep = none := by
  rw [recR3_free C σ h]
  rcases probePort C σ a with _ | p <;> simp [grpRec]

/-- A free agent has rank `0` among the free agents exactly when it is the free agent of smallest
label, `minFree`. Used in `CoverDFSSim8` to identify the rank-`0` agent with `minFree`. -/
theorem rank_zero_iff_minFree {i : Fin k} (hi : σ.home i = none) :
    rank C σ i = 0 ↔ minFree C σ = some i := by
  have hF : 0 < σ.F := Finset.card_pos.2 ⟨i, by simp [LS.freeS, hi]⟩
  obtain ⟨a0, ha0⟩ := minFree_some (C := C) hF
  obtain ⟨h1, h2⟩ := minFree_spec ha0
  rw [ha0]
  unfold rank
  rw [rank_zero_iff C σ.freeS (by simp [LS.freeS, hi]) (by simp [LS.freeS, h1])
    (fun b hb => h2 b (by simpa [LS.freeS] using hb))]
  constructor
  · rintro rfl; rfl
  · intro h; exact (Option.some.inj h).symm

/-- The free agents' decision, computed: the common inputs. -/
theorem free_inputs (hI : SInv C σ) {i : Fin k} (hi : σ.home i = none) :
    Fc ((C.lab i, recR C σ 3 i) ::ₘ obs C (posR C σ 3) (recR C σ 3) i) = σ.F ∧
    rk (C.lab i, recR C σ 3 i) ((C.lab i, recR C σ 3 i) ::ₘ obs C (posR C σ 3) (recR C σ 3) i) =
      rank C σ i ∧
    posR C σ 3 i = σ.head :=
  ⟨Fc_conf C σ 3 (Or.inr rfl) hi, rk_conf C σ 3 (Or.inr rfl) hi, posR3_free C σ hi⟩

/-- The abstract decision `firstOf` of the head's settler record (the record rebuilt with `setRec` in
round `≡ 3` if the head is occupied, none otherwise) is the Boolean of the abstract predicate
`First σ`. Used in `CoverDFSSim6`. -/
theorem firstOf_s0 :
    firstOf (if σ.occ σ.head then
        some (setRec C σ σ.head 3 (σ.sd σ.head).lcu ((pre C σ).sd σ.head).stp) else none) =
      decide (First σ) := by
  unfold firstOf First
  by_cases ho : σ.occ σ.head
  · rw [if_pos ho]
    rcases hc : (σ.sd σ.head).cov with _ | q <;> simp [setRec, oN, hc, ho]
  · rw [if_neg ho]; simp [ho]

/-- The number `eOf` of free agents that stay on the head, read off the head's settler record
(rebuilt with `setRec` in round `≡ 3`), is the abstract count `σ.e`. Used in `CoverDFSSim6`. -/
theorem eOf_s0 :
    eOf (if σ.occ σ.head then
        some (setRec C σ σ.head 3 (σ.sd σ.head).lcu ((pre C σ).sd σ.head).stp) else none) =
      σ.e := by
  unfold eOf LS.e
  by_cases ho : σ.occ σ.head
  · rw [if_pos ho, if_pos ho]; rfl
  · rw [if_neg ho, if_neg ho]; rfl

/-- The parent port `parOf` of the head, read off the head's settler record (rebuilt with `setRec`
in round `≡ 3`) and the coverer's port `pH` (valid when the head is empty), is the abstract
`upPort σ` as an `oN` option. Used in `CoverDFSSim6`. -/
theorem parOf_s0 (hI : SInv C σ) (pH : Option ℕ)
    (hpH : ¬ σ.occ σ.head → pH = oN (σ.lpar σ.head)) :
    parOf (if σ.occ σ.head then
        some (setRec C σ σ.head 3 (σ.sd σ.head).lcu ((pre C σ).sd σ.head).stp) else none) pH =
      oN (upPort σ) := by
  unfold parOf upPort
  by_cases ho : σ.occ σ.head
  · rw [if_pos ho, if_pos ho]; rfl
  · rw [if_neg ho, if_neg ho]; exact hpH ho

/-- Outside the scan mode, the pointer `effOf` the tour follows at the head, computed from the head's
settler record (rebuilt with `setRec` in round `≡ 3`) and `oN σ.ptr`, is `oN (eff σ)`. Used in
`CoverDFSSim6`. -/
theorem effOf_s0 (hm : σ.mode ≠ .scan) :
    effOf (modeCode σ.mode) (if σ.occ σ.head then
        some (setRec C σ σ.head 3 (σ.sd σ.head).lcu ((pre C σ).sd σ.head).stp) else none)
        (oN σ.ptr) = oN (eff σ) := by
  unfold effOf eff
  rcases hmm : σ.mode with _ | _ | _
  · exact absurd hmm hm
  · simp only [modeCode, ↓reduceIte]
    by_cases ho : σ.occ σ.head
    · rw [if_pos ho, if_pos ho]; rfl
    · rw [if_neg ho, if_neg ho]
  · simp [modeCode]

/-- The `gpH` of the free agents, when the head is empty, in a cycle where some free agent did
not probe. -/
theorem gpH_of (hI : SInv C σ) {i : Fin k} (hi : σ.home i = none)
    (hnp : σ.mode ≠ .scan ∨ σ.e = 1) (ho : ¬ σ.occ σ.head) :
    gpH ((C.lab i, recR C σ 3 i) ::ₘ obs C (posR C σ 3) (recR C σ 3) i) =
      oN (σ.lpar σ.head) := by
  rcases hnp with hnp | hnp
  · exact gpH_free C σ hI ho hi hi (probePort_none_of_ne C σ hnp i)
  · have hF : 0 < σ.F := Finset.card_pos.2 ⟨i, by simp [LS.freeS, hi]⟩
    obtain ⟨j, hjS, hjr⟩ := rank_surj C σ.freeS 0 hF
    have hj : σ.home j = none := by simpa [LS.freeS] using hjS
    refine gpH_free C σ hI ho hi hj ?_
    rw [probePort_none_iff]
    rintro ⟨-, h, -⟩
    unfold rank at h; omega

end r3

end MobilityMatters.Survey.Dispersion.CoverSim
