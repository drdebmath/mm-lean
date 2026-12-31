module

public import MobilityMatters.Techniques.GraphDFS.CoverDFSSim5

@[expose] public section

/-!
# The covering DFS, simulation (6): the outcome of the decision of a free agent
-/

namespace MobilityMatters.Survey.Dispersion.CoverSim

open Classical
open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Survey.Dispersion.CoverDFS
open MobilityMatters.Survey.Dispersion.CoverAbs

variable {n D k : ℕ}

section r3
variable (C : Ctx n D k) (σ : LS n D k)

/-- The free record after the decision, with the group's new data. -/
def grp0 (mode base cnt : ℕ) (lcH ptr : Option ℕ) (dep : Option (Option ℕ)) : St :=
  { clk := 0, mode := mode, base := base, cnt := cnt, lcH := lcH, ptr := ptr, dep := dep }

/-- Under the structural invariant SInv C σ, the outcome of the rule for a free agent i (not settled: σ.home i = none) in the round ≡ 3 configuration of the cycle of σ is the group decision free3 applied to the head: the head degree C.G.degree σ.head, its arrival ports arrN D (C.G.rev σ.head), the agent itself (C.lab i, recR C σ 3 i) and the multiset of co-located agents (obs C (posR C σ 3) (recR C σ 3) i). The round ≡ 3 configuration places a free agent on the head (posR) with record recR; rule_free (with set_recR_free and clk_recR) reduces out to free3, which is the decision the group makes at the end of the scan/tour batch. -/
theorem out_free_unfold (hI : SInv C σ) {i : Fin k} (hi : σ.home i = none) :
    out C (posR C σ 3) (recR C σ 3) i = free3 (C.G.degree σ.head) (arrN D (C.G.rev σ.head))
      (C.lab i, recR C σ 3 i) (obs C (posR C σ 3) (recR C σ 3) i) := by
  unfold out
  rw [rule_free (set_recR_free C σ hi 3) 3 (clk_recR C σ 3 (by omega) i)]
  simp only [OfNat.ofNat_ne_zero, ↓reduceIte, Nat.reduceEqDiff, posR3_free C σ hi]

/-- **A forward move**. -/
theorem out_free_fwd (hI : SInv C σ) (hm : σ.mode = .scan) {i : Fin k} (hi : σ.home i = none)
    {q : Fin D} (hq : CoverAbs.minU C σ = some q) :
    out C (posR C σ 3) (recR C σ 3) i =
      if ¬ First σ ∧ rank C σ i = 0 then
        (mkSet 0 (some (C.G.rev σ.head q).val) (oN σ.lcH) false, .leave q.val)
      else (grp0 (if σ.F = σ.cnt + 1 then 2 else 1) 0 (if First σ then σ.cnt + 1 else σ.cnt)
          none none none, .leave q.val) := by
  obtain ⟨hF, hrk, -⟩ := free_inputs C σ hI hi
  obtain ⟨f1, f2, f3, f4, f5, f6, -, -, -⟩ := recR3_free_fields C σ hi
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9⟩ := recR3_free_rest C σ hi
  rw [out_free_unfold C σ hI hi]
  unfold free3
  simp only [hF, hrk, sOf_free C σ hi, minU_free C σ hI hm hi, hq, Option.map_some,
    firstOf_s0, f1, hm, modeCode, ↓reduceIte, arrN_val, f4]
  by_cases hfi : First σ
  · simp only [hfi, decide_true, Bool.true_eq_false, false_and, ↓reduceIte, not_true_eq_false]
    simp [grp0, tick, f3, f6, g1, g2, g3, g4, g5, g6, g7, g8, g9]
  · simp only [hfi, decide_false, true_and, ↓reduceIte, not_false_eq_true]
    by_cases hr : rank C σ i = 0
    · simp [hr]
    · simp [hr, grp0, tick, f3, f6, g1, g2, g3, g4, g5, g6, g7, g8, g9]

/-- **The scan of the head is over: a backward move.** -/
theorem out_free_bwd (hI : SInv C σ) (hm : σ.mode = .scan) {i : Fin k} (hi : σ.home i = none)
    (hq : CoverAbs.minU C σ = none) (hle : deg C σ.head ≤ σ.base + σ.W) {b : Fin D}
    (hb : upPort σ = some b) :
    out C (posR C σ 3) (recR C σ 3) i =
      (grp0 1 ((C.G.rev σ.head b).val + 1) σ.cnt (some (C.G.rev σ.head b).val) (oN σ.ptr)
        (if σ.occ σ.head then none else some (oN σ.lcH)), .leave b.val) := by
  obtain ⟨hF, hrk, -⟩ := free_inputs C σ hI hi
  obtain ⟨f1, f2, f3, f4, f5, f6, -, -, -⟩ := recR3_free_fields C σ hi
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9⟩ := recR3_free_rest C σ hi
  have hpar := parOf_s0 C σ hI (gpH ((C.lab i, recR C σ 3 i) ::ₘ obs C (posR C σ 3) (recR C σ 3) i))
    (fun ho => gpH_of C σ hI hi (Or.inr (by unfold LS.e; rw [if_neg ho])) ho)
  rw [hb] at hpar
  rw [out_free_unfold C σ hI hi]
  unfold free3
  simp only [hF, hrk, sOf_free C σ hi, minU_free C σ hI hm hi, hq, Option.map_none,
    f1, hm, modeCode, ↓reduceIte, eOf_s0, f2]
  have hle' : deg C σ.head ≤ σ.base + (σ.F - σ.e) := hle
  simp only [hle', ↓reduceIte, hpar, oN, Option.map_some, arrN_val]
  by_cases ho : σ.occ σ.head
  · simp [ho, grp0, tick, f3, f4, f5, f6, g1, g2, g3, g4, g5, g6, g7, g8, g9, oN]
  · simp [ho, grp0, tick, f3, f4, f5, f6, g1, g2, g3, g4, g5, g6, g7, g8, g9, oN]

/-- **The scan of the root is over** (no parent port): the group stays. -/
theorem out_free_stuck (hI : SInv C σ) (hm : σ.mode = .scan) {i : Fin k} (hi : σ.home i = none)
    (hq : CoverAbs.minU C σ = none) (hle : deg C σ.head ≤ σ.base + σ.W)
    (hb : upPort σ = none) :
    out C (posR C σ 3) (recR C σ 3) i =
      (grp0 1 σ.base σ.cnt (oN σ.lcH) (oN σ.ptr) none, .stay) := by
  obtain ⟨hF, hrk, -⟩ := free_inputs C σ hI hi
  obtain ⟨f1, f2, f3, f4, f5, f6, -, -, -⟩ := recR3_free_fields C σ hi
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9⟩ := recR3_free_rest C σ hi
  have hpar := parOf_s0 C σ hI (gpH ((C.lab i, recR C σ 3 i) ::ₘ obs C (posR C σ 3) (recR C σ 3) i))
    (fun ho => gpH_of C σ hI hi (Or.inr (by unfold LS.e; rw [if_neg ho])) ho)
  rw [hb] at hpar
  rw [out_free_unfold C σ hI hi]
  unfold free3
  simp only [hF, hrk, sOf_free C σ hi, minU_free C σ hI hm hi, hq, Option.map_none,
    f1, hm, modeCode, ↓reduceIte, eOf_s0, f2]
  have hle' : deg C σ.head ≤ σ.base + (σ.F - σ.e) := hle
  simp only [hle', ↓reduceIte, hpar, oN, Option.map_none]
  simp [grp0, tick, f1, f2, f3, f4, f5, f6, g1, g2, g3, g4, g5, g6, g7, g8, g9, oN, hm, modeCode]

/-- **The scan goes on.** -/
theorem out_free_cont (hI : SInv C σ) (hm : σ.mode = .scan) {i : Fin k} (hi : σ.home i = none)
    (hq : CoverAbs.minU C σ = none) (hle : ¬ deg C σ.head ≤ σ.base + σ.W) :
    out C (posR C σ 3) (recR C σ 3) i =
      (grp0 1 (σ.base + σ.W) σ.cnt (oN σ.lcH) (oN σ.ptr) none, .stay) := by
  obtain ⟨hF, hrk, -⟩ := free_inputs C σ hI hi
  obtain ⟨f1, f2, f3, f4, f5, f6, -, -, -⟩ := recR3_free_fields C σ hi
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9⟩ := recR3_free_rest C σ hi
  rw [out_free_unfold C σ hI hi]
  unfold free3
  simp only [hF, hrk, sOf_free C σ hi, minU_free C σ hI hm hi, hq, Option.map_none,
    f1, hm, modeCode, ↓reduceIte, eOf_s0, f2]
  have hle' : ¬ deg C σ.head ≤ σ.base + (σ.F - σ.e) := hle
  simp only [hle', ↓reduceIte]
  simp [grp0, tick, f1, f2, f3, f4, f5, f6, g1, g2, g3, g4, g5, g6, g7, g8, g9, oN, LS.W, hm,
    modeCode]

/-- **The tour goes down.** -/
theorem out_free_down (hI : SInv C σ) (hm : σ.mode ≠ .scan) {i : Fin k} (hi : σ.home i = none)
    {q : Fin D} (he : eff σ = some q) :
    out C (posR C σ 3) (recR C σ 3) i =
      (grp0 2 σ.base σ.cnt (oN σ.lcH)
        (oN (if σ.occ σ.head ∧ (σ.sd σ.head).cov = some q then (σ.sd σ.head).lcu else none))
        none, .leave q.val) := by
  obtain ⟨hF, hrk, -⟩ := free_inputs C σ hI hi
  obtain ⟨f1, f2, f3, f4, f5, f6, -, -, -⟩ := recR3_free_fields C σ hi
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9⟩ := recR3_free_rest C σ hi
  have heff := effOf_s0 C σ hm
  rw [he] at heff
  have hm1 : modeCode σ.mode ≠ 1 := by
    rcases hmm : σ.mode with _ | _ | _ <;> simp_all [modeCode]
  have hm23 : modeCode σ.mode = 2 ∨ modeCode σ.mode = 3 := by
    rcases hmm : σ.mode with _ | _ | _ <;> simp_all [modeCode]
  rw [out_free_unfold C σ hI hi]
  unfold free3
  simp only [hF, hrk, sOf_free C σ hi, f1, f5, hm1, hm23, ↓reduceIte]
  simp only [heff]
  simp only [oN, Option.map_some]
  by_cases ho : σ.occ σ.head
  · rcases hc : (σ.sd σ.head).cov with _ | q'
    · simp [ho, hc, setRec, oN, grp0, tick, f2, f3, f4, f6, g1, g2, g3, g4, g5, g6, g7, g8, g9]
    · by_cases hqq : q' = q
      · subst hqq
        simp [ho, hc, setRec, oN, grp0, tick, f2, f3, f4, f6, g1, g2, g3, g4, g5, g6, g7, g8, g9]
      · have : (q'.val = q.val) = False := by
          apply propext; constructor
          · intro h; exact hqq (Fin.ext h)
          · intro h; exact h.elim
        simp [ho, hc, setRec, oN, grp0, tick, f2, f3, f4, f6, g1, g2, g3, g4, g5, g6, g7, g8, g9,
          this, hqq]
  · simp [ho, grp0, tick, f2, f3, f4, f6, g1, g2, g3, g4, g5, g6, g7, g8, g9, oN]

/-- **The tour goes up** (filling an empty head). -/
theorem out_free_up (hI : SInv C σ) (hm : σ.mode ≠ .scan) {i : Fin k} (hi : σ.home i = none)
    (he : eff σ = none) :
    out C (posR C σ 3) (recR C σ 3) i =
      if ¬ σ.occ σ.head ∧ rank C σ i = 0 then (mkSet 0 none none true, .stay)
      else match upPort σ with
        | some b => (grp0 3 σ.base σ.cnt (oN σ.lcH)
            (oN (if σ.occ σ.head then (σ.sd σ.head).ps else none)) none, .leave b.val)
        | none => (grp0 (modeCode σ.mode) σ.base σ.cnt (oN σ.lcH) (oN σ.ptr) none, .stay) := by
  obtain ⟨hF, hrk, -⟩ := free_inputs C σ hI hi
  obtain ⟨f1, f2, f3, f4, f5, f6, -, -, -⟩ := recR3_free_fields C σ hi
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9⟩ := recR3_free_rest C σ hi
  have heff := effOf_s0 C σ hm
  rw [he] at heff
  have hm1 : modeCode σ.mode ≠ 1 := by
    rcases hmm : σ.mode with _ | _ | _ <;> simp_all [modeCode]
  have hm23 : modeCode σ.mode = 2 ∨ modeCode σ.mode = 3 := by
    rcases hmm : σ.mode with _ | _ | _ <;> simp_all [modeCode]
  have hpar := parOf_s0 C σ hI (gpH ((C.lab i, recR C σ 3 i) ::ₘ obs C (posR C σ 3) (recR C σ 3) i))
    (fun ho => gpH_of C σ hI hi (Or.inl hm) ho)
  rw [out_free_unfold C σ hI hi]
  unfold free3
  simp only [hF, hrk, sOf_free C σ hi, f1, f5, hm1, hm23, ↓reduceIte]
  simp only [heff, hpar]
  by_cases ho : σ.occ σ.head
  · simp only [ho, ↓reduceIte, Option.isNone_some, Bool.false_eq_true, false_and, not_true_eq_false]
    rcases hu : upPort σ with _ | b
    · simp [grp0, tick, f1, f2, f3, f4, f5, f6, g1, g2, g3, g4, g5, g6, g7, g8, g9, oN]
    · simp [grp0, tick, f1, f2, f3, f4, f5, f6, g1, g2, g3, g4, g5, g6, g7, g8, g9, oN, setRec, ho]
  · simp only [ho, ↓reduceIte, Option.isNone_none, true_and, not_false_eq_true]
    by_cases hr : rank C σ i = 0
    · simp [hr, oN]
    · simp only [hr, ↓reduceIte]
      rcases hu : upPort σ with _ | b
      · simp [grp0, tick, f1, f2, f3, f4, f5, f6, g1, g2, g3, g4, g5, g6, g7, g8, g9, oN]
      · simp [grp0, tick, f1, f2, f3, f4, f5, f6, g1, g2, g3, g4, g5, g6, g7, g8, g9, oN]

end r3

end MobilityMatters.Survey.Dispersion.CoverSim
