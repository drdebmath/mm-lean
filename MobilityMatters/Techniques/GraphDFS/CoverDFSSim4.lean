module

public import MobilityMatters.Techniques.GraphDFS.CoverDFSSim3

@[expose] public section

/-!
# The covering DFS, simulation (4): what the agents read in the round `≡ 3`
-/

namespace MobilityMatters.Survey.Dispersion.CoverSim

open Classical
open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Survey.Dispersion.CoverDFS
open MobilityMatters.Survey.Dispersion.CoverAbs

variable {n D k : ℕ}

section r3
variable (C : Ctx n D k) (σ : LS n D k)

/-- A free agent (one with no home node) stands on the head in the round `≡ 3`. It is used to show
that two free agents, or a free agent and a settler on the head, see each other in `obs`. -/
theorem posR3_free {a : Fin k} (h : σ.home a = none) : posR C σ 3 a = σ.head := by
  rw [posR_free C σ h]; simp

/-- A settled agent with home `x` stands on `x` in the round `≡ 3`. Together with `posR3_free` it
lets the settler of the head compare positions with the free agents in `minU_set`, `fwdOf_set`
and `sOf_free`. -/
theorem posR3_set {a : Fin k} {x : Fin n} (h : σ.home a = some x) : posR C σ 3 a = x := by
  rw [posR_set C σ h]; simp

/-- The record a free agent shows in the round `≡ 3`. It is the group record `grpRec σ 3` with the
probe fields filled in: if the agent probes a port `p`, it carries `p`, the reverse port and
whether the neighbour is occupied or already seen; otherwise it carries the parent port
`actPu C σ`. `recR3_free_fields` and `s2_free` are derived from it. -/
theorem recR3_free {a : Fin k} (h : σ.home a = none) :
    recR C σ 3 a = match probePort C σ a with
      | some p =>
        { grpRec σ 3 with
          pp := some p.val, rp := (C.G.rev σ.head p).val,
          ob := (decide (σ.occ (C.G.nbr σ.head p)) || decide (Seen2 C σ (C.G.nbr σ.head p))) }
      | none => { grpRec σ 3 with pH := actPu C σ } := by
  rw [recR_free C σ h]
  simp only [OfNat.ofNat_ne_zero, ↓reduceIte, Nat.reduceEqDiff]
  rcases probePort C σ a with _ | p <;> rfl

/-- The record a settled agent with home `x` shows in the round `≡ 3`: the settler record
`setRec` built from the local data of `x`. It is used in `sOf_free`. -/
theorem recR3_set {a : Fin k} {x : Fin n} (h : σ.home a = some x) :
    recR C σ 3 a = setRec C σ x 3 (σ.sd x).lcu ((pre C σ).sd x).stp := by
  rw [recR_set C σ h]; simp

/-- The fields of a free record that the decision reads. -/
theorem recR3_free_fields {a : Fin k} (h : σ.home a = none) :
    (recR C σ 3 a).mode = modeCode σ.mode ∧ (recR C σ 3 a).base = σ.base ∧
    (recR C σ 3 a).cnt = σ.cnt ∧ (recR C σ 3 a).lcH = oN σ.lcH ∧
    (recR C σ 3 a).ptr = oN σ.ptr ∧ (recR C σ 3 a).set = false ∧
    (recR C σ 3 a).pp = (probePort C σ a).map Fin.val ∧
    (recR C σ 3 a).pH = (if probePort C σ a = none then actPu C σ else none) ∧
    (recR C σ 3 a).ob = (match probePort C σ a with
      | some p => (decide (σ.occ (C.G.nbr σ.head p)) || decide (Seen2 C σ (C.G.nbr σ.head p)))
      | none => false) := by
  rw [recR3_free C σ h]
  rcases probePort C σ a with _ | p <;> simp [grpRec]

/-- What is left of a free record after the decision resets its probe fields. -/
theorem s2_free {a : Fin k} (h : σ.home a = none) :
    ({ tick (recR C σ 3 a) with pp := none, ob := false, pH := none, rp := 0 } : St) =
      grpRec σ 0 := by
  rw [recR3_free C σ h]
  rcases probePort C σ a with _ | p <;> simp [grpRec, tick]

/-- The covered children are visited exactly when a settled agent stands on them in the round
`≡ 1` or `≡ 2`. -/
theorem occ_or_seen2 (hI : SInv C σ) (w : Fin n) : (σ.occ w ∨ Seen2 C σ w) ↔ σ.vis w := by
  constructor
  · rintro (h | ⟨x, hx, hp⟩)
    · exact Or.inl h
    · unfold setPos2 at hp
      rcases hc : (σ.sd x).cov with _ | q
      · rw [hc] at hp; exact Or.inl (hp ▸ hx)
      · rw [hc] at hp
        dsimp only at hp
        by_cases hs : (σ.sd x).stp = false
        · rw [if_pos hs] at hp
          obtain ⟨-, h2, -⟩ := hI.cov x q hx hc
          rw [hp] at h2
          rcases h2 with h2 | h2
          · exact Or.inr h2
          · exact Or.inl h2
        · rw [if_neg hs] at hp; exact Or.inl (hp ▸ hx)
  · rintro (h | h)
    · exact Or.inl h
    · obtain ⟨x, q, hx, hq, hw, hs⟩ := hI.covE w h
      exact Or.inr ⟨x, hx, by rw [setPos2_of_cov C σ hq hs, hw]⟩

/-- **The unvisited probed ports**, as the free records show them. -/
theorem uSet_core (hI : SInv C σ) (hm : σ.mode = .scan) (p : ℕ) :
    (∃ b, (recR C σ 3 b).set = false ∧ (recR C σ 3 b).ob = false ∧
      (recR C σ 3 b).pp = some p) ↔ p ∈ (U C σ).image Fin.val := by
  constructor
  · rintro ⟨b, hs, hob, hpp⟩
    rcases hb : σ.home b with _ | x
    · obtain ⟨-, -, -, -, -, -, h7, -, h9⟩ := recR3_free_fields C σ hb
      rcases hpb : probePort C σ b with _ | p'
      · rw [h7, hpb] at hpp; cases hpp
      · rw [h7, hpb] at hpp
        rw [h9, hpb] at hob
        simp only [Option.map_some, Option.some.injEq] at hpp
        obtain ⟨-, h2, h3, h4⟩ := probePort_spec C σ hpb
        have hrl := rank_lt C σ.freeS b (by simp [LS.freeS, hb])
        have hv : ¬ σ.vis (C.G.nbr σ.head p') := by
          rw [← occ_or_seen2 C σ hI]
          simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at hob
          tauto
        refine Finset.mem_image.2 ⟨p', ?_, hpp⟩
        simp only [U, Finset.mem_filter, Finset.mem_univ, true_and]
        unfold LS.W LS.F
        refine ⟨by omega, ?_, h4, hv⟩
        unfold rank at h2 h3
        omega
    · rw [set_recR_set C σ hb] at hs; cases hs
  · intro hp
    obtain ⟨p', hp', rfl⟩ := Finset.mem_image.1 hp
    simp only [U, Finset.mem_filter, Finset.mem_univ, true_and] at hp'
    obtain ⟨h1, h2, h3, h4⟩ := hp'
    unfold LS.W at h2
    obtain ⟨b, hbS, hbr⟩ := rank_surj C σ.freeS (p'.val - σ.base + σ.e) (by unfold LS.F at h2; omega)
    have hb : σ.home b = none := by simpa [LS.freeS] using hbS
    have hpb : probePort C σ b = some p' := by
      unfold probePort
      have hc : σ.mode = .scan ∧ σ.e ≤ rank C σ b ∧ σ.base + (rank C σ b - σ.e) < deg C σ.head := by
        unfold rank; rw [hbr]; exact ⟨hm, by omega, by omega⟩
      rw [dif_pos hc]
      congr 1
      apply Fin.ext
      show σ.base + (rank C σ b - σ.e) = p'.val
      unfold rank; rw [hbr]; omega
    obtain ⟨-, -, -, -, -, h6, h7, -, h9⟩ := recR3_free_fields C σ hb
    refine ⟨b, h6, ?_, by rw [h7, hpb]; rfl⟩
    rw [h9, hpb]
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
    have := (occ_or_seen2 C σ hI (C.G.nbr σ.head p')).not.2 h4
    tauto

/-- `minU` read by a free agent `i` (with itself) in the round `≡ 3`. -/
theorem minU_free (hI : SInv C σ) (hm : σ.mode = .scan) {i : Fin k} (hi : σ.home i = none) :
    CoverDFS.minU ((C.lab i, recR C σ 3 i) ::ₘ obs C (posR C σ 3) (recR C σ 3) i) =
      (CoverAbs.minU C σ).map Fin.val := by
  have : CoverAbs.minU C σ = if hS : (U C σ).Nonempty then some ((U C σ).min' hS) else none := rfl
  rw [this]
  apply minU_eq
  ext p
  rw [mem_uSet, ← uSet_core C σ hI hm p]
  constructor
  · rintro ⟨a, ha, h1, h2, h3⟩
    rcases Multiset.mem_cons.1 ha with rfl | ha
    · exact ⟨i, h1, h2, h3⟩
    · obtain ⟨b, -, -, rfl⟩ := (mem_obs C _ _ i a).1 ha
      exact ⟨b, h1, h2, h3⟩
  · rintro ⟨b, h1, h2, h3⟩
    by_cases hbi : b = i
    · subst hbi; exact ⟨_, Multiset.mem_cons_self _ _, h1, h2, h3⟩
    · refine ⟨_, Multiset.mem_cons_of_mem ((mem_obs C _ _ i _).2 ⟨b, hbi, ?_, rfl⟩), h1, h2, h3⟩
      have hb : σ.home b = none := by
        rcases hb : σ.home b with _ | x
        · rfl
        · rw [set_recR_set C σ hb] at h1; cases h1
      rw [posR3_free C σ hb, posR3_free C σ hi]

/-- `minU` read by the settler `i` of the head in the round `≡ 3`. -/
theorem minU_set (hI : SInv C σ) (hm : σ.mode = .scan) {i : Fin k}
    (hi : σ.home i = some σ.head) :
    CoverDFS.minU (obs C (posR C σ 3) (recR C σ 3) i) = (CoverAbs.minU C σ).map Fin.val := by
  have : CoverAbs.minU C σ = if hS : (U C σ).Nonempty then some ((U C σ).min' hS) else none := rfl
  rw [this]
  apply minU_eq
  ext p
  rw [mem_uSet, ← uSet_core C σ hI hm p]
  constructor
  · rintro ⟨a, ha, h1, h2, h3⟩
    obtain ⟨b, -, -, rfl⟩ := (mem_obs C _ _ i a).1 ha
    exact ⟨b, h1, h2, h3⟩
  · rintro ⟨b, h1, h2, h3⟩
    have hb : σ.home b = none := by
      rcases hb : σ.home b with _ | x
      · rfl
      · rw [set_recR_set C σ hb] at h1; cases h1
    refine ⟨_, (mem_obs C _ _ i _).2 ⟨b, ?_, ?_, rfl⟩, h1, h2, h3⟩
    · rintro rfl; rw [hb] at hi; cases hi
    · rw [posR3_free C σ hb, posR3_set C σ hi]

/-- The forward move the settler `i` of `x` reads in the round `≡ 3`. -/
theorem fwdOf_set (hI : SInv C σ) {i : Fin k} {x : Fin n} (hi : σ.home i = some x) :
    fwdOf (obs C (posR C σ 3) (recR C σ 3) i) =
      if x = σ.head ∧ 0 < σ.F ∧ σ.mode = .scan then (CoverAbs.minU C σ).map Fin.val else none := by
  by_cases hex : ∃ a ∈ obs C (posR C σ 3) (recR C σ 3) i, a.2.set = false
  · obtain ⟨g, hg, hgm⟩ := fOf_prop (fun g => g.mode = modeCode σ.mode) hex (by
      intro a ha hfa
      obtain ⟨b, -, -, rfl⟩ := (mem_obs C _ _ i a).1 ha
      rcases hb : σ.home b with _ | y
      · exact (recR3_free_fields C σ hb).1
      · rw [set_recR_set C σ hb] at hfa; cases hfa)
    obtain ⟨a, ha, hfa⟩ := hex
    obtain ⟨b, hbi, hpb, rfl⟩ := (mem_obs C _ _ i a).1 ha
    have hb : σ.home b = none := by
      rcases hb : σ.home b with _ | y
      · rfl
      · rw [set_recR_set C σ hb] at hfa; cases hfa
    have hxh : x = σ.head := by
      rw [posR3_free C σ hb, posR3_set C σ hi] at hpb; exact hpb.symm
    have hF : 0 < σ.F := Finset.card_pos.2 ⟨b, by simp [LS.freeS, hb]⟩
    unfold fwdOf
    rw [hg]
    dsimp only
    rw [hgm]
    rcases hm : σ.mode with _ | _ | _
    · simp only [modeCode, ↓reduceIte, hxh, hF, and_self]
      subst hxh
      exact minU_set C σ hI hm hi
    · simp [modeCode]
    · simp [modeCode]
  · unfold fwdOf
    rw [fOf_none hex]
    rw [if_neg]
    rintro ⟨rfl, hF, -⟩
    obtain ⟨b, hb⟩ := Finset.card_pos.1 hF
    simp only [LS.freeS, Finset.mem_filter, Finset.mem_univ, true_and] at hb
    apply hex
    refine ⟨_, (mem_obs C _ _ i _).2 ⟨b, ?_, ?_, rfl⟩, set_recR_free C σ hb 3⟩
    · rintro rfl; rw [hb] at hi; cases hi
    · rw [posR3_free C σ hb, posR3_set C σ hi]

/-- The settler of the head as a free agent reads it in the round `≡ 3`. -/
theorem sOf_free {i : Fin k} (hi : σ.home i = none) :
    sOf (obs C (posR C σ 3) (recR C σ 3) i) =
      if σ.occ σ.head then
        some (setRec C σ σ.head 3 (σ.sd σ.head).lcu ((pre C σ).sd σ.head).stp)
      else none := by
  by_cases ho : σ.occ σ.head
  · rw [if_pos ho]
    obtain ⟨b, hb⟩ := ho
    apply sOf_some
    · refine ⟨_, (mem_obs C _ _ i _).2 ⟨b, ?_, ?_, rfl⟩, set_recR_set C σ hb 3⟩
      · rintro rfl; rw [hb] at hi; cases hi
      · rw [posR3_free C σ hi, posR3_set C σ hb]
    · intro a ha hs
      obtain ⟨c, -, hpc, rfl⟩ := (mem_obs C _ _ i a).1 ha
      rcases hc : σ.home c with _ | y
      · rw [set_recR_free C σ hc] at hs; cases hs
      · rw [posR3_free C σ hi, posR3_set C σ hc] at hpc
        subst hpc
        exact recR3_set C σ hc
  · rw [if_neg ho]
    apply sOf_none
    rintro ⟨a, ha, hs⟩
    obtain ⟨c, -, hpc, rfl⟩ := (mem_obs C _ _ i a).1 ha
    rcases hc : σ.home c with _ | y
    · rw [set_recR_free C σ hc] at hs; cases hs
    · rw [posR3_free C σ hi, posR3_set C σ hc] at hpc
      exact ho ⟨c, hpc ▸ hc⟩

/-- The parent port of an empty head, read by the free agents in the round `≡ 3`, when one of
them did not probe. -/
theorem gpH_free (hI : SInv C σ) (ho : ¬ σ.occ σ.head) {i : Fin k} (hi : σ.home i = none)
    {j : Fin k} (hj : σ.home j = none) (hjp : probePort C σ j = none) :
    gpH ((C.lab i, recR C σ 3 i) ::ₘ obs C (posR C σ 3) (recR C σ 3) i) =
      oN (σ.lpar σ.head) := by
  have hemp : σ.head ∈ σ.emp := by
    rcases hI.headVis with h | h
    · exact absurd h ho
    · exact h
  obtain ⟨x, q, hx, hq, hw, hs⟩ := hI.covE _ hemp
  obtain ⟨-, -, hl⟩ := hI.cov x q hx hq
  have hpu : actPu C σ = oN (σ.lpar σ.head) := by
    rw [actPu_eq C σ hI ⟨hx, hq, hs⟩ hw, ← hw, hl]; rfl
  rw [← hpu]
  have hall : ∀ b, σ.home b = none → (recR C σ 3 b).pH = none ∨ (recR C σ 3 b).pH = actPu C σ := by
    intro b hb
    obtain ⟨-, -, -, -, -, -, -, h8, -⟩ := recR3_free_fields C σ hb
    rw [h8]; split_ifs
    · exact Or.inr rfl
    · exact Or.inl rfl
  apply gpH_eq
  · intro a ha hfa
    rcases Multiset.mem_cons.1 ha with rfl | ha
    · exact hall i hi
    · obtain ⟨b, -, -, rfl⟩ := (mem_obs C _ _ i a).1 ha
      rcases hb : σ.home b with _ | y
      · exact hall b hb
      · rw [set_recR_set C σ hb] at hfa; cases hfa
  · have hjr : (recR C σ 3 j).pH = actPu C σ := by
      obtain ⟨-, -, -, -, -, -, -, h8, -⟩ := recR3_free_fields C σ hj
      rw [h8, if_pos hjp]
    by_cases hji : j = i
    · subst hji
      exact ⟨_, Multiset.mem_cons_self _ _, set_recR_free C σ hj 3, hjr⟩
    · exact ⟨_, Multiset.mem_cons_of_mem ((mem_obs C _ _ i _).2 ⟨j, hji, by
        rw [posR3_free C σ hj, posR3_free C σ hi], rfl⟩), set_recR_free C σ hj 3, hjr⟩

end r3

end MobilityMatters.Survey.Dispersion.CoverSim
