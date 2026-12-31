module

public import MobilityMatters.Assemble.Matter.SplitCheck
public import MobilityMatters.Survey.LeaderElectionAmoebots.TeamShapes

@[expose] public section

/-!
# Leader election in programmable matter: the statements over the old engine

The split of the matter engine by assumption (13 Nov 2026,
`ownscratch/assumption-split-matter/inventory.md`) restated the generic lemmas of `Proofs.lean`
and `TeamShapes.lean` over the parts of a variant (`Assemble.Matter.Amoebot.Parts`), so that
those files no longer need the old engine (`Assemble/Matter.lean`, `Assemble/MatterTeam.lean`).
This file keeps what names the old engine, and is imported by the root only:

* moved (names unchanged; statements verbatim except where noted): `Proofs.orientation_const`,
  `Proofs.Shape.holds_connected` (readings of the old values; since hub task 147 it also asks
  `hs : s ≠ .any`), `TeamShapes.model_eq`;
* the **fixed-team rows** `Proofs.proof_…_fixed` and `Proofs.lb_…_met_fixed`, statements
  unchanged, proved through the old forms below;
* the **old forms** (`old_…`) of every restated lemma, with its old statement verbatim, derived
  from the restated lemma through `Assemble/Matter/SplitCheck.lean` (the old models are the new
  ones at the parts of the old values, and every old value has the properties the restated lemma
  asks for), except `old_claim_exact_of_algorithm` and `old_claim_exact_size_of_algorithm`, which
  read no assumption and keep their old proofs.  Since hub task 147 (shape `any`),
  `old_timeHolds_bigO_size` also takes `hshape : axes.shape ≠ .any := by decide`.
-/

namespace MobilityMatters.Survey.LeaderElectionAmoebots.Proofs

open MobilityMatters.Formalization
open MobilityMatters.Assemble.Matter
open MobilityMatters.Assemble.Matter.SplitCheck
open MobilityMatters.Matter
open MobilityMatters.Common
open MobilityMatters.Schedule
open MobilityMatters.Survey.LeaderElectionAmoebots.Models
open TwoParticle

/-- Every value of the orientation axis allows the constant local orientation. -/
theorem orientation_const {n : ℕ} (o : Orientation) :
    o.holds (fun _ : Fin n => (⟨0, false⟩ : LocalOrientation)) := by
  cases o <;> simp [Orientation.holds, NoOrientation, CommonChirality, CommonDirection,
    FullOrientation]

/-- A connected start, for every value of the shape axis but `any` (hub task 147). -/
theorem Shape.holds_connected {s : Shape} {S : Set Node} (h : s.holds S)
    (hs : s ≠ .any := by first | decide | simp_all) : ConnectedShape S := by
  cases s
  · exact h
  · exact h.1
  · exact (hs rfl).elim

/-! ## The old forms of the restated lemmas -/

/-- **Old form** of `twoProgram_solves`. -/
theorem old_twoProgram_solves (axes : MatterAxes)
    (hs : axes.scheduler = .strong ∨ axes.scheduler = .sequential)
    (ha : axes.activation = .adversarial) (hm : axes.movement = .moving)
    (w : MatterInstance) (hn : w.n = 2) (hconn : ConnectedShape w.occupied)
    (hpv : w.PhysicallyValid) :
    MatterGoal.solves axes leaderElectionGoal twoProgram w := by
  rw [solves_eq]
  exact twoProgram_solves _ (schedulerOf_atomic hs) (activationOf_plain ha)
    (movementOf_free hm) (orientationOf_admitsAligned _) (connectivityOf_ofStays _) rfl
    w hn hconn hpv

/-- **Old form** of `twoProgram_admissible`. -/
theorem old_twoProgram_admissible (axes : MatterAxes) (hm : axes.memory = .constant) :
    twoProgram.Admissible axes := by
  rw [admissible_eq]
  exact twoProgram_admissible (partsOf axes leaderElectionGoal) (memoryOf_admitsEvery hm)

/-- **Old form** of `twoAlgorithm` (the definition, over the old engine's algorithms). -/
def old_twoAlgorithm (axes : MatterAxes) (hm : axes.memory = .constant) : MatterAlgorithm axes :=
  ⟨3, 1, twoProgram, old_twoProgram_admissible axes hm⟩

/-- **Old form** of `claim_twoAlgorithm` (its proof, with the old forms of the lemmas it uses). -/
theorem old_claim_twoAlgorithm (axes : MatterAxes)
    (hs : axes.scheduler = .strong ∨ axes.scheduler = .sequential)
    (ha : axes.activation = .adversarial) (hm : axes.movement = .moving)
    (hmem : axes.memory = .constant) (t : Bound (amoebaModel axes leaderElectionGoal).World)
    (ht : TimeHolds (amoebaModel axes leaderElectionGoal) t (old_twoAlgorithm axes hmem))
    (hholes : axes.shape = .holes) :
    Claim (amoebaModel axes leaderElectionGoal) .finite .finite .finite t := by
  refine ⟨old_twoAlgorithm axes hmem, trivial, trivial, trivial, ht, ?_, ?_⟩
  · obtain ⟨w, hw, hsh, hpv⟩ :=
      amoebaModel_has_an_instance_at_every_admissible_size axes leaderElectionGoal 2 (by norm_num)
    exact ⟨w, hw, by rw [hholes]; exact hsh, hpv⟩
  rintro w ⟨hn, hshape, hpv⟩
  exact old_twoProgram_solves axes hs ha hm w hn (Shape.holds_connected hshape) hpv

/-- **Old form** of `twoProgram_timeBound`. -/
theorem old_twoProgram_timeBound (axes : MatterAxes)
    (hs : axes.scheduler = .strong ∨ axes.scheduler = .sequential)
    (ha : axes.activation = .adversarial) (hm : axes.movement = .moving)
    (w : MatterInstance) (hn : w.n = 2) (hconn : ConnectedShape w.occupied)
    (hpv : w.PhysicallyValid) : MatterTimeBound axes leaderElectionGoal twoProgram w 2 := by
  rw [timeBound_eq]
  exact twoProgram_timeBound _ (schedulerOf_atomic hs) (activationOf_plain ha)
    (movementOf_free hm) (orientationOf_admitsAligned _) (connectivityOf_ofStays _) rfl
    w hn hconn hpv

/-- **Old form** of `timeHolds_bigO_size` (its proof, with the old forms of the lemmas it uses). -/
theorem old_timeHolds_bigO_size (axes : MatterAxes)
    (hs : axes.scheduler = .strong ∨ axes.scheduler = .sequential)
    (ha : axes.activation = .adversarial) (hm : axes.movement = .moving)
    (hmem : axes.memory = .constant) (hshape : axes.shape ≠ .any := by decide) :
    TimeHolds (amoebaModel axes leaderElectionGoal)
      (.bigO fun w => (amoebaModel axes leaderElectionGoal).size w)
      (old_twoAlgorithm axes hmem) := by
  constructor
  · refine ⟨2, fun w => ?_⟩
    by_cases hadm : w.n = 2 ∧ Shape.holds axes.shape w.occupied ∧ w.PhysicallyValid
    · have hb := old_twoProgram_timeBound axes hs ha hm w hadm.1
        (Shape.holds_connected hadm.2.1 hshape) hadm.2.2
      have htime := matterTime_le hb
      change matterTime axes leaderElectionGoal twoProgram w ≤ 2 * w.config.card + 2
      omega
    · change matterTime axes leaderElectionGoal twoProgram w ≤ 2 * w.config.card + 2
      simp only [matterTime, twoProgram] at *
      simp [hadm]
  · intro w hw
    exact ⟨2, old_twoProgram_timeBound axes hs ha hm w hw.1
      (Shape.holds_connected hw.2.1 hshape) hw.2.2⟩

/-- **Old form** of `twoAlgorithm_team`. -/
theorem old_twoAlgorithm_team (axes : MatterAxes) (hm : axes.memory = .constant) :
    (amoebaModel axes leaderElectionGoal).agents (old_twoAlgorithm axes hm) = 2 := rfl

/-- **Old form** of `twoAlgorithm_solves_pair`. -/
theorem old_twoAlgorithm_solves_pair :
    (amoebaModel axes_deterministic_chirality leaderElectionGoal).admits
        (old_twoAlgorithm axes_deterministic_chirality rfl) pairInstance ∧
      (amoebaModel axes_deterministic_chirality leaderElectionGoal).Solves
        (old_twoAlgorithm axes_deterministic_chirality rfl) pairInstance := by
  refine ⟨⟨rfl, pair_connected, pair_physicallyValid⟩, ?_⟩
  exact old_twoProgram_solves _ (Or.inl rfl) rfl rfl _ rfl pair_connected pair_physicallyValid

/-- **Old form** of `not_solves_pair_weak`. -/
theorem old_not_solves_pair_weak (axes : MatterAxes) (hsch : axes.scheduler = .weak)
    (hact : axes.activation = .adversarial)
    (hor : axes.orientation = .chirality ∨ axes.orientation = .none)
    (hmov : axes.movement = .stationary) {k q : ℕ} (p : MatterProgram k q) :
    ¬ MatterGoal.solves axes leaderElectionGoal p pairInstance := by
  rw [solves_eq]
  exact not_solves_pair_weak _ (schedulerOf_admitsFairTraces hsch) (activationOf_plain hact)
    (orientationOf_ofChirality hor) (movementOf_pins hmov) rfl p

/-- **Old form** of `ownProgram_solves_asym`. -/
theorem old_ownProgram_solves_asym :
    MatterGoal.solves axes_stationary_chirality leaderElectionGoal ownProgram asymInstance := by
  rw [solves_eq]
  exact ownProgram_solves_asym

/-! ## The fixed-team rows (statements unchanged, over the old engine)

Moved from `Proofs.lean` on 13 Nov 2026 with their statements unchanged; their proofs now go
through the old forms below, which are derived from the restated lemmas of `Proofs.lean`. -/

/-- **Row 1** (`deterministic-chirality`, [Dufoulon2021Efficient]), over the fixed-team model,
with the two-particle algorithm. -/
theorem proof_Dufoulon2021Efficient_deterministic_chirality_0_fixed :
    Claim (amoebaModel axes_deterministic_chirality familyGoal) .finite .finite .finite .finite :=
  old_claim_twoAlgorithm axes_deterministic_chirality (Or.inl rfl) rfl rfl rfl .finite trivial rfl

/-- **Row 2** (`randomized-chirality`, [Derakhshandeh2015Leader]), over the fixed-team model,
with the two-particle algorithm, which is deterministic. -/
theorem proof_Derakhshandeh2015Leader_randomized_chirality_0_fixed :
    Claim (amoebaModel axes_randomized_chirality familyGoal) .finite .finite .finite .finite :=
  old_claim_twoAlgorithm axes_randomized_chirality (Or.inl rfl) rfl rfl rfl .finite trivial rfl

/-- **Row 3** (`randomized-chirality`, [Daymude2017Improved]), over the fixed-team model,
with the two-particle algorithm; the time bound `O(n)` follows from its measured bound of two
epochs. -/
theorem proof_Daymude2017Improved_randomized_chirality_1_fixed :
    Claim (amoebaModel axes_randomized_chirality familyGoal) .finite .finite .finite
      (.bigO fun w => (amoebaModel axes_randomized_chirality familyGoal).size w) :=
  old_claim_twoAlgorithm axes_randomized_chirality (Or.inl rfl) rfl rfl rfl _
    (old_timeHolds_bigO_size axes_randomized_chirality (Or.inl rfl) rfl rfl rfl) rfl

/-- **Row 4** (`deterministic-none`, [Emek2019Deterministic]), over the fixed-team model,
with the two-particle algorithm. -/
theorem proof_Emek2019Deterministic_deterministic_none_0_fixed :
    Claim (amoebaModel axes_deterministic_none familyGoal) .finite .finite .finite .finite :=
  old_claim_twoAlgorithm axes_deterministic_none (Or.inl rfl) rfl rfl rfl .finite trivial rfl

/-- **Row 10a** ([Bazzi2019Stationary], §5.3), over the fixed-team model: no algorithm of
the variant `stationary-chirality` elects a unique leader in every instance of two particles
it admits; the start of two contracted particles side by side defeats each of them. The
team-from-instance form is `TeamShapes.proof_bazzi_legacy_exact_two` (hub task #2982). -/
theorem proof_lb_Bazzi2019Stationary_stationary_chirality_0_fixed :
    QuestionOn (amoebaModel axes_stationary_chirality familyGoal)
      (fun w => (amoebaModel axes_stationary_chirality familyGoal).team w = 2)
      .finite .finite .finite .finite := by
  apply QuestionOn.of_forall
  rintro alg ⟨w, ⟨hn, -, -⟩, hw2⟩
  refine ⟨pairInstance, ⟨(hw2.symm.trans hn :), pair_connected, pair_physicallyValid⟩, rfl, ?_⟩
  exact old_not_solves_pair_weak axes_stationary_chirality rfl rfl (Or.inl rfl) rfl alg.2.2.1

/-- **The class of row 10a is met**: an algorithm of the variant elects a unique leader in
an admitted instance of two particles. -/
theorem lb_Bazzi2019Stationary_stationary_chirality_0_met_fixed :
    QuestionOn.Met (amoebaModel axes_stationary_chirality familyGoal)
      (fun w => (amoebaModel axes_stationary_chirality familyGoal).team w = 2) :=
  ⟨⟨3, 1, ownProgram, by
      show 0 < 2
      decide⟩, asymInstance,
    ⟨rfl, asymInstance_connected, asymInstance_physicallyValid⟩, rfl, old_ownProgram_solves_asym⟩

end MobilityMatters.Survey.LeaderElectionAmoebots.Proofs

namespace MobilityMatters.Survey.LeaderElectionAmoebots.TeamShapes

open MobilityMatters.Formalization MobilityMatters.Assemble.Matter
open MobilityMatters.Assemble.Matter.SplitCheck
open MobilityMatters.Survey.LeaderElectionAmoebots.Models
open MobilityMatters.Survey.LeaderElectionAmoebots.Proofs

/-- The generated models are the uniform amoebot model of their axes. -/
theorem model_eq (axes : MatterAxes) :
    assembleT axes familyGoal = amoebaModelT axes leaderElectionGoal := rfl

/-- **Old form** of `claim_exact_of_algorithm` (over the old engine), by the old proof: it reads no
assumption.  A per-team solver lifts to a uniform program on that exact team class.
This does not assert correctness on other team sizes. -/
theorem old_claim_exact_of_algorithm (axes : MatterAxes) (goal : MatterGoal)
    (a : MatterAlgorithm axes) (j : ℕ)
    (hj : a.2.2.1.particles = j)
    (hin : ∃ w, (amoebaModel axes goal).admits a w)
    (hs : ∀ w, (amoebaModel axes goal).admits a w → (amoebaModel axes goal).Solves a w) :
    ClaimT (amoebaModelT axes goal) (.exact j) .finite .finite .finite := by
  let u := uniformOfAlgorithm a
  have heq : ∀ w : MatterInstance, w.n = j → u.run w.n = a := by
    intro w hw
    rw [hw, ← hj]
    exact uniformOfAlgorithm_run a
  obtain ⟨w₀, hw₀⟩ := hin
  have hn₀ : w₀.n = j := hw₀.1.trans hj
  refine ⟨u, 0, ⟨w₀, ?_, hn₀⟩, trivial, trivial, trivial, ?_⟩
  · change (amoebaModel axes goal).admits (u.run w₀.n) w₀
    rw [heq w₀ hn₀]
    exact hw₀
  · intro w hw
    have hn : w.n = j := hw.2
    change (amoebaModel axes goal).Solves (u.run w.n) w
    rw [heq w hn]
    apply hs w
    have hadm := hw.1
    change (amoebaModel axes goal).admits (u.run w.n) w at hadm
    rwa [heq w hn] at hadm

/-- **Old form** of `claim_exact_size_of_algorithm`, by the old proof.  The same transfer with the measured `O(size)` bound. -/
theorem old_claim_exact_size_of_algorithm (axes : MatterAxes) (goal : MatterGoal)
    (a : MatterAlgorithm axes) (j : ℕ)
    (hj : a.2.2.1.particles = j)
    (hin : ∃ w, (amoebaModel axes goal).admits a w)
    (hs : ∀ w, (amoebaModel axes goal).admits a w → (amoebaModel axes goal).Solves a w)
    (ht : TimeHolds (amoebaModel axes goal) (.bigO fun w => (amoebaModel axes goal).size w) a) :
    ClaimT (amoebaModelT axes goal) (.exact j) .finite .finite
      (.bigO fun w => (amoebaModelT axes goal).size w) := by
  let u := uniformOfAlgorithm a
  have heq : ∀ w : MatterInstance, w.n = j → u.run w.n = a := by
    intro w hw
    rw [hw, ← hj]
    exact uniformOfAlgorithm_run a
  obtain ⟨w₀, hw₀⟩ := hin
  have hn₀ : w₀.n = j := hw₀.1.trans hj
  obtain ⟨⟨c, hc⟩, hb⟩ := ht
  refine ⟨u, 0, ⟨w₀, ?_, hn₀⟩, trivial, trivial, ⟨⟨c, ?_⟩, ?_⟩, ?_⟩
  · change (amoebaModel axes goal).admits (u.run w₀.n) w₀
    rwa [heq w₀ hn₀]
  · intro w hw
    have hn : w.n = j := hw.2
    change (amoebaModel axes goal).time (u.run w.n) w ≤ _
    rw [heq w hn]
    exact hc w
  · intro w hw
    have hn : w.n = j := hw.2
    change (amoebaModel axes goal).timeBounded (u.run w.n) w
    rw [heq w hn]
    apply hb w
    have hadm := hw.1
    change (amoebaModel axes goal).admits (u.run w.n) w at hadm
    rwa [heq w hn] at hadm
  · intro w hw
    have hn : w.n = j := hw.2
    change (amoebaModel axes goal).Solves (u.run w.n) w
    rw [heq w hn]
    apply hs w
    have hadm := hw.1
    change (amoebaModel axes goal).admits (u.run w.n) w at hadm
    rwa [heq w hn] at hadm

/-- **Old form** of `two_particle_claimT`. -/
theorem old_two_particle_claimT (axes : MatterAxes)
    (hs : axes.scheduler = .strong ∨ axes.scheduler = .sequential)
    (ha : axes.activation = .adversarial) (hm : axes.movement = .moving)
    (hmem : axes.memory = .constant) (hholes : axes.shape = .holes) :
    ClaimT (amoebaModelT axes leaderElectionGoal) (.exact 2) .finite .finite .finite := by
  rw [amoebaModelT_eq_modelT, ← Amoebot.assembleT_eq_modelT _ _ _ (fun _ => trivial)]
  exact two_particle_claimT _ _ _ (schedulerOf_atomic hs) (activationOf_plain ha)
    (movementOf_free hm) (orientationOf_admitsAligned _) (connectivityOf_ofStays _) rfl
    (memoryOf_admitsEvery hmem) (shapeOf_ofConnected hholes) (shapeOf_connected _ (by rw [hholes]; decide))

/-- **Old form** of `two_particle_size_claimT`. -/
theorem old_two_particle_size_claimT (axes : MatterAxes)
    (hs : axes.scheduler = .strong ∨ axes.scheduler = .sequential)
    (ha : axes.activation = .adversarial) (hm : axes.movement = .moving)
    (hmem : axes.memory = .constant) (hholes : axes.shape = .holes) :
    ClaimT (amoebaModelT axes leaderElectionGoal) (.exact 2) .finite .finite
      (.bigO fun w => (amoebaModelT axes leaderElectionGoal).size w) := by
  rw [amoebaModelT_eq_modelT, ← Amoebot.assembleT_eq_modelT _ _ _ (fun _ => trivial)]
  exact two_particle_size_claimT _ _ _ (schedulerOf_atomic hs) (activationOf_plain ha)
    (movementOf_free hm) (orientationOf_admitsAligned _) (connectivityOf_ofStays _) rfl
    (memoryOf_admitsEvery hmem) (shapeOf_ofConnected hholes) (shapeOf_connected _ (by rw [hholes]; decide))

/-- **Old form** of `questionOn_exact_transfer`. -/
theorem old_questionOn_exact_transfer (axes : MatterAxes) (goal : MatterGoal) (j : ℕ)
    (h : QuestionOn (amoebaModel axes goal)
      (fun w => (amoebaModel axes goal).team w = j) .finite .finite .finite .finite) :
    QuestionOnT (amoebaModelT axes goal) (fun _ => True) (.exact j)
      .finite .finite .finite := by
  rw [amoebaModel_eq_model] at h
  rw [amoebaModelT_eq_modelT]
  exact questionOn_exact_transfer axes goal _ j h

end MobilityMatters.Survey.LeaderElectionAmoebots.TeamShapes
