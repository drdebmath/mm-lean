module

public import MobilityMatters.Survey.LeaderElectionAmoebots.Proofs
public import MobilityMatters.Survey.LeaderElectionAmoebots.Models.Assumptions.StationaryChirality

@[expose] public section

/-! # Leader election in programmable matter: the booked rows in the team-from-instance shapes

Since 6 Nov 2026 the generated models of the family (`Models.lean`) are
`Assemble.MatterTeam.assembleT`: **one** rule for every positive number of particles, the
number of particles being supplied by the instance, and the generated obligations
(`Claims.leader_election_amoebots`) are `ClaimT`, `QuestionT` and `QuestionOnT`. No source of
the family restricts the number of particles, so every row's team class is the class of all
admitted teams (`Bound.finite`), except the scoped impossibility of [Bazzi2019Stationary]
§5.3, which keeps the exact team two of the source in the agent slot.

The fixed-team results of `Proofs.lean` are carried over here:

* rows 1–4 (the two-particle protocol `twoProgram`) hold on the **exact-two sub-family**
  (`ClaimT model (Bound.exact 2) …`): `proof_Dufoulon2021Efficient_deterministic_chirality_0_team2`,
  `proof_Derakhshandeh2015Leader_randomized_chirality_0_team2`,
  `proof_Daymude2017Improved_randomized_chirality_1_team2` and
  `proof_Emek2019Deterministic_deterministic_none_0_team2`. The generated rows ask for one
  program for **every** positive team and are not established here; the qualifier stays
  `(TEAM 2)`. Never promote these to the unrestricted rows.
* row 10a (the symmetric pair under the weak scheduler), historical exact-two reading on the
  legacy model: `proof_bazzi_legacy_exact_two` (`Claims.leader_election_amoebots.legacy_bazzi_exact_two`),
  with the class met (`lb_Bazzi2019Stationary_stationary_chirality_0_met`).  Since hub task #2982
  (8 Dec 2026) the row itself is bound to the source runtime's `lowerModel` on `SymmetricStart`
  (`Rows/BazziLower.lean`).

**Since 13 Nov 2026** (the split of the matter engine by assumption) the generated models are
`Assemble.Matter.Amoebot.assembleT axes familyGoal parts_<variant>`, composed from the files of the
variant's assumptions; the transfers below are stated over the parts of a variant
(`Amoebot.modelT`, `Amoebot.assembleT`) instead of the old engine's `amoebaModelT`, and their old
forms are derived in `Proofs/Engine.lean` (with `model_eq`, which names the old engine).  The rows'
statements are unchanged. -/
namespace MobilityMatters.Survey.LeaderElectionAmoebots.TeamShapes

open MobilityMatters.Formalization MobilityMatters.Assemble.Matter
open MobilityMatters.Survey.LeaderElectionAmoebots.Models
open MobilityMatters.Survey.LeaderElectionAmoebots.Proofs

/-- A per-team solver lifts to a uniform program on that exact team class.
This does not assert correctness on other team sizes. -/
theorem claim_exact_of_algorithm (axes : MatterAxes) (goal : MatterGoal) (P : Amoebot.Parts)
    (a : Amoebot.AlgoOf P.readings) (j : ℕ)
    (hj : a.2.2.1.particles = j)
    (hin : ∃ w, (Amoebot.model axes goal P).admits a w)
    (hs : ∀ w, (Amoebot.model axes goal P).admits a w → (Amoebot.model axes goal P).Solves a w) :
    ClaimT (Amoebot.modelT axes goal P) (.exact j) .finite .finite .finite := by
  let u := Amoebot.uniformOfAlgorithm (Amoebot.setParticles P) a
  have heq : ∀ w : MatterInstance, w.n = j → Amoebot.Uniform.run (Amoebot.setParticles P) u w.n = a := by
    intro w hw
    rw [hw, ← hj]
    exact Amoebot.uniformOfAlgorithm_run P a
  obtain ⟨w₀, hw₀⟩ := hin
  have hn₀ : w₀.n = j := hw₀.1.trans hj
  refine ⟨u, 0, ⟨w₀, ?_, hn₀⟩, trivial, trivial, trivial, ?_⟩
  · change (Amoebot.model axes goal P).admits (Amoebot.Uniform.run (Amoebot.setParticles P) u w₀.n) w₀
    rw [heq w₀ hn₀]
    exact hw₀
  · intro w hw
    have hn : w.n = j := hw.2
    change (Amoebot.model axes goal P).Solves (Amoebot.Uniform.run (Amoebot.setParticles P) u w.n) w
    rw [heq w hn]
    apply hs w
    have hadm := hw.1
    change (Amoebot.model axes goal P).admits (Amoebot.Uniform.run (Amoebot.setParticles P) u w.n) w at hadm
    rwa [heq w hn] at hadm

/-- The same transfer with the measured `O(size)` bound. -/
theorem claim_exact_size_of_algorithm (axes : MatterAxes) (goal : MatterGoal) (P : Amoebot.Parts)
    (a : Amoebot.AlgoOf P.readings) (j : ℕ)
    (hj : a.2.2.1.particles = j)
    (hin : ∃ w, (Amoebot.model axes goal P).admits a w)
    (hs : ∀ w, (Amoebot.model axes goal P).admits a w → (Amoebot.model axes goal P).Solves a w)
    (ht : TimeHolds (Amoebot.model axes goal P)
      (.bigO fun w => (Amoebot.model axes goal P).size w) a) :
    ClaimT (Amoebot.modelT axes goal P) (.exact j) .finite .finite
      (.bigO fun w => (Amoebot.modelT axes goal P).size w) := by
  let u := Amoebot.uniformOfAlgorithm (Amoebot.setParticles P) a
  have heq : ∀ w : MatterInstance, w.n = j → Amoebot.Uniform.run (Amoebot.setParticles P) u w.n = a := by
    intro w hw
    rw [hw, ← hj]
    exact Amoebot.uniformOfAlgorithm_run P a
  obtain ⟨w₀, hw₀⟩ := hin
  have hn₀ : w₀.n = j := hw₀.1.trans hj
  obtain ⟨⟨c, hc⟩, hb⟩ := ht
  refine ⟨u, 0, ⟨w₀, ?_, hn₀⟩, trivial, trivial, ⟨⟨c, ?_⟩, ?_⟩, ?_⟩
  · change (Amoebot.model axes goal P).admits (Amoebot.Uniform.run (Amoebot.setParticles P) u w₀.n) w₀
    rwa [heq w₀ hn₀]
  · intro w hw
    have hn : w.n = j := hw.2
    change (Amoebot.model axes goal P).time (Amoebot.Uniform.run (Amoebot.setParticles P) u w.n) w ≤ _
    rw [heq w hn]
    exact hc w
  · intro w hw
    have hn : w.n = j := hw.2
    change (Amoebot.model axes goal P).timeBounded (Amoebot.Uniform.run (Amoebot.setParticles P) u w.n) w
    rw [heq w hn]
    apply hb w
    have hadm := hw.1
    change (Amoebot.model axes goal P).admits (Amoebot.Uniform.run (Amoebot.setParticles P) u w.n) w at hadm
    rwa [heq w hn] at hadm
  · intro w hw
    have hn : w.n = j := hw.2
    change (Amoebot.model axes goal P).Solves (Amoebot.Uniform.run (Amoebot.setParticles P) u w.n) w
    rw [heq w hn]
    apply hs w
    have hadm := hw.1
    change (Amoebot.model axes goal P).admits (Amoebot.Uniform.run (Amoebot.setParticles P) u w.n) w at hadm
    rwa [heq w hn] at hadm

/-- The booked moving-election results transfer, exactly on two-particle teams; when every
instance is an input of the family (leader election), to the assembled model itself. -/
theorem two_particle_claimT (axes : MatterAxes) (goal : MatterGoal) (P : Amoebot.Parts)
    (hs : P.scheduler.Atomic) (ha : P.activation.Plain) (hm : P.movement.Free)
    (hor : P.orientation.AdmitsAligned) (hc : P.connectivity.OfStays)
    (hg : P.goal = Assemble.Matter.Assumptions.Goal.LeaderElectionAmoebots.meaning)
    (hmem : P.memory.AdmitsEvery) (hholes : P.shape.OfConnected) (hshape : P.shape.Connected) :
    ClaimT (Amoebot.assembleT axes goal P) (.exact 2) .finite .finite .finite := by
  rw [Amoebot.assembleT_eq_modelT axes goal P (fun w => by rw [hg]; trivial)]
  obtain ⟨w, hn, hsh, hpv⟩ := Amoebot.exists_line_instance 2 (by decide)
  have hw : (Amoebot.model axes goal P).admits (twoAlgorithm P hmem) w := by
    exact ⟨hn, hholes _ hsh, hpv⟩
  apply claim_exact_of_algorithm axes goal P (twoAlgorithm P hmem) 2 rfl
  · exact ⟨w, hw⟩
  · intro w hw
    exact twoProgram_solves P hs ha hm hor hc hg w hw.1 (hshape _ hw.2.1) hw.2.2

theorem two_particle_size_claimT (axes : MatterAxes) (goal : MatterGoal) (P : Amoebot.Parts)
    (hs : P.scheduler.Atomic) (ha : P.activation.Plain) (hm : P.movement.Free)
    (hor : P.orientation.AdmitsAligned) (hc : P.connectivity.OfStays)
    (hg : P.goal = Assemble.Matter.Assumptions.Goal.LeaderElectionAmoebots.meaning)
    (hmem : P.memory.AdmitsEvery) (hholes : P.shape.OfConnected) (hshape : P.shape.Connected) :
    ClaimT (Amoebot.assembleT axes goal P) (.exact 2) .finite .finite
      (.bigO fun w => (Amoebot.assembleT axes goal P).size w) := by
  rw [Amoebot.assembleT_eq_modelT axes goal P (fun w => by rw [hg]; trivial)]
  obtain ⟨w, hn, hsh, hpv⟩ := Amoebot.exists_line_instance 2 (by decide)
  have hw : (Amoebot.model axes goal P).admits (twoAlgorithm P hmem) w := by
    exact ⟨hn, hholes _ hsh, hpv⟩
  apply claim_exact_size_of_algorithm axes goal P (twoAlgorithm P hmem) 2 rfl
  · exact ⟨w, hw⟩
  · intro w hw
    exact twoProgram_solves P hs ha hm hor hc hg w hw.1 (hshape _ hw.2.1) hw.2.2
  · exact timeHolds_bigO_size axes goal P hs ha hm hor hc hg hmem hshape

/-- **Row 1** ([Dufoulon2021Efficient]), on the exact-two sub-family of the generated model. -/
theorem proof_Dufoulon2021Efficient_deterministic_chirality_0_team2 :
    ClaimT model_deterministic_chirality (.exact 2) .finite .finite .finite :=
  two_particle_claimT _ _ _ Assemble.Matter.Assumptions.Model.Scheduler.Strong.atomic Assemble.Matter.Assumptions.Family.ScatteringAmoebots.Activation.Adversarial.plain Assemble.Matter.Assumptions.Family.LeaderElectionAmoebots.Movement.Moving.free (Assemble.Matter.Assumptions.Model.Orientation.Chirality.admitsAligned) (Assemble.Matter.Assumptions.Model.Connectivity.MayDisconnect.ofStays) rfl Assemble.Matter.Assumptions.Model.Memory.Constant.admitsEvery
    Assemble.Matter.Assumptions.Model.Shape.Holes.ofConnected Assemble.Matter.Assumptions.Model.Shape.Holes.connected

/-- **Row 2** ([Derakhshandeh2015Leader]), on the exact-two sub-family of the generated
model; the protocol is deterministic. -/
theorem proof_Derakhshandeh2015Leader_randomized_chirality_0_team2 :
    ClaimT model_randomized_chirality (.exact 2) .finite .finite .finite :=
  two_particle_claimT _ _ _ Assemble.Matter.Assumptions.Model.Scheduler.Strong.atomic Assemble.Matter.Assumptions.Family.ScatteringAmoebots.Activation.Adversarial.plain Assemble.Matter.Assumptions.Family.LeaderElectionAmoebots.Movement.Moving.free (Assemble.Matter.Assumptions.Model.Orientation.Chirality.admitsAligned) (Assemble.Matter.Assumptions.Model.Connectivity.Connected.ofStays) rfl Assemble.Matter.Assumptions.Model.Memory.Constant.admitsEvery
    Assemble.Matter.Assumptions.Model.Shape.Holes.ofConnected Assemble.Matter.Assumptions.Model.Shape.Holes.connected

/-- **Row 3** ([Daymude2017Improved]), on the exact-two sub-family of the generated model,
with the time `O(size)` measured by the model. -/
theorem proof_Daymude2017Improved_randomized_chirality_1_team2 :
    ClaimT model_randomized_chirality (.exact 2) .finite .finite
      (.bigO fun w => model_randomized_chirality.size w) :=
  two_particle_size_claimT _ _ _ Assemble.Matter.Assumptions.Model.Scheduler.Strong.atomic Assemble.Matter.Assumptions.Family.ScatteringAmoebots.Activation.Adversarial.plain Assemble.Matter.Assumptions.Family.LeaderElectionAmoebots.Movement.Moving.free (Assemble.Matter.Assumptions.Model.Orientation.Chirality.admitsAligned) (Assemble.Matter.Assumptions.Model.Connectivity.Connected.ofStays) rfl Assemble.Matter.Assumptions.Model.Memory.Constant.admitsEvery
    Assemble.Matter.Assumptions.Model.Shape.Holes.ofConnected Assemble.Matter.Assumptions.Model.Shape.Holes.connected

/-- **Row 4** ([Emek2019Deterministic]), on the exact-two sub-family of the generated model. -/
theorem proof_Emek2019Deterministic_deterministic_none_0_team2 :
    ClaimT model_deterministic_none (.exact 2) .finite .finite .finite :=
  two_particle_claimT _ _ _ Assemble.Matter.Assumptions.Model.Scheduler.Strong.atomic Assemble.Matter.Assumptions.Family.ScatteringAmoebots.Activation.Adversarial.plain Assemble.Matter.Assumptions.Family.LeaderElectionAmoebots.Movement.Moving.free (Assemble.Matter.Assumptions.Model.Orientation.None.admitsAligned) (Assemble.Matter.Assumptions.Model.Connectivity.Connected.ofStays) rfl Assemble.Matter.Assumptions.Model.Memory.Constant.admitsEvery
    Assemble.Matter.Assumptions.Model.Shape.Holes.ofConnected Assemble.Matter.Assumptions.Model.Shape.Holes.connected

/-- A legacy `QuestionOn` for one nonempty team transfers to the uniform model. The old
algorithm used in the contradiction is the uniform rule instantiated at that team. -/
theorem questionOn_exact_transfer (axes : MatterAxes) (goal : MatterGoal) (P : Amoebot.Parts)
    (j : ℕ)
    (h : QuestionOn (Amoebot.model axes goal P)
      (fun w => (Amoebot.model axes goal P).team w = j) .finite .finite .finite .finite) :
    QuestionOnT (Amoebot.modelT axes goal P) (fun _ => True) (.exact j)
      .finite .finite .finite := by
  rintro ⟨u, C, ⟨⟨w₀, hw₀, _⟩, _, _, _, hs⟩⟩
  have hn₀ : w₀.n = j := hw₀.2
  apply h
  refine ⟨Amoebot.Uniform.run (Amoebot.setParticles P) u j, trivial, trivial, trivial, trivial,
    ?_, ?_⟩
  · refine ⟨w₀, ?_, hn₀⟩
    have hadm := hw₀.1
    change (Amoebot.model axes goal P).admits
      (Amoebot.Uniform.run (Amoebot.setParticles P) u w₀.n) w₀ at hadm
    rwa [hn₀] at hadm
  · intro w hw hn
    change w.n = j at hn
    have hcov : Covers (Amoebot.modelT axes goal P) (.exact j) C u w := by
      refine ⟨?_, hn⟩
      change (Amoebot.model axes goal P).admits
        (Amoebot.Uniform.run (Amoebot.setParticles P) u w.n) w
      rwa [hn]
    have hsol := hs w ⟨hcov, trivial⟩
    change (Amoebot.model axes goal P).Solves
      (Amoebot.Uniform.run (Amoebot.setParticles P) u w.n) w at hsol
    rwa [hn] at hsol

/-- The same transfer to the assembled model, when every instance is an input of the family
(leader election): the assembled model is then the uniform model. -/
theorem questionOn_exact_transfer_assembled (axes : MatterAxes) (goal : MatterGoal)
    (P : Amoebot.Parts) (j : ℕ) (hin : ∀ w, P.goal.input w)
    (h : QuestionOn (Amoebot.model axes goal P)
      (fun w => (Amoebot.model axes goal P).team w = j) .finite .finite .finite .finite) :
    QuestionOnT (Amoebot.assembleT axes goal P) (fun _ => True) (.exact j)
      .finite .finite .finite := by
  rw [Amoebot.assembleT_eq_modelT axes goal P hin]
  exact questionOn_exact_transfer axes goal P j h

/-- **Row 10a, legacy exact-two corollary** ([Bazzi2019Stationary] §5.3) over the generic model:
no uniform program elects a unique leader on every admitted instance of two particles; the
symmetric pair defeats each (`Proofs.not_solves_pair_weak`, carried over from the fixed-team
model by `questionOn_exact_transfer`, here `questionOn_exact_transfer_assembled`).  Hub task
#2982: the row itself is now read on `BazziStationaryRuntime.lowerModel` (`Rows/BazziLower.lean`);
this is the historical statement `legacy_bazzi_exact_two`. -/
theorem proof_bazzi_legacy_exact_two :
    Claims.leader_election_amoebots.legacy_bazzi_exact_two
      model_stationary_chirality model_stationary_chirality_assumptions :=
  questionOn_exact_transfer_assembled axes_stationary_chirality leaderElectionGoal
    parts_stationary_chirality 2 (fun _ => trivial)
    (questionOn_pair_weak axes_stationary_chirality leaderElectionGoal parts_stationary_chirality
      Assemble.Matter.Assumptions.Model.Scheduler.Weak.admitsFairTraces Assemble.Matter.Assumptions.Family.ScatteringAmoebots.Activation.Adversarial.plain
      Assemble.Matter.Assumptions.Model.Orientation.Chirality.ofChirality
      Assemble.Matter.Assumptions.Family.LeaderElectionAmoebots.Movement.Stationary.pins rfl
      Assemble.Matter.Assumptions.Model.Shape.Holes.ofConnected)

/-- **The class of row 10a is met**: a uniform program solves an admitted instance of two
particles, the asymmetric start of one contracted and one expanded particle. -/
theorem lb_Bazzi2019Stationary_stationary_chirality_0_met :
    QuestionOnT.Met model_stationary_chirality (fun _ => True) (.exact 2) := by
  let a : Amoebot.AlgoOf parts_stationary_chirality.readings :=
    ⟨3, 1, ownProgram, ⟨by decide, trivial⟩⟩
  let u := Amoebot.uniformOfAlgorithm (Amoebot.setParticles parts_stationary_chirality) a
  have heq : Amoebot.Uniform.run (Amoebot.setParticles parts_stationary_chirality) u 2 = a :=
    Amoebot.uniformOfAlgorithm_run parts_stationary_chirality a
  refine ⟨u, 0, asymInstance, ⟨?_, rfl⟩, trivial, ?_⟩
  · exact (Amoebot.assembleT_admits _ _ _ u asymInstance).2
      ⟨⟨by decide, asymInstance_connected, asymInstance_physicallyValid⟩, trivial⟩
  · change (Amoebot.model axes_stationary_chirality familyGoal parts_stationary_chirality).Solves
      (Amoebot.Uniform.run (Amoebot.setParticles parts_stationary_chirality) u 2) asymInstance
    rw [heq]
    exact ownProgram_solves_asym

end MobilityMatters.Survey.LeaderElectionAmoebots.TeamShapes
