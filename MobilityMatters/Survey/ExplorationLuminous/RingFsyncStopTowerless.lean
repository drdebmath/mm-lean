module

public import MobilityMatters.Survey.ExplorationLuminous.GeneratedRing
public import MobilityMatters.Survey.ExplorationLuminous.Datta2013Lower
public import MobilityMatters.Formalization.Claims.ExplorationLuminous.RingFsyncStop

@[expose] public section

/-!
# `ring-fsync-stop`: the colour lower bound over towerless starts (hub task 250)

[Datta2013Local] Theorem 3.2 (p. 12): for `phi = 1`, `n > 7`, `2 ≤ k < 5`, no synchronous
oblivious protocol explores, where Definition 2.1 (p. 5) asks success from every towerless start.
Over designated towered starts the old survey row is refuted in the Lean model
(`RingStopFourOblivious.not_lb_Datta2013Local_ring_fsync_stop_1`); the restated row (ruling of
22 Nov 2026, item 2) restricts to the programs with a towerless designated start and to rings of
at least eight nodes.

| source | Lean | status |
|---|---|---|
| Datta Thm 3.2 + Def 2.1, restated row `lb_Datta2013Local_ring_fsync_stop_1` | `obligation_lb_Datta2013Local_ring_fsync_stop_1_proved` (`lb_colours_towerless`) | PROVED (transfer from the oblivious row) |
| non-vacuity of the class | `programsMet_towerless` (Algorithm 2 from `GWW`) | PROVED |
-/

namespace MobilityMatters.Survey.ExplorationLuminous.RingFsyncStopTowerless

open MobilityMatters.Formalization
open MobilityMatters.Assemble.LuminousRing
open MobilityMatters.Papers.Ooshita2022Ring
open MobilityMatters.Survey.ExplorationLuminous
open MobilityMatters.Survey.ExplorationLuminous.Models

theorem algorithm2Ring_start (n : ℕ) (i : Fin 3) :
    (PaperRing.algorithm2Ring.start n i).1 = (((i : ℕ) : ℤ) : ZMod n) := by
  fin_cases i <;> simp [PaperRing.algorithm2Ring, PaperRing.mapConf, c2init, pos]

/-- Algorithm 2 starts from `GWW` on three consecutive nodes: no tower. -/
theorem algorithm2Ring_towerless : TowerlessStart PaperRing.algorithm2Ring := by
  intro n hn _ i j hij
  change Fin 3 at i j
  have key : (((i : ℕ) : ℤ) : ZMod n) = (((j : ℕ) : ℤ) : ZMod n) :=
    (algorithm2Ring_start n i).symm.trans (hij.trans (algorithm2Ring_start n j))
  have hi : (i : ℕ) < 3 := i.isLt
  have hj : (j : ℕ) < 3 := j.isLt
  push_cast at key
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)] at key
  exact Fin.ext key

/-- The class `TowerlessStart` has a solver in `model_ring_fsync_stop`. -/
theorem programsMet_towerless :
    model_ring_fsync_stop.ProgramsMet (fun a => TowerlessStart a) :=
  ⟨PaperRing.algorithm2Ring, algorithm2Ring_towerless, ⟨⟨6, by norm_num⟩, trivial⟩,
    fun w _ => GeneratedRing.algorithm2Ring_solves_all w.2⟩

/-- The restated row: no team of at most four robots with one colour and a towerless designated
start explores every ring of at least eight nodes. -/
theorem lb_colours_towerless :
    QuestionOn (model_ring_fsync_stop.onPrograms (fun a => TowerlessStart a))
      (fun w => 8 ≤ model_ring_fsync_stop.size w)
      (Bound.atMost (fun _ => 4)) (Bound.atMost (fun _ => 1)) Bound.finite Bound.finite := by
  rintro ⟨alg, hag, hcol, -, -, ⟨w₀, -, hw₀⟩, hall⟩
  have hc : alg.1.colours ≤ 1 := hcol w₀
  have h1 : alg.1.colours = 1 := by
    rcases Nat.lt_or_ge alg.1.colours 1 with h | h
    · have h0 : alg.1.colours = 0 := by omega
      have x := (alg.1.start 8 ⟨0, alg.1.robots_pos⟩).2
      rw [h0] at x
      exact x.elim0
    · omega
  apply Datta2013Lower.obligation_lb_Datta2013Local_ring_oblivious_fsync_stop_0_proved
  exact ⟨⟨⟨alg.1, h1⟩, alg.2⟩, hag, trivial, trivial, trivial, ⟨w₀, trivial, hw₀⟩,
    fun w _ hw => hall w trivial hw⟩

/-- **The generated row** `obligation_lb_Datta2013Local_ring_fsync_stop_1` (restated on
22 Nov 2026, hub task 250), over the class of the programs with a towerless designated start;
the class has a solver (`programsMet_towerless`). -/
theorem obligation_lb_Datta2013Local_ring_fsync_stop_1_proved :
    Claims.exploration_luminous.obligation_lb_Datta2013Local_ring_fsync_stop_1
      model_ring_fsync_stop model_ring_fsync_stop_assumptions
      (fun a => TowerlessStart a) :=
  lb_colours_towerless

#print axioms programsMet_towerless
#print axioms obligation_lb_Datta2013Local_ring_fsync_stop_1_proved

end MobilityMatters.Survey.ExplorationLuminous.RingFsyncStopTowerless
