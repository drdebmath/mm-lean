module

public import MobilityMatters.Search.Domains
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Order.ConditionallyCompleteLattice.Finset

@[expose] public section

/-!
# First hits and the agreement of two runs before either exit is found

Ingredients of the wireless disk lower bound (Czyzowicz et al. 2014, Lemma 6 /
Theorem 4), with no measure theory.

* `hit_spec`: for a unit-speed trajectory that reaches `p`, the infimum of the
  hit times is itself a hit time (no continuity argument beyond the speed bound).
* `team_hit_spec`: the first time some robot of a team reaches `p` exists, is
  attained by one robot, and is at most every hit time of every robot.
* `agree_at_first`: two runs that agree whenever neither exit has been reached
  yet agree **at** the earlier of the two first-hit times as well (a `2ε`
  argument from the speed bound).
-/

namespace MobilityMatters.Survey.EvacuationDisk.WirelessLower

open MobilityMatters.Search

local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The infimum of the hit times of a unit-speed trajectory is a hit time. -/
theorem hit_spec {γ : ℝ → E} {p : E} (hspeed : SpeedBounded 1 γ)
    (hne : ∃ t, 0 ≤ t ∧ γ t = p) :
    ∃ a : ℝ, 0 ≤ a ∧ γ a = p ∧ ∀ t, 0 ≤ t → γ t = p → a ≤ t := by
  let H : Set ℝ := {t | 0 ≤ t ∧ γ t = p}
  have hHne : H.Nonempty := by
    obtain ⟨t, ht0, ht⟩ := hne
    exact ⟨t, ht0, ht⟩
  have hbdd : BddBelow H := ⟨0, fun t ht => ht.1⟩
  have h0 : 0 ≤ sInf H := le_csInf hHne (fun t ht => ht.1)
  have hle : ∀ t, 0 ≤ t → γ t = p → sInf H ≤ t :=
    fun t ht0 ht => csInf_le hbdd ⟨ht0, ht⟩
  refine ⟨sInf H, h0, ?_, hle⟩
  have hd : dist (γ (sInf H)) p ≤ 0 := by
    apply le_of_forall_pos_lt_add
    intro ε hε
    obtain ⟨u, ⟨hu0, hu⟩, hult⟩ := exists_lt_of_csInf_lt hHne (lt_add_of_pos_right (sInf H) hε)
    have hau : sInf H ≤ u := hle u hu0 hu
    have hs := hspeed (sInf H) u h0 hau
    rw [hu, one_mul] at hs
    linarith
  exact dist_le_zero.mp hd

/-- The first time some robot of a team reaches `p`, when every robot does. -/
theorem team_hit_spec {k : ℕ} (hk : 0 < k) {γ : Fin k → ℝ → E} {p : E}
    (hspeed : ∀ i, SpeedBounded 1 (γ i))
    (hall : ∀ i, ∃ t, 0 ≤ t ∧ γ i t = p) :
    ∃ F : ℝ, 0 ≤ F ∧ (∃ i, γ i F = p) ∧ ∀ i t, 0 ≤ t → γ i t = p → F ≤ t := by
  classical
  choose a ha0 hap hamin using fun i => hit_spec (hspeed i) (hall i)
  have hne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, hk⟩, Finset.mem_univ _⟩
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_mem_eq_inf' hne a
  refine ⟨Finset.univ.inf' hne a, ?_, ⟨i₀, ?_⟩, ?_⟩
  · rw [hi₀]; exact ha0 i₀
  · rw [hi₀]; exact hap i₀
  · intro i t ht0 ht
    exact le_trans (Finset.inf'_le a (Finset.mem_univ i)) (hamin i t ht0 ht)

/-- A first hit of a unit-circle point from the centre takes at least one unit. -/
theorem one_le_of_hit {γ : ℝ → E} {p : E} (hstart : γ 0 = 0) (hspeed : SpeedBounded 1 γ)
    (hp : p ∈ Metric.sphere (0 : E) 1) {t : ℝ} (ht0 : 0 ≤ t) (ht : γ t = p) : 1 ≤ t := by
  have h := hspeed 0 t le_rfl ht0
  rw [hstart, ht, one_mul, sub_zero, dist_comm] at h
  rw [Metric.mem_sphere] at hp
  linarith

/-- Two unit-speed runs that agree at every time before the first hit `F > 0`
agree at `F` itself. -/
theorem agree_at_limit {γ δ : ℝ → E} (hγ : SpeedBounded 1 γ) (hδ : SpeedBounded 1 δ)
    {F : ℝ} (hF : 0 < F) (hagree : ∀ s, 0 ≤ s → s < F → γ s = δ s) : γ F = δ F := by
  have hd : dist (γ F) (δ F) ≤ 0 := by
    apply le_of_forall_pos_lt_add
    intro ε hε
    let η : ℝ := min (ε / 3) F
    have hη : 0 < η := lt_min (by linarith) hF
    have hηF : η ≤ F := min_le_right _ _
    have hηε : η ≤ ε / 3 := min_le_left _ _
    have hs0 : 0 ≤ F - η := by linarith
    have hsF : F - η ≤ F := by linarith
    have heq := hagree (F - η) hs0 (by linarith)
    have h1 := hγ (F - η) F hs0 hsF
    have h2 := hδ (F - η) F hs0 hsF
    have htri := dist_triangle (γ F) (γ (F - η)) (δ F)
    have h1' : dist (γ F) (γ (F - η)) ≤ η := by
      rw [dist_comm]; linarith
    have h2' : dist (γ (F - η)) (δ F) ≤ η := by
      rw [heq]; linarith
    linarith
  exact dist_le_zero.mp hd

end MobilityMatters.Survey.EvacuationDisk.WirelessLower
