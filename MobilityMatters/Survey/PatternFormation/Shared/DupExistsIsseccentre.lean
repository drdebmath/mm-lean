module

public import MobilityMatters.Survey.PatternFormation.Goal
public import Mathlib.Topology.Order.Lattice

@[expose] public section

/-!
# Shared helpers: SEC-centre existence, divisibility of regular partitions, equality of points (hub task 6612)

The proofs common to `ClassWitnesses` and `LimitedHahn/Forms`, which each held a copy.

| Source | Lean name | Status |
| --- | --- | --- |
| [Fujinaga2015Pattern] p.743: an SEC centre of a nonempty finite multiset exists | `exists_isSECCentre` | PROVED |
| regular partitions: `m ∣ |F|` | `dvd_card_of_hasRegularPartition` | PROVED |
| coordinates of `pt a b`; equality of two such points | `pt_apply_zero`, `pt_apply_one`, `pt_eq_pt` | PROVED |
-/

namespace MobilityMatters.Survey.PatternFormation.Shared.DupExistsIsseccentre

open MobilityMatters.Plane MobilityMatters.Survey.PatternFormation

/-- The coordinate `0` of the point `pt a b` is `a`. -/
theorem pt_apply_zero (a b : ℝ) : pt a b 0 = a := by simp [pt]
/-- The coordinate `1` of the point `pt a b` is `b`. -/
theorem pt_apply_one (a b : ℝ) : pt a b 1 = b := by simp [pt]

/-- `pt a b = pt a' b'` iff `a = a' ∧ b = b'`. -/
theorem pt_eq_pt {a b a' b' : ℝ} : pt a b = pt a' b' ↔ a = a' ∧ b = b' := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · have := congrArg (fun v : P => v 0) h
      simpa [pt_apply_zero] using this
    · have := congrArg (fun v : P => v 1) h
      simpa [pt_apply_one] using this
  · rintro ⟨rfl, rfl⟩; rfl

/-- **SEC-centre existence**. -/
theorem exists_isSECCentre (F : Multiset P) (hF : F ≠ 0) : ∃ c, IsSECCentre F c := by
  classical
  have hne : F.toFinset.Nonempty := Multiset.toFinset_nonempty.2 hF
  set f : P → ℝ := fun c => F.toFinset.sup' hne (fun p => dist p c) with hf
  have hcont : Continuous f :=
    Continuous.finset_sup'_apply hne (fun p _ => continuous_const.dist continuous_id)
  have hle : ∀ c, ∀ p ∈ F, dist p c ≤ f c := fun c p hp =>
    Finset.le_sup' (fun p => dist p c) (Multiset.mem_toFinset.2 hp)
  have hlub : ∀ c r, (∀ p ∈ F, dist p c ≤ r) → f c ≤ r := fun c r h =>
    Finset.sup'_le hne _ (fun p hp => h p (Multiset.mem_toFinset.1 hp))
  obtain ⟨p₀, hp₀⟩ := hne
  have hp₀F : p₀ ∈ F := Multiset.mem_toFinset.1 hp₀
  have hmem : p₀ ∈ Metric.closedBall p₀ (f p₀) :=
    Metric.mem_closedBall_self (le_trans dist_nonneg (hle p₀ p₀ hp₀F))
  obtain ⟨c, -, hc⟩ := (isCompact_closedBall p₀ (f p₀)).exists_isMinOn ⟨p₀, hmem⟩
    hcont.continuousOn
  refine ⟨c, f c, hle c, fun c' r' h' => ?_⟩
  have hfc' := hlub c' r' h'
  by_cases hb : c' ∈ Metric.closedBall p₀ (f p₀)
  · exact le_trans (isMinOn_iff.1 hc c' hb) hfc'
  · have hp0 : f c ≤ f p₀ := isMinOn_iff.1 hc p₀ hmem
    rw [Metric.mem_closedBall, not_le, dist_comm] at hb
    have := hle c' p₀ hp₀F
    linarith

/-- If `h : HasRegularPartition F c m`, i.e. `F` is the sum of parts each of which is a regular `m`-gon with centre `c`, then `m` divides the cardinality of `F`: each part has `m` points, so the total cardinality is a sum of multiples of `m`. -/
theorem dvd_card_of_hasRegularPartition {F : Multiset P} {c : P} {m : ℕ}
    (h : HasRegularPartition F c m) : m ∣ Multiset.card F := by
  obtain ⟨parts, rfl, hQ⟩ := h
  show m ∣ Multiset.card (Multiset.join parts)
  rw [Multiset.card_join]
  apply Multiset.dvd_sum
  intro x hx
  obtain ⟨Q, hQm, rfl⟩ := Multiset.mem_map.1 hx
  obtain ⟨p, rfl⟩ := hQ Q hQm
  simp

end MobilityMatters.Survey.PatternFormation.Shared.DupExistsIsseccentre
