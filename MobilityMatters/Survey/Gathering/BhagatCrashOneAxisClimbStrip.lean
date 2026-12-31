module

public import MobilityMatters.Survey.Gathering.BhagatCrashOneAxisProgram
public import MobilityMatters.Survey.Gathering.BhagatCrashOneAxisCapture
public import MobilityMatters.Survey.Gathering.BhagatCrashOneAxisClimbMono
public import MobilityMatters.Survey.Gathering.BhagatCrashOneAxisTopHold
public import MobilityMatters.Survey.Gathering.BhagatCrashOneAxisStripBox
public import MobilityMatters.Survey.Gathering.BhagatCrashOneAxisStripLow
public import MobilityMatters.Survey.Gathering.BhagatCrashOneAxisStripHigh

@[expose] public section

/-!
# `GatheringObstructed`: one strip of the climb is emptied

Hub task #1219 (reach, part of the climb #1196), subtask: [Bhagat2016Faulttolerant] §4.3, Lemma 7
and Theorem 3 p.60-61.  Hypotheses `hrule`/`hfair`/`htop` as in `BhagatCrashOneAxisClimb.climb`.

`strip`: after the crash times (`T₂`), let `ℓ` be `g 1` or the height of a crashed robot, and let no
crashed robot stand strictly between `lo` and `ℓ`.  If from some time on every correct robot is at
height at least `lo`, then from some time on every correct robot is at height at least `ℓ`.
`reach` (#1219) iterates it over the finitely many heights of crashed robots and `g 1`.

| Source | Lean name | Status |
|---|---|---|
| crashed robots have no event after their crash time, so their positions are fixed from `T₂` | `strip_frozen` | PROVED |
| [Bhagat2016Faulttolerant] Lemma 7 / Theorem 3 p.60-61, one strip of the climb is emptied | `strip` | PROVED (from `strip_box` #1292, `strip_low` #1293 and `strip_high` #1294, the Zeno case; all sorry-free) |

Proof: heights of correct robots are monotone after `T₁` (`climb_mono`).  If every correct robot
reaches height `ℓ` after `T₁`, it stays there; take the latest of these times.  Otherwise a correct
robot `i₀` stays below `ℓ`; the abscissae are bounded (`strip_box`), and either the heights of the
correct robots below `ℓ` stay below some `m < ℓ` (`strip_low`, Case 1) or they approach `ℓ`
(`strip_high`, Case 2, the Zeno case); both are impossible.
-/

namespace MobilityMatters.Survey.Gathering.BhagatCrashOneAxisClimbStrip

open MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Plane
open MobilityMatters.Survey.Gathering.BhagatCrashOneAxisProgram

/-- Crashed robots are frozen from `T₂` on. -/
theorem strip_frozen {axes : PlaneAxes} {k : ℕ} {alg : PlaneAlgo axes k}
    (r : PlaneEventRun axes alg) (d : PlaneEventCrash r) (T₂ : ℕ)
    (hcr : ∀ j ∈ d.crashed, d.crashAt j ≤ T₂) :
    ∀ j ∈ d.crashed, ∀ t ≥ T₂, r.posAt t j = r.posAt T₂ j := by
  intro j hj t ht
  induction t, ht using Nat.le_induction with
  | base => rfl
  | succ t ht ih =>
    rw [BhagatCrashOneAxisTopHold.hold_frozen r t j
      (d.frozen j hj t (le_trans (hcr j hj) ht)), ih]

theorem strip {axes : PlaneAxes} {k : ℕ} {alg : PlaneAlgo axes k}
    (r : PlaneEventRun axes alg) (d : PlaneEventCrash r)
    (hrule : ∀ t i a cf, r.ev t = .compute i → (r.state t).phase i = .looked a cf →
      ∃ (b : Bool) (τ : ℝ), (r.state (t + 1)).phase i =
        .moving (stopPoint (r.posAt t i)
          (bdestB b (r.posAt t i) (Finset.univ.image fun j => ((cf j).1 : P))) τ 1))
    (hfair : ∀ i, i ∉ d.crashed → ∀ T, ∃ t ≥ T, r.Completes t i)
    (T : ℕ) (g : P)
    (htop : ∀ t ≥ T,
      ((∃ j, r.posAt t j = g) ∧
        ∀ j, r.posAt t j 1 ≤ g 1 ∧ (r.posAt t j 1 = g 1 → r.posAt t j = g)) ∧
      (∀ j, j ∉ d.crashed → ∀ y : P, (r.state t).phase j = .moving y →
        y 1 ≤ g 1 ∧ (y 1 = g 1 → y = g)) ∧
      (∀ j, j ∉ d.crashed → ∀ a cf, (r.state t).phase j = .looked a cf →
        (∃ l, (show P from (cf l).1) = g) ∧
          ∀ l, (show P from (cf l).1) 1 ≤ g 1 ∧ ((show P from (cf l).1) 1 = g 1 → (show P from (cf l).1) = g)))
    (T₂ : ℕ) (hT₂ : T ≤ T₂) (hcr : ∀ j ∈ d.crashed, d.crashAt j ≤ T₂)
    (lo ℓ : ℝ) (hℓ : ℓ = g 1 ∨ ∃ j ∈ d.crashed, r.posAt T₂ j 1 = ℓ)
    (hgap : ∀ j ∈ d.crashed, ¬ (lo < r.posAt T₂ j 1 ∧ r.posAt T₂ j 1 < ℓ))
    (hlo : ∃ T₄ : ℕ, ∀ t ≥ T₄, ∀ i, i ∉ d.crashed → lo ≤ r.posAt t i 1) :
    ∃ T₃ : ℕ, ∀ t ≥ T₃, ∀ i, i ∉ d.crashed → ℓ ≤ r.posAt t i 1 := by
  classical
  obtain ⟨T₁, -, hmono⟩ :=
    BhagatCrashOneAxisClimbMono.climb_mono r d hrule hfair T g htop
  have hup : ∀ i, i ∉ d.crashed → ∀ t ≥ T₁, ∀ u ≥ t, r.posAt t i 1 ≤ r.posAt u i 1 := by
    intro i hi t ht u hu
    induction u, hu using Nat.le_induction with
    | base => exact le_rfl
    | succ u hu ih => exact ih.trans (hmono u (le_trans ht hu) i hi).1
  by_cases hall : ∀ i, i ∉ d.crashed → ∃ t ≥ T₁, ℓ ≤ r.posAt t i 1
  · choose! τ hτ1 hτ2 using hall
    refine ⟨T₁ + Finset.univ.sup τ, fun t ht i hi => ?_⟩
    have h1 : τ i ≤ t :=
      le_trans (Finset.le_sup (Finset.mem_univ i)) (le_trans (Nat.le_add_left _ _) ht)
    exact (hτ2 i hi).trans (hup i hi (τ i) (hτ1 i hi) t h1)
  · exfalso
    push Not at hall
    obtain ⟨i₀, hi₀, hstuck⟩ := hall
    have hfrz := strip_frozen r d T₂ hcr
    obtain ⟨X₀, X₁, TX, hbox⟩ := BhagatCrashOneAxisStripBox.strip_box r d hrule hfair T g htop T₂ hT₂ hcr
    by_cases hhigh : ∀ m < ℓ, ∀ T₅ : ℕ, ∃ t ≥ T₅, ∃ i, i ∉ d.crashed ∧
        m < r.posAt t i 1 ∧ r.posAt t i 1 < ℓ
    · exact BhagatCrashOneAxisStripHigh.strip_high r d hrule hfair T g htop T₂ hT₂ hcr lo ℓ hℓ hgap hlo hfrz X₀ X₁ TX hbox
        i₀ hi₀ T₁ hstuck hhigh
    · push Not at hhigh
      obtain ⟨m, hm, T₅, hT₅⟩ := hhigh
      exact BhagatCrashOneAxisStripLow.strip_low r d hrule hfair T g htop T₂ hT₂ hcr lo ℓ hℓ hgap hlo hfrz X₀ X₁ TX hbox
        i₀ hi₀ T₁ hstuck m hm T₅
        (fun t ht i hi hlt => not_lt.1 fun h => absurd (hT₅ t ht i hi h) (not_le.2 hlt))

end MobilityMatters.Survey.Gathering.BhagatCrashOneAxisClimbStrip
