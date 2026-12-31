module

public import MobilityMatters.Variants.Gathering.LightsSsyncHybridDefs
public import MobilityMatters.Variants.Gathering.TwoColourAwareConvergence
public import MobilityMatters.Variants.Gathering.TwoColourSingletonPhase

@[expose] public section

/-!
# gathering/lights-ssync: from an onLDS invariant or a singleton-A configuration, the hybrid run gathers (hub task 915)

[Terai2023Gathering] Lemmas 9--14 (pp.17--20, local-aware reading): once a configuration satisfies
the onLDS invariant `Inv` (collinear, so `InAlg1`) or has one A point and some B robot
(`SingletonA`, the A robots stay, the B robots go to the A point), every later round is an
Algorithm 1 round and the run gathers. Reuse `aware_gathers`, `inv_step` and the singleton-A
phase lemmas (`TwoColourSingletonPhase`).
-/

namespace MobilityMatters.Survey.Gathering.LightsSsyncHybrid

open Classical MobilityMatters MobilityMatters.Common MobilityMatters.Plane
open MobilityMatters.Schedule MobilityMatters.Assemble.Plane MobilityMatters.Survey.Gathering.Models
open MobilityMatters.Problems MobilityMatters.Formalization
open MobilityMatters.Survey.Gathering.TwoColourAwareNative
open MobilityMatters.Variants.Gathering.TwoColourProgram

/-- The onLDS invariant puts every occupied point on the segment of the longest pair, so the
colour supports are collinear. -/
theorem collinear_of_inv {n : ℕ} {cfg : Variants.Gathering.TwoColourProgram.Config n}
    (h : Inv cfg) :
    Collinear ℝ ((support cfg A ∪ support cfg B : Finset P) : Set P) := by
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨(ends cfg).1, (ends cfg).2 - (ends cfg).1, fun x hx => ?_⟩
  have hx' : x ∈ seenSet cfg := by
    rw [Finset.mem_coe, Finset.mem_union] at hx
    rw [mem_seenSet_iff]
    rcases hx with hx | hx
    · obtain ⟨j, -, hj⟩ := (mem_support_iff cfg A x).mp hx
      exact ⟨j, hj⟩
    · obtain ⟨j, -, hj⟩ := (mem_support_iff cfg B x).mp hx
      exact ⟨j, hj⟩
  obtain ⟨a, b, ha, hb, hab, hxe⟩ := h.1 x hx'
  refine ⟨b, ?_⟩
  rw [vadd_eq_add, ← hxe]
  have hab' : a = 1 - b := by linarith
  subst hab'
  rw [smul_sub, sub_smul, one_smul]
  abel

/-- Every colour is A or B. -/
theorem colour_A_or_B (c : Fin 2) : c = A ∨ c = B := by
  fin_cases c
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- With one A point `g` and some B robot, Algorithm 1 keeps every colour and sends every robot
to `g` (lines 12--13 and 18). -/
theorem rule_singletonA {n : ℕ} {cfg : Variants.Gathering.TwoColourProgram.Config n} {g : P}
    (hA : support cfg A = {g}) (hB : (support cfg B).Nonempty) (i : Fin n) (lp : P × P) :
    awareRuleLP cfg i lp = ((cfg i).2, g) := by
  have h1 : (support cfg A).card = 1 := by rw [hA]; rfl
  have hA0 : support cfg A ≠ ∅ := by rw [hA]; exact Finset.singleton_ne_empty g
  unfold awareRuleLP ruleCoreLP
  rw [ite_eq_right hB.ne_empty, ite_eq_right hA0]
  by_cases hc : (cfg i).2 = A
  · rw [ite_eq_left hc, ite_eq_left h1, position_eq_of_A hA i hc]
  · rw [ite_eq_right hc, ite_eq_left h1, hA, onlyPoint_singleton]

/-- One hybrid round from a singleton-A configuration: a singleton-A round that keeps every
colour, so the configuration stays singleton-A. -/
theorem singletonA_round {n : ℕ} {D : GlobalRule} {act : Set (Fin n)} {τ : Fin n → ℝ}
    {cfg cfg' : Variants.Gathering.TwoColourProgram.Config n} {g : P}
    (hA : support cfg A = {g}) (hB : (support cfg B).Nonempty)
    (hs : IsHybridStep D 1 act τ cfg cfg') :
    IsSingletonAStep g 1 act τ cfg cfg' ∧ (∀ i, (cfg' i).2 = (cfg i).2) := by
  have hin : InAlg1 (support cfg A) (support cfg B) := Or.inr ⟨by rw [hA]; rfl, hB⟩
  have hcol : ∀ i, (cfg' i).2 = (cfg i).2 := by
    intro i
    by_cases hi : i ∈ act
    · obtain ⟨lp, -, he⟩ := hs.alg1 hin i hi
      rw [he, rule_singletonA hA hB i lp]
    · rw [hs.idle i hi]
  refine ⟨⟨fun i => ?_, fun i _ hc => (hcol i).trans hc, fun i _ hp => ?_,
    fun i _ => hcol i⟩, hcol⟩
  · by_cases hi : i ∈ act
    · obtain ⟨lp, -, he⟩ := hs.alg1 hin i hi
      rw [he, rule_singletonA hA hB i lp, ite_eq_left hi]
    · rw [hs.idle i hi, ite_eq_right hi]
  · rw [hcol i]
    rcases colour_A_or_B (cfg i).2 with hc | hc
    · exact absurd (position_eq_of_A hA i hc) hp
    · exact hc

theorem hybrid_gathers_of_entry {n : ℕ} [NeZero n] {D : GlobalRule} {σ : RoundSchedule (Fin n)}
    (hfair : σ.Fair) (cfg : ℕ → Variants.Gathering.TwoColourProgram.Config n)
    (τ : ℕ → Fin n → ℝ)
    (hstep : ∀ t, IsHybridStep D 1 (σ t) (τ t) (cfg t) (cfg (t + 1)))
    (h0 : Inv (cfg 0) ∨ SingletonA (cfg 0)) :
    ∃ T g, ∀ t ≥ T, ∀ i, (cfg t i).1 = g := by
  rcases h0 with hI | hS
  · have hA1 : ∀ t, Inv (cfg t) → IsAwareStep 1 (σ t) (τ t) (cfg t) (cfg (t + 1)) :=
      fun t h => ⟨(hstep t).alg1 (Or.inl (collinear_of_inv h)), (hstep t).idle⟩
    have hinv : ∀ t, Inv (cfg t) := by
      intro t
      induction t with
      | zero => exact hI
      | succ t ih => exact inv_step one_pos ih (hA1 t ih)
    exact aware_gathers hfair one_pos cfg τ (fun t => hA1 t (hinv t)) hI
  · obtain ⟨g, hg⟩ := Finset.card_eq_one.mp hS.1
    have hJ : ∀ t, support (cfg t) A = {g} ∧ (support (cfg t) B).Nonempty := by
      intro t
      induction t with
      | zero => exact ⟨hg, hS.2⟩
      | succ t ih =>
        obtain ⟨hst, hcol⟩ := singletonA_round ih.1 ih.2 (hstep t)
        refine ⟨hst.supportA ih.1, ?_⟩
        obtain ⟨x, hx⟩ := ih.2
        obtain ⟨j, hjc, -⟩ := (mem_support_iff (cfg t) B x).mp hx
        exact ⟨_, (mem_support_iff (cfg (t + 1)) B _).mpr ⟨j, (hcol j).trans hjc, rfl⟩⟩
    obtain ⟨T, hT⟩ := singletonA_gathers_of_steps hfair one_pos cfg g τ hg
      (fun t _ => (singletonA_round (hJ t).1 (hJ t).2 (hstep t)).1)
    exact ⟨T, g, fun t ht i => (hT t ht i).1⟩

end MobilityMatters.Survey.Gathering.LightsSsyncHybrid
