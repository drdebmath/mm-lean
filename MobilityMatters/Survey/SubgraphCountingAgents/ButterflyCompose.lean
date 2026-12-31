module

public import MobilityMatters.Survey.SubgraphCountingAgents.ButterflyPhases
public import MobilityMatters.Survey.SubgraphCountingAgents.TriangleCompose
public import MobilityMatters.Survey.SubgraphCountingAgents.Shared.Helpers19

@[expose] public section

/-!
# Compose the phases and handle the singleton (hub task #2393 split)

The three synchronous phases (setup, discovery, convoy) run one after the other under one rule
`TRule 3` whose data value is the phase tag. A phase hands off in its common first-ready round:
every agent stays and restarts the next phase with the register given by `ready`. Homes never
change (the dispersed start `Injective (R.pos 0)` is a bijection, `k = n`), and the reporting round
is the convoy's. On the one-node graph the degree is `0`, every agent stays with its initial light
and the output `some 0` is the butterfly count `0`. Budgets add (`budget_add`).

| source | Lean name | status |
|---|---|---|
| [Chand2025Butterfly] Thm 3.5 + Thm 4.4 (1) | `bflyCert_of_phases` | PROVED (CONDITIONAL: the phase certificates `BSetupCert`, `BDiscoveryCert`, `BCountingCert` and `BflyPairFormula` are its hypotheses) |
| no butterfly on one node | `singleton_butterflies` | PROVED |
-/

namespace MobilityMatters.Survey.SubgraphCountingAgents.ButterflyCompose

open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.SubgraphCountingAgents.TriangleSpec
open MobilityMatters.Survey.SubgraphCountingAgents.TrianglePhases
open MobilityMatters.Survey.SubgraphCountingAgents.ButterflyPhases
open MobilityMatters.Survey.SubgraphCountingAgents.TriangleCompose

/-- The one-node graph has no butterfly (a butterfly has four nodes). -/
theorem singleton_butterflies {w : GraphAgentInstance} (hn : w.n = 1)
    (v : Fin w.n) : (letI := w.hAdj; Specs.butterfliesAt w.H v) = 0 := by
  classical
  simp only [Specs.butterfliesAt, Finset.card_eq_zero, Finset.filter_eq_empty_iff,
    Finset.mem_powersetCard]
  intro s hs _
  have hcard := hs.2
  have hle := Finset.card_le_univ s
  simp only [Fintype.card_fin] at hle
  omega

/-- Setup, discovery and convoy phases with the pair formula give a rule with `BflyCert`. -/
theorem bflyCert_of_phases :
    (∃ (rule : TRule 1) (ready : ∀ D, TMem 1 D → Option ℕ) (C : ℕ), BSetupCert rule ready C) →
    (∃ (rule : TRule 1) (ready : ∀ D, TMem 1 D → Option ℕ) (C : ℕ),
      BDiscoveryCert rule ready C) →
    (∃ (rule : TRule 1) (out : ∀ D, TMem 1 D → Option ℕ) (C : ℕ), BCountingCert rule out C) →
    BflyPairFormula →
    ∃ (ds : ℕ) (_ : 1 ≤ ds) (rule : TRule ds) (init : ∀ D, TMem ds D)
      (out : ∀ D, TMem ds D → Option ℕ) (C : ℕ), ButterflySpec.BflyCert ds rule init out C := by
  rintro ⟨setup, sr, Cs, hs⟩ ⟨discovery, dr, Cd, hd⟩ ⟨counting, out, Cc, hc⟩ pairs
  let rules : Fin 3 → TRule 1 := fun tag =>
    if tag = 0 then setup else if tag = 1 then discovery else counting
  let next : Fin 3 → ∀ D, TMem 1 D → Option ℕ := fun tag D lt =>
    if tag = 0 then sr D lt else if tag = 1 then dr D lt else none
  let C := Cs + Cd + Cc + 2
  refine ⟨3, by decide, composedRule rules next, composedInit, composedOut out, C, ?_⟩
  intro w k R hinj hbip
  by_cases hn : w.n = 1
  · have hlight (t : ℕ) (i : Fin k) : R.lt t i = R.lt 0 i := by
      induction t with
      | zero => rfl
      | succ t ih =>
        rw [(R.hstep t i).2]
        simpa only [composedRule, singleton_degree hn, ite_eq_left, Prod.fst] using ih
    refine ⟨?_, ?_, 0, Nat.zero_le _, ?_, ?_⟩
    · intro t i
      simp [hlight, R.hlt0, composedInit, tagged, phaseLight]
    · intro _ t i
      rw [hlight, R.hlt0]
    · intro v
      have hk := R.hkn
      let i : Fin k := ⟨0, by omega⟩
      refine ⟨i, Fin.ext ?_⟩
      have h₁ := (R.pos 0 i).isLt
      have h₂ := v.isLt
      omega
    · intro i
      rw [singleton_butterflies hn, R.hlt0]
      rfl
  have hn₂ : 2 ≤ w.n := by
    obtain ⟨v⟩ := R.hconn.nonempty
    have := v.isLt
    omega
  have hdeg := degree_nonzero R.hconn hn₂
  have hbij : Function.Bijective (R.pos 0) := by
    rw [Fintype.bijective_iff_injective_and_card]
    exact ⟨hinj, by simp [R.hkn]⟩
  -- setup
  let S := startPhase R (rules 0) (R.pos 0) (fun _ => 0)
  have hS : BSetupCert (rules 0) sr Cs := hs
  obtain ⟨bs, s, hsTime, par, side, htree, hsHome, hsBefore, hsReady⟩ :=
    hS w k S hn₂ hbij (fun _ => rfl)
  have simS (t : ℕ) (ht : t ≤ s) :=
    simulatePhase R 0 S 0 hdeg rfl (funext fun i => R.hlt0 i) t
      (fun u hu i => hsBefore u (by omega) i)
  have atS := simS s (Nat.le_refl s)
  simp only [Nat.zero_add] at atS
  let sc : Fin k → ℕ := fun i => sideCode (par i) (side i)
  have passS := handoff R 0 sc hdeg atS.2 hsReady
  let a := s + 1
  -- discovery
  let Dsc := startPhase R (rules 1) (R.pos 0) sc
  have hD : BDiscoveryCert (rules 1) dr Cd := hd
  obtain ⟨bd, d, hdTime, hdHome, hdBefore, hdReady⟩ :=
    hD w k Dsc par side hn₂ hbip hbij htree (fun _ => rfl)
  have simD (t : ℕ) (ht : t ≤ d) :=
    simulatePhase R 1 Dsc a hdeg (passS.1.trans (atS.1.trans (funext fun i => hsHome i)))
      (passS.2.trans (funext fun i => by rw [phaseRun_label S s i]; rfl)) t
      (fun u hu i => by
        change dr w.D (Dsc.lt u i) = none
        exact hdBefore u (by omega) i)
  have atD := simD d (Nat.le_refl d)
  let b := a + d + 1
  let packed : Fin k → ℕ := fun i =>
    Nat.pair (sc i) (nbrCode (neighbourLabels w (R.pos 0) R.lab i))
  have passD := handoff R 1 packed hdeg atD.2 (fun i => by
    change dr w.D (Dsc.lt d i) = some (packed i)
    exact hdReady i)
  -- convoy
  let T := startPhase R (rules 2) (R.pos 0) packed
  have hT : BCountingCert (rules 2) out Cc := hc
  obtain ⟨bt, r, htTime, htReady⟩ := hT w k T par side hn₂ hbij htree (fun _ => rfl)
  have simT (t : ℕ) :=
    simulatePhase R 2 T b hdeg
      (passD.1.trans (atD.1.trans (funext fun i => hdHome i)))
      (passD.2.trans (funext fun i => by rw [phaseRun_label Dsc d i]; rfl)) t
      (fun _ _ _ => rfl)
  have memLe (c : ℕ) (hle : c ≤ C) :
      c * (w.D * Nat.log2 w.n) + c ≤ C * (w.D * Nat.log2 w.n) + C :=
    Nat.add_le_add (Nat.mul_le_mul_right _ hle) hle
  refine ⟨?_, fun h => (hn h).elim, b + r, ?_, ?_, ?_⟩
  · intro t i
    by_cases hts : t ≤ s
    · have e := congrFun (simS t hts).2 i
      rw [Nat.zero_add] at e
      rw [e]
      exact (bs t i).trans (memLe Cs (by dsimp [C]; omega))
    by_cases htd : t ≤ a + d
    · have e := congrFun (simD (t - a) (by omega)).2 i
      rw [show a + (t - a) = t by dsimp [a]; omega] at e
      rw [e]
      exact (bd (t - a) i).trans (memLe Cd (by dsimp [C]; omega))
    · have e := congrFun (simT (t - b)).2 i
      rw [show b + (t - b) = t by dsimp [b]; omega] at e
      rw [e]
      exact (bt (t - b) i).trans (memLe Cc (by dsimp [C]; omega))
  · unfold budget at hsTime hdTime htTime
    dsimp [b, a, C]
    simp only [Nat.add_mul] at hsTime hdTime htTime ⊢
    omega
  · intro v
    obtain ⟨i, hi⟩ := hbij.2 v
    refine ⟨i, ?_⟩
    rw [(simT r).1, (htReady i).1]
    exact hi
  · intro i
    rw [(simT r).1, congrFun (simT r).2 i]
    change out w.D (projected (tagged 2 (T.lt r i))) = _
    rw [projected_tagged, (htReady i).2, (htReady i).1,
      pairs w k (T.pos 0) T.lab hbij T.hlab hbip i]

end MobilityMatters.Survey.SubgraphCountingAgents.ButterflyCompose
