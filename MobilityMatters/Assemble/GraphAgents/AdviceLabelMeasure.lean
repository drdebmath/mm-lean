module

public import MobilityMatters.Assemble.GraphAgents.ArbitraryLabels
public import MobilityMatters.Formalization.Framework.NatQuantity
public import MobilityMatters.Assemble.GraphAgents.Advice

@[expose] public section

/-!
# Advice, positive labels, the bit length of the smallest label, and the label indices
(hub task #1645; [Devismes2026Homonymous]; #265 route C, for #1365)

Additive engine code for the homonymous gathering variant (no existing model changes; the generator
2b that assembles `GatheringGraphs/Homonymous` from it is patch text for the coordinator).
Step-1 contract approved by the coordinator on 4 Dec 2026.

* **(a) Advice.**  The generic oracle-advice transformer `Model.withAdvice` (`AdvisedAlgo`,
  `adviceSize`, `noAdvice`, `withAdvice_noAdvice`) is the shared core of
  `Assemble/GraphAgents/Advice.lean`.  Here: a program family that reads the advice
  (`adviceProgram K` starts in state `|K|`), its satisfiability on every well-formed instance
  (`advice_satisfiable`) and non-triviality (`advice_nontrivial`: the same decoder with two oracles
  runs two different programs on the same instance; the no-advice run is constant).
* **(b) Labels.**  `composeArbitraryT`: the team-from-instance builder `composeU` (the homonymous
  model is `composeT … parts_homonymous`, i.e. `composeU` since its knowledge meaning has
  `knowsBound = false`) with the instance predicate replaced by `Parts.arbitraryInstanceOk`
  (positive labels, `∀ i, 0 < labels i`, and no bound `labels i < team + labelBound`), and
  `minLabel`/`labelSpace`/`startDistance` from `ArbitraryLabelsCore`.  No new label-space
  constructor and no Core edit: `LabelSpace.any` admits label `0` and bounds nothing, so the
  positivity conjunct is the only missing piece, which `arbitraryInstanceOk` supplies.  Equivalence
  with `composeU` (`composeArbitraryT_eq_composeU`, `composeArbitraryT_admits_iff_composeU`) on the
  instances with positive labels below `team + labelBound`.  The `knowsBound = true` branch of
  `composeT` (`withBoundFixed`) is out of scope.
* **(c) Measure.**  `labelBits M w = Nat.size (M.minLabel w)`, the length `|λ|` of the binary
  representation of the smallest label (`labelBits_spec`), exposed as the `Model.WithNat` quantity
  `withLabelBits M`, and the shape `PolyInSizeLabelBits` (time polynomial in `n` and `|λ|`).
  It reads the MIN label; #141's told `λ` is the MAX label (`GraphAgentsArbitraryLabels.labelSpace`):
  different quantities, no shared definition needed.
* **(d) Indices** ([Devismes2026Homonymous] §1.2: "the greatest common divisor of all the
  multiplicities of the labels in L will be called the symmetry index of L, while the largest
  multiplicity of any label in L will be called the multiplicity index"): `multiplicity`,
  `multiplicityIndex` (μ), `symmetryIndex`, with `symmetryIndex ∣ multiplicity`, positivity,
  `symmetryIndex ≤ μ`, and both equal to `1` for distinct labels.

| Source | Lean name | Status |
|---|---|---|
| Devismes2026Homonymous §1.2, pp. 2–3 (positive labels and common advice) | `composeArbitraryT`, `advice_satisfiable`, `advice_nontrivial` | DEFINED; generic engine facts PROVED |
| Devismes2026Homonymous Theorems 3.1 and 4.1 (label indices and size parameters) | `symmetryIndex`, `multiplicityIndex`, `withLabelBits` | DEFINED (indices and measure defined; Theorems 3.1 and 4.1 restated by #1365) |

Limits: the satisfiability theorem takes a well-formed instance as a hypothesis (the concrete
homonymous witness belongs with the 2b sanity file, which can import the meanings of
`parts_homonymous`); non-triviality is about the program run, not a goal difference.
-/

namespace MobilityMatters.Assemble.GraphAgents.AdviceLabelMeasure

open MobilityMatters.Formalization MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Assemble.GraphAgents.Compose

noncomputable section

/-! ## (b) Positive, unbounded labels in the team-from-instance builder -/

/-- **The team-from-instance builder with positive, unbounded labels**: `composeU` with the
instance predicate `Parts.arbitraryInstanceOk` and the label measures of `ArbitraryLabelsCore`. -/
def composeArbitraryT (axes : GraphAgentAxes) (goal : GraphAgentGoal) (epochs : Bool) (X : Parts) :
    Model :=
  { composeU axes goal epochs X with
    admits := fun _ w => X.arbitraryInstanceOk axes w
    labelSpace := GraphAgentsArbitraryLabels.labelSpace
    minLabel := GraphAgentsArbitraryLabels.minLabel
    startDistance := GraphAgentsArbitraryLabels.startDistance }

variable (axes : GraphAgentAxes) (goal : GraphAgentGoal) (epochs : Bool) (X : Parts)

@[simp] theorem composeArbitraryT_admits (u : (composeArbitraryT axes goal epochs X).Algo)
    (w : GraphAgentInstance) :
    (composeArbitraryT axes goal epochs X).admits u w ↔ X.arbitraryInstanceOk axes w := Iff.rfl

theorem composeArbitraryT_labels_pos {u : (composeArbitraryT axes goal epochs X).Algo}
    {w : GraphAgentInstance} (h : (composeArbitraryT axes goal epochs X).admits u w) (i : Fin w.team) :
    0 < w.labels i :=
  h.2.2.1 i

theorem composeU_admits' (u : (composeU axes goal epochs X).Algo) (w : GraphAgentInstance) :
    (composeU axes goal epochs X).admits u w ↔ X.instanceOk axes w := by
  change (w.team = max 1 w.team ∧ X.instanceOk axes w) ↔ _
  rw [Nat.max_eq_right w.hteam]
  simp

theorem arbitraryInstanceOk_iff_instanceOk (w : GraphAgentInstance) (hpos : ∀ i, 0 < w.labels i)
    (hbound : ∀ i, w.labels i < w.team + w.labelBound) :
    X.arbitraryInstanceOk axes w ↔ X.instanceOk axes w := by
  constructor
  · rintro ⟨h1, h2, _, h4⟩
    exact ⟨h1, h2, hbound, h4⟩
  · rintro ⟨h1, h2, _, h4⟩
    exact ⟨h1, h2, hpos, h4⟩

theorem composeArbitraryT_eq_composeU (u : (composeU axes goal epochs X).Algo) (w : GraphAgentInstance) :
    ((composeArbitraryT axes goal epochs X).goal u w ↔ (composeU axes goal epochs X).goal u w) ∧
    ((composeArbitraryT axes goal epochs X).Solves u w ↔ (composeU axes goal epochs X).Solves u w) ∧
    (composeArbitraryT axes goal epochs X).time u w = (composeU axes goal epochs X).time u w ∧
    ((composeArbitraryT axes goal epochs X).timeBounded u w ↔
      (composeU axes goal epochs X).timeBounded u w) ∧
    (composeArbitraryT axes goal epochs X).bits u w = (composeU axes goal epochs X).bits u w ∧
    (composeArbitraryT axes goal epochs X).teamAt u w = (composeU axes goal epochs X).teamAt u w ∧
    (composeArbitraryT axes goal epochs X).coloursAt u w = (composeU axes goal epochs X).coloursAt u w ∧
    (composeArbitraryT axes goal epochs X).moves u w = (composeU axes goal epochs X).moves u w ∧
    (composeArbitraryT axes goal epochs X).diameter w = (composeU axes goal epochs X).diameter w :=
  ⟨Iff.rfl, Iff.rfl, rfl, Iff.rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem composeArbitraryT_admits_iff_composeU (u : (composeU axes goal epochs X).Algo)
    (w : GraphAgentInstance) (hpos : ∀ i, 0 < w.labels i)
    (hbound : ∀ i, w.labels i < w.team + w.labelBound) :
    (composeArbitraryT axes goal epochs X).admits u w ↔ (composeU axes goal epochs X).admits u w := by
  rw [composeU_admits']
  exact arbitraryInstanceOk_iff_instanceOk axes X w hpos hbound

/-! ## (c) The bit length of the smallest label -/

/-- **`|λ|`**: the bit length of the smallest label (`Nat.size`, `= ⌊log₂ λ⌋ + 1` for `λ ≥ 1`). -/
def labelBits (M : Model) (w : M.World) : ℕ := Nat.size (M.minLabel w)

/-- The model with `|λ|` as its named natural quantity `"labelBits"`. -/
def withLabelBits (M : Model) : Model.WithNat "labelBits" :=
  { M with q := labelBits M }

@[simp] theorem withLabelBits_q (M : Model) (w : M.World) : (withLabelBits M).q w = labelBits M w := rfl
@[simp] theorem withLabelBits_toModel (M : Model) : (withLabelBits M).toModel = M := rfl

/-- **Time polynomial in `n` and `|λ|`**: a uniform time bound `c · (n + |λ| + 1)^d` on every
admitted instance. -/
def PolyInSizeLabelBits (M : Model) (alg : M.Algo) : Prop :=
  ∃ c d : ℕ, ∀ w, M.admits alg w →
    M.timeBounded alg w ∧ M.time alg w ≤ c * (M.size w + labelBits M w + 1) ^ d

theorem labelBits_spec (M : Model) (w : M.World) (h : 0 < M.minLabel w) :
    0 < labelBits M w ∧ 2 ^ (labelBits M w - 1) ≤ M.minLabel w ∧ M.minLabel w < 2 ^ labelBits M w := by
  have hpos : 0 < labelBits M w := Nat.size_pos.mpr h
  refine ⟨hpos, Nat.lt_size.mp (by unfold labelBits at *; omega), Nat.lt_size_self _⟩

theorem composeArbitraryT_labelBits {u : (composeArbitraryT axes goal epochs X).Algo}
    {w : GraphAgentInstance} (h : (composeArbitraryT axes goal epochs X).admits u w) :
    labelBits (composeArbitraryT axes goal epochs X) w =
        Nat.size (GraphAgentsArbitraryLabels.minLabel w) ∧
      0 < labelBits (composeArbitraryT axes goal epochs X) w ∧
      ∀ i, labelBits (composeArbitraryT axes goal epochs X) w ≤ Nat.size (w.labels i) := by
  obtain ⟨i, hi⟩ := GraphAgentsArbitraryLabels.minLabel_attained w
  refine ⟨rfl, Nat.size_pos.mpr ?_, fun j => Nat.size_le_size (GraphAgentsArbitraryLabels.minLabel_le w j)⟩
  change 0 < GraphAgentsArbitraryLabels.minLabel w
  rw [← hi]
  exact composeArbitraryT_labels_pos axes goal epochs X h i


/-! ## (a) Advice on the arbitrary-label builder: satisfiability and non-triviality -/

/-- A program that reads the advice: it starts in state `|K|` and stays. -/
def adviceProgram (K : List Bool) : GraphUniformProgram where
  states := K.length + 1
  hstates := Nat.succ_pos _
  dataStates := 1
  hdata := le_rfl
  usesReg := true
  init := ⟨K.length, Nat.lt_succ_self _⟩
  initLight := fun _ => ⟨⟨none, 0⟩, none, (0 : ℕ)⟩
  compute := fun _ s v => (s, v.own, .stay)
  output := fun _ => ⟨fun _ _ => ⟨none, none, none, none⟩⟩

theorem adviceProgram_admissible (K : List Bool) : X.uniformAdmissible (adviceProgram K) :=
  fun _ _ _ _ => rfl

theorem adviceProgram_init (K : List Bool) : ((adviceProgram K).init : ℕ) = K.length := rfl

/-- The number of states of the program records the length of the advice it read. -/
theorem adviceProgram_states (K : List Bool) : (adviceProgram K).states = K.length + 1 := rfl

/-- The advised algorithm with decoder `adviceProgram` and the given oracle. -/
def readsAdvice (oracle : GraphAgentInstance → List Bool) :
    AdvisedAlgo (composeArbitraryT axes goal epochs X) where
  prog K := ⟨adviceProgram K, adviceProgram_admissible X K⟩
  oracle := oracle
  sameTeam _ := rfl

theorem readsAdvice_run (oracle : GraphAgentInstance → List Bool) (w : GraphAgentInstance) :
    ((readsAdvice axes goal epochs X oracle).run w).1 = adviceProgram (oracle w) := rfl

theorem advice_satisfiable (w : GraphAgentInstance) (hw : X.arbitraryInstanceOk axes w) :
    ∃ a : AdvisedAlgo (composeArbitraryT axes goal epochs X),
      (composeArbitraryT axes goal epochs X).withAdvice.admits a w ∧
      0 < a.adviceSize w ∧ (∀ i, 0 < w.labels i) ∧
      ((a.run w).1.init : ℕ) = a.adviceSize w :=
  ⟨readsAdvice axes goal epochs X fun _ => [true], hw, Nat.succ_pos _, hw.2.2.1, rfl⟩

theorem advice_nontrivial (w : GraphAgentInstance) :
    let M := composeArbitraryT axes goal epochs X
    ∃ a b : AdvisedAlgo M, a.prog = b.prog ∧ a.run w ≠ b.run w ∧
      (∀ w', (noAdvice (a.run w) : AdvisedAlgo M).run w' = a.run w) := by
  intro M
  refine ⟨readsAdvice axes goal epochs X fun _ => [], readsAdvice axes goal epochs X fun _ => [true],
    rfl, ?_, fun _ => rfl⟩
  intro h
  have := congrArg (fun u : M.Algo => (u.1 : GraphUniformProgram).states) h
  simp [readsAdvice, AdvisedAlgo.run, adviceProgram] at this

/-! ## (d) Multiplicity and symmetry indices -/

/-- The number of agents with label `ℓ`. -/
def multiplicity (w : GraphAgentInstance) (ℓ : ℕ) : ℕ :=
  (Finset.univ.filter fun i : Fin w.team => w.labels i = ℓ).card

/-- **The multiplicity index μ**: the largest multiplicity of a label. -/
def multiplicityIndex (w : GraphAgentInstance) : ℕ :=
  Finset.univ.sup fun i : Fin w.team => multiplicity w (w.labels i)

/-- **The symmetry index**: the gcd of the multiplicities of the labels. -/
def symmetryIndex (w : GraphAgentInstance) : ℕ :=
  (Finset.univ.image w.labels).gcd (multiplicity w)

variable (w : GraphAgentInstance)

theorem multiplicity_pos (i : Fin w.team) : 0 < multiplicity w (w.labels i) :=
  Finset.card_pos.mpr ⟨i, by simp⟩

theorem multiplicity_le_index (i : Fin w.team) : multiplicity w (w.labels i) ≤ multiplicityIndex w :=
  Finset.le_sup (f := fun i : Fin w.team => multiplicity w (w.labels i)) (Finset.mem_univ i)

theorem multiplicityIndex_pos : 0 < multiplicityIndex w :=
  lt_of_lt_of_le (multiplicity_pos w ⟨0, w.hteam⟩) (multiplicity_le_index w _)

theorem symmetryIndex_dvd (i : Fin w.team) : symmetryIndex w ∣ multiplicity w (w.labels i) :=
  Finset.gcd_dvd (Finset.mem_image_of_mem _ (Finset.mem_univ i))

theorem symmetryIndex_pos : 0 < symmetryIndex w :=
  Nat.pos_of_dvd_of_pos (symmetryIndex_dvd w ⟨0, w.hteam⟩) (multiplicity_pos w _)

theorem symmetryIndex_le_multiplicityIndex : symmetryIndex w ≤ multiplicityIndex w :=
  (Nat.le_of_dvd (multiplicity_pos w ⟨0, w.hteam⟩) (symmetryIndex_dvd w _)).trans
    (multiplicity_le_index w _)

theorem multiplicity_eq_one_of_injective (h : Function.Injective w.labels) (i : Fin w.team) :
    multiplicity w (w.labels i) = 1 :=
  Finset.card_eq_one.mpr ⟨i, by ext j; simp [h.eq_iff]⟩

theorem multiplicityIndex_eq_one_of_injective (h : Function.Injective w.labels) :
    multiplicityIndex w = 1 := by
  refine le_antisymm (Finset.sup_le fun i _ => (multiplicity_eq_one_of_injective w h i).le) ?_
  exact multiplicityIndex_pos w

theorem symmetryIndex_eq_one_of_injective (h : Function.Injective w.labels) :
    symmetryIndex w = 1 :=
  Nat.dvd_one.mp ((multiplicity_eq_one_of_injective w h ⟨0, w.hteam⟩) ▸ symmetryIndex_dvd w _)

end

end MobilityMatters.Assemble.GraphAgents.AdviceLabelMeasure
