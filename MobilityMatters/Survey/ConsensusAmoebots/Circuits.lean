module

public import MobilityMatters.Assemble.Matter.Circuits
public import MobilityMatters.Formalization.Claims.ConsensusAmoebots.Circuits

/-!
# Consensus of amoebots with reconfigurable circuits (`consensus-amoebots/circuits`)

Source: [Feldmann2022Coordinating], arXiv version, printed pages.  Model: Section 1.2, pp. 2-3;
problem: Section 1.3, p. 5; Table 1, p. 6; algorithm: Section 3.1, pp. 8-9; Theorem 3.1, p. 9:
"The consensus problem can be solved within O(1) rounds."

The algorithm: all amoebots connect all their pins, so that the structure has one global circuit;
in `K` subsequent rounds, one per input value, the amoebots with the `i`-th value beep in the `i`-th
round; all adopt the value of the first round with a beep.

## Status

| source | Lean name | status |
|---|---|---|
| Section 1.2, pp. 2-3 (pins, circuits, beeps, rounds) | engine `Assemble/Matter/Circuits.lean`; `ConsAlgo`, `roundStep`, `syncStep_toCirc` | DEFINED; the round is PROVED equal to the engine's |
| Section 1.3, p. 5 (consensus on at most `k` values) | `Agreed`, `ConsSolves` | DEFINED |
| Section 3.1, pp. 8-9 (the algorithm) | `beepAlgo`, `run_beepAlgo`, `beepAlgo_decision` | DEFINED; its states and decisions PROVED |
| Theorem 3.1, p. 9, every constant `K ≥ 1`, `p ≥ 1` pins per edge | `consensus_exact_rounds`, `consensus_constant_values` | PROVED, exactly `K + 1` rounds |
| row `obligation_Feldmann2022Coordinating_circuits_0` | `obligation_Feldmann2022Coordinating_circuits_0_at_model` | PROVED (`K = 2`: 3 rounds) |
| row `obligation_optimal_time_circuits_upper` | `obligation_optimal_time_circuits_upper_at_model` | PROVED (`K = 2`; upper half only, as generated) |
| constant memory of the algorithm | `beepAlgo_bits`, `beepAlgo_bits_two` | PROVED: `K (K + 2) (K + 1)` states, 5 bits for `K = 2` |

Sanity: admitted instance `pair_admitted`, `mixedPair`; solver `beepAlgo`; failing algorithm
`ownInput` (`ownInput_fails`).

## Readings and deviations

* **Number of values.**  `K` is a parameter of the model which the survey row does not name: the row
  records goal = binary, so it is the case `K = 2`.  For `K = 0` no instance is admitted.
* **Validity.**  The source writes only "agree on one out of at most `k` input values".  Here the
  agreed value must be the input of some amoebot, which is the stronger reading.  For two values it
  says that a unanimous input is the one agreed on (`valid_iff_unanimous`).
* **Termination** is read from the state: `decision s = some v` means terminated with `v`, and such
  a state never changes.  `time` is the least number of rounds after which all amoebots have
  terminated, for every choice of the local orientations.
* **Rounds: `K + 1`, not `K`.**  The `K` rounds with beeps are the paper's.  A beep is received in
  the look phase of the next round (p. 3), so the value of the last beep round is adopted in round
  `K + 1`.  Before its first round an amoebot has connected no pins and sent nothing (fields
  `init_config`, `init_beep`), so nothing happens before round 1.  `beepAlgo_time` is an equality.
* **Deterministic algorithms only**, while the paper's amoebots may be randomized (p. 2).  This makes
  the upper bounds stronger, but no lower bound may be read on this model.
* **What an amoebot sees**: its state, which of its six edges are bonds, and the beeps on its own
  pins; not `n` and not the states of its neighbours.  The algorithm does not use the bonds.
* **Orientations and chirality** are arbitrary and fixed during a run; holes are allowed.
* **`colours = 1` means "no lights"**: amoebots communicate by beeps only.  The states are counted in
  `bits`, which is constant because `k` is a field of the algorithm, chosen before the instance.
* **Pins per edge are in no measure of `Model`.**  They are stated in `consensus_exact_rounds`:
  every `p ≥ 1` works, and the rows use `p = 1`, as Table 1 does.
* `agents = 0` (the algorithm is not told `n`) and `edges = 0` (not used), as in the engine's models.
-/

@[expose] public section

namespace MobilityMatters.Survey.ConsensusAmoebots.Circuits

open MobilityMatters.Formalization
open MobilityMatters.Matter
open MobilityMatters.Common
open MobilityMatters.Assemble.Matter
open MobilityMatters.Assemble.Matter.Stochastic
open MobilityMatters.Assemble.Matter.Circuits

/-- An instance: an amoebot structure and one input value of `Fin K` for every amoebot. -/
structure InputWorld (K : ℕ) where
  /-- the amoebot structure -/
  base : RandInstance
  /-- the input value of every amoebot -/
  input : Fin base.n → Fin K

/-- A deterministic algorithm for inputs in `Fin K`, the same for all amoebots. -/
structure ConsAlgo (K : ℕ) where
  /-- the number of states -/
  k : ℕ
  /-- the number of pins per edge -/
  p : ℕ
  /-- at least one pin per edge -/
  pins_pos : 0 < p
  /-- the state of an amoebot before its first cycle; it depends on the input value only -/
  init : Fin K → Fin k
  /-- the pin configuration set by the last act phase -/
  config : Fin k → Setoid (Pin p)
  /-- the pins on which the last act phase beeps -/
  beep : Fin k → Pin p → Bool
  /-- one cycle: own state, which edges are bonds, beeps heard on the own pins -/
  step : Fin k → (ZMod 6 → Bool) → (Pin p → Bool) → Fin k
  /-- `some v`: terminated with the value `v` -/
  decision : Fin k → Option (Fin K)
  /-- before the first cycle no pins are connected -/
  init_config : ∀ v, config (init v) = ⊥
  /-- before the first cycle nothing is sent -/
  init_beep : ∀ v x, beep (init v) x = false
  /-- a terminated amoebot keeps its state -/
  decided_absorbing : ∀ s m h, (decision s).isSome → step s m h = s

variable {K : ℕ}

/-- The algorithm as a program of the engine; `s0` is the engine's single initial state, which no
definition used here reads. -/
noncomputable def ConsAlgo.toCirc (A : ConsAlgo K) (s0 : Fin A.k) : CircProgram A.k A.p where
  init := s0
  config := A.config
  beep := A.beep
  compute s m h := PMF.pure (A.step s (fun d => (m d).isSome) h)
  leader _ := False
  done s := (A.decision s).isSome
  done_absorbing s m h hs := by rw [A.decided_absorbing s _ h hs]

/-- One synchronous round: every amoebot does one look-compute-act cycle. -/
noncomputable def roundStep (A : ConsAlgo K) (w : RandInstance) (o : Fin w.n → LocalOrientation)
    (c : CConf w.n A.k) : CConf w.n A.k := fun i =>
  A.step (c i) (fun d => (nbrSt w o c i d).isSome) (heard (A.toCirc (c i)) w o c i)

/-- The round is the engine's synchronous round. -/
theorem syncStep_toCirc (A : ConsAlgo K) (s0 : Fin A.k) (w : RandInstance)
    (o : Fin w.n → LocalOrientation) (c : CConf w.n A.k) :
    syncStep (A.toCirc s0) w o c = PMF.pure (roundStep A w o c) :=
  pmfPi_pure w.n (roundStep A w o c)

/-- The states after `t` rounds. -/
noncomputable def run (A : ConsAlgo K) (w : InputWorld K) (o : Fin w.base.n → LocalOrientation) :
    ℕ → CConf w.base.n A.k
  | 0 => fun i => A.init (w.input i)
  | t + 1 => roundStep A w.base o (run A w o t)

/-- All amoebots have terminated after `t` rounds. -/
def Halted (A : ConsAlgo K) (w : InputWorld K) (o : Fin w.base.n → LocalOrientation) (t : ℕ) : Prop :=
  ∀ i, (A.decision (run A w o t i)).isSome

/-- All amoebots have terminated with one common value, the input of some amoebot. -/
def Agreed (A : ConsAlgo K) (w : InputWorld K) (o : Fin w.base.n → LocalOrientation) (t : ℕ) : Prop :=
  ∃ v, (∀ i, A.decision (run A w o t i) = some v) ∧ ∃ j, w.input j = v

/-- Consensus is reached for all local orientations. -/
def ConsSolves (A : ConsAlgo K) (w : InputWorld K) : Prop := ∀ o, ∃ t, Agreed A w o t

/-- The rounds until all amoebots have terminated, in the worst case over the orientations. -/
noncomputable def consTime (A : ConsAlgo K) (w : InputWorld K) : ℕ := sInf {T | ∀ o, Halted A w o T}

/-- The model with `K` input values. -/
noncomputable def circuitsModel (K : ℕ) (asm : Assumptions) : Model where
  assumptions := asm
  World := InputWorld K
  Algo := ConsAlgo K
  goal := ConsSolves
  Solves := ConsSolves
  admits _ w := Admitted w.base
  team w := w.base.n
  teamAt _ w := w.base.n
  size w := w.base.n
  edges _ := 0
  degree _ := 6
  agents _ := 0
  colours _ := 1
  bits A _ := Nat.clog 2 A.k
  time := consTime
  timeBounded A w := ∃ T, ∀ o, Halted A w o T

/-- The model of the variant `circuits`: two input values. -/
noncomputable def model_circuits : Model := circuitsModel 2 Claims.consensus_amoebots.assumptions_circuits

/-- The model has the assumptions of the variant. -/
theorem model_circuits_assumptions : model_circuits.assumptions = Claims.consensus_amoebots.assumptions_circuits := rfl

/-! ### The algorithm of Section 3.1 -/

/-- State: input value, phase, value of the first round with a beep. -/
abbrev St (K : ℕ) := Fin K × Fin (K + 2) × Option (Fin K)

/-- The value announced in phase `ph` (phases `1, …, K`). -/
def valueOf (K ph : ℕ) : Option (Fin K) :=
  if h : 0 < ph ∧ ph - 1 < K then some ⟨ph - 1, h.2⟩ else none

/-- One cycle on the states. -/
def stStep (s : St K) (b : Bool) : St K :=
  if h : s.2.1.val < K + 1 then
    (s.1, ⟨s.2.1.val + 1, by omega⟩, s.2.2.or (if b then valueOf K s.2.1.val else none))
  else s

/-- The decision: the recorded value, after the last phase. -/
def stDec (s : St K) : Option (Fin K) := if s.2.1.val < K + 1 then none else s.2.2

/-- The numbering of the states. -/
noncomputable def enc (K : ℕ) : St K ≃ Fin (Fintype.card (St K)) := Fintype.equivFin _

/-- **The algorithm of Section 3.1**, with `p` pins per edge. -/
noncomputable def beepAlgo (K p : ℕ) (hp : 0 < p) : ConsAlgo K where
  k := Fintype.card (St K)
  p := p
  pins_pos := hp
  init v := enc K (v, 0, none)
  config s := if ((enc K).symm s).2.1.val = 0 then ⊥ else allPins p
  beep s _ := decide (((enc K).symm s).1.val + 1 = ((enc K).symm s).2.1.val)
  step s _ h := enc K (stStep ((enc K).symm s) (h (0, ⟨0, hp⟩)))
  decision s := stDec ((enc K).symm s)
  init_config v := by simp
  init_beep v x := by simp
  decided_absorbing s m h hs := by
    have : ¬ ((enc K).symm s).2.1.val < K + 1 := by
      intro hlt
      simp [stDec, hlt] at hs
    simp [stStep, this]

/-- The state of amoebot `i` after `t` rounds, when `m` is the least input value. -/
def stAt (w : InputWorld K) (m : Fin K) (t : ℕ) (i : Fin w.base.n) : St K :=
  (w.input i, ⟨min t (K + 1), by omega⟩, if m.val + 2 ≤ t then some m else none)

/-- The run of the algorithm, state by state. -/
theorem run_beepAlgo {p : ℕ} (hp : 0 < p) (w : InputWorld K) (hw : Admitted w.base)
    (o : Fin w.base.n → LocalOrientation) (m : Fin K) (hm : ∃ i, w.input i = m)
    (hle : ∀ i, m ≤ w.input i) (t : ℕ) (i : Fin w.base.n) :
    run (beepAlgo K p hp) w o t i = enc K (stAt w m t i) := by
  induction t generalizing i with
  | zero => simp [run, beepAlgo, stAt]
  | succ t ih =>
    have hc : run (beepAlgo K p hp) w o t = fun i => enc K (stAt w m t i) := funext ih
    have hh : ∀ s0 x, heard ((beepAlgo K p hp).toCirc s0) w.base o
        (fun i => enc K (stAt w m t i)) i x = decide (∃ j, (w.input j).val + 1 = min t (K + 1)) := by
      intro s0 x
      unfold heard
      rw [decide_eq_decide]
      constructor
      · rintro ⟨j, y, hb, _⟩
        exact ⟨j, by simpa [ConsAlgo.toCirc, beepAlgo, stAt] using hb⟩
      · rintro ⟨j, hj⟩
        refine ⟨j, x, by simpa [ConsAlgo.toCirc, beepAlgo, stAt] using hj, ?_⟩
        refine global_circuit _ hp w.base hw o _ (fun a u v => ?_) _ _
        have h0 : min t (K + 1) ≠ 0 := by omega
        have hcfg : ((beepAlgo K p hp).toCirc s0).config (enc K (stAt w m t a)) = allPins p := by
          simp only [ConsAlgo.toCirc, beepAlgo, stAt, Equiv.symm_apply_apply]
          exact ite_eq_right h0
        rw [hcfg]
        trivial
    show roundStep _ _ _ _ i = _
    rw [hc]
    unfold roundStep
    refine (congrArg (fun b => enc K (stStep ((enc K).symm (enc K (stAt w m t i))) b))
      (hh _ _)).trans ?_
    simp only [Equiv.symm_apply_apply]
    congr 1
    have hmK := m.isLt
    unfold stStep stAt
    by_cases ht : t < K + 1
    · have hmin : min t (K + 1) = t := by omega
      have hmin' : min (t + 1) (K + 1) = t + 1 := by omega
      simp only [hmin, hmin', ht, dite_true]
      refine Prod.ext rfl (Prod.ext rfl ?_)
      simp only
      by_cases h1 : m.val + 2 ≤ t
      · have h2 : m.val + 2 ≤ t + 1 := by omega
        simp [h1, h2]
      · by_cases h3 : m.val + 1 = t
        · obtain ⟨j, hj⟩ := hm
          have hex : ∃ j, (w.input j).val + 1 = t := ⟨j, by rw [hj]; exact h3⟩
          have h2 : m.val + 2 ≤ t + 1 := by omega
          have hv : valueOf K t = some m := by
            subst h3
            simp [valueOf]
          simp [h1, h2, hex, hv]
        · have hex : ¬ ∃ j, (w.input j).val + 1 = t := by
            rintro ⟨j, hj⟩
            have : m.val ≤ (w.input j).val := hle j
            omega
          have h2 : ¬ m.val + 2 ≤ t + 1 := by omega
          simp [h1, h2, hex]
    · have hmin : min t (K + 1) = K + 1 := by omega
      have hmin' : min (t + 1) (K + 1) = K + 1 := by omega
      have h1 : m.val + 2 ≤ t := by omega
      have h2 : m.val + 2 ≤ t + 1 := by omega
      simp [hmin, hmin', h1, h2]

/-- Some amoebot holds the least input value. -/
theorem exists_least (w : InputWorld K) (hw : Admitted w.base) :
    ∃ m, (∃ i, w.input i = m) ∧ ∀ i, m ≤ w.input i := by
  have : Nonempty (Fin w.base.n) := ⟨⟨0, hw.1⟩⟩
  obtain ⟨i, hi⟩ := Finite.exists_min w.input
  exact ⟨_, ⟨i, rfl⟩, hi⟩

/-- After `K + 1` rounds all amoebots have adopted the least input value, which is the value of the
first round with a beep. -/
theorem beepAlgo_decision {p : ℕ} (hp : 0 < p) (w : InputWorld K) (hw : Admitted w.base)
    (o : Fin w.base.n → LocalOrientation) (m : Fin K) (hm : ∃ i, w.input i = m)
    (hle : ∀ i, m ≤ w.input i) (t : ℕ) (i : Fin w.base.n) :
    (beepAlgo K p hp).decision (run (beepAlgo K p hp) w o t i) =
      if t < K + 1 then none else some m := by
  rw [run_beepAlgo hp w hw o m hm hle]
  show stDec ((enc K).symm _) = _
  rw [Equiv.symm_apply_apply]
  have hmK := m.isLt
  unfold stDec stAt
  by_cases ht : t < K + 1
  · have hmin : min t (K + 1) = t := by omega
    simp [hmin, ht]
  · have hmin : min t (K + 1) = K + 1 := by omega
    have h1 : m.val + 2 ≤ t := by omega
    simp [hmin, ht, h1]

/-- **Theorem 3.1, correctness**, for every number `K` of values and `p ≥ 1` of pins per edge. -/
theorem beepAlgo_agreed {p : ℕ} (hp : 0 < p) (w : InputWorld K) (hw : Admitted w.base)
    (o : Fin w.base.n → LocalOrientation) : Agreed (beepAlgo K p hp) w o (K + 1) := by
  obtain ⟨m, hm, hle⟩ := exists_least w hw
  exact ⟨m, fun i => by simp [beepAlgo_decision hp w hw o m hm hle], hm⟩

/-- All amoebots have terminated from round `K + 1` on, and not before. -/
theorem beepAlgo_halted_iff {p : ℕ} (hp : 0 < p) (w : InputWorld K) (hw : Admitted w.base)
    (o : Fin w.base.n → LocalOrientation) (t : ℕ) :
    Halted (beepAlgo K p hp) w o t ↔ K + 1 ≤ t := by
  obtain ⟨m, hm, hle⟩ := exists_least w hw
  constructor
  · intro h
    have := h ⟨0, hw.1⟩
    rw [beepAlgo_decision hp w hw o m hm hle] at this
    by_contra hc
    rw [ite_eq_left (by omega)] at this
    simp at this
  · intro h i
    rw [beepAlgo_decision hp w hw o m hm hle, ite_eq_right (by omega)]
    rfl

/-- **Theorem 3.1, time**: exactly `K + 1` rounds. -/
theorem beepAlgo_time {p : ℕ} (hp : 0 < p) (w : InputWorld K) (hw : Admitted w.base) :
    consTime (beepAlgo K p hp) w = K + 1 := by
  have : {T | ∀ o, Halted (beepAlgo K p hp) w o T} = Set.Ici (K + 1) := by
    ext T
    simp only [Set.mem_ofPred_eq, beepAlgo_halted_iff hp w hw, Set.mem_Ici]
    exact ⟨fun h => h (fun _ => ⟨0, false⟩), fun h _ => h⟩
  unfold consTime
  rw [this, csInf_Ici]

/-- The memory of the algorithm: `K (K + 2) (K + 1)` states, whatever the structure. -/
theorem beepAlgo_bits (K p : ℕ) (hp : 0 < p) :
    Nat.clog 2 (beepAlgo K p hp).k = Nat.clog 2 (K * ((K + 2) * (K + 1))) := by
  show Nat.clog 2 (Fintype.card (St K)) = _
  simp [St, Fintype.card_prod, Fintype.card_option]

/-- For two input values the algorithm needs 5 bits. -/
theorem beepAlgo_bits_two (p : ℕ) (hp : 0 < p) : Nat.clog 2 (beepAlgo 2 p hp).k = 5 := by
  rw [beepAlgo_bits]
  exact le_antisymm (Nat.clog_le_of_le_pow (by norm_num))
    ((Nat.lt_clog_iff_pow_lt (by norm_num)).2 (by norm_num))

/-- **Theorem 3.1 with its constants**: for every number `K` of input values and every `p ≥ 1` there
is one algorithm with `p` pins per edge that on every connected structure, for every input and every
choice of the local orientations, lets all amoebots terminate with one common value, the input of
some amoebot, after exactly `K + 1` rounds. -/
theorem consensus_exact_rounds (K p : ℕ) (hp : 0 < p) :
    ∃ A : ConsAlgo K, A.p = p ∧ ∀ w : InputWorld K, Admitted w.base →
      ∀ o, Agreed A w o (K + 1) ∧ ∀ t, Halted A w o t ↔ K + 1 ≤ t :=
  ⟨beepAlgo K p hp, rfl, fun w hw o =>
    ⟨beepAlgo_agreed hp w hw o, beepAlgo_halted_iff hp w hw o⟩⟩

/-- For two input values, "`v` is the input of some amoebot" says that a unanimous input value is
the one agreed on. -/
theorem valid_iff_unanimous (w : InputWorld 2) (hw : Admitted w.base) (v : Fin 2) :
    (∃ j, w.input j = v) ↔ ∀ u, (∀ i, w.input i = u) → v = u := by
  constructor
  · rintro ⟨j, rfl⟩ u hu
    exact hu j
  · intro h
    by_contra hc
    have hne : ∀ i, w.input i ≠ v := fun i hi => hc ⟨i, hi⟩
    have h0 := h (w.input ⟨0, hw.1⟩) (fun i => by
      have h1 := hne i
      have h2 := hne ⟨0, hw.1⟩
      omega)
    exact hne _ h0.symm

/-! ### Instances and a failing algorithm -/

/-- Two adjacent amoebots. -/
def pair : RandInstance where
  n := 2
  init := fun i => ⟨((i.val : ℤ), 0), none⟩
  target := ∅
  object := ∅
  site₁ := (0, 0)
  site₂ := (0, 0)
  sources := ∅
  cost := 0
  colour := fun _ => false
  h := 0
  α := 1
  δ := 0
  q := 1
  spin0 := fun _ => 0
  land := ∅
  objects := ∅
  crash := fun _ => none

/-- The pair is an admitted structure. -/
theorem pair_admitted : Admitted pair := by
  have hocc : pair.occupied = {((0 : ℤ), (0 : ℤ)), (1, 0)} := by
    ext x
    simp [MatterInstance.occupied, occupiedNodes, pair, Amp.occupied, Fin.exists_fin_two]
  refine ⟨Nat.two_pos, ⟨fun _ => trivial, ?_⟩, fun _ => rfl, ?_⟩
  · intro i j hij
    have : i.val ≠ j.val := fun h => hij (Fin.ext h)
    simp [pair, Amp.occupied, this]
  · rw [hocc]
    have hadj : lattice.Adj ((0 : ℤ), (0 : ℤ)) (1, 0) := ⟨0, by decide⟩
    unfold ConnectedShape
    rw [SimpleGraph.connected_iff]
    refine ⟨?_, ⟨⟨(0, 0), by simp⟩⟩⟩
    have h01 : (induced {((0 : ℤ), (0 : ℤ)), (1, 0)}).Reachable ⟨(0, 0), by simp⟩
        ⟨(1, 0), by simp⟩ := SimpleGraph.Adj.reachable hadj
    rintro ⟨x, hx⟩ ⟨y, hy⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · rfl
    · exact h01
    · exact h01.symm
    · rfl

/-- Two adjacent amoebots with the inputs `0` and `1`. -/
def mixedPair : InputWorld 2 := ⟨pair, fun i => i⟩

/-- Every amoebot terminates at once with its own input value; it never beeps. -/
def ownInput : ConsAlgo 2 where
  k := 2
  p := 1
  pins_pos := Nat.one_pos
  init v := v
  config _ := ⊥
  beep _ _ := false
  step s _ _ := s
  decision s := some s
  init_config _ := rfl
  init_beep _ _ := rfl
  decided_absorbing _ _ _ _ := rfl

/-- Under `ownInput` no state ever changes. -/
theorem ownInput_run (w : InputWorld 2) (o : Fin w.base.n → LocalOrientation) (t : ℕ) :
    run ownInput w o t = w.input := by
  induction t with
  | zero => rfl
  | succ t ih => exact ih

/-- `ownInput` fails on the admitted instance `mixedPair`. -/
theorem ownInput_fails : ¬ ConsSolves ownInput mixedPair := by
  intro h
  obtain ⟨t, v, hv, _⟩ := h (fun _ => ⟨0, false⟩)
  rw [ownInput_run] at hv
  have h0 := hv (0 : Fin 2)
  have h1 := hv (1 : Fin 2)
  exact absurd (h0.trans h1.symm) (by decide)

/-! ### The rows -/

/-- **Theorem 3.1 for a constant number `K ≥ 1` of input values**. -/
theorem consensus_constant_values (K : ℕ) (hK : 0 < K) (asm : Assumptions) :
    ClaimT (circuitsModel K asm) .finite .finite .finite (.bigO fun _ => 1) := by
  refine ⟨beepAlgo K 1 Nat.one_pos, 0, ⟨⟨pair, fun _ => ⟨0, hK⟩⟩, pair_admitted, trivial⟩,
    trivial, trivial, ⟨⟨K + 1, fun w hw => ?_⟩, fun w hw => ?_⟩, fun w hw o => ?_⟩
  · show consTime _ w ≤ (K + 1) * 1 + (K + 1)
    rw [beepAlgo_time _ w hw.1]
    omega
  · exact ⟨K + 1, fun o => (beepAlgo_halted_iff _ w hw.1 o _).2 le_rfl⟩
  · exact ⟨K + 1, beepAlgo_agreed _ w hw.1 o⟩

/-- **The survey row of Theorem 3.1**, at two input values: 3 rounds. -/
theorem obligation_Feldmann2022Coordinating_circuits_0_at_model : Claims.consensus_amoebots.obligation_Feldmann2022Coordinating_circuits_0
    model_circuits model_circuits_assumptions := consensus_constant_values 2 Nat.two_pos _

/-- **The upper half of the optimality row** for the time, at two input values. -/
theorem obligation_optimal_time_circuits_upper_at_model : Claims.consensus_amoebots.obligation_optimal_time_circuits_upper
    model_circuits model_circuits_assumptions := consensus_constant_values 2 Nat.two_pos _

end MobilityMatters.Survey.ConsensusAmoebots.Circuits
