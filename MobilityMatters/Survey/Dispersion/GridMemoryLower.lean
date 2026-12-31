module

public import MobilityMatters.Survey.Dispersion.GridMemoryCore

@[expose] public section

/-!
# Memory obstruction in the stronger-capability grid model

The deterministic rule may inspect the whole world, the indexed configuration,
coordinates, and the common clock. Its caller does NOT supply its own robot
index. Thus equal position/state/entry arguments give equal outputs, even if
`act` is not equivariant under permutations of the indexed configuration.
Neither twins nor the memory obstruction uses `Legal`: even teleportation and
arbitrary updates to the uncharged entry register cannot separate twins.

The final section embeds a size/team-dependent family of the existing paper
algorithms by `DispersionModel.localStep`, without changing its state type or
entry registers. This is a source-model simulation, not a wrapper over the
survey's generated free-ID assembler. Knowing `s` and `k` permits knowledge of
`n = s*s` as well; ports, labels, and the initial positions remain world data.

The decoder-based initialization theorem below also states the source's
identifier-counting convention without imposing a cross-write transition model.
The dynamic lower bound does not assume recoverability or injective init.
-/

namespace MobilityMatters.Survey.Dispersion.GridMemory

open MobilityMatters.Graphs

open MobilityMatters.Papers

attribute [local instance] squareLocallyFinite

/-! ## Twins, without any movement hypothesis -/

/-- The common global arguments to `act` are identical for the two callers;
only their position, state, and entry arguments need to be compared. -/
theorem advance_twins (A : Algorithm) (w : World) (t : ℕ)
    (c : Configuration A w) {i j : Fin w.k} (h : DispersionModel.Twins c i j) :
    DispersionModel.Twins (advance A w t c) i j := by
  obtain ⟨hp, hq, he⟩ := h
  simp [DispersionModel.Twins, advance, hp, hq, he]

/-- An arbitrary pair of initial twins stays equal in all three registers. -/
theorem run_twins_of_initial (A : Algorithm) (w : World) {i j : Fin w.k}
    (h : DispersionModel.Twins (initial A w) i j) (t : ℕ) :
    DispersionModel.Twins (run A w t) i j := by
  induction t with
  | zero => exact h
  | succ t ih => exact advance_twins A w t _ ih

/-- From a rooted start, equality of counted initial states suffices. -/
theorem run_twins (A : Algorithm) (w : World)
    (r : Fin w.s × Fin w.s) (hr : ∀ i, w.start i = r) {i j : Fin w.k}
    (hq : A.init w.s w.k (w.labels i) = A.init w.s w.k (w.labels j))
    (t : ℕ) : DispersionModel.Twins (run A w t) i j :=
  run_twins_of_initial A w ⟨(hr i).trans (hr j).symm, hq, rfl⟩ t

/-- In particular, distinct initial twins preclude even a single dispersed
snapshot, regardless of whether the trajectory obeys grid edges. -/
theorem sticky (A : Algorithm) (w : World)
    (r : Fin w.s × Fin w.s) (hr : ∀ i, w.start i = r) {i j : Fin w.k}
    (hne : i ≠ j)
    (hq : A.init w.s w.k (w.labels i) = A.init w.s w.k (w.labels j))
    (t : ℕ) : ¬ Function.Injective (run A w t).pos := by
  intro hd
  exact hne (hd (run_twins A w r hr hq t).1)

/-- Initial states indexed by the physical robots must be injective. -/
theorem initialStates_injective_of_reaches (A : Algorithm) (w : World)
    (r : Fin w.s × Fin w.s) (hr : ∀ i, w.start i = r)
    (h : ∃ t, Function.Injective (run A w t).pos) :
    Function.Injective (fun i => A.init w.s w.k (w.labels i)) := by
  obtain ⟨t, ht⟩ := h
  intro i j hij
  exact ht (run_twins A w r hr hij t).1

/-- Since the labels are a permutation, the initialization map itself is
injective as a map from labels to counted states. -/
theorem init_injective_of_reaches (A : Algorithm) (w : World)
    (r : Fin w.s × Fin w.s) (hr : ∀ i, w.start i = r)
    (h : ∃ t, Function.Injective (run A w t).pos) :
    Function.Injective (A.init w.s w.k) := by
  have hi := initialStates_injective_of_reaches A w r hr h
  intro a b hab
  have he : w.labels.symm a = w.labels.symm b := hi (by simpa using hab)
  exact w.labels.symm.injective he

/-- Pigeonhole bound for the actually counted state type. -/
theorem states_lower_of_reaches (A : Algorithm) (w : World)
    (r : Fin w.s × Fin w.s) (hr : ∀ i, w.start i = r)
    (h : ∃ t, Function.Injective (run A w t).pos) :
    w.k ≤ A.states w.s w.k := by
  simpa only [Fintype.card_fin] using
    Fintype.card_le_of_injective _ (init_injective_of_reaches A w r hr h)

/-- The sharp information-theoretic bound, with entry and clock uncharged. -/
theorem bits_lower_of_reaches (A : Algorithm) (w : World)
    (r : Fin w.s × Fin w.s) (hr : ∀ i, w.start i = r)
    (h : ∃ t, Function.Injective (run A w t).pos) :
    Nat.clog 2 w.k ≤ bits A w := by
  change Nat.clog 2 w.k ≤ Nat.clog 2 (Fintype.card (Fin (A.states w.s w.k)))
  rw [Fintype.card_fin]
  exact Nat.clog_mono_right 2 (states_lower_of_reaches A w r hr h)

/-- Source total-memory accounting: if an identifier can be recovered from the
counted initial state, that state space already needs at least `k` values.
This initialization-only fact is independent of local reads, cross-writes,
move timing or any success theorem. It is an accounting component, not a
separately counted behavioral lower bound or a constraint on all candidates. -/
theorem bits_of_recoverable_identifiers (A : Algorithm) (s k : ℕ)
    (recover : Fin (A.states s k) → Fin k)
    (hread : ∀ label, recover (A.init s k label) = label) :
    Nat.clog 2 k ≤ MobilityMatters.Common.bits (S := Fin (A.states s k)) := by
  have hinj : Function.Injective (A.init s k) := by
    intro i j h
    calc
      i = recover (A.init s k i) := (hread i).symm
      _ = recover (A.init s k j) := congrArg recover h
      _ = j := hread j
  have hc : k ≤ A.states s k := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective _ hinj
  change Nat.clog 2 k ≤ Nat.clog 2 (Fintype.card (Fin (A.states s k)))
  rw [Fintype.card_fin]
  exact Nat.clog_mono_right 2 hc

/-- The usual successful-run formulation; its legality component is unused. -/
theorem states_lower_of_solves (A : Algorithm) (w : World)
    (r : Fin w.s × Fin w.s) (hr : ∀ i, w.start i = r)
    (h : Solves A w) : w.k ≤ A.states w.s w.k :=
  states_lower_of_reaches A w r hr h.2

/-- Bit form of the lower bound for a successful rooted run: if all robots start at one node `r` and
`Solves A w` holds, then `⌈log₂ k⌉ ≤ bits A w`. It applies `bits_lower_of_reaches` to the
dispersion component `h.2`; the legality component is unused. Used by `PaperFamily.rooted_lower`. -/
theorem bits_lower_of_solves (A : Algorithm) (w : World)
    (r : Fin w.s × Fin w.s) (hr : ∀ i, w.start i = r)
    (h : Solves A w) : Nat.clog 2 w.k ≤ bits A w :=
  bits_lower_of_reaches A w r hr h.2

/-- No extra assumption such as positive memory or legality filters out the
smaller candidates: they fail the goal, rather than failing to be algorithms. -/
theorem impossible_of_fewer_states (A : Algorithm) (w : World)
    (r : Fin w.s × Fin w.s) (hr : ∀ i, w.start i = r)
    (hq : A.states w.s w.k < w.k) (t : ℕ) :
    ¬ Function.Injective (run A w t).pos := by
  intro ht
  have := states_lower_of_reaches A w r hr ⟨t, ht⟩
  omega

/-! ## A genuine one-state, zero-bit candidate -/

/-- A candidate for every side/team, not a positive-memory prefilter. -/
def idle1state : Algorithm where
  states _ _ := 1
  init _ _ _ := 0
  act _ _ _ v q e := (q, v, e)

@[simp] theorem idle1state_states (s k : ℕ) : idle1state.states s k = 1 := rfl

@[simp] theorem idle1state_bits (w : World) : bits idle1state w = 0 := by
  change Nat.clog 2 (Fintype.card (Fin 1)) = 0
  rw [Fintype.card_fin, Nat.clog_one_right]

@[simp] theorem idle1state_advance (w : World) (t : ℕ)
    (c : Configuration idle1state w) : advance idle1state w t c = c := by
  cases c
  rfl

@[simp] theorem idle1state_run (w : World) (t : ℕ) :
    run idle1state w t = initial idle1state w := by
  induction t with
  | zero => rfl
  | succ t ih => simpa only [run, idle1state_advance] using ih

/-- The one-state idle candidate is legal on every world: every robot stays at its start, so each
round satisfies the `Legal` clause `pos` unchanged (the left disjunct), using `idle1state_run`.
Used in `idle1state_solves_iff` and in `GridMemoryBridge`. -/
theorem idle1state_legal (w : World) : Legal idle1state w := by
  intro t i
  left
  simp only [idle1state_run]

/-- The idle candidate succeeds exactly on already dispersed starts. -/
theorem idle1state_solves_iff (w : World) :
    Solves idle1state w ↔ Function.Injective w.start := by
  constructor
  · rintro ⟨_, t, ht⟩
    simpa only [idle1state_run, initial] using ht
  · intro h
    exact ⟨idle1state_legal w, ⟨0, h⟩⟩

/-! ## Exact-team rooted hard worlds -/

/-- Every positive feasible team has a rooted world, with arbitrary ports and
an arbitrary permutation of the labels. -/
def rootedWorld (s k : ℕ) (hs : 0 < s) (hk : 0 < k) (hks : k ≤ s * s)
    (P : PortLabelling (gridGraph s s)) (lab : Fin k ≃ Fin k) : World where
  toGridInst := GridTime.rootedInst s k hs hk hks
  ports := P
  labels := lab

/-- The square has side exactly `k`, and the team has exactly `k` robots. -/
def diagonalWorld (k : ℕ) (hk : 0 < k)
    (P : PortLabelling (gridGraph k k)) (lab : Fin k ≃ Fin k) : World :=
  rootedWorld k k hk hk (by
    have hk1 : 1 ≤ k := by omega
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left k hk1) P lab

/-- The full-team version has exactly as many robots as nodes. -/
def fullWorld (s : ℕ) (hs : 0 < s)
    (P : PortLabelling (gridGraph s s)) (lab : Fin (s * s) ≃ Fin (s * s)) : World :=
  rootedWorld s (s * s) hs (Nat.mul_pos hs hs) le_rfl P lab

/-- The bound holds for every choice of ports and labels, not just a selected
labelling. Here the input `k` is the exact team size, not merely a size bound. -/
theorem diagonalWorld_lower (A : Algorithm) (k : ℕ) (hk : 0 < k)
    (P : PortLabelling (gridGraph k k)) (lab : Fin k ≃ Fin k)
    (h : ∃ t, Function.Injective (run A (diagonalWorld k hk P lab) t).pos) :
    k ≤ A.states k k ∧ Nat.clog 2 k ≤ bits A (diagonalWorld k hk P lab) := by
  exact ⟨states_lower_of_reaches A _ (⟨0, hk⟩, ⟨0, hk⟩) (fun _ => rfl) h,
    bits_lower_of_reaches A _ (⟨0, hk⟩, ⟨0, hk⟩) (fun _ => rfl) h⟩

/-- For `k = n = s*s`, this is literally the `ceil(log₂ n)` bound. -/
theorem fullWorld_lower (A : Algorithm) (s : ℕ) (hs : 0 < s)
    (P : PortLabelling (gridGraph s s)) (lab : Fin (s * s) ≃ Fin (s * s))
    (h : ∃ t, Function.Injective (run A (fullWorld s hs P lab) t).pos) :
    s * s ≤ A.states s (s * s) ∧
      Nat.clog 2 (s * s) ≤ bits A (fullWorld s hs P lab) := by
  exact ⟨states_lower_of_reaches A _ (⟨0, hs⟩, ⟨0, hs⟩) (fun _ => rfl) h,
    bits_lower_of_reaches A _ (⟨0, hs⟩, ⟨0, hs⟩) (fun _ => rfl) h⟩

/-- Such worlds exist for every positive exact team, so the growing family is
not a conditional assertion about an empty collection of port labellings. -/
theorem exact_team_hard_world (k : ℕ) (hk : 0 < k) :
    ∃ w : World, w.s = k ∧ w.k = k ∧
      (∃ r, ∀ i, w.start i = r) ∧
      ∀ A : Algorithm, (∃ t, Function.Injective (run A w t).pos) →
        k ≤ A.states k k ∧ Nat.clog 2 k ≤ bits A w := by
  classical
  obtain ⟨P⟩ := PortLabelling.exists (G := gridGraph k k)
  refine ⟨diagonalWorld k hk P (Equiv.refl _), rfl, rfl,
    ⟨(⟨0, hk⟩, ⟨0, hk⟩), fun _ => rfl⟩, ?_⟩
  intro A h
  exact diagonalWorld_lower A k hk P (Equiv.refl _) h

/-- In particular no constant number of bits works on all worlds. The proof
uses a world with exactly `2^B + 1` robots, not an unspecified larger team. -/
theorem no_uniform_bit_bound (A : Algorithm) (B : ℕ)
    (hsolve : ∀ w, Solves A w) : ¬ (∀ w, bits A w ≤ B) := by
  intro hbound
  obtain ⟨w, hs, hk, hroot, hlower⟩ :=
    exact_team_hard_world (2 ^ B + 1) (Nat.succ_pos _)
  have hstates := (hlower A (hsolve w).2).1
  have hcard : Fintype.card (Fin (A.states w.s w.k)) ≤ 2 ^ B :=
    (MobilityMatters.Common.bits_le_iff B).1 (hbound w)
  simp only [Fintype.card_fin, hs, hk] at hcard
  omega

/-! ## State- and entry-preserving simulation of the paper family -/

/-- An algorithm may depend on the known side and team. This allows knowledge
of `n` and `k`, without allowing its own index as an uncharged input to `act`.
The labels themselves enter only through the counted `init` state. -/
structure PaperFamily where
  states : ℕ → ℕ → ℕ
  algo : ∀ s k, DispersionModel.Algo (Fin k) (Fin (states s k))

/-- Embed the original local rule in the stronger-capability model. It ignores
the clock and uses the given world's ports, not a specially chosen numbering. -/
noncomputable def PaperFamily.toAlgorithm (F : PaperFamily) : Algorithm where
  states := F.states
  init s k := (F.algo s k).init
  act w _ c v q e := DispersionModel.localStep (F.algo w.s w.k) w.ports c v q e

@[simp] theorem PaperFamily.toAlgorithm_states (F : PaperFamily) (s k : ℕ) :
    F.toAlgorithm.states s k = F.states s k := rfl

/-- There is no state encoding, auxiliary memory, or reset of entry ports. -/
theorem PaperFamily.initial_eq (F : PaperFamily) (w : World) :
    initial F.toAlgorithm w = DispersionModel.start (F.algo w.s w.k) w.labels w.start := rfl

/-- One round of the embedded algorithm is exactly one `DispersionModel.step` of the source family
algorithm with the world's ports, on the same configuration (holds by `rfl`). It is the one-step
basis of `run_eq`, though that proof unfolds it by `change` and `rfl`. -/
theorem PaperFamily.advance_eq (F : PaperFamily) (w : World) (t : ℕ)
    (c : Configuration F.toAlgorithm w) :
    advance F.toAlgorithm w t c = DispersionModel.step (F.algo w.s w.k) w.ports c := rfl

/-- Equality of entire configurations, including each counted state and each
entry register, at every round and on every start/port/label world. -/
theorem PaperFamily.run_eq (F : PaperFamily) (w : World) (t : ℕ) :
    run F.toAlgorithm w t = DispersionModel.run (F.algo w.s w.k) w.ports w.labels w.start t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change advance F.toAlgorithm w t (run F.toAlgorithm w t) =
      DispersionModel.step (F.algo w.s w.k) w.ports
        (DispersionModel.run (F.algo w.s w.k) w.ports w.labels w.start t)
    rw [ih]
    rfl

/-- Projection of `run_eq` to the counted state registers: after `t` rounds the states of the embedded
algorithm equal those of the source run `DispersionModel.run`. -/
theorem PaperFamily.run_states_eq (F : PaperFamily) (w : World) (t : ℕ) :
    (run F.toAlgorithm w t).st =
      (DispersionModel.run (F.algo w.s w.k) w.ports w.labels w.start t).st :=
  congrArg DispersionModel.Cfg.st (F.run_eq w t)

/-- Projection of `run_eq` to the entry-port registers: after `t` rounds the entries of the embedded
algorithm equal those of the source run `DispersionModel.run`. -/
theorem PaperFamily.run_entries_eq (F : PaperFamily) (w : World) (t : ℕ) :
    (run F.toAlgorithm w t).entry =
      (DispersionModel.run (F.algo w.s w.k) w.ports w.labels w.start t).entry :=
  congrArg DispersionModel.Cfg.entry (F.run_eq w t)

/-- The simulation preserves the numerical memory measure exactly. -/
theorem PaperFamily.bits_eq (F : PaperFamily) (w : World) :
    bits F.toAlgorithm w = MobilityMatters.Common.bits (S := Fin (F.states w.s w.k)) := rfl

/-- The source algorithms do obey edges, although the obstruction above does
not need that fact. -/
theorem PaperFamily.legal (F : PaperFamily) (w : World) : Legal F.toAlgorithm w := by
  intro t i
  rw [F.run_eq w (t + 1), F.run_eq w t]
  exact DispersionModel.step_pos (F.algo w.s w.k) w.ports
    (DispersionModel.run (F.algo w.s w.k) w.ports w.labels w.start t) i

/-- Both directions use the same world, start, label permutation, and time. -/
theorem PaperFamily.solves_iff (F : PaperFamily) (w : World) :
    Solves F.toAlgorithm w ↔
      DispersionModel.ReachesDispersion (F.algo w.s w.k) w.ports w.labels w.start := by
  constructor
  · rintro ⟨_, t, ht⟩
    refine ⟨t, ?_⟩
    rw [F.run_eq w t] at ht
    exact ht
  · rintro ⟨t, ht⟩
    refine ⟨F.legal w, t, ?_⟩
    rw [F.run_eq w t]
    exact ht

/-- Transfer of the stronger-capability lower bound to a successful rooted
paper-family execution. No assumption of ignorance of `n` or `k` is used. -/
theorem PaperFamily.rooted_lower (F : PaperFamily) (w : World)
    (r : Fin w.s × Fin w.s) (hr : ∀ i, w.start i = r)
    (h : DispersionModel.ReachesDispersion (F.algo w.s w.k) w.ports w.labels w.start) :
    w.k ≤ F.states w.s w.k ∧
      Nat.clog 2 w.k ≤ MobilityMatters.Common.bits (S := Fin (F.states w.s w.k)) := by
  have hh : Solves F.toAlgorithm w := (F.solves_iff w).2 h
  exact ⟨states_lower_of_solves F.toAlgorithm w r hr hh,
    bits_lower_of_solves F.toAlgorithm w r hr hh⟩

end MobilityMatters.Survey.Dispersion.GridMemory
