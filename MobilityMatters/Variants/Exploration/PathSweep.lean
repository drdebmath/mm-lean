module

public import MobilityMatters.Theorems.ExplorationKnownN

@[expose] public section

/-!
# A constant-memory explorer for canonically port-labelled paths

Survey linkage (audit of hub task 333, 22 Nov 2026): class (c), a project construction with no survey row (canonically port-labelled paths only). Unreachable from the root (allowlisted).

This restricted-family upper bound uses the path on `Fin n`, for `n ≥ 3`, with
port 0 pointing left except at node 0, and port 1 pointing right at internal nodes.
It does not cover arbitrary port labellings or all trees. The four-state Moore
agent is independent of `n`, explores from every adversarial start, and stops.
This is a project construction, not a claim of novelty or a paper theorem.

The 25 named target lemmas below cover valid/involutive ports, adjacency and degrees;
the operational steps and executions; coverage, stopping, the time bound, and memory.
Helper lemmas give iteration of the existing operational semantics.
-/

namespace MobilityMatters.Variants.Exploration.PathSweep

open MobilityMatters.Theorems.ExplorationKnownN

variable {n : ℕ}

inductive PathState | seek | depart | sweep | halt
  deriving DecidableEq

instance : Fintype PathState where
  elems := {.seek, .depart, .sweep, .halt}
  complete := by intro s; cases s <;> simp

def pathDegree (n : ℕ) (v : Fin n) : ℕ :=
  if v.val = 0 ∨ v.val + 1 = n then 1 else 2

def pathPort (n : ℕ) (hn : 3 ≤ n) (v : Fin n) (p : ℕ) : Option (Fin n × ℕ) :=
  if p = 0 then
    if v.val = 0 then some (⟨1, by omega⟩, 0)
    else some (⟨v.val - 1, by have := v.isLt; omega⟩, if v.val = 1 then 0 else 1)
  else if hf : p = 1 ∧ 0 < v.val ∧ v.val + 1 < n then
    some (⟨v.val + 1, by omega⟩, 0)
  else none

/-- The explicit port function has precisely the ports specified by its degree. -/
lemma pathport_isSome (hn : 3 ≤ n) (v : Fin n) (p : ℕ) :
    (pathPort n hn v p).isSome ↔ p < pathDegree n v := by
  have hv := v.isLt
  by_cases hp : p = 0
  · subst p
    unfold pathPort pathDegree
    split_ifs <;> simp_all
  · by_cases hp1 : p = 1
    · subst p
      simp only [pathPort]
      by_cases h0 : v.val = 0 <;> by_cases hlast : v.val + 1 = n
      all_goals simp [pathDegree, h0, hlast]
      all_goals omega
    · simp [pathPort, hp, hp1, pathDegree]
      split_ifs <;> omega

/-- The explicit port pairing is involutive. -/
lemma pathport_involutive (hn : 3 ≤ n) (v : Fin n) (p : ℕ) (w : Fin n) (q : ℕ)
    (h : pathPort n hn v p = some (w, q)) :
    pathPort n hn w q = some (v, p) := by
  have hv := v.isLt
  by_cases hp : p = 0
  · subst p
    by_cases h0 : v.val = 0
    · simp [pathPort, h0] at h
      rcases h with ⟨rfl, rfl⟩
      have he : (⟨0, by omega⟩ : Fin n) = v := Fin.ext h0.symm
      simpa [pathPort] using he
    · by_cases h1 : v.val = 1
      · simp [pathPort, h1] at h
        rcases h with ⟨rfl, rfl⟩
        have he : (⟨1, by omega⟩ : Fin n) = v := Fin.ext h1.symm
        simpa [pathPort, h1] using he
      · simp [pathPort, h0, h1] at h
        rcases h with ⟨rfl, rfl⟩
        have hpos : 0 < v.val - 1 := by omega
        have hnext : v.val - 1 + 1 < n := by omega
        have he : (⟨v.val - 1 + 1, hnext⟩ : Fin n) = v := by apply Fin.ext; simp; omega
        simp [pathPort, hpos, hnext, he]
  · by_cases hf : p = 1 ∧ 0 < v.val ∧ v.val + 1 < n
    · simp [pathPort, hf] at h
      rcases h with ⟨rfl, rfl⟩
      simp [pathPort, hf.1, show v.val ≠ 0 by omega]
    · simp [pathPort, hp, hf] at h

def pathGraph (n : ℕ) (hn : 3 ≤ n) : PortGraph n where
  deg := pathDegree n
  port := pathPort n hn
  exists_port := pathport_isSome hn
  inv := pathport_involutive hn

def pathAgent : MooreAgent PathState where
  init := .seek
  lambda := fun s => match s with | .seek | .depart | .halt => 0 | .sweep => 1
  delta := fun s _ d => match s with
    | .seek => if d = 1 then .depart else .seek
    | .depart | .sweep => if d = 1 then .halt else .sweep
    | .halt => .halt
  halt := fun s => decide (s = .halt)

lemma path_adjacency_iff_consecutive (hn : 3 ≤ n) (v w : Fin n) :
    (pathGraph n hn).Adjacent v w ↔ v.val + 1 = w.val ∨ w.val + 1 = v.val := by
  constructor
  · rintro ⟨p, q, hp⟩
    change pathPort n hn v p = some (w, q) at hp
    unfold pathPort at hp
    split_ifs at hp <;> (try cases hp)
    all_goals simp_all
    all_goals omega
  · intro h
    rcases h with h | h
    · by_cases hv : v.val = 0
      · refine ⟨0, 0, ?_⟩
        have he : (⟨1, by omega⟩ : Fin n) = w := by apply Fin.ext; simp; omega
        simp [pathGraph, pathPort, hv, he]
      · refine ⟨1, 0, ?_⟩
        have hw := w.isLt
        have he : (⟨v.val + 1, by omega⟩ : Fin n) = w := Fin.ext h
        simp [pathGraph, pathPort, show 0 < v.val by omega, show v.val + 1 < n by omega, he]
    · refine ⟨0, if v.val = 1 then 0 else 1, ?_⟩
      have he : (⟨v.val - 1, by have := v.isLt; omega⟩ : Fin n) = w := by
        apply Fin.ext; simp; omega
      simp [pathGraph, pathPort, show v.val ≠ 0 by omega, he]

lemma endpoint_degrees (hn : 3 ≤ n) :
    (pathGraph n hn).deg ⟨0, by omega⟩ = 1 ∧
    (pathGraph n hn).deg ⟨n - 1, by omega⟩ = 1 := by
  have he : n - 1 + 1 = n := by omega
  simp [pathGraph, pathDegree, he]

lemma internal_degrees (hn : 3 ≤ n) (v : Fin n) (h0 : 0 < v.val) (hlast : v.val + 1 < n) :
    (pathGraph n hn).deg v = 2 := by
  simp [pathGraph, pathDegree, ne_of_gt h0, ne_of_lt hlast]

/-- Moving left into an internal node preserves seek. -/
lemma step_seek_internal (hn : 3 ≤ n) (v : Fin n) (h0 : 1 < v.val) :
    pathAgent.step (pathGraph n hn) (v, .seek) =
      (⟨v.val - 1, by have := v.isLt; omega⟩, .seek) := by
  have hv := v.isLt
  have hne : v.val ≠ 0 := by omega
  have hl : v.val - 1 ≠ 0 := by omega
  have hr : v.val - 1 + 1 ≠ n := by omega
  simp [MooreAgent.step, pathAgent, pathGraph, pathPort, pathDegree, hne, hl, hr]

lemma step_seek_into_left_endpoint (hn : 3 ≤ n) :
    pathAgent.step (pathGraph n hn) (⟨1, by omega⟩, .seek) =
      (⟨0, by omega⟩, .depart) := by
  simp [MooreAgent.step, pathAgent, pathGraph, pathPort, pathDegree]

lemma step_depart_endpoint (hn : 3 ≤ n) :
    pathAgent.step (pathGraph n hn) (⟨0, by omega⟩, .depart) =
      (⟨1, by omega⟩, .sweep) := by
  simp [MooreAgent.step, pathAgent, pathGraph, pathPort, pathDegree, show 2 ≠ n by omega]

/-- Moving right into an internal node preserves sweep. -/
lemma step_sweep_internal (hn : 3 ≤ n) (v : Fin n) (h0 : 0 < v.val)
    (hlast : v.val + 2 < n) :
    pathAgent.step (pathGraph n hn) (v, .sweep) =
      (⟨v.val + 1, by omega⟩, .sweep) := by
  have hnext : v.val + 1 < n := by omega
  have hend : v.val + 1 + 1 ≠ n := by omega
  simp [MooreAgent.step, pathAgent, pathGraph, pathPort, pathDegree, h0, hnext, hend]

lemma step_sweep_into_right_endpoint (hn : 3 ≤ n) :
    pathAgent.step (pathGraph n hn) (⟨n - 2, by omega⟩, .sweep) =
      (⟨n - 1, by omega⟩, .halt) := by
  have h0 : 0 < n - 2 := by omega
  have he : n - 2 + 1 = n - 1 := by omega
  simp [MooreAgent.step, pathAgent, pathGraph, pathPort, pathDegree, h0, he,
    show 0 < n by omega, show n - 1 + 1 = n by omega]

lemma halted_step_absorbing (hn : 3 ≤ n) (v : Fin n) :
    pathAgent.step (pathGraph n hn) (v, .halt) = (v, .halt) := by
  simp [MooreAgent.step, pathAgent]

lemma positive_start_seek_formula (hn : 3 ≤ n) (v : Fin n) (hv : 0 < v.val) :
    ∀ t ≤ v.val, pathAgent.run (pathGraph n hn) v t =
      (⟨v.val - t, by have := v.isLt; omega⟩, if t < v.val then .seek else .depart) := by
  intro t
  induction t with
  | zero => intro ht; simp [MooreAgent.run, pathAgent, hv]
  | succ t ih =>
    intro ht
    have htv : t < v.val := by omega
    rw [MooreAgent.run, ih (by omega)]
    simp only [htv, ↓reduceIte]
    by_cases heq : v.val - t = 1
    · have he : (⟨v.val - t, by have := v.isLt; omega⟩ : Fin n) = ⟨1, by omega⟩ := Fin.ext heq
      rw [he, step_seek_into_left_endpoint hn]
      have hfinal : ¬t + 1 < v.val := by omega
      simp [hfinal, show v.val - (t + 1) = 0 by omega]
    · have hg : 1 < v.val - t := by omega
      rw [step_seek_internal hn _ hg]
      have hmore : t + 1 < v.val := by omega
      simp [hmore, Nat.sub_sub]

lemma positive_start_reaches_left (hn : 3 ≤ n) (v : Fin n) (hv : 0 < v.val) :
    pathAgent.run (pathGraph n hn) v v.val = (⟨0, by omega⟩, .depart) := by
  simpa using positive_start_seek_formula hn v hv v.val le_rfl

lemma start_zero_first_round (hn : 3 ≤ n) :
    pathAgent.run (pathGraph n hn) ⟨0, by omega⟩ 1 = (⟨1, by omega⟩, .seek) := by
  simp [MooreAgent.run, MooreAgent.step, pathAgent, pathGraph, pathPort, pathDegree,
    show 2 ≠ n by omega]

lemma start_zero_second_round (hn : 3 ≤ n) :
    pathAgent.run (pathGraph n hn) ⟨0, by omega⟩ 2 = (⟨0, by omega⟩, .depart) := by
  change pathAgent.step (pathGraph n hn) (pathAgent.run (pathGraph n hn) ⟨0, by omega⟩ 1) = _
  rw [start_zero_first_round, step_seek_into_left_endpoint]

def advance (hn : 3 ≤ n) : ℕ → Fin n × PathState → Fin n × PathState
  | 0, c => c
  | k + 1, c => pathAgent.step (pathGraph n hn) (advance hn k c)

private lemma run_add (hn : 3 ≤ n) (v : Fin n) (t k : ℕ) :
    pathAgent.run (pathGraph n hn) v (t + k) = advance hn k (pathAgent.run (pathGraph n hn) v t) := by
  induction k with
  | zero => rfl
  | succ k ih => simpa [Nat.add_assoc, MooreAgent.run, advance] using congrArg (pathAgent.step (pathGraph n hn)) ih

private lemma advance_depart (hn : 3 ≤ n) :
    ∀ (s : ℕ) (hs : s ≤ n - 1), advance hn s (⟨0, by omega⟩, .depart) =
      (⟨s, by omega⟩, if s = 0 then .depart else if s < n - 1 then .sweep else .halt) := by
  intro s
  induction s with
  | zero => intro hs; simp [advance]
  | succ s ih =>
    intro hs
    rw [advance, ih (by omega)]
    by_cases h0 : s = 0
    · subst s
      simp only [↓reduceIte]
      rw [step_depart_endpoint]
      simp [show 1 < n - 1 by omega]
    · simp only [h0, show s < n - 1 by omega, ↓reduceIte]
      by_cases he : s + 1 = n - 1
      · have he' : s = n - 2 := by omega
        subst s
        rw [step_sweep_into_right_endpoint]
        simp [show n - 2 + 1 = n - 1 by omega, show n - 1 ≠ 0 by omega]
      · rw [step_sweep_internal hn _ (by simp; omega) (by simp; omega)]
        simp [show s + 1 < n - 1 by omega]

lemma sweep_prefix_formula (hn : 3 ≤ n) (s : ℕ) (hs : 1 ≤ s) (hs' : s < n - 1) :
    pathAgent.run (pathGraph n hn) ⟨0, by omega⟩ (s + 2) = (⟨s, by omega⟩, .sweep) := by
  rw [Nat.add_comm s 2, run_add, start_zero_second_round, advance_depart hn s (by omega)]
  simp [show s ≠ 0 by omega, hs']

lemma sweep_terminal_configuration (hn : 3 ≤ n) :
    pathAgent.run (pathGraph n hn) ⟨0, by omega⟩ (n + 1) =
      (⟨n - 1, by omega⟩, .halt) := by
  rw [show n + 1 = 2 + (n - 1) by omega, run_add, start_zero_second_round,
    advance_depart hn (n - 1) le_rfl]
  simp [show n - 1 ≠ 0 by omega]

/-- The named time is a halting time; minimality is not part of this statement. -/
lemma positive_start_halting_configuration (hn : 3 ≤ n) (v : Fin n) (hv : 0 < v.val) :
    pathAgent.run (pathGraph n hn) v (v.val + n - 1) =
      (⟨n - 1, by omega⟩, .halt) := by
  rw [show v.val + n - 1 = v.val + (n - 1) by omega, run_add,
    positive_start_reaches_left hn v hv, advance_depart hn (n - 1) le_rfl]
  simp [show n - 1 ≠ 0 by omega]

lemma zero_start_exact_halt_time (hn : 3 ≤ n) :
    pathAgent.run (pathGraph n hn) ⟨0, by omega⟩ (n + 1) =
      (⟨n - 1, by omega⟩, .halt) ∧
    ∀ t < n + 1, (pathAgent.run (pathGraph n hn) ⟨0, by omega⟩ t).2 ≠ .halt := by
  refine ⟨sweep_terminal_configuration hn, ?_⟩
  intro t ht
  by_cases h0 : t = 0
  · subst t; simp [MooreAgent.run, pathAgent]
  by_cases h1 : t = 1
  · subst t; rw [start_zero_first_round]; simp
  rw [show t = 2 + (t - 2) by omega, run_add, start_zero_second_round,
    advance_depart hn (t - 2) (by omega)]
  simp only [show t - 2 < n - 1 by omega, ↓reduceIte]
  split_ifs <;> simp

lemma covers_path_from_depart (hn : 3 ≤ n) :
    ∀ w : Fin n, ∃ t ≤ n + 1,
      pathAgent.pos (pathGraph n hn) ⟨0, by omega⟩ t = w := by
  intro w
  refine ⟨2 + w.val, by have := w.isLt; omega, ?_⟩
  unfold MooreAgent.pos
  rw [run_add, start_zero_second_round, advance_depart hn w.val (by have := w.isLt; omega)]

lemma every_start_explores_with_stop (hn : 3 ≤ n) :
    ExploresWithStop pathAgent (pathGraph n hn) := by
  intro v
  by_cases hv : v.val = 0
  · have he : v = ⟨0, by omega⟩ := Fin.ext hv
    rw [he]
    refine ⟨n + 1, ?_, covers_path_from_depart hn⟩
    change decide ((pathAgent.run (pathGraph n hn) ⟨0, by omega⟩ (n + 1)).2 = .halt) = true
    rw [sweep_terminal_configuration]
    rfl
  · have hvpos : 0 < v.val := by omega
    refine ⟨v.val + n - 1, ?_, ?_⟩
    · change decide ((pathAgent.run (pathGraph n hn) v (v.val + n - 1)).2 = .halt) = true
      rw [positive_start_halting_configuration hn v hvpos]
      rfl
    · intro w
      refine ⟨v.val + w.val, by have := w.isLt; omega, ?_⟩
      unfold MooreAgent.pos
      rw [run_add, positive_start_reaches_left hn v hvpos,
        advance_depart hn w.val (by have := w.isLt; omega)]

lemma halts_by_two_n_minus_two (hn : 3 ≤ n) (v : Fin n) :
    ∃ t ≤ 2 * n - 2, (pathAgent.run (pathGraph n hn) v t).2 = .halt := by
  by_cases hv : v.val = 0
  · have he : v = ⟨0, by omega⟩ := Fin.ext hv
    rw [he]
    refine ⟨n + 1, by omega, ?_⟩
    rw [(zero_start_exact_halt_time hn).1]
  · refine ⟨v.val + n - 1, by have := v.isLt; omega, ?_⟩
    rw [positive_start_halting_configuration hn v (by omega)]

lemma terminal_positions_fixed (hn : 3 ≤ n) (v : Fin n) (t : ℕ)
    (h : (pathAgent.run (pathGraph n hn) v t).2 = .halt) :
    ∀ k, pathAgent.run (pathGraph n hn) v (t + k) = pathAgent.run (pathGraph n hn) v t := by
  apply MooreAgent.run_stable
  change decide ((pathAgent.run (pathGraph n hn) v t).2 = .halt) = true
  rw [h]
  rfl

/-- Two stored bits encode all four control states. -/
def stateEncoding : PathState → Fin 2 × Fin 2
  | .seek => (0, 0)
  | .depart => (0, 1)
  | .sweep => (1, 0)
  | .halt => (1, 1)

lemma four_state_cardinality_and_two_bit_encoding :
    Function.Injective stateEncoding ∧ Fintype.card PathState = 4 := by
  constructor
  · intro a b h
    cases a <;> cases b <;> simp_all [stateEncoding]
  · decide

/-- The general time bound is sharp for this agent: from the last node its first
halting time is exactly `2 * n - 2`. -/
lemma last_start_first_halt_exact (hn : 3 ≤ n) :
    pathAgent.run (pathGraph n hn) ⟨n - 1, by omega⟩ (2 * n - 2) =
      (⟨n - 1, by omega⟩, .halt) ∧
    ∀ t < 2 * n - 2,
      (pathAgent.run (pathGraph n hn) ⟨n - 1, by omega⟩ t).2 ≠ .halt := by
  have hv : 0 < n - 1 := by omega
  constructor
  · simpa [show n - 1 + n - 1 = 2 * n - 2 by omega] using
      positive_start_halting_configuration hn ⟨n - 1, by omega⟩ hv
  · intro t ht
    by_cases hphase : t ≤ n - 1
    · rw [positive_start_seek_formula hn ⟨n - 1, by omega⟩ hv t hphase]
      split_ifs <;> simp
    · have hk : t - (n - 1) < n - 1 := by omega
      rw [show t = (n - 1) + (t - (n - 1)) by omega, run_add,
        positive_start_reaches_left hn ⟨n - 1, by omega⟩ hv,
        advance_depart hn (t - (n - 1)) (by omega)]
      simp only [hk, ↓reduceIte]
      split_ifs <;> simp

end MobilityMatters.Variants.Exploration.PathSweep
