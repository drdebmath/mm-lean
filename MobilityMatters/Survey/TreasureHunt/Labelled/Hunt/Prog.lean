module

public import MobilityMatters.Assemble.GraphAgents.TreasureQuantities

@[expose] public section

/-!
# Treasure hunt with labelled nodes: programs of the hunter and their replay as a history policy

Piece of hub task 1872 ([Bouchard2023Almost], Theorem 5.1, engine- and register-free). The hunter's
procedures (Algorithms 2-8 of the paper) are written as **programs** `Prog D α`: a program either
returns a value, or takes a port `p : Fin D` and continues with the observation it makes at the
node it enters (`obsAt`: label, degree, arrival ports `G.rev v p` of all ports, as numbers). A
program runs deterministically on an instance (`Prog.run`: its result and the list of the nodes it
enters, one per move, so the cost is the length of that list).

`TreasureHunt` repeats a **phase** (`Search`) on a knowledge state `σ` until the state is `done`.
`runPhases` is that loop on an instance (state, position, number of moves after `k` phases), and
`phasePolicy` is the same loop as a history policy: from the history it replays the phases, feeding
the recorded observations to the programs (`Prog.feed`), and returns the next port (`none`: stay).
`polStep`/`polWalk` repeat `HistPolicy.step`/`HistPolicy.walk` of `Labelled/Hunt.lean` for a raw
policy function (that file imports this one, so it cannot be imported here; the two are equal by
`rfl`). `simulation` says that the walk of `phasePolicy` follows the phases.

| source | Lean | status |
|---|---|---|
| procedures of the agent (§4) as programs | `Prog`, `Prog.bind`, `Prog.run`, `Prog.feed` | DEFINED |
| `TreasureHunt(x)`: repeat `Search(x)` (Algorithm 2), stopped once the map is complete | `runPhases`, `phasePolicy` | DEFINED |
| sequencing of programs | `run_bind` | PROVED |
| the history policy follows the phases | `simulation` (helpers `feed_run_append`, `feed_run_take`, `replay_trace`, `walk_trace`, `walk_stays`) | PROVED |
-/

namespace MobilityMatters.Survey.TreasureHunt.LabelledHunt.Algo

open MobilityMatters.Assemble.GraphAgents

/-- What the hunter observes at a node (as `LabelledHunt.Obs`): label, degree, arrival ports. -/
abbrev Obs : Type := ℕ × ℕ × List ℕ

/-- The observation at the node `v` of the instance `w` (the body of `LabelledHunt.obs`). -/
def obsAt (w : GraphAgentInstance) (v : Fin w.n) : Obs :=
  (w.nodeLabel v, w.G.degree v, List.ofFn fun p : Fin w.D => (w.G.rev v p).val)

/-- The source: the start of the hunter, agent `0`. -/
def src (w : GraphAgentInstance) : Fin w.n := w.start ⟨0, w.hteam⟩

/-- A program of the hunter with degree bound `D` returning a value of type `α`: return, or take
a port and continue with the observation at the node entered. -/
inductive Prog (D : ℕ) (α : Type) : Type where
  | ret : α → Prog D α
  | move : Fin D → (Obs → Prog D α) → Prog D α

/-- The last element of `a :: l`, with a default. -/
theorem getLast?_cons_getD {γ : Type} (a : γ) (l : List γ) (d : γ) :
    ((a :: l).getLast?).getD d = (l.getLast?).getD a := by
  induction l generalizing a with
  | nil => rfl
  | cons b l ih => simp [List.getLast?_cons]

namespace Prog

variable {D : ℕ} {α β : Type}

/-- Sequencing: run `x`, then `g` on its result. -/
def bind : Prog D α → (α → Prog D β) → Prog D β
  | ret a, g => g a
  | move p k, g => move p fun o => bind (k o) g

instance : Monad (Prog D) where
  pure := ret
  bind := bind

/-- The run of a program on the instance `w` from the node `v`: its result and the nodes it
enters, in order (one per move). -/
def run (w : GraphAgentInstance) : Prog w.D α → Fin w.n → α × List (Fin w.n)
  | ret a, _ => (a, [])
  | move p k, v =>
      let r := run w (k (obsAt w (w.G.nbr v p))) (w.G.nbr v p)
      (r.1, w.G.nbr v p :: r.2)

/-- The node where the run of `x` from `v` ends. -/
def endAt (w : GraphAgentInstance) (x : Prog w.D α) (v : Fin w.n) : Fin w.n :=
  ((x.run w v).2.getLast?).getD v

/-- Feed recorded observations to a program: `inl p` if it asks for the port `p` after the
observations ran out, `inr (a, rest)` if it returned `a` leaving the observations `rest`. -/
def feed : Prog D α → List Obs → Fin D ⊕ (α × List Obs)
  | ret a, os => .inr (a, os)
  | move p _, [] => .inl p
  | move _ k, o :: os => feed (k o) os

/-- **Sequencing on an instance**: the run of `bind x g` is the run of `x` followed by the run of
`g` on its result from where `x` ended. -/
theorem run_bind (w : GraphAgentInstance) (x : Prog w.D α) (g : α → Prog w.D β) (v : Fin w.n) :
    (bind x g).run w v =
      (((g (x.run w v).1).run w (x.endAt w v)).1,
        (x.run w v).2 ++ ((g (x.run w v).1).run w (x.endAt w v)).2) := by
  induction x generalizing v with
  | ret a => simp [Prog.bind, Prog.run, Prog.endAt]
  | move p k ih =>
      simp only [Prog.bind, Prog.run]
      rw [ih]
      simp [Prog.endAt, Prog.run, getLast?_cons_getD]

end Prog

/-- One step of the walk of a raw history policy (as `HistPolicy.step`). -/
def polStep (pol : (D : ℕ) → List Obs → Option (Fin D)) (w : GraphAgentInstance)
    (x : Fin w.n × List Obs) : Fin w.n × List Obs :=
  match pol w.D (x.2 ++ [obsAt w x.1]) with
  | some p => (w.G.nbr x.1 p, x.2 ++ [obsAt w x.1])
  | none => x

/-- The walk of a raw history policy after `j` steps (as `HistPolicy.walk`). -/
def polWalk (pol : (D : ℕ) → List Obs → Option (Fin D)) (w : GraphAgentInstance) (j : ℕ) :
    Fin w.n × List Obs :=
  (polStep pol w)^[j] (w.start ⟨0, w.hteam⟩, [])

/-- Replay of the phase loop on recorded observations, with `fuel` phases at most: the next
port, or `none` (stay) once the state is `done` (or the fuel is spent). -/
def replay {σ : Type} (phase : (D : ℕ) → σ → Prog D σ) (done : σ → Bool) (D : ℕ) :
    ℕ → σ → List Obs → Option (Fin D)
  | 0, _, _ => none
  | fuel + 1, x, os =>
      if done x then none else
        match (phase D x).feed os with
        | .inl p => some p
        | .inr (y, os') => replay phase done D fuel y os'

/-- The phase loop as a history policy: the first observation (at the source) gives the initial
state; the others are fed to the phases. -/
def phasePolicy {σ : Type} (init : Obs → σ) (phase : (D : ℕ) → σ → Prog D σ) (done : σ → Bool)
    (D : ℕ) : List Obs → Option (Fin D)
  | [] => none
  | o :: os => replay phase done D (os.length + 1) (init o) os

/-- The phase loop on an instance: the state, the position and the number of moves so far after
`k` phases (a `done` state stops the loop). -/
def runPhases {σ : Type} (w : GraphAgentInstance) (init : Obs → σ)
    (phase : (D : ℕ) → σ → Prog D σ) (done : σ → Bool) : ℕ → σ × Fin w.n × ℕ
  | 0 => (init (obsAt w (src w)), src w, 0)
  | k + 1 =>
      let x := runPhases w init phase done k
      if done x.1 then x else
        let r := (phase w.D x.1).run w x.2.1
        (r.1, (r.2.getLast?).getD x.2.1, x.2.2 + r.2.length)

/-- The last element of an append, with a default. -/
theorem getLast?_append_getD {γ : Type} (l₁ l₂ : List γ) (d : γ) :
    ((l₁ ++ l₂).getLast?).getD d = (l₂.getLast?).getD ((l₁.getLast?).getD d) := by
  induction l₁ generalizing d with
  | nil => rfl
  | cons a l ih =>
      rw [List.cons_append, getLast?_cons_getD, ih, getLast?_cons_getD]

/-- Dropping the last element of `a :: L` and appending that last element (`a` if `L` is empty) gives back `a :: L`. -/
theorem dropLast_cons_concat {γ : Type} (a : γ) (L : List γ) :
    (a :: L).dropLast ++ [(L.getLast?).getD a] = a :: L := by
  induction L generalizing a with
  | nil => rfl
  | cons b L ih =>
      rw [show (a :: b :: L).dropLast = a :: (b :: L).dropLast from rfl, getLast?_cons_getD,
        List.cons_append, ih]

/-- Taking `l₁.length + i` elements of `l₁ ++ l₂` is `l₁` followed by the first `i` elements of `l₂`. -/
theorem take_length_add_append {γ : Type} (l₁ l₂ : List γ) (i : ℕ) :
    (l₁ ++ l₂).take (l₁.length + i) = l₁ ++ l₂.take i := by
  induction l₁ with
  | nil => simp
  | cons a l ih => rw [List.length_cons, Nat.add_right_comm, List.cons_append, List.take_succ_cons, ih]; rfl

/-- Fed the observations of its whole run (and more), a program returns its result. -/
theorem feed_run_append {α : Type} (w : GraphAgentInstance) (x : Prog w.D α) (v : Fin w.n)
    (rest : List Obs) :
    x.feed ((x.run w v).2.map (obsAt w) ++ rest) = .inr ((x.run w v).1, rest) := by
  induction x generalizing v with
  | ret a => simp [Prog.run, Prog.feed]
  | move p k ih =>
      simp only [Prog.run, List.map_cons, List.cons_append, Prog.feed]
      exact ih _ _

/-- Fed a proper prefix of the observations of its run, a program asks for the next port. -/
theorem feed_run_take {α : Type} (w : GraphAgentInstance) (x : Prog w.D α) (v : Fin w.n) (i : ℕ)
    (hi : i < (x.run w v).2.length) :
    ∃ p, x.feed (((x.run w v).2.take i).map (obsAt w)) = .inl p ∧
      w.G.nbr ((((x.run w v).2.take i).getLast?).getD v) p = (x.run w v).2[i] := by
  induction x generalizing v i with
  | ret a => simp [Prog.run] at hi
  | move p k ih =>
      cases i with
      | zero => exact ⟨p, by simp [Prog.feed], by simp [Prog.run]⟩
      | succ i =>
          have hi' : i < ((k (obsAt w (w.G.nbr v p))).run w (w.G.nbr v p)).2.length := by
            simpa [Prog.run] using hi
          obtain ⟨q, h1, h2⟩ := ih (obsAt w (w.G.nbr v p)) (w.G.nbr v p) i hi'
          refine ⟨q, ?_, ?_⟩
          · simpa [Prog.run, Prog.feed] using h1
          · simpa [Prog.run, getLast?_cons_getD] using h2

/-- The walk state after the nodes `L` were entered from the source. -/
def wState (w : GraphAgentInstance) (L : List (Fin w.n)) : Fin w.n × List Obs :=
  ((L.getLast?).getD (src w), ((src w :: L).dropLast).map (obsAt w))

/-- The history of `wState w L` followed by the observation at its node is the observation at the source followed by the observations at the nodes of `L`. -/
theorem wState_hist (w : GraphAgentInstance) (L : List (Fin w.n)) :
    (wState w L).2 ++ [obsAt w (wState w L).1] = obsAt w (src w) :: L.map (obsAt w) := by
  have := congrArg (List.map (obsAt w)) (dropLast_cons_concat (src w) L)
  simpa [wState] using this

/-- If the raw policy answers the port `p` on the observations of the walk state after `L`, one step of the walk goes to the state after `L` extended by the node reached through `p`. -/
theorem polStep_wState_some (pol : (D : ℕ) → List Obs → Option (Fin D)) (w : GraphAgentInstance)
    (L : List (Fin w.n)) (p : Fin w.D)
    (hp : pol w.D (obsAt w (src w) :: L.map (obsAt w)) = some p) :
    polStep pol w (wState w L) = wState w (L ++ [w.G.nbr ((L.getLast?).getD (src w)) p]) := by
  unfold polStep
  rw [wState_hist, hp]
  simp only [wState]
  rw [← List.cons_append, List.dropLast_concat]
  simp

/-- If the raw policy answers `none` on the observations of the walk state after `L`, one step of the walk leaves that state unchanged. -/
theorem polStep_wState_none (pol : (D : ℕ) → List Obs → Option (Fin D)) (w : GraphAgentInstance)
    (L : List (Fin w.n)) (hp : pol w.D (obsAt w (src w) :: L.map (obsAt w)) = none) :
    polStep pol w (wState w L) = wState w L := by
  unfold polStep
  rw [wState_hist, hp]

/-- The walk after `j + 1` steps is one step applied to the walk after `j` steps. -/
theorem polWalk_succ (pol : (D : ℕ) → List Obs → Option (Fin D)) (w : GraphAgentInstance) (j : ℕ) :
    polWalk pol w (j + 1) = polStep pol w (polWalk pol w j) :=
  Function.iterate_succ_apply' _ _ _

/-- The nodes entered by the first `k` phases. -/
def phTrace {σ : Type} (w : GraphAgentInstance) (init : Obs → σ)
    (phase : (D : ℕ) → σ → Prog D σ) (done : σ → Bool) : ℕ → List (Fin w.n)
  | 0 => []
  | k + 1 =>
      if done (runPhases w init phase done k).1 then phTrace w init phase done k else
        phTrace w init phase done k ++
          ((phase w.D (runPhases w init phase done k).1).run w (runPhases w init phase done k).2.1).2

theorem runPhases_succ_done {σ : Type} (w : GraphAgentInstance) (init : Obs → σ)
    (phase : (D : ℕ) → σ → Prog D σ) (done : σ → Bool) (k : ℕ)
    (h : done (runPhases w init phase done k).1 = true) :
    runPhases w init phase done (k + 1) = runPhases w init phase done k := by
  simp [runPhases, h]

theorem runPhases_succ_live {σ : Type} (w : GraphAgentInstance) (init : Obs → σ)
    (phase : (D : ℕ) → σ → Prog D σ) (done : σ → Bool) (k : ℕ)
    (h : done (runPhases w init phase done k).1 = false) :
    runPhases w init phase done (k + 1) =
      (((phase w.D (runPhases w init phase done k).1).run w (runPhases w init phase done k).2.1).1,
        ((((phase w.D (runPhases w init phase done k).1).run w
          (runPhases w init phase done k).2.1).2.getLast?).getD (runPhases w init phase done k).2.1),
        (runPhases w init phase done k).2.2 +
          ((phase w.D (runPhases w init phase done k).1).run w
            (runPhases w init phase done k).2.1).2.length) := by
  simp [runPhases, h]

theorem phTrace_succ_live {σ : Type} (w : GraphAgentInstance) (init : Obs → σ)
    (phase : (D : ℕ) → σ → Prog D σ) (done : σ → Bool) (k : ℕ)
    (h : done (runPhases w init phase done k).1 = false) :
    phTrace w init phase done (k + 1) = phTrace w init phase done k ++
      ((phase w.D (runPhases w init phase done k).1).run w (runPhases w init phase done k).2.1).2 := by
  simp [phTrace, h]

theorem phTrace_spec {σ : Type} (w : GraphAgentInstance) (init : Obs → σ)
    (phase : (D : ℕ) → σ → Prog D σ) (done : σ → Bool) (k : ℕ) :
    (phTrace w init phase done k).length = (runPhases w init phase done k).2.2 ∧
      ((phTrace w init phase done k).getLast?).getD (src w) = (runPhases w init phase done k).2.1 := by
  induction k with
  | zero => exact ⟨rfl, rfl⟩
  | succ k ih =>
      cases hd : done (runPhases w init phase done k).1 with
      | true =>
          rw [runPhases_succ_done w init phase done k hd]
          simpa [phTrace, hd] using ih
      | false =>
          rw [runPhases_succ_live w init phase done k hd, phTrace_succ_live w init phase done k hd]
          refine ⟨by simp [ih.1], ?_⟩
          rw [getLast?_append_getD, ih.2]

theorem runPhases_stuck {σ : Type} (w : GraphAgentInstance) (init : Obs → σ)
    (phase : (D : ℕ) → σ → Prog D σ) (done : σ → Bool) (k : ℕ)
    (h : done (runPhases w init phase done k).1 = true) (m : ℕ) :
    runPhases w init phase done (k + m) = runPhases w init phase done k := by
  induction m with
  | zero => rfl
  | succ m ih =>
      rw [← Nat.add_assoc, runPhases_succ_done w init phase done (k + m) (by rw [ih]; exact h), ih]

theorem live_below {σ : Type} (w : GraphAgentInstance) (init : Obs → σ)
    (phase : (D : ℕ) → σ → Prog D σ) (done : σ → Bool) (k : ℕ)
    (h : done (runPhases w init phase done k).1 = false) :
    ∀ j ≤ k, done (runPhases w init phase done j).1 = false := by
  intro j hj
  cases hj' : done (runPhases w init phase done j).1 with
  | false => rfl
  | true =>
      have := runPhases_stuck w init phase done j hj' (k - j)
      rw [Nat.add_sub_cancel' hj] at this
      rw [this, hj'] at h
      exact h

/-- A `done` state is reached first at some phase `j₀`, and nothing changes after it. -/
theorem first_done {σ : Type} (w : GraphAgentInstance) (init : Obs → σ)
    (phase : (D : ℕ) → σ → Prog D σ) (done : σ → Bool) (k : ℕ)
    (h : done (runPhases w init phase done k).1 = true) :
    ∃ j₀, (∀ j < j₀, done (runPhases w init phase done j).1 = false) ∧
      done (runPhases w init phase done j₀).1 = true ∧
      runPhases w init phase done k = runPhases w init phase done j₀ := by
  classical
  have hex : ∃ j, j ≤ k ∧ done (runPhases w init phase done j).1 = true := ⟨k, le_rfl, h⟩
  refine ⟨Nat.find hex, ?_, (Nat.find_spec hex).2, ?_⟩
  · intro j hj
    have hmin := Nat.find_min hex hj
    have hjk : j ≤ k := le_trans hj.le (Nat.find_spec hex).1
    cases hd : done (runPhases w init phase done j).1 with
    | false => rfl
    | true => exact absurd ⟨hjk, hd⟩ hmin
  · have := runPhases_stuck w init phase done (Nat.find hex) (Nat.find_spec hex).2
      (k - Nat.find hex)
    rwa [Nat.add_sub_cancel' (Nat.find_spec hex).1] at this

theorem le_moves {σ : Type} (w : GraphAgentInstance) (init : Obs → σ)
    (phase : (D : ℕ) → σ → Prog D σ) (done : σ → Bool)
    (hmove : ∀ k, done (runPhases w init phase done k).1 = false →
      ((phase w.D (runPhases w init phase done k).1).run w
        (runPhases w init phase done k).2.1).2 ≠ [])
    (k : ℕ) (hk : ∀ j < k, done (runPhases w init phase done j).1 = false) :
    k ≤ (runPhases w init phase done k).2.2 := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
      have hd := hk k (Nat.lt_succ_self k)
      rw [runPhases_succ_live w init phase done k hd]
      have h1 := ih (fun j hj => hk j (Nat.lt_succ_of_lt hj))
      have h2 := List.length_pos_of_ne_nil (hmove k hd)
      simp only
      omega

/-- Replaying the observations of the first `k` phases brings the replay to the state of phase `k`. -/
theorem replay_trace {σ : Type} (w : GraphAgentInstance) (init : Obs → σ)
    (phase : (D : ℕ) → σ → Prog D σ) (done : σ → Bool) (k : ℕ)
    (hk : ∀ j < k, done (runPhases w init phase done j).1 = false) (fuel : ℕ) (rest : List Obs) :
    replay phase done w.D (fuel + k) (runPhases w init phase done 0).1
        ((phTrace w init phase done k).map (obsAt w) ++ rest) =
      replay phase done w.D fuel (runPhases w init phase done k).1 rest := by
  induction k generalizing fuel rest with
  | zero => rfl
  | succ k ih =>
      have hd := hk k (Nat.lt_succ_self k)
      rw [phTrace_succ_live w init phase done k hd, List.map_append, List.append_assoc,
        show fuel + (k + 1) = (fuel + 1) + k by omega,
        ih (fun j hj => hk j (Nat.lt_succ_of_lt hj)), runPhases_succ_live w init phase done k hd]
      simp only [replay, hd, Bool.false_eq_true, ite_false]
      rw [feed_run_append]

/-- Up to the end of the first `k` phases (none `done`), the walk is the walk along their nodes. -/
theorem walk_trace {σ : Type} (w : GraphAgentInstance) (init : Obs → σ)
    (phase : (D : ℕ) → σ → Prog D σ) (done : σ → Bool)
    (hmove : ∀ k, done (runPhases w init phase done k).1 = false →
      ((phase w.D (runPhases w init phase done k).1).run w
        (runPhases w init phase done k).2.1).2 ≠ [])
    (k : ℕ) (hk : ∀ j < k, done (runPhases w init phase done j).1 = false) :
    ∀ t ≤ (runPhases w init phase done k).2.2,
      polWalk (phasePolicy init phase done) w t = wState w ((phTrace w init phase done k).take t) := by
  induction k with
  | zero =>
      intro t ht
      have : t = 0 := Nat.le_zero.mp ht
      subst this
      rfl
  | succ k ih =>
      have hd := hk k (Nat.lt_succ_self k)
      have hk' : ∀ j < k, done (runPhases w init phase done j).1 = false :=
        fun j hj => hk j (Nat.lt_succ_of_lt hj)
      have ih' := ih hk'
      obtain ⟨hlen, hlast⟩ := phTrace_spec w init phase done k
      have hkT := le_moves w init phase done hmove k hk'
      set N := phTrace w init phase done k with hN
      set Rk := ((phase w.D (runPhases w init phase done k).1).run w
        (runPhases w init phase done k).2.1).2 with hRk
      set T := (runPhases w init phase done k).2.2 with hT
      have claim : ∀ i ≤ Rk.length,
          polWalk (phasePolicy init phase done) w (T + i) = wState w (N ++ Rk.take i) := by
        intro i
        induction i with
        | zero =>
            intro _
            rw [Nat.add_zero, ih' T le_rfl, ← hlen, List.take_length, List.take_zero,
              List.append_nil]
        | succ i ihi =>
            intro hi
            have hi' : i < Rk.length := hi
            rw [← Nat.add_assoc, polWalk_succ, ihi hi'.le]
            obtain ⟨p, h1, h2⟩ := feed_run_take w (phase w.D (runPhases w init phase done k).1)
              (runPhases w init phase done k).2.1 i hi'
            have hp : phasePolicy init phase done w.D
                (obsAt w (src w) :: (N ++ Rk.take i).map (obsAt w)) = some p := by
              simp only [phasePolicy, List.length_map, List.length_append, List.length_take,
                hlen]
              rw [show T + min i Rk.length + 1 = (T + i - k + 1) + k by omega, List.map_append,
                show init (obsAt w (src w)) = (runPhases w init phase done 0).1 from rfl,
                replay_trace w init phase done k hk']
              simp only [replay, hd, Bool.false_eq_true, ite_false]
              rw [h1]
            rw [polStep_wState_some _ w _ p hp, getLast?_append_getD, hlast, h2]
            congr 1
            rw [List.take_add_one, List.getElem?_eq_getElem hi']
            simp [hRk]
      intro t ht
      rw [runPhases_succ_live w init phase done k hd] at ht
      rw [phTrace_succ_live w init phase done k hd]
      by_cases htT : t ≤ T
      · rw [ih' t htT, List.take_append_of_le_length (show t ≤ N.length by omega)]
      · obtain ⟨i, rfl⟩ : ∃ i, t = T + i := ⟨t - T, by omega⟩
        rw [claim i (by simp only [← hRk] at ht; omega), ← hlen, take_length_add_append]

theorem walk_end {σ : Type} (w : GraphAgentInstance) (init : Obs → σ)
    (phase : (D : ℕ) → σ → Prog D σ) (done : σ → Bool)
    (hmove : ∀ k, done (runPhases w init phase done k).1 = false →
      ((phase w.D (runPhases w init phase done k).1).run w
        (runPhases w init phase done k).2.1).2 ≠ [])
    (k : ℕ) (hk : ∀ j < k, done (runPhases w init phase done j).1 = false) :
    polWalk (phasePolicy init phase done) w (runPhases w init phase done k).2.2 =
      wState w (phTrace w init phase done k) := by
  rw [walk_trace w init phase done hmove k hk _ le_rfl, ← (phTrace_spec w init phase done k).1,
    List.take_length]

theorem walk_stays {σ : Type} (w : GraphAgentInstance) (init : Obs → σ)
    (phase : (D : ℕ) → σ → Prog D σ) (done : σ → Bool)
    (hmove : ∀ k, done (runPhases w init phase done k).1 = false →
      ((phase w.D (runPhases w init phase done k).1).run w
        (runPhases w init phase done k).2.1).2 ≠ [])
    (k : ℕ) (hk : ∀ j < k, done (runPhases w init phase done j).1 = false)
    (hdone : done (runPhases w init phase done k).1 = true) (m : ℕ) :
    polWalk (phasePolicy init phase done) w ((runPhases w init phase done k).2.2 + m) =
      polWalk (phasePolicy init phase done) w (runPhases w init phase done k).2.2 := by
  have hkT := le_moves w init phase done hmove k hk
  have hlen := (phTrace_spec w init phase done k).1
  have hnone : phasePolicy init phase done w.D
      (obsAt w (src w) :: (phTrace w init phase done k).map (obsAt w)) = none := by
    simp only [phasePolicy, List.length_map, hlen]
    rw [show (runPhases w init phase done k).2.2 + 1 =
        ((runPhases w init phase done k).2.2 - k + 1) + k by omega,
      ← List.append_nil ((phTrace w init phase done k).map (obsAt w)),
      show init (obsAt w (src w)) = (runPhases w init phase done 0).1 from rfl,
      replay_trace w init phase done k hk]
    simp [replay, hdone]
  induction m with
  | zero => rfl
  | succ m ih =>
      rw [← Nat.add_assoc, polWalk_succ, ih, walk_end w init phase done hmove k hk,
        polStep_wState_none _ w _ hnone]

/-- **The history policy follows the phases.** If every phase run from a state that is not `done`
moves at least once, then for every `k`: after the moves of the first `k` phases the walk of
`phasePolicy` is at the position of `runPhases`; every node entered by phase `k` is the position of
the walk at some step of phase `k`; and once the state is `done` the walk stays for ever. -/
theorem simulation {σ : Type} (w : GraphAgentInstance) (init : Obs → σ)
    (phase : (D : ℕ) → σ → Prog D σ) (done : σ → Bool)
    (hmove : ∀ k, done (runPhases w init phase done k).1 = false →
      ((phase w.D (runPhases w init phase done k).1).run w
        (runPhases w init phase done k).2.1).2 ≠ [])
    (k : ℕ) :
    (polWalk (phasePolicy init phase done) w (runPhases w init phase done k).2.2).1 =
        (runPhases w init phase done k).2.1 ∧
      (done (runPhases w init phase done k).1 = false →
        ∀ u ∈ ((phase w.D (runPhases w init phase done k).1).run w
            (runPhases w init phase done k).2.1).2,
          ∃ j, (runPhases w init phase done k).2.2 < j ∧
            j ≤ (runPhases w init phase done (k + 1)).2.2 ∧
            (polWalk (phasePolicy init phase done) w j).1 = u) ∧
      (done (runPhases w init phase done k).1 = true →
        ∀ j, (runPhases w init phase done k).2.2 ≤ j →
          polWalk (phasePolicy init phase done) w j =
            polWalk (phasePolicy init phase done) w (runPhases w init phase done k).2.2) := by
  have hpos : ∀ k, (∀ j < k, done (runPhases w init phase done j).1 = false) →
      (polWalk (phasePolicy init phase done) w (runPhases w init phase done k).2.2).1 =
        (runPhases w init phase done k).2.1 := by
    intro k hk
    rw [walk_end w init phase done hmove k hk]
    exact (phTrace_spec w init phase done k).2
  refine ⟨?_, ?_, ?_⟩
  · cases hd : done (runPhases w init phase done k).1 with
    | false =>
        exact hpos k (fun j hj => live_below w init phase done k hd j hj.le)
    | true =>
        obtain ⟨j₀, hj₀, -, heq⟩ := first_done w init phase done k hd
        rw [heq]
        exact hpos j₀ hj₀
  · intro hd u hu
    have hk1 : ∀ j < k + 1, done (runPhases w init phase done j).1 = false :=
      fun j hj => live_below w init phase done k hd j (Nat.lt_succ_iff.mp hj)
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hu
    have hlen := (phTrace_spec w init phase done k).1
    refine ⟨(runPhases w init phase done k).2.2 + (i + 1), by omega, ?_, ?_⟩
    · rw [runPhases_succ_live w init phase done k hd]
      simp only
      omega
    · rw [walk_trace w init phase done hmove (k + 1) hk1 _
        (by rw [runPhases_succ_live w init phase done k hd]; simp only; omega),
        phTrace_succ_live w init phase done k hd, ← hlen, take_length_add_append]
      simp only [wState]
      rw [getLast?_append_getD, List.take_add_one, List.getElem?_eq_getElem hi,
        Option.toList_some, getLast?_append_getD]
      rfl
  · intro hd j hj
    obtain ⟨j₀, hj₀, hd₀, heq⟩ := first_done w init phase done k hd
    rw [heq] at hj ⊢
    obtain ⟨m, rfl⟩ : ∃ m, j = (runPhases w init phase done j₀).2.2 + m := ⟨_, (Nat.add_sub_cancel' hj).symm⟩
    exact walk_stays w init phase done hmove j₀ hj₀ hd₀ m

end MobilityMatters.Survey.TreasureHunt.LabelledHunt.Algo
