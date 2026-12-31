module

public import MobilityMatters.Papers.BlackHoleModel

@[expose] public section

/-!
# Black hole search: coding the states and the whiteboards by natural numbers (hub task 451)

A lemma file of the family: it proves no generated row.  The papers' protocols have arbitrary
state and whiteboard types; the algorithms of a `Model` form a type, so the models code them by
natural numbers.  A protocol with coded states runs exactly as the protocol it codes
(`run_encode`).  One copy, shared by `Proofs.lean`, `GeneratedIgnoranceR.lean` (through
`Lemmas/IgnoranceRCoded.lean`) and `Rows/AsyncWhiteboards.lean`, which used to repeat it.

| source | Lean name | status |
|---|---|---|
| (glue, no survey row) one instant of the coded protocol is the coded instant | `step_encode` | PROVED |
| (glue, no survey row) the run of the coded protocol is the coded run | `run_encode` | PROVED |
-/

namespace MobilityMatters.Survey.BlackHoleSearch.Encode

open MobilityMatters.Graphs.AgentsRound MobilityMatters.Papers.BlackHoleModel

variable {V S W : Type*} {D k : ℕ}

/-- The configuration with the states and the whiteboards coded. -/
def encConfig (f : S → ℕ) (f' : W → ℕ) (c : Config V S W D k) : Config V ℕ ℕ D k :=
  { pos := c.pos, status := c.status, entry := c.entry, state := f ∘ c.state,
    board := f' ∘ c.board }

/-- The protocol `P` with its states coded by `f` (decoded by `g`) and its whiteboard
contents coded by `f'` (decoded by `g'`). -/
def encProtocol (P : Protocol S W D) (f : S → ℕ) (g : ℕ → S) (f' : W → ℕ) (g' : ℕ → W) :
    Protocol ℕ ℕ D where
  init i := f (P.init i)
  board0 := f' P.board0
  act s v :=
    let r := P.act (g s) ⟨v.deg, g' v.board, v.entry⟩
    (f r.1, f' r.2.1, r.2.2)

/-- **One instant of the coded protocol is the coded instant of the protocol.** -/
theorem step_encode (P : Protocol S W D) (f : S → ℕ) (g : ℕ → S) (f' : W → ℕ) (g' : ℕ → W)
    (hg : ∀ s, g (f s) = s) (hg' : ∀ x, g' (f' x) = x) (N : Net V D) (b : V)
    (c : Config V S W D k) (e : Fin k × Bool) :
    step N b (encProtocol P f g f' g') (encConfig f f' c) e =
      encConfig f f' (step N b P c e) := by
  obtain ⟨i, x⟩ := e
  cases x with
  | false => simp only [step_false]
  | true =>
    cases hs : c.status i with
    | here =>
      rw [step_here _ _ _ _ i (show (encConfig f f' c).status i = .here from hs),
        step_here _ _ _ _ i hs]
      simp only [actStep, encConfig, encProtocol, viewOf, Function.comp_apply, hg, hg',
        Function.comp_update]
    | transit p =>
      rw [step_transit _ _ _ _ i p (show (encConfig f f' c).status i = .transit p from hs),
        step_transit _ _ _ _ i p hs]
      unfold arriveStep
      by_cases hb : N.nbr (c.pos i) p = b
      · simp only [encConfig, hb, ↓reduceIte]
      · simp only [encConfig, hb, ↓reduceIte]
    | dead =>
      rw [step_dead _ _ _ _ i (show (encConfig f f' c).status i = .dead from hs),
        step_dead _ _ _ _ i hs]
    | done o =>
      rw [step_done _ _ _ _ i o (show (encConfig f f' c).status i = .done o from hs),
        step_done _ _ _ _ i o hs]

/-- **The run of the coded protocol is the coded run.** -/
theorem run_encode (P : Protocol S W D) (f : S → ℕ) (g : ℕ → S) (f' : W → ℕ) (g' : ℕ → W)
    (hg : ∀ s, g (f s) = s) (hg' : ∀ x, g' (f' x) = x) (N : Net V D) (b h : V)
    (σ : ℕ → Fin k × Bool) (t : ℕ) :
    run N b h (encProtocol P f g f' g') σ t = encConfig f f' (run N b h P σ t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    show step N b _ (run N b h (encProtocol P f g f' g') σ t) (σ t) =
      encConfig f f' (step N b P (run N b h P σ t) (σ t))
    rw [ih, step_encode P f g f' g' hg hg']

end MobilityMatters.Survey.BlackHoleSearch.Encode
