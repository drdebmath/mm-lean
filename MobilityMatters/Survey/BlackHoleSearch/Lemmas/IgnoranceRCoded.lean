module

public import MobilityMatters.Survey.BlackHoleSearch.Models.AsyncWhiteboards
public import MobilityMatters.Survey.BlackHoleSearch.Lemmas.Encode
public import MobilityMatters.Papers.IgnoranceRProgress

@[expose] public section

/-!
# Black hole search with topological ignorance: Ignorance-R coded by natural numbers (hub task 451)

A lemma file of the family (variant `async-whiteboards`, model `Models.model_async_whiteboards`):
it proves no generated row.  The repaired protocol **Ignorance-R** of
`proof/bhs-ignorance-repair.md`, §3 (`Papers.IgnoranceR.ignoranceR`), with its states and
whiteboards coded by natural numbers (`ignoranceRCoded`), and the team `d + 1`
(`ignoranceRAlgo d`).  On an instance of maximum degree at most `d` the black hole has at most
`d` links, so the team has more agents than the black hole has links, and
`Papers.IgnoranceR.ignoranceR_cost` gives: some agent survives, every survivor stops with a walk
that avoids the black hole and passes through every other node, and at most `8 n² + 8` moves
are made (`ignoranceRAlgo_cost`).  One copy, shared by `GeneratedIgnoranceR.lean` (where it was
written) and `Rows/AsyncWhiteboards.lean` (which used to repeat it); the `Countable` and
`Nonempty` instances of the Ignorance-R types are declared here only.

| source | Lean name | status |
|---|---|---|
| [Dobrev2006Searching] Thm 3.7 p.15 (repaired as Ignorance-R): the cost certificate of the degree class `d`, `8 n² + 8` moves | `ignoranceRAlgo_cost` | PROVED (lemma, no row) |
| (glue) the coded protocol has the same runs, moves and outcome | `run_coded`, `movesBefore_coded`, `solvedCover_coded` | PROVED |
-/

namespace MobilityMatters.Survey.BlackHoleSearch.IgnoranceRCoded

open MobilityMatters.Formalization MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Papers.BlackHoleModel MobilityMatters.Papers.IgnoranceR
open MobilityMatters.Assemble.BlackHole MobilityMatters.Survey.BlackHoleSearch.Models
open MobilityMatters.Survey.BlackHoleSearch.Encode

/-! ## Coding the states and the whiteboards by natural numbers -/

/-- The modes, as numbers. -/
def modeNat : RMode → ℕ
  | .W => 0 | .GO => 1 | .X => 2 | .OUT => 3 | .BACK => 4 | .BACKNEW => 5 | .REG => 6
  | .RET => 7 | .HOME => 8

instance : Countable RMode :=
  Function.Injective.countable (f := modeNat) (by
    intro a b h; cases a <;> cases b <;> simp_all [modeNat])

/-- The port states, as numbers. -/
def pstateNat : PState → ℕ
  | .unexplored => 0 | .dangerous => 1 | .explored => 2

instance : Countable PState :=
  Function.Injective.countable (f := pstateNat) (by
    intro a b h; cases a <;> cases b <;> simp_all [pstateNat])

instance (D : ℕ) : Countable (Entry D) :=
  Function.Injective.countable (f := fun e : Entry D => (e.fwd, e.bwd, e.req)) (by
    rintro ⟨a1, a2, a3⟩ ⟨b1, b2, b3⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    rfl)

instance (D : ℕ) : Countable (RBoard D) :=
  Function.Injective.countable (f := fun B : RBoard D => (B.visited, B.port, B.dir)) (by
    rintro ⟨a1, a2, a3⟩ ⟨b1, b2, b3⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    rfl)

instance (D : ℕ) : Countable (RState D) :=
  Function.Injective.countable
    (f := fun s : RState D => (s.mode, s.fwd, s.bwd, s.todo, s.p, s.q)) (by
    rintro ⟨a1, a2, a3, a4, a5, a6⟩ ⟨b1, b2, b3, b4, b5, b6⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
    rfl)

instance (D : ℕ) : Nonempty (RState D) := ⟨initState D⟩
instance (D : ℕ) : Nonempty (RBoard D) := ⟨blank D⟩

/-- A coding of the states. -/
noncomputable def encS (D : ℕ) : RState D → ℕ :=
  Classical.choose (Countable.exists_injective_nat (RState D))

/-- Its decoding. -/
noncomputable def decS (D : ℕ) : ℕ → RState D := Function.invFun (encS D)

/-- `decS D` is a left inverse of `encS D`: decoding a coded state returns the state. This is the
state-decoding hypothesis `hg` of `run_encode`, used in `run_coded`. -/
lemma decS_encS (D : ℕ) (s : RState D) : decS D (encS D s) = s :=
  Function.leftInverse_invFun (Classical.choose_spec (Countable.exists_injective_nat (RState D))) s

/-- A coding of the whiteboards. -/
noncomputable def encB (D : ℕ) : RBoard D → ℕ :=
  Classical.choose (Countable.exists_injective_nat (RBoard D))

/-- Its decoding. -/
noncomputable def decB (D : ℕ) : ℕ → RBoard D := Function.invFun (encB D)

/-- `decB D` is a left inverse of `encB D`: decoding a coded whiteboard returns the whiteboard. This
is the whiteboard-decoding hypothesis `hg'` of `run_encode`, used in `run_coded`. -/
lemma decB_encB (D : ℕ) (B : RBoard D) : decB D (encB D B) = B :=
  Function.leftInverse_invFun (Classical.choose_spec (Countable.exists_injective_nat (RBoard D))) B

/-- **Ignorance-R, coded by natural numbers.** -/
noncomputable def ignoranceRCoded (n D : ℕ) : Protocol ℕ ℕ D :=
  encProtocol (ignoranceR n D) (encS D) (decS D) (encB D) (decB D)

/-- **The algorithm of the degree class `d`**: Ignorance-R with a team of `d + 1` agents. -/
noncomputable def ignoranceRAlgo (d : ℕ) : KnownAlgo .async where
  P n D := ignoranceRCoded n D
  k := d + 1

/-! ## The coded protocol has the same runs, moves and outcome -/

section Coded

variable {V : Type*} {D k : ℕ}

/-- **The run of `ignoranceRCoded` is the coded run of `ignoranceR`**: at every instant `t`, under
every schedule `σ`, the configuration is the one of `ignoranceR n D` with states and whiteboards
replaced by their codes (`encConfig`). Instance of `run_encode` with `decS_encS`, `decB_encB`. -/
lemma run_coded (N : Net V D) (b h : V) (n : ℕ) (σ : ℕ → Fin k × Bool) (t : ℕ) :
    run N b h (ignoranceRCoded n D) σ t =
      encConfig (encS D) (encB D) (run N b h (ignoranceR n D) σ t) :=
  run_encode (ignoranceR n D) (encS D) (decS D) (encB D) (decB D) (decS_encS D)
    (decB_encB D) N b h σ t

/-- Coding does not change the number of moves made before the instant `T`: `IsMove` reads only
the statuses, which `encConfig` leaves unchanged (by `run_coded`). -/
lemma movesBefore_coded (N : Net V D) (b h : V) (n : ℕ) (σ : ℕ → Fin k × Bool) (T : ℕ) :
    movesBefore N b h (ignoranceRCoded n D) σ T = movesBefore N b h (ignoranceR n D) σ T := by
  classical
  have hp : (fun t => IsMove (run N b h (ignoranceRCoded n D) σ t)
      (run N b h (ignoranceRCoded n D) σ (t + 1)) (σ t).1) =
      (fun t => IsMove (run N b h (ignoranceR n D) σ t) (run N b h (ignoranceR n D) σ (t + 1))
        (σ t).1) := by
    funext t
    rw [run_coded, run_coded]
    rfl
  unfold movesBefore
  simp only [hp]

/-- Coding does not change the outcome: the coded run solves the covering goal at the instant `T`
iff the run of `ignoranceR n D` does (by `run_coded`; `SolvedCover` reads only the statuses). Used
in `ignoranceRAlgo_cost`. -/
lemma solvedCover_coded (N : Net V D) (b h : V) (n : ℕ) (σ : ℕ → Fin k × Bool) (T : ℕ) :
    SolvedCover N b (run N b h (ignoranceRCoded n D) σ T) ↔
      SolvedCover N b (run N b h (ignoranceR n D) σ T) := by
  rw [run_coded]
  rfl

end Coded

/-! ## The cost certificate -/

/-- **The cost certificate of the degree class `d`**: on every instance of maximum degree at
most `d`, the team of `d + 1` agents meets the covering goal within `8 n² + 8` moves. -/
theorem ignoranceRAlgo_cost (d : ℕ) (w : GraphInst) (hw : maxDegree .arbitrary w ≤ d) :
    CostBound axes_async_whiteboards (ignoranceRAlgo d : Algo axes_async_whiteboards) w
      (8 * w.n ^ 2 + 8) := by
  change ∀ b, b ≠ w.h → ∀ σ : ℕ → Fin (d + 1) × Bool, Fair σ →
    ∃ T, SolvedCover (net w.G) b (run (net w.G) b w.h (ignoranceRCoded w.n w.D) σ T) ∧
      movesBefore (net w.G) b w.h (ignoranceRCoded w.n w.D) σ T ≤ 8 * w.n ^ 2 + 8
  intro b hb σ hσ
  have hdeg : w.G.degree b < d + 1 := by
    have h1 : w.G.degree b ≤ Finset.univ.sup w.G.degree :=
      Finset.le_sup (f := w.G.degree) (Finset.mem_univ b)
    have h2 : Finset.univ.sup w.G.degree ≤ d := hw
    omega
  obtain ⟨T, hT, hm⟩ := ignoranceR_cost w.noLoops w.twoConnected (Ne.symm hb) hdeg σ hσ
  simp only [Fintype.card_fin] at hT hm
  refine ⟨T, (solvedCover_coded _ _ _ _ _ _).mpr hT, ?_⟩
  rw [movesBefore_coded]
  omega

end MobilityMatters.Survey.BlackHoleSearch.IgnoranceRCoded
