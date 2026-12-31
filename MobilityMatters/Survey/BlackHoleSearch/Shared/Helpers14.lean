module

public import MobilityMatters.Survey.BlackHoleSearch.TokensFMovesInv

@[expose] public section

/-!
# Shared helpers of the `TokensFStep*` files (frames of `dobrevProtocolF` keep the invariant)

One copy of the facts that the seven files `TokensFStepMain`, `TokensFStepIni`,
`TokensFStepExplore`, `TokensFStepBeta`, `TokensFStepVerify`, `TokensFStepGrab` and `TokensFStepR4`
use to show that a frame keeps the invariant `TokensFMovesInv.AgOK` (Dobrev, Flocchini, Královič,
Santoro, TCS 472 (2013), Lemma 9's proof, p. 40). They are helpers, not survey rows. Open the
namespace `TokensFStep` to use them.

`TokensFStepVerify` has its own, coarser relation `TokensFStepVerify.Same` (it also ignores the
counters `pos`, `neg` of the Explore registers), so its `stkOK_same` is a different statement.

| source | Lean name | status |
|---|---|---|
| ports as numbers: the link and the entry port of a valid port | `nb_eq`, `rv_eq` | PROVED (helper) |
| R1: the entry port after a move leads back | `entryOK_step` | PROVED (helper) |
| the typing reads only `map`, `abort`, `ex`, `sr1`, `sr2` | `Same`, `swalk_same`, `fpre_same`, `fexit_same`, `stkOK_same` | PROVED (helper) |
| the invariant from its parts, and at the arrival of a move | `agOK_mk`, `arriveE_move`, `agOKB_move` | PROVED (helper) |
-/

namespace MobilityMatters.Survey.BlackHoleSearch.TokensFStep
open MobilityMatters.Assemble.BlackHole
open MobilityMatters.Papers.BlackHoleModel hiding Protocol
open TokenPlaces TokensProtocolImplementation TokensProtocolFaithful TokensFMovesInv

/-! ## Ports and links -/

/-- For a valid port `p < degree z`, `nb w z p` is the graph's neighbour through the port
`⟨p, _⟩ : Fin w.D` (the guard `p < D` of `nb` holds by `degree_le`). -/
theorem nb_eq {w : GraphInst} {z : Fin w.n} {p : ℕ} (hp : p < w.G.degree z) :
    nb w z p = w.G.nbr z ⟨p, lt_of_lt_of_le hp (w.G.degree_le z)⟩ := by
  simp [nb, lt_of_lt_of_le hp (w.G.degree_le z)]

/-- For a valid port `p < degree z`, `rv w z p` is the entry port `w.G.rev z ⟨p, _⟩` at the far
end of the link. -/
theorem rv_eq {w : GraphInst} {z : Fin w.n} {p : ℕ} (hp : p < w.G.degree z) :
    rv w z p = (w.G.rev z ⟨p, lt_of_lt_of_le hp (w.G.degree_le z)⟩).val := by
  simp [rv, lt_of_lt_of_le hp (w.G.degree_le z)]

/-- After a move from `z ≠ b` through a valid port, the entry port at the arrival node is valid
and leads back to `z`, a node other than Bh. -/
theorem entryOK_step {w : GraphInst} {b z : Fin w.n} {p : ℕ} (hp : p < w.G.degree z)
    (hz : z ≠ b) : EntryOK w b (nb w z p) (some (rv w z p)) := by
  intro e' he
  cases he
  have hD := lt_of_lt_of_le hp (w.G.degree_le z)
  have hv := w.G.rev_valid z ⟨p, hD⟩ hp
  rw [nb_eq hp, rv_eq hp]
  refine ⟨hv, ?_⟩
  rw [nb_eq hv]
  simpa [w.G.rev_spec z ⟨p, hD⟩ hp] using hz

/-! ## Memories that agree on what the stack typing reads -/

/-- `SWalk` reads the memory only through the storeroom flags `sr1`, `sr2` (in `SafeStep`): two
memories that agree on them have the same safe walks from every node. -/
theorem swalk_same {w : GraphInst} {b : Fin w.n} {m1 m2 : Mem} (h1 : m1.sr1 = m2.sr1)
    (h2 : m1.sr2 = m2.sr2) : ∀ (z : Fin w.n) (ps : List ℕ), SWalk w b m1 z ps ↔ SWalk w b m2 z ps
  | _, [] => Iff.rfl
  | z, p :: ps => by
    simp only [SWalk, SafeStep, h1, h2, swalk_same h1 h2 (nb w z p) ps]

/-- Two memories agree on the fields read by `FPre`, `FExit`, `StkOK`: `map`, `abort`, `ex`,
`sr1`, `sr2` (not `stk`, `trace`, `pending`, `flag`, `dang1`). -/
def Same (m1 m2 : Mem) : Prop :=
  m1.map = m2.map ∧ m1.abort = m2.abort ∧ m1.ex = m2.ex ∧ m1.sr1 = m2.sr1 ∧ m1.sr2 = m2.sr2

/-- `FPre` of every frame, at every location, is the same under two `Same` memories. -/
theorem fpre_same {w : GraphInst} {b : Fin w.n} {m1 m2 : Mem} (h : Same m1 m2)
    (φ : ℕ → Fin w.n) (l : Loc w) (f : Fr) : FPre w b m1 φ l f ↔ FPre w b m2 φ l f := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  rcases m1 with ⟨_, _, _, _, _, _, _, _, _, _⟩
  rcases m2 with ⟨_, _, _, _, _, _, _, _, _, _⟩
  dsimp only at h1 h2 h3 h4 h5
  subst h1 h2 h3 h4 h5
  cases f
  case scan x here prog => cases here <;> exact Iff.rfl
  all_goals first
    | exact Iff.rfl
    | (simp only [FPre]; exact swalk_same (by rfl) (by rfl) _ _)

/-- `FExit` of every frame is the same under two `Same` memories (it reads only `ex`, the β of a
`cyc` frame). -/
theorem fexit_same {w : GraphInst} {m1 m2 : Mem} (h : Same m1 m2) (l l' : Loc w) (f : Fr) :
    FExit w m1 l l' f ↔ FExit w m2 l l' f := by
  obtain ⟨-, -, h3, -, -⟩ := h
  cases f <;> simp [FExit, h3]

/-- The stack typing `StkOK` of any stack, from any location, is the same under two `Same`
memories. Used to carry the typing of the frames below the running frame when that frame changes
only fields such as `stk`, `trace`, `pending`. -/
theorem stkOK_same {w : GraphInst} {b : Fin w.n} {m1 m2 : Mem} (h : Same m1 m2)
    (φ : ℕ → Fin w.n) (s : List Fr) :
    ∀ l : Loc w, StkOK w b m1 φ l s ↔ StkOK w b m2 φ l s := by
  induction s with
  | nil => intro l; exact Iff.rfl
  | cons f s ih => intro l; simp only [StkOK, fpre_same h, fexit_same h, ih]

/-! ## Building the invariant -/

/-- Assembles `AgOK w b z e M` from its parts when a storeroom is known (`sr1` or `sr2`, so
`KnowsSr` holds vacuously) and `abort = false` (so `AbortCtx` holds vacuously). -/
theorem agOK_mk {w : GraphInst} {b z : Fin w.n} {e : Option ℕ} {M : Mem} (hz : z ≠ b)
    (he : EntryOK w b z e) (hg : TokensInterpreterGoodIni.Good M.stk)
    (hsr : M.sr1 = true ∨ M.sr2 = true) (hab : M.abort = false) (φ : ℕ → Fin w.n)
    (ht : TreeSound w b M.map φ) (hs : StkOK w b M φ ⟨z, e, M.trace⟩ M.stk)
    (htc : TopCtx w M φ ⟨z, e, M.trace⟩ M.stk) : AgOK w b z e M := by
  refine ⟨hz, he, hg, ?_, ?_, φ, ht, hs, htc⟩
  · intro h1 h2
    rcases hsr with h | h <;> simp_all
  · intro h
    simp_all

/-- Arrival after a move through port `p`, entered by `r`: `arriveE` clears `pending` and updates
the trace by `arriveTr M.trace p r`; every other field of `M` is kept. -/
theorem arriveE_move (r p : ℕ) (M : Mem) :
    arriveE (some r) { M with pending := some p } =
      { M with pending := none, trace := arriveTr M.trace p r } := by
  rcases M with ⟨map, trace, pending, sr1, sr2, dang1, flag, abort, ex, stk⟩
  cases trace <;> rfl

/-- A move from `z ≠ b` through a valid port to a node other than Bh keeps the invariant at the
arrival (the arrival clause of `ResOK` for `.act _ (.go p)`). -/
theorem agOKB_move {w : GraphInst} {b z : Fin w.n} {e : Option ℕ} {M : Mem} {p : ℕ}
    (hp : p < w.G.degree z) (hz : z ≠ b) (hnb : nb w z p ≠ b)
    (hg : TokensInterpreterGoodIni.Good M.stk) (hsr : M.sr1 = true ∨ M.sr2 = true)
    (hab : M.abort = false) (φ : ℕ → Fin w.n) (ht : TreeSound w b M.map φ)
    (hs : StkOK w b M φ (stepL w ⟨z, e, M.trace⟩ p) M.stk)
    (htc : TopCtx w M φ (stepL w ⟨z, e, M.trace⟩ p) M.stk) :
    AgOKB w b (nb w z p) (some (rv w z p))
      (arriveE (some (rv w z p)) { M with pending := some p }) := by
  rw [arriveE_move]
  refine ⟨agOK_mk hnb (entryOK_step hp hz) hg hsr hab φ ht ?_ ?_, hab⟩
  · exact (stkOK_same (m1 := { M with pending := none, trace := arriveTr M.trace p (rv w z p) })
      (m2 := M) ⟨rfl, rfl, rfl, rfl, rfl⟩ φ M.stk _).2 hs
  · rcases hst : M.stk with _ | ⟨f, r⟩
    · rw [hst] at hg; exact hg.elim
    · rw [hst] at htc
      exact htc

end MobilityMatters.Survey.BlackHoleSearch.TokensFStep
