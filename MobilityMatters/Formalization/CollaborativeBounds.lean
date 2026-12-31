module

public import MobilityMatters.Formalization.TeamFromInstance.Programs

@[expose] public section

/-! The measures and proposition shapes used only by collaborative exploration.
The concrete graph-agent interpretation is supplied separately, avoiding defaults that
would silently turn an absent traversal bound or offline optimum into zero. -/
namespace MobilityMatters.Formalization.CollaborativeBounds

structure Measures (M : Model) where
  depth : M.World → ℕ
  maxDegree : M.World → ℕ
  movesAtMost : M.Algo → M.World → ℕ → Prop
  offlineTime : M.World → Option ℕ

def RoundUpper (M : Model) (f : M.World → ℕ) : Prop :=
  ∃ a : M.Algo, (∃ w, M.admits a w) ∧ ∃ C : ℕ,
    ∀ w, M.admits a w → M.Solves a w ∧ M.timeBounded a w ∧
      M.time a w ≤ C * f w + C

/-- The linear leading term keeps the factor two from the source bound. -/
def RoundOverhead (M : Model) (base overhead : M.World → ℕ) : Prop :=
  ∃ a : M.Algo, (∃ w, M.admits a w) ∧ ∃ C : ℕ,
    ∀ w, M.admits a w → M.Solves a w ∧ M.timeBounded a w ∧
      M.time a w ≤ 2 * base w + C * overhead w + C

def MoveUpper (M : Model) (m : Measures M) (f : M.World → ℕ) : Prop :=
  ∃ a : M.Algo, (∃ w, M.admits a w) ∧ ∃ C : ℕ,
    ∀ w, M.admits a w → M.Solves a w ∧ m.movesAtMost a w (C * f w + C)

/-- Bounds with the survey's leading `2n` term retain that coefficient. -/
def MoveOverhead (M : Model) (m : Measures M) (f : M.World → ℕ) : Prop :=
  ∃ a : M.Algo, (∃ w, M.admits a w) ∧ ∃ C : ℕ,
    ∀ w, M.admits a w → M.Solves a w ∧
      m.movesAtMost a w (2 * M.size w + C * f w + C)

def CompetitiveUpper (M : Model) (m : Measures M) : Prop :=
  ∃ a : M.Algo, (∃ w, M.admits a w) ∧ ∃ C : ℕ,
    ∀ w, M.admits a w → M.Solves a w ∧ M.timeBounded a w ∧
      ∃ opt, m.offlineTime w = some opt ∧ M.time a w ≤ C * M.teamAt a w * opt

/-- Unbounded running time meets a lower bound; the offline optimum must be positive,
so instances explored at time zero cannot witness an arbitrarily large ratio. -/
def CompetitiveLower (M : Model) (m : Measures M) : Prop :=
  ∀ a : M.Algo, (∀ w, M.admits a w → M.Solves a w) →
    ∃ C : ℕ, 0 < C ∧ ∀ N : ℕ, ∃ w opt, M.admits a w ∧
      N ≤ M.teamAt a w ∧ m.offlineTime w = some opt ∧ 0 < opt ∧
      (¬ M.timeBounded a w ∨ M.teamAt a w * opt ≤ C * M.time a w)

def MoveRegretLower (M : Model) (m : Measures M) : Prop :=
  ∀ a : M.Algo, (∀ w, M.admits a w → M.Solves a w) →
    ∃ C : ℕ, 0 < C ∧ ∀ N : ℕ, ∃ w, M.admits a w ∧ N ≤ M.teamAt a w ∧
      ∀ b, m.movesAtMost a w b →
        Nat.log2 (M.teamAt a w) ^ 2 * (M.size w + M.teamAt a w * m.depth w) ≤ C * b + C

/-- Lower bound under the paper's sublogarithmic per-agent memory hypothesis. -/
def SmallMemory (M : Model) (a : M.Algo) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ ∃ C : ℝ, 0 ≤ C ∧
    ∀ w, M.admits a w → (M.bits a w : ℝ) ≤
      C * ((Nat.log2 (M.size w) + 1 : ℕ) : ℝ) ^ ((1 : ℝ) - ε) + C

def AgentLower (M : Model) : Prop :=
  ∀ a : M.Algo, SmallMemory M a →
    ∃ C : ℕ, 0 < C ∧ ∀ N : ℕ, ∃ w, M.admits a w ∧
      N ≤ Nat.log2 (Nat.log2 (M.size w)) ∧
      C * M.teamAt a w ≤ Nat.log2 (Nat.log2 (M.size w)) ∧ ¬ M.Solves a w

/-- A uniform rule works with a sufficient logarithmic-logarithmic input team;
its memory and polynomial-time constants are uniform across instances. -/
def AgentUpper (M : Model) : Prop :=
  ∃ a : M.Algo, ∃ C B p : ℕ,
    (∀ n, 0 < n → ∃ w, M.admits a w ∧ M.size w = n ∧
      M.teamAt a w = max 1 (C * (Nat.log2 (Nat.log2 n) + 1))) ∧
    ∀ w, M.admits a w →
      C * (Nat.log2 (Nat.log2 (M.size w)) + 1) ≤ M.teamAt a w →
      M.Solves a w ∧ M.bits a w ≤ B ∧ M.timeBounded a w ∧ M.time a w ≤ M.size w ^ p + p

/-- The measures of the model restricted to a class of programs (`Model.onPrograms`). -/
def Measures.onPrograms {M : Model} (m : Measures M) (P : M.Algo → Prop) :
    Measures (M.onPrograms P) where
  depth := m.depth
  maxDegree := m.maxDegree
  movesAtMost alg w b := m.movesAtMost alg.1 w b
  offlineTime := m.offlineTime

/-- **The unrestricted competitive lower bound implies the restricted one.** -/
theorem CompetitiveLower.onPrograms {M : Model} {m : Measures M} (h : CompetitiveLower M m)
    (P : M.Algo → Prop) : CompetitiveLower (M.onPrograms P) (m.onPrograms P) :=
  fun alg hs => h alg.1 hs

end MobilityMatters.Formalization.CollaborativeBounds
