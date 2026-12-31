module

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FinCases
public import Mathlib.Data.Fintype.Fin

@[expose] public section

/-!
# Injectivity of four distinct directions

| Source | Lean name | Status |
| --- | --- | --- |
| shared helper of the `HypercubeUPath3ClawStayQLeaf*` lassos ([Cicerone2025Gathering] §5.2 p.9) | `dir4_inj_aux` | PROVED |

Four pairwise distinct coordinates `a, b, e, f` of `Q_d`, listed as `![a, b, e, f]`, form an
injective map `Fin 4 → Fin d`.  Each file's `dir4 a b e f` is `![a, b, e, f]`.
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Dir4Inj

/-- **Four distinct directions are injective**: `![a, b, e, f]` is injective when
`a, b, e, f` are pairwise distinct. -/
theorem dir4_inj_aux {d : ℕ} {a b e f : Fin d} (hab : a ≠ b) (hea : e ≠ a) (heb : e ≠ b)
    (hfa : f ≠ a) (hfb : f ≠ b) (hfe : f ≠ e) : Function.Injective ![a, b, e, f] := by
  intro i j h
  fin_cases i <;> fin_cases j <;>
    first
    | rfl
    | exact absurd h hab | exact absurd h.symm hab
    | exact absurd h hea | exact absurd h.symm hea
    | exact absurd h heb | exact absurd h.symm heb
    | exact absurd h hfa | exact absurd h.symm hfa
    | exact absurd h hfb | exact absurd h.symm hfb
    | exact absurd h hfe | exact absurd h.symm hfe

end MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Dir4Inj
