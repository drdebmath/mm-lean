module

public import MobilityMatters.Survey.BlackHoleSearch.TokensFMovesInv
public import MobilityMatters.Survey.BlackHoleSearch.TokensFStepIni
public import MobilityMatters.Survey.BlackHoleSearch.TokensFStepExplore
public import MobilityMatters.Survey.BlackHoleSearch.TokensFStepVerify

@[expose] public section

/-!
# `dobrevProtocolF`, Lemma 9 invariant: frame preservation re-checked under `DegOK` (hub #3361 split)

Source: Dobrev, Flocchini, Královič, Santoro, TCS 472 (2013): Alg. 2 (p. 33), Alg. 3 (pp. 34–35, l. 1–3
and l. 14 degree check), Alg. 4 (p. 36), R1 (p. 32), Lemma 9's proof (p. 40). The invariant
`TokensFMovesInv.AgOK` was strengthened on 11 Dec (coordinator ruling on #3372): `ExReg` keeps
`deg x = dv` for candidates, `BetaOK` keeps `deg w = dv` and `nodes = mkNodes map u w`,
`FPre exBeta` keeps `deg w = dv`, `FPre bGo j`/`bChk j` carry `DegOK w m j`. The Initialize,
Explore set-up and Verify frame groups keep the strengthened invariant.

The proof is by cases on the group, from the repaired group lemmas
`TokensFStepIni.stepPresF_ini`, `TokensFStepExplore.stepPresF_explore` and
`TokensFStepVerify.stepPresF_verify` (statements unchanged; their proofs were repaired for the
strengthened invariant in #3379, proofs only).

| source | Lean name | status |
|---|---|---|
| Alg. 2, Alg. 3 l. 1–3, Alg. 4 under `DegOK` | `stepPresF_ini_explore_verify` | PROVED |
-/

namespace MobilityMatters.Survey.BlackHoleSearch.TokensFStepDegOK
open MobilityMatters.Assemble.BlackHole
open MobilityMatters.Papers.BlackHoleModel hiding Protocol
open TokenPlaces TokensProtocolImplementation TokensProtocolFaithful TokensFMovesInv

/-- The Initialize, Explore set-up and Verify frames keep the strengthened invariant. -/
theorem stepPresF_ini_explore_verify (w : GraphInst) (b : Fin w.n) (hb : b ≠ w.h) (N Δ : ℕ)
    (f : Fr) (hf : grpIni f = true ∨ grpExplore f = true ∨ grpVerify f = true) :
    StepPresF w b N Δ f := by
  rcases hf with h | h | h
  · exact TokensFStepIni.stepPresF_ini w b hb N Δ f h
  · exact TokensFStepExplore.stepPresF_explore w b hb N Δ f h
  · exact TokensFStepVerify.stepPresF_verify w b hb N Δ f h

end MobilityMatters.Survey.BlackHoleSearch.TokensFStepDegOK
