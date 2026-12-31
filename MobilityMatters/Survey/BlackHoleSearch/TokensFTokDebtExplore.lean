module

public import MobilityMatters.Survey.BlackHoleSearch.TokensFTokDebtDefs

@[expose] public section

/-!
# Token matching `TokDebt` for `dobrevProtocolF`: frames exStart, exCand, exBeta, exAfter, bWait, bBack (hub #3381 split)

Source: Dobrev, Flocchini, Královič, Santoro, *Exploring an unknown dangerous graph using tokens*, TCS 472 (2013) 28–45: Alg. 3 (p. 34). Contract approved on #3381 (11 Dec 2026). One frame of `step1F` on top of a
memory satisfying `LedgerPreC` in the world `b = nb h x` gives a result satisfying `LedgerRes`
against the start memory. The positional facts (`AgOK`, `FPre`, `KnowsSr`) are those of
`TokensFMovesInv`; the frame-by-frame `AgOK` preservation is `TokensFStepExplore`.

Proof: `AgOK` carries the stack grammar `TokensInterpreterGoodIni.Good`, which fixes the frames
below each Explore frame (`mainLoop`, `exCand`, `cyc`, `bGo`). None of them is a Verify frame
after the `vSr` put, `grab1`, a bad frame or a cautious-step frame, so the start memory and every
result claim nothing (`claimInd = 0`), no result has `cs1`/`cs2` on top, and the storeroom flags
`sr1`, `sr2` are untouched by these frames (Alg. 3 only changes the map and the Explore registers).
The two moves (`bWait` waits, `bBack` goes) carry no token operation (`o = none`).

| source | Lean name | status |
|---|---|---|
| Alg. 3 (p. 34) | `ledgerFC_explore` | PROVED |
| contract statement | `ledgerF_explore` | PROVED from `ledgerFC_explore` |
-/

namespace MobilityMatters.Survey.BlackHoleSearch.TokensProtocolFTokDebt
open MobilityMatters.Assemble.BlackHole
open MobilityMatters.Papers.BlackHoleModel hiding Protocol
open TokenPlaces TokensProtocolImplementation TokensProtocolFaithful TokensFMovesInv

/-- Frames exStart, exCand, exBeta, exAfter, bWait, bBack keep the ledger contract under `LedgerPreC` (Alg. 3 (p. 34)). -/
theorem ledgerFC_explore (w : GraphInst) (b : Fin w.n) (N Δ : ℕ) (f : Fr) (hf : grpExplore f = true) :
    LedgerPresFC w b N Δ f := by
  intro x z e m rest v hp _ hs
  obtain ⟨_, _, hag, ⟨hsr, hbad⟩, _⟩ := hp
  have hg := good_of_agOK hag
  rw [hs] at hg
  cases f <;> simp only [grpExplore, Bool.false_eq_true] at hf <;>
    simp only [TokensInterpreterGoodIni.Good, TokensInterpreterGoodIni.Ctx] at hg
  · -- exStart
    subst hg
    simp only [step1F, step1]
    split <;>
      simp [LedgerRes, FlagsBad, claimInd, csTop, depFr, badFr, hs, push, hsr]
  · -- exCand
    subst hg
    simp only [step1F, step1]
    split <;>
      simp [LedgerRes, FlagsBad, claimInd, csTop, depFr, badFr, hs, push, addNode, hsr]
  · -- exBeta
    subst hg
    simp [step1F, step1, LedgerRes, FlagsBad, claimInd, csTop, depFr, badFr, hs, push, hsr]
  · -- bWait
    obtain ⟨j, n, j', lp, rfl⟩ := hg
    simp only [step1F, step1]
    split <;>
      simp [LedgerRes, FlagsBad, claimInd, csTop, depFr, badFr, hs, push, hsr]
  · -- bBack
    subst hg
    simp only [step1F, step1]
    split <;>
      simp [LedgerRes, FlagsBad, claimInd, csTop, depFr, badFr, hs, push, hsr]
  · -- exAfter
    subst hg
    simp only [step1F, step1]
    split <;>
      simp [LedgerRes, FlagsBad, claimInd, csTop, depFr, badFr, hs, push, addQuasi, hsr]

/-- The posted statement (contract #3381), from `ledgerFC_explore`. -/
theorem ledgerF_explore (w : GraphInst) (b : Fin w.n) (N Δ : ℕ) (f : Fr) (hf : grpExplore f = true) :
    LedgerPresF w b N Δ f :=
  ledgerPresF_of_C (ledgerFC_explore w b N Δ f hf)

end MobilityMatters.Survey.BlackHoleSearch.TokensProtocolFTokDebt
