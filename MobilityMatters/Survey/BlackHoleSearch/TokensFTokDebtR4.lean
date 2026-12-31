module

public import MobilityMatters.Survey.BlackHoleSearch.TokensFTokDebtDefs

@[expose] public section

/-!
# Token matching `TokDebt` for `dobrevProtocolF`: frames r4go, r4take, r4grab, r4wake, r4fin (hub #3381 split)

Source: Dobrev, Flocchini, Královič, Santoro, *Exploring an unknown dangerous graph using tokens*, TCS 472 (2013) 28–45: R4 (p. 35). Contract approved on #3381 (11 Dec 2026). One frame of `step1F` on top of a
memory satisfying `LedgerPreC` in the world `b = nb h x` gives a result satisfying `LedgerRes`
against the start memory. The positional facts (`AgOK`, `FPre`, `KnowsSr`) are those of
`TokensFMovesInv`; the frame-by-frame `AgOK` preservation is `TokensFStepR4`.

The R4 group is vacuous here: `FlagsBad x m` (part of `LedgerPreC`) says that no frame of the
stack satisfies `badFr`, and every R4 frame does, so no R4 frame can be the top frame.

| source | Lean name | status |
|---|---|---|
| R4 (p. 35) | `ledgerFC_r4` | PROVED (vacuous: `FlagsBad` excludes every R4 frame) |
| contract statement | `ledgerF_r4` | PROVED from `ledgerFC_r4` |
-/

namespace MobilityMatters.Survey.BlackHoleSearch.TokensProtocolFTokDebt
open MobilityMatters.Assemble.BlackHole
open MobilityMatters.Papers.BlackHoleModel hiding Protocol
open TokenPlaces TokensProtocolImplementation TokensProtocolFaithful TokensFMovesInv

/-- Every frame of the R4 group is a bad frame. -/
theorem badFr_of_grpR4 (f : Fr) (hf : grpR4 f = true) : badFr f = true := by
  cases f <;> simp_all [grpR4, badFr]

/-- Frames r4go, r4take, r4grab, r4wake, r4fin keep the ledger contract under `LedgerPreC` (R4 (p. 35)). -/
theorem ledgerFC_r4 (w : GraphInst) (b : Fin w.n) (N Δ : ℕ) (f : Fr) (hf : grpR4 f = true) :
    LedgerPresFC w b N Δ f := by
  intro x z e m rest v hp _ hs
  exfalso
  have hb : badFr f = false := hp.2.2.2.1.2 f (by rw [hs]; exact List.mem_cons_self ..)
  rw [badFr_of_grpR4 f hf] at hb
  exact Bool.noConfusion hb

/-- The posted statement (contract #3381), from `ledgerFC_r4`. -/
theorem ledgerF_r4 (w : GraphInst) (b : Fin w.n) (N Δ : ℕ) (f : Fr) (hf : grpR4 f = true) :
    LedgerPresF w b N Δ f :=
  ledgerPresF_of_C (ledgerFC_r4 w b N Δ f hf)

end MobilityMatters.Survey.BlackHoleSearch.TokensProtocolFTokDebt
