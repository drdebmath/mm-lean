module

public import MobilityMatters.Survey.BlackHoleSearch.TokensFTokDebtDefs

@[expose] public section

/-!
# Token matching `TokDebt` for `dobrevProtocolF`: frames vStart … vBack (hub #3381 split)

Source: Dobrev, Flocchini, Královič, Santoro, *Exploring an unknown dangerous graph using tokens*, TCS 472 (2013) 28–45: Alg. 4 (pp. 35–36). Contract approved on #3381 (11 Dec 2026). One frame of `step1F` on top of a
memory satisfying `LedgerPreC` in the world `b = nb h x` gives a result satisfying `LedgerRes`
against the start memory. The positional facts (`AgOK`, `FPre`, `KnowsSr`) are those of
`TokensFMovesInv`; the frame-by-frame `AgOK` preservation is `TokensFStepVerify`.

| source | Lean name | status |
|---|---|---|
| Alg. 4 (pp. 35–36) | `ledgerFC_verify` | PROVED |
| contract statement | `ledgerF_verify` | PROVED from `ledgerFC_verify` |
| `step1F` is `step1` on the Verify frames | `step1F_verify_eq` | PROVED |
| a Verify agent's primary storeroom is `P = nb h (1 - x)` | `verify_primP` | PROVED |

Proof: by the R-G stack grammar (`TokensInterpreterGoodIni.Good`, inside `AgOK`) the frames below
a Verify frame are `[exAfter, mainLoop]` (`[home, vH13, exAfter, mainLoop]` below `vOther`), so
every stack is concrete. A Verify agent knows a storeroom (`KnowsSr`), and `FlagsBad` makes it not
the world's `nb h x`, so its primary storeroom is `P`. `vSr` (Alg. 4 l. 3–10) is the centre put at
`P` (`SrAt`), the only frame raising `claimInd`. `vBack 0` (Alg. 4 l. 20) stands at `βnode 0 = P`
and claims, so the view clause of `LedgerPreC` gives a centre token there: the R4 branch (P empty)
does not occur, and the take at `P` empties the claim.
-/

namespace MobilityMatters.Survey.BlackHoleSearch.TokensProtocolFTokDebt
open MobilityMatters.Assemble.BlackHole
open MobilityMatters.Papers.BlackHoleModel hiding Protocol
open TokenPlaces TokensProtocolImplementation TokensProtocolFaithful TokensFMovesInv

/-- On the Verify frames `step1F` is the accepted `step1`. -/
theorem step1F_verify_eq (N Δ : ℕ) (v : NView) (m : Mem) (f : Fr) (hf : grpVerify f = true) :
    step1F N Δ v m f = step1 N Δ v m f := by
  cases f <;> first | rfl | (simp [grpVerify] at hf)

/-- An agent with a non-Initialize frame on its stack, in the world `x`, has `P = nb h (1 - x)`
as primary storeroom (`KnowsSr`, `FlagsBad`). -/
theorem verify_primP {x : ℕ} {m : Mem} (hx : x ≤ 1) (hfl : FlagsBad x m) (hks : KnowsSr m)
    (hne : ∃ f ∈ m.stk, iniFr f = false) : primP m = 1 - x := by
  obtain ⟨f, hf, hfi⟩ := hne
  have h1 := hfl.1
  unfold primP
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hx with rfl | rfl
  · simp at h1
    simp [h1]
  · simp at h1
    cases hs : m.sr1
    · exfalso
      have h2 := (hks hs h1).1 f hf
      rw [hfi] at h2
      exact Bool.false_ne_true h2
    · simp

/-- Frames vStart … vBack keep the ledger contract under `LedgerPreC` (Alg. 4 (pp. 35–36)). -/
theorem ledgerFC_verify (w : GraphInst) (b : Fin w.n) (N Δ : ℕ) (f : Fr) (hf : grpVerify f = true) :
    LedgerPresFC w b N Δ f := by
  intro x z e m rest v hpre _ hstk
  obtain ⟨hx, -, hok, hfl, -, -, -, -, hP⟩ := hpre
  obtain ⟨-, -, hg, hks, -, φ, -, hs, -⟩ := hok
  have hsr := hfl.1
  have hprim : primP m = 1 - x := verify_primP hx hfl hks
    ⟨f, by rw [hstk]; exact List.mem_cons_self .., by
      cases f <;> first | rfl | (simp [grpVerify] at hf)⟩
  rw [hstk] at hg hs
  rw [step1F_verify_eq N Δ v _ f hf]
  cases f <;> first | (exfalso; simp [grpVerify] at hf; done) | skip
  case vSr =>
    have hr : rest = [.exAfter, .mainLoop] := hg
    subst hr
    simp only [StkOK, FPre, SrAt] at hs
    obtain ⟨⟨-, hz, -⟩, -⟩ := hs
    rw [hprim] at hz
    subst hz
    simp only [step1]
    split_ifs <;>
      simp [LedgerRes, FlagsBad, claimInd, csTop, depFr, badFr, push, hsr, hstk]
  case vBack j =>
    have hr : rest = [.exAfter, .mainLoop] := hg
    subst hr
    have hc : claimInd m = 1 := by simp [claimInd, hstk, depFr]
    simp only [StkOK, FPre] at hs
    obtain ⟨⟨-, -, hzj⟩, -⟩ := hs
    simp only [step1]
    split_ifs with h0 ht
    · subst h0
      have hz : z = nb w w.h (1 - x) := by
        rw [hzj, ← hprim]
        simp [βnode, walkN, srL]
      have := hP hz hc
      omega
    all_goals simp [LedgerRes, FlagsBad, claimInd, csTop, depFr, badFr, push, hsr, hstk]
  case vOther =>
    have hr : rest = [.home, .vH13, .exAfter, .mainLoop] := hg
    subst hr
    simp only [step1]
    split_ifs <;>
      simp [LedgerRes, FlagsBad, claimInd, csTop, depFr, badFr, push, hsr, hstk]
  all_goals
    have hr : rest = [.exAfter, .mainLoop] := hg
    subst hr
    simp only [step1]
    (repeat' split) <;>
      simp [LedgerRes, FlagsBad, claimInd, csTop, depFr, badFr, push, hsr, hstk]

/-- The posted statement (contract #3381), from `ledgerFC_verify`. -/
theorem ledgerF_verify (w : GraphInst) (b : Fin w.n) (N Δ : ℕ) (f : Fr) (hf : grpVerify f = true) :
    LedgerPresF w b N Δ f :=
  ledgerPresF_of_C (ledgerFC_verify w b N Δ f hf)

end MobilityMatters.Survey.BlackHoleSearch.TokensProtocolFTokDebt
