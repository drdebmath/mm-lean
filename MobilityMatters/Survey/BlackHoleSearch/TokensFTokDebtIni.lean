module

public import MobilityMatters.Survey.BlackHoleSearch.TokensFTokDebtDefs
public import MobilityMatters.Survey.BlackHoleSearch.TokensFStepIni

@[expose] public section

/-!
# Token matching `TokDebt` for `dobrevProtocolF`: frames ini0, ini1, cs0–cs3 (hub #3381 split)

Source: Dobrev, Flocchini, Královič, Santoro, *Exploring an unknown dangerous graph using tokens*, TCS 472 (2013) 28–45: Alg. 2 and R1 (pp. 32–33). Contract approved on #3381 (11 Dec 2026). One frame of `step1F` on top of a
memory satisfying `LedgerPreC` in the world `b = nb h x` gives a result satisfying `LedgerRes`
against the start memory. The positional facts (`AgOK`, `FPre`, `KnowsSr`) are those of
`TokensFMovesInv`; the frame-by-frame `AgOK` preservation is `TokensFStepIni`.

| source | Lean name | status |
|---|---|---|
| Alg. 2 and R1 (pp. 32–33) | `ledgerFC_ini` | PROVED |
| contract statement | `ledgerF_ini` | PROVED from `ledgerFC_ini` |
| a valid port leads to one neighbour (simple graph) | `ini_nb_inj` | PROVED |
| Alg. 2 l. 4–5: Initialize marks only the storeroom it returned from, so not Bh | `ini_cs2_port` | PROVED |

Proof: by the R-G stack grammar (`TokensInterpreterGoodIni.Good`, inside `AgOK`) the frames below
`ini0`/`ini1` are none and those below `cs0`–`cs3` are `[ini1 _]`, `[exStart _ _, mainLoop]` or
`[bChk _, mainLoop]`; so every stack met is concrete, no frame is a Verify or `grab1` frame
(`claimInd = 0` throughout) and no frame is of a bad kind. The only flag write is `cs2 l true`
(Alg. 2: the storeroom found safe): the typing of its exit into `ini1 x'` (`FPre`, entry port
`rv h x'`) puts the agent at H with `l = x' ≤ 1`, and `nb h l ≠ b = nb h x` gives `l ≠ x`, so the
flag of the world's storeroom stays `false`.
-/

namespace MobilityMatters.Survey.BlackHoleSearch.TokensProtocolFTokDebt
open MobilityMatters.Assemble.BlackHole
open MobilityMatters.Papers.BlackHoleModel hiding Protocol
open TokenPlaces TokensProtocolImplementation TokensProtocolFaithful TokensFMovesInv

/-- Two valid ports of a node lead to different neighbours (simple graph). -/
theorem ini_nb_inj {w : GraphInst} {z : Fin w.n} {p q : ℕ} (hp : p < w.G.degree z)
    (hq : q < w.G.degree z) (h : nb w z p = nb w z q) : p = q := by
  rw [TokensFStepIni.nb_of_lt hp, TokensFStepIni.nb_of_lt hq] at h
  by_contra hne
  exact w.G.nbr_inj z ⟨p, TokensFStepIni.lt_D hp⟩ ⟨q, TokensFStepIni.lt_D hq⟩ hp hq
    (fun h' => hne (Fin.ext_iff.1 h')) h

/-- `cs2 l true` above `ini1 x'` (Alg. 2): the agent stands at H and `l = x' ≤ 1`. -/
theorem ini_cs2_port {w : GraphInst} {b z : Fin w.n} {e : Option ℕ} {m : Mem}
    {φ : ℕ → Fin w.n} {l x' : ℕ} (hab : m.abort = false)
    (hs : StkOK w b m φ ⟨z, e, m.trace⟩ [.cs2 l true, .ini1 x']) :
    z = w.h ∧ l = x' ∧ x' ≤ 1 ∧ nb w w.h l ≠ b := by
  simp only [StkOK] at hs
  obtain ⟨hpre, hex⟩ := hs
  simp only [FPre] at hpre
  have h2 := hex ⟨nb w z l, some (rv w z l), []⟩ ⟨rfl, rfl⟩
  simp only [FPre] at h2
  obtain ⟨⟨hx1, -, hab0⟩, -⟩ := h2
  obtain ⟨ha1, ha2⟩ := hab0 hab
  have ha1' : nb w z l = nb w w.h x' := ha1
  have he2 : rv w z l = rv w w.h x' := Option.some.inj ha2
  have hxd : x' < w.G.degree w.h := by have := two_le_degree_home w; omega
  have hzh : z = w.h :=
    calc z = nb w (nb w z l) (rv w z l) := (TokensFStepIni.nb_nb_rv hpre.1).symm
      _ = nb w (nb w w.h x') (rv w w.h x') := by rw [ha1', he2]
      _ = w.h := TokensFStepIni.nb_nb_rv hxd
  subst hzh
  exact ⟨rfl, ini_nb_inj hpre.1 hxd ha1', hx1, hpre.2⟩

/-- Frames ini0, ini1, cs0–cs3 keep the ledger contract under `LedgerPreC` (Alg. 2 and R1 (pp. 32–33)). -/
theorem ledgerFC_ini (w : GraphInst) (b : Fin w.n) (N Δ : ℕ) (f : Fr) (hf : grpIni f = true) :
    LedgerPresFC w b N Δ f := by
  intro x z e m rest v hpre _ hstk
  obtain ⟨hx, hxb, hok, hfl, -⟩ := hpre
  obtain ⟨-, -, hg, -, ha, φ, -, hs, -⟩ := hok
  have hsr := hfl.1
  rw [hstk] at hg hs
  rw [TokensFStepIni.step1F_ini N Δ v _ f hf]
  cases f <;> first | (exfalso; simp [grpIni] at hf; done) | skip
  case ini0 =>
    have hr : rest = [] := hg
    subst hr
    by_cases hmp : m.map.isEmpty = true <;>
    · simp only [step1, hmp]
      split_ifs <;>
        simp [LedgerRes, FlagsBad, claimInd, csTop, depFr, badFr, push, hsr, hstk]
  case ini1 x' =>
    have hr : rest = [] := hg
    subst hr
    simp only [step1]
    split_ifs <;>
      simp [LedgerRes, FlagsBad, claimInd, csTop, depFr, badFr, push, hsr, hstk]
  case cs0 l ini =>
    have hg' : TokensInterpreterGoodIni.IsCi ini rest := hg
    simp only [step1]
    rcases hg' with ⟨-, x', rfl⟩ | ⟨-, ⟨u, l1, rfl⟩ | ⟨j, rfl⟩⟩ <;>
      split_ifs <;>
        simp [LedgerRes, FlagsBad, claimInd, csTop, depFr, badFr, push, hsr, hstk]
  case cs1 l ini =>
    have hg' : TokensInterpreterGoodIni.IsCi ini rest := hg
    simp only [step1]
    rcases hg' with ⟨-, x', rfl⟩ | ⟨-, ⟨u, l1, rfl⟩ | ⟨j, rfl⟩⟩ <;>
      simp [LedgerRes, FlagsBad, claimInd, csTop, depFr, badFr, push, hsr, hstk]
  case cs2 l ini =>
    have hg' : TokensInterpreterGoodIni.IsCi ini rest := hg
    have hab := TokensFStepIni.abort_false ha hstk rfl
    simp only [step1]
    rcases hg' with ⟨rfl, x', rfl⟩ | ⟨rfl, ⟨u, l1, rfl⟩ | ⟨j, rfl⟩⟩
    · obtain ⟨-, hl, hx1, hnb⟩ := ini_cs2_port hab hs
      subst hl
      have hlx : l ≠ x := fun h => hnb (by rw [h, hxb])
      have hc : (l = 0 ∧ x = 1) ∨ (l = 1 ∧ x = 0) := by omega
      rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        simp [LedgerRes, FlagsBad, claimInd, depFr, badFr, push] at hsr ⊢ <;>
        exact hsr
    all_goals simp [LedgerRes, FlagsBad, claimInd, depFr, badFr, push, hsr]
  case cs3 l =>
    have hg' : TokensInterpreterGoodIni.IsC rest := hg
    simp only [step1]
    rcases hg' with ⟨x', rfl⟩ | ⟨u, l1, rfl⟩ | ⟨j, rfl⟩ <;>
      simp [LedgerRes, FlagsBad, claimInd, csTop, depFr, badFr, hsr, hstk]

/-- The posted statement (contract #3381), from `ledgerFC_ini`. -/
theorem ledgerF_ini (w : GraphInst) (b : Fin w.n) (N Δ : ℕ) (f : Fr) (hf : grpIni f = true) :
    LedgerPresF w b N Δ f :=
  ledgerPresF_of_C (ledgerFC_ini w b N Δ f hf)

end MobilityMatters.Survey.BlackHoleSearch.TokensProtocolFTokDebt
