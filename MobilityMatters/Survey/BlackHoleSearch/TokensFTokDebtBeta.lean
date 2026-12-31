module

public import MobilityMatters.Survey.BlackHoleSearch.TokensFTokDebtDefs

@[expose] public section

/-!
# Token matching `TokDebt` for `dobrevProtocolF`: frames bGo, bChk, cyc (hub #3381 split)

Source: Dobrev, Flocchini, Královič, Santoro, *Exploring an unknown dangerous graph using tokens*, TCS 472 (2013) 28–45: Alg. 3 l. 3–15 (p. 34). Contract approved on #3381 (11 Dec 2026). One frame of `step1F` on top of a
memory satisfying `LedgerPreC` in the world `b = nb h x` gives a result satisfying `LedgerRes`
against the start memory. The positional facts (`AgOK`, `FPre`, `KnowsSr`) are those of
`TokensFMovesInv`; the frame-by-frame `AgOK` preservation is `TokensFStepBeta`.

Proof. The three frames never touch `sr1`/`sr2`, never put or take a token (their only token
moves are the `cs0` pushed by `bGo`, handled by the Ini group), and push only frames that are
neither bad (`badFr`) nor Verify-after-put (`depFr`) and are not `grab1`, `cs1`, `cs2`. The
stack grammar `TokensInterpreterGoodIni.Good` carried by `AgOK` fixes the frames below:
`[mainLoop]` below `bGo`/`bChk`, and `bGo …`/`bWait …` below `cyc`. So a popped `cyc` uncovers
neither `grab1` nor a cautious-step frame, no claim is created and no cautious-step top appears.

| source | Lean name | status |
|---|---|---|
| Alg. 3 l. 3–15 (p. 34) | `ledgerFC_beta` | PROVED |
| contract statement | `ledgerF_beta` | PROVED from `ledgerFC_beta` |
| result-shape helpers | `popOKTB`, `popOKTB_head`, `csTop_of_popOKTB`, `flagsBad_of_pushB`, `claimInd_le_of_pushB`, `ledgerRes_ctl_pushB`, `ledgerRes_actNone_pushB` | PROVED |
-/

namespace MobilityMatters.Survey.BlackHoleSearch.TokensProtocolFTokDebt
open MobilityMatters.Assemble.BlackHole
open MobilityMatters.Papers.BlackHoleModel hiding Protocol
open TokenPlaces TokensProtocolImplementation TokensProtocolFaithful TokensFMovesInv

/-- The top frame is neither `grab1` nor a cautious-step frame `cs1`/`cs2`. -/
def popOKTB : List Fr → Bool
  | .grab1 :: _ => false
  | .cs1 _ _ :: _ => false
  | .cs2 _ _ :: _ => false
  | _ => true

/-- A permitted stack top is not `grab1`: `popOKTB r = true` rules out `r.head? = some Fr.grab1`
(the contrapositive of the `grab1` case of `popOKTB`).

Role: `claimInd` is `1` as soon as the top frame is `grab1`, so this is what lets
`claimInd_le_of_pushB` remove that disjunct and keep the claim index from increasing across a push
of permitted frames. -/
theorem popOKTB_head {r : List Fr} (h : popOKTB r = true) : r.head? ≠ some Fr.grab1 := by
  intro h'
  cases r with
  | nil => simp at h'
  | cons g t =>
    simp only [List.head?_cons, Option.some.injEq] at h'
    subst h'
    simp [popOKTB] at h

/-- A permitted stack top is not mid cautious step: `popOKTB M.stk = true` gives `csTop M = false`.
`csTop` reads only the top frame and is `true` only for `cs1`/`cs2`, both of which `popOKTB`
rejects, so the match in `csTop` falls in its `_` branch.

Role: discharges the `csTop m' = false` component of `LedgerRes` for `.ctl` results in
`ledgerRes_ctl_pushB`, and both `csTop` components in `ledgerRes_actNone_pushB` (result stack `M`
and start stack `m`). -/
theorem csTop_of_popOKTB (M : Mem) (h : popOKTB M.stk = true) : csTop M = false := by
  unfold csTop
  split <;> simp_all [popOKTB]

/-- `FlagsBad` survives a push of permitted frames. `M` is reached from `m` by replacing the old
top frame `f` (tail `rest`, `hs`) with a block `fs` in front of that same tail (`hst`), leaving the
storeroom flags unchanged (`h1`, `h2`), and the new frames `fs` contain no bad frame
(`hb : fs.any badFr = false`).

Then `FlagsBad x M` holds: its storeroom component is `hfl`'s after `h1`/`h2`, and a frame of
`M.stk` is either a frame of `fs` (not bad by `hb`) or a frame of the old tail `rest`, which was on
`m.stk` and so not bad by `hfl`. The popped frame `f` itself is not used, since it leaves the stack.

Role: the `FlagsBad` component of `LedgerRes` for a pushed stack, used by `ledgerRes_ctl_pushB` and
`ledgerRes_actNone_pushB`. -/
theorem flagsBad_of_pushB {x : ℕ} {m M : Mem} {f : Fr} {rest fs : List Fr}
    (hs : m.stk = f :: rest) (hfl : FlagsBad x m) (h1 : M.sr1 = m.sr1) (h2 : M.sr2 = m.sr2)
    (hst : M.stk = fs ++ rest) (hb : fs.any badFr = false) : FlagsBad x M := by
  refine ⟨by rw [h1, h2]; exact hfl.1, fun g hg => ?_⟩
  rw [hst] at hg
  rcases List.mem_append.1 hg with hg | hg
  · simpa using List.any_eq_false.1 hb g hg
  · exact hfl.2 g (by rw [hs]; exact List.mem_cons_of_mem _ hg)

/-- The claim index does not increase over a push of permitted frames. The stack relation is that of
`flagsBad_of_pushB` (`hs`, `hst`); additionally the block `fs` carries no Verify-after-put frame
(`hd : fs.any depFr = false`) and the resulting stack is permitted
(`hp : popOKTB (fs ++ rest) = true`).

If `claimInd M = 1`, then either a `depFr` frame occurs in `fs ++ rest` — by `hd` it lies in the old
tail `rest`, hence also on `m.stk` — or the new top is `grab1`, which `popOKTB_head` excludes; in
both cases `claimInd m = 1`.

Role: the `claimInd` component of `LedgerRes` for `.ctl` and `.act none` results, used by
`ledgerRes_ctl_pushB` and `ledgerRes_actNone_pushB`. -/
theorem claimInd_le_of_pushB {m M : Mem} {f : Fr} {rest fs : List Fr} (hs : m.stk = f :: rest)
    (hst : M.stk = fs ++ rest) (hd : fs.any depFr = false) (hp : popOKTB (fs ++ rest) = true) :
    claimInd M ≤ claimInd m := by
  have hh := popOKTB_head hp
  unfold claimInd
  rw [hs, hst]
  split_ifs with h1 h2 <;> try omega
  exfalso
  rcases h1 with h1 | h1
  · apply h2
    left
    simp only [List.any_append, hd, Bool.false_or] at h1
    simp [List.any_cons, h1]
  · exact hh h1

/-- `LedgerRes` for a `.ctl` result reached by a push. A frame that pops itself and pushes the block
`fs` (no token move, hence a control result) keeps the ledger contract of `LedgerRes` against the
start memory `m`: `FlagsBad` by `flagsBad_of_pushB`, `claimInd M ≤ claimInd m` by
`claimInd_le_of_pushB`, and `csTop M = false` by `csTop_of_popOKTB` — exactly the three components
of `.ctl`.

Role: the `.ctl` branches of the `bGo`, `bChk` and `cyc` frames of `step1` in `ledgerFC_beta`;
called there with `fs := []` when the frame only pops. -/
theorem ledgerRes_ctl_pushB {w : GraphInst} {x : ℕ} {z : Fin w.n} {v : NView} {m M : Mem}
    {f : Fr} {rest fs : List Fr} (hs : m.stk = f :: rest) (hfl : FlagsBad x m)
    (h1 : M.sr1 = m.sr1) (h2 : M.sr2 = m.sr2) (hst : M.stk = fs ++ rest)
    (hb : fs.any badFr = false) (hd : fs.any depFr = false) (hp : popOKTB (fs ++ rest) = true) :
    LedgerRes w x z v m (.ctl M) := by
  simp only [LedgerRes]
  exact ⟨flagsBad_of_pushB hs hfl h1 h2 hst hb, claimInd_le_of_pushB hs hst hd hp,
    csTop_of_popOKTB M (by rw [hst]; exact hp)⟩

/-- `LedgerRes` for a `.act none a wf M` result reached by a push: a tokenless action `none a` of
`step1`. The hypotheses are those of `ledgerRes_ctl_pushB` for the result stack `M` (`hst`, `hb`,
`hd`, `hp`) and, in addition, `hm : popOKTB (f :: rest) = true` for the start stack `m`.

`LedgerRes` for `.act none` asks `FlagsBad x M` (from `flagsBad_of_pushB`), that `csTop` is preserved
when nothing is carried, and `claimInd M ≤ claimInd m` or a centre-token exception. Here
`csTop M = csTop m = false` holds outright — stronger than the conditional form, since neither
stack is mid cautious step — and the claim index is bounded by `claimInd_le_of_pushB`, giving the
left disjunct.

Role: the tokenless-action branches of the `bGo` and `cyc` frames of `step1` in `ledgerFC_beta`. -/
theorem ledgerRes_actNone_pushB {w : GraphInst} {x : ℕ} {z : Fin w.n} {v : NView} {m M : Mem}
    {f : Fr} {rest fs : List Fr} {a : GAct} {wf : List (Option ℕ)} (hs : m.stk = f :: rest)
    (hfl : FlagsBad x m) (h1 : M.sr1 = m.sr1) (h2 : M.sr2 = m.sr2) (hst : M.stk = fs ++ rest)
    (hb : fs.any badFr = false) (hd : fs.any depFr = false) (hp : popOKTB (fs ++ rest) = true)
    (hm : popOKTB (f :: rest) = true) :
    LedgerRes w x z v m (.act none a wf M) := by
  simp only [LedgerRes]
  refine ⟨flagsBad_of_pushB hs hfl h1 h2 hst hb, fun _ => ?_,
    Or.inl (claimInd_le_of_pushB hs hst hd hp)⟩
  rw [csTop_of_popOKTB M (by rw [hst]; exact hp), csTop_of_popOKTB m (by rw [hs]; exact hm)]

/-- Frames bGo, bChk, cyc keep the ledger contract under `LedgerPreC` (Alg. 3 l. 3–15 (p. 34)). -/
theorem ledgerFC_beta (w : GraphInst) (b : Fin w.n) (N Δ : ℕ) (f : Fr) (hf : grpBeta f = true) :
    LedgerPresFC w b N Δ f := by
  intro x z e m rest v hpre _ hs
  have hfl : FlagsBad x m := hpre.2.2.2.1
  have hg : TokensInterpreterGoodIni.Good (f :: rest) := hs ▸ good_of_agOK hpre.2.2.1
  cases f with
  | bGo j lp =>
    have hr : rest = [.mainLoop] := by
      simpa [TokensInterpreterGoodIni.Good, TokensInterpreterGoodIni.Ctx] using hg
    subst hr
    show LedgerRes w x z v m (step1 N Δ v { m with stk := [.mainLoop] } (.bGo j lp))
    simp only [step1]
    repeat' split
    all_goals first
      | exact ledgerRes_ctl_pushB hs hfl rfl rfl rfl rfl rfl rfl
      | exact ledgerRes_actNone_pushB hs hfl rfl rfl rfl rfl rfl rfl rfl
  | bChk j =>
    have hr : rest = [.mainLoop] := by
      simpa [TokensInterpreterGoodIni.Good, TokensInterpreterGoodIni.Ctx] using hg
    subst hr
    show LedgerRes w x z v m (step1 N Δ v { m with stk := [.mainLoop] } (.bChk j))
    simp only [step1]
    repeat' split
    all_goals exact ledgerRes_ctl_pushB hs hfl rfl rfl rfl rfl rfl rfl
  | cyc fwd j left =>
    have hr : (∃ j' lp, rest = [.bGo j' lp, .mainLoop]) ∨
        (∃ o j1 n j' lp, rest = [.bWait o, .cyc true j1 n, .bGo j' lp, .mainLoop]) := by
      simp only [TokensInterpreterGoodIni.Good, TokensInterpreterGoodIni.Ctx] at hg
      rcases hg with ⟨_, h⟩ | ⟨_, h⟩
      · exact Or.inl h
      · exact Or.inr h
    show LedgerRes w x z v m (step1 N Δ v { m with stk := rest } (.cyc fwd j left))
    rcases hr with ⟨j', lp, rfl⟩ | ⟨o, j1, n, j', lp, rfl⟩ <;> simp only [step1] <;>
      repeat' split
    all_goals first
      | exact ledgerRes_ctl_pushB (fs := []) hs hfl rfl rfl rfl rfl rfl rfl
      | exact ledgerRes_actNone_pushB hs hfl rfl rfl rfl rfl rfl rfl rfl
  | _ => simp [grpBeta] at hf

/-- The posted statement (contract #3381), from `ledgerFC_beta`. -/
theorem ledgerF_beta (w : GraphInst) (b : Fin w.n) (N Δ : ℕ) (f : Fr) (hf : grpBeta f = true) :
    LedgerPresF w b N Δ f :=
  ledgerPresF_of_C (ledgerFC_beta w b N Δ f hf)

end MobilityMatters.Survey.BlackHoleSearch.TokensProtocolFTokDebt
