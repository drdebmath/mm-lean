module

public import MobilityMatters.Survey.BlackHoleSearch.TokensFTokDebtDefs

@[expose] public section

/-!
# Token matching `TokDebt` for `dobrevProtocolF`: frames mainLoop, home, route, scan (hub #3381 split)

Source: Dobrev, Flocchini, Královič, Santoro, *Exploring an unknown dangerous graph using tokens*, TCS 472 (2013) 28–45: Alg. 1 (p. 32). Contract approved on #3381 (11 Dec 2026). One frame of `step1F` on top of a
memory satisfying `LedgerPreC` in the world `b = nb h x` gives a result satisfying `LedgerRes`
against the start memory. The positional facts (`AgOK`, `FPre`, `KnowsSr`) are those of
`TokensFMovesInv`; the frame-by-frame `AgOK` preservation is `TokensFStepMain`.

Proof. The four frames never touch `sr1`/`sr2`, never put or take a token, and push only frames
that are neither bad (`badFr`) nor Verify-after-put (`depFr`) and are not `grab1`. A popped
`home`/`route`/`scan` uncovers a frame that is not `grab1`, `cs1` or `cs2`: this is read off the
stack grammar `TokensInterpreterGoodIni.Good` carried by `AgOK` (`home_popOK`, `route_popOK`,
and `Ctx` of `scan`). Hence no claim is created and no cautious-step top appears.

| source | Lean name | status |
|---|---|---|
| Alg. 1 (p. 32) | `ledgerFC_main` | PROVED |
| contract statement | `ledgerF_main` | PROVED from `ledgerFC_main` |
| stack grammar below `home`/`route`, top-frame facts | `home_popOK`, `route_popOK`, `popOKT_head`, `csTop_of_popOKT` (helper `popOKT`) | PROVED |
| result-shape helpers | `flagsBad_of_push`, `claimInd_le_of_push`, `ledgerRes_ctl_push`, `ledgerRes_fin_push`, `ledgerRes_actNone_push` | PROVED |
-/

namespace MobilityMatters.Survey.BlackHoleSearch.TokensProtocolFTokDebt
open MobilityMatters.Assemble.BlackHole
open MobilityMatters.Papers.BlackHoleModel hiding Protocol
open TokenPlaces TokensProtocolImplementation TokensProtocolFaithful TokensFMovesInv

/-- The top frame is neither `grab1` nor a cautious-step frame `cs1`/`cs2`. -/
def popOKT : List Fr → Bool
  | .grab1 :: _ => false
  | .cs1 _ _ :: _ => false
  | .cs2 _ _ :: _ => false
  | _ => true

/-- The top frame of a stack accepted by `popOKT` is not `grab1`. (The cautious-step frames
`cs1`/`cs2` are excluded separately, by `csTop_of_popOKT`.) `claimInd_le_of_push` uses this to
rule out the `grab1` disjunct of `claimInd`. -/
theorem popOKT_head {r : List Fr} (h : popOKT r = true) : r.head? ≠ some Fr.grab1 := by
  intro h'
  cases r with
  | nil => simp at h'
  | cons g t =>
    simp only [List.head?_cons, Option.some.injEq] at h'
    subst h'
    simp [popOKT] at h

/-- A stack accepted by `popOKT` has no cautious-step frame on top, so `csTop` is `false`
(the `cs1`/`cs2` clauses of `popOKT`). This is the `csTop = false` component of `LedgerRes` for
the pushed result memories. -/
theorem csTop_of_popOKT (M : Mem) (h : popOKT M.stk = true) : csTop M = false := by
  unfold csTop
  split <;> simp_all [popOKT]

/-- Below `home` (grammar `HomeCtx`) the frame is never `grab1`, `cs1`, `cs2`. -/
theorem home_popOK {r : List Fr} (h : TokensInterpreterGoodIni.Good (.home :: r)) :
    popOKT r = true := by
  simp only [TokensInterpreterGoodIni.Good, TokensInterpreterGoodIni.Ctx,
    TokensInterpreterGoodIni.HomeCtx] at h
  rcases h with ⟨_, _, _, rfl, _⟩ | ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ | ⟨_, rfl⟩ | rfl | rfl | ⟨_, rfl⟩ |
    ⟨_, rfl⟩ | rfl | ⟨_, rfl⟩ | rfl | ⟨_, _, rfl⟩ | ⟨_, rfl⟩ <;> rfl

/-- Below `route` (grammar `RouteCtx`) the frame is never `grab1`, `cs1`, `cs2`. -/
theorem route_popOK {ps : List ℕ} {r : List Fr}
    (h : TokensInterpreterGoodIni.Good (.route ps :: r)) : popOKT r = true := by
  simp only [TokensInterpreterGoodIni.Good, TokensInterpreterGoodIni.Ctx,
    TokensInterpreterGoodIni.RouteCtx] at h
  rcases h with ⟨_, _, rfl, _⟩ | ⟨_, rfl, _⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | rfl | rfl | rfl | ⟨_, rfl⟩ <;>
    rfl

/-- The `flags` component of `LedgerRes` across a push: if `m` satisfies `FlagsBad x` with stack
`f :: rest`, and `M` keeps `sr1`/`sr2` and has stack `fs ++ rest` where no frame of the pushed
block `fs` is bad (`badFr`), then `M` satisfies `FlagsBad x` too. -/
theorem flagsBad_of_push {x : ℕ} {m M : Mem} {f : Fr} {rest fs : List Fr}
    (hs : m.stk = f :: rest) (hfl : FlagsBad x m) (h1 : M.sr1 = m.sr1) (h2 : M.sr2 = m.sr2)
    (hst : M.stk = fs ++ rest) (hb : fs.any badFr = false) : FlagsBad x M := by
  refine ⟨by rw [h1, h2]; exact hfl.1, fun g hg => ?_⟩
  rw [hst] at hg
  rcases List.mem_append.1 hg with hg | hg
  · simpa using List.any_eq_false.1 hb g hg
  · exact hfl.2 g (by rw [hs]; exact List.mem_cons_of_mem _ hg)

/-- `claimInd` does not increase across a push: if the pushed block `fs` holds no
Verify-after-`vSr` frame (`depFr`) and the resulting stack passes `popOKT`, then no pushed frame remains in the tail and the new top is not `grab1`, the two
ways `claimInd` can become `1`. -/
theorem claimInd_le_of_push {m M : Mem} {f : Fr} {rest fs : List Fr} (hs : m.stk = f :: rest)
    (hst : M.stk = fs ++ rest) (hd : fs.any depFr = false) (hp : popOKT (fs ++ rest) = true) :
    claimInd M ≤ claimInd m := by
  have hh := popOKT_head hp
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

/-- `LedgerRes` for a `.ctl` result: its three components are `flagsBad_of_push`,
`claimInd_le_of_push` and `csTop_of_popOKT` of the resulting stack. -/
theorem ledgerRes_ctl_push {w : GraphInst} {x : ℕ} {z : Fin w.n} {v : NView} {m M : Mem} {f : Fr}
    {rest fs : List Fr} (hs : m.stk = f :: rest) (hfl : FlagsBad x m) (h1 : M.sr1 = m.sr1)
    (h2 : M.sr2 = m.sr2) (hst : M.stk = fs ++ rest) (hb : fs.any badFr = false)
    (hd : fs.any depFr = false) (hp : popOKT (fs ++ rest) = true) :
    LedgerRes w x z v m (.ctl M) := by
  simp only [LedgerRes]
  exact ⟨flagsBad_of_push hs hfl h1 h2 hst hb, claimInd_le_of_push hs hst hd hp,
    csTop_of_popOKT M (by rw [hst]; exact hp)⟩

/-- `LedgerRes` for a `.fin` result: as in `ledgerRes_ctl_push`, plus the `csTop` equality when
the agent carries nothing, which applies `csTop_of_popOKT` to the resulting stack and, through
`hm`, to the start stack `f :: rest`. -/
theorem ledgerRes_fin_push {w : GraphInst} {x : ℕ} {z : Fin w.n} {v : NView} {m M : Mem} {f : Fr}
    {rest fs : List Fr} {g : GMap} (hs : m.stk = f :: rest) (hfl : FlagsBad x m)
    (h1 : M.sr1 = m.sr1) (h2 : M.sr2 = m.sr2) (hst : M.stk = fs ++ rest)
    (hb : fs.any badFr = false) (hd : fs.any depFr = false) (hp : popOKT (fs ++ rest) = true)
    (hm : popOKT (f :: rest) = true) :
    LedgerRes w x z v m (.fin g M) := by
  simp only [LedgerRes]
  refine ⟨flagsBad_of_push hs hfl h1 h2 hst hb, claimInd_le_of_push hs hst hd hp, fun _ => ?_⟩
  rw [csTop_of_popOKT M (by rw [hst]; exact hp), csTop_of_popOKT m (by rw [hs]; exact hm)]

/-- `LedgerRes` for an `.act none a wf` result (no token has moved): as in
`ledgerRes_ctl_push`, with the `csTop` equality and the `claimInd` non-increase in the `Or.inl`
branch of the disjunction. -/
theorem ledgerRes_actNone_push {w : GraphInst} {x : ℕ} {z : Fin w.n} {v : NView} {m M : Mem}
    {f : Fr} {rest fs : List Fr} {a : GAct} {wf : List (Option ℕ)} (hs : m.stk = f :: rest)
    (hfl : FlagsBad x m) (h1 : M.sr1 = m.sr1) (h2 : M.sr2 = m.sr2) (hst : M.stk = fs ++ rest)
    (hb : fs.any badFr = false) (hd : fs.any depFr = false) (hp : popOKT (fs ++ rest) = true)
    (hm : popOKT (f :: rest) = true) :
    LedgerRes w x z v m (.act none a wf M) := by
  simp only [LedgerRes]
  refine ⟨flagsBad_of_push hs hfl h1 h2 hst hb, fun _ => ?_,
    Or.inl (claimInd_le_of_push hs hst hd hp)⟩
  rw [csTop_of_popOKT M (by rw [hst]; exact hp), csTop_of_popOKT m (by rw [hs]; exact hm)]

/-- Frames mainLoop, home, route, scan keep the ledger contract under `LedgerPreC` (Alg. 1 (p. 32)). -/
theorem ledgerFC_main (w : GraphInst) (b : Fin w.n) (N Δ : ℕ) (f : Fr) (hf : grpMain f = true) :
    LedgerPresFC w b N Δ f := by
  intro x z e m rest v hpre _ hs
  have hfl : FlagsBad x m := hpre.2.2.2.1
  have hg : TokensInterpreterGoodIni.Good (f :: rest) := hs ▸ good_of_agOK hpre.2.2.1
  cases f with
  | mainLoop =>
    exact ledgerRes_ctl_push (fs := [.home, .scan 0 false false, .mainLoop]) hs hfl rfl rfl rfl
      rfl rfl rfl
  | home =>
    have hp : popOKT rest = true := home_popOK hg
    obtain ht | ⟨s, t, ht⟩ : m.trace = [] ∨ ∃ s t, m.trace = s :: t := by
      cases m.trace <;> simp
    · have hr : step1F N Δ v { m with stk := rest } .home = .ctl { m with stk := rest } := by
        show step1 N Δ v { m with stk := rest } .home = _
        simp [step1, ht]
      rw [hr]
      exact ledgerRes_ctl_push (fs := []) hs hfl rfl rfl rfl rfl rfl hp
    · have hr : step1F N Δ v { m with stk := rest } .home =
          .act none (.go s.2) [] (push { m with stk := rest } [.home]) := by
        show step1 N Δ v { m with stk := rest } .home = _
        simp [step1, ht]
      rw [hr]
      exact ledgerRes_actNone_push (fs := [.home]) hs hfl rfl rfl rfl rfl rfl rfl rfl
  | route ps =>
    have hp : popOKT rest = true := route_popOK hg
    cases ps with
    | nil => exact ledgerRes_ctl_push (fs := []) hs hfl rfl rfl rfl rfl rfl hp
    | cons p ps =>
      exact ledgerRes_actNone_push (fs := [.route ps]) hs hfl rfl rfl rfl rfl rfl rfl rfl
  | scan y here prog =>
    have hr : rest = [.mainLoop] ∨ rest = [.sus3, .mainLoop] := by
      simp only [TokensInterpreterGoodIni.Good, TokensInterpreterGoodIni.Ctx] at hg
      rcases hg with ⟨_, h⟩ | ⟨_, h⟩ <;> simp [h]
    show LedgerRes w x z v m (step1 N Δ v { m with stk := rest } (.scan y here prog))
    rcases hr with rfl | rfl <;> simp only [step1] <;> repeat' split
    all_goals first
      | exact ledgerRes_ctl_push (fs := []) hs hfl rfl rfl rfl rfl rfl rfl
      | exact ledgerRes_ctl_push hs hfl rfl rfl rfl rfl rfl rfl
      | exact ledgerRes_fin_push (fs := []) hs hfl rfl rfl rfl rfl rfl rfl rfl
  | _ => simp [grpMain] at hf

/-- The posted statement (contract #3381), from `ledgerFC_main`. -/
theorem ledgerF_main (w : GraphInst) (b : Fin w.n) (N Δ : ℕ) (f : Fr) (hf : grpMain f = true) :
    LedgerPresF w b N Δ f :=
  ledgerPresF_of_C (ledgerFC_main w b N Δ f hf)

end MobilityMatters.Survey.BlackHoleSearch.TokensProtocolFTokDebt
