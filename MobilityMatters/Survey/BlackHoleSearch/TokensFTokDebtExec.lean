module

public import MobilityMatters.Survey.BlackHoleSearch.TokensFTokDebtMain
public import MobilityMatters.Survey.BlackHoleSearch.TokensFTokDebtIni
public import MobilityMatters.Survey.BlackHoleSearch.TokensFTokDebtExplore
public import MobilityMatters.Survey.BlackHoleSearch.TokensFTokDebtBeta
public import MobilityMatters.Survey.BlackHoleSearch.TokensFTokDebtVerify
public import MobilityMatters.Survey.BlackHoleSearch.TokensFTokDebtGrab
public import MobilityMatters.Survey.BlackHoleSearch.TokensFTokDebtR4
public import MobilityMatters.Survey.BlackHoleSearch.TokensFStepMain
public import MobilityMatters.Survey.BlackHoleSearch.TokensFStepExplore
public import MobilityMatters.Survey.BlackHoleSearch.TokensFStepBeta
public import MobilityMatters.Survey.BlackHoleSearch.TokensFStepVerify
public import MobilityMatters.Survey.BlackHoleSearch.TokensFStepGrab
public import MobilityMatters.Survey.BlackHoleSearch.TokensFStepR4
public import MobilityMatters.Survey.BlackHoleSearch.TokensFTrace

@[expose] public section

/-!
# Token matching `TokDebt` for `dobrevProtocolF`: one run of `execF`, and R4 never fires
(hub #3381 split)

Source: Dobrev, Flocchini, Královič, Santoro, *Exploring an unknown dangerous graph using tokens*, TCS 472 (2013) 28–45: Alg. 1–7 (pp. 32–37), R4 (p. 35). Contract approved on #3381 (11 Dec 2026).
`ledgerC_execF` composes the frame lemmas `ledgerFC_*` through `execF` (as `TokensFExec` does for
`StepPresF`; the `.ctl` results keep `AgOK` by `TokensProtocolTraceSound`). Note: a top frame `cs1`/`cs2` (`csTop`) gives an `.act` result at
once (`step1`, so the `ctl` clause `csTop m' = false` composes). `r4autoF_bad`: in the world
`b = nb h x`, R4's automatic trigger does not fire (`x = 0`: hypothesis `hd`, from
`TokensProtocolFDang1.dobrevF_dang1_port0`; `x = 1`: `sr2 = false` by `FlagsBad`, so `KnowsSr`
forces Initialize frames, all in `inhibitF`, and `abort = false` excludes `ini1` on top).

| source | Lean name | status |
|---|---|---|
| Alg. 1–7, one atomic step | `ledgerC_execF` | PROVED (induction on fuel from the seven `ledgerFC_*`; `AgOK` of `.ctl` results by the frame lemmas `TokensFStep*.stepPresF_*`, here for any `N Δ`; trace by `TokensFTrace.step1F_tp`) |
| contract statement | `ledger_execF` | PROVED from `ledgerC_execF` |
| R4 (p. 35) | `r4autoF_bad` | PROVED (the `x = 0` case from the hypothesis `hd`, which is `TokensProtocolFDang1.dobrevF_dang1_port0` on reachable configurations) |
| helpers | `ledgerFC_all`, `stepPresF_allN`, `csTop_of_ctl`, `ledgerRes_comp` | PROVED |
-/

namespace MobilityMatters.Survey.BlackHoleSearch.TokensProtocolFTokDebt
open MobilityMatters.Assemble.BlackHole
open MobilityMatters.Papers.BlackHoleModel hiding Protocol
open TokenPlaces TokensProtocolImplementation TokensProtocolFaithful TokensFMovesInv

/-- Every frame keeps the ledger contract (the seven groups cover all frames). -/
theorem ledgerFC_all (w : GraphInst) (b : Fin w.n) (N Δ : ℕ) (f : Fr) :
    LedgerPresFC w b N Δ f := by
  rcases grp_cover f with h | h | h | h | h | h | h
  exacts [ledgerFC_main w b N Δ f h, ledgerFC_ini w b N Δ f h, ledgerFC_explore w b N Δ f h,
    ledgerFC_beta w b N Δ f h, ledgerFC_verify w b N Δ f h, ledgerFC_grab w b N Δ f h,
    ledgerFC_r4 w b N Δ f h]

/-- Every frame keeps the positional invariant, for any `N Δ` (as `TokensFReach.stepPresF_all`). -/
theorem stepPresF_allN (w : GraphInst) (b : Fin w.n) (hb : b ≠ w.h) (N Δ : ℕ) (f : Fr) :
    StepPresF w b N Δ f := by
  rcases grp_cover f with h | h | h | h | h | h | h
  exacts [TokensFStepMain.stepPresF_main w b hb N Δ f h,
    TokensFStepIni.stepPresF_ini w b hb N Δ f h,
    TokensFStepExplore.stepPresF_explore w b hb N Δ f h,
    TokensFStepBeta.stepPresF_beta w b hb N Δ f h,
    TokensFStepVerify.stepPresF_verify w b hb N Δ f h,
    TokensFStepGrab.stepPresF_grab w b hb N Δ f h,
    TokensFStepR4.stepPresF_r4 w b hb N Δ f h]

/-- A frame with a control result is not a cautious-step frame `cs1`/`cs2`. -/
theorem csTop_of_ctl {N Δ : ℕ} {v : NView} {m m' : Mem} {fr : Fr} {rest : List Fr}
    (hs : m.stk = fr :: rest) (h : step1F N Δ v { m with stk := rest } fr = .ctl m') :
    csTop m = false := by
  unfold csTop
  rw [hs]
  cases fr <;> first | rfl | (simp only [step1F, step1] at h; exact Res.noConfusion h)

/-- A ledger result against `m'` is one against `m`, when `m'` was reached from `m` by a
control step. -/
theorem ledgerRes_comp {w : GraphInst} {x : ℕ} {z : Fin w.n} {v : NView} {m m' : Mem}
    (R : Res) (hc : claimInd m' ≤ claimInd m) (hcs' : csTop m' = false)
    (hcs : csTop m = false) (h : LedgerRes w x z v m' R) : LedgerRes w x z v m R := by
  have hm1 := claimInd_le_oneG m
  rcases R with ⟨o, a, wf, M⟩ | M | ⟨g, M⟩
  · rcases o with _ | ⟨_ | _, _ | _⟩ <;> simp only [LedgerRes] at h ⊢
    · obtain ⟨hf, h1, h2⟩ := h
      refine ⟨hf, fun hv => by rw [h1 hv, hcs', hcs], ?_⟩
      rcases h2 with h2 | ⟨h0, hz, ht, hv, -⟩
      · exact Or.inl (h2.trans hc)
      · by_cases hm : claimInd m = 0
        · exact Or.inr ⟨hm, hz, ht, hv, hcs⟩
        · left
          have := claimInd_le_oneG M
          omega
    all_goals first
      | exact h
      | exact ⟨h.1, hcs, h.2.2.1, fun hz => by have := h.2.2.2 hz; omega⟩
      | exact ⟨h.1, h.2.1, h.2.2.1, le_trans h.2.2.2 (Nat.add_le_add_right hc _)⟩
  · simp only [LedgerRes] at h ⊢
    exact ⟨h.1, h.2.1.trans hc, h.2.2⟩
  · simp only [LedgerRes] at h ⊢
    exact ⟨h.1, h.2.1.trans hc, fun hv => by rw [h.2.2 hv, hcs', hcs]⟩

/-- Composition through `execF`, any fuel, under `LedgerPreC`. -/
theorem ledgerC_execF (w : GraphInst) (b : Fin w.n) (N Δ : ℕ) (v : NView) (x : ℕ) (z : Fin w.n)
    (e : Option ℕ) (fuel : ℕ) (m : Mem) (hpre : LedgerPreC w b x z e m v)
    (htr : TokensProtocolTraceSound.TraceBack w b z m.trace) :
    LedgerRes w x z v m (execF N Δ v fuel m) := by
  induction fuel generalizing m with
  | zero =>
    simp only [execF, LedgerRes]
    exact ⟨hpre.2.2.2.1, fun _ => trivial, Or.inl le_rfl⟩
  | succ f ih =>
    rcases hs : m.stk with _ | ⟨fr, rest⟩
    · simp only [execF, hs, LedgerRes]
      exact ⟨hpre.2.2.2.1, fun _ => trivial, Or.inl le_rfl⟩
    · have hL := ledgerFC_all w b N Δ fr x z e m rest v hpre htr hs
      simp only [execF, hs]
      rcases hr : step1F N Δ v { m with stk := rest } fr with ⟨o, a, wf, m'⟩ | m' | ⟨g, m'⟩
      · rw [hr] at hL; exact hL
      · rw [hr] at hL
        simp only [LedgerRes] at hL
        obtain ⟨hfl', hc, hcs'⟩ := hL
        have hcs := csTop_of_ctl hs hr
        obtain ⟨hx, hxb, hok, -, hdeg, hent, hcar, hcl, hP⟩ := hpre
        have hb : b ≠ w.h := by rw [← hxb]; exact nb_home_neG w hx
        have hA : AgOK w b z e m' := by
          have := stepPresF_allN w b hb N Δ fr z e m rest v hok htr hs hdeg hent
          rw [hr] at this
          exact this
        have hT : TokensProtocolTraceSound.TraceBack w b z m'.trace := by
          have := TokensFTrace.step1F_tp N Δ v { m with stk := rest } fr
          rw [hr] at this
          rw [this.1]
          exact htr
        have hle := claimInd_le_oneG m
        exact ledgerRes_comp _ hc hcs' hcs (ih m' ⟨hx, hxb, hA, hfl', hdeg, hent, hcar,
          fun h1 => hcl (by omega), fun hz h1 => hP hz (by omega)⟩ hT)
      · rw [hr] at hL; exact hL

/-- Composition through `execF` (contract #3381): ledger of the whole run. -/
theorem ledger_execF (w : GraphInst) (b : Fin w.n) (N Δ : ℕ) (v : NView) (x : ℕ) (z : Fin w.n)
    (e : Option ℕ) (m : Mem) (hpre : LedgerPre w b x z e m v)
    (htr : TokensProtocolTraceSound.TraceBack w b z m.trace) :
    LedgerRes w x z v m (execF N Δ v 256 m) :=
  ledgerC_execF w b N Δ v x z e 256 m (ledgerPreC_of_pre hpre) htr

/-- R4 never fires in a world where Bh is a storeroom (`x = 0`: the dead agent's port-0 token,
`TokensProtocolFDang1.dobrevF_dang1_port0`; `x = 1`: `sr1 = false` only in Initialize,
`KnowsSr`, `abort = false`). -/
theorem r4autoF_bad (w : GraphInst) (b : Fin w.n) (x : ℕ) (z : Fin w.n) (e : Option ℕ)
    (m : Mem) (v : NView) (hpre : LedgerPre w b x z e m v)
    (hd : x = 0 → m.trace = [] → m.dang1 = true → 0 < tok v (some 0)) :
    r4autoF v m = m := by
  obtain ⟨hx, -, ⟨hA, hab⟩, hfl, -⟩ := hpre
  unfold r4autoF
  split
  swap
  · rfl
  rename_i hc
  exfalso
  simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, List.isEmpty_iff,
    decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨ht, hd1⟩, hsr1⟩, htok⟩, hinh⟩ := hc
  have hfl1 := hfl.1
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hx with rfl | rfl
  · have := hd rfl ht hd1
    omega
  · simp only [one_ne_zero, ↓reduceIte] at hfl1
    obtain ⟨hall, hini1⟩ := hA.2.2.2.1 hsr1 hfl1
    rcases hst : m.stk with _ | ⟨f, rest⟩
    · exact stk_ne_nil_of_agOK hA hst
    · have hf := hall f (by rw [hst]; exact List.mem_cons_self ..)
      have hinh' : inhibitF (f :: rest) = false := hst ▸ hinh
      cases f <;> simp [iniFr] at hf
      case ini1 x' => rw [hini1 x' rest hst] at hab; exact absurd hab (by simp)
      all_goals subst_vars; simp [inhibitF] at hinh'

end MobilityMatters.Survey.BlackHoleSearch.TokensProtocolFTokDebt
