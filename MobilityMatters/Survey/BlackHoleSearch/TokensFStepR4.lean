module

public import MobilityMatters.Survey.BlackHoleSearch.Shared.Helpers14
public import MobilityMatters.Survey.BlackHoleSearch.TokensFMovesInv

@[expose] public section

/-!
# `dobrevProtocolF`, Lemma 9 invariant: R4 frames keep it (hub #3364 split)

Source: Dobrev, Flocchini, Královič, Santoro, TCS 472 (2013): R4 (p. 35) with R-A, R1 (p. 32), Lemma 9's proof
(p. 40). Frames `r4go, r4take, r4grab, r4wake, r4fin` interpreted by `TokensProtocolFaithful.step1F` keep the location-typed
invariant `TokensFMovesInv.AgOK` (`StepPresF`: a `.ctl` result is `AgOK`, an `.act` result is
`AgOKB` and every move is valid and is the cautious step, a `SafeStep`, or Grab-Token l. 4).
Any view consistent with the location (any tokens, any carried count). If a statement is false
for these frames, post the counterexample memory: the invariant (`FPre`/`FExit` of the frame)
is to be corrected in `TokensFMovesInv` by its holder, not worked around.

Proof (against the invariant as corrected on 11 Dec 2026 by #3366: `StkOK _ [] = False`,
`FExit .r4fin = False`, `AgOK` carries the R-G grammar `Good`). Under `Good` the frames below an
R4 frame are `[r4fin]` (below `r4go`, `r4grab`, `r4wake`) or `[home, r4grab _, r4fin]` (below
`r4take`), and `r4fin` has nothing below it, so no frame typed with the old storeroom flags is
re-read after `r4go` sets `sr1 := sr2 := true`. No R4 frame moves: every result is `.ctl` or a
`.wait` (`r4take`). The move `route [1]` pushed by `r4go` is typed as a `SafeStep` from H
(`sr2 := true`, `two_le_degree_home`). `r4fin` keeps the tree placement `φ` on `resetMap`
(`treeSound_resetMap`). `AbortCtx` gives `abort = false`; `KnowsSr` gives a known storeroom
(R4 frames are not Initialize frames).

| source | Lean name | status |
|---|---|---|
| R4 (p. 35) with R-A | `stepPresF_r4` | PROVED |
| R4 item 4 (map reset keeps the safe tree) | `treeSound_resetMap` | PROVED |
| helpers: `Same` memories have the same typing | `stkOK_same` (`Shared/Helpers14`) | PROVED |
| helpers: `AgOK` and `ResOK` of R4 results | `agOK_mk` (`Shared/Helpers14`), `res_waitR` | PROVED |
| R-G grammar of the stacks R4 frames produce | `good_go1`, `good_go2`, `good_grab`, `good_wake`, `good_wk`, `good_fin`, `good_main` | PROVED |
-/

namespace MobilityMatters.Survey.BlackHoleSearch.TokensFStepR4
open MobilityMatters.Assemble.BlackHole
open MobilityMatters.Papers.BlackHoleModel hiding Protocol
open TokenPlaces TokensProtocolImplementation TokensProtocolFaithful TokensFMovesInv TokensFStep

/-! ## Helpers -/

/-- A `.wait` action result `.act o .wait wf M` (any token operation `o`, any wait list `wf`)
is `ResOK` when `M` is `AgOK` and `abort = false`: the wait clause asks `AgOKB`, and the move
clause is vacuous since the action is not `.go p`. Used for the waiting branch of `r4take`. -/
theorem res_waitR {w : GraphInst} {b z : Fin w.n} {e : Option ℕ} {o : Option (Bool × Option ℕ)}
    {wf : List (Option ℕ)} {M : Mem} (h : AgOK w b z e M) (hab : M.abort = false) :
    ResOK w b z e (.act o .wait wf M) := by
  simp only [ResOK]
  exact ⟨fun _ => ⟨h, hab⟩, fun p hp => by cases hp⟩

/-! ## R4 specifics -/

/-- R4 item 4 (`resetMap`) keeps the safe spanning tree with the same placement. -/
theorem treeSound_resetMap {w : GraphInst} {b : Fin w.n} {mp : List NodeRec}
    {φ : ℕ → Fin w.n} (h : TreeSound w b mp φ) : TreeSound w b (resetMap mp) φ := by
  obtain ⟨h0, h1, -⟩ := h
  refine ⟨h0, ?_, ?_⟩
  · intro x hx
    cases mp with
    | nil => simp [resetMap] at hx
    | cons nd t =>
      have hx0 : x = 0 := by simp [resetMap] at hx; omega
      subst hx0
      have := h1 0 (by simp)
      simpa [resetMap, nodeAt] using this
  · intro x hx0 hx
    cases mp with
    | nil => simp [resetMap] at hx
    | cons nd t => simp [resetMap] at hx; omega

open TokensInterpreterGoodIni in
/-- R-G grammar `Good` (#3352) of the stack after `r4go wake` when the agent carries no token and `sr1 = false` (it pushes
`[home, route [1], r4take, home, r4grab wake]` above `r4fin`; R4, p. 35). -/
theorem good_go1 (wk : Bool) : Good [.home, .route [1], .r4take, .home, .r4grab wk, .r4fin] := by
  simp [Good, Ctx, HomeCtx]

open TokensInterpreterGoodIni in
/-- R-G grammar `Good` (#3352) of the stack after `r4go wake` in the other case, and after `r4take` without waiting
(`[home, r4grab wk]` above `r4fin`). -/
theorem good_go2 (wk : Bool) : Good [.home, .r4grab wk, .r4fin] := by
  simp [Good, Ctx, HomeCtx]

open TokensInterpreterGoodIni in
/-- R-G grammar `Good` (#3352) of the stack after `r4grab wake` when the agent carries no token (it pushes `grab0` and
`r4wake wake` above `r4fin`: Grab-Token, Alg. 5). -/
theorem good_grab (wk : Bool) : Good [.grab0, .r4wake wk, .r4fin] := by
  simp [Good, Ctx, IsX]

open TokensInterpreterGoodIni in
/-- R-G grammar `Good` (#3352) of the stack after `r4grab wake` when the agent carries a token (only `r4wake wake`
above `r4fin`). -/
theorem good_wake (wk : Bool) : Good [.r4wake wk, .r4fin] := by
  simp [Good, Ctx]

open TokensInterpreterGoodIni in
/-- R-G grammar `Good` (#3352) of the stack after `r4wake true` (it pushes `home`, `wk0` above `r4fin`: Wake-Up, Alg. 7). -/
theorem good_wk : Good [.home, .wk0, .r4fin] := by
  simp [Good, Ctx, HomeCtx, IsW]

open TokensInterpreterGoodIni in
/-- R-G grammar `Good` (#3352) of the stack after `r4wake false` (it pops itself, leaving `r4fin`). -/
theorem good_fin : Good [.r4fin] := by
  simp [Good, Ctx]

open TokensInterpreterGoodIni in
/-- R-G grammar `Good` (#3352) of the stack after `r4fin` (it replaces the whole stack by `[mainLoop]`, R4 item 4). -/
theorem good_main : Good [.mainLoop] := by
  simp [Good, Ctx]

/-- **The R4 frames keep the invariant** (R4, p. 35, with R-A; Lemma 9's proof, p. 40): for every
frame `f` with `grpR4 f = true` (`r4go`, `r4take`, `r4grab`, `r4wake`, `r4fin`), `StepPresF`.
From `AgOK` and `Good`: the storeroom is known (`KnowsSr`, R4 frames are not Initialize frames),
`abort = false` (`AbortCtx`, R4 frames do not consume `abort`), and the frames below `f` are fixed
(`[r4fin]`, `[home, r4grab _, r4fin]` below `r4take`, `[]` below `r4fin`). Each result is `.ctl`
and `AgOK` (`agOK_mk`, the `good_*` stacks), or the `.wait` of `r4take` (`res_waitR`); the
`route [1]` pushed by `r4go` is a `SafeStep` from H (`sr2 := true`, `two_le_degree_home`), and
`r4fin` keeps `φ` on `resetMap` (`treeSound_resetMap`). The hypothesis `hb : b ≠ w.h` is not used. -/
theorem stepPresF_r4 (w : GraphInst) (b : Fin w.n) (hb : b ≠ w.h) (N Δ : ℕ) (f : Fr)
    (hf : grpR4 f = true) : StepPresF w b N Δ f := by
  clear hb
  intro z e m rest v hok _ hstk _ _
  obtain ⟨hzb, hE, hg, hks, hac, φ, hts, hst, -⟩ := hok
  rw [hstk] at hg hst
  have hsr : m.sr1 = true ∨ m.sr2 = true := by
    by_contra hc
    simp only [not_or, Bool.not_eq_true] at hc
    have h1 := (hks hc.1 hc.2).1 f (by rw [hstk]; exact List.mem_cons_self ..)
    cases f <;> simp [grpR4, iniFr] at hf h1
  have hab : m.abort = false := by
    cases h : m.abort
    · rfl
    · obtain ⟨f', r', h1, h2⟩ := hac h
      rw [hstk] at h1
      simp only [List.cons.injEq] at h1
      obtain ⟨rfl, rfl⟩ := h1
      cases f <;> simp [grpR4, abortFr] at hf h2
  obtain ⟨hpre, hex⟩ := hst
  have h2 := two_le_degree_home w
  cases f
  case r4go wake =>
    have hr : rest = [.r4fin] := hg
    subst hr
    simp only [step1F]
    split
    · refine agOK_mk hzb hE (good_go1 wake) (Or.inl rfl) hab φ hts ?_ trivial
      refine ⟨trivial, fun l1 h1 => ⟨?_, fun l2 _ => ⟨trivial, fun l3 _ =>
        ⟨trivial, fun l4 h4 => ⟨h4, fun l5 _ => ⟨trivial, fun l6 h6 => h6.elim⟩⟩⟩⟩⟩⟩
      obtain ⟨hz1, -⟩ := h1
      refine ⟨⟨?_, Or.inr ⟨hz1, Or.inr ⟨rfl, rfl⟩⟩⟩, trivial⟩
      rw [hz1]
      omega
    · refine agOK_mk hzb hE (good_go2 wake) (Or.inl rfl) hab φ hts ?_ trivial
      exact ⟨trivial, fun l1 h1 => ⟨h1, fun l2 _ => ⟨trivial, fun l3 h3 => h3.elim⟩⟩⟩
  case r4take =>
    obtain ⟨wk, hr⟩ : ∃ wk, rest = [.home, .r4grab wk, .r4fin] := hg
    subst hr
    have hA : AgOK w b z e { m with stk := [.home, .r4grab wk, .r4fin] } :=
      agOK_mk hzb hE (good_go2 wk) hsr hab φ hts
        ((stkOK_same (m1 := { m with stk := [.home, .r4grab wk, .r4fin] }) (m2 := m)
          ⟨rfl, rfl, rfl, rfl, rfl⟩ φ _ _).2 (hex _ trivial)) trivial
    change ResOK w b z e (step1 N Δ v { m with stk := [.home, .r4grab wk, .r4fin] } .r4take)
    simp only [step1]
    split
    · exact res_waitR hA hab
    · exact hA
  case r4grab wake =>
    have hr : rest = [.r4fin] := hg
    subst hr
    change ResOK w b z e (step1 N Δ v { m with stk := [.r4fin] } (.r4grab wake))
    simp only [step1]
    split
    · exact agOK_mk hzb hE (good_grab wake) hsr hab φ hts
        ⟨hpre, fun _ _ => ⟨trivial, fun _ _ => ⟨trivial, fun _ h => h.elim⟩⟩⟩ trivial
    · exact agOK_mk hzb hE (good_wake wake) hsr hab φ hts
        ⟨trivial, fun _ _ => ⟨trivial, fun _ h => h.elim⟩⟩ trivial
  case r4wake wake =>
    have hr : rest = [.r4fin] := hg
    subst hr
    change ResOK w b z e (step1 N Δ v { m with stk := [.r4fin] } (.r4wake wake))
    cases wake
    · simp only [step1]
      exact agOK_mk hzb hE good_fin hsr hab φ hts ⟨trivial, fun _ h => h.elim⟩ trivial
    · simp only [step1]
      exact agOK_mk hzb hE good_wk hsr hab φ hts
        ⟨trivial, fun _ h1 => ⟨h1, fun _ _ => ⟨trivial, fun _ h => h.elim⟩⟩⟩ trivial
  case r4fin =>
    have hr : rest = [] := hg
    subst hr
    change ResOK w b z e (step1 N Δ v { m with stk := [] } .r4fin)
    simp only [step1, ResOK]
    exact agOK_mk hzb hE good_main (Or.inl rfl) hab φ (treeSound_resetMap hts)
      ⟨trivial, fun _ h => h.elim⟩ trivial
  all_goals exact absurd hf (by simp [grpR4])

end MobilityMatters.Survey.BlackHoleSearch.TokensFStepR4
