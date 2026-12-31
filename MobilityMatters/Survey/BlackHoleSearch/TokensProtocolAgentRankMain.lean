module

public import MobilityMatters.Survey.BlackHoleSearch.TokensProtocolAgentRankDefs
public import MobilityMatters.Survey.BlackHoleSearch.TokensInterpreterHalts

@[expose] public section

/-!
# Lemma 6 (p. 40) per agent: main loop, Suspend, Grab-Token, Wake-Up and R4 frames

Source: Dobrev, Flocchini, Královič and Santoro, TCS 472 (2013) 28–45, Lemma 6 (p. 40).
Piece of hub #3293 (per-agent rank of the repaired interpreter, hub #3112).
One frame of group 1 (mainLoop, home, route, scan, cs3, sus0–sus5, wk0, wk1, grab0–grab3, r4go, r4take, r4grab, r4wake, r4fin) keeps `Inv`, does not raise `rankA`, lowers it at a port
take, and leaves neither `cs2` nor `vBack 0` on top after a control frame.

Proof outline. The stack shape `Good` (hub #3181) fixes the frames below `mainLoop` (none),
`scan` (`[mainLoop]` or `[sus3, mainLoop]`) and `r4fin` (none). Every frame of the group except
three pushes only frames the rank does not see and keeps the map, the abort flag, the storeroom
flags and the Explore registers (`neutral_good`, wrapped as `good_neutralG`/`good_neutral1`).
The three special frames: Alg. 1 l. 4 (`scan x true false` finds an unexplored port `p`) pushes
`[cs0 p false, exStart x p]` with the same rank `(A - nz)·P + [abort]` (`good_find`); Alg. 5 l. 4
(`grab3` with the other storeroom unknown) starts an R4 reset `[r4wake w, r4fin]` of rank
`A·P + [abort] ≤ E` (`good_reset`; `grab3_hold` shows the old rank is at least
that); R4 (p. 35) `r4fin` resets the map and restarts `[mainLoop]`
with rank `A·P + [abort]` again (`good_r4fin`). No frame of this group takes a token at a port
(Grab-Token, `r4take` and `sus2` take at the centre).

| Source | Lean name | Status |
|---|---|---|
| Lemma 6, p. 40 (main loop, Suspend, Grab-Token, Wake-Up and R4 frames) | `step1_good_main` | PROVED |
| Alg. 1 l. 4: the main traversal calls Explore on an unexplored port | `good_find` | PROVED |
| Alg. 5 l. 4 + R4 (p. 35): Grab-Token starts a reset | `good_reset`, `grab3_hold` | PROVED |
| R4 (p. 35): the reset frame `r4fin` | `good_r4fin` | PROVED |
| frames the rank does not see | `good_neutralG`, `good_neutral1` | PROVED |
| positional premise of `neutral_good` (helpers) | `HPos`, `hpos_none`, `hpos_ml`, `post_nil` | DEFINED / PROVED |
| R4 (p. 35): the reset map has the shape `ports.length = deg` | `resetMap_shape` | PROVED |
-/

namespace MobilityMatters.Survey.BlackHoleSearch.TokensProtocolAgentRankMain
open MobilityMatters.Assemble.BlackHole
open TokensProtocolImplementation TokensProtocolAgentRankDefs

/-- The fields of the memory read by `Inv` and `rankA`, apart from the stack. -/
abbrev Same1 (m m' : Mem) : Prop :=
  m'.map = m.map ∧ m'.abort = m.abort ∧ m'.sr1 = m.sr1 ∧ m'.sr2 = m.sr2 ∧ m'.ex.u = m.ex.u ∧
  m'.ex.l1 = m.ex.l1 ∧ m'.ex.k = m.ex.k ∧ m'.ex.beta = m.ex.beta ∧ m'.ex.cands = m.ex.cands

/-- The positional premise of `neutral_good`. -/
def HPos (pushed rest : List Fr) : Prop :=
  (∃ f ∈ pushed, f = Fr.mainLoop ∨ isScanF f = true) →
    (∀ f ∈ rest, isCore f = false ∧ isIni1 f = false ∧ isScanF f = false) ∧
    pushed.countP isScanF ≤ 1 ∧
    ∀ pre post, pushed = pre ++ Fr.mainLoop :: post → ∀ f ∈ post, isScanF f = false

/-- `HPos` holds trivially when no pushed frame is `mainLoop` or a main-traversal `scan _ _ false`:
its premise `∃ f ∈ pushed, f = mainLoop ∨ isScanF f` is then false. Used through
`good_neutral1` and for the `scan x false true` frame pushing `[route _, scan x true true]`. -/
theorem hpos_none (pushed rest : List Fr)
    (h : ∀ f ∈ pushed, f ≠ Fr.mainLoop ∧ isScanF f = false) : HPos pushed rest := by
  rintro ⟨f, hf, h'⟩
  exfalso
  rcases h' with h' | h'
  · exact (h f hf).1 h'
  · rw [(h f hf).2] at h'; exact Bool.false_ne_true h'

/-- `HPos` for pushed frames without `mainLoop`: if the frames below carry no core, `ini1` or
main-traversal frame and at most one pushed frame is a main-traversal `scan`, the clause about
frames after `mainLoop` is vacuous. Used for the `scan x _ false` frames of Alg. 1 that push the
next main-traversal `scan` over `[mainLoop]`. -/
theorem hpos_ml (pushed rest : List Fr)
    (hr : ∀ f ∈ rest, isCore f = false ∧ isIni1 f = false ∧ isScanF f = false)
    (hc : pushed.countP isScanF ≤ 1) (hm : Fr.mainLoop ∉ pushed) : HPos pushed rest :=
  fun _ => ⟨hr, hc, fun pre post he => absurd (by rw [he]; simp) hm⟩

/-- Nothing follows the only `mainLoop` of a stack ending in `mainLoop`. -/
theorem post_nil : ∀ (l pre post : List Fr), Fr.mainLoop ∉ l →
    l ++ [Fr.mainLoop] = pre ++ Fr.mainLoop :: post → post = []
  | [], pre, post, _, h => by
    cases pre with
    | nil => simp at h; exact h
    | cons a pre' =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
      obtain ⟨-, h⟩ := h
      cases pre' <;> simp at h
  | a :: l, pre, post, hl, h => by
    cases pre with
    | nil =>
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
      exact absurd (h.1 ▸ List.mem_cons_self) hl
    | cons b pre' =>
      simp only [List.cons_append, List.cons.injEq] at h
      exact post_nil l pre' post (fun h' => hl (List.mem_cons_of_mem _ h')) h.2

/-- A neutral frame pushing neutral frames (general positional premise). -/
theorem good_neutralG (N Δ : ℕ) (m : Mem) (fr : Fr) (rest pushed : List Fr) (r : Res)
    (hs : m.stk = fr :: rest) (hI : Inv m) (hfr : isNeutral fr = true)
    (hp : ∀ f ∈ pushed, isNeutral f = true ∧ isB f = false)
    (hscan : ∀ x p, Fr.scan x true p ∈ pushed → x < m.map.length)
    (hpos : HPos pushed rest)
    (hst : (resMem r).stk = pushed ++ rest) (hsame : Same1 m (resMem r))
    (htake : ∀ q a wf m2, r ≠ .act (some (false, some q)) a wf m2) :
    FrameGood N Δ m r := by
  obtain ⟨hmap, hab, hsr1, hsr2, hu, hl, hk, hb, hc⟩ := hsame
  have hB : pushed.any isB = true → 1 ≤ m.ex.beta.length := by
    intro h
    exfalso
    have : pushed.any isB = false := List.any_eq_false.mpr (fun f hf => by simp [(hp f hf).2])
    rw [this] at h; exact Bool.false_ne_true h
  obtain ⟨h1, h2, h3⟩ := neutral_good N Δ m (resMem r) fr rest pushed hs hI hfr
    (fun f hf => (hp f hf).1) hst hmap hab hsr1 hsr2 hu hl hk hb hc hB hscan hpos
  refine ⟨h1, h2.le, fun q a wf m2 h => absurd h (htake q a wf m2), fun m2 hm2 f hf => ?_⟩
  subst hm2
  exact h3 f hf

/-- A neutral frame pushing neutral frames of no main traversal. -/
theorem good_neutral1 (N Δ : ℕ) (m : Mem) (fr : Fr) (rest pushed : List Fr) (r : Res)
    (hs : m.stk = fr :: rest) (hI : Inv m) (hfr : isNeutral fr = true)
    (hp : ∀ f ∈ pushed, isNeutral f = true ∧ isB f = false ∧ f ≠ Fr.mainLoop ∧
      isScanF f = false ∧ ∀ x p, f ≠ Fr.scan x true p)
    (hst : (resMem r).stk = pushed ++ rest) (hsame : Same1 m (resMem r))
    (htake : ∀ q a wf m2, r ≠ .act (some (false, some q)) a wf m2) :
    FrameGood N Δ m r :=
  good_neutralG N Δ m fr rest pushed r hs hI hfr (fun f hf => ⟨(hp f hf).1, (hp f hf).2.1⟩)
    (fun x p hx => absurd rfl ((hp _ hx).2.2.2.2 x p))
    (hpos_none pushed rest (fun f hf => ⟨(hp f hf).2.2.1, (hp f hf).2.2.2.1⟩)) hst hsame htake

/-- Alg. 1 l. 4: `scan x true false` finds the unexplored port `p` and calls Explore. -/
theorem good_find (N Δ : ℕ) (m m' : Mem) (x p : ℕ)
    (hs : m.stk = [Fr.scan x true false, Fr.mainLoop]) (hI : Inv m) (hex : ExOK m.map x p)
    (hst : m'.stk = [Fr.cs0 p false, Fr.exStart x p, Fr.mainLoop]) (hsame : Same1 m m') :
    FrameGood N Δ m (.ctl m') := by
  obtain ⟨hmap, hab, hsr1, hsr2, -, -, -, -, -⟩ := hsame
  have hrank : rankA N Δ m' = rankA N Δ m := by
    simp [rankA, iniT, epoch, hs, hst, hmap, hab, hsr1, hsr2, isR4fin, isIni0, isCsT, isIni1,
      isCore, isCs, List.find?_cons]
  have hmem : ∀ f, f ∈ m'.stk → f = Fr.cs0 p false ∨ f = Fr.exStart x p ∨ f = Fr.mainLoop := by
    intro f hf; rw [hst] at hf; simpa using hf
  obtain ⟨hI1, -⟩ := hI
  change Inv m' ∧ rankA N Δ m' ≤ rankA N Δ m ∧ _ ∧ _
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hrank.le, ?_, ?_⟩
  · rw [hmap]; exact hI1
  · rw [hst]; simp [isTop]
  · rw [hst]; simp [csOK, isCs, isCsT, isExStart, isBChk]
  · rw [hst]; simp [isB]
  · intro y q hy; rcases hmem _ hy with h | h | h <;> cases h
  · intro u l hy
    rcases hmem _ hy with h | h | h
    · cases h
    · injection h with h1 h2
      subst h1; subst h2
      rw [hmap]; exact hex
    · cases h
  · rw [hst]; simp [isMid, isBChk]
  · intro j hj; rcases hmem _ hj with h | h | h <;> cases h
  · rw [hst]; simp [isCore, List.countP_cons]
  · intro _
    refine ⟨fun j hj => ?_, fun y hy => ?_, fun f hf => ?_⟩
    · rcases hmem _ hj with h | h | h <;> cases h
    · rcases hmem _ hy with h | h | h <;> cases h
    · rcases hmem _ hf with h | h | h <;> subst h <;> simp [isMid, isCsT, isIni0]
  · rw [hst]; simp [isR4fin]
  · refine ⟨fun h0 => ?_, fun y hy => ?_⟩
    · rcases hmem _ h0 with h | h | h <;> cases h
    · rcases hmem _ hy with h | h | h <;> cases h
  · refine ⟨fun y h hy => ?_, fun pre post hpp => ?_⟩
    · rcases hmem _ hy with h | h | h <;> cases h
    · rw [hst] at hpp
      have := post_nil [Fr.cs0 p false, Fr.exStart x p] pre post (by simp) hpp
      subst this
      simp
  · intro q a wf m2 h; cases h
  · intro m2 hm2 f hf
    cases hm2
    rw [hst] at hf
    simp only [List.head?_cons, Option.some.injEq] at hf
    subst hf
    simp [isCs2]

/-- The new memory of an R4 reset `[r4wake w, r4fin]` keeps `Inv` and has rank `A·P + [abort]`;
given `hold` (the old rank is at least that, see `grab3_hold`), the rank does not rise. -/
theorem good_reset (N Δ : ℕ) (m m' : Mem) (w : Bool) (hI : Inv m)
    (hst : m'.stk = [Fr.r4wake w, Fr.r4fin]) (hmap : m'.map = m.map) (hab : m'.abort = m.abort)
    (hold : cA N Δ * cP N + (if m.abort then 1 else 0) ≤ rankA N Δ m) :
    Inv m' ∧ rankA N Δ m' ≤ rankA N Δ m := by
  have hnew : rankA N Δ m' = cA N Δ * cP N + (if m.abort then 1 else 0) := by
    simp [rankA, hst, hab, isR4fin]
  obtain ⟨hI1, -⟩ := hI
  have hmem : ∀ f, f ∈ m'.stk → f = Fr.r4wake w ∨ f = Fr.r4fin := by
    intro f hf; rw [hst] at hf; simpa using hf
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, by rw [hnew]; exact hold⟩
  · rw [hmap]; exact hI1
  · rw [hst]; simp [isTop]
  · rw [hst]; simp [csOK, isCs]
  · rw [hst]; simp [isB]
  · intro x p hx; rcases hmem _ hx with h | h <;> cases h
  · intro u l hx; rcases hmem _ hx with h | h <;> cases h
  · rw [hst]; simp [isMid, isBChk]
  · intro j hj; rcases hmem _ hj with h | h <;> cases h
  · rw [hst]; simp [isCore]
  · intro _
    refine ⟨fun j hj => ?_, fun x hx => ?_, fun f hf => ?_⟩
    · rcases hmem _ hj with h | h <;> cases h
    · rcases hmem _ hx with h | h <;> cases h
    · rcases hmem _ hf with h | h <;> subst h <;> simp [isMid, isCsT, isIni0]
  · rw [hst]; simp [isCs]
  · refine ⟨fun h0 => ?_, fun x hx => ?_⟩
    · rcases hmem _ h0 with h | h <;> cases h
    · rcases hmem _ hx with h | h <;> cases h
  · refine ⟨fun x h hx => ?_, fun pre post hpp => ?_⟩
    · rcases hmem _ hx with h | h <;> cases h
    · have : Fr.mainLoop ∈ m'.stk := by rw [hpp]; simp
      rcases hmem _ this with h | h <;> cases h

/-- Alg. 5 l. 4: at `grab3` with a storeroom unknown (`¬ (sr1 ∧ sr2)`) and no reset `r4fin`
pending below, the rank is at least `E = A·P + 1` (its `E·[a storeroom unknown]` term), hence at
least `A·P + [abort]`, the rank of the reset started there (`good_reset`). -/
theorem grab3_hold (N Δ : ℕ) (m : Mem) (rest : List Fr) (hs : m.stk = Fr.grab3 :: rest)
    (hnot : ¬ (m.sr1 = true ∧ m.sr2 = true)) (hc : Fr.r4fin ∉ rest) :
    cA N Δ * cP N + (if m.abort then 1 else 0) ≤ rankA N Δ m := by
  have hr4 : m.stk.any isR4fin = false := by
    rw [hs]
    apply List.any_eq_false.mpr
    intro f hf h
    cases f <;> simp [isR4fin] at h
    · exact hc (by simpa using hf)
  unfold rankA
  rw [hr4]
  simp only [Bool.false_eq_true, ↓reduceIte]
  have hsr' : ¬ ((m.sr1 && m.sr2) = true) := fun h => hnot (by simpa using h)
  simp only [hsr', Bool.false_eq_true, ↓reduceIte]
  rw [cE]
  generalize cA N Δ * cP N = X
  split_ifs <;> omega

/-- R4 (p. 35): every node of the reset map `resetMap mp` (only the homebase, all ports
unexplored) has `ports.length = deg`, the first clause of `Inv`. Used by `good_r4fin`. -/
theorem resetMap_shape (mp : List NodeRec) : ∀ nd ∈ resetMap mp, nd.ports.length = nd.deg := by
  cases mp <;> simp [resetMap]

/-- R4 (p. 35): the reset frame `r4fin` clears the map and restarts the main loop. -/
theorem good_r4fin (N Δ : ℕ) (m m' : Mem) (hr : m.stk.any isR4fin = true)
    (hst : m'.stk = [Fr.mainLoop]) (hmap : m'.map = resetMap m.map) (hab : m'.abort = m.abort)
    (hsr1 : m'.sr1 = true) (hsr2 : m'.sr2 = true) : FrameGood N Δ m (.ctl m') := by
  have hnew : rankA N Δ m' = cA N Δ * cP N + (if m.abort then 1 else 0) := by
    simp [rankA, iniT, epoch, hst, hmap, hab, hsr1, hsr2, nzc_resetMap, isR4fin, isIni0, isCsT,
      isIni1, isCore]
  have hold : rankA N Δ m = cA N Δ * cP N + (if m.abort then 1 else 0) := by
    simp [rankA, hr]
  have hmem : ∀ f, f ∈ m'.stk → f = Fr.mainLoop := by
    intro f hf; rw [hst] at hf; simpa using hf
  change Inv m' ∧ rankA N Δ m' ≤ rankA N Δ m ∧ _ ∧ _
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, by rw [hnew, hold], ?_, ?_⟩
  · rw [hmap]; exact resetMap_shape _
  · rw [hst]; simp
  · rw [hst]; simp [csOK, isCs]
  · rw [hst]; simp [isB]
  · intro x p hx; cases hmem _ hx
  · intro u l hx; cases hmem _ hx
  · rw [hst]; simp [isMid, isBChk]
  · intro j hj; cases hmem _ hj
  · rw [hst]; simp [isCore]
  · intro _
    refine ⟨fun j hj => ?_, fun x hx => ?_, fun f hf => ?_⟩
    · cases hmem _ hj
    · cases hmem _ hx
    · rw [hmem _ hf]; simp [isMid, isCsT, isIni0]
  · rw [hst]; simp [isCs]
  · refine ⟨fun h0 => ?_, fun x hx => ?_⟩
    · cases hmem _ h0
    · cases hmem _ hx
  · refine ⟨fun x h hx => ?_, fun pre post hpp => ?_⟩
    · cases hmem _ hx
    · rw [hst] at hpp
      have := post_nil [] pre post (by simp) hpp
      subst this
      simp
  · intro q a wf m2 h; cases h
  · intro m2 hm2 f hf
    cases hm2
    rw [hst] at hf
    simp only [List.head?_cons, Option.some.injEq] at hf
    subst hf
    simp [isCs2]

/-- **Lemma 6 (p. 40), frames of group 1.** If the stack `fr :: rest` is `Good` (hub #3181), the
memory satisfies `Inv` and `FirstOK`, and `frGroup fr = 1` (mainLoop, home, route, scan, cs3,
grab0–grab3, sus0–sus5, wk0, wk1, r4go, r4take, r4grab, r4wake, r4fin), then the frame run on the
stack `rest` gives a `FrameGood` result: `Inv` is kept, `rankA` does not rise, it drops at a port
take, and no control result has `cs2` or `vBack 0` on top. `Good` fixes the frames below
`mainLoop`, `scan` and `r4fin`; the cases are `good_neutralG`/`good_neutral1` for frames the rank
does not see, `good_find` (Alg. 1 l. 4), `good_reset` with `grab3_hold` (Alg. 5 l. 4) and
`good_r4fin` (R4, p. 35). The hypothesis `hF` is not used by these frames; it is part of the
common signature of the per-group lemmas. -/
theorem step1_good_main (N Δ : ℕ) (v : NView) (m : Mem) (fr : Fr) (rest : List Fr)
    (hs : m.stk = fr :: rest) (hgood : TokensInterpreterHalts.Good m.stk) (hI : Inv m) (hF : FirstOK N Δ v m) (hg : frGroup fr = 1) :
    FrameGood N Δ m (step1 N Δ v { m with stk := rest } fr) := by
  have hctx : TokensInterpreterHalts.Ctx fr rest := by rw [hs] at hgood; exact hgood
  cases fr
  all_goals first
    | (exfalso; simp [frGroup] at hg; done)
    | skip
  case mainLoop =>
    simp only [TokensInterpreterHalts.Ctx] at hctx
    subst hctx
    simp only [step1]
    exact good_neutralG N Δ m _ [] [Fr.home, Fr.scan 0 false false, Fr.mainLoop] _ hs hI rfl
      (by simp [isNeutral, isB]) (by simp)
      (fun _ => ⟨by simp, by simp [isScanF, List.countP_cons], fun pre post he f hf => by
        rw [post_nil [Fr.home, Fr.scan 0 false false] pre post (by simp) he] at hf
        simp at hf⟩)
      rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (by intro _ _ _ _ h; cases h)
  case home =>
    simp only [step1]
    split
    · exact good_neutral1 N Δ m _ rest [] _ hs hI rfl (by simp) rfl
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (by intro _ _ _ _ h; cases h)
    · exact good_neutral1 N Δ m _ rest [Fr.home] _ hs hI rfl
        (by simp [isNeutral, isB, isScanF]) rfl
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (by intro _ _ _ _ h; cases h)
  case route ps =>
    cases ps with
    | nil =>
      exact good_neutral1 N Δ m _ rest [] _ hs hI rfl (by simp) rfl
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (by intro _ _ _ _ h; cases h)
    | cons q ps =>
      exact good_neutral1 N Δ m _ rest [Fr.route ps] _ hs hI rfl
        (by simp [isNeutral, isB, isScanF]) rfl
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (by intro _ _ _ _ h; cases h)
  case scan x here prog =>
    simp only [TokensInterpreterHalts.Ctx] at hctx
    rcases hctx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · cases here
      · simp only [step1, Bool.not_false, ↓reduceIte]
        split_ifs with h1
        · exact good_neutral1 N Δ m _ _ [] _ hs hI rfl (by simp) rfl
            ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (by intro _ _ _ _ h; cases h)
        · exact good_neutralG N Δ m _ _ [Fr.route _, Fr.scan x true true] _ hs hI rfl
            (by simp [isNeutral, isB])
            (by intro y p hy; simp at hy; obtain ⟨rfl, -⟩ := hy; simp at h1; omega)
            (hpos_none _ _ (by simp [isScanF]))
            rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (by intro _ _ _ _ h; cases h)
      · simp only [step1, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        split
        · exact good_neutral1 N Δ m _ _ [Fr.home] _ hs hI rfl
            (by simp [isNeutral, isB, isScanF]) rfl
            ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (by intro _ _ _ _ h; cases h)
        · exact good_neutral1 N Δ m _ _ [Fr.home, Fr.scan (x + 1) false true] _ hs hI rfl
            (by simp [isNeutral, isB, isScanF]) rfl
            ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (by intro _ _ _ _ h; cases h)
    · cases here
      · simp only [step1, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
        split_ifs with h1 h2
        · exact good_neutral1 N Δ m _ _ [] _ hs hI rfl (by simp) rfl
            ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (by intro _ _ _ _ h; cases h)
        · exact good_neutral1 N Δ m _ _ [Fr.home, Fr.sus0] _ hs hI rfl
            (by simp [isNeutral, isB, isScanF]) rfl
            ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (by intro _ _ _ _ h; cases h)
        · exact good_neutralG N Δ m _ _ [Fr.route _, Fr.scan x true false] _ hs hI rfl
            (by simp [isNeutral, isB])
            (by intro y p hy; simp at hy; obtain ⟨rfl, -⟩ := hy; simp at h1; omega)
            (hpos_ml _ _ (by simp [isCore, isIni1, isScanF]) (by simp [isScanF]) (by simp))
            rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (by intro _ _ _ _ h; cases h)
      · simp only [step1, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        split
        · next p hp =>
          have hx : x < m.map.length := hI.2.2.2.2.1 x false (by rw [hs]; simp)
          have hmem := List.mem_of_find?_eq_some hp
          have hpred := List.find?_some hp
          simp at hmem hpred
          have hlen : (nodeAt m.map x).ports.length = (nodeAt m.map x).deg := by
            rw [nodeAt_eq _ _ hx]; exact hI.1 _ (List.getElem_mem hx)
          exact good_find N Δ m _ x p hs hI ⟨hx, by omega, hpred.1⟩ rfl
            ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        · exact good_neutralG N Δ m _ _ [Fr.home, Fr.scan (x + 1) false false] _ hs hI rfl
            (by simp [isNeutral, isB]) (by simp)
            (hpos_ml _ _ (by simp [isCore, isIni1, isScanF]) (by simp [isScanF]) (by simp))
            rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (by intro _ _ _ _ h; cases h)
  case cs3 l =>
    exact good_neutral1 N Δ m _ rest [] _ hs hI rfl (by simp) rfl
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (by intro _ _ _ _ h; cases h)
  case grab0 =>
    simp only [step1]
    split_ifs
    · exact good_neutral1 N Δ m _ rest [] _ hs hI rfl (by simp) rfl
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (by intro _ _ _ _ h; cases h)
    · exact good_neutral1 N Δ m _ rest [] _ hs hI rfl (by simp) rfl
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (by intro _ _ _ _ h; cases h)
    · exact good_neutral1 N Δ m _ rest [Fr.grab1] _ hs hI rfl
        (by simp [isNeutral, isB, isScanF]) rfl
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (by intro _ _ _ _ h; cases h)
  case grab1 =>
    simp only [step1]
    split_ifs
    · exact good_neutral1 N Δ m _ rest [] _ hs hI rfl (by simp) rfl
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (by intro _ _ _ _ h; cases h)
    · exact good_neutral1 N Δ m _ rest [Fr.grab2] _ hs hI rfl
        (by simp [isNeutral, isB, isScanF]) rfl
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (by intro _ _ _ _ h; cases h)
  case grab2 =>
    simp only [step1]
    split_ifs
    · exact good_neutral1 N Δ m _ rest [] _ hs hI rfl (by simp) rfl
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (by intro _ _ _ _ h; cases h)
    · exact good_neutral1 N Δ m _ rest [Fr.grab3] _ hs hI rfl
        (by simp [isNeutral, isB, isScanF]) rfl
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (by intro _ _ _ _ h; cases h)
  case grab3 =>
    simp only [step1]
    split_ifs
    all_goals first
      | exact good_neutral1 N Δ m _ rest [] _ hs hI rfl (by simp) rfl
          ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (by intro _ _ _ _ h; cases h)
      | exact good_neutral1 N Δ m _ rest [Fr.grab0] _ hs hI rfl
          (by simp [isNeutral, isB, isScanF]) rfl
          ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (by intro _ _ _ _ h; cases h)
      | (have hnot : ¬ (m.sr1 = true ∧ m.sr2 = true) := by
           rintro ⟨a, b⟩; simp_all [primP]
         have hc' : Fr.r4fin ∉ rest := by
           intro h; simp_all
         obtain ⟨i1, i2⟩ := good_reset N Δ m { m with stk := [Fr.r4wake (hasWake rest), Fr.r4fin] } (hasWake rest) hI
           rfl rfl rfl
           (grab3_hold N Δ m rest hs hnot hc')
         exact (⟨i1, i2, fun _ _ _ _ h => (by cases h), fun _ h => (by cases h)⟩ :
           FrameGood N Δ m (.act (some (false, none)) .wait [] { m with stk := [Fr.r4wake (hasWake rest), Fr.r4fin] })))
  case sus0 =>
    simp only [step1]
    split_ifs
    · exact good_neutral1 N Δ m _ rest [Fr.sus0] _ hs hI rfl
        (by simp [isNeutral, isB, isScanF]) rfl
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (by intro _ _ _ _ h; cases h)
    · split
      · exact good_neutral1 N Δ m _ rest [Fr.sus0] _ hs hI rfl
          (by simp [isNeutral, isB, isScanF]) rfl
          ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (by intro _ _ _ _ h; cases h)
      · exact good_neutral1 N Δ m _ rest [Fr.sus1] _ hs hI rfl
          (by simp [isNeutral, isB, isScanF]) rfl
          ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (by intro _ _ _ _ h; cases h)
  case sus1 =>
    exact good_neutral1 N Δ m _ rest [Fr.sus2] _ hs hI rfl
      (by simp [isNeutral, isB, isScanF]) rfl
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (by intro _ _ _ _ h; cases h)
  case sus2 =>
    simp only [step1]
    split_ifs
    · exact good_neutral1 N Δ m _ rest [Fr.grab0] _ hs hI rfl
        (by simp [isNeutral, isB, isScanF]) rfl
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (by intro _ _ _ _ h; cases h)
    · exact good_neutral1 N Δ m _ rest [Fr.scan 0 false true, Fr.sus3] _ hs hI rfl
        (by simp [isNeutral, isB, isScanF]) rfl
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (by intro _ _ _ _ h; cases h)
    · exact good_neutral1 N Δ m _ rest [Fr.sus5] _ hs hI rfl
        (by simp [isNeutral, isB, isScanF]) rfl
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (by intro _ _ _ _ h; cases h)
  case sus3 =>
    simp only [step1]
    split_ifs
    · exact good_neutral1 N Δ m _ rest [Fr.grab0] _ hs hI rfl
        (by simp [isNeutral, isB, isScanF]) rfl
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (by intro _ _ _ _ h; cases h)
    · exact good_neutral1 N Δ m _ rest [Fr.sus4] _ hs hI rfl
        (by simp [isNeutral, isB, isScanF]) rfl
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (by intro _ _ _ _ h; cases h)
  case sus4 =>
    simp only [step1]
    split_ifs
    all_goals first
      | exact good_neutral1 N Δ m _ rest [Fr.grab0] _ hs hI rfl
          (by simp [isNeutral, isB, isScanF]) rfl
          ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (by intro _ _ _ _ h; cases h)
      | exact good_neutral1 N Δ m _ rest [Fr.sus4] _ hs hI rfl
          (by simp [isNeutral, isB, isScanF]) rfl
          ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (by intro _ _ _ _ h; cases h)
  case sus5 =>
    simp only [step1]
    split_ifs
    · exact good_neutral1 N Δ m _ rest [Fr.sus5] _ hs hI rfl
        (by simp [isNeutral, isB, isScanF]) rfl
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (by intro _ _ _ _ h; cases h)
    · exact good_neutral1 N Δ m _ rest [] _ hs hI rfl (by simp) rfl
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (by intro _ _ _ _ h; cases h)
  case wk0 =>
    simp only [step1]
    split_ifs
    · exact good_neutral1 N Δ m _ rest [] _ hs hI rfl (by simp) rfl
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (by intro _ _ _ _ h; cases h)
    · exact good_neutral1 N Δ m _ rest [Fr.wk1] _ hs hI rfl
        (by simp [isNeutral, isB, isScanF]) rfl
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (by intro _ _ _ _ h; cases h)
  case wk1 =>
    simp only [step1]
    split_ifs
    · exact good_neutral1 N Δ m _ rest [] _ hs hI rfl (by simp) rfl
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (by intro _ _ _ _ h; cases h)
    · exact good_neutral1 N Δ m _ rest [Fr.route _, Fr.home, Fr.grab0] _ hs hI rfl
        (by simp [isNeutral, isB, isScanF]) rfl
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (by intro _ _ _ _ h; cases h)
  case r4go w =>
    simp only [step1]
    split_ifs
    · exact good_neutral1 N Δ m _ rest
        [Fr.home, Fr.route [1], Fr.r4take, Fr.home, Fr.r4grab w] _ hs hI rfl
        (by simp [isNeutral, isB, isScanF]) rfl
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (by intro _ _ _ _ h; cases h)
    · exact good_neutral1 N Δ m _ rest [Fr.home, Fr.r4grab w] _ hs hI rfl
        (by simp [isNeutral, isB, isScanF]) rfl
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (by intro _ _ _ _ h; cases h)
  case r4take =>
    simp only [step1]
    split_ifs
    · exact good_neutral1 N Δ m _ rest [] _ hs hI rfl (by simp) rfl
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (by intro _ _ _ _ h; cases h)
    · exact good_neutral1 N Δ m _ rest [] _ hs hI rfl (by simp) rfl
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (by intro _ _ _ _ h; cases h)
  case r4grab w =>
    simp only [step1]
    split_ifs
    · exact good_neutral1 N Δ m _ rest [Fr.grab0, Fr.r4wake w] _ hs hI rfl
        (by simp [isNeutral, isB, isScanF]) rfl
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (by intro _ _ _ _ h; cases h)
    · exact good_neutral1 N Δ m _ rest [Fr.r4wake w] _ hs hI rfl
        (by simp [isNeutral, isB, isScanF]) rfl
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (by intro _ _ _ _ h; cases h)
  case r4wake w =>
    simp only [step1]
    split_ifs
    · exact good_neutral1 N Δ m _ rest [Fr.home, Fr.wk0] _ hs hI rfl
        (by simp [isNeutral, isB, isScanF]) rfl
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (by intro _ _ _ _ h; cases h)
    · exact good_neutral1 N Δ m _ rest [] _ hs hI rfl (by simp) rfl
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (by intro _ _ _ _ h; cases h)
  case r4fin =>
    simp only [step1]
    exact good_r4fin N Δ m _ (by rw [hs]; simp [isR4fin]) rfl rfl rfl rfl rfl

/-- Strategy-17 checks: the #3332 counterexample stack `[scan 0 true false, r4fin]` and the #3334
one (`r4fin` below `bGo`) are not `Good`. -/
example : ¬ TokensInterpreterHalts.Good [.scan 0 true false, .r4fin] := by
  simp [TokensInterpreterHalts.Good, TokensInterpreterHalts.Ctx]
example (j lp : ℕ) (r : List Fr) (h : r ≠ [.mainLoop]) : ¬ TokensInterpreterHalts.Good (.bGo j lp :: r) := by
  simp [TokensInterpreterHalts.Good, TokensInterpreterHalts.Ctx, h]

end MobilityMatters.Survey.BlackHoleSearch.TokensProtocolAgentRankMain
