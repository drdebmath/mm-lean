module

public import MobilityMatters.Survey.BlackHoleSearch.Shared.Helpers14
public import MobilityMatters.Survey.BlackHoleSearch.TokensFMovesInv

@[expose] public section

/-!
# `dobrevProtocolF`, Lemma 9 invariant: main-loop frames keep it (hub #3364 split)

Source: Dobrev, Flocchini, Královič, Santoro, TCS 472 (2013): Alg. 1 (p. 32), R1 (p. 32), Lemma 9's proof
(p. 40). Frames `mainLoop, home, route, scan` interpreted by `TokensProtocolFaithful.step1F` keep the location-typed
invariant `TokensFMovesInv.AgOK` (`StepPresF`: a `.ctl` result is `AgOK`, an `.act` result is
`AgOKB` and every move is valid and is the cautious step, a `SafeStep`, or Grab-Token l. 4).
Any view consistent with the location (any tokens, any carried count). If a statement is false
for these frames, post the counterexample memory: the invariant (`FPre`/`FExit` of the frame)
is to be corrected in `TokensFMovesInv` by its holder, not worked around.

Proof (against the invariant as corrected on 11 Dec 2026 by #3366: `StkOK _ [] = False`,
`AgOK` carries the R-G grammar `Good`). With a main-loop frame on top, `KnowsSr` gives a known
storeroom and `AbortCtx` gives `abort = false`. `home` moves back along the trace (`TraceBack`:
the reverse link leads to a node other than Bh); `route` moves along its typed walk (`SWalk`);
`scan` routes along the safe spanning tree (`TreeSound`: `pathSteps` is a walk from H avoiding Bh,
`path_ok`), pushes the cautious step `cs0 p false` above `exStart x p` at the map node `x`, or
returns home. The stack typing below a popped frame comes from `StkOK` (the frames below do not
read `stk`, `trace`, `flag`, `pending`: `stkOK_same`); the stack shape from `Good`.

| source | Lean name | status |
|---|---|---|
| Alg. 1 (p. 32) | `stepPresF_main` | PROVED |
| R1 / trace walk back to H | `back_step`, `entryOK_step` (`Shared/Helpers14`) | PROVED |
| safe tree path (Alg. 1 l. 3, p. 32) | `path_ok` | PROVED |
-/

namespace MobilityMatters.Survey.BlackHoleSearch.TokensFStepMain
open MobilityMatters.Assemble.BlackHole
open MobilityMatters.Papers.BlackHoleModel hiding Protocol
open TokenPlaces TokensProtocolImplementation TokensProtocolFaithful TokensFMovesInv TokensFStep

/-! ## Ports and links -/

/-- If the trace `s :: t` reads back from `z` (`TraceBack`, R1 / Alg. 1 walk back to H), the
back port `s.2` of its head record is a valid port of `z` and leads to the previous node, which
is not Bh. This is the move of `home` (Alg. 1, back along the trace). -/
theorem back_step {w : GraphInst} {b z : Fin w.n} {s : ℕ × ℕ} {t : List (ℕ × ℕ)}
    (h : TokensProtocolTraceSound.TraceBack w b z (s :: t)) :
    s.2 < w.G.degree z ∧ nb w z s.2 ≠ b := by
  obtain ⟨y, o, -, ho, hyz, hr, hyb, -⟩ := h
  subst hyz
  have hv := w.G.rev_valid y o ho
  rw [← hr]
  refine ⟨hv, ?_⟩
  rw [nb_eq hv]
  simpa [w.G.rev_spec y o ho] using hyb

/-! ## Walks -/

/-- A walk through `a ++ c` from `z` is safe iff the walk through `a` from `z` is safe and the
walk through `c` from its end node `walkN w z a` is safe. Used in `path_ok`. -/
theorem swalk_append {w : GraphInst} {b : Fin w.n} (m : Mem) : ∀ (z : Fin w.n) (a c : List ℕ),
    SWalk w b m z (a ++ c) ↔ SWalk w b m z a ∧ SWalk w b m (walkN w z a) c
  | z, [], c => by simp [SWalk, walkN]
  | z, p :: a, c => by
    simp only [List.cons_append, SWalk, swalk_append m (nb w z p) a c, and_assoc, walkN,
      List.foldl_cons]

/-- Appending one port `p` to a walk moves one more step, through `p`, from its end node.
Used in `path_ok`. -/
theorem walkN_concat (w : GraphInst) (z : Fin w.n) (a : List ℕ) (p : ℕ) :
    walkN w z (a ++ [p]) = nb w (walkN w z a) p := by
  simp [walkN, List.foldl_append]

/-- The node of the location reached by `walkL` is the node reached by `walkN` from the
start node: entry ports and trace do not change where a walk ends. Used for `FExit (.route _)`
in the `scan` case of `stepPresF_main`. -/
theorem walkL_z (w : GraphInst) : ∀ (l : Loc w) (ps : List ℕ), (walkL w l ps).z = walkN w l.z ps
  | _, [] => rfl
  | l, p :: ps => walkL_z w (stepL w l p) ps

/-- Under `TreeSound` (with placement `φ`, `φ 0 = H`), for a map node `x < mp.length` and fuel
`f ≥ x`, the ports of `pathSteps mp f x` (the safe-tree path of Alg. 1 l. 3, p. 32, along the
`par` links) form an `SWalk` from `φ 0` (every step valid and not into Bh, for any memory `m`)
ending at `φ x`. Proved by induction on the fuel through the parent `(nodeAt mp x).par.1 < x`. -/
theorem path_ok {w : GraphInst} {b : Fin w.n} (mp : List NodeRec) (φ : ℕ → Fin w.n)
    (hT : TreeSound w b mp φ) (m : Mem) : ∀ (f x : ℕ), x < mp.length → x ≤ f →
    SWalk w b m (φ 0) ((pathSteps mp f x).map Prod.fst) ∧
      walkN w (φ 0) ((pathSteps mp f x).map Prod.fst) = φ x
  | 0, x, _, hxf => by
    obtain rfl : x = 0 := by omega
    simp [pathSteps, SWalk, walkN]
  | f + 1, x, hx, hxf => by
    by_cases h0 : x = 0
    · subst h0
      simp [pathSteps, SWalk, walkN]
    · obtain ⟨hp1, hp2, hp3, -⟩ := hT.2.2 x (Nat.pos_of_ne_zero h0) hx
      obtain ⟨ih1, ih2⟩ := path_ok mp φ hT m f (nodeAt mp x).par.1 (by omega) (by omega)
      simp only [pathSteps, h0, ↓reduceIte, List.map_append, List.map_cons, List.map_nil]
      refine ⟨(swalk_append m _ _ _).2 ⟨ih1, ?_⟩, ?_⟩
      · rw [ih2]
        refine ⟨⟨hp2, Or.inl ?_⟩, trivial⟩
        rw [hp3]
        exact (hT.2.1 x hx).1
      · rw [walkN_concat, ih2]
        exact hp3

/-! ## The cautious step is never directly below `home` or `route` -/

/-- Under the R-G grammar (`Good (.home :: r)`, i.e. `HomeCtx r`), no stack allowed below
`home` has `cs0` on top, so `TopCtx` holds trivially for `r`, the stack left when `home` pops
(for any memory, placement and location). -/
theorem topCtx_home {w : GraphInst} {M : Mem} {φ : ℕ → Fin w.n} {l : Loc w} {r : List Fr}
    (h : TokensInterpreterGoodIni.Good (.home :: r)) : TopCtx w M φ l r := by
  have h' : TokensInterpreterGoodIni.HomeCtx r := h
  rcases h' with ⟨_, _, _, rfl, -⟩ | ⟨_, rfl, -⟩ | ⟨_, rfl, -⟩ | ⟨_, rfl⟩ | rfl | rfl | ⟨_, rfl⟩ |
    ⟨_, rfl⟩ | rfl | ⟨_, rfl⟩ | rfl | ⟨_, _, rfl⟩ | ⟨_, rfl⟩ <;>
    trivial

/-- Under the R-G grammar (`Good (.route ps :: r)`, i.e. `RouteCtx r`), no stack allowed below
`route ps` has `cs0` on top, so `TopCtx` holds trivially for `r`, the stack left when `route`
pops or is replaced (for any memory, placement and location). -/
theorem topCtx_route {w : GraphInst} {M : Mem} {φ : ℕ → Fin w.n} {l : Loc w} {r : List Fr}
    {ps : List ℕ} (h : TokensInterpreterGoodIni.Good (.route ps :: r)) : TopCtx w M φ l r := by
  have h' : TokensInterpreterGoodIni.RouteCtx r := h
  rcases h' with ⟨_, _, rfl, -⟩ | ⟨_, rfl, -⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | rfl | rfl | rfl | ⟨_, rfl⟩ <;>
    trivial

/-! ## The frame step -/

/-- **The main-loop frames keep the invariant** (Alg. 1, p. 32; R1 and Lemma 9's proof, p. 40):
for `b ≠ H` and every frame `f` with `grpMain f` (`mainLoop`, `home`, `route`, `scan`),
`StepPresF w b N Δ f`. A `.ctl` result is `AgOK`; every move (`home` back along the trace,
`route` along a `SWalk`) is a `SafeStep` and its arrival is `AgOKB`. -/
theorem stepPresF_main (w : GraphInst) (b : Fin w.n) (hb : b ≠ w.h) (N Δ : ℕ) (f : Fr)
    (hf : grpMain f = true) : StepPresF w b N Δ f := by
  intro z e m rest v hok htb hstk _ _
  obtain ⟨hzb, hE, hg, hks, hac, φ, hts, hst, -⟩ := hok
  rw [hstk] at hg hst
  have hsr : m.sr1 = true ∨ m.sr2 = true := by
    by_contra hc
    simp only [not_or, Bool.not_eq_true] at hc
    have h1 := (hks hc.1 hc.2).1 f (by rw [hstk]; exact List.mem_cons_self ..)
    cases f <;> simp [grpMain, iniFr] at hf h1
  have hab : m.abort = false := by
    cases h : m.abort
    · rfl
    · obtain ⟨f', r', h1, h2⟩ := hac h
      rw [hstk] at h1
      simp only [List.cons.injEq] at h1
      obtain ⟨rfl, rfl⟩ := h1
      cases f <;> simp [grpMain, abortFr] at hf h2
  cases f
  case mainLoop =>
    have hr : rest = [] := hg
    subst hr
    change ResOK w b z e (.ctl (push { m with stk := [] } [.home, .scan 0 false false, .mainLoop]))
    refine agOK_mk hzb hE ?_ hsr hab φ hts ?_ ?_
    · simp [push, TokensInterpreterGoodIni.Good, TokensInterpreterGoodIni.Ctx,
        TokensInterpreterGoodIni.HomeCtx]
    · simp [push, StkOK, FPre, FExit]
    · simp [push, TopCtx]
  case home =>
    change ResOK w b z e (step1 N Δ v { m with stk := rest } .home)
    obtain ⟨-, hex⟩ := hst
    rcases htr : m.trace with _ | ⟨s, t⟩
    · have hz : z = w.h := by rw [htr] at htb; exact htb
      have hG : TokensInterpreterGoodIni.Good rest := by
        have := TokensInterpreterGoodIni.good_step N Δ v { m with stk := rest } .home hg
        simpa [step1, htr, TokensInterpreterGoodIni.resMem] using this
      simp only [step1]
      refine agOK_mk hzb hE hG hsr hab φ hts ?_ (topCtx_home hg)
      exact (stkOK_same (m2 := m) (by exact ⟨rfl, rfl, rfl, rfl, rfl⟩) φ rest _).2 (hex _ ⟨hz, rfl⟩)
    · rw [htr] at htb
      obtain ⟨hp, hnb⟩ := back_step htb
      simp only [step1, push]
      refine ⟨fun h => (by cases h), ?_⟩
      intro q hq
      cases hq
      refine ⟨hp, Or.inr (Or.inl ⟨hp, Or.inl hnb⟩), fun hnb' => ?_⟩
      refine agOKB_move (e := e) hp hzb hnb' hg hsr hab φ hts ?_ trivial
      exact ⟨trivial, fun l' hl' => (stkOK_same (m2 := m) (by exact ⟨rfl, rfl, rfl, rfl, rfl⟩) φ rest l').2 (hex l' hl')⟩
  case route ps =>
    change ResOK w b z e (step1 N Δ v { m with stk := rest } (.route ps))
    obtain ⟨hpre, hex⟩ := hst
    cases ps with
    | nil =>
      have hG : TokensInterpreterGoodIni.Good rest := by
        have := TokensInterpreterGoodIni.good_step N Δ v { m with stk := rest } (.route []) hg
        simpa [step1, TokensInterpreterGoodIni.resMem] using this
      simp only [step1]
      refine agOK_mk hzb hE hG hsr hab φ hts ?_ (topCtx_route hg)
      exact (stkOK_same (m2 := m) (by exact ⟨rfl, rfl, rfl, rfl, rfl⟩) φ rest _).2 (hex _ rfl)
    | cons p ps =>
      obtain ⟨⟨hp, hsafe⟩, hsw⟩ := hpre
      have hG : TokensInterpreterGoodIni.Good (.route ps :: rest) := by
        have := TokensInterpreterGoodIni.good_step N Δ v { m with stk := rest } (.route (p :: ps)) hg
        simpa [step1, push, TokensInterpreterGoodIni.resMem] using this
      simp only [step1, push]
      refine ⟨fun h => (by cases h), ?_⟩
      intro q hq
      cases hq
      refine ⟨hp, Or.inr (Or.inl ⟨hp, hsafe⟩), fun hnb => ?_⟩
      refine agOKB_move (e := e) hp hzb hnb hG hsr hab φ hts ?_ trivial
      exact ⟨(swalk_same (by rfl) (by rfl) _ _).1 hsw,
        fun l' hl' => (stkOK_same (m2 := m) (by exact ⟨rfl, rfl, rfl, rfl, rfl⟩) φ rest l').2 (hex l' hl')⟩
  case scan x here prog =>
    change ResOK w b z e (step1 N Δ v { m with stk := rest } (.scan x here prog))
    obtain ⟨hpre, -⟩ := hst
    have hctx : (prog = true ∧ rest = [.sus3, .mainLoop]) ∨ (prog = false ∧ rest = [.mainLoop]) :=
      hg
    rcases hctx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> cases here
    -- prog = true, here = false
    · have hH : z = w.h ∧ m.trace = [] := hpre
      by_cases hx : m.map.length ≤ x
      · simp only [step1, Bool.not_false, hx, ↓reduceIte]
        refine agOK_mk hzb hE (by simp [TokensInterpreterGoodIni.Good,
          TokensInterpreterGoodIni.Ctx]) hsr hab φ hts ?_ (by simp [TopCtx])
        simpa [StkOK, FPre, FExit, HomeAt] using hH
      · simp only [step1, Bool.not_false, hx, ↓reduceIte, push]
        obtain ⟨hsw, hwN⟩ := path_ok m.map φ hts { m with stk := [] } m.map.length x
          (by omega) (by omega)
        refine agOK_mk hzb hE (by simp [TokensInterpreterGoodIni.Good,
          TokensInterpreterGoodIni.Ctx, TokensInterpreterGoodIni.RouteCtx]) hsr hab φ hts ?_
          (by simp [TopCtx])
        have hz0 : z = φ 0 := hH.1.trans hts.1.symm
        refine ⟨by rw [hz0]; exact (swalk_same (by rfl) (by rfl) _ _).1 hsw, fun l' hl' => ?_⟩
        refine ⟨⟨show x < m.map.length by omega, ?_⟩, fun l'' hl'' => ?_⟩
        · rw [hl', walkL_z]
          show walkN w z _ = φ x
          rw [hz0]; exact hwN
        · simpa [StkOK, FPre, FExit, HomeAt] using hl''
    -- prog = true, here = true
    · have hpx : x < m.map.length ∧ z = φ x := hpre
      simp only [step1, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      split
      · simp only [push]
        refine agOK_mk hzb hE (by simp [TokensInterpreterGoodIni.Good,
          TokensInterpreterGoodIni.Ctx, TokensInterpreterGoodIni.HomeCtx]) hsr hab φ hts ?_
          (by simp [TopCtx])
        simp [StkOK, FPre, FExit]
      · simp only [push]
        refine agOK_mk hzb hE (by simp [TokensInterpreterGoodIni.Good,
          TokensInterpreterGoodIni.Ctx, TokensInterpreterGoodIni.HomeCtx]) hsr hab φ hts ?_
          (by simp [TopCtx])
        simp [StkOK, FPre, FExit]
    -- prog = false, here = false
    · have hH : z = w.h ∧ m.trace = [] := hpre
      by_cases hx : m.map.length ≤ x
      · simp only [step1, Bool.not_false, hx, ↓reduceIte, Bool.false_eq_true]
        split
        · trivial
        · simp only [push]
          refine agOK_mk hzb hE (by simp [TokensInterpreterGoodIni.Good,
            TokensInterpreterGoodIni.Ctx, TokensInterpreterGoodIni.HomeCtx]) hsr hab φ hts ?_
            (by simp [TopCtx])
          simp [StkOK, FPre, FExit]
      · simp only [step1, Bool.not_false, hx, ↓reduceIte, push]
        obtain ⟨hsw, hwN⟩ := path_ok m.map φ hts { m with stk := [] } m.map.length x
          (by omega) (by omega)
        refine agOK_mk hzb hE (by simp [TokensInterpreterGoodIni.Good,
          TokensInterpreterGoodIni.Ctx, TokensInterpreterGoodIni.RouteCtx]) hsr hab φ hts ?_
          (by simp [TopCtx])
        have hz0 : z = φ 0 := hH.1.trans hts.1.symm
        refine ⟨by rw [hz0]; exact (swalk_same (by rfl) (by rfl) _ _).1 hsw, fun l' hl' => ?_⟩
        refine ⟨⟨show x < m.map.length by omega, ?_⟩, fun l'' _ => ?_⟩
        · rw [hl', walkL_z]
          show walkN w z _ = φ x
          rw [hz0]; exact hwN
        · simp [StkOK, FPre, FExit]
    -- prog = false, here = true
    · have hpx : x < m.map.length ∧ z = φ x := hpre
      simp only [step1, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      split
      · rename_i p heq
        have hp : p < w.G.degree (φ x) := by
          have h1 := List.mem_of_find?_eq_some heq
          rw [List.mem_range] at h1
          rw [← (hts.2.1 x hpx.1).2]
          exact h1
        simp only [push]
        refine agOK_mk hzb hE (by simp [TokensInterpreterGoodIni.Good,
          TokensInterpreterGoodIni.Ctx, TokensInterpreterGoodIni.IsCi]) hsr hab φ hts ?_ ?_
        · refine ⟨trivial, fun l' hl' => ⟨⟨hpx.1, hp, fun h => absurd (hab.symm.trans h)
            Bool.false_ne_true, fun _ => ?_⟩, fun l'' _ => ⟨trivial, fun _ h => h.elim⟩⟩⟩
          rw [← hpx.2]
          exact hl'
        · refine ⟨by rw [hpx.2]; exact hp, Or.inr (Or.inl ⟨rfl, x, rfl, hpx.1, hpx.2⟩)⟩
      · simp only [push]
        refine agOK_mk hzb hE (by simp [TokensInterpreterGoodIni.Good,
          TokensInterpreterGoodIni.Ctx, TokensInterpreterGoodIni.HomeCtx]) hsr hab φ hts ?_
          (by simp [TopCtx])
        simp [StkOK, FPre, FExit]
  all_goals exact absurd hf (by simp [grpMain])

end MobilityMatters.Survey.BlackHoleSearch.TokensFStepMain
