module

public import MobilityMatters.Survey.BlackHoleSearch.Shared.Helpers14
public import MobilityMatters.Survey.BlackHoleSearch.TokensFMovesInv

@[expose] public section

/-!
# `dobrevProtocolF`, Lemma 9 invariant: Verify frames keep it (hub #3364 split)

Source: Dobrev, Flocchini, Královič, Santoro, TCS 472 (2013): Alg. 4 (p. 36), R1 (p. 32), Lemma 9's proof
(p. 40). Frames `vStart … vBack` interpreted by `TokensProtocolFaithful.step1F` keep the location-typed
invariant `TokensFMovesInv.AgOK` (`StepPresF`: a `.ctl` result is `AgOK`, an `.act` result is
`AgOKB` and every move is valid and is the cautious step, a `SafeStep`, or Grab-Token l. 4).
Any view consistent with the location (any tokens, any carried count). If a statement is false
for these frames, post the counterexample memory: the invariant (`FPre`/`FExit` of the frame)
is to be corrected in `TokensFMovesInv` by its holder, not worked around.

Proof (against the invariant as corrected on 11 Dec 2026 by #3366: `StkOK _ [] = False`,
`AgOK` carries the R-G grammar `Good`). With a Verify frame on top, `KnowsSr` gives a known
storeroom and `AbortCtx` gives `abort = false`; `Good` fixes the frames below
(`[exAfter, mainLoop]`, or `[home, vH13, exAfter, mainLoop]` below `vOther`), so the pops of
`vOther` and `vBack 0` land on typed frames. Moves: H → primary storeroom (`vH`, `vH13`; a
`SafeStep` through `sr1`/`sr2`), storeroom → H back along the entry (`vSr`, `vSrWait`; the
reverse port of a valid port leads back, `nb_nb_rv`, `rv_rv`), forward along β (`vFwd`,
`VisitedOK`) and backward along β (`vBack`): the recorded return port of every step of β is the
actual reverse port, by `RevOK` for the checked part and, for the part up to the new edge, because
that part of β follows the safe spanning tree (`TreeSound`, `path_al`, `beta_back`).

| source | Lean name | status |
|---|---|---|
| Alg. 4 (p. 36) | `stepPresF_verify` | PROVED |
| β up to the new edge follows the safe tree (p. 33) | `path_al`, `beta_back` | PROVED |
| ports as numbers: valid ports, reverse ports, links (helpers) | `lt_D` … `rv_rv`, `safe_prim` | PROVED |
| the typing reads only part of the memory (helpers) | `fpre_fexit_same`, `stkOK_same` | PROVED |
| helpers shared by the `TokensFStep*` files | `entryOK_step`, `swalk_same`, `agOK_mk`, `agOKB_move` (`Shared/Helpers14`) | PROVED |
-/

namespace MobilityMatters.Survey.BlackHoleSearch.TokensFStepVerify
open MobilityMatters.Assemble.BlackHole
open MobilityMatters.Papers.BlackHoleModel hiding Protocol
open TokenPlaces TokensProtocolImplementation TokensProtocolFaithful TokensFMovesInv TokensFStep

/-! ## Ports and links -/

/-- A port valid at `z` (`p < degree z`) is below the port bound `D` (`PortGraph.degree_le`),
so it names a port `Fin w.D`; used to unfold `nb` and `rv` on valid ports. -/
theorem lt_D {w : GraphInst} {z : Fin w.n} {p : ℕ} (h : p < w.G.degree z) : p < w.D :=
  lt_of_lt_of_le h (w.G.degree_le z)

/-- On a valid port, `nb` is the neighbour map `w.G.nbr` of the port graph. -/
theorem nb_of_lt {w : GraphInst} {z : Fin w.n} {p : ℕ} (h : p < w.G.degree z) :
    nb w z p = w.G.nbr z ⟨p, lt_D h⟩ := by
  simp [nb, lt_D h]

/-- On a valid port, `rv` is the reverse port `w.G.rev` of the port graph. -/
theorem rv_of_lt {w : GraphInst} {z : Fin w.n} {p : ℕ} (h : p < w.G.degree z) :
    rv w z p = (w.G.rev z ⟨p, lt_D h⟩).val := by
  simp [rv, lt_D h]

/-- The reverse port of a valid port is a valid port at the far end (`PortGraph.rev_valid`). -/
theorem rv_lt {w : GraphInst} {z : Fin w.n} {p : ℕ} (h : p < w.G.degree z) :
    rv w z p < w.G.degree (nb w z p) := by
  rw [nb_of_lt h, rv_of_lt h]
  exact w.G.rev_valid z _ h

/-- Crossing a valid port `p` of `z` and then the reverse port leads back to `z`
(`PortGraph.rev_spec`): the storeroom → H moves of `vSr`, `vSrWait` and the steps of `vBack`. -/
theorem nb_nb_rv {w : GraphInst} {z : Fin w.n} {p : ℕ} (h : p < w.G.degree z) :
    nb w (nb w z p) (rv w z p) = z := by
  have h2 := rv_lt h
  rw [nb_of_lt h2]
  have hs := w.G.rev_spec z ⟨p, lt_D h⟩ h
  have e1 : (⟨rv w z p, lt_D h2⟩ : Fin w.D) = w.G.rev z ⟨p, lt_D h⟩ := Fin.ext (rv_of_lt h)
  rw [e1]
  convert hs using 2
  exact nb_of_lt h

/-- Two valid ports of `z` leading to the same node are equal (`PortGraph.nbr_inj`: no
multiple links). -/
theorem nb_inj {w : GraphInst} {z : Fin w.n} {p q : ℕ} (hp : p < w.G.degree z)
    (hq : q < w.G.degree z) (h : nb w z p = nb w z q) : p = q := by
  rw [nb_of_lt hp, nb_of_lt hq] at h
  by_contra hne
  exact w.G.nbr_inj z ⟨p, lt_D hp⟩ ⟨q, lt_D hq⟩ hp hq (fun h' => hne (Fin.ext_iff.1 h')) h

/-- The reverse of the reverse port is the port. -/
theorem rv_rv {w : GraphInst} {z : Fin w.n} {p : ℕ} (hp : p < w.G.degree z) :
    rv w (nb w z p) (rv w z p) = p := by
  have hq := rv_lt hp
  have h1 := rv_lt hq
  have h2 := nb_nb_rv hq
  rw [nb_nb_rv hp] at h1 h2
  exact nb_inj h1 hp h2

/-- From H, the port to the primary storeroom is a `SafeStep` once a storeroom is known. -/
theorem safe_prim {w : GraphInst} {b : Fin w.n} {M : Mem} (hsr : M.sr1 = true ∨ M.sr2 = true) :
    SafeStep w b M w.h (primP M) := by
  have h2 := two_le_degree_home w
  by_cases h1 : M.sr1 = true
  · have hp : primP M = 0 := by simp [primP, h1]
    rw [hp]; exact ⟨by omega, Or.inr ⟨rfl, Or.inl ⟨rfl, h1⟩⟩⟩
  · have h3 : M.sr2 = true := by simpa [h1] using hsr
    have hp : primP M = 1 := by simp [primP, h1]
    rw [hp]; exact ⟨by omega, Or.inr ⟨rfl, Or.inr ⟨rfl, h3⟩⟩⟩

/-! ## Walks with their reverse ports -/

/-- Every step `(p, q)` of the list is a valid port `p` whose reverse port is `q`. -/
def Al (w : GraphInst) : Fin w.n → List (ℕ × ℕ) → Prop
  | _, [] => True
  | z, s :: t => s.1 < w.G.degree z ∧ s.2 = rv w z s.1 ∧ Al w (nb w z s.1) t

/-- `Al` of a concatenation: the first part from `z`, the second from the node the first part's
ports lead to (`walkN`). -/
theorem al_append (w : GraphInst) : ∀ (z : Fin w.n) (a c : List (ℕ × ℕ)),
    Al w z (a ++ c) ↔ Al w z a ∧ Al w (walkN w z (a.map Prod.fst)) c
  | z, [], c => by simp [Al, walkN]
  | z, s :: a, c => by
    simp only [List.cons_append, Al, al_append w (nb w z s.1) a c, and_assoc, walkN,
      List.map_cons, List.foldl_cons]

/-- In `L ++ B` with `Al w z L`, the recorded second component of step `i < L.length` is the
reverse port of its first component at the node reached by the first `i` steps (`B` is not read). -/
theorem al_get (w : GraphInst) : ∀ (z : Fin w.n) (L B : List (ℕ × ℕ)) (i : ℕ), Al w z L →
    i < L.length →
    ((L ++ B).getD i (0, 0)).2 =
      rv w (walkN w z (((L ++ B).take i).map Prod.fst)) ((L ++ B).getD i (0, 0)).1
  | _, [], _, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | z, s :: t, B, 0, hal, _ => by
    simpa [walkN] using hal.2.1
  | z, s :: t, B, i + 1, hal, hi => by
    have ih := al_get w (nb w z s.1) t B i hal.2.2 (by simpa using hi)
    simpa [walkN] using ih

/-- A walk with one more port `p` ends one `nb` step through `p` further. -/
theorem walkN_concat (w : GraphInst) (z : Fin w.n) (a : List ℕ) (p : ℕ) :
    walkN w z (a ++ [p]) = nb w (walkN w z a) p := by
  simp [walkN, List.foldl_append]

/-- The safe-tree path from H to a map node walks real links with their reverse ports. -/
theorem path_al {w : GraphInst} {b : Fin w.n} (mp : List NodeRec) (φ : ℕ → Fin w.n)
    (hT : TreeSound w b mp φ) : ∀ (f x : ℕ), x < mp.length → x ≤ f →
    Al w (φ 0) (pathSteps mp f x) ∧
      walkN w (φ 0) ((pathSteps mp f x).map Prod.fst) = φ x
  | 0, x, _, hxf => by
    obtain rfl : x = 0 := by omega
    simp [pathSteps, Al, walkN]
  | f + 1, x, hx, hxf => by
    by_cases h0 : x = 0
    · subst h0
      simp [pathSteps, Al, walkN]
    · obtain ⟨hp1, hp2, hp3, hp4⟩ := hT.2.2 x (Nat.pos_of_ne_zero h0) hx
      obtain ⟨ih1, ih2⟩ := path_al mp φ hT f (nodeAt mp x).par.1 (by omega) (by omega)
      simp only [pathSteps, h0, ↓reduceIte, List.map_append, List.map_cons, List.map_nil]
      refine ⟨(al_append w _ _ _).2 ⟨ih1, ?_⟩, ?_⟩
      · rw [ih2]
        exact ⟨hp2, hp4, trivial⟩
      · rw [walkN_concat, ih2]
        exact hp3

/-- For `j < |β|`, position `j + 1` of β is reached from position `j` through the recorded
outgoing port of step `j`. -/
theorem βnode_succ (w : GraphInst) (m : Mem) (j : ℕ) (hj : j < m.ex.beta.length) :
    βnode w m (j + 1) = nb w (βnode w m j) (βport m j).1 := by
  simp only [βnode, βport, List.take_add_one, List.getElem?_eq_getElem hj, Option.toList_some,
    List.map_append, List.map_cons, List.map_nil, walkN_concat, List.getD_eq_getElem?_getD,
    Option.getD_some]

/-- **β is walked back by its recorded return ports** (Alg. 4 l. 20): the return port of
every step of β is the actual reverse port; by `RevOK` for the checked steps, and because β up to
the new edge goes from the storeroom to H and along the safe spanning tree (p. 33). -/
theorem beta_back {w : GraphInst} {b : Fin w.n} {m : Mem} {φ : ℕ → Fin w.n}
    (hT : TreeSound w b m.map φ) (hV : VerOK w b m φ) (hsr : m.sr1 = true ∨ m.sr2 = true)
    (i : ℕ) (hi : i < m.ex.beta.length) : (βport m i).2 = βent w m i := by
  obtain ⟨hR, ⟨-, hβ, hk⟩, -, hRev⟩ := hV
  by_cases hik : m.ex.k ≤ i
  · exact hRev i hik hi
  · have hprim : primP m < w.G.degree w.h := (safe_prim (b := b) hsr).1
    have hβ' : m.ex.beta = ((rv w w.h (primP m), primP m) ::
        (pathSteps m.map m.map.length m.ex.u ++ [(m.ex.l1, m.ex.l2)])) ++
        (((pathSteps m.map m.map.length m.ex.w).reverse.map (fun s => (s.2, s.1))) ++
          [(primP m, rv w w.h (primP m))]) := by
      rw [hβ]; simp [mkBeta]
    obtain ⟨hpa, hpw⟩ := path_al m.map φ hT m.map.length m.ex.u hR.1 (le_of_lt hR.1)
    rw [hT.1] at hpa hpw
    have hal : Al w (srL w m) ((rv w w.h (primP m), primP m) ::
        (pathSteps m.map m.map.length m.ex.u ++ [(m.ex.l1, m.ex.l2)])) := by
      refine ⟨rv_lt hprim, (rv_rv hprim).symm, ?_⟩
      show Al w (nb w (nb w w.h (primP m)) (rv w w.h (primP m))) _
      rw [nb_nb_rv hprim]
      refine (al_append w _ _ _).2 ⟨hpa, ?_⟩
      rw [hpw]
      exact ⟨hR.2.1, hR.2.2.2.1, trivial⟩
    have hlen : ((rv w w.h (primP m), primP m) ::
        (pathSteps m.map m.map.length m.ex.u ++ [(m.ex.l1, m.ex.l2)])).length =
        (pathSteps m.map m.map.length m.ex.u).length + 2 := by simp
    unfold βent βnode βport
    rw [hβ']
    exact al_get w _ _ _ i hal (by omega)

/-! ## Memories that agree on what the stack typing reads -/

/-- The Explore registers read by the typing (all but the counters `pos`, `neg`; `nodes` is
read by `BetaOK` and `DegOK`). -/
def exK (e : ExCtx) :
    ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List (ℕ × ℕ) × List ℕ × ℕ × List ℕ :=
  (e.u, e.l1, e.l2, e.dv, e.w, e.cands, e.beta, e.nodes, e.k, e.ret)

/-- Two memories agree on the fields read by `FPre`, `FExit`, `StkOK`. Coarser than
`TokensFStep.Same`: the Explore registers are compared by `exK`, without `pos` and `neg`. -/
def Same (m1 m2 : Mem) : Prop :=
  m1.map = m2.map ∧ m1.abort = m2.abort ∧ exK m1.ex = exK m2.ex ∧ m1.sr1 = m2.sr1 ∧
    m1.sr2 = m2.sr2

/-- `FPre` and `FExit` of every frame give the same answer on two `Same` memories. -/
theorem fpre_fexit_same {w : GraphInst} {b : Fin w.n} {m1 m2 : Mem} (h : Same m1 m2)
    (φ : ℕ → Fin w.n) (l l' : Loc w) (f : Fr) :
    (FPre w b m1 φ l f ↔ FPre w b m2 φ l f) ∧ (FExit w m1 l l' f ↔ FExit w m2 l l' f) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  rcases m1 with ⟨_, _, _, _, _, _, _, _, ⟨_, _, _, _, _, _, _, _, _, _, _, _⟩, _⟩
  rcases m2 with ⟨_, _, _, _, _, _, _, _, ⟨_, _, _, _, _, _, _, _, _, _, _, _⟩, _⟩
  simp only [exK, Prod.mk.injEq] at h3
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h3
  dsimp only at h1 h2 h4 h5
  subst h1 h2 h4 h5
  refine ⟨?_, by cases f <;> exact Iff.rfl⟩
  cases f
  case scan x here prog => cases here <;> exact Iff.rfl
  all_goals first
    | exact Iff.rfl
    | (simp only [FPre]; exact swalk_same (by rfl) (by rfl) _ _)

/-- `StkOK` of a stack gives the same answer on two `Same` memories: a frame that changes only
`pending`, `trace`, `pos`, `neg`, `dang1`, `flag` or the stack keeps the typing of the frames
below it. -/
theorem stkOK_same {w : GraphInst} {b : Fin w.n} {m1 m2 : Mem} (h : Same m1 m2)
    (φ : ℕ → Fin w.n) (s : List Fr) :
    ∀ l : Loc w, StkOK w b m1 φ l s ↔ StkOK w b m2 φ l s := by
  induction s with
  | nil => intro l; exact Iff.rfl
  | cons f s ih =>
    intro l
    simp only [StkOK, (fpre_fexit_same h φ l l f).1, ih]
    exact and_congr Iff.rfl (forall_congr' fun l' => by rw [(fpre_fexit_same (b := b) h φ l l' f).2])

/-! ## The frame step -/

/-- Pushing the popped top frame back restores the memory: a frame that waits (`.act … .wait`
with the frame pushed back) returns the memory it started with. -/
theorem push_self {m : Mem} {f : Fr} {rest : List Fr} (h : m.stk = f :: rest) :
    push { m with stk := rest } [f] = m := by
  rcases m with ⟨map, trace, pending, sr1, sr2, dang1, flag, abort, ex, stk⟩
  dsimp only at h
  subst h
  rfl

/-- **The Verify frames keep the invariant** (Alg. 4, p. 36): every frame of `grpVerify` satisfies
`StepPresF` when the black hole `b` is not H (`hb` is used by the storeroom → H moves). -/
theorem stepPresF_verify (w : GraphInst) (b : Fin w.n) (hb : b ≠ w.h) (N Δ : ℕ) (f : Fr)
    (hf : grpVerify f = true) : StepPresF w b N Δ f := by
  intro z e m rest v hok htb hstk _ _
  have hok0 := hok
  obtain ⟨hzb, hE, hg, hks, hac, φ, hts, hst, -⟩ := hok
  rw [hstk] at hg hst
  have hsr : m.sr1 = true ∨ m.sr2 = true := by
    by_contra hc
    simp only [not_or, Bool.not_eq_true] at hc
    have h1 := (hks hc.1 hc.2).1 f (by rw [hstk]; exact List.mem_cons_self ..)
    cases f <;> simp [grpVerify, iniFr] at hf h1
  have hab : m.abort = false := by
    cases h : m.abort
    · rfl
    · obtain ⟨f', r', h1, h2⟩ := hac h
      rw [hstk] at h1
      simp only [List.cons.injEq] at h1
      obtain ⟨rfl, rfl⟩ := h1
      cases f <;> simp [grpVerify, abortFr] at hf h2
  have hfx : ∀ l', FExit w m ⟨z, e, m.trace⟩ l' f := by
    intro l'
    cases f <;> trivial
  have hrest : ∀ M : Mem, Same M m → ∀ l', StkOK w b M φ l' rest :=
    fun M hM l' => (stkOK_same hM φ rest l').2 (hst.2 l' (hfx l'))
  have hpre := hst.1
  have hwait : ∀ (o : Option (Bool × Option ℕ)) (wf : List (Option ℕ)),
      ResOK w b z e (.act o .wait wf (push { m with stk := rest } [f])) := by
    intro o wf
    rw [push_self hstk]
    exact ⟨fun _ => ⟨hok0, hab⟩, fun p hp => by cases hp⟩
  have hprim : primP m < w.G.degree w.h := (safe_prim (b := b) hsr).1
  cases f
  case vStart =>
    have hr : rest = [.exAfter, .mainLoop] := hg
    subst hr
    change ResOK w b z e (.ctl (push { { m with stk := [.exAfter, .mainLoop] } with
      ex := { m.ex with pos := 0, neg := 0 } } [.home, .vH]))
    refine agOK_mk hzb hE (by simp [push, TokensInterpreterGoodIni.Good,
      TokensInterpreterGoodIni.Ctx, TokensInterpreterGoodIni.HomeCtx]) hsr hab φ hts ?_ trivial
    refine ⟨trivial, fun l' hl' => ⟨⟨(fpre_fexit_same ⟨rfl, rfl, rfl, rfl, rfl⟩ φ l' l' .vStart).1.2
      hpre, hl'⟩, fun l'' _ => hrest _ ⟨rfl, rfl, rfl, rfl, rfl⟩ l''⟩⟩
  case vH =>
    have hr : rest = [.exAfter, .mainLoop] := hg
    subst hr
    obtain ⟨hver, hzh, htr⟩ := hpre
    change z = w.h at hzh
    change m.trace = [] at htr
    subst hzh
    change ResOK w b w.h e (step1 N Δ v { m with stk := [.exAfter, .mainLoop] } .vH)
    simp only [step1]
    split_ifs with ht
    · exact hwait _ _
    · refine ⟨fun h => (by cases h), ?_⟩
      intro q hq
      cases hq
      refine ⟨hprim, Or.inr (Or.inl (safe_prim (b := b) hsr)), fun hnb => ?_⟩
      refine agOKB_move (e := e) hprim hzb hnb (by simp [push, TokensInterpreterGoodIni.Good,
        TokensInterpreterGoodIni.Ctx]) hsr hab φ hts ?_ trivial
      refine ⟨⟨(fpre_fexit_same ⟨rfl, rfl, rfl, rfl, rfl⟩ φ ⟨w.h, e, m.trace⟩ ⟨w.h, e, m.trace⟩
        .vStart).1.2 hver, rfl, ?_⟩, fun l' _ => hrest _ ⟨rfl, rfl, rfl, rfl, rfl⟩ l'⟩
      show arriveTr m.trace _ _ = _
      rw [htr]; rfl
  case vSr =>
    have hr : rest = [.exAfter, .mainLoop] := hg
    subst hr
    obtain ⟨hver, hz, htr⟩ := hpre
    change z = nb w w.h (primP m) at hz
    change m.trace = [(primP m, rv w w.h (primP m))] at htr
    change ResOK w b z e (step1 N Δ v { m with stk := [.exAfter, .mainLoop] } .vSr)
    have hback : backP { m with stk := [.exAfter, .mainLoop] } = rv w w.h (primP m) := by
      simp [backP, htr]
    simp only [step1, hback]
    split_ifs with ht
    · have hp : rv w w.h (primP m) < w.G.degree z := by rw [hz]; exact rv_lt hprim
      have hzh : nb w z (rv w w.h (primP m)) = w.h := by rw [hz]; exact nb_nb_rv hprim
      refine ⟨fun h => (by cases h), ?_⟩
      intro q hq
      cases hq
      refine ⟨hp, Or.inr (Or.inl ⟨hp, Or.inl (by rw [hzh]; exact hb.symm)⟩), fun hnb => ?_⟩
      refine agOKB_move (e := e) hp hzb hnb (by simp [push, TokensInterpreterGoodIni.Good,
        TokensInterpreterGoodIni.Ctx, TokensInterpreterGoodIni.RouteCtx]) hsr hab φ hts ?_ trivial
      refine ⟨?_, fun l' _ => ⟨(fpre_fexit_same ⟨rfl, rfl, rfl, rfl, rfl⟩ φ l' l' .vStart).1.2
        hver, fun l'' _ => hrest _ ⟨rfl, rfl, rfl, rfl, rfl⟩ l''⟩⟩
      show SWalk w b _ (nb w z (rv w w.h (primP m))) [primP m]
      rw [hzh]
      exact ⟨safe_prim (b := b) hsr, trivial⟩
    · refine agOK_mk hzb hE (by simp [push, TokensInterpreterGoodIni.Good,
        TokensInterpreterGoodIni.Ctx]) hsr hab φ hts ?_ trivial
      exact ⟨⟨(fpre_fexit_same ⟨rfl, rfl, rfl, rfl, rfl⟩ φ ⟨z, e, m.trace⟩ ⟨z, e, m.trace⟩
        .vStart).1.2 hver, hz, htr⟩, fun l' _ => hrest _ ⟨rfl, rfl, rfl, rfl, rfl⟩ l'⟩
  case vSrWait =>
    have hr : rest = [.exAfter, .mainLoop] := hg
    subst hr
    obtain ⟨hver, hz, htr⟩ := hpre
    change z = nb w w.h (primP m) at hz
    change m.trace = [(primP m, rv w w.h (primP m))] at htr
    change ResOK w b z e (step1 N Δ v { m with stk := [.exAfter, .mainLoop] } .vSrWait)
    have hback : backP { m with stk := [.exAfter, .mainLoop] } = rv w w.h (primP m) := by
      simp [backP, htr]
    simp only [step1, hback]
    split_ifs with ht
    · exact hwait _ _
    · have hp : rv w w.h (primP m) < w.G.degree z := by rw [hz]; exact rv_lt hprim
      have hzh : nb w z (rv w w.h (primP m)) = w.h := by rw [hz]; exact nb_nb_rv hprim
      refine ⟨fun h => (by cases h), ?_⟩
      intro q hq
      cases hq
      refine ⟨hp, Or.inr (Or.inl ⟨hp, Or.inl (by rw [hzh]; exact hb.symm)⟩), fun hnb => ?_⟩
      refine agOKB_move (e := e) hp hzb hnb (by simp [push, TokensInterpreterGoodIni.Good,
        TokensInterpreterGoodIni.Ctx]) hsr hab φ hts ?_ trivial
      refine ⟨⟨(fpre_fexit_same ⟨rfl, rfl, rfl, rfl, rfl⟩ φ ⟨z, e, m.trace⟩ ⟨z, e, m.trace⟩
        .vStart).1.2 hver, hzh, ?_⟩, fun l' _ => hrest _ ⟨rfl, rfl, rfl, rfl, rfl⟩ l'⟩
      show arriveTr m.trace _ _ = _
      rw [htr]
      simp [arriveTr]
  case vLoop =>
    have hr : rest = [.exAfter, .mainLoop] := hg
    subst hr
    change ResOK w b z e (step1 N Δ v { m with stk := [.exAfter, .mainLoop] } .vLoop)
    simp only [step1]
    split_ifs with hc
    · refine agOK_mk hzb hE (by simp [push, TokensInterpreterGoodIni.Good,
        TokensInterpreterGoodIni.Ctx, TokensInterpreterGoodIni.HomeCtx]) hsr hab φ hts ?_ trivial
      refine ⟨trivial, fun l1 hl1 => ⟨?_, fun l2 _ => ⟨trivial, fun l3 _ => ⟨trivial,
        fun l4 hl4 => ⟨⟨(fpre_fexit_same ⟨rfl, rfl, rfl, rfl, rfl⟩ φ l4 l4 .vStart).1.2 hpre, hl4⟩,
        fun l5 _ => hrest _ ⟨rfl, rfl, rfl, rfl, rfl⟩ l5⟩⟩⟩⟩⟩
      have h2 := two_le_degree_home w
      show SWalk w b _ l1.z [1]
      rw [hl1.1]
      exact ⟨⟨by omega, Or.inr ⟨rfl, Or.inr ⟨rfl, hc.2⟩⟩⟩, trivial⟩
    · refine agOK_mk hzb hE (by simp [push, TokensInterpreterGoodIni.Good,
        TokensInterpreterGoodIni.Ctx, TokensInterpreterGoodIni.HomeCtx]) hsr hab φ hts ?_ trivial
      exact ⟨trivial, fun l' hl' => ⟨⟨(fpre_fexit_same ⟨rfl, rfl, rfl, rfl, rfl⟩ φ l' l'
        .vStart).1.2 hpre, hl'⟩, fun l'' _ => hrest _ ⟨rfl, rfl, rfl, rfl, rfl⟩ l''⟩⟩
  case vOther =>
    have hr : rest = [.home, .vH13, .exAfter, .mainLoop] := hg
    subst hr
    change ResOK w b z e (step1 N Δ v { m with stk := [.home, .vH13, .exAfter, .mainLoop] }
      .vOther)
    simp only [step1]
    split_ifs with ht
    · exact hwait _ _
    · exact agOK_mk hzb hE (by simp [TokensInterpreterGoodIni.Good,
        TokensInterpreterGoodIni.Ctx, TokensInterpreterGoodIni.HomeCtx]) hsr hab φ hts
        (hrest _ ⟨rfl, rfl, rfl, rfl, rfl⟩ ⟨z, e, m.trace⟩) trivial
  case vH13 =>
    have hr : rest = [.exAfter, .mainLoop] := hg
    subst hr
    obtain ⟨hver, hzh, htr⟩ := hpre
    change z = w.h at hzh
    subst hzh
    change ResOK w b w.h e (step1 N Δ v { m with stk := [.exAfter, .mainLoop] } .vH13)
    simp only [step1]
    split_ifs with ht
    · exact hwait _ _
    · split
      · exact hwait _ _
      · refine ⟨fun h => (by cases h), ?_⟩
        intro q hq
        cases hq
        refine ⟨hprim, Or.inr (Or.inl (safe_prim (b := b) hsr)), fun hnb => ?_⟩
        refine agOKB_move (e := e) hprim hzb hnb (by simp [push, TokensInterpreterGoodIni.Good,
          TokensInterpreterGoodIni.Ctx]) hsr hab φ hts ?_ trivial
        exact ⟨⟨(fpre_fexit_same ⟨rfl, rfl, rfl, rfl, rfl⟩ φ ⟨w.h, e, m.trace⟩ ⟨w.h, e, m.trace⟩
          .vStart).1.2 hver, Nat.zero_le _, rfl⟩, fun l' _ => hrest _ ⟨rfl, rfl, rfl, rfl, rfl⟩ l'⟩
  case vFwd j =>
    have hr : rest = [.exAfter, .mainLoop] := hg
    subst hr
    obtain ⟨hver, hle, hzβ⟩ := hpre
    change z = βnode w m j at hzβ
    change ResOK w b z e (step1 N Δ v { m with stk := [.exAfter, .mainLoop] } (.vFwd j))
    simp only [step1]
    split_ifs with hnj ht
    · have hj : j = m.ex.beta.length := by
        have : m.ex.beta.length ≤ j := hnj
        omega
      refine agOK_mk hzb hE (by simp [push, TokensInterpreterGoodIni.Good,
        TokensInterpreterGoodIni.Ctx]) hsr hab φ hts ?_ trivial
      refine ⟨⟨(fpre_fexit_same ⟨rfl, rfl, rfl, rfl, rfl⟩ φ ⟨z, e, m.trace⟩ ⟨z, e, m.trace⟩
        .vStart).1.2 hver, le_refl _, ?_⟩, fun l' _ => hrest _ ⟨rfl, rfl, rfl, rfl, rfl⟩ l'⟩
      show z = βnode w m m.ex.beta.length
      rw [hzβ, hj]
    · have hj : j = m.ex.beta.length := by
        have : m.ex.beta.length ≤ j := hnj
        omega
      refine agOK_mk hzb hE (by simp [push, TokensInterpreterGoodIni.Good,
        TokensInterpreterGoodIni.Ctx]) hsr hab φ hts ?_ trivial
      refine ⟨⟨(fpre_fexit_same ⟨rfl, rfl, rfl, rfl, rfl⟩ φ ⟨z, e, m.trace⟩ ⟨z, e, m.trace⟩
        .vStart).1.2 hver, le_refl _, ?_⟩, fun l' _ => hrest _ ⟨rfl, rfl, rfl, rfl, rfl⟩ l'⟩
      show z = βnode w m m.ex.beta.length
      rw [hzβ, hj]
    · have hj : j < m.ex.beta.length := by
        have : ¬ m.ex.beta.length ≤ j := hnj
        omega
      have hvis := hver.2.2.1
      have hp : (βport m j).1 < w.G.degree z := by rw [hzβ]; exact (hvis j (le_of_lt hj)).2 hj
      have hnext : nb w z (βport m j).1 = βnode w m (j + 1) := by
        rw [hzβ, βnode_succ w m j hj]
      refine ⟨fun h => (by cases h), ?_⟩
      intro q hq
      cases hq
      refine ⟨hp, Or.inr (Or.inl ⟨hp, Or.inl (by show nb w z (βport m j).1 ≠ b; rw [hnext]; exact (hvis (j + 1) hj).1)⟩),
        fun hnb => ?_⟩
      refine agOKB_move (e := e) hp hzb hnb (by simp [push, TokensInterpreterGoodIni.Good,
        TokensInterpreterGoodIni.Ctx]) hsr hab φ hts ?_ trivial
      exact ⟨⟨(fpre_fexit_same ⟨rfl, rfl, rfl, rfl, rfl⟩ φ ⟨z, e, m.trace⟩ ⟨z, e, m.trace⟩
        .vStart).1.2 hver, hj, hnext⟩, fun l' _ => hrest _ ⟨rfl, rfl, rfl, rfl, rfl⟩ l'⟩
  case vBack j =>
    have hr : rest = [.exAfter, .mainLoop] := hg
    subst hr
    obtain ⟨hver, hle, hzβ⟩ := hpre
    change z = βnode w m j at hzβ
    change ResOK w b z e (step1 N Δ v { m with stk := [.exAfter, .mainLoop] } (.vBack j))
    cases j with
    | zero =>
      simp only [step1, ↓reduceIte]
      split_ifs with ht hk
      · refine agOK_mk hzb hE (by simp [TokensInterpreterGoodIni.Good,
          TokensInterpreterGoodIni.Ctx]) hsr hab φ hts ?_ trivial
        exact ⟨trivial, fun l' _ => ⟨trivial, fun _ h => h.elim⟩⟩
      · refine agOK_mk hzb hE (by simp [push, TokensInterpreterGoodIni.Good,
          TokensInterpreterGoodIni.Ctx]) hsr hab φ hts ?_ trivial
        exact ⟨(fpre_fexit_same ⟨rfl, rfl, rfl, rfl, rfl⟩ φ ⟨z, e, m.trace⟩ ⟨z, e, m.trace⟩
          .vStart).1.2 hver, fun l' _ => hrest _ ⟨rfl, rfl, rfl, rfl, rfl⟩ l'⟩
      · refine ⟨fun _ => ⟨agOK_mk hzb hE (by simp [TokensInterpreterGoodIni.Good,
          TokensInterpreterGoodIni.Ctx]) hsr hab φ hts (hrest _ ⟨rfl, rfl, rfl, rfl, rfl⟩ ⟨z, e, m.trace⟩)
          trivial, hab⟩, fun p hp => by cases hp⟩
    | succ i =>
      have hi : i < m.ex.beta.length := by omega
      have hvis := hver.2.2.1
      have hq : (βport m i).1 < w.G.degree (βnode w m i) := (hvis i (le_of_lt hi)).2 hi
      have hrev : (βport m i).2 = rv w (βnode w m i) (βport m i).1 :=
        beta_back hts hver hsr i hi
      have hzs : z = nb w (βnode w m i) (βport m i).1 := by rw [hzβ, βnode_succ w m i hi]
      have hp : (βport m i).2 < w.G.degree z := by rw [hrev, hzs]; exact rv_lt hq
      have hback : nb w z (βport m i).2 = βnode w m i := by rw [hrev, hzs, nb_nb_rv hq]
      simp only [step1, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      refine ⟨fun h => (by cases h), ?_⟩
      intro q hq'
      cases hq'
      refine ⟨hp, Or.inr (Or.inl ⟨hp, Or.inl (by show nb w z (βport m i).2 ≠ b; rw [hback]; exact (hvis i (le_of_lt hi)).1)⟩),
        fun hnb => ?_⟩
      refine agOKB_move (e := e) hp hzb hnb (by simp [push, TokensInterpreterGoodIni.Good,
        TokensInterpreterGoodIni.Ctx]) hsr hab φ hts ?_ trivial
      exact ⟨⟨(fpre_fexit_same ⟨rfl, rfl, rfl, rfl, rfl⟩ φ ⟨z, e, m.trace⟩ ⟨z, e, m.trace⟩
        .vStart).1.2 hver, le_of_lt hi, hback⟩, fun l' _ => hrest _ ⟨rfl, rfl, rfl, rfl, rfl⟩ l'⟩
  all_goals exact absurd hf (by simp [grpVerify])

end MobilityMatters.Survey.BlackHoleSearch.TokensFStepVerify
