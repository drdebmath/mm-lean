module

public import MobilityMatters.Survey.BlackHoleSearch.Shared.Helpers14
public import MobilityMatters.Survey.BlackHoleSearch.TokensFMovesInv

@[expose] public section

/-!
# `dobrevProtocolF`, Lemma 9 invariant: Explore set-up frames keep it (hub #3364 split)

Source: Dobrev, Flocchini, Královič, Santoro, TCS 472 (2013): Alg. 3 (pp. 34–35), R1 (p. 32), Lemma 9's proof
(p. 40). Frames `exStart, exCand, exBeta, exAfter, bWait, bBack` interpreted by `TokensProtocolFaithful.step1F` keep the location-typed
invariant `TokensFMovesInv.AgOK` (`StepPresF`: a `.ctl` result is `AgOK`, an `.act` result is
`AgOKB` and every move is valid and is the cautious step, a `SafeStep`, or Grab-Token l. 4).
Any view consistent with the location (any tokens, any carried count). If a statement is false
for these frames, post the counterexample memory: the invariant (`FPre`/`FExit` of the frame)
is to be corrected in `TokensFMovesInv` by its holder, not worked around.

Proof (against the invariant as corrected on 11 Dec 2026 by #3366: `StkOK _ [] = False`, `AgOK`
carries the R-G grammar `Good`). `Good` fixes the frames below each Explore frame; `KnowsSr`
gives a known storeroom, `AbortCtx` gives `abort = false` except below `exStart`, whose abort
branch only clears the flag. `exStart` (Alg. 3 l. 1–2) records the registers of `ExReg` from its
typed start (`FPre`: the agent stands at `nb (φ u) l1`, entered by `rv (φ u) l1`). `exCand` with
no candidate adds the new node (Alg. 3 l. 23, `addNode`): the safe tree is extended by
`φ (old length) := nb (φ u) l1` (`treeSound_addNode`); otherwise it routes to the primary
storeroom, a `SafeStep` from H by the known storeroom flag. `exBeta` (l. 3) sets β with
`BetaOK` at position 0. `exAfter` adds quasi-safe ports (`addQuasi`), which changes neither the
degrees nor the parent links (`treeSound_setPort`). `bWait` waits or pops into the typed frame
below; `bBack` walks the recorded return ports (`SWalk` in `FPre`).

| source | Lean name | status |
|---|---|---|
| Alg. 3 (pp. 34–35) | `stepPresF_explore` | PROVED |
| Alg. 3 l. 23 (new node on the safe tree) | `treeSound_addNode` | PROVED |
| Alg. 3 l. 18–21 (quasi-safe ports) | `treeSound_setPort` | PROVED |
-/

namespace MobilityMatters.Survey.BlackHoleSearch.TokensFStepExplore
open MobilityMatters.Assemble.BlackHole
open MobilityMatters.Papers.BlackHoleModel hiding Protocol
open TokenPlaces TokensProtocolImplementation TokensProtocolFaithful TokensFMovesInv TokensFStep

/-! ## The local map: new nodes and quasi-safe ports keep the safe tree -/

/-- Replacing map node `x` by a record `r` with the same degree and parent link keeps
`deg` and `par` of every node `y` (also when `x` is out of range, where `set` does nothing). -/
theorem nodeAt_set (mp : List NodeRec) (x y : ℕ) (r : NodeRec)
    (hd : r.deg = (nodeAt mp x).deg) (hp : r.par = (nodeAt mp x).par) :
    (nodeAt (mp.set x r) y).deg = (nodeAt mp y).deg ∧
      (nodeAt (mp.set x r) y).par = (nodeAt mp y).par := by
  simp only [nodeAt, List.getD_eq_getElem?_getD, List.getElem?_set] at hd hp ⊢
  by_cases hxy : x = y
  · subst hxy
    by_cases hlt : x < mp.length
    · simp only [ite_eq_left_of_eq_true _ _ (eq_true hlt)]
      exact ⟨hd, hp⟩
    · have hn : mp[x]? = none := List.getElem?_eq_none (by omega)
      simp [hlt]
  · simp [hxy]

/-- `setPort mp x p val` changes only the port list of node `x`: degree and parent link of
every node `y` are unchanged (`nodeAt_set`). -/
theorem nodeAt_setPort (mp : List NodeRec) (x p y : ℕ) (val : ℕ × ℕ × ℕ) :
    (nodeAt (setPort mp x p val) y).deg = (nodeAt mp y).deg ∧
      (nodeAt (setPort mp x p val) y).par = (nodeAt mp y).par :=
  nodeAt_set mp x y _ rfl rfl

/-- `setPort` keeps the number of map nodes. -/
theorem length_setPort (mp : List NodeRec) (x p : ℕ) (val : ℕ × ℕ × ℕ) :
    (setPort mp x p val).length = mp.length := by
  simp [setPort]

/-- Appending a node record keeps every old node `x < l.length`. -/
theorem nodeAt_append_lt (l : List NodeRec) (nd : NodeRec) (x : ℕ) (h : x < l.length) :
    nodeAt (l ++ [nd]) x = nodeAt l x := by
  simp [nodeAt, List.getD_eq_getElem?_getD, List.getElem?_append_left h]

/-- The appended node record sits at position `l.length`. -/
theorem nodeAt_append_eq (l : List NodeRec) (nd : NodeRec) (x : ℕ) (h : x = l.length) :
    nodeAt (l ++ [nd]) x = nd := by
  subst h
  simp [nodeAt, List.getD_eq_getElem?_getD]

/-- Setting a port of a map node keeps the safe spanning tree (degrees and parents unchanged). -/
theorem treeSound_setPort {w : GraphInst} {b : Fin w.n} {mp : List NodeRec} {φ : ℕ → Fin w.n}
    (x p : ℕ) (val : ℕ × ℕ × ℕ) (ht : TreeSound w b mp φ) :
    TreeSound w b (setPort mp x p val) φ := by
  obtain ⟨h0, hnd, hpar⟩ := ht
  refine ⟨h0, fun y hy => ?_, fun y hy0 hy => ?_⟩
  · rw [length_setPort] at hy
    rw [(nodeAt_setPort mp x p y val).1]
    exact hnd y hy
  · rw [length_setPort] at hy
    rw [(nodeAt_setPort mp x p y val).2]
    exact hpar y hy0 hy

/-- Alg. 3 l. 23: the new node `v = nb (φ u) l1` extends the safe spanning tree. -/
theorem treeSound_addNode {w : GraphInst} {b : Fin w.n} (M : Mem) (φ : ℕ → Fin w.n)
    (ht : TreeSound w b M.map φ) (hr : ExReg w b M φ) :
    TreeSound w b (addNode M).map
      (fun x => if x = M.map.length then nb w (φ M.ex.u) M.ex.l1 else φ x) := by
  obtain ⟨hu, hl1, hnb, hl2, hdv, -⟩ := hr
  obtain ⟨h0, hnd, hpar⟩ := ht
  have hlen : (addNode M).map.length = M.map.length + 1 := by
    simp [addNode, length_setPort]
  have hold : ∀ x, x < M.map.length →
      (nodeAt (addNode M).map x).deg = (nodeAt M.map x).deg ∧
        (nodeAt (addNode M).map x).par = (nodeAt M.map x).par := by
    intro x hx
    simp only [addNode]
    rw [nodeAt_append_lt _ _ _ (by rw [length_setPort]; exact hx)]
    exact nodeAt_setPort _ _ _ _ _
  have hnew : (nodeAt (addNode M).map M.map.length).deg = M.ex.dv ∧
      (nodeAt (addNode M).map M.map.length).par = (M.ex.u, M.ex.l1, M.ex.l2) := by
    simp only [addNode]
    rw [nodeAt_append_eq _ _ _ (by rw [length_setPort])]
    exact ⟨rfl, rfl⟩
  refine ⟨?_, fun x hx => ?_, fun x hx0 hx => ?_⟩
  · show (if 0 = M.map.length then _ else φ 0) = w.h
    rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
    exact h0
  · rw [hlen] at hx
    by_cases hxL : x = M.map.length
    · subst hxL
      simp only
      rw [hnew.1]
      exact ⟨hnb, hdv⟩
    · simp only [ite_eq_right_of_eq_false _ _ (eq_false hxL)]
      rw [(hold x (by omega)).1]
      exact hnd x (by omega)
  · rw [hlen] at hx
    have hu' : M.ex.u ≠ M.map.length := by omega
    by_cases hxL : x = M.map.length
    · subst hxL
      rw [hnew.2]
      simp only [ite_eq_right_of_eq_false _ _ (eq_false hu')]
      exact ⟨hu, hl1, rfl, hl2⟩
    · rw [(hold x (by omega)).2]
      obtain ⟨a1, a2, a3, a4⟩ := hpar x hx0 (by omega)
      have hp' : (nodeAt M.map x).par.1 ≠ M.map.length := by omega
      simp only [ite_eq_right_of_eq_false _ _ (eq_false hp'), ite_eq_right_of_eq_false _ _ (eq_false hxL)]
      exact ⟨a1, a2, a3, a4⟩

/-! ## The Explore set-up frames -/

/-- The Explore set-up frames keep the invariant. -/
theorem stepPresF_explore (w : GraphInst) (b : Fin w.n) (hb : b ≠ w.h) (N Δ : ℕ) (f : Fr)
    (hf : grpExplore f = true) : StepPresF w b N Δ f := by
  intro z e m rest v hok htb hstk hdeg hent
  have hok0 := hok
  obtain ⟨hzb, hE, hg, hks, hac, φ, hts, hst, -⟩ := hok
  rw [hstk] at hg hst
  have hsr : m.sr1 = true ∨ m.sr2 = true := by
    by_contra hc
    simp only [not_or, Bool.not_eq_true] at hc
    have h1 := (hks hc.1 hc.2).1 f (by rw [hstk]; exact List.mem_cons_self ..)
    cases f <;> simp [grpExplore, iniFr] at hf h1
  have hab0 : abortFr f = false → m.abort = false := by
    intro hfa
    cases h : m.abort
    · rfl
    · obtain ⟨f', r', h1, h2⟩ := hac h
      rw [hstk] at h1
      simp only [List.cons.injEq] at h1
      obtain ⟨rfl, rfl⟩ := h1
      rw [hfa] at h2
      exact absurd h2 Bool.false_ne_true
  cases f
  case exStart u l1 =>
    have hr : rest = [.mainLoop] := hg
    subst hr
    obtain ⟨⟨hu, hl1, hfa, hfb⟩, -⟩ := hst
    change ResOK w b z e (step1 N Δ v { m with stk := [.mainLoop] } (.exStart u l1))
    cases hab : m.abort
    · obtain ⟨hzu, heu⟩ := hfb hab
      have hzu' : z = nb w (φ u) l1 := hzu
      have heu' : e = some (rv w (φ u) l1) := heu
      have hen : entryN v = rv w (φ u) l1 := by simp [entryN, hent, heu']
      simp only [step1, Bool.false_eq_true, ↓reduceIte, push]
      refine agOK_mk hzb hE (by simp [TokensInterpreterGoodIni.Good,
        TokensInterpreterGoodIni.Ctx]) hsr rfl φ hts ?_ (by simp [TopCtx])
      refine ⟨⟨hu, hl1, hzu' ▸ hzb, hen, ?_, ?_⟩, fun _ _ => ⟨trivial, fun _ h => h.elim⟩⟩
      · show v.degree = w.G.degree (nb w (φ u) l1)
        rw [hdeg, hzu']
      · intro x hx
        simp only [List.mem_filter, List.mem_range, decide_eq_true_eq] at hx
        exact ⟨hx.1, hx.2.2.2.1⟩
    · simp only [step1, ↓reduceIte]
      refine agOK_mk hzb hE (by simp [TokensInterpreterGoodIni.Good,
        TokensInterpreterGoodIni.Ctx]) hsr rfl φ hts ?_ (by simp [TopCtx])
      exact ⟨trivial, fun _ h => h.elim⟩
  case exCand =>
    have hr : rest = [.mainLoop] := hg
    subst hr
    have hab := hab0 rfl
    obtain ⟨hreg, -⟩ := hst
    change ResOK w b z e (step1 N Δ v { m with stk := [.mainLoop] } .exCand)
    rcases hc : m.ex.cands with _ | ⟨x, xs⟩
    · simp only [step1, hc]
      refine agOK_mk hzb hE (by simp [addNode, TokensInterpreterGoodIni.Good,
        TokensInterpreterGoodIni.Ctx]) (by simpa [addNode] using hsr) (by simpa [addNode] using hab)
        _ (treeSound_addNode { m with stk := [.mainLoop] } φ hts hreg) ?_ (by simp [addNode, TopCtx])
      simp [addNode, StkOK, FPre, FExit]
    · simp only [step1, hc, push]
      obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hreg
      have hxl : x < m.map.length := (a6 x (by rw [hc]; exact List.mem_cons_self ..)).1
      have hxd : (nodeAt m.map x).deg = m.ex.dv :=
        (a6 x (by rw [hc]; exact List.mem_cons_self ..)).2
      refine agOK_mk hzb hE (by simp [TokensInterpreterGoodIni.Good,
        TokensInterpreterGoodIni.Ctx, TokensInterpreterGoodIni.HomeCtx]) hsr hab φ hts ?_
        (by simp [TopCtx])
      refine ⟨trivial, fun l' hl' => ⟨⟨⟨?_, ?_⟩, trivial⟩, fun l'' hl'' => ⟨⟨⟨a1, a2, a3, a4, a5,
        fun y hy => a6 y (by rw [hc]; exact List.mem_cons_of_mem _ hy)⟩, hxl, ?_, ?_, hxd⟩,
        fun _ _ => ⟨trivial, fun _ h => h.elim⟩⟩⟩⟩
      · rw [hl'.1]
        have h2 := two_le_degree_home w
        show (if m.sr1 = true then 0 else 1) < _
        split <;> omega
      · right
        refine ⟨hl'.1, ?_⟩
        show ((if m.sr1 = true then 0 else 1) = 0 ∧ m.sr1 = true) ∨
          ((if m.sr1 = true then 0 else 1) = 1 ∧ m.sr2 = true)
        cases h1 : m.sr1
        · rcases hsr with h | h
          · rw [h1] at h; exact absurd h Bool.false_ne_true
          · exact Or.inr ⟨rfl, h⟩
        · exact Or.inl ⟨rfl, rfl⟩
      · have hl2 : l'' = walkL w l' [primP m] := hl''
        subst hl2
        show nb w l'.z (primP m) = nb w w.h (primP m)
        rw [hl'.1]
      · have hl2 : l'' = walkL w l' [primP m] := hl''
        subst hl2
        show some (rv w l'.z (primP m)) = some (rv w w.h (primP m))
        rw [hl'.1]
  case exBeta =>
    have hr : rest = [.mainLoop] := hg
    subst hr
    have hab := hab0 rfl
    obtain ⟨⟨hreg, hw, hz, hez, hwd⟩, -⟩ := hst
    have hez' : e = some (rv w w.h (primP m)) := hez
    have hz' : z = srL w m := hz
    have hen : entryN v = rv w w.h (primP m) := by simp [entryN, hent, hez']
    change ResOK w b z e (step1 N Δ v { m with stk := [.mainLoop] } .exBeta)
    simp only [step1, push]
    refine agOK_mk hzb hE (by simp [TokensInterpreterGoodIni.Good,
      TokensInterpreterGoodIni.Ctx]) hsr hab φ hts ?_ (by simp [TopCtx])
    refine ⟨⟨hreg, ⟨hw, ?_, rfl, hwd, rfl⟩, Nat.zero_le _, ?_, ?_, ?_, ?_, ?_⟩,
      fun _ _ => ⟨trivial, fun _ h => h.elim⟩⟩
    · show mkBeta _ _ (entryN v) _ _ _ _ = _
      rw [hen]
      rfl
    · simp only [βnode, List.take_zero, List.map_nil, walkN, List.foldl_nil]
      exact hz'
    · intro i hi
      obtain rfl : i = 0 := by omega
      refine ⟨?_, fun h => absurd h (lt_irrefl 0)⟩
      show srL w m ≠ b
      rw [← hz']
      exact hzb
    · intro i _ h
      omega
    · simp [RetOK]
    · intro i h1 h2 _
      omega
  case exAfter =>
    have hr : rest = [.mainLoop] := hg
    subst hr
    have hab := hab0 rfl
    obtain ⟨⟨hreg, -⟩, -⟩ := hst
    change ResOK w b z e (step1 N Δ v { m with stk := [.mainLoop] } .exAfter)
    simp only [step1]
    split
    · refine agOK_mk hzb hE (by simp [addQuasi, TokensInterpreterGoodIni.Good,
        TokensInterpreterGoodIni.Ctx]) (by simpa [addQuasi] using hsr)
        (by simpa [addQuasi] using hab) φ ?_ ?_ (by simp [addQuasi, TopCtx])
      · exact treeSound_setPort _ _ _ (treeSound_setPort _ _ _ hts)
      · simp [addQuasi, StkOK, FPre, FExit]
    · simp only [push]
      refine agOK_mk hzb hE (by simp [TokensInterpreterGoodIni.Good,
        TokensInterpreterGoodIni.Ctx]) hsr hab φ hts ?_ (by simp [TopCtx])
      exact ⟨hreg, fun _ _ => ⟨trivial, fun _ h => h.elim⟩⟩
  case bWait o =>
    have hab := hab0 rfl
    obtain ⟨j, n, j', lp, hr⟩ : ∃ j n j' lp, rest = [.cyc true j n, .bGo j' lp, .mainLoop] := hg
    subst hr
    obtain ⟨-, hex⟩ := hst
    change ResOK w b z e (step1 N Δ v { m with stk := _ } (.bWait o))
    simp only [step1]
    split
    · have hm : push { m with stk := [.cyc true j n, .bGo j' lp, .mainLoop] } [.bWait o] = m := by
        rcases m with ⟨_, _, _, _, _, _, _, _, _, stk⟩
        simp only at hstk
        subst hstk
        rfl
      rw [hm]
      exact ⟨fun _ => ⟨hok0, hab⟩, fun p hp => by cases hp⟩
    · refine agOK_mk hzb hE (by simp [TokensInterpreterGoodIni.Good,
        TokensInterpreterGoodIni.Ctx]) hsr hab φ hts ?_ (by simp [TopCtx])
      exact (stkOK_same (m1 := { m with stk := [.cyc true j n, .bGo j' lp, .mainLoop] }) (m2 := m)
        ⟨rfl, rfl, rfl, rfl, rfl⟩ φ _ _).2 (hex _ rfl)
  case bBack =>
    have hab := hab0 rfl
    have hr : rest = [.exCand, .mainLoop] := hg
    subst hr
    obtain ⟨hpre, hex⟩ := hst
    change ResOK w b z e (step1 N Δ v { m with stk := [.exCand, .mainLoop] } .bBack)
    rcases hret : m.ex.ret with _ | ⟨p, ps⟩
    · simp only [step1, hret]
      refine agOK_mk hzb hE (by simp [TokensInterpreterGoodIni.Good,
        TokensInterpreterGoodIni.Ctx]) hsr hab φ hts ?_ (by simp [TopCtx])
      exact (stkOK_same (m1 := { m with stk := [.exCand, .mainLoop] }) (m2 := m)
        ⟨rfl, rfl, rfl, rfl, rfl⟩ φ _ _).2 (hex _ trivial)
    · have hpre' : SWalk w b m z (p :: ps) := by rw [← hret]; exact hpre
      obtain ⟨⟨hp, hsafe⟩, hsw⟩ := hpre'
      obtain ⟨hreg, -⟩ := hex ⟨z, e, m.trace⟩ trivial
      simp only [step1, hret, push]
      refine ⟨fun h => (by cases h), ?_⟩
      intro q hq
      cases hq
      refine ⟨hp, Or.inr (Or.inl ⟨hp, hsafe⟩), fun hnb => ?_⟩
      refine agOKB_move (e := e) hp hzb hnb (by simp [TokensInterpreterGoodIni.Good,
        TokensInterpreterGoodIni.Ctx]) hsr hab φ hts ?_ trivial
      exact ⟨(swalk_same (by rfl) (by rfl) _ _).1 hsw,
        fun _ _ => ⟨hreg, fun _ _ => ⟨trivial, fun _ h => h.elim⟩⟩⟩
  all_goals exact absurd hf (by simp [grpExplore])

end MobilityMatters.Survey.BlackHoleSearch.TokensFStepExplore
