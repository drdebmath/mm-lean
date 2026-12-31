module

public import MobilityMatters.Survey.BlackHoleSearch.TokensPortsInv

@[expose] public section

/-!
# Positional invariant of the Dobrev frames: Explore set-up: exStart, exCand, exBeta, exAfter (hub #3182 split)

Each frame keeps `TokensPortsInv.AgentInv` and requests moves only through ports below the
degree (`TokensPortsInv.FrameOK`). Source: Dobrev, Flocchini, Královič, Santoro, TCS 472 (2013),
Alg. 3 l. 1–3, 18–23 and β_w (pp. 33–34); protocol `TokensProtocolImplementation.step1` (hub #16 as repaired by #3112).

| source | Lean name | status |
|---|---|---|
| Alg. 3 l. 1–3, 18–23 and β_w (pp. 33–34) | `frameOK_exStart` | PROVED |
| Alg. 3 l. 1–3, 18–23 and β_w (pp. 33–34) | `frameOK_exCand` | PROVED |
| Alg. 3 l. 1–3, 18–23 and β_w (pp. 33–34) | `frameOK_exBeta` | PROVED |
| Alg. 3 l. 1–3, 18–23 and β_w (pp. 33–34) | `frameOK_exAfter` | PROVED |

None of these frames moves the agent; each is a control step (`.ctl`), so `StepPost` asks only
that `AgentInv` is kept. `exStart` with `abort = false` records `ExOK` (the new link `(u, l1)` is
real, entered by `l2 = entry`, far degree `dv = degree`) and the candidates are map nodes of degree
`dv` (`CandOK`). `exCand` either adds the new node (`mapF_addNode`: `f` extended by
`f len = nbrN (f u) l1`) or pushes `home, route [primP], exBeta`, which reaches the storeroom with
the expected entry port. `exBeta` sets β_w (p. 33: Sr → H → tree path of u → (l1,l2) → reversed tree
path of w → H → Sr), and `betaStatic_mk` proves `BetaStatic`: the known prefix of length `k` is a real
walk from the storeroom (`G_pre`), the expected suffix walked backwards from the storeroom is real
(`G_suf`), the first checked step leaves `v` by a port below `degree v = dv = deg w`, and every later
expected step leaves by a port of its expected map node (`tail_bound`; `primP < 2 ≤ deg H` for the
last one). `exAfter` keeps `MapF` through `addQuasi` (`mapF_setPort`). The abort flag is `false`
under `exCand`, `exBeta`, `exAfter` (`abort_false_of`: none is a `StaleFr` frame).

Helpers (PROVED): `abortOK_of_false`, `abort_false_of`, `primP_lt_deg`, `nodeAt_setPort`,
`mapF_setPort`, `mapF_addNode`, `walkPos_cons`, `walkPos_append`, `RW` (real walk of port pairs) with
`RW_append`, `RW_walk`, `RW_step`, `RW_back`, `RW_sr`, `RW_path`, `pathSteps_eq`, `pathNodes_mem`,
`par_lt`, `head_nodes`, `getD_tail_nodes`, `tail_bound`, `G_pre`, `G_suf`, `betaStatic_mk`,
`betaState0`.
-/

namespace MobilityMatters.Survey.BlackHoleSearch.TokensPortsExplore
open MobilityMatters.Assemble.BlackHole
open TokensProtocolImplementation TokensPortsInv

/-! ## Helpers -/

/-- A memory whose abort flag is `false` satisfies `AbortOK` (its hypothesis `M.abort = true` fails).
Used by every frame below to re-establish `AbortOK` after a control step. -/
theorem abortOK_of_false (M : Mem) (h : M.abort = false) : AbortOK M := fun h' => by
  rw [h] at h'; cases h'

/-- If the top frame `F` is neither a `StaleFr` frame nor `bChk j` nor `ini1 l`, then `AbortOK` of the
stack `F :: T` forces `m.abort = false`: each of the three disjuncts of `AbortOK` is refuted by `F`.
Applied to `exCand`, `exBeta`, `exAfter` (all not `StaleFr`). -/
theorem abort_false_of (m : Mem) (F : Fr) (T : List Fr) (hF : ¬ StaleFr F)
    (h1 : ∀ j, F ≠ .bChk j) (h2 : ∀ l, F ≠ .ini1 l) (h : AbortOK { m with stk := F :: T }) :
    m.abort = false := by
  cases hab : m.abort with
  | false => rfl
  | true =>
    exfalso
    rcases h hab with ⟨j, T', hj⟩ | ⟨l, T', hl⟩ | hs
    · exact h1 j (List.cons.inj hj).1
    · exact h2 l (List.cons.inj hl).1
    · exact hF (hs F List.mem_cons_self)

/-- The primary storeroom port `primP m` (`0` if `sr1`, else `1`) is below the degree of every node,
since `primP m < 2 ≤ degree x` (`degree_two_le`, p. 30 model). Used for the step H → Sr. -/
theorem primP_lt_deg (w : GraphInst) (x : Fin w.n) (m : Mem) : primP m < w.G.degree x := by
  have h2 := degree_two_le w x
  have : primP m < 2 := by unfold primP; split <;> omega
  omega

/-- `setPort` changes only a port entry: at every map number `y` the degree `deg` and the tree pointer
`par` are unchanged (also when `x` is out of range, where `setPort` is the identity). -/
theorem nodeAt_setPort (mp : List NodeRec) (x p : ℕ) (val : ℕ × ℕ × ℕ) (y : ℕ) :
    (nodeAt (setPort mp x p val) y).deg = (nodeAt mp y).deg ∧
    (nodeAt (setPort mp x p val) y).par = (nodeAt mp y).par := by
  unfold nodeAt setPort
  by_cases h : x = y
  · subst h
    by_cases hl : x < mp.length
    · simp [List.getD_eq_getElem?_getD, hl, nodeAt]
    · simp [List.getD_eq_getElem?_getD, hl]
  · simp [List.getD_eq_getElem?_getD, h]

/-- `setPort` keeps the number of map nodes. -/
theorem length_setPort (mp : List NodeRec) (x p : ℕ) (val : ℕ × ℕ × ℕ) :
    (setPort mp x p val).length = mp.length := by simp [setPort]

/-- `MapF` reads only degrees and tree pointers, so it survives any `setPort`. Used for `addNode`
(Alg. 3 l. 23) and twice for `addQuasi` in `exAfter`. -/
theorem mapF_setPort (w : GraphInst) (f : ℕ → Fin w.n) (mp : List NodeRec) (x p : ℕ)
    (val : ℕ × ℕ × ℕ) (h : MapF w f mp) : MapF w f (setPort mp x p val) := by
  obtain ⟨h0, hd, hy⟩ := h
  have hl := length_setPort mp x p val
  refine ⟨h0, fun hne => ?_, fun y hy0 hyl => ?_⟩
  · rw [(nodeAt_setPort mp x p val 0).1]
    exact hd (fun h => hne (List.length_eq_zero_iff.mp (by rw [hl, h]; rfl)))
  · rw [hl] at hyl
    rw [(nodeAt_setPort mp x p val y).1, (nodeAt_setPort mp x p val y).2]
    exact hy y hy0 hyl

/-- Appending a node record does not change the records below the old length. -/
theorem nodeAt_append_lt (l : List NodeRec) (a : NodeRec) (y : ℕ) (h : y < l.length) :
    nodeAt (l ++ [a]) y = nodeAt l y := List.getD_append _ _ _ _ h

/-- The appended node record sits at map number `l.length`. -/
theorem nodeAt_append_len (l : List NodeRec) (a : NodeRec) : nodeAt (l ++ [a]) l.length = a := by
  unfold nodeAt; simp [List.getD_eq_getElem?_getD]

/-- Alg. 3 l. 23 (`addNode`): the new node is the real far end of the new link. -/
theorem mapF_addNode (w : GraphInst) (f : ℕ → Fin w.n) (m : Mem) (hf : MapF w f m.map)
    (hex : ExOK w f m) :
    MapF w (fun y => if y = m.map.length then nbrN w (f m.ex.u) m.ex.l1 else f y)
      (addNode m).map := by
  obtain ⟨hu, hl1, hl2, hdv⟩ := hex
  have hs := mapF_setPort w f m.map m.ex.u m.ex.l1 (1, m.map.length, m.ex.l2) hf
  obtain ⟨h0, hd, hy⟩ := hs
  have hlen := length_setPort m.map m.ex.u m.ex.l1 (1, m.map.length, m.ex.l2)
  have hpos : 0 < m.map.length := by omega
  show MapF w _ (setPort m.map m.ex.u m.ex.l1 (1, m.map.length, m.ex.l2) ++ [_])
  refine ⟨?_, fun _ => ?_, fun y hy0 hyl => ?_⟩
  · simp only [(Nat.pos_iff_ne_zero.mp hpos).symm, ↓reduceIte]
    exact h0
  · rw [nodeAt_append_lt _ _ _ (by omega)]
    exact hd (fun h => by rw [h] at hlen; simp at hlen; omega)
  · simp only [List.length_append, List.length_singleton, hlen] at hyl
    by_cases hyc : y < m.map.length
    · rw [nodeAt_append_lt _ _ _ (by omega)]
      obtain ⟨a1, a2, a3, a4, a5⟩ := hy y hy0 (by omega)
      have hne : (nodeAt (setPort m.map m.ex.u m.ex.l1 (1, m.map.length, m.ex.l2)) y).par.1
          ≠ m.map.length := by omega
      simp only [hne, Nat.ne_of_lt hyc, ↓reduceIte]
      exact ⟨a1, a2, a3, a4, a5⟩
    · have hyl' : y = m.map.length := by omega
      subst hyl'
      have e1 := nodeAt_append_len (setPort m.map m.ex.u m.ex.l1 (1, m.map.length, m.ex.l2))
        ⟨m.ex.dv, (List.replicate m.ex.dv (0, 0, 0)).set m.ex.l2 (1, m.ex.u, m.ex.l1),
          (m.ex.u, m.ex.l1, m.ex.l2)⟩
      rw [hlen] at e1
      rw [e1]
      simp only [Nat.ne_of_lt hu, ↓reduceIte]
      exact ⟨hu, hl1, trivial, hl2, hdv.symm⟩

/-! ## Walks -/

/-- The nodes reached by `walkTo` do not depend on the initial entry port `e` (it only affects the
returned entry when the port list is empty). -/
theorem walkTo_fst (w : GraphInst) : ∀ (x : Fin w.n) (e e' : Option ℕ) (ps : List ℕ),
    (walkTo w x e ps).map Prod.fst = (walkTo w x e' ps).map Prod.fst
  | x, e, e', [] => rfl
  | x, e, e', q :: qs => by simp only [walkTo]

/-- A first port `q` below the degree of `x` moves the walk to `nbrN w x q`; the rest is walked from there. -/
theorem walkPos_cons (w : GraphInst) (x : Fin w.n) (q : ℕ) (qs : List ℕ)
    (hq : q < w.G.degree x) : walkPos w x (q :: qs) = walkPos w (nbrN w x q) qs := by
  simp only [walkPos, walkTo, hq, ↓reduceIte]
  exact walkTo_fst w _ _ _ _

/-- Walking `l1 ++ l2` from `x` is walking `l1`, then `l2` from the node reached (`none` if `l1` fails). -/
theorem walkPos_append (w : GraphInst) (x : Fin w.n) (l1 l2 : List ℕ) :
    walkPos w x (l1 ++ l2) = (walkPos w x l1).bind (fun y => walkPos w y l2) := by
  simp only [walkPos, walkTo_append]
  cases h : walkTo w x none l1 with
  | none => rfl
  | some r =>
    obtain ⟨y, e⟩ := r
    exact walkTo_fst w y e none l2

/-- A list of (outgoing, incoming) port pairs that is a real walk from `x`: every port is below
the degree and its reverse is the recorded incoming port. -/
def RW (w : GraphInst) : Fin w.n → List (ℕ × ℕ) → Option (Fin w.n)
  | x, [] => some x
  | x, s :: ss =>
    if s.1 < w.G.degree x ∧ revN w x s.1 = s.2 then RW w (nbrN w x s.1) ss else none

/-- Unfolding `RW` on a nonempty list: the first pair `s = (out, in)` has `out` below the degree of `x`
and `in` the reverse port, and the rest is a real walk from `nbrN w x s.1`. -/
theorem RW_cons (w : GraphInst) (x : Fin w.n) (s : ℕ × ℕ) (ss : List (ℕ × ℕ)) (z : Fin w.n) :
    RW w x (s :: ss) = some z ↔
      s.1 < w.G.degree x ∧ revN w x s.1 = s.2 ∧ RW w (nbrN w x s.1) ss = some z := by
  simp only [RW]
  split_ifs with h
  · exact ⟨fun h' => ⟨h.1, h.2, h'⟩, fun h' => h'.2.2⟩
  · exact ⟨fun h' => (by cases h'), fun h' => absurd ⟨h'.1, h'.2.1⟩ h⟩

/-- A real walk of `l1 ++ l2` is a real walk of `l1` followed by a real walk of `l2` from its end. -/
theorem RW_append (w : GraphInst) : ∀ (x : Fin w.n) (l1 l2 : List (ℕ × ℕ)),
    RW w x (l1 ++ l2) = (RW w x l1).bind (fun y => RW w y l2)
  | x, [], l2 => by simp [RW]
  | x, s :: ss, l2 => by
    simp only [List.cons_append, RW]
    split_ifs
    · exact RW_append w _ ss l2
    · rfl

/-- A real walk of port pairs is, through its outgoing ports, a walk ending at the same node. -/
theorem RW_walk (w : GraphInst) : ∀ (x z : Fin w.n) (s : List (ℕ × ℕ)),
    RW w x s = some z → walkPos w x (s.map Prod.fst) = some z
  | x, z, [], h => by
    have : x = z := Option.some.inj h
    subst this; rfl
  | x, z, a :: s, h => by
    obtain ⟨h1, -, h3⟩ := (RW_cons w x a s z).mp h
    rw [List.map_cons, walkPos_cons w x _ _ h1]
    exact RW_walk w _ z s h3

/-- Step `i` of a real walk `s` from `x` leaves the node `y` reached by the first `i` outgoing ports
through a port below `degree y`, and its recorded incoming port is `revN w y` of it. This is the
shape of `PrefixOK`. -/
theorem RW_step (w : GraphInst) : ∀ (x z : Fin w.n) (s : List (ℕ × ℕ)), RW w x s = some z →
    ∀ i < s.length, ∃ y, walkPos w x ((s.take i).map Prod.fst) = some y ∧
      (s.getD i (0, 0)).1 < w.G.degree y ∧ revN w y (s.getD i (0, 0)).1 = (s.getD i (0, 0)).2
  | x, z, [], _, i, hi => absurd hi (Nat.not_lt_zero _)
  | x, z, a :: s, h, 0, _ => by
    obtain ⟨h1, h2, -⟩ := (RW_cons w x a s z).mp h
    exact ⟨x, rfl, h1, h2⟩
  | x, z, a :: s, h, i + 1, hi => by
    obtain ⟨h1, -, h3⟩ := (RW_cons w x a s z).mp h
    obtain ⟨y, hy, h4, h5⟩ := RW_step w _ z s h3 i (by simpa using hi)
    refine ⟨y, ?_, h4, h5⟩
    rw [List.take_succ_cons, List.map_cons, walkPos_cons w x _ _ h1]
    exact hy

/-- If the reversed, swapped list of `s` (incoming ports read backwards) is a real walk from `x`, then for
every step `t` of `s`: walking backwards from `x` over the incoming ports of steps `> t` reaches
`y`, the incoming port of step `t` is below `degree y`, one more backward step reaches
`nbrN w y (s t).2`, and `revN w y (s t).2` is the outgoing port of step `t`. This is the shape of
`SuffixOK`. -/
theorem RW_back (w : GraphInst) : ∀ (x z : Fin w.n) (s : List (ℕ × ℕ)),
    RW w x (s.reverse.map (fun s => (s.2, s.1))) = some z →
    ∀ t < s.length, ∃ y, walkPos w x ((s.drop (t + 1)).reverse.map Prod.snd) = some y ∧
      (s.getD t (0, 0)).2 < w.G.degree y ∧
      walkPos w x ((s.drop t).reverse.map Prod.snd) = some (nbrN w y (s.getD t (0, 0)).2) ∧
      revN w y (s.getD t (0, 0)).2 = (s.getD t (0, 0)).1
  | x, z, [], _, t, ht => absurd ht (Nat.not_lt_zero _)
  | x, z, a :: s, h, t, ht => by
    rw [List.reverse_cons, List.map_append, RW_append] at h
    have e1 : (s.reverse.map (fun s => (s.2, s.1))).map Prod.fst = s.reverse.map Prod.snd := by
      simp [List.map_map, Function.comp_def]
    cases hz' : RW w x (s.reverse.map (fun s => (s.2, s.1))) with
    | none => rw [hz'] at h; cases h
    | some z' =>
      rw [hz'] at h
      have h' : RW w z' [(a.2, a.1)] = some z := h
      obtain ⟨h1, h2, -⟩ := (RW_cons w z' (a.2, a.1) [] z).mp h'
      cases t with
      | zero =>
        have hw := RW_walk w x z' _ hz'
        rw [e1] at hw
        refine ⟨z', hw, h1, ?_, h2⟩
        show walkPos w x ((a :: s).reverse.map Prod.snd) = _
        rw [List.reverse_cons, List.map_append, walkPos_append, hw]
        show walkPos w z' [a.2] = _
        rw [walkPos_cons w z' _ _ h1]
        rfl
      | succ t =>
        exact RW_back w x z' s hz' t (by simpa using ht)

/-- From the storeroom `nbrN w w.h p` (with `p < degree H`), the pair `(revN w w.h p, p)` is a real
step back to H (port involution `revN_lt`, `revN_revN`, `nbrN_revN`). First step of β (p. 33). -/
theorem RW_sr (w : GraphInst) (p : ℕ) (hp : p < w.G.degree w.h) :
    RW w (nbrN w w.h p) [(revN w w.h p, p)] = some w.h := by
  simp [RW, revN_lt w _ p hp, revN_revN w _ p hp, nbrN_revN w _ p hp]

/-! ## Safe-tree paths -/

/-- The safe-tree path `pathSteps` lists, for each node `z` of `pathNodes`, the tree ports
`(port at parent, port at z)` of `par z`. -/
theorem pathSteps_eq (mp : List NodeRec) : ∀ fuel y, pathSteps mp fuel y =
    (pathNodes mp fuel y).map (fun z => ((nodeAt mp z).par.2.1, (nodeAt mp z).par.2.2))
  | 0, y => rfl
  | fuel + 1, y => by
    by_cases h : y = 0
    · simp [pathSteps, pathNodes, h]
    · simp only [pathSteps, pathNodes, h, ↓reduceIte, List.map_append, List.map_cons,
        List.map_nil, pathSteps_eq mp fuel]

/-- Under `MapF`, the nodes on the safe-tree path of a map node `y` are map numbers `z` with
`0 < z < length` (H itself is not listed). -/
theorem pathNodes_mem (w : GraphInst) (f : ℕ → Fin w.n) (mp : List NodeRec) (hf : MapF w f mp) :
    ∀ fuel y, y < mp.length → ∀ z ∈ pathNodes mp fuel y, 0 < z ∧ z < mp.length
  | 0, y, _, z, hz => by simp [pathNodes] at hz
  | fuel + 1, y, hy, z, hz => by
    by_cases h : y = 0
    · simp [pathNodes, h] at hz
    · simp only [pathNodes, h, ↓reduceIte, List.mem_append, List.mem_singleton] at hz
      have hp := (hf.2.2 y (Nat.pos_of_ne_zero h) hy).1
      rcases hz with hz | rfl
      · exact pathNodes_mem w f mp hf fuel _ (by omega) z hz
      · exact ⟨Nat.pos_of_ne_zero h, hy⟩

/-- Alg. 1 l. 3 / β_w (p. 33): under `MapF`, with fuel above `y`, the safe-tree path of a map node `y`
is a real walk of port pairs from H to `f y` (outgoing and incoming ports both real). -/
theorem RW_path (w : GraphInst) (f : ℕ → Fin w.n) (mp : List NodeRec) (hf : MapF w f mp) :
    ∀ fuel y, y < fuel → y < mp.length → RW w w.h (pathSteps mp fuel y) = some (f y)
  | 0, _, h, _ => absurd h (Nat.not_lt_zero _)
  | fuel + 1, y, hfy, hy => by
    by_cases h0 : y = 0
    · subst h0; simp [pathSteps, RW, hf.1]
    · obtain ⟨hlt, hport, hnbr, hrev, -⟩ := hf.2.2 y (Nat.pos_of_ne_zero h0) hy
      simp only [pathSteps, h0, ↓reduceIte]
      rw [RW_append, RW_path w f mp hf fuel (nodeAt mp y).par.1 (by omega) (by omega)]
      simp [RW, hport, hrev, hnbr]

/-- Under `MapF`, the port of a non-root map node `y` on its tree link (`par.2.2`) is below its
recorded degree, since it is `revN` of a real port (`revN_lt`). -/
theorem par_lt (w : GraphInst) (f : ℕ → Fin w.n) (mp : List NodeRec) (hf : MapF w f mp)
    (y : ℕ) (h0 : 0 < y) (hy : y < mp.length) :
    (nodeAt mp y).par.2.2 < (nodeAt mp y).deg := by
  obtain ⟨-, hport, hnbr, hrev, hdeg⟩ := hf.2.2 y h0 hy
  rw [hdeg, ← hnbr, ← hrev]
  exact revN_lt w _ _ hport

/-- The first entry of `(pathNodes y).reverse ++ [0]` is `y` itself (for `y = 0` the path is empty and
the entry is `0`). Gives the expected node `w` at position `k` of β. -/
theorem head_nodes (mp : List NodeRec) (y : ℕ) (hy : y < mp.length) :
    ((pathNodes mp mp.length y).reverse ++ [0]).getD 0 0 = y := by
  obtain ⟨L, hL⟩ : ∃ L, mp.length = L + 1 := ⟨mp.length - 1, by omega⟩
  rw [hL]
  by_cases h0 : y = 0
  · subst h0; simp [pathNodes]
  · simp [pathNodes, h0]

/-- Index arithmetic for the tail of `mkNodes`: past the prefix `N0`, entry `i` of
`N0 ++ L.tail.map (· + 1) ++ [0]` is entry `i - |N0| + 1` of `L`, plus one. -/
theorem getD_tail_nodes (N0 L : List ℕ) (i : ℕ) (h1 : N0.length ≤ i)
    (h2 : i < N0.length + L.tail.length) :
    (N0 ++ L.tail.map (· + 1) ++ [0]).getD i 0 = L.getD (i - N0.length + 1) 0 + 1 := by
  have h3 : i - N0.length < L.tail.length := by omega
  have h4 : i - N0.length + 1 < L.length := by simp at h3; omega
  rw [List.getD_append _ _ _ _ (by simp at h2 ⊢; omega), List.getD_append_right _ _ _ _ h1,
    List.getD_eq_getElem _ _ (by simpa using h3), List.getElem_map, List.getElem_tail,
    List.getD_eq_getElem _ _ h4]

/-- The expected tree part of β leaves each expected map node by a port of that node. -/
theorem tail_bound (w : GraphInst) (f : ℕ → Fin w.n) (mp : List NodeRec) (hf : MapF w f mp)
    (Q : List ℕ) (hQ : ∀ z ∈ Q, 0 < z ∧ z < mp.length) (c : ℕ × ℕ)
    (hc : c.1 < (nodeAt mp 0).deg) (s : ℕ) (hs : s < (Q.reverse ++ [0]).length) :
    (((Q.map (fun z => ((nodeAt mp z).par.2.1, (nodeAt mp z).par.2.2))).reverse.map
      (fun s => (s.2, s.1)) ++ [c]).getD s (0, 0)).1 <
      (nodeAt mp ((Q.reverse ++ [0]).getD s 0)).deg := by
  by_cases hs' : s < Q.length
  · rw [List.getD_append _ _ _ _ (by simpa using hs'), List.getD_append _ _ _ _ (by simpa using hs'),
      List.getD_eq_getElem _ _ (by simpa using hs'), List.getD_eq_getElem _ _ (by simpa using hs')]
    simp only [List.getElem_map, List.getElem_reverse, List.length_map]
    have hm := hQ _ (List.getElem_mem (l := Q) (n := Q.length - 1 - s) (by omega))
    exact par_lt w f mp hf _ hm.1 hm.2
  · have : s = Q.length := by simp at hs; omega
    subst this
    rw [List.getD_append_right _ _ _ _ (by simp), List.getD_append_right _ _ _ _ (by simp)]
    simpa using hc

/-- If `A` is a real walk from `x`, every position `i < |A|` of `A ++ B` satisfies the `PrefixOK`
condition (applied with `A` = known part of β: Sr → H → tree path of `u` → `(l1, l2)`). -/
theorem G_pre (w : GraphInst) (x v : Fin w.n) (A B : List (ℕ × ℕ)) (hA : RW w x A = some v) :
    ∀ i < A.length, ∃ y, walkPos w x (((A ++ B).take i).map Prod.fst) = some y ∧
      ((A ++ B).getD i (0, 0)).1 < w.G.degree y ∧
      revN w y ((A ++ B).getD i (0, 0)).1 = ((A ++ B).getD i (0, 0)).2 := by
  intro i hi
  rw [List.take_append_of_le_length hi.le, List.getD_append _ _ _ _ hi]
  exact RW_step w x v A hA i hi

/-- If `B` walked backwards (reversed, swapped) is a real walk from `x`, every position `i` of `A ++ B` in
the `B` part satisfies the `SuffixOK` condition (applied with `B` = reversed tree path of `w` and
the step H → Sr). -/
theorem G_suf (w : GraphInst) (x z : Fin w.n) (A B : List (ℕ × ℕ))
    (hB : RW w x (B.reverse.map (fun s => (s.2, s.1))) = some z) :
    ∀ i, A.length ≤ i → i < (A ++ B).length → ∃ y,
      walkPos w x ((((A ++ B).drop (i + 1)).reverse).map Prod.snd) = some y ∧
      ((A ++ B).getD i (0, 0)).2 < w.G.degree y ∧
      walkPos w x ((((A ++ B).drop i).reverse).map Prod.snd) =
        some (nbrN w y ((A ++ B).getD i (0, 0)).2) ∧
      revN w y ((A ++ B).getD i (0, 0)).2 = ((A ++ B).getD i (0, 0)).1 := by
  intro i h1 h2
  have hd : ∀ j, A.length ≤ j → (A ++ B).drop j = B.drop (j - A.length) := fun j hj => by
    rw [List.drop_append, List.drop_eq_nil_of_le hj, List.nil_append]
  rw [hd (i + 1) (by omega), hd i h1, List.getD_append_right _ _ _ _ h1,
    show i + 1 - A.length = i - A.length + 1 by omega]
  exact RW_back w x z B hB (i - A.length) (by simp at h2; omega)

/-- The fixed data set by `exBeta` (Alg. 3 l. 3, β_w p. 33) satisfy `BetaStatic`. -/
theorem betaStatic_mk (w : GraphInst) (f : ℕ → Fin w.n) (M : Mem) (hf : MapF w f M.map)
    (hex : ExOK w f M) (hcw : CandOK M M.ex.w) (e : ℕ) (he : e = revN w w.h (primP M))
    (hb : M.ex.beta = mkBeta M.map (primP M) e M.ex.u M.ex.l1 M.ex.l2 M.ex.w)
    (hn : M.ex.nodes = mkNodes M.map M.ex.u M.ex.w)
    (hk : M.ex.k = 2 + (pathSteps M.map M.map.length M.ex.u).length) : BetaStatic w M := by
  subst he
  obtain ⟨hu, hl1, hl2, hdv⟩ := hex
  obtain ⟨hwl, hwd⟩ := hcw
  have hp : primP M < w.G.degree w.h := primP_lt_deg w w.h M
  have hlen0 : M.map ≠ [] := fun h => by rw [h] at hu; simp at hu
  have hc : (primP M, revN w w.h (primP M)).1 < (nodeAt M.map 0).deg := by
    rw [hf.2.1 hlen0]; exact hp
  have hRu := RW_path w f M.map hf M.map.length M.ex.u hu hu
  have hRw := RW_path w f M.map hf M.map.length M.ex.w hwl hwl
  have hQu : (pathNodes M.map M.map.length M.ex.u).length =
      (pathSteps M.map M.map.length M.ex.u).length := by rw [pathSteps_eq, List.length_map]
  have hQw : (pathSteps M.map M.map.length M.ex.w).length =
      (pathNodes M.map M.map.length M.ex.w).length := by rw [pathSteps_eq, List.length_map]
  have hQmem := pathNodes_mem w f M.map hf M.map.length M.ex.w hwl
  obtain ⟨A, hA⟩ : ∃ A : List (ℕ × ℕ), A = [(revN w w.h (primP M), primP M)] ++
      pathSteps M.map M.map.length M.ex.u ++ [(M.ex.l1, M.ex.l2)] := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : List (ℕ × ℕ), B =
      (pathSteps M.map M.map.length M.ex.w).reverse.map (fun s => (s.2, s.1)) ++
        [(primP M, revN w w.h (primP M))] := ⟨_, rfl⟩
  have hB' : B = ((pathNodes M.map M.map.length M.ex.w).map
      (fun z => ((nodeAt M.map z).par.2.1, (nodeAt M.map z).par.2.2))).reverse.map
        (fun s => (s.2, s.1)) ++ [(primP M, revN w w.h (primP M))] := by
    rw [hB, pathSteps_eq]
  have hbeta : M.ex.beta = A ++ B := by rw [hb, hA, hB]; simp [mkBeta]
  have hAlen : A.length = M.ex.k := by rw [hA, hk]; simp; omega
  have hBlen : B.length = (pathSteps M.map M.map.length M.ex.w).length + 1 := by rw [hB]; simp
  have hRA : RW w (srN w M) A = some (nbrN w (f M.ex.u) M.ex.l1) := by
    simp only [hA, RW_append, srN, RW_sr w _ hp, Option.bind_some, hRu]
    simp [RW, hl1, hl2]
  have hRB : RW w (srN w M) (B.reverse.map (fun s => (s.2, s.1))) = some (f M.ex.w) := by
    have : B.reverse.map (fun s => (s.2, s.1)) =
        [(revN w w.h (primP M), primP M)] ++ pathSteps M.map M.map.length M.ex.w := by
      rw [hB]; simp [List.map_reverse, Function.comp_def]
    rw [this, RW_append, srN, RW_sr w _ hp, Option.bind_some]
    exact hRw
  have hbn : bn M = A.length + B.length := by simp only [bn, hbeta, List.length_append]
  refine ⟨hb, hn, hk, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hbn]; omega
  · refine ⟨by rw [hbn]; omega, fun i hi => ?_⟩
    simp only [rwPos, bAt, hbeta]
    exact G_pre w _ _ A B hRA i (by omega)
  · intro i hi1 hi2
    rw [hbn] at hi2
    simp only [swPos, bAt, hbeta]
    exact G_suf w _ _ A B hRB i (by omega) (by simp; omega)
  · refine ⟨nbrN w (f M.ex.u) M.ex.l1, ?_, ?_⟩
    · simp only [rwPos, hbeta, ← hAlen, List.take_append_of_le_length le_rfl, List.take_length]
      exact RW_walk w _ _ A hRA
    · have h0 := tail_bound w f M.map hf _ hQmem _ hc 0 (by simp)
      rw [head_nodes M.map M.ex.w hwl] at h0
      simp only [bAt, hbeta, ← hAlen]
      rw [List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self, hdv, ← hwd, hB']
      exact h0
  · intro i hi1 hi2
    rw [hbn] at hi2
    have hLt : ((pathNodes M.map M.map.length M.ex.w).reverse ++ [0]).tail.length =
        (pathNodes M.map M.map.length M.ex.w).length := by simp
    have hN0 : ([0, 1] ++ (pathNodes M.map M.map.length M.ex.u).map (· + 1) ++
        [M.ex.w + 1]).length = M.ex.k + 1 := by
      simp only [List.length_append, List.length_map, List.length_cons, List.length_nil]; omega
    have hnodes : M.ex.nodes.getD i 0 =
        ((pathNodes M.map M.map.length M.ex.w).reverse ++ [0]).getD (i - M.ex.k) 0 + 1 := by
      rw [hn]; unfold mkNodes
      rw [List.reverse_cons, getD_tail_nodes _ _ i (by omega) (by omega), hN0]
      congr 2; omega
    have hbat : bAt M i = B.getD (i - M.ex.k) (0, 0) := by
      simp only [bAt, hbeta]; rw [List.getD_append_right _ _ _ _ (by omega), hAlen]
    rw [hnodes, hbat, hB', Nat.add_sub_cancel]
    exact ⟨Nat.succ_ne_zero _, tail_bound w f M.map hf _ hQmem _ hc _ (by simp; omega)⟩

/-- At the start of a candidate test (`exBeta` pushes `bGo 0 0`), the agent at the storeroom `srN w M`
with `ret = []` is in `BetaState w M 0`: nothing walked yet, `PrefixOK` up to `k` from
`BetaStatic`. -/
theorem betaState0 (w : GraphInst) (M : Mem) (hbs : BetaStatic w M) (hret : M.ex.ret = [])
    (z : Fin w.n) (hz : z = srN w M) : BetaState w M 0 z := by
  obtain ⟨-, -, hk, -, hpre, -⟩ := hbs
  refine ⟨Nat.zero_le _, by rw [max_eq_right (Nat.zero_le _)]; exact hpre, ?_,
    fun h => absurd h (by omega), fun _ => hret, by rw [hret]; rfl⟩
  rw [hz]; rfl

/-! ## The four frames -/

/-- Alg. 3 (`exStart u l1`): with a set abort flag the frame only clears it; otherwise the agent,
at `nbrN (f u) l1` entered by `revN (f u) l1`, records `l2 = entry`, `dv = degree` (`ExOK`) and the
candidates, map nodes of degree `dv` (`CandOK`; the filter also asks `x ≠ u`, `x` not a
neighbour of `u` and port `l2` of `x` unexplored). Keeps `AgentInv`; no move. -/
theorem frameOK_exStart (w : GraphInst) (u l1 : ℕ) : FrameOK w (.exStart u l1) := by
  intro b N Δ z ent m T v hb hdeg hent ⟨hzb, hpe, htr, hen, hab, f, hf, hok⟩
  obtain ⟨hT, hpos⟩ := hok
  subst hT
  simp only [step1]
  split_ifs with ha
  · exact ⟨hzb, hpe, htr, hen, abortOK_of_false _ rfl, f, hf, rfl⟩
  · have habf : m.abort = false := by simpa using ha
    obtain ⟨hu, hl1, hz, he⟩ := hpos habf
    have hz' : z = nbrN w (f u) l1 := Option.some.inj hz
    have he' : ent = some (revN w (f u) l1) := Option.some.inj he
    refine ⟨hzb, hpe, htr, hen, abortOK_of_false _ habf, f, hf, rfl,
      ⟨hu, hl1, ?_, ?_⟩, fun c hc => ?_⟩
    · show revN w (f u) l1 = entryN v
      simp only [entryN, hent, he']
    · show w.G.degree (nbrN w (f u) l1) = v.degree
      rw [hdeg, hz']
    · obtain ⟨hc1, hc2⟩ := List.mem_filter.mp hc
      exact ⟨List.mem_range.mp hc1, (of_decide_eq_true hc2).2.2.1⟩

/-- Alg. 3 l. 3, 23 (`exCand`): no candidate left adds the new node (`mapF_addNode`); otherwise the
next candidate `w` gets `CandOK`, and `home, route [primP], exBeta` is pushed: from H the port
`primP` (below the degree) reaches the storeroom with entry `revN w.h primP`. Keeps `AgentInv`; no move. -/
theorem frameOK_exCand (w : GraphInst) : FrameOK w .exCand := by
  intro b N Δ z ent m T v hb hdeg hent ⟨hzb, hpe, htr, hen, hab, f, hf, hok⟩
  obtain ⟨hT, hex, hcand⟩ := hok
  subst hT
  have habf := abort_false_of m .exCand _ (by simp [StaleFr]) (fun _ h => by cases h)
    (fun _ h => by cases h) hab
  rcases hc : m.ex.cands with _ | ⟨x, rest⟩
  · simp only [step1, hc]
    exact ⟨hzb, hpe, htr, hen, abortOK_of_false _ habf, _, mapF_addNode w f _ hf hex, rfl⟩
  · simp only [step1, hc]
    have hc' : m.ex.cands = x :: rest := hc
    refine ⟨hzb, hpe, htr, hen, abortOK_of_false _ habf, f, hf,
      nbrN w w.h (primP m), some (revN w w.h (primP m)), ?_, rfl,
      ⟨hex, fun c hc2 => hcand c (by rw [hc']; exact List.mem_cons_of_mem _ hc2)⟩,
      hcand x (by rw [hc']; exact List.mem_cons_self), rfl, rfl⟩
    simp [walkTo]
    exact ⟨primP_lt_deg w w.h _, rfl, rfl⟩

/-- β_w (p. 33, Alg. 3 l. 3; `exBeta`): at the storeroom, entered by `revN w.h primP`, the frame sets β,
the expected nodes and `k`; `betaStatic_mk` gives `BetaStatic` and `betaState0` the state before
`bGo 0 0`. Keeps `AgentInv`; no move. -/
theorem frameOK_exBeta (w : GraphInst) : FrameOK w .exBeta := by
  intro b N Δ z ent m T v hb hdeg hent ⟨hzb, hpe, htr, hen, hab, f, hf, hok⟩
  obtain ⟨hT, hexm, hcw, hz, he⟩ := hok
  subst hT
  have habf := abort_false_of m .exBeta _ (by simp [StaleFr]) (fun _ h => by cases h)
    (fun _ h => by cases h) hab
  have hz' : z = srN w m := Option.some.inj hz
  have he' : ent = some (revN w w.h (primP m)) := Option.some.inj he
  have hentry : entryN v = revN w w.h (primP m) := by simp only [entryN, hent, he']
  simp only [step1]
  refine ⟨hzb, hpe, htr, hen, abortOK_of_false _ habf, f, hf, rfl,
    ⟨hexm, hcw, ?_⟩, z, rfl, betaState0 w _ ?_ rfl z hz'⟩
  all_goals exact betaStatic_mk w f _ hf hexm.1 hcw (entryN v) hentry rfl rfl rfl

/-- Alg. 3 (`exAfter`): after a positive Verify (`flag`) the link is recorded quasi-safe by
`addQuasi` (two `setPort`s, `mapF_setPort`); otherwise `exCand` is pushed with `ExMem` kept.
Keeps `AgentInv`; no move. -/
theorem frameOK_exAfter (w : GraphInst) : FrameOK w .exAfter := by
  intro b N Δ z ent m T v hb hdeg hent ⟨hzb, hpe, htr, hen, hab, f, hf, hok⟩
  obtain ⟨hT, hexm⟩ := hok
  subst hT
  have habf := abort_false_of m .exAfter _ (by simp [StaleFr]) (fun _ h => by cases h)
    (fun _ h => by cases h) hab
  simp only [step1]
  split_ifs
  · exact ⟨hzb, hpe, htr, hen, abortOK_of_false _ habf, f,
      mapF_setPort w f _ _ _ _ (mapF_setPort w f _ _ _ _ hf), rfl⟩
  · exact ⟨hzb, hpe, htr, hen, abortOK_of_false _ habf, f, hf, rfl, hexm⟩

end MobilityMatters.Survey.BlackHoleSearch.TokensPortsExplore
