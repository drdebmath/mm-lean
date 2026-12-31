module

public import MobilityMatters.Survey.BlackHoleSearch.Shared.Helpers14
public import MobilityMatters.Survey.BlackHoleSearch.TokensFMovesInv
public import Mathlib.Data.List.Rotate
public import Mathlib.Data.List.Forall2
public import Mathlib.Data.List.GetD

@[expose] public section

/-!
# `dobrevProtocolF`, Lemma 9 invariant: β-walk frames keep it (hub #3364 split)

Source: Dobrev, Flocchini, Královič, Santoro, TCS 472 (2013): Alg. 3 l. 3–14 (pp. 34–35), R1 (p. 32), Lemma 9's proof
(p. 40). Frames `bGo, bChk, cyc` interpreted by `TokensProtocolFaithful.step1F` keep the location-typed
invariant `TokensFMovesInv.AgOK` (`StepPresF`: a `.ctl` result is `AgOK`, an `.act` result is
`AgOKB` and every move is valid and is the cautious step, a `SafeStep`, or Grab-Token l. 4).
Any view consistent with the location (any tokens, any carried count). If a statement is false
for these frames, post the counterexample memory: the invariant (`FPre`/`FExit` of the frame)
is to be corrected in `TokensFMovesInv` by its holder, not worked around.

Restubbed 11 Dec (coordinator ruling 04:5x on the `bGo 3 0` counterexample,
`ownscratch/lane2/StepBetaDegCex.lean`): the statement is unchanged, the invariant was repaired.
`ExReg` now keeps `(nodeAt map x).deg = dv` for candidates, `BetaOK` keeps `deg w = dv` and
`nodes = mkNodes map u w`, and `FPre bGo j`/`bChk j` carry `DegOK w m j` (Alg. 3 l. 14 checks of
positions `k < i ≤ j`). For `bChk j` with `abort = false` the check of position `j + 1` is the
frame's own test (`v.degree = (nodeAt map (nodes[j+1] - 1)).deg`) and gives `DegOK (j + 1)` for the
pushed `bGo (j + 1)`. Port bound at `bGo j`, `k ≤ j < n`: `j = k` from `deg w = dv`; `j > k` from
`DegOK` and `TreeSound` (β step `j` is the parent port of map node `nodes[j] - 1`).

| source | Lean name | status |
|---|---|---|
| Alg. 3 l. 3–14 (pp. 34–35) | `stepPresF_beta` | PROVED |
| Alg. 3 l. 3 (β_w, p. 33): tree path, port bound, tail of β | `beta_facts`, `port_bound` | PROVED |
| Alg. 3 l. 6–8: the two waiting cycles are safe and return | `cycle_ok` | PROVED |
| Alg. 3 l. 11, 15: the return walk along `ret` is safe | `swalk_ret'` | PROVED |

Proof. `Good` fixes the frames below each β frame; `AbortCtx` gives `abort = false` except below
`bChk`. A step `j < k` of β is a step of the safe tree path (`path_ok`, `RWalk`: valid port, node
other than Bh, reverse port leading back) or the new edge `(l1, l2)` of `ExReg`. The cycles of
`bGo` (`cycPorts`, rewritten as the rotation of β, `cyc_true_eq`/`cyc_false_eq`) walk back over
the checked prefix of β to `Sr`, to H and up the tree path of `w`, then down it, to `Sr` and over
the prefix again, so they end at `βnode j`. The cautious step of `bGo` uses the port bound
`port_bound` (`deg w = dv` at `j = k`, `DegOK` at `j > k`, the reverse tree port at the map node
`mkNodes` expects). `bChk` records the actual entry port, which gives `RevOK`, `RetOK` and, from its
degree test, `DegOK (j + 1)`; on a discrepancy `bBack` walks `ret` back (`swalk_ret'`). `cyc` makes
the head step of its `SWalk`.
-/

namespace MobilityMatters.Survey.BlackHoleSearch.TokensFStepBeta
open MobilityMatters.Assemble.BlackHole
open MobilityMatters.Papers.BlackHoleModel hiding Protocol
open TokenPlaces TokensProtocolImplementation TokensProtocolFaithful TokensFMovesInv TokensFStep

/-! ## Ports and links -/

/-- The reverse port of a valid port is valid and leads back. -/
theorem nb_rv {w : GraphInst} {z : Fin w.n} {p : ℕ} (hp : p < w.G.degree z) :
    rv w z p < w.G.degree (nb w z p) ∧ nb w (nb w z p) (rv w z p) = z := by
  have hD := lt_of_lt_of_le hp (w.G.degree_le z)
  have hv := w.G.rev_valid z ⟨p, hD⟩ hp
  rw [nb_eq hp, rv_eq hp]
  refine ⟨hv, ?_⟩
  rw [nb_eq hv]
  simp [w.G.rev_spec z ⟨p, hD⟩ hp]

/-- Walking the concatenated port list `ps ++ qs` from `z` with `walkN` equals walking
`qs` from the node `walkN w z ps` reached after `ps`. -/
theorem walkN_append (w : GraphInst) (z : Fin w.n) (ps qs : List ℕ) :
    walkN w z (ps ++ qs) = walkN w (walkN w z ps) qs := by
  simp only [walkN, List.foldl_append]

/-- Walking `p :: ps` from `z` with `walkN` first moves through port `p` to `nb w z p`,
then follows `ps` from there: `walkN w z (p :: ps) = walkN w (nb w z p) ps`. -/
theorem walkN_cons (w : GraphInst) (z : Fin w.n) (p : ℕ) (ps : List ℕ) :
    walkN w z (p :: ps) = walkN w (nb w z p) ps := rfl

/-- A port list `ps ++ qs` is a safe walk `SWalk w b M` from `z` iff `ps` is a safe walk
from `z` and `qs` is a safe walk from the node `walkN w z ps` reached after `ps`. -/
theorem swalk_append {w : GraphInst} {b : Fin w.n} {M : Mem} :
    ∀ (z : Fin w.n) (ps qs : List ℕ),
      SWalk w b M z (ps ++ qs) ↔ SWalk w b M z ps ∧ SWalk w b M (walkN w z ps) qs
  | z, [], qs => ⟨fun h => ⟨trivial, h⟩, fun h => h.2⟩
  | z, p :: ps, qs => by
    rw [List.cons_append, walkN_cons]
    simp only [SWalk]
    rw [swalk_append (nb w z p) ps qs, and_assoc]

/-- `SafeStep` reads the memory only through the storeroom flags `sr1` and `sr2`. If `M`
and `m` agree on both (`h1 : M.sr1 = m.sr1`, `h2 : M.sr2 = m.sr2`), the safe walk `h` from `z`
along `ps` under `m` is also a `SWalk w b M z ps`. -/
theorem swalk_upd {w : GraphInst} {b : Fin w.n} {M m : Mem} {z : Fin w.n} {ps : List ℕ}
    (h : SWalk w b m z ps) (h1 : M.sr1 = m.sr1) (h2 : M.sr2 = m.sr2) : SWalk w b M z ps :=
  (swalk_same h1 h2 z ps).2 h

/-- `StkOK` is unchanged between memories that are `Same` (agreeing on `map`, `abort`,
`ex`, `sr1` and `sr2`): if the stack `s` is typed from location `l` under `m` (`hs`), it is
typed from `l` under `M` when `h : Same M m`. -/
theorem stkOK_upd {w : GraphInst} {b : Fin w.n} {M m : Mem} {φ : ℕ → Fin w.n}
    {l : Loc w} {s : List Fr} (hs : StkOK w b m φ l s) (h : Same M m) : StkOK w b M φ l s :=
  (stkOK_same h φ s l).2 hs

/-! ## Walks with reverse ports -/

/-- A walk of (port, reverse port) steps from `z`: valid ports, nodes other than Bh, and the
second port leads back. -/
def RWalk (w : GraphInst) (b : Fin w.n) : Fin w.n → List (ℕ × ℕ) → Prop
  | _, [] => True
  | z, s :: t => s.1 < w.G.degree z ∧ nb w z s.1 ≠ b ∧ s.2 < w.G.degree (nb w z s.1) ∧
      nb w (nb w z s.1) s.2 = z ∧ RWalk w b (nb w z s.1) t

/-- A reverse-port walk `RWalk w b z (s ++ t)` splits at the node
`walkN w z (s.map Prod.fst)` reached by the first components of `s`: it holds iff `s` is a
`RWalk` from `z` and `t` is a `RWalk` from that node. -/
theorem rw_append (w : GraphInst) (b : Fin w.n) : ∀ (z : Fin w.n) (s t : List (ℕ × ℕ)),
    RWalk w b z (s ++ t) ↔ RWalk w b z s ∧ RWalk w b (walkN w z (s.map Prod.fst)) t
  | z, [], t => ⟨fun h => ⟨trivial, h⟩, fun h => h.2⟩
  | z, x :: s, t => by
    have h : walkN w z ((x :: s).map Prod.fst) = walkN w (nb w z x.1) (s.map Prod.fst) := rfl
    rw [h, List.cons_append]
    simp only [RWalk, rw_append w b (nb w z x.1) s t, and_assoc]

/-- Any prefix `s.take d` of a reverse-port walk `h : RWalk w b z s` is again a reverse-port
walk from `z`. -/
theorem rw_take_prefix (w : GraphInst) (b : Fin w.n) (z : Fin w.n) (s : List (ℕ × ℕ)) (d : ℕ)
    (h : RWalk w b z s) : RWalk w b z (s.take d) :=
  ((rw_append w b z (s.take d) (s.drop d)).1 (by rw [List.take_append_drop]; exact h)).1

/-- Forgetting the reverse ports, any `RWalk w b z s` gives a safe walk `SWalk w b M` from
`z` along the first components `s.map Prod.fst`, for every memory `M`: each step has a valid
port and lands on a node other than `b`, so it is a `SafeStep`. -/
theorem swalk_of_rw {w : GraphInst} {b : Fin w.n} (M : Mem) :
    ∀ (z : Fin w.n) (s : List (ℕ × ℕ)), RWalk w b z s → SWalk w b M z (s.map Prod.fst)
  | _, [], _ => trivial
  | _, _ :: s, ⟨h1, h2, _, _, h5⟩ => ⟨⟨h1, Or.inl h2⟩, swalk_of_rw M _ s h5⟩

/-- From a reverse-port walk `RWalk w b z s` with `z ≠ b`, walking the recorded second
components of `s` in reverse order from the end node `walkN w z (s.map Prod.fst)` is a safe
walk `SWalk w b M` and returns to `z`; the hypothesis `z ≠ b` ensures the final arrival at `z`
never enters the black hole `b`. -/
theorem rw_back {w : GraphInst} {b : Fin w.n} (M : Mem) :
    ∀ (z : Fin w.n) (s : List (ℕ × ℕ)), z ≠ b → RWalk w b z s →
      SWalk w b M (walkN w z (s.map Prod.fst)) (s.reverse.map Prod.snd) ∧
        walkN w (walkN w z (s.map Prod.fst)) (s.reverse.map Prod.snd) = z
  | z, [], _, _ => ⟨trivial, rfl⟩
  | z, x :: s, hz, ⟨h1, h2, h3, h4, h5⟩ => by
    obtain ⟨ih1, ih2⟩ := rw_back M (nb w z x.1) s h2 h5
    have he : walkN w z ((x :: s).map Prod.fst) = walkN w (nb w z x.1) (s.map Prod.fst) := rfl
    rw [he, List.reverse_cons, List.map_append, swalk_append, walkN_append, ih2]
    refine ⟨⟨ih1, ⟨h3, Or.inl ?_⟩, trivial⟩, h4⟩
    rw [h4]; exact hz

/-! ## The walk β -/

/-- For a position `j < m.ex.beta.length`, the β node `βnode w m (j + 1)` is reached from
`βnode w m j` by the first component `(βport m j).1` of the recorded step `βport m j`. -/
theorem βnode_succ (w : GraphInst) (m : Mem) (j : ℕ) (hj : j < m.ex.beta.length) :
    βnode w m (j + 1) = nb w (βnode w m j) (βport m j).1 := by
  unfold βnode βport
  rw [List.take_add_one, List.getElem?_eq_getElem hj, Option.toList_some, List.map_append,
    walkN_append, List.getD_eq_getElem _ _ hj]
  rfl

/-- Step `i` of β is a valid step to a node other than Bh, and its recorded reverse port leads
back. -/
def IC (w : GraphInst) (b : Fin w.n) (m : Mem) (i : ℕ) : Prop :=
  (βport m i).1 < w.G.degree (βnode w m i) ∧ βnode w m (i + 1) ≠ b ∧
    (βport m i).2 < w.G.degree (βnode w m (i + 1)) ∧
    nb w (βnode w m (i + 1)) (βport m i).2 = βnode w m i

/-- For `j ≤ m.ex.beta.length`, the prefix `m.ex.beta.take j` of β is a reverse-port walk
`RWalk w b (srL w m)` iff every earlier step `i < j` satisfies `IC w b m i` (valid first port,
arrival `βnode w m (i + 1) ≠ b`, and valid recorded second port leading back to
`βnode w m i`). -/
theorem rw_take_iff (w : GraphInst) (b : Fin w.n) (m : Mem) :
    ∀ j, j ≤ m.ex.beta.length → (RWalk w b (srL w m) (m.ex.beta.take j) ↔ ∀ i < j, IC w b m i)
  | 0, _ => by simp [RWalk]
  | j + 1, hj => by
    have hj' : j < m.ex.beta.length := by omega
    have hb : m.ex.beta[j] = βport m j := by
      unfold βport; rw [List.getD_eq_getElem _ _ hj']
    have hn : walkN w (srL w m) ((m.ex.beta.take j).map Prod.fst) = βnode w m j := rfl
    rw [List.take_add_one, List.getElem?_eq_getElem hj', Option.toList_some, rw_append,
      rw_take_iff w b m j hj'.le, hn, hb]
    simp only [RWalk, and_true]
    rw [← βnode_succ w m j hj']
    constructor
    · rintro ⟨h1, h2⟩ i hi
      rcases Nat.lt_or_ge i j with hi' | hi'
      · exact h1 i hi'
      · obtain rfl : i = j := by omega
        exact h2
    · intro h
      exact ⟨fun i hi => h i (by omega), h j (by omega)⟩

/-- If `i < m.ex.beta.length`, the first port `(βport m i).1` is valid at `βnode w m i`
(`hp`), the next node `βnode w m (i + 1)` is not `b` (`hn`), and the recorded second port equals
the actual entry port `βent w m i` (`hr`), then `IC w b m i` holds: by `nb_rv` the reverse port
is valid at `βnode w m (i + 1)` and leads back to `βnode w m i`. -/
theorem ic_of_rev {w : GraphInst} {b : Fin w.n} (m : Mem) (i : ℕ) (hi : i < m.ex.beta.length)
    (hp : (βport m i).1 < w.G.degree (βnode w m i)) (hn : βnode w m (i + 1) ≠ b)
    (hr : (βport m i).2 = βent w m i) : IC w b m i := by
  obtain ⟨h1, h2⟩ := nb_rv hp
  have hs := βnode_succ w m i hi
  refine ⟨hp, hn, ?_, ?_⟩
  · rw [hr, hs]; exact h1
  · rw [hr, hs]; exact h2

/-! ## The safe tree paths -/

theorem path_ok {w : GraphInst} {b : Fin w.n} (mp : List NodeRec) (φ : ℕ → Fin w.n)
    (ht : TreeSound w b mp φ) : ∀ f x, x < mp.length → x ≤ f →
      RWalk w b w.h (pathSteps mp f x) ∧
      walkN w w.h ((pathSteps mp f x).map Prod.fst) = φ x ∧
      List.Forall₂ (fun (s : ℕ × ℕ) (y : ℕ) => s.2 < (nodeAt mp y).deg)
        (pathSteps mp f x) (pathNodes mp f x)
  | 0, x, _, hx => by
    obtain rfl : x = 0 := by omega
    exact ⟨trivial, ht.1.symm, List.Forall₂.nil⟩
  | f + 1, x, hxl, hx => by
    by_cases h0 : x = 0
    · subst h0
      simp only [pathSteps, pathNodes, ↓reduceIte]
      exact ⟨trivial, ht.1.symm, List.Forall₂.nil⟩
    · obtain ⟨hp1, hp2, hp3, hp4⟩ := ht.2.2 x (Nat.pos_of_ne_zero h0) hxl
      obtain ⟨ih1, ih2, ih3⟩ := path_ok mp φ ht f (nodeAt mp x).par.1 (by omega) (by omega)
      obtain ⟨hxb, hxd⟩ := ht.2.1 x hxl
      obtain ⟨hr1, hr2⟩ := nb_rv hp2
      simp only [pathSteps, pathNodes, h0, ↓reduceIte]
      refine ⟨(rw_append w b _ _ _).2 ⟨ih1, ?_⟩, ?_,
        List.rel_append ih3 (List.Forall₂.cons ?_ List.Forall₂.nil)⟩
      · rw [ih2]
        refine ⟨hp2, ?_, ?_, ?_, trivial⟩
        · show nb w _ _ ≠ b
          rw [hp3]; exact hxb
        · show (nodeAt mp x).par.2.2 < _
          rw [hp4]; exact hr1
        · show nb w _ (nodeAt mp x).par.2.2 = _
          rw [hp4]; exact hr2
      · rw [List.map_append, walkN_append, ih2]; exact hp3
      · show (nodeAt mp x).par.2.2 < (nodeAt mp x).deg
        rw [hp4, hxd, ← hp3]; exact hr1

theorem nodes_tail (mp : List NodeRec) : ∀ f x, x ≤ f →
    (x + 1) :: ((0 :: pathNodes mp f x).reverse.tail.map (· + 1)) =
      (0 :: pathNodes mp f x).reverse.map (· + 1)
  | 0, x, hx => by
    obtain rfl : x = 0 := by omega
    simp [pathNodes]
  | f + 1, x, _ => by
    by_cases h0 : x = 0
    · subst h0; simp [pathNodes]
    · simp [pathNodes, h0]

/-- The facts about β used by the frames (from `TreeSound`, `ExReg`, `BetaOK`). -/
theorem beta_facts {w : GraphInst} {b : Fin w.n} (hb : b ≠ w.h) (m : Mem) (φ : ℕ → Fin w.n)
    (ht : TreeSound w b m.map φ) (hr : ExReg w b m φ) (hB : BetaOK w m) :
    m.ex.k + (pathSteps m.map m.map.length m.ex.w).length + 1 = m.ex.beta.length ∧
    RWalk w b (srL w m) (m.ex.beta.take m.ex.k) ∧
    βnode w m m.ex.k = nb w (φ m.ex.u) m.ex.l1 ∧
    RWalk w b w.h (pathSteps m.map m.map.length m.ex.w) ∧
    (∀ c, c ≤ (pathSteps m.map m.map.length m.ex.w).length →
      m.ex.beta.drop (m.ex.k + c) =
        ((pathSteps m.map m.map.length m.ex.w).take
          ((pathSteps m.map m.map.length m.ex.w).length - c)).reverse.map (fun s => (s.2, s.1)) ++
        [(primP m, rv w w.h (primP m))]) ∧
    (∀ j, m.ex.k ≤ j → j < m.ex.beta.length →
      (βport m j).1 < (nodeAt m.map (m.ex.nodes.getD j 0 - 1)).deg ∧
        m.ex.nodes.getD j 0 ≠ 0) ∧
    m.ex.nodes.getD m.ex.k 0 = m.ex.w + 1 := by
  obtain ⟨hu, hl1, hnb, hl2, -, -⟩ := hr
  obtain ⟨hwL, hβ, hk, -, hnodes⟩ := hB
  have hpr : primP m < w.G.degree w.h := by
    have := two_le_degree_home w
    unfold primP; split <;> omega
  obtain ⟨hu1, hu2, hu3⟩ := path_ok m.map φ ht m.map.length m.ex.u hu hu.le
  obtain ⟨hw1, -, hw3⟩ := path_ok m.map φ ht m.map.length m.ex.w hwL hwL.le
  have hsplit : m.ex.beta =
      ([(rv w w.h (primP m), primP m)] ++ pathSteps m.map m.map.length m.ex.u ++
        [(m.ex.l1, m.ex.l2)]) ++
      ((pathSteps m.map m.map.length m.ex.w).reverse.map (fun s => (s.2, s.1)) ++
        [(primP m, rv w w.h (primP m))]) := by
    rw [hβ, mkBeta]; simp only [List.append_assoc]
  have hA : ([(rv w w.h (primP m), primP m)] ++ pathSteps m.map m.map.length m.ex.u ++
      [(m.ex.l1, m.ex.l2)]).length = m.ex.k := by
    simp only [List.length_append, List.length_singleton]; omega
  have hAN : ([0, 1] ++ (pathNodes m.map m.map.length m.ex.u).map (· + 1)).length = m.ex.k := by
    simp only [List.length_append, List.length_map, List.length_cons, List.length_nil]
    rw [← hu3.length_eq]; omega
  have hnodes3 : m.ex.nodes = ([0, 1] ++ (pathNodes m.map m.map.length m.ex.u).map (· + 1)) ++
      ((m.ex.w + 1) :: (((0 :: pathNodes m.map m.map.length m.ex.w).reverse.tail.map (· + 1)) ++
        [0])) := by
    rw [hnodes, mkNodes]; simp only [List.append_assoc, List.cons_append, List.nil_append]
  have hnodes2 : m.ex.nodes = ([0, 1] ++ (pathNodes m.map m.map.length m.ex.u).map (· + 1)) ++
      (((0 :: pathNodes m.map m.map.length m.ex.w).reverse.map (· + 1)) ++ [0]) := by
    rw [hnodes3, ← nodes_tail m.map m.map.length m.ex.w hwL.le]; rfl
  obtain ⟨hr1, hr2⟩ := nb_rv hpr
  have hs : nb w (srL w m) (rv w w.h (primP m)) = w.h := hr2
  have hRA : RWalk w b (srL w m) ([(rv w w.h (primP m), primP m)] ++
      pathSteps m.map m.map.length m.ex.u ++ [(m.ex.l1, m.ex.l2)]) := by
    rw [List.append_assoc, List.singleton_append]
    refine ⟨hr1, ?_, ?_, ?_, ?_⟩
    · show nb w (srL w m) (rv w w.h (primP m)) ≠ b
      rw [hs]; exact hb.symm
    · show primP m < w.G.degree (nb w (srL w m) (rv w w.h (primP m)))
      rw [hs]; exact hpr
    · show nb w (nb w (srL w m) (rv w w.h (primP m))) (primP m) = srL w m
      rw [hs]; rfl
    · show RWalk w b (nb w (srL w m) (rv w w.h (primP m))) _
      rw [hs, rw_append, hu2]
      obtain ⟨h1, h2⟩ := nb_rv hl1
      refine ⟨hu1, hl1, hnb, ?_, ?_, trivial⟩
      · show m.ex.l2 < _
        rw [hl2]; exact h1
      · show nb w _ m.ex.l2 = _
        rw [hl2]; exact h2
  have hFr : List.Forall₂ (fun (s : ℕ × ℕ) (y : ℕ) => s.1 < (nodeAt m.map y).deg)
      ((pathSteps m.map m.map.length m.ex.w).reverse.map (fun s => (s.2, s.1)) ++
        [(primP m, rv w w.h (primP m))]) ((0 :: pathNodes m.map m.map.length m.ex.w).reverse) := by
    rw [List.reverse_cons]
    refine List.rel_append ?_ (List.Forall₂.cons ?_ List.Forall₂.nil)
    · rw [List.forall₂_map_left_iff]; exact List.forall₂_reverse_iff.2 hw3
    · show primP m < (nodeAt m.map 0).deg
      rw [(ht.2.1 0 (by omega)).2, ht.1]; exact hpr
  refine ⟨?_, ?_, ?_, hw1, ?_, ?_, ?_⟩
  · rw [hsplit]; simp only [List.length_append, List.length_map, List.length_reverse,
      List.length_singleton]; omega
  · rw [hsplit, List.take_left' hA]; exact hRA
  · unfold βnode
    rw [hsplit, List.take_left' hA, List.append_assoc, List.singleton_append, List.map_cons,
      walkN_cons, hs, List.map_append, walkN_append, hu2]
    rfl
  · intro c hc
    rw [hsplit, ← hA, List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append,
      Nat.add_sub_cancel_left, List.drop_append_of_le_length (by simp; omega), ← List.map_drop,
      List.drop_reverse]
  · intro j hkj hjn
    obtain ⟨c, rfl⟩ : ∃ c, j = m.ex.k + c := ⟨j - m.ex.k, by omega⟩
    have hlen : m.ex.beta.length = m.ex.k + ((pathSteps m.map m.map.length m.ex.w).length + 1) := by
      rw [hsplit]; simp only [List.length_append, List.length_map, List.length_reverse,
        List.length_singleton]; omega
    have hcB : c < ((pathSteps m.map m.map.length m.ex.w).reverse.map (fun s => (s.2, s.1)) ++
        [(primP m, rv w w.h (primP m))]).length := by simp; omega
    have hcN : c < ((0 :: pathNodes m.map m.map.length m.ex.w).reverse).length := by
      rw [← hFr.length_eq]; exact hcB
    have hR := hFr.get hcB hcN
    have hport : βport m (m.ex.k + c) =
        ((pathSteps m.map m.map.length m.ex.w).reverse.map (fun s => (s.2, s.1)) ++
          [(primP m, rv w w.h (primP m))])[c] := by
      unfold βport
      rw [hsplit, ← hA, List.getD_append_right _ _ _ _ (Nat.le_add_right _ _),
        Nat.add_sub_cancel_left, List.getD_eq_getElem _ _ hcB]
    have hnd : m.ex.nodes.getD (m.ex.k + c) 0 =
        ((0 :: pathNodes m.map m.map.length m.ex.w).reverse)[c] + 1 := by
      rw [hnodes2, ← hAN, List.getD_append_right _ _ _ _ (Nat.le_add_right _ _),
        Nat.add_sub_cancel_left, List.getD_append _ _ _ _ (by simpa using hcN),
        List.getD_eq_getElem _ _ (by simpa using hcN)]
      simp only [List.getElem_map]
    rw [hport, hnd]
    simp only [List.get_eq_getElem] at hR
    exact ⟨by simpa using hR, by omega⟩
  · rw [hnodes3, ← hAN, List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self]
    rfl

/-- The port bound at `bGo j`, `k ≤ j < n`: from `deg w = dv` (`j = k`) or `DegOK` (`j > k`). -/
theorem port_bound {w : GraphInst} {b : Fin w.n} (m : Mem) (φ : ℕ → Fin w.n) (j : ℕ)
    (hr : ExReg w b m φ) (hB : BetaOK w m) (hD : DegOK w m j)
    (hvk : βnode w m m.ex.k = nb w (φ m.ex.u) m.ex.l1)
    (hU : ∀ j, m.ex.k ≤ j → j < m.ex.beta.length →
      (βport m j).1 < (nodeAt m.map (m.ex.nodes.getD j 0 - 1)).deg ∧ m.ex.nodes.getD j 0 ≠ 0)
    (hk0 : m.ex.nodes.getD m.ex.k 0 = m.ex.w + 1) (hkj : m.ex.k ≤ j)
    (hjn : j < m.ex.beta.length) : (βport m j).1 < w.G.degree (βnode w m j) := by
  obtain ⟨h1, h2⟩ := hU j hkj hjn
  rcases Nat.lt_or_ge m.ex.k j with hlt | hge
  · rw [hD j hlt le_rfl h2]; exact h1
  · obtain rfl : j = m.ex.k := by omega
    rw [hk0, Nat.add_sub_cancel, hB.2.2.2.1, hr.2.2.2.2.1, ← hvk] at h1
    exact h1

/-! ## The return walk of `bBack` -/

theorem swalk_ret {w : GraphInst} {b : Fin w.n} (m M : Mem) (k : ℕ) : ∀ c,
    k + c ≤ m.ex.beta.length →
    (∀ i, k ≤ i → i < k + c → (βport m i).1 < w.G.degree (βnode w m i)) →
    (∀ i, k ≤ i → i ≤ k + c → βnode w m i ≠ b) →
    SWalk w b M (βnode w m (k + c)) (((List.range c).map (fun t => βent w m (k + t))).reverse)
  | 0, _, _, _ => by simp [SWalk]
  | c + 1, hc, hv, hn => by
    rw [List.range_succ, List.map_append, List.reverse_append]
    simp only [List.map_cons, List.map_nil, List.reverse_cons, List.reverse_nil, List.nil_append,
      List.singleton_append]
    have hlt : k + c < m.ex.beta.length := by omega
    obtain ⟨h1, h2⟩ := nb_rv (hv (k + c) (by omega) (by omega))
    have hs : βnode w m (k + (c + 1)) = nb w (βnode w m (k + c)) (βport m (k + c)).1 :=
      βnode_succ w m (k + c) hlt
    rw [hs]
    refine ⟨⟨h1, Or.inl ?_⟩, ?_⟩
    · show nb w _ (rv w _ _) ≠ b
      rw [h2]; exact hn _ (by omega) (by omega)
    · show SWalk w b M (nb w _ (rv w _ _)) _
      rw [h2]
      exact swalk_ret m M k c (by omega) (fun i h1 h2 => hv i h1 (by omega))
        (fun i h1 h2 => hn i h1 (by omega))

theorem swalk_ret' {w : GraphInst} {b : Fin w.n} (m M : Mem) (k j : ℕ) (hkj : k ≤ j)
    (hjn : j ≤ m.ex.beta.length)
    (hv : ∀ i, k ≤ i → i < j → (βport m i).1 < w.G.degree (βnode w m i))
    (hn : ∀ i, k ≤ i → i ≤ j → βnode w m i ≠ b) :
    SWalk w b M (βnode w m j) (((List.range (j - k)).map (fun t => βent w m (k + t))).reverse) := by
  have := swalk_ret m M k (j - k) (by omega) (by rw [Nat.add_sub_cancel' hkj]; exact hv)
    (by rw [Nat.add_sub_cancel' hkj]; exact hn)
  rwa [Nat.add_sub_cancel' hkj] at this

theorem retOK_succ {w : GraphInst} (m : Mem) (j : ℕ) (hkj : m.ex.k ≤ j) (h : RetOK w m j) :
    βent w m j :: m.ex.ret =
      ((List.range (j + 1 - m.ex.k)).map (fun t => βent w m (m.ex.k + t))).reverse := by
  unfold RetOK at h
  rw [h, show j + 1 - m.ex.k = (j - m.ex.k) + 1 by omega, List.range_succ, List.map_append,
    List.reverse_append]
  simp only [List.map_cons, List.map_nil, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.singleton_append]
  rw [Nat.add_sub_cancel' hkj]

/-! ## The waiting cycles of Alg. 3 l. 6–8 -/

theorem idx_eq (n j t : ℕ) (ht : t < n) : (j + (t + 1) * (n - 1)) % n = (n - 1 - t + j) % n := by
  obtain ⟨q, rfl⟩ : ∃ q, n = q + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  have e1 : j + (t + 1) * q = (q - t + j) + t * (q + 1) := by
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_one]; omega
  rw [e1, Nat.add_mul_mod_self_right]

theorem cycPorts_true (β : List (ℕ × ℕ)) : ∀ (l j : ℕ), j < β.length →
    cycPorts β true j l = (List.range l).map (fun t => (β.getD ((j + t) % β.length) (0, 0)).1)
  | 0, _, _ => rfl
  | l + 1, j, hj => by
    have hn : β.length ≠ 0 := by omega
    simp only [cycPorts, hn, ↓reduceIte]
    rw [cycPorts_true β l _ (Nat.mod_lt _ (by omega)), List.range_succ_eq_map, List.map_cons,
      List.map_map]
    congr 1
    · simp [Nat.mod_eq_of_lt hj]
    · apply List.map_congr_left
      intro t _
      simp only [Function.comp, Nat.mod_add_mod, Nat.succ_eq_add_one]
      rw [show j + 1 + t = j + (t + 1) by omega]

theorem cycPorts_false (β : List (ℕ × ℕ)) : ∀ (l j : ℕ), j < β.length →
    cycPorts β false j l =
      (List.range l).map (fun t => (β.getD ((j + (t + 1) * (β.length - 1)) % β.length) (0, 0)).2)
  | 0, _, _ => rfl
  | l + 1, j, hj => by
    have hn : β.length ≠ 0 := by omega
    have hidx : ∀ t, j + β.length - 1 + (t + 1) * (β.length - 1) =
        j + (t + 1 + 1) * (β.length - 1) := by
      intro t
      rw [Nat.add_mul (t + 1) 1, Nat.one_mul]
      omega
    simp only [cycPorts, hn, ↓reduceIte]
    rw [cycPorts_false β l _ (Nat.mod_lt _ (by omega)), List.range_succ_eq_map, List.map_cons,
      List.map_map]
    congr 1
    · rw [Nat.zero_add, Nat.one_mul, show j + (β.length - 1) = j + β.length - 1 by omega]
    · apply List.map_congr_left
      intro t _
      simp only [Function.comp, Nat.mod_add_mod, Nat.succ_eq_add_one, hidx]

theorem cyc_true_eq (β : List (ℕ × ℕ)) (j : ℕ) (hj : j < β.length) :
    cycPorts β true j β.length = (β.drop j ++ β.take j).map Prod.fst := by
  rw [cycPorts_true β _ j hj, ← List.rotate_eq_drop_append_take hj.le]
  apply List.ext_getElem (by simp)
  intro t h1 h2
  rw [List.getElem_map, List.getElem_map, List.getElem_range, List.getElem_rotate,
    List.getD_eq_getElem _ _ (Nat.mod_lt _ (by omega))]
  simp only [Nat.add_comm t j]

theorem cyc_false_eq (β : List (ℕ × ℕ)) (j : ℕ) (hj : j < β.length) :
    cycPorts β false j β.length = ((β.drop j ++ β.take j).reverse).map Prod.snd := by
  rw [cycPorts_false β _ j hj, ← List.rotate_eq_drop_append_take hj.le]
  apply List.ext_getElem (by simp)
  intro t h1 h2
  have ht : t < β.length := by simpa using h1
  rw [List.getElem_map, List.getElem_map, List.getElem_range, idx_eq _ j t ht,
    List.getD_eq_getElem _ _ (Nat.mod_lt _ (by omega)), List.getElem_reverse, List.getElem_rotate]
  simp only [List.length_rotate]

/-- The two waiting cycles pushed by `bGo` (Alg. 3 l. 6–8): the backward cycle of `n` steps and
the forward cycle of `n` steps are safe walks, and the forward one ends where the backward one
started. -/
theorem cycle_ok {w : GraphInst} {b : Fin w.n} (hb : b ≠ w.h) (m M : Mem) (j : ℕ)
    (Q : List (ℕ × ℕ)) (hj : j < m.ex.beta.length) (hpr : primP m < w.G.degree w.h)
    (hsrL : srL w m ≠ b) (hic : RWalk w b (srL w m) (m.ex.beta.take j))
    (hQ : RWalk w b w.h Q)
    (hdrop : m.ex.beta.drop j =
      Q.reverse.map (fun s => (s.2, s.1)) ++ [(primP m, rv w w.h (primP m))]) :
    SWalk w b M (βnode w m j) (cycPorts m.ex.beta false j m.ex.beta.length) ∧
    SWalk w b M (walkN w (βnode w m j) (cycPorts m.ex.beta false j m.ex.beta.length))
      (cycPorts m.ex.beta true j m.ex.beta.length) ∧
    walkN w (walkN w (βnode w m j) (cycPorts m.ex.beta false j m.ex.beta.length))
      (cycPorts m.ex.beta true j m.ex.beta.length) = βnode w m j := by
  have hb' : ((m.ex.beta.drop j ++ m.ex.beta.take j).reverse).map Prod.snd =
      (m.ex.beta.take j).reverse.map Prod.snd ++ (rv w w.h (primP m) :: Q.map Prod.fst) := by
    rw [hdrop]; simp [Function.comp_def]
  have hf' : (m.ex.beta.drop j ++ m.ex.beta.take j).map Prod.fst =
      Q.reverse.map Prod.snd ++ (primP m :: (m.ex.beta.take j).map Prod.fst) := by
    rw [hdrop]; simp [Function.comp_def]
  rw [cyc_false_eq _ _ hj, cyc_true_eq _ _ hj, hb', hf']
  have hbn : βnode w m j = walkN w (srL w m) ((m.ex.beta.take j).map Prod.fst) := rfl
  obtain ⟨hb1, hb2⟩ := rw_back M (srL w m) _ hsrL hic
  obtain ⟨hq1, hq2⟩ := rw_back M w.h Q (Ne.symm hb) hQ
  have hf1 := swalk_of_rw M w.h Q hQ
  have hf2 := swalk_of_rw M (srL w m) _ hic
  obtain ⟨hr1, hr2⟩ := nb_rv hpr
  have hsr' : nb w (srL w m) (rv w w.h (primP m)) = w.h := hr2
  have hT : walkN w (walkN w (srL w m) ((m.ex.beta.take j).map Prod.fst))
      ((m.ex.beta.take j).reverse.map Prod.snd ++ (rv w w.h (primP m) :: Q.map Prod.fst)) =
      walkN w w.h (Q.map Prod.fst) := by
    rw [walkN_append, hb2, walkN_cons, hsr']
  rw [hbn, hT]
  refine ⟨?_, ?_, ?_⟩
  · rw [swalk_append, hb2]
    refine ⟨hb1, ⟨hr1, Or.inl ?_⟩, ?_⟩
    · rw [hsr']; exact Ne.symm hb
    · rw [hsr']; exact hf1
  · rw [swalk_append, hq2]
    exact ⟨hq1, ⟨hpr, Or.inl hsrL⟩, hf2⟩
  · rw [walkN_append, hq2]
    rfl

/-! ## The β-walk frames -/

/-- The β-walk frames keep the invariant. -/
theorem stepPresF_beta (w : GraphInst) (b : Fin w.n) (hb : b ≠ w.h) (N Δ : ℕ) (f : Fr)
    (hf : grpBeta f = true) : StepPresF w b N Δ f := by
  intro z e m rest v hok _htb hstk hdeg hent
  obtain ⟨hzb, hE, hg, hks, hac, φ, hts, hst, -⟩ := hok
  rw [hstk] at hg hst
  have hsr : m.sr1 = true ∨ m.sr2 = true := by
    by_contra hc
    simp only [not_or, Bool.not_eq_true] at hc
    have h1 := (hks hc.1 hc.2).1 f (by rw [hstk]; exact List.mem_cons_self ..)
    cases f <;> simp [grpBeta, iniFr] at hf h1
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
  have hpr : primP m < w.G.degree w.h := by
    have := two_le_degree_home w
    unfold primP; split <;> omega
  cases f
  case bGo j lp =>
    have hab := hab0 rfl
    have hr : rest = [.mainLoop] := hg
    subst hr
    obtain ⟨⟨hreg, hbeta, hjn, hz, hvis, hrev, hret, hdg⟩, -⟩ := hst
    have hz' : z = βnode w m j := hz
    obtain ⟨hlen, hRk, hvk, hRw, hdrop, hU, hk0⟩ := beta_facts hb m φ hts hreg hbeta
    have hsrL : srL w m ≠ b := (hvis 0 (Nat.zero_le _)).1
    change ResOK w b z e (step1 N Δ v { m with stk := [.mainLoop] } (.bGo j lp))
    simp only [step1]
    split_ifs with h1 h2 h3 h4
    · obtain rfl : j = m.ex.beta.length := le_antisymm hjn h1
      refine agOK_mk hzb hE (by simp [push, TokensInterpreterGoodIni.Good,
        TokensInterpreterGoodIni.Ctx]) hsr hab φ hts ?_ (by simp [push, TopCtx])
      exact ⟨⟨hreg, hbeta, hvis, hrev⟩, fun _ _ => ⟨⟨hreg, hbeta.1⟩,
        fun _ _ => ⟨trivial, fun _ h => h.elim⟩⟩⟩
    · have hIC := (rw_take_iff w b m m.ex.k (by omega)).1 hRk j h2
      obtain ⟨hp, hn1, -, -⟩ := hIC
      have hp' : (βport m j).1 < w.G.degree z := by rw [hz']; exact hp
      have hnext : nb w z (βport m j).1 = βnode w m (j + 1) := by
        rw [hz', βnode_succ w m j (by omega)]
      have hnb1 : nb w z (βport m j).1 ≠ b := by rw [hnext]; exact hn1
      refine ⟨fun h => (by cases h), fun q hq => ?_⟩
      cases hq
      refine ⟨hp', Or.inr (Or.inl ⟨hp', Or.inl hnb1⟩), fun _ => ?_⟩
      refine agOKB_move (e := e) hp' hzb hnb1 (by simp [push, TokensInterpreterGoodIni.Good,
        TokensInterpreterGoodIni.Ctx]) hsr hab φ hts ?_ trivial
      have hret0 : m.ex.ret = [] := by
        rw [hret, show j - m.ex.k = 0 by omega]; rfl
      refine ⟨⟨hreg, hbeta, Nat.succ_le_of_lt (by omega : j < m.ex.beta.length), hnext, ?_, ?_, ?_, ?_⟩,
        fun _ _ => ⟨trivial, fun _ h => h.elim⟩⟩
      · intro i hi
        refine ⟨?_, fun hlt => ?_⟩
        · rcases Nat.lt_or_ge i (j + 1) with hi' | hi'
          · exact (hvis i (by omega)).1
          · obtain rfl : i = j + 1 := by omega
            exact hn1
        · rcases Nat.lt_or_ge i j with hi' | hi'
          · exact (hvis i hi'.le).2 hi'
          · obtain rfl : i = j := by omega
            exact hp
      · intro i (hi1 : m.ex.k ≤ i) hi2
        exfalso; omega
      · show m.ex.ret = ((List.range (j + 1 - m.ex.k)).map (fun t => βent w m (m.ex.k + t))).reverse
        rw [hret0, show j + 1 - m.ex.k = 0 by omega]; rfl
      · intro i (hi1 : m.ex.k < i) hi2
        exfalso; omega
    · have hkj : m.ex.k ≤ j := by omega
      have hjn' : j < m.ex.beta.length := by omega
      obtain ⟨c, rfl⟩ : ∃ c, j = m.ex.k + c := ⟨j - m.ex.k, by omega⟩
      have hc : c ≤ (pathSteps m.map m.map.length m.ex.w).length := by omega
      have hic : RWalk w b (srL w m) (m.ex.beta.take (m.ex.k + c)) := by
        refine (rw_take_iff w b m _ hjn'.le).2 (fun i hi => ?_)
        rcases Nat.lt_or_ge i m.ex.k with hik | hik
        · exact (rw_take_iff w b m m.ex.k (by omega)).1 hRk i hik
        · exact ic_of_rev m i (by omega) ((hvis i hi.le).2 hi) (hvis (i + 1) hi).1
            (hrev i hik hi)
      have hQ := rw_take_prefix w b w.h _ ((pathSteps m.map m.map.length m.ex.w).length - c) hRw
      obtain ⟨hc1, hc2, hc3⟩ := cycle_ok hb m m _ _ hjn' hpr hsrL hic hQ (hdrop c hc)
      refine agOK_mk hzb hE (by simp [push, TokensInterpreterGoodIni.Good,
        TokensInterpreterGoodIni.Ctx]) hsr hab φ hts ?_ (by simp [push, TopCtx])
      refine ⟨?_, fun l1 hl1 => ⟨trivial, fun l2 hl2 => ⟨?_, fun l3 hl3 =>
        ⟨⟨hreg, hbeta, hjn, ?_, hvis, hrev, hret, hdg⟩, fun _ _ => ⟨trivial, fun _ h => h.elim⟩⟩⟩⟩⟩
      · show SWalk w b _ z (cycPorts m.ex.beta false (m.ex.k + c) m.ex.beta.length)
        rw [hz']; exact swalk_upd hc1 rfl rfl
      · have hl : l2.z = walkN w (βnode w m (m.ex.k + c))
            (cycPorts m.ex.beta false (m.ex.k + c) m.ex.beta.length) := by
          rw [hl2, hl1]
          show walkN w z (cycPorts m.ex.beta false (m.ex.k + c) m.ex.beta.length) = _
          rw [hz']
        show SWalk w b _ l2.z (cycPorts m.ex.beta true (m.ex.k + c) m.ex.beta.length)
        rw [hl]; exact swalk_upd hc2 rfl rfl
      · show l3.z = βnode w m (m.ex.k + c)
        rw [hl3]
        show walkN w l2.z (cycPorts m.ex.beta true (m.ex.k + c) m.ex.beta.length) = _
        rw [hl2, hl1]
        show walkN w (walkN w z (cycPorts m.ex.beta false (m.ex.k + c) m.ex.beta.length))
          (cycPorts m.ex.beta true (m.ex.k + c) m.ex.beta.length) = _
        rw [hz']; exact hc3
    · have hkj : m.ex.k ≤ j := by omega
      refine agOK_mk hzb hE (by simp [push, TokensInterpreterGoodIni.Good,
        TokensInterpreterGoodIni.Ctx]) hsr hab φ hts ?_ (by simp [push, TopCtx])
      refine ⟨?_, fun _ _ => ⟨hreg, fun _ _ => ⟨trivial, fun _ h => h.elim⟩⟩⟩
      show SWalk w b _ z m.ex.ret
      rw [hret, hz']
      exact swalk_ret' m _ m.ex.k j hkj hjn (fun i _ h2 => (hvis i h2.le).2 h2)
        (fun i _ h2 => (hvis i h2).1)
    · have hkj : m.ex.k ≤ j := by omega
      have hjn' : j < m.ex.beta.length := by omega
      have hport := port_bound m φ j hreg hbeta hdg hvk hU hk0 hkj hjn'
      have hport' : (βport m j).1 < w.G.degree z := by rw [hz']; exact hport
      refine agOK_mk hzb hE (by simp [push, TokensInterpreterGoodIni.Good,
        TokensInterpreterGoodIni.Ctx, TokensInterpreterGoodIni.IsCi]) hsr hab φ hts ?_ ?_
      · refine ⟨trivial, fun l1 hl1 => ⟨⟨hreg, hbeta, hkj, hjn', hvis, hrev, hret, hdg, hport,
          fun h => absurd (hab.symm.trans h) Bool.false_ne_true, fun _ => ⟨?_, ?_⟩⟩,
          fun _ _ => ⟨trivial, fun _ h => h.elim⟩⟩⟩
        · rw [hl1.1]; show nb w z (βport m j).1 = βnode w m (j + 1)
          rw [hz', βnode_succ w m j hjn']
        · rw [hl1.2]; show some (rv w z (βport m j).1) = some (βent w m j); rw [hz']; rfl
      · exact ⟨hport', Or.inr (Or.inr ⟨rfl, j, rfl, hz', rfl⟩)⟩
  case bChk j =>
    have hr : rest = [.mainLoop] := hg
    subst hr
    obtain ⟨⟨hreg, hbeta, hkj, hjn, hvis, hrev, hret, hdg, hport, habT, habF⟩, -⟩ := hst
    change ResOK w b z e (step1 N Δ v { m with stk := [.mainLoop] } (.bChk j))
    cases hab : m.abort
    · obtain ⟨hz1, he1⟩ := habF hab
      have hz1' : z = βnode w m (j + 1) := hz1
      have he1' : e = some (βent w m j) := he1
      have hen : entryN v = βent w m j := by simp [entryN, hent, he1']
      have hzj : βnode w m (j + 1) ≠ b := by rw [← hz1']; exact hzb
      have hvis' : VisitedOK w b m (j + 1) := by
        intro i hi
        refine ⟨?_, fun hlt => ?_⟩
        · rcases Nat.lt_or_ge i (j + 1) with h | h
          · exact (hvis i (by omega)).1
          · obtain rfl : i = j + 1 := by omega
            exact hzj
        · rcases Nat.lt_or_ge i j with h | h
          · exact (hvis i h.le).2 h
          · obtain rfl : i = j := by omega
            exact hport
      have hretS := retOK_succ m j hkj hret
      simp only [step1, Bool.false_eq_true, ↓reduceIte]
      split
      · rename_i hc
        refine agOK_mk hzb hE (by simp [push, TokensInterpreterGoodIni.Good,
          TokensInterpreterGoodIni.Ctx]) hsr rfl φ hts ?_ (by simp [push, TopCtx])
        refine ⟨⟨hreg, hbeta, Nat.succ_le_of_lt hjn, hz1', hvis', ?_, ?_, ?_⟩,
          fun _ _ => ⟨trivial, fun _ h => h.elim⟩⟩
        · intro i h1 h2
          rcases Nat.lt_or_ge i j with h | h
          · exact hrev i h1 h
          · obtain rfl : i = j := by omega
            exact hc.1.symm.trans hen
        · show entryN v :: m.ex.ret = _
          rw [hen]; exact hretS
        · intro i h1 h2 h3
          rcases Nat.lt_or_ge i (j + 1) with h | h
          · exact hdg i h1 (by omega) h3
          · obtain rfl : i = j + 1 := by omega
            show w.G.degree (βnode w m (j + 1)) = (nodeAt m.map (m.ex.nodes.getD (j + 1) 0 - 1)).deg
            rcases hc.2 with h0 | h0
            · exact absurd h0 h3
            · rw [← hz1', ← hdeg]; exact h0
      · refine agOK_mk hzb hE (by simp [push, TokensInterpreterGoodIni.Good,
          TokensInterpreterGoodIni.Ctx]) hsr rfl φ hts ?_ (by simp [push, TopCtx])
        refine ⟨?_, fun _ _ => ⟨hreg, fun _ _ => ⟨trivial, fun _ h => h.elim⟩⟩⟩
        show SWalk w b _ z (entryN v :: m.ex.ret)
        rw [hen, hretS, hz1']
        exact swalk_ret' m _ m.ex.k (j + 1) (by omega) (by omega)
          (fun i _ h2 => (hvis' i h2.le).2 h2) (fun i _ h2 => (hvis' i h2).1)
    · have hz1 : z = βnode w m j := habT hab
      simp only [step1, ↓reduceIte]
      refine agOK_mk hzb hE (by simp [push, TokensInterpreterGoodIni.Good,
        TokensInterpreterGoodIni.Ctx]) hsr rfl φ hts ?_ (by simp [push, TopCtx])
      exact ⟨⟨hreg, hbeta, hjn.le, hz1, hvis, hrev, hret, hdg⟩,
        fun _ _ => ⟨trivial, fun _ h => h.elim⟩⟩
  case cyc fwd j left =>
    have hab := hab0 rfl
    obtain ⟨hpre, hex⟩ := hst
    have hpre' : SWalk w b m z (cycPorts m.ex.beta fwd j left) := hpre
    have hex' : ∀ l' : Loc w, l'.z = walkN w z (cycPorts m.ex.beta fwd j left) →
        StkOK w b m φ l' rest := hex
    change ResOK w b z e (step1 N Δ v { m with stk := rest } (.cyc fwd j left))
    by_cases hc : left = 0 ∨ m.ex.beta.length = 0
    · have hnil : cycPorts m.ex.beta fwd j left = [] := by
        rcases hc with h | h
        · subst h; cases fwd <;> rfl
        · cases left <;> cases fwd <;> simp [cycPorts, h]
      have hres : step1 N Δ v { m with stk := rest } (.cyc fwd j left) =
          .ctl { m with stk := rest } := by
        simp only [step1]
        split
        · rfl
        · rename_i h; exact absurd hc h
      rw [hres]
      have hgr : TokensInterpreterGoodIni.Good rest ∧
          TopCtx w { m with stk := rest } φ ⟨z, e, m.trace⟩ rest := by
        rcases hg with ⟨-, j', lp, rfl⟩ | ⟨-, o, j2, n2, j', lp, rfl⟩ <;>
          simp [TokensInterpreterGoodIni.Good, TokensInterpreterGoodIni.Ctx, TopCtx]
      refine agOK_mk hzb hE hgr.1 hsr hab φ hts ?_ hgr.2
      exact stkOK_upd (hex' ⟨z, e, m.trace⟩ (by rw [hnil]; rfl)) ⟨rfl, rfl, rfl, rfl, rfl⟩
    · simp only [not_or] at hc
      obtain ⟨l, rfl⟩ : ∃ l, left = l + 1 := ⟨left - 1, by omega⟩
      rcases hg with ⟨rfl, j', lp, rfl⟩ | ⟨rfl, o, j2, n2, j', lp, rfl⟩
      · have hcp : cycPorts m.ex.beta true j (l + 1) = (m.ex.beta.getD j (0, 0)).1 ::
            cycPorts m.ex.beta true ((j + 1) % m.ex.beta.length) l := by
          simp [cycPorts, hc.2]
        rw [hcp] at hpre' hex'
        obtain ⟨hss, hsw⟩ := hpre'
        simp only [step1, hc.1, hc.2, or_self, ↓reduceIte, Nat.add_sub_cancel]
        refine ⟨fun h => (by cases h), fun q hq => ?_⟩
        cases hq
        refine ⟨hss.1, Or.inr (Or.inl hss), fun hnb => ?_⟩
        refine agOKB_move (e := e) hss.1 hzb hnb (by simp [push, TokensInterpreterGoodIni.Good,
          TokensInterpreterGoodIni.Ctx]) hsr hab φ hts ?_ trivial
        exact ⟨swalk_upd hsw rfl rfl, fun l' hl' => stkOK_upd (hex' l' hl')
          ⟨rfl, rfl, rfl, rfl, rfl⟩⟩
      · have hcp : cycPorts m.ex.beta false j (l + 1) =
            (m.ex.beta.getD ((j + m.ex.beta.length - 1) % m.ex.beta.length) (0, 0)).2 ::
            cycPorts m.ex.beta false ((j + m.ex.beta.length - 1) % m.ex.beta.length) l := by
          simp [cycPorts, hc.2]
        rw [hcp] at hpre' hex'
        obtain ⟨hss, hsw⟩ := hpre'
        simp only [step1, hc.1, hc.2, or_self, ↓reduceIte, Nat.add_sub_cancel, Bool.false_eq_true]
        refine ⟨fun h => (by cases h), fun q hq => ?_⟩
        cases hq
        refine ⟨hss.1, Or.inr (Or.inl hss), fun hnb => ?_⟩
        refine agOKB_move (e := e) hss.1 hzb hnb (by simp [push, TokensInterpreterGoodIni.Good,
          TokensInterpreterGoodIni.Ctx]) hsr hab φ hts ?_ trivial
        exact ⟨swalk_upd hsw rfl rfl, fun l' hl' => stkOK_upd (hex' l' hl')
          ⟨rfl, rfl, rfl, rfl, rfl⟩⟩
  all_goals exact absurd hf (by simp [grpBeta])

end MobilityMatters.Survey.BlackHoleSearch.TokensFStepBeta
