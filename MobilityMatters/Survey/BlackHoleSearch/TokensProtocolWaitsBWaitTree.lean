module

public import MobilityMatters.Survey.BlackHoleSearch.TokensProtocolWaitsHome
public import MobilityMatters.Survey.BlackHoleSearch.TokensProtocolWaitsBWaitShape

@[expose] public section

/-!
# Dobrev token protocol: the safe tree of the running map is sound (hub #3286 split)

Source: Dobrev, Flocchini, Královič, Santoro, *Exploring an unknown dangerous graph using tokens*,
TCS 472 (2013), Lemma 10 (p. 41: the local map is a correct map of explored safe
nodes), Alg. 3 l. 23 (p. 34: a new node is added through the link `(u, l1)` just explored by a
cautious step), Alg. 2 (p. 33) and rule R4 (p. 35: the map restarts at H).

| source | Lean name | status |
|---|---|---|
| Lemma 10 (p. 41), tree part: the running map's safe tree lies off Bh | `dobrev_runs_tree_ok` | PROVED |
| (helper) port involution, walks along ports, the trace replayed from H, safe-tree paths are walks (Alg. 1 l. 3) | `nbN_rvN`, `rvN_lt`, `WalkV`, `walkV_snoc`, `walk_trace`, `walk_tree` | PROVED |
| (helper) `TreeOK` with degrees; kept by `setPort` (Alg. 3 l. 20, `addQuasi`), the root of Alg. 2, R4's `resetMap` (p. 35) and `addNode` (Alg. 3 l. 23) | `TreeD`, `treeD_setPort`, `treeD_root`, `treeD_reset`, `treeD_addNode` | PROVED |
| (helper) invariant of a running memory: tree, Explore registers (`ExOK`), frame adjacency (`AdjS`), position of the top frames (`TopOK`) | `RI`, `ExOK`, `AdjF`, `AdjN`, `AdjS`, `TopOK`, `FR` | DEFINED |
| (helper) every frame keeps the invariant | `frame_ok` | PROVED |
| (helper) through `exec`, `Runs`, `arrive`, `r4auto`, the guard, and on every reachable configuration | `exec_fr`, `runs_tree`, `ri_arrive`, `ri_r4auto`, `rule_ri`, `AgI`, `CInv`, `cinv_reachable`, `ctx_cinv` | PROVED |

Proof. The invariant `RI w b z e m` of a memory `m` run at node `z` with entry `e` says: some
`φ` places the map's safe tree (`TreeOK`, plus the degrees of the map nodes); while Explore runs
(`exCand`, `exBeta`, `bGo`, `bChk`, `bBack`, `exAfter` on the stack) the registers say that the
link `(u, l1)` leads from map node `u` to a node `≠ Bh` of degree `dv`, entered by `l2`
(`ExOK`); the frames lie in the right order (`AdjS`: `home` above `scan x false false`, `route`
above `scan x true false` and `cs3`, a cautious-step frame `cs0`–`cs3` above `exStart`, `home`
above the `route` of the return to `u` in Alg. 3's cautious step, together with the fact that
this route walks from H to `u`); and the top frames know where the agent stands (`TopOK`:
`scan x true false` at `φ x`, `cs0`/`cs2`/`cs3` at `φ u`, `cs1` and `exStart` at the far end
of `(u, l1)` entered by its reverse port). `frame_ok` checks every frame of `step1`: `home`
passes control only with an empty trace, so at H (`TraceBack`); `scan` routes along the
safe-tree path of `x` (`walk_tree`); `cs2` returns to `u` along the trace replayed from H
(`walk_trace`); `exStart` reads the registers where it stands; `addNode` extends `φ` by the
far end of `(u, l1)` (`treeD_addNode`); R4 resets the map to its root. A move leaves the
invariant at the head of the link (`FR`), which is where the arrival puts the agent
(`cinv_reachable`). The theorem reads `TreeOK` off `TreeD` at the frame reached by `Runs`.

Evidence: Python port `ownscratch/lane1/dobrev_sim.py`, checker
`ownscratch/lane1/t3286/check_tree.py`: `TreeOK` (with `φ` read off the `par` pointers) held at
every one of 6.18M frame executions in 248 runs (C4, C5, C6, K4, prism, W5; every `h`, `b ≠ h`).
-/

namespace MobilityMatters.Survey.BlackHoleSearch.TokensProtocolWaitsBWaitTree
open MobilityMatters.Assemble.BlackHole
open TokenPlaces TokensProtocolImplementation TokensProtocolWaitsHome TokensProtocolWaitsBWaitShape

/-! ## Ports and walks -/

/-- The port-number neighbour `nbN w x q.val` is the graph neighbour `w.G.nbr x q`
for the port `q : Fin w.D`, since `q.val < w.D`. -/
theorem nbN_val (w : GraphInst) (x : Fin w.n) (q : Fin w.D) : nbN w x q.val = w.G.nbr x q := by
  simp [nbN, q.isLt]

/-- The port-number reverse `rvN w x q.val` is the value of the graph reverse port
`w.G.rev x q`, since `q.val < w.D`. -/
theorem rvN_val (w : GraphInst) (x : Fin w.n) (q : Fin w.D) :
    rvN w x q.val = (w.G.rev x q).val := by
  simp [rvN, q.isLt]

/-- For a port number `p` below the degree of `x`, the reverse port `rvN w x p`
is below the degree of the neighbour `nbN w x p`. -/
theorem rvN_lt (w : GraphInst) (x : Fin w.n) (p : ℕ) (hp : p < w.G.degree x) :
    rvN w x p < w.G.degree (nbN w x p) := by
  obtain ⟨q, rfl⟩ : ∃ q : Fin w.D, q.val = p :=
    ⟨⟨p, lt_of_lt_of_le hp (w.G.degree_le x)⟩, rfl⟩
  rw [nbN_val, rvN_val]
  exact w.G.rev_valid x q hp

/-- Traversing port `p` from `x` to `nbN w x p` and then the reverse port
`rvN w x p` returns to `x`, for `p` below the degree of `x`. -/
theorem nbN_rvN (w : GraphInst) (x : Fin w.n) (p : ℕ) (hp : p < w.G.degree x) :
    nbN w (nbN w x p) (rvN w x p) = x := by
  obtain ⟨q, rfl⟩ : ∃ q : Fin w.D, q.val = p :=
    ⟨⟨p, lt_of_lt_of_le hp (w.G.degree_le x)⟩, rfl⟩
  rw [rvN_val, nbN_val, nbN_val]
  exact w.G.rev_spec x q hp

/-- `WalkV w z ps y`: the ports `ps`, followed from `z`, are valid and end at `y`. -/
def WalkV (w : GraphInst) : Fin w.n → List ℕ → Fin w.n → Prop
  | z, [], y => z = y
  | z, p :: ps, y => p < w.G.degree z ∧ WalkV w (nbN w z p) ps y

/-- Appending a port `p` to a valid walk `l` from `z` to `y` gives a valid walk
to `nbN w y p`, provided `p` is below the degree of the endpoint `y`. -/
theorem walkV_snoc (w : GraphInst) : ∀ (z y : Fin w.n) (l : List ℕ) (p : ℕ),
    WalkV w z l y → p < w.G.degree y → WalkV w z (l ++ [p]) (nbN w y p)
  | z, y, [], p, h, hp => by
    simp only [WalkV] at h
    subst h
    simp only [List.nil_append, WalkV]
    exact ⟨hp, by simp⟩
  | z, y, q :: l, p, h, hp => by
    simp only [WalkV] at h
    simp only [List.cons_append, WalkV]
    exact ⟨h.1, walkV_snoc w _ y l p h.2 hp⟩

/-- The trace, replayed from H, is a valid walk to the agent. -/
theorem walk_trace (w : GraphInst) (b : Fin w.n) : ∀ (z : Fin w.n) (t : List (ℕ × ℕ)),
    TokensProtocolTraceSound.TraceBack w b z t → WalkV w w.h (t.reverse.map Prod.fst) z
  | z, [], h => by
    simp only [TokensProtocolTraceSound.TraceBack] at h
    subst h
    simp [WalkV]
  | z, (s1, s2) :: t, h => by
    simp only [TokensProtocolTraceSound.TraceBack] at h
    obtain ⟨y, o, hos, hoy, hnb, -, -, ht⟩ := h
    have := walkV_snoc w _ y _ o.val (walk_trace w b y t ht) hoy
    rw [nbN_val, hnb, hos] at this
    simpa using this

/-! ## The safe tree with degrees -/

/-- `TreeOK` and the degrees of the map nodes are those of their nodes. -/
def TreeD (w : GraphInst) (b : Fin w.n) (mp : List NodeRec) (φ : ℕ → Fin w.n) : Prop :=
  TreeOK w b mp φ ∧ ∀ x, x < mp.length → (nodeAt mp x).deg = w.G.degree (φ x)

/-- Safe-tree paths of the map are valid walks from H (Alg. 1 l. 3). -/
theorem walk_tree (w : GraphInst) (b : Fin w.n) (mp : List NodeRec) (φ : ℕ → Fin w.n)
    (hT : TreeOK w b mp φ) : ∀ f x, x < f → x < mp.length →
    WalkV w w.h ((pathSteps mp f x).map Prod.fst) (φ x)
  | 0, x, hx, _ => by omega
  | f + 1, x, hx, hxL => by
    by_cases x0 : x = 0
    · subst x0
      simp [pathSteps, WalkV, hT.1]
    · obtain ⟨hp, hdeg, hnb, -⟩ := hT.2.2 x (Nat.pos_of_ne_zero x0) hxL
      have ih := walk_tree w b mp φ hT f (nodeAt mp x).par.1 (by omega) (by omega)
      have := walkV_snoc w _ _ _ _ ih hdeg
      rw [hnb] at this
      simpa [pathSteps, x0] using this

/-- `setPort mp x p val` changes only the `ports` entry at `(x, p)`; for every
index `y`, the parent pointer and the degree of `nodeAt (setPort mp x p val) y`
agree with those of `nodeAt mp y`. -/
theorem nodeAt_setPort (mp : List NodeRec) (x p : ℕ) (val : ℕ × ℕ × ℕ) (y : ℕ) :
    (nodeAt (setPort mp x p val) y).par = (nodeAt mp y).par ∧
    (nodeAt (setPort mp x p val) y).deg = (nodeAt mp y).deg := by
  simp only [nodeAt, setPort, List.getD_eq_getElem?_getD, List.getElem?_set]
  split_ifs with h1 h2
  · subst h1
    simp [List.getElem?_eq_getElem h2]
  · subst h1
    simp [List.getElem?_eq_none (by omega : mp.length ≤ x)]
  · exact ⟨rfl, rfl⟩

/-- Updating one port entry with `setPort` does not change the length of the
map list `mp`. -/
theorem length_setPort (mp : List NodeRec) (x p : ℕ) (val : ℕ × ℕ × ℕ) :
    (setPort mp x p val).length = mp.length := by
  simp [setPort]

/-- `TreeD` transfers from `mp` to `mp'` when the two lists have the same
length and, at every index `y`, `nodeAt` agrees in parent pointer and degree;
the placement `φ` and the black hole `b` are unchanged. -/
theorem treeD_congr {w : GraphInst} {b : Fin w.n} {mp mp' : List NodeRec} {φ : ℕ → Fin w.n}
    (hl : mp'.length = mp.length)
    (hn : ∀ y, (nodeAt mp' y).par = (nodeAt mp y).par ∧ (nodeAt mp' y).deg = (nodeAt mp y).deg)
    (h : TreeD w b mp φ) : TreeD w b mp' φ := by
  obtain ⟨⟨h0, h1, h2⟩, h3⟩ := h
  refine ⟨⟨h0, fun x hx => h1 x (by omega), fun x hx0 hx => ?_⟩, fun x hx => ?_⟩
  · rw [(hn x).1]; exact h2 x hx0 (by omega)
  · rw [(hn x).2]; exact h3 x (by omega)

/-- A map satisfying `TreeD` still satisfies it after one port entry is
updated by `setPort`, since `setPort` preserves length, parent pointers and
degrees. -/
theorem treeD_setPort {w : GraphInst} {b : Fin w.n} {mp : List NodeRec} {φ : ℕ → Fin w.n}
    (x p : ℕ) (val : ℕ × ℕ × ℕ) (h : TreeD w b mp φ) : TreeD w b (setPort mp x p val) φ :=
  treeD_congr (length_setPort mp x p val) (nodeAt_setPort mp x p val) h

/-- A one-record map `[⟨d, ps, pr⟩]` satisfies `TreeD` when `φ 0 = w.h`,
`b ≠ w.h` and `d = w.G.degree w.h`: the single record is the homebase, with
the correct degree. The ports `ps` and parent `pr` of the root are not
constrained. -/
theorem treeD_root {w : GraphInst} {b : Fin w.n} {φ : ℕ → Fin w.n} (hφ : φ 0 = w.h)
    (hb : b ≠ w.h) (d : ℕ) (hd : d = w.G.degree w.h) (ps : List (ℕ × ℕ × ℕ)) (pr : ℕ × ℕ × ℕ) :
    TreeD w b [⟨d, ps, pr⟩] φ := by
  refine ⟨⟨hφ, fun x hx => ?_, fun x hx0 hx => ?_⟩, fun x hx => ?_⟩
  · simp only [List.length_singleton] at hx
    have : x = 0 := by omega
    subst this; rw [hφ]; exact hb.symm
  · simp only [List.length_singleton] at hx; omega
  · simp only [List.length_singleton] at hx
    have : x = 0 := by omega
    subst this; simp [nodeAt, hφ, hd]

/-- Resetting a nonempty map with `TreeD` by `resetMap` (rule R4) leaves a
one-record map satisfying `TreeD`, provided `b ≠ w.h`; the head record keeps
its degree, and `φ 0 = w.h` comes from the old `TreeD`. -/
theorem treeD_reset {w : GraphInst} {b : Fin w.n} {mp : List NodeRec} {φ : ℕ → Fin w.n}
    (h : TreeD w b mp φ) (hne : mp ≠ []) (hb : b ≠ w.h) : TreeD w b (resetMap mp) φ := by
  cases mp with
  | nil => exact absurd rfl hne
  | cons nd rest =>
    have h3 := h.2 0 (by simp)
    simp only [nodeAt, List.getD_cons_zero] at h3
    simp only [resetMap]
    exact treeD_root h.1.1 hb nd.deg (by rw [h3, h.1.1]) _ _

/-- `resetMap` of a nonempty map is nonempty: it keeps exactly the head
record, with zeroed ports. -/
theorem resetMap_ne {mp : List NodeRec} (h : mp ≠ []) : resetMap mp ≠ [] := by
  cases mp with
  | nil => exact absurd rfl h
  | cons nd rest => simp [resetMap]

/-- Appending `nd` to `A` does not change the lookup at an index `y` already inside `A`: if `hy : y < A.length`, then `nodeAt (A ++ [nd]) y = nodeAt A y`. -/
theorem nodeAt_app_lt (A : List NodeRec) (nd : NodeRec) (y : ℕ) (hy : y < A.length) :
    nodeAt (A ++ [nd]) y = nodeAt A y := by
  simp only [nodeAt, List.getD_eq_getElem?_getD, List.getElem?_append_left hy]

/-- The lookup at the first appended index picks out the appended record: if `hy : y = A.length`, then `nodeAt (A ++ [nd]) y = nd`. -/
theorem nodeAt_app_eq (A : List NodeRec) (nd : NodeRec) (y : ℕ) (hy : y = A.length) :
    nodeAt (A ++ [nd]) y = nd := by
  subst hy
  simp only [nodeAt, List.getD_eq_getElem?_getD, List.getElem?_concat_length, Option.getD_some]

/-- Alg. 3 l. 23 (p. 34): the new node, reached from `u` through `l1`, extends the safe tree. -/
theorem treeD_addNode {w : GraphInst} {b : Fin w.n} {mp : List NodeRec} {φ : ℕ → Fin w.n}
    (h : TreeD w b mp φ) (u l1 l2 dv : ℕ) (ps : List (ℕ × ℕ × ℕ)) (val : ℕ × ℕ × ℕ)
    (hu : u < mp.length) (hl : l1 < w.G.degree (φ u)) (hnb : nbN w (φ u) l1 ≠ b)
    (hl2 : l2 = rvN w (φ u) l1) (hdv : dv = w.G.degree (nbN w (φ u) l1)) :
    TreeD w b (setPort mp u l1 val ++ [⟨dv, ps, (u, l1, l2)⟩])
      (fun y => if y = mp.length then nbN w (φ u) l1 else φ y) := by
  obtain ⟨⟨h0, h1, h2⟩, h3⟩ := h
  have hA := length_setPort mp u l1 val
  have hun : u ≠ mp.length := by omega
  refine ⟨⟨?_, fun x hx => ?_, fun x hx0 hx => ?_⟩, fun x hx => ?_⟩
  · have h0L : ¬ (0 = mp.length) := by omega
    simp only [h0L, ↓reduceIte]; exact h0
  · simp only [List.length_append, List.length_singleton, hA] at hx
    simp only
    split_ifs with hxL
    · exact hnb
    · exact h1 x (by omega)
  · simp only [List.length_append, List.length_singleton, hA] at hx
    by_cases hxL : x = mp.length
    · rw [nodeAt_app_eq _ _ _ (by rw [hA]; exact hxL)]
      refine ⟨by simp only; omega, ?_, ?_, ?_⟩
      · simp only [hun, ↓reduceIte]; exact hl
      · simp [hun, hxL]
      · simp only [hun, ↓reduceIte]; exact hl2
    · have hx' : x < mp.length := by omega
      rw [nodeAt_app_lt _ _ _ (by rw [hA]; exact hx'), (nodeAt_setPort mp u l1 val x).1]
      obtain ⟨hp, hd, hn, hr⟩ := h2 x hx0 hx'
      have hp' : (nodeAt mp x).par.1 ≠ mp.length := by omega
      simp only [hp', hxL, ↓reduceIte]
      exact ⟨hp, hd, hn, hr⟩
  · simp only [List.length_append, List.length_singleton, hA] at hx
    by_cases hxL : x = mp.length
    · rw [nodeAt_app_eq _ _ _ (by rw [hA]; exact hxL)]
      simp only [hxL, ↓reduceIte]
      exact hdv
    · have hx' : x < mp.length := by omega
      rw [nodeAt_app_lt _ _ _ (by rw [hA]; exact hx'), (nodeAt_setPort mp u l1 val x).2]
      simp only [hxL, ↓reduceIte]
      exact h3 x hx'

/-! ## The invariant of a running memory -/

/-- Frames of Explore (Alg. 3) during which the registers `u, l1, l2, dv` are in use. -/
def isE : Fr → Bool
  | .exCand => true
  | .exBeta => true
  | .exAfter => true
  | .bGo _ _ => true
  | .bChk _ => true
  | .bBack => true
  | _ => false

/-- Class of a frame as the frame directly above another one. -/
def cls : Fr → ℕ
  | .home => 1
  | .route _ => 2
  | .cs0 _ _ => 3
  | .cs1 _ _ => 3
  | .cs2 _ _ => 3
  | .cs3 _ => 3
  | _ => 0

/-- Map node `u` and its port `l`. -/
def At (w : GraphInst) (φ : ℕ → Fin w.n) (L u l : ℕ) : Prop := u < L ∧ l < w.G.degree (φ u)

/-- Registers of Explore (Alg. 3 l. 1–2): the link `(u, l1)` leads to a node `≠ Bh` of degree
`dv`, entered by `l2`. -/
def ExOK (w : GraphInst) (b : Fin w.n) (φ : ℕ → Fin w.n) (m : Mem) : Prop :=
  m.ex.u < m.map.length ∧ m.ex.l1 < w.G.degree (φ m.ex.u) ∧ nbN w (φ m.ex.u) m.ex.l1 ≠ b ∧
    m.ex.l2 = rvN w (φ m.ex.u) m.ex.l1 ∧ m.ex.dv = w.G.degree (nbN w (φ m.ex.u) m.ex.l1)

/-- A frame of class `c` lies directly above `S`, which lies above `R`. -/
def AdjF (w : GraphInst) (φ : ℕ → Fin w.n) (L c : ℕ) (S : Fr) (R : List Fr) : Prop :=
  (∀ x, S = .scan x false false → c = 1) ∧
  (∀ x, S = .scan x true false → c = 2) ∧
  (∀ u l, S = .exStart u l → c = 3) ∧
  (∀ l, S = .cs3 l → c = 2) ∧
  (∀ ps l u l' R', S = .route ps → R = .cs3 l :: .exStart u l' :: R' →
      c = 1 ∧ l = l' ∧ WalkV w w.h ps (φ u) ∧ At w φ L u l) ∧
  (∀ ps x R', S = .route ps → R = .scan x true false :: R' → False) ∧
  (∀ l ini, S = .cs0 l ini → False) ∧ (∀ l ini, S = .cs1 l ini → False) ∧
  (∀ l ini, S = .cs2 l ini → False)

/-- Adjacency of the stack below a frame of required class `c`. It holds vacuously on `[]`; on `S :: R` it requires `AdjF w φ L c S R`, that is, the head frame `S` satisfies the class-`c` adjacency conditions with respect to the stack `R` below it. -/
def AdjN (w : GraphInst) (φ : ℕ → Fin w.n) (L c : ℕ) : List Fr → Prop
  | [] => True
  | S :: R => AdjF w φ L c S R

/-- Every frame of the stack has a frame of the right class above it. -/
def AdjS (w : GraphInst) (φ : ℕ → Fin w.n) (L : ℕ) : List Fr → Prop
  | [] => True
  | F :: R => AdjN w φ L (cls F) R ∧ AdjS w φ L R

/-- Where the agent stands (`z`, entry `e`) when the top frames of the stack run. -/
def TopOK (w : GraphInst) (φ : ℕ → Fin w.n) (L : ℕ) (z : Fin w.n) (e : Option ℕ) (ab : Bool)
    (stk : List Fr) : Prop :=
  (∀ x R, stk = .scan x false false :: R → z = w.h) ∧
  (∀ ps x R, stk = .route ps :: .scan x true false :: R → WalkV w z ps (φ x) ∧ x < L) ∧
  (∀ x R, stk = .scan x true false :: R → z = φ x ∧ x < L) ∧
  (∀ l ini u l' R, stk = .cs0 l ini :: .exStart u l' :: R →
      l = l' ∧ ini = false ∧ z = φ u ∧ At w φ L u l) ∧
  (∀ l ini u l' R, stk = .cs1 l ini :: .exStart u l' :: R →
      l = l' ∧ ini = false ∧ z = nbN w (φ u) l ∧ e = some (rvN w (φ u) l) ∧ At w φ L u l) ∧
  (∀ l ini u l' R, stk = .cs2 l ini :: .exStart u l' :: R →
      l = l' ∧ ini = false ∧ z = φ u ∧ At w φ L u l) ∧
  (∀ ps l u l' R, stk = .route ps :: .cs3 l :: .exStart u l' :: R →
      l = l' ∧ WalkV w z ps (φ u) ∧ At w φ L u l) ∧
  (∀ l u l' R, stk = .cs3 l :: .exStart u l' :: R → l = l' ∧ z = φ u ∧ At w φ L u l) ∧
  (∀ u l R, stk = .exStart u l :: R → ab = false →
      z = nbN w (φ u) l ∧ e = some (rvN w (φ u) l) ∧ At w φ L u l)

/-- The invariant of a memory run at node `z` with entry `e`. -/
def RI (w : GraphInst) (b : Fin w.n) (z : Fin w.n) (e : Option ℕ) (m : Mem) : Prop :=
  ∃ φ : ℕ → Fin w.n, TreeD w b m.map φ ∧ (m.stk.any isE = true → ExOK w b φ m) ∧
    AdjS w φ m.map.length m.stk ∧ TopOK w φ m.map.length z e m.abort m.stk ∧
    (m.map = [] → m.stk = [.ini0] ∧ z = w.h)

/-- What a frame result guarantees for the next computation point. -/
def FR (w : GraphInst) (b : Fin w.n) (z : Fin w.n) (e : Option ℕ) : Res → Prop
  | .act _ a _ m' =>
    match a with
    | .wait => RI w b z e m'
    | .go p => if p < w.G.degree z then RI w b (nbN w z p) (some (rvN w z p)) m'
        else RI w b z e m'
  | .ctl m' => RI w b z e m'
  | .fin _ _ => True

/-! ## Stack lemmas -/

/-- A stack `R` satisfying `AdjN w φ L 0 R` satisfies `AdjN w φ L c R` for every class `c`: the class-`0` hypothesis rules out every frame shape that `AdjF` constrains, so no condition depending on `c` remains. -/
theorem adjN_zero {w : GraphInst} {φ : ℕ → Fin w.n} {L : ℕ} {R : List Fr}
    (h : AdjN w φ L 0 R) (c : ℕ) : AdjN w φ L c R := by
  cases R with
  | nil => trivial
  | cons S R =>
    change AdjF w φ L 0 S R at h
    change AdjF w φ L c S R
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
    exact ⟨fun x hx => absurd (h1 x hx) (by decide), fun x hx => absurd (h2 x hx) (by decide),
      fun u l hx => absurd (h3 u l hx) (by decide), fun l hx => absurd (h4 l hx) (by decide),
      fun ps l u l' R' hS hR => absurd (h5 ps l u l' R' hS hR).1 (by decide), h6, h7, h8, h9⟩

/-- If `R` satisfies `AdjN w φ L 0 R`, then `TopOK w φ L z e ab R` for arbitrary `z`, `e` and `ab`: the class-`0` hypothesis rules out every stack shape that `TopOK` constrains, so each clause of `TopOK` has an impossible antecedent. -/
theorem topOK_pop0 {w : GraphInst} {φ : ℕ → Fin w.n} {L : ℕ} {z : Fin w.n} {e : Option ℕ}
    {ab : Bool} {R : List Fr} (h : AdjN w φ L 0 R) : TopOK w φ L z e ab R := by
  cases R with
  | nil =>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;> simp_all
  | cons S R =>
    change AdjF w φ L 0 S R at h
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x R' hs; obtain ⟨rfl, rfl⟩ := List.cons.inj hs; exact absurd (h1 x rfl) (by decide)
    · intro ps x R' hs; obtain ⟨rfl, rfl⟩ := List.cons.inj hs; exact (h6 ps x _ rfl rfl).elim
    · intro x R' hs; obtain ⟨rfl, rfl⟩ := List.cons.inj hs; exact absurd (h2 x rfl) (by decide)
    · intro l ini u l' R' hs; obtain ⟨rfl, rfl⟩ := List.cons.inj hs; exact (h7 l ini rfl).elim
    · intro l ini u l' R' hs; obtain ⟨rfl, rfl⟩ := List.cons.inj hs; exact (h8 l ini rfl).elim
    · intro l ini u l' R' hs; obtain ⟨rfl, rfl⟩ := List.cons.inj hs; exact (h9 l ini rfl).elim
    · intro ps l u l' R' hs; obtain ⟨rfl, rfl⟩ := List.cons.inj hs; exact absurd (h5 ps l u l' _ rfl rfl).1 (by decide)
    · intro l u l' R' hs; obtain ⟨rfl, rfl⟩ := List.cons.inj hs; exact absurd (h4 l rfl) (by decide)
    · intro u l R' hs; obtain ⟨rfl, rfl⟩ := List.cons.inj hs; exact absurd (h3 u l rfl) (by decide)

/-- If `R` satisfies `AdjN w φ L 1 R`, then `TopOK w φ L w.h e ab R` for arbitrary `e` and `ab`: class `1` forces a leading `.scan x false false` to be at `w.h` and supplies the facts for a `.route` over `.cs3` over `.exStart`, while the remaining `TopOK` shapes are ruled out by `AdjN` at class `1`. -/
theorem topOK_home {w : GraphInst} {φ : ℕ → Fin w.n} {L : ℕ} {e : Option ℕ}
    {ab : Bool} {R : List Fr} (h : AdjN w φ L 1 R) : TopOK w φ L w.h e ab R := by
  cases R with
  | nil =>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;> simp_all
  | cons S R =>
    change AdjF w φ L 1 S R at h
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x R' hs; obtain ⟨rfl, rfl⟩ := List.cons.inj hs; rfl
    · intro ps x R' hs; obtain ⟨rfl, rfl⟩ := List.cons.inj hs; exact (h6 ps x _ rfl rfl).elim
    · intro x R' hs; obtain ⟨rfl, rfl⟩ := List.cons.inj hs; exact absurd (h2 x rfl) (by decide)
    · intro l ini u l' R' hs; obtain ⟨rfl, rfl⟩ := List.cons.inj hs; exact (h7 l ini rfl).elim
    · intro l ini u l' R' hs; obtain ⟨rfl, rfl⟩ := List.cons.inj hs; exact (h8 l ini rfl).elim
    · intro l ini u l' R' hs; obtain ⟨rfl, rfl⟩ := List.cons.inj hs; exact (h9 l ini rfl).elim
    · intro ps l u l' R' hs; obtain ⟨rfl, rfl⟩ := List.cons.inj hs
      obtain ⟨-, hl, hw, hat⟩ := h5 ps l u l' R' rfl rfl
      exact ⟨hl, hw, hat⟩
    · intro l u l' R' hs; obtain ⟨rfl, rfl⟩ := List.cons.inj hs; exact absurd (h4 l rfl) (by decide)
    · intro u l R' hs; obtain ⟨rfl, rfl⟩ := List.cons.inj hs; exact absurd (h3 u l rfl) (by decide)

/-- Popping an empty `.route []` from a class-`2` stack: if `R` satisfies `AdjN w φ L 2 R` and `TopOK w φ L z e ab (.route [] :: R)` holds for the stack with the empty route on top, then `TopOK w φ L z e ab R` holds for `R` itself. The hypothesis `ht` supplies the `.scan x true false` and `.route` over `.cs3` over `.exStart` clauses, and `AdjN` at class `2` rules out the other `TopOK` shapes. -/
theorem topOK_route_nil {w : GraphInst} {φ : ℕ → Fin w.n} {L : ℕ} {z : Fin w.n} {e : Option ℕ}
    {ab : Bool} {R : List Fr} (h : AdjN w φ L 2 R) (ht : TopOK w φ L z e ab (.route [] :: R)) :
    TopOK w φ L z e ab R := by
  cases R with
  | nil =>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;> simp_all
  | cons S R =>
    change AdjF w φ L 2 S R at h
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x R' hs; obtain ⟨rfl, rfl⟩ := List.cons.inj hs; exact absurd (h1 x rfl) (by decide)
    · intro ps x R' hs; obtain ⟨rfl, rfl⟩ := List.cons.inj hs; exact (h6 ps x _ rfl rfl).elim
    · intro x R' hs; obtain ⟨rfl, rfl⟩ := List.cons.inj hs
      obtain ⟨hw, hx⟩ := ht.2.1 [] x _ rfl
      exact ⟨hw, hx⟩
    · intro l ini u l' R' hs; obtain ⟨rfl, rfl⟩ := List.cons.inj hs; exact (h7 l ini rfl).elim
    · intro l ini u l' R' hs; obtain ⟨rfl, rfl⟩ := List.cons.inj hs; exact (h8 l ini rfl).elim
    · intro l ini u l' R' hs; obtain ⟨rfl, rfl⟩ := List.cons.inj hs; exact (h9 l ini rfl).elim
    · intro ps l u l' R' hs; obtain ⟨rfl, rfl⟩ := List.cons.inj hs; exact absurd (h5 ps l u l' _ rfl rfl).1 (by decide)
    · intro l u l' R' hs; obtain ⟨rfl, rfl⟩ := List.cons.inj hs
      obtain ⟨hl, hw, hat⟩ := ht.2.2.2.2.2.2.1 [] l u l' _ rfl
      exact ⟨hl, hw, hat⟩
    · intro u l R' hs; obtain ⟨rfl, rfl⟩ := List.cons.inj hs; exact absurd (h3 u l rfl) (by decide)

/-- If `R` satisfies `AdjN w φ L 3 R` and `h9'` supplies the `.exStart u l` clause for `R` (when `ab = false`, the agent is at `nbN w (φ u) l` with entry `some (rvN w (φ u) l)` and `At w φ L u l` holds), then `TopOK w φ L z e ab R` holds. The class-`3` hypothesis rules out the other `TopOK` shapes, and `h9'` covers the one shape it does not. -/
theorem topOK_adj3 {w : GraphInst} {φ : ℕ → Fin w.n} {L : ℕ} {z : Fin w.n} {e : Option ℕ}
    {ab : Bool} {R : List Fr} (h : AdjN w φ L 3 R)
    (h9' : ∀ u l R', R = .exStart u l :: R' → ab = false →
      z = nbN w (φ u) l ∧ e = some (rvN w (φ u) l) ∧ At w φ L u l) :
    TopOK w φ L z e ab R := by
  cases R with
  | nil =>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;> simp_all
  | cons S R =>
    change AdjF w φ L 3 S R at h
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x R' hs; obtain ⟨rfl, rfl⟩ := List.cons.inj hs; exact absurd (h1 x rfl) (by decide)
    · intro ps x R' hs; obtain ⟨rfl, rfl⟩ := List.cons.inj hs; exact (h6 ps x _ rfl rfl).elim
    · intro x R' hs; obtain ⟨rfl, rfl⟩ := List.cons.inj hs; exact absurd (h2 x rfl) (by decide)
    · intro l ini u l' R' hs; obtain ⟨rfl, rfl⟩ := List.cons.inj hs; exact (h7 l ini rfl).elim
    · intro l ini u l' R' hs; obtain ⟨rfl, rfl⟩ := List.cons.inj hs; exact (h8 l ini rfl).elim
    · intro l ini u l' R' hs; obtain ⟨rfl, rfl⟩ := List.cons.inj hs; exact (h9 l ini rfl).elim
    · intro ps l u l' R' hs; obtain ⟨rfl, rfl⟩ := List.cons.inj hs; exact absurd (h5 ps l u l' _ rfl rfl).1 (by decide)
    · intro l u l' R' hs; obtain ⟨rfl, rfl⟩ := List.cons.inj hs; exact absurd (h4 l rfl) (by decide)
    · intro u l R' hs; obtain ⟨rfl, rfl⟩ := List.cons.inj hs; exact h9' u l _ rfl

/-- Monotonicity of `At` under extending the index bound and changing `φ` above it: if `hφ` says `φ' x = φ x` for all `x < L`, `hL : L ≤ L'`, and `h : At w φ L u l`, then `At w φ' L' u l` and `φ' u = φ u`, since `u < L` by `h`. -/
theorem at_mono {w : GraphInst} {φ φ' : ℕ → Fin w.n} {L L' u l : ℕ}
    (hφ : ∀ x, x < L → φ' x = φ x) (hL : L ≤ L') (h : At w φ L u l) :
    At w φ' L' u l ∧ φ' u = φ u := by
  have e := hφ u h.1
  exact ⟨⟨by have := h.1; omega, by rw [e]; exact h.2⟩, e⟩

/-- Monotonicity of `AdjN` under extending the index bound and changing `φ` above it: if `hφ` says `φ' x = φ x` for all `x < L` and `hL : L ≤ L'`, then `AdjN w φ L c R` implies `AdjN w φ' L' c R`. Only the `.route` over `.cs3` over `.exStart` clause uses `φ` or `L`, and it transfers by `at_mono`. -/
theorem adjN_mono {w : GraphInst} {φ φ' : ℕ → Fin w.n} {L L' c : ℕ} {R : List Fr}
    (hφ : ∀ x, x < L → φ' x = φ x) (hL : L ≤ L') (h : AdjN w φ L c R) : AdjN w φ' L' c R := by
  cases R with
  | nil => trivial
  | cons S R =>
    change AdjF w φ L c S R at h
    change AdjF w φ' L' c S R
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
    refine ⟨h1, h2, h3, h4, fun ps l u l' R' hS hR => ?_, h6, h7, h8, h9⟩
    obtain ⟨hc, hl, hw, hat⟩ := h5 ps l u l' R' hS hR
    obtain ⟨hat', e⟩ := at_mono hφ hL hat
    exact ⟨hc, hl, by rw [e]; exact hw, hat'⟩

/-- Monotonicity of `AdjS` for a whole stack: if `hφ` says `φ' x = φ x` for all `x < L` and `hL : L ≤ L'`, then `AdjS w φ L R` implies `AdjS w φ' L' R` for every stack `R`, by applying `adjN_mono` to the stack below each head frame and recursing on the tail. -/
theorem adjS_mono {w : GraphInst} {φ φ' : ℕ → Fin w.n} {L L' : ℕ}
    (hφ : ∀ x, x < L → φ' x = φ x) (hL : L ≤ L') : ∀ {R : List Fr},
    AdjS w φ L R → AdjS w φ' L' R
  | [], _ => trivial
  | _ :: _, h => ⟨adjN_mono hφ hL h.1, adjS_mono hφ hL h.2⟩

/-- Monotonicity of `ExOK` under extending the map length bound and changing `φ` at the explored node: if `h : ExOK w b φ m`, `hex : m'.ex = m.ex`, `hL : m.map.length ≤ m'.map.length`, and `hφ : φ' m.ex.u = φ m.ex.u`, then `ExOK w b φ' m'`. The bound `m.ex.u < m'.map.length` follows from `h` and `hL`, and the remaining conjuncts transfer by rewriting `φ'` to `φ` at `m.ex.u`. -/
theorem exOK_mono {w : GraphInst} {b : Fin w.n} {φ φ' : ℕ → Fin w.n} {m m' : Mem}
    (h : ExOK w b φ m) (hex : m'.ex = m.ex) (hL : m.map.length ≤ m'.map.length)
    (hφ : φ' m.ex.u = φ m.ex.u) : ExOK w b φ' m' := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  unfold ExOK
  rw [hex, hφ]
  exact ⟨by omega, h2, h3, h4, h5⟩

/-! ## One frame -/

theorem ri_cs2push {w : GraphInst} {φ : ℕ → Fin w.n} {L l : ℕ} {ps : List ℕ} {R : List Fr}
    (hA1 : AdjN w φ L 3 R) (hA2 : AdjS w φ L R)
    (H : ∀ u l' R', R = .exStart u l' :: R' → l = l' ∧ WalkV w w.h ps (φ u) ∧ At w φ L u l) :
    AdjS w φ L (.home :: .wk0 :: .home :: .route ps :: .cs3 l :: R) := by
  refine ⟨?_, ?_, ?_, ?_, hA1, hA2⟩
  · simp [cls, AdjN, AdjF]
  · simp [cls, AdjN, AdjF]
  · change AdjF w φ L 1 (.route ps) (.cs3 l :: R)
    refine ⟨by simp, by simp, by simp, by simp, ?_, by simp, by simp, by simp, by simp⟩
    intro ps' l2 u l' R' hS hR
    cases hS; cases hR
    obtain ⟨h1, h2, h3⟩ := H u l' R' rfl
    exact ⟨rfl, h1, h2, h3⟩
  · change AdjF w φ L 2 (.cs3 l) R
    refine ⟨by simp, by simp, by simp, fun _ _ => rfl, by simp, by simp, by simp, by simp,
      by simp⟩

set_option maxHeartbeats 800000 in
theorem frame_ok (w : GraphInst) (b : Fin w.n) (hb : b ≠ w.h) (N Δ : ℕ) (v : NView)
    (z : Fin w.n) (e : Option ℕ) (hdeg : v.degree = w.G.degree z) (hent : v.entry = e)
    (hz : z ≠ b) (m : Mem) (fr : Fr) (htr : TokensProtocolTraceSound.TraceBack w b z m.trace)
    (φ : ℕ → Fin w.n) (hT : TreeD w b m.map φ)
    (hE : (fr :: m.stk).any isE = true → ExOK w b φ m)
    (hA : AdjS w φ m.map.length (fr :: m.stk))
    (hTop : TopOK w φ m.map.length z e m.abort (fr :: m.stk))
    (hnil : m.map = [] → fr :: m.stk = [.ini0] ∧ z = w.h) :
    FR w b z e (step1 N Δ v m fr) := by
  have hA1 : AdjN w φ m.map.length (cls fr) m.stk := hA.1
  have hA2 : AdjS w φ m.map.length m.stk := hA.2
  have hne : fr ≠ .ini0 → m.map ≠ [] := fun hf h0 => hf (by
    have := (hnil h0).1
    simp only [List.cons.injEq] at this
    exact this.1)
  cases fr
  case home =>
    have hne' := hne (by simp)
    simp only [cls] at hA1
    simp only [step1]
    split
    · rename_i ht
      rw [ht] at htr
      simp only [TokensProtocolTraceSound.TraceBack] at htr
      subst htr
      simp only [FR]
      exact ⟨φ, hT, fun hany => hE (by simp [hany]), hA2, topOK_home hA1,
        fun h0 => absurd h0 hne'⟩
    · simp only [FR]
      split <;>
      exact ⟨φ, hT, fun hany => hE (by simpa [isE, push] using hany), ⟨hA1, hA2⟩,
        by simp [TopOK, push], fun h0 => absurd h0 hne'⟩
  case route ps =>
    have hne' := hne (by simp)
    simp only [cls] at hA1
    cases ps with
    | nil =>
      simp only [step1, FR]
      exact ⟨φ, hT, fun hany => hE (by simp [hany]), hA2, topOK_route_nil hA1 hTop,
        fun h0 => absurd h0 hne'⟩
    | cons p ps =>
      simp only [step1, FR]
      split
      · rename_i hp
        refine ⟨φ, hT, fun hany => hE (by simpa [isE, push] using hany), ⟨hA1, hA2⟩, ?_,
          fun h0 => absurd h0 hne'⟩
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro x R hs; cases hs
        · intro ps' x R hs
          obtain ⟨h1, h2⟩ := List.cons.inj hs
          cases h1
          have := hTop.2.1 (p :: ps) x R (by exact congrArg (List.cons _) h2)
          exact ⟨this.1.2, this.2⟩
        · intro x R hs; cases hs
        · intro l ini u l' R hs; cases hs
        · intro l ini u l' R hs; cases hs
        · intro l ini u l' R hs; cases hs
        · intro ps' l u l' R hs
          obtain ⟨h0, h2'⟩ := List.cons.inj hs
          cases h0
          obtain ⟨h1, h2, h3⟩ := hTop.2.2.2.2.2.2.1 (p :: ps) l u l' R (by exact congrArg (List.cons _) h2')
          exact ⟨h1, h2.2, h3⟩
        · intro l u l' R hs; cases hs
        · intro u l R hs; cases hs
      · rename_i hp
        refine ⟨φ, hT, fun hany => hE (by simpa [isE, push] using hany), ⟨hA1, hA2⟩, ?_,
          fun h0 => absurd h0 hne'⟩
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro x R hs; cases hs
        · intro ps' x R hs
          obtain ⟨h1, h2⟩ := List.cons.inj hs
          cases h1
          exact absurd (hTop.2.1 (p :: ps) x R (by exact congrArg (List.cons _) h2)).1.1 hp
        · intro x R hs; cases hs
        · intro l ini u l' R hs; cases hs
        · intro l ini u l' R hs; cases hs
        · intro l ini u l' R hs; cases hs
        · intro ps' l u l' R hs
          obtain ⟨h0, h2'⟩ := List.cons.inj hs
          cases h0
          exact absurd (hTop.2.2.2.2.2.2.1 (p :: ps) l u l' R (by exact congrArg (List.cons _) h2')).2.1.1 hp
        · intro l u l' R hs; cases hs
        · intro u l R hs; cases hs
  case scan x here prog =>
    have hne' := hne (by simp)
    simp only [cls] at hA1
    cases here
    · simp only [step1, Bool.not_false, ↓reduceIte]
      split_ifs with h1 h2 h3
      · simp only [FR]
        exact ⟨φ, hT, fun hany => hE (by simp [hany]), hA2, topOK_pop0 hA1,
          fun h0 => absurd h0 hne'⟩
      · simp only [FR]
      · simp only [FR]
        exact ⟨φ, hT, fun hany => hE (by simpa [isE, push] using hany),
          by simp [AdjS.eq_1, AdjS.eq_2, AdjN.eq_1, AdjN.eq_2, AdjF, push, cls, hA2, adjN_zero hA1],
          by simp [TopOK, push], fun h0 => absurd h0 hne'⟩
      · simp only [FR]
        have hx : x < m.map.length := by omega
        refine ⟨φ, hT, fun hany => hE (by simpa [isE, push] using hany),
          by simp [AdjS.eq_1, AdjS.eq_2, AdjN.eq_1, AdjN.eq_2, AdjF, push, cls, hA2, hA1], ?_, fun h0 => absurd h0 hne'⟩
        cases prog
        · have hzh := hTop.1 x m.stk rfl
          subst hzh
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · intro x' R hs; simp [push] at hs
          · intro ps' x' R hs
            simp only [push, List.cons_append, List.nil_append, List.cons.injEq, Fr.route.injEq,
              Fr.scan.injEq] at hs
            obtain ⟨rfl, ⟨rfl, -, -⟩, -⟩ := hs
            exact ⟨walk_tree w b m.map φ hT.1 _ x hx hx, hx⟩
          · intro x' R hs; simp [push] at hs
          · intro l ini u l' R hs; simp [push] at hs
          · intro l ini u l' R hs; simp [push] at hs
          · intro l ini u l' R hs; simp [push] at hs
          · intro ps' l u l' R hs; simp [push] at hs
          · intro l u l' R hs; simp [push] at hs
          · intro u l R hs; simp [push] at hs
        · simp [TopOK, push]
    · simp only [step1, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      split
      · rename_i p hfind
        cases prog
        · simp only [Bool.false_eq_true, ↓reduceIte, FR]
          obtain ⟨hzx, hx⟩ := hTop.2.2.1 x m.stk rfl
          have hp : p < (nodeAt m.map x).deg :=
            List.mem_range.mp (List.mem_of_find?_eq_some hfind)
          rw [hT.2 x hx] at hp
          refine ⟨φ, hT, fun hany => hE (by simpa [isE, push] using hany),
            by simp [AdjS.eq_1, AdjS.eq_2, AdjN.eq_1, AdjN.eq_2, AdjF, push, cls, hA2, hA1], ?_, fun h0 => absurd h0 hne'⟩
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · intro x' R hs; simp [push] at hs
          · intro ps' x' R hs; simp [push] at hs
          · intro x' R hs; simp [push] at hs
          · intro l ini u l' R hs
            simp only [push, List.cons_append, List.nil_append, List.cons.injEq, Fr.cs0.injEq,
              Fr.exStart.injEq] at hs
            obtain ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, -⟩ := hs
            exact ⟨rfl, rfl, hzx, hx, hp⟩
          · intro l ini u l' R hs; simp [push] at hs
          · intro l ini u l' R hs; simp [push] at hs
          · intro ps' l u l' R hs; simp [push] at hs
          · intro l u l' R hs; simp [push] at hs
          · intro u l R hs; simp [push] at hs
        · simp only [↓reduceIte, FR]
          exact ⟨φ, hT, fun hany => hE (by simpa [isE, push] using hany),
            by simp [AdjS.eq_1, AdjS.eq_2, push, cls, hA2, adjN_zero hA1],
            by simp [TopOK, push], fun h0 => absurd h0 hne'⟩
      · simp only [FR]
        exact ⟨φ, hT, fun hany => hE (by simpa [isE, push] using hany),
          by simp [AdjS.eq_1, AdjS.eq_2, AdjN.eq_1, AdjN.eq_2, AdjF, push, cls, hA2, adjN_zero hA1],
          by simp [TopOK, push], fun h0 => absurd h0 hne'⟩
  case ini0 =>
    simp only [cls] at hA1
    by_cases hm : m.map = []
    · obtain ⟨hs, hzh⟩ := hnil hm
      have hs' : m.stk = [] := by simpa using hs
      subst hzh
      have hφ0 : φ 0 = w.h := hT.1.1
      have hroot := treeD_root (b := b) hφ0 hb v.degree hdeg
        (List.replicate v.degree (0, 0, 0)) (0, 0, 0)
      simp only [step1, hm, List.isEmpty_nil, ↓reduceIte]
      split
      · simp only [FR]
        refine ⟨φ, hroot, fun hany => by simp [push, hs', isE] at hany, by simp [AdjS, AdjN,
          push, hs'], by simp [TopOK, push, hs'], fun h0 => by simp [push] at h0⟩
      · simp only [FR]
        refine ⟨φ, hroot, fun hany => by simp [push, hs', isE] at hany, by simp [AdjS, AdjN,
          AdjF, push, cls, hs'], by simp [TopOK, push, hs'], fun h0 => by simp [push] at h0⟩
    · have hmE : m.map.isEmpty = false := by
        cases h : m.map with
        | nil => exact absurd h hm
        | cons _ _ => rfl
      simp only [step1, hmE, Bool.false_eq_true, ↓reduceIte]
      split
      · simp only [FR]
        exact ⟨φ, hT, fun hany => hE (by simpa [isE, push] using hany),
          by simp [AdjS.eq_1, AdjS.eq_2, push, cls, hA2, hA1], by simp [TopOK, push],
          fun h0 => absurd h0 hm⟩
      · simp only [FR]
        exact ⟨φ, hT, fun hany => hE (by simpa [isE, push] using hany),
          by simp [AdjS.eq_1, AdjS.eq_2, AdjN.eq_1, AdjN.eq_2, AdjF, push, cls, hA2, hA1], by simp [TopOK, push],
          fun h0 => absurd h0 hm⟩
  case cs0 l ini =>
    have hne' := hne (by simp)
    simp only [cls] at hA1
    have T4 := hTop.2.2.2.1 l ini
    simp only [step1]
    split
    · simp only [FR]
      exact ⟨φ, hT, hE, hA, hTop, hnil⟩
    · split
      · simp only [FR]
        exact ⟨φ, hT, fun hany => hE (by simp [hany]), hA2,
          topOK_adj3 hA1 (fun _ _ _ _ hab => by simp at hab), fun h0 => absurd h0 hne'⟩
      · simp only [FR]
        split
        · rename_i _ _ hp
          refine ⟨φ, hT, fun hany => hE (by simpa [isE, push] using hany), ⟨hA1, hA2⟩, ?_,
            fun h0 => absurd h0 hne'⟩
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · intro x R hs; cases hs
          · intro ps' x R hs; cases hs
          · intro x R hs; cases hs
          · intro l' ini' u l'' R hs; cases hs
          · intro l' ini' u l'' R hs
            simp only [push, List.cons_append, List.nil_append, List.cons.injEq, Fr.cs1.injEq]
              at hs
            obtain ⟨⟨hl1, hl2⟩, hR⟩ := hs
            subst hl1 hl2
            obtain ⟨h1, h2, h3, h4⟩ := T4 u l'' R (by rw [hR])
            subst h3
            exact ⟨h1, h2, rfl, rfl, h4⟩
          · intro l' ini' u l'' R hs; cases hs
          · intro ps' l' u l'' R hs; cases hs
          · intro l' u l'' R hs; cases hs
          · intro u l' R hs; cases hs
        · rename_i _ _ hp
          refine ⟨φ, hT, fun hany => hE (by simpa [isE, push] using hany), ⟨hA1, hA2⟩, ?_,
            fun h0 => absurd h0 hne'⟩
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · intro x R hs; cases hs
          · intro ps' x R hs; cases hs
          · intro x R hs; cases hs
          · intro l' ini' u l'' R hs; cases hs
          · intro l' ini' u l'' R hs
            simp only [push, List.cons_append, List.nil_append, List.cons.injEq, Fr.cs1.injEq]
              at hs
            obtain ⟨⟨hl1, hl2⟩, hR⟩ := hs
            subst hl1 hl2
            obtain ⟨-, -, h3, h4⟩ := T4 u l'' R (by rw [hR])
            subst h3
            exact absurd h4.2 hp
          · intro l' ini' u l'' R hs; cases hs
          · intro ps' l' u l'' R hs; cases hs
          · intro l' u l'' R hs; cases hs
          · intro u l' R hs; cases hs
  case cs1 l ini =>
    have hne' := hne (by simp)
    simp only [cls] at hA1
    have T5 := hTop.2.2.2.2.1 l ini
    simp only [step1, FR]
    split
    · rename_i hp
      refine ⟨φ, hT, fun hany => hE (by simpa [isE, push] using hany), ⟨hA1, hA2⟩, ?_,
        fun h0 => absurd h0 hne'⟩
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro x R hs; cases hs
      · intro ps' x R hs; cases hs
      · intro x R hs; cases hs
      · intro l' ini' u l'' R hs; cases hs
      · intro l' ini' u l'' R hs; cases hs
      · intro l' ini' u l'' R hs
        simp only [push, List.cons_append, List.nil_append, List.cons.injEq, Fr.cs2.injEq]
          at hs
        obtain ⟨⟨hl1, hl2⟩, hR⟩ := hs
        subst hl1 hl2
        obtain ⟨h1, h2, h3, h4, h5⟩ := T5 u l'' R (by rw [hR])
        have hen : entryN v = rvN w (φ u) l := by simp [entryN, hent, h4]
        refine ⟨h1, h2, ?_, h5⟩
        rw [hen, h3]
        exact nbN_rvN w _ _ h5.2
      · intro ps' l' u l'' R hs; cases hs
      · intro l' u l'' R hs; cases hs
      · intro u l' R hs; cases hs
    · rename_i hp
      refine ⟨φ, hT, fun hany => hE (by simpa [isE, push] using hany), ⟨hA1, hA2⟩, ?_,
        fun h0 => absurd h0 hne'⟩
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro x R hs; cases hs
      · intro ps' x R hs; cases hs
      · intro x R hs; cases hs
      · intro l' ini' u l'' R hs; cases hs
      · intro l' ini' u l'' R hs; cases hs
      · intro l' ini' u l'' R hs
        simp only [push, List.cons_append, List.nil_append, List.cons.injEq, Fr.cs2.injEq]
          at hs
        obtain ⟨⟨hl1, hl2⟩, hR⟩ := hs
        subst hl1 hl2
        obtain ⟨-, -, h3, h4, h5⟩ := T5 u l'' R (by rw [hR])
        have hen : entryN v = rvN w (φ u) l := by simp [entryN, hent, h4]
        apply absurd _ hp
        rw [hen, h3]
        exact rvN_lt w _ _ h5.2
      · intro ps' l' u l'' R hs; cases hs
      · intro l' u l'' R hs; cases hs
      · intro u l' R hs; cases hs
  case cs2 l ini =>
    have hne' := hne (by simp)
    simp only [cls] at hA1
    have T6 := hTop.2.2.2.2.2.1 l ini
    have H : ∀ u l' R', m.stk = .exStart u l' :: R' →
        l = l' ∧ WalkV w w.h (m.trace.reverse.map Prod.fst) (φ u) ∧ At w φ m.map.length u l := by
      intro u l' R' hR
      obtain ⟨h1, -, h3, h4⟩ := T6 u l' R' (by rw [hR])
      exact ⟨h1, h3 ▸ walk_trace w b z m.trace htr, h4⟩
    have hAS := ri_cs2push hA1 hA2 H
    cases ini
    · simp only [step1, Bool.false_eq_true, ↓reduceIte, FR]
      exact ⟨φ, hT, fun hany => hE (by simpa [isE, push] using hany), hAS,
        by simp [TopOK, push], fun h0 => absurd h0 hne'⟩
    · simp only [step1, ↓reduceIte, FR]
      split
      · exact ⟨φ, hT, fun hany => hE (by simpa [isE, push] using hany), hAS,
          by simp [TopOK, push], fun h0 => absurd h0 hne'⟩
      · exact ⟨φ, hT, fun hany => hE (by simpa [isE, push] using hany), hAS,
          by simp [TopOK, push], fun h0 => absurd h0 hne'⟩
  case cs3 l =>
    have hne' := hne (by simp)
    simp only [cls] at hA1
    have T8 := hTop.2.2.2.2.2.2.2.1 l
    simp only [step1, FR]
    split
    · rename_i hp
      refine ⟨φ, hT, fun hany => hE (by simp [hany]), hA2, topOK_adj3 hA1 ?_,
        fun h0 => absurd h0 hne'⟩
      intro u l' R hR _
      obtain ⟨h1, h2, h3⟩ := T8 u l' R (by rw [hR])
      subst h1 h2
      exact ⟨rfl, rfl, h3⟩
    · rename_i hp
      refine ⟨φ, hT, fun hany => hE (by simp [hany]), hA2, topOK_adj3 hA1 ?_,
        fun h0 => absurd h0 hne'⟩
      intro u l' R hR _
      obtain ⟨h1, h2, h3⟩ := T8 u l' R (by rw [hR])
      subst h2
      exact absurd h3.2 hp
  case exStart u l1 =>
    have hne' := hne (by simp)
    simp only [cls] at hA1
    simp only [step1]
    split
    · simp only [FR]
      exact ⟨φ, hT, fun hany => hE (by simp [hany]), hA2, topOK_pop0 hA1,
        fun h0 => absurd h0 hne'⟩
    · rename_i hab
      have hab' : m.abort = false := by simpa using hab
      obtain ⟨hz1, he1, hu, hl⟩ := hTop.2.2.2.2.2.2.2.2 u l1 m.stk rfl hab'
      simp only [FR]
      refine ⟨φ, hT, fun _ => ?_, by simp [AdjS.eq_1, AdjS.eq_2, push, cls, hA2, hA1],
        by simp [TopOK, push], fun h0 => absurd h0 hne'⟩
      show u < m.map.length ∧ l1 < w.G.degree (φ u) ∧ nbN w (φ u) l1 ≠ b ∧
        entryN v = rvN w (φ u) l1 ∧ v.degree = w.G.degree (nbN w (φ u) l1)
      refine ⟨hu, hl, by rw [← hz1]; exact hz, by simp [entryN, hent, he1], by rw [hdeg, hz1]⟩
  case exCand =>
    have hne' := hne (by simp)
    simp only [cls] at hA1
    simp only [step1]
    split
    · have hX := hE (by simp [isE])
      obtain ⟨hu, hl, hnb, hl2, hdv⟩ := id hX
      simp only [FR]
      have hL : (addNode m).map.length = m.map.length + 1 := by
        simp [addNode, length_setPort]
      have hφ : ∀ y, y < m.map.length →
          (fun y => if y = m.map.length then nbN w (φ m.ex.u) m.ex.l1 else φ y) y = φ y := by
        intro y hy
        have hyL : ¬ (y = m.map.length) := by omega
        simp only [hyL, ↓reduceIte]
      refine ⟨fun y => if y = m.map.length then nbN w (φ m.ex.u) m.ex.l1 else φ y,
        treeD_addNode hT m.ex.u m.ex.l1 m.ex.l2 m.ex.dv _ _ hu hl hnb hl2 hdv, fun _ => ?_,
        ?_, ?_, ?_⟩
      · exact exOK_mono hX rfl (by rw [hL]; omega) (hφ _ hu)
      · show AdjS w _ (addNode m).map.length m.stk
        rw [hL]
        exact adjS_mono hφ (by omega) hA2
      · show TopOK w _ (addNode m).map.length z e m.abort m.stk
        exact topOK_pop0 (adjN_mono hφ (by omega) hA1)
      · intro h0
        simp [addNode] at h0
    · simp only [FR]
      exact ⟨φ, hT, fun hany => hE (by simp [isE]),
        by simp [AdjS.eq_1, AdjS.eq_2, AdjN.eq_1, AdjN.eq_2, AdjF, push, cls, hA2, adjN_zero hA1], by simp [TopOK, push],
        fun h0 => absurd h0 hne'⟩
  case exAfter =>
    have hne' := hne (by simp)
    simp only [cls] at hA1
    simp only [step1]
    split
    · simp only [FR]
      have hL : (addQuasi m).map.length = m.map.length := by
        simp [addQuasi, length_setPort]
      refine ⟨φ, treeD_setPort _ _ _ (treeD_setPort _ _ _ hT), fun _ => ?_, ?_, ?_,
        fun h0 => absurd (List.eq_nil_of_length_eq_zero
          (by rw [← hL]; exact congrArg List.length h0)) hne'⟩
      · exact exOK_mono (hE (by simp [isE])) rfl (by rw [hL]) rfl
      · show AdjS w φ (addQuasi m).map.length m.stk
        rw [hL]; exact hA2
      · show TopOK w φ (addQuasi m).map.length z e m.abort m.stk
        rw [hL]; exact topOK_pop0 hA1
    · simp only [FR]
      exact ⟨φ, hT, fun hany => hE (by simp [isE]),
        by simp [AdjS.eq_1, AdjS.eq_2, push, cls, hA2, adjN_zero hA1], by simp [TopOK, push],
        fun h0 => absurd h0 hne'⟩
  case r4fin =>
    have hne' := hne (by simp)
    simp only [step1, FR]
    exact ⟨φ, treeD_reset hT hne' hb, fun hany => by simp [isE] at hany,
      by simp [AdjS.eq_1, AdjS.eq_2, AdjN.eq_1, AdjN.eq_2], by simp [TopOK], fun h0 => absurd h0 (resetMap_ne hne')⟩
  all_goals (
    have hne' := hne (by simp)
    simp only [cls] at hA1
    simp only [step1]
    (repeat' split) <;> simp only [FR] <;> (try split) <;>
    refine ⟨φ, hT, fun hany => hE ?_, ?_, ?_, fun h0 => absurd h0 hne'⟩ <;>
    first
      | (simp [isE, push]; done)
      | (simp [isE, push] at hany ⊢ <;> exact hany)
      | (simp [AdjS.eq_1, AdjS.eq_2, AdjN.eq_1, AdjN.eq_2, AdjF, push, cls, hA2, adjN_zero hA1]; done)
      | exact hA2
      | (simp [TopOK, push]; done)
      | exact topOK_pop0 hA1)

/-! ## The interpreter, `arrive` and `r4auto` -/

theorem ri_split {w : GraphInst} {b : Fin w.n} {z : Fin w.n} {e : Option ℕ} {m : Mem}
    {fr : Fr} {rest : List Fr} (h : RI w b z e m) (hs : m.stk = fr :: rest) :
    ∃ φ, TreeD w b m.map φ ∧ ((fr :: rest).any isE = true → ExOK w b φ m) ∧
      AdjS w φ m.map.length (fr :: rest) ∧ TopOK w φ m.map.length z e m.abort (fr :: rest) ∧
      (m.map = [] → fr :: rest = [.ini0] ∧ z = w.h) := by
  obtain ⟨φ, h1, h2, h3, h4, h5⟩ := h
  rw [hs] at h2 h3 h4 h5
  exact ⟨φ, h1, h2, h3, h4, h5⟩

theorem exec_fr (w : GraphInst) (b : Fin w.n) (hb : b ≠ w.h) (N Δ : ℕ) (v : NView)
    (z : Fin w.n) (e : Option ℕ) (hdeg : v.degree = w.G.degree z) (hent : v.entry = e)
    (hz : z ≠ b) : ∀ (f : ℕ) (m : Mem), RI w b z e m →
    TokensProtocolTraceSound.TraceBack w b z m.trace → FR w b z e (exec N Δ v f m)
  | 0, m, h, _ => by
    simp only [exec, FR]
    exact h
  | f + 1, m, h, ht => by
    simp only [exec]
    rcases hs : m.stk with _ | ⟨fr, rest⟩
    · simp only [FR]
      exact h
    · dsimp only
      obtain ⟨φ, h1, h2, h3, h4, h5⟩ := ri_split h hs
      have key := frame_ok w b hb N Δ v z e hdeg hent hz { m with stk := rest } fr ht φ h1 h2 h3
        h4 h5
      rcases h1 : step1 N Δ v { m with stk := rest } fr with ⟨o, a, wf, m'⟩ | m' | ⟨g, m'⟩
      · rw [h1] at key
        exact key
      · rw [h1] at key
        have htp := TokensProtocolTraceSound.step1_tp N Δ v { m with stk := rest } fr
        rw [h1] at htp
        exact exec_fr w b hb N Δ v z e hdeg hent hz f m' key (htp.1 ▸ ht)
      · simp only [FR]

/-- Along `Runs` the invariant is kept, so the map of the run memory has a safe tree. -/
theorem runs_tree (w : GraphInst) (b : Fin w.n) (hb : b ≠ w.h) (N Δ : ℕ) (v : NView)
    (z : Fin w.n) (e : Option ℕ) (hdeg : v.degree = w.G.degree z) (hent : v.entry = e)
    (hz : z ≠ b) {f : ℕ} {m m1 : Mem} {fr : Fr} (hr : Runs N Δ v f m m1 fr) :
    RI w b z e m → TokensProtocolTraceSound.TraceBack w b z m.trace →
    ∃ φ, TreeD w b m1.map φ := by
  induction hr with
  | top hs =>
    intro h _
    obtain ⟨φ, h1, -⟩ := h
    exact ⟨φ, h1⟩
  | @ctl f m m' m1 fr fr1 rest hs hc hr ih =>
    intro h ht
    obtain ⟨φ, h1, h2, h3, h4, h5⟩ := ri_split h hs
    have key := frame_ok w b hb N Δ v z e hdeg hent hz { m with stk := rest } fr ht φ h1 h2 h3
      h4 h5
    rw [hc] at key
    have htp := TokensProtocolTraceSound.step1_tp N Δ v { m with stk := rest } fr
    rw [hc] at htp
    exact ih key (htp.1 ▸ ht)

theorem ri_arrive {w : GraphInst} {b : Fin w.n} {z : Fin w.n} {e : Option ℕ} (u : NView)
    {m : Mem} (h : RI w b z e m) : RI w b z e (arrive u m) := by
  obtain ⟨φ, h1, h2, h3, h4, h5⟩ := h
  unfold arrive
  split
  · exact ⟨φ, h1, h2, h3, h4, h5⟩
  · split
    · exact ⟨φ, h1, h2, h3, h4, h5⟩
    · exact ⟨φ, h1, h2, h3, h4, h5⟩

theorem ri_pending {w : GraphInst} {b : Fin w.n} {z : Fin w.n} {e : Option ℕ} {m : Mem}
    (p : Option ℕ) (h : RI w b z e m) : RI w b z e { m with pending := p } := by
  obtain ⟨φ, h1, h2, h3, h4, h5⟩ := h
  exact ⟨φ, h1, h2, h3, h4, h5⟩

theorem ri_r4auto {w : GraphInst} {b : Fin w.n} {z : Fin w.n} {e : Option ℕ} (u : NView)
    {m : Mem} (h : RI w b z e m) : RI w b z e (r4auto u m) := by
  unfold r4auto
  split
  · rename_i hc
    obtain ⟨φ, h1, -, -, -, h5⟩ := h
    refine ⟨φ, h1, fun hany => by simp [isE] at hany,
      by simp [AdjS.eq_1, AdjS.eq_2, AdjN.eq_1, AdjN.eq_2, AdjF, cls],
      by simp [TopOK], fun h0 => ?_⟩
    have hs := (h5 h0).1
    simp [hs, inhibit] at hc
  · exact h

/-! ## Reachable configurations -/

open MobilityMatters.Papers.BlackHoleModel hiding Protocol in
/-- Per-agent invariant: a node agent's memory satisfies `RI` where it stands; an agent in
transit satisfies `RI` at the head of its link. -/
def AgI (w : GraphInst) (b : Fin w.n) (st : Status w.D) (s : ℕ) (x : Fin w.n)
    (e : Option (Fin w.D)) : Prop :=
  match st with
  | .here => ∃ m : Mem, Encodable.decode (α := Mem) s = some m ∧ RI w b x (e.map Fin.val) m
  | .transit q => ∃ m : Mem, Encodable.decode (α := Mem) s = some m ∧
      RI w b (w.G.nbr x q) (some (w.G.rev x q).val) m
  | .done _ => True
  | .dead => True

open MobilityMatters.Papers.BlackHoleModel hiding Protocol in
theorem rule_ri (w : GraphInst) (b : Fin w.n) (hb : b ≠ w.h) (s : ℕ) (x : Fin w.n)
    (v : LocalView w.D) (hdeg : v.degree = w.G.degree x) (hx : x ≠ b) (m0 : Mem)
    (hdec : Encodable.decode (α := Mem) s = some m0) (hri : RI w b x (v.entry.map Fin.val) m0)
    (htr : TokensProtocolTraceSound.TraceBack w b x (arrive (forget v) m0).trace) :
    AgI w b (afterAct (net w.G) x ((dobrevProtocol w).rule s v).action)
      ((dobrevProtocol w).rule s v).state x v.entry := by
  simp only [dobrevProtocol, ofGeneric, genRule]
  by_cases hg : opOK v (decorate w.D (coreRule w.n (delta w) s (forget v))).operation = true
  · rw [guard_passes _ _ _ hg]
    have hfd : (forget v).degree = w.G.degree x := by simp [forget, hdeg]
    have hfe : (forget v).entry = v.entry.map Fin.val := rfl
    have ha := ri_r4auto (forget v) (ri_arrive (forget v) hri)
    have htr2 : TokensProtocolTraceSound.TraceBack w b x
        (r4auto (forget v) (arrive (forget v) m0)).trace := by
      rw [(TokensProtocolTraceSound.r4auto_tp _ _).1]; exact htr
    unfold coreRule
    rw [hdec]
    simp only
    generalize r4auto (forget v) (arrive (forget v) m0) = m1 at ha htr2
    have hE := exec_fr w b hb w.n (delta w) (forget v) x _ hfd hfe hx 256 m1 ha htr2
    rcases hxe : exec w.n (delta w) (forget v) 256 m1 with ⟨op, a, wf, m'⟩ | m' | ⟨g, m'⟩
    · rw [hxe] at hE
      cases a with
      | wait =>
        simp only [FR] at hE
        simp only [decorate, afterAct, AgI]
        exact ⟨m', Encodable.encodek m', hE⟩
      | go p =>
        simp only [FR] at hE
        by_cases hp : p < (forget v).degree
        · have hpx : p < w.G.degree x := hfd ▸ hp
          have hpD : p < w.D := lt_of_lt_of_le hpx (w.G.degree_le x)
          simp only [hpx, ↓reduceIte] at hE
          simp only [hp, ite_true, decorate, hpD, dite_true, afterAct, net, hpx, AgI]
          refine ⟨_, Encodable.encodek _, ?_⟩
          have e1 : w.G.nbr x ⟨p, hpD⟩ = nbN w x p := by simp [nbN, hpD]
          have e2 : (w.G.rev x ⟨p, hpD⟩).val = rvN w x p := by simp [rvN, hpD]
          rw [e1, e2]
          exact ri_pending _ hE
        · have hpx : ¬ p < w.G.degree x := hfd ▸ hp
          simp only [hpx, ↓reduceIte] at hE
          simp only [hp, ite_false, decorate, afterAct, AgI]
          exact ⟨m', Encodable.encodek m', hE⟩
    · rw [hxe] at hE
      simp only [FR] at hE
      simp only [decorate, afterAct, AgI]
      exact ⟨m', Encodable.encodek m', hE⟩
    · simp only [decorate, afterAct, AgI]
  · have hg' : opOK v (decorate w.D (coreRule w.n (delta w) s (forget v))).operation = false := by
      simpa using hg
    obtain ⟨hs, _, hact⟩ := guard_fires_keeps_state s v _ hg'
    rw [hs, hact]
    simp only [afterAct, AgI]
    exact ⟨m0, hdec, hri⟩

/-- The invariant: every agent satisfies `AgI`. -/
def CInv {w : GraphInst} (b : Fin w.n) {k : ℕ} (c : Configuration w k) : Prop :=
  ∀ j, AgI w b (c.agents.status j) (c.agents.state j) (c.agents.pos j) (c.agents.entry j)

theorem ctx_pos_ne (w : GraphInst) (b : Fin w.n) (hb : b ≠ w.h)
    {c' : Configuration w (delta w + 1)} {i : Fin (delta w + 1)} (h : ReplyCtx w b c' i) :
    c'.agents.pos i ≠ b := by
  obtain ⟨c, hc, ⟨rfl, hen⟩ | ⟨q, tail, htr, _, hsafe, rfl⟩⟩ := h
  · have hi := TokensProtocolTraceSound.inv_reachable w b hb hc i
    rw [hen.1] at hi
    exact hi.1
  · rw [delivered_pos c b i q hsafe]
    exact hsafe

theorem cinv_compute (w : GraphInst) (b : Fin w.n) (hb : b ≠ w.h)
    {c : Configuration w (delta w + 1)} {i : Fin (delta w + 1)} (r : Resources w (delta w + 1))
    (hc : CInv b c) (hR : ReplyCtx w b c i) :
    CInv b (compute c i r ((dobrevProtocol w).rule (c.agents.state i) (localView c i))) := by
  obtain ⟨hst, -, htb⟩ := ctx_facts w b hb hR
  have hxb := ctx_pos_ne w b hb hR
  obtain ⟨h1, h2, h3, h4⟩ := TokensProtocolTraceSound.compute_fields c i r
    ((dobrevProtocol w).rule (c.agents.state i) (localView c i))
  intro j
  rw [h1, h2, h3, h4]
  by_cases hj : j = i
  · subst hj
    simp only [Function.update_self]
    have hi := hc j
    rw [hst] at hi
    obtain ⟨m0, hdec, hri⟩ := hi
    exact rule_ri w b hb _ _ (localView c j) rfl hxb m0 hdec hri (htb m0 hdec)
  · simp only [Function.update_of_ne hj]
    exact hc j

theorem cinv_delivered (w : GraphInst) (b : Fin w.n) {c : Configuration w (delta w + 1)}
    {i : Fin (delta w + 1)} (p : Fin w.D) (safe : w.G.nbr (c.agents.pos i) p ≠ b)
    (transit : c.agents.status i = .transit p) (hc : CInv b c) :
    CInv b (delivered c b i p) := by
  obtain ⟨hpos, hent, hst, hsta⟩ := delivered_fields c b i p safe
  intro j
  rw [hpos, hent, hst, hsta]
  by_cases hj : j = i
  · subst hj
    have hi := hc j
    rw [transit] at hi
    obtain ⟨m, hdec, hri⟩ := hi
    simp only [Function.update_self, AgI]
    exact ⟨m, hdec, hri⟩
  · simp only [Function.update_of_ne hj]
    exact hc j

theorem cinv_reachable (w : GraphInst) (b : Fin w.n) (hb : b ≠ w.h)
    {c : Configuration w (delta w + 1)} (h : Reachable b (dobrevProtocol w) c) : CInv b c := by
  induction h with
  | initial =>
    intro j
    simp only [initial, AgI, dobrevProtocol, ofGeneric]
    refine ⟨mem0, Encodable.encodek mem0, fun _ => w.h, ⟨⟨rfl, ?_, ?_⟩, ?_⟩, ?_, ?_, ?_, ?_⟩
    · intro x hx; simp [mem0] at hx
    · intro x _ hx; simp [mem0] at hx
    · intro x hx; simp [mem0] at hx
    · intro hany; simp [mem0, isE] at hany
    · simp [mem0, AdjS.eq_1, AdjS.eq_2, AdjN.eq_1]
    · simp [mem0, TopOK]
    · intro _; exact ⟨rfl, rfl⟩
  | @next c d i death hc hs ih =>
    cases hs with
    | delay => exact ih
    | node _ r en _ _ =>
      exact cinv_compute w b hb r ih ⟨_, hc, Or.inl ⟨rfl, en⟩⟩
    | arrival _ p tail transit fifo safe r _ _ =>
      exact cinv_compute w b hb r (cinv_delivered w b p safe transit ih)
        ⟨_, hc, Or.inr ⟨p, tail, transit, fifo, safe, rfl⟩⟩
    | death _ p tail transit _ black =>
      intro j
      by_cases hj : j = i
      · subst hj
        have : (destroy c b j p).agents.status j = .dead := by
          simp [destroy, delivered, MobilityMatters.Papers.BlackHoleModel.arriveStep,
            MobilityMatters.Papers.BlackHoleModel.net, black]
        rw [this]
        simp only [AgI]
      · have e1 : (destroy c b i p).agents = { c.agents with
            status := Function.update c.agents.status i .dead } := by
          simp [destroy, delivered, MobilityMatters.Papers.BlackHoleModel.arriveStep,
            MobilityMatters.Papers.BlackHoleModel.net, black]
        rw [e1]
        simp only [Function.update_of_ne hj]
        exact ih j

theorem ctx_cinv (w : GraphInst) (b : Fin w.n) (hb : b ≠ w.h)
    {c' : Configuration w (delta w + 1)} {i : Fin (delta w + 1)} (h : ReplyCtx w b c' i) :
    CInv b c' := by
  obtain ⟨c, hc, ⟨rfl, -⟩ | ⟨q, tail, htr, _, hsafe, rfl⟩⟩ := h
  · exact cinv_reachable w b hb hc
  · exact cinv_delivered w b q hsafe htr (cinv_reachable w b hb hc)

/-- **Lemma 10 (p. 41), the safe tree.** Whenever the interpreter runs a frame in a node or
arrival reply on a reachable configuration, the safe tree of the agent's map is placed in the
graph off the black hole. -/
theorem dobrev_runs_tree_ok (w : GraphInst) (b : Fin w.n) (hb : b ≠ w.h)
    {c' : Configuration w (delta w + 1)} {i : Fin (delta w + 1)} {m1 : Mem} {fr : Fr}
    (h : RunsInReply w b c' i m1 fr) : ∃ φ : ℕ → Fin w.n, TreeOK w b m1.map φ := by
  obtain ⟨hctx, m0, hdec, hruns⟩ := h
  obtain ⟨hst, -, htb⟩ := ctx_facts w b hb hctx
  have hxb := ctx_pos_ne w b hb hctx
  have hi := ctx_cinv w b hb hctx i
  rw [hst] at hi
  obtain ⟨m, hdm, hri⟩ := hi
  have hmm : m = m0 := Option.some.inj (hdm.symm.trans hdec)
  subst hmm
  have ha := ri_r4auto (forget (localView c' i)) (ri_arrive (forget (localView c' i)) hri)
  have htr : TokensProtocolTraceSound.TraceBack w b (c'.agents.pos i)
      (r4auto (forget (localView c' i)) (arrive (forget (localView c' i)) m)).trace := by
    rw [(TokensProtocolTraceSound.r4auto_tp _ _).1]; exact htb m hdec
  obtain ⟨φ, hφ⟩ := runs_tree w b hb w.n (delta w) (forget (localView c' i)) (c'.agents.pos i)
    ((c'.agents.entry i).map Fin.val) rfl rfl hxb hruns ha htr
  exact ⟨φ, hφ.1⟩

end MobilityMatters.Survey.BlackHoleSearch.TokensProtocolWaitsBWaitTree
