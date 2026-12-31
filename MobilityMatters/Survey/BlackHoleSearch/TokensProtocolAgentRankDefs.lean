module

public import MobilityMatters.Survey.BlackHoleSearch.TokensProtocolImplementation

@[expose] public section

/-!
# Lemma 6 (p. 40) per agent: the rank and the invariant, definitions and helper lemmas

Source: Dobrev, Flocchini, Královič and Santoro, TCS 472 (2013) 28–45, Lemma 6 (p. 40).
Piece of hub #3293 (per-agent rank of the repaired interpreter, hub #3112).

`rankA N Δ m`: while a reset `r4fin` is pending, `A·P (+1 for a stale abort flag)`; otherwise
`iniT` (Initialize's port take still to come) `+ E·[a storeroom unknown] + epoch`, with
`A = (N-1)Δ+1`, `P = 1+(N-2)N`, `E = A·P+1`, and `epoch = (A - nz)·P` minus the share of the
running Explore call already spent (`nz` = identified ports of the map). `Inv` is the stack shape
of Alg. 1–7 and the Explore registers. Python evidence (no rise, strict at every port take):
ownscratch/lane1/t3293/rank.py (real runs) and fuzz.py (9M core steps on random views).

| Source | Lean name | Status |
|---|---|---|
| Lemma 6, p. 40 (rank, invariant) | `rankA`, `Inv`, `FrameGood`, `FirstOK` | DEFINED |
| identified ports bounded by the map | `nzc_le_of_shape` | PROVED |
| R4 reset clears the identified ports | `nzc_resetMap` | PROVED |
| Alg. 3 l. 23, 21: a new node or quasi edge identifies the port `(u, l1)` | `nzc_addNode`, `nzc_addQuasi` | PROVED |
| β (p. 33): safe-tree paths are no longer than the fuel | `pathSteps_length_le` | PROVED |
| frames the rank does not see | `neutral_good` | PROVED |
-/

namespace MobilityMatters.Survey.BlackHoleSearch.TokensProtocolAgentRankDefs
open MobilityMatters.Assemble.BlackHole
open TokensProtocolImplementation

/-- Frames of procedure Explore that the rank reads (the "core" frames). -/
def isCore : Fr → Bool
  | .exStart _ _ | .exCand | .exBeta | .bGo _ _ | .bChk _ | .exAfter => true
  | _ => false

/-- Core frames after the candidate set is computed, except `bChk`. -/
def isMid : Fr → Bool
  | .exCand | .exBeta | .bGo _ _ | .exAfter => true
  | _ => false

/-- The frame `exStart u l1` that starts procedure Explore on the port `(u, l1)`. -/
def isExStart : Fr → Bool
  | .exStart _ _ => true
  | _ => false

/-- The frame `bChk j` that of a candidate test of Explore at step `j` of β. -/
def isBChk : Fr → Bool
  | .bChk _ => true
  | _ => false

/-- The frames of the cautious step R1 that precede the port take. -/
def isCs : Fr → Bool
  | .cs0 _ _ | .cs1 _ _ | .cs2 _ _ => true
  | _ => false

/-- The last frame `cs2` of the cautious step R1, the one that takes the token on the port. -/
def isCs2 : Fr → Bool
  | .cs2 _ _ => true
  | _ => false

/-- A cautious step of Initialize (`ini = true`). -/
def isCsT : Fr → Bool
  | .cs0 _ b | .cs1 _ b | .cs2 _ b => b
  | _ => false

/-- The first frame `ini0` of Initialize (Alg. 2, p. 33). -/
def isIni0 : Fr → Bool
  | .ini0 => true
  | _ => false

/-- The frame `ini1 x` of Initialize, consumer of its cautious step to storeroom `x`. -/
def isIni1 : Fr → Bool
  | .ini1 _ => true
  | _ => false

/-- The frame `r4fin` that finishes a reset of rule R4 (p. 35). -/
def isR4fin : Fr → Bool
  | .r4fin => true
  | _ => false

/-- Main-loop traversal frames (`prog = false`). -/
def isScanF : Fr → Bool
  | .scan _ _ false => true
  | _ => false

/-- Frames that read the sequence β (it then has at least one step). -/
def isB : Fr → Bool
  | .bGo _ _ | .bChk _ | .vStart | .vH | .vSr | .vSrWait | .vLoop | .vOther | .vH13 | .vFwd _
  | .vBack _ => true
  | _ => false

/-- Frames that occur only on top of the stack. -/
def isTop : Fr → Bool
  | .cs0 _ _ | .cs1 _ _ | .cs2 _ _ | .vBack _ | .ini0 => true
  | _ => false

/-- Frames the rank does not see. -/
def isNeutral : Fr → Bool
  | .exStart _ _ | .exCand | .exBeta | .bGo _ _ | .bChk _ | .exAfter
  | .cs0 _ _ | .cs1 _ _ | .cs2 _ _ | .vBack _ | .ini0 | .ini1 _ | .r4fin => false
  | _ => true

/-- Frame groups of the per-frame lemmas: 2 Initialize and R1, 3 Explore, 4 Verify, 1 the rest. -/
def frGroup : Fr → ℕ
  | .ini0 | .ini1 _ | .cs0 _ _ | .cs1 _ _ | .cs2 _ _ => 2
  | .exStart _ _ | .exCand | .exBeta | .bGo _ _ | .bChk _ | .cyc _ _ _ | .bWait _ | .bBack
  | .exAfter => 3
  | .vStart | .vH | .vSr | .vSrWait | .vLoop | .vOther | .vH13 | .vFwd _ | .vBack _ => 4
  | _ => 1

/-- Number of identified ports (tag `≠ 0`) of a local map. -/
def nzc (mp : List NodeRec) : ℕ :=
  (mp.map (fun nd => (nd.ports.filter (fun t => t.1 ≠ 0)).length)).sum

/-- `A = (N-1)Δ + 1`: one more than the identified ports of a map of `< N` nodes of degree `≤ Δ`. -/
def cA (N Δ : ℕ) : ℕ := (N - 1) * Δ + 1

/-- `P = 1 + (N-2)N`: port takes of one Explore call (its first take, then `≤ N-2` candidates
of `≤ N` takes each). -/
def cP (N : ℕ) : ℕ := 1 + (N - 2) * N

/-- `E = A·P + 1`: the budget of one epoch between map resets (and a stale abort). -/
def cE (N Δ : ℕ) : ℕ := cA N Δ * cP N + 1

/-- Remaining port takes of the running candidate test, read at the first core frame. -/
def curW (m : Mem) : Fr → ℕ
  | .exBeta => m.map.length + 1
  | .bGo j _ => m.ex.beta.length - max j m.ex.k
  | .bChk j => (m.ex.beta.length - j - 1) + (if m.stk.any isCs then 1 else 0) +
      (if m.abort then 1 else 0)
  | _ => 0

/-- The epoch rank: `(A - nz)·P` minus the share of the running Explore call already spent. -/
def epoch (N Δ : ℕ) (m : Mem) : ℕ :=
  match m.stk.find? isCore with
  | none => (cA N Δ - nzc m.map) * cP N + (if (m.abort && !(m.stk.any isIni1)) = true then 1 else 0)
  | some (.exStart _ _) =>
    if m.stk.any isCs then (cA N Δ - nzc m.map) * cP N + (if m.abort then 1 else 0)
    else if m.abort then (cA N Δ - nzc m.map) * cP N
    else (cA N Δ - nzc m.map - 1) * cP N + (m.map.length - 1) * (m.map.length + 1)
  | some fr => (cA N Δ - nzc m.map - 1) * cP N + m.ex.cands.length * (m.map.length + 1) + curW m fr

/-- `1` while the port take of Initialize is still to come. -/
def iniT (m : Mem) : ℕ :=
  if (m.stk.any (fun f => isIni0 f || isCsT f) || (m.abort && m.stk.any isIni1)) = true then 1
  else 0

/-- **The rank of one agent memory.** While a reset (`r4fin`) is pending it is `A·P` (plus a
stale abort flag); otherwise Initialize's take, one epoch per possible reset (while a storeroom
is unknown) and the current epoch. -/
def rankA (N Δ : ℕ) (m : Mem) : ℕ :=
  if m.stk.any isR4fin then cA N Δ * cP N + (if m.abort then 1 else 0)
  else iniT m + (if (m.sr1 && m.sr2) = true then 0 else cE N Δ) + epoch N Δ m

/-- The port `(u, l)` of the map is a real, unexplored port. -/
def ExOK (mp : List NodeRec) (u l : ℕ) : Prop :=
  u < mp.length ∧ l < (nodeAt mp u).ports.length ∧ portTag mp u l = 0

/-- A cautious step sits right above its consumer (`ini1` for Initialize, else `exStart`/`bChk`). -/
def csOK : List Fr → Prop
  | f :: c :: _ => isCs f = true → (isCsT f = true → isIni1 c = true) ∧
      (isCsT f = false → (isExStart c || isBChk c) = true)
  | [f] => isCs f = false
  | [] => True

/-- With the abort flag set, its consumer is on top (or no Explore/Initialize frame is left). -/
def AbortOK (s : List Fr) : Prop :=
  (∀ j, Fr.bChk j ∈ s → s.head? = some (Fr.bChk j)) ∧
  (∀ x, Fr.ini1 x ∈ s → s.head? = some (Fr.ini1 x)) ∧
  (∀ f ∈ s, isMid f = false ∧ isCsT f = false ∧ isIni0 f = false)

/-- Initialize is the bottom of the stack. -/
def IniOK (s : List Fr) : Prop :=
  (Fr.ini0 ∈ s → s = [Fr.ini0]) ∧
  (∀ x, Fr.ini1 x ∈ s → ∃ pre, s = pre ++ [Fr.ini1 x] ∧
    ∀ f ∈ pre, isIni1 f = false ∧ isCore f = false)

/-- The main traversal runs with no Explore or Initialize frame, and nothing of it lies below
`mainLoop`. -/
def PosOK (s : List Fr) : Prop :=
  (∀ x h, Fr.scan x h false ∈ s → (∀ f ∈ s, isCore f = false ∧ isIni1 f = false) ∧
    s.countP isScanF ≤ 1) ∧
  (∀ pre post, s = pre ++ Fr.mainLoop :: post →
    ∀ f ∈ post, isCore f = false ∧ isIni1 f = false ∧ isScanF f = false)

/-- **The invariant** (stack shape of the frames of Alg. 1–7 and the registers of Explore). -/
def Inv (m : Mem) : Prop :=
  (∀ nd ∈ m.map, nd.ports.length = nd.deg) ∧
  (∀ f ∈ m.stk.tail, isTop f = false) ∧
  csOK m.stk ∧
  (m.stk.any isB = true → 1 ≤ m.ex.beta.length) ∧
  (∀ x p, Fr.scan x true p ∈ m.stk → x < m.map.length) ∧
  (∀ u l, Fr.exStart u l ∈ m.stk → ExOK m.map u l) ∧
  ((m.stk.any isMid || m.stk.any isBChk) = true → ExOK m.map m.ex.u m.ex.l1) ∧
  (∀ j, Fr.bChk j ∈ m.stk → m.ex.k ≤ j ∧ j < m.ex.beta.length) ∧
  m.stk.countP isCore ≤ 1 ∧
  (m.abort = true → AbortOK m.stk) ∧
  (m.stk.any isR4fin = true → m.stk.any isCs = false) ∧
  IniOK m.stk ∧
  PosOK m.stk

/-- The memory carried by the result of one frame (action, control or termination). -/
def resMem : Res → Mem
  | .act _ _ _ m => m
  | .ctl m => m
  | .fin _ m => m

/-- What one frame must do: keep `Inv`, not raise the rank, lower it at a port take, and never
leave `cs2` or `vBack 0` on top after a control frame. -/
def FrameGood (N Δ : ℕ) (m : Mem) (r : Res) : Prop :=
  Inv (resMem r) ∧ rankA N Δ (resMem r) ≤ rankA N Δ m ∧
  (∀ q a wf m2, r = .act (some (false, some q)) a wf m2 → rankA N Δ m2 < rankA N Δ m) ∧
  (∀ m2, r = .ctl m2 → ∀ f, m2.stk.head? = some f → isCs2 f = false ∧ f ≠ Fr.vBack 0)

/-- The hypotheses of the step, read for the frame on top at the start of `exec`. -/
def FirstOK (N Δ : ℕ) (v : NView) (m : Mem) : Prop :=
  (∀ l b, m.stk.head? = some (Fr.cs2 l b) → m.map.length < N ∧ ∀ nd ∈ m.map, nd.deg ≤ Δ) ∧
  (m.stk.head? = some (Fr.vBack 0) → m.sr1 = true → m.sr2 = true → 0 < v.tokens none)

/-- Sum of a weight over a list after one entry is replaced. -/
theorem sum_map_set_add {β : Type*} (f : β → ℕ) (l : List β) (i : ℕ) (a : β)
    (h : i < l.length) : ((l.set i a).map f).sum + f l[i] = (l.map f).sum + f a := by
  induction l generalizing i with
  | nil => simp at h
  | cons x l ih =>
    cases i with
    | zero => simp; omega
    | succ i =>
      simp only [List.length_cons, Nat.add_lt_add_iff_right] at h
      have := ih i h
      simp only [List.set_cons_succ, List.map_cons, List.sum_cons, List.getElem_cons_succ]
      omega

/-- Replacing an entry by one of no smaller weight does not lower the sum. -/
theorem sum_map_le_set {β : Type*} (f : β → ℕ) (l : List β) (i : ℕ) (a : β)
    (h : ∀ x, l[i]? = some x → f x ≤ f a) : (l.map f).sum ≤ ((l.set i a).map f).sum := by
  induction l generalizing i with
  | nil => simp
  | cons x l ih =>
    cases i with
    | zero =>
      have := h x (by simp)
      simp; omega
    | succ i =>
      have := ih i (fun y hy => h y (by simpa using hy))
      simp only [List.set_cons_succ, List.map_cons, List.sum_cons]
      omega

/-- `countP` after one entry is replaced: the old entry's count goes out, the new one's in. -/
theorem countP_set_add {β : Type*} (p : β → Bool) (l : List β) (i : ℕ) (a : β)
    (h : i < l.length) :
    (l.set i a).countP p + (if p l[i] then 1 else 0) = l.countP p + (if p a then 1 else 0) := by
  induction l generalizing i with
  | nil => simp at h
  | cons x l ih =>
    cases i with
    | zero =>
      simp only [List.set_cons_zero, List.countP_cons, List.getElem_cons_zero]
      split_ifs <;> omega
    | succ i =>
      simp only [List.length_cons, Nat.add_lt_add_iff_right] at h
      have := ih i h
      simp only [List.set_cons_succ, List.countP_cons, List.getElem_cons_succ]
      omega

/-- Replacing an entry by one satisfying `p` does not lower `countP p`. -/
theorem countP_le_set {β : Type*} (p : β → Bool) (l : List β) (i : ℕ) (a : β)
    (ha : p a = true) : l.countP p ≤ (l.set i a).countP p := by
  induction l generalizing i with
  | nil => simp
  | cons x l ih =>
    cases i with
    | zero =>
      simp only [List.set_cons_zero, List.countP_cons, ha]
      split_ifs <;> omega
    | succ i =>
      have := ih i
      simp only [List.set_cons_succ, List.countP_cons]
      omega

/-- The weight of one map node in `nzc`. -/
def nzw (nd : NodeRec) : ℕ := (nd.ports.filter (fun t => t.1 ≠ 0)).length

/-- `nzc` is the sum of the node weights `nzw`. -/
theorem nzc_eq (mp : List NodeRec) : nzc mp = (mp.map nzw).sum := rfl

/-- `nzw` as a `countP` over the ports. -/
theorem nzw_eq (nd : NodeRec) : nzw nd = nd.ports.countP (fun t => t.1 ≠ 0) := by
  simp [nzw, List.countP_eq_length_filter]

/-- `nodeAt` on an index of the map is the list entry. -/
theorem nodeAt_eq (mp : List NodeRec) (u : ℕ) (hu : u < mp.length) : nodeAt mp u = mp[u] := by
  simp [nodeAt, List.getD_eq_getElem?_getD, hu]

/-- Writing a nonzero tag on a real port of tag `0` identifies one more port. -/
theorem nzc_setPort_eq (mp : List NodeRec) (u l : ℕ) (val : ℕ × ℕ × ℕ)
    (hu : u < mp.length) (hl : l < (nodeAt mp u).ports.length) (h0 : portTag mp u l = 0)
    (hv : val.1 ≠ 0) : nzc (setPort mp u l val) = nzc mp + 1 := by
  have hX : setPort mp u l val = mp.set u
      ⟨(nodeAt mp u).deg, (nodeAt mp u).ports.set l val, (nodeAt mp u).par⟩ := rfl
  rw [hX, nzc_eq, nzc_eq]
  have h1 := sum_map_set_add nzw mp u
    ⟨(nodeAt mp u).deg, (nodeAt mp u).ports.set l val, (nodeAt mp u).par⟩ hu
  have h2 := countP_set_add (fun t : ℕ × ℕ × ℕ => decide (t.1 ≠ 0)) (nodeAt mp u).ports l val hl
  have h3 : ((nodeAt mp u).ports[l]).1 = 0 := by
    simpa [portTag, List.getD_eq_getElem?_getD, hl] using h0
  have e1 : nzw ⟨(nodeAt mp u).deg, (nodeAt mp u).ports.set l val, (nodeAt mp u).par⟩ =
      ((nodeAt mp u).ports.set l val).countP (fun t : ℕ × ℕ × ℕ => decide (t.1 ≠ 0)) :=
    nzw_eq _
  have e2 : nzw mp[u] = (nodeAt mp u).ports.countP (fun t : ℕ × ℕ × ℕ => decide (t.1 ≠ 0)) := by
    rw [← nodeAt_eq mp u hu]; exact nzw_eq _
  have e3 : decide (((nodeAt mp u).ports[l]).1 ≠ 0) = false := by simp [h3]
  have e4 : decide (val.1 ≠ 0) = true := by simp [hv]
  simp only [e3, e4] at h2
  simp only [Bool.false_eq_true, ite_false, ite_true] at h2
  omega

/-- Writing a nonzero tag never lowers the number of identified ports. -/
theorem nzc_le_setPort (mp : List NodeRec) (u l : ℕ) (val : ℕ × ℕ × ℕ) (hv : val.1 ≠ 0) :
    nzc mp ≤ nzc (setPort mp u l val) := by
  rw [nzc_eq, nzc_eq, setPort]
  apply sum_map_le_set
  intro x hx
  have hu : u < mp.length := by
    rcases List.getElem?_eq_some_iff.mp hx with ⟨h, _⟩; exact h
  have hx' : nodeAt mp u = x := by
    rw [nodeAt_eq mp u hu]; exact (List.getElem?_eq_some_iff.mp hx).2
  rw [hx', nzw_eq, nzw_eq]
  exact countP_le_set _ _ _ _ (by simpa using hv)

/-- `nzc` is additive over appended maps. -/
theorem nzc_append (a b : List NodeRec) : nzc (a ++ b) = nzc a + nzc b := by
  simp [nzc]

/-- A frame the rank does not see is none of the frames the rank, `Inv` or `FirstOK` single out. -/
theorem neutral_facts {f : Fr} (h : isNeutral f = true) :
    isCore f = false ∧ isR4fin f = false ∧ isIni0 f = false ∧ isCsT f = false ∧
    isIni1 f = false ∧ isCs f = false ∧ isTop f = false ∧ isMid f = false ∧
    isBChk f = false ∧ isCs2 f = false ∧ (∀ j, f ≠ Fr.vBack j) ∧ (∀ j, f ≠ Fr.bChk j) ∧
    (∀ x, f ≠ Fr.ini1 x) ∧ f ≠ Fr.ini0 ∧ (∀ u l, f ≠ Fr.exStart u l) := by
  cases f <;> simp_all [isNeutral, isCore, isR4fin, isIni0, isCsT, isIni1, isCs, isTop, isMid,
    isBChk, isCs2]

/-- A frame allowed below the top is not a cautious step and not `vBack`. -/
theorem notTop_facts {f : Fr} (h : isTop f = false) :
    isCs f = false ∧ isCs2 f = false ∧ ∀ j, f ≠ Fr.vBack j := by
  cases f <;> simp_all [isTop, isCs, isCs2]

/-- Pushing frames failing `p` in place of a frame failing `p` keeps `any p`. -/
theorem any_push {p : Fr → Bool} {fr : Fr} {rest pushed : List Fr}
    (hp : ∀ f ∈ pushed, p f = false) (hfr : p fr = false) :
    (pushed ++ rest).any p = (fr :: rest).any p := by
  have : pushed.any p = false := List.any_eq_false.mpr (fun f hf => by simp [hp f hf])
  simp [List.any_append, this, hfr]

/-- Pushing frames failing `p` in place of a frame failing `p` keeps `find? p`. -/
theorem find_push {p : Fr → Bool} {fr : Fr} {rest pushed : List Fr}
    (hp : ∀ f ∈ pushed, p f = false) (hfr : p fr = false) :
    (pushed ++ rest).find? p = (fr :: rest).find? p := by
  have : pushed.find? p = none := List.find?_eq_none.mpr (fun f hf => by simp [hp f hf])
  simp [List.find?_append, this, hfr]

/-- A stack whose top is not a cautious step satisfies `csOK`. -/
theorem csOK_of_head (s : List Fr) (h : ∀ f, s.head? = some f → isCs f = false) : csOK s := by
  match s with
  | [] => trivial
  | [f] => exact h f rfl
  | f :: c :: _ => intro hf; simp [h f rfl] at hf

/-- A map whose nodes have `deg` ports with `deg ≤ Δ` has at most `length · Δ` identified ports
(the bound behind `A = (N-1)Δ + 1` when the map has `< N` nodes). -/
theorem nzc_le_of_shape (Δ : ℕ) (mp : List NodeRec)
    (h : ∀ nd ∈ mp, nd.ports.length = nd.deg ∧ nd.deg ≤ Δ) : nzc mp ≤ mp.length * Δ := by
  induction mp with
  | nil => simp [nzc]
  | cons nd mp ih =>
    have h1 := h nd (by simp)
    have ih' := ih (fun x hx => h x (by simp [hx]))
    have h2 : nzw nd ≤ Δ := by
      have := List.length_filter_le (fun t : ℕ × ℕ × ℕ => decide (t.1 ≠ 0)) nd.ports
      simp only [nzw]; omega
    rw [nzc_eq] at ih' ⊢
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

/-- The map reset of R4 (p. 35) keeps only H with all ports unidentified: no identified port. -/
theorem nzc_resetMap (mp : List NodeRec) : nzc (resetMap mp) = 0 := by
  cases mp <;> simp [resetMap, nzc]

/-- Alg. 3 l. 23: adding a new node through the unexplored port `(u, l1)` identifies at least
one more port. -/
theorem nzc_addNode (m : Mem) (h : ExOK m.map m.ex.u m.ex.l1) :
    nzc m.map + 1 ≤ nzc (addNode m).map := by
  obtain ⟨hu, hl, h0⟩ := h
  simp only [addNode]
  rw [nzc_append, nzc_setPort_eq _ _ _ _ hu hl h0 (by simp)]
  omega

/-- Alg. 3 l. 21: recording a quasi-safe edge from the unexplored port `(u, l1)` identifies at
least one more port. -/
theorem nzc_addQuasi (m : Mem) (h : ExOK m.map m.ex.u m.ex.l1) :
    nzc m.map + 1 ≤ nzc (addQuasi m).map := by
  obtain ⟨hu, hl, h0⟩ := h
  simp only [addQuasi]
  have h1 := nzc_setPort_eq _ _ _ (2, m.ex.w, m.ex.l2) hu hl h0 (by simp)
  have h2 := nzc_le_setPort (setPort m.map m.ex.u m.ex.l1 (2, m.ex.w, m.ex.l2)) m.ex.w m.ex.l2
    (2, m.ex.u, m.ex.l1) (by simp)
  omega

/-- β (p. 33): the safe-tree path computed with fuel `f` has at most `f` steps. -/
theorem pathSteps_length_le (mp : List NodeRec) (f x : ℕ) : (pathSteps mp f x).length ≤ f := by
  induction f generalizing x with
  | zero => simp [pathSteps]
  | succ f ih =>
    unfold pathSteps
    split_ifs with hx
    · simp
    · simp only [List.length_append, List.length_singleton]
      have := ih (nodeAt mp x).par.1
      omega

/-- A frame the rank does not see, pushing frames the rank does not see, with the map, the abort
flag, the storeroom flags and the Explore registers read by the rank unchanged, keeps `Inv` and
the rank. -/
theorem neutral_good (N Δ : ℕ) (m m' : Mem) (fr : Fr) (rest pushed : List Fr)
    (hs : m.stk = fr :: rest) (hI : Inv m) (hfr : isNeutral fr = true)
    (hp : ∀ f ∈ pushed, isNeutral f = true) (hst : m'.stk = pushed ++ rest)
    (hmap : m'.map = m.map) (hab : m'.abort = m.abort) (hsr1 : m'.sr1 = m.sr1)
    (hsr2 : m'.sr2 = m.sr2) (hu : m'.ex.u = m.ex.u) (hl : m'.ex.l1 = m.ex.l1)
    (hk : m'.ex.k = m.ex.k) (hb : m'.ex.beta = m.ex.beta) (hc : m'.ex.cands = m.ex.cands)
    (hB : pushed.any isB = true → 1 ≤ m.ex.beta.length)
    (hscan : ∀ x p, Fr.scan x true p ∈ pushed → x < m.map.length)
    (hpos : (∃ f ∈ pushed, f = Fr.mainLoop ∨ isScanF f = true) →
      (∀ f ∈ rest, isCore f = false ∧ isIni1 f = false ∧ isScanF f = false) ∧
      pushed.countP isScanF ≤ 1 ∧
      ∀ pre post, pushed = pre ++ Fr.mainLoop :: post → ∀ f ∈ post, isScanF f = false) :
    Inv m' ∧ rankA N Δ m' = rankA N Δ m ∧
      ∀ f, m'.stk.head? = some f → isCs2 f = false ∧ f ≠ Fr.vBack 0 := by
  obtain ⟨hI1, hI2, hI3, hI4, hI5, hI6, hI7, hI8, hI9, hI10, hI11, hI12, hI13⟩ := hI
  have hN := neutral_facts hfr
  have hmem : ∀ f, f ∈ m'.stk → f ∈ pushed ∨ f ∈ rest := by
    intro f hf; rw [hst] at hf; exact List.mem_append.mp hf
  have hrest : ∀ f, f ∈ rest → f ∈ m.stk := by
    intro f hf; rw [hs]; exact List.mem_cons_of_mem _ hf
  have htail : m.stk.tail = rest := by rw [hs]; rfl
  have eAny : ∀ p : Fr → Bool, (∀ f, isNeutral f = true → p f = false) →
      m'.stk.any p = m.stk.any p := by
    intro p hpn; rw [hst, hs]; exact any_push (fun f hf => hpn f (hp f hf)) (hpn fr hfr)
  have eR4 := eAny isR4fin (fun f h => (neutral_facts h).2.1)
  have eIni := eAny (fun f => isIni0 f || isCsT f) (fun f h => by
    obtain ⟨-, -, c3, c4, -⟩ := neutral_facts h; simp [c3, c4])
  have eI1 := eAny isIni1 (fun f h => by obtain ⟨-, -, -, -, c5, -⟩ := neutral_facts h; exact c5)
  have eCs := eAny isCs (fun f h => by obtain ⟨-, -, -, -, -, c6, -⟩ := neutral_facts h; exact c6)
  have eMid := eAny isMid (fun f h => by
    obtain ⟨-, -, -, -, -, -, -, c8, -⟩ := neutral_facts h; exact c8)
  have eBChk := eAny isBChk (fun f h => by
    obtain ⟨-, -, -, -, -, -, -, -, c9, -⟩ := neutral_facts h; exact c9)
  have eFind : m'.stk.find? isCore = m.stk.find? isCore := by
    rw [hst, hs]; exact find_push (fun f hf => (neutral_facts (hp f hf)).1) hN.1
  have hhead : ∀ f, m'.stk.head? = some f →
      isCs f = false ∧ isCs2 f = false ∧ ∀ j, f ≠ Fr.vBack j := by
    intro f hf
    rw [hst] at hf
    cases pushed with
    | nil =>
      cases rest with
      | nil => simp at hf
      | cons r rs =>
        simp only [List.nil_append, List.head?_cons, Option.some.injEq] at hf
        subst hf
        exact notTop_facts (hI2 r (by rw [htail]; simp))
    | cons g gs =>
      simp only [List.cons_append, List.head?_cons, Option.some.injEq] at hf
      subst hf
      obtain ⟨-, -, -, -, -, c6, -, -, -, c10, c11, -⟩ := neutral_facts (hp g (by simp))
      exact ⟨c6, c10, c11⟩
  have hrank : rankA N Δ m' = rankA N Δ m := by
    simp only [rankA, iniT, epoch, curW, eR4, eIni, eI1, eCs, eFind, hmap, hab, hsr1, hsr2, hb,
      hk, hc]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hrank, ?_⟩
  · rw [hmap]; exact hI1
  · intro f hf
    rw [hst] at hf
    cases pushed with
    | nil =>
      simp only [List.nil_append] at hf
      exact hI2 f (by rw [htail]; exact List.mem_of_mem_tail hf)
    | cons g gs =>
      simp only [List.cons_append, List.tail_cons, List.mem_append] at hf
      rcases hf with hf | hf
      · exact (neutral_facts (hp f (by simp [hf]))).2.2.2.2.2.2.1
      · exact hI2 f (by rw [htail]; exact hf)
  · apply csOK_of_head; intro f hf; exact (hhead f hf).1
  · intro h
    rw [hb]
    rw [hst, List.any_append, Bool.or_eq_true] at h
    rcases h with h | h
    · exact hB h
    · exact hI4 (by rw [hs]; simp [List.any_cons, h])
  · intro x p hx
    rw [hmap]
    rcases hmem _ hx with h | h
    · exact hscan x p h
    · exact hI5 x p (hrest _ h)
  · intro u l hx
    rw [hmap]
    rcases hmem _ hx with h | h
    · obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, c15⟩ := neutral_facts (hp _ h)
      exact absurd rfl (c15 u l)
    · exact hI6 u l (hrest _ h)
  · intro h
    rw [hmap, hu, hl]
    rw [eMid, eBChk] at h
    exact hI7 h
  · intro j hj
    rw [hk, hb]
    rcases hmem _ hj with h | h
    · obtain ⟨-, -, -, -, -, -, -, -, -, -, -, c12, -⟩ := neutral_facts (hp _ h)
      exact absurd rfl (c12 j)
    · exact hI8 j (hrest _ h)
  · rw [hst, List.countP_append]
    have h0 : pushed.countP isCore = 0 :=
      List.countP_eq_zero.mpr (fun f hf => by simp [(neutral_facts (hp f hf)).1])
    rw [hs, List.countP_cons] at hI9
    simp only [hN.1] at hI9
    simp at hI9
    omega
  · intro ha
    rw [hab] at ha
    have hA := hI10 ha
    rw [hs] at hA
    obtain ⟨A1, A2, A3⟩ := hA
    refine ⟨?_, ?_, ?_⟩
    · intro j hj
      exfalso
      obtain ⟨-, -, -, -, -, -, -, -, -, -, -, c12, -⟩ := hN
      rcases hmem _ hj with h | h
      · obtain ⟨-, -, -, -, -, -, -, -, -, -, -, d12, -⟩ := neutral_facts (hp _ h)
        exact d12 j rfl
      · have := A1 j (List.mem_cons_of_mem _ h)
        simp only [List.head?_cons, Option.some.injEq] at this
        exact c12 j this
    · intro x hx
      exfalso
      obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, c13, -⟩ := hN
      rcases hmem _ hx with h | h
      · obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, d13, -⟩ := neutral_facts (hp _ h)
        exact d13 x rfl
      · have := A2 x (List.mem_cons_of_mem _ h)
        simp only [List.head?_cons, Option.some.injEq] at this
        exact c13 x this
    · intro f hf
      rcases hmem _ hf with h | h
      · obtain ⟨-, -, c3, c4, -, -, -, c8, -⟩ := neutral_facts (hp _ h)
        exact ⟨c8, c4, c3⟩
      · exact A3 f (List.mem_cons_of_mem _ h)
  · intro h
    rw [eR4] at h
    rw [eCs]
    exact hI11 h
  · obtain ⟨J1, J2⟩ := hI12
    rw [hs] at J1 J2
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, c13, c14, -⟩ := hN
    refine ⟨?_, ?_⟩
    · intro h0
      exfalso
      rcases hmem _ h0 with h | h
      · obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, d14, -⟩ := neutral_facts (hp _ h)
        exact d14 rfl
      · have := J1 (List.mem_cons_of_mem _ h)
        simp only [List.cons.injEq] at this
        exact c14 this.1
    · intro x hx
      rcases hmem _ hx with h | h
      · exfalso
        obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, d13, -⟩ := neutral_facts (hp _ h)
        exact d13 x rfl
      · obtain ⟨pre, hpre, hpf⟩ := J2 x (List.mem_cons_of_mem _ h)
        cases pre with
        | nil =>
          simp only [List.nil_append, List.cons.injEq] at hpre
          exact absurd hpre.1 (c13 x)
        | cons g pre' =>
          simp only [List.cons_append, List.cons.injEq] at hpre
          obtain ⟨rfl, hr⟩ := hpre
          refine ⟨pushed ++ pre', by rw [hst, hr, List.append_assoc], ?_⟩
          intro f hf
          rcases List.mem_append.mp hf with h' | h'
          · obtain ⟨d1, -, -, -, d5, -⟩ := neutral_facts (hp _ h')
            exact ⟨d5, d1⟩
          · exact hpf f (by simp [h'])
  · obtain ⟨K1, K2⟩ := hI13
    rw [hs] at K1 K2
    refine ⟨?_, ?_⟩
    · intro x h hx
      rw [hst] at hx ⊢
      rcases List.mem_append.mp hx with hx' | hx'
      · obtain ⟨R1, R2, -⟩ := hpos ⟨_, hx', Or.inr (by simp [isScanF])⟩
        refine ⟨?_, ?_⟩
        · intro f hf
          rcases List.mem_append.mp hf with h' | h'
          · obtain ⟨d1, -, -, -, d5, -⟩ := neutral_facts (hp _ h')
            exact ⟨d1, d5⟩
          · exact ⟨(R1 f h').1, (R1 f h').2.1⟩
        · have h0 : rest.countP isScanF = 0 :=
            List.countP_eq_zero.mpr (fun f hf => by simp [(R1 f hf).2.2])
          rw [List.countP_append]
          omega
      · obtain ⟨Q1, Q2⟩ := K1 x h (List.mem_cons_of_mem _ hx')
        have hp0 : pushed.countP isScanF = 0 := by
          rw [List.countP_eq_zero]
          intro f hf hsf
          obtain ⟨R1, -, -⟩ := hpos ⟨f, hf, Or.inr hsf⟩
          have := (R1 _ hx').2.2
          simp [isScanF] at this
        refine ⟨?_, ?_⟩
        · intro f hf
          rcases List.mem_append.mp hf with h' | h'
          · obtain ⟨d1, -, -, -, d5, -⟩ := neutral_facts (hp _ h')
            exact ⟨d1, d5⟩
          · exact Q1 f (List.mem_cons_of_mem _ h')
        · rw [List.countP_append, hp0]
          rw [List.countP_cons] at Q2
          split_ifs at Q2 <;> omega
    · intro pre post hpp
      rw [hst] at hpp
      rcases List.append_eq_append_iff.mp hpp with ⟨a', -, hra⟩ | ⟨c', hpc, hc'⟩
      · exact K2 (fr :: a') post (by rw [hra]; rfl)
      · cases c' with
        | nil =>
          simp only [List.nil_append] at hc'
          exact K2 [fr] post (by rw [← hc']; rfl)
        | cons c0 c'' =>
          simp only [List.cons_append, List.cons.injEq] at hc'
          obtain ⟨rfl, rfl⟩ := hc'
          obtain ⟨R1, -, R3⟩ := hpos ⟨Fr.mainLoop, by rw [hpc]; simp, Or.inl rfl⟩
          intro f hf
          rcases List.mem_append.mp hf with h' | h'
          · have hfp : f ∈ pushed := by rw [hpc]; simp [h']
            obtain ⟨d1, -, -, -, d5, -⟩ := neutral_facts (hp _ hfp)
            exact ⟨d1, d5, R3 pre c'' hpc f h'⟩
          · exact R1 f h'
  · intro f hf
    obtain ⟨-, h2, h3⟩ := hhead f hf
    exact ⟨h2, h3 0⟩

end MobilityMatters.Survey.BlackHoleSearch.TokensProtocolAgentRankDefs
