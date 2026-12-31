module

public import MobilityMatters.Survey.BlackHoleSearch.TokensProtocolImplementation

@[expose] public section

/-!
# Local-map shape invariant: every map node has ports.length = deg ≤ Δ

Source: Dobrev, Flocchini, Královič and Santoro, TCS 472 (2013) 28–45.
Piece of hub #3191 (Lemma 6, p. 40, bounded-map prefix removal budget).

| Source | Lean name | Status |
|---|---|---|
| p. 31/33 local map (Alg. 2 l. 1, Alg. 3 l. 23 addNode, R4 reset) | `dobrev_map_shape` | PROVED |

Proof: the memory invariant `Good` (map shape and the Explore register `ex.dv ≤ Δ`) holds for
`mem0`, is kept by every frame of `step1` (only `ini0`, `exStart`, `addNode`, `addQuasi` and
`resetMap` touch it), by `exec`, `arrive`, `r4auto`, `coreRule` and the guard (which keeps the
state), on views of degree `≤ delta w` (`Finset.le_sup`). It is lifted to every state of an
execution by induction over `Step`; no Scheduler hypothesis is used. An undecodable state
satisfies `SGood` vacuously, so `dobrev_states_coded` is not needed.
-/

namespace MobilityMatters.Survey.BlackHoleSearch.TokensProtocolMapShape
open MobilityMatters.Assemble.BlackHole
open MobilityMatters.Papers.BlackHoleModel hiding Protocol
open TokenPlaces TokensProtocolImplementation
open scoped Classical

/-- Shape of a local map: every node has `ports.length = deg ≤ B`. -/
def MapOK (B : ℕ) (mp : List NodeRec) : Prop := ∀ nd ∈ mp, nd.ports.length = nd.deg ∧ nd.deg ≤ B

/-- The invariant on memories: map shape and the Explore register `dv ≤ B`. -/
def Good (B : ℕ) (m : Mem) : Prop := MapOK B m.map ∧ m.ex.dv ≤ B

/-- The invariant on states: every decoding is a good memory. -/
def SGood (B : ℕ) (s : ℕ) : Prop := ∀ m, Encodable.decode (α := Mem) s = some m → Good B m

/-- The memory carried by a frame result `Res` (`step1`, `exec`): the memory after an atomic
step (`act`), after a control frame (`ctl`) or at termination (`fin`). It lets `Good` be stated
for every result of the interpreter, whatever its kind. -/
def resMem : Res → Mem
  | .act _ _ _ m => m
  | .ctl m => m
  | .fin _ m => m

/-- Lookup in a map of good shape: `nodeAt mp x` has `ports.length = deg ≤ B`, for every `x`.
A node in the map is covered by `MapOK B mp`; an index beyond the map gives the `default`
record (`deg = 0`, no ports), which trivially has the shape. -/
theorem nodeAt_ok {B : ℕ} {mp : List NodeRec} (h : MapOK B mp) (x : ℕ) :
    (nodeAt mp x).ports.length = (nodeAt mp x).deg ∧ (nodeAt mp x).deg ≤ B := by
  unfold nodeAt
  rw [List.getD_eq_getElem?_getD]
  cases hx : mp[x]? with
  | none => exact ⟨rfl, Nat.zero_le _⟩
  | some nd => exact h nd (List.mem_of_getElem? hx)

/-- Writing one port entry (`setPort`, used by `addNode` and `addQuasi`, Alg. 3 l. 18–23, p. 34)
keeps the map shape: `List.set` changes neither the number of ports nor the degree of the node,
and the other nodes are unchanged. -/
theorem setPort_ok {B : ℕ} {mp : List NodeRec} (h : MapOK B mp) (x p : ℕ) (val : ℕ × ℕ × ℕ) :
    MapOK B (setPort mp x p val) := by
  intro nd hnd
  rcases List.mem_or_eq_of_mem_set hnd with h1 | h1
  · exact h nd h1
  · subst h1
    have := nodeAt_ok h x
    exact ⟨by simp only [List.length_set]; exact this.1, this.2⟩

/-- Alg. 3 l. 23 (p. 34), `addNode`: adding the new node `v` keeps `Good B`. The edge entry at
`u` is a `setPort`; the new record has `ex.dv` ports and degree `ex.dv ≤ B` (the Explore
register bound of `Good`). -/
theorem addNode_good {B : ℕ} {m : Mem} (h : Good B m) : Good B (addNode m) := by
  refine ⟨?_, h.2⟩
  intro nd hnd
  simp only [addNode, List.mem_append, List.mem_singleton] at hnd
  rcases hnd with h1 | h1
  · exact setPort_ok h.1 _ _ _ nd h1
  · subst h1
    exact ⟨by simp, h.2⟩

/-- Alg. 3 l. 18–21 (p. 34), `addQuasi`: recording the quasi-safe edge (two `setPort`s, at `u`
and at `w`) keeps `Good B`; the Explore registers are unchanged. -/
theorem addQuasi_good {B : ℕ} {m : Mem} (h : Good B m) : Good B (addQuasi m) :=
  ⟨setPort_ok (setPort_ok h.1 _ _ _) _ _ _, h.2⟩

/-- R4 (p. 35), `resetMap`: resetting the map to its homebase record (all ports untagged,
`deg` kept) keeps `MapOK B`; the degree bound comes from the old record of H. -/
theorem resetMap_ok {B : ℕ} {mp : List NodeRec} (h : MapOK B mp) : MapOK B (resetMap mp) := by
  cases mp with
  | nil => intro nd hnd; simp [resetMap] at hnd
  | cons a t =>
    intro nd hnd
    simp only [resetMap, List.mem_singleton] at hnd
    subst hnd
    exact ⟨by simp, (h a List.mem_cons_self).2⟩

/-- Alg. 2 l. 1 (p. 33), `ini0`: the one-node map `[H]` built from the view's degree `d` has
good shape when `d ≤ B`. -/
theorem ini_ok {B d : ℕ} (hd : d ≤ B) :
    MapOK B [⟨d, List.replicate d (0, 0, 0), (0, 0, 0)⟩] := by
  intro nd hnd
  simp only [List.mem_singleton] at hnd
  subst hnd
  exact ⟨by simp, hd⟩

/-- One control frame keeps the invariant: if the view has degree `≤ B` and `Good B m`, the
memory of `step1 N Δ v m fr` is good, for every frame `fr`. Only `ini0` (map of H, `ini_ok`),
`exStart` (`ex.dv := v.degree ≤ B`), `exCand` (`addNode`), `exAfter` (`addQuasi`) and `r4fin`
(`resetMap`) touch the map or `ex.dv`; every other frame keeps them. -/
theorem step1_good (N Δ B : ℕ) (v : NView) (hv : v.degree ≤ B) (m : Mem) (h : Good B m)
    (fr : Fr) : Good B (resMem (step1 N Δ v m fr)) := by
  cases fr <;> simp only [step1] <;> (repeat' split) <;> (try exact h)
  all_goals first
    | exact addNode_good h
    | exact addQuasi_good h
    | exact ⟨resetMap_ok h.1, h.2⟩
    | exact ⟨h.1, hv⟩
    | exact ⟨ini_ok hv, h.2⟩

/-- `exec` (at most `f` control frames) keeps the invariant on a view of degree `≤ B`: induction
on the fuel `f`, using `step1_good` at each frame; the fuel-out and empty-stack branches
return the memory unchanged. -/
theorem exec_good (N Δ B : ℕ) (v : NView) (hv : v.degree ≤ B) :
    ∀ (f : ℕ) (m : Mem), Good B m → Good B (resMem (exec N Δ v f m)) := by
  intro f
  induction f with
  | zero => intro m h; exact h
  | succ f ih =>
    intro m h
    unfold exec
    cases hs : m.stk with
    | nil => exact h
    | cons fr rest =>
      have h1 := step1_good N Δ B v hv { m with stk := rest } h fr
      simp only
      split
      · rename_i m' hm'
        rw [hm'] at h1
        exact ih m' h1
      · assumption

/-- Arrival bookkeeping (`arrive`) changes only `pending` and `trace`, so it keeps `Good B`. -/
theorem arrive_good {B : ℕ} (v : NView) {m : Mem} (h : Good B m) : Good B (arrive v m) := by
  unfold arrive
  split
  · exact h
  · split
    · exact h
    · exact h

/-- The automatic R4 trigger (`r4auto`, p. 35) changes only the control stack, so it keeps
`Good B`. -/
theorem r4auto_good {B : ℕ} (v : NView) {m : Mem} (h : Good B m) : Good B (r4auto v m) := by
  unfold r4auto
  split
  · exact h
  · exact h

/-- The code of a good memory is a good state: `Encodable.encodek` decodes it to that memory. -/
theorem sgood_encode {B : ℕ} {m : Mem} (h : Good B m) : SGood B (Encodable.encode m) := by
  intro m' hm'
  rw [Encodable.encodek] at hm'
  cases hm'
  exact h

/-- One computational step of the core rule (p. 31) keeps `SGood B` on a view of degree `≤ B`:
an undecodable state is returned unchanged; otherwise the decoded memory passes through
`arrive`, `r4auto` and `exec … 256`, each good-preserving, and the new state is the code of the
resulting memory (with `pending` set on a move, which does not touch the map). -/
theorem coreRule_sgood (N Δ B s : ℕ) (u : NView) (hu : u.degree ≤ B) (hs : SGood B s) :
    SGood B (coreRule N Δ s u).state := by
  unfold coreRule
  split
  · exact hs
  · rename_i m0 hm0
    have hg := exec_good N Δ B u hu 256 _ (r4auto_good u (arrive_good u (hs m0 hm0)))
    split
    · rename_i o a wf m' hx
      rw [hx] at hg
      split
      · exact sgood_encode hg
      · split
        · exact sgood_encode (m := { m' with pending := some _ }) hg
        · exact sgood_encode hg
    · rename_i g m' hx
      rw [hx] at hg
      exact sgood_encode hg
    · rename_i m' hx
      rw [hx] at hg
      exact sgood_encode hg

/-- The rule of `dobrevProtocol w` keeps `SGood (delta w)` on views of degree `≤ delta w`: the
guard either passes the core reply (`coreRule_sgood`) or keeps the old state. -/
theorem rule_sgood (w : GraphInst) (s : ℕ) (v : LocalView w.D) (hv : v.degree ≤ delta w)
    (hs : SGood (delta w) s) : SGood (delta w) ((dobrevProtocol w).rule s v).state := by
  change SGood (delta w) (genRule w.n (delta w) w.D s v).state
  unfold genRule TokensProtocolImplementation.guard
  split
  · exact coreRule_sgood w.n (delta w) (delta w) s (forget v) hv hs
  · exact hs

/-- Every native local view has degree at most `delta w`, the maximum degree of the graph
(`Finset.le_sup`). This supplies the degree hypothesis of `rule_sgood`. -/
theorem localView_le_delta {w : GraphInst} {k : ℕ} (c : Configuration w k) (i : Fin k) :
    (localView c i).degree ≤ delta w :=
  Finset.le_sup (f := w.G.degree) (Finset.mem_univ _)

/-- On every configuration of an execution of `dobrevProtocol w` with `delta w + 1` agents, every
agent's state is `SGood (delta w)`. Induction over the time `t` and the `Step` cases: the
initial state is the code of `mem0` (empty map); a node or arrival step applies `rule_sgood` to
the selected agent; delays and deaths keep all states (`delivered_state`). No `Scheduler`
hypothesis is used. -/
theorem states_sgood (w : GraphInst) (b : Fin w.n)
    (e : Execution w (delta w + 1) b (dobrevProtocol w)) :
    ∀ t i, SGood (delta w) ((e.config t).agents.state i) := by
  intro t
  induction t with
  | zero =>
    intro i
    rw [e.starts]
    exact sgood_encode (m := mem0) ⟨by intro nd hnd; simp [mem0] at hnd, Nat.zero_le _⟩
  | succ t ih =>
    have hs := e.next t
    generalize e.config (t + 1) = d at hs ⊢
    generalize e.config t = c at ih hs
    generalize e.selected t = i0 at hs
    generalize e.death t = dt at hs
    cases hs with
    | delay => exact ih
    | node _ r en hc ht =>
      intro j
      rw [compute_state]
      by_cases hj : j = i0
      · subst hj; rw [Function.update_self]
        exact rule_sgood w _ _ (localView_le_delta _ _) (ih _)
      · rw [Function.update_of_ne hj]; exact ih j
    | arrival _ p tail transit fifo safe r hc ht =>
      intro j
      rw [compute_state]
      by_cases hj : j = i0
      · subst hj; rw [Function.update_self]
        exact rule_sgood w _ _ (localView_le_delta _ _) (by rw [delivered_state]; exact ih _)
      · rw [Function.update_of_ne hj, delivered_state]; exact ih j
    | death _ p tail transit fifo black =>
      intro j
      show SGood (delta w) ((delivered c b _ p).agents.state j)
      rw [delivered_state]; exact ih j

/-- **Local-map shape** (p. 31/33 local map: Alg. 2 l. 1, Alg. 3 l. 23, R4 reset). On every
configuration of an execution of `dobrevProtocol w` with `delta w + 1` agents, if agent `i`'s
state decodes to the memory `m`, every node record of `m.map` has `ports.length = deg ≤ delta w`.
Used by the bounded-map prefix removal budget of Lemma 6 (p. 40, hub #3191). -/
theorem dobrev_map_shape (w : GraphInst) (b : Fin w.n)
    (e : Execution w (delta w + 1) b (dobrevProtocol w)) (t : ℕ) (i : Fin (delta w + 1)) (m : Mem)
    (hm : Encodable.decode (α := Mem) ((e.config t).agents.state i) = some m) :
    ∀ nd ∈ m.map, nd.ports.length = nd.deg ∧ nd.deg ≤ delta w := by
  exact (states_sgood w b e t i m hm).1

end MobilityMatters.Survey.BlackHoleSearch.TokensProtocolMapShape
