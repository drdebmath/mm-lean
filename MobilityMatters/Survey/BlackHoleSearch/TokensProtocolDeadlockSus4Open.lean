module

public import MobilityMatters.Survey.BlackHoleSearch.Shared.Helpers15
public import MobilityMatters.Survey.BlackHoleSearch.Shared.GoodReachable

@[expose] public section

/-!
# Dobrev token protocol: a suspended agent's map is open (hub #3220 split)

Source: Dobrev, Flocchini, Královič, Santoro, *Exploring an unknown dangerous graph using tokens*, TCS 472 (2013), Alg. 1 (p. 32: Suspend is called only when the termination test of line 8 fails) and Alg. 6 (p. 37: Suspend does not change the map). Piece of `dobrev_stuck_home_informed` (TokensProtocolDeadlockHomeInformed.lean, hub #3220).

| source | Lean name | status |
|---|---|---|
| Alg. 1 l. 8 + Alg. 6 (pp. 32, 37): an agent in `sus4` has a nonempty map that fails the termination test | `dobrev_sus4_map_open` | PROVED (every black-hole position `b`, every `Reachable` configuration of `dobrevProtocol`) |
| stack shapes of Suspend (`sus0`–`sus4`, the rescan frames above `sus3`, `home` above `sus0`/`sus3`) over a stack without Suspend frames | `sus4oT`, `sus4oNoT`, `sus4oShp`, `sus4oOpen` | DEFINED (helpers) |
| one frame / one `exec` run keeps the invariant | `sus4o_step1_noT`, `sus4o_step1_shp`, `sus4o_step1`, `sus4o_exec` | PROVED (helpers) |
| the invariant on stored memories on every reachable configuration | `sus4oJ`, `sus4o_pre`, `sus4o_core`, `sus4o_rule`, `sus4o_reachable` | PROVED (helpers) |

Proof: an invariant on decoded memories (`sus4oJ`). Either the stack holds no Suspend frame
`sus0`–`sus4`, or the map is open (`sus4oOpen`: nonempty, termination test false) and the stack
has one of the Suspend shapes over a Suspend-free rest. The only frame outside Suspend that pushes
a Suspend frame is `scan x false false` at the end of the map, and it pushes `[home, sus0]` exactly
when the test fails (the map is nonempty after `ini0`); the frames of Suspend and of its rescan
(`home`, `route`, `scan _ _ true`) never change the map and only move between the listed shapes or
drop to a Suspend-free stack (`grab0`, `sus5`); stack replacements (`r4auto`, `r4fin`, `vBack`,
`grab3`) contain no Suspend frame. Arrival bookkeeping changes neither map nor stack.
-/

namespace MobilityMatters.Survey.BlackHoleSearch.TokensProtocolDeadlock
open MobilityMatters.Assemble.BlackHole
open MobilityMatters.Papers.BlackHoleModel hiding Protocol
open TokenPlaces TokensProtocolImplementation

/-- The Suspend frames `sus0`–`sus4` (Alg. 6, p. 37) tracked by the invariant. -/
def sus4oT : Fr → Bool
  | .sus0 | .sus1 | .sus2 | .sus3 | .sus4 => true
  | _ => false

/-- No tracked Suspend frame (`sus0`–`sus4`, `sus4oT`) occurs anywhere in the stack `s`. -/
def sus4oNoT (s : List Fr) : Prop := ∀ f ∈ s, sus4oT f = false

/-- The map is nonempty and fails the termination test of Alg. 1 l. 8. -/
def sus4oOpen (N Δ : ℕ) (mp : List NodeRec) : Prop :=
  0 < mp.length ∧ ¬ (mp.length + 1 = N ∧ count0 mp ≤ Δ)

/-- The stack shapes of Suspend: one tracked frame (or the rescan above `sus3`) over a stack
without tracked frames. -/
def sus4oShp (s : List Fr) : Prop :=
  ∃ r, sus4oNoT r ∧ (s = .home :: .sus0 :: r ∨ s = .sus0 :: r ∨ s = .sus1 :: r ∨
    s = .sus2 :: r ∨ s = .sus3 :: r ∨ s = .sus4 :: r ∨
    (∃ x, s = .scan x false true :: .sus3 :: r) ∨ (∃ x, s = .scan x true true :: .sus3 :: r) ∨
    (∃ x, s = .home :: .scan x false true :: .sus3 :: r) ∨ s = .home :: .sus3 :: r ∨
    (∃ ps x, s = .route ps :: .scan x true true :: .sus3 :: r))

/-- The stack part of the invariant: either the stack `m.stk` holds no tracked Suspend frame, or
the map is open (`sus4oOpen N Δ m.map`) and the stack has one of the Suspend shapes `sus4oShp`. -/
def sus4oS (N Δ : ℕ) (m : Mem) : Prop :=
  sus4oNoT m.stk ∨ (sus4oOpen N Δ m.map ∧ sus4oShp m.stk)

/-- The invariant on stored memories: the map is nonempty or the memory is still the initial
memory `mem0` (empty map, stack `[ini0]`), and the stack part `sus4oS` holds. -/
def sus4oJ (N Δ : ℕ) (m : Mem) : Prop := (m.map ≠ [] ∨ m = mem0) ∧ sus4oS N Δ m

/-- The memory carried by a frame result (`act`, `ctl` or `fin`). -/
def sus4oRM : Res → Mem
  | .act _ _ _ m' => m'
  | .ctl m' => m'
  | .fin _ m' => m'

/-- The invariant on the memory of a frame result: after any frame (even `ini0` on `mem0`, which
installs the one-node map of H) the map is nonempty, and the stack part `sus4oS` holds. -/
def sus4oR (N Δ : ℕ) (r : Res) : Prop := (sus4oRM r).map ≠ [] ∧ sus4oS N Δ (sus4oRM r)

/-- `resetMap` (used by `r4fin`, R4 p. 35: the map is reset to H) returns the empty map exactly
on the empty map; so `r4fin` keeps a nonempty map nonempty. Used in `sus4o_step1_noT`. -/
theorem sus4o_resetMap_eq_nil (l : List NodeRec) : resetMap l = [] ↔ l = [] := by
  cases l <;> simp [resetMap]

/-- A stack `f :: r` has no tracked Suspend frame iff `f` is not tracked and `r` has none.
Used in `sus4o_step1` to split the top frame from the rest. -/
theorem sus4oNoT_cons {f : Fr} {r : List Fr} : sus4oNoT (f :: r) ↔ sus4oT f = false ∧ sus4oNoT r := by
  simp [sus4oNoT]

/-- A frame `fr` other than a tracked one (`hf`), over a stack without tracked frames (`hr`), with
a nonempty map or `fr = ini0` (`hM`, the first frame from `mem0`): the result satisfies `sus4oR`.
The map stays nonempty (`ini0` installs the node H; `addNode`, `addQuasi`, `setPort` and `resetMap`
keep it nonempty); the only frame that pushes a tracked frame is `scan x false false` at the end of
the map, which pushes `[home, sus0]` only when the termination test of Alg. 1 l. 8 (p. 32) fails, so
the map is open and the stack has the shape `home :: sus0 :: r`. Every other result stack is
tracked-frame free. -/
theorem sus4o_step1_noT (N Δ : ℕ) (v : NView) (m : Mem) (fr : Fr) (hf : sus4oT fr = false)
    (hM : m.map ≠ [] ∨ fr = .ini0) (hr : sus4oNoT m.stk) : sus4oR N Δ (step1 N Δ v m fr) := by
  rcases hM with hne | rfl
  · cases fr <;> simp only [sus4oT] at hf <;> simp only [step1] <;> (repeat' split) <;>
      simp_all [sus4oR, sus4oRM, sus4oS, sus4oNoT, sus4oT, push, addNode, addQuasi, setPort,
        sus4o_resetMap_eq_nil]
    all_goals (rename_i htest; exact ⟨⟨List.length_pos_iff.mpr hne,
      fun h => by have := htest h.1; omega⟩, m.stk, hr, Or.inl rfl⟩)
  · simp only [step1]
    (repeat' split) <;> simp_all [sus4oR, sus4oRM, sus4oS, sus4oNoT, sus4oT, push]

/-- A tracked frame (or a frame of the rescan above `sus3`: `home`, `route`, `scan _ _ true`), when
the map is open (`ho`) and `fr :: m.stk` has a Suspend shape (`hs`): the frames of Alg. 6 (p. 37) do
not change the map, so it stays open, and the result stack is again a Suspend shape or tracked-frame
free (`grab0` or `sus5` pushed over the rest `r`). -/
theorem sus4o_step1_shp (N Δ : ℕ) (v : NView) (m : Mem) (fr : Fr) (ho : sus4oOpen N Δ m.map)
    (hs : sus4oShp (fr :: m.stk)) : sus4oR N Δ (step1 N Δ v m fr) := by
  have hne : m.map ≠ [] := List.length_pos_iff.mp ho.1
  obtain ⟨r, hr, h⟩ := hs
  rcases h with he | he | he | he | he | he | ⟨x, he⟩ | ⟨x, he⟩ | ⟨x, he⟩ | he | ⟨ps, x, he⟩ <;>
    injection he with h1 h2 <;> subst h1 <;> simp only [step1] <;> (repeat' split) <;>
    simp_all [sus4oR, sus4oRM, sus4oS, sus4oShp, sus4oNoT, sus4oT, push]

/-- One frame keeps the invariant: from `sus4oS` on the stack `fr :: m.stk` (with a nonempty map or
`fr = ini0`) the result of `step1` satisfies `sus4oR`; the two cases are `sus4o_step1_noT` and
`sus4o_step1_shp`. -/
theorem sus4o_step1 (N Δ : ℕ) (v : NView) (m : Mem) (fr : Fr) (hM : m.map ≠ [] ∨ fr = .ini0)
    (h : sus4oNoT (fr :: m.stk) ∨ (sus4oOpen N Δ m.map ∧ sus4oShp (fr :: m.stk))) :
    sus4oR N Δ (step1 N Δ v m fr) := by
  rcases h with h | ⟨ho, hs⟩
  · rw [sus4oNoT_cons] at h
    exact sus4o_step1_noT N Δ v m fr h.1 hM h.2
  · exact sus4o_step1_shp N Δ v m fr ho hs

/-- The invariant on the result of `exec`: its memory satisfies `sus4oJ`, and a result requesting a
move `.go p` carries a nonempty map (so the memory stored by `coreRule`, with `pending := some p`,
is not `mem0` and still satisfies `sus4oJ`). -/
def sus4oE (N Δ : ℕ) (r : Res) : Prop :=
  sus4oJ N Δ (sus4oRM r) ∧ ∀ o p wf m', r = .act o (.go p) wf m' → m'.map ≠ []

/-- The control frames of one computational step keep the invariant: for every fuel `f` and every
memory `m` with `sus4oJ`, `exec N Δ v f m` satisfies `sus4oE`. Out of fuel or on an empty stack the
memory is returned unchanged; otherwise by `sus4o_step1` and induction on the fuel. -/
theorem sus4o_exec (N Δ : ℕ) (v : NView) :
    ∀ (f : ℕ) (m : Mem), sus4oJ N Δ m → sus4oE N Δ (exec N Δ v f m)
  | 0, m, hm => by
    simp only [exec]
    exact ⟨hm, fun _ _ _ _ h => by simp at h⟩
  | f + 1, m, hm => by
    simp only [exec]
    rcases hs : m.stk with _ | ⟨fr, rest⟩
    · exact ⟨hm, fun _ _ _ _ h => by simp at h⟩
    · have hM : m.map ≠ [] ∨ fr = .ini0 := by
        rcases hm.1 with h | h
        · exact Or.inl h
        · subst h
          simp [mem0] at hs
          exact Or.inr hs.1.symm
      have hS : sus4oNoT (fr :: rest) ∨ (sus4oOpen N Δ m.map ∧ sus4oShp (fr :: rest)) :=
        hs ▸ hm.2
      have key := sus4o_step1 N Δ v { m with stk := rest } fr hM hS
      dsimp only
      rcases h1 : step1 N Δ v { m with stk := rest } fr with ⟨o, a, wf, m'⟩ | m' | ⟨g, m'⟩
      · rw [h1] at key
        refine ⟨⟨Or.inl key.1, key.2⟩, fun _ _ _ m'' h => ?_⟩
        injection h with _ _ _ h4
        subst h4; exact key.1
      · rw [h1] at key; exact sus4o_exec N Δ v f m' ⟨Or.inl key.1, key.2⟩
      · rw [h1] at key; exact ⟨⟨Or.inl key.1, key.2⟩, fun _ _ _ _ h => by simp at h⟩


/-- Arrival bookkeeping and the automatic R4 trigger (p. 35) keep the invariant: `arrive` changes
neither map nor stack, and `r4auto` replaces the stack by `[r4go _, r4fin]`, which has no tracked
frame; `mem0` is fixed by both. -/
theorem sus4o_pre (N Δ : ℕ) (u : NView) (m : Mem) (hJ : sus4oJ N Δ m) :
    sus4oJ N Δ (r4auto u (arrive u m)) := by
  rcases hJ.1 with hne | h0
  · have hA : sus4oJ N Δ (arrive u m) := by
      refine ⟨Or.inl (by rw [arrive_map]; exact hne), ?_⟩
      unfold sus4oS; rw [arrive_map, arrive_stk]; exact hJ.2
    unfold r4auto
    split
    · refine ⟨Or.inl (by simpa [arrive_map] using hne), Or.inl ?_⟩
      simp [sus4oNoT, sus4oT]
    · exact hA
  · subst h0
    have ha : arrive u mem0 = mem0 := by simp [arrive, mem0]
    have hr : r4auto u mem0 = mem0 := by simp [r4auto, mem0]
    rw [ha, hr]; exact hJ

/-- The core rule keeps the invariant on the decoded state: if every memory decoded from `s`
satisfies `sus4oJ`, so does every memory decoded from the new state `(coreRule N Δ s u).state`
(through `sus4o_pre` and `sus4o_exec` with fuel 256; a move stores the memory with
`pending := some p`, whose map is nonempty by `sus4oE`). An undecodable `s` decodes to nothing. -/
theorem sus4o_core (N Δ s : ℕ) (u : NView)
    (hs : ∀ m, Encodable.decode (α := Mem) s = some m → sus4oJ N Δ m) :
    ∀ m, Encodable.decode (α := Mem) (coreRule N Δ s u).state = some m → sus4oJ N Δ m := by
  intro m hm
  unfold coreRule at hm
  rcases hd : Encodable.decode (α := Mem) s with _ | m0
  · rw [hd] at hm
    simp only at hm
    rw [hd] at hm
    simp at hm
  · rw [hd] at hm
    simp only at hm
    have hE := sus4o_exec N Δ u 256 _ (sus4o_pre N Δ u m0 (hs m0 hd))
    generalize r4auto u (arrive u m0) = m1 at hE hm
    rcases hx : exec N Δ u 256 m1 with ⟨o, a, wf, m'⟩ | m' | ⟨g, m'⟩
    · rw [hx] at hm hE
      cases a with
      | wait =>
        simp only [Encodable.encodek, Option.some.injEq] at hm
        subst hm; exact hE.1
      | go p =>
        by_cases hp : p < u.degree
        · simp only [hp, ite_true, Encodable.encodek, Option.some.injEq] at hm
          subst hm
          exact ⟨Or.inl (hE.2 o p wf m' rfl), hE.1.2⟩
        · simp only [hp, ite_false, Encodable.encodek, Option.some.injEq] at hm
          subst hm; exact hE.1
    · rw [hx] at hm hE
      simp only [Encodable.encodek, Option.some.injEq] at hm
      subst hm; exact hE.1
    · rw [hx] at hm hE
      simp only [Encodable.encodek, Option.some.injEq] at hm
      subst hm; exact hE.1

/-- The protocol rule keeps the invariant on decoded states: if every memory decoded from `s`
satisfies `sus4oJ w.n (delta w)`, so does every memory decoded from the new state of
`(dobrevProtocol w).rule s v`. The guard either passes the core reply (`sus4o_core` on
`forget v`) or holds the state `s` unchanged (`holdReply`). -/
theorem sus4o_rule (w : GraphInst) (s : ℕ) (v : LocalView w.D)
    (hs : ∀ m, Encodable.decode (α := Mem) s = some m → sus4oJ w.n (delta w) m) :
    ∀ m, Encodable.decode (α := Mem) ((dobrevProtocol w).rule s v).state = some m →
      sus4oJ w.n (delta w) m := by
  change ∀ m, Encodable.decode (α := Mem) (genRule w.n (delta w) w.D s v).state = some m →
    sus4oJ w.n (delta w) m
  unfold genRule TokensProtocolImplementation.guard
  split
  · exact sus4o_core w.n (delta w) s (forget v) hs
  · exact hs

/-- On every configuration reachable from the initial one (any team size `k`, any black-hole
position `b`), the memory decoded from each agent's state satisfies `sus4oJ w.n (delta w)`.
Induction on `Reachable`: initially every state is the code of `mem0`; a delay changes nothing;
a node or arrival step updates only agent `i`'s state, by the rule (`sus4o_rule`); arrival and
death (`delivered`) keep the states. -/
theorem sus4o_reachable (w : GraphInst) {k : ℕ} (b : Fin w.n) {c : Configuration w k}
    (h : Reachable b (dobrevProtocol w) c) :
    ∀ i m, Encodable.decode (α := Mem) (c.agents.state i) = some m → sus4oJ w.n (delta w) m := by
  exact Shared.GoodReachable.reachable_inv_of_rule w (sus4oJ w.n (delta w))
    ⟨Or.inr rfl, Or.inl (by simp [sus4oNoT, sus4oT, mem0])⟩
    (fun s v hs => sus4o_rule w s v hs) b h

/-- (Alg. 1 l. 8, Alg. 6, pp. 32, 37.) On every reachable configuration, an agent whose decoded memory has top
frame `sus4` has a nonempty local map that fails the termination test (`N - 1` nodes and at most `Δ` unexplored ports). -/
theorem dobrev_sus4_map_open (w : GraphInst) (b : Fin w.n)
    {c : Configuration w (delta w + 1)} (h : Reachable b (dobrevProtocol w) c)
    {a : Fin (delta w + 1)} {m : Mem}
    (hdec : Encodable.decode (α := Mem) (c.agents.state a) = some m)
    (hhead : m.stk.head? = some Fr.sus4) :
    0 < m.map.length ∧ ¬ (m.map.length + 1 = w.n ∧ count0 m.map ≤ delta w) := by
  obtain ⟨r, hr⟩ : ∃ r, m.stk = .sus4 :: r := by
    cases hs : m.stk with
    | nil => simp [hs] at hhead
    | cons f r =>
      rw [hs] at hhead
      simp only [List.head?_cons, Option.some.injEq] at hhead
      subst hhead
      exact ⟨r, rfl⟩
  rcases (sus4o_reachable w b h a m hdec).2 with hN | ⟨ho, _⟩
  · exact absurd (hN _ (by rw [hr]; exact List.mem_cons_self)) (by simp [sus4oT])
  · exact ho

end MobilityMatters.Survey.BlackHoleSearch.TokensProtocolDeadlock
