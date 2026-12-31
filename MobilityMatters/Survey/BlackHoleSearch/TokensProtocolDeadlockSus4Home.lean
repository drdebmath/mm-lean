module

public import MobilityMatters.Survey.BlackHoleSearch.Shared.Helpers15
public import MobilityMatters.Survey.BlackHoleSearch.TokensProtocolTraceSound
public import MobilityMatters.Survey.BlackHoleSearch.Shared.GoodReachable

@[expose] public section

/-!
# Dobrev token protocol: an agent stopped in `sus4` stands in H (hub #3218 split)

Source: Dobrev, Flocchini, Královič, Santoro, *Exploring an unknown dangerous graph using tokens*,
TCS 472 (2013), Alg. 6 Suspend lines 6-11 (p. 37: line 6 traverses the local map, lines 7-8 go to
Grab-Token on progress, line 10 waits at H until H is empty or the token on link #1 disappears) and Alg. 1 (p. 32: the traversal returns to H). Piece of `dobrev_stuck_home_owner`
(TokensProtocolDeadlockHomeOwner.lean, hub #3218).

| source | Lean name | status |
|---|---|---|
| p. 37 Alg. 6: the wait of Suspend after the rescan is in H | `dobrev_sus4_at_home` | PROVED |
| stack shapes around `sus3`/`sus4`: `sus4` only on top and then the trace is empty; `sus3` only under the rescan frames (`scan _ _ true`, `route`, `home`) | `sus4SOk`, `sus4_step1_nos`, `sus4_step1_ok`, `sus4_exec_ok` | PROVED (helpers) |
| the shape invariant on stored memories (any trace while a move is pending) on every reachable configuration | `sus4J`, `sus4_pre_ok`, `sus4_core_J`, `sus4_rule_J`, `sus4_inv_reachable` | PROVED (helpers) |

Proof: `sus4` is pushed only by `sus3` and by itself; `sus3` is pushed (under `scan 0 false true`)
only by `sus2`, and becomes the top only after the rescan has popped through `home` (trace
empty) or through `scan x false true` with `x ≥` map length, which needs an empty trace too
(the map is nonempty after `ini0`, so the first rescan frame `scan 0 false true` does not pop).
No move leaves `sus3`/`sus4` on top, so a stored `sus4` memory has no pending move; with
`TokensProtocolTraceSound.dobrev_trace_sound` the empty trace reads back to `w.h`.
-/

namespace MobilityMatters.Survey.BlackHoleSearch.TokensProtocolDeadlock
open MobilityMatters.Assemble.BlackHole
open MobilityMatters.Papers.BlackHoleModel hiding Protocol
open TokenPlaces TokensProtocolImplementation

/-- No `sus3` and no `sus4` frame in the stack `s`. Holds for the stack of every frame other than
the Suspend rescan of Alg. 6 l. 6-10 (p. 37); `sus2` is the only frame that pushes `sus3`
(`step1` on `.sus2` pushes `[.scan 0 false true, .sus3]` when H holds a token and the flag is
clear). -/
def sus4NoS (s : List Fr) : Prop := Fr.sus3 ∉ s ∧ Fr.sus4 ∉ s

/-- The admissible stack shapes around `sus3`/`sus4`, for trace `tr` and map length `L` (the
length of the agent's map). The eight disjuncts, in order, each with a rest `r` free of
`sus3`/`sus4` (`sus4NoS r`):
1. no `sus3`/`sus4` at all (`sus4NoS s`);
2. `sus4` on top (the wait of Alg. 6 l. 10, p. 37) and an empty trace (so the agent is in H,
   `dobrev_sus4_at_home`);
3. `sus3` on top (the progress test of Alg. 6 l. 7) and an empty trace;
4. the rescan frame `scan x false true` over `sus3`, with an empty trace or `x < L` (then the
   frame does not pop, since it pops only when `L ≤ x`);
5. `scan x true true` (port search at map node `x`) over `sus3`, any trace;
6. `home` over `scan x false true` over `sus3`, any trace;
7. `home` over `sus3` (pushed when the rescan found progress), any trace;
8. `route ps` (the walk to map node `x`) over `scan x true true` over `sus3`, any trace.
These are exactly the shapes the frames `sus2`, `scan _ _ true`, `home`, `route`, `sus3` and `sus4`
of `step1` produce from each other (`sus4_step1_ok`). -/
def sus4SOk (tr : List (ℕ × ℕ)) (L : ℕ) (s : List Fr) : Prop :=
  sus4NoS s ∨
  (∃ r, s = .sus4 :: r ∧ tr = [] ∧ sus4NoS r) ∨
  (∃ r, s = .sus3 :: r ∧ tr = [] ∧ sus4NoS r) ∨
  (∃ x r, s = .scan x false true :: .sus3 :: r ∧ (tr = [] ∨ x < L) ∧ sus4NoS r) ∨
  (∃ x r, s = .scan x true true :: .sus3 :: r ∧ sus4NoS r) ∨
  (∃ x r, s = .home :: .scan x false true :: .sus3 :: r ∧ sus4NoS r) ∨
  (∃ r, s = .home :: .sus3 :: r ∧ sus4NoS r) ∨
  (∃ ps x r, s = .route ps :: .scan x true true :: .sus3 :: r ∧ sus4NoS r)

/-- Disjunct 1 of `sus4SOk`: a stack without `sus3`/`sus4` is admissible for any trace `tr` and
map length `L`. -/
theorem sus4SOk_nos {tr : List (ℕ × ℕ)} {L : ℕ} {s : List Fr} (h : sus4NoS s) :
    sus4SOk tr L s := Or.inl h

/-- Disjunct 2 of `sus4SOk`: `sus4` over a rest `r` without `sus3`/`sus4` is admissible when the
trace is empty (`ht : tr = []`). -/
theorem sus4SOk_sus4 {tr : List (ℕ × ℕ)} {L : ℕ} {r : List Fr} (hr : sus4NoS r) (ht : tr = []) :
    sus4SOk tr L (.sus4 :: r) := Or.inr (Or.inl ⟨r, rfl, ht, hr⟩)

/-- Disjunct 3 of `sus4SOk`: `sus3` over a rest `r` without `sus3`/`sus4` is admissible when the
trace is empty (`ht : tr = []`). -/
theorem sus4SOk_sus3 {tr : List (ℕ × ℕ)} {L : ℕ} {r : List Fr} (hr : sus4NoS r) (ht : tr = []) :
    sus4SOk tr L (.sus3 :: r) := Or.inr (Or.inr (Or.inl ⟨r, rfl, ht, hr⟩))

/-- Disjunct 4 of `sus4SOk`: the rescan frame `scan x false true` over `sus3 :: r` is admissible
when the trace is empty or `x < L` (`ht`). -/
theorem sus4SOk_scanF {tr : List (ℕ × ℕ)} {L x : ℕ} {r : List Fr} (hr : sus4NoS r)
    (ht : tr = [] ∨ x < L) : sus4SOk tr L (.scan x false true :: .sus3 :: r) :=
  Or.inr (Or.inr (Or.inr (Or.inl ⟨x, r, rfl, ht, hr⟩)))

/-- Disjunct 5 of `sus4SOk`: `scan x true true` over `sus3 :: r` is admissible for any trace. -/
theorem sus4SOk_scanT {tr : List (ℕ × ℕ)} {L x : ℕ} {r : List Fr} (hr : sus4NoS r) :
    sus4SOk tr L (.scan x true true :: .sus3 :: r) :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨x, r, rfl, hr⟩))))

/-- Disjunct 6 of `sus4SOk`: `home` over `scan x false true` over `sus3 :: r` is admissible for any
trace. -/
theorem sus4SOk_homeF {tr : List (ℕ × ℕ)} {L x : ℕ} {r : List Fr} (hr : sus4NoS r) :
    sus4SOk tr L (.home :: .scan x false true :: .sus3 :: r) :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨x, r, rfl, hr⟩)))))

/-- Disjunct 7 of `sus4SOk`: `home` over `sus3 :: r` is admissible for any trace. -/
theorem sus4SOk_homeS {tr : List (ℕ × ℕ)} {L : ℕ} {r : List Fr} (hr : sus4NoS r) :
    sus4SOk tr L (.home :: .sus3 :: r) :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨r, rfl, hr⟩))))))

/-- Disjunct 8 of `sus4SOk`: `route ps` over `scan x true true` over `sus3 :: r` is admissible for
any trace. -/
theorem sus4SOk_route {tr : List (ℕ × ℕ)} {L x : ℕ} {ps : List ℕ} {r : List Fr}
    (hr : sus4NoS r) : sus4SOk tr L (.route ps :: .scan x true true :: .sus3 :: r) :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨ps, x, r, rfl, hr⟩))))))

/-- With `sus4` on top, the trace is empty: of the eight disjuncts of `sus4SOk` only disjunct 2
allows `sus4` as top frame (disjunct 1 excludes `sus4` from the stack). Used by
`dobrev_sus4_at_home`, once with the stored trace and once with an arbitrary trace. -/
theorem sus4SOk_head {tr : List (ℕ × ℕ)} {L : ℕ} {r : List Fr} (h : sus4SOk tr L (.sus4 :: r)) :
    tr = [] := by
  rcases h with hN | ⟨r', he, ht, hr⟩ | ⟨r', he, _⟩ | ⟨x, r', he, _⟩ | ⟨x, r', he, _⟩ |
    ⟨x, r', he, _⟩ | ⟨r', he, _⟩ | ⟨ps, x, r', he, _⟩
  · exact absurd (by simp) hN.2
  · exact ht
  all_goals simp at he

/-- Working memory inside one computational step, after `arrive` has recorded the pending move:
the map is nonempty or the memory is the initial `mem0`, and the stack has an admissible shape for
the memory's own trace and map length. Input of `sus4_exec_ok`, given by `sus4_pre_ok`. -/
def sus4Good (m : Mem) : Prop :=
  (m.map ≠ [] ∨ m = mem0) ∧ sus4SOk m.trace m.map.length m.stk

/-- The invariant of a stored memory (the decoded agent state between steps): the map is nonempty
or the memory is `mem0`; with no pending move the stack is admissible for the stored trace; with a
pending move the stack is admissible for every trace, because `arrive` will still change the trace
(pushing or cancelling a step). Holds on every reachable configuration (`sus4_inv_reachable`). -/
def sus4J (m : Mem) : Prop :=
  (m.map ≠ [] ∨ m = mem0) ∧ (m.pending = none → sus4SOk m.trace m.map.length m.stk) ∧
    (m.pending ≠ none → ∀ tr, sus4SOk tr m.map.length m.stk)

/-- A result of `step1` (action, control or termination) whose memory has a nonempty map and a
stack without `sus3`/`sus4`. Conclusion of `sus4_step1_nos`; it implies `sus4ROK`
(`sus4RN_ROK`). -/
def sus4RN : Res → Prop
  | .act _ _ _ m' => m'.map ≠ [] ∧ sus4NoS m'.stk
  | .ctl m' => m'.map ≠ [] ∧ sus4NoS m'.stk
  | .fin _ m' => m'.map ≠ [] ∧ sus4NoS m'.stk

/-- The property of the result of one frame (`step1`): the memory has a nonempty map and an
admissible stack for its own trace; if the result is a move `go p`, the stack is admissible for
every trace (the move will be recorded by `arrive` at the next step). Conclusion of
`sus4_step1_ok`. -/
def sus4ROK : Res → Prop
  | .act _ a _ m' => m'.map ≠ [] ∧ sus4SOk m'.trace m'.map.length m'.stk ∧
      ∀ p, a = .go p → ∀ tr, sus4SOk tr m'.map.length m'.stk
  | .ctl m' => m'.map ≠ [] ∧ sus4SOk m'.trace m'.map.length m'.stk
  | .fin _ m' => m'.map ≠ [] ∧ sus4SOk m'.trace m'.map.length m'.stk

/-- The property of the result of `exec`: the memory is `sus4Good`; if the result is a move `go p`,
the map is nonempty and the stack is admissible for every trace. Conclusion of `sus4_exec_ok`;
`sus4_core_J` turns it into `sus4J` of the stored memory. -/
def sus4ResOK : Res → Prop
  | .act _ a _ m' => sus4Good m' ∧ ∀ p, a = .go p → m'.map ≠ [] ∧ ∀ tr, sus4SOk tr m'.map.length m'.stk
  | .ctl m' => sus4Good m'
  | .fin _ m' => sus4Good m'

/-- `resetMap l` (the map reduced to its first node with all ports unexplored) is empty only when
`l` is empty. Used by `sus4_step1_nos` to keep the map nonempty through the frames that reset it. -/
theorem sus4_resetMap_eq_nil (l : List NodeRec) : resetMap l = [] ↔ l = [] := by
  cases l <;> simp [resetMap]

/-- `sus4RN` implies `sus4ROK`: a stack without `sus3`/`sus4` is admissible for every trace
(`sus4SOk_nos`). -/
theorem sus4RN_ROK {r : Res} (h : sus4RN r) : sus4ROK r := by
  rcases r with ⟨o, a, wf, m'⟩ | m' | ⟨g, m'⟩
  · exact ⟨h.1, sus4SOk_nos h.2, fun _ _ _ => sus4SOk_nos h.2⟩
  · exact ⟨h.1, sus4SOk_nos h.2⟩
  · exact ⟨h.1, sus4SOk_nos h.2⟩

/-- `sus4ROK` implies `sus4ResOK`: a nonempty map gives the first conjunct of `sus4Good`. -/
theorem sus4ROK_ResOK {r : Res} (h : sus4ROK r) : sus4ResOK r := by
  rcases r with ⟨o, a, wf, m'⟩ | m' | ⟨g, m'⟩
  · exact ⟨⟨Or.inl h.1, h.2.1⟩, fun p hp => ⟨h.1, h.2.2 p hp⟩⟩
  · exact ⟨Or.inl h.1, h.2⟩
  · exact ⟨Or.inl h.1, h.2⟩

/-- Every frame `fr` other than `sus2`, `sus3`, `sus4`, run by `step1` over a stack `m.stk` (the
stack below `fr`) without `sus3`/`sus4`, gives a result without them and with a nonempty map,
provided the map is nonempty or `fr = .ini0` (`ini0` creates the first map node when the map is
empty; `hM`). Proof: case analysis on `fr` and on every `if`/`match` of `step1`. -/
theorem sus4_step1_nos (N Δ : ℕ) (v : NView) (m : Mem) (fr : Fr) (h2 : fr ≠ .sus2)
    (h3 : fr ≠ .sus3) (h4 : fr ≠ .sus4) (hM : m.map ≠ [] ∨ fr = .ini0)
    (hr : sus4NoS m.stk) : sus4RN (step1 N Δ v m fr) := by
  unfold sus4NoS at hr
  obtain ⟨hr3, hr4⟩ := hr
  rcases hM with hne | rfl
  · cases fr <;> simp only [step1] <;> (repeat' split) <;>
      simp_all [sus4RN, sus4NoS, push, addNode, addQuasi, setPort, sus4_resetMap_eq_nil]
  · simp only [step1]
    (repeat' split) <;> simp_all [sus4RN, sus4NoS, push]


/-- **One frame keeps the shape.** If the stack `fr :: m.stk` is admissible for the memory's trace and
map length (`h`) and the map is nonempty or `fr = .ini0` (`hM`), then the result of `step1` on `fr`
satisfies `sus4ROK`. Cases on the disjunct of `h`: (1) `sus2` pushes `scan 0 false true :: sus3`
with `0 < L` since the map is nonempty, the other frames use `sus4_step1_nos`; (2) `sus4` goes to
`grab0` or waits with `sus4` pushed back (a wait, not a move); (3) `sus3` goes to `grab0` or pushes
`sus4`, with the empty trace; (4) `scan x false true` pops only when `L ≤ x`, hence with an empty
trace, else pushes `route` over `scan x true true`; (5) `scan x true true` pushes `home` (progress)
or `home :: scan (x+1) false true`; (6)-(7) `home` pops only with an empty trace and otherwise
moves back one step with `home` pushed back, admissible for every trace; (8) `route` pops to
`scan x true true` or moves with `route` pushed back. -/
theorem sus4_step1_ok (N Δ : ℕ) (v : NView) (m : Mem) (fr : Fr) (hM : m.map ≠ [] ∨ fr = .ini0)
    (h : sus4SOk m.trace m.map.length (fr :: m.stk)) : sus4ROK (step1 N Δ v m fr) := by
  rcases h with hN | ⟨r, he, ht, hr⟩ | ⟨r, he, ht, hr⟩ | ⟨x, r, he, ht, hr⟩ | ⟨x, r, he, hr⟩ |
    ⟨x, r, he, hr⟩ | ⟨r, he, hr⟩ | ⟨ps, x, r, he, hr⟩
  · have h3 : fr ≠ .sus3 := fun h => hN.1 (by simp [h])
    have h4 : fr ≠ .sus4 := fun h => hN.2 (by simp [h])
    have hr : sus4NoS m.stk := ⟨fun h => hN.1 (by simp [h]), fun h => hN.2 (by simp [h])⟩
    by_cases h2 : fr = .sus2
    · subst h2
      have hne : m.map ≠ [] := hM.resolve_right (by simp)
      simp only [step1]
      split
      · exact sus4RN_ROK (by simp_all [sus4RN, sus4NoS, push])
      · split
        · refine ⟨hne, sus4SOk_scanF hr (Or.inr (List.length_pos_iff.mpr hne))⟩
        · exact sus4RN_ROK (by simp_all [sus4RN, sus4NoS, push])
    · exact sus4RN_ROK (sus4_step1_nos N Δ v m fr h2 h3 h4 hM hr)
  · injection he with h1 h2
    subst h1
    have hne : m.map ≠ [] := hM.resolve_right (by simp)
    simp only [step1]
    split
    · exact sus4RN_ROK (by simp_all [sus4RN, sus4NoS, push])
    · refine ⟨hne, ?_, fun p hp => by simp at hp⟩
      simp only [push, List.cons_append, List.nil_append]
      rw [h2]; exact sus4SOk_sus4 hr ht
  · injection he with h1 h2
    subst h1
    have hne : m.map ≠ [] := hM.resolve_right (by simp)
    simp only [step1]
    split
    · exact sus4RN_ROK (by simp_all [sus4RN, sus4NoS, push])
    · refine ⟨hne, ?_⟩
      simp only [push, List.cons_append, List.nil_append]
      rw [h2]; exact sus4SOk_sus4 hr ht
  · injection he with h1 h2
    subst h1
    have hne : m.map ≠ [] := hM.resolve_right (by simp)
    simp only [step1, Bool.not_false, ↓reduceIte]
    split
    · refine ⟨hne, ?_⟩
      rw [h2]
      refine sus4SOk_sus3 hr ?_
      rcases ht with ht | ht
      · exact ht
      · omega
    · refine ⟨hne, ?_⟩
      simp only [push, List.cons_append, List.nil_append]
      rw [h2]; exact sus4SOk_route hr
  · injection he with h1 h2
    subst h1
    have hne : m.map ≠ [] := hM.resolve_right (by simp)
    simp only [step1, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    split
    · refine ⟨hne, ?_⟩
      simp only [push, List.cons_append, List.nil_append]
      rw [h2]; exact sus4SOk_homeS hr
    · refine ⟨hne, ?_⟩
      simp only [push, List.cons_append, List.nil_append]
      rw [h2]; exact sus4SOk_homeF hr
  · injection he with h1 h2
    subst h1
    have hne : m.map ≠ [] := hM.resolve_right (by simp)
    simp only [step1]
    split
    · rename_i htr
      refine ⟨hne, ?_⟩
      rw [h2, htr]; exact sus4SOk_scanF hr (Or.inl rfl)
    · refine ⟨hne, ?_, fun _ _ _ => ?_⟩
      all_goals simp only [push, List.cons_append, List.nil_append]
      all_goals rw [h2]; exact sus4SOk_homeF hr
  · injection he with h1 h2
    subst h1
    have hne : m.map ≠ [] := hM.resolve_right (by simp)
    simp only [step1]
    split
    · rename_i htr
      refine ⟨hne, ?_⟩
      rw [h2, htr]; exact sus4SOk_sus3 hr rfl
    · refine ⟨hne, ?_, fun _ _ _ => ?_⟩
      all_goals simp only [push, List.cons_append, List.nil_append]
      all_goals rw [h2]; exact sus4SOk_homeS hr
  · injection he with h1 h2
    subst h1
    have hne : m.map ≠ [] := hM.resolve_right (by simp)
    simp only [step1]
    split
    · refine ⟨hne, ?_⟩
      rw [h2]; exact sus4SOk_scanT hr
    · refine ⟨hne, ?_, fun _ _ _ => ?_⟩
      all_goals simp only [push, List.cons_append, List.nil_append]
      all_goals rw [h2]; exact sus4SOk_route hr

/-- **`exec` keeps the shape.** For every fuel `f`, a `sus4Good` memory gives a `sus4ResOK` result of
`exec N Δ v f`. Induction on `f`: with no fuel or an empty stack `exec` waits with `m` unchanged;
otherwise `sus4_step1_ok` applies to the top frame (if `m = mem0` the top frame is `ini0`), and a
control result continues by induction. -/
theorem sus4_exec_ok (N Δ : ℕ) (v : NView) :
    ∀ (f : ℕ) (m : Mem), sus4Good m → sus4ResOK (exec N Δ v f m)
  | 0, m, hm => by
    simp only [exec]
    exact ⟨hm, fun p hp => by simp at hp⟩
  | f + 1, m, hm => by
    simp only [exec]
    rcases hs : m.stk with _ | ⟨fr, rest⟩
    · exact ⟨hm, fun p hp => by simp at hp⟩
    · have hM : m.map ≠ [] ∨ fr = .ini0 := by
        rcases hm.1 with h | h
        · exact Or.inl h
        · subst h
          simp [mem0] at hs
          exact Or.inr hs.1.symm
      have hS : sus4SOk m.trace m.map.length (fr :: rest) := hs ▸ hm.2
      have key := sus4_step1_ok N Δ v { m with stk := rest } fr hM hS
      dsimp only
      rcases h1 : step1 N Δ v { m with stk := rest } fr with ⟨o, a, wf, m'⟩ | m' | ⟨g, m'⟩
      · dsimp only
        rw [h1] at key
        exact sus4ROK_ResOK key
      · dsimp only
        rw [h1] at key
        exact sus4_exec_ok N Δ v f m' ⟨Or.inl key.1, key.2⟩
      · dsimp only
        rw [h1] at key
        exact sus4ROK_ResOK key

/-- From a stored memory with `sus4J`, the working memory at the start of `coreRule`,
`r4auto u (arrive u m)`, is `sus4Good`. With no pending move `arrive` is the identity; with a pending
move the map is nonempty (`mem0` has no pending move) and the stack is admissible for every trace,
in particular the one `arrive` produces. When `r4auto` fires (rule R4, p. 35), the stack becomes
`[r4go _, r4fin]`, without `sus3`/`sus4`, and the map is nonempty since `dang1` is set
(it is clear in `mem0`). -/
theorem sus4_pre_ok (u : NView) (m : Mem) (hJ : sus4J m) : sus4Good (r4auto u (arrive u m)) := by
  have hA : sus4Good (arrive u m) := by
    cases hp : m.pending with
    | none =>
      have ha : arrive u m = m := by simp [arrive, hp]
      rw [ha]
      exact ⟨hJ.1, hJ.2.1 hp⟩
    | some p =>
      have hne : m.map ≠ [] := by
        rcases hJ.1 with h | h
        · exact h
        · subst h; simp [mem0] at hp
      refine ⟨Or.inl (by rw [arrive_map]; exact hne), ?_⟩
      rw [arrive_map, arrive_stk]
      exact hJ.2.2 (by simp [hp]) _
  unfold r4auto
  split
  · rename_i hc
    have hd : (arrive u m).dang1 = true := by simp_all
    refine ⟨Or.inl ?_, sus4SOk_nos (by simp [sus4NoS])⟩
    rcases hA.1 with h | h
    · exact h
    · rw [h] at hd; simp [mem0] at hd
  · exact hA

/-- **One core step keeps `sus4J`.** If every memory decoded from the state `s` satisfies `sus4J`,
so does every memory decoded from the state of `coreRule N Δ s u`. If `s` does not decode, the
state is `s` unchanged. Otherwise `exec` runs on `r4auto u (arrive u m0)` (good by `sus4_pre_ok`,
no pending move by `TokensProtocolTraceSound.arrive_pending` and `r4auto_tp`): a move `go p` with
`p < u.degree` is stored with `pending := some p`, and `sus4ResOK` gives the shape for every
trace; every other result is stored with no pending move (`TokensProtocolTraceSound.exec_tp`) and
the shape for its own trace. -/
theorem sus4_core_J (N Δ s : ℕ) (u : NView) (hs : ∀ m, Encodable.decode (α := Mem) s = some m → sus4J m) :
    ∀ m, Encodable.decode (α := Mem) (coreRule N Δ s u).state = some m → sus4J m := by
  intro m hm
  unfold coreRule at hm
  rcases hd : Encodable.decode (α := Mem) s with _ | m0
  · rw [hd] at hm
    simp only at hm
    rw [hd] at hm
    simp at hm
  · rw [hd] at hm
    simp only at hm
    have hG := sus4_pre_ok u m0 (hs m0 hd)
    have hp0 : (r4auto u (arrive u m0)).pending = none := by
      rw [(TokensProtocolTraceSound.r4auto_tp _ _).2]; exact TokensProtocolTraceSound.arrive_pending _ _
    have hE := sus4_exec_ok N Δ u 256 _ hG
    have hT := TokensProtocolTraceSound.exec_tp N Δ u 256 (r4auto u (arrive u m0))
    generalize r4auto u (arrive u m0) = m1 at hp0 hE hT hm
    rcases hx : exec N Δ u 256 m1 with ⟨o, a, wf, m'⟩ | m' | ⟨g, m'⟩
    · rw [hx] at hm hE hT
      have hpn : m'.pending = none := hT.2.trans hp0
      cases a with
      | wait =>
        simp only [Encodable.encodek, Option.some.injEq] at hm
        subst hm
        exact ⟨hE.1.1, fun _ => hE.1.2, fun h => absurd hpn h⟩
      | go p =>
        by_cases hp : p < u.degree
        · simp only [hp, ite_true, Encodable.encodek, Option.some.injEq] at hm
          subst hm
          obtain ⟨hne, hall⟩ := hE.2 p rfl
          exact ⟨Or.inl hne, fun h => by simp at h, fun _ tr => hall tr⟩
        · simp only [hp, ite_false, Encodable.encodek, Option.some.injEq] at hm
          subst hm
          exact ⟨hE.1.1, fun _ => hE.1.2, fun h => absurd hpn h⟩
    · rw [hx] at hm hE hT
      simp only [Encodable.encodek, Option.some.injEq] at hm
      subst hm
      exact ⟨hE.1, fun _ => hE.2, fun h => absurd (hT.2.trans hp0) h⟩
    · rw [hx] at hm hE hT
      simp only [Encodable.encodek, Option.some.injEq] at hm
      subst hm
      exact ⟨hE.1, fun _ => hE.2, fun h => absurd (hT.2.trans hp0) h⟩

/-- The rule of `dobrevProtocol w` keeps `sus4J` of the decoded state: `genRule` is `coreRule` behind
the legality guard; when the guard passes this is `sus4_core_J` on the forgotten view
`forget v`, when it fires the state is kept (`guard` returns `holdReply s _`). -/
theorem sus4_rule_J (w : GraphInst) (s : ℕ) (v : LocalView w.D)
    (hs : ∀ m, Encodable.decode (α := Mem) s = some m → sus4J m) :
    ∀ m, Encodable.decode (α := Mem) ((dobrevProtocol w).rule s v).state = some m → sus4J m := by
  change ∀ m, Encodable.decode (α := Mem) (genRule w.n (delta w) w.D s v).state = some m → sus4J m
  unfold genRule TokensProtocolImplementation.guard
  split
  · exact sus4_core_J w.n (delta w) s (forget v) hs
  · exact hs

/-- **The shape invariant on reachable configurations.** For any team size `k` and black-hole node
`b`, on every configuration reachable under `dobrevProtocol w`, every agent's decoded memory
satisfies `sus4J`. Induction on `Reachable`: the initial state is the code of `mem0` (stack
`[ini0]`); a delay changes nothing; a node or arrival step changes only the selected agent's state,
by the rule (`sus4_rule_J`; `delivered` keeps the states); a death keeps all states. -/
theorem sus4_inv_reachable (w : GraphInst) {k : ℕ} (b : Fin w.n) {c : Configuration w k}
    (h : Reachable b (dobrevProtocol w) c) :
    ∀ i m, Encodable.decode (α := Mem) (c.agents.state i) = some m → sus4J m := by
  exact Shared.GoodReachable.reachable_inv_of_rule w sus4J
    ⟨Or.inr rfl, fun _ => sus4SOk_nos (by simp [sus4NoS, mem0]), fun h => absurd rfl h⟩
    (fun s v hs => sus4_rule_J w s v hs) b h

/-- (Alg. 6, p. 37.) On every reachable configuration, an agent at a node (status `here`) whose
decoded memory has top frame `sus4` stands in H. -/
theorem dobrev_sus4_at_home (w : GraphInst) (b : Fin w.n) (hb : b ≠ w.h)
    {c : Configuration w (delta w + 1)} (h : Reachable b (dobrevProtocol w) c)
    {a : Fin (delta w + 1)} (hhere : c.agents.status a = .here) {m : Mem}
    (hdec : Encodable.decode (α := Mem) (c.agents.state a) = some m)
    (hhead : m.stk.head? = some Fr.sus4) : c.agents.pos a = w.h := by
  obtain ⟨_, hJ2, hJ3⟩ := sus4_inv_reachable w b h a m hdec
  obtain ⟨r, hr⟩ : ∃ r, m.stk = .sus4 :: r := by
    cases hs : m.stk with
    | nil => simp [hs] at hhead
    | cons f r =>
      rw [hs] at hhead
      simp only [List.head?_cons, Option.some.injEq] at hhead
      subst hhead
      exact ⟨r, rfl⟩
  have hp : m.pending = none := by
    by_contra hp
    have h1 := hJ3 hp [(0, 0)]
    rw [hr] at h1
    exact absurd (sus4SOk_head h1) (by simp)
  have ht : m.trace = [] := by
    have h1 := hJ2 hp
    rw [hr] at h1
    exact sus4SOk_head h1
  have hT := (TokensProtocolTraceSound.dobrev_trace_sound w b hb h a m hdec).1 hhere
  have ha : arrive (forget (localView c a)) m = m := by simp [arrive, hp]
  rw [ha, ht] at hT
  exact hT

end MobilityMatters.Survey.BlackHoleSearch.TokensProtocolDeadlock
