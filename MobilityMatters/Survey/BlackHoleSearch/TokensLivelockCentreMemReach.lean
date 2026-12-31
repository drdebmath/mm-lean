module

public import MobilityMatters.Survey.BlackHoleSearch.Shared.Helpers15
public import MobilityMatters.Survey.BlackHoleSearch.TokensProtocolTraceSound

@[expose] public section

/-!
# Dobrev et al. (2013), Algorithms 4 and 7 (pp. 36–37), R2: centre puts at the memory level

Source: Dobrev, Flocchini, Královič, Santoro, TCS 472 (2013) 28–45 [Dobrev2013Tokens], §3–4.
Protocol `TokensProtocolImplementation.coreRule` (hub #16 as repaired by #3112).

`MemReach N Δ` are the memories reached from `mem0` by the core rule on views that agree with
a real walk: a pending move is completed with an entry port; at H (empty trace after the arrival)
the node has at least two ports (2-connectivity); the entry port of the last recorded step is a
port of the current node. A centre put (frames `vSr`, `wk1`: R2 at a storeroom, `sus0`: R2 at H)
is issued either with an empty trace after the arrival (at H), or right after the single step
`go (primP m)` from H (Alg. 4 l. 3–5, Alg. 7 l. 1–2), port `#1` or `#2`.

| Source | Lean name | Status |
|---|---|---|
| core-rule memories on walk-consistent views | `MemReach` | DEFINED |
| Alg. 4 l. 3–10, Alg. 6 l. 1–2, Alg. 7 (pp. 36–37): a centre put happens at H or one step from H through port 0 or 1 | `memReach_centre_put` | PROVED |
| stack invariant: `vSr`, `wk1`, `vSrWait` only at the top of the stack; `vH`, `wk0`, `sus0` only directly under `.home` (Alg. 4 l. 1–2, Alg. 1/6, Alg. 7) | `ChainH`, `NoTop`, `IS`, `IX`, `RX`, `step1_inv`, `exec_inv` | PROVED |
| stored head `vSr`/`wk1`: empty trace, pending `primP` (pushed by `vH`/`wk0` right after `go (primP m)` at H, 2 ≤ degree at H); stored head `vH`: back at H after the arrival; `vSrWait`: one step from H | `SI`, `arrive_IS`, `memReach_SI` | PROVED |
| only `vSr`, `wk1`, `sus0` put on a centre; inside one step a put is at H or by a stored `vSr`/`wk1` head | `step1_put_fr`, `exec_put`, `coreRule_op_put` | PROVED |

Proof. `SI` holds on every `MemReach` memory (`memReach_SI`, by induction): `arrive` (with the
walk hypotheses `hent`, `hdeg`, `hport`) turns `SI` into the exec-time invariant `IS`, every frame
preserves it (`step1_inv`, frames never change `trace`/`pending`, `TokensProtocolTraceSound.step1_tp`),
and the stored memory of `coreRule` satisfies `SI` again. A centre put is issued by `vSr`, `wk1`
or `sus0` (`step1_put_fr`); `vSr`/`wk1` never come up by a control step, so they are the stored
head, whose memory has an empty trace and pending `primP m < 2`; `sus0` runs with an empty trace.
-/

namespace MobilityMatters.Survey.BlackHoleSearch.TokensLivelockCentreMemReach
open TokensProtocolImplementation

/-- Memories reachable from `mem0` by the core rule on walk-consistent views. -/
inductive MemReach (N Δ : ℕ) : Mem → Prop
  | init : MemReach N Δ mem0
  | step {m m' : Mem} (s : ℕ) (u : NView) (hm : MemReach N Δ m)
      (hs : Encodable.decode (α := Mem) s = some m)
      (hent : ∀ p, m.pending = some p → u.entry ≠ none)
      (hdeg : (arrive u m).trace = [] → 2 ≤ u.degree)
      (hport : ∀ st tl, (arrive u m).trace = st :: tl → st.2 < u.degree)
      (hm' : Encodable.decode (α := Mem) (coreRule N Δ s u).state = some m') :
      MemReach N Δ m'

/-- `vH`, `wk0` and `sus0` sit inside a stack only directly under `.home`. -/
def ChainH : List Fr → Prop
  | [] => True
  | a :: l => (l.head? = some Fr.vH → a = Fr.home) ∧ (l.head? = some Fr.wk0 → a = Fr.home) ∧
      (l.head? = some Fr.sus0 → a = Fr.home) ∧ ChainH l

/-- The frames that only ever sit at the top of a stack. -/
def NoTop (l : List Fr) : Prop := Fr.vSr ∉ l ∧ Fr.wk1 ∉ l ∧ Fr.vSrWait ∉ l

/-- Invariant of the memory at the start of `exec` (pending already cleared). -/
def IS (m : Mem) : Prop :=
  ChainH m.stk ∧ NoTop m.stk.tail ∧
  (m.stk.head? = some Fr.vH → m.trace = []) ∧
  (m.stk.head? = some Fr.wk0 → m.trace = []) ∧
  (m.stk.head? = some Fr.sus0 → m.trace = []) ∧
  (m.stk.head? = some Fr.vSrWait → ∃ s, m.trace = [s]) ∧
  (m.stk.head? = some Fr.vSr → ∃ s, m.trace = [s])

/-- Invariant of the memory after a control step inside `exec`. -/
def IX (m : Mem) : Prop :=
  IS m ∧ m.stk.head? ≠ some Fr.vSr ∧ m.stk.head? ≠ some Fr.wk1

/-- Invariant of the result of a frame or of `exec`. -/
def RX : Res → Prop
  | .act _ a _ m' => ChainH m'.stk ∧ NoTop m'.stk.tail ∧
      (m'.stk.head? = some Fr.vSr → m'.trace = [] ∧ a = .go (primP m')) ∧
      (m'.stk.head? = some Fr.wk1 → m'.trace = [] ∧ a = .go (primP m')) ∧
      (m'.stk.head? = some Fr.vSrWait → (∃ s, m'.trace = [s]) ∧ a = .wait) ∧
      (m'.stk.head? = some Fr.vH →
        (m'.trace = [] ∧ a = .wait) ∨ ∃ s, m'.trace = [s] ∧ a = .go s.2) ∧
      (m'.stk.head? = some Fr.wk0 → m'.trace = [] ∧ a = .wait) ∧
      (m'.stk.head? = some Fr.sus0 → m'.trace = [] ∧ a = .wait)
  | .ctl m' => IX m'
  | .fin _ m' => IX m'

/-- Invariant of a stored memory (between computational steps). -/
def SI (m : Mem) : Prop :=
  ChainH m.stk ∧ NoTop m.stk.tail ∧
  (m.stk.head? = some Fr.vSr → m.trace = [] ∧ m.pending = some (primP m)) ∧
  (m.stk.head? = some Fr.wk1 → m.trace = [] ∧ m.pending = some (primP m)) ∧
  (m.stk.head? = some Fr.vSrWait → (∃ s, m.trace = [s]) ∧ m.pending = none) ∧
  (m.stk.head? = some Fr.vH →
    (m.trace = [] ∧ m.pending = none) ∨ ∃ s, m.trace = [s] ∧ m.pending = some s.2) ∧
  (m.stk.head? = some Fr.wk0 → m.trace = [] ∧ m.pending = none) ∧
  (m.stk.head? = some Fr.sus0 → m.trace = [] ∧ m.pending = none)

/-- If the head of a stack `l` is `f`, then `f` occurs in `l`. Used with `NoTop` to rule out `vSr`,
`wk1` and `vSrWait` at the head of the stack below the running frame (`step1_inv`). -/
theorem head_mem {l : List Fr} {f : Fr} (h : l.head? = some f) : f ∈ l := by
  cases l with
  | nil => simp at h
  | cons g l => simp at h; simp [h]

/-- `NoTop` passes to the tail: a stack without `vSr`, `wk1`, `vSrWait` has a tail without them. -/
theorem noTop_tail {l : List Fr} (h : NoTop l) : NoTop l.tail := by
  cases l with
  | nil => exact h
  | cons a l =>
    exact ⟨fun hm => h.1 (List.mem_cons_of_mem a hm), fun hm => h.2.1 (List.mem_cons_of_mem a hm),
      fun hm => h.2.2 (List.mem_cons_of_mem a hm)⟩

/-- The port of H towards the primary storeroom is `#1` or `#2` (port `0` for `Sr1`, port `1` for
`Sr2`; Alg. 4 l. 3–5, Alg. 7 l. 1–2): `primP m < 2`. -/
theorem primP_lt (m : Mem) : primP m < 2 := by
  unfold primP; split <;> omega

/-- **Frame preservation.** Running one frame `fr` on the memory `m` whose stack is the rest below
`fr` yields a result satisfying `RX`, provided `fr :: m.stk` satisfies `ChainH`, the rest `m.stk`
contains none of `vSr`, `wk1`, `vSrWait` (`NoTop`), the trace is empty when `fr` is `vH`, `wk0` or
`sus0` (`hH`), and the trace is a single step when `fr` is `vSrWait` or `vSr` (`hW`). By cases on
the frame; frames never change `trace` or `pending`. -/
theorem step1_inv (N Δ : ℕ) (v : NView) (m : Mem) (fr : Fr)
    (hch : ChainH (fr :: m.stk)) (hnt : NoTop m.stk)
    (hH : fr = Fr.vH ∨ fr = Fr.wk0 ∨ fr = Fr.sus0 → m.trace = [])
    (hW : fr = Fr.vSrWait ∨ fr = Fr.vSr → ∃ s, m.trace = [s]) :
    RX (step1 N Δ v m fr) := by
  have h1 : m.stk.head? ≠ some Fr.vSr := fun h => hnt.1 (head_mem h)
  have h2 : m.stk.head? ≠ some Fr.wk1 := fun h => hnt.2.1 (head_mem h)
  have h3 : m.stk.head? ≠ some Fr.vSrWait := fun h => hnt.2.2 (head_mem h)
  have htl : NoTop m.stk.tail := noTop_tail hnt
  simp only [ChainH] at hch
  obtain ⟨hc1, hc2, hc3, hc4⟩ := hch
  unfold NoTop at hnt htl
  cases fr
  case vSrWait =>
    obtain ⟨s, hs⟩ := hW (Or.inl rfl)
    simp only [step1]
    split <;> simp_all [RX, ChainH, NoTop, push, backP]
  case scan x here prog =>
    cases here <;> cases prog <;> simp only [step1] <;> (repeat' split) <;>
      simp_all [RX, IX, IS, ChainH, NoTop, push]
  all_goals (simp only [step1]; (repeat' split) <;>
    simp_all [RX, IX, IS, ChainH, NoTop, push, addNode, addQuasi, primP])

/-- Only the frames `vSr`, `wk1` and `sus0` put a token on the centre of the node: if one frame
returns an action with operation `some (true, none)` then `fr` is one of them (R2, p. 33;
Alg. 4 l. 3–10, Alg. 6 l. 1–2, Alg. 7). By cases on the frame. -/
theorem step1_put_fr (N Δ : ℕ) (v : NView) (m : Mem) (fr : Fr) {a wf m'}
    (h : step1 N Δ v m fr = .act (some (true, none)) a wf m') :
    fr = Fr.vSr ∨ fr = Fr.wk1 ∨ fr = Fr.sus0 := by
  cases fr
  case scan x here prog =>
    cases here <;> cases prog <;> simp only [step1] at h <;> (repeat' split at h) <;>
      simp_all
  all_goals (simp only [step1] at h; (repeat' split at h) <;> simp_all)

/-- A memory satisfying `IX`, returned with action `.wait` (and any operation and waiting list),
satisfies `RX`: `IX` excludes `vSr` and `wk1` at the head and gives the trace shape of the other
heads. Used when `exec` runs out of fuel. -/
theorem rx_wait_of_ix {o wf} (m : Mem) (h : IX m) : RX (.act o .wait wf m) := by
  obtain ⟨⟨c1, c2, c3, c4, c5, c6, _⟩, n1, n2⟩ := h
  exact ⟨c1, c2, fun hh => absurd hh n1, fun hh => absurd hh n2, fun hh => ⟨c6 hh, rfl⟩,
    fun hh => Or.inl ⟨c3 hh, rfl⟩, fun hh => ⟨c4 hh, rfl⟩, fun hh => ⟨c5 hh, rfl⟩⟩

/-- `step1_inv` at the start of `exec`: if `m` satisfies `IS` and its stack is `fr :: rest`, running
`fr` on `m` with stack `rest` yields a result satisfying `RX`. -/
theorem step1_inv_of_IS (N Δ : ℕ) (v : NView) (m : Mem) (fr : Fr) (rest : List Fr)
    (hi : IS m) (hs : m.stk = fr :: rest) : RX (step1 N Δ v { m with stk := rest } fr) := by
  obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := hi
  rw [hs] at c1 c2 c3 c4 c5 c6 c7
  refine step1_inv N Δ v _ fr c1 c2 ?_ ?_
  · rintro (rfl | rfl | rfl)
    · exact c3 rfl
    · exact c4 rfl
    · exact c5 rfl
  · rintro (rfl | rfl)
    · exact c6 rfl
    · exact c7 rfl

/-- **Invariant through `exec`.** From a memory satisfying `IS` (and `IX` if the fuel `f` is `0`),
the result of `exec N Δ v f m` satisfies `RX`. By induction on the fuel: a control step returns
a memory satisfying `IX`, hence `IS`, and the run continues with it. -/
theorem exec_inv (N Δ : ℕ) (v : NView) : ∀ (f : ℕ) (m : Mem), IS m → (f = 0 → IX m) →
    RX (exec N Δ v f m)
  | 0, m, _, hx => by
    simp only [exec]
    exact rx_wait_of_ix m (hx rfl)
  | f + 1, m, hi, _ => by
    simp only [exec]
    rcases hs : m.stk with _ | ⟨fr, rest⟩
    · simp [RX, hs, ChainH, NoTop]
    · have hr := step1_inv_of_IS N Δ v m fr rest hi hs
      dsimp only
      rcases h1 : step1 N Δ v { m with stk := rest } fr with ⟨o, a, wf, m'⟩ | m' | ⟨g, m'⟩
      · dsimp only; rw [h1] at hr; exact hr
      · dsimp only; rw [h1] at hr; exact exec_inv N Δ v f m' hr.1 (fun _ => hr)
      · dsimp only; rw [h1] at hr; exact hr

/-- **Who puts on the centre within `exec`.** If `exec` started from `m` (satisfying `IS`, and `IX`
for zero fuel) returns a centre put (operation `some (true, none)`), then `m` has an empty trace
(the agent is at H), or the head of `m`'s stack is `vSr` or `wk1`. A put by a frame met after a
control step comes from `sus0` with an empty trace (control steps keep the trace,
`TokensProtocolTraceSound.step1_tp`), since `IX` excludes `vSr` and `wk1` after a control step. -/
theorem exec_put (N Δ : ℕ) (v : NView) : ∀ (f : ℕ) (m : Mem), IS m → (f = 0 → IX m) →
    ∀ a wf m', exec N Δ v f m = .act (some (true, none)) a wf m' →
    m.trace = [] ∨ m.stk.head? = some Fr.vSr ∨ m.stk.head? = some Fr.wk1
  | 0, m, _, _, a, wf, m', h => by simp [exec] at h
  | f + 1, m, hi, _, a, wf, m', h => by
    simp only [exec] at h
    rcases hs : m.stk with _ | ⟨fr, rest⟩
    · rw [hs] at h; simp at h
    · rw [hs] at h
      dsimp only at h
      have hr := step1_inv_of_IS N Δ v m fr rest hi hs
      have key := TokensProtocolTraceSound.step1_tp N Δ v { m with stk := rest } fr
      rcases h1 : step1 N Δ v { m with stk := rest } fr with ⟨o, a', wf', m''⟩ | m'' | ⟨g, m''⟩
      · rw [h1] at h
        simp only [Res.act.injEq] at h
        obtain ⟨rfl, rfl, rfl, rfl⟩ := h
        rcases step1_put_fr N Δ v _ fr h1 with rfl | rfl | rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
        · exact Or.inl (hi.2.2.2.2.1 (by rw [hs]; rfl))
      · rw [h1] at h hr key
        dsimp only at h
        rcases exec_put N Δ v f m'' hr.1 (fun _ => hr) a wf m' h with h2 | h2 | h2
        · exact Or.inl (key.1.symm.trans h2)
        · exact absurd h2 hr.2.1
        · exact absurd h2 hr.2.2
      · rw [h1] at h; simp at h

/-- With `vH` on top of the stack and positive fuel, `exec` returns an action with no token
operation: the frame `vH` either waits or moves back along the trace. -/
theorem exec_vH_op (N Δ : ℕ) (v : NView) (f : ℕ) (m : Mem) (rest : List Fr)
    (h : m.stk = Fr.vH :: rest) : ∃ a wf m', exec N Δ v (f + 1) m = .act none a wf m' := by
  simp only [exec, h, step1]
  split_ifs <;> exact ⟨_, _, _, rfl⟩

-- `arrive_stk` is shared (Shared/Helpers15); re-exported for `TokensLivelockExploreGrabLoop` and
-- `TokensLivelockGrabSweep`, which use the qualified name.
export MobilityMatters.Survey.BlackHoleSearch.TokensProtocolImplementation (arrive_stk)

/-- With no pending move, `arrive` leaves the memory unchanged. -/
theorem arrive_none (u : NView) (m : Mem) (h : m.pending = none) : arrive u m = m := by
  simp [arrive, h]

/-- A stored memory satisfying `SI` satisfies `IS` after `arrive`, provided the view has an entry port
whenever a move is pending (`hent`). A pending `primP` of a stored `vSr`/`wk1` head is recorded as
the single step from H; a pending return of a stored `vH` head cancels its single step, leaving an
empty trace. -/
theorem arrive_IS (u : NView) (m : Mem) (h : SI m)
    (hent : ∀ p, m.pending = some p → u.entry ≠ none) : IS (arrive u m) := by
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩ := h
  rcases hp : m.pending with _ | p
  · rw [arrive_none u m hp]
    refine ⟨c1, c2, fun hh => ?_, fun hh => (c7 hh).1, fun hh => (c8 hh).1, fun hh => (c5 hh).1,
      fun hh => ?_⟩
    · rcases c6 hh with h' | ⟨s, _, h'⟩
      · exact h'.1
      · rw [hp] at h'; cases h'
    · have := (c3 hh).2; rw [hp] at this; cases this
  · rcases he : u.entry with _ | e
    · exact absurd he (hent p hp)
    · simp only [arrive, hp, he]
      refine ⟨c1, c2, fun hh => ?_, fun hh => ?_, fun hh => ?_, fun hh => ?_, fun hh => ?_⟩
      · rcases c6 hh with h' | ⟨s, hs1, hs2⟩
        · rw [hp] at h'; cases h'.2
        · rw [hp] at hs2
          have hps : p = s.2 := Option.some.inj hs2
          simp [hs1, hps]
      · have := (c7 hh).2; rw [hp] at this; cases this
      · have := (c8 hh).2; rw [hp] at this; cases this
      · have := (c5 hh).2; rw [hp] at this; cases this
      · simp [(c3 hh).1]

/-- Rule R4's automatic trigger keeps `IS`: it either keeps the memory or replaces the stack by
`[r4go _, r4fin]`, which contains none of the constrained frames. -/
theorem r4auto_IS (u : NView) (m : Mem) (h : IS m) : IS (r4auto u m) := by
  unfold r4auto
  split
  · simp [IS, ChainH, NoTop]
  · exact h

/-- A memory satisfying `IX` with no pending move satisfies `SI` (stored after a `.ctl` or `.fin`
result of `exec`). -/
theorem si_of_ix (m : Mem) (h : IX m) (hp : m.pending = none) : SI m := by
  obtain ⟨⟨c1, c2, c3, c4, c5, c6, _⟩, n1, n2⟩ := h
  exact ⟨c1, c2, fun hh => absurd hh n1, fun hh => absurd hh n2, fun hh => ⟨c6 hh, hp⟩,
    fun hh => Or.inl ⟨c3 hh, hp⟩, fun hh => ⟨c4 hh, hp⟩, fun hh => ⟨c5 hh, hp⟩⟩

/-- A memory returned with action `.wait` and satisfying `RX`, with no pending move, satisfies `SI`:
the `vSr`/`wk1` clauses of `RX` force a move, so these heads do not occur, and a `vH` head has an
empty trace. This is the memory `coreRule` stores for a wait. -/
theorem si_of_rx_wait {o wf} (m : Mem) (h : RX (.act o .wait wf m)) (hp : m.pending = none) :
    SI m := by
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩ := h
  refine ⟨c1, c2, fun hh => (by cases (c3 hh).2), fun hh => (by cases (c4 hh).2),
    fun hh => ⟨(c5 hh).1, hp⟩, fun hh => ?_, fun hh => ⟨(c7 hh).1, hp⟩, fun hh => ⟨(c8 hh).1, hp⟩⟩
  rcases c6 hh with ⟨h1, _⟩ | ⟨s, _, h2⟩
  · exact Or.inl ⟨h1, hp⟩
  · cases h2

/-- A memory returned with action `.go p` and satisfying `RX`, stored with `pending := some p`,
satisfies `SI`. This is the memory `coreRule` stores for an accepted move (`p < degree`): a `vSr`
or `wk1` head moved through `primP` with an empty trace, a `vH` head through its last entry port. -/
theorem si_of_rx_go_lt {o wf p} (m : Mem) (h : RX (.act o (.go p) wf m)) :
    SI { m with pending := some p } := by
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩ := h
  refine ⟨c1, c2, fun hh => ?_, fun hh => ?_, fun hh => (by cases (c5 hh).2), fun hh => ?_,
    fun hh => (by cases (c7 hh).2), fun hh => (by cases (c8 hh).2)⟩
  · obtain ⟨ht, ha⟩ := c3 hh
    injection ha with hp'
    subst hp'
    exact ⟨ht, rfl⟩
  · obtain ⟨ht, ha⟩ := c4 hh
    injection ha with hp'
    subst hp'
    exact ⟨ht, rfl⟩
  · rcases c6 hh with ⟨_, h2⟩ | ⟨s, hs, h2⟩
    · cases h2
    · injection h2 with hp'
      subst hp'
      exact Or.inr ⟨s, hs, rfl⟩

/-- A memory returned with action `.go p` and satisfying `RX`, where `p` is not below the degree `d`
(`coreRule` then stores the memory unchanged and waits), satisfies `SI` when the trace data fit the
node: `2 ≤ d` for an empty trace (`hdeg`) and `s.2 < d` for a single step `s` (`hport`). Then a
`vSr`/`wk1` head (port `primP < 2`) or a `vH` head (port `s.2`) would have `p < d`, so none occurs. -/
theorem si_of_rx_go_ge {o wf p d} (m : Mem) (h : RX (.act o (.go p) wf m))
    (hlt : ¬ p < d) (hdeg : m.trace = [] → 2 ≤ d)
    (hport : ∀ s, m.trace = [s] → s.2 < d) : SI m := by
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩ := h
  refine ⟨c1, c2, fun hh => ?_, fun hh => ?_, fun hh => (by cases (c5 hh).2), fun hh => ?_,
    fun hh => (by cases (c7 hh).2), fun hh => (by cases (c8 hh).2)⟩
  · obtain ⟨ht, ha⟩ := c3 hh
    injection ha with hp'
    have := hdeg ht; have := primP_lt m; omega
  · obtain ⟨ht, ha⟩ := c4 hh
    injection ha with hp'
    have := hdeg ht; have := primP_lt m; omega
  · rcases c6 hh with ⟨_, h2⟩ | ⟨s, hs, h2⟩
    · cases h2
    · injection h2 with hp'
      have := hport s hs; omega

/-- **`SI` on every core-rule memory reached on walk-consistent views.** By induction on `MemReach`:
`mem0` satisfies `SI`; a step applies `arrive_IS`, `r4auto_IS` and `exec_inv` (fuel `256`), and
the stored memory satisfies `SI` by `si_of_rx_wait`, `si_of_rx_go_lt`, `si_of_rx_go_ge` (with
`hdeg`, `hport`) or `si_of_ix`. -/
theorem memReach_SI {N Δ : ℕ} {m : Mem} (hm : MemReach N Δ m) : SI m := by
  induction hm with
  | init => simp [SI, mem0, ChainH, NoTop]
  | @step m m' s u _ hs hent hdeg hport hm' ih =>
    have hIS : IS (r4auto u (arrive u m)) := r4auto_IS u _ (arrive_IS u m ih hent)
    have hpx : (r4auto u (arrive u m)).pending = none :=
      (TokensProtocolTraceSound.r4auto_tp u _).2.trans (TokensProtocolTraceSound.arrive_pending u m)
    have htx : (r4auto u (arrive u m)).trace = (arrive u m).trace :=
      (TokensProtocolTraceSound.r4auto_tp u _).1
    have hR := exec_inv N Δ u 256 _ hIS (fun h => absurd h (by decide))
    have hT := TokensProtocolTraceSound.exec_tp N Δ u 256 (r4auto u (arrive u m))
    unfold coreRule at hm'
    rw [hs] at hm'
    simp only at hm'
    rcases hx : exec N Δ u 256 (r4auto u (arrive u m)) with ⟨o, a, wf, m1⟩ | m1 | ⟨g, m1⟩ <;>
      rw [hx] at hR hT hm'
    · have hp1 : m1.pending = none := hT.2.trans hpx
      have ht1 : m1.trace = (arrive u m).trace := hT.1.trans htx
      cases a with
      | wait =>
        simp only [Encodable.encodek, Option.some.injEq] at hm'
        subst hm'
        exact si_of_rx_wait m1 hR hp1
      | go p =>
        dsimp only at hm'
        split at hm'
        · simp only [Encodable.encodek, Option.some.injEq] at hm'
          subst hm'
          exact si_of_rx_go_lt m1 hR
        · rename_i hlt
          simp only [Encodable.encodek, Option.some.injEq] at hm'
          subst hm'
          exact si_of_rx_go_ge m1 hR hlt (fun h => hdeg (ht1 ▸ h))
            (fun s h => hport s [] (ht1 ▸ h))
    · have hp1 : m1.pending = none := hT.2.trans hpx
      simp only [Encodable.encodek, Option.some.injEq] at hm'
      subst hm'
      exact si_of_ix m1 hR hp1
    · have hp1 : m1.pending = none := hT.2.trans hpx
      simp only [Encodable.encodek, Option.some.injEq] at hm'
      subst hm'
      exact si_of_ix m1 hR hp1

/-- A centre put by `coreRule` on the memory decoded from `s` comes from `exec` (fuel `256`, after
`arrive` and `r4auto`) returning an action with operation `some (true, none)`: the `.go` branch of
`coreRule` and the wait keep the operation, `.ctl` and `.fin` results have none. -/
theorem coreRule_op_put (N Δ s : ℕ) (u : NView) (m : Mem)
    (hs : Encodable.decode (α := Mem) s = some m)
    (h : (coreRule N Δ s u).op = some (true, none)) :
    ∃ a wf m', exec N Δ u 256 (r4auto u (arrive u m)) = .act (some (true, none)) a wf m' := by
  unfold coreRule at h
  rw [hs] at h
  simp only at h
  rcases hx : exec N Δ u 256 (r4auto u (arrive u m)) with ⟨o, a, wf, m'⟩ | m' | ⟨g, m'⟩ <;>
    rw [hx] at h
  · have ho : o = some (true, none) := by
      cases a with
      | wait => exact h
      | go p => dsimp only at h; split at h <;> exact h
    subst ho
    exact ⟨a, wf, m', rfl⟩
  · simp at h
  · simp at h

/-- **Centre puts happen at H or one step from H** (Alg. 4 l. 3–10, Alg. 6 l. 1–2, Alg. 7,
pp. 36–37). If the core rule on a reached memory `m` (code `s`) and view `u` puts a token on the
centre, then either the trace after the arrival is empty (the agent is at H), or `m` has an empty
trace and a pending move through port `o < 2` (the agent has just taken the single step
`go (primP m)` from H towards a storeroom). -/
theorem memReach_centre_put (N Δ : ℕ) {m : Mem} (hm : MemReach N Δ m) (s : ℕ)
    (hs : Encodable.decode (α := Mem) s = some m) (u : NView)
    (hput : (coreRule N Δ s u).op = some (true, none)) :
    (arrive u m).trace = [] ∨ (m.trace = [] ∧ ∃ o, o < 2 ∧ m.pending = some o) := by
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩ := memReach_SI hm
  by_cases ht : (arrive u m).trace = []
  · exact Or.inl ht
  right
  by_cases h1 : m.stk.head? = some Fr.vSr
  · exact ⟨(c3 h1).1, primP m, primP_lt m, (c3 h1).2⟩
  by_cases h2 : m.stk.head? = some Fr.wk1
  · exact ⟨(c4 h2).1, primP m, primP_lt m, (c4 h2).2⟩
  exfalso
  have hx : r4auto u (arrive u m) = arrive u m := by
    unfold r4auto
    cases htr : (arrive u m).trace with
    | nil => exact absurd htr ht
    | cons _ _ => simp
  obtain ⟨a, wf, m', he⟩ := coreRule_op_put N Δ s u m hs hput
  rw [hx] at he
  by_cases h3 : m.stk.head? = some Fr.vH
  · obtain ⟨rest, hrest⟩ : ∃ rest, (arrive u m).stk = Fr.vH :: rest := by
      rw [arrive_stk]
      rcases hq : m.stk with _ | ⟨g, l⟩
      · rw [hq] at h3; simp at h3
      · rw [hq] at h3; simp at h3; exact ⟨l, by rw [h3]⟩
    obtain ⟨a', wf', m'', he'⟩ := exec_vH_op N Δ u 255 _ rest hrest
    have he2 : exec N Δ u (255 + 1) (arrive u m) = .act (some (true, none)) a wf m' := he
    rw [he'] at he2
    simp at he2
  · have hIS : IS (arrive u m) := by
      unfold IS
      rw [arrive_stk]
      refine ⟨c1, c2, fun hh => absurd hh h3, fun hh => ?_, fun hh => ?_, fun hh => ?_,
        fun hh => absurd hh h1⟩
      · exact absurd (by rw [arrive_none u m (c7 hh).2]; exact (c7 hh).1) ht
      · exact absurd (by rw [arrive_none u m (c8 hh).2]; exact (c8 hh).1) ht
      · rw [arrive_none u m (c5 hh).2]; exact (c5 hh).1
    rcases exec_put N Δ u 256 (arrive u m) hIS (fun h => absurd h (by decide)) a wf m' he with
      h4 | h4 | h4
    · exact ht h4
    · rw [arrive_stk] at h4; exact h1 h4
    · rw [arrive_stk] at h4; exact h2 h4

end MobilityMatters.Survey.BlackHoleSearch.TokensLivelockCentreMemReach
