module

public import MobilityMatters.Survey.BlackHoleSearch.Shared.Helpers15

@[expose] public section

/-!
# Hand discipline of the Dobrev token protocol, one step (hub #3146 split)

Source: Dobrev, Flocchini, Královič, Santoro, TCS 472 (2013), p. 30 (one token per agent, a
put only of the carried token, a take only into an empty hand) and the cautious step R1 with
Claims 2–3 (pp. 32, 36–37). Local (per-agent, per-step) part of `dobrev_token_bookkeeping`.

| source | Lean name | status |
|---|---|---|
| p. 30, R1 (p. 32), Claims 2–3: one step of `coreRule` keeps the hand discipline of the stack | `coreRule_hand` | PROVED |
| (helper) every one of the 45 frames of `step1` keeps the discipline (case table of the brief) | `frame_good` | PROVED |
| (helper) the control interpreter `exec` keeps it, for every fuel | `exec_good` | PROVED |
| (helper) `exec` at an atomic top frame; the `cs2` frame takes its port token | `exec_cs`, `step1_cs2` | PROVED |
| (helper) `arrive` and the R4 trigger keep or reset the stack | `arrive_stk` (Shared/Helpers15), `r4auto_stk`, `r4auto_inhibit` | PROVED |
| (helper) the reply of `coreRule` read off each interpreter result | `core_act`, `core_ctl`, `core_fin`, `concl_generic` | PROVED |

The theorem is about the core rule only (decode, `arrive`, the R4 trigger, `exec` with fuel 256,
the `go p` with `p ≥ degree` branch and `decorate`); it does not use the guard and says nothing
about configurations. Hypotheses are exactly those of the stub (the hand discipline of the decoded
stack, `carried ≤ 1`, and the port token of a top `cs2` frame); their preservation along
executions is the business of `dobrev_token_bookkeeping`, not of this file.
-/

namespace MobilityMatters.Survey.BlackHoleSearch.TokensProtocolHandStack
open MobilityMatters.Assemble.BlackHole
open TokenPlaces TokensProtocolImplementation

/-- Hand discipline of a control stack *below the running frame*, `c` = carried tokens when the
head frame runs: neutral frames (`home`, `route`, progress `scan … true`) inherit it; the frames
between a put and the matching take (Verify after the storeroom put, Suspend after the H put,
Grab-Token after Wake-Up) need an empty hand; `grab0`, `r4go`, `r4grab`, `r4take` accept either;
every other frame needs the full hand. The cautious-step frames `cs1`, `cs2` never lie below the
running frame. -/
def HandStk : ℕ → List Fr → Prop
  | _, [] => True
  | c, .home :: rest => HandStk c rest
  | c, .route _ :: rest => HandStk c rest
  | c, .scan _ _ true :: rest => HandStk c rest
  | c, .vOther :: rest => c = 0 ∧ HandStk 0 rest
  | c, .vLoop :: rest => c = 0 ∧ HandStk 1 rest
  | c, .vH13 :: rest => c = 0 ∧ HandStk 1 rest
  | c, .vFwd _ :: rest => c = 0 ∧ HandStk 1 rest
  | c, .vBack _ :: rest => c = 0 ∧ HandStk 1 rest
  | c, .grab1 :: rest => c = 0 ∧ HandStk 1 rest
  | c, .grab2 :: rest => c = 0 ∧ HandStk 1 rest
  | c, .grab3 :: rest => c = 0 ∧ HandStk 1 rest
  | c, .sus1 :: rest => c = 0 ∧ HandStk 1 rest
  | c, .sus2 :: rest => c = 0 ∧ HandStk 1 rest
  | c, .sus3 :: rest => c = 0 ∧ HandStk 1 rest
  | c, .sus4 :: rest => c = 0 ∧ HandStk 1 rest
  | c, .grab0 :: rest => c ≤ 1 ∧ HandStk 1 rest
  | c, .r4go _ :: rest => c ≤ 1 ∧ HandStk 1 rest
  | c, .r4grab _ :: rest => c ≤ 1 ∧ HandStk 1 rest
  | c, .r4take :: rest => c ≤ 1 ∧ HandStk 0 rest ∧ HandStk 1 rest
  | _, .cs1 _ _ :: _ => False
  | _, .cs2 _ _ :: _ => False
  | c, _ :: rest => c = 1 ∧ HandStk 1 rest

/-- Hand discipline of a whole control stack: a cautious-step frame `cs1 l`/`cs2 l` may be on top
(empty hand if the port `l` is below the bound `D`, i.e. the put of `cs0` really happened). -/
def HandTop (D : ℕ) : ℕ → List Fr → Prop
  | c, .cs1 l _ :: rest => (if l < D then c = 0 else c = 1) ∧ HandStk 1 rest
  | c, .cs2 l _ :: rest => (if l < D then c = 0 else c = 1) ∧ HandStk 1 rest
  | c, stk => HandStk c stk

/-- Carried tokens after a requested operation. -/
def afterHand {D : ℕ} (c : ℕ) : Option (Bool × Place D) → ℕ
  | some (true, _) => 0
  | some (false, _) => 1
  | none => c

/-! ## Helpers (hub #3227) -/

/-- The hand discipline below the running frame implies the whole-stack discipline. -/
theorem handStk_handTop (D : ℕ) : ∀ (c : ℕ) (stk : List Fr), HandStk c stk → HandTop D c stk
  | _, [], h => h
  | _, f :: _, h => by
    cases f <;> first | exact (h : False).elim | exact h

/-- A stack obeying `HandStk` has no cautious-step frame on top. -/
theorem handStk_head {c : ℕ} {stk : List Fr} (h : HandStk c stk) (l : ℕ) (ini : Bool) :
    stk.head? ≠ some (.cs1 l ini) ∧ stk.head? ≠ some (.cs2 l ini) := by
  rcases stk with _ | ⟨f, rest⟩
  · simp
  · constructor <;> intro hh <;> simp only [List.head?_cons, Option.some.injEq] at hh <;>
      subst hh <;> exact h

/-- Without a cautious-step frame on top, `HandTop` is `HandStk`. -/
theorem handTop_stk {D c : ℕ} {stk : List Fr} (h : HandTop D c stk)
    (h1 : ∀ l ini, stk.head? ≠ some (.cs1 l ini))
    (h2 : ∀ l ini, stk.head? ≠ some (.cs2 l ini)) :
    HandStk c stk := by
  rcases stk with _ | ⟨f, rest⟩
  · exact h
  · cases f <;> first | exact absurd rfl (h1 _ _) | exact absurd rfl (h2 _ _) | exact h

/-- Admissible outcome of an atomic step on the natural-number view `u` with `c` carried
tokens: no operation, a centre put from a full hand, a centre take into an empty hand from an
occupied centre, or the put of `cs0` on port `l` with the move through `l` and `cs1 l` on top. -/
def GoodAct (u : NView) (c : ℕ) (o : Option (Bool × Option ℕ)) (a : GAct) (stk : List Fr) :
    Prop :=
  (o = none ∧ HandStk c stk) ∨
  (o = some (true, none) ∧ c = 1 ∧ HandStk 0 stk) ∨
  (o = some (false, none) ∧ c = 0 ∧ 0 < tok u none ∧ HandStk 1 stk) ∨
  (∃ l ini rest, o = some (true, some l) ∧ c = 1 ∧ a = .go l ∧ stk = .cs1 l ini :: rest ∧
    HandStk 1 rest)

/-- Admissible result of one frame (control results keep the discipline). -/
def Good (u : NView) (c : ℕ) : Res → Prop
  | .act o a _ m' => GoodAct u c o a m'.stk
  | .ctl m' => HandStk c m'.stk
  | .fin _ m' => HandStk c m'.stk

/-- **Frame lemma** (all 45 frames): a frame run with the hand discipline below it yields an
admissible result. -/
theorem frame_good (N Δ : ℕ) (u : NView) (m : Mem) (f : Fr) (hc : u.carried ≤ 1)
    (h : HandStk u.carried (f :: m.stk)) : Good u u.carried (step1 N Δ u m f) := by
  have hc' : u.carried = 0 ∨ u.carried = 1 := by omega
  cases f
  case scan x here prog =>
    cases here <;> cases prog <;> simp only [HandStk] at h <;> simp only [step1] <;>
      (repeat' split) <;> rcases hc' with hc' | hc' <;>
      simp_all [Good, push, HandStk]
  all_goals
    simp only [HandStk] at h <;> simp only [step1] <;> (repeat' split) <;>
      rcases hc' with hc' | hc' <;>
      simp_all [Good, GoodAct, push, HandStk, addNode, addQuasi, Nat.pos_iff_ne_zero]

/-- Interpreting control frames keeps the discipline (induction on the fuel). -/
theorem exec_good (N Δ : ℕ) (u : NView) (hc : u.carried ≤ 1) :
    ∀ (f : ℕ) (m : Mem), HandStk u.carried m.stk → Good u u.carried (exec N Δ u f m)
  | 0, m, h => Or.inl ⟨rfl, h⟩
  | f + 1, m, h => by
    rcases hst : m.stk with _ | ⟨fr, rest⟩
    · simp [exec, hst, Good, GoodAct, HandStk]
    · have hg := frame_good N Δ u { m with stk := rest } fr hc (by rw [hst] at h; exact h)
      simp only [exec, hst]
      revert hg
      cases step1 N Δ u { m with stk := rest } fr with
      | act o a wf m' => intro hg; exact hg
      | ctl m' => intro hg; exact exec_good N Δ u hc f m' hg
      | fin g m' => intro hg; exact hg

/-- **Interpreter at an atomic top frame.** If the stack is `fr :: rest` and running `fr` on the
stack below it gives an atomic step (an `.act` result), then `exec` with fuel `f + 1` returns exactly
that step, for every `f`. Used in `coreRule_hand` for a top cautious-step frame `cs1`/`cs2`
(R1, p. 32), whose run is always atomic. -/
theorem exec_cs (N Δ : ℕ) (u : NView) (f : ℕ) (m : Mem) (fr : Fr) (rest : List Fr)
    (h : m.stk = fr :: rest)
    (hnc : ∃ o a wf m', step1 N Δ u { m with stk := rest } fr = .act o a wf m') :
    exec N Δ u (f + 1) m = step1 N Δ u { m with stk := rest } fr := by
  obtain ⟨o, a, wf, m', he⟩ := hnc
  simp only [exec, h, he]

/-- **R1, second half (p. 32; Alg. 2 for `ini = true`, p. 33).** The frame `cs2 l ini`, run back
at the node whose port `l` holds the token put by `cs0`, requests the take of that port token
(`some (false, some l)`) and waits; the stack it leaves (`home, wk0, home, route …, cs3 l` over the
stack below) obeys the hand discipline for a full hand and has `home` on top. For `ini = true` the
frame also records the storeroom `Sr_l` as safe, which does not touch the stack. -/
theorem step1_cs2 (N Δ : ℕ) (u : NView) (m : Mem) (l : ℕ) (ini : Bool) (h : HandStk 1 m.stk) :
    ∃ M, step1 N Δ u m (.cs2 l ini) = .act (some (false, some l)) .wait [] M ∧
      HandStk 1 M.stk ∧ M.stk.head? = some .home := by
  refine ⟨_, rfl, ?_⟩
  simp only [push]
  split_ifs <;> simp [HandStk, h]


/-- The automatic trigger of rule R4 (p. 35) either leaves the stack unchanged or replaces it by
`[r4go (hasWake stk), r4fin]`. -/
theorem r4auto_stk (u : NView) (m : Mem) :
    (r4auto u m).stk = m.stk ∨ (r4auto u m).stk = [.r4go (hasWake m.stk), .r4fin] := by
  unfold r4auto
  split
  · exact Or.inr rfl
  · exact Or.inl rfl

/-- When the stack inhibits R4 (`inhibit`, for instance a `cs1` or `cs2` frame on it), the
automatic R4 trigger leaves the memory unchanged. -/
theorem r4auto_inhibit (u : NView) (m : Mem) (h : inhibit m.stk = true) : r4auto u m = m := by
  unfold r4auto
  simp [h]

/-- **Reading `coreRule` off an atomic step.** If `s` decodes to `m` and the interpreter run
(fuel 256, after `arrive` and the R4 trigger) yields `.act o a wf m'`, then the core rule requests
the operation `o`, its new state is the code of a memory with the stack of `m'` (only `pending`
may differ, for a move), and a move `go p` through a port below the degree of the view is kept. -/
theorem core_act {N Δ s : ℕ} {u : NView} {m : Mem} {o : Option (Bool × Option ℕ)} {a : GAct}
    {wf : List (Option ℕ)} {m' : Mem} (hs : Encodable.decode (α := Mem) s = some m)
    (h : exec N Δ u 256 (r4auto u (arrive u m)) = .act o a wf m') :
    (coreRule N Δ s u).op = o ∧
    (∃ m'' : Mem, (coreRule N Δ s u).state = Encodable.encode m'' ∧ m''.stk = m'.stk) ∧
    ∀ p, a = .go p → p < u.degree → (coreRule N Δ s u).act = .go p := by
  unfold coreRule
  rw [hs]
  dsimp only
  rw [h]
  cases a with
  | wait => exact ⟨rfl, ⟨m', rfl, rfl⟩, fun p hp => by cases hp⟩
  | go q =>
    dsimp only
    split
    · exact ⟨rfl, ⟨_, rfl, rfl⟩, fun p hp _ => by cases hp; rfl⟩
    · rename_i hq
      exact ⟨rfl, ⟨m', rfl, rfl⟩, fun p hp hp' => by cases hp; exact absurd hp' hq⟩

/-- Reading `coreRule` off a run ending in a control result: no operation, and the new state is
the code of `m'`. `exec` itself never returns `.ctl` (control results are interpreted further and
fuel `0` gives `.act`); this case only completes the case split in `coreRule_hand`. -/
theorem core_ctl {N Δ s : ℕ} {u : NView} {m : Mem} {m' : Mem}
    (hs : Encodable.decode (α := Mem) s = some m)
    (h : exec N Δ u 256 (r4auto u (arrive u m)) = .ctl m') :
    (coreRule N Δ s u).op = none ∧ (coreRule N Δ s u).state = Encodable.encode m' := by
  unfold coreRule
  rw [hs]
  dsimp only
  rw [h]
  exact ⟨rfl, rfl⟩

/-- Reading `coreRule` off a terminating run (`.fin`, termination at Alg. 1 line 9): no
operation, and the new state is the code of `m'`. -/
theorem core_fin {N Δ s : ℕ} {u : NView} {m : Mem} {g : GMap} {m' : Mem}
    (hs : Encodable.decode (α := Mem) s = some m)
    (h : exec N Δ u 256 (r4auto u (arrive u m)) = .fin g m') :
    (coreRule N Δ s u).op = none ∧ (coreRule N Δ s u).state = Encodable.encode m' := by
  unfold coreRule
  rw [hs]
  dsimp only
  rw [h]
  exact ⟨rfl, rfl⟩

/-- The conclusion of `coreRule_hand` for a reply `r`. -/
def HandConcl {D : ℕ} (v : LocalView D) (m : Mem) (r : GReply D) : Prop :=
    ((∀ p, r.operation = some (true, p) → v.carried = 1) ∧
     (∀ p, r.operation = some (false, p) → v.carried = 0 ∧ 0 < v.tokens p ∧ placeOK v p = true)) ∧
    ∃ m', Encodable.decode (α := Mem) r.state = some m' ∧
      HandTop D (afterHand v.carried r.operation) m'.stk ∧
      (∀ l ini, m'.stk.head? = some (.cs1 l ini) → (hl : l < D) →
        r.operation = some (true, some ⟨l, hl⟩) ∧ (l < v.degree → r.action = .go ⟨l, hl⟩)) ∧
      (∀ l ini, m'.stk.head? = some (.cs2 l ini) → l < D →
        ∃ ini0, m.stk.head? = some (.cs1 l ini0)) ∧
      (∀ l ini, m.stk.head? = some (.cs1 l ini) →
        m'.stk.head? = some (.cs2 l ini) ∧ r.operation = none ∧
        ∀ e : Fin D, v.entry = some e → e.val < v.degree → r.action = .go e) ∧
      (∀ l ini, m.stk.head? = some (.cs2 l ini) → (hl : l < D) →
        r.operation = some (false, some ⟨l, hl⟩)) ∧
      (∀ q : Fin D, r.operation = some (false, some q) → ∃ ini, m.stk.head? = some (.cs2 q.val ini))

/-- The conclusion when the decoded stack has no cautious-step frame on top. -/
theorem concl_generic {D : ℕ} (v : LocalView D) (m : Mem) (r : GReply D)
    (o : Option (Bool × Option ℕ)) (a : GAct) (m'' : Mem)
    (hn1 : ∀ l ini, m.stk.head? ≠ some (.cs1 l ini))
    (hn2 : ∀ l ini, m.stk.head? ≠ some (.cs2 l ini))
    (hop : r.operation = convOp D o) (hst : r.state = Encodable.encode m'')
    (hact : ∀ p, a = .go p → p < v.degree → ∀ hp : p < D, r.action = .go ⟨p, hp⟩)
    (hg : GoodAct (forget v) v.carried o a m''.stk) : HandConcl v m r := by
  unfold HandConcl
  have hdec : Encodable.decode (α := Mem) r.state = some m'' := by rw [hst, Encodable.encodek]
  rcases hg with ⟨rfl, h⟩ | ⟨rfl, hc1, h⟩ | ⟨rfl, hc0, ht, h⟩ |
    ⟨l, ini, rest, rfl, hc1, rfl, hs, h⟩
  · have hop' : r.operation = none := hop
    refine ⟨⟨fun p hp => (by rw [hop'] at hp; cases hp),
      fun p hp => (by rw [hop'] at hp; cases hp)⟩,
      m'', hdec, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hop']; exact handStk_handTop D _ _ h
    · intro l ini hh; exact absurd hh (handStk_head h l ini).1
    · intro l ini hh; exact absurd hh (handStk_head h l ini).2
    · intro l ini hh; exact absurd hh (hn1 l ini)
    · intro l ini hh; exact absurd hh (hn2 l ini)
    · intro q hq; rw [hop'] at hq; cases hq
  · have hop' : r.operation = some (true, none) := hop
    refine ⟨⟨fun _ _ => hc1, fun p hp => (by rw [hop'] at hp; cases hp)⟩,
      m'', hdec, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hop']; exact handStk_handTop D _ _ h
    · intro l ini hh; exact absurd hh (handStk_head h l ini).1
    · intro l ini hh; exact absurd hh (handStk_head h l ini).2
    · intro l ini hh; exact absurd hh (hn1 l ini)
    · intro l ini hh; exact absurd hh (hn2 l ini)
    · intro q hq; rw [hop'] at hq; cases hq
  · have hop' : r.operation = some (false, none) := hop
    refine ⟨⟨fun p hp => (by rw [hop'] at hp; cases hp), fun p hp => ?_⟩,
      m'', hdec, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hop'] at hp; cases hp; exact ⟨hc0, ht, rfl⟩
    · rw [hop']; exact handStk_handTop D _ _ h
    · intro l ini hh; exact absurd hh (handStk_head h l ini).1
    · intro l ini hh; exact absurd hh (handStk_head h l ini).2
    · intro l ini hh; exact absurd hh (hn1 l ini)
    · intro l ini hh; exact absurd hh (hn2 l ini)
    · intro q hq; rw [hop'] at hq; cases hq
  · by_cases hl : l < D
    · have hop' : r.operation = some (true, some ⟨l, hl⟩) := by
        rw [hop]; simp [convOp, convPlace, hl]
      refine ⟨⟨fun _ _ => hc1, fun p hp => (by rw [hop'] at hp; cases hp)⟩,
        m'', hdec, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hop', hs]; refine ⟨?_, h⟩; simp [hl, afterHand]
      · intro l' ini' hh hl'
        rw [hs] at hh
        simp only [List.head?_cons, Option.some.injEq, Fr.cs1.injEq] at hh
        obtain ⟨rfl, rfl⟩ := hh
        exact ⟨hop', fun hdeg => hact l rfl hdeg hl'⟩
      · intro l' ini' hh; rw [hs] at hh; simp at hh
      · intro l ini hh; exact absurd hh (hn1 l ini)
      · intro l ini hh; exact absurd hh (hn2 l ini)
      · intro q hq; rw [hop'] at hq; cases hq
    · have hop' : r.operation = none := by
        rw [hop]; simp [convOp, convPlace, hl]
      refine ⟨⟨fun p hp => (by rw [hop'] at hp; cases hp),
      fun p hp => (by rw [hop'] at hp; cases hp)⟩,
        m'', hdec, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hop', hs]; refine ⟨?_, h⟩; simp [hl, afterHand, hc1]
      · intro l' ini' hh hl'
        rw [hs] at hh
        simp only [List.head?_cons, Option.some.injEq, Fr.cs1.injEq] at hh
        obtain ⟨rfl, rfl⟩ := hh
        exact absurd hl' hl
      · intro l' ini' hh; rw [hs] at hh; simp at hh
      · intro l ini hh; exact absurd hh (hn1 l ini)
      · intro l ini hh; exact absurd hh (hn2 l ini)
      · intro q hq; rw [hop'] at hq; cases hq

/-- **p. 30 and Claims 2–3 (pp. 36–37), one computational step.** If the decoded memory's
stack obeys the hand discipline for the carried tokens (and, for a `cs2` frame on top, its
port token is present on a valid port), the core rule requests a put only with a full hand and a
take only with an empty hand from an occupied valid place; the new memory obeys the discipline
for the hand after the operation; and the cautious-step frames move as Algorithm R1 says. -/
theorem coreRule_hand (N Δ D s : ℕ) (v : LocalView D) (m : Mem)
    (hs : Encodable.decode (α := Mem) s = some m) (hc : v.carried ≤ 1)
    (hok : HandTop D v.carried m.stk)
    (hcs2 : ∀ l ini rest, m.stk = .cs2 l ini :: rest → (hl : l < D) →
      0 < v.tokens (some ⟨l, hl⟩) ∧ l < v.degree) :
    let r := decorate D (coreRule N Δ s (forget v))
    ((∀ p, r.operation = some (true, p) → v.carried = 1) ∧
     (∀ p, r.operation = some (false, p) → v.carried = 0 ∧ 0 < v.tokens p ∧ placeOK v p = true)) ∧
    ∃ m', Encodable.decode (α := Mem) r.state = some m' ∧
      HandTop D (afterHand v.carried r.operation) m'.stk ∧
      (∀ l ini, m'.stk.head? = some (.cs1 l ini) → (hl : l < D) →
        r.operation = some (true, some ⟨l, hl⟩) ∧ (l < v.degree → r.action = .go ⟨l, hl⟩)) ∧
      (∀ l ini, m'.stk.head? = some (.cs2 l ini) → l < D →
        ∃ ini0, m.stk.head? = some (.cs1 l ini0)) ∧
      (∀ l ini, m.stk.head? = some (.cs1 l ini) →
        m'.stk.head? = some (.cs2 l ini) ∧ r.operation = none ∧
        ∀ e : Fin D, v.entry = some e → e.val < v.degree → r.action = .go e) ∧
      (∀ l ini, m.stk.head? = some (.cs2 l ini) → (hl : l < D) →
        r.operation = some (false, some ⟨l, hl⟩)) ∧
      (∀ q : Fin D, r.operation = some (false, some q) → ∃ ini, m.stk.head? = some (.cs2 q.val ini)) := by
  intro r
  by_cases h1 : ∃ l ini rest, m.stk = .cs1 l ini :: rest
  · obtain ⟨l, ini, rest, h1⟩ := h1
    have hinh : inhibit (arrive (forget v) m).stk = true := by rw [arrive_stk, h1]; rfl
    have hex : exec N Δ (forget v) 256 (r4auto (forget v) (arrive (forget v) m)) =
        .act none (.go (entryN (forget v))) []
          (push { arrive (forget v) m with stk := rest } [.cs2 l ini]) := by
      rw [r4auto_inhibit _ _ hinh]
      exact exec_cs N Δ (forget v) 255 (arrive (forget v) m) (.cs1 l ini) rest
        (by rw [arrive_stk, h1]) ⟨_, _, _, _, rfl⟩
    obtain ⟨hop, ⟨m'', hst, hstk⟩, hact⟩ := core_act hs hex
    have hstk' : m''.stk = .cs2 l ini :: rest := hstk
    have hop' : r.operation = none := by
      show convOp D (coreRule N Δ s (forget v)).op = none
      rw [hop]; rfl
    have hdec : Encodable.decode (α := Mem) r.state = some m'' := by
      show Encodable.decode (α := Mem) (coreRule N Δ s (forget v)).state = _
      rw [hst, Encodable.encodek]
    refine ⟨⟨fun p hp => (by rw [hop'] at hp; cases hp),
      fun p hp => (by rw [hop'] at hp; cases hp)⟩,
      m'', hdec, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hop', hstk']; rw [h1] at hok; exact hok
    · intro l' ini' hh; rw [hstk'] at hh; simp at hh
    · intro l' ini' hh _
      rw [hstk'] at hh
      simp only [List.head?_cons, Option.some.injEq, Fr.cs2.injEq] at hh
      obtain ⟨rfl, rfl⟩ := hh
      exact ⟨ini, by rw [h1]; rfl⟩
    · intro l' ini' hh
      rw [h1] at hh
      simp only [List.head?_cons, Option.some.injEq, Fr.cs1.injEq] at hh
      obtain ⟨rfl, rfl⟩ := hh
      refine ⟨by rw [hstk']; rfl, hop', fun e he hel => ?_⟩
      have hen : entryN (forget v) = e.val := by
        unfold entryN forget; rw [he]; rfl
      exact decorate_go _ e.val e.isLt (hact _ (by rw [hen]) hel)
    · intro l' ini' hh; rw [h1] at hh; simp at hh
    · intro q hq; rw [hop'] at hq; cases hq
  by_cases h2 : ∃ l ini rest, m.stk = .cs2 l ini :: rest
  · obtain ⟨l, ini, rest, h2⟩ := h2
    have hinh : inhibit (arrive (forget v) m).stk = true := by rw [arrive_stk, h2]; rfl
    have hok' := hok
    rw [h2] at hok'
    obtain ⟨hcl, hrest⟩ := hok'
    obtain ⟨M, hM, hMstk, hMhead⟩ :=
      step1_cs2 N Δ (forget v) { arrive (forget v) m with stk := rest } l ini hrest
    have hex : exec N Δ (forget v) 256 (r4auto (forget v) (arrive (forget v) m)) =
        .act (some (false, some l)) .wait [] M := by
      rw [r4auto_inhibit _ _ hinh, ← hM]
      exact exec_cs N Δ (forget v) 255 (arrive (forget v) m) (.cs2 l ini) rest
        (by rw [arrive_stk, h2]) ⟨_, _, _, _, hM⟩
    obtain ⟨hop, ⟨m'', hst, hstk⟩, -⟩ := core_act hs hex
    have hdec : Encodable.decode (α := Mem) r.state = some m'' := by
      show Encodable.decode (α := Mem) (coreRule N Δ s (forget v)).state = _
      rw [hst, Encodable.encodek]
    by_cases hl : l < D
    · have hop' : r.operation = some (false, some ⟨l, hl⟩) := by
        show convOp D (coreRule N Δ s (forget v)).op = _
        rw [hop]; simp [convOp, convPlace, hl]
      have hc0 : v.carried = 0 := by simpa [hl] using hcl
      obtain ⟨htk, hdg⟩ := hcs2 l ini rest h2 hl
      refine ⟨⟨fun p hp => (by rw [hop'] at hp; cases hp), fun p hp => ?_⟩,
        m'', hdec, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hop'] at hp; cases hp; exact ⟨hc0, htk, by simp [placeOK, hdg]⟩
      · rw [hop', hstk]; exact handStk_handTop D 1 _ hMstk
      · intro l' ini' hh; rw [hstk, hMhead] at hh; cases hh
      · intro l' ini' hh; rw [hstk, hMhead] at hh; cases hh
      · intro l' ini' hh; rw [h2] at hh; simp at hh
      · intro l' ini' hh hl'
        rw [h2] at hh
        simp only [List.head?_cons, Option.some.injEq, Fr.cs2.injEq] at hh
        obtain ⟨rfl, rfl⟩ := hh
        exact hop'
      · intro q hq; rw [hop'] at hq; cases hq; exact ⟨ini, by rw [h2]; rfl⟩
    · have hop' : r.operation = none := by
        show convOp D (coreRule N Δ s (forget v)).op = _
        rw [hop]; simp [convOp, convPlace, hl]
      have hc1 : v.carried = 1 := by simpa [hl] using hcl
      refine ⟨⟨fun p hp => (by rw [hop'] at hp; cases hp),
      fun p hp => (by rw [hop'] at hp; cases hp)⟩,
        m'', hdec, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hop', hstk]; show HandTop D v.carried M.stk; rw [hc1]
        exact handStk_handTop D 1 _ hMstk
      · intro l' ini' hh; rw [hstk, hMhead] at hh; cases hh
      · intro l' ini' hh; rw [hstk, hMhead] at hh; cases hh
      · intro l' ini' hh; rw [h2] at hh; simp at hh
      · intro l' ini' hh hl'
        rw [h2] at hh
        simp only [List.head?_cons, Option.some.injEq, Fr.cs2.injEq] at hh
        obtain ⟨rfl, rfl⟩ := hh
        exact absurd hl' hl
      · intro q hq; rw [hop'] at hq; cases hq
  have hn1 : ∀ l ini, m.stk.head? ≠ some (.cs1 l ini) := by
    intro l ini hh
    apply h1
    rcases hm : m.stk with _ | ⟨f, t⟩
    · rw [hm] at hh; cases hh
    · rw [hm] at hh
      simp only [List.head?_cons, Option.some.injEq] at hh
      exact ⟨l, ini, t, by rw [hh]⟩
  have hn2 : ∀ l ini, m.stk.head? ≠ some (.cs2 l ini) := by
    intro l ini hh
    apply h2
    rcases hm : m.stk with _ | ⟨f, t⟩
    · rw [hm] at hh; cases hh
    · rw [hm] at hh
      simp only [List.head?_cons, Option.some.injEq] at hh
      exact ⟨l, ini, t, by rw [hh]⟩
  have hS : HandStk v.carried m.stk := handTop_stk hok hn1 hn2
  have hS1 : HandStk v.carried (r4auto (forget v) (arrive (forget v) m)).stk := by
    rcases r4auto_stk (forget v) (arrive (forget v) m) with h | h
    · rw [h, arrive_stk]; exact hS
    · rw [h]; simp [HandStk, hc]
  have hG := exec_good N Δ (forget v) hc 256 _ hS1
  rcases hR : exec N Δ (forget v) 256 (r4auto (forget v) (arrive (forget v) m)) with
    ⟨o, a, wf, m'⟩ | m' | ⟨g, m'⟩ <;> rw [hR] at hG
  · obtain ⟨hop, ⟨m'', hst, hstk⟩, hact⟩ := core_act hs hR
    exact concl_generic v m r o a m'' hn1 hn2
      (by show convOp D _ = _; rw [hop]) hst
      (fun p hp hpd hpD => decorate_go _ p hpD (hact p hp hpd)) (by rw [hstk]; exact hG)
  · obtain ⟨hop, hst⟩ := core_ctl hs hR
    exact concl_generic v m r none .wait m' hn1 hn2
      (by show convOp D _ = _; rw [hop]) hst (fun p hp => by cases hp) (Or.inl ⟨rfl, hG⟩)
  · obtain ⟨hop, hst⟩ := core_fin hs hR
    exact concl_generic v m r none .wait m' hn1 hn2
      (by show convOp D _ = _; rw [hop]) hst (fun p hp => by cases hp) (Or.inl ⟨rfl, hG⟩)

end MobilityMatters.Survey.BlackHoleSearch.TokensProtocolHandStack
