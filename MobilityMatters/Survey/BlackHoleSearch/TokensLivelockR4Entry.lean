module

public import MobilityMatters.Survey.BlackHoleSearch.Shared.Helpers15

@[expose] public section

/-!
# Dobrev et al. (2013), Lemma 14 (p. 43): rule R4 (p. 35) is entered finitely often on a frozen board

Source: Dobrev, Flocchini, Královič, Santoro, TCS 472 (2013) 28–45 [Dobrev2013Tokens], rule R4
(p. 35), Alg. 4 Verify (p. 36; Alg. 3 is Explore, p. 34), Alg. 5 Grab-Token (p. 36), Lemma 14
(p. 43). Piece of hub #3257
(`TokensLivelockDepR4.dobrev_r4_departures_stop`).

On one reachable event that changes no token place, a potential `ν` of agent `i` does not
increase, and it strictly decreases when `i` enters R4 (no `r4fin` frame in its memory before,
an `r4fin` frame after).

Intended potential (a hint, not part of the statement): `[¬ sr1 ∧ r4fin ∉ stk] + [a Verify frame
after the `vSr` put (`vLoop`, `vOther`, `vH13`, `vFwd _`, `vBack _`) is on the stack]`, and `0`
when the state does not decode. R4 is entered only at the three places that set
`stk := [.., .r4fin]`: `r4auto` (needs `¬ sr1`, and `r4fin ∉ stk` before), `vBack 0` (a post-put
Verify frame; these are pushed only by the `vSr` put, which changes the places, or by each other),
`grab3` (issued with a take, which changes the places; a refused take keeps the state). `sr1` is
never set to `false`; `r4fin` leaves the stack only by its own frame, which sets `sr1 := true` and
`stk := [.mainLoop]`; inside R4 no Verify frame is pushed. Tools: `MemReach`
(`TokensLivelockCentreMemReach`, `TokensLivelockCentreReach.reachable_memReach`),
`TokensLivelockSuspendRank` (`mu_compute`, `step_other_state`, `own_rank`, `coreRule_decode`),
`guard_fires_keeps_state`.

| Source | Lean name | Status |
|---|---|---|
| Lemma 14 (p. 43), R4 (p. 35): R4 entries lower a potential on a frozen board | `dobrev_r4_entry_potential` | PROVED |
| helpers: the potential `pot` of a memory (`sr1`, stack), one frame (`step1_ok`), `exec` (`exec_ok`), `arrive`/`r4auto` (`r4auto_ok`), the core rule (`core_ok`), the guarded rule (`rule_QS`), a frozen-board step issues no operation (`chosen_none`) | `pot`, `Rel4`, `FrOK`, `step1_ok`, `exec_ok`, `r4auto_ok`, `core_ok`, `rule_QS`, `chosen_none`, `self_step`, `other_state` | PROVED |

Proof. The potential used is the hint's, `pot sr1 stk = [sr1 = false ∧ r4fin ∉ stk] +
[a post-put Verify frame is on stk]` of the decoded state (`0` if undecodable); it depends only on
the agent's own state, so events of other agents, delays and deaths keep it. On a frozen board the
chosen token operation of the agent's own event is `none` (a put or a take changes its place,
`chosen_none`); so either the guard fired (state kept) or the core reply requests no centre
operation. Frame by frame (`step1_ok`, by cases on the 45 frames), every result that is not a
centre operation keeps or lowers `pot`, and a frame that brings `r4fin` onto a stack without it is
`vBack 0` (the `grab3` entry is a centre take, the `vSr` put a centre put), which drops `pot` from
`≥ 1` to `0`; `r4auto` (needs `sr1 = false` and no `r4fin`, as R4 is inhibited by it) drops it
from `≥ 1` to `0`. The relation composes along `exec` (`exec_ok`). No reachability invariant is
needed: the statement holds for every configuration, reachable or not.
-/

namespace MobilityMatters.Survey.BlackHoleSearch.TokensLivelockR4Entry
open MobilityMatters.Assemble.BlackHole
open MobilityMatters.Papers.BlackHoleModel hiding Protocol
open TokenPlaces TokensProtocolImplementation

/-- The frame `r4fin` (R4 is running). -/
def isR4 : Fr → Bool
  | .r4fin => true
  | _ => false

/-- The Verify frames after the `vSr` put (Alg. 4 l. 11–27). -/
def postPut : Fr → Bool
  | .vLoop | .vOther | .vH13 | .vFwd _ | .vBack _ => true
  | _ => false

/-- The potential of a memory with storeroom flag `s` (`sr1`) and stack `stk`. -/
def pot (s : Bool) (stk : List Fr) : ℕ :=
  (if s = false ∧ stk.any isR4 = false then 1 else 0) + (if stk.any postPut = true then 1 else 0)

/-- `pot` does not rise, and drops when `r4fin` appears on the stack. -/
def Rel4 (s : Bool) (stk : List Fr) (s' : Bool) (stk' : List Fr) : Prop :=
  pot s' stk' ≤ pot s stk ∧ (stk.any isR4 = false → stk'.any isR4 = true → pot s' stk' < pot s stk)

/-- `Rel4` is reflexive: a memory whose `sr1` flag and stack are unchanged keeps its potential,
and the strict clause is vacuous since `r4fin` cannot both be absent and present on the same
stack. Used for frames and runs that leave the memory as it is (`exec` out of fuel or on an empty
stack, `r4auto` when it does not fire). -/
theorem rel4_refl (s : Bool) (stk : List Fr) : Rel4 s stk s stk :=
  ⟨le_refl _, fun h1 h2 => by rw [h1] at h2; exact absurd h2 Bool.false_ne_true⟩

/-- `Rel4` composes: if `pot` does not rise along `k1 → k2` and `k2 → k3`, it does not rise along
`k1 → k3`; and if `r4fin` is absent from `k1` and present in `k3`, it first appears either in
`k2` (strict drop in the first step) or in `k3` (strict drop in the second step). This is how the
relation follows `exec` through successive control frames (`frOK_trans`, `exec_ok`). -/
theorem rel4_trans {s1 s2 s3 : Bool} {k1 k2 k3 : List Fr} (h1 : Rel4 s1 k1 s2 k2)
    (h2 : Rel4 s2 k2 s3 k3) : Rel4 s1 k1 s3 k3 := by
  refine ⟨le_trans h2.1 h1.1, fun a b => ?_⟩
  cases hk : k2.any isR4
  · exact lt_of_lt_of_le (h2.2 hk b) h1.1
  · exact lt_of_le_of_lt h2.1 (h1.2 a hk)

/-- Boolean arithmetic behind `rel4_push`: with `a` = "`r4fin` is on the stack" (the same before and
after), `p` = "a post-put Verify frame is in the kept part of the stack", `q`/`l` = "the popped frame
/ the pushed frames are post-put Verify frames", the potential does not rise provided `sr1` is never
reset (`s = true → s' = true`) and new post-put frames appear only in place of one
(`l = true → q = true`). Checked by cases on the six Booleans. -/
theorem pot_arith (s s' a p q l : Bool) (hs : s = true → s' = true) (hpp : l = true → q = true) :
    (if s' = false ∧ a = false then 1 else 0) + (if (l || p) = true then 1 else 0) ≤
      (if s = false ∧ a = false then 1 else 0) + (if (q || p) = true then 1 else 0) := by
  revert hs hpp
  cases s <;> cases s' <;> cases a <;> cases p <;> cases q <;> cases l <;> decide

/-- **Replacing the top frame.** A frame `fr` that is not `r4fin` is replaced by frames `L`
without `r4fin`, over the same rest of the stack, while `sr1` is not reset. If `L` contains a
post-put Verify frame then `fr` was one (`hpp`): Verify frames after the `vSr` put are pushed
only by each other. Then `pot` does not rise, and the strict clause is vacuous because the
presence of `r4fin` does not change. -/
theorem rel4_push {s s' : Bool} {fr : Fr} {L rest : List Fr} (hs : s = true → s' = true)
    (hL : L.any isR4 = false) (hpp : L.any postPut = true → postPut fr = true)
    (hfr : isR4 fr = false) : Rel4 s (fr :: rest) s' (L ++ rest) := by
  constructor
  · simp only [pot, List.any_cons, List.any_append, hL, hfr, Bool.false_or]
    exact pot_arith s s' _ _ _ _ hs hpp
  · intro h1 h2
    simp only [List.any_cons, List.any_append, hL, hfr, Bool.false_or] at h1 h2
    rw [h1] at h2
    exact absurd h2 Bool.false_ne_true

/-- **Popping the top frame.** Removing a frame that is not `r4fin`, while `sr1` is not reset,
keeps or lowers `pot` (the case `L = []` of `rel4_push`). -/
theorem rel4_pop {s s' : Bool} {fr : Fr} {rest : List Fr} (hs : s = true → s' = true)
    (hfr : isR4 fr = false) : Rel4 s (fr :: rest) s' rest :=
  rel4_push (L := []) hs rfl (fun h => absurd h Bool.false_ne_true) hfr

/-- The R4 stack `[r4go w, r4fin]` (set by `r4auto` and by `vBack 0`) has potential `0`: it holds
`r4fin` and no post-put Verify frame, whatever `sr1` and the bit `w` (the `wake` field of `Fr.r4go`) are. -/
theorem pot_r4 (s w : Bool) : pot s [Fr.r4go w, Fr.r4fin] = 0 := by
  cases s <;> cases w <;> decide

/-- With `sr1 = false` and no `r4fin` frame on the stack, the first summand of `pot` is `1`, so the
potential is positive. This is the state from which `r4auto` enters R4 (`r4auto_ok`). -/
theorem pot_pos {s : Bool} {stk : List Fr} (h1 : s = false) (h2 : stk.any isR4 = false) :
    0 < pot s stk := by
  unfold pot
  rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨h1, h2⟩)]
  omega

/-- **Entry into R4 at `vBack 0`** (Alg. 4, R4 p. 35). A top frame that is a post-put Verify frame
(here `vBack 0`, applied with `hp := rfl`) gives `pot ≥ 1`, and replacing the whole stack by
`[r4go wk, r4fin]` gives `pot = 0`: the potential strictly drops, so both clauses of `Rel4` hold
for every `sr1` before and after. -/
theorem rel4_vback {s s' : Bool} {fr : Fr} {rest : List Fr} (wk : Bool) (hp : postPut fr = true) :
    Rel4 s (fr :: rest) s' [Fr.r4go wk, Fr.r4fin] := by
  have h1 : 0 < pot s (fr :: rest) := by
    unfold pot
    simp only [List.any_cons, hp, Bool.true_or, ite_true]
    omega
  rw [Rel4, pot_r4]
  exact ⟨Nat.zero_le _, fun _ _ => h1⟩

/-- **Leaving R4.** The frame `r4fin` ends rule R4 by setting `sr1 := true` and the stack
`[mainLoop]`, of potential `0`; the strict clause is vacuous because `r4fin` was on the stack
before. -/
theorem rel4_r4fin {s : Bool} {rest : List Fr} : Rel4 s (Fr.r4fin :: rest) true [Fr.mainLoop] := by
  have h0 : pot true [Fr.mainLoop] = 0 := by decide
  rw [Rel4, h0]
  refine ⟨Nat.zero_le _, fun h _ => ?_⟩
  rw [List.any_cons] at h
  exact absurd h (by simp [isR4])

/-- The relation for the result of one frame (or of `exec`); a centre operation is excluded. -/
def FrOK (s : Bool) (stk : List Fr) : Res → Prop
  | .act o _ _ m' => (∀ bb, o ≠ some (bb, none)) → Rel4 s stk m'.sr1 m'.stk
  | .ctl m' => Rel4 s stk m'.sr1 m'.stk
  | .fin _ m' => Rel4 s stk m'.sr1 m'.stk

/-- `FrOK` is closed under a preceding `Rel4` step: if the memory went from `(s, k)` to `(s', k')`
with `Rel4`, and the result `r` is `FrOK` from `(s', k')`, then it is `FrOK` from `(s, k)`
(by `rel4_trans`; for an `act` result under the same no-centre-operation hypothesis). -/
theorem frOK_trans {s s' : Bool} {k k' : List Fr} {r : Res} (h : Rel4 s k s' k')
    (h2 : FrOK s' k' r) : FrOK s k r := by
  rcases r with ⟨o, a, wf, m'⟩ | m' | ⟨g, m'⟩
  · exact fun hop => rel4_trans h (h2 hop)
  · exact rel4_trans h h2
  · exact rel4_trans h h2

/-- **One frame.** Every frame keeps or lowers the potential unless it issues a centre
operation; the only frame bringing `r4fin` onto a stack without a centre operation is `vBack 0`. -/
theorem step1_ok (N Δ : ℕ) (v : NView) (m : Mem) (fr : Fr) :
    FrOK m.sr1 (fr :: m.stk) (step1 N Δ v m fr) := by
  cases fr <;> simp only [step1] <;> (repeat' split) <;> simp only [FrOK] <;> (try intro hop) <;>
    (try dsimp only [push, addNode, addQuasi]) <;>
    first
    | exact (hop _ rfl).elim
    | exact rel4_pop (fun h => h) rfl
    | exact rel4_pop (fun _ => rfl) rfl
    | exact rel4_push (fun h => h) rfl (fun _ => rfl) rfl
    | exact rel4_push (fun h => h) rfl (fun h => absurd h Bool.false_ne_true) rfl
    | exact rel4_push (fun _ => rfl) rfl (fun _ => rfl) rfl
    | exact rel4_push (fun _ => rfl) rfl (fun h => absurd h Bool.false_ne_true) rfl
    | exact rel4_vback _ rfl
    | exact rel4_r4fin

/-- **`exec` relates the potentials.** For every fuel `f`, the result of running control frames
from memory `m` is `FrOK` from `m.sr1`, `m.stk`: out of fuel or on an empty stack `exec` returns
the result `act none wait [] m`, which carries `m` unchanged, so `Rel4` holds by `rel4_refl`; otherwise the top frame is interpreted by `step1_ok`, an `act` or `fin`
result is returned at once, and a `ctl` result continues by induction, glued by `frOK_trans`. -/
theorem exec_ok (N Δ : ℕ) (v : NView) : ∀ (f : ℕ) (m : Mem), FrOK m.sr1 m.stk (exec N Δ v f m)
  | 0, m => by
    simp only [exec, FrOK]
    exact fun _ => rel4_refl _ _
  | f + 1, m => by
    rw [exec]
    split
    · exact fun _ => rel4_refl _ _
    · rename_i fr rest hst
      have h1 : FrOK m.sr1 (fr :: rest) (step1 N Δ v { m with stk := rest } fr) :=
        step1_ok N Δ v _ fr
      rw [hst]
      cases hr : step1 N Δ v { m with stk := rest } fr with
      | ctl m' =>
        rw [hr] at h1
        exact frOK_trans h1 (exec_ok N Δ v f m')
      | act o a wf m' => rw [hr] at h1; exact h1
      | fin g m' => rw [hr] at h1; exact h1

/-- The arrival bookkeeping `arrive` (trace and `pending` only) does not change `sr1`. -/
theorem arrive_sr1 (u : NView) (m : Mem) : (arrive u m).sr1 = m.sr1 := by
  unfold arrive; split <;> (try split) <;> rfl

/-- A stack on which R4 is not inhibited has no `r4fin` frame: `r4fin` is one of the frames of
`inhibit` (p. 35). Used to see that `r4auto` fires only from a stack without `r4fin`. -/
theorem anyR4_of_inhibit (stk : List Fr) (h : inhibit stk = false) : stk.any isR4 = false := by
  induction stk with
  | nil => rfl
  | cons f l ih =>
    simp only [inhibit, List.any_cons, Bool.or_eq_false_iff] at h
    rw [List.any_cons, ih h.2, Bool.or_false]
    cases f <;> first | rfl | exact absurd h.1 (by decide)

/-- The automatic R4 trigger (p. 35) keeps or lowers the potential; when it fires, from
`sr1 = false` and no `r4fin`, it lowers it to `0`. -/
theorem r4auto_ok (u : NView) (m : Mem) : Rel4 m.sr1 m.stk (r4auto u m).sr1 (r4auto u m).stk := by
  unfold r4auto
  split
  · rename_i hc
    simp only [Bool.and_eq_true] at hc
    obtain ⟨⟨⟨⟨_, _⟩, h3⟩, _⟩, h5⟩ := hc
    have hs1 : m.sr1 = false := by simpa using h3
    have hi : m.stk.any isR4 = false := anyR4_of_inhibit _ (by simpa using h5)
    dsimp only
    rw [Rel4, pot_r4]
    exact ⟨Nat.zero_le _, fun _ _ => pot_pos hs1 hi⟩
  · exact rel4_refl _ _

/-- **The core rule.** From a decodable state, a core reply that requests no centre operation
returns a decodable state whose potential is related to the old one by `Rel4`. -/
theorem core_ok (N Δ s : ℕ) (u : NView) (m0 : Mem) (hs : Encodable.decode (α := Mem) s = some m0)
    (hop : ∀ bb, (coreRule N Δ s u).op ≠ some (bb, none)) :
    ∃ m', Encodable.decode (α := Mem) (coreRule N Δ s u).state = some m' ∧
      Rel4 m0.sr1 m0.stk m'.sr1 m'.stk := by
  have h1 : Rel4 m0.sr1 m0.stk (r4auto u (arrive u m0)).sr1 (r4auto u (arrive u m0)).stk := by
    have := r4auto_ok u (arrive u m0)
    rwa [arrive_sr1, arrive_stk] at this
  have hE := exec_ok N Δ u 256 (r4auto u (arrive u m0))
  unfold coreRule at hop ⊢
  rw [hs] at hop ⊢
  dsimp only at hop ⊢
  generalize exec N Δ u 256 (r4auto u (arrive u m0)) = r at hop hE ⊢
  rcases r with ⟨o, a, wf, m''⟩ | m'' | ⟨g, m''⟩
  · simp only [FrOK] at hE
    cases a with
    | wait =>
      dsimp only at hop ⊢
      exact ⟨m'', Encodable.encodek _, rel4_trans h1 (hE hop)⟩
    | go p =>
      dsimp only at hop ⊢
      by_cases hp : p < u.degree
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hp)] at hop ⊢
        exact ⟨_, Encodable.encodek _, rel4_trans h1 (hE hop)⟩
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hp)] at hop ⊢
        exact ⟨m'', Encodable.encodek _, rel4_trans h1 (hE hop)⟩
  · dsimp only at hop ⊢
    exact ⟨m'', Encodable.encodek _, rel4_trans h1 hE⟩
  · dsimp only at hop ⊢
    exact ⟨m'', Encodable.encodek _, rel4_trans h1 hE⟩

/-- The potential of a protocol state (`0` if it does not decode). -/
noncomputable def nuS (s : ℕ) : ℕ :=
  match Encodable.decode (α := Mem) s with
  | none => 0
  | some m => pot m.sr1 m.stk

/-- The claim of the main theorem for one agent whose state goes from `s` to `s'`. -/
def QS (s s' : ℕ) : Prop :=
  nuS s' ≤ nuS s ∧
    ((¬ ∃ m : Mem, Encodable.decode (α := Mem) s = some m ∧ Fr.r4fin ∈ m.stk) →
      (∃ m : Mem, Encodable.decode (α := Mem) s' = some m ∧ Fr.r4fin ∈ m.stk) → nuS s' < nuS s)

/-- `QS` is reflexive: an agent whose state is unchanged keeps `nuS`, and the strict clause is
vacuous. Used for a fired guard, an undecodable state, and events of other agents, delays and
deaths. -/
theorem qs_refl (s : ℕ) : QS s s := ⟨le_refl _, fun h1 h2 => (h1 h2).elim⟩

/-- `r4fin` is a member of a stack exactly when `isR4` holds for some frame of it: translates the
membership form of the main statement into the Boolean form used by `Rel4`. -/
theorem mem_iff_any (l : List Fr) : Fr.r4fin ∈ l ↔ l.any isR4 = true := by
  rw [List.any_eq_true]
  constructor
  · intro h
    exact ⟨_, h, rfl⟩
  · rintro ⟨f, hf, h⟩
    cases f <;> first | exact hf | exact absurd h Bool.false_ne_true

/-- **The core rule on states.** If the core reply of `coreRule N Δ s u` requests no centre operation
(`∀ bb, op ≠ some (bb, none)`), then the old state `s` and the new state are related by `QS`: an
undecodable `s` is returned unchanged (`qs_refl`), and a decodable one is handled by `core_ok`,
with `mem_iff_any` converting the `r4fin` membership hypotheses. -/
theorem core_QS (N Δ s : ℕ) (u : NView) (hop : ∀ bb, (coreRule N Δ s u).op ≠ some (bb, none)) :
    QS s (coreRule N Δ s u).state := by
  cases hd : Encodable.decode (α := Mem) s with
  | none =>
    have : (coreRule N Δ s u).state = s := by
      unfold coreRule
      rw [hd]
    rw [this]
    exact qs_refl s
  | some m0 =>
    obtain ⟨m', hm', hR⟩ := core_ok N Δ s u m0 hd hop
    unfold QS nuS
    rw [hd, hm']
    refine ⟨hR.1, fun h1 h2 => hR.2 ?_ ?_⟩
    · cases hk : m0.stk.any isR4
      · rfl
      · exact (h1 ⟨m0, rfl, (mem_iff_any _).2 hk⟩).elim
    · obtain ⟨m2, hm2, hr⟩ := h2
      rw [Option.some.injEq] at hm2
      subst hm2
      exact (mem_iff_any _).1 hr

/-- **The guarded rule.** A reply with no token operation relates the potentials. -/
theorem rule_QS (w : GraphInst) (s : ℕ) (v : LocalView w.D)
    (hop : ((dobrevProtocol w).rule s v).operation = none) :
    QS s ((dobrevProtocol w).rule s v).state := by
  change (TokensProtocolImplementation.guard s v
    (decorate w.D (coreRule w.n (delta w) s (forget v)))).operation = none at hop
  change QS s (TokensProtocolImplementation.guard s v
    (decorate w.D (coreRule w.n (delta w) s (forget v)))).state
  by_cases hg : opOK v (decorate w.D (coreRule w.n (delta w) s (forget v))).operation = true
  · rw [guard_passes _ _ _ hg] at hop ⊢
    change convOp w.D (coreRule w.n (delta w) s (forget v)).op = none at hop
    exact core_QS _ _ _ _ (fun bb h => by rw [h] at hop; simp [convOp, convPlace] at hop)
  · rw [(guard_fires_keeps_state _ _ _ (by simpa using hg)).1]
    exact qs_refl s

/-- On a frozen board the chosen token operation is `none`. -/
theorem chosen_none {w : GraphInst} {k : ℕ} {r0 r : Resources w k} {i : Fin k} {x : Fin w.n}
    {op : Option (Bool × Place w.D)} (hc : Chosen r0 r i x op) (h : r.places = r0.places) :
    op = none := by
  rcases op with _ | ⟨_ | _, p⟩
  · rfl
  · simp only [Chosen] at hc
    obtain ⟨_, _, hp, rfl⟩ := hc
    have := congrFun h (x, p)
    simp only [replace, Function.update_self] at this
    omega
  · simp only [Chosen] at hc
    obtain ⟨_, _, rfl⟩ := hc
    have := congrFun h (x, p)
    simp only [replace, Function.update_self] at this
    omega

/-- The own event of an agent on a frozen board: its state is kept, or it is the state of a
reply of the rule with no token operation. -/
theorem self_step {w : GraphInst} {k : ℕ} {b : Fin w.n} {c c' : Configuration w k} {i : Fin k}
    {d : Bool} (hs : Step b (dobrevProtocol w) c c' i d)
    (hpl : c'.resources.places = c.resources.places) :
    c'.agents.state i = c.agents.state i ∨ ∃ v : LocalView w.D,
      ((dobrevProtocol w).rule (c.agents.state i) v).operation = none ∧
      c'.agents.state i = ((dobrevProtocol w).rule (c.agents.state i) v).state := by
  cases hs with
  | delay => exact Or.inl rfl
  | node _ r _ hc _ =>
    rw [compute_resources] at hpl
    exact Or.inr ⟨localView c i, chosen_none hc hpl, by rw [compute_state, Function.update_self]⟩
  | arrival _ p tail _ _ _ r hc _ =>
    rw [compute_resources] at hpl
    have h0 := chosen_none hc hpl
    rw [delivered_state] at h0
    refine Or.inr ⟨localView (delivered c b i p) i, h0, ?_⟩
    rw [compute_state, Function.update_self, delivered_state]
  | death _ p _ _ _ _ => exact Or.inl (congrFun (delivered_state c b i p) i)

/-- An event of another agent keeps the state of `i`. -/
theorem other_state {w : GraphInst} {k : ℕ} {b : Fin w.n} {P : TokenPlaces.Protocol w}
    {c d : Configuration w k} {j i : Fin k} {death : Bool} (hs : Step b P c d j death)
    (hij : j ≠ i) : d.agents.state i = c.agents.state i := by
  cases hs with
  | delay => rfl
  | node j' r _ _ _ => rw [compute_state, Function.update_of_ne (Ne.symm hij)]
  | arrival j' p tail _ _ _ r _ _ =>
    rw [compute_state, Function.update_of_ne (Ne.symm hij), delivered_state]
  | death _ p _ _ _ _ => exact congrFun (delivered_state c b _ p) i

/-- **Lemma 14 (p. 43), R4 part: R4 entries lower a potential on a frozen board.** For a graph
instance `w`, a black hole `b ≠ w.h` and a team of `delta w + 1` agents running `dobrevProtocol w`,
there is a potential `ν c i : ℕ` (here `nuS` of the state of agent `i`) such that, on every
reachable configuration `c` and every event `Step b _ c c' j d` (of any agent `j`, death or not)
that leaves all token places unchanged, `ν c' i ≤ ν c i`, and `ν c' i < ν c i` when the state of
`i` did not decode to a memory with `r4fin` on its stack before and does after (agent `i` enters
R4). Neither the reachability hypothesis nor `hb : b ≠ w.h` is used: the potential depends
only on the state of `i`, and the argument holds for every black-hole position. Proof: other agents' events keep `i`'s state
(`other_state`); `i`'s own event keeps it or applies the rule with no token operation
(`self_step`, via `chosen_none`), which gives `QS` by `rule_QS`. -/
theorem dobrev_r4_entry_potential (w : GraphInst) (b : Fin w.n) (hb : b ≠ w.h) :
    ∃ ν : Configuration w (delta w + 1) → Fin (delta w + 1) → ℕ,
      ∀ (c c' : Configuration w (delta w + 1)) (j i : Fin (delta w + 1)) (d : Bool),
        Reachable b (dobrevProtocol w) c → Step b (dobrevProtocol w) c c' j d →
        c'.resources.places = c.resources.places →
        ν c' i ≤ ν c i ∧
        ((¬ ∃ m : Mem, Encodable.decode (α := Mem) (c.agents.state i) = some m ∧ Fr.r4fin ∈ m.stk) →
          (∃ m : Mem, Encodable.decode (α := Mem) (c'.agents.state i) = some m ∧ Fr.r4fin ∈ m.stk) →
          ν c' i < ν c i) := by
  refine ⟨fun c i => nuS (c.agents.state i), ?_⟩
  intro c c' j i d _ hs hpl
  suffices hQ : QS (c.agents.state i) (c'.agents.state i) from hQ
  by_cases hij : j = i
  · subst hij
    rcases self_step hs hpl with h | ⟨v, hop, h⟩
    · rw [h]; exact qs_refl _
    · rw [h]; exact rule_QS w _ v hop
  · rw [other_state hs hij]
    exact qs_refl _

end MobilityMatters.Survey.BlackHoleSearch.TokensLivelockR4Entry
