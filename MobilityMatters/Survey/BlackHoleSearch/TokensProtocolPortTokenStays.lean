module

public import MobilityMatters.Survey.BlackHoleSearch.Shared.Helpers15

@[expose] public section

/-!
# Dobrev token protocol: a token on a port into the black hole is never removed (hub #3130 split)

Source: Dobrev, Flocchini, Královič, Santoro, *Exploring an unknown dangerous graph using tokens*,
TCS 472 (2013) 28–45: R1 cautious step (p. 32: the token put on the link is removed by its owner
after it returns over the link), proof of Lemma 9 (p. 40: the link into Bh stays marked by the token
of the agent that died on it). Protocol `TokensProtocolImplementation.dobrevProtocol w` (hub #16 as
repaired by #3112) in the native semantics of TokenPlaces.lean, any team size. In the implementation
port tokens are put only by `cs0` and taken only by `cs2` (after `cs1` came back over the link).

| source | Lean name | status |
|---|---|---|
| p. 32 R1, p. 40 Lemma 9: no step removes a token from a port whose link leads into Bh | `dobrev_bh_port_token_stays` | PROVED |
| p. 32 R1 (only the cautious step `cs0`/`cs1`/`cs2` touches port tokens; `cs1`/`cs2` sit only on top of the stack) | `step1_exOK`, `exec_exOK`, `genRule_noC`, `genRule_cs1`, `genRule_cs2` | PROVED |
| p. 32 R1: `cs2 l` runs at the node the agent left by `cs0 l`, after returning alive over that link | `AgInv`, `Inv`, `own_step`, `step_inv`, `inv_initial`, `reachable_inv` | PROVED (invariant on every `Reachable` configuration, any team size) |

Proof: a memory invariant over decoded states (`AgInv`): `cs1`/`cs2` frames occur only on top of
the stack; with `cs1 l` on top the agent is dead or in transit through port `l` of its node; with
`cs2 l` on top an agent at node `x` has `nbr x l ≠ Bh`, and one in transit through `e` has
`nbr (nbr x e) l ≠ Bh`. The only frame that takes a port token is `cs2` (all other takes are at a
centre), so a take from a port into Bh never happens; puts only add tokens. The guard's hold keeps
the old state (`guard_fires_keeps_state`), and R4 is inhibited while `cs1`/`cs2` is on the stack.
-/

namespace MobilityMatters.Survey.BlackHoleSearch.TokensProtocolPortTokenStays
open MobilityMatters.Assemble.BlackHole
open MobilityMatters.Papers.BlackHoleModel hiding Protocol
open TokenPlaces TokensProtocolImplementation

/-- The frames of the cautious step that are in flight over a link (`cs1`, `cs2`). -/
def isC : Fr → Bool
  | .cs1 _ _ => true
  | .cs2 _ _ => true
  | _ => false

/-- A stack without `cs1`/`cs2` frames. -/
def NoC (s : List Fr) : Prop := s.all (fun f => !isC f) = true

/-- What a frame other than `cs1`/`cs2` may return from a stack without such frames. -/
def ExOK : Res → Prop
  | .ctl m' => NoC m'.stk
  | .fin _ m' => NoC m'.stk
  | .act o a _ m' => (NoC m'.stk ∧ ∀ l, o ≠ some (false, some l)) ∨
      (∃ l ini rest, o = some (true, some l) ∧ a = .go l ∧ m'.stk = .cs1 l ini :: rest ∧ NoC rest)

/-- One frame `fr` other than `cs1`/`cs2` (`hfr`), run over a stack below it without such frames
(`hm`), has a result allowed by `ExOK`: no `cs1`/`cs2` on the new stack and no take from a port,
or the put on a port `l` with the move through `l` and `cs1 l` pushed on top. The proof checks
every frame of `step1`. It is the step of the induction in `exec_exOK`. -/
theorem step1_exOK (N Δ : ℕ) (v : NView) (m : Mem) (fr : Fr) (hfr : isC fr = false)
    (hm : NoC m.stk) : ExOK (step1 N Δ v m fr) := by
  unfold NoC at hm
  cases fr <;> simp only [isC] at hfr <;> simp only [step1] <;>
    (repeat' split) <;> simp_all [ExOK, NoC, push, isC, addNode, addQuasi]


/-- Running frames from a stack without `cs1`/`cs2` gives a result allowed by `ExOK`, for every
fuel `f`. Induction on the fuel: with no fuel or an empty stack the agent waits without an
operation; otherwise `step1_exOK` covers the top frame, and a `.ctl` result continues with a stack
that again has no `cs1`/`cs2`. Used in `genRule_noC`. -/
theorem exec_exOK (N Δ : ℕ) (v : NView) : ∀ (f : ℕ) (m : Mem), NoC m.stk → ExOK (exec N Δ v f m)
  | 0, m, hm => by simp [exec, ExOK, hm]
  | f + 1, m, hm => by
    unfold exec
    split
    · simp_all [ExOK, NoC]
    · rename_i fr rest hstk
      have h2 : isC fr = false ∧ NoC rest := by
        unfold NoC at hm ⊢; rw [hstk] at hm; simpa using hm
      have := step1_exOK N Δ v { m with stk := rest } fr h2.1 h2.2
      split
      · rename_i m' hm'
        rw [hm'] at this
        exact exec_exOK N Δ v f m' this
      · rename_i r _
        exact this

/-- With `cs1 l` on top, `exec` (fuel 256, as in `coreRule`) requests no operation, moves through
the entry port `entryN v` and replaces the top frame by `cs2 l`. Nothing is assumed about the
rest of the stack. Used in `genRule_cs1`. -/
theorem exec_cs1 (N Δ : ℕ) (v : NView) (m : Mem) (l : ℕ) (ini : Bool) (rest : List Fr)
    (h : m.stk = .cs1 l ini :: rest) :
    exec N Δ v 256 m = .act none (.go (entryN v)) [] { m with stk := .cs2 l ini :: rest } := by
  rw [show (256 : ℕ) = 255 + 1 from rfl]
  simp [exec, h, step1, push]

/-- With `cs2 l` on top and no `cs1`/`cs2` below it (`hr`), `exec` (fuel 256, as in `coreRule`)
requests a take from port `l` and waits, and the new stack has no `cs1`/`cs2`. The legality of
the take is checked later, by `guard`. Used in `genRule_cs2`. -/
theorem exec_cs2 (N Δ : ℕ) (v : NView) (m : Mem) (l : ℕ) (ini : Bool) (rest : List Fr)
    (h : m.stk = .cs2 l ini :: rest) (hr : NoC rest) :
    ∃ m', exec N Δ v 256 m = .act (some (false, some l)) .wait [] m' ∧ NoC m'.stk := by
  rw [show (256 : ℕ) = 255 + 1 from rfl]
  simp only [exec, h, step1]
  refine ⟨_, rfl, ?_⟩
  unfold NoC at hr ⊢
  split <;> (try split) <;> simp_all [push, isC]

-- `arrive_stk` is shared (Shared/Helpers15); re-exported for `TokensProtocolLinkTakeFrame`, which
-- uses `TokensProtocolPortTokenStays.arrive_stk`.
export MobilityMatters.Survey.BlackHoleSearch.TokensProtocolImplementation (arrive_stk)

/-- The automatic trigger of R4 either keeps the control stack, or it fires; then R4 was not
inhibited on the old stack and the new stack has no `cs1`/`cs2` frame. -/
theorem r4auto_stk (v : NView) (m : Mem) :
    (r4auto v m).stk = m.stk ∨ (inhibit m.stk = false ∧ NoC (r4auto v m).stk) := by
  unfold r4auto
  split
  · rename_i h
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
    right; exact ⟨h.2, by simp [NoC, isC]⟩
  · left; rfl


/-- An operation that is not a take from a port. -/
def NotPortTake {D : ℕ} (o : Option (Bool × Place D)) : Prop := ∀ q, o ≠ some (false, some q)

/-- If the core operation `o` is not a take from a port, neither is its typed form `convOp D o`.
(`convOp` drops an operation on a port `≥ D` and otherwise keeps its kind and place.) Used in
`genRule_noC`. -/
theorem convOp_notPortTake (D : ℕ) (o : Option (Bool × Option ℕ))
    (h : ∀ l, o ≠ some (false, some l)) : NotPortTake (convOp D o) := by
  intro q hq
  rcases o with _ | ⟨bb, _ | l⟩
  · simp [convOp] at hq
  · simp [convOp, convPlace] at hq
  · simp only [convOp, convPlace] at hq
    split_ifs at hq with hl
    · simp only [Option.some.injEq, Prod.mk.injEq] at hq
      obtain ⟨rfl, -⟩ := hq
      exact h l rfl

/-- If the typed form of a take from port `l` is a take from `q : Fin D`, then `q` is the port
`l`. Used in `genRule_cs2`. -/
theorem convOp_take (D : ℕ) (l : ℕ) (q : Fin D)
    (h : convOp D (some (false, some l)) = some (false, some q)) : q.val = l := by
  simp only [convOp, convPlace] at h
  split_ifs at h with hl
  · simp only [Option.some.injEq, Prod.mk.injEq, Option.some.injEq] at h
    rw [← h.2]

/-- The preparation of a computational step, `arrive` and then `r4auto`, keeps a stack free of
`cs1`/`cs2` frames, whether or not R4 fires. Used in `genRule_noC`. -/
theorem prep_noC (u : NView) (m0 : Mem) (h : NoC m0.stk) : NoC (r4auto u (arrive u m0)).stk := by
  rcases r4auto_stk u (arrive u m0) with h1 | h1
  · rw [h1, arrive_stk]; exact h
  · exact h1.2

/-- If a `cs1` or `cs2` frame is on top (`hc`, `h`), the preparation of a computational step keeps
the whole stack: `inhibit` is true on it, so `r4auto` does not fire. Used in `genRule_cs1` and
`genRule_cs2`. -/
theorem prep_top (u : NView) (m0 : Mem) (fr : Fr) (rest : List Fr) (hc : isC fr = true)
    (h : m0.stk = fr :: rest) : (r4auto u (arrive u m0)).stk = fr :: rest := by
  rcases r4auto_stk u (arrive u m0) with h1 | h1
  · rw [h1, arrive_stk]; exact h
  · exfalso
    have := h1.1
    rw [arrive_stk, h] at this
    cases fr <;> simp [isC] at hc <;> simp [inhibit] at this

/-- Decoding the code of a memory returns that memory (`Encodable.encodek`). It turns the encoded
state of a reply back into the memory that the invariant speaks about. -/
theorem decode_encode (m : Mem) : Encodable.decode (α := Mem) (Encodable.encode m) = some m :=
  Encodable.encodek m

/-- The two outcomes of the legality guard. Either the reply `r` passes unchanged and its
operation is legal on the view `v`, or the guard holds: the state stays `s`, there is no
operation and the agent waits. (The wait set of a held reply is not described here.) -/
theorem guard_cases {D : ℕ} (s : ℕ) (v : LocalView D) (r : GReply D) :
    (TokensProtocolImplementation.guard s v r = r ∧ opOK v r.operation = true) ∨
    ((TokensProtocolImplementation.guard s v r).state = s ∧
      (TokensProtocolImplementation.guard s v r).operation = none ∧
      (TokensProtocolImplementation.guard s v r).action = .wait) := by
  by_cases h : opOK v r.operation = true
  · exact Or.inl ⟨guard_passes s v r h, h⟩
  · exact Or.inr (guard_fires_keeps_state s v r (by simpa using h))

/-- The generic rule on a state whose stack has no `cs1`/`cs2` frame. -/
theorem genRule_noC (N Δ D s : ℕ) (v : LocalView D) (m0 : Mem)
    (hd : Encodable.decode (α := Mem) s = some m0) (hm : NoC m0.stk) :
    let R := genRule N Δ D s v
    (R.state = s ∧ R.operation = none ∧ R.action = .wait) ∨
    (∃ m', Encodable.decode (α := Mem) R.state = some m' ∧ NoC m'.stk ∧ NotPortTake R.operation) ∨
    (∃ m' l ini rest, Encodable.decode (α := Mem) R.state = some m' ∧ m'.stk = .cs1 l ini :: rest ∧
      NoC rest ∧ NotPortTake R.operation ∧ ∀ hl : l < D, R.action = .go ⟨l, hl⟩ ∧ l < v.degree) := by
  intro R
  have hR : R = TokensProtocolImplementation.guard s v (decorate D (coreRule N Δ s (forget v))) := rfl
  have hE := exec_exOK N Δ (forget v) 256 _ (prep_noC (forget v) m0 hm)
  generalize hx : exec N Δ (forget v) 256 (r4auto (forget v) (arrive (forget v) m0)) = E at hE
  have hG := guard_cases s v (decorate D (coreRule N Δ s (forget v)))
  rw [← hR] at hG
  rcases hG with ⟨hG, hok⟩ | hG
  swap
  · exact Or.inl hG
  right
  rw [hG]
  rcases E with ⟨o, a, wf, m'⟩ | m' | ⟨g, m'⟩
  · rcases hE with ⟨hn, ho⟩ | ⟨l, ini, rest, rfl, rfl, hst, hr⟩
    · cases a with
      | wait =>
        have hc : coreRule N Δ s (forget v) = ⟨o, Encodable.encode m', .wait, wf, none⟩ := by
          simp only [coreRule, hd, hx]
        rw [hc]; left; exact ⟨m', decode_encode _, hn, convOp_notPortTake D o ho⟩
      | go p =>
        by_cases hp : p < (forget v).degree
        · have hc : coreRule N Δ s (forget v) =
              ⟨o, Encodable.encode { m' with pending := some p }, .go p, wf, none⟩ := by
            simp only [coreRule, hd, hx, hp, ↓reduceIte]
          rw [hc]; left; exact ⟨_, decode_encode _, hn, convOp_notPortTake D o ho⟩
        · have hc : coreRule N Δ s (forget v) = ⟨o, Encodable.encode m', .wait, wf, none⟩ := by
            simp only [coreRule, hd, hx, hp, ↓reduceIte]
          rw [hc]; left; exact ⟨m', decode_encode _, hn, convOp_notPortTake D o ho⟩
    · by_cases hp : l < (forget v).degree
      · have hc : coreRule N Δ s (forget v) =
            ⟨some (true, some l), Encodable.encode { m' with pending := some l }, .go l, wf, none⟩ := by
          simp only [coreRule, hd, hx, hp, ↓reduceIte]
        rw [hc] at hok ⊢
        right
        refine ⟨_, l, ini, rest, decode_encode _, hst, hr,
          convOp_notPortTake D (some (true, some l)) (by simp), ?_⟩
        intro hl
        simp only [decorate, hl, ↓reduceDIte]
        exact ⟨trivial, by simpa [forget] using hp⟩
      · have hc : coreRule N Δ s (forget v) =
            ⟨some (true, some l), Encodable.encode m', .wait, wf, none⟩ := by
          simp only [coreRule, hd, hx, hp, ↓reduceIte]
        rw [hc] at hok ⊢
        right
        refine ⟨m', l, ini, rest, decode_encode _, hst, hr, convOp_notPortTake D (some (true, some l)) (by simp), ?_⟩
        intro hl
        exfalso
        simp [decorate, convOp, convPlace, hl, opOK, placeOK] at hok
        exact hp (by simpa [forget] using hok.1.1)
  · have hc : coreRule N Δ s (forget v) = ⟨none, Encodable.encode m', .wait, [], none⟩ := by
      simp only [coreRule, hd, hx]
    rw [hc]
    left
    exact ⟨m', decode_encode _, hE, by simp [NotPortTake, decorate, convOp]⟩
  · have hc : coreRule N Δ s (forget v) = ⟨none, Encodable.encode m', .stop, [], some g⟩ := by
      simp only [coreRule, hd, hx]
    rw [hc]
    left
    exact ⟨m', decode_encode _, hE, by simp [NotPortTake, decorate, convOp]⟩

/-- The generic rule on a state with `cs1 l` on top: no operation, back through the entry port. -/
theorem genRule_cs1 (N Δ D s : ℕ) (v : LocalView D) (m0 : Mem)
    (hd : Encodable.decode (α := Mem) s = some m0) (l : ℕ) (ini : Bool) (rest : List Fr)
    (hst : m0.stk = .cs1 l ini :: rest) :
    let R := genRule N Δ D s v
    R.operation = none ∧ ∃ m', Encodable.decode (α := Mem) R.state = some m' ∧
      m'.stk = .cs2 l ini :: rest ∧ ∀ e : Fin D, v.entry = some e → e.val < v.degree → R.action = .go e := by
  intro R
  have hR : R = TokensProtocolImplementation.guard s v (decorate D (coreRule N Δ s (forget v))) := rfl
  have hp := prep_top (forget v) m0 (.cs1 l ini) rest rfl hst
  have hx := exec_cs1 N Δ (forget v) _ l ini rest hp
  by_cases he : entryN (forget v) < (forget v).degree
  · have hc : coreRule N Δ s (forget v) = ⟨none, Encodable.encode
        { r4auto (forget v) (arrive (forget v) m0) with stk := Fr.cs2 l ini :: rest, pending := some (entryN (forget v)) },
          .go (entryN (forget v)), [], none⟩ := by
      simp only [coreRule, hd, hx, he, ↓reduceIte]
    rw [hc, guard_passes _ _ _ (by simp [decorate, convOp, opOK])] at hR
    rw [hR]
    refine ⟨by simp [decorate, convOp], _, decode_encode _, rfl, ?_⟩
    intro e hev hlt
    have : entryN (forget v) = e.val := by simp [entryN, forget, hev]
    simp only [decorate]
    rw [this]; simp [e.isLt]
  · have hc : coreRule N Δ s (forget v) = ⟨none, Encodable.encode
        { r4auto (forget v) (arrive (forget v) m0) with stk := Fr.cs2 l ini :: rest },
          .wait, [], none⟩ := by
      simp only [coreRule, hd, hx, he, ↓reduceIte]
    rw [hc, guard_passes _ _ _ (by simp [decorate, convOp, opOK])] at hR
    rw [hR]
    refine ⟨by simp [decorate, convOp], _, decode_encode _, rfl, ?_⟩
    intro e hev hlt
    exfalso; apply he
    simpa [entryN, forget, hev] using hlt

/-- The generic rule on a state with `cs2 l` on top: hold, or take from port `l` (or nothing). -/
theorem genRule_cs2 (N Δ D s : ℕ) (v : LocalView D) (m0 : Mem)
    (hd : Encodable.decode (α := Mem) s = some m0) (l : ℕ) (ini : Bool) (rest : List Fr)
    (hst : m0.stk = .cs2 l ini :: rest) (hr : NoC rest) :
    let R := genRule N Δ D s v
    (R.state = s ∧ R.operation = none ∧ R.action = .wait) ∨
    (∃ m', Encodable.decode (α := Mem) R.state = some m' ∧ NoC m'.stk ∧
      ∀ q, R.operation = some (false, some q) → q.val = l) := by
  intro R
  have hR : R = TokensProtocolImplementation.guard s v (decorate D (coreRule N Δ s (forget v))) := rfl
  have hp := prep_top (forget v) m0 (.cs2 l ini) rest rfl hst
  obtain ⟨m', hx, hn⟩ := exec_cs2 N Δ (forget v) _ l ini rest hp hr
  have hc : coreRule N Δ s (forget v) =
      ⟨some (false, some l), Encodable.encode m', .wait, [], none⟩ := by
    simp only [coreRule, hd, hx]
  rw [hc] at hR
  have hG := guard_cases s v (decorate D ⟨some (false, some l), Encodable.encode m', .wait, [], none⟩)
  rw [← hR] at hG
  rcases hG with ⟨hG, -⟩ | hG
  · right
    rw [hG]
    exact ⟨m', decode_encode _, hn, fun q hq => convOp_take D l q hq⟩
  · exact Or.inl hG

/-- The memory invariant of one agent (its state, status and node). -/
def AgInv (w : GraphInst) (b : Fin w.n) (s : ℕ) (st : Status w.D) (x : Fin w.n) : Prop :=
  ∀ m, Encodable.decode (α := Mem) s = some m →
    NoC m.stk.tail ∧
    (∀ l ini rest (hl : l < w.D), m.stk = .cs1 l ini :: rest →
      st = .dead ∨ (st = .transit ⟨l, hl⟩ ∧ l < w.G.degree x)) ∧
    (∀ l ini rest (hl : l < w.D), m.stk = .cs2 l ini :: rest →
      (st = .here → w.G.nbr x ⟨l, hl⟩ ≠ b) ∧
      (∀ e, st = .transit e → e.val < w.G.degree x ∧ w.G.nbr (w.G.nbr x e) ⟨l, hl⟩ ≠ b))

/-- The tail of a stack without `cs1`/`cs2` frames has none either. Used in `agInv_noC` for the
first clause of `AgInv`. -/
theorem noC_tail_of_noC {s : List Fr} (h : NoC s) : NoC s.tail := by
  cases s with
  | nil => exact h
  | cons f t => unfold NoC at h ⊢; simp only [List.all_cons, Bool.and_eq_true] at h; exact h.2

/-- A stack without `cs1`/`cs2` frames does not have such a frame on top. Used in `agInv_noC` to
make the `cs1` and `cs2` clauses of `AgInv` vacuous. -/
theorem noC_top {s : List Fr} (h : NoC s) (fr : Fr) (rest : List Fr) (hc : isC fr = true)
    (he : s = fr :: rest) : False := by
  subst he; unfold NoC at h; simp only [List.all_cons, Bool.and_eq_true] at h; simp [hc] at h

/-- If the state `s` decodes to a memory whose stack has no `cs1`/`cs2` frame, then `AgInv` holds
for every status `st` and every node `x`. Used in `inv_initial` and in the cases of `own_step`
whose new stack has no such frame. -/
theorem agInv_noC (w : GraphInst) (b : Fin w.n) (s : ℕ) (st : Status w.D) (x : Fin w.n) (m : Mem)
    (hd : Encodable.decode (α := Mem) s = some m) (hn : NoC m.stk) : AgInv w b s st x := by
  intro m' hm'
  rw [hd] at hm'; cases hm'
  refine ⟨noC_tail_of_noC hn, ?_, ?_⟩
  · intro l ini rest hl he; exact (noC_top hn _ rest rfl he).elim
  · intro l ini rest hl he; exact (noC_top hn _ rest rfl he).elim

/-- A move through an existing port `e` of `y` (`he`) puts the agent in transit on `e`. For a port
that does not exist, `afterAct` would leave it at the node. -/
theorem afterAct_go {w : GraphInst} (y : Fin w.n) (e : Fin w.D) (he : e.val < w.G.degree y) :
    afterAct (net w.G) y (.go e) = .transit e := by
  simp [afterAct, net, he]

/-- One computational step of the agent at node `y` keeps its invariant and never takes a
token from a port of `y` whose link leads into the black hole. -/
theorem own_step (w : GraphInst) (b : Fin w.n) (s : ℕ) (v : LocalView w.D) (y : Fin w.n)
    (hdeg : v.degree = w.G.degree y)
    (hpre : ∀ m, Encodable.decode (α := Mem) s = some m → NoC m.stk.tail ∧
      (∀ l ini rest (hl : l < w.D), m.stk = .cs1 l ini :: rest →
        ∃ e, v.entry = some e ∧ e.val < w.G.degree y ∧ w.G.nbr (w.G.nbr y e) ⟨l, hl⟩ ≠ b) ∧
      (∀ l ini rest (hl : l < w.D), m.stk = .cs2 l ini :: rest → w.G.nbr y ⟨l, hl⟩ ≠ b)) :
    AgInv w b (genRule w.n (delta w) w.D s v).state
        (afterAct (net w.G) y (genRule w.n (delta w) w.D s v).action) y ∧
      ∀ q : Fin w.D, (genRule w.n (delta w) w.D s v).operation = some (false, some q) →
        w.G.nbr y q ≠ b := by
  rcases hd : Encodable.decode (α := Mem) s with _ | m0
  · have hc : coreRule w.n (delta w) s (forget v) = ⟨none, s, .wait, [], none⟩ := by
      simp only [coreRule, hd]
    have hR : genRule w.n (delta w) w.D s v =
        decorate w.D (coreRule w.n (delta w) s (forget v)) := by
      unfold genRule; rw [hc]; exact guard_passes _ _ _ (by simp [decorate, convOp, opOK])
    rw [hR, hc]
    refine ⟨?_, ?_⟩
    · intro m hm; simp [decorate] at hm; rw [hd] at hm; cases hm
    · intro q hq; simp [decorate, convOp] at hq
  obtain ⟨htail, hpre1, hpre2⟩ := hpre m0 hd
  -- the three shapes of the stack
  have hshape : NoC m0.stk ∨ (∃ l ini rest, m0.stk = .cs1 l ini :: rest ∧ NoC rest) ∨
      (∃ l ini rest, m0.stk = .cs2 l ini :: rest ∧ NoC rest) := by
    rcases hst : m0.stk with _ | ⟨fr, rest⟩
    · left; simp [NoC]
    · rw [hst] at htail
      cases fr <;> first
        | exact Or.inr (Or.inl ⟨_, _, rest, rfl, htail⟩)
        | exact Or.inr (Or.inr ⟨_, _, rest, rfl, htail⟩)
        | (left; unfold NoC at htail ⊢; simpa [isC] using htail)
  rcases hshape with hn | ⟨l, ini, rest, hst, hr⟩ | ⟨l, ini, rest, hst, hr⟩
  · rcases genRule_noC w.n (delta w) w.D s v m0 hd hn with ⟨h1, h2, h3⟩ | ⟨m', h1, h2, h3⟩ |
      ⟨m', l, ini, rest, h1, h2, h3, h4, h5⟩
    · rw [h1, h2, h3]
      exact ⟨agInv_noC w b s _ y m0 hd hn, by simp⟩
    · exact ⟨agInv_noC w b _ _ y m' h1 h2, fun q hq => (h3 q hq).elim⟩
    · refine ⟨?_, fun q hq => (h4 q hq).elim⟩
      intro m'' hm''
      rw [h1] at hm''; cases hm''
      refine ⟨by rw [h2]; exact h3, ?_, ?_⟩
      · intro l' ini' rest' hl he
        rw [h2] at he
        simp only [List.cons.injEq, Fr.cs1.injEq] at he
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := he
        obtain ⟨ha, hlt⟩ := h5 hl
        rw [ha, hdeg] at *
        exact Or.inr ⟨afterAct_go y _ hlt, hlt⟩
      · intro l' ini' rest' hl he
        rw [h2] at he; simp at he
  · obtain ⟨h1, m', h2, h3, h4⟩ := genRule_cs1 w.n (delta w) w.D s v m0 hd l ini rest hst
    refine ⟨?_, fun q hq => by rw [h1] at hq; simp at hq⟩
    intro m'' hm''
    rw [h2] at hm''; cases hm''
    refine ⟨by rw [h3]; exact hr, ?_, ?_⟩
    · intro l' ini' rest' hl he; rw [h3] at he; simp at he
    · intro l' ini' rest' hl he
      rw [h3] at he
      simp only [List.cons.injEq, Fr.cs2.injEq] at he
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := he
      obtain ⟨e, hev, helt, hne⟩ := hpre1 _ _ _ hl hst
      have ha := h4 e hev (by rw [hdeg]; exact helt)
      rw [ha, afterAct_go y e helt]
      refine ⟨fun h => by simp at h, ?_⟩
      intro e' he'
      simp only [Status.transit.injEq] at he'
      subst he'
      exact ⟨helt, hne⟩
  · rcases genRule_cs2 w.n (delta w) w.D s v m0 hd l ini rest hst hr with ⟨h1, h2, h3⟩ | ⟨m', h1, h2, h3⟩
    · rw [h1, h2, h3]
      refine ⟨?_, by simp⟩
      intro m'' hm''
      rw [hd] at hm''; cases hm''
      refine ⟨htail, ?_, ?_⟩
      · intro l' ini' rest' hl he; rw [hst] at he; simp at he
      · intro l' ini' rest' hl he
        refine ⟨fun _ => hpre2 l' ini' rest' hl he, ?_⟩
        intro e he'; simp [afterAct] at he'
    · refine ⟨agInv_noC w b _ _ y m' h1 h2, ?_⟩
      intro q hq
      have hql := h3 q hq
      have := hpre2 l ini rest (hql ▸ q.isLt) hst
      convert this using 2
      exact Fin.ext hql

/-- The invariant of a configuration: every agent satisfies `AgInv`. -/
def Inv {w : GraphInst} {k : ℕ} (b : Fin w.n) (c : Configuration w k) : Prop :=
  ∀ i, AgInv w b (c.agents.state i) (c.agents.status i) (c.agents.pos i)

/-- `compute` acts on the agents exactly by `actStep` with the state and action of the reply `a`.
Used in the node and arrival cases of `step_inv`. -/
theorem compute_agents {w : GraphInst} {k : ℕ} (c : Configuration w k) (i : Fin k)
    (r : Resources w k) (a : Reply w) :
    (compute c i r a).agents =
      actStep (net w.G) ⟨fun _ => 0, (), fun _ _ => (a.state, (), a.action)⟩ c.agents i := by
  unfold compute
  split <;> (try split) <;> rfl

/-- Let the resources change from `r0` to `r` by the operation `op` of agent `i` at node `y`
(`hc`), where `op` is not a take from a port of `y` whose link leads to `b` (`hop`). Then a port
`p` of a node `x` whose link leads to `b` (`hbh`) and that holds a token (`hpl`) still holds one.
Cases: without an operation nothing changes, a take concerns a place other than `(x, p)`, and a
put never lowers a count. Used in the node and arrival cases of `step_inv`. -/
theorem chosen_keeps {w : GraphInst} {k : ℕ} (b : Fin w.n) (r0 r : Resources w k) (i : Fin k)
    (y : Fin w.n) (op : Option (Bool × Place w.D)) (hc : Chosen r0 r i y op)
    (hop : ∀ q : Fin w.D, op = some (false, some q) → w.G.nbr y q ≠ b)
    (x : Fin w.n) (p : Fin w.D) (hbh : w.G.nbr x p = b) (hpl : 0 < r0.places (x, some p)) :
    0 < r.places (x, some p) := by
  classical
  rcases op with _ | ⟨_ | _, pl⟩
  · have hr : r = r0 := hc
    rw [hr]; exact hpl
  · obtain ⟨_, _, _, rfl⟩ := hc
    simp only [replace]
    by_cases hz : (x, some p) = (y, pl)
    · exfalso
      simp only [Prod.mk.injEq] at hz
      obtain ⟨rfl, rfl⟩ := hz
      exact hop p rfl hbh
    · rw [Function.update_of_ne hz]; exact hpl
  · obtain ⟨_, _, rfl⟩ := hc
    simp only [replace]
    by_cases hz : (x, some p) = (y, pl)
    · rw [hz, Function.update_self]; omega
    · rw [Function.update_of_ne hz]; exact hpl

/-- The invariant holds in the initial configuration of the protocol: the stack of the initial
memory `mem0` is `[ini0]`, which has no `cs1`/`cs2` frame. Base case of `reachable_inv`. -/
theorem inv_initial {w : GraphInst} {k : ℕ} (b : Fin w.n) :
    Inv b (initial w k (dobrevProtocol w)) := by
  intro i
  exact agInv_noC w b _ _ _ mem0 (decode_encode mem0) (by simp [NoC, mem0, isC])

/-- One step of any kind from a configuration satisfying `Inv` keeps `Inv`, and it leaves a token
on every port that held one and whose link leads to `b`. Cases:
* delay: nothing changes;
* node: `own_step` at the node of `i`; its status is `.here`, so `cs1` is not on top;
* arrival: `own_step` at the far node. If `cs1 l` is on top, `i` came through port `l`, so the
  link back over its entry port and then `l` leads to the far node, which is not `b` (`safe`);
* death: the dead agent satisfies `AgInv`, and no place changes.

The first part is the step of `reachable_inv`, the second gives `dobrev_bh_port_token_stays`. -/
theorem step_inv {w : GraphInst} {k : ℕ} (b : Fin w.n) {c d : Configuration w k} {i : Fin k}
    {dth : Bool} (hc : Inv b c) (hs : Step b (dobrevProtocol w) c d i dth) :
    Inv b d ∧ ∀ (x : Fin w.n) (p : Fin w.D), w.G.nbr x p = b →
      0 < c.resources.places (x, some p) → 0 < d.resources.places (x, some p) := by
  cases hs with
  | delay _ _ _ => exact ⟨hc, fun _ _ _ h => h⟩
  | node _ r en hch _ =>
    have hhere : c.agents.status i = .here := en.1
    obtain ⟨hA, hT⟩ := own_step w b (c.agents.state i) (localView c i) (c.agents.pos i) rfl (by
      intro m hm
      obtain ⟨h1, h2, h3⟩ := hc i m hm
      refine ⟨h1, ?_, ?_⟩
      · intro l ini rest hl he
        rcases h2 l ini rest hl he with h | ⟨h, _⟩ <;> rw [hhere] at h <;> cases h
      · intro l ini rest hl he
        exact (h3 l ini rest hl he).1 hhere)
    refine ⟨?_, ?_⟩
    · intro j
      simp only [compute_agents, actStep]
      by_cases hj : j = i
      · subst hj; simp only [Function.update_self]; exact hA
      · simp only [Function.update_of_ne hj]; exact hc j
    · intro x p hbh hpl
      rw [compute_resources]
      exact chosen_keeps b _ r i _ _ hch hT x p hbh hpl
  | arrival _ p tail transit fifo safe r hch _ =>
    have hag : (delivered c b i p).agents = arriveStep (net w.G) b c.agents i p := rfl
    have hag' : (delivered c b i p).agents = { c.agents with
        pos := Function.update c.agents.pos i (w.G.nbr (c.agents.pos i) p)
        entry := Function.update c.agents.entry i (some (w.G.rev (c.agents.pos i) p))
        status := Function.update c.agents.status i .here } := by
      rw [hag]; simp [arriveStep, net, safe]
    have hpos : (delivered c b i p).agents.pos i = w.G.nbr (c.agents.pos i) p := by
      rw [hag']; simp
    have hent : (delivered c b i p).agents.entry i = some (w.G.rev (c.agents.pos i) p) := by
      rw [hag']; simp
    have hst : (delivered c b i p).agents.state = c.agents.state := by rw [hag']
    obtain ⟨hA, hT⟩ := own_step w b ((delivered c b i p).agents.state i)
      (localView (delivered c b i p) i) (w.G.nbr (c.agents.pos i) p)
      (by show w.G.degree _ = _; rw [hpos]) (by
        intro m hm
        rw [hst] at hm
        obtain ⟨g1, g2, g3⟩ := hc i m hm
        refine ⟨g1, ?_, ?_⟩
        · intro l ini rest hl he
          rcases g2 l ini rest hl he with h | ⟨h, hlt⟩
          · rw [transit] at h; cases h
          · rw [transit] at h
            simp only [Status.transit.injEq] at h
            subst h
            refine ⟨_, hent, w.G.rev_valid _ _ hlt, ?_⟩
            rw [w.G.rev_spec _ _ hlt]
            exact safe
        · intro l ini rest hl he
          exact ((g3 l ini rest hl he).2 p transit).2)
    refine ⟨?_, ?_⟩
    · intro j
      simp only [compute_agents, actStep]
      by_cases hj : j = i
      · subst hj; simp only [Function.update_self]; rw [hpos]; exact hA
      · simp only [Function.update_of_ne hj]
        rw [hag']; simp only [Function.update_of_ne hj]; exact hc j
    · intro x q hbh hpl
      rw [compute_resources]
      exact chosen_keeps b _ r i _ _ hch hT x q hbh hpl
  | death _ p tail transit fifo black =>
    have hag : (destroy c b i p).agents = { c.agents with
        status := Function.update c.agents.status i .dead } := by
      show arriveStep (net w.G) b c.agents i p = _
      simp [arriveStep, net, black]
    refine ⟨?_, fun x q _ hpl => hpl⟩
    intro j
    rw [hag]
    by_cases hj : j = i
    · subst hj
      simp only [Function.update_self]
      intro m hm
      obtain ⟨g1, -, -⟩ := hc j m hm
      refine ⟨g1, fun _ _ _ _ _ => Or.inl rfl, fun _ _ _ _ _ => ⟨fun h => absurd h (by simp), fun _ h => absurd h (by simp)⟩⟩
    · simp only [Function.update_of_ne hj]; exact hc j

/-- The invariant holds on every reachable configuration. -/
theorem reachable_inv {w : GraphInst} {k : ℕ} (b : Fin w.n) {c : Configuration w k}
    (hc : Reachable b (dobrevProtocol w) c) : Inv b c := by
  induction hc with
  | initial => exact inv_initial b
  | next _ hs ih => exact (step_inv b ih hs).1

/-- **R1 (p. 32) and Lemma 9 (p. 40).** On a reachable configuration, no step (of any kind)
empties a port of `x` whose link leads into the black hole. -/
theorem dobrev_bh_port_token_stays (w : GraphInst) (b : Fin w.n) (hb : b ≠ w.h) {k : ℕ}
    {c d : Configuration w k} {i : Fin k} {dth : Bool} (hc : Reachable b (dobrevProtocol w) c)
    (hs : Step b (dobrevProtocol w) c d i dth) {x : Fin w.n} {p : Fin w.D}
    (hp : p.val < w.G.degree x) (hbh : w.G.nbr x p = b)
    (hpl : 0 < c.resources.places (x, some p)) : 0 < d.resources.places (x, some p) := by
  -- `hb` and `hp` are not needed: the invariant holds for every black-hole position and port.
  have _ := hb
  have _ := hp
  exact (step_inv b (reachable_inv b hc) hs).2 x p hbh hpl

end MobilityMatters.Survey.BlackHoleSearch.TokensProtocolPortTokenStays
