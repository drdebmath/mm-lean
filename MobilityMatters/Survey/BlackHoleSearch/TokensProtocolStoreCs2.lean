module

public import MobilityMatters.Survey.BlackHoleSearch.TokensProtocolWaitsHome
public import MobilityMatters.Survey.BlackHoleSearch.TokensMovesSafeInv

@[expose] public section

/-!
# Dobrev token protocol: the Initialize cautious step returns from a safe storeroom (hub #3341 split)

Source: Dobrev, Flocchini, Královič, Santoro, *Exploring an unknown dangerous graph using tokens*,
TCS 472 (2013): Alg. 2 Initialize (p. 33) and R1 cautious step (p. 32): the agent at H puts its token on
link #x (x = 0, 1), goes to `Sr x`, comes back and takes the token (`cs0 x true`, `cs1`, `cs2`).
`RunsInReply` (TokensProtocolWaitsHome): in a node or arrival reply of agent `i` on a reachable
configuration, the frame interpreter runs frame `fr` on memory `m1`.

| source | Lean name | status |
|---|---|---|
| p. 33: `cs2 l true` runs after a round trip H -> Sr_l -> H, l = 0 or 1, so port l of H avoids Bh | `dobrev_cs2_ini_safe` | PROVED |
| (helper) the conclusion, as a predicate of `l` | `Pw` | DEFINED |
| (helper) normal stacks: no Initialize frame, every `cs0` directly above `exStart`/`bChk`, `abort` only above them or with no `ini1` | `isF`, `isCs0`, `isClr`, `isI1`, `headClr`, `nB`, `NS`, `step1_ns` | PROVED |
| (helper) Initialize shapes `[ini0]`, `[cs0 x true, ini1 x]`, `[ini1 x]`, `[cs1 x true, ini1 x]`, `[cs2 x true, ini1 x]` | `IR`, `Cs2P`, `RI`, `FR`, `frame_ri`, `exec_ri`, `runs_cs2` | PROVED |
| (helper) stored memories (`cs1 x true` stored with trace `[]`, pending `x`) on every reachable configuration | `Cs1Pend`, `SI`, `arrive_ri`, `r4auto_ri`, `rule_si`, `Inv2`, `inv2_step`, `inv2_reachable`, `inv2_ctx` | PROVED |
| (helper) in a reply context the agent is off Bh and `HereOK` holds; a pending move from H with empty trace | `ctx_here`, `pw_of_here` | PROVED |

Proof: frames with `ini = true` (and `ini0`) are pushed only by `ini0`, so they occur only in the
five Initialize stacks (`IR`); every other stack is normal (`NS`), and `ini1` meets `abort` only after
`cs0 x true` aborted in place (trace `[]`). The memory stored after `cs0 x true` moves has trace `[]` and
pending `x` (`x < 2 ≤ deg H`, `TokensMovesSafeInv.two_le_degree_home`); on the reply at `Sr_x` the trace
invariant (`TokensProtocolTraceSound.HereOK`) puts the agent at `nbr H x ≠ Bh`, which `cs1` carries into
the `cs2` shape (`Cs2P`), where `Runs` finds it.
-/

namespace MobilityMatters.Survey.BlackHoleSearch.TokensProtocolStoreCs2
open MobilityMatters.Assemble.BlackHole
open TokenPlaces TokensProtocolImplementation TokensProtocolWaitsHome

/-- The conclusion of `dobrev_cs2_ini_safe` for the port `l`. -/
def Pw (w : GraphInst) (b : Fin w.n) (l : ℕ) : Prop :=
  (l = 0 ∧ ∃ hq : 0 < w.D, w.G.nbr w.h ⟨0, hq⟩ ≠ b) ∨
    (l = 1 ∧ ∃ hq : 1 < w.D, w.G.nbr w.h ⟨1, hq⟩ ≠ b)

/-- Initialize frames: `ini0` and the cautious step with `ini = true`. -/
def isF : Fr → Bool
  | .ini0 => true
  | .cs0 _ ini => ini
  | .cs1 _ ini => ini
  | .cs2 _ ini => ini
  | _ => false

/-- The cautious-step frames `cs0 l ini` (R1, p. 32: put the token on port `l` and move), for either
value of `ini`. In a normal stack (`nB`) such a frame must sit directly above `exStart` or `bChk`. -/
def isCs0 : Fr → Bool
  | .cs0 _ _ => true
  | _ => false

/-- Frames that clear `abort`. -/
def isClr : Fr → Bool
  | .exStart _ _ => true
  | .bChk _ => true
  | _ => false

/-- The frames `ini1 x` (Alg. 2, p. 33: Initialize after the cautious step on port `x`); used by the
`abort` clause of `NS`. -/
def isI1 : Fr → Bool
  | .ini1 _ => true
  | _ => false

/-- The top frame of the stack clears `abort` (`isClr`: `exStart` or `bChk`); `false` on the empty
stack. -/
def headClr : List Fr → Bool
  | [] => false
  | f :: _ => isClr f

/-- A normal stack: no Initialize frame, every `cs0` directly above `exStart` or `bChk`. -/
def nB : List Fr → Bool
  | [] => true
  | f :: rest => (!isF f && (!isCs0 f || headClr rest)) && nB rest

/-- A normal memory. -/
def NS (m : Mem) : Prop :=
  nB m.stk = true ∧ (!m.abort || !(m.stk.any isI1) || headClr m.stk) = true

/-- The memory returned by a frame (an action `act`, a control step `ctl` or a termination `fin`)
is normal (`NS`). -/
def NR : Res → Prop
  | .act _ _ _ m' => NS m'
  | .ctl m' => NS m'
  | .fin _ m' => NS m'

set_option maxHeartbeats 2000000 in
/-- Normal stacks are closed under one frame: if `fr :: m.stk` satisfies `nB` and the `abort`
clause of `NS` (`hn`, `ha`), then `step1 N Δ v m fr` returns a normal memory (`NR`), for every
view `v`. No frame of a normal stack pushes an Initialize frame. -/
theorem step1_ns (N Δ : ℕ) (v : NView) (m : Mem) (fr : Fr)
    (hn : nB (fr :: m.stk) = true)
    (ha : (!m.abort || !((fr :: m.stk).any isI1) || headClr (fr :: m.stk)) = true) :
    NR (step1 N Δ v m fr) := by
  cases fr
  case scan x here prog =>
    cases here <;> cases prog <;> simp only [step1] <;> (repeat' split) <;>
      simp_all [NR, NS, push, nB, isF, isCs0, isClr, isI1, headClr]
  all_goals (simp only [step1]; (repeat' split) <;>
    simp_all [NR, NS, push, nB, isF, isCs0, isClr, isI1, headClr, addNode, addQuasi])

/-- The `cs2 x true` shape, with the conclusion for `x`. -/
def Cs2P (w : GraphInst) (b : Fin w.n) (m : Mem) : Prop :=
  ∃ x, m.stk = [.cs2 x true, .ini1 x] ∧ m.abort = false ∧ Pw w b x

/-- The Initialize stacks while the interpreter runs. -/
def IR (w : GraphInst) (b : Fin w.n) (m : Mem) : Prop :=
  (m.stk = [.ini0] ∧ m.trace = [] ∧ m.abort = false) ∨
  (∃ x, x ≤ 1 ∧ m.stk = [.cs0 x true, .ini1 x] ∧ m.trace = [] ∧ m.abort = false) ∨
  (∃ x, m.stk = [.ini1 x] ∧ m.trace = []) ∨
  (∃ x, m.stk = [.cs1 x true, .ini1 x] ∧ m.abort = false ∧ Pw w b x) ∨
  Cs2P w b m

/-- The memory on which the interpreter runs: normal (`NS`) or one of the Initialize shapes (`IR`). -/
def RI (w : GraphInst) (b : Fin w.n) (m : Mem) : Prop := NS m ∨ IR w b m

/-- What a frame (or `exec`) returns from an `RI` memory. -/
def FR (w : GraphInst) (b : Fin w.n) : Res → Prop
  | .act _ a _ m' => (NS m' ∨ Cs2P w b m') ∨ (IR w b m' ∧ a = .wait) ∨
      (∃ x, x ≤ 1 ∧ m'.stk = [.cs1 x true, .ini1 x] ∧ m'.trace = [] ∧ m'.abort = false ∧
        a = .go x)
  | .ctl m' => RI w b m'
  | .fin _ m' => NS m'

/-- One frame keeps the interpreter invariant: if `m` satisfies `RI` with top frame `fr` over `rest`,
then `step1` on `fr` (with `rest` as the stack below) returns a result satisfying `FR`. Normal
memories use `step1_ns`; the five Initialize shapes are checked by unfolding `ini0`, `cs0 x true`,
`ini1 x`, `cs1 x true` and `cs2 x true`; the move of `cs0 x true` is the third clause of `FR`. -/
theorem frame_ri (w : GraphInst) (b : Fin w.n) (N Δ : ℕ) (v : NView) {m : Mem} {fr : Fr}
    {rest : List Fr} (hm : RI w b m) (hs : m.stk = fr :: rest) :
    FR w b (step1 N Δ v { m with stk := rest } fr) := by
  rcases hm with ⟨hn, ha⟩ | hI
  · rw [hs] at hn ha
    have key := step1_ns N Δ v { m with stk := rest } fr hn ha
    rcases hr : step1 N Δ v { m with stk := rest } fr with ⟨o, a, wf, m'⟩ | m' | ⟨g, m'⟩ <;>
      rw [hr] at key
    · exact Or.inl (Or.inl key)
    · exact Or.inl key
    · exact key
  · rcases hI with ⟨h1, h2, h3⟩ | ⟨x, hx, h1, h2, h3⟩ | ⟨x, h1, h2⟩ | ⟨x, h1, h2, h3⟩ |
        ⟨x, h1, h2, h3⟩
    · rw [h1] at hs
      obtain ⟨rfl, rfl⟩ := List.cons.inj hs
      simp only [step1]
      by_cases hc : 0 < tok v (some 0) ∧ 0 < tok v (some 1)
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hc)]
        refine Or.inr (Or.inl ⟨Or.inl ⟨?_, ?_, ?_⟩, rfl⟩) <;> split <;> simp [push, h2, h3]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hc)]
        refine Or.inr (Or.inr (Or.inl ⟨if tok v (some 0) = 0 then 0 else 1,
          by split <;> omega, ?_, ?_, ?_⟩)) <;> (repeat' split) <;> simp [push, h2, h3]
    · rw [h1] at hs
      obtain ⟨rfl, rfl⟩ := List.cons.inj hs
      simp only [step1]
      by_cases h0 : 0 < tok v none
      · rw [ite_eq_left_of_eq_true _ _ (eq_true h0)]
        exact Or.inr (Or.inl ⟨Or.inr (Or.inl ⟨x, hx, rfl, h2, h3⟩), rfl⟩)
      · rw [ite_eq_right_of_eq_false _ _ (eq_false h0)]
        by_cases h1 : 0 < tok v (some x)
        · rw [ite_eq_left_of_eq_true _ _ (eq_true h1)]
          exact Or.inr (Or.inr (Or.inr (Or.inl ⟨x, rfl, h2⟩)))
        · rw [ite_eq_right_of_eq_false _ _ (eq_false h1)]
          exact Or.inr (Or.inr ⟨x, hx, rfl, h2, h3, rfl⟩)
    · rw [h1] at hs
      obtain ⟨rfl, rfl⟩ := List.cons.inj hs
      simp only [step1]
      split
      · exact Or.inr (Or.inl ⟨rfl, h2, rfl⟩)
      · exact Or.inl (Or.inl ⟨rfl, by simp [push, isI1]⟩)
    · rw [h1] at hs
      obtain ⟨rfl, rfl⟩ := List.cons.inj hs
      simp only [step1]
      exact Or.inl (Or.inr ⟨x, rfl, h2, h3⟩)
    · rw [h1] at hs
      obtain ⟨rfl, rfl⟩ := List.cons.inj hs
      simp only [step1, ite_true]
      split <;> exact Or.inl (Or.inl ⟨rfl, by simp [push, h2]⟩)

/-- `exec` with any fuel `f` from an `RI` memory returns a result satisfying `FR` (induction on `f`,
`frame_ri` at each control step). -/
theorem exec_ri (w : GraphInst) (b : Fin w.n) (N Δ : ℕ) (v : NView) :
    ∀ (f : ℕ) (m : Mem), RI w b m → FR w b (exec N Δ v f m)
  | 0, m, h => by
    simp only [exec]
    rcases h with h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inr (Or.inl ⟨h, rfl⟩)
  | f + 1, m, h => by
    simp only [exec]
    rcases hs : m.stk with _ | ⟨fr, rest⟩
    · rcases h with h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inr (Or.inl ⟨h, rfl⟩)
    · have key := frame_ri w b N Δ v h hs
      dsimp only
      rcases h1 : step1 N Δ v { m with stk := rest } fr with ⟨o, a, wf, m'⟩ | m' | ⟨g, m'⟩
      · dsimp only
        rw [h1] at key
        exact key
      · dsimp only
        rw [h1] at key
        exact exec_ri w b N Δ v f m' key
      · dsimp only
        rw [h1] at key
        exact key

/-- `Runs` reaches `cs2 l true` only from the `cs2` shape. -/
theorem runs_cs2 (w : GraphInst) (b : Fin w.n) {N Δ : ℕ} {v : NView} {f : ℕ} {m m1 : Mem}
    {l : ℕ} (h : Runs N Δ v f m m1 (.cs2 l true)) : RI w b m → Pw w b l := by
  generalize hfr : Fr.cs2 l true = fr at h
  induction h with
  | top hs =>
    intro hm
    subst hfr
    rcases hm with ⟨hn, -⟩ | hI
    · rw [hs] at hn
      simp [nB, isF] at hn
    · rcases hI with ⟨h1, -⟩ | ⟨x, -, h1, -⟩ | ⟨x, h1, -⟩ | ⟨x, h1, -⟩ | ⟨x, h1, -, h3⟩
      · rw [h1] at hs; simp at hs
      · rw [h1] at hs; simp at hs
      · rw [h1] at hs; simp at hs
      · rw [h1] at hs; simp at hs
      · rw [h1] at hs
        simp at hs
        obtain ⟨rfl, -⟩ := hs
        exact h3
  | @ctl f m m' m1 fr fr1 rest hs hc hr ih =>
    intro hm
    have key := frame_ri w b N Δ v hm hs
    rw [hc] at key
    exact ih hfr key

/-- The memory stored after `cs0 x true` moved: trace `[]`, pending `x`. -/
def Cs1Pend (m : Mem) : Prop :=
  ∃ x, x ≤ 1 ∧ m.stk = [.cs1 x true, .ini1 x] ∧ m.trace = [] ∧ m.pending = some x ∧
    m.abort = false

/-- The invariant of a stored memory. -/
def SI (w : GraphInst) (b : Fin w.n) (m : Mem) : Prop :=
  NS m ∨ Cs2P w b m ∨ (IR w b m ∧ m.pending = none) ∨ Cs1Pend m

/-- `arrive` changes neither the control stack nor the `abort` flag. -/
theorem arrive_stk_abort (u : NView) (m : Mem) :
    (arrive u m).stk = m.stk ∧ (arrive u m).abort = m.abort := by
  unfold arrive
  split
  · exact ⟨rfl, rfl⟩
  · split <;> exact ⟨rfl, rfl⟩

/-- From a stored memory with `SI`, `arrive` gives an `RI` memory, provided a pending move `x ≤ 1`
with an empty trace satisfies `Pw w b x` (`hP`). The `Cs1Pend` case becomes the `cs1 x true` shape
of `IR`, which needs `hP`; an `IR` memory without a pending move is unchanged. -/
theorem arrive_ri (w : GraphInst) (b : Fin w.n) (u : NView) (m : Mem) (h : SI w b m)
    (hP : ∀ x, m.pending = some x → m.trace = [] → x ≤ 1 → Pw w b x) :
    RI w b (arrive u m) := by
  obtain ⟨h1, h2⟩ := arrive_stk_abort u m
  rcases h with ⟨hn, ha⟩ | ⟨x, hs, ha, hp⟩ | ⟨hI, hp⟩ | ⟨x, hx, hs, ht, hp, ha⟩
  · left
    unfold NS
    rw [h1, h2]
    exact ⟨hn, ha⟩
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨x, h1.trans hs, h2.trans ha, hp⟩))))
  · have : arrive u m = m := by simp only [arrive, hp]
    rw [this]
    exact Or.inr hI
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨x, h1.trans hs, h2.trans ha, hP x hp ht hx⟩))))

/-- The R4 trigger (p. 35) keeps `RI`: when it fires, the new stack `[r4go _, r4fin]` is normal. -/
theorem r4auto_ri (w : GraphInst) (b : Fin w.n) (u : NView) (m : Mem) (h : RI w b m) :
    RI w b (r4auto u m) := by
  unfold r4auto
  split
  · exact Or.inl ⟨rfl, by simp [isI1]⟩
  · exact h

/-- A pending move from H (empty trace) of an agent off Bh: the conclusion for its port. -/
theorem pw_of_here (w : GraphInst) (b : Fin w.n) {x : Fin w.n} {e : Option (Fin w.D)} {m : Mem}
    {l : ℕ} (hxb : x ≠ b) (h : TokensProtocolTraceSound.HereOK w b m x e)
    (hp : m.pending = some l) (ht : m.trace = []) (hl : l ≤ 1) : Pw w b l := by
  unfold TokensProtocolTraceSound.HereOK at h
  rw [hp] at h
  obtain ⟨y, q, hql, -, -, hty, hxq, -⟩ := h
  rw [ht] at hty
  have hy : y = w.h := hty
  subst hy
  have hq : l < w.D := hql ▸ q.isLt
  have hqe : q = ⟨l, hq⟩ := Fin.ext hql
  have hne : w.G.nbr w.h ⟨l, hq⟩ ≠ b := by
    rw [← hqe, ← hxq]
    exact hxb
  rcases (by omega : l = 0 ∨ l = 1) with rfl | rfl
  · exact Or.inl ⟨rfl, hq, hne⟩
  · exact Or.inr ⟨rfl, hq, hne⟩

/-- In a reply context the agent is off Bh and its stored memory satisfies `HereOK`. -/
theorem ctx_here (w : GraphInst) (b : Fin w.n) (hb : b ≠ w.h)
    {c' : Configuration w (delta w + 1)} {i : Fin (delta w + 1)} (h : ReplyCtx w b c' i) :
    c'.agents.pos i ≠ b ∧ ∀ m, Encodable.decode (α := Mem) (c'.agents.state i) = some m →
      TokensProtocolTraceSound.HereOK w b m (c'.agents.pos i) (c'.agents.entry i) := by
  obtain ⟨c, hc, ⟨rfl, hen⟩ | ⟨q, tail, htr, _, hsafe, rfl⟩⟩ := h
  · have hi := TokensProtocolTraceSound.inv_reachable w b hb hc i
    rw [hen.1] at hi
    obtain ⟨hxb, m', hdec', hok⟩ := hi
    refine ⟨hxb, fun m hm => ?_⟩
    have hmm : m' = m := Option.some.inj (hdec'.symm.trans hm)
    rw [← hmm]
    exact hok
  · obtain ⟨hpos, hent, -, hsta⟩ := delivered_fields c b i q hsafe
    refine ⟨by rw [hpos, Function.update_self]; exact hsafe, fun m hm => ?_⟩
    have hi := TokensProtocolTraceSound.inv_reachable w b hb hc i
    rw [htr] at hi
    obtain ⟨hxb, hlt, m', hdec', hpd, hw⟩ := hi
    rw [hsta] at hm
    have hmm : m' = m := Option.some.inj (hdec'.symm.trans hm)
    rw [hmm] at hpd hw
    unfold TokensProtocolTraceSound.HereOK
    rw [hpd, hpos, hent]
    simp only [Function.update_self]
    exact ⟨c.agents.pos i, q, rfl, hlt, hxb, hw, rfl, rfl⟩

/-- One reply keeps `SI`. -/
theorem rule_si (w : GraphInst) (b : Fin w.n) (hb : b ≠ w.h)
    {c' : Configuration w (delta w + 1)} {i : Fin (delta w + 1)} (hctx : ReplyCtx w b c' i)
    {m0 : Mem} (hdec : Encodable.decode (α := Mem) (c'.agents.state i) = some m0)
    (hsi : SI w b m0) :
    ∃ m, Encodable.decode (α := Mem)
      ((dobrevProtocol w).rule (c'.agents.state i) (localView c' i)).state = some m ∧
      SI w b m := by
  obtain ⟨-, -, htb⟩ := ctx_facts w b hb hctx
  obtain ⟨hxb, hH⟩ := ctx_here w b hb hctx
  have htr := htb m0 hdec
  have hM : RI w b (r4auto (forget (localView c' i)) (arrive (forget (localView c' i)) m0)) :=
    r4auto_ri w b _ _ (arrive_ri w b _ m0 hsi
      (fun x hp ht hx => pw_of_here w b hxb (hH m0 hdec) hp ht hx))
  have hpd := (TokensProtocolTraceSound.r4auto_tp (forget (localView c' i))
    (arrive (forget (localView c' i)) m0)).2.trans
      (TokensProtocolTraceSound.arrive_pending (forget (localView c' i)) m0)
  rw [← (TokensProtocolTraceSound.r4auto_tp (forget (localView c' i))
    (arrive (forget (localView c' i)) m0)).1] at htr
  have hdeg : (forget (localView c' i)).degree = w.G.degree (c'.agents.pos i) := rfl
  simp only [dobrevProtocol, ofGeneric, genRule]
  by_cases hg : opOK (localView c' i) (decorate w.D (coreRule w.n (delta w) (c'.agents.state i)
      (forget (localView c' i)))).operation = true
  · rw [guard_passes _ _ _ hg]
    unfold coreRule
    rw [hdec]
    simp only
    generalize r4auto (forget (localView c' i)) (arrive (forget (localView c' i)) m0) = M
      at hM hpd htr
    have hE := exec_ri w b w.n (delta w) (forget (localView c' i)) 256 M hM
    have hTP := TokensProtocolTraceSound.exec_tp w.n (delta w) (forget (localView c' i)) 256 M
    rcases hx : exec w.n (delta w) (forget (localView c' i)) 256 M with
      ⟨o, a, wf, m'⟩ | m' | ⟨g, m'⟩
    · rw [hx] at hE hTP
      obtain ⟨ht', hp'⟩ := hTP
      cases a with
      | wait =>
        simp only [decorate]
        refine ⟨m', Encodable.encodek m', ?_⟩
        rcases hE with h | ⟨h, -⟩ | ⟨x, -, -, -, -, h⟩
        · rcases h with h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl ⟨h, hp'.trans hpd⟩))
        · cases h
      | go p =>
        by_cases hp : p < (forget (localView c' i)).degree
        · simp only [hp, ite_true, decorate]
          refine ⟨_, Encodable.encodek _, ?_⟩
          rcases hE with h | ⟨-, h⟩ | ⟨x, hx1, h1, h2, h3, h4⟩
          · rcases h with h | h
            · exact Or.inl h
            · exact Or.inr (Or.inl h)
          · cases h
          · injection h4 with h4
            subst h4
            exact Or.inr (Or.inr (Or.inr ⟨p, hx1, h1, h2, rfl, h3⟩))
        · simp only [hp, ite_false, decorate]
          refine ⟨m', Encodable.encodek m', ?_⟩
          rcases hE with h | ⟨-, h⟩ | ⟨x, hx1, h1, h2, h3, h4⟩
          · rcases h with h | h
            · exact Or.inl h
            · exact Or.inr (Or.inl h)
          · cases h
          · exfalso
            injection h4 with h4
            subst h4
            rw [← ht', h2] at htr
            have hpos : c'.agents.pos i = w.h := htr
            have h2d := TokensMovesSafeInv.two_le_degree_home w
            rw [hdeg, hpos] at hp
            omega
    · rw [hx] at hE hTP
      simp only [decorate]
      refine ⟨m', Encodable.encodek m', ?_⟩
      rcases hE with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr (Or.inl ⟨h, hTP.2.trans hpd⟩))
    · rw [hx] at hE
      simp only [decorate]
      exact ⟨m', Encodable.encodek m', Or.inl hE⟩
  · have hg' : opOK (localView c' i) (decorate w.D (coreRule w.n (delta w) (c'.agents.state i)
        (forget (localView c' i)))).operation = false := by simpa using hg
    obtain ⟨hs, -, -⟩ := guard_fires_keeps_state _ _ _ hg'
    rw [hs]
    exact ⟨m0, hdec, hsi⟩

/-- Every agent's state decodes to a memory satisfying `SI`. -/
def Inv2 (w : GraphInst) (b : Fin w.n) (c : Configuration w (delta w + 1)) : Prop :=
  ∀ j, ∃ m, Encodable.decode (α := Mem) (c.agents.state j) = some m ∧ SI w b m

open MobilityMatters.Papers.BlackHoleModel hiding Protocol in
/-- One step from a reachable configuration `c` keeps `Inv2`: a delay or a death changes no state;
a node or arrival step changes only the state of agent `i`, by `rule_si` in its reply context. -/
theorem inv2_step (w : GraphInst) (b : Fin w.n) (hb : b ≠ w.h)
    {c d : Configuration w (delta w + 1)} {i : Fin (delta w + 1)} {death : Bool}
    (hr : Reachable b (dobrevProtocol w) c) (hs : Step b (dobrevProtocol w) c d i death)
    (hc : Inv2 w b c) : Inv2 w b d := by
  cases hs with
  | delay => exact hc
  | node _ r en _ _ =>
    intro j
    rw [compute_state]
    by_cases hj : j = i
    · subst hj
      rw [Function.update_self]
      obtain ⟨m, hm, hsi⟩ := hc j
      exact rule_si w b hb ⟨c, hr, Or.inl ⟨rfl, en⟩⟩ hm hsi
    · rw [Function.update_of_ne hj]
      exact hc j
  | arrival _ p tail transit fifo safe r _ _ =>
    intro j
    rw [compute_state]
    by_cases hj : j = i
    · subst hj
      rw [Function.update_self]
      obtain ⟨m, hm, hsi⟩ := hc j
      have hm' : Encodable.decode (α := Mem) ((delivered c b j p).agents.state j) = some m := by
        rw [delivered_state]
        exact hm
      exact rule_si w b hb ⟨c, hr, Or.inr ⟨p, tail, transit, fifo, safe, rfl⟩⟩ hm' hsi
    · rw [Function.update_of_ne hj, delivered_state]
      exact hc j
  | death _ p tail transit _ black =>
    have e1 : (destroy c b i p).agents.state = c.agents.state := by
      simp [destroy, delivered, arriveStep, net, black]
    intro j
    rw [e1]
    exact hc j

/-- `Inv2` on every reachable configuration (`b ≠ H`). Initially every memory is `mem0`: stack
`[ini0]`, empty trace, no `abort`, no pending move (the first `IR` shape); steps by `inv2_step`. -/
theorem inv2_reachable (w : GraphInst) (b : Fin w.n) (hb : b ≠ w.h)
    {c : Configuration w (delta w + 1)} (h : Reachable b (dobrevProtocol w) c) : Inv2 w b c := by
  induction h with
  | initial =>
    intro j
    simp only [initial, dobrevProtocol, ofGeneric]
    exact ⟨mem0, Encodable.encodek mem0, Or.inr (Or.inr (Or.inl ⟨Or.inl ⟨rfl, rfl, rfl⟩, rfl⟩))⟩
  | next hr hs ih => exact inv2_step w b hb hr hs ih

/-- `Inv2` on the configuration of a reply context: `c'` is a reachable configuration, or a delivery
on one, which keeps every agent's state. -/
theorem inv2_ctx (w : GraphInst) (b : Fin w.n) (hb : b ≠ w.h)
    {c' : Configuration w (delta w + 1)} {i : Fin (delta w + 1)} (h : ReplyCtx w b c' i) :
    Inv2 w b c' := by
  obtain ⟨c, hc, ⟨rfl, -⟩ | ⟨q, tail, -, -, -, rfl⟩⟩ := h
  · exact inv2_reachable w b hb hc
  · intro j
    rw [delivered_state]
    exact inv2_reachable w b hb hc j

/-- **Initialize (p. 33).** When `cs2 l true` runs in a reply, `l` is `0` or `1` and port `l` of H
leads to a node other than Bh (the agent went there through it and came back alive). -/
theorem dobrev_cs2_ini_safe (w : GraphInst) (b : Fin w.n) (hb : b ≠ w.h)
    {c' : Configuration w (delta w + 1)} {i : Fin (delta w + 1)} {m1 : Mem} {l : ℕ}
    (h : RunsInReply w b c' i m1 (.cs2 l true)) :
    (l = 0 ∧ ∃ hq : 0 < w.D, w.G.nbr w.h ⟨0, hq⟩ ≠ b) ∨
      (l = 1 ∧ ∃ hq : 1 < w.D, w.G.nbr w.h ⟨1, hq⟩ ≠ b) := by
  obtain ⟨hctx, m0, hdec, hruns⟩ := h
  obtain ⟨hxb, hH⟩ := ctx_here w b hb hctx
  obtain ⟨m, hm, hsi⟩ := inv2_ctx w b hb hctx i
  have hmm : m = m0 := Option.some.inj (hm.symm.trans hdec)
  subst hmm
  have hM := r4auto_ri w b (forget (localView c' i)) _ (arrive_ri w b (forget (localView c' i)) m hsi
    (fun x hp ht hx => pw_of_here w b hxb (hH m hm) hp ht hx))
  exact runs_cs2 w b hruns hM

end MobilityMatters.Survey.BlackHoleSearch.TokensProtocolStoreCs2
