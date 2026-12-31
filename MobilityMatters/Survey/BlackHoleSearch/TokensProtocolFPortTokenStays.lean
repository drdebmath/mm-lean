module

public import MobilityMatters.Survey.BlackHoleSearch.TokensProtocolFaithful
public import MobilityMatters.Survey.BlackHoleSearch.TokensProtocolPortTokenStays

@[expose] public section

/-!
# R1 + Lemma 9 (pp. 32, 40) for `dobrevProtocolF`: a token on a port into Bh is never removed
(hub #3361 split)

Source: Dobrev, Flocchini, Královič, Santoro, *Exploring an unknown dangerous graph using tokens*,
TCS 472 (2013) 28–45, R1 (p. 32) and Lemma 9 (p. 40). Protocol:
`TokensProtocolFaithful.dobrevProtocolF` (accepted #3354). The same statement for the accepted
`dobrevProtocol` is `TokensProtocolPortTokenStays.dobrev_bh_port_token_stays` (accepted #3141);
its invariant `Inv`/`step_inv` is the model to port (`step1F` differs from `step1` only in
`grab3` and `r4go`, `r4autoF` only in `inhibitF`). Importing `TokensProtocolPortTokenStays`
(accepted) is allowed.

| source | Lean name | status |
|---|---|---|
| R1 p. 32, Lemma 9 p. 40 | `dobrevF_bh_port_token_stays` | PROVED |
| p. 32 R1 (only the cautious step `cs0`/`cs1`/`cs2` touches port tokens, also in the R-A frames `grab3`, `r4go`) | `step1F_exOK`, `execF_exOK`, `genRuleF_noC`, `genRuleF_cs1`, `genRuleF_cs2` | PROVED |
| p. 32 R1: `cs2 l` runs at the node the agent left by `cs0 l`, after returning alive over that link | `ownF_step`, `step_invF`, `inv_initialF`, `reachable_invF` (invariant `TokensProtocolPortTokenStays.Inv`, any team size) | PROVED |

Proof: the invariant `TokensProtocolPortTokenStays.AgInv`/`Inv` of #3141, re-established for
`step1F`/`execF`/`r4autoF`/`coreRuleF`. The R-A frames (`grab3`, `r4go`) push no `cs1`/`cs2`
frame and take only from a centre; `inhibitF` still contains `cs1`/`cs2`, so R4 never fires
with a cautious step in flight. The generic lemmas of #3141 (`AgInv`, `agInv_noC`,
`chosen_keeps`, `guard_cases`, `convOp_*`) are reused unchanged.
-/

namespace MobilityMatters.Survey.BlackHoleSearch.TokensProtocolFPortTokenStays
open MobilityMatters.Assemble.BlackHole
open MobilityMatters.Papers.BlackHoleModel hiding Protocol
open TokenPlaces TokensProtocolFaithful

open TokensProtocolImplementation TokensProtocolPortTokenStays in
/-- One `step1F` step on a non-`cs1`/`cs2` frame `fr` (`isC fr = false`) whose remaining stack has no cautious-step frame (`NoC m.stk`) satisfies `ExOK`: it never takes a token from a port. The new frames `grab3` and `r4go` are handled directly; every other frame agrees with `step1` and reuses `step1_exOK`. -/
theorem step1F_exOK (N Δ : ℕ) (v : NView) (m : Mem) (fr : Fr) (hfr : isC fr = false)
    (hm : NoC m.stk) : ExOK (step1F N Δ v m fr) := by
  cases fr
  case grab3 =>
    unfold NoC at hm
    simp only [step1F]; (repeat' split) <;> simp_all [ExOK, NoC, push, isC]
  case r4go wake =>
    unfold NoC at hm
    simp only [step1F]; (repeat' split) <;> simp_all [ExOK, NoC, push, isC]
  all_goals exact step1_exOK N Δ v m _ hfr hm

open TokensProtocolImplementation TokensProtocolPortTokenStays in
/-- Running `execF` for any fuel `f` from a memory with no `cs1`/`cs2` frame on the stack (`NoC m.stk`) yields an outcome satisfying `ExOK`. Induction on the fuel, using `step1F_exOK` for each popped frame. -/
theorem execF_exOK (N Δ : ℕ) (v : NView) :
    ∀ (f : ℕ) (m : Mem), NoC m.stk → ExOK (execF N Δ v f m)
  | 0, m, hm => by simp [execF, ExOK, hm]
  | f + 1, m, hm => by
    unfold execF
    split
    · simp_all [ExOK, NoC]
    · rename_i fr rest hstk
      have h2 : isC fr = false ∧ NoC rest := by
        unfold NoC at hm ⊢; rw [hstk] at hm; simpa using hm
      have := step1F_exOK N Δ v { m with stk := rest } fr h2.1 h2.2
      split
      · rename_i m' hm'
        rw [hm'] at this
        exact execF_exOK N Δ v f m' this
      · rename_i r _
        exact this

open TokensProtocolImplementation in
/-- On a `cs1 l ini` frame `step1F` coincides with `step1` (by `rfl`): `dobrevProtocolF` changes only `grab3` and `r4go`. -/
theorem step1F_cs1 (N Δ : ℕ) (v : NView) (m : Mem) (l : ℕ) (ini : Bool) :
    step1F N Δ v m (.cs1 l ini) = step1 N Δ v m (.cs1 l ini) := rfl

open TokensProtocolImplementation in
/-- On a `cs2 l ini` frame `step1F` coincides with `step1` (by `rfl`): `dobrevProtocolF` changes only `grab3` and `r4go`. -/
theorem step1F_cs2 (N Δ : ℕ) (v : NView) (m : Mem) (l : ℕ) (ini : Bool) :
    step1F N Δ v m (.cs2 l ini) = step1 N Δ v m (.cs2 l ini) := rfl

open TokensProtocolImplementation in
/-- If the stack of `m` has `cs1 l ini` on top, `execF` with fuel 256 performs no operation, goes back through the entry port (`.go (entryN v)`), with no outputs, and leaves the stack with `cs2 l ini` on top and the same rest. -/
theorem execF_cs1 (N Δ : ℕ) (v : NView) (m : Mem) (l : ℕ) (ini : Bool) (rest : List Fr)
    (h : m.stk = .cs1 l ini :: rest) :
    execF N Δ v 256 m = .act none (.go (entryN v)) [] { m with stk := .cs2 l ini :: rest } := by
  rw [show (256 : ℕ) = 255 + 1 from rfl]
  simp [execF, h, step1F_cs1, step1, push]

open TokensProtocolImplementation TokensProtocolPortTokenStays in
/-- If the stack of `m` has `cs2 l ini` on top and the rest has no cautious frame (`NoC rest`), `execF` with fuel 256 waits and performs exactly the operation `some (false, some l)` (take from port `l`), returning a memory `m'` whose stack again has no cautious frame. -/
theorem execF_cs2 (N Δ : ℕ) (v : NView) (m : Mem) (l : ℕ) (ini : Bool) (rest : List Fr)
    (h : m.stk = .cs2 l ini :: rest) (hr : NoC rest) :
    ∃ m', execF N Δ v 256 m = .act (some (false, some l)) .wait [] m' ∧ NoC m'.stk := by
  rw [show (256 : ℕ) = 255 + 1 from rfl]
  simp only [execF, h, step1F_cs2, step1]
  refine ⟨_, rfl, ?_⟩
  unfold NoC at hr ⊢
  split <;> (try split) <;> simp_all [push, isC]

open TokensProtocolImplementation TokensProtocolPortTokenStays in
/-- The automatic rule R4 (`r4autoF`) either leaves the stack unchanged, or fires only when `inhibitF` of the old stack is false and then produces a stack with no cautious frame (`NoC`). -/
theorem r4autoF_stk (v : NView) (m : Mem) :
    (r4autoF v m).stk = m.stk ∨ (inhibitF m.stk = false ∧ NoC (r4autoF v m).stk) := by
  unfold r4autoF
  split
  · rename_i h
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
    right; exact ⟨h.2, by simp [NoC, isC]⟩
  · left; rfl

open TokensProtocolImplementation TokensProtocolPortTokenStays in
/-- Arriving at a node and applying `r4autoF` keeps a stack with no cautious frame free of `cs1`/`cs2` frames. -/
theorem prepF_noC (u : NView) (m0 : Mem) (h : NoC m0.stk) :
    NoC (r4autoF u (arrive u m0)).stk := by
  rcases r4autoF_stk u (arrive u m0) with h1 | h1
  · rw [h1, arrive_stk]; exact h
  · exact h1.2

open TokensProtocolImplementation TokensProtocolPortTokenStays in
/-- If the stack is `fr :: rest` with `fr` a cautious frame (`isC fr = true`), then arriving and applying `r4autoF` leaves the stack unchanged: R4 cannot fire, since `inhibitF` contains `cs1`/`cs2`. -/
theorem prepF_top (u : NView) (m0 : Mem) (fr : Fr) (rest : List Fr) (hc : isC fr = true)
    (h : m0.stk = fr :: rest) : (r4autoF u (arrive u m0)).stk = fr :: rest := by
  rcases r4autoF_stk u (arrive u m0) with h1 | h1
  · rw [h1, arrive_stk]; exact h
  · exfalso
    have := h1.1
    rw [arrive_stk, h] at this
    cases fr <;> simp [isC] at hc <;> simp [inhibitF] at this

open TokensProtocolImplementation TokensProtocolPortTokenStays in
/-- The generic rule of `dobrevProtocolF` on a state whose stack has no `cs1`/`cs2` frame. -/
theorem genRuleF_noC (N Δ D s : ℕ) (v : LocalView D) (m0 : Mem)
    (hd : Encodable.decode (α := Mem) s = some m0) (hm : NoC m0.stk) :
    let R := genRuleF N Δ D s v
    (R.state = s ∧ R.operation = none ∧ R.action = .wait) ∨
    (∃ m', Encodable.decode (α := Mem) R.state = some m' ∧ NoC m'.stk ∧ NotPortTake R.operation) ∨
    (∃ m' l ini rest, Encodable.decode (α := Mem) R.state = some m' ∧ m'.stk = .cs1 l ini :: rest ∧
      NoC rest ∧ NotPortTake R.operation ∧ ∀ hl : l < D, R.action = .go ⟨l, hl⟩ ∧ l < v.degree) := by
  intro R
  have hR : R = TokensProtocolImplementation.guard s v
      (decorate D (coreRuleF N Δ s (forget v))) := rfl
  have hE := execF_exOK N Δ (forget v) 256 _ (prepF_noC (forget v) m0 hm)
  generalize hx : execF N Δ (forget v) 256 (r4autoF (forget v) (arrive (forget v) m0)) = E at hE
  have hG := guard_cases s v (decorate D (coreRuleF N Δ s (forget v)))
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
        have hc : coreRuleF N Δ s (forget v) = ⟨o, Encodable.encode m', .wait, wf, none⟩ := by
          simp only [coreRuleF, hd, hx]
        rw [hc]; left; exact ⟨m', decode_encode _, hn, convOp_notPortTake D o ho⟩
      | go p =>
        by_cases hp : p < (forget v).degree
        · have hc : coreRuleF N Δ s (forget v) =
              ⟨o, Encodable.encode { m' with pending := some p }, .go p, wf, none⟩ := by
            simp only [coreRuleF, hd, hx, hp, ↓reduceIte]
          rw [hc]; left; exact ⟨_, decode_encode _, hn, convOp_notPortTake D o ho⟩
        · have hc : coreRuleF N Δ s (forget v) = ⟨o, Encodable.encode m', .wait, wf, none⟩ := by
            simp only [coreRuleF, hd, hx, hp, ↓reduceIte]
          rw [hc]; left; exact ⟨m', decode_encode _, hn, convOp_notPortTake D o ho⟩
    · by_cases hp : l < (forget v).degree
      · have hc : coreRuleF N Δ s (forget v) =
            ⟨some (true, some l), Encodable.encode { m' with pending := some l }, .go l, wf,
              none⟩ := by
          simp only [coreRuleF, hd, hx, hp, ↓reduceIte]
        rw [hc] at hok ⊢
        right
        refine ⟨_, l, ini, rest, decode_encode _, hst, hr,
          convOp_notPortTake D (some (true, some l)) (by simp), ?_⟩
        intro hl
        simp only [decorate, hl, ↓reduceDIte]
        exact ⟨trivial, by simpa [forget] using hp⟩
      · have hc : coreRuleF N Δ s (forget v) =
            ⟨some (true, some l), Encodable.encode m', .wait, wf, none⟩ := by
          simp only [coreRuleF, hd, hx, hp, ↓reduceIte]
        rw [hc] at hok ⊢
        right
        refine ⟨m', l, ini, rest, decode_encode _, hst, hr,
          convOp_notPortTake D (some (true, some l)) (by simp), ?_⟩
        intro hl
        exfalso
        simp [decorate, convOp, convPlace, hl, opOK, placeOK] at hok
        exact hp (by simpa [forget] using hok.1.1)
  · have hc : coreRuleF N Δ s (forget v) = ⟨none, Encodable.encode m', .wait, [], none⟩ := by
      simp only [coreRuleF, hd, hx]
    rw [hc]
    left
    exact ⟨m', decode_encode _, hE, by simp [NotPortTake, decorate, convOp]⟩
  · have hc : coreRuleF N Δ s (forget v) = ⟨none, Encodable.encode m', .stop, [], some g⟩ := by
      simp only [coreRuleF, hd, hx]
    rw [hc]
    left
    exact ⟨m', decode_encode _, hE, by simp [NotPortTake, decorate, convOp]⟩

open TokensProtocolImplementation TokensProtocolPortTokenStays in
/-- The generic rule of `dobrevProtocolF` with `cs1 l` on top: no operation, back through the
entry port. -/
theorem genRuleF_cs1 (N Δ D s : ℕ) (v : LocalView D) (m0 : Mem)
    (hd : Encodable.decode (α := Mem) s = some m0) (l : ℕ) (ini : Bool) (rest : List Fr)
    (hst : m0.stk = .cs1 l ini :: rest) :
    let R := genRuleF N Δ D s v
    R.operation = none ∧ ∃ m', Encodable.decode (α := Mem) R.state = some m' ∧
      m'.stk = .cs2 l ini :: rest ∧
      ∀ e : Fin D, v.entry = some e → e.val < v.degree → R.action = .go e := by
  intro R
  have hR : R = TokensProtocolImplementation.guard s v
      (decorate D (coreRuleF N Δ s (forget v))) := rfl
  have hp := prepF_top (forget v) m0 (.cs1 l ini) rest rfl hst
  have hx := execF_cs1 N Δ (forget v) _ l ini rest hp
  by_cases he : entryN (forget v) < (forget v).degree
  · have hc : coreRuleF N Δ s (forget v) = ⟨none, Encodable.encode
        { r4autoF (forget v) (arrive (forget v) m0) with stk := Fr.cs2 l ini :: rest, pending := some (entryN (forget v)) },
          .go (entryN (forget v)), [], none⟩ := by
      simp only [coreRuleF, hd, hx, he, ↓reduceIte]
    rw [hc, guard_passes _ _ _ (by simp [decorate, convOp, opOK])] at hR
    rw [hR]
    refine ⟨by simp [decorate, convOp], _, decode_encode _, rfl, ?_⟩
    intro e hev hlt
    have : entryN (forget v) = e.val := by simp [entryN, forget, hev]
    simp only [decorate]
    rw [this]; simp [e.isLt]
  · have hc : coreRuleF N Δ s (forget v) = ⟨none, Encodable.encode
        { r4autoF (forget v) (arrive (forget v) m0) with stk := Fr.cs2 l ini :: rest },
          .wait, [], none⟩ := by
      simp only [coreRuleF, hd, hx, he, ↓reduceIte]
    rw [hc, guard_passes _ _ _ (by simp [decorate, convOp, opOK])] at hR
    rw [hR]
    refine ⟨by simp [decorate, convOp], _, decode_encode _, rfl, ?_⟩
    intro e hev hlt
    exfalso; apply he
    simpa [entryN, forget, hev] using hlt

open TokensProtocolImplementation TokensProtocolPortTokenStays in
/-- The generic rule of `dobrevProtocolF` with `cs2 l` on top: hold, or take from port `l`. -/
theorem genRuleF_cs2 (N Δ D s : ℕ) (v : LocalView D) (m0 : Mem)
    (hd : Encodable.decode (α := Mem) s = some m0) (l : ℕ) (ini : Bool) (rest : List Fr)
    (hst : m0.stk = .cs2 l ini :: rest) (hr : NoC rest) :
    let R := genRuleF N Δ D s v
    (R.state = s ∧ R.operation = none ∧ R.action = .wait) ∨
    (∃ m', Encodable.decode (α := Mem) R.state = some m' ∧ NoC m'.stk ∧
      ∀ q, R.operation = some (false, some q) → q.val = l) := by
  intro R
  have hR : R = TokensProtocolImplementation.guard s v
      (decorate D (coreRuleF N Δ s (forget v))) := rfl
  have hp := prepF_top (forget v) m0 (.cs2 l ini) rest rfl hst
  obtain ⟨m', hx, hn⟩ := execF_cs2 N Δ (forget v) _ l ini rest hp hr
  have hc : coreRuleF N Δ s (forget v) =
      ⟨some (false, some l), Encodable.encode m', .wait, [], none⟩ := by
    simp only [coreRuleF, hd, hx]
  rw [hc] at hR
  have hG := guard_cases s v
    (decorate D ⟨some (false, some l), Encodable.encode m', .wait, [], none⟩)
  rw [← hR] at hG
  rcases hG with ⟨hG, -⟩ | hG
  · right
    rw [hG]
    exact ⟨m', decode_encode _, hn, fun q hq => convOp_take D l q hq⟩
  · exact Or.inl hG

open TokensProtocolImplementation TokensProtocolPortTokenStays in
/-- One computational step of the agent at node `y` under `dobrevProtocolF` keeps its invariant
and never takes a token from a port of `y` whose link leads into the black hole. -/
theorem ownF_step (w : GraphInst) (b : Fin w.n) (s : ℕ) (v : LocalView w.D) (y : Fin w.n)
    (hdeg : v.degree = w.G.degree y)
    (hpre : ∀ m, Encodable.decode (α := Mem) s = some m → NoC m.stk.tail ∧
      (∀ l ini rest (hl : l < w.D), m.stk = .cs1 l ini :: rest →
        ∃ e, v.entry = some e ∧ e.val < w.G.degree y ∧ w.G.nbr (w.G.nbr y e) ⟨l, hl⟩ ≠ b) ∧
      (∀ l ini rest (hl : l < w.D), m.stk = .cs2 l ini :: rest → w.G.nbr y ⟨l, hl⟩ ≠ b)) :
    AgInv w b (genRuleF w.n (delta w) w.D s v).state
        (afterAct (net w.G) y (genRuleF w.n (delta w) w.D s v).action) y ∧
      ∀ q : Fin w.D, (genRuleF w.n (delta w) w.D s v).operation = some (false, some q) →
        w.G.nbr y q ≠ b := by
  rcases hd : Encodable.decode (α := Mem) s with _ | m0
  · have hc : coreRuleF w.n (delta w) s (forget v) = ⟨none, s, .wait, [], none⟩ := by
      simp only [coreRuleF, hd]
    have hR : genRuleF w.n (delta w) w.D s v =
        decorate w.D (coreRuleF w.n (delta w) s (forget v)) := by
      unfold genRuleF; rw [hc]; exact guard_passes _ _ _ (by simp [decorate, convOp, opOK])
    rw [hR, hc]
    refine ⟨?_, ?_⟩
    · intro m hm; simp [decorate] at hm; rw [hd] at hm; cases hm
    · intro q hq; simp [decorate, convOp] at hq
  obtain ⟨htail, hpre1, hpre2⟩ := hpre m0 hd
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
  · rcases genRuleF_noC w.n (delta w) w.D s v m0 hd hn with ⟨h1, h2, h3⟩ | ⟨m', h1, h2, h3⟩ |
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
  · obtain ⟨h1, m', h2, h3, h4⟩ := genRuleF_cs1 w.n (delta w) w.D s v m0 hd l ini rest hst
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
  · rcases genRuleF_cs2 w.n (delta w) w.D s v m0 hd l ini rest hst hr with ⟨h1, h2, h3⟩ |
      ⟨m', h1, h2, h3⟩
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

open TokensProtocolImplementation TokensProtocolPortTokenStays in
/-- The invariant `Inv` of #3141 holds in the initial configuration of `dobrevProtocolF` for any team size: the initial memory `mem0` has no cautious frame, so `agInv_noC` applies to every agent. -/
theorem inv_initialF {w : GraphInst} {k : ℕ} (b : Fin w.n) :
    Inv b (initial w k (dobrevProtocolF w)) := by
  intro i
  exact agInv_noC w b _ _ _ mem0 (decode_encode mem0) (by simp [NoC, mem0, isC])

open TokensProtocolImplementation TokensProtocolPortTokenStays in
/-- One step of `dobrevProtocolF` keeps `Inv` and keeps every token on a port into Bh. -/
theorem step_invF {w : GraphInst} {k : ℕ} (b : Fin w.n) {c d : Configuration w k} {i : Fin k}
    {dth : Bool} (hc : Inv b c) (hs : Step b (dobrevProtocolF w) c d i dth) :
    Inv b d ∧ ∀ (x : Fin w.n) (p : Fin w.D), w.G.nbr x p = b →
      0 < c.resources.places (x, some p) → 0 < d.resources.places (x, some p) := by
  cases hs with
  | delay _ _ _ => exact ⟨hc, fun _ _ _ h => h⟩
  | node _ r en hch _ =>
    have hhere : c.agents.status i = .here := en.1
    obtain ⟨hA, hT⟩ := ownF_step w b (c.agents.state i) (localView c i) (c.agents.pos i) rfl (by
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
    obtain ⟨hA, hT⟩ := ownF_step w b ((delivered c b i p).agents.state i)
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
      refine ⟨g1, fun _ _ _ _ _ => Or.inl rfl,
        fun _ _ _ _ _ => ⟨fun h => absurd h (by simp), fun _ h => absurd h (by simp)⟩⟩
    · simp only [Function.update_of_ne hj]; exact hc j

open TokensProtocolPortTokenStays in
/-- The invariant holds on every configuration reachable under `dobrevProtocolF`. -/
theorem reachable_invF {w : GraphInst} {k : ℕ} (b : Fin w.n) {c : Configuration w k}
    (hc : Reachable b (dobrevProtocolF w) c) : Inv b c := by
  induction hc with
  | initial => exact inv_initialF b
  | next _ hs ih => exact (step_invF b ih hs).1

/-- **R1 (p. 32) and Lemma 9 (p. 40)** for `dobrevProtocolF`: on a reachable configuration, no
step (of any kind) empties a port of `x` whose link leads into the black hole. -/
theorem dobrevF_bh_port_token_stays (w : GraphInst) (b : Fin w.n) (hb : b ≠ w.h) {k : ℕ}
    {c d : Configuration w k} {i : Fin k} {dth : Bool} (hc : Reachable b (dobrevProtocolF w) c)
    (hs : Step b (dobrevProtocolF w) c d i dth) {x : Fin w.n} {p : Fin w.D}
    (hp : p.val < w.G.degree x) (hbh : w.G.nbr x p = b)
    (hpl : 0 < c.resources.places (x, some p)) : 0 < d.resources.places (x, some p) := by
  -- `hb` and `hp` are not needed: the invariant holds for every black-hole position and port.
  have _ := hb
  have _ := hp
  exact (step_invF b (reachable_invF b hc) hs).2 x p hbh hpl

end MobilityMatters.Survey.BlackHoleSearch.TokensProtocolFPortTokenStays
