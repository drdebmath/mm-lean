module

public import MobilityMatters.Survey.BlackHoleSearch.TokensProtocolImplementation
public import MobilityMatters.Survey.BlackHoleSearch.TokensPortsInv

@[expose] public section

/-!
# Dobrev et al. (2013), Alg. 4 l. 3–10 (p. 36): an agent waiting in `vSrWait` is not at H

Source: Dobrev, Flocchini, Královič, Santoro, TCS 472 (2013) 28–45 [Dobrev2013Tokens], Alg. 4
lines 3–10 (p. 36): the agent goes from H to the primary storeroom and waits there while its
centre holds a token. An agent at a node whose top frame is `vSrWait` (with a Verify continuation
`Fr.exAfter` below) is not at the homebase. Used by `TokensLivelockVerifyRank.dobrev_verify_rank`
(Lemma 11, p. 41) to keep the centre it watches frozen.

| Source | Lean name | Status |
|---|---|---|
| Alg. 4 l. 3–10 (p. 36), `vSrWait` is at the storeroom, not at H | `dobrev_vSrWait_off_home` | PROVED |
| stack adjacency: `vSr`, `vSrWait` only on top, `vH` only on top or under `home` | `Clean`, `Adj`, `step1_rp`, `exec_rp` | PROVED |
| trace length by top frame (`vH`: 0, `vSr`/`vSrWait`: 1, pending move counted) | `TOK`, `GOK`, `Good`, `rule_good`, `good_reachable` | PROVED |

Proof: an invariant `Good` of every decoded state over `Reachable`. Alg. 4 l. 3–10: `vH` runs at
H with an empty trace (it is reached after `home` empties the trace, or after `vSrWait`'s move
back over the single record, which `arrive` cancels); its move `primP` adds one record, `vSr`
and the waits keep it. The move of `vH` is valid since every node has degree ≥ 2
(`TokensPortsInv.degree_two_le`), that of `vSrWait` by `rev_valid`. With a one-record trace,
`TokensProtocolTraceSound.dobrev_trace_sound` puts the agent at `nbr h o`, and `noLoops` gives
`nbr h o ≠ h`. The hypothesis `Fr.exAfter ∈ m.stk` is not needed.
-/

namespace MobilityMatters.Survey.BlackHoleSearch.TokensLivelockVerifySrOff
open MobilityMatters.Assemble.BlackHole
open MobilityMatters.Papers.BlackHoleModel hiding Protocol
open TokenPlaces TokensProtocolImplementation

/-- No Verify waiting frame (`vH`, `vSr`, `vSrWait`) in a list of frames. -/
def Clean (l : List Fr) : Prop := Fr.vH ∉ l ∧ Fr.vSr ∉ l ∧ Fr.vSrWait ∉ l

/-- Stack adjacency: below the top no `vSr`/`vSrWait`, and `vH` only directly under `home`. -/
def Adj : List Fr → Prop
  | [] => True
  | a :: l => Clean l ∨ (a = Fr.home ∧ ∃ r, l = Fr.vH :: r ∧ Clean r)

/-- Trace length by top frame, with no pending move (Alg. 4 l. 3–10, p. 36): top `vH` (at H)
has the empty trace, top `vSr` or `vSrWait` (at the primary storeroom) a trace of one record. -/
def TOK (s : List Fr) (t : List (ℕ × ℕ)) : Prop :=
  (s.head? = some Fr.vH → t = []) ∧ (s.head? = some Fr.vSr → t.length = 1) ∧
  (s.head? = some Fr.vSrWait → t.length = 1)

/-- Trace by top frame, with the pending move `p` not yet recorded by `arrive`: top `vH` means
the move back of `vSrWait`, so the trace is one record `x` and `p = x.2` (its entry port, which
`arrive` cancels); top `vSr` means the move `primP` of `vH`, so the trace is still empty; top
`vSrWait` never carries a pending move. -/
def GOK (s : List Fr) (t : List (ℕ × ℕ)) (p : ℕ) : Prop :=
  (s.head? = some Fr.vH → ∃ x, t = [x] ∧ p = x.2) ∧ (s.head? = some Fr.vSr → t = []) ∧
  s.head? ≠ some Fr.vSrWait

/-- What a frame (or `exec`) produces, on a view `v`: the stack satisfies `Adj`; a wait, a control
result or a final result satisfies `TOK`; a move `go p` satisfies `GOK` for `p` and, when the top
frame is `vH` or `vSr`, the port `p` is below the degree of the view (so `coreRule` really moves
and sets `pending := some p`; see `tok_of_gok` for the other case). -/
def RP (v : NView) : Res → Prop
  | .act _ a _ m' => Adj m'.stk ∧
      match a with
      | .wait => TOK m'.stk m'.trace
      | .go p => GOK m'.stk m'.trace p ∧
          (m'.stk.head? = some Fr.vH ∨ m'.stk.head? = some Fr.vSr → p < v.degree)
  | .ctl m' => Adj m'.stk ∧ TOK m'.stk m'.trace
  | .fin _ m' => Adj m'.stk ∧ TOK m'.stk m'.trace

/-- The invariant of a stored memory: `Adj` on the stack, `TOK` with no pending move, and `GOK`
for the pending move `p` if there is one. Proved for every decoded agent state on every
reachable configuration by `good_reachable`. -/
def Good (m : Mem) : Prop :=
  Adj m.stk ∧ (m.pending = none → TOK m.stk m.trace) ∧
    (∀ p, m.pending = some p → GOK m.stk m.trace p)

/-- A list of length one is a singleton `[x]`. Used to read the one-record trace of `vSr` and
`vSrWait` (in `step1_rp` and `dobrev_vSrWait_off_home`). -/
theorem len_one {t : List (ℕ × ℕ)} (h : t.length = 1) : ∃ x, t = [x] := by
  rcases t with _ | ⟨x, _ | ⟨y, t⟩⟩
  · simp at h
  · exact ⟨x, rfl⟩
  · simp at h

/-- If `Adj (fr :: l)` and the top frame `fr` is not `home`, then the stack `l` below it is
`Clean` (the second disjunct of `Adj` needs `fr = home`). -/
theorem clean_of_adj {fr : Fr} {l : List Fr} (h : Adj (fr :: l)) (hf : fr ≠ Fr.home) : Clean l := by
  rcases h with h | h
  · exact h
  · exact absurd h.1 hf

/-- A `Clean` stack satisfies `Adj`: its tail is again `Clean` (first disjunct of `Adj`). -/
theorem adj_of_clean {l : List Fr} (h : Clean l) : Adj l := by
  cases l with
  | nil => trivial
  | cons a l =>
    exact Or.inl ⟨fun hm => h.1 (List.mem_cons_of_mem _ hm),
      fun hm => h.2.1 (List.mem_cons_of_mem _ hm), fun hm => h.2.2 (List.mem_cons_of_mem _ hm)⟩

/-- The top of a `Clean` stack (if any) is none of `vH`, `vSr`, `vSrWait`, so the three
clauses of `TOK` and the first two of `GOK` are vacuous for it. -/
theorem heads_of_clean {l : List Fr} (h : Clean l) :
    l.head? ≠ some Fr.vH ∧ l.head? ≠ some Fr.vSr ∧ l.head? ≠ some Fr.vSrWait := by
  cases l with
  | nil => simp
  | cons a l =>
    simp only [List.head?_cons, ne_eq, Option.some.injEq]
    exact ⟨fun e => h.1 (by simp [e]), fun e => h.2.1 (by simp [e]), fun e => h.2.2 (by simp [e])⟩

/-- When a frame asks for a move `go p` with `p ≥ d` (`d` the degree of the view), `coreRule`
turns it into a wait and sets no pending move; then `GOK s t p` and the degree clause of `RP`
give `TOK s t`: the `vH` and `vSr` clauses are vacuous since `p < d` would follow, and `GOK`
excludes top `vSrWait`. Used in `rule_good`. -/
theorem tok_of_gok {s : List Fr} {t : List (ℕ × ℕ)} {p d : ℕ} (hG : GOK s t p)
    (hv : s.head? = some Fr.vH ∨ s.head? = some Fr.vSr → p < d) (hp : ¬ p < d) : TOK s t :=
  ⟨fun h => absurd (hv (Or.inl h)) hp, fun h => absurd (hv (Or.inr h)) hp,
    fun h => absurd h hG.2.2⟩

/-- One frame keeps the adjacency and the trace-length facts: from `Adj` and `TOK` of the stack
`fr :: m.stk`, with `h0` (empty trace: degree ≥ 2, so the move `primP ∈ {0, 1}` of `vH` is
valid) and `h1` (one-record trace `[x]`: `x.2 < degree`, so the move `backP` of `vSrWait` is
valid), the result of `step1` satisfies `RP v`. -/
theorem step1_rp (N Δ : ℕ) (v : NView) (m : Mem) (fr : Fr) (hA : Adj (fr :: m.stk))
    (hT : TOK (fr :: m.stk) m.trace) (h0 : m.trace = [] → 2 ≤ v.degree)
    (h1 : ∀ x, m.trace = [x] → x.2 < v.degree) : RP v (step1 N Δ v m fr) := by
  cases fr
  case home =>
    simp only [step1]
    rcases hA with hc | ⟨-, r, hr, hc⟩
    · have hh := heads_of_clean hc
      have ha := adj_of_clean hc
      clear hT h0 h1
      split <;> simp_all [RP, push, Adj, Clean, TOK, GOK]
    · clear hT h0 h1
      split <;> simp_all [RP, push, Adj, Clean, TOK, GOK]
  case vH =>
    have hc := clean_of_adj hA (by intro h; cases h)
    have ht : m.trace = [] := hT.1 rfl
    have hp : primP m < v.degree := by
      have := h0 ht
      unfold primP
      split <;> omega
    clear hA hT h0 h1
    simp only [step1]
    split <;> simp_all [RP, push, Adj, Clean, TOK, GOK]
  case vSr =>
    have hc := clean_of_adj hA (by intro h; cases h)
    have hl : m.trace.length = 1 := hT.2.1 rfl
    clear hA hT h0 h1
    simp only [step1]
    split <;> simp_all [RP, push, Adj, Clean, TOK, GOK]
  case vSrWait =>
    have hc := clean_of_adj hA (by intro h; cases h)
    have hl : m.trace.length = 1 := hT.2.2 rfl
    obtain ⟨x, hx⟩ := len_one hl
    have hb : backP m = x.2 := by simp [backP, hx]
    have hv := h1 x hx
    clear hA hT h0 h1
    simp only [step1]
    split <;> simp_all [RP, push, Adj, Clean, TOK, GOK]
  case scan x here prog =>
    have hc := clean_of_adj hA (by intro h; cases h)
    have hh := heads_of_clean hc
    have ha := adj_of_clean hc
    clear hA hT h0 h1
    cases here <;> cases prog <;> simp only [step1] <;> (repeat' split) <;>
      simp_all [RP, push, Adj, Clean, TOK]
  all_goals
    have hc := clean_of_adj hA (by intro h; cases h)
    have hh := heads_of_clean hc
    have ha := adj_of_clean hc
    clear hA hT h0 h1
    simp only [step1]
    (repeat' split) <;> simp_all [RP, push, Adj, Clean, TOK, GOK, addNode, addQuasi]

open TokensProtocolTraceSound in
/-- `exec` keeps the adjacency and the trace-length facts: induction on the fuel, using
`step1_rp` for each frame and `step1_tp` (frames keep `trace`) to pass `h0`, `h1` along control
results. -/
theorem exec_rp (N Δ : ℕ) (v : NView) : ∀ (f : ℕ) (m : Mem), Adj m.stk → TOK m.stk m.trace →
    (m.trace = [] → 2 ≤ v.degree) → (∀ x, m.trace = [x] → x.2 < v.degree) →
    RP v (exec N Δ v f m)
  | 0, m, hA, hT, _, _ => by
    simp only [exec]
    exact ⟨hA, hT⟩
  | f + 1, m, hA, hT, h0, h1 => by
    simp only [exec]
    rcases hs : m.stk with _ | ⟨fr, rest⟩
    · exact ⟨hA, hT⟩
    · have hA' : Adj (fr :: rest) := by rw [← hs]; exact hA
      have hT' : TOK (fr :: rest) m.trace := by rw [← hs]; exact hT
      have key := step1_rp N Δ v { m with stk := rest } fr hA' hT' h0 h1
      have ktp := step1_tp N Δ v { m with stk := rest } fr
      dsimp only
      rcases h1' : step1 N Δ v { m with stk := rest } fr with ⟨o, a, wf, m'⟩ | m' | ⟨g, m'⟩
      · dsimp only
        rw [h1'] at key
        exact key
      · dsimp only
        rw [h1'] at key ktp
        have htr : m'.trace = m.trace := ktp.1
        exact exec_rp N Δ v f m' key.1 key.2 (fun h => h0 (by rw [← htr]; exact h))
          (fun x h => h1 x (by rw [← htr]; exact h))
      · dsimp only
        rw [h1'] at key
        exact key

/-- Arrival bookkeeping restores `TOK` (Alg. 4 l. 3–10, p. 36): given `Good m` and an entry
port in the view whenever a move is pending, `arrive` keeps the stack (so `Adj`), records the
move `primP` of `vH` (top `vSr`, empty trace) as a one-record trace, and cancels the move back
of `vSrWait` (top `vH`, trace `[x]`, `p = x.2`) to the empty trace. -/
theorem arrive_good (u : NView) (m : Mem) (hg : Good m)
    (he : ∀ p, m.pending = some p → ∃ e, u.entry = some e) :
    Adj (arrive u m).stk ∧ TOK (arrive u m).stk (arrive u m).trace := by
  obtain ⟨hA, hT, hG⟩ := hg
  cases hp : m.pending with
  | none =>
    have ha : arrive u m = m := by simp [arrive, hp]
    rw [ha]
    exact ⟨hA, hT hp⟩
  | some p =>
    obtain ⟨e, he⟩ := he p hp
    obtain ⟨g1, g2, g3⟩ := hG p hp
    have hs : (arrive u m).stk = m.stk := by simp [arrive, hp, he]
    refine ⟨by rw [hs]; exact hA, fun h => ?_, fun h => ?_, fun h => ?_⟩
    · rw [hs] at h
      obtain ⟨x, hx, hpx⟩ := g1 h
      simp [arrive, hp, he, hx, hpx]
    · rw [hs] at h
      have h2 := g2 h
      simp [arrive, hp, he, h2]
    · rw [hs] at h
      exact absurd h g3

/-- Rule R4's automatic trigger (p. 35) keeps `Adj` and `TOK`: it either leaves the memory
unchanged or replaces the stack by `[r4go _, r4fin]`, which holds no Verify waiting frame. -/
theorem r4auto_good (u : NView) (m : Mem) (h : Adj m.stk ∧ TOK m.stk m.trace) :
    Adj (r4auto u m).stk ∧ TOK (r4auto u m).stk (r4auto u m).trace := by
  unfold r4auto
  split
  · simp [Adj, Clean, TOK]
  · exact h

open TokensProtocolTraceSound in
/-- If the trace of an agent at `x` reads back to H (`TraceBack`) and is one record `s`, then
`s.2` (the port by which the agent entered `x`) is a valid port of `x`, by `rev_valid`. This is
the hypothesis `h1` of `exec_rp`: the move `backP` of `vSrWait` is valid. -/
theorem deg_one (w : GraphInst) (b : Fin w.n) (x : Fin w.n) (t : List (ℕ × ℕ))
    (ht : TraceBack w b x t) (s : ℕ × ℕ) (hs : t = [s]) : s.2 < w.G.degree x := by
  subst hs
  obtain ⟨y, o, -, ho, hn, hr, -, -⟩ := ht
  rw [← hr, ← hn]
  exact w.G.rev_valid y o ho

open TokensProtocolTraceSound in
/-- One computational step of an agent keeps `Good`: for an agent at `x` satisfying the trace
invariant `AgentOK … .here` with `Good` memory, every memory decoded from the new state of
`(dobrevProtocol w).rule` is `Good`. Through the guard (`guard_passes`), `arrive_good`,
`r4auto_good`, `exec_rp` (with `degree_two_le` and `deg_one`) and `tok_of_gok` for an
out-of-range move; if the guard fires the state is unchanged (`guard_fires_keeps_state`). -/
theorem rule_good (w : GraphInst) (b : Fin w.n) (s : ℕ) (x : Fin w.n) (e : Option (Fin w.D))
    (v : LocalView w.D) (hdeg : v.degree = w.G.degree x) (hent : v.entry = e)
    (h : AgentOK w b .here s x e) (hg : ∀ m, Encodable.decode (α := Mem) s = some m → Good m) :
    ∀ m, Encodable.decode (α := Mem) ((dobrevProtocol w).rule s v).state = some m → Good m := by
  obtain ⟨_, m0, hdec, hhere⟩ := h
  have hg0 := hg m0 hdec
  simp only [dobrevProtocol, ofGeneric, genRule]
  by_cases hgd : opOK v (decorate w.D (coreRule w.n (delta w) s (forget v))).operation = true
  · rw [guard_passes _ _ _ hgd]
    have ha2 := arrive_ok w b m0 x e v hent hhere
    have ha1 := arrive_pending (forget v) m0
    have hent' : ∀ p, m0.pending = some p → ∃ e', (forget v).entry = some e' := by
      intro p hp
      unfold HereOK at hhere
      rw [hp] at hhere
      obtain ⟨y, q, -, -, -, -, -, he⟩ := hhere
      exact ⟨(w.G.rev y q).val, by simp [forget, hent, he]⟩
    have hAT := r4auto_good (forget v) _ (arrive_good (forget v) m0 hg0 hent')
    obtain ⟨hb1, hb2⟩ := r4auto_tp (forget v) (arrive (forget v) m0)
    have hfd : (forget v).degree = w.G.degree x := by simp [forget, hdeg]
    have hE := exec_tp w.n (delta w) (forget v) 256 (r4auto (forget v) (arrive (forget v) m0))
    have hR := exec_rp w.n (delta w) (forget v) 256 (r4auto (forget v) (arrive (forget v) m0))
      hAT.1 hAT.2 (fun _ => by rw [hfd]; exact TokensPortsInv.degree_two_le w x)
      (fun s' h => by rw [hfd]; exact deg_one w b x _ ha2 s' (by rw [← hb1]; exact h))
    unfold coreRule
    rw [hdec]
    simp only
    generalize r4auto (forget v) (arrive (forget v) m0) = m1 at hb1 hb2 hE hR
    rcases hx : exec w.n (delta w) (forget v) 256 m1 with ⟨op, a, wf, m'⟩ | m' | ⟨g, m'⟩
    · rw [hx] at hE hR
      obtain ⟨_, hpd⟩ := hE
      have hpn : m'.pending = none := by rw [hpd, hb2, ha1]
      cases a with
      | wait =>
        intro m hm
        simp only [decorate, Encodable.encodek, Option.some.injEq] at hm
        subst hm
        exact ⟨hR.1, fun _ => hR.2, fun p hp => by rw [hpn] at hp; cases hp⟩
      | go p =>
        by_cases hp : p < (forget v).degree
        · intro m hm
          simp only [hp, ↓reduceIte, decorate, Encodable.encodek, Option.some.injEq] at hm
          subst hm
          refine ⟨hR.1, fun h => by simp at h, fun q hq => ?_⟩
          simp only [Option.some.injEq] at hq
          subst hq
          exact hR.2.1
        · intro m hm
          simp only [hp, ↓reduceIte, decorate, Encodable.encodek, Option.some.injEq] at hm
          subst hm
          exact ⟨hR.1, fun _ => tok_of_gok hR.2.1 hR.2.2 hp,
            fun q hq => by rw [hpn] at hq; cases hq⟩
    · rw [hx] at hE hR
      obtain ⟨_, hpd⟩ := hE
      have hpn : m'.pending = none := by rw [hpd, hb2, ha1]
      intro m hm
      simp only [decorate, Encodable.encodek, Option.some.injEq] at hm
      subst hm
      exact ⟨hR.1, fun _ => hR.2, fun p hp => by rw [hpn] at hp; cases hp⟩
    · rw [hx] at hE hR
      obtain ⟨_, hpd⟩ := hE
      have hpn : m'.pending = none := by rw [hpd, hb2, ha1]
      intro m hm
      simp only [decorate, Encodable.encodek, Option.some.injEq] at hm
      subst hm
      exact ⟨hR.1, fun _ => hR.2, fun p hp => by rw [hpn] at hp; cases hp⟩
  · have hg' : opOK v (decorate w.D (coreRule w.n (delta w) s (forget v))).operation = false := by
      simpa using hgd
    obtain ⟨hs, _, _⟩ := guard_fires_keeps_state s v _ hg'
    rw [hs]
    exact hg

open TokensProtocolTraceSound in
/-- `compute` changes only the state of agent `i`, to the reply's state: if every agent's
memory and the reply's memory are `Good`, every agent's memory stays `Good`. -/
theorem good_compute {w : GraphInst} {k : ℕ} (c : Configuration w k) (i : Fin k)
    (r : Resources w k) (a : Reply w)
    (hc : ∀ j m, Encodable.decode (α := Mem) (c.agents.state j) = some m → Good m)
    (hi : ∀ m, Encodable.decode (α := Mem) a.state = some m → Good m) :
    ∀ j m, Encodable.decode (α := Mem) ((compute c i r a).agents.state j) = some m → Good m := by
  intro j m hm
  rw [(compute_fields c i r a).1] at hm
  by_cases hj : j = i
  · subst hj
    rw [Function.update_self] at hm
    exact hi m hm
  · rw [Function.update_of_ne hj] at hm
    exact hc j m hm

open TokensProtocolTraceSound in
/-- One `Step` from a reachable configuration keeps `Good` for every agent (`b ≠ H`): a delay
or a death changes no state; a node or arrival step applies `rule_good`, whose `AgentOK`
hypothesis comes from `TokensProtocolTraceSound.inv_reachable` (for an arrival, at the delivered
configuration, with the pending move just taken). -/
theorem good_step (w : GraphInst) (b : Fin w.n) (hb : b ≠ w.h) {k : ℕ} {c d : Configuration w k}
    {i : Fin k} {death : Bool} (hr : Reachable b (dobrevProtocol w) c)
    (hs : Step b (dobrevProtocol w) c d i death)
    (hc : ∀ j m, Encodable.decode (α := Mem) (c.agents.state j) = some m → Good m) :
    ∀ j m, Encodable.decode (α := Mem) (d.agents.state j) = some m → Good m := by
  have hinv := inv_reachable w b hb hr
  cases hs with
  | delay => exact hc
  | node _ r en _ _ =>
    apply good_compute c i r _ hc
    have hi := hinv i
    rw [en.1] at hi
    exact rule_good w b _ _ _ (localView c i) rfl rfl hi (hc i)
  | arrival _ p tail transit _ safe r _ _ =>
    have hsta : (delivered c b i p).agents.state = c.agents.state := by
      simp [delivered, arriveStep, net, safe]
    have hd : ∀ j m, Encodable.decode (α := Mem) ((delivered c b i p).agents.state j) = some m →
        Good m := by
      rw [hsta]; exact hc
    apply good_compute _ i r _ hd
    have hi : AgentOK w b .here ((delivered c b i p).agents.state i)
        ((delivered c b i p).agents.pos i) ((delivered c b i p).agents.entry i) := by
      have hpos : (delivered c b i p).agents.pos =
          Function.update c.agents.pos i (w.G.nbr (c.agents.pos i) p) := by
        simp [delivered, arriveStep, net, safe]
      have hent : (delivered c b i p).agents.entry =
          Function.update c.agents.entry i (some (w.G.rev (c.agents.pos i) p)) := by
        simp [delivered, arriveStep, net, safe]
      rw [hpos, hent, hsta]
      have h0 := hinv i
      rw [transit] at h0
      obtain ⟨hxb, hlt, m, hdec, hpd, hw⟩ := h0
      simp only [Function.update_self, AgentOK]
      refine ⟨safe, m, hdec, ?_⟩
      unfold HereOK
      rw [hpd]
      exact ⟨c.agents.pos i, p, rfl, hlt, hxb, hw, rfl, rfl⟩
    exact rule_good w b _ _ _ (localView (delivered c b i p) i) rfl rfl hi (hd i)
  | death _ p tail transit _ black =>
    have hst : (destroy c b i p).agents.state = c.agents.state := by
      simp [destroy, delivered, arriveStep, net, black]
    rw [hst]
    exact hc

/-- The initial memory `mem0` (stack `[ini0]`, empty trace, no pending move) is `Good`. -/
theorem good_mem0 : Good mem0 := by
  refine ⟨?_, fun _ => ?_, fun p hp => ?_⟩ <;> simp_all [Adj, Clean, TOK, mem0]

/-- **`Good` holds for every agent on every reachable configuration.** -/
theorem good_reachable (w : GraphInst) (b : Fin w.n) (hb : b ≠ w.h) {k : ℕ}
    {c : Configuration w k} (h : Reachable b (dobrevProtocol w) c) :
    ∀ j m, Encodable.decode (α := Mem) (c.agents.state j) = some m → Good m := by
  induction h with
  | initial =>
    intro j m hm
    have hs : (initial w k (dobrevProtocol w)).agents.state j = Encodable.encode mem0 := by
      rfl
    rw [hs, Encodable.encodek, Option.some.injEq] at hm
    subst hm
    exact good_mem0
  | next hr hs ih => exact good_step w b hb hr hs ih

/-- **Alg. 4 l. 3–10 (p. 36): an agent waiting in `vSrWait` is not at H.** On a reachable
configuration (`b ≠ H`), an agent present at a node whose decoded memory has top frame `vSrWait`
stands off the homebase. By `good_reachable` it has no pending move and a one-record trace, so
`dobrev_trace_sound` puts it at `nbr H o` for a valid port `o` of H, and `noLoops` gives
`nbr H o ≠ H`. The hypothesis `hx : Fr.exAfter ∈ m.stk` (the Verify continuation) is kept for
the caller `TokensLivelockVerifyRank.dobrev_verify_rank` but is not used. -/
theorem dobrev_vSrWait_off_home (w : GraphInst) (b : Fin w.n) (hb : b ≠ w.h) {k : ℕ}
    {c : Configuration w k} (hc : Reachable b (dobrevProtocol w) c) (i : Fin k) (m : Mem)
    (hm : Encodable.decode (α := Mem) (c.agents.state i) = some m)
    (hhere : c.agents.status i = .here) (htop : m.stk.head? = some Fr.vSrWait)
    (hx : Fr.exAfter ∈ m.stk) : c.agents.pos i ≠ w.h := by
  clear hx
  obtain ⟨-, hT, hG⟩ := good_reachable w b hb hc i m hm
  cases hp : m.pending with
  | some p => exact absurd htop (hG p hp).2.2
  | none =>
    obtain ⟨s, hs⟩ := len_one ((hT hp).2.2 htop)
    have htb := (TokensProtocolTraceSound.dobrev_trace_sound w b hb hc i m hm).1 hhere
    have ha : arrive (forget (localView c i)) m = m := by simp [arrive, hp]
    rw [ha, hs] at htb
    obtain ⟨y, o, -, ho, hn, -, -, hy⟩ := htb
    have hyh : y = w.h := hy
    subst hyh
    rw [← hn]
    exact w.noLoops _ o ho

end MobilityMatters.Survey.BlackHoleSearch.TokensLivelockVerifySrOff
