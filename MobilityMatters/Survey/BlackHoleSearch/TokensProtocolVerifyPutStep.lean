module

public import MobilityMatters.Survey.BlackHoleSearch.TokensProtocolVerifyPutPot
public import MobilityMatters.Survey.BlackHoleSearch.TokensProtocolWakePutCharge

@[expose] public section

/-!
# Lemma 7 (p. 40) support: the potential of one agent along a bounded-map prefix

Source: Dobrev, Flocchini, Královič and Santoro, TCS 472 (2013) 28–45. Split of hub #3245.
Route: `VPInv` holds for every agent's state of the execution (`vpInv_mem0`, `vpInv_rule`;
events of other agents, delays and deaths keep the state; `dobrev_states_coded`); at a node or
arrival event of `i` apply `vpPot_rule` with the view of `localView` (for an arrival, of
`delivered`), `hsmall`/`hshape` at `t`, and `hinf` for `hvb`; a centre gain at an event of `i` is a
put `(true, none)` of its reply (`Chosen`); otherwise `i`'s state and the centres are unchanged
(see `TokensProtocolWakePutCharge.step_charge` for the same glue).

| Source | Lean name | Status |
|---|---|---|
| per-step potential drop on the prefix | `dobrev_vp_pot_step` | STATED ONLY (stub) |
-/

namespace MobilityMatters.Survey.BlackHoleSearch.TokensProtocolVerifyPutStep
open MobilityMatters.Assemble.BlackHole
open MobilityMatters.Papers.BlackHoleModel hiding Protocol
open TokenPlaces TokensProtocolImplementation TokensProtocolVerifyPutInv TokensProtocolVerifyPutPot
open scoped Classical

/-- The potential of a protocol state (`0` on an undecodable code, which is never reached). -/
noncomputable def potS (N Δ s : ℕ) : ℕ :=
  match Encodable.decode (α := Mem) s with
  | some m => vpPot N Δ m
  | none => 0

/-! ## Status (hub #3296)

| Source | Lean name | Status |
|---|---|---|
| Lemma 7 (p. 40) support: per-step potential drop of agent `i` on the bounded-map prefix | `dobrev_vp_pot_step` | PROVED (standard axioms only; the map bounds `hsmall`, `hshape` and the storeroom-token fact `hinf` are the hypotheses fixed by the #3245 split) |
| every agent's state codes a memory satisfying `VPInv` | `vi_all` | PROVED |
| the stub table row above | (stub line kept verbatim as required) | superseded by this row |
-/

/-- A state is the code of a memory satisfying the stack invariant. -/
def VI (s : ℕ) : Prop := ∃ m : Mem, s = Encodable.encode m ∧ VPInv m

/-- Unfolding `potS` on a coded state: if the state `s` decodes to the memory `m`, its potential is
`vpPot N Δ m`. Used in `rule_pot` to rewrite both sides of `vpPot_rule` (the old state, the code of
`m`, and the reply's state, the code of the new memory `m'`). -/
theorem potS_of {N Δ s : ℕ} {m : Mem} (h : Encodable.decode (α := Mem) s = some m) :
    potS N Δ s = vpPot N Δ m := by
  simp only [potS, h]

/-- One reply of `dobrevProtocol w` keeps `VI`, for any view `v`: if `s` is the code of a memory `m`
with `VPInv m`, the reply's state is the code of a memory `m'` (`dobrev_rule_coded`) and `m'`
satisfies `VPInv` (`vpInv_rule`, applied with `Encodable.encodek`). Covers node events and arrivals
alike, since both apply the rule to the agent's state. -/
theorem rule_VI (w : GraphInst) (s : ℕ) (v : LocalView w.D) (h : VI s) :
    VI ((dobrevProtocol w).rule s v).state := by
  obtain ⟨m, rfl, hI⟩ := h
  obtain ⟨m', hm'⟩ := dobrev_rule_coded w _ v ⟨m, rfl⟩
  exact ⟨m', hm', vpInv_rule w _ v m m' (Encodable.encodek m) hI
    (by rw [hm', Encodable.encodek])⟩

/-- One event `Step b (dobrevProtocol w) c d j dth` keeps `VI` for every agent `i`. A node event or
an arrival changes only the state of the selected agent `j`, to the rule's reply (`compute_state`;
for an arrival the rule reads the state of `delivered c b j p`, which is `c`'s by
`delivered_state`), and `rule_VI` covers it; the states of the other agents are unchanged. A delay
keeps the configuration and a death in the black hole (`destroy`) keeps every state. -/
theorem step_VI (w : GraphInst) {k : ℕ} (b : Fin w.n) {c d : Configuration w k} {j : Fin k}
    {dth : Bool} (hs : Step b (dobrevProtocol w) c d j dth)
    (h : ∀ i, VI (c.agents.state i)) : ∀ i, VI (d.agents.state i) := by
  intro i
  cases hs with
  | delay => exact h i
  | node _ r en hc ht =>
    rw [compute_state, Function.update_apply]
    split_ifs
    · exact rule_VI w _ _ (h j)
    · exact h i
  | arrival _ p tail transit fifo safe r hc ht =>
    rw [compute_state, Function.update_apply, delivered_state]
    split_ifs
    · exact rule_VI w _ _ (h j)
    · exact h i
  | death _ p tail transit fifo black =>
    rw [show (destroy c b j p).agents.state = c.agents.state from delivered_state c b j p]
    exact h i

/-- **Every agent's state codes a memory satisfying `VPInv`**, at every time `t` of an execution of
`dobrevProtocol w` (any team size `k`, any black hole `b`). Induction on `t`: at time `0` every state
is the code of `mem0` (`e.starts`, `vpInv_mem0`); each step is `step_VI` on `e.next t`. This supplies
the hypothesis `hI` of `step_pot` in `dobrev_vp_pot_step`. -/
theorem vi_all (w : GraphInst) {k : ℕ} (b : Fin w.n) (e : Execution w k b (dobrevProtocol w)) :
    ∀ t i, VI ((e.config t).agents.state i) := by
  intro t
  induction t with
  | zero =>
    intro i
    rw [e.starts]
    exact ⟨mem0, rfl, vpInv_mem0⟩
  | succ t ih => exact step_VI w b (e.next t) ih

/-- One reply of the protocol for the selected agent: the potential inequality. -/
theorem rule_pot (w : GraphInst) {k : ℕ} (j : Fin k) (s : ℕ) (v : LocalView w.D)
    (r0 r : Resources w k) (x : Fin w.n)
    (hc : Chosen r0 r j x ((dobrevProtocol w).rule s v).operation)
    (hI : VI s) (hlen : ∀ m : Mem, Encodable.decode (α := Mem) s = some m → m.map.length < w.n)
    (hsh : ∀ m : Mem, Encodable.decode (α := Mem) s = some m →
      ∀ nd ∈ m.map, nd.ports.length = nd.deg ∧ nd.deg ≤ delta w)
    (hvb : ∀ m : Mem, Encodable.decode (α := Mem) s = some m → m.sr1 = true → m.sr2 = true →
      (∃ rest, m.stk = Fr.vBack 0 :: rest) → 0 < v.tokens none) :
    potS w.n (delta w) ((dobrevProtocol w).rule s v).state +
      (if (∃ y : Fin w.n, r0.places (y, none) < r.places (y, none)) ∧
          ∃ m : Mem, Encodable.decode (α := Mem) ((dobrevProtocol w).rule s v).state = some m ∧
            ∃ rest, m.stk = Fr.route [primP m] :: Fr.vLoop :: rest then 1 else 0) ≤
      potS w.n (delta w) s := by
  obtain ⟨m, rfl, hIm⟩ := hI
  have hm := Encodable.encodek m
  obtain ⟨m', hm'e⟩ := dobrev_rule_coded w _ v ⟨m, rfl⟩
  have hm' : Encodable.decode (α := Mem) ((dobrevProtocol w).rule (Encodable.encode m) v).state
      = some m' := by rw [hm'e, Encodable.encodek]
  have h := vpPot_rule w _ v m m' hm hIm (hlen m hm) (hsh m hm) (hvb m hm) hm'
  rw [potS_of hm', potS_of hm]
  split_ifs with hA
  · have hB : ((dobrevProtocol w).rule (Encodable.encode m) v).operation = some (true, none) ∧
        ∃ q rest, m'.stk = Fr.route q :: Fr.vLoop :: rest := by
      refine ⟨TokensProtocolWakePutCharge.chosen_inc hc hA.1, ?_⟩
      obtain ⟨m2, h2, rest, hr⟩ := hA.2
      rw [hm'] at h2
      obtain rfl := Option.some.inj h2
      exact ⟨_, rest, hr⟩
    rw [ite_eq_left_of_eq_true _ _ (eq_true hB)] at h
    exact h
  · omega

/-- One event `Step b (dobrevProtocol w) c d j dth` and a fixed agent `i`: the potential `potS` of
`i`'s state does not rise, and it drops by at least one when the event is `i`'s (`j = i`), some node
centre gains a token, and `i`'s new memory `m` has stack `route [primP m] :: vLoop :: _` (the vSr put
of Verify, Alg. 4).

Hypotheses: `hI`, `i`'s state satisfies `VI`; `hlen` and `hsh`, every memory that `i`'s state decodes
to has fewer than `w.n` map nodes, each with `ports.length = deg ≤ delta w`; `hinf`, for the selected
agent `j` at a non-death event (`dth = false`) whose memory has `sr1`, `sr2` set and top frame
`vBack 0`: if `j` is in transit through port `p`, the node `w.G.nbr (pos j) p` it arrives at holds a
centre token, and if `j` is `here` and `Enabled`, its current node holds one.

Proof by cases on the step. A delay changes nothing. A node event of `i` is `rule_pot` with the view
`localView c i` and the second half of `hinf`. An arrival of `i` through port `p` is `rule_pot` with
the view of `delivered c b i p`, whose position is `w.G.nbr (c.agents.pos i) p` (`delivered_pos`,
from `safe`), and the first half of `hinf`. An event of another agent keeps `i`'s state and the
indicator is `0` (`j ≠ i`); a death keeps every state and every place, so the indicator is `0`. -/
theorem step_pot (w : GraphInst) {k : ℕ} (b : Fin w.n) (i : Fin k)
    {c d : Configuration w k} {j : Fin k} {dth : Bool}
    (hs : Step b (dobrevProtocol w) c d j dth) (hI : VI (c.agents.state i))
    (hlen : ∀ m : Mem, Encodable.decode (α := Mem) (c.agents.state i) = some m →
      m.map.length < w.n)
    (hsh : ∀ m : Mem, Encodable.decode (α := Mem) (c.agents.state i) = some m →
      ∀ nd ∈ m.map, nd.ports.length = nd.deg ∧ nd.deg ≤ delta w)
    (hinf : ∀ m : Mem, Encodable.decode (α := Mem) (c.agents.state j) = some m →
      m.sr1 = true → m.sr2 = true → (∃ rest, m.stk = Fr.vBack 0 :: rest) → dth = false →
      (∀ p, c.agents.status j = .transit p →
        0 < c.resources.places (w.G.nbr (c.agents.pos j) p, none)) ∧
      (c.agents.status j = .here → Enabled c j →
        0 < c.resources.places (c.agents.pos j, none))) :
    potS w.n (delta w) (d.agents.state i) +
      (if j = i ∧
          (∃ x : Fin w.n, c.resources.places (x, none) < d.resources.places (x, none)) ∧
          ∃ m : Mem, Encodable.decode (α := Mem) (d.agents.state i) = some m ∧
            ∃ rest, m.stk = Fr.route [primP m] :: Fr.vLoop :: rest then 1 else 0) ≤
      potS w.n (delta w) (c.agents.state i) := by
  cases hs with
  | delay => simp
  | node _ r en hc ht =>
    by_cases hji : j = i
    · subst hji
      have := rule_pot w j (c.agents.state j) (localView c j) c.resources r (c.agents.pos j) hc
        hI hlen hsh (fun m hm h1 h2 h3 => (hinf m hm h1 h2 h3 rfl).2 en.1 en)
      simp only [compute_resources, compute_state, Function.update_self, true_and]
      exact this
    · have hst : (compute c j r ((dobrevProtocol w).rule (c.agents.state j)
          (localView c j))).agents.state i = c.agents.state i := by
        rw [compute_state, Function.update_of_ne (Ne.symm hji)]
      rw [hst]
      simp [hji]
  | arrival _ p tail transit fifo safe r hc ht =>
    have hds := delivered_state c b j p
    by_cases hji : j = i
    · subst hji
      have hs : (delivered c b j p).agents.state j = c.agents.state j := by rw [hds]
      have hpos := delivered_pos c b j p safe
      have := rule_pot w j ((delivered c b j p).agents.state j) (localView (delivered c b j p) j)
        c.resources r (w.G.nbr (c.agents.pos j) p) hc (by rw [hs]; exact hI)
        (by rw [hs]; exact hlen) (by rw [hs]; exact hsh) (fun m hm h1 h2 h3 => by
          rw [hs] at hm
          have h4 := (hinf m hm h1 h2 h3 rfl).1 p transit
          show 0 < (delivered c b j p).resources.places ((delivered c b j p).agents.pos j, none)
          rw [hpos]
          exact h4)
      simp only [compute_resources, compute_state, Function.update_self, true_and]
      exact le_trans this (le_of_eq (congrArg _ hs))
    · have hst : (compute (delivered c b j p) j r ((dobrevProtocol w).rule
          ((delivered c b j p).agents.state j) (localView (delivered c b j p) j))).agents.state i
          = c.agents.state i := by
        rw [compute_state, Function.update_of_ne (Ne.symm hji), hds]
      rw [hst]
      simp [hji]
  | death _ p tail transit fifo black =>
    have hds : (destroy c b j p).agents.state = c.agents.state := delivered_state c b j p
    have hpl : (destroy c b j p).resources.places = c.resources.places := rfl
    rw [hds, hpl]
    simp

/-- **Lemma 7 (p. 40) support, per step on the bounded-map prefix** (the statement fixed by the
#3245 split). For an execution `e` of `dobrevProtocol w` with `delta w + 1` agents and every time
`t < T`, the potential `potS w.n (delta w)` of agent `i`'s state does not rise from `t` to `t + 1`,
and drops by at least one when the event at `t` is `i`'s, some node centre gains a token, and `i`'s
new memory `m` has stack `route [primP m] :: vLoop :: _` (a counted vSr put).

Hypotheses: `hsmall`, before `T` every agent's map has fewer than `w.n` nodes; `hshape`, at every
time every map node satisfies `ports.length = deg ≤ delta w`; `hinf`, the storeroom-token fact for
the selected agent at a non-death event whose memory has `sr1`, `sr2` and top frame `vBack 0` (the
arrival node of a transit agent, or the current node of an enabled agent at a node, holds a centre
token). `hb`, `hn` and `hΔ` are part of the stub and not used by the proof.

Proof: `step_pot` on the step `e.next t`, with `vi_all` for `VI` of `i`'s state and the hypotheses at
time `t`. -/
theorem dobrev_vp_pot_step (w : GraphInst) (b : Fin w.n) (hb : b ≠ w.h)
    (e : Execution w (delta w + 1) b (dobrevProtocol w)) (T : ℕ) (i : Fin (delta w + 1))
    (hn : 3 ≤ w.n) (hΔ : 1 ≤ delta w)
    (hsmall : ∀ t, t < T → ∀ j m,
      Encodable.decode (α := Mem) ((e.config t).agents.state j) = some m → m.map.length < w.n)
    (hshape : ∀ t j (m : Mem), Encodable.decode (α := Mem) ((e.config t).agents.state j) = some m →
      ∀ nd ∈ m.map, nd.ports.length = nd.deg ∧ nd.deg ≤ delta w)
    (hinf : ∀ t (m : Mem),
      Encodable.decode (α := Mem) ((e.config t).agents.state (e.selected t)) = some m →
      m.sr1 = true → m.sr2 = true → (∃ rest, m.stk = Fr.vBack 0 :: rest) → e.death t = false →
      (∀ p, (e.config t).agents.status (e.selected t) = .transit p →
        0 < (e.config t).resources.places
          (w.G.nbr ((e.config t).agents.pos (e.selected t)) p, none)) ∧
      ((e.config t).agents.status (e.selected t) = .here → Enabled (e.config t) (e.selected t) →
        0 < (e.config t).resources.places ((e.config t).agents.pos (e.selected t), none)))
    (t : ℕ) (ht : t < T) :
    potS w.n (delta w) ((e.config (t+1)).agents.state i) +
      (if e.selected t = i ∧
          (∃ x : Fin w.n, (e.config t).resources.places (x, none) <
            (e.config (t+1)).resources.places (x, none)) ∧
          ∃ m : Mem, Encodable.decode (α := Mem) ((e.config (t+1)).agents.state i) = some m ∧
            ∃ rest, m.stk = Fr.route [primP m] :: Fr.vLoop :: rest then 1 else 0) ≤
      potS w.n (delta w) ((e.config t).agents.state i) := by
  exact step_pot w b i (e.next t) (vi_all w b e t i) (fun m hm => hsmall t ht i m hm)
    (fun m hm => hshape t i m hm) (fun m hm => hinf t m hm)

end MobilityMatters.Survey.BlackHoleSearch.TokensProtocolVerifyPutStep
