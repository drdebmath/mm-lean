module

public import MobilityMatters.Survey.BlackHoleSearch.TokensProtocolImplementation

@[expose] public section

/-!
# Lemma 6 (p. 40) per agent, the counting layer: link removals by one agent ≤ its initial rank

Source: Dobrev, Flocchini, Královič and Santoro, TCS 472 (2013) 28–45.
Piece of hub #3242 (Lemma 6, p. 40, per-agent count): the execution-level glue. Given any
invariant `Inv` and rank `rank` on decoded memories such that one core-rule step from a memory
satisfying `Inv` on a bounded map (`map.length < N`, ports shaped) keeps `Inv`, never raises the
rank and strictly lowers it when the core rule takes a port token, the number of steps before `T`
in which agent `i` removes a token from a link is at most the rank of the initial memory.

| Source | Lean name | Status |
|---|---|---|
| Lemma 6, p. 40 (counting layer) | `dobrev_agent_count_of_rank` | PROVED (from the hypotheses `hstep`, `hsmall`, `hshape`, `hinf` of the statement; the core-rule rank facts are the sibling piece) |
| helper: no port take without a core port take | `chosen_no_port_take` | PROVED |
| helper: one guarded step keeps `Inv`, rank monotone | `core_step`, `sel_step` | PROVED |
| helper: other agents' states unchanged | `other_state` | PROVED |

The paper's Lemma 6 (p. 40) bounds the *global* number of link-token removals by
`4NM(N-1)(Δ+1)`; this file proves only the per-agent counting step (removals by agent `i` before
`T` are at most `rank mem0`). Summing over the `Δ + 1` agents and the concrete rank bound are not
in this file. Places `(x, some q)` are the link (port) places of `TokenPlaces`; `(x, none)` is
the centre of node `x`. Ports `#1 … #d` of the paper are `0 … d-1`.
-/

namespace MobilityMatters.Survey.BlackHoleSearch.TokensProtocolAgentCount
open MobilityMatters.Assemble.BlackHole
open MobilityMatters.Papers.BlackHoleModel hiding Protocol
open TokenPlaces TokensProtocolImplementation
open scoped Classical

/-- **No port take, no port decrease.** Let `op` be a core-rule operation over natural-number
places (`none` = no operation, `some (true, p)` = put, `some (false, p)` = take; `p = none` is the
centre). If `op` is not a take from a port (`hop`), then every token change `r0 → r` of agent `j`
at node `x` that is `Chosen` for its `D`-typed form `convOp w.D op` leaves every port place
`(y, some q)` with at least as many tokens as before. Cases: no operation (or a port `≥ w.D`,
which `convOp` drops) keeps `r0`; a centre take changes only `(x, none)`; a put raises one place.
Used by `core_step` to turn a port decrease into a core port take. -/
theorem chosen_no_port_take {w : GraphInst} {k : ℕ} (r0 r : TokenPlaces.Resources w k)
    (j : Fin k) (x : Fin w.n) (op : Option (Bool × Option ℕ))
    (hop : ∀ q, op ≠ some (false, some q))
    (hc : TokenPlaces.Chosen r0 r j x (convOp w.D op)) :
    ∀ y (q : Fin w.D), r0.places (y, some q) ≤ r.places (y, some q) := by
  intro y q
  rcases op with _ | ⟨_ | _, p⟩
  · have hr : r = r0 := hc
    rw [hr]
  · rcases p with _ | p0
    · rw [show convOp w.D (some (false, none)) = some (false, none) from rfl] at hc
      obtain ⟨_, _, _, rfl⟩ := hc
      simp only [replace]
      rw [Function.update_of_ne (by simp)]
    · exact absurd rfl (hop p0)
  · cases hp : convPlace w.D p with
    | none =>
      rw [show convOp w.D (some (true, p)) = none by simp [convOp, hp]] at hc
      have hr : r = r0 := hc
      rw [hr]
    | some q' =>
      rw [show convOp w.D (some (true, p)) = some (true, q') by simp [convOp, hp]] at hc
      obtain ⟨_, _, rfl⟩ := hc
      simp only [replace]
      by_cases hz : (y, some q) = (x, q')
      · rw [hz, Function.update_self]; omega
      · rw [Function.update_of_ne hz]

/-- **One guarded rule application** (`guard ∘ decorate ∘ coreRule`, the rule of
`dobrevProtocol`) from a state `s` decoding to a memory `m` with `Inv m`, a bounded map
(`hsm`: `m.map.length < w.n`), shaped ports (`hsh`: each map node has `deg` port entries and
`deg ≤ Δ`) and, if both storerooms are known and the top frame is `vBack 0`, a token at the
centre of the view (`hcen`, the case where `vBack 0` takes the centre token, Alg. 4 l. 20).
Given the per-step facts `hstep` of the core rule and a `Chosen` token change `r0 → r` for the
guarded operation, the new state decodes to some `m'` with `Inv m'`, `rank m' ≤ rank m`, and
`rank m' < rank m` whenever some port place `(y, some q)` lost a token. If the guard fires, the
state and resources are unchanged (`guard_fires_keeps_state`); otherwise a port decrease comes
from a core port take (`chosen_no_port_take`), where `hstep` gives the strict drop. -/
theorem core_step (w : GraphInst) (Inv : Mem → Prop) (rank : Mem → ℕ)
    (hstep : ∀ (s : ℕ) (m : Mem) (u : NView), Encodable.decode (α := Mem) s = some m → Inv m →
      m.map.length < w.n → (∀ nd ∈ m.map, nd.ports.length = nd.deg ∧ nd.deg ≤ delta w) →
      (m.sr1 = true → m.sr2 = true → (∃ rest, m.stk = Fr.vBack 0 :: rest) → 0 < u.tokens none) →
      ∀ m', Encodable.decode (α := Mem) (coreRule w.n (delta w) s u).state = some m' →
        Inv m' ∧ rank m' ≤ rank m ∧
        (∀ q, (coreRule w.n (delta w) s u).op = some (false, some q) → rank m' < rank m))
    {k : ℕ} (s : ℕ) (m : Mem) (v : LocalView w.D) (r0 r : TokenPlaces.Resources w k)
    (x : Fin w.n) (j : Fin k)
    (hdec : Encodable.decode (α := Mem) s = some m) (hInv : Inv m)
    (hsm : m.map.length < w.n) (hsh : ∀ nd ∈ m.map, nd.ports.length = nd.deg ∧ nd.deg ≤ delta w)
    (hcen : m.sr1 = true → m.sr2 = true → (∃ rest, m.stk = Fr.vBack 0 :: rest) →
      0 < v.tokens none)
    (hc : TokenPlaces.Chosen r0 r j x
      (guard s v (decorate w.D (coreRule w.n (delta w) s (forget v)))).operation) :
    ∃ m', Encodable.decode (α := Mem)
        (guard s v (decorate w.D (coreRule w.n (delta w) s (forget v)))).state = some m' ∧
      Inv m' ∧ rank m' ≤ rank m ∧
      ((∃ (y : Fin w.n) (q : Fin w.D), r.places (y, some q) < r0.places (y, some q)) →
        rank m' < rank m) := by
  cases hok : opOK v (decorate w.D (coreRule w.n (delta w) s (forget v))).operation with
  | false =>
    obtain ⟨hs1, hs2, -⟩ := guard_fires_keeps_state s v _ hok
    rw [hs2] at hc
    have hr : r = r0 := hc
    subst hr
    rw [hs1]
    exact ⟨m, hdec, hInv, le_refl _, fun ⟨_, _, h⟩ => absurd h (lt_irrefl _)⟩
  | true =>
    rw [guard_passes _ _ _ hok] at hc ⊢
    obtain ⟨m', hm'⟩ : ∃ m', Encodable.decode (α := Mem)
        (coreRule w.n (delta w) s (forget v)).state = some m' := by
      rcases coreRule_state w.n (delta w) s (forget v) with h | ⟨m'', h⟩
      · exact ⟨m, by rw [h]; exact hdec⟩
      · exact ⟨m'', by rw [h, Encodable.encodek]⟩
    have hcen' : m.sr1 = true → m.sr2 = true → (∃ rest, m.stk = Fr.vBack 0 :: rest) →
        0 < (forget v).tokens none := hcen
    obtain ⟨h1, h2, h3⟩ := hstep s m (forget v) hdec hInv hsm hsh hcen' m' hm'
    refine ⟨m', hm', h1, h2, fun hdecr => ?_⟩
    by_cases hq : ∃ q, (coreRule w.n (delta w) s (forget v)).op = some (false, some q)
    · obtain ⟨q, hq⟩ := hq
      exact h3 q hq
    · obtain ⟨y, q, hlt⟩ := hdecr
      exact absurd hlt (not_lt.2 (chosen_no_port_take r0 r j x _
        (fun q h => hq ⟨q, h⟩) hc y q))

/-- **One execution step of the selected agent.** For a `TokenPlaces.Step` of agent `j` from
`c` to `d` (black hole `b`, death flag `dth`) under `dobrevProtocol w`, starting from a state that
decodes to `m` with `Inv m`, a bounded map and shaped ports, the new state of `j` decodes to `m'`
with `Inv m'`, `rank m' ≤ rank m`, and `rank m' < rank m` if some port place lost a token.
`hinf` supplies `hcen` of `core_step` when no death occurs: for an agent in transit through
port `p`, a centre token at the far node `w.G.nbr (pos j) p` (arrival step); for an enabled agent
at a node, a centre token there (node step). Delay and death steps keep the state (`m' = m`) and
lower no port (a delay keeps `c`; a death changes only carry and loss counts). -/
theorem sel_step (w : GraphInst) (b : Fin w.n) (Inv : Mem → Prop) (rank : Mem → ℕ)
    (hstep : ∀ (s : ℕ) (m : Mem) (u : NView), Encodable.decode (α := Mem) s = some m → Inv m →
      m.map.length < w.n → (∀ nd ∈ m.map, nd.ports.length = nd.deg ∧ nd.deg ≤ delta w) →
      (m.sr1 = true → m.sr2 = true → (∃ rest, m.stk = Fr.vBack 0 :: rest) → 0 < u.tokens none) →
      ∀ m', Encodable.decode (α := Mem) (coreRule w.n (delta w) s u).state = some m' →
        Inv m' ∧ rank m' ≤ rank m ∧
        (∀ q, (coreRule w.n (delta w) s u).op = some (false, some q) → rank m' < rank m))
    {k : ℕ} {c d : TokenPlaces.Configuration w k} {j : Fin k} {dth : Bool}
    (hs : TokenPlaces.Step b (dobrevProtocol w) c d j dth) (m : Mem)
    (hdec : Encodable.decode (α := Mem) (c.agents.state j) = some m) (hInv : Inv m)
    (hsm : m.map.length < w.n) (hsh : ∀ nd ∈ m.map, nd.ports.length = nd.deg ∧ nd.deg ≤ delta w)
    (hinf : m.sr1 = true → m.sr2 = true → (∃ rest, m.stk = Fr.vBack 0 :: rest) → dth = false →
      (∀ p, c.agents.status j = .transit p →
        0 < c.resources.places (w.G.nbr (c.agents.pos j) p, none)) ∧
      (c.agents.status j = .here → Enabled c j → 0 < c.resources.places (c.agents.pos j, none))) :
    ∃ m', Encodable.decode (α := Mem) (d.agents.state j) = some m' ∧ Inv m' ∧
      rank m' ≤ rank m ∧
      ((∃ (x : Fin w.n) (q : Fin w.D),
        d.resources.places (x, some q) < c.resources.places (x, some q)) → rank m' < rank m) := by
  cases hs with
  | delay => exact ⟨m, hdec, hInv, le_refl _, fun ⟨_, _, h⟩ => absurd h (lt_irrefl _)⟩
  | node _ r en hc ht =>
    rw [compute_state, Function.update_self]
    obtain ⟨m', h1, h2, h3, h4⟩ := core_step w Inv rank hstep (c.agents.state j) m
      (localView c j) c.resources r (c.agents.pos j) j hdec hInv hsm hsh
      (fun a1 a2 a3 => (hinf a1 a2 a3 rfl).2 en.1 en) hc
    exact ⟨m', h1, h2, h3, fun hd => h4 (by simpa only [compute_resources] using hd)⟩
  | arrival _ p tail transit fifo safe r hc ht =>
    rw [compute_state, Function.update_self]
    have hdec' : Encodable.decode (α := Mem) ((delivered c b j p).agents.state j) = some m := by
      rw [delivered_state]; exact hdec
    have hcen : m.sr1 = true → m.sr2 = true → (∃ rest, m.stk = Fr.vBack 0 :: rest) →
        0 < (localView (delivered c b j p) j).tokens none := by
      intro a1 a2 a3
      show 0 < c.resources.places ((delivered c b j p).agents.pos j, none)
      rw [delivered_pos c b j p safe]
      exact (hinf a1 a2 a3 rfl).1 p transit
    obtain ⟨m', h1, h2, h3, h4⟩ := core_step w Inv rank hstep
      ((delivered c b j p).agents.state j) m (localView (delivered c b j p) j) c.resources r
      (w.G.nbr (c.agents.pos j) p) j hdec' hInv hsm hsh hcen hc
    exact ⟨m', h1, h2, h3, fun hd => h4 (by simpa only [compute_resources] using hd)⟩
  | death _ p tail transit fifo black =>
    refine ⟨m, ?_, hInv, le_refl _, fun ⟨_, _, h⟩ => absurd h (lt_irrefl _)⟩
    show Encodable.decode (α := Mem) ((delivered c b j p).agents.state j) = some m
    rw [delivered_state]; exact hdec

/-- A step of agent `j` leaves the state of every other agent unchanged. -/
theorem other_state (w : GraphInst) (b : Fin w.n) {k : ℕ} {c d : TokenPlaces.Configuration w k}
    {j : Fin k} {dth : Bool} (hs : TokenPlaces.Step b (dobrevProtocol w) c d j dth)
    (i : Fin k) (hij : i ≠ j) : d.agents.state i = c.agents.state i := by
  cases hs with
  | delay => rfl
  | node _ r en hc ht => rw [compute_state, Function.update_of_ne hij]
  | arrival _ p tail transit fifo safe r hc ht =>
    rw [compute_state, Function.update_of_ne hij, delivered_state]
  | death _ p tail transit fifo black => exact congrFun (delivered_state c b j p) i

/-- **Lemma 6 (p. 40), per agent, counting layer.** In an execution `e` of `dobrevProtocol w`
with the team of `Δ + 1` agents (`delta w + 1`) and black hole `b`, the number of times
`t < T` at which agent `i` is selected and some link (port) place `(x, some q)` holds fewer
tokens in `e.config (t+1)` than in `e.config t` is at most `rank mem0`.
Hypotheses, on an arbitrary invariant `Inv` and rank `rank` of decoded memories:
`h0`: the initial memory satisfies `Inv`; `hstep`: one core-rule step from a memory with `Inv`,
a map shorter than `w.n`, shaped ports and the `vBack 0` centre-token condition keeps `Inv`, does
not raise `rank`, and lowers it strictly when the core rule takes a token from a port (the
cautious-step take of R1, p. 32); `hsmall`: before `T`, every agent's decoded map is shorter
than `w.n`; `hshape`: every decoded map node always has `deg` port entries and `deg ≤ Δ`;
`hinf`: the centre-token facts of `sel_step` for the selected agent at each time.
Proof: induction on `t ≤ T` of `count(t) + rank(mem of i at t) ≤ rank mem0`, using
`sel_step` at steps of `i` and `other_state` at steps of other agents. The concrete rank and
`hstep` are the sibling pieces of hub #3242; the paper's global bound is not derived here. -/
theorem dobrev_agent_count_of_rank (w : GraphInst) (b : Fin w.n)
    (e : Execution w (delta w + 1) b (dobrevProtocol w)) (T : ℕ) (i : Fin (delta w + 1))
    (Inv : Mem → Prop) (rank : Mem → ℕ) (h0 : Inv mem0)
    (hstep : ∀ (s : ℕ) (m : Mem) (u : NView), Encodable.decode (α := Mem) s = some m → Inv m →
      m.map.length < w.n → (∀ nd ∈ m.map, nd.ports.length = nd.deg ∧ nd.deg ≤ delta w) →
      (m.sr1 = true → m.sr2 = true → (∃ rest, m.stk = Fr.vBack 0 :: rest) → 0 < u.tokens none) →
      ∀ m', Encodable.decode (α := Mem) (coreRule w.n (delta w) s u).state = some m' →
        Inv m' ∧ rank m' ≤ rank m ∧
        (∀ q, (coreRule w.n (delta w) s u).op = some (false, some q) → rank m' < rank m))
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
        0 < (e.config t).resources.places ((e.config t).agents.pos (e.selected t), none))) :
    ((Finset.range T).filter (fun t => e.selected t = i ∧ ∃ (x : Fin w.n) (q : Fin w.D),
      (e.config (t+1)).resources.places (x, some q) <
        (e.config t).resources.places (x, some q))).card ≤ rank mem0 := by
  suffices key : ∀ t, t ≤ T → ∃ m, Encodable.decode (α := Mem) ((e.config t).agents.state i) =
      some m ∧ Inv m ∧
      ((Finset.range t).filter (fun t => e.selected t = i ∧ ∃ (x : Fin w.n) (q : Fin w.D),
        (e.config (t+1)).resources.places (x, some q) <
          (e.config t).resources.places (x, some q))).card + rank m ≤ rank mem0 by
    obtain ⟨m, -, -, h⟩ := key T le_rfl
    omega
  intro t
  induction t with
  | zero =>
    intro _
    refine ⟨mem0, ?_, h0, by simp⟩
    rw [e.starts]
    exact Encodable.encodek mem0
  | succ t ih =>
    intro ht
    obtain ⟨m, hdec, hInv, hle⟩ := ih (by omega)
    have htT : t < T := by omega
    by_cases hji : e.selected t = i
    · have hdec' : Encodable.decode (α := Mem) ((e.config t).agents.state (e.selected t)) =
          some m := by rw [hji]; exact hdec
      obtain ⟨m', h1, h2, h3, h4⟩ := sel_step w b Inv rank hstep (e.next t) m hdec' hInv
        (hsmall t htT _ m hdec') (hshape t _ m hdec') (hinf t m hdec')
      rw [hji] at h1
      refine ⟨m', h1, h2, ?_⟩
      rw [Finset.range_add_one, Finset.filter_insert]
      split_ifs with hc
      · have := h4 hc.2
        refine le_trans (Nat.add_le_add_right (Finset.card_insert_le _ _) _) ?_
        omega
      · omega
    · have hst := other_state w b (e.next t) i (Ne.symm hji)
      refine ⟨m, by rw [hst]; exact hdec, hInv, ?_⟩
      rw [Finset.range_add_one, Finset.filter_insert]
      split_ifs with hc
      · exact absurd hc.1 hji
      · exact hle

end MobilityMatters.Survey.BlackHoleSearch.TokensProtocolAgentCount
