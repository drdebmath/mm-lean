module

public import MobilityMatters.Survey.BlackHoleSearch.TokensProtocolImplementation
public import MobilityMatters.Survey.BlackHoleSearch.TokensProtocolDeadlockPorts
public import MobilityMatters.Survey.BlackHoleSearch.TokensProtocolGuardHand

@[expose] public section

/-!
# Dobrev et al. (2013), Lemmas 3 and 12 (pp. 32, 41–43): frozen link tokens mark the black hole

Source: Dobrev, Flocchini, Královič, Santoro, TCS 472 (2013) 28–45 [Dobrev2013Tokens], R1
(cautious step, p. 32) and §4 (pp. 41–43). A token is put on a link only by the cautious step
(`Fr.cs0`); its owner either dies through that link or returns (`cs1`) and removes it (`cs2`).
The `Scheduler` delivers every agent in transit and activates every enabled agent, so once every
place other than the centre of H is frozen, a token still lying on a link lies on a link leading
to the black hole.

Proof. On every reachable configuration a token on a port not leading to the black hole has an
owner (`TokensProtocolDeadlock.l15_portInv_reachable`): an agent with `cs1` on top travelling
through that port, or with `cs2` on top travelling back or back and enabled with an empty waiting
set. The owner's fields change only when it is selected (`other_fields`), and the `Scheduler`
selects it (`first_selection`). At its first selection a `cs1` owner arrives (death would mean the
link leads to the black hole) and runs `cs1`, becoming a `cs2` owner on its way back
(`owner_step`); at its first selection a `cs2` owner takes the token: the take is legal by the
hand bookkeeping (`TokensProtocolGuardHand.dobrev_token_bookkeeping`, `cs2_take`), and death is
impossible since the black hole holds no token. The take contradicts the frozen board.

| Source | Lean name | Status |
|---|---|---|
| R1 (p. 32) + finite traversal/wakeup (p. 31): frozen link tokens lead to the black hole | `dobrev_frozen_port_tokens_black` | PROVED |
| R1 (p. 32): `cs2` takes its token when the hand discipline holds | `cs2_take` | PROVED |
| R1 (p. 32): one step of the owner of a link token | `owner_step` | PROVED |
-/

namespace MobilityMatters.Survey.BlackHoleSearch.TokensLivelockSuspendPorts
open MobilityMatters.Assemble.BlackHole
open MobilityMatters.Papers.BlackHoleModel hiding Protocol
open TokenPlaces TokensProtocolImplementation

/-- The owner of the token on port `q` of `x` has `cs1 q` on top of its stack. -/
def IsCs1 {w : GraphInst} {k : ℕ} (c : Configuration w k) (i : Fin k) (q : Fin w.D) : Prop :=
  ∃ m : Mem, Encodable.decode (α := Mem) (c.agents.state i) = some m ∧ ∃ ini rest,
    m.stk = .cs1 q.val ini :: rest

/-- Second half of the ownership of the token on port `q` of `x` (R1, p. 32): `cs2 q` on top,
on the way back to `x` or back at `x` with an empty waiting set. -/
def Cs2Owns {w : GraphInst} {k : ℕ} (c : Configuration w k) (i : Fin k) (x : Fin w.n)
    (q : Fin w.D) : Prop :=
  ∃ m : Mem, Encodable.decode (α := Mem) (c.agents.state i) = some m ∧ ∃ ini rest,
    m.stk = .cs2 q.val ini :: rest ∧
      ((∃ e, c.agents.status i = .transit e ∧ w.G.nbr (c.agents.pos i) e = x) ∨
        (c.agents.status i = .here ∧ c.agents.pos i = x ∧ c.waitFor i = ∅))

/-- A `cs2` owner is an owner (R1, p. 32): `Cs2Owns c i x q` is the second disjunct of
`TokensProtocolDeadlock.L15Owns c i x q`. Used in `dobrev_frozen_port_tokens_black` to feed a
`cs2` owner back into `owner_step` and into the `Scheduler` argument. -/
theorem cs2Owns_owns {w : GraphInst} {k : ℕ} {c : Configuration w k} {i : Fin k} {x : Fin w.n}
    {q : Fin w.D} (h : Cs2Owns c i x q) : TokensProtocolDeadlock.L15Owns c i x q := by
  obtain ⟨m, hm, ini, rest, hs, h⟩ := h
  exact ⟨m, hm, ini, rest, Or.inr ⟨hs, h⟩⟩

/-- `Cs2Owns` depends only on the state, status, position and waiting set of agent `i`: if `d`
agrees with `c` on these four fields of `i`, a `cs2` owner of the token on port `q` of `x` in `c`
is one in `d`. With `other_fields`, a step of another agent keeps the ownership (the `cs2`
analogue of `TokensProtocolDeadlock.l15_owns_transfer`). -/
theorem cs2Owns_transfer {w : GraphInst} {k : ℕ} {c d : Configuration w k} {i : Fin k}
    {x : Fin w.n} {q : Fin w.D} (ho : Cs2Owns c i x q) (h1 : d.agents.state i = c.agents.state i)
    (h2 : d.agents.status i = c.agents.status i) (h3 : d.agents.pos i = c.agents.pos i)
    (h4 : d.waitFor i = c.waitFor i) : Cs2Owns d i x q := by
  obtain ⟨m, hm, ini, rest, hs, h⟩ := ho
  exact ⟨m, by rw [h1]; exact hm, ini, rest, hs, by rw [h2, h3, h4]; exact h⟩

/-- A step of another agent leaves the state, status, position and waiting set of `i`. -/
theorem other_fields {w : GraphInst} {k : ℕ} {b : Fin w.n} {P : Protocol w}
    {c d : Configuration w k} {j i : Fin k} {death : Bool} (hst : Step b P c d j death)
    (hij : i ≠ j) :
    d.agents.state i = c.agents.state i ∧ d.agents.status i = c.agents.status i ∧
      d.agents.pos i = c.agents.pos i ∧ d.waitFor i = c.waitFor i := by
  cases hst with
  | delay => exact ⟨rfl, rfl, rfl, rfl⟩
  | node _ r en hch ht =>
    exact ⟨by rw [compute_state, Function.update_of_ne hij],
      by rw [TokensProtocolDeadlock.l15_compute_status', Function.update_of_ne hij],
      by rw [TokensProtocolDeadlock.l15_compute_pos'],
      by rw [TokensProtocolDeadlock.l15_compute_waitFor', Function.update_of_ne hij]⟩
  | arrival _ p tail transit fifo safe r hch ht =>
    obtain ⟨dpos, _, dsta, dstt, dwf, _⟩ := TokensProtocolDeadlock.l15_delivered_fields c b j p safe
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [compute_state, Function.update_of_ne hij, dstt]
    · rw [TokensProtocolDeadlock.l15_compute_status', Function.update_of_ne hij, dsta,
        Function.update_of_ne hij]
    · rw [TokensProtocolDeadlock.l15_compute_pos', dpos, Function.update_of_ne hij]
    · rw [TokensProtocolDeadlock.l15_compute_waitFor', Function.update_of_ne hij, dwf]
  | death _ p tail transit fifo black =>
    obtain ⟨dpos, dsta, dstt, dwf, _⟩ := TokensProtocolDeadlock.l15_destroy_fields c b j p black
    exact ⟨by rw [dstt], by rw [dsta, Function.update_of_ne hij], by rw [dpos], by rw [dwf]⟩

/-- The first selection of `i` from time `s` on, with a property kept while `i` is not selected. -/
theorem first_selection {α : Type*} (Q : ℕ → Prop) (sel : ℕ → α) (i : α) (s : ℕ) (hQ : Q s)
    (hkeep : ∀ v, sel v ≠ i → Q v → Q (v + 1)) (hex : ∃ u, s ≤ u ∧ sel u = i) :
    ∃ u, s ≤ u ∧ sel u = i ∧ Q u := by
  classical
  have hP : ∃ d, sel (s + d) = i := by
    obtain ⟨u, hu, hsu⟩ := hex
    exact ⟨u - s, by rw [Nat.add_sub_cancel' hu]; exact hsu⟩
  have key : ∀ d, d ≤ Nat.find hP → Q (s + d) := by
    intro d
    induction d with
    | zero => intro _; simpa using hQ
    | succ d ih =>
      intro hd
      exact hkeep _ (Nat.find_min hP (Nat.lt_of_succ_le hd)) (ih (Nat.le_of_succ_le hd))
  exact ⟨s + Nat.find hP, Nat.le_add_right _ _, Nat.find_spec hP, key _ le_rfl⟩

/-- R1 (p. 32), third move: with `cs2 q` on top and the hand discipline of the requested
operation, the rule takes the token from port `q` (the guard passes). -/
theorem cs2_take (w : GraphInst) (s : ℕ) (v : LocalView w.D) (m0 : Mem)
    (hd : Encodable.decode (α := Mem) s = some m0) {q : Fin w.D} {ini : Bool} {rest : List Fr}
    (hs : m0.stk = .cs2 q.val ini :: rest)
    (hH : TokensProtocolGuardHand.HandOK v
      (decorate w.D (coreRule w.n (delta w) s (forget v))).operation) :
    (genRule w.n (delta w) w.D s v).operation = some (false, some q) := by
  have hinh : inhibit (arrive (forget v) m0).stk = true := by
    rw [arrive_stk, hs]; simp [inhibit]
  have hex : ∃ m'', exec w.n (delta w) (forget v) 256 (r4auto (forget v) (arrive (forget v) m0)) =
      .act (some (false, some q.val)) .wait [] m'' := by
    rw [TokensProtocolDeadlock.l15_r4auto_inhibit _ _ hinh]
    simp only [exec, arrive_stk, hs, step1]
    exact ⟨_, rfl⟩
  obtain ⟨m'', hex⟩ := hex
  have hcore : coreRule w.n (delta w) s (forget v) =
      ⟨some (false, some q.val), Encodable.encode m'', .wait, [], none⟩ := by
    unfold coreRule
    simp only [hd, hex]
  have hdec : (decorate w.D (coreRule w.n (delta w) s (forget v))).operation =
      some (false, some q) := by
    rw [hcore]; simp [decorate, convOp, convPlace, q.isLt]
  obtain ⟨h1, h2, h3⟩ := hH.2 (some q) hdec
  have hok : opOK v (decorate w.D (coreRule w.n (delta w) s (forget v))).operation = true := by
    rw [hdec]; simp [opOK, h1, h2, h3]
  unfold genRule TokensProtocolImplementation.guard
  split
  · exact hdec
  · exact absurd hok ‹_›

/-- One step of the agent owning the token on port `q` of `x`, while that token is not removed
and the link does not lead to the black hole: the owner had `cs1 q` on top and now owns the token
with `cs2 q` on top. -/
theorem owner_step (w : GraphInst) (b : Fin w.n) (hb : b ≠ w.h)
    {c d : Configuration w (delta w + 1)} {i : Fin (delta w + 1)} {death : Bool}
    {x : Fin w.n} {q : Fin w.D} (hR : Reachable b (dobrevProtocol w) c)
    (hst : Step b (dobrevProtocol w) c d i death) (ho : TokensProtocolDeadlock.L15Owns c i x q)
    (hnb : w.G.nbr x q ≠ b)
    (hinc : c.resources.places (x, some q) ≤ d.resources.places (x, some q))
    (hpos : 0 < c.resources.places (x, some q)) :
    IsCs1 c i q ∧ Cs2Owns d i x q := by
  obtain ⟨_, hbh, _, _, _⟩ := TokensProtocolDeadlock.l15_portInv_reachable w b hb hR
  have hbook := TokensProtocolGuardHand.dobrev_token_bookkeeping w b hb hR
  obtain ⟨m, hm, ini, rest, h⟩ := ho
  cases hst with
  | delay _ asleep notTransit =>
    exfalso
    rcases h with ⟨_, htr, _, _⟩ | ⟨_, ⟨e', htr, _⟩ | ⟨hh, _, hwf⟩⟩
    · exact notTransit _ htr
    · exact notTransit _ htr
    · exact asleep ⟨hh, Or.inr (Or.inl hwf)⟩
  | node _ r en hch ht =>
    exfalso
    have hhere : c.agents.status i = .here := en.1
    rcases h with ⟨_, htr, _, _⟩ | ⟨hstk, ⟨e', htr, _⟩ | ⟨_, hpx, _⟩⟩
    · rw [hhere] at htr; cases htr
    · rw [hhere] at htr; cases htr
    · have htake : ((dobrevProtocol w).rule (c.agents.state i) (localView c i)).operation =
          some (false, some q) := cs2_take w _ _ m hm hstk (hbook.1 i en)
      rw [htake] at hch
      have hr := TokensProtocolDeadlock.l15_chosen_take hch
      rw [compute_resources, ← hpx, hr] at hinc
      rw [← hpx] at hpos
      omega
  | arrival _ p tail transit fifo safe r hch ht =>
    obtain ⟨dpos, dent, _, dstt, _, _⟩ := TokensProtocolDeadlock.l15_delivered_fields c b i p safe
    have hpa : (delivered c b i p).agents.pos i = w.G.nbr (c.agents.pos i) p := by
      rw [dpos, Function.update_self]
    have hm' : Encodable.decode (α := Mem) ((delivered c b i p).agents.state i) = some m := by
      rw [dstt]; exact hm
    rcases h with ⟨hstk, htr, hpx, hqv⟩ | ⟨hstk, ⟨e', htr, hnx⟩ | ⟨hh, _, _⟩⟩
    · rw [transit] at htr
      injection htr with hpq
      subst hpq
      have hpv : p.val < w.G.degree (c.agents.pos i) := by rw [hpx]; exact hqv
      have hent : (localView (delivered c b i p) i).entry = some (w.G.rev (c.agents.pos i) p) := by
        show (delivered c b i p).agents.entry i = _
        rw [dent, Function.update_self]
      have hel : (w.G.rev (c.agents.pos i) p).val < (localView (delivered c b i p) i).degree := by
        show _ < w.G.degree ((delivered c b i p).agents.pos i)
        rw [hpa]; exact w.G.rev_valid _ _ hpv
      obtain ⟨_, hgo, m', hst', hstk'⟩ :=
        TokensProtocolDeadlock.l15_rule_cs1 w _ (localView (delivered c b i p) i) m hm' hstk _
          hent hel
      refine ⟨⟨m, hm, ini, rest, hstk⟩, m', ?_, ini, rest, hstk',
        Or.inl ⟨w.G.rev (c.agents.pos i) p, ?_, ?_⟩⟩
      · rw [compute_state, Function.update_self,
          show ((dobrevProtocol w).rule _ _).state = _ from hst']
        exact Encodable.encodek m'
      · rw [TokensProtocolDeadlock.l15_compute_status', Function.update_self,
          show ((dobrevProtocol w).rule _ _).action = _ from hgo]
        have hel' : (w.G.rev (c.agents.pos i) p).val <
            w.G.degree ((delivered c b i p).agents.pos i) := hel
        simp [afterAct, net, hel']
      · rw [TokensProtocolDeadlock.l15_compute_pos', hpa, ← hpx]
        exact w.G.rev_spec _ _ hpv
    · exfalso
      rw [transit] at htr
      injection htr with hpe
      subst hpe
      have htake : ((dobrevProtocol w).rule ((delivered c b i p).agents.state i)
          (localView (delivered c b i p) i)).operation = some (false, some q) :=
        cs2_take w _ _ m hm' hstk (hbook.2 i p tail transit fifo safe)
      rw [htake] at hch
      have hr := TokensProtocolDeadlock.l15_chosen_take hch
      rw [compute_resources, ← hnx, hr] at hinc
      rw [← hnx] at hpos
      omega
    · rw [transit] at hh; cases hh
  | death _ p tail transit fifo black =>
    exfalso
    rcases h with ⟨_, htr, hpx, _⟩ | ⟨_, ⟨e', htr, hnx⟩ | ⟨hh, _, _⟩⟩
    · rw [transit] at htr
      injection htr with hpq
      subst hpq
      exact hnb (by rw [← hpx]; exact black)
    · rw [transit] at htr
      injection htr with hpe
      subst hpe
      have hxb : x = b := by rw [← hnx]; exact black
      subst hxb
      rw [hbh] at hpos
      exact lt_irrefl 0 hpos
    · rw [transit] at hh; cases hh

/-- **R1 (p. 32) with finite traversal and finite wakeup (p. 31): frozen link tokens lead to the
black hole** (Lemmas 3 and 12, pp. 32, 41–43). For the token protocol on `w` with `delta w + 1`
agents, a black hole `b ≠ w.h` and an execution `e` obeying the `Scheduler`: if from some time on
no place other than the centre of H, `(w.h, none)`, changes its token count, then from that time
on every token on a port `q` of a node `x` lies on a link leading to the black hole
(`w.G.nbr x q = b`). Otherwise the token has an owner (`TokensProtocolDeadlock.l15_portInv_reachable`);
at its first selection a `cs1` owner becomes a `cs2` owner (`owner_step`), and at its next
selection `owner_step` would need `cs1` on top of a stack with `cs2` on top, a contradiction. -/
theorem dobrev_frozen_port_tokens_black (w : GraphInst) (b : Fin w.n) (hb : b ≠ w.h)
    (e : Execution w (delta w + 1) b (dobrevProtocol w)) (hs : Scheduler e)
    (hother : ∃ T, ∀ t, T ≤ t → ∀ z : Fin w.n × Place w.D, z ≠ (w.h, none) →
      (e.config (t+1)).resources.places z = (e.config t).resources.places z) :
    ∃ T, ∀ t, T ≤ t → ∀ (x : Fin w.n) (q : Fin w.D),
      0 < (e.config t).resources.places (x, some q) → w.G.nbr x q = b := by
  obtain ⟨T, hT⟩ := hother
  refine ⟨T, fun t ht x q hq => ?_⟩
  by_contra hnb
  have hfz : ∀ s, t ≤ s → (e.config s).resources.places (x, some q) =
      (e.config t).resources.places (x, some q) := by
    intro s hts
    induction s, hts using Nat.le_induction with
    | base => rfl
    | succ s hts ih =>
      rw [hT s (le_trans ht hts) (x, some q) (by intro h; simp at h), ih]
  have hinc : ∀ s, t ≤ s → (e.config s).resources.places (x, some q) ≤
      (e.config (s+1)).resources.places (x, some q) := by
    intro s hts; rw [hfz s hts, hfz (s+1) (by omega)]
  have hpos : ∀ s, t ≤ s → 0 < (e.config s).resources.places (x, some q) := by
    intro s hts; rw [hfz s hts]; exact hq
  have hR := fun s => execution_reachable e s
  obtain ⟨_, _, _, _, h4⟩ := TokensProtocolDeadlock.l15_portInv_reachable w b hb (hR t)
  obtain ⟨i, ho⟩ := h4 x q hq hnb
  have hsel : ∀ s, TokensProtocolDeadlock.L15Owns (e.config s) i x q →
      ∃ u, s ≤ u ∧ e.selected u = i := by
    intro s ho'
    obtain ⟨_, _, _, _, h⟩ := ho'
    rcases h with ⟨_, htr, _, _⟩ | ⟨_, ⟨e', htr, _⟩ | ⟨hh, _, hwf⟩⟩
    · obtain ⟨u, hu, hsu, _⟩ := hs.1 s i q htr; exact ⟨u, hu, hsu⟩
    · obtain ⟨u, hu, hsu, _⟩ := hs.1 s i e' htr; exact ⟨u, hu, hsu⟩
    · obtain ⟨u, hu, hsu, _⟩ := hs.2 s i ⟨hh, Or.inr (Or.inl hwf)⟩; exact ⟨u, hu, hsu⟩
  have hkeep1 : ∀ s, e.selected s ≠ i → TokensProtocolDeadlock.L15Owns (e.config s) i x q →
      TokensProtocolDeadlock.L15Owns (e.config (s+1)) i x q := by
    intro s hne ho'
    obtain ⟨a1, a2, a3, a4⟩ := other_fields (e.next s) (Ne.symm hne)
    exact TokensProtocolDeadlock.l15_owns_transfer ho' a1 a2 a3 a4
  have hkeep2 : ∀ s, e.selected s ≠ i → Cs2Owns (e.config s) i x q →
      Cs2Owns (e.config (s+1)) i x q := by
    intro s hne ho'
    obtain ⟨a1, a2, a3, a4⟩ := other_fields (e.next s) (Ne.symm hne)
    exact cs2Owns_transfer ho' a1 a2 a3 a4
  obtain ⟨u1, hu1, hs1, ho1⟩ := first_selection (fun s => TokensProtocolDeadlock.L15Owns
    (e.config s) i x q) e.selected i t ho hkeep1 (hsel t ho)
  have hstep1 := e.next u1
  rw [hs1] at hstep1
  obtain ⟨_, hc2⟩ := owner_step w b hb (hR u1) hstep1 ho1 hnb (hinc u1 hu1) (hpos u1 hu1)
  obtain ⟨u2, hu2, hs2, ho2⟩ := first_selection (fun s => Cs2Owns (e.config s) i x q)
    e.selected i (u1+1) hc2 hkeep2 (hsel _ (cs2Owns_owns hc2))
  have hstep2 := e.next u2
  rw [hs2] at hstep2
  obtain ⟨⟨m, hm, ini, rest, hstk⟩, _⟩ := owner_step w b hb (hR u2) hstep2 (cs2Owns_owns ho2)
    hnb (hinc u2 (by omega)) (hpos u2 (by omega))
  obtain ⟨m', hm', _, _, hstk', _⟩ := ho2
  have hmm := TokensProtocolDeadlock.l15_decode_unique hm hm'
  subst hmm
  rw [hstk] at hstk'
  simp at hstk'

end MobilityMatters.Survey.BlackHoleSearch.TokensLivelockSuspendPorts
