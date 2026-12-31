module

public import MobilityMatters.Survey.BlackHoleSearch.TokensProtocolImplementation
public import MobilityMatters.Survey.BlackHoleSearch.TokensProtocolFairRun
public import MobilityMatters.Survey.BlackHoleSearch.TokensLivelockVerifySrOff
public import MobilityMatters.Survey.BlackHoleSearch.TokensLivelockVerifyStepRank

@[expose] public section

/-!
# Dobrev et al. (2013), Lemma 11 (p. 41): a rank for moves within Verify on a frozen board

Source: Dobrev, Flocchini, Královič, Santoro, TCS 472 (2013) 28–45 [Dobrev2013Tokens], Alg. 4
(p. 36) and Lemma 11 (p. 41). On one event that leaves every place other than the centre of H
unchanged, an agent that carries a Verify continuation (`Fr.exAfter` on its stack) before and
after the event does not increase a lexicographic rank, and strictly decreases it when the event
is its own departure. Used by `TokensLivelockVerifyTail.dobrev_verify_departures_stop`.

| Source | Lean name | Status |
|---|---|---|
| Alg. 4, Lemma 11 (pp. 36, 41), moves within Verify on a frozen board | `dobrev_verify_rank` | PROVED (subtasks done) via #3302 (`TokensLivelockVerifyForm.dobrev_verify_form`), #3303 (`TokensLivelockVerifySrOff.dobrev_vSrWait_off_home`), #3305 (`TokensLivelockVerifyStepRank.coreRule_verify_rank`, which uses #3304) |
| the rank of an agent in a configuration | `mu` | DEFINED |
| own step at a node, through the guard | `own_rule` | PROVED from #3305 |
| rank facts: entry value and centre count | `traceLen_some`, `vTop_head`, `vRank_t_irrel`, `vRank_mono` | PROVED |
| other agents keep state and entry | `step_other_state` | PROVED |

Proof: `μ = mu w`, the rank `TokensLivelockVerifyStepRank.vRank` of the decoded memory, read with
the centre count and entry port of the agent's node when it is at a node and with `0`, `some 0`
otherwise. Own node step and own arrival: `own_rule` (guard passes: `coreRule_verify_rank`;
guard fires: same state, no token operation); an arrival compares with the transit rank by
`vRank_mono` (an empty centre ranks highest; the trace length after the pending arrival does not
depend on the entry value). A death keeps the state. Another agent's event keeps state, status,
node and entry (`TokensProtocolFairRun.step_other`, `step_other_state`); the centre of the node
changes only at H (frozen board), and an agent at H does not wait in `vSrWait`
(`dobrev_vSrWait_off_home`), the only segment whose rank reads the centre. Waiting is never
assumed to end.
-/

namespace MobilityMatters.Survey.BlackHoleSearch.TokensLivelockVerifyRank
open MobilityMatters.Assemble.BlackHole
open MobilityMatters.Papers.BlackHoleModel hiding Protocol
open TokenPlaces TokensProtocolImplementation

open TokensLivelockVerifyStepRank in
/-- The trace length read by the rank does not depend on the entry port, as long as some entry
port is given: `arrive` (Alg. 1 bookkeeping) uses the entry only to fill the second component
of the new trace step, so `traceLen m (some r) = traceLen m (some r')`. Used by `vRank_mono`. -/
theorem traceLen_some (m : Mem) (r r' : ℕ) : traceLen m (some r) = traceLen m (some r') := by
  unfold traceLen arrive
  rcases m.pending with _ | p
  · rfl
  · rcases m.trace with _ | ⟨s, t⟩
    · rfl
    · by_cases h : p = s.2 <;> simp [h]

open TokensLivelockVerifyStepRank in
/-- If the Verify segment `vTop s` (the frames above the first `exAfter`) is exactly
`[vSrWait]`, then `vSrWait` is the top frame of `s`. Used by `vRank_t_irrel`. -/
theorem vTop_head {s : List Fr} (h : vTop s = [Fr.vSrWait]) : s.head? = some Fr.vSrWait := by
  cases s with
  | nil => simp [vTop] at h
  | cons f s =>
    simp only [vTop, List.takeWhile_cons] at h
    split at h
    · simp only [List.cons.injEq] at h; simp [h.1]
    · simp at h

open TokensLivelockVerifyStepRank in
/-- The centre count `t` matters to `vRank` only in the waiting segment `vSrWait` (Alg. 4
l. 3-10, p. 36): when the top frame of the stack is not `vSrWait`, the rank is the same for any
two centre counts `t`, `t'`. This lets `dobrev_verify_rank` ignore a change of the centre of H
caused by another agent. -/
theorem vRank_t_irrel (N Δ : ℕ) (m : Mem) (t t' : ℕ) (e : Option ℕ)
    (h : m.stk.head? ≠ some Fr.vSrWait) : vRank N Δ m t e = vRank N Δ m t' e := by
  have h' : vTop m.stk ≠ [Fr.vSrWait] := fun h2 => h (vTop_head h2)
  simp only [vRank, h', false_and, ↓reduceIte]

open TokensLivelockVerifyStepRank in
/-- The rank in transit (centre count `0`, any entry `some r'`) bounds the rank at a node with
any centre count `t` and any entry `some r`. An occupied centre in `vSrWait` gives phase `2`,
below the phase `5` of `vSrWait` read with an empty centre; otherwise the centre count is
irrelevant and the trace length does not depend on the entry (`traceLen_some`). Used for the
arrival case of `dobrev_verify_rank`. -/
theorem vRank_mono (N Δ : ℕ) (m : Mem) (t r r' : ℕ) :
    vRank N Δ m t (some r) ≤ vRank N Δ m 0 (some r') := by
  by_cases h : vTop m.stk = [Fr.vSrWait] ∧ t ≠ 0
  · simp only [vRank, h, ne_eq, not_true_eq_false, and_false, ↓reduceIte]
    exact le_of_lt (Prod.Lex.toLex_lt_toLex.2 (Or.inl
      (by rw [show vStage m.ex.beta.length [Fr.vSrWait] = (5, 0, 0) from rfl]; norm_num)))
  · have e1 : vRank N Δ m t (some r) = vRank N Δ m 0 (some r) := by
      simp only [vRank, h, ↓reduceIte, ne_eq, not_true_eq_false, and_false]
    rw [e1]
    simp only [vRank, traceLen_some m r r', le_refl]

open TokensLivelockVerifyStepRank in
/-- The rank of agent `i` in a configuration: `vRank` of its decoded memory, read at its node
(centre tokens and entry port) when it is at a node, and with `0`, `some 0` otherwise. -/
noncomputable def mu (w : GraphInst) {k : ℕ} (c : Configuration w k) (i : Fin k) :
    ℕ ×ₗ ℕ ×ₗ ℕ ×ₗ ℕ ×ₗ ℕ ×ₗ ℕ :=
  vRank w.n (delta w) ((Encodable.decode (α := Mem) (c.agents.state i)).getD mem0)
    (if c.agents.status i = .here then c.resources.places (c.agents.pos i, none) else 0)
    (if c.agents.status i = .here then (c.agents.entry i).map Fin.val else some 0)

/-- An event of another agent keeps the state and the entry port of `i`. -/
theorem step_other_state {w : GraphInst} {k : ℕ} {b : Fin w.n} {P : TokenPlaces.Protocol w}
    {c d : Configuration w k} {j i : Fin k} {death : Bool} (hs : Step b P c d j death)
    (hij : j ≠ i) :
    d.agents.state i = c.agents.state i ∧ d.agents.entry i = c.agents.entry i := by
  have hne := Ne.symm hij
  cases hs with
  | delay _ _ _ => exact ⟨rfl, rfl⟩
  | node _ r _ _ _ =>
    rw [TokensProtocolFairRun.compute_agents]
    simp [actStep, Function.update_of_ne hne]
  | arrival _ p tail _ _ _ r _ _ =>
    rw [TokensProtocolFairRun.compute_agents]
    simp only [actStep, Function.update_of_ne hne, delivered, arriveStep]
    split_ifs <;> simp [Function.update_of_ne hne]
  | death _ p tail _ _ _ =>
    simp only [destroy, delivered, arriveStep]
    split_ifs <;> simp [Function.update_of_ne hne]

open TokensLivelockVerifyStepRank TokensLivelockVerifyForm in
/-- The own computational step of a Verify agent at a node (after a possible delivery). -/
theorem own_rule (w : GraphInst) {k : ℕ} (c0 : Configuration w k) (i : Fin k)
    (r : Resources w k) (m : Mem)
    (hm : Encodable.decode (α := Mem) (c0.agents.state i) = some m)
    (hv : VShape m.stk)
    (hch : Chosen c0.resources r i (c0.agents.pos i)
      ((dobrevProtocol w).rule (c0.agents.state i) (localView c0 i)).operation)
    (m' : Mem)
    (hd : Encodable.decode (α := Mem) ((compute c0 i r
      ((dobrevProtocol w).rule (c0.agents.state i) (localView c0 i))).agents.state i) = some m')
    (hx : Fr.exAfter ∈ m'.stk) :
    mu w (compute c0 i r ((dobrevProtocol w).rule (c0.agents.state i) (localView c0 i))) i ≤
        vRank w.n (delta w) m (tok (forget (localView c0 i)) none)
          (forget (localView c0 i)).entry ∧
    (∀ p, (compute c0 i r ((dobrevProtocol w).rule (c0.agents.state i)
        (localView c0 i))).agents.status i = .transit p →
      mu w (compute c0 i r ((dobrevProtocol w).rule (c0.agents.state i) (localView c0 i))) i <
        vRank w.n (delta w) m (tok (forget (localView c0 i)) none)
          (forget (localView c0 i)).entry) := by
  have hst : ∀ R : Reply w, (compute c0 i r R).agents.state i = R.state := by
    intro R; rw [compute_state]; simp
  have hstat : ∀ R : Reply w, (compute c0 i r R).agents.status i =
      afterAct (net w.G) (c0.agents.pos i) R.action := by
    intro R; rw [TokensProtocolFairRun.compute_agents]; simp [actStep]
  have hpos : ∀ R : Reply w, (compute c0 i r R).agents.pos i = c0.agents.pos i := by
    intro R; rw [TokensProtocolFairRun.compute_pos]
  have hent : ∀ R : Reply w, (compute c0 i r R).agents.entry i = c0.agents.entry i := by
    intro R; rw [TokensProtocolFairRun.compute_agents]; rfl
  have hres : ∀ R : Reply w, (compute c0 i r R).resources = r := fun R => compute_resources _ _ _ _
  have eS : ((dobrevProtocol w).rule (c0.agents.state i) (localView c0 i)).state =
      (guard (c0.agents.state i) (localView c0 i) (decorate w.D (coreRule w.n (delta w)
        (c0.agents.state i) (forget (localView c0 i))))).state := rfl
  have eA : ((dobrevProtocol w).rule (c0.agents.state i) (localView c0 i)).action =
      (guard (c0.agents.state i) (localView c0 i) (decorate w.D (coreRule w.n (delta w)
        (c0.agents.state i) (forget (localView c0 i))))).action := rfl
  have eO : ((dobrevProtocol w).rule (c0.agents.state i) (localView c0 i)).operation =
      (guard (c0.agents.state i) (localView c0 i) (decorate w.D (coreRule w.n (delta w)
        (c0.agents.state i) (forget (localView c0 i))))).operation := rfl
  generalize (dobrevProtocol w).rule (c0.agents.state i) (localView c0 i) = R at *
  rw [hst] at hd
  have hmu0 : mu w (compute c0 i r R) i = vRank w.n (delta w) m'
      (if afterAct (net w.G) (c0.agents.pos i) R.action = .here then
        r.places (c0.agents.pos i, none) else 0)
      (if afterAct (net w.G) (c0.agents.pos i) R.action = .here then
        (c0.agents.entry i).map Fin.val else some 0) := by
    simp only [mu, hst, hd, Option.getD_some, hstat, hpos, hent, hres]
  rw [hmu0]
  generalize hcr : coreRule w.n (delta w) (c0.agents.state i) (forget (localView c0 i)) = cr at *
  by_cases hg : opOK (localView c0 i) (decorate w.D cr).operation = true
  · rw [guard_passes _ _ _ hg] at eS eA eO
    rw [eS] at hd
    have hD := coreRule_verify_rank w.n (delta w) (c0.agents.state i) (forget (localView c0 i))
      m hm hv m'
    rw [hcr] at hD
    obtain ⟨hstop, hgo, hwait⟩ := hD hd hx
    cases hca : cr.act with
    | stop => exact absurd hca hstop
    | go p =>
      have hp : p < (forget (localView c0 i)).degree :=
        coreRule_go_lt _ _ _ _ p (by rw [hcr]; exact hca)
      have hpD : p < w.D := lt_of_lt_of_le hp (localView_degree_le c0 i)
      have hact : R.action = .go ⟨p, hpD⟩ := by rw [eA]; exact decorate_go cr p hpD hca
      have haf : afterAct (net w.G) (c0.agents.pos i) R.action = .transit ⟨p, hpD⟩ := by
        rw [hact]; simp only [afterAct, net]
        simp only [show p < w.G.degree (c0.agents.pos i) from hp, ↓reduceIte]
      rw [haf]
      simp only [reduceCtorEq, ↓reduceIte]
      have hlt := hgo p hca
      exact ⟨le_of_lt hlt, fun _ _ => hlt⟩
    | wait =>
      have hact : R.action = .wait := by rw [eA]; simp [decorate, hca]
      have haf : afterAct (net w.G) (c0.agents.pos i) R.action = .here := by
        rw [hact]; rfl
      rw [haf]
      simp only [↓reduceIte]
      refine ⟨hwait hca _ _ ?_, fun q hq => by rw [hstat, haf] at hq; cases hq⟩
      intro hop
      have hRo : R.operation = none := by rw [eO]; simp [decorate, hop, convOp]
      rw [hRo] at hch
      simp only [Chosen] at hch
      rw [hch]; rfl
  · have hg' : opOK (localView c0 i) (decorate w.D cr).operation = false := by simpa using hg
    obtain ⟨h1, h2, h3⟩ := guard_fires_keeps_state _ _ _ hg'
    rw [← eS] at h1
    rw [← eO] at h2
    rw [← eA] at h3
    rw [h1, hm, Option.some.injEq] at hd
    subst hd
    rw [h3]
    simp only [afterAct, ↓reduceIte]
    rw [h2] at hch
    simp only [Chosen] at hch
    subst hch
    exact ⟨le_refl _, fun q hq => by rw [hstat, h3] at hq; cases hq⟩

/-- **Lemma 11 (Dobrev et al. 2013, p. 41), moves within Verify on a frozen board.** For the
protocol `dobrevProtocol w` with `delta w + 1` agents and a black hole `b ≠ H`, there is a rank
`μ` (in a lexicographic product of six naturals) such that, for every step `c → c'` of agent `j`
from a reachable configuration `c`, if the step leaves every place except the centre of H
unchanged, and agent `i` carries a Verify continuation (`Fr.exAfter` on its decoded stack) both
before and after, then `μ c' i ≤ μ c i`, and the inequality is strict when the step is `i`'s
own and leaves `i` in transit (a departure). The witness is `mu w`. Waiting is never assumed to
end. Used by `TokensLivelockVerifyTail.dobrev_verify_departures_stop`. -/
theorem dobrev_verify_rank (w : GraphInst) (b : Fin w.n) (hb : b ≠ w.h) :
    ∃ μ : Configuration w (delta w + 1) → Fin (delta w + 1) → ℕ ×ₗ ℕ ×ₗ ℕ ×ₗ ℕ ×ₗ ℕ ×ₗ ℕ,
      ∀ (c c' : Configuration w (delta w + 1)) (j i : Fin (delta w + 1)) (d : Bool),
        Reachable b (dobrevProtocol w) c → Step b (dobrevProtocol w) c c' j d →
        (∀ z : Fin w.n × Place w.D, z ≠ (w.h, none) → c'.resources.places z = c.resources.places z) →
        (∃ m : Mem, Encodable.decode (α := Mem) (c.agents.state i) = some m ∧ Fr.exAfter ∈ m.stk) →
        (∃ m' : Mem, Encodable.decode (α := Mem) (c'.agents.state i) = some m' ∧
          Fr.exAfter ∈ m'.stk) →
        μ c' i ≤ μ c i ∧ (j = i → ∀ p, c'.agents.status i = .transit p → μ c' i < μ c i) := by
  refine ⟨mu w, ?_⟩
  intro c c' j i d hc hs hfz ⟨m, hm, hx⟩ ⟨m', hm', hx'⟩
  have hv : TokensLivelockVerifyForm.VShape m.stk :=
    TokensLivelockVerifyForm.dobrev_verify_form w b hc i m hm hx
  by_cases hji : j = i
  · subst hji
    cases hs with
    | delay _ _ hnot => exact ⟨le_refl _, fun _ p hp => absurd hp (hnot p)⟩
    | node _ r hen hch hchg =>
      obtain ⟨h1, h2⟩ := own_rule w c j r m hm hv hch m' hm' hx'
      have hmu : mu w c j = TokensLivelockVerifyStepRank.vRank w.n (delta w) m (tok (forget (localView c j)) none)
          (forget (localView c j)).entry := by
        simp only [mu, hm, Option.getD_some, hen.1, ↓reduceIte]; rfl
      rw [hmu]
      exact ⟨h1, fun _ p hp => h2 p hp⟩
    | arrival _ p tail htr hfifo hsafe r hch hchg =>
      have hm0 : Encodable.decode (α := Mem) ((delivered c b j p).agents.state j) = some m := by
        rw [delivered_state]; exact hm
      have hp0 : (delivered c b j p).agents.pos j = w.G.nbr (c.agents.pos j) p := by
        simp [delivered, arriveStep, net, hsafe]
      have hch0 : Chosen (delivered c b j p).resources r j ((delivered c b j p).agents.pos j)
          ((dobrevProtocol w).rule ((delivered c b j p).agents.state j)
            (localView (delivered c b j p) j)).operation := by
        rw [hp0]; exact hch
      obtain ⟨h1, h2⟩ := own_rule w (delivered c b j p) j r m hm0 hv hch0 m' hm' hx'
      have hent : (forget (localView (delivered c b j p) j)).entry =
          some (w.G.rev (c.agents.pos j) p).val := by
        simp [forget, localView, delivered, arriveStep, net, hsafe]
      rw [hent] at h1 h2
      have hmu : mu w c j = TokensLivelockVerifyStepRank.vRank w.n (delta w) m 0 (some 0) := by
        simp [mu, hm, htr]
      have hmono := vRank_mono w.n (delta w) m (tok (forget (localView (delivered c b j p) j)) none)
        (w.G.rev (c.agents.pos j) p).val 0
      rw [hmu]
      exact ⟨le_trans h1 hmono, fun _ q hq => lt_of_lt_of_le (h2 q hq) hmono⟩
    | death _ p tail htr hfifo hblack =>
      have hst : (destroy c b j p).agents.state j = c.agents.state j := by
        show (delivered c b j p).agents.state j = _
        rw [delivered_state]
      have hsd : (destroy c b j p).agents.status j = .dead := by
        simp [destroy, delivered, arriveStep, net, hblack]
      have heq : mu w (destroy c b j p) j = mu w c j := by
        simp only [mu, hst, hsd, htr, reduceCtorEq, ↓reduceIte]
      exact ⟨le_of_eq heq, fun _ q hq => by rw [hsd] at hq; cases hq⟩
  · obtain ⟨hstat, hpos⟩ := TokensProtocolFairRun.step_other hs hji
    obtain ⟨hstate, hent⟩ := step_other_state hs hji
    have hmu : mu w c' i = mu w c i := by
      unfold mu
      rw [hstate, hstat, hpos, hent]
      by_cases hh : c.agents.status i = .here
      · simp only [hh, ↓reduceIte]
        by_cases hH : c.agents.pos i = w.h
        · rw [hm, Option.getD_some]
          apply vRank_t_irrel
          intro htop
          exact TokensLivelockVerifySrOff.dobrev_vSrWait_off_home w b hb hc i m hm hh htop hx hH
        · rw [hfz (c.agents.pos i, none) (fun h => hH (Prod.ext_iff.1 h).1)]
      · simp only [hh, ↓reduceIte]
    exact ⟨le_of_eq hmu, fun h => absurd h hji⟩

end MobilityMatters.Survey.BlackHoleSearch.TokensLivelockVerifyRank
