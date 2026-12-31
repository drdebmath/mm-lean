module

public import MobilityMatters.Survey.BlackHoleSearch.TokensFExec
public import MobilityMatters.Survey.BlackHoleSearch.TokensFTrace
public import MobilityMatters.Survey.BlackHoleSearch.TokensFStepMain
public import MobilityMatters.Survey.BlackHoleSearch.TokensFStepIni
public import MobilityMatters.Survey.BlackHoleSearch.TokensFStepExplore
public import MobilityMatters.Survey.BlackHoleSearch.TokensFStepBeta
public import MobilityMatters.Survey.BlackHoleSearch.TokensFStepVerify
public import MobilityMatters.Survey.BlackHoleSearch.TokensFStepGrab
public import MobilityMatters.Survey.BlackHoleSearch.TokensFStepR4

@[expose] public section

/-!
# `dobrevProtocolF`, Lemma 9 invariant on every reachable configuration (hub #3364 split)

Source: Dobrev, Flocchini, Královič, Santoro, TCS 472 (2013): Lemma 9's proof (p. 40), native
semantics of `TokenPlaces` (node, arrival, death and delay steps; any team size). From
`movesInvF_initial`, the frame groups (`TokensFStep*` siblings, `StepPresF`), `rule_okF`, the
trace (`TokensFTrace.dobrevF_trace_sound`) and the grammar (`TokensFGood.dobrevF_states_good`):
the invariant `MovesInv` (per agent, token-independent) holds on every reachable configuration.

Proof: induction on `Reachable`. A node or arrival step of agent `i` applies `rule_okF` at the
agent's computation point (the invariant there is the induction hypothesis at its next point;
the trace from `dobrevF_trace_sound` / `arrive_ok`; the good stack from `dobrevF_states_good`);
`compute_inv` turns the resulting `RuleOKF` into the invariant at the agent's next point (wait:
same node; move through a valid port: the head of the link, when it is not Bh). The other
agents keep state, position, entry and status. A death step sets the status of `i` to `dead`
(no next point); a delay step changes nothing.

| source | Lean name | status |
|---|---|---|
| Lemma 9's proof (p. 40), invariant part | `movesInvF_reachable` | PROVED (from the frame lemmas `TokensFStep*.stepPresF_*`) |
| all frames keep the invariant | `stepPresF_all` | PROVED (assembly of the seven groups via `grp_cover`) |
| one computation of agent `i` with a `RuleOKF` reply | `compute_inv` | PROVED |
-/

namespace MobilityMatters.Survey.BlackHoleSearch.TokensFReach
open MobilityMatters.Assemble.BlackHole
open MobilityMatters.Papers.BlackHoleModel hiding Protocol
open TokenPlaces TokensProtocolImplementation TokensProtocolFaithful TokensFMovesInv

/-- Every frame keeps the invariant (the seven frame groups cover all frames). -/
theorem stepPresF_all (w : GraphInst) (b : Fin w.n) (hb : b ≠ w.h) :
    ∀ f, StepPresF w b w.n (delta w) f := by
  intro f
  rcases grp_cover f with h | h | h | h | h | h | h
  · exact TokensFStepMain.stepPresF_main w b hb _ _ f h
  · exact TokensFStepIni.stepPresF_ini w b hb _ _ f h
  · exact TokensFStepExplore.stepPresF_explore w b hb _ _ f h
  · exact TokensFStepBeta.stepPresF_beta w b hb _ _ f h
  · exact TokensFStepVerify.stepPresF_verify w b hb _ _ f h
  · exact TokensFStepGrab.stepPresF_grab w b hb _ _ f h
  · exact TokensFStepR4.stepPresF_r4 w b hb _ _ f h

/-- A computation of agent `i` with a reply satisfying `RuleOKF` at its node keeps the
invariant, given it holds for the other agents. -/
theorem compute_inv {w : GraphInst} {b : Fin w.n} {k : ℕ} (c : Configuration w k) (i : Fin k)
    (r : Resources w k) (R : Reply w)
    (hR : TokensFExec.RuleOKF w b (c.agents.pos i) ((c.agents.entry i).map Fin.val) R)
    (hoth : ∀ j, j ≠ i → ∀ z e m1, NextPt w b c j z e m1 → AgOKB w b z e m1) :
    MovesInv w b (compute c i r R) := by
  obtain ⟨hS, hE, hP, hSt⟩ := TokensProtocolTraceSound.compute_fields c i r R
  intro j z e m1 hpt
  obtain ⟨m0, hdec, hcase⟩ := hpt
  rw [hS] at hdec
  rw [hSt, hP, hE] at hcase
  by_cases hj : j = i
  · subst hj
    rw [Function.update_self] at hdec hcase
    rcases hcase with ⟨hst, rfl, rfl, rfl⟩ | ⟨q, hst, hq, rfl, hzb, rfl, rfl⟩
    · rcases ha : R.action with _ | p | out
      · obtain ⟨m', hm', hA⟩ := hR.2 ha
        rw [hdec] at hm'
        cases hm'
        exact hA
      · have hp := (hR.1 p ha).1
        rw [ha] at hst
        simp [afterAct, net, hp] at hst
      · rw [ha] at hst
        simp [afterAct] at hst
    · rcases ha : R.action with _ | p | out
      · rw [ha] at hst
        simp [afterAct] at hst
      · rw [ha] at hst
        by_cases hp : p.val < w.G.degree (c.agents.pos j)
        · simp only [afterAct, net, hp, ite_true] at hst
          have hpq := Status.transit.inj hst
          subst hpq
          obtain ⟨m', hm', -, hA⟩ := (hR.1 p ha).2.2 hzb
          rw [hdec] at hm'
          cases hm'
          exact hA
        · simp [afterAct, net, hp] at hst
      · rw [ha] at hst
        simp [afterAct] at hst
  · rw [Function.update_of_ne hj] at hdec hcase
    exact hoth j hj z e m1 ⟨m0, hdec, hcase⟩

/-- The boundary invariant holds for every agent of every reachable configuration. -/
theorem movesInvF_reachable (w : GraphInst) (b : Fin w.n) (hb : b ≠ w.h) {k : ℕ}
    {c : Configuration w k} (hc : Reachable b (dobrevProtocolF w) c) : MovesInv w b c := by
  have hall := stepPresF_all w b hb
  induction hc with
  | initial => exact movesInvF_initial w b hb k
  | @next c d i death hr hs ih =>
    cases hs with
    | delay => exact ih
    | node _ r en _ _ =>
      apply compute_inv c i r _ _ (fun j _ => ih j)
      have hi := TokensFTrace.invF_reachable w b hb hr i
      rw [en.1] at hi
      obtain ⟨-, m0, hdec, -⟩ := hi
      have hA := ih i (c.agents.pos i) ((c.agents.entry i).map Fin.val)
        (arriveE ((c.agents.entry i).map Fin.val) m0) ⟨m0, hdec, Or.inl ⟨en.1, rfl, rfl, rfl⟩⟩
      have hT := (TokensFTrace.dobrevF_trace_sound w b hb hr i m0 hdec).1 en.1
      rw [arrive_eq_arriveE] at hT
      exact TokensFExec.rule_okF w b hall _ m0 hdec (c.agents.pos i) _ (localView c i) rfl rfl
        hA hT (TokensFGood.dobrevF_states_good w b hr i m0 hdec)
    | arrival _ p tail transit _ safe r _ _ =>
      have hpos : (delivered c b i p).agents.pos =
          Function.update c.agents.pos i (w.G.nbr (c.agents.pos i) p) := by
        simp [delivered, arriveStep, net, safe]
      have hent : (delivered c b i p).agents.entry =
          Function.update c.agents.entry i (some (w.G.rev (c.agents.pos i) p)) := by
        simp [delivered, arriveStep, net, safe]
      have hst : (delivered c b i p).agents.status = Function.update c.agents.status i .here := by
        simp [delivered, arriveStep, net, safe]
      have hsta : (delivered c b i p).agents.state = c.agents.state := by
        simp [delivered, arriveStep, net, safe]
      apply compute_inv (delivered c b i p) i r _ _
      · intro j hj z e m1 hpt
        obtain ⟨m0, hdec, hcase⟩ := hpt
        rw [hsta] at hdec
        rw [hst, hpos, hent] at hcase
        simp only [Function.update_of_ne hj] at hcase
        exact ih j z e m1 ⟨m0, hdec, hcase⟩
      · have hi := TokensFTrace.invF_reachable w b hb hr i
        rw [transit] at hi
        obtain ⟨hxb, hlt, m0, hdec, hpd, hw⟩ := hi
        have hA := ih i (w.G.nbr (c.agents.pos i) p) (some (w.G.rev (c.agents.pos i) p).val)
          (arriveE (some (w.G.rev (c.agents.pos i) p).val) m0)
          ⟨m0, hdec, Or.inr ⟨p, transit, hlt, rfl, safe, rfl, rfl⟩⟩
        have h1 : (delivered c b i p).agents.pos i = w.G.nbr (c.agents.pos i) p := by
          rw [hpos, Function.update_self]
        have h2 : ((delivered c b i p).agents.entry i).map Fin.val =
            some (w.G.rev (c.agents.pos i) p).val := by
          rw [hent, Function.update_self]
          rfl
        have h2' : (localView (delivered c b i p) i).entry =
            some (w.G.rev (c.agents.pos i) p) := by
          show (delivered c b i p).agents.entry i = _
          rw [hent, Function.update_self]
        have h3 : (delivered c b i p).agents.state i = c.agents.state i := by rw [hsta]
        have hhere : TokensProtocolTraceSound.HereOK w b m0 (w.G.nbr (c.agents.pos i) p)
            (some (w.G.rev (c.agents.pos i) p)) := by
          unfold TokensProtocolTraceSound.HereOK
          rw [hpd]
          exact ⟨c.agents.pos i, p, rfl, hlt, hxb, hw, rfl, rfl⟩
        have hT := TokensProtocolTraceSound.arrive_ok w b m0 _ _
          (localView (delivered c b i p) i) h2' hhere
        rw [arrive_eq_arriveE] at hT
        have he : (forget (localView (delivered c b i p) i)).entry =
            some (w.G.rev (c.agents.pos i) p).val := h2
        rw [he] at hT
        have hv : (localView (delivered c b i p) i).degree =
            w.G.degree (w.G.nbr (c.agents.pos i) p) := by
          show w.G.degree _ = _
          rw [h1]
        rw [h1, h2, h3]
        exact TokensFExec.rule_okF w b hall _ m0 hdec _ _ (localView (delivered c b i p) i) hv h2
          hA hT (TokensFGood.dobrevF_states_good w b hr i m0 hdec)
    | death _ p tail transit _ black =>
      have e1 : (destroy c b i p).agents = { c.agents with
          status := Function.update c.agents.status i .dead } := by
        simp [destroy, delivered, arriveStep, net, black]
      intro j z e m1 hpt
      obtain ⟨m0, hdec, hcase⟩ := hpt
      rw [e1] at hdec hcase
      by_cases hj : j = i
      · subst hj
        simp at hcase
      · simp only [Function.update_of_ne hj] at hcase
        exact ih j z e m1 ⟨m0, hdec, hcase⟩

end MobilityMatters.Survey.BlackHoleSearch.TokensFReach
