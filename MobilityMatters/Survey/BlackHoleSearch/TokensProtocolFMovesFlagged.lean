module

public import MobilityMatters.Survey.BlackHoleSearch.TokensProtocolFaithful
public import MobilityMatters.Survey.BlackHoleSearch.TokensFReach

@[expose] public section

/-!
# Lemma 9's proof (p. 40) for `dobrevProtocolF`: a move into the black hole is the cautious step or a flagged storeroom move from H (hub #3362 split)

Source: Dobrev, Flocchini, Královič, Santoro, *Exploring an unknown dangerous graph using tokens*,
TCS 472 (2013) 28–45: R1 cautious step (p. 32), Alg. 1–7 (pp. 32–37), R4 (p. 35), Lemma 8 and
the proof of Lemma 9 (p. 40: "whenever A does not use cautious step, it is crossing an edge not
going to Bh"). Protocol `TokensProtocolFaithful.dobrevProtocolF` (accepted #3354: #16/#3112 +
R-A + R-6').

This is the protocol-side half of `dobrevF_bh_entry_cautious` (#3362): the reply of an agent at
a reachable configuration moves over a link into Bh only as the cautious step (a put on that
port), or from H over a port that its new memory marks as a known storeroom (`sr1` for port 0,
`sr2` for port 1) or as the target of Grab-Token l. 4 (`grab3` on top, port `1 - primP`). The
soundness of those flags is the sibling `TokensProtocolFHomeFlags.dobrevF_home_flag_move_safe`.

Proof (hub #3364 split): the per-agent location-typed invariant `TokensFMovesInv.AgOKB` (the
cancelled #3216 invariant `AgOK`, repaired by `abort = false` at step boundaries, so that R4 no
longer breaks it) holds on every reachable configuration (`TokensFReach.movesInvF_reachable`);
at an invariant point the reply satisfies `TokensFExec.RuleOKF` (`rule_okF`, from the frame
groups `TokensFStep*`, the grammar `TokensFGood` and the trace `TokensFTrace`); `RuleOKF` gives
`CautiousOrFlagged` (`flagged_of_ruleOK`). No `TokensMovesSafe*`, `TokensProtocolMovesSafe`,
`CautiousEntry` or `Deaths` file is imported. Simulation (lane 3, `ownscratch/lane3/cautious_camp.py`,
1200 random runs on 2-connected graphs with 4–8 nodes, Kb ∈ {1,2,3,4}) found no move into Bh other
than a cautious step.

| source | Lean name | status |
|---|---|---|
| R1 p. 32, Lemma 9 proof p. 40, node steps | `dobrevF_node_move_flagged` | PROVED here; rests on the open subtasks of the #3364 split |
| same, arrival steps | `dobrevF_arrival_move_flagged` | PROVED here; rests on the open subtasks of the #3364 split |
| `RuleOKF` gives the shape; an undecodable state only waits | `flagged_of_ruleOK`, `flagged_of_none`, `hallF` | PROVED |
-/

namespace MobilityMatters.Survey.BlackHoleSearch.TokensProtocolFMovesFlagged
open MobilityMatters.Assemble.BlackHole
open MobilityMatters.Papers.BlackHoleModel hiding Protocol
open TokenPlaces TokensProtocolImplementation TokensProtocolFaithful

/-- A reply computed at node `y` moves over a link into the black hole only as the cautious step
of R1 (a put on that very port), or from H over port 0 / 1 marked known by `sr1` / `sr2` of the
new memory, or over the Grab-Token l. 4 port `1 - primP` with `grab3` on top. -/
def CautiousOrFlagged (w : GraphInst) (b y : Fin w.n) (r : TokenPlaces.Reply w) : Prop :=
  ∀ p : Fin w.D, r.action = .go p → p.val < w.G.degree y → w.G.nbr y p = b →
    r.operation = some (true, some p) ∨
      (y = w.h ∧ ∃ m' : Mem, Encodable.decode (α := Mem) r.state = some m' ∧
        ((p.val = 0 ∧ m'.sr1 = true) ∨ (p.val = 1 ∧ m'.sr2 = true) ∨
          (p.val = 1 - primP m' ∧ m'.stk.head? = some Fr.grab3)))

/-- The port-number neighbour of a valid port is the neighbour. -/
theorem nb_fin (w : GraphInst) (z : Fin w.n) (p : Fin w.D) :
    TokensFMovesInv.nb w z p.val = w.G.nbr z p := by
  simp [TokensFMovesInv.nb]

/-- `RuleOKF` gives the shape of the statement. -/
theorem flagged_of_ruleOK {w : GraphInst} {b z : Fin w.n} {e : Option ℕ} {r : TokenPlaces.Reply w}
    (h : TokensFExec.RuleOKF w b z e r) : CautiousOrFlagged w b z r := by
  intro p hgo _ hnb
  obtain ⟨-, hc, -⟩ := h.1 p hgo
  rcases hc with hc | ⟨m', hm', hs | hg⟩
  · exact Or.inl hc
  · obtain ⟨-, hs⟩ := hs
    rcases hs with hs | ⟨hz, hf⟩
    · exact absurd (by rw [nb_fin]; exact hnb) hs
    · exact Or.inr ⟨hz, m', hm', by rcases hf with hf | hf <;> simp [hf]⟩
  · exact Or.inr ⟨hg.1, m', hm', Or.inr (Or.inr hg.2)⟩

/-- An undecodable state only waits. -/
theorem flagged_of_none {w : GraphInst} {b z : Fin w.n} {s : ℕ} {v : LocalView w.D}
    (h : Encodable.decode (α := Mem) s = none) :
    CautiousOrFlagged w b z ((dobrevProtocolF w).rule s v) := by
  intro p hgo
  rw [dobrevProtocolF_uniform] at hgo
  unfold TokensProtocolImplementation.guard at hgo
  split_ifs at hgo <;> simp [coreRuleF, h, decorate, holdReply] at hgo

/-- Every frame keeps the invariant (the seven frame groups). -/
theorem hallF (w : GraphInst) (b : Fin w.n) (hb : b ≠ w.h) (f : Fr) :
    TokensFMovesInv.StepPresF w b w.n (delta w) f := by
  rcases TokensFMovesInv.grp_cover f with h | h | h | h | h | h | h
  · exact TokensFStepMain.stepPresF_main w b hb _ _ f h
  · exact TokensFStepIni.stepPresF_ini w b hb _ _ f h
  · exact TokensFStepExplore.stepPresF_explore w b hb _ _ f h
  · exact TokensFStepBeta.stepPresF_beta w b hb _ _ f h
  · exact TokensFStepVerify.stepPresF_verify w b hb _ _ f h
  · exact TokensFStepGrab.stepPresF_grab w b hb _ _ f h
  · exact TokensFStepR4.stepPresF_r4 w b hb _ _ f h

/-- **Lemma 9's proof (p. 40), node steps**, for `dobrevProtocolF`. -/
theorem dobrevF_node_move_flagged (w : GraphInst) (b : Fin w.n) (hb : b ≠ w.h) {k : ℕ}
    {c : Configuration w k} {i : Fin k} (hc : Reachable b (dobrevProtocolF w) c)
    (hen : Enabled c i) :
    CautiousOrFlagged w b (c.agents.pos i)
      ((dobrevProtocolF w).rule (c.agents.state i) (localView c i)) := by
  obtain ⟨hhere, -⟩ := hen
  cases hd : Encodable.decode (α := Mem) (c.agents.state i) with
  | none => exact flagged_of_none hd
  | some m0 =>
    have hA := TokensFReach.movesInvF_reachable w b hb hc i (c.agents.pos i)
      ((c.agents.entry i).map Fin.val)
      (TokensFMovesInv.arriveE ((c.agents.entry i).map Fin.val) m0)
      ⟨m0, hd, Or.inl ⟨hhere, rfl, rfl, rfl⟩⟩
    have hT := (TokensFTrace.dobrevF_trace_sound w b hb hc i m0 hd).1 hhere
    rw [TokensFMovesInv.arrive_eq_arriveE] at hT
    have hg := TokensFGood.dobrevF_states_good w b hc i m0 hd
    exact flagged_of_ruleOK (TokensFExec.rule_okF w b (hallF w b hb) _ m0 hd _ _
      (localView c i) rfl rfl hA hT hg)

/-- **Lemma 9's proof (p. 40), arrival steps**, for `dobrevProtocolF`: the reply of an agent
arriving at the head of a link not into Bh. -/
theorem dobrevF_arrival_move_flagged (w : GraphInst) (b : Fin w.n) (hb : b ≠ w.h) {k : ℕ}
    {c : Configuration w k} {i : Fin k} {q : Fin w.D} {tail : List (Fin k)}
    (hc : Reachable b (dobrevProtocolF w) c) (transit : c.agents.status i = .transit q)
    (fifo : c.queue (c.agents.pos i, q) = i :: tail) (safe : w.G.nbr (c.agents.pos i) q ≠ b) :
    CautiousOrFlagged w b (w.G.nbr (c.agents.pos i) q)
      ((dobrevProtocolF w).rule ((delivered c b i q).agents.state i)
        (localView (delivered c b i q) i)) := by
  have hpos := delivered_pos c b i q safe
  have hst : (delivered c b i q).agents.state i = c.agents.state i := by
    simp [delivered, arriveStep, net, safe]
  have hent : (delivered c b i q).agents.entry i = some (w.G.rev (c.agents.pos i) q) := by
    simp [delivered, arriveStep, net, safe]
  rw [hst]
  cases hd : Encodable.decode (α := Mem) (c.agents.state i) with
  | none => exact flagged_of_none hd
  | some m0 =>
    obtain ⟨hlt, hne, hpend, htb⟩ := (TokensFTrace.dobrevF_trace_sound w b hb hc i m0 hd).2 q transit
    have hA := TokensFReach.movesInvF_reachable w b hb hc i (w.G.nbr (c.agents.pos i) q)
      (some (w.G.rev (c.agents.pos i) q).val)
      (TokensFMovesInv.arriveE (some (w.G.rev (c.agents.pos i) q).val) m0)
      ⟨m0, hd, Or.inr ⟨q, transit, hlt, rfl, safe, rfl, rfl⟩⟩
    have hfe : (forget (localView (delivered c b i q) i)).entry =
        some (w.G.rev (c.agents.pos i) q).val := by
      simp [forget, localView, hent]
    have hT : TokensProtocolTraceSound.TraceBack w b (w.G.nbr (c.agents.pos i) q)
        (TokensFMovesInv.arriveE (some (w.G.rev (c.agents.pos i) q).val) m0).trace := by
      have h := TokensProtocolTraceSound.arrive_ok w b m0 (w.G.nbr (c.agents.pos i) q)
        (some (w.G.rev (c.agents.pos i) q)) (localView (delivered c b i q) i)
        (by simp [localView, hent])
        (by unfold TokensProtocolTraceSound.HereOK; rw [hpend]
            exact ⟨_, q, rfl, hlt, hne, htb, rfl, rfl⟩)
      rwa [TokensFMovesInv.arrive_eq_arriveE, hfe] at h
    have hg := TokensFGood.dobrevF_states_good w b hc i m0 hd
    exact flagged_of_ruleOK (TokensFExec.rule_okF w b (hallF w b hb) _ m0 hd _ _
      (localView (delivered c b i q) i) (by simp [localView, hpos]) (by simp [localView, hent])
      hA hT hg)

end MobilityMatters.Survey.BlackHoleSearch.TokensProtocolFMovesFlagged
