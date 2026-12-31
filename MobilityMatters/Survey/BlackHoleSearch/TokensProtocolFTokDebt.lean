module

public import MobilityMatters.Survey.BlackHoleSearch.TokensFMovesInv
public import MobilityMatters.Survey.BlackHoleSearch.TokensFTokDebtStep

@[expose] public section

/-!
# Token matching for `dobrevProtocolF`: Verify l. 20 and Grab-Token l. 4 (hub #3365 split, S2)

Source: Dobrev, Flocchini, Královič, Santoro, *Exploring an unknown dangerous graph using tokens*,
TCS 472 (2013) 28–45: Alg. 4 l. 20 and R4 (p. 35: "the only way for an agent A to find an empty
storeroom on line 20 is if A does not know about (safe) Sr1"), Alg. 5 l. 4 (p. 36, Grab-Token:
"on line 4, the agent may actually follow a link marked as dangerous"; B's token "must be in H
or in a storeroom, and A will take it"). Protocol `TokensProtocolFaithful.dobrevProtocolF`
(accepted #3354).

**Step 1 is a contract (coordinator ruling on #3365, 11 Dec 2026):** before any proof, post the
exact definition of the token-matching invariant `TokDebt w b c` (per storeroom: centre tokens
against the Verify agents between their `vSr` put and their `vBack 0` check, with the debt ledger
of the agents in `sus*`, `wk*`, `grab*`, `r4*` frames) and its initial / node-step / arrival
preservation statements, split by frame group as in #3364. If a hand trace finds a
counterexample to a statement below, prove it and report it; do not weaken the statements.

The two consequences used by #3365:
* `dobrevF_verify_token_safe` (Verify l. 20): while a Verify agent walks β (`vFwd`/`vBack` on its
  stack, after its `vSr` put), an empty centre at its primary storeroom implies that the other
  storeroom is not the black hole (so R4's knowledge of both storerooms, R-A, is sound);
* `dobrevF_grab_other_safe` (Grab-Token l. 4): the move from H to the other storeroom with
  `grab3` on top does not enter the black hole.

**Step 2 (contract approved 11 Dec 2026).** `TokDebt` and its preservation statements are in
`TokensFTokDebtDefs` and the split siblings `TokensFTokDebt{Main,Ini,Explore,Beta,Verify,Grab,R4}`
(one frame group each), `TokensFTokDebtExec` (`ledger_execF`, `r4autoF_bad`) and
`TokensFTokDebtStep` (`tokDebt_step`). This file proves `tokDebt_reachable` by induction on
`Reachable` and the two consequences from it: a Verify agent on β is a claimer, so `matchP` puts a
token at its primary storeroom; `flags` excludes `grab3` when Bh is the other storeroom.

| source | Lean name | status |
|---|---|---|
| reachable configurations | `tokDebt_reachable` | PROVED (from `tokDebt_initial`, `tokDebt_death`, `tokDebt_step` and the frame lemmas, subtasks #3383–#3392, all sorry-free) |
| Alg. 4 l. 20 + R4 p. 35 | `dobrevF_verify_token_safe` | PROVED (from `tokDebt_reachable`) |
| Alg. 5 l. 4 p. 36 | `dobrevF_grab_other_safe` | PROVED (from `tokDebt_reachable`; the stub hypothesis `hpos` is not needed) |
-/

namespace MobilityMatters.Survey.BlackHoleSearch.TokensProtocolFTokDebt
open MobilityMatters.Assemble.BlackHole
open MobilityMatters.Papers.BlackHoleModel hiding Protocol
open TokenPlaces TokensProtocolImplementation TokensProtocolFaithful TokensFMovesInv

/-- **TokDebt on every reachable configuration** (contract #3381). -/
theorem tokDebt_reachable (w : GraphInst) (b : Fin w.n) (hb : b ≠ w.h) {k : ℕ}
    {c : Configuration w k} (hc : Reachable b (dobrevProtocolF w) c) : TokDebt w b c := by
  induction hc with
  | initial => exact tokDebt_initial w b hb _
  | @next c d i death hr hs ih =>
    cases death with
    | true => exact tokDebt_death w b hs ih
    | false => exact tokDebt_step w b hb hr ih hs

/-- **Verify l. 20 (p. 35)**: on a reachable configuration, if a Verify agent is on its β
excursion (`vFwd j` or `vBack j` on its stack) and the centre of its primary storeroom
(`nb w w.h (primP m)`) is empty, the other storeroom (`nb w w.h (1 - primP m)`) is not the black
hole. -/
theorem dobrevF_verify_token_safe (w : GraphInst) (b : Fin w.n) (hb : b ≠ w.h) {k : ℕ}
    {c : Configuration w k} (hc : Reachable b (dobrevProtocolF w) c) (i : Fin k) (m : Mem)
    (hm : Encodable.decode (α := Mem) (c.agents.state i) = some m)
    (hlive : c.agents.status i ≠ .dead)
    (hv : ∃ j, Fr.vFwd j ∈ m.stk ∨ Fr.vBack j ∈ m.stk)
    (h0 : c.resources.places (nb w w.h (primP m), none) = 0) :
    nb w w.h (1 - primP m) ≠ b := by
  classical
  intro hbad
  have hI := tokDebt_reachable w b hb hc (1 - primP m) (by omega) hbad
  have hx : 1 - (1 - primP m) = primP m := by have := primP_le m; omega
  have hmem : i ∈ claimers c := by
    simp only [claimers, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨hlive, m, hm, ?_⟩
    have : m.stk.any depFr = true := by
      obtain ⟨j, hj | hj⟩ := hv
      · exact List.any_eq_true.2 ⟨_, hj, rfl⟩
      · exact List.any_eq_true.2 ⟨_, hj, rfl⟩
    simp [claimInd, this]
  have h1 := Finset.card_pos.2 ⟨i, hmem⟩
  have h2 := hI.matchP
  rw [hx, h0] at h2
  omega

/-- **Grab-Token l. 4 (p. 36)**: on a reachable configuration, an agent in transit from H over
port `1 - primP m` with `grab3` on top of its stack is not crossing into the black hole. -/
theorem dobrevF_grab_other_safe (w : GraphInst) (b : Fin w.n) (hb : b ≠ w.h) {k : ℕ}
    {c : Configuration w k} (hc : Reachable b (dobrevProtocolF w) c) (i : Fin k) (m : Mem)
    (q : Fin w.D) (hm : Encodable.decode (α := Mem) (c.agents.state i) = some m)
    (ht : c.agents.status i = .transit q) (hpos : c.agents.pos i = w.h)
    (hq : q.val = 1 - primP m) (hg : m.stk.head? = some Fr.grab3) :
    w.G.nbr w.h q ≠ b := by
  intro hbad
  have hn : nb w w.h q.val = b := by simp [nb, q.isLt, hbad]
  have hI := tokDebt_reachable w b hb hc q.val (by omega) hn
  have hf := hI.flags i m (by rw [ht]; simp) hm
  have hmem : Fr.grab3 ∈ m.stk := by
    cases hs : m.stk with
    | nil => simp [hs] at hg
    | cons f r => simp [hs] at hg; simp [hg]
  have := hf.2 _ hmem
  simp [badFr] at this

end MobilityMatters.Survey.BlackHoleSearch.TokensProtocolFTokDebt
