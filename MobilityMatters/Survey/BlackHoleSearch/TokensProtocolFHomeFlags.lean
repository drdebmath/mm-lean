module

public import MobilityMatters.Survey.BlackHoleSearch.TokensProtocolFaithful
public import MobilityMatters.Survey.BlackHoleSearch.TokensProtocolFTokDebt
public import MobilityMatters.Survey.BlackHoleSearch.TokensProtocolFFlagStep

@[expose] public section

/-!
# Storeroom knowledge and Grab-Token l. 4 are sound for `dobrevProtocolF` (hub #3362 split)

Source: Dobrev, Flocchini, Královič, Santoro, *Exploring an unknown dangerous graph using tokens*,
TCS 472 (2013) 28–45: Alg. 2 (Initialize, p. 33: a storeroom is known after the agent's safe
return through it), Alg. 5 l. 4 (Grab-Token, p. 36: the move to the other storeroom), R4 (p. 35,
with R-A of `TokensProtocolFaithful`: `sr1 := true, sr2 := true` when R4 fires), R1 and Lemma 9
(pp. 32, 40). Protocol `TokensProtocolFaithful.dobrevProtocolF` (accepted #3354).

An agent in transit from H over port 0 with `sr1`, over port 1 with `sr2`, or over port
`1 - primP` with `grab3` on top of its stack (Grab-Token l. 4), is not crossing into the black
hole. Used with the sibling `TokensProtocolFMovesFlagged` by #3362
(`dobrevF_bh_entry_cautious`). Simulation (lane 3, `ownscratch/lane3/flag_camp.py`, 800 random
runs, Kb ∈ {1,3}) found no such move into Bh; later campaigns (#3365 notes) never reached
`grab2 → grab3` nor fired R4, so the simulation is no evidence for those cases. The cancelled
#3216 stubs (`TokensMovesSafeStore`, `TokensMovesSafeGrabTarget`) stated the same for the
accepted protocol; they are not imported.

Assembly (coordinator ruling on #3365, 11 Dec 2026): the reachable invariant
`TokensProtocolFFlagStep.FlagOK` (storeroom flags name safe ports of H; both storerooms safe while
R4 runs) holds initially (`flagOK_mem0`) and is kept by every step (`dobrevF_flagOK_step`, split
S3a #3382, which rests on S1 #3380 `dobrevF_dang1_port0` and S2 #3381 `dobrevF_verify_token_safe`);
the Grab-Token l. 4 move is S2's `dobrevF_grab_other_safe` (token matching, p. 36).

| source | Lean name | status |
|---|---|---|
| initial memory | `flagOK_mem0` | PROVED |
| Alg. 2 p. 33, R4 (R-A) p. 35 | `flagOK_reachable` | PROVED (from #3382 `dobrevF_flagOK_step`, sorry-free) |
| port numbers | `nb_home_fin` | PROVED |
| Alg. 2 p. 33, Alg. 5 l. 4 p. 36, R4 p. 35 (R-A) | `dobrevF_home_flag_move_safe` | PROVED (from #3382 and #3381 `dobrevF_grab_other_safe`, both sorry-free) |
-/

namespace MobilityMatters.Survey.BlackHoleSearch.TokensProtocolFHomeFlags
open MobilityMatters.Assemble.BlackHole
open MobilityMatters.Papers.BlackHoleModel hiding Protocol
open TokenPlaces TokensProtocolImplementation TokensProtocolFaithful

/-- `FlagOK` holds for the initial memory (no storeroom known, stack `[ini0]`). -/
theorem flagOK_mem0 (w : GraphInst) (b : Fin w.n) :
    TokensProtocolFFlagStep.FlagOK w b mem0 := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> simp [mem0] at h

/-- `FlagOK` holds for every agent of every reachable configuration of `dobrevProtocolF`. -/
theorem flagOK_reachable (w : GraphInst) (b : Fin w.n) (hb : b ≠ w.h) {k : ℕ}
    {c : Configuration w k} (hc : Reachable b (dobrevProtocolF w) c) :
    ∀ j m, Encodable.decode (α := Mem) (c.agents.state j) = some m →
      TokensProtocolFFlagStep.FlagOK w b m := by
  induction hc with
  | initial =>
    intro j m hm
    have hs : (initial w k (dobrevProtocolF w)).agents.state j = Encodable.encode mem0 := rfl
    rw [hs, Encodable.encodek, Option.some.injEq] at hm
    subst hm
    exact flagOK_mem0 w b
  | next hr hs ih => exact TokensProtocolFFlagStep.dobrevF_flagOK_step w b hb hr ih hs

/-- A port of H given as a natural number is the port itself. -/
theorem nb_home_fin (w : GraphInst) (q : Fin w.D) :
    TokensFMovesInv.nb w w.h q.val = w.G.nbr w.h q := by
  simp [TokensFMovesInv.nb, q.isLt]

/-- **Flagged moves from H are safe** on every reachable configuration of `dobrevProtocolF`: an
agent in transit from H over port `q`, whose memory marks `q` as a known storeroom (`sr1` for
port 0, `sr2` for port 1) or as the Grab-Token l. 4 port (`grab3` on top, `q = 1 - primP`), is not
crossing into the black hole. -/
theorem dobrevF_home_flag_move_safe (w : GraphInst) (b : Fin w.n) (hb : b ≠ w.h) {k : ℕ}
    {c : Configuration w k} (hc : Reachable b (dobrevProtocolF w) c) (i : Fin k) (m : Mem)
    (q : Fin w.D) (hm : Encodable.decode (α := Mem) (c.agents.state i) = some m)
    (ht : c.agents.status i = .transit q) (hpos : c.agents.pos i = w.h)
    (hflag : (q.val = 0 ∧ m.sr1 = true) ∨ (q.val = 1 ∧ m.sr2 = true) ∨
      (q.val = 1 - primP m ∧ m.stk.head? = some Fr.grab3)) :
    w.G.nbr w.h q ≠ b := by
  have hf := flagOK_reachable w b hb hc i m hm
  rw [← nb_home_fin]
  rcases hflag with ⟨hq, h1⟩ | ⟨hq, h2⟩ | ⟨hq, hg⟩
  · rw [hq]; exact hf.1 h1
  · rw [hq]; exact hf.2.1 h2
  · rw [nb_home_fin]
    exact TokensProtocolFTokDebt.dobrevF_grab_other_safe w b hb hc i m q hm ht hpos hq hg

end MobilityMatters.Survey.BlackHoleSearch.TokensProtocolFHomeFlags
