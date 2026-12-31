module

public import MobilityMatters.Survey.BlackHoleSearch.Shared.DobrevInitializeDeparturesStop
public import MobilityMatters.Survey.BlackHoleSearch.TokensProtocolImplementation
public import MobilityMatters.Survey.BlackHoleSearch.TokensLivelockScanDepRank

@[expose] public section

/-!
# Dobrev et al. (2013), Lemma 14 (p. 43): main loop (Alg. 1, p. 32) departures: none of grab/ini/r4fin/sus on the stack

Piece of hub #3213 (`TokensLivelockMainTail.dobrev_other_departures_stop`).

Proof: take `T0` past the time the places stop changing and the maps stop changing. From `T0`
on, every event satisfies the hypotheses of `TokensLivelockScanDepRank.dobrev_scan_dep_rank`
(hub #3319), so each agent's main-scan-departure rank is a non-increasing sequence of natural
numbers and is constant from some time `s i` on. After the supremum of the `s i`, a departure of
the selected agent in this category (no grab, Initialize, Suspend frame, no `r4fin`, no
Explore/Verify frame) would strictly lower its rank: contradiction. Same assembly as
`TokensLivelockDepSuspend` and `TokensLivelockDepIni`.

| Source | Lean name | Status |
|---|---|---|
| Lemma 14 (p. 43), main loop (Alg. 1, p. 32) departures: none of grab/ini/r4fin/sus on the stack | `dobrev_scan_departures_stop` | PROVED (from `dobrev_scan_dep_rank`, hub #3319) |
| Lemma 14 (p. 43), Alg. 1 (p. 32): main-scan-departure rank on a frozen board | `TokensLivelockScanDepRank.dobrev_scan_dep_rank` | PROVED (hub #3319) |
-/

namespace MobilityMatters.Survey.BlackHoleSearch.TokensLivelockDepScan
open MobilityMatters.Assemble.BlackHole
open MobilityMatters.Papers.BlackHoleModel hiding Protocol
open TokenPlaces TokensProtocolImplementation

/-- **Lemma 14 (p. 43), main-loop departures stop** (Dobrev et al. 2013, Alg. 1, p. 32).

Assumptions: `w` is a graph instance with black hole `b ≠ w.h`; `e` is an execution of
`dobrevProtocol w` with `delta w + 1` agents and `hs` its scheduler fairness (not used by the
proof); `hplaces` says the token places (centres and ports) stop changing from some time on, and
`hmap` says that from some time on no event changes the decoded local map of any agent `i`.

Conclusion: from some time `T` on, whenever the selected agent of event `t` is in transit
through some port `p` after the event (a departure) and its decoded memory `m` has on the stack
no Grab-Token frame (`grab0`–`grab3`, Alg. 5), no Initialize frame (`ini0`, `ini1`, Alg. 2), no
`r4fin` (rule R4, p. 35) and no Suspend frame (`sus0`–`sus5`, Alg. 6), then the stack holds
`exAfter` (the continuation of Explore under which Verify runs, Alg. 3–4) or one of the Explore
frames `exStart`, `exBeta`, `bGo`, `bChk`, `bBack` (Alg. 3, p. 34). So departures from the
main loop alone (traversal and scan of Alg. 1) happen only finitely often.

Proof role: `T` is the supremum over agents of the times from which the rank `μ` of
`TokensLivelockScanDepRank.dobrev_scan_dep_rank` (hub #3319) is constant; it is at least
`Tp + Tm`, past both stabilisation times. On a frozen board `μ` never increases, so it
stabilises; a departure of this category would strictly lower the selected agent's rank after
`T`: contradiction. Piece of `TokensLivelockMainTail.dobrev_other_departures_stop` (hub #3213). -/
theorem dobrev_scan_departures_stop (w : GraphInst) (b : Fin w.n) (hb : b ≠ w.h)
    (e : Execution w (delta w + 1) b (dobrevProtocol w)) (hs : Scheduler e)
    (hplaces : ∃ T, ∀ t, T ≤ t → (e.config (t+1)).resources.places = (e.config t).resources.places)
    (hmap : ∃ T, ∀ t, T ≤ t → ∀ i m m',
      Encodable.decode (α := Mem) ((e.config t).agents.state i) = some m →
      Encodable.decode (α := Mem) ((e.config (t+1)).agents.state i) = some m' →
      m'.map = m.map) :
    ∃ T, ∀ t, T ≤ t → ∀ p m,
      (e.config (t+1)).agents.status (e.selected t) = .transit p →
      Encodable.decode (α := Mem) ((e.config (t+1)).agents.state (e.selected t)) = some m →
      (m.stk.any fun | .grab0 | .grab1 | .grab2 | .grab3 => true | _ => false) = false →
      (m.stk.any fun | .ini0 | .ini1 _ => true | _ => false) = false →
      Fr.r4fin ∉ m.stk →
      (m.stk.any fun | .sus0 | .sus1 | .sus2 | .sus3 | .sus4 | .sus5 => true | _ => false) = false →
      Fr.exAfter ∈ m.stk ∨
      (m.stk.any fun
        | .exStart _ _ | .exBeta | .bGo _ _ | .bChk _ | .bBack => true
        | _ => false) = true := by
  classical
  have _ := hs
  obtain ⟨μ, hμ⟩ := TokensLivelockScanDepRank.dobrev_scan_dep_rank w b hb
  obtain ⟨Tp, hTp⟩ := hplaces
  obtain ⟨Tm, hTm⟩ := hmap
  have hstep := fun t (ht : Tp + Tm ≤ t) (i : Fin (delta w + 1)) =>
    hμ (e.config t) (e.config (t+1)) (e.selected t) i (e.death t)
      (execution_reachable e t) (e.next t) (hTp t (by omega))
      (fun m m' h h' => hTm t (by omega) i m m' h h')
  obtain ⟨S, hS0, hS⟩ := Shared.DobrevInitializeDeparturesStop.eventually_const_all
    (fun t i => μ (e.config t) i) (Tp + Tm) (fun t ht i => (hstep t ht i).1)
  refine ⟨S, fun t ht p m htr hm hgr hini hr4 hsus => ?_⟩
  by_contra hno
  have hlt := (hstep t (by omega) (e.selected t)).2 rfl p m htr hm
    hgr hini hr4 hsus hno
  have e1 : μ (e.config t) (e.selected t) = μ (e.config S) (e.selected t) := hS t ht _
  have e2 : μ (e.config (t+1)) (e.selected t) = μ (e.config S) (e.selected t) :=
    hS (t+1) (by omega) _
  omega

end MobilityMatters.Survey.BlackHoleSearch.TokensLivelockDepScan
