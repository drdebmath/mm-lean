module

public import MobilityMatters.Survey.BlackHoleSearch.Shared.DobrevInitializeDeparturesStop
public import MobilityMatters.Survey.BlackHoleSearch.TokensProtocolImplementation
public import MobilityMatters.Survey.BlackHoleSearch.TokensLivelockIniRank

@[expose] public section

/-!
# Dobrev et al. (2013), Lemma 14 (p. 43): Initialize (Alg. 2, p. 33) departures: ini0/ini1 on the stack, no grab frame

Piece of hub #3213 (`TokensLivelockMainTail.dobrev_other_departures_stop`).

Proof: take `T0` past the time the places stop changing and the maps stop changing. From `T0`
on, every event satisfies the hypotheses of `TokensLivelockIniRank.dobrev_ini_rank` (hub #3314),
so each agent's Initialize rank is a non-increasing sequence of natural numbers and is constant
from some time `s i` on. After the supremum of the `s i`, a departure of the selected agent in
this category (ini0/ini1 frame, no grab frame, no Explore/Verify frame) would strictly lower its
rank: contradiction.

| Source | Lean name | Status |
|---|---|---|
| Lemma 14 (p. 43), Initialize (Alg. 2, p. 33) departures: ini0/ini1 on the stack, no grab frame | `dobrev_initialize_departures_stop` | PROVED |
| Initialize rank on a frozen board | `TokensLivelockIniRank.dobrev_ini_rank` | PROVED (hub #3314) |
-/

namespace MobilityMatters.Survey.BlackHoleSearch.TokensLivelockDepIni
open MobilityMatters.Assemble.BlackHole
open MobilityMatters.Papers.BlackHoleModel hiding Protocol
open TokenPlaces TokensProtocolImplementation

/-- **Lemma 14 (p. 43), Initialize departures stop** (Dobrev et al. 2013, Alg. 2, p. 33).

Assumptions: `w` is a graph instance with black hole `b ≠ w.h`; `e` is an execution of
`dobrevProtocol w` with `delta w + 1` agents and `hs` its scheduler fairness (not used by the
proof); `hplaces` says the token places stop changing from some time on, and `hmap` says that
from some time on no step changes any agent's decoded local map.

Conclusion: from some time `T` on, whenever the selected agent of event `t` is in transit
after the event (a departure) and its decoded memory has `ini0` or `ini1` on the stack but no
Grab-Token frame (`grab0`–`grab3`), the stack also holds `exAfter` or one of the Explore
frames `exStart`, `exBeta`, `bGo`, `bChk`, `bBack` (Alg. 3, p. 34). So departures from inside Initialize alone
happen only finitely often.

Role: one category of `TokensLivelockMainTail.dobrev_other_departures_stop` (hub #3213). The
proof stabilises the Initialize rank of `TokensLivelockIniRank.dobrev_ini_rank` (hub #3314),
non-increasing on the frozen board, and uses that such a departure strictly lowers it. -/
theorem dobrev_initialize_departures_stop (w : GraphInst) (b : Fin w.n) (hb : b ≠ w.h)
    (e : Execution w (delta w + 1) b (dobrevProtocol w)) (hs : Scheduler e)
    (hplaces : ∃ T, ∀ t, T ≤ t → (e.config (t+1)).resources.places = (e.config t).resources.places)
    (hmap : ∃ T, ∀ t, T ≤ t → ∀ i m m',
      Encodable.decode (α := Mem) ((e.config t).agents.state i) = some m →
      Encodable.decode (α := Mem) ((e.config (t+1)).agents.state i) = some m' →
      m'.map = m.map) :
    ∃ T, ∀ t, T ≤ t → ∀ p m,
      (e.config (t+1)).agents.status (e.selected t) = .transit p →
      Encodable.decode (α := Mem) ((e.config (t+1)).agents.state (e.selected t)) = some m →
      (m.stk.any fun | .ini0 | .ini1 _ => true | _ => false) = true →
      (m.stk.any fun | .grab0 | .grab1 | .grab2 | .grab3 => true | _ => false) = false →
      Fr.exAfter ∈ m.stk ∨
      (m.stk.any fun
        | .exStart _ _ | .exBeta | .bGo _ _ | .bChk _ | .bBack => true
        | _ => false) = true := by
  classical
  have _ := hs
  obtain ⟨μ, hμ⟩ := TokensLivelockIniRank.dobrev_ini_rank w b hb
  obtain ⟨Tp, hTp⟩ := hplaces
  obtain ⟨Tm, hTm⟩ := hmap
  have hstep := fun t (ht : Tp + Tm ≤ t) (i : Fin (delta w + 1)) =>
    hμ (e.config t) (e.config (t+1)) (e.selected t) i (e.death t)
      (execution_reachable e t) (e.next t) (hTp t (by omega))
      (fun m m' h h' => hTm t (by omega) i m m' h h')
  obtain ⟨S, hS0, hS⟩ := Shared.DobrevInitializeDeparturesStop.eventually_const_all
    (fun t i => μ (e.config t) i) (Tp + Tm) (fun t ht i => (hstep t ht i).1)
  refine ⟨S, fun t ht p m htr hm hini hgr => ?_⟩
  by_contra hno
  have hlt := (hstep t (by omega) (e.selected t)).2 rfl p m htr hm
    hini hgr hno
  have e1 : μ (e.config t) (e.selected t) = μ (e.config S) (e.selected t) := hS t ht _
  have e2 : μ (e.config (t+1)) (e.selected t) = μ (e.config S) (e.selected t) :=
    hS (t+1) (by omega) _
  omega

end MobilityMatters.Survey.BlackHoleSearch.TokensLivelockDepIni
