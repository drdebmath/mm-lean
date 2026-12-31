module

public import MobilityMatters.Papers.Dieudonne2014Mischief

@[expose] public section

/-!
# Byzantine gathering in networks (Bouchard, Dieudonné and Ducourthial, 2016)

Sébastien Bouchard, Yoann Dieudonné and Bertrand Ducourthial, *Byzantine gathering in
networks*, Distributed Computing 29(2-3), 2016 (arXiv:1504.01623v3).  The PDF is
`MobilityMatters/papers/Bouchard2016Byzantine.arxiv.pdf`.

**Rewritten on 22 Oct 2026 on the faithful model `GatheringModel.lean`.**  The earlier version
used the unfaithful model of `GatheringSupport` and proved nothing of the paper (audit,
`verify/papers-audit.md`); its one-line `symmetry_move` is removed.  The lower bound the paper
quotes (Theorem 3.2, from [Dieudonne2014Mischief]) is now proved, through
`Dieudonne2014Mischief.theorem4_7_atLeast`.

## The model (§1.2), in `GatheringModel`

A connected network with a local port numbering and anonymous nodes; agents at distinct nodes
chosen by the adversary, with distinct positive integer labels that they know; synchronous
rounds; an agent entering a node learns its degree and the port of entry; co-located agents see
the labels the others show and exchange all their information; dormant agents woken by the
adversary or by the first visitor; up to `f` Byzantine agents, which "can choose an arbitrary
port …, can convey arbitrary information … and can change [their] label in every round" (the
strongly Byzantine agents of `GatheringModel`: no constraint on `bshow`); the task is
`f`-Byzantine gathering with termination (`GatheringModel.GathersWithTermination`).

## Correspondence

| paper statement (number, page) | Lean name | status |
|---|---|---|
| §1.2, p. 1-2: the model | `GatheringModel.Algo`, `Instance`, `run`; `Dieudonne2014Mischief.Admits` | DEFINED (faithful) |
| §1.2, p. 2: the task | `GatheringModel.GathersWithTermination` | DEFINED |
| §3, p. 5, **Theorem 3.2** ([Dieudonne2014Mischief]): `f`-Byzantine gathering of `k` good agents is not possible in some graph of known size if `k ≤ f` | `theorem3_2` | PROVED for `2 ≤ k ≤ f` (the graph is the oriented ring of `2k` nodes; see the note on `k = 1`) |
| §3, p. 5, **Theorem 3.1**: possible in any graph of known size iff `k ≥ f + 1` | `theorem3_2` (the "only if", for `k ≥ 2`) | "only if" PROVED for `2 ≤ k`; "if" NOT STATED |
| §3, p. 5, **Theorem 3.3**: *Byz-Known-Size* gathers `k ≥ f + 1` good agents (Lemmas 3.1-3.7) | — | NOT STATED (the algorithm is not formalised) |
| §4, p. 14, **Theorem 4.1**: size unknown, possible iff `k ≥ f + 2` | — | NOT STATED |
| §4, p. 14, **Theorem 4.2** ([Dieudonne2014Mischief] Theorem 3.11): the lower bound `f + 2`, size unknown | — | NOT STATED (the cluster networks of [Dieudonne2014Mischief] §3 are not formalised) |
| §4, p. 14, **Theorem 4.3**: *Byz-Unknown-Size* (Lemmas 4.1-4.8) | — | NOT STATED |
| §1.3, p. 4: the relaxed variant (weakly Byzantine): `M = 1` known size, `M = f + 2` unknown | — | NOT STATED |

## Notes

* **`k = 1`.**  The proof of [Dieudonne2014Mischief] needs two good agents and a simple ring
  of `2k ≥ 4` nodes, so `theorem3_2` covers `2 ≤ k ≤ f`.  With "exactly one good agent" the
  task is solvable (`GatheringModel.haltAtOnce_gathers`); with "at least one good agent" and
  `f ≥ 2` the case `k = 1` follows from the case `k = 2` (an algorithm for teams with at least
  one good agent works in particular for teams with at least two), and for `f = 1` it is not
  covered.  This is a remark on the range of the statement, not an error.
* The Lean statement reads "`k` good agents" as "at least `k` good agents" (an algorithm that
  works whenever there are at least `k` good agents and at most `f` Byzantine ones), which is
  how the paper's Theorem 3.3 is phrased.
* Non-vacuity: `GathersWithTermination` is satisfiable (`GatheringModel.haltAtOnce_gathers`);
  the matching upper bound (Theorem 3.3) is not formalised.

## Gaps and errors found in the paper

None (see the note on `k = 1`).
-/

namespace MobilityMatters.Papers.Bouchard2016Byzantine

open MobilityMatters.Papers.GatheringModel
open MobilityMatters.Papers.Dieudonne2014Mischief

/-- **Theorem 3.2** ([Dieudonne2014Mischief] Theorem 4.7, as quoted on p. 5): for `2 ≤ k ≤ f`,
`f`-Byzantine gathering of `k` good agents is not possible in some graph of known size: on the
oriented ring of `2k` nodes no deterministic algorithm gathers with termination every team with
at least `k` good agents and at most `f` (strongly) Byzantine agents. -/
theorem theorem3_2 (f k : ℕ) [NeZero (2 * k)] (hk2 : 2 ≤ k) (hkf : k ≤ f) (hn : 3 ≤ 2 * k) :
    ¬ ∃ (Mem : Type) (A : Algo ℕ 2 Mem), ∀ I : Instance (Fin (2 * k)) ℕ 2 Mem (Bool × Fin k),
      I.G = ring (2 * k) hn → Connected I.G → StartsDistinct I → LabelsDistinct I →
        ByzBound I f → k ≤ goodCount I → SomeGoodWoken I → GathersWithTermination A I :=
  theorem4_7_atLeast f k hk2 hkf hn

end MobilityMatters.Papers.Bouchard2016Byzantine
