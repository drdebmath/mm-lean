# A map is not enough: a lone agent and Theorem 4.3

Can a single mobile agent decide every decidable question about its configuration if it is handed a map of the graph? A published theorem says yes. On an eight-node graph the answer is no: every node looks the same to the agent, yet a simple question has different answers at two nodes. Lean proves this for every program the agent could run. This page shows the graph, states exactly what is proved, and says which versions of the paper were checked.

## The claim and its source

Pierre Fraigniaud and Andrzej Pelc, *Decidability classes for mobile agents computing*, Journal of Parallel and Distributed Computing 109:117–128, 2017 (DOI 10.1016/j.jpdc.2017.04.003; LATIN 2012; arXiv:1011.2719). The model, in the arXiv version (v1, 2010, the only arXiv version):

- **Graph.** A connected anonymous graph with port numbers: the edges at a node of degree δ carry the local labels 0, …, δ − 1. Nodes have no names.
- **Agent.** One deterministic agent, in synchronous rounds. At a node it sees the degree and the port by which it entered.
- **Decision problem** (Definition 2.1, page 3). A set Π of configurations that is decidable by an ordinary algorithm and *closed under automorphisms that preserve port numbers*: if such an automorphism carries one start to another, both are in Π or neither is. $\Delta_1$ is the class of all such problems for one agent.
- **The map.** $\mathrm{MAD}_1^{\text{map}}$ is the class of problems a lone agent decides when it is given an isomorphic copy of the graph (with ports), but not its own position on it.

Theorem 4.3 (page 14) states a chain of strict inclusions that ends with an equality, $\mathrm{MAD}_1^{\text{map}}$ = $\Delta_1$. The proof of the equality is one sentence: given the map, the agent "can compute its starting position s ∈ V(G) (up to automorphism) on the map, and thus it can compute the whole initial configuration".

That sentence is where the argument breaks. What the agent can learn by walking is its start *up to view*: the set of nodes from which every walk produces the same sequence of degrees and entry ports. Two nodes can have the same view without any port-preserving automorphism carrying one to the other.

## The example: an eight-cycle with chords

Take the cycle on nodes 0, …, 7. Port 0 at node v leads to v + 1, port 1 leads to v − 1 (mod 8). Add four chords, all with port 2 at both ends: 0–2, 1–4, 3–6, 5–7.

```
        0 ---- 1 ---- 2 ---- 3
        |      .      .      |       cycle edges: port 0 one way, port 1 the other
        7 ---- 6 ---- 5 ---- 4       chords (port 2 at both ends):
                                       0-2   1-4   3-6   5-7
```

Every node has degree 3. Leaving by port 0 always enters by port 1, leaving by port 1 always enters by port 0, and a chord always enters by port 2. So whatever the agent does, it sees exactly the same sequence of observations from every start node. The graph is simple: no loops, no parallel edges.

Now ask the question *"does port 2 at my start lead to the node two port-0 steps ahead?"*:

| start v | two port-0 steps reach | port 2 reaches | answer |
|---|---|---|---|
| 0 | 2 | 2 | yes |
| 1 | 3 | 4 | no |
| 2 | 4 | 0 | no |
| 3 | 5 | 6 | no |
| 4 | 6 | 1 | no |
| 5 | 7 | 7 | yes |
| 6 | 0 | 3 | no |
| 7 | 1 | 5 | no |

The question is plainly decidable, and it is preserved by every port-preserving isomorphism, so it is a problem of $\Delta_1$. But an agent started at 0 and an agent started at 1 receive the same map and see the same thing in every round, so they make the same decision, and one of them is wrong. Consequently no port-preserving automorphism maps 0 to 1, although the two nodes have the same view.

## What is proved in Lean

The graph:

```lean-ref
MobilityMatters/Survey/DecidingAgents/Proofs.lean :: mapCheckG
```

The question, packaged as a problem (the proof that it is invariant under port-preserving isomorphisms is part of the definition):

```lean-ref
MobilityMatters/Survey/DecidingAgents/Proofs.lean :: rootChordProblem
```

The heart of the argument: for every program and every knowledge given to the agent, the runs from start 0 and from start 1 have the same state, the same entry port and the same decision in every round.

```lean-ref
MobilityMatters/Survey/DecidingAgents/Proofs.lean :: mapCheck_simulation
```

Programs here are arbitrary deterministic functions with unbounded state, a superset of the paper's Turing machines, so the impossibility is at least as strong as the paper's setting requires. In the generated model of the survey's variant, the agent's knowledge is the map alone, with no start node; a separate lemma (`knowOf_single_map`) checks that the knowledge depends on the graph only.

Finally, the survey's row "a lone agent with a map decides every problem" is generated as a Lean statement over the model of the variant, restricted to simple graphs. The library proves its negation:

```lean-ref
MobilityMatters/Survey/DecidingAgents/RestatedProofsSingle.lean :: refuted_obligation_Fraigniaud2017Decidability_single_map_0
```

The project's tracker records the row (`obligation_Fraigniaud2017Decidability_single_map_0`, variant `single-map`) as **NEGATION PROVED — REFUTED: SOURCE ERROR, arXiv v1 Thm 4.3**, accepted on 20 November 2026. The restriction to simple graphs follows a ruling of 18 November 2026; it only makes the refutation stronger, since the witness is simple. The class of instances is inhabited (a problem of the class is solved in the model), so the negation is not an artefact of an empty model.

A second witness, the six-node prism in which every port class is a perfect matching, was found and checked by a brute-force computation; it is not formalised.

## The repair

The rest of Theorem 4.3 is not affected: the strict inclusions $\mathrm{MAD}_1^{\text{quotient}}$ ⊂ $\mathrm{MAD}_1^{\text{\#nodes}}$ ⊂ $\mathrm{MAD}_1^{\text{map}}$ stand, and the tracker records them as standing. The one-sentence argument does prove a weaker statement, sketched here by hand and not formalised: with the map, the agent can compute the graph and the set of nodes that share its view, so it decides every problem of $\Delta_1$ whose answer is the same on all starts with the same view. The example shows that this condition cannot be dropped.

## What this does not say

- **Versions.** The finding is checked against arXiv v1 (2010). The journal version (JPDC 2017) and the LATIN 2012 version were not seen; the theorem may have been corrected there. The tracker notes that the journal version is to be checked before the survey is corrected.
- It does not touch the paper's main results on verification and MAV-completeness, nor the other rows of the family, several of which are proved in the library (for example that a lone agent cannot decide whether the graph is a path).
- The survey entry has not been changed. A correction to what the survey says about a published theorem is the survey authors' decision.

## Further reading

The row is listed on the site's page of [false results](../false-results.html), with the other refuted survey rows.
