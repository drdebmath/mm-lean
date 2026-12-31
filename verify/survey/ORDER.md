# Attack order

The families ranked by the order in which they are formalised.  Five criteria, in this
order of weight:

1. **Foundation.** The shared layers come first: everything else is assembled from them.
2. **Lean already there.** A family with theorems in `Theorems/` gets its model and first
   obligations almost for free, and the model of that theorem becomes the family's model.
3. **Short proofs.** Discrete models (rings, trees, port-labelled graphs) before the plane
   (real geometry) and programmable matter (expansions, connectivity). Within a family,
   impossibility results and lower bounds by symmetry or counting ("one agent cannot find the
   black hole", "two robots cannot gather in SSYNC") come before algorithms.
4. **Payoff.** Many obligations, or our own new results, which have to be formalised anyway.
5. **Reuse.** A family whose model is reused by later ones (rings, then grids and tori; the
   plane's LCM model, then every plane family).

| rank | family | obligations | layer it needs | first targets |
|---|---|---|---|---|
| 0 | *shared layers* | | | `Common/*`, `Graphs/Topology`, `Graphs/AgentsRound`, `Graphs/Robots`, `Plane/LCM`, `Matter/LCM` |
| 1 | oblivious-exploration | 21 | Graphs/Robots | lower bounds 3, 4, 5 robots on rings (symmetry); our refutation (`Theorems/RingOblivious`) |
| 2 | exploration | 23 | Graphs/AgentsRound | known-n bounds (`Theorems/ExplorationKnownN`); tree lower bounds by counting (Diks et al.); DFS with stop |
| 3 | black-hole-search | 28 | Graphs/AgentsRound | "at least 2 agents", "at least Δ+1 agents" (agents lost in the black hole) |
| 4 | dispersion | 52 | Graphs/AgentsRound | our two theorems (`Theorems/DispersionRing*`); Ω(k) time and Ω(log k) memory lower bounds |
| 5 | exploration-luminous | 116 | Graphs/Robots | our results (crash, ring starts, grid, torus); 2 robots cannot explore; small-ring impossibilities |
| 6 | rendezvous | 12 | Graphs/AgentsRound | Ω(log λ) and Ω(n) lower bounds; labelled rings |
| 7 | gathering-graphs | 8 | Graphs/AgentsRound | anonymous symmetric impossibility; Byzantine f + 1, f + 2 lower bounds |
| 8 | treasure-hunt | 6 | Graphs/AgentsRound | Ω(distance) lower bounds |
| 9 | ring-deployment | 2 | Graphs/Robots | impossibility without knowing d (symmetry) |
| 10 | linear-search | 8 | Search | doubling has ratio 9; lower bound 9 |
| 11 | decontamination | 3 | Graphs/AgentsRound | trees: agents = O(log n) |
| 12 | collaborative-exploration | 18 | Graphs/AgentsRound | trees: lower bounds by counting |
| 13 | dynamic-exploration | 6 | Graphs/AgentsRound + Graphs/Dynamics | 1-interval connected rings |
| 14 | leader-election-agents | 4 | Graphs/AgentsRound | via dispersion |
| 15 | bfs-agents | 1 | Graphs/AgentsRound | |
| 16 | mis-agents | 4 | Graphs/AgentsRound | |
| 17 | mds-agents | 2 | Graphs/AgentsRound | |
| 18 | mst-agents | 2 | Graphs/AgentsRound | |
| 19 | subgraph-counting-agents | 2 | Graphs/AgentsRound | |
| 20 | patrolling | 5 | Search | partition strategy on a segment |
| 21 | evacuation | 40 | Search | one robot on the disk 1 + π; two robots on the line |
| 22 | chauffeuring | 3 | Search | |
| 23 | gathering | 65 | Plane/LCM | two robots cannot gather in SSYNC (Suzuki–Yamashita); FSYNC gathering of two |
| 24 | convergence | 7 | Plane/LCM | centre-of-gravity convergence in FSYNC |
| 25 | k-grouping | 3 | Plane/LCM | impossibility without a compass |
| 26 | near-gathering | 4 | Plane/LCM | |
| 27 | scattering | 7 | Plane/LCM | deterministic impossibility (symmetry) |
| 28 | separation | 3 | Plane/LCM | impossibility (symmetry) |
| 29 | mutual-visibility | 25 | Plane/LCM | |
| 30 | leader-election-plane | 4 | Plane/LCM | symmetric configurations |
| 31 | pattern-formation | 18 | Plane/LCM | symmetricity: patterns not formable |
| 32 | universal-pattern-formation | 2 | Plane/LCM | |
| 33 | circle-formation | 5 | Plane/LCM | |
| 34 | uniform-circle-formation | 15 | Plane/LCM | |
| 35 | pattern-sequences | 4 | Plane/LCM | |
| 36 | flocking | 2 | Plane/LCM | |
| 37 | partitioning-plane | 2 | Plane/LCM | |
| 38 | leader-election-amoebots | 13 | Matter/LCM | impossibility for symmetric shapes |
| 39 | alignment-amoebots | 1 | Matter/LCM | |
| 40 | coating-amoebots | 3 | Matter/LCM | |
| 41 | shape-formation-amoebots | 4 | Matter/LCM | |
| 42 | hybrid-shape-formation | 2 | Matter/LCM | |
| 43 | centralised-transformations | 3 | Matter/LCM | |
| 44 | bridging-amoebots | 2 | Matter/LCM | |
| 45 | separation-amoebots | 1 | Matter/LCM | |
| 46 | compression-amoebots | 1 | Matter/LCM (Markov chains) | |
| 47 | energy-distribution-amoebots | 2 | Matter/LCM | |
| 48 | convex-hull-amoebots | 1 | Matter/LCM | |
| 49 | scattering-amoebots | 1 | Matter/LCM | |
| — | exploration-recolourable | 20 | | skipped: others work on it |
| — | map-construction | 5 | | skipped: others work on it |

The six solved new results that have no Lean yet are formalised with their family:
the torus, the grid and the ring starts with exploration-luminous (rank 5), dispersion under
a promise with dispersion (rank 4).
