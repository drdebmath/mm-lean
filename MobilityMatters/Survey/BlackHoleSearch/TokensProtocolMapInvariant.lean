module

public import MobilityMatters.Survey.BlackHoleSearch.TokensProtocolMapTermTest
public import MobilityMatters.Survey.BlackHoleSearch.TokensProtocolWaitsBWaitTree
public import MobilityMatters.Survey.BlackHoleSearch.TokensProtocolVerifyPutInv
public import MobilityMatters.Survey.BlackHoleSearch.TokensLivelockMapTail

@[expose] public section

/-!
# Strategy-17 draft restub for #3229 (safe part of every agent's map)

`MapCorrect` for every agent is false (#3229: an uninformed agent records a wrong quasi-safe edge),
and the 9 Dec ruling's replacement "the tag-1 part embeds injectively" is ALSO false for the
current protocol: the #3193 run (ownscratch/lane1/t3193) makes `addNode` duplicate node `u` over a
safe edge, so two tree nodes have the same image. Two statements:

* `dobrev_reachable_safe_hom` — the tag-1 (safe) edges form a port-preserving homomorphism into
  `G` avoiding `b`, rooted at H. No injectivity. Expected TRUE for the current protocol (addNode adds
  a real edge after a survived cautious step; `resetMap` keeps H). Enough for Lemma 9 (#3216).
The injective form (`dobrev_reachable_safe_emb`) is FALSE for the current protocol (#3193 run) and
is left out; it waits on the user's route decision for #17 (repair R-B).

## Status (hub #3229, strategy-17 restub)

Source: Dobrev, Flocchini, Královič, Santoro, *Exploring an unknown dangerous graph using
tokens*, TCS 472 (2013): Lemma 8 (p. 40) and Lemma 10 (p. 41), safe-edge part, for every agent;
Alg. 2 (p. 33, the map starts at H), Alg. 3 l. 18–23 (p. 34, `addQuasi`, `addNode`), R4 (p. 35,
the map restarts at H).

| source | Lean name | status |
|---|---|---|
| Lemmas 8, 10 (pp. 40–41), safe edges only, every agent (alive, terminated or dead), every reachable configuration | `dobrev_reachable_safe_hom` | PROVED |
| (helper) port condition of the safe edges, for every placement of the safe tree | `PC`, `PortsOK` | DEFINED |
| (helper) the safe tree fixes its placement; port condition transfers | `tree_unique`, `pc_congr`, `portsOK_of` | PROVED |
| (helper) Alg. 3 l. 18–21 `addQuasi` (two untagged ports get tag 2), l. 23 `addNode`, Alg. 2 root, R4 `resetMap` | `pc_setPort`, `pc_addQuasi`, `pc_addNode`, `pc_root`, `portsOK_reset` | PROVED |
| (helper) Alg. 3 l. 1–2: the candidates' ports `l2` and the chosen candidate's port are untagged while Explore runs | `WInv`, `step1_winv` | PROVED |
| (helper) one frame, `exec`, the rule (guard included), every reachable configuration | `step1_ports`, `step1_mq`, `exec_mq`, `rule_mq`, `mq_reachable` | PROVED |

Proof. The invariant of a memory is `MQ`: the stack invariant `VPInv` of hub #3294 (map nodes
have `deg` ports; while Explore runs the port `(u, l1)` is untagged), `WInv` (the candidates' and
the chosen candidate's port `l2` are untagged while Explore runs), and `PortsOK` (every tag-1 port
leads, under the placement of the safe tree, to the recorded node and reverse port, which has
tag 1). Only four frames change the map (`TokensLivelockMapTail.step1_map_cases`): Initialize
builds the root with untagged ports, R4 resets to it, `addQuasi` writes tag 2 on two untagged
ports (no tag-1 port points to an untagged port, so nothing breaks), and `addNode` adds the far
end of `(u, l1)`, which the Explore registers place in the graph (`ExOK` of the invariant `RI` of
hub #3326, `TokensProtocolWaitsBWaitTree`), with the edge in both directions (`nbN_rvN`,
`rvN_rvN`). The safe tree of every memory is placed by `RI` (alive agents) and kept in the
decoded state (terminated and dead agents keep their last memory). No injectivity is claimed:
`addNode` may duplicate a node (#3193 run), which the homomorphism allows.
-/

namespace MobilityMatters.Survey.BlackHoleSearch.TokensProtocolMapInvariant
open MobilityMatters.Assemble.BlackHole
open MobilityMatters.Papers.BlackHoleModel hiding Protocol
open TokenPlaces TokensProtocolImplementation TokensProtocolMapTermTest

/-- The safe (tag 1) edges of `mp` map by `φ` onto real edges of `G` with their ports, avoiding
`b`, with `φ 0 = H`. -/
def SafeHom (w : GraphInst) (b : Fin w.n) (mp : List NodeRec) (φ : ℕ → Fin w.n) : Prop :=
  φ 0 = w.h ∧
  (∀ x, x < mp.length → φ x ≠ b ∧ (nodeAt mp x).deg = w.G.degree (φ x) ∧
    (nodeAt mp x).ports.length = (nodeAt mp x).deg) ∧
  (∀ x, x < mp.length → ∀ p : Fin w.D, p.val < w.G.degree (φ x) →
    (portRec mp x p.val).1 = 1 →
    (portRec mp x p.val).2.1 < mp.length ∧
    φ (portRec mp x p.val).2.1 = w.G.nbr (φ x) p ∧
    (portRec mp x p.val).2.2 = (w.G.rev (φ x) p).val ∧
    (portRec mp (portRec mp x p.val).2.1 (portRec mp x p.val).2.2).1 = 1)

/-! ## The safe edges of a map (port condition) -/

open TokensProtocolWaitsBWaitShape in
/-- Every safe (tag 1) port of a map node leads, in the graph, to the recorded map node through
the recorded reverse port, and that port is safe too. -/
def PC (w : GraphInst) (mp : List NodeRec) (φ : ℕ → Fin w.n) : Prop :=
  ∀ x, x < mp.length → ∀ p, p < w.G.degree (φ x) → (portRec mp x p).1 = 1 →
    (portRec mp x p).2.1 < mp.length ∧ φ (portRec mp x p).2.1 = nbN w (φ x) p ∧
    (portRec mp x p).2.2 = rvN w (φ x) p ∧
    (portRec mp (portRec mp x p).2.1 (portRec mp x p).2.2).1 = 1

/-- The port condition for every placement of the safe tree. -/
def PortsOK (w : GraphInst) (b : Fin w.n) (mp : List NodeRec) : Prop :=
  ∀ φ, TokensProtocolWaitsBWaitTree.TreeD w b mp φ → PC w mp φ

open TokensProtocolWaitsBWaitShape in
/-- The safe tree fixes its placement on the map nodes. -/
theorem tree_unique {w : GraphInst} {b : Fin w.n} {mp : List NodeRec} {φ ψ : ℕ → Fin w.n}
    (hφ : TreeOK w b mp φ) (hψ : TreeOK w b mp ψ) : ∀ x, x < mp.length → φ x = ψ x := by
  intro x
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    intro hx
    rcases Nat.eq_zero_or_pos x with rfl | hpos
    · rw [hφ.1, hψ.1]
    · obtain ⟨h1, -, h3, -⟩ := hφ.2.2 x hpos hx
      obtain ⟨-, -, h3', -⟩ := hψ.2.2 x hpos hx
      rw [← h3, ← h3', ih _ h1 (by omega)]

/-- If `φ` and `ψ` agree on every map index `x < mp.length` and `φ` satisfies the port
condition `PC w mp φ`, then `ψ` satisfies it too: only the placements of the map nodes
are used. -/
theorem pc_congr {w : GraphInst} {mp : List NodeRec} {φ ψ : ℕ → Fin w.n}
    (he : ∀ x, x < mp.length → φ x = ψ x) (h : PC w mp φ) : PC w mp ψ := by
  intro x hx p hp ht
  rw [← he x hx] at hp ⊢
  obtain ⟨h1, h2, h3, h4⟩ := h x hx p hp ht
  exact ⟨h1, by rw [← he _ h1]; exact h2, h3, h4⟩

/-- From one placement `φ` of the safe tree (`TreeD w b mp φ`) together with the port
condition `PC w mp φ`, conclude `PortsOK w b mp`: any other placement `ψ` agrees with `φ`
on every map index by `tree_unique` (applied to the `TreeOK` parts), so `pc_congr`
transfers the port condition to `ψ`. -/
theorem portsOK_of {w : GraphInst} {b : Fin w.n} {mp : List NodeRec} {φ : ℕ → Fin w.n}
    (hT : TokensProtocolWaitsBWaitTree.TreeD w b mp φ) (h : PC w mp φ) : PortsOK w b mp :=
  fun _ hψ => pc_congr (tree_unique hT.1 hψ.1) h

/-- Reading a map after `List.set` at index `x`: `nodeAt (mp.set x nd) y` is `nd` exactly when
`y = x` and `x < mp.length`; in every other case it is the old `nodeAt mp y` (an out-of-range
`set` changes nothing). -/
theorem nodeAt_set (mp : List NodeRec) (x y : ℕ) (nd : NodeRec) :
    nodeAt (mp.set x nd) y = if y = x ∧ x < mp.length then nd else nodeAt mp y := by
  simp only [nodeAt, List.getD_eq_getElem?_getD, List.getElem?_set]
  by_cases h1 : x = y
  · subst h1
    by_cases h2 : x < mp.length
    · simp [h2]
    · simp [h2]
  · simp [h1, Ne.symm h1]

/-- The generic form behind `nodeAt_set`: `(l.set p a).getD q d` is `a` exactly when
`q = p` and `p < l.length`; otherwise it is the old `l.getD q d`. -/
theorem getD_set' {α : Type*} (l : List α) (p q : ℕ) (a d : α) :
    (l.set p a).getD q d = if q = p ∧ p < l.length then a else l.getD q d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set]
  by_cases h1 : p = q
  · subst h1
    by_cases h2 : p < l.length
    · simp [h2]
    · simp [h2]
  · simp [h1, Ne.symm h1]

/-- Reading a port record after `setPort mp x p val`: `portRec (setPort mp x p val) y q`
is `val` exactly when `y = x`, `x < mp.length`, `q = p` and `p < (nodeAt mp x).ports.length`;
in every other case it is the old `portRec mp y q`. -/
theorem portRec_setPort (mp : List NodeRec) (x p : ℕ) (val : ℕ × ℕ × ℕ) (y q : ℕ) :
    portRec (setPort mp x p val) y q =
      if y = x ∧ x < mp.length ∧ q = p ∧ p < (nodeAt mp x).ports.length then val
      else portRec mp y q := by
  unfold portRec setPort
  rw [nodeAt_set]
  by_cases hy : y = x ∧ x < mp.length
  · rw [ite_eq_left hy]
    simp only
    rw [getD_set']
    obtain ⟨rfl, hx⟩ := hy
    by_cases hq : q = p ∧ p < (nodeAt mp y).ports.length
    · rw [ite_eq_left hq, ite_eq_left ⟨rfl, hx, hq⟩]
    · rw [ite_eq_right hq, ite_eq_right (by tauto)]
  · rw [ite_eq_right hy, ite_eq_right (by tauto)]

/-- Overwriting a port that is not safe with a tag other than `1` keeps the port condition: no
safe port points to it. -/
theorem pc_setPort {w : GraphInst} {mp : List NodeRec} {φ : ℕ → Fin w.n} (h : PC w mp φ)
    (x p t a c : ℕ) (ht : t ≠ 1) (hold : (portRec mp x p).1 ≠ 1) :
    PC w (setPort mp x p (t, a, c)) φ := by
  intro y hy q hq h1
  rw [TokensProtocolWaitsBWaitTree.length_setPort] at hy
  have hne : ¬ (y = x ∧ x < mp.length ∧ q = p ∧ p < (nodeAt mp x).ports.length) := by
    intro hc
    rw [portRec_setPort, ite_eq_left hc] at h1
    exact ht h1
  have e1 : portRec (setPort mp x p (t, a, c)) y q = portRec mp y q := by
    rw [portRec_setPort, ite_eq_right hne]
  rw [e1] at h1 ⊢
  obtain ⟨f1, f2, f3, f4⟩ := h y hy q hq h1
  refine ⟨by rw [TokensProtocolWaitsBWaitTree.length_setPort]; exact f1, f2, f3, ?_⟩
  rw [portRec_setPort]
  split_ifs with hc'
  · exfalso
    obtain ⟨e2, -, e3, -⟩ := hc'
    rw [e2, e3] at f4
    exact hold f4
  · exact f4

/-- Alg. 3 l. 18–21 (`addQuasi`): the two quasi-safe ports were untagged. -/
theorem pc_addQuasi {w : GraphInst} {m : Mem} {φ : ℕ → Fin w.n} (h : PC w m.map φ)
    (h1 : portTag m.map m.ex.u m.ex.l1 = 0) (h2 : portTag m.map m.ex.w m.ex.l2 = 0) :
    PC w (addQuasi m).map φ := by
  show PC w (setPort (setPort m.map m.ex.u m.ex.l1 (2, m.ex.w, m.ex.l2)) m.ex.w m.ex.l2
    (2, m.ex.u, m.ex.l1)) φ
  have e1 : (portRec m.map m.ex.u m.ex.l1).1 ≠ 1 := by
    change portTag m.map m.ex.u m.ex.l1 ≠ 1
    rw [h1]; decide
  have hA := pc_setPort h m.ex.u m.ex.l1 2 m.ex.w m.ex.l2 (by decide) e1
  refine pc_setPort hA m.ex.w m.ex.l2 2 m.ex.u m.ex.l1 (by decide) ?_
  rw [portRec_setPort]
  split_ifs
  · simp
  · change portTag m.map m.ex.w m.ex.l2 ≠ 1
    rw [h2]; decide

open TokensProtocolWaitsBWaitShape in
/-- The reverse port is involutive: for `p < w.G.degree x`, taking the neighbour
`nbN w x p` and then its reverse port `rvN w (nbN w x p) (rvN w x p)` returns `p`. -/
theorem rvN_rvN (w : GraphInst) (x : Fin w.n) (p : ℕ) (hp : p < w.G.degree x) :
    rvN w (nbN w x p) (rvN w x p) = p := by
  obtain ⟨q, rfl⟩ : ∃ q : Fin w.D, q.val = p :=
    ⟨⟨p, lt_of_lt_of_le hp (w.G.degree_le x)⟩, rfl⟩
  rw [TokensProtocolWaitsBWaitTree.rvN_val w x q, TokensProtocolWaitsBWaitTree.nbN_val,
    TokensProtocolWaitsBWaitTree.rvN_val]
  have hqv := w.G.rev_valid x q hp
  have hq' := w.G.rev_valid _ _ hqv
  rw [w.G.rev_spec x q hp] at hq'
  have hpq : w.G.rev (w.G.nbr x q) (w.G.rev x q) = q := by
    by_contra hne
    apply w.G.nbr_inj x _ q hq' hp hne
    have := w.G.rev_spec _ _ hqv
    rw [w.G.rev_spec x q hp] at this
    exact this
  rw [hpq]

/-- Reading a replicated list after one `set`: with `hp : p < n`, the list
`((List.replicate n z).set p a)` read by `getD q z` is `a` when `q = p` and `z` otherwise
(every other position still holds the replicated value `z`, which is also the default). -/
theorem getD_set_rep (n p q : ℕ) (a z : ℕ × ℕ × ℕ) (hp : p < n) :
    ((List.replicate n z).set p a).getD q z = if q = p then a else z := by
  rw [getD_set']
  simp only [List.length_replicate, hp, and_true]
  split_ifs
  · rfl
  · simp [List.getD_eq_getElem?_getD, List.getElem?_replicate]
    split_ifs <;> rfl

open TokensProtocolWaitsBWaitShape in
/-- Alg. 3 l. 23 (`addNode`): the new node and the safe edge to it. -/
theorem pc_addNode {w : GraphInst} {b : Fin w.n} {mp : List NodeRec} {φ : ℕ → Fin w.n}
    (hT : TokensProtocolWaitsBWaitTree.TreeD w b mp φ) (hP : PC w mp φ) (u l1 l2 dv : ℕ)
    (hu : u < mp.length) (hl1 : l1 < w.G.degree (φ u)) (hl2 : l2 = rvN w (φ u) l1)
    (hdv : dv = w.G.degree (nbN w (φ u) l1))
    (hsh : (nodeAt mp u).ports.length = (nodeAt mp u).deg) :
    PC w (setPort mp u l1 (1, mp.length, l2) ++
        [⟨dv, (List.replicate dv (0, 0, 0)).set l2 (1, u, l1), (u, l1, l2)⟩])
      (fun y => if y = mp.length then nbN w (φ u) l1 else φ y) := by
  subst hl2 hdv
  have hlu : l1 < (nodeAt mp u).ports.length := by rw [hsh, hT.2 u hu]; exact hl1
  have hlv := TokensProtocolWaitsBWaitTree.rvN_lt w (φ u) l1 hl1
  have hA := TokensProtocolWaitsBWaitTree.length_setPort mp u l1 (1, mp.length, rvN w (φ u) l1)
  have eOld : ∀ y q, y < mp.length →
      portRec (setPort mp u l1 (1, mp.length, rvN w (φ u) l1) ++
        [⟨w.G.degree (nbN w (φ u) l1), (List.replicate (w.G.degree (nbN w (φ u) l1)) (0, 0, 0)).set
          (rvN w (φ u) l1) (1, u, l1), (u, l1, rvN w (φ u) l1)⟩]) y q =
      portRec (setPort mp u l1 (1, mp.length, rvN w (φ u) l1)) y q := by
    intro y q hy
    unfold portRec
    rw [TokensProtocolWaitsBWaitTree.nodeAt_app_lt _ _ _ (by rw [hA]; exact hy)]
  have eNew : ∀ q,
      portRec (setPort mp u l1 (1, mp.length, rvN w (φ u) l1) ++
        [⟨w.G.degree (nbN w (φ u) l1), (List.replicate (w.G.degree (nbN w (φ u) l1)) (0, 0, 0)).set
          (rvN w (φ u) l1) (1, u, l1), (u, l1, rvN w (φ u) l1)⟩]) mp.length q =
      if q = rvN w (φ u) l1 then (1, u, l1) else (0, 0, 0) := by
    intro q
    unfold portRec
    rw [TokensProtocolWaitsBWaitTree.nodeAt_app_eq _ _ _ hA.symm]
    exact getD_set_rep _ _ _ _ _ hlv
  have eU : portRec (setPort mp u l1 (1, mp.length, rvN w (φ u) l1)) u l1 =
      (1, mp.length, rvN w (φ u) l1) := by
    rw [portRec_setPort, ite_eq_left ⟨rfl, hu, rfl, hlu⟩]
  have eA : ∀ y q, ¬ (y = u ∧ q = l1) →
      portRec (setPort mp u l1 (1, mp.length, rvN w (φ u) l1)) y q = portRec mp y q := by
    intro y q hc
    rw [portRec_setPort, ite_eq_right (by tauto)]
  intro y hy q hq h1
  simp only [List.length_append, hA, List.length_singleton] at hy
  dsimp only at hq ⊢
  rcases Nat.lt_or_ge y mp.length with hyL | hyL
  · have φy : (if y = mp.length then nbN w (φ u) l1 else φ y) = φ y := ite_eq_right (by omega)
    rw [φy] at hq ⊢
    rw [eOld y q hyL] at h1 ⊢
    by_cases hc : y = u ∧ q = l1
    · obtain ⟨rfl, rfl⟩ := hc
      rw [eU] at h1 ⊢
      refine ⟨by simp [hA], by simp, rfl, ?_⟩
      rw [eNew, ite_eq_left rfl]
    · rw [eA y q hc] at h1 ⊢
      obtain ⟨f1, f2, f3, f4⟩ := hP y hyL q hq h1
      refine ⟨by simp [hA]; omega, by rw [ite_eq_right (by omega)]; exact f2, f3, ?_⟩
      rw [eOld _ _ f1]
      by_cases hc' : (portRec mp y q).2.1 = u ∧ (portRec mp y q).2.2 = l1
      · rw [hc'.1, hc'.2, eU]
      · rw [eA _ _ hc']; exact f4
  · have hyL' : y = mp.length := by omega
    subst hyL'
    rw [eNew] at h1 ⊢
    by_cases hq2 : q = rvN w (φ u) l1
    · subst hq2
      simp only [ite_true] at h1 ⊢
      have hun : u ≠ mp.length := by omega
      refine ⟨by simp [hA]; omega, ?_, ?_, ?_⟩
      · simp only [hun, ite_false]
        exact (TokensProtocolWaitsBWaitTree.nbN_rvN w (φ u) l1 hl1).symm
      · exact (rvN_rvN w (φ u) l1 hl1).symm
      · rw [eOld _ _ hu, eU]
    · rw [ite_eq_right hq2] at h1
      simp at h1

/-- The one-node root map `[⟨d, List.replicate d (0, 0, 0), pr⟩]` satisfies the port
condition `PC w _ φ` for every placement `φ`: all its ports have tag `0`, so no port has
tag `1` and the defining condition is vacuous. The recorded data `pr` and `d` are unused. -/
theorem pc_root (w : GraphInst) (d : ℕ) (pr : ℕ × ℕ × ℕ) (φ : ℕ → Fin w.n) :
    PC w [⟨d, List.replicate d (0, 0, 0), pr⟩] φ := by
  intro y hy q _ h1
  exfalso
  simp only [List.length_singleton] at hy
  have : y = 0 := by omega
  subst this
  simp [portRec, nodeAt, List.getD_eq_getElem?_getD, List.getElem?_replicate] at h1
  try (split at h1 <;> simp at h1)

/-- The one-node root map `[⟨d, List.replicate d (0, 0, 0), pr⟩]` satisfies `PortsOK w b`:
by `pc_root` every placement `φ` satisfies the port condition, so no `TreeD` hypothesis
is needed. -/
theorem portsOK_root (w : GraphInst) (b : Fin w.n) (d : ℕ) (pr : ℕ × ℕ × ℕ) :
    PortsOK w b [⟨d, List.replicate d (0, 0, 0), pr⟩] := fun φ _ => pc_root w d pr φ

/-- The empty map satisfies `PortsOK w b` vacuously: there is no index `x < [].length`,
so the port condition holds for every placement `φ`. -/
theorem portsOK_nil (w : GraphInst) (b : Fin w.n) : PortsOK w b [] := by
  intro φ _ y hy
  simp at hy

/-- `resetMap mp` satisfies `PortsOK w b` for every `mp`: `resetMap` is `[]` when `mp` is
empty (use `portsOK_nil`) and otherwise the one-node root map built from the head node's
`deg` with all ports untagged (use `portsOK_root`). -/
theorem portsOK_reset (w : GraphInst) (b : Fin w.n) (mp : List NodeRec) :
    PortsOK w b (resetMap mp) := by
  cases mp with
  | nil => exact portsOK_nil w b
  | cons nd _ => exact portsOK_root w b nd.deg _

/-- A safe-tree placement transfers backwards through `addQuasi`: if `ψ` is a `TreeD`
placement of `(addQuasi m).map`, it is a `TreeD` placement of `m.map`. `addQuasi` only
rewrites the two port records `(m.ex.u, m.ex.l1)` and `(m.ex.w, m.ex.l2)` via `setPort`,
so the map length and the node degrees are unchanged. -/
theorem treeD_addQuasi_back {w : GraphInst} {b : Fin w.n} {m : Mem} {ψ : ℕ → Fin w.n}
    (h : TokensProtocolWaitsBWaitTree.TreeD w b (addQuasi m).map ψ) :
    TokensProtocolWaitsBWaitTree.TreeD w b m.map ψ := by
  refine TokensProtocolWaitsBWaitTree.treeD_congr ?_ (fun y => ?_) h
  · simp [addQuasi, TokensProtocolWaitsBWaitTree.length_setPort]
  · have a1 := TokensProtocolWaitsBWaitTree.nodeAt_setPort
      (setPort m.map m.ex.u m.ex.l1 (2, m.ex.w, m.ex.l2)) m.ex.w m.ex.l2 (2, m.ex.u, m.ex.l1) y
    have a2 := TokensProtocolWaitsBWaitTree.nodeAt_setPort m.map m.ex.u m.ex.l1
      (2, m.ex.w, m.ex.l2) y
    exact ⟨(a1.1.trans a2.1).symm, (a1.2.trans a2.2).symm⟩

/-! ## The candidate ports (a small stack invariant) -/

/-- The anchor frames after `exCand` has chosen the candidate `w`. -/
def isQ : Fr → Bool
  | .exBeta => true
  | .bGo _ _ => true
  | .bChk _ => true
  | .exAfter => true
  | _ => false

theorem q_anchor {f : Fr} (h : isQ f = true) : TokensProtocolVerifyPutInv.isAnchor f = true := by
  cases f <;> simp_all [isQ, TokensProtocolVerifyPutInv.isAnchor]

/-- Alg. 3 l. 1–2 (`exStart`, `exCand`): while Explore runs, the candidates' ports `l2` and the
chosen candidate's port `l2` are untagged. -/
def WInv (m : Mem) : Prop :=
  (∀ f ∈ m.stk, TokensProtocolVerifyPutInv.isAnchor f = true →
    ∀ x ∈ m.ex.cands, portTag m.map x m.ex.l2 = 0) ∧
  (∀ f ∈ m.stk, isQ f = true → portTag m.map m.ex.w m.ex.l2 = 0)

theorem winv_noAnchor {r : Mem} (h : ∀ f ∈ r.stk, TokensProtocolVerifyPutInv.isAnchor f = false) :
    WInv r :=
  ⟨fun f hf ha => absurd ha (by rw [h f hf]; decide),
   fun f hf hq => absurd (q_anchor hq) (by rw [h f hf]; decide)⟩

theorem winv_sub {m r : Mem} (hno : ∀ f ∈ m.stk, TokensProtocolVerifyPutInv.isAnchor f = false)
    (h : ∀ f ∈ r.stk, f ∈ m.stk ∨ TokensProtocolVerifyPutInv.isAnchor f = false) : WInv r :=
  winv_noAnchor fun f hf => (h f hf).elim (hno f) id

open TokensProtocolVerifyPutInv in
theorem rest_noAnchor {m : Mem} {fr : Fr} (H : VPInv { m with stk := fr :: m.stk })
    (hfr : isMid fr = true) : ∀ f ∈ m.stk, isAnchor f = false := by
  have hL := rest_levels H.levels hfr
  intro f hf
  by_contra ha
  have ha' : isAnchor f = true := by simpa using ha
  have : f ∈ m.stk.filter isLevel := List.mem_filter.2 ⟨hf, isAnchor_level ha'⟩
  rw [hL] at this
  simp only [List.mem_singleton] at this
  subst this
  simp [isAnchor] at ha'

open TokensProtocolVerifyPutInv in
theorem ini0_noAnchor {m : Mem} (H : VPInv { m with stk := .ini0 :: m.stk }) :
    ∀ f ∈ m.stk, isAnchor f = false := by
  have hL : LevelsOK ((Fr.ini0 :: m.stk).filter isLevel) := H.levels
  rw [List.filter_cons_of_pos rfl, levels_char] at hL
  have hS : m.stk.filter isLevel = [] := by
    rcases hL with h | h | h | ⟨x, h⟩ | ⟨f, hf, h⟩
    · simp at h
    · simp at h
    · exact (List.cons.inj h).2
    · simp at h
    · obtain ⟨rfl, -⟩ := List.cons.inj h
      simp [isMid, isAnchor] at hf
  intro f hf
  by_contra ha
  have ha' : isAnchor f = true := by simpa using ha
  have : f ∈ m.stk.filter isLevel := List.mem_filter.2 ⟨hf, isAnchor_level ha'⟩
  rw [hS] at this
  simp at this

/-- Frames handled separately (they change the candidates or the map). -/
def special : Fr → Bool
  | .exStart _ _ => true
  | .exCand => true
  | .exAfter => true
  | .ini0 => true
  | .r4fin => true
  | _ => false

/-- What every other frame keeps. -/
def Keeps (fr : Fr) (m r : Mem) : Prop :=
  r.map = m.map ∧ r.ex.l2 = m.ex.l2 ∧ r.ex.w = m.ex.w ∧ r.ex.cands = m.ex.cands ∧
  (∀ f ∈ r.stk, TokensProtocolVerifyPutInv.isAnchor f = true →
    TokensProtocolVerifyPutInv.isAnchor fr = true ∨ f ∈ m.stk) ∧
  (∀ f ∈ r.stk, isQ f = true → isQ fr = true ∨ f ∈ m.stk)

theorem winv_keeps {m r : Mem} {fr : Fr} (W : WInv { m with stk := fr :: m.stk })
    (hk : Keeps fr m r) : WInv r := by
  obtain ⟨W1, W2⟩ := W
  obtain ⟨hm, hl, hw, hc, ha, hq⟩ := hk
  constructor
  · intro f hf hfa x hx
    rw [hm, hl]
    rw [hc] at hx
    rcases ha f hf hfa with h | h
    · exact W1 fr List.mem_cons_self h x hx
    · exact W1 f (List.mem_cons_of_mem _ h) hfa x hx
  · intro f hf hfq
    rw [hm, hl, hw]
    rcases hq f hf hfq with h | h
    · exact W2 fr List.mem_cons_self h
    · exact W2 f (List.mem_cons_of_mem _ h) hfq

theorem step1_keeps (N Δ : ℕ) (v : NView) (m : Mem) (fr : Fr) (hfr : special fr = false) :
    Keeps fr m (TokensLivelockMapTail.resMem (step1 N Δ v m fr)) := by
  cases fr
  case scan x here prog =>
    cases here <;> cases prog <;> simp only [step1] <;> (repeat' split) <;>
      simp +contextual [Keeps, TokensLivelockMapTail.resMem, push,
        TokensProtocolVerifyPutInv.isAnchor, isQ]
  all_goals (try simp [special] at hfr)
  all_goals
    simp only [step1]
    (repeat' split) <;> simp +contextual [Keeps, TokensLivelockMapTail.resMem, push,
      TokensProtocolVerifyPutInv.isAnchor, isQ]

open TokensProtocolVerifyPutInv in
theorem step1_winv (N Δ : ℕ) (v : NView) (m : Mem) (fr : Fr)
    (H : VPInv { m with stk := fr :: m.stk }) (W : WInv { m with stk := fr :: m.stk }) :
    WInv (TokensLivelockMapTail.resMem (step1 N Δ v m fr)) := by
  cases fr
  case exStart u l1 =>
    have hno := rest_noAnchor H rfl
    simp only [step1]
    split
    · exact winv_noAnchor hno
    · refine ⟨fun f _ _ x hx => ?_, fun f hf hq => ?_⟩
      · simp only [TokensLivelockMapTail.resMem, push, List.mem_filter, decide_eq_true_eq] at hx ⊢
        exact hx.2.2.2.2
      · simp only [TokensLivelockMapTail.resMem, push, List.cons_append, List.nil_append,
          List.mem_cons] at hf
        rcases hf with rfl | hf
        · simp [isQ] at hq
        · exact absurd (q_anchor hq) (by rw [hno f hf]; decide)
  case exCand =>
    have hno := rest_noAnchor H rfl
    have W1 : ∀ y ∈ m.ex.cands, portTag m.map y m.ex.l2 = 0 :=
      W.1 .exCand List.mem_cons_self rfl
    rcases hc : m.ex.cands with _ | ⟨x, rest⟩
    · simp only [step1, hc]
      exact winv_noAnchor hno
    · simp only [step1, hc]
      refine ⟨fun f _ _ y hy => ?_, fun f _ _ => ?_⟩
      · have hy' : y ∈ rest := hy
        exact W1 y (by rw [hc]; exact List.mem_cons_of_mem _ hy')
      · exact W1 x (by rw [hc]; exact List.mem_cons_self)
  case exAfter =>
    have hno := rest_noAnchor H rfl
    simp only [step1]
    split
    · exact winv_noAnchor hno
    · refine winv_keeps W ⟨rfl, rfl, rfl, rfl, fun f hf _ => ?_, fun f hf _ => ?_⟩ <;>
      · simp only [TokensLivelockMapTail.resMem, push, List.cons_append, List.nil_append,
          List.mem_cons] at hf
        rcases hf with rfl | hf
        · left; rfl
        · right; exact hf
  case ini0 =>
    have hno := ini0_noAnchor H
    apply winv_sub hno
    simp only [step1]
    (repeat' split) <;>
      simp +contextual [TokensLivelockMapTail.resMem, push, isAnchor]
  case r4fin =>
    simp only [step1]
    exact winv_noAnchor (by simp [TokensLivelockMapTail.resMem, isAnchor])
  all_goals exact winv_keeps W (step1_keeps N Δ v m _ rfl)

/-! ## One frame, `exec`, the rule -/

theorem ini0_map (N Δ : ℕ) (v : NView) (m : Mem) (h0 : m.map = []) :
    (TokensLivelockMapTail.resMem (step1 N Δ v m .ini0)).map =
      [⟨v.degree, List.replicate v.degree (0, 0, 0), (0, 0, 0)⟩] := by
  simp only [step1, h0, List.isEmpty_nil, ite_true]
  split <;> rfl

open TokensProtocolWaitsBWaitTree TokensProtocolVerifyPutInv in
/-- One frame keeps the port condition. -/
theorem step1_ports (w : GraphInst) (b : Fin w.n) (N Δ : ℕ) (v : NView) (m : Mem) (fr : Fr)
    (φ : ℕ → Fin w.n) (hT : TreeD w b m.map φ) (hE : (fr :: m.stk).any isE = true → ExOK w b φ m)
    (H : VPInv { m with stk := fr :: m.stk }) (W : WInv { m with stk := fr :: m.stk })
    (hP : PortsOK w b m.map) :
    PortsOK w b (TokensLivelockMapTail.resMem (step1 N Δ v m fr)).map := by
  rcases TokensLivelockMapTail.step1_map_cases N Δ v m fr with
    h | ⟨rfl, h0⟩ | ⟨rfl, -, hmap⟩ | ⟨rfl, -, hmap⟩ | ⟨rfl, hmap⟩
  · rw [h]; exact hP
  · rw [ini0_map N Δ v m h0]; exact portsOK_root w b _ _
  · rw [hmap]
    obtain ⟨hu, hl1, hnb, hl2, hdv⟩ := hE (by simp [isE])
    have hsh : (nodeAt m.map m.ex.u).ports.length = (nodeAt m.map m.ex.u).deg :=
      nodeAt_shape H.shape m.ex.u
    exact portsOK_of (treeD_addNode hT m.ex.u m.ex.l1 m.ex.l2 m.ex.dv _ _ hu hl1 hnb hl2 hdv)
      (pc_addNode hT (hP φ hT) m.ex.u m.ex.l1 m.ex.l2 m.ex.dv hu hl1 hl2 hdv hsh)
  · rw [hmap]
    intro ψ hψ
    have t1 : portTag m.map m.ex.u m.ex.l1 = 0 :=
      (H.anchor ⟨.exAfter, List.mem_cons_self, rfl⟩).2.2
    have t2 : portTag m.map m.ex.w m.ex.l2 = 0 := W.2 .exAfter List.mem_cons_self rfl
    exact pc_addQuasi (hP ψ (treeD_addQuasi_back hψ)) t1 t2
  · rw [hmap]; exact portsOK_reset w b _

/-- A terminating frame returns the memory it was run on. -/
theorem step1_fin (N Δ : ℕ) (v : NView) (m : Mem) (fr : Fr) (g : GMap) (m' : Mem)
    (h : step1 N Δ v m fr = .fin g m') : m' = m := by
  cases fr
  case scan x here prog =>
    cases here <;> cases prog <;> simp only [step1] at h <;> (repeat' split at h) <;> simp_all
  all_goals
    simp only [step1] at h
    (repeat' split at h) <;> simp_all

open TokensProtocolVerifyPutInv in
/-- The memory invariant: stack, candidate ports, safe edges. -/
def MQ (w : GraphInst) (b : Fin w.n) (m : Mem) : Prop := VPInv m ∧ WInv m ∧ PortsOK w b m.map

theorem mq_congr {w : GraphInst} {b : Fin w.n} {m m' : Mem} (h : MQ w b m) (hs : m'.stk = m.stk)
    (hmap : m'.map = m.map) (hex : m'.ex = m.ex) : MQ w b m' := by
  obtain ⟨h1, ⟨h2, h3⟩, h4⟩ := h
  refine ⟨TokensProtocolVerifyPutInv.vp_congr h1 hs hmap hex, ⟨?_, ?_⟩, by rw [hmap]; exact h4⟩
  · rw [hs, hex, hmap]; exact h2
  · rw [hs, hex, hmap]; exact h3

theorem resMem_vp {r : Res} (h : TokensProtocolVerifyPutInv.ResInv r) :
    TokensProtocolVerifyPutInv.VPInv (TokensLivelockMapTail.resMem r) := by
  cases r <;> exact h

open TokensProtocolWaitsBWaitTree in
theorem step1_mq (w : GraphInst) (b : Fin w.n) (N Δ : ℕ) (v : NView) (m : Mem) (fr : Fr)
    (φ : ℕ → Fin w.n) (hT : TreeD w b m.map φ) (hE : (fr :: m.stk).any isE = true → ExOK w b φ m)
    (hQ : MQ w b { m with stk := fr :: m.stk }) :
    MQ w b (TokensLivelockMapTail.resMem (step1 N Δ v m fr)) :=
  ⟨resMem_vp (TokensProtocolVerifyPutInv.step1_inv N Δ v m fr hQ.1),
   step1_winv N Δ v m fr hQ.1 hQ.2.1, step1_ports w b N Δ v m fr φ hT hE hQ.1 hQ.2.1 hQ.2.2⟩

open TokensProtocolWaitsBWaitTree in
theorem fr_tree {w : GraphInst} {b : Fin w.n} {z : Fin w.n} {e : Option ℕ}
    {o : Option (Bool × Option ℕ)} {a : GAct} {wf : List (Option ℕ)} {m' : Mem}
    (h : FR w b z e (.act o a wf m')) : ∃ φ, TreeD w b m'.map φ := by
  cases a with
  | wait =>
    simp only [FR] at h
    obtain ⟨φ, h1, -⟩ := h
    exact ⟨φ, h1⟩
  | go p =>
    simp only [FR] at h
    split_ifs at h <;> (obtain ⟨φ, h1, -⟩ := h; exact ⟨φ, h1⟩)

open TokensProtocolWaitsBWaitTree in
/-- Along `exec` the memory invariant is kept, and the result has a placed safe tree. -/
theorem exec_mq (w : GraphInst) (b : Fin w.n) (hb : b ≠ w.h) (N Δ : ℕ) (v : NView)
    (z : Fin w.n) (e : Option ℕ) (hdeg : v.degree = w.G.degree z) (hent : v.entry = e)
    (hz : z ≠ b) : ∀ (f : ℕ) (m : Mem), RI w b z e m →
    TokensProtocolTraceSound.TraceBack w b z m.trace → MQ w b m →
    MQ w b (TokensLivelockMapTail.resMem (exec N Δ v f m)) ∧
      ∃ φ, TreeD w b (TokensLivelockMapTail.resMem (exec N Δ v f m)).map φ
  | 0, m, h, _, hq => by
    simp only [exec, TokensLivelockMapTail.resMem]
    obtain ⟨φ, h1, -⟩ := h
    exact ⟨hq, φ, h1⟩
  | f + 1, m, h, ht, hq => by
    simp only [exec]
    rcases hs : m.stk with _ | ⟨fr, rest⟩
    · simp only [TokensLivelockMapTail.resMem]
      obtain ⟨φ, h1, -⟩ := h
      exact ⟨hq, φ, h1⟩
    · dsimp only
      obtain ⟨φ, h1, h2, h3, h4, h5⟩ := ri_split h hs
      have key := frame_ok w b hb N Δ v z e hdeg hent hz { m with stk := rest } fr ht φ h1 h2 h3
        h4 h5
      have hq' : MQ w b { ({ m with stk := rest } : Mem) with stk := fr :: rest } :=
        mq_congr hq hs.symm rfl rfl
      have hM := step1_mq w b N Δ v { m with stk := rest } fr φ h1 h2 hq'
      have hfin := step1_fin N Δ v { m with stk := rest } fr
      rcases h1' : step1 N Δ v { m with stk := rest } fr with ⟨o, a, wf, m'⟩ | m' | ⟨g, m'⟩
      · rw [h1'] at key hM
        exact ⟨hM, fr_tree key⟩
      · rw [h1'] at key hM
        have htp := TokensProtocolTraceSound.step1_tp N Δ v { m with stk := rest } fr
        rw [h1'] at htp
        exact exec_mq w b hb N Δ v z e hdeg hent hz f m' key (htp.1 ▸ ht) hM
      · rw [h1'] at hM
        have := hfin g m' h1'
        refine ⟨hM, φ, ?_⟩
        simp only [TokensLivelockMapTail.resMem, this]
        exact h1

theorem arrive_fields (u : NView) (m : Mem) :
    (arrive u m).stk = m.stk ∧ (arrive u m).map = m.map ∧ (arrive u m).ex = m.ex := by
  unfold arrive
  split
  · exact ⟨rfl, rfl, rfl⟩
  · split <;> exact ⟨rfl, rfl, rfl⟩

theorem mq_r4auto {w : GraphInst} {b : Fin w.n} (u : NView) {m : Mem} (h : MQ w b m) :
    MQ w b (r4auto u m) := by
  unfold r4auto
  split
  · refine ⟨TokensProtocolVerifyPutInv.r4auto_inv u m h.1 |> fun _ => ?_, ?_, h.2.2⟩
    · exact TokensProtocolVerifyPutInv.r4stk h.1.shape _ (Or.inl rfl)
    · exact winv_noAnchor (by simp [TokensProtocolVerifyPutInv.isAnchor])
  · exact h

open TokensProtocolWaitsBWaitTree in
/-- One reply of the protocol keeps the invariant of the agent's memory. -/
theorem rule_mq (w : GraphInst) (b : Fin w.n) (hb : b ≠ w.h) (s : ℕ) (x : Fin w.n)
    (v : LocalView w.D) (hdeg : v.degree = w.G.degree x) (hx : x ≠ b) (m0 : Mem)
    (hdec : Encodable.decode (α := Mem) s = some m0) (hri : RI w b x (v.entry.map Fin.val) m0)
    (htr : TokensProtocolTraceSound.TraceBack w b x (arrive (forget v) m0).trace)
    (hq : MQ w b m0) (m' : Mem)
    (hm' : Encodable.decode (α := Mem) ((dobrevProtocol w).rule s v).state = some m') :
    MQ w b m' ∧ ∃ φ, TreeD w b m'.map φ := by
  change Encodable.decode (α := Mem) (genRule w.n (delta w) w.D s v).state = some m' at hm'
  unfold genRule TokensProtocolImplementation.guard at hm'
  split at hm'
  · have hm2 : Encodable.decode (α := Mem) (coreRule w.n (delta w) s (forget v)).state =
        some m' := hm'
    rw [coreRule_of_decode _ _ _ _ m0 hdec] at hm2
    have hfd : (forget v).degree = w.G.degree x := by simp [forget, hdeg]
    have hfe : (forget v).entry = v.entry.map Fin.val := rfl
    have ha := ri_r4auto (forget v) (ri_arrive (forget v) hri)
    have htr2 : TokensProtocolTraceSound.TraceBack w b x
        (r4auto (forget v) (arrive (forget v) m0)).trace := by
      rw [(TokensProtocolTraceSound.r4auto_tp _ _).1]; exact htr
    have hq1 : MQ w b (r4auto (forget v) (arrive (forget v) m0)) := by
      obtain ⟨a1, a2, a3⟩ := arrive_fields (forget v) m0
      exact mq_r4auto _ (mq_congr hq a1 a2 a3)
    have hE := exec_mq w b hb w.n (delta w) (forget v) x _ hfd hfe hx 256 _ ha htr2 hq1
    generalize exec w.n (delta w) (forget v) 256 (r4auto (forget v) (arrive (forget v) m0)) = r
      at hm2 hE
    rcases r with ⟨o, a, wf, m''⟩ | m'' | ⟨g, m''⟩
    · cases a with
      | wait =>
        simp only [Encodable.encodek, Option.some.injEq] at hm2
        subst hm2; exact hE
      | go p =>
        dsimp only at hm2
        split at hm2
        · simp only [Encodable.encodek, Option.some.injEq] at hm2
          subst hm2
          obtain ⟨hE1, φ, hφ⟩ := hE
          exact ⟨mq_congr hE1 rfl rfl rfl, φ, hφ⟩
        · simp only [Encodable.encodek, Option.some.injEq] at hm2
          subst hm2; exact hE
    · simp only [Encodable.encodek, Option.some.injEq] at hm2
      subst hm2; exact hE
    · simp only [Encodable.encodek, Option.some.injEq] at hm2
      subst hm2; exact hE
  · simp only [holdReply] at hm'
    rw [hdec] at hm'
    cases hm'
    obtain ⟨φ, h1, -⟩ := hri
    exact ⟨hq, φ, h1⟩

/-! ## Reachable configurations -/

open TokensProtocolWaitsBWaitTree TokensProtocolWaitsHome in
/-- Every memory of every agent (alive, terminated or dead) satisfies the invariant on every
reachable configuration. -/
theorem mq_reachable (w : GraphInst) (b : Fin w.n) (hb : b ≠ w.h)
    {c : Configuration w (delta w + 1)} (h : Reachable b (dobrevProtocol w) c) :
    ∀ j m, Encodable.decode (α := Mem) (c.agents.state j) = some m →
      MQ w b m ∧ ∃ φ, TreeD w b m.map φ := by
  induction h with
  | initial =>
    intro j m hm
    simp only [initial, dobrevProtocol, ofGeneric, Encodable.encodek, Option.some.injEq] at hm
    subst hm
    refine ⟨⟨TokensProtocolVerifyPutInv.vpInv_mem0,
      winv_noAnchor (by simp [mem0, TokensProtocolVerifyPutInv.isAnchor]), portsOK_nil w b⟩,
      fun _ => w.h, ⟨rfl, ?_, ?_⟩, ?_⟩
    · intro x hx; simp [mem0] at hx
    · intro x _ hx; simp [mem0] at hx
    · intro x hx; simp [mem0] at hx
  | @next c d i death hc hs ih =>
    cases hs with
    | delay => exact ih
    | node _ r en _ _ =>
      intro j m hm
      rw [compute_state] at hm
      by_cases hj : j = i
      · subst hj
        rw [Function.update_self] at hm
        have hR : ReplyCtx w b c j := ⟨c, hc, Or.inl ⟨rfl, en⟩⟩
        obtain ⟨hst, -, htb⟩ := ctx_facts w b hb hR
        have hxb := ctx_pos_ne w b hb hR
        have hi := cinv_reachable w b hb hc j
        rw [hst] at hi
        obtain ⟨m0, hdec, hri⟩ := hi
        exact rule_mq w b hb _ _ (localView c j) rfl hxb m0 hdec hri (htb m0 hdec)
          (ih j m0 hdec).1 m hm
      · rw [Function.update_of_ne hj] at hm
        exact ih j m hm
    | arrival _ p tail transit fifo safe r _ _ =>
      intro j m hm
      rw [compute_state] at hm
      by_cases hj : j = i
      · subst hj
        rw [Function.update_self] at hm
        have hR : ReplyCtx w b (delivered c b j p) j :=
          ⟨c, hc, Or.inr ⟨p, tail, transit, fifo, safe, rfl⟩⟩
        obtain ⟨hst, -, htb⟩ := ctx_facts w b hb hR
        have hxb := ctx_pos_ne w b hb hR
        have hi := ctx_cinv w b hb hR j
        rw [hst] at hi
        obtain ⟨m0, hdec, hri⟩ := hi
        have hq0 := (ih j m0 (by rw [← delivered_state c b j p]; exact hdec)).1
        exact rule_mq w b hb _ _ (localView (delivered c b j p) j) rfl hxb m0 hdec hri
          (htb m0 hdec) hq0 m hm
      · rw [Function.update_of_ne hj, delivered_state] at hm
        exact ih j m hm
    | death _ p tail transit _ black =>
      intro j m hm
      change Encodable.decode (α := Mem) ((delivered c b i p).agents.state j) = some m at hm
      rw [delivered_state] at hm
      exact ih j m hm

theorem dobrev_reachable_safe_hom (w : GraphInst) (b : Fin w.n) (hb : b ≠ w.h)
    {c : Configuration w (delta w + 1)} (h : Reachable b (dobrevProtocol w) c) :
    ∀ i m, Encodable.decode (α := Mem) (c.agents.state i) = some m →
      ∃ φ, SafeHom w b m.map φ := by
  intro i m hm
  obtain ⟨⟨hV, -, hP⟩, φ, hT⟩ := mq_reachable w b hb h i m hm
  refine ⟨φ, hT.1.1, fun x hx => ⟨hT.1.2.1 x hx, hT.2 x hx,
    TokensProtocolVerifyPutInv.nodeAt_shape hV.shape x⟩, fun x hx p hp ht => ?_⟩
  obtain ⟨f1, f2, f3, f4⟩ := hP φ hT x hx p.val hp ht
  rw [TokensProtocolWaitsBWaitTree.nbN_val] at f2
  rw [TokensProtocolWaitsBWaitTree.rvN_val] at f3
  exact ⟨f1, f2, f3, f4⟩

end MobilityMatters.Survey.BlackHoleSearch.TokensProtocolMapInvariant
