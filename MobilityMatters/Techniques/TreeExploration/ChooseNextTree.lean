module

public import MobilityMatters.Graphs.AgentsRound
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

@[expose] public section

/-!
# The rotor walk of CHOOSE-NEXT visits every node of a finite tree

The combinatorial core of Diks, Fraigniaud, Kranakis, Pelc (2004), Proposition 2.2
(`papers/Diks2004Tree.pdf`, p. 591).  A **dart** of a port-labelled graph is a node with
one of its (valid) ports.  The rule of *CHOOSE-NEXT* -- after entering a node `u` of
degree `d` by port `i`, leave it by port `(i + 1) mod d` -- is the map `next` on darts:
the dart `(v, p)` is followed by `(u, (rev v p + 1) mod deg u)`, where `u = nbr v p`.

* `next` is injective (`next_injective`), so on a finite graph the orbit of a dart is
  purely periodic (`exists_period`).
* On an acyclic graph every edge is a bridge, so once the orbit crosses `u → y`, it must
  cross `y → u` before it comes back to `u` (`bridge`).
* Hence the ports of `u` that the orbit uses are closed under `+1 mod deg u`
  (`usedN_succ`), so every port of a visited node is used (`usedN_all`), every
  neighbour of a visited node is visited, and on a connected graph every node is
  visited (`orbit_visits`).
-/

namespace MobilityMatters.Survey.Exploration.ChooseNextTree

open MobilityMatters.Graphs.AgentsRound

variable {V : Type*} {D : ℕ}

/-- The two ends of an edge are each other's reverse. -/
theorem rev_rev (G : PortGraph V D) {v : V} {p : Fin D} (hp : p.val < G.degree v) :
    G.rev (G.nbr v p) (G.rev v p) = p := by
  by_contra hne
  have h1 := G.rev_valid v p hp
  have h2 := G.rev_valid (G.nbr v p) (G.rev v p) h1
  rw [G.rev_spec v p hp] at h2
  have h3 := G.rev_spec (G.nbr v p) (G.rev v p) h1
  rw [G.rev_spec v p hp] at h3
  exact G.nbr_inj v _ _ h2 hp hne h3

/-- A **dart**: a node and one of its valid ports. -/
def Dart (G : PortGraph V D) := {x : V × Fin D // x.2.val < G.degree x.1}

instance [Finite V] (G : PortGraph V D) : Finite (Dart G) := by
  unfold Dart; infer_instance

/-- The neighbour of `d`'s node through `d`'s port has a positive degree: its port `G.rev d.1.1 d.1.2` is valid (`rev_valid`), so at least one port exists. -/
theorem deg_nbr_pos (G : PortGraph V D) (d : Dart G) : 0 < G.degree (G.nbr d.1.1 d.1.2) :=
  Nat.lt_of_le_of_lt (Nat.zero_le _) (G.rev_valid d.1.1 d.1.2 d.2)

/-- The **CHOOSE-NEXT** successor of a dart. -/
def next (G : PortGraph V D) (d : Dart G) : Dart G :=
  ⟨(G.nbr d.1.1 d.1.2,
    ⟨((G.rev d.1.1 d.1.2).val + 1) % G.degree (G.nbr d.1.1 d.1.2),
      Nat.lt_of_lt_of_le (Nat.mod_lt _ (deg_nbr_pos G d)) (G.degree_le _)⟩),
    Nat.mod_lt _ (deg_nbr_pos G d)⟩

/-- The node of the CHOOSE-NEXT successor of `d` is the neighbour reached through `d`'s port: the dart's tail is `G.nbr d.1.1 d.1.2`. -/
theorem next_tail (G : PortGraph V D) (d : Dart G) : (next G d).1.1 = G.nbr d.1.1 d.1.2 := rfl

/-- The port value of the CHOOSE-NEXT successor of `d`: after entering the neighbour through `d`'s port, the agent leaves by the port just after the reverse port, taken modulo the neighbour's degree. -/
theorem next_port_val (G : PortGraph V D) (d : Dart G) :
    (next G d).1.2.val = ((G.rev d.1.1 d.1.2).val + 1) % G.degree (G.nbr d.1.1 d.1.2) := rfl

/-- The CHOOSE-NEXT successor `next G` is injective: if two darts have the same successor, they are the same dart. There are no hypotheses on `G` beyond those in the port-graph structure. From equality of the successors, their tails give equality of the neighbours reached, and their ports give congruence modulo the neighbour's degree of the two reverse ports; since both reverse ports are valid, hence bounded by that degree, they are equal. The port-graph laws `rev_spec` and `rev_rev` then recover the original nodes and ports. -/
theorem next_injective (G : PortGraph V D) : Function.Injective (next G) := by
  intro d d' h
  have h1 : G.nbr d.1.1 d.1.2 = G.nbr d'.1.1 d'.1.2 := congrArg (fun x => x.1.1) h
  have h2 := congrArg (fun x : Dart G => x.1.2.val) h
  simp only [next_port_val] at h2
  rw [h1] at h2
  set u := G.nbr d'.1.1 d'.1.2
  have hr : (G.rev d.1.1 d.1.2).val < G.degree u := by
    rw [← h1]; exact G.rev_valid _ _ d.2
  have hr' : (G.rev d'.1.1 d'.1.2).val < G.degree u := G.rev_valid _ _ d'.2
  have hmod : (G.rev d.1.1 d.1.2).val ≡ (G.rev d'.1.1 d'.1.2).val [MOD G.degree u] :=
    Nat.ModEq.add_right_cancel' 1 h2
  have he : G.rev d.1.1 d.1.2 = G.rev d'.1.1 d'.1.2 := by
    apply Fin.ext
    unfold Nat.ModEq at hmod
    rwa [Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt hr'] at hmod
  have hv : d.1.1 = d'.1.1 := by
    have a := G.rev_spec _ _ d.2
    have b := G.rev_spec _ _ d'.2
    rw [h1, he] at a
    exact a.symm.trans b
  have hp : d.1.2 = d'.1.2 := by
    have a := rev_rev G d.2
    have b := rev_rev G d'.2
    rw [h1, he] at a
    exact a.symm.trans b
  exact Subtype.ext (Prod.ext hv hp)

/-- The orbit of a dart is purely periodic. -/
theorem exists_period [Finite V] (G : PortGraph V D) (d0 : Dart G) :
    ∃ N, 0 < N ∧ (next G)^[N] d0 = d0 := by
  obtain ⟨a, b, hab, he⟩ := Finite.exists_ne_map_eq_of_infinite (fun j : ℕ => (next G)^[j] d0)
  have hinj := next_injective G
  rcases Nat.lt_or_gt_of_ne hab with h | h
  · refine ⟨b - a, by omega, ?_⟩
    have : b = a + (b - a) := by omega
    rw [this, Function.iterate_add_apply] at he
    exact (hinj.iterate a he).symm
  · refine ⟨a - b, by omega, ?_⟩
    have : a = b + (a - b) := by omega
    rw [this, Function.iterate_add_apply] at he
    exact hinj.iterate b he

section tree

variable [Finite V] (G : PortGraph V D) (H : SimpleGraph V)
  (compat : ∀ v w, H.Adj v w ↔ ∃ p : Fin D, p.val < G.degree v ∧ G.nbr v p = w)

/-- The orbit of `d0`. -/
abbrev orb (d0 : Dart G) (j : ℕ) : Dart G := (next G)^[j] d0

omit [Finite V] in
include compat in
/-- A dart's node is adjacent in `H` to the neighbour reached through the dart's port. The hypothesis `compat` identifies adjacency in `H` with the existence of a valid port in `G` leading to the neighbour; the dart's own port `d.1.2` and its validity `d.2` supply the witness in the reverse direction of `compat`. -/
theorem adj_dart (d : Dart G) : H.Adj d.1.1 (G.nbr d.1.1 d.1.2) :=
  (compat _ _).2 ⟨d.1.2, d.2, rfl⟩

omit [Finite V] in
/-- One more step along the orbit is the CHOOSE-NEXT successor of the current dart: `orb G d0 (j + 1) = next G (orb G d0 j)`. This is the defining unfolding of `orb` as the iterate `(next G)^[j] d0`, with no extra hypotheses. -/
theorem orb_succ (d0 : Dart G) (j : ℕ) : orb G d0 (j + 1) = next G (orb G d0 j) :=
  Function.iterate_succ_apply' _ _ _

include compat in
/-- **Crossing a bridge.**  On an acyclic graph, if the orbit leaves `u` by the port `q`
towards `y`, it also leaves `y` by the port towards `u`. -/
theorem bridge (hacyc : H.IsAcyclic) (d0 : Dart G) (j : ℕ) :
    ∃ k, (orb G d0 k).1 =
      (G.nbr (orb G d0 j).1.1 (orb G d0 j).1.2, G.rev (orb G d0 j).1.1 (orb G d0 j).1.2) := by
  classical
  obtain ⟨N, hN, hper⟩ := exists_period G d0
  set u := (orb G d0 j).1.1 with hu
  set q := (orb G d0 j).1.2 with hq
  set y := G.nbr u q with hy
  have hadj : H.Adj u y := adj_dart G H compat (orb G d0 j)
  have huy : u ≠ y := hadj.ne
  have hex : ∃ i, j < i ∧ (orb G d0 i).1.1 = u := by
    refine ⟨j + N, by omega, ?_⟩
    simp only [orb]
    rw [Function.iterate_add_apply, hper]
  let m := Nat.find hex
  have hm : j < m ∧ (orb G d0 m).1.1 = u := Nat.find_spec hex
  have hmin : ∀ i, j < i → i < m → (orb G d0 i).1.1 ≠ u := fun i hi him h =>
    Nat.find_min hex him ⟨hi, h⟩
  have hj1 : (orb G d0 (j + 1)).1.1 = y := by rw [orb_succ]; rfl
  have hm2 : j + 1 < m := by
    rcases Nat.lt_or_ge (j + 1) m with h | h
    · exact h
    · exfalso
      have : m = j + 1 := by omega
      rw [this, hj1] at hm
      exact huy hm.2.symm
  by_contra hno
  push Not at hno
  let G' := H.deleteEdges {s(u, y)}
  have hreach : ∀ i, j + 1 ≤ i → i < m → G'.Reachable y (orb G d0 i).1.1 := by
    intro i hi
    induction i, hi using Nat.le_induction with
    | base => intro _; rw [hj1]
    | succ i hi ih =>
      intro him
      refine (ih (by omega)).trans (SimpleGraph.Adj.reachable ?_)
      rw [orb_succ, next_tail]
      rw [SimpleGraph.deleteEdges_adj]
      refine ⟨adj_dart G H compat _, ?_⟩
      intro hmem
      rw [Set.mem_singleton_iff, Sym2.eq_iff] at hmem
      have ha : (orb G d0 i).1.1 ≠ u := hmin i (by omega) (by omega)
      have hb : (orb G d0 (i + 1)).1.1 ≠ u := hmin (i + 1) (by omega) him
      rw [orb_succ, next_tail] at hb
      rcases hmem with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact ha h1
      · exact hb h2
  have hlast := hreach (m - 1) (by omega) (by omega)
  have hhead : G.nbr (orb G d0 (m - 1)).1.1 (orb G d0 (m - 1)).1.2 = u := by
    have : m = (m - 1) + 1 := by omega
    have h2 := hm.2
    rw [this, orb_succ, next_tail] at h2
    exact h2
  set x := (orb G d0 (m - 1)).1.1 with hx
  by_cases hxy : x = y
  · -- the step into `u` comes from `y`, so it is the dart `(y, rev u q)`
    apply hno (m - 1)
    have hvalid : (G.rev u q).val < G.degree y := G.rev_valid u q (orb G d0 j).2
    have hspec : G.nbr y (G.rev u q) = u := G.rev_spec u q (orb G d0 j).2
    have hport : (orb G d0 (m - 1)).1.2 = G.rev u q := by
      by_contra hne
      have hv := (orb G d0 (m - 1)).2
      rw [← hx, hxy] at hv
      have hh := hhead
      rw [hxy] at hh
      exact G.nbr_inj y _ _ hv hvalid hne (hh.trans hspec.symm)
    exact Prod.ext hxy hport
  · have hadj' : G'.Adj x u := by
      rw [SimpleGraph.deleteEdges_adj]
      refine ⟨?_, ?_⟩
      · have := adj_dart G H compat (orb G d0 (m - 1))
        rw [hhead] at this
        exact this
      · intro hmem
        rw [Set.mem_singleton_iff, Sym2.eq_iff] at hmem
        rcases hmem with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact huy h2
        · exact hxy h1
    have hr : G'.Reachable u y := (hlast.trans hadj'.reachable).symm
    exact (SimpleGraph.isAcyclic_iff_forall_adj_isBridge.1 hacyc hadj) hr

/-- The orbit leaves `u` by a port of value `m`. -/
def UsedN (d0 : Dart G) (u : V) (m : ℕ) : Prop :=
  ∃ k, (orb G d0 k).1.1 = u ∧ (orb G d0 k).1.2.val = m

include compat in
/-- If the orbit uses port value `m` at `u` (that is, `UsedN G d0 u m`), and `H` is acyclic, then it also uses the next port value `(m + 1) % G.degree u` at `u`. The bridge lemma `bridge` says the orbit, having left `u` towards a neighbour, returns to `u` from that neighbour by the reverse port; the following CHOOSE-NEXT step then leaves `u` by the port just after that reverse port, which is `(m + 1) % G.degree u`. -/
theorem usedN_succ (hacyc : H.IsAcyclic) (d0 : Dart G) (u : V) (m : ℕ)
    (h : UsedN G d0 u m) : UsedN G d0 u ((m + 1) % G.degree u) := by
  obtain ⟨k, hku, hkm⟩ := h
  obtain ⟨k', hk'⟩ := bridge G H compat hacyc d0 k
  have ha : (orb G d0 k').1.1 = G.nbr (orb G d0 k).1.1 (orb G d0 k).1.2 := congrArg Prod.fst hk'
  have hb : (orb G d0 k').1.2 = G.rev (orb G d0 k).1.1 (orb G d0 k).1.2 := congrArg Prod.snd hk'
  refine ⟨k' + 1, ?_, ?_⟩
  · rw [orb_succ, next_tail, ha, hb, G.rev_spec _ _ (orb G d0 k).2, hku]
  · rw [orb_succ, next_port_val, ha, hb, rev_rev G (orb G d0 k).2,
      G.rev_spec _ _ (orb G d0 k).2, hku, hkm]

omit [Finite V] in
/-- A port value `m` used by the orbit at `u` (`UsedN G d0 u m`) is a valid port of `u`, so `m < G.degree u`. No acyclicity or compatibility hypothesis is needed: the witness gives some orbit dart at `u` with port value `m`, and the dart's validity bound is exactly this inequality. -/
theorem usedN_lt (d0 : Dart G) (u : V) (m : ℕ) (h : UsedN G d0 u m) : m < G.degree u := by
  obtain ⟨k, hku, hkm⟩ := h
  have := (orb G d0 k).2
  rw [hku, hkm] at this
  exact this

include compat in
/-- If the orbit uses some port value `m` at `u` and `H` is acyclic, then it uses every valid port value `p < G.degree u` at `u`. Iterating `usedN_succ` reaches every residue `(m + r) % G.degree u`, and choosing `r = p + G.degree u - m` gives `p`, using `usedN_lt` for the bound on the starting value `m`. -/
theorem usedN_all (hacyc : H.IsAcyclic) (d0 : Dart G) (u : V) (m : ℕ)
    (h : UsedN G d0 u m) : ∀ p, p < G.degree u → UsedN G d0 u p := by
  have hm := usedN_lt G d0 u m h
  have key : ∀ r, UsedN G d0 u ((m + r) % G.degree u) := by
    intro r
    induction r with
    | zero => rw [Nat.add_zero, Nat.mod_eq_of_lt hm]; exact h
    | succ r ih =>
      have := usedN_succ G H compat hacyc d0 u _ ih
      rwa [Nat.mod_add_mod, Nat.add_assoc] at this
  intro p hp
  have := key (p + G.degree u - m)
  have he : m + (p + G.degree u - m) = p + G.degree u := by omega
  rwa [he, Nat.add_mod_right, Nat.mod_eq_of_lt hp] at this

include compat in
/-- **The orbit of every dart visits every node of a finite tree.** -/
theorem orbit_visits (htree : H.IsTree) (d0 : Dart G) (v : V) :
    ∃ k, (orb G d0 k).1.1 = v := by
  let Vis : V → Prop := fun x => ∃ k, (orb G d0 k).1.1 = x
  have hstep : ∀ a b, H.Adj a b → Vis a → Vis b := by
    rintro a b hab ⟨k, hk⟩
    obtain ⟨p, hp, hpb⟩ := (compat a b).1 hab
    have hu : UsedN G d0 a (orb G d0 k).1.2.val := ⟨k, hk, rfl⟩
    obtain ⟨k', hk'a, hk'p⟩ :=
      usedN_all G H compat htree.isAcyclic d0 a _ hu p.val hp
    refine ⟨k' + 1, ?_⟩
    rw [orb_succ, next_tail, hk'a, Fin.ext hk'p, hpb]
  have hwalk : ∀ a b (w : H.Walk a b), Vis a → Vis b := by
    intro a b w
    induction w with
    | nil => exact id
    | cons h _ ih => exact fun ha => ih (hstep _ _ h ha)
  obtain ⟨w⟩ := htree.connected.preconnected d0.1.1 v
  exact hwalk _ _ w ⟨0, rfl⟩

end tree

end MobilityMatters.Survey.Exploration.ChooseNextTree
