module

public import MobilityMatters.Survey.TreasureHunt.Advice.GraphDfs
public import MobilityMatters.Survey.TreasureHunt.Advice.Scheme

@[expose] public section

/-!
# Port addresses in a rooted tree

Part of the shared coloring proof for hub task #3180.

Each node `v` at depth `> 0` gets a parent `par v` at depth `depth v - 1` and the port `pp v`
of `par v` leading to `v` (the last step of a shortest path, `AdviceGraphFacts.shortest_ports`);
the root keeps itself and port `0`.  The address of `v` at step `i < depth v` is the port of the
ancestor of `v` at depth `i + 1`.  In a tree a node has one neighbour closer to the hunter
(two would give two distinct paths, against `IsAcyclic.path_unique`), so a child's address
extends its parent's, and two nodes with one address coincide (induction on the depth, then
`nbr`).  Each port is below the degree, hence below `Σ deg = 2 e` (`degree_sum`).

| Source | Lean | Status |
|---|---|---|
| [Miller2015Tradeoffs] Thm 4.1 p.14, alternative argument | `Coordinates`, `tree_coordinates` | PROVED |
| one closer neighbour in a tree | `path_into`, `onlyParent` field | PROVED |
-/

namespace MobilityMatters.Survey.TreasureHunt.AdviceTreeCore

open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.TreasureHunt.Models
open MobilityMatters.Survey.TreasureHunt.AdviceWalk

/-- Distance from the hunter. -/
noncomputable def depth (w : GraphAgentInstance) (v : Fin w.n) : ℕ :=
  w.H.dist (AdviceDfs.src w) v

/-- Port numbers along the unique simple route from the hunter. Only coordinates below
the depth are significant. This is proof data and is never passed to the walker. -/
structure Coordinates (w : GraphAgentInstance) where
  port : Fin w.n → ℕ → ℕ
  bound : ∀ v i, i < depth w v → port v i < 2 * instanceEdges w
  unique : ∀ u v, depth w u = depth w v →
    (∀ i < depth w u, port u i = port v i) → u = v
  parent : ∀ v, 0 < depth w v → ∃ u : Fin w.n, ∃ p : Fin w.D,
    p.val < w.G.degree u ∧ w.G.nbr u p = v ∧ depth w v = depth w u + 1
  onlyParent : ∀ u v z, w.H.Adj u v → w.H.Adj z v →
    depth w v = depth w u + 1 → depth w v = depth w z + 1 → u = z
  step : ∀ u (p : Fin w.D), p.val < w.G.degree u →
    depth w (w.G.nbr u p) = depth w u + 1 →
    (∀ i < depth w u, port (w.G.nbr u p) i = port u i) ∧
    port (w.G.nbr u p) (depth w u) = p.val

/-- The address read from a parent map `par` and parent ports `pp`: at step `i < depth v`,
the parent port of the ancestor of `v` at depth `i + 1`. -/
noncomputable def addrOf {w : GraphAgentInstance} (par : Fin w.n → Fin w.n) (pp : Fin w.n → ℕ)
    (v : Fin w.n) (i : ℕ) : ℕ :=
  if i < depth w v then pp (par^[depth w v - 1 - i] v) else 0

/-- A neighbour `u` one step closer to the hunter than `v` is the second node of a path from
`v` to the hunter. -/
theorem path_into {w : GraphAgentInstance} (u v : Fin w.n) (huv : w.H.Adj u v)
    (hu : depth w v = depth w u + 1) (hr : w.H.Reachable (AdviceDfs.src w) u) :
    ∃ P : w.H.Walk v (AdviceDfs.src w), P.IsPath ∧ P.getVert 1 = u := by
  obtain ⟨q, hqp, hq⟩ := hr.exists_path_of_dist
  have hns : v ∉ q.reverse.support := by
    rw [SimpleGraph.Walk.support_reverse, List.mem_reverse]
    intro hm
    have h1 := SimpleGraph.dist_le (q.takeUntil v hm)
    have h2 := q.length_takeUntil_le_length hm
    unfold depth at hu
    omega
  exact ⟨SimpleGraph.Walk.cons huv.symm q.reverse, hqp.reverse.cons hns, by simp⟩

/-- Choose the unique simple route to each vertex. -/
theorem tree_coordinates (w : GraphAgentInstance) (ht : w.H.IsTree) :
    Nonempty (Coordinates w) := by
  have hreach : ∀ v, w.H.Reachable (AdviceDfs.src w) v := fun v =>
    ht.connected.preconnected _ _
  have hex : ∀ v : Fin w.n, ∃ u : Fin w.n, ∃ p : ℕ,
      (0 < depth w v → ∃ hp : p < w.D, p < w.G.degree u ∧ w.G.nbr u ⟨p, hp⟩ = v ∧
        depth w v = depth w u + 1) ∧ (depth w v = 0 → u = v) := by
    intro v
    by_cases hv : 0 < depth w v
    · have hv' : 0 < w.H.dist (AdviceDfs.src w) v := hv
      obtain ⟨path, port, -, hL, hd, hp⟩ :=
        AdviceGraphFacts.shortest_ports w (AdviceDfs.src w) v (hreach v) hv'
      obtain ⟨hp1, hp2⟩ := hp (w.H.dist (AdviceDfs.src w) v - 1) (by omega)
      have hd1 := hd (w.H.dist (AdviceDfs.src w) v - 1) (by omega)
      refine ⟨path (w.H.dist (AdviceDfs.src w) v - 1), (port (w.H.dist (AdviceDfs.src w) v - 1)).val,
        fun _ => ⟨(port _).isLt, hp1, ?_, ?_⟩, fun h => absurd h (by omega)⟩
      · rw [Fin.eta, hp2, Nat.sub_add_cancel hv']
        exact hL
      · show w.H.dist (AdviceDfs.src w) v =
          w.H.dist (AdviceDfs.src w) (path (w.H.dist (AdviceDfs.src w) v - 1)) + 1
        rw [hd1]
        omega
    · exact ⟨v, 0, fun h => absurd h hv, fun _ => rfl⟩
  choose par pp hpar using hex
  have hdpar : ∀ v, depth w (par v) = depth w v - 1 := by
    intro v
    by_cases hv : 0 < depth w v
    · obtain ⟨_, _, _, h⟩ := (hpar v).1 hv
      omega
    · rw [(hpar v).2 (by omega)]
      omega
  have hditer : ∀ k v, depth w (par^[k] v) = depth w v - k := by
    intro k
    induction k with
    | zero => intro v; simp
    | succ k ih =>
      intro v
      rw [Function.iterate_succ_apply', hdpar, ih]
      omega
  have hport_par : ∀ v i, i + 1 < depth w v → addrOf par pp v i = addrOf par pp (par v) i := by
    intro v i hi
    have h1 := hdpar v
    unfold addrOf
    rw [ite_eq_left (show i < depth w v by omega), ite_eq_left (show i < depth w (par v) by omega), h1,
      show depth w v - 1 - i = (depth w v - 1 - 1 - i) + 1 by omega]
    rfl
  have hlast : ∀ x k, depth w x = k + 1 → addrOf par pp x k = pp x := by
    intro x k hx
    unfold addrOf
    rw [ite_eq_left (show k < depth w x by omega), show depth w x - 1 - k = 0 by omega]
    rfl
  have hsum : ∀ x, w.G.degree x ≤ 2 * instanceEdges w := by
    intro x
    rw [← AdviceGraphFacts.degree_sum]
    exact Finset.single_le_sum (f := fun y => w.G.degree y) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ x)
  have onlyP : ∀ u v z, w.H.Adj u v → w.H.Adj z v →
      depth w v = depth w u + 1 → depth w v = depth w z + 1 → u = z := by
    intro u v z huv hzv hu hz
    obtain ⟨P, hP, hP1⟩ := path_into u v huv hu (hreach u)
    obtain ⟨Q, hQ, hQ1⟩ := path_into z v hzv hz (hreach z)
    have hPQ : P = Q := congrArg Subtype.val ((ht.isAcyclic.subsingleton_path _ _).elim ⟨P, hP⟩ ⟨Q, hQ⟩)
    rw [← hP1, ← hQ1, hPQ]
  have huniq : ∀ d u v, depth w u = d → depth w v = d →
      (∀ i < d, addrOf par pp u i = addrOf par pp v i) → u = v := by
    intro d
    induction d with
    | zero =>
      intro u v hu hv _
      have h1 := (hreach u).dist_eq_zero_iff.1 hu
      have h2 := (hreach v).dist_eq_zero_iff.1 hv
      rw [← h1, ← h2]
    | succ d ih =>
      intro u v hu hv hag
      have hpu := hdpar u
      have hpv := hdpar v
      have hparent : par u = par v := ih (par u) (par v) (by omega) (by omega) (fun i hi => by
        rw [← hport_par u i (by omega), ← hport_par v i (by omega)]
        exact hag i (by omega))
      have hpp : pp u = pp v := by
        rw [← hlast u d hu, ← hlast v d hv]
        exact hag d (by omega)
      obtain ⟨hpu', _, hnu, _⟩ := (hpar u).1 (by omega)
      obtain ⟨hpv', _, hnv, _⟩ := (hpar v).1 (by omega)
      have hF : (⟨pp u, hpu'⟩ : Fin w.D) = ⟨pp v, hpv'⟩ := Fin.ext hpp
      calc u = w.G.nbr (par u) ⟨pp u, hpu'⟩ := hnu.symm
        _ = w.G.nbr (par v) ⟨pp v, hpv'⟩ := by rw [hF, hparent]
        _ = v := hnv
  refine ⟨⟨addrOf par pp, ?_, ?_, ?_, onlyP, ?_⟩⟩
  · intro v i hi
    unfold addrOf
    rw [ite_eq_left hi]
    have hd := hditer (depth w v - 1 - i) v
    obtain ⟨_, hlt, _, _⟩ := (hpar (par^[depth w v - 1 - i] v)).1 (by omega)
    exact lt_of_lt_of_le hlt (hsum _)
  · intro u v huv hag
    exact huniq _ u v rfl huv.symm hag
  · intro v hv
    obtain ⟨hp, hlt, hnb, hd⟩ := (hpar v).1 hv
    exact ⟨par v, ⟨pp v, hp⟩, hlt, hnb, hd⟩
  · intro u p hp hd
    have hadj : w.H.Adj u (w.G.nbr u p) := (w.compat _ _).2 ⟨p, hp, rfl⟩
    obtain ⟨hpv, hlt, hnb, hdv⟩ := (hpar (w.G.nbr u p)).1 (by omega)
    have hadj2 : w.H.Adj (par (w.G.nbr u p)) (w.G.nbr u p) := (w.compat _ _).2 ⟨_, hlt, hnb⟩
    have hpu : par (w.G.nbr u p) = u := onlyP _ _ _ hadj2 hadj hdv hd
    have hppv : pp (w.G.nbr u p) = p.val := by
      by_contra hne
      rw [hpu] at hlt hnb
      exact w.G.nbr_inj u ⟨pp _, hpv⟩ p hlt hp (fun h => hne (congrArg Fin.val h)) hnb
    refine ⟨fun i hi => ?_, ?_⟩
    · rw [hport_par _ i (by omega), hpu]
    · rw [hlast _ _ hd]
      exact hppv

end MobilityMatters.Survey.TreasureHunt.AdviceTreeCore
