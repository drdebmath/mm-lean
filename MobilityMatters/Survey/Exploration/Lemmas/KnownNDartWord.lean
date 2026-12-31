module

public import MobilityMatters.Assemble.GraphAgents.Core
public import MobilityMatters.Techniques.ExplorationSequences.DartUXS

@[expose] public section

/-!
# A polynomial dart word for graphs within an announced bound

Hub task 595 (subtask of #440, family `exploration`, variant `known_n`).

One fixed word `dartWord N = DartUXS.uxs N` of length `12 (N + 1) ^ 10` works for every
graph-agent instance with at most `N` nodes, whatever its degree bound `w.D` (an overestimate of
the degrees included). The graph is read as a `CFGraph` (`asCFGraph`), whose ports are proper
(`asCFGraph_portsOk`: double reversal from `rev_spec` and `nbr_inj`, no loop since `w.H` is a
simple graph and `w.compat`). It is padded to `Fin N` with isolated dummy nodes (`pad`, still
proper, `pad_portsOk`; the padded graph is not assumed connected) and dart walks commute with the
embedding of the actual nodes (`dartWalk_emb`). A walk of `w.H` gives reachability of real darts
in the padded graph (`walk_stepReach`), so the universal word of `DartUXS.exists_word N` hits the
target dart. Equal start and target use the prefix `0`; otherwise both ends have positive degree.

| Source | Lean name | Status |
|---|---|---|
| [Das2025Collisionfree] §2.3, p. 29, via the finite dart-word theorem (`DartUXS.exists_word`) | `dartWord_length` | PROVED |
| [Das2025Collisionfree] §2.3, p. 29: every node of every connected graph with at most `N` nodes is visited by a prefix | `dartWord_covers` | PROVED |

The word is nonuniform (chosen by `Classical.choose`); it is not Reingold's uniform log-space
construction ([Reingold2008Undirected] §5, Corollary 5.5, p. 18), which is stronger. Epoch and
memory bounds are left to the parent task #440.
-/

namespace MobilityMatters.Survey.Exploration.KnownNDartWord

open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Assemble.CollisionFree
open MobilityMatters.Survey.CollisionFreeExploration

/-- Read the graph-agent ports as natural-number ports for dart walks. -/
def asCFGraph (w : GraphAgentInstance) : CFGraph where
  n := w.n
  deg := w.G.degree
  nbr v p := if h : p < w.D then w.G.nbr v ⟨p, h⟩ else v
  back v p := if h : p < w.D then (w.G.rev v ⟨p, h⟩).val else 0

/-- The fixed word for the announced bound, including when the graph is smaller. -/
noncomputable def dartWord (N : ℕ) : List (Option ℕ) := DartUXS.uxs N

/-- The fixed word `dartWord N` has length `12 * (N + 1) ^ 10`, for every `N`. It unfolds the definition `DartUXS.uxs` (a map over `List.ofFn` of the two blocks `blockB` and `blockR`) and closes the arithmetic with `ring`. -/
theorem dartWord_length (N : ℕ) : (dartWord N).length = 12 * (N + 1) ^ 10 := by
  simp only [dartWord, DartUXS.uxs, List.length_map, List.length_ofFn, DartUXS.blockB,
    DartUXS.blockR]
  ring

/-- A valid port of the graph-agent instance is below `w.D`. -/
theorem port_lt_D (w : GraphAgentInstance) (v : Fin w.n) (p : ℕ) (hp : p < w.G.degree v) :
    p < w.D := lt_of_lt_of_le hp (w.G.degree_le v)

/-- For a port `p` below the degree bound `w.D`, the neighbour of `v` through port `p` in `asCFGraph w` is the neighbour `w.G.nbr v ⟨p, hp⟩` of the graph-agent instance. Both sides agree because `asCFGraph` takes the `dite` branch `p < w.D`. -/
theorem asCFGraph_nbr (w : GraphAgentInstance) (v : Fin w.n) (p : ℕ) (hp : p < w.D) :
    (asCFGraph w).nbr v p = w.G.nbr v ⟨p, hp⟩ := by
  simp only [asCFGraph, hp, ↓reduceDIte]

/-- For a port `p` below the degree bound `w.D`, the back port of `v` through `p` in `asCFGraph w` is the value of the reverse port `w.G.rev v ⟨p, hp⟩`. As for `asCFGraph_nbr`, this holds by unfolding the `dite` branch `p < w.D`. -/
theorem asCFGraph_back (w : GraphAgentInstance) (v : Fin w.n) (p : ℕ) (hp : p < w.D) :
    (asCFGraph w).back v p = (w.G.rev v ⟨p, hp⟩).val := by
  simp only [asCFGraph, hp, ↓reduceDIte]

/-- The graph-agent ports are proper: double reversal from `rev_spec` and `nbr_inj`, no loop
from the simple graph `w.H` through `w.compat`. -/
theorem asCFGraph_portsOk (w : GraphAgentInstance) : (asCFGraph w).PortsOk := by
  refine ⟨?_, ?_, ?_⟩
  · intro v p hp
    have hp' : p < w.G.degree v := hp
    have hD := port_lt_D w v p hp'
    rw [asCFGraph_nbr w v p hD, asCFGraph_back w v p hD]
    set u := w.G.nbr v ⟨p, hD⟩
    set q := w.G.rev v ⟨p, hD⟩
    have hq : q.val < w.G.degree u := w.G.rev_valid v ⟨p, hD⟩ hp'
    have hqD : q.val < w.D := q.isLt
    have hfq : (⟨q.val, hqD⟩ : Fin w.D) = q := rfl
    have hback : w.G.nbr u q = v := w.G.rev_spec v ⟨p, hD⟩ hp'
    refine ⟨hq, ?_, ?_⟩
    · rw [asCFGraph_nbr w u q.val hqD, hfq, hback]
    · rw [asCFGraph_back w u q.val hqD, hfq]
      have hr : (w.G.rev u q).val < w.G.degree v := by
        have := w.G.rev_valid u q hq; rwa [hback] at this
      have hs : w.G.nbr v (w.G.rev u q) = u := by
        have := w.G.rev_spec u q hq; rwa [hback] at this
      by_contra hne
      have hne' : w.G.rev u q ≠ ⟨p, hD⟩ := fun h => hne (by rw [h])
      exact w.G.nbr_inj v _ _ hr hp' hne' hs
  · intro v p hp heq
    have hp' : p < w.G.degree v := hp
    have hD := port_lt_D w v p hp'
    rw [asCFGraph_nbr w v p hD] at heq
    have hadj : w.H.Adj v v := (w.compat v v).2 ⟨⟨p, hD⟩, hp', heq⟩
    exact w.H.irrefl hadj
  · intro v p q hp hq heq
    have hp' : p < w.G.degree v := hp
    have hq' : q < w.G.degree v := hq
    have hpD := port_lt_D w v p hp'
    have hqD := port_lt_D w v q hq'
    rw [asCFGraph_nbr w v p hpD, asCFGraph_nbr w v q hqD] at heq
    by_contra hne
    exact w.G.nbr_inj v ⟨p, hpD⟩ ⟨q, hqD⟩ hp' hq' (fun h => hne (congrArg Fin.val h)) heq

/-- Pad a port graph to `N` nodes with isolated dummy nodes. -/
def pad (g : CFGraph) (N : ℕ) : CFGraph where
  n := N
  deg u := if h : u.val < g.n then g.deg ⟨u.val, h⟩ else 0
  nbr u p := if h : u.val < g.n then
      if h' : (g.nbr ⟨u.val, h⟩ p).val < N then ⟨_, h'⟩ else u
    else u
  back u p := if h : u.val < g.n then g.back ⟨u.val, h⟩ p else 0

/-- The embedding of the actual nodes into the padded graph. -/
def emb (g : CFGraph) {N : ℕ} (hN : g.n ≤ N) (v : Fin g.n) : Fin (pad g N).n :=
  Fin.castLE hN v

/-- The embedding `emb g hN` keeps the node number: the value of `emb g hN v` in the padded graph equals `v.val`. It holds by `rfl`, since `emb` is `Fin.castLE`. -/
theorem emb_val (g : CFGraph) {N : ℕ} (hN : g.n ≤ N) (v : Fin g.n) :
    (emb g hN v).val = v.val := rfl

/-- The embedding `emb g hN` of the actual nodes into the padded graph `pad g N` is injective (the hypothesis `hN : g.n ≤ N` is the only one). Two images with equal values come from nodes with equal values, by `emb_val`. -/
theorem emb_inj (g : CFGraph) {N : ℕ} (hN : g.n ≤ N) :
    Function.Injective (emb g hN) := fun a b h => Fin.ext (by
  have := congrArg Fin.val h; simpa [emb_val] using this)

/-- The degree is preserved by padding: at the embedded node `emb g hN v`, the padded graph `pad g N` has the same degree as `g` has at `v`. The hypothesis `hN : g.n ≤ N` puts `v` among the actual nodes, so `pad` takes its degree from `g` rather than assigning degree `0` to a dummy node. -/
theorem pad_deg (g : CFGraph) {N : ℕ} (hN : g.n ≤ N) (v : Fin g.n) :
    (pad g N).deg (emb g hN v) = g.deg v := by
  simp only [pad, emb_val, v.isLt, ↓reduceDIte]

/-- Neighbourhood commutes with the embedding: for every port `p`, the neighbour of `emb g hN v` through `p` in `pad g N` is the embedding of the neighbour of `v` through `p` in `g`. The hypothesis `hN : g.n ≤ N` ensures the target node is below `N`, so `pad` embeds it instead of returning the source node. -/
theorem pad_nbr (g : CFGraph) {N : ℕ} (hN : g.n ≤ N) (v : Fin g.n) (p : ℕ) :
    (pad g N).nbr (emb g hN v) p = emb g hN (g.nbr v p) := by
  have h' : (g.nbr v p).val < N := lt_of_lt_of_le (g.nbr v p).isLt hN
  simp only [pad, emb_val, v.isLt, ↓reduceDIte, h']
  rfl

/-- The back port is unchanged by padding: the back port of `emb g hN v` through `p` in `pad g N` is the back port of `v` through `p` in `g`. As for `pad_deg`, the hypothesis `hN : g.n ≤ N` puts `v` among the actual nodes, so `pad` reads the back port from `g`. -/
theorem pad_back (g : CFGraph) {N : ℕ} (hN : g.n ≤ N) (v : Fin g.n) (p : ℕ) :
    (pad g N).back (emb g hN v) p = g.back v p := by
  simp only [pad, emb_val, v.isLt, ↓reduceDIte]

/-- A node of the padded graph with a port is an actual node. -/
theorem pad_real (g : CFGraph) {N : ℕ} (hN : g.n ≤ N) (u : Fin (pad g N).n) (p : ℕ)
    (hp : p < (pad g N).deg u) : ∃ v, u = emb g hN v := by
  by_cases h : u.val < g.n
  · exact ⟨⟨u.val, h⟩, Fin.ext rfl⟩
  · simp only [pad, h, ↓reduceDIte] at hp; omega

/-- Padding preserves properness of ports: if `g` has proper ports (`hg : g.PortsOk`) and `hN : g.n ≤ N`, then the padded graph `pad g N` also has proper ports. Ports at dummy nodes have degree `0`, so every port condition reduces, via `pad_real`, `pad_deg`, `pad_nbr` and `pad_back`, to the corresponding condition for `g`. -/
theorem pad_portsOk (g : CFGraph) (hg : g.PortsOk) {N : ℕ} (hN : g.n ≤ N) :
    (pad g N).PortsOk := by
  refine ⟨?_, ?_, ?_⟩
  · intro u p hp
    obtain ⟨v, rfl⟩ := pad_real g hN u p hp
    rw [pad_deg] at hp
    obtain ⟨h1, h2, h3⟩ := hg.1 v p hp
    rw [pad_nbr, pad_back, pad_deg, pad_nbr, pad_back, h2, h3]
    exact ⟨h1, rfl, rfl⟩
  · intro u p hp
    obtain ⟨v, rfl⟩ := pad_real g hN u p hp
    rw [pad_deg] at hp
    rw [pad_nbr]
    exact fun h => hg.2.1 v p hp (emb_inj g hN h)
  · intro u p q hp hq heq
    obtain ⟨v, rfl⟩ := pad_real g hN u p hp
    rw [pad_deg] at hp hq
    rw [pad_nbr, pad_nbr] at heq
    exact hg.2.2 v p q hp hq (emb_inj g hN heq)

/-- One letter commutes with the embedding of the actual nodes. -/
theorem dartStep_emb (g : CFGraph) {N : ℕ} (hN : g.n ≤ N) (c : Option ℕ) (x : Fin g.n × ℕ) :
    DartUXS.dartStep (pad g N) c (emb g hN x.1, x.2) =
      (emb g hN (DartUXS.dartStep g c x).1, (DartUXS.dartStep g c x).2) := by
  cases c with
  | none =>
    by_cases hx : x.2 < g.deg x.1
    · simp only [DartUXS.dartStep, pad_deg, hx, ↓reduceIte, pad_nbr, pad_back]
    · simp only [DartUXS.dartStep, pad_deg, hx, ↓reduceIte]
  | some a =>
    by_cases hx : x.2 < g.deg x.1
    · simp only [DartUXS.dartStep, pad_deg, hx, ↓reduceIte]
    · simp only [DartUXS.dartStep, pad_deg, hx, ↓reduceIte]

/-- Dart walks commute with the embedding of the actual nodes. -/
theorem dartWalk_emb (g : CFGraph) {N : ℕ} (hN : g.n ≤ N) (ws : List (Option ℕ))
    (x : Fin g.n × ℕ) :
    DartUXS.dartWalk (pad g N) ws (emb g hN x.1, x.2) =
      (emb g hN (DartUXS.dartWalk g ws x).1, (DartUXS.dartWalk g ws x).2) := by
  induction ws generalizing x with
  | nil => rfl
  | cons c cs ih =>
    simp only [DartUXS.dartWalk]
    rw [dartStep_emb g hN c x]
    exact ih _

/-- Darts on two ends of an `w.H`-walk reach each other in the padded graph. -/
theorem walk_stepReach (w : GraphAgentInstance) {N : ℕ} (hN : (asCFGraph w).n ≤ N) :
    ∀ (a b : Fin w.n) (_ : w.H.Walk a b) (e : ℕ) (he : e < N) (e' : ℕ) (he' : e' < N),
      e < w.G.degree a → e' < w.G.degree b →
      PolynomialPotential.stepReach (DartUXS.stepV (pad (asCFGraph w) N))
        (emb (asCFGraph w) hN a, ⟨e, he⟩) (emb (asCFGraph w) hN b, ⟨e', he'⟩) := by
  have hg := pad_portsOk (asCFGraph w) (asCFGraph_portsOk w) hN
  intro a b q
  induction q with
  | @nil u =>
    intro e he e' he' hea heb
    have hea' : e < (pad (asCFGraph w) N).deg (emb (asCFGraph w) hN u) := by
      exact lt_of_lt_of_eq hea (pad_deg (asCFGraph w) hN u).symm
    have heb' : e' < (pad (asCFGraph w) N).deg (emb (asCFGraph w) hN u) := by
      exact lt_of_lt_of_eq heb (pad_deg (asCFGraph w) hN u).symm
    have := DartUXS.walk_reach _ hg [] (emb (asCFGraph w) hN u) 0 (emb (asCFGraph w) hN u) 0 rfl e hea' e' heb'
    exact this
  | @cons a x b hadj q ih =>
    intro e he e' he' hea heb
    obtain ⟨p, hp, hpx⟩ := (w.compat a x).1 hadj
    have hpg : p.val < (asCFGraph w).deg a := hp
    have hpD : p.val < w.D := p.isLt
    have hnbr : (asCFGraph w).nbr a p.val = x := by
      rw [asCFGraph_nbr w a p.val hpD]; exact hpx
    have hb := ((asCFGraph_portsOk w).1 a p.val hpg).1
    rw [hnbr] at hb
    have hbN : (asCFGraph w).back a p.val < N :=
      lt_of_lt_of_le (lt_trans hb (DartUXS.deg_lt _ (asCFGraph_portsOk w) x)) hN
    have hea' : e < (pad (asCFGraph w) N).deg (emb (asCFGraph w) hN a) := by
      exact lt_of_lt_of_eq hea (pad_deg (asCFGraph w) hN a).symm
    have hp' : p.val < (pad (asCFGraph w) N).deg (emb (asCFGraph w) hN a) := by
      exact lt_of_lt_of_eq hp (pad_deg (asCFGraph w) hN a).symm
    have hwe : (pad (asCFGraph w) N).walkEnd (emb (asCFGraph w) hN a) 0 [p.val] =
        some (emb (asCFGraph w) hN x, (asCFGraph w).back a p.val) := by
      have e1 := pad_nbr (asCFGraph w) hN a p.val
      have e2 := pad_back (asCFGraph w) hN a p.val
      rw [hnbr] at e1
      simp only [CFGraph.walkEnd, hp', ↓reduceIte]
      rw [e1, e2]
    have hb' : (asCFGraph w).back a p.val <
        (pad (asCFGraph w) N).deg (emb (asCFGraph w) hN x) := by
      exact lt_of_lt_of_eq hb (pad_deg (asCFGraph w) hN x).symm
    have h1 := DartUXS.walk_reach _ hg [p.val] _ 0 _ _ hwe e hea' _ hb'
    exact Relation.ReflTransGen.trans h1 (ih _ hbN e' he' hb heb)

/-- A node with a neighbour has a port. -/
theorem deg_pos_of_adj (w : GraphAgentInstance) (a x : Fin w.n) (h : w.H.Adj a x) :
    0 < w.G.degree a := by
  obtain ⟨p, hp, -⟩ := (w.compat a x).1 h
  omega

/-- A node that can reach a different node has a port: if `h : w.H.Reachable a b` and `hab : a ≠ b`, then `a` has positive degree in `w.G`. The walk from `a` to `b` is nonempty, so its first edge gives a port at `a` by `deg_pos_of_adj`. -/
theorem deg_pos_of_reach (w : GraphAgentInstance) (a b : Fin w.n) (h : w.H.Reachable a b)
    (hab : a ≠ b) : 0 < w.G.degree a := by
  obtain ⟨q⟩ := h
  cases q with
  | nil => exact absurd rfl hab
  | cons hadj _ => exact deg_pos_of_adj w _ _ hadj

/-- The fixed word visits every node of a connected instance within the announced bound: for `hsize : w.n ≤ N` and `hconn : w.H.Connected`, every target `v` is reached from any start `s` by a prefix of `dartWord N`, with prefix length `k` at most `(dartWord N).length`, starting at `(s, 0)` in `asCFGraph w`. The case `v = s` uses the empty prefix; otherwise positive degrees at both ends come from `deg_pos_of_reach`, and the padded graph supplies the reachability used by the universal word. -/
theorem dartWord_covers (N : ℕ) (w : GraphAgentInstance) (hsize : w.n ≤ N)
    (hconn : w.H.Connected) (s v : Fin w.n) :
    ∃ k ≤ (dartWord N).length,
      (DartUXS.dartWalk (asCFGraph w) ((dartWord N).take k) (s, 0)).1 = v := by
  by_cases hsv : v = s
  · subst hsv; exact ⟨0, Nat.zero_le _, rfl⟩
  have hN : (asCFGraph w).n ≤ N := hsize
  have hg' : (pad (asCFGraph w) N).PortsOk := pad_portsOk (asCFGraph w) (asCFGraph_portsOk w) hN
  have hv0 : 0 < w.G.degree v := deg_pos_of_reach w v s (hconn.preconnected v s) hsv
  have hs0 : 0 < w.G.degree s := deg_pos_of_reach w s v (hconn.preconnected s v) (Ne.symm hsv)
  have hN0 : 0 < N := lt_of_lt_of_le v.pos hsize
  obtain ⟨q⟩ := hconn.preconnected v s
  have hr := walk_stepReach w hN v s q 0 hN0 0 hN0 hv0 hs0
  have hw := Classical.choose_spec (DartUXS.exists_word N)
  have hn := hw (DartUXS.stepV (pad (asCFGraph w) N)) (DartUXS.stepV_invol _ hg') _ _ hr
  obtain ⟨o, ho, he⟩ := DartUXS.not_avoids_prefix' (DartUXS.stepV (pad (asCFGraph w) N)) _ _
    (Classical.choose (DartUXS.exists_word N)) _ hn
  refine ⟨o, ?_, ?_⟩
  · simpa [dartWord, DartUXS.uxs] using ho
  · have hs0' : (0 : ℕ) < (pad (asCFGraph w) N).deg (emb (asCFGraph w) hN s) :=
      lt_of_lt_of_eq hs0 (pad_deg (asCFGraph w) hN s).symm
    have hf := DartUXS.dartWalk_fold (pad (asCFGraph w) N) hg'
      ((List.ofFn (Classical.choose (DartUXS.exists_word N))).take o)
      (emb (asCFGraph w) hN s, ⟨0, hN0⟩) hs0'
    have ht : (dartWord N).take o =
        ((List.ofFn (Classical.choose (DartUXS.exists_word N))).take o).map
          (Option.map Fin.val) := by
      simp only [dartWord, DartUXS.uxs, List.map_take]
    rw [ht]
    have hc := dartWalk_emb (asCFGraph w) hN
      (((List.ofFn (Classical.choose (DartUXS.exists_word N))).take o).map
        (Option.map Fin.val)) (s, 0)
    apply emb_inj (asCFGraph w) hN
    have h1 := congrArg Prod.fst hf
    have h2 := congrArg Prod.fst hc
    have h3 := congrArg Prod.fst he
    simp only at h1 h2 h3
    exact h2.symm.trans (h1.trans h3)

end MobilityMatters.Survey.Exploration.KnownNDartWord
