module

public import MobilityMatters.Survey.CollisionFreeExploration.Flow
public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Algebra.Order.Star.Int
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

@[expose] public section

/-!
# Collision-free exploration of labelled trees: the colour rotation (6 Nov 2026)

The schedule of *Local-Tree-Exploration* ([Czyzowicz2017Collisionfree], Section 4.1): an edge
`{u, v}` gets the colour `σ(u) + σ(v)` (the sum of the labels, a proper edge colouring); in
phase `L` only the edges between labels at most `L` are used, and the rounds run through the
colours `0, 1, …, 2L - 1` cyclically, `L` times (`treeSched L`, `2 L²` rounds): in a round of
colour `c`, an agent crosses the edge of colour `c` at its node if there is one.

**Coverage** (`treeSched_cov`, the role of Lemmas 3.2 and 4.2 of the paper): on a tree, from
every node of label at most `L`, the walk visits every node reachable through labels at most
`L`, within `2 L²` rounds.  The proof here is not the paper's induction on subtrees but a
**dart-return** argument:

* the walk is periodic, with a period `m ≤ 2 L²` that is a multiple of `2 L` (`zw_periodic`:
  the pair (node, colour) of the walk ranges over at most `L · 2L` values, and one round is an
  injective map of these pairs);
* (`zw_return`) if the walk crosses `u → w`, it later crosses `w → u`: the edge `{u, w}` of a
  tree is a bridge, the walk is back on `u` one period later, and the only way back from the
  side of `w` is the edge itself (`bridge_exit`);
* (`zw_reaches`) from `u`, the walk eventually crosses every edge `u → w` of the phase: until
  the colour of `{u, w}` comes, the walk either waits on `u` or makes an excursion through
  another edge `{u, w'}`, from which it comes back in a round of the same colour, one colour
  closer to that of `{u, w}`;
* hence (`zw_cover`) it visits every node reachable from its start.

The time bound `startOf treeSched (jf n + 1) ≤ 32 n²` is `treeSched_time`.
-/

namespace MobilityMatters.Survey.CollisionFreeExploration.TreeCover

open MobilityMatters.Assemble.CollisionFree
open MobilityMatters.Survey.CollisionFreeExploration.Flow

/-! ## The schedule -/

/-- The instruction of the colour `c` with the bound `L`: the label `a` is matched with
`c - a`, both at most `L`. -/
def cinstr (L c : ℕ) : Instr := fun a =>
  if 1 ≤ a ∧ a ≤ L ∧ a < c ∧ c - a ≤ L ∧ c - a ≠ a then c - a else 0

/-- **The schedule of trees**: the colours `0, …, 2L - 1`, `L` times over. -/
def treeSched : Sched := fun L => (List.range (2 * L * L)).map (fun o => cinstr L (o % (2 * L)))

/-- For every bound `L` and colour `c`, `cinstr L c` is an involution (`Invol`): whenever its value on a label `a` is nonzero, applying it again returns `a`. This uses no hypothesis on `g`; it follows from the matching condition in the definition of `cinstr`, where a nonzero value `c - a` is matched back to `a`. -/
theorem cinstr_invol (L c : ℕ) : Invol (cinstr L c) := by
  intro a h
  unfold cinstr at h ⊢
  by_cases h1 : 1 ≤ a ∧ a ≤ L ∧ a < c ∧ c - a ≤ L ∧ c - a ≠ a
  · rw [if_pos h1]
    rw [if_pos (by omega)]
    omega
  · rw [if_neg h1] at h; exact absurd rfl h

/-- `treeSched` is a valid schedule (`SchedOk treeSched`): for every bound `L` and every instruction `f` occurring in `treeSched L`, `f` is an involution. Each such `f` is `cinstr L (o % (2 * L))` for some offset `o`, so this reduces to `cinstr_invol`. -/
theorem treeSched_ok : SchedOk treeSched := by
  intro L f hf
  obtain ⟨o, -, rfl⟩ := List.mem_map.1 hf
  exact cinstr_invol _ _

/-- The forward list `treeSched L` has length `2 * L * L`: it is the image of `List.range (2 * L * L)` under the map sending each offset `o` to `cinstr L (o % (2 * L))`. -/
theorem treeSched_length (L : ℕ) : (treeSched L).length = 2 * L * L := by
  simp [treeSched]

/-! ## The graph under the ports, and trees -/

/-- The simple graph under the port labelling. -/
def graphOf (g : CFGraph) : SimpleGraph (Fin g.n) :=
  SimpleGraph.fromRel fun u v => ∃ p, p < g.deg u ∧ g.nbr u p = v

/-- Assuming `hg : g.PortsOk`, adjacency in `graphOf g` is exactly adjacency by a port of `g`: `(graphOf g).Adj u v` holds if and only if there is a port `p` with `p < g.deg u` and `g.nbr u p = v`. The forward direction also uses `hg` to turn a port from `v` back to `u` into a port from `u` to `v`. -/
theorem graphOf_adj (g : CFGraph) (hg : g.PortsOk) (u v : Fin g.n) :
    (graphOf g).Adj u v ↔ ∃ p, p < g.deg u ∧ g.nbr u p = v := by
  rw [graphOf, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨-, h | ⟨p, hp, rfl⟩⟩
    · exact h
    · exact ⟨g.back v p, (hg.1 v p hp).1, (hg.1 v p hp).2.1⟩
  · rintro ⟨p, hp, rfl⟩
    exact ⟨fun h => hg.2.1 u p hp h.symm, Or.inl ⟨p, hp, rfl⟩⟩

/-- Assuming `hg : g.PortsOk`, a successful walk in `g` gives reachability in `graphOf g`: if `g.walkEnd x i ws = some (u, j)`, then `u` is reachable from `x` in `graphOf g`. The starting index `i` and the ending index `j` do not affect reachability; each port step in `ws` contributes one `graphOf_adj` adjacency. -/
theorem graphOf_reach (g : CFGraph) (hg : g.PortsOk) :
    ∀ (ws : List ℕ) (x : Fin g.n) (i : ℕ) (u : Fin g.n) (j : ℕ),
      g.walkEnd x i ws = some (u, j) → (graphOf g).Reachable x u
  | [], x, i, u, j, he => by
    simp [CFGraph.walkEnd] at he
    rw [he.1]
  | p :: ps, x, i, u, j, he => by
    simp only [CFGraph.walkEnd] at he
    split_ifs at he with hp
    exact ((graphOf_adj g hg _ _).2 ⟨p, hp, rfl⟩).reachable.trans
      (graphOf_reach g hg ps _ _ u j he)

/-- If `hg : g.PortsOk`, `hc : g.Connected`, and `hn : 0 < g.n`, then `graphOf g` is connected. Connectivity is obtained from `hc` by turning each port walk witnessing connectivity of `g` into `graphOf` reachability with `graphOf_reach`; `hn` supplies the required nonempty witness `⟨0, hn⟩`. -/
theorem graphOf_connected (g : CFGraph) (hg : g.PortsOk) (hc : g.Connected) (hn : 0 < g.n) :
    (graphOf g).Connected := by
  rw [SimpleGraph.connected_iff]
  refine ⟨fun u v => ?_, ⟨⟨0, hn⟩⟩⟩
  obtain ⟨ws, hws⟩ := hc u v
  unfold CFGraph.endNode at hws
  cases h : g.walkEnd u 0 ws with
  | none => rw [h] at hws; simp at hws
  | some x =>
    rw [h] at hws
    simp only [Option.map_some, Option.some.injEq] at hws
    rw [← hws]
    exact graphOf_reach g hg ws u 0 x.1 x.2 (by rw [h])

/-- **A well-formed tree instance is a tree**: every edge is a bridge. -/
theorem graphOf_isAcyclic (g : CFGraph) (hg : g.PortsOk) (hc : g.Connected)
    (ht : ∑ v, g.deg v + 2 = 2 * g.n) : (graphOf g).IsAcyclic := by
  classical
  have hn : 0 < g.n := by omega
  have hdeg : ∀ v, (graphOf g).degree v = g.deg v := by
    intro v
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have : (graphOf g).neighborFinset v = (Finset.range (g.deg v)).image (g.nbr v) := by
      ext u
      simp only [SimpleGraph.mem_neighborFinset, graphOf_adj g hg, Finset.mem_image,
        Finset.mem_range]
    rw [this, Finset.card_image_of_injOn]
    · simp
    · intro p hp q hq h
      exact hg.2.2 v p q (by simpa using hp) (by simpa using hq) h
  have hsum := (graphOf g).sum_degrees_eq_twice_card_edges
  simp only [hdeg] at hsum
  have hcard : Nat.card (graphOf g).edgeSet + 1 = Nat.card (Fin g.n) := by
    rw [Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card, Nat.card_eq_fintype_card,
      Fintype.card_fin]
    omega
  exact ((SimpleGraph.isTree_iff_connected_and_card).2
    ⟨graphOf_connected g hg hc hn, hcard⟩).isAcyclic

/-- **The only way out of the side of `w`**: in a tree, an edge leaving the nodes reachable
from `w` without the edge `{u, w}` is that edge, crossed from `w` to `u`. -/
theorem bridge_exit {g : CFGraph} (hg : g.PortsOk) (hacyc : (graphOf g).IsAcyclic)
    {u w : Fin g.n} (huw : (graphOf g).Adj u w) {x y : Fin g.n}
    (hx : ((graphOf g).deleteEdges {s(u, w)}).Reachable w x)
    (hy : ¬ ((graphOf g).deleteEdges {s(u, w)}).Reachable w y) (hxy : (graphOf g).Adj x y) :
    x = w ∧ y = u := by
  by_cases he : s(x, y) = s(u, w)
  · rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exfalso
      have hb := SimpleGraph.isAcyclic_iff_forall_adj_isBridge.1 hacyc huw
      exact (SimpleGraph.isBridge_iff.1 hb) hx.symm
    · exact ⟨rfl, rfl⟩
  · exact absurd (hx.trans (SimpleGraph.Adj.reachable
      (SimpleGraph.deleteEdges_adj.2 ⟨hxy, by simpa using he⟩))) hy

/-! ## The walk of the colours -/

section Walk

variable (g : CFGraph) (L : ℕ) (ρ : Fin g.n)

/-- The **walk of the colours** from `ρ`, for ever: in round `o` the colour is `o mod 2L`. -/
def zw : ℕ → Fin g.n
  | 0 => ρ
  | o + 1 => nstep g (cinstr L (o % (2 * L))) (zw o)

/-- For every offset `o` with `o ≤ 2 * L * L`, applying the first `o` instructions of `treeSched L` from `ρ` with `applyL g` gives the same node as the infinite colour walk `zw g L ρ o`. The bound `o ≤ 2 * L * L` keeps `o` inside the length of `treeSched L` (by `treeSched_length`); no `PortsOk` hypothesis is needed for this agreement of the two recursions. -/
theorem zw_eq_applyL : ∀ o, o ≤ 2 * L * L → applyL g ((treeSched L).take o) ρ = zw g L ρ o
  | 0, _ => rfl
  | o + 1, ho => by
    have hlt : o < (treeSched L).length := by rw [treeSched_length]; omega
    rw [List.take_succ_eq_append_getElem hlt, applyL_append, applyL_single,
      zw_eq_applyL o (by omega)]
    simp [treeSched, zw]

variable {g} (hg : g.PortsOk)

include hg in
/-- **One round**: stay, or cross an edge between labels at most `L` whose colour is the
round's. -/
theorem zw_step (o : ℕ) :
    zw g L ρ (o + 1) = zw g L ρ o ∨
      ((graphOf g).Adj (zw g L ρ o) (zw g L ρ (o + 1)) ∧
        (zw g L ρ o).val + 1 + ((zw g L ρ (o + 1)).val + 1) = o % (2 * L) ∧
        (zw g L ρ o).val < L ∧ (zw g L ρ (o + 1)).val < L) := by
  have hz : zw g L ρ (o + 1) = nstep g (cinstr L (o % (2 * L))) (zw g L ρ o) := rfl
  rw [hz]
  generalize zw g L ρ o = v
  rcases nstep_spec g (cinstr L (o % (2 * L))) v with h | ⟨h0, hl, p, hp, hx⟩
  · left; exact h
  · right
    generalize nstep g (cinstr L (o % (2 * L))) v = x at h0 hl hx ⊢
    unfold cinstr at h0 hl
    split_ifs at h0 hl with hc
    exact ⟨(graphOf_adj g hg _ _).2 ⟨p, hp, hx⟩, by omega, by omega, by omega⟩

include hg in
/-- Assuming `hg : g.PortsOk` and that the start `ρ` has label below the bound (`hρ : ρ.val < L`), every position `zw g L ρ o` of the colour walk also has label below `L`, for every `o`. Inductively, a round either stays put or crosses an edge whose two ends both have labels below `L` (by `zw_step`). -/
theorem zw_lt (hρ : ρ.val < L) : ∀ o, (zw g L ρ o).val < L
  | 0 => hρ
  | o + 1 => by
    rcases zw_step L ρ hg o with h | h
    · rw [h]; exact zw_lt hρ o
    · exact h.2.2.2

include hg in
/-- **The colour of an edge comes, the walk crosses it.** -/
theorem zw_cross {u w : Fin g.n} (huw : hAdj g L u w) (o : ℕ) (hu : zw g L ρ o = u)
    (hc : o % (2 * L) = u.val + 1 + (w.val + 1)) : zw g L ρ (o + 1) = w := by
  obtain ⟨hu', hw', p, hp, hpw⟩ := huw
  have hne : u ≠ w := fun h => hg.2.1 u p hp (by rw [hpw, h])
  have hne' : u.val ≠ w.val := fun h => hne (Fin.ext h)
  have hval : (nstep g (cinstr L (o % (2 * L))) u).val + 1 =
      cinstr L (o % (2 * L)) (u.val + 1) := by
    apply nstep_moves
    · unfold cinstr; rw [hc, if_pos (by omega)]; omega
    · refine ⟨p, hp, ?_⟩
      unfold cinstr; rw [hc, if_pos (by omega), hpw]; omega
  have : (zw g L ρ (o + 1)).val + 1 = w.val + 1 := by
    show (nstep g _ (zw g L ρ o)).val + 1 = _
    rw [hu, hval]
    unfold cinstr; rw [hc, if_pos (by omega)]; omega
  exact Fin.ext (by omega)

include hg in
/-- Assuming `hg : g.PortsOk` and `hρ : ρ.val < L`, if `a ≤ b`, the walk is at the same node at times `a` and `b` (`zw g L ρ a = zw g L ρ b`), and the two times have the same residue modulo `2 * L` (`a % (2 * L) = b % (2 * L)`), then the walk at time `b - a` is back at its start `zw g L ρ 0`. The proof goes backwards through rounds using injectivity of a single `nstep` under `cinstr_invol`. -/
theorem zw_back (hρ : ρ.val < L) :
    ∀ a b, a ≤ b → zw g L ρ a = zw g L ρ b → a % (2 * L) = b % (2 * L) →
      zw g L ρ 0 = zw g L ρ (b - a)
  | 0, b, _, h, _ => by rw [h]; rfl
  | a + 1, b, hab, h, hm => by
    obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
    have hm' : a % (2 * L) = b' % (2 * L) := by
      have := (Nat.ModEq.add_right_cancel' 1 (show a + 1 ≡ b' + 1 [MOD 2 * L] from hm))
      exact this
    have h' : zw g L ρ a = zw g L ρ b' := by
      apply nstep_injective g hg (cinstr L (a % (2 * L))) (cinstr_invol _ _)
      show zw g L ρ (a + 1) = nstep g (cinstr L (a % (2 * L))) (zw g L ρ b')
      rw [h, hm']; rfl
    rw [zw_back hρ a b' (by omega) h' hm', show b' + 1 - (a + 1) = b' - a by omega]

/-- If `m` is a period of the start position (`hm0 : zw g L ρ 0 = zw g L ρ m`) and a multiple of `2 * L` (`hmd : m % (2 * L) = 0`), then `m` is a period of the whole walk: for every `o`, `zw g L ρ (o + m) = zw g L ρ o`. The multiple condition makes the colour `((o + m) % (2 * L))` equal to `o % (2 * L)`, so the same instruction is applied. -/
theorem zw_shift {m : ℕ} (hm0 : zw g L ρ 0 = zw g L ρ m) (hmd : m % (2 * L) = 0) :
    ∀ o, zw g L ρ (o + m) = zw g L ρ o
  | 0 => by rw [zero_add, ← hm0]
  | o + 1 => by
    rw [show o + 1 + m = (o + m) + 1 by omega]
    show nstep g (cinstr L ((o + m) % (2 * L))) (zw g L ρ (o + m)) =
      nstep g (cinstr L (o % (2 * L))) (zw g L ρ o)
    rw [zw_shift hm0 hmd o, Nat.add_mod, hmd, add_zero, Nat.mod_mod]

include hg in
/-- **The walk is periodic**, with a period at most `2 L²` and a multiple of `2 L`. -/
theorem zw_periodic (hρ : ρ.val < L) :
    ∃ m, 0 < m ∧ m ≤ 2 * L * L ∧ m % (2 * L) = 0 ∧ ∀ o, zw g L ρ (o + m) = zw g L ρ o := by
  have hL : 0 < 2 * L := by omega
  let f : Fin (2 * L * L + 1) → Fin L × Fin (2 * L) := fun o =>
    (⟨(zw g L ρ o).val, zw_lt L ρ hg hρ o⟩, ⟨o.val % (2 * L), Nat.mod_lt _ hL⟩)
  obtain ⟨x, y, hxy, hf⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp; ring_nf; omega)
  have key : ∀ a b : Fin (2 * L * L + 1), a.val < b.val → f a = f b →
      ∃ m, 0 < m ∧ m ≤ 2 * L * L ∧ m % (2 * L) = 0 ∧ ∀ o, zw g L ρ (o + m) = zw g L ρ o := by
    intro a b hab hfab
    simp only [f, Prod.mk.injEq, Fin.mk.injEq] at hfab
    have h1 : zw g L ρ a = zw g L ρ b := Fin.ext hfab.1
    have h0 := zw_back L ρ hg hρ a b hab.le h1 hfab.2
    have hmd : (b.val - a.val) % (2 * L) = 0 := by
      have := hfab.2
      have h2 := Nat.sub_mod_eq_zero_of_mod_eq this.symm
      exact h2
    exact ⟨b - a, by omega, by have := b.isLt; omega, hmd, zw_shift L ρ h0 hmd⟩
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hxy) with h | h
  · exact key x y h hf
  · exact key y x h hf.symm

/-- If `m` is a period of the walk (`hm : ∀ o, zw g L ρ (o + m) = zw g L ρ o`), then every multiple `m * q` is also a period: for every `q` and `o`, `zw g L ρ (o + m * q) = zw g L ρ o`. This follows by induction on `q`, rewriting one period at a time. -/
theorem zw_mul (m : ℕ) (hm : ∀ o, zw g L ρ (o + m) = zw g L ρ o) :
    ∀ q o, zw g L ρ (o + m * q) = zw g L ρ o
  | 0, o => by simp
  | q + 1, o => by
    rw [show o + m * (q + 1) = (o + m * q) + m by ring, hm, zw_mul m hm q o]

/-- The discrete intermediate value theorem. -/
theorem exists_exit_time (P : ℕ → Prop) (a : ℕ) :
    ∀ k, P a → ¬ P (a + k) → ∃ i, a ≤ i ∧ i < a + k ∧ P i ∧ ¬ P (i + 1)
  | 0, ha, hb => absurd ha hb
  | k + 1, ha, hb => by
    by_cases hk : P (a + k)
    · exact ⟨a + k, by omega, by omega, hk, hb⟩
    · obtain ⟨i, h1, h2, h3, h4⟩ := exists_exit_time P a k ha hk
      exact ⟨i, h1, by omega, h3, h4⟩

variable (ht : (graphOf g).IsAcyclic)

include hg ht in
/-- **Dart return**: after crossing `u → w`, the walk crosses `w → u`. -/
theorem zw_return (hρ : ρ.val < L) {o : ℕ} {u w : Fin g.n} (hu : zw g L ρ o = u)
    (hw : zw g L ρ (o + 1) = w) (hne : w ≠ u) :
    ∃ o', o < o' ∧ zw g L ρ o' = w ∧ zw g L ρ (o' + 1) = u := by
  obtain ⟨m, hm0, -, -, hm⟩ := zw_periodic L ρ hg hρ
  have hadj : (graphOf g).Adj u w := by
    rcases zw_step L ρ hg o with h | h
    · exact absurd (hw ▸ hu ▸ h) hne
    · rw [← hu, ← hw]; exact h.1
  let B : Fin g.n → Prop := fun x => ((graphOf g).deleteEdges {s(u, w)}).Reachable w x
  have hBu : ¬ B u := by
    intro h
    have hb := SimpleGraph.isAcyclic_iff_forall_adj_isBridge.1 ht hadj
    exact (SimpleGraph.isBridge_iff.1 hb) h.symm
  have hm1 : 1 ≤ m - 1 := by
    by_contra h
    have : m = 1 := by omega
    have h1 := hm o
    rw [this, hu, hw] at h1
    exact hne h1
  obtain ⟨i, hi1, hi2, hi3, hi4⟩ := exists_exit_time (fun i => B (zw g L ρ i)) (o + 1) (m - 1)
    (by show B (zw g L ρ (o + 1)); rw [hw])
    (by
      show ¬ B (zw g L ρ (o + 1 + (m - 1)))
      rw [show o + 1 + (m - 1) = o + m by omega, hm, hu]; exact hBu)
  have hmv : zw g L ρ (i + 1) ≠ zw g L ρ i := fun h => hi4 (by show B _; rw [h]; exact hi3)
  rcases zw_step L ρ hg i with h | h
  · exact absurd h hmv
  · obtain ⟨e1, e2⟩ := bridge_exit hg ht hadj hi3 hi4 h.1
    exact ⟨i, by omega, e1, e2⟩

include hg ht in
/-- **Every edge of the phase at a visited node is crossed.** -/
theorem zw_reaches (hρ : ρ.val < L) {u w : Fin g.n} (huw : hAdj g L u w) :
    ∀ k o, zw g L ρ o = u → (o + k) % (2 * L) = u.val + 1 + (w.val + 1) →
      ∃ o'', o ≤ o'' ∧ zw g L ρ o'' = u ∧ zw g L ρ (o'' + 1) = w := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro o hu hk
    by_cases hc : o % (2 * L) = u.val + 1 + (w.val + 1)
    · exact ⟨o, le_rfl, hu, zw_cross L ρ hg huw o hu hc⟩
    · have hk0 : k ≠ 0 := by rintro rfl; exact hc (by simpa using hk)
      rcases zw_step L ρ hg o with h | h
      · obtain ⟨o'', h1, h2, h3⟩ := ih (k - 1) (by omega) (o + 1) (by rw [h, hu])
          (by rw [show o + 1 + (k - 1) = o + k by omega]; exact hk)
        exact ⟨o'', by omega, h2, h3⟩
      · obtain ⟨hadj, hcol, -, -⟩ := h
        have hne : zw g L ρ (o + 1) ≠ u := by
          rw [← hu]; exact fun e => hadj.ne e.symm
        obtain ⟨o', ho', h1, h2⟩ := zw_return L ρ hg ht hρ hu rfl hne
        have hcol' : o' % (2 * L) = o % (2 * L) := by
          rcases zw_step L ρ hg o' with h' | h'
          · exfalso; rw [h1, h2] at h'; exact hne h'.symm
          · rw [← h'.2.1, h1, h2, ← hcol, hu]; ring
        obtain ⟨o'', h3, h4, h5⟩ := ih (k - 1) (by omega) (o' + 1) h2 (by
          rw [show o' + 1 + (k - 1) = o' + k by omega, Nat.add_mod, hcol', ← Nat.add_mod]
          exact hk)
        exact ⟨o'', by omega, h4, h5⟩

include hg ht in
/-- **Coverage of the infinite walk.** -/
theorem zw_cover (hρ : ρ.val < L) {v : Fin g.n} (hv : Relation.ReflTransGen (hAdj g L) ρ v) :
    ∃ o, zw g L ρ o = v := by
  induction hv with
  | refl => exact ⟨0, rfl⟩
  | @tail x y _ hxy ih =>
    obtain ⟨o, ho⟩ := ih
    have hd : 0 < 2 * L := by omega
    have hcl : x.val + 1 + (y.val + 1) < 2 * L := by
      obtain ⟨hx, hy, p, hp, hpy⟩ := hxy
      have : x ≠ y := fun h => hg.2.1 x p hp (by rw [hpy, h])
      have : x.val ≠ y.val := fun h => this (Fin.ext h)
      omega
    have hk : (o + (x.val + 1 + (y.val + 1) + (2 * L - o % (2 * L)))) % (2 * L) =
        x.val + 1 + (y.val + 1) := by
      have h1 := Nat.div_add_mod o (2 * L)
      have h2 := Nat.mod_lt o hd
      have : o + (x.val + 1 + (y.val + 1) + (2 * L - o % (2 * L))) =
          x.val + 1 + (y.val + 1) + 2 * L * (o / (2 * L) + 1) := by
        generalize o / (2 * L) = q at h1
        generalize o % (2 * L) = r at h1 h2 ⊢
        subst h1; ring_nf; omega
      rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hcl]
    obtain ⟨o'', -, -, h⟩ := zw_reaches L ρ hg ht hρ hxy _ o ho hk
    exact ⟨o'' + 1, h⟩

end Walk

/-- **The schedule of trees covers.** -/
theorem treeSched_cov (g : CFGraph) (hg : g.PortsOk) (hc : g.Connected)
    (ht : ∑ v, g.deg v + 2 = 2 * g.n) (L : ℕ) : Cov treeSched g L := by
  intro ρ hρ v hv
  have hac := graphOf_isAcyclic g hg hc ht
  obtain ⟨o, ho⟩ := zw_cover L ρ hg hac hρ hv
  obtain ⟨m, hm0, hmL, -, hm⟩ := zw_periodic L ρ hg hρ
  refine ⟨o % m, ?_, ?_⟩
  · rw [treeSched_length]; have := Nat.mod_lt o hm0; omega
  · rw [zw_eq_applyL g L ρ _ (by have := Nat.mod_lt o hm0; omega)]
    have := zw_mul L ρ m hm (o / m) (o % m)
    rw [Nat.mod_add_div] at this
    rw [← this, ho]

/-! ## The time -/

theorem treeSched_plen (j : ℕ) : plen treeSched j = 4 * (2 ^ j * 2 ^ j) + 1 := by
  rw [plen_eq, treeSched_length, bnd]; ring

/-- For every phase index `J`, the first round of phase `J` of `treeSched` satisfies `startOf treeSched J ≤ 2 * (2 ^ J * 2 ^ J)`. This is proved by induction on `J`, using `treeSched_plen` for the length of each phase; no hypothesis on `g` or on a starting node is involved. -/
theorem treeSched_startOf : ∀ J, startOf treeSched J ≤ 2 * (2 ^ J * 2 ^ J)
  | 0 => by simp [startOf]
  | J + 1 => by
    have ih := treeSched_startOf J
    simp only [startOf, treeSched_plen]
    have h1 : 1 ≤ 2 ^ J * 2 ^ J := Nat.one_le_iff_ne_zero.2 (by positivity)
    rw [pow_succ]
    nlinarith

/-- **The time of the tree algorithm**: at most `32 n²` rounds. -/
theorem treeSched_time (n : ℕ) (hn : 2 ≤ n) : startOf treeSched (jf n + 1) ≤ 32 * n ^ 2 := by
  have h := treeSched_startOf (jf n + 1)
  have hlt : 2 ^ jf n < 2 * n := by
    rcases Nat.eq_zero_or_pos (jf n) with h0 | h0
    · rw [h0]; omega
    · have := Nat.find_min (exists_bnd n) (show jf n - 1 < jf n by omega)
      unfold bnd at this
      have e : 2 ^ jf n = 2 * 2 ^ (jf n - 1) := by
        rw [← pow_succ']; congr 1; omega
      omega
  rw [pow_succ] at h
  have hX : 2 ^ jf n * 2 ^ jf n ≤ (2 * n) * (2 * n) := Nat.mul_le_mul hlt.le hlt.le
  nlinarith [hX]

end MobilityMatters.Survey.CollisionFreeExploration.TreeCover
