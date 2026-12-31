module

public import MobilityMatters.Survey.CentralisedTransformations.SlidingParallel.TwoPlan
public import Mathlib.Combinatorics.SimpleGraph.Operations

@[expose] public section

/-!
# Centralised transformations, variant `sliding`, second design: a block next to the root joins the body

Hub task #7128, obligation **J** (`JoinStmt`) of the plan in TwoPlan.lean (#7110). **Our own schedule, not
the printed one** of [Michail2019Transformation] Theorem 19 (p. 32). The idea of moving modules as holes
inside a thick body is that of Akitaya, Fekete, Kramer, Molaei, Rieck, Stock, Wallner, *Sliding Squares in
Parallel*, arXiv 2412.05523v2.

| source | Lean name | status |
|---|---|---|
| obligation J as named in TwoPlan.lean (own) | `joinStmt` | PROVED (no hypothesis; `Ok σ`, `Clear 3 σ`, `grid.Adj σ.r w` and `w ∉ σ.T` are premises inside the statement `JoinStmt`) |
| a new leaf does not shorten a distance (own) | `dist_le_join` | PROVED (premises: the new node has no edge, the two nodes are joined) |
| a node is one edge farther from the new leaf than from the root (own) | `dist_lt_join` | PROVED (same premises) |

No row of the survey is booked. `Ok` has no proved inhabitant yet (`StartStmt`, #7127); nothing here
depends on it.

**Proof.** Only the body and its tree change: `w` is added to `T` and the edge from the root to `w` to `H`.
The living cells, the material and the holes stay, so no module moves.

* `w` holds no hole. Then `home` says that `w` holds no material. Its content is living cells only, so it is
  full, or `fillOrdAt` (TwoFill.lean) gives a filling order for this content, and nothing of it is filled.
* `w` holds a hole (in the middle, on the second spot, or both), and perhaps dead modules. Then `hole` says
  that `w` is full, so it is a full leaf and needs no order. The holes stay where they are. The clause `gap`
  now speaks about `w` too: by `Clear 3` every other hole on its way is at distance at least 3 from the root,
  so at least 4 from `w`.

**Test before the proof** (evidence only): for all trees with at most 6 blocks and at most three holes, the
clause `gap` holds after the join, also with a hole in `w`, if the holes keep distance 3 from the root
(34136 cases) or 2; it fails in some cases if they only keep distance 1.

Axioms: propext, Classical.choice, Quot.sound.
-/

namespace MobilityMatters.Survey.CentralisedTransformations.SlidingParallel.CompactDesign.Two.Plan

open MobilityMatters.Assemble.Matter.Centralised.Parallel

/-! ## A graph with one more leaf -/

/-- Edges of the graph with the new edge. -/
theorem join_adj {H : SimpleGraph Cell} {r w : Cell} (hrw : r ≠ w) {x y : Cell} :
    (H ⊔ SimpleGraph.edge r w).Adj x y ↔ H.Adj x y ∨ (x = r ∧ y = w) ∨ (x = w ∧ y = r) := by
  rw [SimpleGraph.sup_adj, SimpleGraph.edge_adj]
  constructor
  · rintro (h | ⟨h, -⟩)
    · exact Or.inl h
    · exact Or.inr h
  · rintro (h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨Or.inl ⟨rfl, rfl⟩, hrw⟩
    · exact Or.inr ⟨Or.inr ⟨rfl, rfl⟩, hrw.symm⟩

/-- The new leaf hangs on the root only. -/
theorem join_leaf {H : SimpleGraph Cell} {r w : Cell} (hrw : r ≠ w) (hw : ∀ x, ¬ H.Adj x w) {x : Cell}
    (h : (H ⊔ SimpleGraph.edge r w).Adj x w) : x = r := by
  rcases (join_adj hrw).1 h with h | ⟨h, -⟩ | ⟨-, h⟩
  · exact absurd h (hw x)
  · exact h
  · exact absurd h.symm hrw

/-- A walk in the larger graph gives a walk that is not longer in the old one, with the root in place of
the new leaf. -/
theorem join_walk {H : SimpleGraph Cell} {r w : Cell} (hrw : r ≠ w) (hw : ∀ x, ¬ H.Adj x w) {u v : Cell}
    (p : (H ⊔ SimpleGraph.edge r w).Walk u v) :
    ∃ q : H.Walk (if u = w then r else u) (if v = w then r else v), q.length ≤ p.length := by
  induction p with
  | nil => exact ⟨SimpleGraph.Walk.nil, le_rfl⟩
  | @cons u x v h p ih =>
    obtain ⟨q, hq⟩ := ih
    rw [SimpleGraph.Walk.length_cons]
    rcases (join_adj hrw).1 h with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hu : u ≠ w := fun e => hw x (e ▸ h.symm)
      have hx : x ≠ w := fun e => hw u (e ▸ h)
      have h' : H.Adj (if u = w then r else u) (if x = w then r else x) := by
        rw [ite_eq_right hu, ite_eq_right hx]; exact h
      exact ⟨SimpleGraph.Walk.cons h' q, by rw [SimpleGraph.Walk.length_cons]; omega⟩
    · have e : (if x = x then u else x) = (if u = x then u else u) := by simp
      exact ⟨q.copy e rfl, by rw [SimpleGraph.Walk.length_copy]; omega⟩
    · have e : (if x = u then x else x) = (if u = u then x else u) := by simp
      exact ⟨q.copy e rfl, by rw [SimpleGraph.Walk.length_copy]; omega⟩

/-- **A new leaf does not shorten a distance.** -/
theorem dist_le_join {H : SimpleGraph Cell} {r w a b : Cell} (hrw : r ≠ w) (hw : ∀ x, ¬ H.Adj x w)
    (ha : a ≠ w) (hb : b ≠ w) (h : H.Reachable a b) :
    H.dist a b ≤ (H ⊔ SimpleGraph.edge r w).dist a b := by
  obtain ⟨p, hp⟩ := (h.mono le_sup_left :
    (H ⊔ SimpleGraph.edge r w).Reachable a b).exists_walk_length_eq_dist
  obtain ⟨q, hq⟩ := join_walk hrw hw p
  have h1 := SimpleGraph.dist_le q
  have h2 : H.dist (if a = w then r else a) (if b = w then r else b) = H.dist a b := by
    rw [ite_eq_right ha, ite_eq_right hb]
  omega

/-- **Every other node is farther from the new leaf than from the root.** -/
theorem dist_lt_join {H : SimpleGraph Cell} {r w b : Cell} (hrw : r ≠ w) (hw : ∀ x, ¬ H.Adj x w)
    (hb : b ≠ w) (h : H.Reachable r b) :
    H.dist r b < (H ⊔ SimpleGraph.edge r w).dist w b := by
  have hwr : (H ⊔ SimpleGraph.edge r w).Adj w r := (join_adj hrw).2 (Or.inr (Or.inr ⟨rfl, rfl⟩))
  obtain ⟨p, hp⟩ := (hwr.reachable.trans (h.mono le_sup_left)).exists_walk_length_eq_dist
  cases p with
  | nil => exact absurd rfl hb
  | @cons _ x _ h1 p =>
    obtain rfl := join_leaf hrw hw h1.symm
    have h2 := dist_le_join hrw hw hrw hb h
    have h3 := SimpleGraph.dist_le p
    rw [SimpleGraph.Walk.length_cons] at hp
    omega

/-! ## The new leaf -/

/-- **Obligation J**, exactly as named in TwoPlan.lean: a block next to the root that is not in the body
becomes a leaf of the tree. No module moves. -/
theorem joinStmt : JoinStmt := by
  intro σ w h hc hadj hwT
  have hrw : σ.r ≠ w := fun e => hwT (e ▸ h.root)
  have hiso : ∀ x, ¬ σ.H.Adj x w := fun x hx => hwT (h.edge x w hx).2.1
  have hne : ∀ b ∈ σ.T, b ≠ w := fun b hb e => hwT (e ▸ hb)
  have hnr : ¬ σ.H.Reachable σ.r w := by
    rintro ⟨p⟩
    cases p.reverse with
    | nil => exact hrw rfl
    | cons h1 _ => exact hiso _ h1.symm
  have hrw' : (σ.H ⊔ SimpleGraph.edge σ.r w).Adj σ.r w := (join_adj hrw).2 (Or.inr (Or.inl ⟨rfl, rfl⟩))
  have hleafw : ∀ x, (σ.H ⊔ SimpleGraph.edge σ.r w).Adj x w → x = σ.r := fun x hx =>
    join_leaf hrw hiso hx
  have hgap : ∀ b ∈ σ.hol, b ∈ σ.T → 3 ≤ (σ.H ⊔ SimpleGraph.edge σ.r w).dist w b := fun b hb hbT =>
    (hc b hb hbT).trans (dist_lt_join hrw hiso (hne b hbT) (h.reach b hbT)).le
  refine ⟨⟨σ.al, σ.fil, σ.hol, σ.stay, insert w σ.T, σ.H ⊔ SimpleGraph.edge σ.r w, σ.r⟩, ?_, rfl, rfl, rfl,
    ⟨hrw', hleafw⟩, rfl, rfl⟩
  refine
    { fin := h.fin
      dis := h.dis
      conn := h.conn
      alive := h.alive
      home := ?_
      root := Set.mem_insert_of_mem _ h.root
      edge := ?_
      reach := ?_
      acyc := h.acyc.sup_edge_of_not_reachable hnr
      rootFull := h.rootFull
      part := ?_
      hole := ?_
      gap := ?_
      att := h.att
      dead := h.dead }
  · intro p hp
    obtain ⟨b, hb, hpb⟩ := h.home p hp
    exact ⟨b, hb.imp_left (Set.mem_insert_of_mem _), hpb⟩
  · intro a b hab
    rcases (join_adj hrw).1 hab with h1 | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · obtain ⟨h2, h3, h4⟩ := h.edge a b h1
      exact ⟨Set.mem_insert_of_mem _ h2, Set.mem_insert_of_mem _ h3, h4⟩
    · exact ⟨Set.mem_insert_of_mem _ h.root, Set.mem_insert _ _, hadj⟩
    · exact ⟨Set.mem_insert _ _, Set.mem_insert_of_mem _ h.root, hadj.symm⟩
  · rintro b (rfl | hb)
    · exact hrw'.reachable
    · exact (h.reach b hb).mono le_sup_left
  · rintro b (rfl | hb)
    · by_cases hh : b ∈ σ.hol ∨ b ∈ σ.stay
      · exact Or.inl (h.hole b hh).1
      by_cases hf : Full σ b
      · exact Or.inl hf
      have hno : ∀ p ∈ blk b, p ∉ σ.fil := by
        intro p hp hpf
        obtain ⟨b', hb', hpb⟩ := h.home p hpf
        obtain rfl := blk_unique hp hpb
        exact hb'.elim hwT hh
      obtain ⟨m, y, hy⟩ := fillOrdAt σ.r b (σ.al ∩ blk b) hadj
      refine Or.inr ⟨σ.r, m, y, 0, ⟨hrw', hleafw⟩, h.rootFull, hy, ?_, fun p hp => ?_⟩
      · obtain ⟨p, hp, hpn⟩ := Set.not_subset.1 hf
        obtain ⟨j, hj, -⟩ := (hy.cells p).1 ⟨hp, fun h1 => hpn (Or.inl h1.1)⟩
        exact Nat.lt_of_le_of_lt (Nat.zero_le _) hj
      · exact ⟨fun h1 => absurd h1 (hno p hp), fun ⟨i, hi, _⟩ => absurd hi (Nat.not_lt_zero _)⟩
    · rcases h.part b hb with h1 | ⟨a, m, y, j, h1, h2, h3, h4, h5⟩
      · exact Or.inl h1
      · by_cases hbr : b = σ.r
        · exact Or.inl (hbr ▸ h.rootFull)
        · refine Or.inr ⟨a, m, y, j, ⟨(join_adj hrw).2 (Or.inl h1.1), fun x hx => ?_⟩, h2, h3, h4, h5⟩
          rcases (join_adj hrw).1 hx with h6 | ⟨-, h6⟩ | ⟨-, h6⟩
          · exact h1.2 x h6
          · exact absurd h6 (hne b hb)
          · exact absurd h6 hbr
  · intro b hb
    obtain ⟨h1, h2⟩ := h.hole b hb
    exact ⟨h1, fun h3 => h2 fun h4 => h3 (Set.mem_insert_of_mem _ h4)⟩
  · rintro a ha b hb (rfl | haT) (rfl | hbT) hab
    · exact absurd rfl hab
    · exact hgap b hb hbT
    · change 3 ≤ (σ.H ⊔ SimpleGraph.edge σ.r b).dist a b
      rw [SimpleGraph.dist_comm]
      exact hgap a ha haT
    · exact (h.gap a ha b hb haT hbT hab).trans (dist_le_join hrw hiso (hne a haT) (hne b hbT)
        ((h.reach a haT).symm.trans (h.reach b hbT)))

end MobilityMatters.Survey.CentralisedTransformations.SlidingParallel.CompactDesign.Two.Plan
