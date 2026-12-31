module

public import MobilityMatters.Survey.CollisionFreeExploration.Labelled

@[expose] public section

/-!
# Collision-free exploration of labelled trees with a map: `n Δ` rounds (6 Nov 2026)

*Tree-Exploration* of [Czyzowicz2017Collisionfree] (Section 3.1, Proposition 3.1 and
Theorem 3.2): every agent computes, from the map, the same proper edge colouring of the tree
with `Δ` colours, and in round `r` crosses the edge of colour `r mod Δ` at its node if there is
one; after `n Δ` rounds every agent is back on its start node, having visited every node.

## The colouring

A **port colouring** with `d` colours (`ColOk`) gives every port a colour below `d`, the same at
both ends of an edge, and distinct colours to the ports of a node.  A tree has one with
`d = Δ` (`tree_colouring`): fix a root `r` and give every node the **potential**
`pot v = Σ (p - p')` over the edges of the path from `r` to `v` (the edge left by the port `p`
and entered by the port `p'`); then `pot v + p' = pot u + p` along every edge, and the colour of
the port `p` of `u` is `(pot u + p) mod Δ`.  The potential is well defined because a path in a
tree is unique (`IsAcyclic.path_concat`).

## The walk

`cw g col d ρ` is the walk from `ρ` that, in round `o`, crosses the port of colour `o mod d`
(`cstep`).  Every round is an involution of the nodes (`cstep_cstep`), so the agents never meet.
The walk visits all `n d` pairs (node, colour) (`cw_all_states`): after it crosses `u → w`
it crosses back `w → u` in a round of the same colour (`cw_return`, the bridge argument of
`TreeCover.zw_return`), so from a pair `(u, c)` it reaches `(u, c + 1)`; from `(u, c)` with `c`
the colour of a port it crosses that port; and the tree is connected.  The pairs ranged over by
a period are distinct, so **the period is exactly `n d`** (`cw_full`): the walk is home after
`n d` rounds and has visited every node.  This replaces the induction on subtrees of the
paper's Lemma 3.2.

## The rows

* `obligation_Czyzowicz2017Collisionfree_map_trees_0`: `time ≤ n Δ` (the time is the route
  length, `Assemble.CollisionFree.SettledBy`): the agents move in the rounds `0, …, n Δ - 1` and
  stop in the round `n Δ`.
* `obligation_optimal_time_map_trees`: with the star lower bound of `Labelled`.
-/

namespace MobilityMatters.Survey.CollisionFreeExploration.MapTrees

open MobilityMatters.Formalization hiding Covers
open MobilityMatters.Assemble.CollisionFree
open MobilityMatters.Survey.CollisionFreeExploration.Models
open MobilityMatters.Survey.CollisionFreeExploration.TreeCover
open MobilityMatters.Survey.CollisionFreeExploration.Labelled

/-! ## Port colourings -/

/-- A **port colouring** with `d` colours: below `d`, the same at both ends of an edge, distinct
at the ports of a node. -/
structure ColOk (g : CFGraph) (d : ℕ) (col : Fin g.n → ℕ → ℕ) : Prop where
  lt : ∀ u p, p < g.deg u → col u p < d
  sym : ∀ u p, p < g.deg u → col (g.nbr u p) (g.back u p) = col u p
  inj : ∀ u p q, p < g.deg u → q < g.deg u → col u p = col u q → p = q

open Classical in
/-- **One round of colour `c`**: cross the port of colour `c`, if there is one. -/
noncomputable def cstep (g : CFGraph) (col : Fin g.n → ℕ → ℕ) (c : ℕ) (u : Fin g.n) :
    Fin g.n :=
  if h : ∃ p, p < g.deg u ∧ col u p = c then g.nbr u (Nat.find h) else u

theorem cstep_spec (g : CFGraph) (col : Fin g.n → ℕ → ℕ) (c : ℕ) (u : Fin g.n) :
    (cstep g col c u = u ∧ ¬ ∃ p, p < g.deg u ∧ col u p = c) ∨
      ∃ p, p < g.deg u ∧ col u p = c ∧ g.nbr u p = cstep g col c u := by
  classical
  unfold cstep
  split_ifs with h
  · right
    exact ⟨Nat.find h, (Nat.find_spec h).1, (Nat.find_spec h).2, rfl⟩
  · left; exact ⟨rfl, h⟩

section Colouring

variable {g : CFGraph} {d : ℕ} {col : Fin g.n → ℕ → ℕ}

/-- The port of a colour is the one crossed. -/
theorem cstep_port (hc : ColOk g d col) {u : Fin g.n} {p : ℕ} (hp : p < g.deg u) :
    cstep g col (col u p) u = g.nbr u p := by
  rcases cstep_spec g col (col u p) u with ⟨-, h⟩ | ⟨q, hq, hqc, hx⟩
  · exact absurd ⟨p, hp, rfl⟩ h
  · rw [← hx, hc.inj u q p hq hp hqc]

/-- **A round is an involution of the nodes.** -/
theorem cstep_cstep (hg : g.PortsOk) (hc : ColOk g d col) (c : ℕ) (u : Fin g.n) :
    cstep g col c (cstep g col c u) = u := by
  rcases cstep_spec g col c u with ⟨h, -⟩ | ⟨p, hp, hpc, hx⟩
  · rw [h, h]
  · rw [← hx, ← hpc, ← hc.sym u p hp, cstep_port hc (hg.1 u p hp).1, (hg.1 u p hp).2.1]

theorem cstep_injective (hg : g.PortsOk) (hc : ColOk g d col) (c : ℕ) :
    Function.Injective (cstep g col c) := fun a b h => by
  rw [← cstep_cstep hg hc c a, h, cstep_cstep hg hc c b]

end Colouring

/-! ## The walk of the colours -/

section Walk

variable (g : CFGraph) (col : Fin g.n → ℕ → ℕ) (d : ℕ) (ρ : Fin g.n)

/-- The **walk** from `ρ`: in round `o` the colour is `o mod d`. -/
noncomputable def cw : ℕ → Fin g.n
  | 0 => ρ
  | o + 1 => cstep g col (o % d) (cw o)

variable {g col d}

theorem cw_injective (hg : g.PortsOk) (hc : ColOk g d col) (o : ℕ) :
    Function.Injective (fun ρ => cw g col d ρ o) := by
  induction o with
  | zero => exact fun a b h => h
  | succ o ih => exact fun a b h => ih (cstep_injective hg hc _ h)

/-- One round: stay, or cross a port of the round's colour. -/
theorem cw_step (o : ℕ) :
    cw g col d ρ (o + 1) = cw g col d ρ o ∨
      ∃ p, p < g.deg (cw g col d ρ o) ∧ col (cw g col d ρ o) p = o % d ∧
        g.nbr (cw g col d ρ o) p = cw g col d ρ (o + 1) := by
  rcases cstep_spec g col (o % d) (cw g col d ρ o) with ⟨h, -⟩ | h
  · left; exact h
  · right; exact h

theorem cw_back (hg : g.PortsOk) (hc : ColOk g d col) :
    ∀ a b, a ≤ b → cw g col d ρ a = cw g col d ρ b → a % d = b % d →
      cw g col d ρ 0 = cw g col d ρ (b - a)
  | 0, b, _, h, _ => by rw [h]; rfl
  | a + 1, b, hab, h, hm => by
    obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
    have hm' : a % d = b' % d := Nat.ModEq.add_right_cancel' 1 hm
    have h' : cw g col d ρ a = cw g col d ρ b' := by
      apply cstep_injective hg hc (a % d)
      show cw g col d ρ (a + 1) = cstep g col (a % d) (cw g col d ρ b')
      rw [h, hm']; rfl
    rw [cw_back hg hc a b' (by omega) h' hm', show b' + 1 - (a + 1) = b' - a by omega]

theorem cw_shift {m : ℕ} (hm0 : cw g col d ρ 0 = cw g col d ρ m) (hmd : m % d = 0) :
    ∀ o, cw g col d ρ (o + m) = cw g col d ρ o
  | 0 => by rw [zero_add, ← hm0]
  | o + 1 => by
    rw [show o + 1 + m = (o + m) + 1 by omega]
    show cstep g col ((o + m) % d) (cw g col d ρ (o + m)) = cstep g col (o % d) (cw g col d ρ o)
    rw [cw_shift hm0 hmd o, Nat.add_mod, hmd, add_zero, Nat.mod_mod]

/-- **The walk is periodic**, with a period at most `n d` and a multiple of `d`. -/
theorem cw_periodic (hg : g.PortsOk) (hc : ColOk g d col) (hd : 0 < d) :
    ∃ m, 0 < m ∧ m ≤ g.n * d ∧ m % d = 0 ∧ ∀ o, cw g col d ρ (o + m) = cw g col d ρ o := by
  let f : Fin (g.n * d + 1) → Fin g.n × Fin d := fun o =>
    (cw g col d ρ o, ⟨o.val % d, Nat.mod_lt _ hd⟩)
  obtain ⟨x, y, hxy, hf⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
  have key : ∀ a b : Fin (g.n * d + 1), a.val < b.val → f a = f b →
      ∃ m, 0 < m ∧ m ≤ g.n * d ∧ m % d = 0 ∧ ∀ o, cw g col d ρ (o + m) = cw g col d ρ o := by
    intro a b hab hfab
    simp only [f, Prod.mk.injEq, Fin.mk.injEq] at hfab
    have h0 := cw_back ρ hg hc a b hab.le hfab.1 hfab.2
    have hmd : (b.val - a.val) % d = 0 := Nat.sub_mod_eq_zero_of_mod_eq hfab.2.symm
    exact ⟨b - a, by omega, by have := b.isLt; omega, hmd, cw_shift ρ h0 hmd⟩
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hxy) with h | h
  · exact key x y h hf
  · exact key y x h hf.symm

theorem cw_mul (m : ℕ) (hm : ∀ o, cw g col d ρ (o + m) = cw g col d ρ o) :
    ∀ q o, cw g col d ρ (o + m * q) = cw g col d ρ o
  | 0, o => by simp
  | q + 1, o => by
    rw [show o + m * (q + 1) = (o + m * q) + m by ring, hm, cw_mul m hm q o]

theorem cw_mod (m : ℕ) (hm0 : 0 < m) (hm : ∀ o, cw g col d ρ (o + m) = cw g col d ρ o) (o : ℕ) :
    cw g col d ρ (o % m) = cw g col d ρ o := by
  have := cw_mul ρ m hm (o / m) (o % m)
  rw [Nat.mod_add_div] at this
  exact this.symm

variable (ht : (graphOf g).IsAcyclic)

include ht in
/-- **Dart return**: after crossing `u → w`, the walk crosses `w → u`. -/
theorem cw_return (hg : g.PortsOk) (hc : ColOk g d col) (hd : 0 < d) {o : ℕ} {u w : Fin g.n}
    (hu : cw g col d ρ o = u) (hw : cw g col d ρ (o + 1) = w) (hne : w ≠ u) :
    ∃ o', o < o' ∧ cw g col d ρ o' = w ∧ cw g col d ρ (o' + 1) = u := by
  obtain ⟨m, hm0, -, -, hm⟩ := cw_periodic ρ hg hc hd
  have hadj : (graphOf g).Adj u w := by
    rcases cw_step ρ o with h | ⟨p, hp, -, hx⟩
    · exact absurd (hw ▸ hu ▸ h) hne
    · rw [← hu, ← hw]; exact (graphOf_adj g hg _ _).2 ⟨p, hp, hx⟩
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
  obtain ⟨i, hi1, hi2, hi3, hi4⟩ := exists_exit_time (fun i => B (cw g col d ρ i)) (o + 1) (m - 1)
    (by show B (cw g col d ρ (o + 1)); rw [hw])
    (by
      show ¬ B (cw g col d ρ (o + 1 + (m - 1)))
      rw [show o + 1 + (m - 1) = o + m by omega, hm, hu]; exact hBu)
  have hmv : cw g col d ρ (i + 1) ≠ cw g col d ρ i := fun h => hi4 (by show B _; rw [h]; exact hi3)
  rcases cw_step ρ i with h | ⟨p, hp, -, hx⟩
  · exact absurd h hmv
  · obtain ⟨e1, e2⟩ := bridge_exit hg ht hadj hi3 hi4 ((graphOf_adj g hg _ _).2 ⟨p, hp, hx⟩)
    exact ⟨i, by omega, e1, e2⟩

include ht in
/-- **From the pair `(u, c)` the walk reaches the pair `(u, c + 1)`.** -/
theorem cw_next (hg : g.PortsOk) (hc : ColOk g d col) (hd : 0 < d) {o : ℕ} {u : Fin g.n}
    (hu : cw g col d ρ o = u) :
    ∃ o', cw g col d ρ o' = u ∧ o' % d = (o + 1) % d := by
  rcases cw_step ρ o with h | ⟨p, hp, hpc, hx⟩
  · exact ⟨o + 1, by rw [h, hu], rfl⟩
  · rw [hu] at hp hpc hx
    have hne : cw g col d ρ (o + 1) ≠ u := by
      rw [← hx]; exact hg.2.1 u p hp
    obtain ⟨o', -, h1, h2⟩ := cw_return ρ ht hg hc hd hu rfl hne
    refine ⟨o' + 1, h2, ?_⟩
    -- the walk crosses back by the port of the same colour
    rcases cw_step ρ o' with h | ⟨q, hq, hqc, hy⟩
    · exfalso; rw [h1, h2] at h; exact hne h.symm
    · rw [h1, ← hx] at hq hqc hy
      rw [h2] at hy
      have hb := hg.1 u p hp
      have hqb : q = g.back u p := hg.2.2 _ q _ hq hb.1 (by rw [hy, hb.2.1])
      rw [hqb, hc.sym u p hp, hpc] at hqc
      rw [Nat.add_mod, ← hqc, ← Nat.add_mod]

include ht in
theorem cw_residues (hg : g.PortsOk) (hc : ColOk g d col) (hd : 0 < d) {o : ℕ} {u : Fin g.n}
    (hu : cw g col d ρ o = u) : ∀ k, ∃ o', cw g col d ρ o' = u ∧ o' % d = (o + k) % d
  | 0 => ⟨o, hu, rfl⟩
  | k + 1 => by
    obtain ⟨o', h1, h2⟩ := cw_residues hg hc hd hu k
    obtain ⟨o'', h3, h4⟩ := cw_next ρ ht hg hc hd h1
    exact ⟨o'', h3, by rw [h4, Nat.add_mod, h2, ← Nat.add_mod, Nat.add_assoc]⟩

include ht in
/-- **Every colour at every visited node.** -/
theorem cw_colour (hg : g.PortsOk) (hc : ColOk g d col) (hd : 0 < d) {o : ℕ} {u : Fin g.n}
    (hu : cw g col d ρ o = u) {r : ℕ} (hr : r < d) : ∃ o', cw g col d ρ o' = u ∧ o' % d = r := by
  obtain ⟨o', h1, h2⟩ := cw_residues ρ ht hg hc hd hu (d - o % d + r)
  refine ⟨o', h1, ?_⟩
  rw [h2]
  have h3 := Nat.div_add_mod o d
  have h4 := Nat.mod_lt o hd
  have : o + (d - o % d + r) = r + d * (o / d + 1) := by
    generalize o / d = q at h3
    generalize o % d = s at h3 h4 ⊢
    subst h3; rw [Nat.mul_add, Nat.mul_one]; omega
  rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]

include ht in
/-- **Every node reachable by ports is visited.** -/
theorem cw_visits (hg : g.PortsOk) (hc : ColOk g d col) (hd : 0 < d) :
    ∀ (ws : List ℕ) (x : Fin g.n) (i : ℕ) (u : Fin g.n) (j : ℕ),
      (∃ o, cw g col d ρ o = x) → g.walkEnd x i ws = some (u, j) → ∃ o, cw g col d ρ o = u
  | [], x, i, u, j, hx, he => by
    simp [CFGraph.walkEnd] at he
    rw [← he.1]; exact hx
  | p :: ps, x, i, u, j, ⟨o, ho⟩, he => by
    simp only [CFGraph.walkEnd] at he
    split_ifs at he with hp
    obtain ⟨o', h1, h2⟩ := cw_colour ρ ht hg hc hd ho (hc.lt x p hp)
    refine cw_visits hg hc hd ps _ _ u j ⟨o' + 1, ?_⟩ he
    show cstep g col (o' % d) (cw g col d ρ o') = _
    rw [h1, h2, cstep_port hc hp]

include ht in
/-- **The walk ranges over all pairs (node, colour).** -/
theorem cw_all_states (hg : g.PortsOk) (hconn : g.Connected) (hc : ColOk g d col) (hd : 0 < d)
    (u : Fin g.n) {r : ℕ} (hr : r < d) : ∃ o, cw g col d ρ o = u ∧ o % d = r := by
  obtain ⟨ws, hws⟩ := hconn ρ u
  obtain ⟨⟨u', j⟩, he⟩ : ∃ x, g.walkEnd ρ 0 ws = some x := by
    unfold CFGraph.endNode at hws
    cases h : g.walkEnd ρ 0 ws with
    | none => rw [h] at hws; simp at hws
    | some x => exact ⟨x, rfl⟩
  have hu : u' = u := by unfold CFGraph.endNode at hws; rw [he] at hws; simpa using hws
  obtain ⟨o, ho⟩ := cw_visits ρ ht hg hc hd ws ρ 0 u' j ⟨0, rfl⟩ he
  rw [hu] at ho
  exact cw_colour ρ ht hg hc hd ho hr

include ht in
/-- **The period is exactly `n d`**: after `n d` rounds the walk is home, and it has visited
every node in the rounds before. -/
theorem cw_full (hg : g.PortsOk) (hconn : g.Connected) (hc : ColOk g d col) (hd : 0 < d) :
    cw g col d ρ (g.n * d) = ρ ∧ ∀ u, ∃ o, o < g.n * d ∧ cw g col d ρ o = u := by
  classical
  obtain ⟨m, hm0, hmle, hmd, hm⟩ := cw_periodic ρ hg hc hd
  -- every pair (node, colour) is met in the rounds `0, …, m - 1`
  let F : Fin m → Fin g.n × Fin d := fun o => (cw g col d ρ o, ⟨o.val % d, Nat.mod_lt _ hd⟩)
  have hsurj : Function.Surjective F := by
    rintro ⟨u, r⟩
    obtain ⟨o, h1, h2⟩ := cw_all_states ρ ht hg hconn hc hd u r.isLt
    refine ⟨⟨o % m, Nat.mod_lt _ hm0⟩, ?_⟩
    simp only [F, Prod.mk.injEq]
    refine ⟨by rw [cw_mod ρ m hm0 hm, h1], Fin.ext ?_⟩
    show o % m % d = r.val
    rw [Nat.mod_mod_of_dvd _ (Nat.dvd_of_mod_eq_zero hmd), h2]
  have hcard := Fintype.card_le_of_surjective F hsurj
  simp only [Fintype.card_fin, Fintype.card_prod] at hcard
  have hm' : m = g.n * d := le_antisymm hmle hcard
  refine ⟨?_, fun u => ?_⟩
  · have := hm 0
    rw [zero_add, hm'] at this
    exact this
  · obtain ⟨o, h1, -⟩ := cw_all_states ρ ht hg hconn hc hd u hd
    exact ⟨o % m, hm' ▸ Nat.mod_lt _ hm0, by rw [cw_mod ρ m hm0 hm, h1]⟩

end Walk

/-! ## A tree has a port colouring with `Δ` colours -/

section Potential

variable (g : CFGraph)

open Classical in
/-- The port of `a` that leads to `b` (`0` if there is none). -/
noncomputable def portTo (a b : Fin g.n) : ℕ :=
  if h : ∃ p, p < g.deg a ∧ g.nbr a p = b then Nat.find h else 0

theorem portTo_eq (hg : g.PortsOk) {a : Fin g.n} {p : ℕ} (hp : p < g.deg a) :
    portTo g a (g.nbr a p) = p := by
  classical
  have h : ∃ q, q < g.deg a ∧ g.nbr a q = g.nbr a p := ⟨p, hp, rfl⟩
  unfold portTo
  rw [dif_pos h]
  exact hg.2.2 a _ p (Nat.find_spec h).1 hp (Nat.find_spec h).2

/-- The **weight** of a dart: the port it leaves by, minus the port it enters by. -/
noncomputable def dweight (e : (graphOf g).Dart) : ℤ :=
  (portTo g e.fst e.snd : ℤ) - (g.back e.fst (portTo g e.fst e.snd) : ℤ)

variable {g} (hg : g.PortsOk) (hconn : g.Connected) (ht : (graphOf g).IsAcyclic) (hn : 0 < g.n)

/-- The path from the root `0` to `v`. -/
noncomputable def rootPath (v : Fin g.n) : (graphOf g).Path ⟨0, hn⟩ v :=
  ((graphOf_connected g hg hconn hn).preconnected ⟨0, hn⟩ v).some.toPath

/-- The **potential** of `v`: the weight of the path from the root. -/
noncomputable def pot (v : Fin g.n) : ℤ :=
  ((rootPath hg hconn hn v).1.darts.map (dweight g)).sum

include ht in
/-- **The potential along an edge**: `pot v + p' = pot u + p` when the port `p` of `u` leads to
`v` and enters it by the port `p'`. -/
theorem pot_edge (u : Fin g.n) (p : ℕ) (hp : p < g.deg u) :
    pot hg hconn hn (g.nbr u p) = pot hg hconn hn u + p - g.back u p := by
  classical
  set v := g.nbr u p
  have hadj : (graphOf g).Adj u v := (graphOf_adj g hg _ _).2 ⟨p, hp, rfl⟩
  have hb := hg.1 u p hp
  have hpv : portTo g u v = p := portTo_eq g hg hp
  have hvu : portTo g v u = g.back u p := by
    have := portTo_eq g hg hb.1; rwa [hb.2.1] at this
  have hPu := (rootPath hg hconn hn u).2
  have hPv := (rootPath hg hconn hn v).2
  by_cases hmem : u ∈ (rootPath hg hconn hn v).1.support
  · have e := ht.path_concat hPu hPv hadj hmem
    unfold pot
    rw [e, SimpleGraph.Walk.darts_concat, List.concat_eq_append, List.map_append,
      List.sum_append]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, dweight]
    rw [hpv]; ring
  · have hvmem := ht.mem_support_of_ne_mem_support_of_adj_of_isPath hPu hPv hadj hmem
    have e := ht.path_concat hPv hPu hadj.symm hvmem
    unfold pot
    rw [e, SimpleGraph.Walk.darts_concat, List.concat_eq_append, List.map_append,
      List.sum_append]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, dweight]
    rw [hvu, hb.2.2]; ring

end Potential

/-- The **largest degree**. -/
def maxDeg (g : CFGraph) : ℕ := Finset.univ.sup g.deg

theorem deg_le_maxDeg (g : CFGraph) (u : Fin g.n) : g.deg u ≤ maxDeg g :=
  Finset.le_sup (Finset.mem_univ u)

/-- **A tree has a port colouring with `Δ` colours.** -/
theorem tree_colouring (g : CFGraph) (hg : g.PortsOk) (hconn : g.Connected)
    (ht : (graphOf g).IsAcyclic) (hn : 0 < g.n) : ∃ col, ColOk g (maxDeg g) col := by
  classical
  set D := maxDeg g
  let col : Fin g.n → ℕ → ℕ := fun u p => ((pot hg hconn hn u + p) % (D : ℤ)).toNat
  refine ⟨col, ⟨?_, ?_, ?_⟩⟩
  · intro u p hp
    have hD : 0 < (D : ℤ) := by have := deg_le_maxDeg g u; omega
    have h1 := Int.emod_nonneg (pot hg hconn hn u + p) hD.ne'
    have h2 := Int.emod_lt_of_pos (pot hg hconn hn u + p) hD
    show ((pot hg hconn hn u + p) % (D : ℤ)).toNat < D
    omega
  · intro u p hp
    show ((pot hg hconn hn (g.nbr u p) + (g.back u p : ℕ)) % (D : ℤ)).toNat =
      ((pot hg hconn hn u + p) % (D : ℤ)).toNat
    rw [pot_edge hg hconn ht hn u p hp]
    congr 2; ring
  · intro u p q hp hq h
    have hD : 0 < (D : ℤ) := by have := deg_le_maxDeg g u; omega
    have hpD : p < D := lt_of_lt_of_le hp (deg_le_maxDeg g u)
    have hqD : q < D := lt_of_lt_of_le hq (deg_le_maxDeg g u)
    have h1 := Int.emod_nonneg (pot hg hconn hn u + p) hD.ne'
    have h2 := Int.emod_nonneg (pot hg hconn hn u + q) hD.ne'
    have e : (pot hg hconn hn u + p) % (D : ℤ) = (pot hg hconn hn u + q) % (D : ℤ) := by
      have := congrArg (fun x : ℕ => (x : ℤ)) h
      simp only [col, Int.toNat_of_nonneg h1, Int.toNat_of_nonneg h2] at this
      exact this
    have hdvd : (D : ℤ) ∣ (q : ℤ) - p := by
      have := Int.ModEq.dvd e
      simpa using this
    have := Int.eq_zero_of_abs_lt_dvd hdvd (by rw [abs_lt]; constructor <;> omega)
    omega

/-! ## The algorithm -/

/-- The graph a map describes. -/
def mapGraph (M : CFMap) : CFGraph where
  n := M.n
  deg v := M.deg v.val
  nbr v p := if h : M.nbr v.val p < M.n then ⟨M.nbr v.val p, h⟩ else v
  back v p := M.back v.val p

/-- The map of `g` is `g`. -/
theorem toGraph_map (g : CFGraph) (me : ℕ) :
    mapGraph ⟨g.n, fun v => if h : v < g.n then g.deg ⟨v, h⟩ else 0,
      fun v p => if h : v < g.n then (g.nbr ⟨v, h⟩ p).val else 0,
      fun v p => if h : v < g.n then g.back ⟨v, h⟩ p else 0, me⟩ = g := by
  cases g with
  | mk n deg nbr back =>
    simp only [mapGraph, CFGraph.mk.injEq, heq_eq_eq, true_and]
    refine ⟨?_, ?_, ?_⟩
    · funext v; simp [v.isLt]
    · funext v p; simp [v.isLt]
    · funext v p; simp [v.isLt]

open Classical in
/-- The colouring every agent computes from the map: a port colouring with `Δ` colours, the same
for every agent (it depends on the map only). -/
noncomputable def tcol (g : CFGraph) : Fin g.n → ℕ → ℕ :=
  if h : ∃ col, ColOk g (maxDeg g) col then Classical.choose h else fun _ _ => 0

open Classical in
/-- The action of colour `c` on the node of index `a`: cross the port of colour `c`. -/
noncomputable def portAct (g : CFGraph) (col : Fin g.n → ℕ → ℕ) (c a : ℕ) : CFAction :=
  if ha : a < g.n then
    if h : ∃ p, p < g.deg ⟨a, ha⟩ ∧ col ⟨a, ha⟩ p = c then .move (Nat.find h) else .stay
  else .stay

/-- **The rule of Tree-Exploration**: in round `o < n Δ`, cross the port of colour `o mod Δ`;
in round `n Δ`, stop.  The round is the length of the history; the node is read off the label. -/
noncomputable def mapRule (g : CFGraph) (o a : ℕ) : CFAction :=
  if o < g.n * maxDeg g then portAct g (tcol g) (o % maxDeg g) a else .stop

/-- The rule, from what the agent was told and its views. -/
noncomputable def mapAct (K : Know) (h : List View) : CFAction :=
  match K.map, h.getLast? with
  | some M, some v => mapRule (mapGraph M) (h.length - 1) (v.label - 1)
  | _, _ => .stop

/-- **The algorithm** *Tree-Exploration*: no pebbles. -/
noncomputable def mapAlg : CFAlgo where
  colours := 0
  oracle := fun _ _ => 0
  act := mapAct

theorem mapAlg_admissible (axes : CFAxes) : Admissible axes mapAlg :=
  ⟨fun _ _ => le_rfl, fun _ => rfl⟩

/-- Crossing the port of colour `c`: the node, the history and the stop flag after the action
(the entry port, hub task 187's `AState.entry`, is not read by the rule). -/
theorem applyAct_portAct (g : CFGraph) (col : Fin g.n → ℕ → ℕ) (c : ℕ) (u : Fin g.n)
    (e : Option ℕ) (h : List View) :
    (applyAct g u e h (portAct g col c u.val)).pos = cstep g col c u ∧
      (applyAct g u e h (portAct g col c u.val)).hist = h ∧
      (applyAct g u e h (portAct g col c u.val)).stopped = false := by
  classical
  unfold portAct cstep
  rw [dif_pos u.isLt]
  simp only [Fin.eta]
  split_ifs with hx
  · refine ⟨?_, rfl, rfl⟩
    simp only [applyAct, CFGraph.after, (Nat.find_spec hx).1, ite_true]
  · exact ⟨rfl, rfl, rfl⟩

/-! ## The run -/

/-- The axes of the algorithm: labelled nodes, a map, every agent visits every node, a
simultaneous start. -/
structure MapAxes (axes : CFAxes) : Prop where
  ids : axes.nodeIds = .labelled
  kn : axes.knowledge = .map
  cov : axes.coverage = .each

section Run

variable {axes : CFAxes} (ha : MapAxes axes) (w : CFInstance) (hw : WellFormed axes w)
  (hwake : ∀ i, w.wake i = 0)

include ha in
theorem know_toGraph (i : Fin w.k) :
    ∃ M, (know axes w i).map = some M ∧ mapGraph M = w.g := by
  refine ⟨_, ?_, toGraph_map w.g (w.start i).val⟩
  simp [know, ha.kn]

/-- The **last round of moves**: `n Δ`. -/
def Tm (w : CFInstance) : ℕ := w.g.n * maxDeg w.g

include ha hwake in
/-- **Before the round `n Δ`, every agent is on its walk.** -/
theorem run_eq : ∀ t, t ≤ Tm w → ∀ i,
    (run axes mapAlg w t i).pos = cw w.g (tcol w.g) (maxDeg w.g) (w.start i) t ∧
      (run axes mapAlg w t i).hist.length = t ∧ (run axes mapAlg w t i).stopped = false
  | 0, _, i => ⟨rfl, rfl, rfl⟩
  | t + 1, ht, i => by
    obtain ⟨h1, h2, h3⟩ := run_eq t (by omega) i
    rw [run_succ_of_awake axes mapAlg w t i (by rw [hwake]; omega) h3]
    obtain ⟨M, hM, hMg⟩ := know_toGraph ha w i
    set e := (run axes mapAlg w t i).entry
    set hh := (run axes mapAlg w t i).hist ++ [viewAt axes mapAlg w (pos axes mapAlg w t) i e]
    have hlast : hh.getLast? = some (viewAt axes mapAlg w (pos axes mapAlg w t) i e) := by
      simp [hh]
    have hlen : hh.length - 1 = t := by simp [hh, h2]
    have hlab : (viewAt axes mapAlg w (pos axes mapAlg w t) i e).label - 1 =
        (run axes mapAlg w t i).pos.val := by
      show labelOf axes.nodeIds _ - 1 = _
      rw [ha.ids]; simp [labelOf, pos]
    have hact : mapAlg.act (know axes w i) hh =
        portAct w.g (tcol w.g) (t % maxDeg w.g) (run axes mapAlg w t i).pos.val := by
      show mapAct (know axes w i) hh = _
      unfold mapAct
      rw [hM, hlast]
      simp only
      rw [hlen, hlab, hMg, mapRule, if_pos (by unfold Tm at ht; omega)]
    obtain ⟨p1, p2, p3⟩ := applyAct_portAct w.g (tcol w.g) (t % maxDeg w.g)
      (run axes mapAlg w t i).pos e hh
    rw [hact]
    refine ⟨?_, by rw [p2]; simp [hh, h2], p3⟩
    rw [p1, h1]; rfl

include ha hwake in
/-- In the round `n Δ` every agent stops. -/
theorem run_Tm_succ (i : Fin w.k) :
    (run axes mapAlg w (Tm w + 1) i).pos = cw w.g (tcol w.g) (maxDeg w.g) (w.start i) (Tm w) ∧
      (run axes mapAlg w (Tm w + 1) i).stopped = true := by
  obtain ⟨h1, h2, h3⟩ := run_eq ha w hwake (Tm w) le_rfl i
  rw [run_succ_of_awake axes mapAlg w _ i (by rw [hwake]; omega) h3]
  obtain ⟨M, hM, hMg⟩ := know_toGraph ha w i
  set e := (run axes mapAlg w (Tm w) i).entry
  set hh := (run axes mapAlg w (Tm w) i).hist ++
    [viewAt axes mapAlg w (pos axes mapAlg w (Tm w)) i e]
  have hlast : hh.getLast? = some (viewAt axes mapAlg w (pos axes mapAlg w (Tm w)) i e) := by
    simp [hh]
  have hlen : hh.length - 1 = Tm w := by simp [hh, h2]
  have hact : mapAlg.act (know axes w i) hh = .stop := by
    show mapAct (know axes w i) hh = _
    unfold mapAct
    rw [hM, hlast]
    simp only
    rw [hlen, hMg, mapRule, if_neg (by unfold Tm; omega)]
  rw [hact]
  exact ⟨h1, rfl⟩

variable (hc : ColOk w.g (maxDeg w.g) (tcol w.g)) (hd : 0 < maxDeg w.g)
  (ht : (graphOf w.g).IsAcyclic)

include ha hwake in
theorem pos_eq (t : ℕ) (i : Fin w.k) :
    pos axes mapAlg w t i =
      if t ≤ Tm w then cw w.g (tcol w.g) (maxDeg w.g) (w.start i) t
      else cw w.g (tcol w.g) (maxDeg w.g) (w.start i) (Tm w) := by
  split_ifs with h
  · exact (run_eq ha w hwake t h i).1
  · unfold pos
    obtain ⟨s, rfl⟩ : ∃ s, t = Tm w + 1 + s := ⟨t - (Tm w + 1), by omega⟩
    rw [run_add_of_stopped axes mapAlg w _ i (run_Tm_succ ha w hwake i).2 s]
    exact (run_Tm_succ ha w hwake i).1

include ha hw hwake hc hd ht in
/-- **Tree-Exploration solves the instance**, and no agent moves after the round `n Δ`. -/
theorem map_solves : Solves axes mapAlg w ∧ SettledBy axes mapAlg w (Tm w) := by
  have hfull := fun ρ => cw_full ρ ht hw.1 hw.2.1 hc hd
  have hhome : ∀ i, cw w.g (tcol w.g) (maxDeg w.g) (w.start i) (Tm w) = w.start i :=
    fun i => (hfull (w.start i)).1
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro t i j hij
    rw [pos_eq ha w hwake, pos_eq ha w hwake]
    split_ifs
    · exact fun h => hij (hw.2.2.1 (cw_injective hw.1 hc t h))
    · rw [hhome, hhome]; exact fun h => hij (hw.2.2.1 h)
  · unfold Covers; rw [ha.cov]
    intro i v
    obtain ⟨o, ho, hov⟩ := (hfull (w.start i)).2 v
    exact ⟨o, by rw [pos_eq ha w hwake, if_pos (by unfold Tm; omega), hov]⟩
  · intro i
    refine ⟨Tm w + 1, (run_Tm_succ ha w hwake i).2, fun _ => ?_⟩
    unfold pos; rw [(run_Tm_succ ha w hwake i).1, hhome]
  · have hl : lastWake w = 0 :=
      Nat.eq_zero_of_le_zero (Finset.sup_le fun j _ => by rw [hwake])
    intro i s
    rw [hl, zero_add, pos_eq ha w hwake, pos_eq ha w hwake, if_pos le_rfl]
    split_ifs with h
    · rw [show s = 0 by omega, add_zero]
    · rfl

end Run

/-! ## The rows -/

/-- In a well-formed tree instance with at least two nodes, the largest degree is positive and
the chosen colouring is a port colouring with `Δ` colours. -/
theorem tree_facts (axes : CFAxes) (htop : axes.topology = .tree) (w : CFInstance)
    (hw : WellFormed axes w) (hn : 2 ≤ w.g.n) :
    ColOk w.g (maxDeg w.g) (tcol w.g) ∧ 0 < maxDeg w.g ∧ (graphOf w.g).IsAcyclic := by
  have htree : ∑ v, w.g.deg v + 2 = 2 * w.g.n := by
    have := hw.2.2.2.2.2.2; rw [htop] at this; exact this
  have hac := graphOf_isAcyclic w.g hw.1 hw.2.1 htree
  have hex := tree_colouring w.g hw.1 hw.2.1 hac (by omega)
  refine ⟨?_, ?_, hac⟩
  · unfold tcol; rw [dif_pos hex]; exact Classical.choose_spec hex
  · by_contra h0
    have hz : ∀ v, w.g.deg v = 0 := fun v => by have := deg_le_maxDeg w.g v; omega
    simp only [hz, Finset.sum_const_zero, zero_add] at htree
    omega

theorem mapAxes_map_trees : MapAxes axes_map_trees := ⟨rfl, rfl, rfl⟩

/-- **Row `map-trees`, upper bound `n Δ`** [Czyzowicz2017Collisionfree, Proposition 3.1]:
*Tree-Exploration* solves every instance on a labelled tree, with a map, and no agent moves
after the round `n Δ`. -/
theorem obligation_Czyzowicz2017Collisionfree_map_trees_0 :
    Claims.collision_free_exploration.obligation_Czyzowicz2017Collisionfree_map_trees_0
      model_map_trees model_map_trees_assumptions := by
  classical
  let alg : model_map_trees.Algo := ⟨mapAlg, mapAlg_admissible _⟩
  have key : ∀ w : model_map_trees.World,
      Solves axes_map_trees mapAlg w.1 ∧ SettledBy axes_map_trees mapAlg w.1 (Tm w.1) := by
    intro w
    have hn : 2 ≤ w.1.g.n := by
      have := w.2.2.2.2.1; exact this.1.trans this.2
    obtain ⟨hc, hd, ht⟩ := tree_facts axes_map_trees rfl w.1 w.2 hn
    exact map_solves mapAxes_map_trees w.1 w.2 (w.2.2.2.2.2.2.1 rfl) hc hd ht
  refine ⟨alg, 0, ⟨?_, trivial, trivial, ⟨fun w _ => ?_, fun w _ => ⟨_, (key w).2⟩⟩,
    fun w _ => (key w).1⟩⟩
  · exact ⟨⟨starInst 2, starInst_wf _ rfl (Or.inl rfl) 2 le_rfl⟩, trivial, trivial⟩
  · exact time_le_of_settledBy axes_map_trees mapAlg w.1 (key w).2

/-- **Row `map-trees`, `n Δ` is optimal** [Czyzowicz2017Collisionfree, Theorem 3.2]: the upper
bound, with the lower bound `Ω(n Δ)` of the stars (`Labelled`). -/
theorem obligation_optimal_time_map_trees :
    Claims.collision_free_exploration.obligation_optimal_time_map_trees
      model_map_trees model_map_trees_assumptions :=
  ⟨obligation_Czyzowicz2017Collisionfree_map_trees_0,
    Labelled.obligation_lb_Czyzowicz2017Collisionfree_map_trees_0⟩

end MobilityMatters.Survey.CollisionFreeExploration.MapTrees
