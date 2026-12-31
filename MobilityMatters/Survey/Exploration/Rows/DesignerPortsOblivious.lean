module

public import MobilityMatters.Survey.Exploration.Models.DesignerPorts
public import MobilityMatters.Formalization.Bound.Exploration.DesignerPorts
public import MobilityMatters.Survey.Exploration.Lemmas.DesignerPortsTree
public import MobilityMatters.Techniques.GraphInstances.PathInstance
public import Mathlib.GroupTheory.Perm.Cycle.Basic
public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Ring.Parity

@[expose] public section

/-!
# Periodic exploration with designer ports by an oblivious agent, period `≤ 4n − 2`
([Kosowski2012Decomposition] Theorem 3; hub task 7363)

Pages are those of the journal version (Algorithmica 63, pp. 26-38).  Over the generated model
`model_designer_ports` (`Assemble/GraphAgents/DesignerPorts.lean`): an algorithm is a port
labelling chosen by the designer and a Mealy automaton, the time is the **period** (the length of
the cycle of the configurations, maximised over the start node), the memory `⌈log₂ #states⌉` bits.

**The agent** (§1.1, p. 27) has one state and follows the right-hand rule: it enters through port
`i` and leaves through port `i + 1` modulo the degree (`oblAuto`).

**From arcs to ports** (Theorem 1, p. 31, which the paper cites from [Czyzowicz2012Periodic]).
Let `A` be a set of arcs with as many arcs into each node as out of it, such that a node where the
two sets of neighbours agree has all its edges in `A` in both directions (properties A and B), and
the edges taken in both directions connect all nodes (property C).  Then each node has a cyclic
order of its neighbours that sends entries in `A` to exits in `A` (`exists_cyc`).  Among all such
orders take one with a longest cycle of the arc map inside `A`.  If it missed a node, a double edge
`v w` would leave it, and moving `w` in the order at `v` would give a longer cycle (`merge_three`,
`exists_tour`).  So one cycle of at most `|A|` arcs enters every node.

**The arcs** (§3, Theorem 2, pp. 31-35).  `A` holds a spanning tree in both directions, `2(n − 1)`
arcs, and in the rest `K` of the graph a multigraph with at most `2n` edges (`Split.card_EB`),
whose single edges are oriented so that each node has as many arcs in as out (`exists_orient`).
The multigraph: a spanning forest of `K` with the fewest tree-saturated nodes, stars outside the
forest that cover all other nodes, and each forest edge taken 0, 1 or 2 times by parity.  A star
edge whose two ends have tree-saturated parents may be dropped, which is decided by decreasing
height (`exists_drop`, steps (c) and (d) of p. 34).  Every node pays at most 2 (Lemmas 5 and 6).

| source | Lean name | status |
|---|---|---|
| [Kosowski2012Decomposition] Thm 3, p. 36: period `≤ 4n − 2`, oblivious agent (`0` bits) | `obligation_Kosowski2012Decomposition_designer_ports_3` | PROVED |
| Thm 1, p. 31, for the oriented form of the multigraph | `exists_cyc`, `exists_tour` | PROVED |
| orientation of the single edges | `exists_orient` | PROVED |
| the rooted spanning forest and the exchanges of Figs 2-4 | `Forest`, `Forest.exch`, `MinF.exchange`, `MinF.double` | DEFINED / PROVED |
| Lemma 1, p. 32, and the last case of Lemma 2, p. 33 | contained in `MinF.exchange` and `MinF.no_two` as far as needed | NOT STATED separately |
| Lemma 2, p. 33, for two leaves of a star; Lemma 3, p. 34 | `MinF.no_two`, `MinF.pair` | PROVED |
| Algorithm 1, p. 32, and steps (a)-(d), p. 34 | `exists_stars`, `exists_drop`, `exists_split` | PROVED |
| Lemma 4, p. 35 (properties A' and B') | `Split.J_even`, `Split.B_sat` | PROVED |
| Lemmas 5 and 6, Thm 2, pp. 31, 35: at most `2n` edges | `Split.card_L`, `Split.card_EB` | PROVED |
| the arc set, at most `4n − 2` arcs | `exists_arcs` | PROVED |
| the labelling and the run in the model | `cycPG`, `oblPorts`, `obl`, `cycle_bound_explores` | DEFINED / PROVED |
| non-vacuity: an admitted instance (two-node path) | `path_admitted` | PROVED |
| Thm 4, p. 36 (polynomial time for the labelling); Thm 5, p. 37 (tightness of the method) | — | NOT STATED |

**Hypotheses.**  The row has none beyond the model's admitted instances (one agent, a connected
graph).  `exists_arcs` and `exists_lab` need a connected graph with at least two nodes; on the
one-node graph the agent stays and the cycle has length `1 ≤ 2` (`one_node`).

**Differences from the source.**  The forest minimises the number of tree-saturated nodes and then
the sum of their heights, the potential of §5.1 (p. 36), instead of the order of p. 32; the last
case of Lemma 2 therefore uses the double exchange of Fig. 4 (`MinF.double`).  The multigraph is
built for the whole of `K` at once, with one tree per component.  The model starts the agent
without an entry port; the ports are counted from a neighbour on the exploration cycle, so the
first move, through port `0`, enters the cycle from every start node.  The bound is a counting
argument over the arcs of the run, not a charge built into the model.
-/

noncomputable section

open Classical

namespace MobilityMatters.Survey.Exploration.Rows.DesignerPortsOblivious

open MobilityMatters.Survey.Exploration.DesignerPortsIlcinkas
open MobilityMatters.Formalization
open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Assemble.GraphAgents.Compose
open MobilityMatters.Assemble.GraphAgents.DesignerPorts
open MobilityMatters.Survey.Exploration.Models

/-! ## Merging cycles of a permutation -/

section Merge

variable {α : Type*} [Finite α]

omit [Finite α] in
theorem app_inv (f : Equiv.Perm α) (x : α) : f (f⁻¹ x) = x := f.apply_symm_apply x

/-- A property that holds at `c` and passes along `g` until `y` holds at `y`, when `y` is on the
cycle of `c`. -/
theorem reach {g : Equiv.Perm α} {c y : α} (h : g.SameCycle c y) (R : α → Prop) (hc : R c)
    (hR : ∀ c, R c → c ≠ y → R (g c)) : R y := by
  obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
  induction n generalizing c with
  | zero => exact hn ▸ hc
  | succ n ih =>
    by_cases hcy : c = y
    · exact hcy ▸ hc
    · rw [pow_succ, Equiv.Perm.mul_apply] at hn
      exact ih ⟨n, by rw [zpow_natCast]; exact hn⟩ (hR c hc hcy) hn

/-- Exchanging the images of `x` and `y` of two cycles makes one cycle of them. -/
theorem merge_two {g g' : Equiv.Perm α} {x y : α} (hne : ¬ g.SameCycle x y) (hx : g' x = g y)
    (hy : g' y = g x) (ho : ∀ c, c ≠ x → c ≠ y → g' c = g c) :
    g'.SameCycle x y ∧ ∀ c, g.SameCycle x c → g'.SameCycle x c := by
  have h1 : g'.SameCycle x y := by
    refine (reach (g := g) (c := g y) (y := y)
      (Equiv.Perm.sameCycle_apply_left.mpr (Equiv.Perm.SameCycle.refl _ _))
      (fun c => g'.SameCycle x c ∧ g.SameCycle y c) ⟨?_, ?_⟩ ?_).1
    · rw [← hx]; exact Equiv.Perm.sameCycle_apply_right.mpr (Equiv.Perm.SameCycle.refl _ _)
    · exact Equiv.Perm.sameCycle_apply_right.mpr (Equiv.Perm.SameCycle.refl _ _)
    · rintro c ⟨hc, hc'⟩ hcy
      have hcx : c ≠ x := by rintro rfl; exact hne hc'.symm
      exact ⟨by rw [← ho c hcx hcy]; exact Equiv.Perm.sameCycle_apply_right.mpr hc,
        Equiv.Perm.sameCycle_apply_right.mpr hc'⟩
  refine ⟨h1, fun c hc => (reach hc (fun c => g'.SameCycle x c ∧ g.SameCycle x c)
    ⟨Equiv.Perm.SameCycle.refl _ _, Equiv.Perm.SameCycle.refl _ _⟩ ?_).1⟩
  rintro c ⟨hc, hc'⟩ -
  refine ⟨?_, Equiv.Perm.sameCycle_apply_right.mpr hc'⟩
  by_cases hcx : c = x
  · rw [hcx, ← hy]; exact Equiv.Perm.sameCycle_apply_right.mpr h1
  · have hcy : c ≠ y := by rintro rfl; exact hne hc'
    rw [← ho c hcx hcy]; exact Equiv.Perm.sameCycle_apply_right.mpr hc

/-- Rotating the images of three points `x`, `y`, `z`, with `y` and `z` off the cycle of `x`,
keeps the whole cycle of `x` in the new cycle of `x`. -/
theorem merge_three {g g' : Equiv.Perm α} {x y z : α} (hxy : ¬ g.SameCycle x y)
    (hxz : ¬ g.SameCycle x z) (hx : g' x = g z) (hy : g' y = g x) (hz : g' z = g y)
    (ho : ∀ c, c ≠ x → c ≠ y → c ≠ z → g' c = g c) :
    ∀ c, g.SameCycle x c → g'.SameCycle x c := by
  have h1 : g'.SameCycle x y := by
    by_contra h
    let R : α → Prop := fun c => g'.SameCycle x c ∧ ¬ g.SameCycle x c
    have hz0 : R (g z) := ⟨by
      rw [← hx]; exact Equiv.Perm.sameCycle_apply_right.mpr (Equiv.Perm.SameCycle.refl _ _),
      fun hc => hxz (Equiv.Perm.sameCycle_apply_right.mp hc)⟩
    have hR : ∀ c, R c → R (g c) := by
      rintro c ⟨hc, hc'⟩
      by_cases hcz : c = z
      · rw [hcz]; exact hz0
      have hcx : c ≠ x := by rintro rfl; exact hc' (Equiv.Perm.SameCycle.refl _ _)
      have hcy : c ≠ y := by rintro rfl; exact h hc
      exact ⟨by rw [← ho c hcx hcy hcz]; exact Equiv.Perm.sameCycle_apply_right.mpr hc,
        fun hc => hc' (Equiv.Perm.sameCycle_apply_right.mp hc)⟩
    have hz1 : R z := reach (Equiv.Perm.sameCycle_apply_left.mpr (Equiv.Perm.SameCycle.refl _ _))
      R hz0 (fun c hc _ => hR c hc)
    have hy0 : R (g y) := ⟨by rw [← hz]; exact Equiv.Perm.sameCycle_apply_right.mpr hz1.1,
      fun hc => hxy (Equiv.Perm.sameCycle_apply_right.mp hc)⟩
    exact h (reach (Equiv.Perm.sameCycle_apply_left.mpr (Equiv.Perm.SameCycle.refl _ _))
      R hy0 (fun c hc _ => hR c hc)).1
  refine fun c hc => (reach hc (fun c => g'.SameCycle x c ∧ g.SameCycle x c)
    ⟨Equiv.Perm.SameCycle.refl _ _, Equiv.Perm.SameCycle.refl _ _⟩ ?_).1
  rintro c ⟨hc, hc'⟩ -
  refine ⟨?_, Equiv.Perm.sameCycle_apply_right.mpr hc'⟩
  by_cases hcx : c = x
  · rw [hcx, ← hy]; exact Equiv.Perm.sameCycle_apply_right.mpr h1
  · have hcy : c ≠ y := by rintro rfl; exact hxy hc'
    have hcz : c ≠ z := by rintro rfl; exact hxz hc'
    rw [← ho c hcx hcy hcz]; exact Equiv.Perm.sameCycle_apply_right.mpr hc

/-- The rotation of three points. -/
def rot (x w z : α) : Equiv.Perm α := Equiv.swap x w * Equiv.swap x z

omit [Finite α] in
theorem rot_spec {x w z : α} (hxw : x ≠ w) (hxz : x ≠ z) (hwz : w ≠ z) :
    rot x w z x = z ∧ rot x w z w = x ∧ rot x w z z = w ∧
      ∀ c, c ≠ x → c ≠ w → c ≠ z → rot x w z c = c := by
  unfold rot
  refine ⟨?_, ?_, ?_, fun c h1 h2 h3 => ?_⟩
  · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hxz.symm hwz.symm]
  · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hxw.symm hwz, Equiv.swap_apply_right]
  · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_right, Equiv.swap_apply_left]
  · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h1 h3, Equiv.swap_apply_of_ne_of_ne h1 h2]

/-- In a cyclic order, `w` (whose predecessor is `z`) can be moved right after `x`. -/
theorem cyc_move {f : Equiv.Perm α} {s : Set α} (hf : f.IsCycleOn s) {x w z : α} (hx : x ∈ s)
    (hw : w ∈ s) (hz : z ∈ s) (hfz : f z = w) (hxw : x ≠ w) (hxz : x ≠ z) (hwz : w ≠ z) :
    (f * rot x w z).IsCycleOn s := by
  obtain ⟨r1, r2, r3, r4⟩ := rot_spec hxw hxz hwz
  have e1 : (f * rot x w z) x = w := by rw [Equiv.Perm.mul_apply, r1, hfz]
  have e2 : (f * rot x w z) w = f x := by rw [Equiv.Perm.mul_apply, r2]
  have e4 : ∀ c, c ≠ x → c ≠ w → c ≠ z → (f * rot x w z) c = f c := fun c h1 h2 h3 => by
    rw [Equiv.Perm.mul_apply, r4 c h1 h2 h3]
  have hbij : Set.BijOn (f * rot x w z) s s := by
    unfold rot
    exact hf.1.comp ((Equiv.bijOn_swap hx hw).comp (Equiv.bijOn_swap hx hz))
  set f' := f * rot x w z with hf'
  have hall : ∀ a ∈ s, a = w ∨ f'.SameCycle (f w) a := by
    intro a ha
    refine reach (g := f) (c := f w) (Equiv.Perm.sameCycle_apply_left.mpr (hf.2 hw ha))
      (fun c => c = w ∨ f'.SameCycle (f w) c) (Or.inr (Equiv.Perm.SameCycle.refl _ _)) ?_
    intro c hc _
    by_cases hcw : c = w
    · rw [hcw]; exact Or.inr (Equiv.Perm.SameCycle.refl _ _)
    have hc := hc.resolve_left hcw
    by_cases hcx : c = x
    · right
      rw [hcx, ← e2, ← e1, Equiv.Perm.sameCycle_apply_right, Equiv.Perm.sameCycle_apply_right, e1,
        ← hcx]
      exact hc
    by_cases hcz : c = z
    · left; rw [hcz, hfz]
    · right; rw [← e4 c hcx hcw hcz]; exact Equiv.Perm.sameCycle_apply_right.mpr hc
  have hall' : ∀ a ∈ s, f'.SameCycle (f w) a := by
    intro a ha
    rcases hall a ha with h | h
    · rw [h]
      have := (hall x hx).resolve_left hxw
      have h2 := Equiv.Perm.sameCycle_apply_right.mpr this
      rwa [e1] at h2
    · exact h
  exact ⟨hbij, fun a ha b hb => (hall' a ha).symm.trans (hall' b hb)⟩

end Merge

/-! ## A cyclic order that sends the entries to the exits -/

section Cyclic

variable {V : Type*} [Fintype V]

theorem grow_two (f : Equiv.Perm V) {a x y : V} (hx : f.SameCycle a x) (hy : ¬ f.SameCycle a y) :
    (Finset.univ.filter (f.SameCycle a)).card <
      (Finset.univ.filter ((f * Equiv.swap x y).SameCycle a)).card := by
  have hne : ¬ f.SameCycle x y := fun h => hy (hx.trans h)
  obtain ⟨h1, h2⟩ := merge_two (g := f) (g' := f * Equiv.swap x y) hne
    (by rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left])
    (by rw [Equiv.Perm.mul_apply, Equiv.swap_apply_right])
    (fun c h h' => by rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h h'])
  have ha := (h2 a hx.symm).symm
  refine Finset.card_lt_card ⟨fun c hc => ?_, fun hsub => ?_⟩
  · rw [Finset.mem_filter] at hc ⊢
    exact ⟨hc.1, ha.trans (h2 c (hx.symm.trans hc.2))⟩
  · have := hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ y, ha.trans h1⟩)
    exact hy (Finset.mem_filter.mp this).2

/-- The class of a neighbour: entry (exit), other neighbour, no neighbour. -/
def col (N I : Finset V) (u : V) : ℕ := if u ∈ I then 0 else if u ∈ N then 1 else 2

/-- **A cyclic order of `N` that sends `I` onto `O`** exists when `I` and `O` have the same size
and are different or all of `N` (the local half of Theorem 1, p. 31). -/
theorem exists_cyc (N I O : Finset V) (hI : I ⊆ N) (hO : O ⊆ N) (hc : I.card = O.card)
    (hs : I = O → I = N) :
    ∃ f : Equiv.Perm V, f.IsCycleOn (N : Set V) ∧ ∀ u ∈ N, (u ∈ I ↔ f u ∈ O) := by
  rcases I.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · have hO0 : O = ∅ := Finset.card_eq_zero.mp (by rw [← hc]; rfl)
    have hN := hs hO0.symm
    subst hN
    exact ⟨1, by simp, by simp⟩
  have hfib : ∀ c, Nonempty ({u // col N I u = c} ≃ {u // col N O u = c}) := by
    intro c
    refine ⟨Fintype.equivOfCardEq ?_⟩
    rw [Fintype.card_subtype, Fintype.card_subtype]
    rcases c with _ | _ | c
    · have h : ∀ S : Finset V, Finset.univ.filter (fun u => col N S u = 0) = S := by
        intro S; ext u; rw [Finset.mem_filter]; simp only [col, Finset.mem_univ, true_and]
        split_ifs <;> simp_all
      rw [h, h, hc]
    · have h : ∀ S : Finset V, Finset.univ.filter (fun u => col N S u = 0 + 1) = N \ S := by
        intro S; ext u; rw [Finset.mem_filter, Finset.mem_sdiff]; simp only [col, Finset.mem_univ, true_and]
        split_ifs <;> simp_all
      rw [h, h, Finset.card_sdiff_of_subset hI, Finset.card_sdiff_of_subset hO, hc]
    · congr 1
      ext u
      rw [Finset.mem_filter, Finset.mem_filter]
      simp only [col, Finset.mem_univ, true_and]
      have h1 := @hI u
      have h2 := @hO u
      split_ifs <;> simp_all
  let P : Equiv.Perm V → Prop := fun f => ∀ u, col N O (f u) = col N I u
  have hP0 : ∃ f, P f := ⟨Equiv.ofFiberEquiv (fun c => (hfib c).some),
    fun u => Equiv.ofFiberEquiv_map _ u⟩
  have : Nonempty {f // P f} := ⟨⟨hP0.choose, hP0.choose_spec⟩⟩
  obtain ⟨⟨f, hf⟩, hmax⟩ := Finite.exists_max
    (fun f : {f // P f} => (Finset.univ.filter (f.1.SameCycle a)).card)
  have key : ∀ x y, col N I x = col N I y → f.SameCycle a x → f.SameCycle a y := by
    intro x y hxy hx
    by_contra hy
    have hP' : P (f * Equiv.swap x y) := by
      intro u
      rw [Equiv.Perm.mul_apply, hf]
      by_cases h1 : u = x
      · rw [h1, Equiv.swap_apply_left, hxy]
      by_cases h2 : u = y
      · rw [h2, Equiv.swap_apply_right, hxy]
      · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
    exact absurd (hmax ⟨_, hP'⟩) (not_le.mpr (grow_two f hx hy))
  have c0 : ∀ S : Finset V, ∀ u, col N S u = 0 ↔ u ∈ S := by
    intro S u; unfold col; split_ifs <;> simp_all
  have c1 : ∀ S : Finset V, S ⊆ N → ∀ u, col N S u ≤ 1 ↔ u ∈ N := by
    intro S hS u; have := @hS u; unfold col; split_ifs <;> simp_all
  have hfI : ∀ u, u ∈ I ↔ f u ∈ O := fun u => by rw [← c0 I, ← c0 O, hf]
  have hfN : ∀ u, u ∈ N ↔ f u ∈ N := fun u => by rw [← c1 I hI, ← c1 O hO, hf]
  have hIa : ∀ u ∈ I, f.SameCycle a u := fun u hu =>
    key a u (by rw [(c0 I a).mpr ha, (c0 I u).mpr hu]) (Equiv.Perm.SameCycle.refl _ _)
  have hall : ∀ u ∈ N, f.SameCycle a u := by
    intro u hu
    by_contra hau
    have huI : u ∉ I := fun h => hau (hIa u h)
    have hCI : ∀ c, f.SameCycle a c → c ∈ I := by
      intro c hc
      by_contra hcI
      have hcN : c ∈ N := reach hc (fun c => c ∈ N) (hI ha) (fun c h _ => (hfN c).mp h)
      apply hau
      refine key c u ?_ hc
      simp [col, hcI, hcN, huI, hu]
    have hOI : O ⊆ I := by
      intro c hc
      have h1 : f⁻¹ c ∈ I := (hfI _).mpr (by rwa [app_inv])
      have h2 := Equiv.Perm.sameCycle_apply_right.mpr (hIa _ h1)
      rw [app_inv] at h2
      exact hCI c h2
    have := hs (Finset.eq_of_subset_of_card_le hOI hc.le).symm
    exact huI (this ▸ hu)
  refine ⟨f, ⟨⟨fun u hu => (hfN u).mp hu, f.injective.injOn, fun u hu => ?_⟩,
    fun x hx y hy => (hall x hx).symm.trans (hall y hy)⟩, fun u _ => hfI u⟩
  exact ⟨f⁻¹ u, (hfN _).mpr (by rw [app_inv]; exact hu),
    app_inv _ _⟩

end Cyclic

/-! ## The arc map and the tour ([Kosowski2012Decomposition] Theorem 1, p. 31) -/

section Tour

variable {V : Type*} [Fintype V]

/-- **The arc map** of cyclic orders `f v`: having entered `v` from `u`, leave to `f v u`. -/
def dn (f : V → Equiv.Perm V) : Equiv.Perm (V × V) where
  toFun p := (p.2, f p.2 p.1)
  invFun p := ((f p.1)⁻¹ p.2, p.1)
  left_inv p := by simp
  right_inv p := by simp

omit [Fintype V] in
theorem dn_apply (f : V → Equiv.Perm V) (u v : V) : dn f (u, v) = (v, f v u) := rfl

/-- Cyclic orders of the neighbours that map the arcs of `A` into a node to its arcs out. -/
structure Good (H : SimpleGraph V) (A : Finset (V × V)) (f : V → Equiv.Perm V) : Prop where
  cyc : ∀ v, (f v).IsCycleOn (nbrs H v : Set V)
  arc : ∀ u v, H.Adj u v → ((u, v) ∈ A ↔ (v, f v u) ∈ A)

variable {H : SimpleGraph V} {A : Finset (V × V)}

theorem Good.next {f : V → Equiv.Perm V} (h : Good H A f) {u v : V} (huv : H.Adj u v) :
    H.Adj v (f v u) :=
  (mem_nbrs H).mp ((h.cyc v).apply_mem_iff.mpr ((mem_nbrs H).mpr huv.symm))

theorem Good.orbit {f : V → Equiv.Perm V} (h : Good H A f) (hA : ∀ p ∈ A, H.Adj p.1 p.2)
    {d e : V × V} (hd : d ∈ A) (hde : (dn f).SameCycle d e) : e ∈ A :=
  reach hde (· ∈ A) hd (fun p hp _ => (h.arc p.1 p.2 (hA p hp)).mp hp)

/-- **The tour**: if the arcs of `A` whose reverse is in `A` connect all nodes, then for some
cyclic orders one cycle of the arc map stays in `A` and enters every node. -/
theorem exists_tour (hA : ∀ p ∈ A, H.Adj p.1 p.2) {f₀ : V → Equiv.Perm V} (h₀ : Good H A f₀)
    {d₀ : V × V} (hd₀ : d₀ ∈ A)
    (hK : ∀ S : V → Prop, (∃ a, S a) → (∀ a b, S a → (a, b) ∈ A → (b, a) ∈ A → S b) → ∀ x, S x) :
    ∃ f d, Good H A f ∧ d ∈ A ∧ ∀ x, ∃ u, (dn f).SameCycle d (u, x) := by
  have : Nonempty {q : (V → Equiv.Perm V) × (V × V) // Good H A q.1 ∧ q.2 ∈ A} :=
    ⟨⟨(f₀, d₀), h₀, hd₀⟩⟩
  obtain ⟨⟨⟨f, d⟩, hf, hd⟩, hmax⟩ := Finite.exists_max
    (fun q : {q : (V → Equiv.Perm V) × (V × V) // Good H A q.1 ∧ q.2 ∈ A} =>
      (Finset.univ.filter ((dn q.1.1).SameCycle q.1.2)).card)
  refine ⟨f, d, hf, hd, hK (fun x => ∃ u, (dn f).SameCycle d (u, x))
    ⟨d.2, d.1, Equiv.Perm.SameCycle.refl _ _⟩ ?_⟩
  rintro v w ⟨x, hxd⟩ hvw hwv
  by_contra hw
  simp only [not_exists] at hw
  have hXA : (x, v) ∈ A := hf.orbit hA hd hxd
  have hxv := hA _ hXA
  have hwN : w ∈ nbrs H v := (mem_nbrs H).mpr (hA _ hvw)
  have hxN : x ∈ nbrs H v := (mem_nbrs H).mpr hxv.symm
  set z := (f v)⁻¹ w with hzdef
  have hfz : f v z = w := app_inv _ _
  have hzN : z ∈ nbrs H v := (hf.cyc v).apply_mem_iff.mp (by rw [hfz]; exact hwN)
  have hZA : (z, v) ∈ A := (hf.arc z v ((mem_nbrs H).mp hzN).symm).mpr (by rw [hfz]; exact hvw)
  have nY : ¬ (dn f).SameCycle (x, v) (w, v) := by
    intro h
    have e : dn f ((f w)⁻¹ v, w) = (w, v) := by rw [dn_apply, app_inv]
    rw [← e, Equiv.Perm.sameCycle_apply_right] at h
    exact hw _ (hxd.trans h)
  have nZ : ¬ (dn f).SameCycle (x, v) (z, v) := by
    intro h
    have h2 := Equiv.Perm.sameCycle_apply_right.mpr h
    rw [dn_apply, hfz] at h2
    exact hw _ (hxd.trans h2)
  have hxw : x ≠ w := by rintro rfl; exact nY (Equiv.Perm.SameCycle.refl _ _)
  have hxz : x ≠ z := by intro h; rw [← h] at nZ; exact nZ (Equiv.Perm.SameCycle.refl _ _)
  have hwz : w ≠ z := by
    intro h
    rw [← h] at hfz
    exact (hf.cyc v).apply_ne ⟨x, hxN, w, hwN, hxw⟩ hwN hfz
  obtain ⟨r1, r2, r3, r4⟩ := rot_spec hxw hxz hwz
  set f' := Function.update f v (f v * rot x w z) with hf'
  have fv : f' v = f v * rot x w z := Function.update_self _ _ _
  have fo : ∀ u, u ≠ v → f' u = f u := fun u hu => Function.update_of_ne hu _ _
  have hgood : Good H A f' := by
    constructor
    · intro u
      by_cases hu : u = v
      · subst hu
        rw [fv]; exact cyc_move (hf.cyc u) hxN hwN hzN hfz hxw hxz hwz
      · rw [fo u hu]; exact hf.cyc u
    · intro u u' huu
      by_cases hu : u' = v
      · subst hu
        rw [fv, Equiv.Perm.mul_apply]
        by_cases h1 : u = x
        · rw [h1, r1, hfz]; exact ⟨fun _ => hvw, fun _ => hXA⟩
        by_cases h2 : u = w
        · rw [h2, r2]; exact ⟨fun _ => (hf.arc x u' hxv).mp hXA, fun _ => hwv⟩
        by_cases h3 : u = z
        · rw [h3, r3]; exact ⟨fun _ => (hf.arc w u' (hA _ hwv)).mp hwv, fun _ => hZA⟩
        · rw [r4 u h1 h2 h3]; exact hf.arc u u' huu
      · rw [fo u' hu]; exact hf.arc u u' huu
  have eX : dn f' (x, v) = dn f (z, v) := by
    rw [dn_apply, dn_apply, fv, Equiv.Perm.mul_apply, r1]
  have hm := merge_three (g := dn f) (g' := dn f') nY nZ eX
    (by rw [dn_apply, dn_apply, fv, Equiv.Perm.mul_apply, r2])
    (by rw [dn_apply, dn_apply, fv, Equiv.Perm.mul_apply, r3])
    (by
      rintro ⟨u, u'⟩ h1 h2 h3
      rw [dn_apply, dn_apply]
      by_cases hu : u' = v
      · subst hu
        rw [fv, Equiv.Perm.mul_apply, r4 u (fun h => h1 (by rw [h])) (fun h => h2 (by rw [h]))
          (fun h => h3 (by rw [h]))]
      · rw [fo u' hu])
  have hlt : (Finset.univ.filter ((dn f).SameCycle d)).card <
      (Finset.univ.filter ((dn f').SameCycle (x, v))).card := by
    refine Finset.card_lt_card ⟨fun c hc => ?_, fun hsub => ?_⟩
    · rw [Finset.mem_filter] at hc ⊢
      exact ⟨hc.1, hm c (hxd.symm.trans hc.2)⟩
    · have h1 : (dn f').SameCycle (x, v) (v, w) := by
        have := Equiv.Perm.sameCycle_apply_right.mpr (Equiv.Perm.SameCycle.refl (dn f') (x, v))
        rwa [eX, dn_apply, hfz] at this
      have := hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
      exact hw _ (Finset.mem_filter.mp this).2
  exact absurd (hmax ⟨(f', (x, v)), hgood, hXA⟩) (not_le.mpr hlt)

end Tour

/-! ## The orientation of an even graph -/

section Orient

variable {V : Type*} [Fintype V]

omit [Fintype V] in
/-- The elements of a set of even size can be paired. -/
theorem exists_pairing : ∀ (n : ℕ) (s : Finset V), s.card = 2 * n →
    ∃ τ : V → V, Function.Involutive τ ∧ (∀ u ∈ s, τ u ∈ s ∧ τ u ≠ u) ∧ ∀ u ∉ s, τ u = u := by
  intro n
  induction n with
  | zero =>
    intro s hs
    have : s = ∅ := Finset.card_eq_zero.mp (by omega)
    subst this
    exact ⟨id, fun _ => rfl, by simp, by simp⟩
  | succ n ih =>
    intro s hs
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < s.card)
    have hbe : b ∈ s.erase a := Finset.mem_erase.mpr ⟨hab.symm, hb⟩
    obtain ⟨τ, h1, h2, h3⟩ := ih ((s.erase a).erase b) (by
      rw [Finset.card_erase_of_mem hbe, Finset.card_erase_of_mem ha]; omega)
    have ha' : τ a = a := h3 a (by simp)
    have hb' : τ b = b := h3 b (by simp)
    have hna : ∀ u, u ≠ a → τ u ≠ a := fun u hu h => hu (by rw [← h1 u, h, ha'])
    have hnb : ∀ u, u ≠ b → τ u ≠ b := fun u hu h => hu (by rw [← h1 u, h, hb'])
    refine ⟨fun u => if u = a then b else if u = b then a else τ u, ?_, ?_, ?_⟩
    · intro u
      by_cases hua : u = a
      · simp [hua, hab.symm]
      by_cases hub : u = b
      · simp [hub, hab.symm]
      · simp [hua, hub, hna u hua, hnb u hub, h1 u]
    · intro u hu
      by_cases hua : u = a
      · simp [hua, hab.symm, hb]
      by_cases hub : u = b
      · simp [hub, hab.symm, hab, ha]
      · have := h2 u (by simp [hua, hub, hu])
        simp only [hua, hub, ite_false]
        exact ⟨Finset.mem_of_mem_erase (Finset.mem_of_mem_erase this.1), this.2⟩
    · intro u hu
      have hua : u ≠ a := by rintro rfl; exact hu ha
      have hub : u ≠ b := by rintro rfl; exact hu hb
      simp only [hua, hub, ite_false]
      exact h3 u (by simp [hu])

/-- **Eulerian orientation**: a graph whose degrees are all even has an orientation in which
every node has as many arcs in as out. -/
theorem exists_orient (J : SimpleGraph V) (he : ∀ v, Even (nbrs J v).card) :
    ∃ O : Finset (V × V), (∀ u v, (u, v) ∈ O → J.Adj u v) ∧
      (∀ u v, J.Adj u v → ((u, v) ∈ O ↔ (v, u) ∉ O)) ∧
      ∀ v, (Finset.univ.filter (fun u => (u, v) ∈ O)).card =
        (Finset.univ.filter (fun u => (v, u) ∈ O)).card := by
  have hp : ∀ v, ∃ τ : V → V, Function.Involutive τ ∧
      (∀ u ∈ nbrs J v, τ u ∈ nbrs J v ∧ τ u ≠ u) ∧ ∀ u ∉ nbrs J v, τ u = u := fun v => by
    obtain ⟨n, hn⟩ := he v
    exact exists_pairing n _ (by omega)
  choose τ t1 t2 _ using hp
  let F : Equiv.Perm (V × V) := dn (fun v => (t1 v).toPerm)
  have hF : ∀ u v, F (u, v) = (v, τ v u) := fun _ _ => rfl
  have hadj : ∀ u v, J.Adj u v → J.Adj v (τ v u) := fun u v h =>
    (mem_nbrs J).mp (t2 v u ((mem_nbrs J).mpr h.symm)).1
  have hrev : ∀ u v, F (τ v u, v) = (v, u) := fun u v => by rw [hF, t1 v u]
  have hno : ∀ n : ℕ, ∀ u v, J.Adj u v → (F ^ n) (u, v) ≠ (v, u) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro u v huv h
      rcases n with _ | _ | n
      · exact huv.ne (congrArg Prod.fst h)
      · rw [zero_add, pow_one, hF] at h
        exact (t2 v u ((mem_nbrs J).mpr huv.symm)).2 (congrArg Prod.snd h)
      · rw [pow_succ, pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hF, ← hrev u v] at h
        exact ih n (by omega) v (τ v u) (hadj u v huv) (F.injective h)
  let S : Setoid (V × V) := Equiv.Perm.SameCycle.setoid F
  let c : V × V → ℕ := fun p => (Fintype.equivFin (V × V) (Quotient.mk S p).out).val
  have hc1 : ∀ p q, F.SameCycle p q → c p = c q := by
    intro p q h
    have : Quotient.mk S p = Quotient.mk S q := Quotient.sound h
    simp only [c, this]
  have hc2 : ∀ p q, c p = c q → F.SameCycle p q := by
    intro p q h
    have h1 := (Fintype.equivFin (V × V)).injective (Fin.ext h)
    have h2 : Quotient.mk S p = Quotient.mk S q := by
      rw [← Quotient.out_eq (Quotient.mk S p), h1, Quotient.out_eq]
    exact Quotient.exact h2
  have hstep : ∀ u v, c (v, τ v u) = c (u, v) := fun u v =>
    (hc1 (u, v) (v, τ v u) (by
      rw [← hF u v]
      exact Equiv.Perm.sameCycle_apply_right.mpr (Equiv.Perm.SameCycle.refl _ _))).symm
  have hstep' : ∀ u v, c (τ v u, v) = c (v, u) := fun u v =>
    hc1 _ _ (by
      rw [← hrev u v]
      exact Equiv.Perm.sameCycle_apply_right.mpr (Equiv.Perm.SameCycle.refl _ _))
  let O : Finset (V × V) := Finset.univ.filter (fun p => J.Adj p.1 p.2 ∧ c p < c (p.2, p.1))
  have hO : ∀ u v, (u, v) ∈ O ↔ J.Adj u v ∧ c (u, v) < c (v, u) := fun u v => by simp [O]
  have hturn : ∀ u v, (u, v) ∈ O → (v, τ v u) ∈ O := by
    intro u v h
    rw [hO] at h ⊢
    rw [hstep, hstep']
    exact ⟨hadj u v h.1, h.2⟩
  have hback : ∀ u v, (v, u) ∈ O → (τ v u, v) ∈ O := by
    intro u v h
    rw [hO] at h ⊢
    rw [hstep, hstep']
    exact ⟨(hadj u v h.1.symm).symm, h.2⟩
  refine ⟨O, fun u v h => ((hO u v).mp h).1, fun u v huv => ?_, fun v => ?_⟩
  · have hne : c (u, v) ≠ c (v, u) := by
      intro h
      obtain ⟨n, hn⟩ := (hc2 _ _ h).exists_nat_pow_eq
      exact hno n u v huv hn
    rw [hO, hO]
    constructor
    · rintro ⟨-, h⟩ ⟨-, h'⟩; omega
    · intro h
      refine ⟨huv, ?_⟩
      by_contra h'
      exact h ⟨huv.symm, by omega⟩
  · refine Finset.card_nbij' (τ v) (τ v) ?_ ?_ (fun u _ => t1 v u) (fun u _ => t1 v u)
    · intro u hu
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hu ⊢
      exact hturn u v hu
    · intro u hu
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hu ⊢
      exact hback u v hu

omit [Fintype V] in
/-- A set of arcs without opposite pairs has at most as many arcs as a set `E` that holds each of
them in one of its directions. -/
theorem card_oriented (O E : Finset (V × V)) (h1 : ∀ p ∈ O, p.swap ∉ O)
    (h2 : ∀ p ∈ O, p ∈ E ∨ p.swap ∈ E) : O.card ≤ E.card := by
  refine Finset.card_le_card_of_injOn (fun p => if p ∈ E then p else p.swap) ?_ ?_
  · intro p hp
    by_cases h : p ∈ E
    · simp [h]
    · simpa [h] using (h2 p hp).resolve_left h
  · intro p hp q hq hpq
    by_cases h : p ∈ E <;> by_cases h' : q ∈ E <;> simp only [h, h', ite_true, ite_false] at hpq
    · exact hpq
    · exact absurd hp (by rw [hpq]; exact h1 q hq)
    · exact absurd hq (by rw [← hpq]; exact h1 p hp)
    · exact Prod.swap_injective hpq

end Orient

/-! ## Rooted spanning forests -/

section Forest

variable {V : Type*}

/-- **A rooted spanning forest** of `K`, one tree in each component: the parent map (a root is its
own parent) and the heights (the distance to the root in the tree). -/
structure Forest (K : SimpleGraph V) (par : V → V) (ht : V → ℕ) : Prop where
  root : ∀ v, ht v = 0 → par v = v
  adj : ∀ v, ht v ≠ 0 → K.Adj v (par v)
  step : ∀ v, ht v ≠ 0 → ht (par v) + 1 = ht v
  one : ∀ u v, ht u = 0 → ht v = 0 → K.Reachable u v → u = v

/-- `x` lies in the subtree of `v`. -/
def Sub (par : V → V) (v x : V) : Prop := ∃ k, par^[k] x = v

/-- `u v` is an edge of the forest. -/
def TA (par : V → V) (ht : V → ℕ) (u v : V) : Prop :=
  (ht u ≠ 0 ∧ par u = v) ∨ (ht v ≠ 0 ∧ par v = u)

/-- `v` is **tree-saturated** (p. 32): all its edges are in the forest. -/
def Satu (K : SimpleGraph V) (par : V → V) (ht : V → ℕ) (v : V) : Prop :=
  ∀ u, K.Adj v u → TA par ht v u

/-- An edge outside the forest. -/
def NT (K : SimpleGraph V) (par : V → V) (ht : V → ℕ) (u v : V) : Prop :=
  K.Adj u v ∧ ¬ TA par ht u v

/-- `v` has a tree-saturated parent. -/
def SP (K : SimpleGraph V) (par : V → V) (ht : V → ℕ) (v : V) : Prop :=
  ht v ≠ 0 ∧ Satu K par ht (par v)

theorem TA.symm {par : V → V} {ht : V → ℕ} {u v : V} (h : TA par ht u v) : TA par ht v u :=
  Or.symm h

theorem NT.symm {K : SimpleGraph V} {par : V → V} {ht : V → ℕ} {u v : V} (h : NT K par ht u v) :
    NT K par ht v u := ⟨h.1.symm, fun h' => h.2 h'.symm⟩

theorem NT.not_satu {K : SimpleGraph V} {par : V → V} {ht : V → ℕ} {u v : V}
    (h : NT K par ht u v) : ¬ Satu K par ht u := fun h' => h.2 (h' v h.1)

theorem Sub.refl (par : V → V) (v : V) : Sub par v v := ⟨0, rfl⟩

theorem Sub.trans {par : V → V} {u v x : V} (h : Sub par u v) (h' : Sub par v x) :
    Sub par u x := by
  obtain ⟨k, hk⟩ := h
  obtain ⟨k', hk'⟩ := h'
  exact ⟨k + k', by rw [Function.iterate_add_apply, hk', hk]⟩

theorem Sub.of_par {par : V → V} {v x : V} (h : Sub par v (par x)) : Sub par v x :=
  h.trans ⟨1, rfl⟩

theorem Sub.up {par : V → V} {v x : V} (h : Sub par v x) (hx : x ≠ v) : Sub par v (par x) := by
  obtain ⟨_ | k, hk⟩ := h
  · exact absurd hk hx
  · exact ⟨k, hk⟩

theorem Sub.comp {par : V → V} {u v x : V} (h : Sub par u x) (h' : Sub par v x) :
    Sub par u v ∨ Sub par v u := by
  obtain ⟨k, rfl⟩ := h
  obtain ⟨k', rfl⟩ := h'
  rcases Nat.le_total k k' with hk | hk
  · exact Or.inr ⟨k' - k, by rw [← Function.iterate_add_apply, Nat.sub_add_cancel hk]⟩
  · exact Or.inl ⟨k - k', by rw [← Function.iterate_add_apply, Nat.sub_add_cancel hk]⟩

theorem exists_closer {K : SimpleGraph V} {r v : V} (hr : K.Reachable r v) (h : K.dist r v ≠ 0) :
    ∃ u, K.Adj v u ∧ K.dist r u + 1 = K.dist r v := by
  obtain ⟨p, hp⟩ := hr.symm.exists_walk_length_eq_dist
  cases p with
  | nil => exact absurd K.dist_self h
  | cons e q =>
    rename_i u
    refine ⟨u, e, ?_⟩
    have h1 : K.dist u r ≤ q.length := SimpleGraph.dist_le q
    obtain ⟨q', hq'⟩ := (hr.trans e.reachable).exists_walk_length_eq_dist
    have h2 := SimpleGraph.dist_le (q'.concat e.symm)
    rw [SimpleGraph.Walk.length_concat, hq'] at h2
    rw [SimpleGraph.Walk.length_cons, SimpleGraph.dist_comm] at hp
    rw [SimpleGraph.dist_comm] at h1
    omega

/-- Every graph has a rooted spanning forest. -/
theorem exists_forest (K : SimpleGraph V) : ∃ par ht, Forest K par ht := by
  let rep : V → V := fun v => (K.connectedComponentMk v).exists_rep.choose
  have h1 : ∀ v, K.connectedComponentMk (rep v) = K.connectedComponentMk v := fun v =>
    (K.connectedComponentMk v).exists_rep.choose_spec
  have h2 : ∀ u v, K.Reachable u v → rep u = rep v := fun u v h => by
    have : K.connectedComponentMk u = K.connectedComponentMk v :=
      SimpleGraph.ConnectedComponent.sound h
    simp only [rep, this]
  have h3 : ∀ v, K.Reachable (rep v) v := fun v => SimpleGraph.ConnectedComponent.exact (h1 v)
  have h4 : ∀ v, ∃ u, (K.dist (rep v) v = 0 → u = v) ∧ (K.dist (rep v) v ≠ 0 →
      K.Adj v u ∧ K.dist (rep u) u + 1 = K.dist (rep v) v) := by
    intro v
    by_cases h : K.dist (rep v) v = 0
    · exact ⟨v, fun _ => rfl, fun h' => absurd h h'⟩
    · obtain ⟨u, hu, hu'⟩ := exists_closer (h3 v) h
      exact ⟨u, fun h' => absurd h' h, fun _ => ⟨hu, by rw [h2 u v hu.symm.reachable]; exact hu'⟩⟩
  choose par p1 p2 using h4
  refine ⟨par, fun v => K.dist (rep v) v, p1, fun v h => (p2 v h).1, fun v h => (p2 v h).2, ?_⟩
  intro u v hu hv huv
  have e1 := (h3 u).dist_eq_zero_iff.mp hu
  have e2 := (h3 v).dist_eq_zero_iff.mp hv
  rw [← e1, ← e2, h2 u v huv]

namespace Forest

variable {K : SimpleGraph V} {par : V → V} {ht : V → ℕ} (F : Forest K par ht)
include F

theorem ht_par (v : V) : ht (par v) = ht v - 1 := by
  by_cases h : ht v = 0
  · rw [F.root v h]; omega
  · have := F.step v h; omega

theorem ht_iter (k : ℕ) (x : V) : ht (par^[k] x) = ht x - k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', F.ht_par, ih]; omega

theorem sub_lt {v x : V} (h : Sub par v x) (hx : x ≠ v) : ht v < ht x := by
  obtain ⟨k, rfl⟩ := h
  have h1 : k ≠ 0 := by rintro rfl; exact hx rfl
  have h2 : ht x ≠ 0 := fun h => hx (Function.iterate_fixed (F.root x h) k).symm
  rw [F.ht_iter]; omega

theorem sub_le {v x : V} (h : Sub par v x) : ht v ≤ ht x := by
  by_cases hx : x = v
  · rw [hx]
  · exact (F.sub_lt h hx).le

theorem two {v x : V} (h : Sub par v x) (hx : x ≠ v) (hp : par x ≠ v) : ht v + 2 ≤ ht x := by
  have h1 := F.sub_lt (h.up hx) hp
  have h2 := F.ht_par x
  omega

/-- A parent is not a child. -/
theorem asymm {v : V} (h : ht v ≠ 0) (h' : ht (par v) ≠ 0) : par (par v) ≠ v := by
  intro e
  have h1 := F.step v h
  have h2 := F.step _ h'
  rw [e] at h2; omega

theorem par_ne {v : V} (h : ht v ≠ 0) : par v ≠ v := fun e => (F.adj v h).ne e.symm

theorem asymm' {v : V} (h : ht v ≠ 0) : par (par v) ≠ v := by
  by_cases h' : ht (par v) = 0
  · rw [F.root _ h']; exact F.par_ne h
  · exact F.asymm h h'

theorem reach_iter (k : ℕ) (x : V) : K.Reachable x (par^[k] x) := by
  induction k with
  | zero => exact SimpleGraph.Reachable.refl _
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    by_cases h : ht (par^[k] x) = 0
    · rw [F.root _ h]; exact ih
    · exact ih.trans (F.adj _ h).reachable

/-- The subtree of a root is its component. -/
theorem sub_root {r x y : V} (hr : ht r = 0) (hxy : K.Reachable x y) (h : Sub par r x) :
    Sub par r y := by
  obtain ⟨k, rfl⟩ := h
  refine ⟨ht y, F.one _ _ (by rw [F.ht_iter]; omega) hr ?_⟩
  exact (F.reach_iter _ _).symm.trans (hxy.symm.trans (F.reach_iter _ _))

theorem cover : ∀ (n : ℕ) (x : V), ht x = n → ∀ v, Sub par v x → x ≠ v →
    ∃ u, ht u ≠ 0 ∧ par u = v ∧ Sub par u x := by
  intro n
  induction n with
  | zero => intro x hx v h hv; have := F.sub_lt h hv; omega
  | succ n ih =>
    intro x hx v h hv
    by_cases hp : par x = v
    · exact ⟨x, by omega, hp, Sub.refl _ _⟩
    · obtain ⟨u, h1, h2, h3⟩ := ih (par x) (by rw [F.ht_par]; omega) v (h.up hv) hp
      exact ⟨u, h1, h2, h3.of_par⟩

theorem disj {u u' x : V} (h : ht u ≠ 0) (h' : ht u' ≠ 0) (hp : par u = par u')
    (hx : Sub par u x) (hx' : Sub par u' x) : u = u' := by
  obtain ⟨k, rfl⟩ := hx
  obtain ⟨k', rfl⟩ := hx'
  have h1 := F.step _ h
  have h2 := F.step _ h'
  rw [hp] at h1
  rw [F.ht_iter] at h h' h1 h2
  have : k = k' := by omega
  rw [this]

/-- Hanging the subtree of `v` below `w`. -/
theorem exch {v w : V} (hv : ht v ≠ 0) (hvw : K.Adj v w) (hs : ¬ Sub par v w) :
    Forest K (Function.update par v w)
      (fun x => if Sub par v x then ht x - ht v + (ht w + 1) else ht x) := by
  have hz : ∀ x, (if Sub par v x then ht x - ht v + (ht w + 1) else ht x) = 0 →
      ¬ Sub par v x ∧ ht x = 0 := by
    intro x hx
    split_ifs at hx with h
    exact ⟨h, hx⟩
  constructor
  · intro x hx
    obtain ⟨h1, h2⟩ := hz x hx
    have : x ≠ v := by rintro rfl; exact hv h2
    rw [Function.update_of_ne this, F.root x h2]
  · intro x hx
    by_cases hxv : x = v
    · rw [hxv, Function.update_self]; exact hvw
    · rw [Function.update_of_ne hxv]
      apply F.adj
      intro h0
      have : ¬ Sub par v x := fun h => by have := F.sub_lt h hxv; omega
      simp [this, h0] at hx
  · intro x hx
    by_cases hxv : x = v
    · rw [hxv, Function.update_self, ite_eq_right hs, ite_eq_left (Sub.refl _ _)]; omega
    · rw [Function.update_of_ne hxv]
      by_cases h : Sub par v x
      · rw [ite_eq_left h, ite_eq_left (h.up hxv)]
        have h1 := F.sub_lt h hxv
        have h2 := F.sub_le (h.up hxv)
        have h3 := F.ht_par x
        omega
      · rw [ite_eq_right h] at hx ⊢
        rw [ite_eq_right (fun h' => h h'.of_par)]
        exact F.step x hx
  · intro x y hx hy hxy
    exact F.one x y (hz x hx).2 (hz y hy).2 hxy

theorem exch_zero {v w : V} (hv : ht v ≠ 0) (x : V) :
    (if Sub par v x then ht x - ht v + (ht w + 1) else ht x) = 0 ↔ ht x = 0 := by
  split_ifs with h
  · have h1 := F.sub_le h
    have h2 : ht x ≠ 0 := by omega
    simp [h2]
  · rfl

/-- After hanging `v` below `w`, only `w` can become tree-saturated, and the old parent of `v` is
not. -/
theorem satu_exch {v w : V} {ht' : V → ℕ} (hv : ht v ≠ 0) (hw : w ≠ par v)
    (h0 : ∀ x, ht' x = 0 ↔ ht x = 0) {x : V} (hx : Satu K (Function.update par v w) ht' x) :
    x = w ∨ (Satu K par ht x ∧ x ≠ par v) := by
  by_cases hxw : x = w
  · exact Or.inl hxw
  right
  have hpv : Function.update par v w (par v) = par (par v) :=
    Function.update_of_ne (F.par_ne hv) _ _
  have hxp : x ≠ par v := by
    rintro rfl
    rcases hx v (F.adj v hv).symm with ⟨-, h⟩ | ⟨-, h⟩
    · rw [hpv] at h; exact F.asymm' hv h
    · rw [Function.update_self] at h; exact hw h
  have hxv : x ≠ v := by
    rintro rfl
    rcases hx _ (F.adj x hv) with ⟨-, h⟩ | ⟨-, h⟩
    · rw [Function.update_self] at h; exact hw h
    · rw [hpv] at h; exact F.asymm' hv h
  refine ⟨fun u hu => ?_, hxp⟩
  rcases hx u hu with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [Function.update_of_ne hxv] at h2
    exact Or.inl ⟨fun h => h1 ((h0 x).mpr h), h2⟩
  · have huv : u ≠ v := by
      rintro rfl
      rw [Function.update_self] at h2; exact hxw h2.symm
    rw [Function.update_of_ne huv] at h2
    exact Or.inr ⟨fun h => h1 ((h0 u).mpr h), h2⟩

end Forest

/-! ## A minimal forest and Lemmas 1-3 (pp. 32-34, with the potential of p. 36) -/

variable [Fintype V]

/-- The tree-saturated nodes. -/
def satS (K : SimpleGraph V) (par : V → V) (ht : V → ℕ) : Finset V :=
  Finset.univ.filter (Satu K par ht)

theorem mem_satS {K : SimpleGraph V} {par : V → V} {ht : V → ℕ} {v : V} :
    v ∈ satS K par ht ↔ Satu K par ht v := by
  unfold satS; rw [Finset.mem_filter]; simp

/-- **A minimal forest**: the fewest tree-saturated nodes, then the least sum of their heights
(the potential of §5.1, p. 36). -/
structure MinF (K : SimpleGraph V) (par : V → V) (ht : V → ℕ) : Prop where
  forest : Forest K par ht
  card_le : ∀ par' ht', Forest K par' ht' → (satS K par ht).card ≤ (satS K par' ht').card
  sum_le : ∀ par' ht', Forest K par' ht' → (satS K par' ht').card = (satS K par ht).card →
    ∑ v ∈ satS K par ht, ht v ≤ ∑ v ∈ satS K par' ht', ht' v

theorem exists_minF (K : SimpleGraph V) : ∃ par ht, MinF K par ht := by
  have h1 : ∃ n par ht, Forest K par ht ∧ (satS K par ht).card = n := by
    obtain ⟨par, ht, F⟩ := exists_forest K
    exact ⟨_, par, ht, F, rfl⟩
  have h2 : ∃ m par ht, Forest K par ht ∧ (satS K par ht).card = Nat.find h1 ∧
      ∑ v ∈ satS K par ht, ht v = m := by
    obtain ⟨par, ht, F, hc⟩ := Nat.find_spec h1
    exact ⟨_, par, ht, F, hc, rfl⟩
  obtain ⟨par, ht, F, hc, hm⟩ := Nat.find_spec h2
  refine ⟨par, ht, F, fun par' ht' F' => ?_, fun par' ht' F' hc' => ?_⟩
  · rw [hc]; exact Nat.find_min' h1 ⟨par', ht', F', rfl⟩
  · rw [hm]; exact Nat.find_min' h2 ⟨par', ht', F', hc'.trans hc, rfl⟩

namespace MinF

variable {K : SimpleGraph V} {par : V → V} {ht : V → ℕ} (M : MinF K par ht)
include M

theorem no_better {par' : V → V} {ht' : V → ℕ} (F' : Forest K par' ht') {p w : V}
    (hp : Satu K par ht p)
    (hs : ∀ x, Satu K par' ht' x → x = w ∨ (Satu K par ht x ∧ x ≠ p))
    (h : ¬ Satu K par' ht' w ∨ (ht w < ht p ∧ ¬ Satu K par ht w ∧ ∀ x, ht' x ≤ ht x)) :
    False := by
  have hp' := mem_satS.mpr hp
  have hsub : satS K par' ht' ⊆ insert w ((satS K par ht).erase p) := by
    intro x hx
    rcases hs x (mem_satS.mp hx) with h | ⟨h1, h2⟩
    · exact Finset.mem_insert.mpr (Or.inl h)
    · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨h2, mem_satS.mpr h1⟩)
  have hce := Finset.card_erase_of_mem hp'
  have hpos := Finset.card_pos.mpr ⟨p, hp'⟩
  have hle := M.card_le _ _ F'
  rcases h with h | ⟨h1, h2, h3⟩
  · have : satS K par' ht' ⊆ (satS K par ht).erase p := by
      intro x hx
      rcases Finset.mem_insert.mp (hsub hx) with h' | h'
      · exact absurd (mem_satS.mp hx) (h' ▸ h)
      · exact h'
    have := Finset.card_le_card this
    omega
  · have hw : w ∉ (satS K par ht).erase p := fun h => h2 (mem_satS.mp (Finset.mem_of_mem_erase h))
    have hci := Finset.card_insert_of_notMem hw
    have hcs := Finset.card_le_card hsub
    have heq := Finset.eq_of_subset_of_card_le hsub (by omega)
    have hsum := M.sum_le _ _ F' (by omega)
    have h4 : ∑ v ∈ satS K par' ht', ht' v ≤ ∑ v ∈ satS K par' ht', ht v :=
      Finset.sum_le_sum (fun v _ => h3 v)
    have h5 : ∑ v ∈ satS K par' ht', ht v = ht w + ∑ v ∈ (satS K par ht).erase p, ht v := by
      rw [heq, Finset.sum_insert hw]
    have h6 := Finset.add_sum_erase _ ht hp'
    omega

/-- **The exchange** behind Lemmas 1-3 (Figs 2, 3): if `v` has a tree-saturated parent, `v w` is
not in the forest and `w` is not below `v`, then `v w` is the only such edge at `w`, and `w` is
at most one level higher than `v`. -/
theorem exchange {v w : V} (h : NT K par ht v w) (hsp : SP K par ht v) (hs : ¬ Sub par v w) :
    (∀ y, NT K par ht w y → y = v) ∧ ht v ≤ ht w + 1 := by
  have F := M.forest
  have hv := hsp.1
  have hwp : w ≠ par v := fun e => h.2 (Or.inl ⟨hv, e.symm⟩)
  have hwv : w ≠ v := h.1.ne'
  have F' := F.exch hv h.1 hs
  have h0 := fun x => F.exch_zero (w := w) hv x
  have hsat := fun x (hx : Satu K (Function.update par v w)
    (fun x => if Sub par v x then ht x - ht v + (ht w + 1) else ht x) x) =>
    F.satu_exch hv hwp h0 hx
  constructor
  · intro y hy
    by_contra hyv
    refine M.no_better F' hsp.2 hsat (Or.inl fun hw => hy.2 ?_)
    rcases hw y hy.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [Function.update_of_ne hwv] at h2
      exact Or.inl ⟨fun e => h1 ((h0 w).mpr e), h2⟩
    · rw [Function.update_of_ne hyv] at h2
      exact Or.inr ⟨fun e => h1 ((h0 y).mpr e), h2⟩
  · by_contra hlt
    have := F.step v hv
    refine M.no_better F' hsp.2 hsat (Or.inr ⟨by omega, h.symm.not_satu, fun x => ?_⟩)
    split_ifs with hx
    · have := F.sub_le hx; omega
    · exact le_rfl

/-- Lemma 2, case 2 (Fig. 4): the double exchange. -/
theorem double {c u v : V} (hu : NT K par ht c u) (hv : NT K par ht c v) (huv : u ≠ v)
    (su : SP K par ht u) (hc : Sub par u c) (hvu : Sub par v u) : False := by
  have F := M.forest
  have hcu : c ≠ u := hu.1.ne
  have hcv : c ≠ v := hv.1.ne
  have hpu : par u ≠ v := fun e => hv.symm.not_satu (e ▸ su.2)
  have hpu' : par u ≠ c := fun e => hu.2 (Or.inr ⟨su.1, e⟩)
  have h1 := F.two hvu huv hpu
  have h2 := F.sub_lt hc hcu
  have hc0 : ht c ≠ 0 := by omega
  have hpc : par c ≠ u := fun e => hu.2 (Or.inl ⟨hc0, e⟩)
  have hpc' : par c ≠ v := fun e => hv.2 (Or.inl ⟨hc0, e⟩)
  have ncv : ¬ Sub par c v := fun h => by have := F.sub_le h; omega
  have ncu : ¬ Sub par c u := fun h => by have := F.sub_le h; omega
  have F1 := F.exch hc0 hv.1 ncv
  have z1 := fun x => F.exch_zero (w := v) hc0 x
  have s1 := fun x (hx : Satu K (Function.update par c v)
    (fun x => if Sub par c x then ht x - ht c + (ht v + 1) else ht x) x) =>
    F.satu_exch hc0 hpc'.symm z1 hx
  have l1 : ∀ x, (if Sub par c x then ht x - ht c + (ht v + 1) else ht x) ≤ ht x := by
    intro x
    split_ifs with hx
    · have := F.sub_le hx; omega
    · exact le_rfl
  have e1 : (if Sub par c c then ht c - ht c + (ht v + 1) else ht c) = ht v + 1 := by
    rw [ite_eq_left (Sub.refl _ _)]; omega
  have e2 : (if Sub par c u then ht u - ht c + (ht v + 1) else ht u) = ht u := ite_eq_right ncu
  set par1 := Function.update par c v with hpar1
  set ht1 : V → ℕ := fun x => if Sub par c x then ht x - ht c + (ht v + 1) else ht x with hht1
  have e1 : ht1 c = ht v + 1 := e1
  have e2 : ht1 u = ht u := e2
  have p1u : par1 u = par u := Function.update_of_ne hcu.symm _ _
  have hu0 : ht1 u ≠ 0 := by rw [e2]; exact su.1
  have nuc : ¬ Sub par1 u c := fun h => by have := F1.sub_le h; omega
  have F2 := F1.exch hu0 hu.1.symm nuc
  have z2 := fun x => F1.exch_zero (w := c) hu0 x
  have s2 := fun x (hx : Satu K (Function.update par1 u c)
    (fun x => if Sub par1 u x then ht1 x - ht1 u + (ht1 c + 1) else ht1 x) x) =>
    F1.satu_exch hu0 (by rw [p1u]; exact hpu'.symm) z2 hx
  have hu3 := F.step u su.1
  refine M.no_better F2 (p := par u) (w := v) su.2 ?_
    (Or.inr ⟨by omega, hv.symm.not_satu, fun x => ?_⟩)
  · intro x hx
    rcases s2 x hx with rfl | ⟨h3, h4⟩
    · exfalso
      rcases hx _ (F.adj x hc0) with ⟨-, h⟩ | ⟨-, h⟩
      · rw [Function.update_of_ne hcu, hpar1, Function.update_self] at h
        exact hpc' h.symm
      · rw [Function.update_of_ne hpc, hpar1, Function.update_of_ne (F.par_ne hc0)] at h
        exact F.asymm' hc0 h
    · rw [p1u] at h4
      rcases s1 x h3 with h5 | h5
      · exact Or.inl h5
      · exact Or.inr ⟨h5.1, h4⟩
  · split_ifs with hx
    · have h3 := F1.sub_le hx
      have h4 : ht1 x ≤ ht x := l1 x
      omega
    · exact l1 x

/-- **Lemma 2** (p. 33) for two leaves of a star: they do not both have tree-saturated
parents. -/
theorem no_two {c u v : V} (hu : NT K par ht c u) (hv : NT K par ht c v) (huv : u ≠ v)
    (su : SP K par ht u) (sv : SP K par ht v) : False := by
  have h1 : Sub par u c := by
    by_contra h
    exact huv ((M.exchange hu.symm su h).1 v hv).symm
  have h2 : Sub par v c := by
    by_contra h
    exact huv ((M.exchange hv.symm sv h).1 u hu)
  rcases h1.comp h2 with h | h
  · exact M.double hv hu huv.symm sv h2 h
  · exact M.double hu hv huv su h1 h

/-- **Lemma 3** (p. 34): two nodes joined outside the forest, both with tree-saturated parents,
are not below each other, and their heights differ by at most one. -/
theorem pair {a b : V} (h : NT K par ht a b) (sa : SP K par ht a) (sb : SP K par ht b) :
    ¬ Sub par a b ∧ ¬ Sub par b a ∧ ht a ≤ ht b + 1 ∧ ht b ≤ ht a + 1 := by
  have F := M.forest
  have key : ∀ {a b : V}, NT K par ht a b → SP K par ht b → ¬ Sub par a b := by
    intro a b h sb hs
    have h1 := F.two hs h.1.ne' (fun e => h.2 (Or.inr ⟨sb.1, e⟩))
    have h2 := (M.exchange h.symm sb (fun h' => by have := F.sub_le h'; omega)).2
    omega
  exact ⟨key h sb, key h.symm sa, (M.exchange h sa (key h sb)).2,
    (M.exchange h.symm sb (key h.symm sa)).2⟩

end MinF

end Forest

/-! ## Stars and the 2-vertex stars that are dropped -/

section Stars

variable {V : Type*} [Fintype V]

/-- **Stars** (Algorithm 1, step 2, p. 32): leaves `L` and their centres `m l` outside `L`, which
cover all nodes that are not isolated. -/
theorem exists_stars (N : SimpleGraph V) :
    ∃ (L : Finset V) (m : V → V), (∀ l ∈ L, N.Adj l (m l) ∧ m l ∉ L) ∧
      ∀ v, (∃ u, N.Adj v u) → v ∈ L ∨ ∃ l ∈ L, m l = v := by
  suffices h : ∀ W : Finset V, ∃ (L : Finset V) (m : V → V),
      (∀ l ∈ L, N.Adj l (m l) ∧ m l ∉ L) ∧
      ∀ v ∈ W, (∃ u, N.Adj v u) → v ∈ L ∨ ∃ l ∈ L, m l = v by
    obtain ⟨L, m, h1, h2⟩ := h Finset.univ
    exact ⟨L, m, h1, fun v => h2 v (Finset.mem_univ v)⟩
  intro W
  induction W using Finset.induction_on with
  | empty => exact ⟨∅, id, by simp, by simp⟩
  | insert v W _ ih =>
    obtain ⟨L, m, h1, h2⟩ := ih
    by_cases hv : (∃ u, N.Adj v u) ∧ ¬ (v ∈ L ∨ ∃ l ∈ L, m l = v)
    swap
    · refine ⟨L, m, h1, fun x hx hxu => ?_⟩
      rcases Finset.mem_insert.mp hx with rfl | hx
      · by_contra h; exact hv ⟨hxu, h⟩
      · exact h2 x hx hxu
    obtain ⟨⟨u, hvu⟩, hv⟩ := hv
    have hvL : v ∉ L := fun h => hv (Or.inl h)
    have hvm : ∀ l ∈ L, m l ≠ v := fun l hl h => hv (Or.inr ⟨l, hl, h⟩)
    -- it is enough to keep the covered nodes covered and to cover `v`
    suffices h : ∃ (L' : Finset V) (m' : V → V), (∀ l ∈ L', N.Adj l (m' l) ∧ m' l ∉ L') ∧
        (∀ x, (x ∈ L ∨ ∃ l ∈ L, m l = x) → x ∈ L' ∨ ∃ l ∈ L', m' l = x) ∧
        (v ∈ L' ∨ ∃ l ∈ L', m' l = v) by
      obtain ⟨L', m', g1, g2, g3⟩ := h
      refine ⟨L', m', g1, fun x hx hxu => ?_⟩
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact g3
      · exact g2 x (h2 x hx hxu)
    by_cases huL : u ∈ L
    swap
    · refine ⟨insert v L, Function.update m v u, ?_, ?_, Or.inl (Finset.mem_insert_self _ _)⟩
      · intro l hl
        rcases Finset.mem_insert.mp hl with rfl | hl'
        · rw [Function.update_self]
          exact ⟨hvu, by simp [huL, hvu.ne']⟩
        · have hlv : l ≠ v := fun h => hvL (h ▸ hl')
          rw [Function.update_of_ne hlv]
          exact ⟨(h1 l hl').1, by simp [(h1 l hl').2, hvm l hl']⟩
      · rintro x (hx | ⟨l, hl, rfl⟩)
        · exact Or.inl (Finset.mem_insert_of_mem hx)
        · have hlv : l ≠ v := by rintro rfl; exact hvL hl
          exact Or.inr ⟨l, Finset.mem_insert_of_mem hl, Function.update_of_ne hlv _ _⟩
    obtain ⟨hc1, hc2⟩ := h1 u huL
    by_cases hc : ∃ l ∈ L, l ≠ u ∧ m l = m u
    · obtain ⟨l', hl', hlu', hm'⟩ := hc
      refine ⟨L, Function.update m u v, ?_, ?_, Or.inr ⟨u, huL, Function.update_self _ _ _⟩⟩
      · intro l hl
        by_cases hlu : l = u
        · rw [hlu, Function.update_self]; exact ⟨hvu.symm, hvL⟩
        · rw [Function.update_of_ne hlu]; exact h1 l hl
      · rintro x (hx | ⟨l, hl, rfl⟩)
        · exact Or.inl hx
        · by_cases hlu : l = u
          · exact Or.inr ⟨l', hl', by rw [Function.update_of_ne hlu', hm', hlu]⟩
          · exact Or.inr ⟨l, hl, Function.update_of_ne hlu _ _⟩
    · have hc : ∀ l ∈ L, l ≠ u → m l ≠ m u := fun l hl h h' => hc ⟨l, hl, h, h'⟩
      have hcv : m u ≠ v := hvm u huL
      have hcu : m u ≠ u := hc1.ne'
      have hm1 : Function.update (Function.update m v u) (m u) u v = u := by
        rw [Function.update_of_ne hcv.symm, Function.update_self]
      have hm2 : Function.update (Function.update m v u) (m u) u (m u) = u :=
        Function.update_self _ _ _
      have hm3 : ∀ l ∈ L, Function.update (Function.update m v u) (m u) u l = m l := by
        intro l hl
        rw [Function.update_of_ne (by rintro rfl; exact hc2 hl),
          Function.update_of_ne (by rintro rfl; exact hvL hl)]
      have huL' : u ∉ insert v (insert (m u) (L.erase u)) := by
        simp [hvu.ne', hcu.symm]
      refine ⟨insert v (insert (m u) (L.erase u)),
        Function.update (Function.update m v u) (m u) u, ?_, ?_,
        Or.inl (Finset.mem_insert_self _ _)⟩
      · intro l hl
        rcases Finset.mem_insert.mp hl with h | hl
        · rw [h, hm1]; exact ⟨hvu, huL'⟩
        rcases Finset.mem_insert.mp hl with h | hl
        · rw [h, hm2]; exact ⟨hc1.symm, huL'⟩
        · obtain ⟨hlu, hl⟩ := Finset.mem_erase.mp hl
          rw [hm3 l hl]
          exact ⟨(h1 l hl).1, by simp [hvm l hl, hc l hl hlu, (h1 l hl).2]⟩
      · rintro x (hx | ⟨l, hl, rfl⟩)
        · by_cases hxu : x = u
          · exact Or.inr ⟨v, Finset.mem_insert_self _ _, by rw [hm1, hxu]⟩
          · exact Or.inl (by simp [hx, hxu])
        · by_cases hlu : l = u
          · exact Or.inl (by simp [hlu])
          · exact Or.inr ⟨l, by simp [hl, hlu], hm3 l hl⟩

/-- **Steps (c) and (d) of the construction** (p. 34), as a triangular system: the elements `l`
are decided by decreasing level; dropping `l` flips the parities of `l` and `m l` and of no other
element of the same or a higher level. -/
theorem exists_drop {ι : Type*} (lev : ι → ℕ) (m : ι → ι) (q₀ : ι → ZMod 2)
    (t : ι → ι → ZMod 2) (Q : Finset ι) :
    (∀ l ∈ Q, t l l = 1 ∧ t l (m l) = 1) →
    (∀ l ∈ Q, ∀ l' ∈ Q, l ≠ l' → lev l ≤ lev l' → t l l' = 0 ∧ t l (m l') = 0) →
    ∃ D ⊆ Q, ∀ l ∈ Q,
      (l ∈ D → q₀ l + ∑ d ∈ D, t d l = 1 ∧ q₀ (m l) + ∑ d ∈ D, t d (m l) = 1) ∧
      (l ∉ D → q₀ l + ∑ d ∈ D, t d l = 1 ∨ q₀ (m l) + ∑ d ∈ D, t d (m l) = 1) := by
  induction Q using Finset.induction_on_min_value lev with
  | empty => intro _ _; exact ⟨∅, le_rfl, by simp⟩
  | insert a s ha hmin ih =>
    intro h1 h2
    obtain ⟨D, hD, hg⟩ := ih (fun l hl => h1 l (Finset.mem_insert_of_mem hl))
      (fun l hl l' hl' => h2 l (Finset.mem_insert_of_mem hl) l' (Finset.mem_insert_of_mem hl'))
    have haD : a ∉ D := fun h => ha (hD h)
    by_cases hgood : q₀ a + ∑ d ∈ D, t d a = 1 ∨ q₀ (m a) + ∑ d ∈ D, t d (m a) = 1
    · refine ⟨D, hD.trans (Finset.subset_insert _ _), fun l hl => ?_⟩
      rcases Finset.mem_insert.mp hl with rfl | hl
      · exact ⟨fun h => absurd h haD, fun _ => hgood⟩
      · exact hg l hl
    · have two : ∀ x : ZMod 2, x ≠ 1 → x = 0 := by decide
      rw [not_or] at hgood
      have g1 := two _ hgood.1
      have g2 := two _ hgood.2
      obtain ⟨t1, t2⟩ := h1 a (Finset.mem_insert_self _ _)
      refine ⟨insert a D, Finset.insert_subset_insert _ hD, fun l hl => ?_⟩
      rcases Finset.mem_insert.mp hl with rfl | hl
      · refine ⟨fun _ => ?_, fun h => absurd (Finset.mem_insert_self _ _) h⟩
        rw [Finset.sum_insert haD, Finset.sum_insert haD, t1, t2, add_left_comm, g1,
          add_left_comm, g2]
        exact ⟨rfl, rfl⟩
      · have hal : a ≠ l := by rintro rfl; exact ha hl
        obtain ⟨z1, z2⟩ := h2 a (Finset.mem_insert_self _ _) l (Finset.mem_insert_of_mem hl) hal
          (hmin l hl)
        have hmem : l ∈ insert a D ↔ l ∈ D := by simp [hal.symm]
        rw [Finset.sum_insert haD, Finset.sum_insert haD, z1, z2, zero_add, zero_add, hmem]
        exact hg l hl

end Stars

/-! ## The multigraph ([Kosowski2012Decomposition] Theorem 2, pp. 31-35) -/

section Decomposition

variable {V : Type*} [Fintype V]

/-- The parity contribution of the star edge at `l` to the tree edge above `v`. -/
def flips (par : V → V) (m : V → V) (l v : V) : ZMod 2 :=
  (if Sub par v l then 1 else 0) + (if Sub par v (m l) then 1 else 0)

/-- **The data of the multigraph**: a spanning forest, the star edges `l — m l` that are kept
(`l ∈ L`), and the parity `q v` of the number of copies of the edge above `v`. -/
structure Split (K : SimpleGraph V) (par : V → V) (ht : V → ℕ) (L : Finset V) (m : V → V)
    (q : V → ZMod 2) : Prop where
  forest : Forest K par ht
  star : ∀ l ∈ L, NT K par ht l (m l) ∧ m l ∉ L
  parity : ∀ v, q v = ∑ l ∈ L, flips par m l v
  covered : ∀ v, Satu K par ht v ∨ v ∈ L ∨ (∃ l ∈ L, m l = v) ∨ (ht v ≠ 0 ∧ q v = 1)
  kept : ∀ l ∈ L, SP K par ht l → SP K par ht (m l) → q l = 1 ∨ q (m l) = 1
  lone : ∀ l ∈ L, ∀ l' ∈ L, m l = m l' → SP K par ht l → SP K par ht l' → l = l'

theorem exists_split (K : SimpleGraph V) : ∃ par ht L m q, Split K par ht L m q := by
  obtain ⟨par, ht, M⟩ := exists_minF K
  have F := M.forest
  let N : SimpleGraph V :=
    { Adj := NT K par ht
      symm := ⟨fun _ _ h => h.symm⟩
      loopless := ⟨fun _ h => h.1.ne rfl⟩ }
  obtain ⟨L, m, hL, hcov⟩ := exists_stars N
  have hL1 : ∀ l ∈ L, NT K par ht l (m l) := fun l hl => (hL l hl).1
  have hlone : ∀ l ∈ L, ∀ l' ∈ L, m l = m l' → SP K par ht l → SP K par ht l' → l = l' := by
    intro l hl l' hl' he h h'
    by_contra hne
    exact M.no_two (c := m l) (hL1 l hl).symm (he ▸ (hL1 l' hl').symm) hne h h'
  let Q := L.filter (fun l => SP K par ht l ∧ SP K par ht (m l))
  have hQ : ∀ l, l ∈ Q ↔ l ∈ L ∧ SP K par ht l ∧ SP K par ht (m l) := fun l => by
    simp only [Q]; rw [Finset.mem_filter]
  obtain ⟨D, hDQ, hD⟩ := exists_drop (fun l => ht l + ht (m l)) m
    (fun v => ∑ l ∈ L, flips par m l v) (flips par m) Q
    (by
      intro l hl
      obtain ⟨h1, h2, h3⟩ := (hQ l).mp hl
      obtain ⟨p1, p2, -⟩ := M.pair (hL1 l h1) h2 h3
      unfold flips
      simp [p1, p2, Sub.refl])
    (by
      intro l hl l' hl' hne hlev
      obtain ⟨h1, h2, h3⟩ := (hQ l).mp hl
      obtain ⟨h1', h2', h3'⟩ := (hQ l').mp hl'
      obtain ⟨-, -, p3, p4⟩ := M.pair (hL1 l h1) h2 h3
      obtain ⟨-, -, p3', p4'⟩ := M.pair (hL1 l' h1') h2' h3'
      have hmm : m l ≠ m l' := fun e => hne (hlone l h1 l' h1' e h2 h2')
      have hml : m l ≠ l' := fun e => (hL l h1).2 (e ▸ h1')
      have hml' : l ≠ m l' := fun e => (hL l' h1').2 (e ▸ h1)
      -- a node of `l'` is not above a node of `l`
      have key : ∀ a x, ¬ Satu K par ht a → SP K par ht x → x ≠ a → Sub par a x →
          ht a + 2 ≤ ht x := fun a x ha hx hxa hs =>
        F.two hs hxa (fun e => ha (e ▸ hx.2))
      have u1 := (hL1 l' h1').not_satu
      have u2 := (hL1 l' h1').symm.not_satu
      have k1 : ¬ Sub par l' l := fun h => by have := key _ _ u1 h2 hne h; omega
      have k2 : ¬ Sub par l' (m l) := fun h => by have := key _ _ u1 h3 hml h; omega
      have k3 : ¬ Sub par (m l') l := fun h => by have := key _ _ u2 h2 hml' h; omega
      have k4 : ¬ Sub par (m l') (m l) := fun h => by have := key _ _ u2 h3 hmm h; omega
      unfold flips
      simp [k1, k2, k3, k4])
  have hDL : D ⊆ L := fun l hl => ((hQ l).mp (hDQ hl)).1
  have hq : ∀ v, ∑ l ∈ L, flips par m l v + ∑ d ∈ D, flips par m d v =
      ∑ l ∈ L \ D, flips par m l v := by
    intro v
    rw [← Finset.sum_sdiff hDL, add_assoc, CharTwo.add_self_eq_zero, add_zero]
  simp only [hq] at hD
  refine ⟨par, ht, L \ D, m, fun v => ∑ l ∈ L \ D, flips par m l v, F, ?_, fun _ => rfl, ?_, ?_, ?_⟩
  · intro l hl
    have hl := (Finset.mem_sdiff.mp hl).1
    exact ⟨hL1 l hl, fun h => (hL l hl).2 (Finset.mem_sdiff.mp h).1⟩
  · intro v
    by_cases hs : Satu K par ht v
    · exact Or.inl hs
    right
    have : ∃ u, N.Adj v u := by
      unfold Satu at hs
      push Not at hs
      exact hs
    rcases hcov v this with hv | ⟨l, hl, rfl⟩
    · by_cases hvD : v ∈ D
      · exact Or.inr (Or.inr ⟨((hQ v).mp (hDQ hvD)).2.1.1, ((hD v (hDQ hvD)).1 hvD).1⟩)
      · exact Or.inl (Finset.mem_sdiff.mpr ⟨hv, hvD⟩)
    · by_cases hlD : l ∈ D
      · exact Or.inr (Or.inr ⟨((hQ l).mp (hDQ hlD)).2.2.1, ((hD l (hDQ hlD)).1 hlD).2⟩)
      · exact Or.inr (Or.inl ⟨l, Finset.mem_sdiff.mpr ⟨hl, hlD⟩, rfl⟩)
  · intro l hl h1 h2
    obtain ⟨hl, hlD⟩ := Finset.mem_sdiff.mp hl
    exact (hD l ((hQ l).mpr ⟨hl, h1, h2⟩)).2 hlD
  · intro l hl l' hl'
    exact hlone l (Finset.mem_sdiff.mp hl).1 l' (Finset.mem_sdiff.mp hl').1

theorem ite_or_four {P A B C D : Prop} [Decidable P] [Decidable A] [Decidable B] [Decidable C]
    [Decidable D] (hP : P ↔ A ∨ B ∨ C ∨ D) (h1 : A → ¬ B) (h2 : A → ¬ C) (h3 : A → ¬ D) (h4 : B → ¬ C)
    (h5 : B → ¬ D) (h6 : C → ¬ D) :
    (if P then (1 : ZMod 2) else 0) =
      (if A then 1 else 0) + (if B then 1 else 0) + (if C then 1 else 0) +
        (if D then 1 else 0) := by
  by_cases A <;> by_cases B <;> by_cases C <;> by_cases D <;> simp_all

theorem zmod_two (x : ZMod 2) (h : x ≠ 1) : x = 0 := by
  revert x; decide

namespace Split

variable {K : SimpleGraph V} {par : V → V} {ht : V → ℕ} {L : Finset V} {m : V → V}
  {q : V → ZMod 2} (S : Split K par ht L m q)

/-- **The single edges** `H₁'`: the kept star edges and the tree edges of odd parity. -/
def single (_ : Split K par ht L m q) (u v : V) : Prop :=
  (u ∈ L ∧ m u = v) ∨ (v ∈ L ∧ m v = u) ∨ (ht u ≠ 0 ∧ par u = v ∧ q u = 1) ∨
    (ht v ≠ 0 ∧ par v = u ∧ q v = 1)

omit [Fintype V] in
theorem single_symm {u v : V} (h : S.single u v) : S.single v u := by
  rcases h with h | h | h | h
  · exact Or.inr (Or.inl h)
  · exact Or.inl h
  · exact Or.inr (Or.inr (Or.inr h))
  · exact Or.inr (Or.inr (Or.inl h))

omit [Fintype V] in
theorem single_adj {u v : V} (h : S.single u v) : K.Adj u v := by
  rcases h with ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl, -⟩ | ⟨h, rfl, -⟩
  · exact (S.star _ h).1.1
  · exact (S.star _ h).1.1.symm
  · exact S.forest.adj _ h
  · exact (S.forest.adj _ h).symm

/-- The graph of the single edges. -/
def J : SimpleGraph V where
  Adj := S.single
  symm := ⟨fun _ _ h => S.single_symm h⟩
  loopless := ⟨fun _ h => (S.single_adj h).ne rfl⟩

include S in
/-- The subtree of `v` is `v` and the subtrees of its children. -/
theorem sub_ind (v x : V) : (if Sub par v x then (1 : ZMod 2) else 0) =
    (if x = v then 1 else 0) +
      ∑ u, if ht u ≠ 0 ∧ par u = v then (if Sub par u x then 1 else 0) else 0 := by
  have F := S.forest
  by_cases hxv : x = v
  · subst hxv
    rw [ite_eq_left (Sub.refl _ _), ite_eq_left rfl, Finset.sum_eq_zero, add_zero]
    intro u _
    split_ifs with h1 h2
    · have h3 := F.sub_le h2
      have h4 := F.step u h1.1
      rw [h1.2] at h4; omega
    · rfl
    · rfl
  rw [ite_eq_right hxv, zero_add]
  by_cases h : Sub par v x
  · obtain ⟨u, h1, h2, h3⟩ := F.cover _ x rfl v h hxv
    rw [ite_eq_left h, Finset.sum_eq_single u, ite_eq_left ⟨h1, h2⟩, ite_eq_left h3]
    · intro u' _ hu'
      split_ifs with h4 h5
      · exact absurd (F.disj h4.1 h1 (h4.2.trans h2.symm) h5 h3) hu'
      · rfl
      · rfl
    · exact fun h => absurd (Finset.mem_univ _) h
  · rw [ite_eq_right h, Finset.sum_eq_zero]
    intro u _
    split_ifs with h4 h5
    · exact absurd (Sub.trans ⟨1, h4.2⟩ h5) h
    · rfl
    · rfl

include S in
theorem parity_rec (v : V) : q v = (if v ∈ L then 1 else 0) + (∑ l ∈ L, if m l = v then 1 else 0) +
    ∑ u, if ht u ≠ 0 ∧ par u = v then q u else 0 := by
  have h1 : ∀ l, flips par m l v = (if l = v then 1 else 0) + (if m l = v then 1 else 0) +
      ∑ u, if ht u ≠ 0 ∧ par u = v then flips par m l u else 0 := by
    intro l
    have e : ∀ u, (if ht u ≠ 0 ∧ par u = v then flips par m l u else 0) =
        (if ht u ≠ 0 ∧ par u = v then (if Sub par u l then (1 : ZMod 2) else 0) else 0) +
        (if ht u ≠ 0 ∧ par u = v then (if Sub par u (m l) then (1 : ZMod 2) else 0) else 0) := by
      intro u
      by_cases h : ht u ≠ 0 ∧ par u = v
      · simp only [ite_eq_left h]; rfl
      · simp only [ite_eq_right h, add_zero]
    simp only [e]
    rw [Finset.sum_add_distrib]
    unfold flips
    rw [S.sub_ind v l, S.sub_ind v (m l)]
    ring
  rw [S.parity v]
  simp only [h1]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_comm]
  congr 1
  · congr 1
    exact Finset.sum_ite_eq' L v (fun _ => (1 : ZMod 2))
  · refine Finset.sum_congr rfl (fun u _ => ?_)
    by_cases h : ht u ≠ 0 ∧ par u = v
    · simp only [ite_eq_left h]; exact (S.parity u).symm
    · simp only [ite_eq_right h, Finset.sum_const_zero]

omit [Fintype V] in
include S in
theorem parity_root {v : V} (h : ht v = 0) : q v = 0 := by
  rw [S.parity v]
  refine Finset.sum_eq_zero (fun l hl => ?_)
  have hr := (S.star l hl).1.1.reachable
  have : Sub par v l ↔ Sub par v (m l) :=
    ⟨S.forest.sub_root h hr, S.forest.sub_root h hr.symm⟩
  unfold flips
  simp only [this]
  exact CharTwo.add_self_eq_zero _

/-- **Property A'** (Lemma 4, p. 35): every node has an even number of single edges. -/
theorem J_even (v : V) : Even (nbrs S.J v).card := by
  have F := S.forest
  rw [← ZMod.natCast_eq_zero_iff_even]
  have h0 : ((nbrs S.J v).card : ZMod 2) = ∑ u, if S.single v u then (1 : ZMod 2) else 0 := by
    unfold nbrs
    rw [Finset.card_filter]
    push_cast
    rfl
  have h1 : ∀ u, (if S.single v u then (1 : ZMod 2) else 0) =
      (if v ∈ L ∧ m v = u then 1 else 0) + (if u ∈ L ∧ m u = v then 1 else 0) +
      (if ht v ≠ 0 ∧ par v = u ∧ q v = 1 then 1 else 0) +
      (if ht u ≠ 0 ∧ par u = v ∧ q u = 1 then 1 else 0) := by
    intro u
    refine ite_or_four Iff.rfl ?_ ?_ ?_ ?_ ?_ ?_
    · rintro ⟨h, e⟩ ⟨h', -⟩; exact (S.star v h).2 (e ▸ h')
    · rintro ⟨h, e⟩ ⟨h', e', -⟩; exact (S.star v h).1.2 (Or.inl ⟨h', e'.trans e.symm⟩)
    · rintro ⟨h, rfl⟩ ⟨h', e', -⟩; exact (S.star v h).1.2 (Or.inr ⟨h', e'⟩)
    · rintro ⟨h, rfl⟩ ⟨h', e', -⟩; exact (S.star u h).1.2 (Or.inr ⟨h', e'⟩)
    · rintro ⟨h, e⟩ ⟨h', e', -⟩; exact (S.star u h).1.2 (Or.inl ⟨h', e'.trans e.symm⟩)
    · rintro ⟨h, rfl, -⟩ ⟨-, e', -⟩; exact F.asymm' h e'
  rw [h0]
  simp only [h1]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
  have e1 : (∑ u, if v ∈ L ∧ m v = u then (1 : ZMod 2) else 0) = if v ∈ L then 1 else 0 := by
    by_cases h : v ∈ L <;> simp [h]
  have e2 : (∑ u, if u ∈ L ∧ m u = v then (1 : ZMod 2) else 0) =
      ∑ l ∈ L, if m l = v then 1 else 0 := by
    simp only [ite_and]
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  have e3 : (∑ u, if ht v ≠ 0 ∧ par v = u ∧ q v = 1 then (1 : ZMod 2) else 0) = q v := by
    by_cases h : ht v = 0
    · simp [h, S.parity_root h]
    by_cases h' : q v = 1
    · simp [h, h']
    · simp [zmod_two _ h']
  have e4 : (∑ u, if ht u ≠ 0 ∧ par u = v ∧ q u = 1 then (1 : ZMod 2) else 0) =
      ∑ u, if ht u ≠ 0 ∧ par u = v then q u else 0 := by
    refine Finset.sum_congr rfl (fun u _ => ?_)
    by_cases h' : q u = 1
    · simp [h']
    · simp [zmod_two _ h']
  rw [e1, e2, e3, e4]
  have := S.parity_rec v
  set a := (if v ∈ L then (1 : ZMod 2) else 0)
  set b := ∑ l ∈ L, if m l = v then (1 : ZMod 2) else 0
  set c := ∑ u, if ht u ≠ 0 ∧ par u = v then q u else 0
  calc a + b + q v + c = (a + b + c) + q v := by ring
    _ = q v + q v := by rw [← this]
    _ = 0 := CharTwo.add_self_eq_zero _

/-- The nodes below a tree edge that is taken twice: even parity and a tree-saturated end. -/
def W (_ : Split K par ht L m q) : Finset V :=
  Finset.univ.filter (fun v => ht v ≠ 0 ∧ q v ≠ 1 ∧ (Satu K par ht v ∨ Satu K par ht (par v)))

theorem mem_W {v : V} : v ∈ S.W ↔
    ht v ≠ 0 ∧ q v ≠ 1 ∧ (Satu K par ht v ∨ Satu K par ht (par v)) := by
  unfold W; rw [Finset.mem_filter]; simp

/-- The arcs of **the double edges** `H₂'`. -/
def B : Finset (V × V) := S.W.image (fun v => (v, par v)) ∪ S.W.image (fun v => (par v, v))

theorem mem_B {u v : V} : (u, v) ∈ S.B ↔ (u ∈ S.W ∧ par u = v) ∨ (v ∈ S.W ∧ par v = u) := by
  unfold B
  simp only [Finset.mem_union, Finset.mem_image, Prod.mk.injEq]
  constructor
  · rintro (⟨a, h, rfl, rfl⟩ | ⟨a, h, rfl, rfl⟩)
    · exact Or.inl ⟨h, rfl⟩
    · exact Or.inr ⟨h, rfl⟩
  · rintro (⟨h, rfl⟩ | ⟨h, rfl⟩)
    · exact Or.inl ⟨u, h, rfl, rfl⟩
    · exact Or.inr ⟨v, h, rfl, rfl⟩

theorem B_spec {u v : V} (h : (u, v) ∈ S.B) : K.Adj u v ∧ (v, u) ∈ S.B ∧ ¬ S.J.Adj u v := by
  have F := S.forest
  have key : ∀ x ∈ S.W, ¬ S.single x (par x) := by
    intro x hx h
    obtain ⟨h1, h2, -⟩ := S.mem_W.mp hx
    rcases h with ⟨h, e⟩ | ⟨h, e⟩ | ⟨-, -, h⟩ | ⟨-, h, -⟩
    · exact (S.star _ h).1.2 (Or.inl ⟨h1, e.symm⟩)
    · exact (S.star _ h).1.2 (Or.inr ⟨by rw [e]; exact h1, by rw [e]⟩)
    · exact h2 h
    · exact F.asymm' h1 h
  rcases S.mem_B.mp h with ⟨h1, rfl⟩ | ⟨h1, rfl⟩
  · exact ⟨F.adj _ (S.mem_W.mp h1).1, S.mem_B.mpr (Or.inr ⟨h1, rfl⟩), key _ h1⟩
  · exact ⟨(F.adj _ (S.mem_W.mp h1).1).symm, S.mem_B.mpr (Or.inl ⟨h1, rfl⟩),
      fun h => key _ h1 (S.single_symm h)⟩

/-- **Property B'** (Lemma 4, p. 35): at a node without single edges all edges are double. -/
theorem B_sat {v : V} (hv : ∀ u, ¬ S.J.Adj v u) {u : V} (huv : K.Adj v u) : (v, u) ∈ S.B := by
  have hs : Satu K par ht v := by
    rcases S.covered v with h | h | ⟨l, h, rfl⟩ | ⟨h, h'⟩
    · exact h
    · exact absurd (Or.inl ⟨h, rfl⟩) (hv (m v))
    · exact absurd (Or.inr (Or.inl ⟨h, rfl⟩)) (hv l)
    · exact absurd (Or.inr (Or.inr (Or.inl ⟨h, rfl, h'⟩))) (hv (par v))
  rw [S.mem_B]
  rcases hs u huv with ⟨h, rfl⟩ | ⟨h, rfl⟩
  · exact Or.inl ⟨S.mem_W.mpr ⟨h, fun h' => hv _ (Or.inr (Or.inr (Or.inl ⟨h, rfl, h'⟩))),
      Or.inl hs⟩, rfl⟩
  · exact Or.inr ⟨S.mem_W.mpr ⟨h, fun h' => hv _ (Or.inr (Or.inr (Or.inr ⟨h, rfl, h'⟩))),
      Or.inr hs⟩, rfl⟩

/-- The nodes below a tree edge that is taken once. -/
def O1 (_ : Split K par ht L m q) : Finset V := Finset.univ.filter (fun v => ht v ≠ 0 ∧ q v = 1)

theorem mem_O1 {v : V} : v ∈ S.O1 ↔ ht v ≠ 0 ∧ q v = 1 := by
  unfold O1; rw [Finset.mem_filter]; simp

/-- Each single edge once, in one direction. -/
def E : Finset (V × V) := L.image (fun v => (v, m v)) ∪ S.O1.image (fun v => (v, par v))

theorem E_spec {u v : V} (h : S.J.Adj u v) : (u, v) ∈ S.E ∨ (v, u) ∈ S.E := by
  have h1 : ∀ a ∈ L, (a, m a) ∈ S.E := fun a ha =>
    Finset.mem_union_left _ (Finset.mem_image_of_mem (fun v => (v, m v)) ha)
  have h2 : ∀ a, ht a ≠ 0 → q a = 1 → (a, par a) ∈ S.E := fun a ha hq =>
    Finset.mem_union_right _
      (Finset.mem_image_of_mem (fun v => (v, par v)) (S.mem_O1.mpr ⟨ha, hq⟩))
  rcases h with ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl, h'⟩ | ⟨h, rfl, h'⟩
  · exact Or.inl (h1 _ h)
  · exact Or.inr (h1 _ h)
  · exact Or.inl (h2 _ h h')
  · exact Or.inr (h2 _ h h')

/-- **The costs** (Lemmas 5 and 6, p. 35): the kept star edges are paid by the nodes that are not
tree-saturated and whose tree edge is not taken twice. -/
theorem card_L : L.card ≤ (Finset.univ.filter (fun v => ¬ Satu K par ht v ∧ v ∉ S.W)).card := by
  set P := Finset.univ.filter (fun v => ¬ Satu K par ht v ∧ v ∉ S.W) with hP
  have mP : ∀ v, v ∈ P ↔ ¬ Satu K par ht v ∧ v ∉ S.W := fun v => by
    rw [hP, Finset.mem_filter]; simp
  have hsp : ∀ v, ¬ Satu K par ht v → v ∉ P → SP K par ht v ∧ q v ≠ 1 := by
    intro v h h'
    have : v ∈ S.W := by by_contra hw; exact h' ((mP v).mpr ⟨h, hw⟩)
    obtain ⟨h1, h2, h3⟩ := S.mem_W.mp this
    exact ⟨⟨h1, h3.resolve_left h⟩, h2⟩
  refine Finset.card_le_card_of_injOn (fun l => if l ∈ P then l else m l) ?_ ?_
  · intro l hl
    have hl : l ∈ L := hl
    by_cases h : l ∈ P
    · simp [h]
    · simp only [h, ite_false]
      by_contra h'
      obtain ⟨a1, a2⟩ := hsp l (S.star l hl).1.not_satu h
      obtain ⟨b1, b2⟩ := hsp (m l) (S.star l hl).1.symm.not_satu h'
      rcases S.kept l hl a1 b1 with h | h
      · exact a2 h
      · exact b2 h
  · intro l hl l' hl' he
    have hl : l ∈ L := hl
    have hl' : l' ∈ L := hl'
    by_cases h : l ∈ P <;> by_cases h' : l' ∈ P <;> simp only [h, h', ite_true, ite_false] at he
    · exact he
    · exact absurd (he ▸ hl) (S.star l' hl').2
    · exact absurd (he ▸ hl') (S.star l hl).2
    · exact S.lone l hl l' hl' he (hsp l (S.star l hl).1.not_satu h).1
        (hsp l' (S.star l' hl').1.not_satu h').1

/-- **The bound of Theorem 2** (p. 31): `|E(H')| ≤ 2n`. -/
theorem card_EB : S.E.card + S.B.card ≤ 2 * Fintype.card V := by
  have h1 : S.E.card ≤ L.card + S.O1.card := (Finset.card_union_le _ _).trans
    (Nat.add_le_add Finset.card_image_le Finset.card_image_le)
  have h2 : S.B.card ≤ S.W.card + S.W.card := (Finset.card_union_le _ _).trans
    (Nat.add_le_add Finset.card_image_le Finset.card_image_le)
  have h3 := S.card_L
  set P := Finset.univ.filter (fun v => ¬ Satu K par ht v ∧ v ∉ S.W) with hP
  have h4 : Disjoint P S.W := by
    rw [Finset.disjoint_left]
    intro v hv
    rw [hP, Finset.mem_filter] at hv
    exact hv.2.2
  have h5 : Disjoint S.O1 S.W := by
    rw [Finset.disjoint_left]
    intro v hv hw
    exact (S.mem_W.mp hw).2.1 (S.mem_O1.mp hv).2
  have h6 := Finset.card_le_univ (P ∪ S.W)
  have h7 := Finset.card_le_univ (S.O1 ∪ S.W)
  rw [Finset.card_union_of_disjoint h4] at h6
  rw [Finset.card_union_of_disjoint h5] at h7
  omega

end Split

/-- **The arc set of the tour** (Theorem 2 and §3, p. 31): a spanning tree taken in both
directions, and outside it the multigraph of Theorem 2 with its single edges oriented; at most
`4n − 2` arcs. -/
theorem exists_arcs {H : SimpleGraph V} (hconn : H.Connected) (hn : 2 ≤ Fintype.card V) :
    ∃ A : Finset (V × V), (∀ p ∈ A, H.Adj p.1 p.2) ∧ A.Nonempty ∧
      A.card + 2 ≤ 4 * Fintype.card V ∧
      (∀ R : V → Prop, (∃ a, R a) → (∀ a b, R a → (a, b) ∈ A → (b, a) ∈ A → R b) → ∀ x, R x) ∧
      ∀ v, (Finset.univ.filter (fun u => (u, v) ∈ A)).card =
          (Finset.univ.filter (fun u => (v, u) ∈ A)).card ∧
        (Finset.univ.filter (fun u => (u, v) ∈ A) = Finset.univ.filter (fun u => (v, u) ∈ A) →
          Finset.univ.filter (fun u => (u, v) ∈ A) = nbrs H v) := by
  obtain ⟨p₀, h₀, F⟩ := exists_forest H
  let U : Finset V := Finset.univ.filter (fun v => h₀ v ≠ 0)
  have mU : ∀ v, v ∈ U ↔ h₀ v ≠ 0 := fun v => by simp [U]
  let T : Finset (V × V) := U.image (fun v => (v, p₀ v)) ∪ U.image (fun v => (p₀ v, v))
  have mT : ∀ u v, (u, v) ∈ T ↔ TA p₀ h₀ u v := by
    intro u v
    simp only [T, Finset.mem_union, Finset.mem_image, Prod.mk.injEq, mU]
    constructor
    · rintro (⟨a, h, rfl, rfl⟩ | ⟨a, h, rfl, rfl⟩)
      · exact Or.inl ⟨h, rfl⟩
      · exact Or.inr ⟨h, rfl⟩
    · rintro (⟨h, rfl⟩ | ⟨h, rfl⟩)
      · exact Or.inl ⟨u, h, rfl, rfl⟩
      · exact Or.inr ⟨v, h, rfl, rfl⟩
  have Tsym : ∀ u v, (u, v) ∈ T → (v, u) ∈ T := fun u v h => (mT v u).mpr ((mT u v).mp h).symm
  have Tadj : ∀ u v, (u, v) ∈ T → H.Adj u v := by
    intro u v h
    rcases (mT u v).mp h with ⟨h1, rfl⟩ | ⟨h1, rfl⟩
    · exact F.adj _ h1
    · exact (F.adj _ h1).symm
  obtain ⟨v₀⟩ := hconn.nonempty
  have hroot : ∀ x, h₀ (p₀^[h₀ x] x) = 0 := fun x => by rw [F.ht_iter]; omega
  have hUc : U.card + 1 ≤ Fintype.card V := by
    have : U ⊂ Finset.univ := by
      refine Finset.ssubset_univ_iff.mpr (fun h => ?_)
      exact (mU _).mp (h ▸ Finset.mem_univ (p₀^[h₀ v₀] v₀)) (hroot v₀)
    exact Finset.card_lt_card this
  have hTc : T.card ≤ U.card + U.card := (Finset.card_union_le _ _).trans
    (Nat.add_le_add Finset.card_image_le Finset.card_image_le)
  -- the rest of the graph
  let K : SimpleGraph V :=
    { Adj := fun u v => H.Adj u v ∧ (u, v) ∉ T
      symm := ⟨fun u v h => ⟨h.1.symm, fun h' => h.2 (Tsym _ _ h')⟩⟩
      loopless := ⟨fun _ h => h.1.ne rfl⟩ }
  obtain ⟨par, ht, L, m, q, S⟩ := exists_split K
  obtain ⟨O, o1, o2, o3⟩ := exists_orient S.J S.J_even
  have oK : ∀ u v, (u, v) ∈ O → K.Adj u v := fun u v h => S.single_adj (o1 u v h)
  let A := T ∪ S.B ∪ O
  have mA : ∀ u v, (u, v) ∈ A ↔ ((u, v) ∈ T ∨ (u, v) ∈ S.B) ∨ (u, v) ∈ O := fun u v => by
    simp only [A, Finset.mem_union]
  have Xsym : ∀ u v, ((u, v) ∈ T ∨ (u, v) ∈ S.B) → ((v, u) ∈ T ∨ (v, u) ∈ S.B) := fun u v h =>
    h.imp (Tsym u v) (fun h => (S.B_spec h).2.1)
  have XO : ∀ u v, ((u, v) ∈ T ∨ (u, v) ∈ S.B) → ¬ S.J.Adj u v := by
    rintro u v (h | h) h'
    · exact (S.single_adj h').2 h
    · exact (S.B_spec h).2.2 h'
  have Aadj : ∀ u v, (u, v) ∈ A → H.Adj u v := by
    intro u v h
    rcases (mA u v).mp h with (h | h) | h
    · exact Tadj u v h
    · exact (S.B_spec h).1.1
    · exact (oK u v h).1
  have hR : ∀ R : V → Prop, (∃ a, R a) → (∀ a b, R a → (a, b) ∈ A → (b, a) ∈ A → R b) →
      ∀ x, R x := by
    rintro R ⟨a, ha⟩ hcl x
    have hTA : ∀ u v, (u, v) ∈ T → (u, v) ∈ A := fun u v h => (mA u v).mpr (Or.inl (Or.inl h))
    have h1 : ∀ y, R y ↔ R (p₀ y) := by
      intro y
      by_cases h : h₀ y = 0
      · rw [F.root y h]
      · have h2 : (y, p₀ y) ∈ T := (mT _ _).mpr (Or.inl ⟨h, rfl⟩)
        exact ⟨fun hy => hcl _ _ hy (hTA _ _ h2) (hTA _ _ (Tsym _ _ h2)),
          fun hy => hcl _ _ hy (hTA _ _ (Tsym _ _ h2)) (hTA _ _ h2)⟩
    have h2 : ∀ k y, R y ↔ R (p₀^[k] y) := by
      intro k
      induction k with
      | zero => intro y; rfl
      | succ k ih => intro y; rw [Function.iterate_succ_apply', ← h1]; exact ih y
    have h3 := F.one _ _ (hroot a) (hroot x) ((F.reach_iter _ _).symm.trans
      ((hconn.preconnected a x).trans (F.reach_iter _ _)))
    rw [h2 (h₀ x), ← h3, ← h2]
    exact ha
  refine ⟨A, fun p hp => Aadj p.1 p.2 hp, ?_, ?_, hR, fun v => ⟨?_, fun he => ?_⟩⟩
  · by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have : ∀ x, x = v₀ := hR (fun x => x = v₀) ⟨v₀, rfl⟩ (fun a b _ hab => by simp [h] at hab)
    have := Fintype.card_le_one_iff.mpr (fun a b => (this a).trans (this b).symm)
    omega
  · have h1 : O.card ≤ S.E.card := by
      refine card_oriented O S.E ?_ ?_
      · rintro ⟨u, v⟩ h
        exact (o2 u v (o1 u v h)).mp h
      · rintro ⟨u, v⟩ h
        exact S.E_spec (o1 u v h)
    have h2 := S.card_EB
    have h3 : A.card ≤ T.card + S.B.card + O.card := (Finset.card_union_le _ _).trans
      (Nat.add_le_add_right (Finset.card_union_le _ _) _)
    omega
  · have hin : Finset.univ.filter (fun u => (u, v) ∈ A) =
        Finset.univ.filter (fun u => (u, v) ∈ T ∨ (u, v) ∈ S.B) ∪
          Finset.univ.filter (fun u => (u, v) ∈ O) := by
      rw [← Finset.filter_or]; exact Finset.filter_congr (fun u _ => mA u v)
    have hout : Finset.univ.filter (fun u => (v, u) ∈ A) =
        Finset.univ.filter (fun u => (u, v) ∈ T ∨ (u, v) ∈ S.B) ∪
          Finset.univ.filter (fun u => (v, u) ∈ O) := by
      rw [← Finset.filter_or]
      refine Finset.filter_congr (fun u _ => ?_)
      rw [mA v u]
      exact or_congr_left ⟨Xsym v u, Xsym u v⟩
    rw [hin, hout, Finset.card_union_of_disjoint, Finset.card_union_of_disjoint, o3]
    · rw [Finset.disjoint_left]
      intro u hu hu'
      rw [Finset.mem_filter] at hu hu'
      exact XO v u (Xsym u v hu.2) (o1 _ _ hu'.2)
    · rw [Finset.disjoint_left]
      intro u hu hu'
      rw [Finset.mem_filter] at hu hu'
      exact XO u v hu.2 (o1 _ _ hu'.2)
  · have he' : ∀ u, (u, v) ∈ A ↔ (v, u) ∈ A := fun u => by
      have := Finset.ext_iff.mp he u
      rw [Finset.mem_filter, Finset.mem_filter] at this
      simpa using this
    have hno : ∀ u, ¬ S.J.Adj v u := by
      intro u h
      have h1 : ¬ ((u, v) ∈ T ∨ (u, v) ∈ S.B) := fun h' => XO u v h' h.symm
      have h2 : ¬ ((v, u) ∈ T ∨ (v, u) ∈ S.B) := fun h' => XO v u h' h
      have h3 := he' u
      rw [mA, mA] at h3
      have h4 := o2 v u h
      tauto
    ext u
    rw [Finset.mem_filter, mem_nbrs]
    refine ⟨fun h => (Aadj u v h.2).symm, fun h => ⟨Finset.mem_univ _, (mA u v).mpr (Or.inl ?_)⟩⟩
    by_cases hT : (v, u) ∈ T
    · exact Or.inl (Tsym _ _ hT)
    · exact Or.inr (S.B_spec (S.B_sat hno (show K.Adj v u from ⟨h, hT⟩))).2.1

/-- **A labelling for the right-hand rule** (Theorem 3, p. 36), as cyclic orders `f v` of the
neighbours and first neighbours `s v`: from some arc the rule returns after at most `4n − 2`
steps, and on the way it leaves every node `x` to `s x`. -/
structure Lab (H : SimpleGraph V) (f : V → Equiv.Perm V) (s : V → V) : Prop where
  cyc : ∀ v, (f v).IsCycleOn (nbrs H v : Set V)
  first : ∀ v, s v ∈ nbrs H v
  tour : ∃ (d : V × V) (l : ℕ), H.Adj d.1 d.2 ∧ 0 < l ∧ l + 2 ≤ 4 * Fintype.card V ∧
    (dn f)^[l] d = d ∧ ∀ x, ∃ i, (dn f)^[i] d = (x, s x)

theorem exists_lab {H : SimpleGraph V} (hconn : H.Connected) (hn : 2 ≤ Fintype.card V) :
    ∃ f s, Lab H f s := by
  obtain ⟨A, hA, ⟨d₀, hd₀⟩, hc, hK, hbal⟩ := exists_arcs hconn hn
  have h1 : ∀ v, ∃ f : Equiv.Perm V, f.IsCycleOn (nbrs H v : Set V) ∧
      ∀ u ∈ nbrs H v, ((u, v) ∈ A ↔ (v, f u) ∈ A) := by
    intro v
    obtain ⟨f, hf, hf'⟩ := exists_cyc (nbrs H v) (Finset.univ.filter (fun u => (u, v) ∈ A))
      (Finset.univ.filter (fun u => (v, u) ∈ A))
      (fun u hu => (mem_nbrs H).mpr (hA _ (Finset.mem_filter.mp hu).2).symm)
      (fun u hu => (mem_nbrs H).mpr (hA _ (Finset.mem_filter.mp hu).2)) (hbal v).1 (hbal v).2
    refine ⟨f, hf, fun u hu => ?_⟩
    have := hf' u hu
    rw [Finset.mem_filter, Finset.mem_filter] at this
    simpa using this
  choose f₀ g1 g2 using h1
  obtain ⟨f, d, hf, hd, hall⟩ := exists_tour hA (f₀ := f₀)
    ⟨g1, fun u v huv => g2 v u ((mem_nbrs H).mpr huv.symm)⟩ hd₀ hK
  choose e he using hall
  have hs : ∀ x, (dn f).SameCycle d (x, f x (e x)) := fun x =>
    Equiv.Perm.sameCycle_apply_right.mpr (he x)
  refine ⟨f, fun x => f x (e x), hf.cyc,
    fun x => (mem_nbrs H).mpr (hA _ (hf.orbit hA hd (hs x))), d,
    Function.minimalPeriod (dn f) d, hA d hd, ?_, ?_, Function.iterate_minimalPeriod, fun x => ?_⟩
  · refine Function.IsPeriodicPt.minimalPeriod_pos (orderOf_pos (dn f)) ?_
    show (dn f)^[orderOf (dn f)] d = d
    rw [Equiv.Perm.iterate_eq_pow, pow_orderOf_eq_one]; rfl
  · have : (Finset.range (Function.minimalPeriod (dn f) d)).card ≤ A.card := by
      refine Finset.card_le_card_of_injOn (fun i => (dn f)^[i] d) ?_ ?_
      · intro i _
        refine hf.orbit hA hd ⟨i, ?_⟩
        rw [zpow_natCast]
        exact (congrFun (Equiv.Perm.iterate_eq_pow (dn f) i) d).symm
      · intro i hi j hj hij
        exact Function.iterate_injOn_Iio_minimalPeriod
          (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) hij
    rw [Finset.card_range] at this
    omega
  · obtain ⟨i, hi⟩ := (hs x).exists_nat_pow_eq
    exact ⟨i, by rw [Equiv.Perm.iterate_eq_pow]; exact hi⟩

end Decomposition

/-! ## The port labelling and the oblivious agent in the model -/

section Ports

variable {V : Type*} [Fintype V] {H : SimpleGraph V} {f : V → Equiv.Perm V} {s : V → V}

/-- The port of `v` that leads to `u`: its place in the cyclic order from `s v`. -/
def idx (H : SimpleGraph V) (f : V → Equiv.Perm V) (s : V → V) (v u : V) : ℕ :=
  if h : ∃ n < (nbrs H v).card, (f v ^ n) (s v) = u then Classical.choose h else 0

theorem Lab.idx_spec (R : Lab H f s) {v u : V} (hu : u ∈ nbrs H v) :
    idx H f s v u < (nbrs H v).card ∧ (f v ^ idx H f s v u) (s v) = u := by
  have h := (R.cyc v).exists_pow_eq (R.first v) hu
  unfold idx
  rw [dite_eq_left h]
  exact Classical.choose_spec h

theorem Lab.pow_mem (R : Lab H f s) (v : V) (p : ℕ) : (f v ^ p) (s v) ∈ nbrs H v :=
  (R.cyc v).1.mapsTo.perm_pow p (R.first v)

theorem mem_nbrs_symm {u v : V} (h : u ∈ nbrs H v) : v ∈ nbrs H u :=
  (mem_nbrs H).mpr ((mem_nbrs H).mp h).symm

/-- **The port graph of the cyclic orders**: port `p` of `v` leads to the `p`-th neighbour after
`s v`. -/
def cycPG (R : Lab H f s) (D : ℕ) (hD : ∀ v, (nbrs H v).card ≤ D) : PortGraph V D where
  degree v := (nbrs H v).card
  degree_le := hD
  nbr v p := (f v ^ p.val) (s v)
  nbr_inj v p q hp hq hpq h :=
    hpq (Fin.ext (((R.cyc v).pow_apply_eq_pow_apply (R.first v)).mp h |>.eq_of_lt_of_lt hp hq))
  rev v p := ⟨idx H f s ((f v ^ p.val) (s v)) v % D, Nat.mod_lt _ (by have := p.isLt; omega)⟩
  rev_valid v p _ := by
    have h1 := (R.idx_spec (mem_nbrs_symm (R.pow_mem v p.val))).1
    show idx H f s ((f v ^ p.val) (s v)) v % D < _
    rw [Nat.mod_eq_of_lt (h1.trans_le (hD _))]
    exact h1
  rev_spec v p _ := by
    have h1 := R.idx_spec (mem_nbrs_symm (R.pow_mem v p.val))
    show (f _ ^ (idx H f s ((f v ^ p.val) (s v)) v % D)) (s _) = v
    rw [Nat.mod_eq_of_lt (h1.1.trans_le (hD _))]
    exact h1.2

theorem cycPG_compat (R : Lab H f s) (D : ℕ) (hD : ∀ v, (nbrs H v).card ≤ D) (u v : V) :
    H.Adj u v ↔ ∃ p : Fin D, p.val < (cycPG R D hD).degree u ∧ (cycPG R D hD).nbr u p = v := by
  constructor
  · intro h
    have h1 := R.idx_spec ((mem_nbrs H).mpr h)
    exact ⟨⟨_, h1.1.trans_le (hD u)⟩, h1.1, h1.2⟩
  · rintro ⟨p, -, rfl⟩
    exact (mem_nbrs H).mp (R.pow_mem u p.val)

end Ports

/-- **The designer's labelling** of the instance: the cyclic orders of Theorem 3 when there are
some (two or more nodes), and any labelling on the one-node graph. -/
def oblPorts : PortChoice where
  relabel w := if h : ∃ (f : Fin w.n → Equiv.Perm (Fin w.n)) (s : Fin w.n → Fin w.n), Lab w.H f s
    then cycPG h.choose_spec.choose_spec w.D (nbrs_card_le w) else w.G
  compat w u v := by
    split
    · exact cycPG_compat _ _ _ u v
    · exact w.compat u v

/-- **The oblivious agent**: one state, the right-hand rule `i ↦ i + 1 mod d` (§1.1, p. 27); it
first leaves through port `0`. -/
def oblAuto : PortAutomaton where
  states := 1
  states_pos := Nat.one_pos
  step _ e _ := (0, match e with
    | none => 0
    | some i => i + 1)

/-- **The algorithm** of [Kosowski2012Decomposition] Theorem 3. -/
def obl : DPAlgo := ⟨oblPorts, oblAuto⟩

section Run

variable {w : GraphAgentInstance}

/-- The number that the agent adds up before the reduction modulo the degree. -/
def oblOut (e : Option (Fin w.D)) : ℕ := match e with
  | none => 0
  | some i => i.val + 1

/-- A move of the agent over the port graph `G` that the designer chose. -/
theorem move_obl {G : PortGraph (Fin w.n) w.D} (hG : oblPorts.relabel w = G) (c : Conf obl w)
    (h : 0 < G.degree c.1) (p : Fin w.D) (hp : p.val = oblOut c.2.2 % G.degree c.1) :
    move obl w c = (G.nbr c.1 p, (0 : Fin 1), some (G.rev c.1 p)) := by
  subst hG
  have hout : (output obl w c).2 = oblOut c.2.2 := by
    obtain ⟨v, st, _ | i⟩ := c <;> rfl
  have hex : exitPort obl w c h = p := by
    apply Fin.ext
    rw [hp, ← hout]; rfl
  unfold move
  rw [dite_eq_left (show 0 < (obl.ports.relabel w).degree c.1 from h), hex]
  rfl

variable {f : Fin w.n → Equiv.Perm (Fin w.n)} {s : Fin w.n → Fin w.n} (R : Lab w.H f s)
  (hG : oblPorts.relabel w = cycPG R w.D (nbrs_card_le w)) (hD : 0 < w.D)

/-- The configuration after the traversal of the arc `p`. -/
def arcConf (f : Fin w.n → Equiv.Perm (Fin w.n)) (s : Fin w.n → Fin w.n) (hD : 0 < w.D)
    (p : Fin w.n × Fin w.n) : Conf obl w :=
  (p.2, (0 : Fin 1), some ⟨idx w.H f s p.2 p.1 % w.D, Nat.mod_lt _ hD⟩)

include R hG in
theorem move_arc {u v : Fin w.n} (hu : w.H.Adj u v) :
    move obl w (arcConf f s hD (u, v)) = arcConf f s hD (dn f (u, v)) := by
  have hu' : u ∈ nbrs w.H v := (mem_nbrs w.H).mpr hu.symm
  obtain ⟨i1, i2⟩ := R.idx_spec hu'
  have hpos : 0 < (nbrs w.H v).card := by omega
  have hle := nbrs_card_le w v
  have hlt := Nat.mod_lt (idx w.H f s v u + 1) hpos
  have hnb : (f v ^ ((idx w.H f s v u + 1) % (nbrs w.H v).card)) (s v) = f v u := by
    rw [((R.cyc v).pow_apply_eq_pow_apply (R.first v)).mpr (Nat.mod_modEq _ _), pow_succ',
      Equiv.Perm.mul_apply, i2]
  rw [move_obl hG (arcConf f s hD (u, v)) hpos
    ⟨(idx w.H f s v u + 1) % (nbrs w.H v).card, by omega⟩ (by
      show _ = (idx w.H f s v u % w.D + 1) % (nbrs w.H v).card
      rw [Nat.mod_eq_of_lt (i1.trans_le hle)])]
  refine Prod.ext hnb (Prod.ext rfl ?_)
  show some _ = some _
  congr 1
  apply Fin.ext
  show idx w.H f s ((f v ^ ((idx w.H f s v u + 1) % (nbrs w.H v).card)) (s v)) v % w.D = _
  rw [hnb]; rfl

include R hG in
theorem move_first (v : Fin w.n) :
    move obl w (startConf obl w v) = arcConf f s hD (v, s v) := by
  have hpos : 0 < (nbrs w.H v).card := Finset.card_pos.mpr ⟨_, R.first v⟩
  rw [move_obl hG (startConf obl w v) hpos ⟨0, hD⟩ (Nat.zero_mod _).symm]
  rfl

include R hG in
theorem iter_arc {d : Fin w.n × Fin w.n} (hd : w.H.Adj d.1 d.2) (t : ℕ) :
    w.H.Adj ((dn f)^[t] d).1 ((dn f)^[t] d).2 ∧
      (move obl w)^[t] (arcConf f s hD d) = arcConf f s hD ((dn f)^[t] d) := by
  induction t with
  | zero => exact ⟨hd, rfl⟩
  | succ t ih =>
    obtain ⟨h1, h2⟩ := ih
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', h2]
    refine ⟨?_, move_arc R hG hD h1⟩
    exact (mem_nbrs w.H).mp ((R.cyc _).apply_mem_iff.mpr ((mem_nbrs w.H).mpr h1.symm))

include R hG hD in
/-- **Theorem 3 on an instance with a labelling**: from every start node the cycle has length at
most `4n − 2`, and the agent visits every node infinitely often. -/
theorem cycle_bound_explores :
    (∀ v₀ : Fin w.n, cycleLength obl w v₀ ≤ 4 * w.n - 2) ∧ Explores obl w := by
  obtain ⟨d, l, hd, hl0, hl, hper, hall⟩ := R.tour
  rw [Fintype.card_fin] at hl
  have hit := fun t => (iter_arc R hG hD hd t).2
  have hP : Function.IsPeriodicPt (move obl w) l (arcConf f s hD d) := by
    show (move obl w)^[l] _ = _
    rw [hit, hper]
  have hon : ∀ v₀ : Fin w.n, ∃ i, ∀ t, orbit obl w v₀ (t + 1) =
      (move obl w)^[t + i] (arcConf f s hD d) := by
    intro v₀
    obtain ⟨i, hi⟩ := hall v₀
    refine ⟨i, fun t => ?_⟩
    unfold orbit
    rw [Function.iterate_succ_apply, move_first R hG hD v₀, ← hi, ← hit, Function.iterate_add_apply]
  constructor
  · intro v₀
    obtain ⟨i, hi⟩ := hon v₀
    have hcpos : 0 < Fintype.card (Conf obl w) := Fintype.card_pos_iff.mpr ⟨startConf obl w v₀⟩
    have hcs : cycleStart obl w v₀ =
        (move obl w)^[Fintype.card (Conf obl w) - 1 + i] (arcConf f s hD d) := by
      unfold cycleStart
      rw [← hi, Nat.sub_add_cancel hcpos]
    have hper' : Function.IsPeriodicPt (move obl w) l (cycleStart obl w v₀) := by
      rw [hcs]; exact hP.apply_iterate _
    have := hper'.minimalPeriod_le hl0
    unfold cycleLength
    omega
  · intro v₀ u t
    obtain ⟨i, hi⟩ := hon v₀
    obtain ⟨j, hj⟩ := hall u
    have hM : t + i ≤ l * (t + i) := Nat.le_mul_of_pos_left _ hl0
    -- the arc before `(u, s u)` enters `u`; the arc `(u, s u)` is met after `j + l (t + i) + l` moves
    have hj' : (dn f)^[j + l - 1] d = ((f u)⁻¹ (s u), u) := by
      apply (dn f).injective
      rw [← Function.iterate_succ_apply' (dn f), show (j + l - 1).succ = j + l by omega,
        Function.iterate_add_apply, hper, hj, dn_apply, app_inv]
    refine ⟨j + l - 1 + l * (t + i) - i + 1, by omega, ?_⟩
    show (orbit obl w v₀ (j + l - 1 + l * (t + i) - i + 1)).1 = u
    rw [hi, show j + l - 1 + l * (t + i) - i + i = j + l - 1 + l * (t + i) by omega,
      Function.iterate_add_apply, (hP.mul_const (t + i)).eq, hit, hj']
    rfl

end Run

/-- **The one-node graph**: the agent stays, and the cycle has length `1 ≤ 4 · 1 − 2`. -/
theorem one_node (w : GraphAgentInstance) (hn : w.n = 1) :
    (∀ v₀ : Fin w.n, cycleLength obl w v₀ ≤ 4 * w.n - 2) ∧ Explores obl w := by
  have hsub : ∀ u v : Fin w.n, u = v :=
    fun u v => Fin.ext (by have := u.isLt; have := v.isLt; omega)
  have hfix : ∀ v₀ : Fin w.n, move obl w (startConf obl w v₀) = startConf obl w v₀ := by
    intro v₀
    unfold move
    split
    · rename_i h
      have := (obl.ports.compat w v₀ _).mpr ⟨⟨0, h.trans_le
        ((obl.ports.relabel w).degree_le _)⟩, h, rfl⟩
      exact absurd (hsub _ _) this.ne
    · rfl
  have horb : ∀ v₀ t, orbit obl w v₀ t = startConf obl w v₀ := fun v₀ t =>
    Function.iterate_fixed (hfix v₀) t
  constructor
  · intro v₀
    have hp : Function.IsPeriodicPt (move obl w) 1 (cycleStart obl w v₀) := by
      show move obl w (cycleStart obl w v₀) = cycleStart obl w v₀
      unfold cycleStart
      rw [horb]
      exact hfix v₀
    have := hp.minimalPeriod_le Nat.one_pos
    unfold cycleLength
    omega
  · intro v₀ u t
    exact ⟨t, le_rfl, hsub _ _⟩

/-- **[Kosowski2012Decomposition] Theorem 3 on every admitted instance**: the period is at most
`4n − 2`, and the oblivious agent explores the graph periodically from every start node. -/
theorem admitted_bound (w : GraphAgentInstance)
    (hw : parts_designer_ports.instanceOk axes_designer_ports w) :
    period obl w ≤ 4 * w.n - 2 ∧ Explores obl w := by
  have hconn : w.H.Connected := hw.2.2.2.2.2.2.1 trivial
  have hcyc : (∀ v₀ : Fin w.n, cycleLength obl w v₀ ≤ 4 * w.n - 2) ∧ Explores obl w := by
    by_cases hn : w.n = 1
    · exact one_node w hn
    · obtain ⟨v⟩ := hconn.nonempty
      have hv := v.isLt
      have h : ∃ (f : Fin w.n → Equiv.Perm (Fin w.n)) (s : Fin w.n → Fin w.n), Lab w.H f s :=
        exists_lab hconn (by rw [Fintype.card_fin]; omega)
      have R := h.choose_spec.choose_spec
      have hG : oblPorts.relabel w = cycPG R w.D (nbrs_card_le w) := dite_eq_left h
      have hD : 0 < w.D := (Finset.card_pos.mpr ⟨_, R.first v⟩).trans_le (nbrs_card_le w v)
      exact cycle_bound_explores R hG hD
  exact ⟨Finset.sup_le (fun v₀ _ => hcyc.1 v₀), hcyc.2⟩

/-! ## The survey's row -/

open MobilityMatters.Survey.Dispersion.PathInstance in
/-- The path of two nodes with one agent is an admitted instance (the inhabitation guard). -/
theorem path_admitted : model_designer_ports.admits obl (pathInst 0 1 le_rfl) := by
  have hconn : (SimpleGraph.pathGraph 2).Connected := SimpleGraph.pathGraph_connected 1
  refine ⟨rfl, ?_⟩
  dsimp only [Parts.instanceOk]
  refine ⟨?_, trivial, ?_, ⟨le_rfl, le_rfl, fun _ => rfl⟩, trivial, hconn, fun _ => hconn,
    fun _ u v huv => huv.symm, ?_, ?_, rfl, LabelSpaceOk.of_zero _ _ rfl⟩
  · exact (le_rfl : (1 : ℕ) ≤ 1)
  · intro i
    exact i.isLt
  · exact (le_rfl : (1 : ℕ) ≤ 1)
  · exact (inferInstance : Countable (Fin 2))

/-- **[Kosowski2012Decomposition] Theorem 3** (p. 36): on designer-chosen ports an oblivious agent
(one state, `0` bits) explores every connected graph with period at most `4n − 2`. -/
theorem obligation_Kosowski2012Decomposition_designer_ports_3 :
    Claims.exploration.obligation_Kosowski2012Decomposition_designer_ports_3_at_model := by
  refine ⟨obl, 0, ⟨⟨_, (Covers_finite _ _ _ _).mpr path_admitted⟩, trivial,
    fun w _ => ?_, ⟨fun w hw => ?_, fun w _ => ?_⟩, fun w hw => ?_⟩⟩
  · show Nat.clog 2 1 = 0
    exact Nat.clog_one_right 2
  · exact (admitted_bound w ((Covers_finite _ _ _ _).mp hw).2).1
  · exact modelDesignerPorts_timeBounded _ _ _ _ _
  · have hadm := (Covers_finite _ _ _ _).mp hw
    exact ⟨hadm.1, (admitted_bound w hadm.2).2⟩

end MobilityMatters.Survey.Exploration.Rows.DesignerPortsOblivious
