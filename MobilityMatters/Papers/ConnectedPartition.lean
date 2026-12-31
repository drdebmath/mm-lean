module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Data.Finset.Card

@[expose] public section

/-!
# Dobrev et al., Lemma 5.2: a connected partition of the unexplored nodes

Dobrev, Flocchini, Prencipe and Santoro, *Searching for a black hole in arbitrary networks*
(Distributed Computing 2006), Lemma 5.2, used by Algorithm 4 (`PartitionC`) of the two-agent
protocol `CompleteKnowledge` on a known map:

> Let `G` be 2-connected, `{V_ex, V_uex}` a partition of `V` with `G[V_ex]` connected,
> `(u, v)` an edge with `u ∈ V_ex`, `v ∈ V_uex`, and `1 ≤ s < |V_uex|`. Then `V_uex` splits
> into `V₁ ∋ v` with `|V₁| = s` and `V₂` such that every connected component of `G[V₁]` and of
> `G[V₂]` has an edge to `V_ex`.

The paper's proof goes through the block tree of `G[V_uex]` and Lemma 5.1 (a special case of
the Győri–Lovász theorem).  Here is a direct proof by one-node extensions, which needs neither
blocks nor st-numberings, nor the connectivity of `G[V_ex]`.

Call `W ⊆ U` *good* if every node of `W` has a walk inside `W` to a neighbour of `S`
(equivalently, every component of `G[W]` has an edge to `S`).  Start with `X = {v}`.  If `X`
and `Y = U \ X` are good and `Y ≠ ∅`, some `w ∈ Y` is adjacent to `S ∪ X` and `Y \ {w}` is
good; then `X ∪ {w}` and `Y \ {w}` are good.  To find `w`: for `c ∈ Y` let `Bad c` be the
nodes of `Y \ {c}` that do not reach `S` inside `Y \ {c}`.  If every `Bad c` is empty, take any
`w ∈ Y` adjacent to `S`.  Otherwise take `c` with `Bad c ≠ ∅` of least size; every
`w ∈ Bad c` has `Bad w ⊊ Bad c`, hence `Bad w = ∅`; and since `G - c` is connected, a path
from `Bad c` to `S` avoiding `c` leaves `Bad c` along an edge into `X`.

Main results: `exists_partition` (with an explicit avoidance hypothesis) and
`dobrev_lemma_5_2` (Mathlib statement, with components of the induced graphs).
-/

namespace MobilityMatters.Papers.ConnectedPartition

open Finset

variable {V : Type*} (G : SimpleGraph V)

/-- One step of a walk that stays inside `W` (the first node of the walk is not constrained). -/
def StepIn (W : Finset V) (a b : V) : Prop := G.Adj a b ∧ b ∈ W

/-- `x` reaches a neighbour of `S` by a walk whose later nodes stay inside `W`. -/
def ReachS (S W : Finset V) (x : V) : Prop :=
  ∃ y, Relation.ReflTransGen (StepIn G W) x y ∧ ∃ z ∈ S, G.Adj y z

/-- Every node of `W` reaches a neighbour of `S` inside `W`. -/
def Good (S W : Finset V) : Prop := ∀ x ∈ W, ReachS G S W x

variable {G}

theorem ReachS.mono {S W W' : Finset V} (h : W ⊆ W') {x : V} (hx : ReachS G S W x) :
    ReachS G S W' x := by
  obtain ⟨y, hxy, hy⟩ := hx
  exact ⟨y, Relation.ReflTransGen.mono (fun a b (hab : StepIn G W a b) => ⟨hab.1, h hab.2⟩) _ _ hxy, hy⟩

theorem ReachS.of_adj_S {S W : Finset V} {x z : V} (hz : z ∈ S) (h : G.Adj x z) :
    ReachS G S W x := ⟨x, .refl, z, hz, h⟩

theorem ReachS.head {S W : Finset V} {x x' : V} (h : G.Adj x x') (hx' : x' ∈ W)
    (hr : ReachS G S W x') : ReachS G S W x := by
  obtain ⟨y, hxy, hy⟩ := hr
  exact ⟨y, .head ⟨h, hx'⟩ hxy, hy⟩

/-- A node that does not reach `S` inside `W` can be deleted from every walk that does. -/
theorem ReachS.avoid [DecidableEq V] {S W : Finset V} {w x : V} (hx : ReachS G S W x)
    (hw : ¬ ReachS G S W w) : ReachS G S (W.erase w) x := by
  obtain ⟨y, hxy, z, hz, hyz⟩ := hx
  induction hxy using Relation.ReflTransGen.head_induction_on with
  | refl => exact .of_adj_S hz hyz
  | @head a a' haa' _ ih =>
    have hr : ReachS G S W a' := ⟨_, by assumption, z, hz, hyz⟩
    have hne : a' ≠ w := by rintro rfl; exact hw hr
    exact .head haa'.1 (mem_erase.mpr ⟨hne, haa'.2⟩) ih

/-- Walks may be taken not to return to their first node. -/
theorem ReachS.erase_self [DecidableEq V] {S W : Finset V} {x : V} (hx : ReachS G S W x) :
    ReachS G S (W.erase x) x := by
  obtain ⟨y, hxy, z, hz, hyz⟩ := hx
  suffices ∀ a, Relation.ReflTransGen (StepIn G W) a y →
      ReachS G S (W.erase x) a ∨ ReachS G S (W.erase x) x by
    rcases this x hxy with h | h <;> exact h
  intro a ha
  induction ha using Relation.ReflTransGen.head_induction_on with
  | refl => exact .inl (.of_adj_S hz hyz)
  | @head a a' haa' _ ih =>
    rcases ih with h | h
    · by_cases hx : a' = x
      · subst hx; exact .inr h
      · exact .inl (.head haa'.1 (mem_erase.mpr ⟨hx, haa'.2⟩) h)
    · exact .inr h

/-- A walk from a node with a property to a node without it crosses the boundary. -/
theorem exists_cross {R : V → V → Prop} {P : V → Prop} {a b : V}
    (hab : Relation.ReflTransGen R a b) (ha : P a) (hb : ¬ P b) :
    ∃ c d, R c d ∧ P c ∧ ¬ P d := by
  induction hab with
  | refl => exact absurd ha hb
  | @tail c d _ hcd ih =>
    by_cases hc : P c
    · exact ⟨c, d, hcd, hc, hb⟩
    · exact ih hc

/-- The 2-connectivity of `G`, in the form used: every node `b` of `U` other than `c ∈ U`
has a walk to `S` avoiding `c`. -/
def AvoidReach (G : SimpleGraph V) (S U : Finset V) : Prop :=
  ∀ c ∈ U, ∀ b ∈ U, b ≠ c →
    ∃ e ∈ S, Relation.ReflTransGen (fun a a' => G.Adj a a' ∧ a' ≠ c) b e

open Classical in
/-- **The extension step.** If `X` and `Y = U \ X` are good and `Y ≠ ∅`, some `w ∈ Y`
adjacent to `S ∪ X` leaves `Y \ {w}` good. -/
theorem exists_extension [DecidableEq V] {S X Y : Finset V}
    (hav : AvoidReach G S (X ∪ Y)) (hSY : Disjoint S Y) (hcover : ∀ x, x ∈ S ∨ x ∈ X ∨ x ∈ Y)
    (hY : Good G S Y) (hYne : Y.Nonempty) :
    ∃ w ∈ Y, (∃ z ∈ S ∪ X, G.Adj w z) ∧ Good G S (Y.erase w) := by
  let bad : V → Finset V := fun c => (Y.erase c).filter fun y => ¬ ReachS G S (Y.erase c) y
  have mem_bad : ∀ {c y}, y ∈ bad c ↔ y ≠ c ∧ y ∈ Y ∧ ¬ ReachS G S (Y.erase c) y := by
    intro c y; simp [bad, and_assoc]
  have good_of_bad : ∀ c, bad c = ∅ → Good G S (Y.erase c) := by
    intro c hc y hy
    by_contra hr
    have : y ∈ bad c := mem_bad.mpr ⟨(mem_erase.mp hy).1, (mem_erase.mp hy).2, hr⟩
    simp [hc] at this
  -- `c` reaches `S` inside `Y \ {c}`
  have hself : ∀ c ∈ Y, ReachS G S (Y.erase c) c := fun c hc => (hY c hc).erase_self
  by_cases hex : ∃ c ∈ Y, (bad c).Nonempty
  · obtain ⟨c, hc, hmin⟩ := exists_min_image (Y.filter fun c => (bad c).Nonempty)
      (fun c => (bad c).card) (by obtain ⟨c, hc, hn⟩ := hex; exact ⟨c, mem_filter.mpr ⟨hc, hn⟩⟩)
    obtain ⟨hcY, hcne⟩ := mem_filter.mp hc
    -- every `w ∈ bad c` has `bad w = ∅`
    have hsub : ∀ w ∈ bad c, bad w ⊆ (bad c).erase w := by
      intro w hw y hy
      obtain ⟨hwc, hwY, hwr⟩ := mem_bad.mp hw
      obtain ⟨hyw, hyY, hyr⟩ := mem_bad.mp hy
      refine mem_erase.mpr ⟨hyw, mem_bad.mpr ⟨?_, hyY, ?_⟩⟩
      · rintro rfl
        exact hyr (((hself y hcY).avoid hwr).mono (by
          intro t ht; simp only [mem_erase] at ht ⊢; exact ⟨ht.1, ht.2.2⟩))
      · intro hr
        exact hyr ((hr.avoid hwr).mono (by
          intro t ht; simp only [mem_erase] at ht ⊢; exact ⟨ht.1, ht.2.2⟩))
    have hgood : ∀ w ∈ bad c, Good G S (Y.erase w) := by
      intro w hw
      apply good_of_bad
      by_contra hne
      have hlt : (bad w).card < (bad c).card :=
        lt_of_le_of_lt (card_le_card (hsub w hw)) (card_erase_lt_of_mem hw)
      have hwY := (mem_bad.mp hw).2.1
      exact absurd (hmin w (mem_filter.mpr ⟨hwY, nonempty_iff_ne_empty.mpr hne⟩)) (not_le.mpr hlt)
    -- leave `bad c` along a walk to `S` that avoids `c`
    obtain ⟨b, hb⟩ := hcne
    obtain ⟨hbc, hbY, -⟩ := mem_bad.mp hb
    obtain ⟨e, heS, hbe⟩ := hav c (mem_union_right _ hcY) b (mem_union_right _ hbY) hbc
    have heb : e ∉ bad c := fun he =>
      Finset.disjoint_left.mp hSY heS (mem_bad.mp he).2.1
    obtain ⟨q, q', ⟨hqq', hq'c⟩, hq, hq'⟩ := exists_cross (P := (· ∈ bad c)) hbe hb heb
    obtain ⟨-, hqY, hqr⟩ := mem_bad.mp hq
    refine ⟨q, hqY, ⟨q', ?_, hqq'⟩, hgood q hq⟩
    -- `q'` is neither in `S` nor in `Y`
    have hq'S : q' ∉ S := fun h => hqr (.of_adj_S h hqq')
    have hq'Y : q' ∉ Y := by
      intro h
      have : ReachS G S (Y.erase c) q' := by
        by_contra hn; exact hq' (mem_bad.mpr ⟨hq'c, h, hn⟩)
      exact hqr (.head hqq' (mem_erase.mpr ⟨hq'c, h⟩) this)
    rcases hcover q' with h | h | h
    · exact absurd h hq'S
    · exact mem_union_right _ h
    · exact absurd h hq'Y
  · push Not at hex
    obtain ⟨y, hy⟩ := hYne
    obtain ⟨y', hyy', z, hz, hy'z⟩ := hY y hy
    have hy' : y' ∈ Y := by
      rcases hyy'.cases_tail with h | ⟨_, -, h⟩
      · exact h ▸ hy
      · exact h.2
    exact ⟨y', hy', ⟨z, mem_union_left _ hz, hy'z⟩,
      good_of_bad _ (hex y' hy')⟩


/-- Every node outside `S ∪ {v}` reaches `S` inside `Sᶜ \ {v}` (from the avoidance property). -/
theorem good_erase [Fintype V] [DecidableEq V] {S : Finset V} {v : V}
    (hav : AvoidReach G S Sᶜ) (hv : v ∈ Sᶜ) : Good G S (Sᶜ.erase v) := by
  intro y hy
  obtain ⟨hyv, hyS⟩ := mem_erase.mp hy
  obtain ⟨e, heS, hye⟩ := hav v hv y hyS hyv
  suffices ∀ a, Relation.ReflTransGen (fun a a' => G.Adj a a' ∧ a' ≠ v) a e → a ∉ S →
      ReachS G S (Sᶜ.erase v) a from this y hye (mem_compl.mp hyS)
  intro a ha
  induction ha using Relation.ReflTransGen.head_induction_on with
  | refl => intro h; exact absurd heS h
  | @head a a' haa' _ ih =>
    intro _
    by_cases h : a' ∈ S
    · exact .of_adj_S h haa'.1
    · exact .head haa'.1 (mem_erase.mpr ⟨haa'.2, mem_compl.mpr h⟩) (ih h)

/-- **The chain.** For every `1 ≤ k ≤ |Sᶜ|` there is a good `A ⊆ Sᶜ` with `|A| = k`, `v ∈ A`
and `Sᶜ \ A` good. -/
theorem exists_partition [Fintype V] [DecidableEq V] {S : Finset V} {u v : V}
    (hav : AvoidReach G S Sᶜ) (hu : u ∈ S) (hv : v ∉ S) (huv : G.Adj v u) :
    ∀ k, 1 ≤ k → k ≤ Sᶜ.card →
      ∃ A ⊆ Sᶜ, A.card = k ∧ v ∈ A ∧ Good G S A ∧ Good G S (Sᶜ \ A) := by
  intro k hk1
  induction k, hk1 using Nat.le_induction with
  | base =>
    intro _
    refine ⟨{v}, by simpa using hv, card_singleton v, mem_singleton_self v, ?_, ?_⟩
    · intro x hx
      rw [mem_singleton.mp hx]
      exact .of_adj_S hu huv
    · rw [sdiff_singleton_eq_erase]
      exact good_erase hav (mem_compl.mpr hv)
  | succ k hk ih =>
    intro hk'
    obtain ⟨A, hAS, hAk, hvA, hA, hY⟩ := ih (by omega)
    have hYne : (Sᶜ \ A).Nonempty := by
      rw [← card_pos, card_sdiff_of_subset hAS]; omega
    have hunion : A ∪ (Sᶜ \ A) = Sᶜ := union_sdiff_of_subset hAS
    obtain ⟨w, hwY, ⟨z, hz, hwz⟩, hgood⟩ := exists_extension (X := A) (by rw [hunion]; exact hav)
      (by rw [disjoint_left]; intro x hx h; exact (mem_compl.mp (mem_sdiff.mp h).1) hx)
      (by
        intro x
        by_cases hx : x ∈ S
        · exact .inl hx
        · by_cases hxA : x ∈ A
          · exact .inr (.inl hxA)
          · exact .inr (.inr (mem_sdiff.mpr ⟨mem_compl.mpr hx, hxA⟩)))
      hY hYne
    obtain ⟨hwS, hwA⟩ := mem_sdiff.mp hwY
    refine ⟨insert w A, insert_subset hwS hAS, by rw [card_insert_of_notMem hwA, hAk],
      mem_insert_of_mem hvA, ?_, by rw [sdiff_insert]; exact hgood⟩
    intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · rcases mem_union.mp hz with hz | hz
      · exact .of_adj_S hz hwz
      · exact .head hwz (mem_insert_of_mem hz) ((hA z hz).mono (subset_insert _ _))
    · exact (hA x hx).mono (subset_insert _ _)

/-- A good set, read through Mathlib's induced graph: every connected component of `G[A]`
has an edge to `S`. -/
theorem components_of_good {S A : Finset V} (hA : Good G S A) :
    ∀ C : (G.induce (A : Set V)).ConnectedComponent, ∃ x ∈ C.supp, ∃ z ∈ S, G.Adj x.1 z := by
  intro C
  induction C using SimpleGraph.ConnectedComponent.ind with
  | h x =>
    obtain ⟨y, hxy, z, hz, hyz⟩ := hA x.1 x.2
    have key : ∀ a, Relation.ReflTransGen (StepIn G A) a y → ∀ ha : a ∈ A,
        ∃ hy : y ∈ A, (G.induce (A : Set V)).Reachable ⟨a, ha⟩ ⟨y, hy⟩ := by
      intro a h
      induction h using Relation.ReflTransGen.head_induction_on with
      | refl => intro ha; exact ⟨ha, .refl _⟩
      | @head a a' haa' _ ih =>
        intro ha
        obtain ⟨hy, hr⟩ := ih haa'.2
        refine ⟨hy, SimpleGraph.Reachable.trans ?_ hr⟩
        exact SimpleGraph.Adj.reachable (by simpa using haa'.1)
    obtain ⟨hy, hr⟩ := key x.1 hxy x.2
    exact ⟨⟨y, hy⟩, (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mpr
      (SimpleGraph.ConnectedComponent.sound hr).symm, z, hz, hyz⟩

/-- The avoidance property follows from 2-connectivity in Mathlib's form: deleting any one
node leaves the induced graph preconnected. -/
theorem avoidReach_of_twoConnected [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hG : ∀ c : V, (G.induce ({c}ᶜ : Set V)).Preconnected) {S : Finset V} {u : V}
    (hu : u ∈ S) : AvoidReach G S Sᶜ := by
  intro c hc b _ hbc
  have huc : u ≠ c := by rintro rfl; exact (mem_compl.mp hc) hu
  have hr := (SimpleGraph.reachable_iff_reflTransGen _ _).mp
    (hG c (⟨b, hbc⟩ : ({c}ᶜ : Set V)) ⟨u, huc⟩)
  refine ⟨u, hu, ?_⟩
  have := Relation.ReflTransGen.lift (p := fun a a' : V => G.Adj a a' ∧ a' ≠ c)
    (fun x : ({c}ᶜ : Set V) => x.1) (fun x y hxy => ⟨by simpa using hxy, y.2⟩) _ _ hr
  exact this

/-- **Dobrev et al. 2006, Lemma 5.2.** Let `G` be 2-connected (no single node disconnects
it), `S = V_ex` with `G[S]` connected, `(u, v)` an edge with `u ∈ S`, `v ∉ S`, and
`1 ≤ s < |V \ S|`.  Then `V \ S` splits into `V₁ ∋ v` of size `s` and `V₂` such that every
connected component of `G[V₁]` and of `G[V₂]` has an edge to `S`.  (The connectivity of
`G[S]` is not needed, and `s = |V \ S|` is allowed with `V₂ = ∅`.) -/
theorem dobrev_lemma_5_2 [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hG : ∀ c : V, (G.induce ({c}ᶜ : Set V)).Preconnected)
    (S : Finset V) (_hS : (G.induce (S : Set V)).Connected)
    (u v : V) (hu : u ∈ S) (hv : v ∉ S) (huv : G.Adj u v)
    (s : ℕ) (hs1 : 1 ≤ s) (hs : s < Sᶜ.card) :
    ∃ V₁ V₂ : Finset V, Disjoint V₁ V₂ ∧ V₁ ∪ V₂ = Sᶜ ∧ V₁.card = s ∧ v ∈ V₁ ∧
      (∀ C : (G.induce (V₁ : Set V)).ConnectedComponent,
        ∃ x ∈ C.supp, ∃ z ∈ S, G.Adj x.1 z) ∧
      (∀ C : (G.induce (V₂ : Set V)).ConnectedComponent,
        ∃ x ∈ C.supp, ∃ z ∈ S, G.Adj x.1 z) := by
  obtain ⟨A, hAS, hAs, hvA, hA, hB⟩ :=
    exists_partition (avoidReach_of_twoConnected G hG hu) hu hv huv.symm s hs1 hs.le
  exact ⟨A, Sᶜ \ A, disjoint_sdiff, union_sdiff_of_subset hAS, hAs, hvA,
    components_of_good hA, components_of_good hB⟩

end MobilityMatters.Papers.ConnectedPartition
