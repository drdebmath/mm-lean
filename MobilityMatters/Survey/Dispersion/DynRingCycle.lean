module

public import MobilityMatters.Assemble.GraphAgents.DynCapCore
public import MobilityMatters.Assemble.GraphAgents.ComposeFacts

@[expose] public section

/-!
# The ring of a chiral ring instance (11 Nov 2026)

Lemma 1 of the plan of `proof/dispersion-dynamics.md` §9.  On an admitted instance of the
capability model of `dynamic-ring` (topology `ring`: the footprint is connected and 2-regular;
chirality: `PortsChiral`):

* every node has two ports, `succ v := nbr v 0` and `pred v := nbr v 1` are inverse, and the
  footprint's neighbours of `v` are `succ v` and `pred v`;
* the walk of the ring view is the iterate of `succ` (`ringWalk_eq`);
* `succ` has minimal period `n` at every node: `succ^[a] v` for `a < n` lists every node once
  (`cycle_period`, `iterate_surj`);
* a round's graph (connected, a spanning subgraph of the footprint) misses at most one edge of the
  ring (`one_missing`).
-/

namespace MobilityMatters.Survey.Dispersion.DynRingCycle

open MobilityMatters.Formalization MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Graphs.AgentsRound Function
open MobilityMatters.Assemble.GraphAgents.Compose

/-! ## The abstract cycle -/

section abstract

variable {V : Type} [Fintype V] (f g : V → V) (hgf : ∀ x, g (f x) = x) (hfg : ∀ x, f (g x) = x)
  (H : SimpleGraph V) (hH : H.Connected) (hadj : ∀ x y, H.Adj x y → y = f x ∨ y = g x)
include hgf hfg

/-- `f` is injective, because `g` is a left inverse of it. This makes every orbit of `f` periodic, which `period_pos` uses. -/
theorem f_injective : Injective f := LeftInverse.injective hgf

/-- The minimal period of `f` at any node `x` is positive. It follows from injectivity of `f` on the finite type, and it is needed to take `f^[minimalPeriod f x - 1]` in `g_iterate` and to reduce modulo the period in `cycle_period`. -/
theorem period_pos (x : V) : 0 < minimalPeriod f x :=
  minimalPeriod_pos_of_mem_periodicPts ((f_injective f g hgf hfg).mem_periodicPts x)

/-- `g` is an iterate of `f`. -/
theorem g_iterate (x : V) (a : ℕ) : ∃ b, g (f^[a] x) = f^[b] x := by
  cases a with
  | zero =>
    have hp := period_pos f g hgf hfg x
    refine ⟨minimalPeriod f x - 1, ?_⟩
    have h1 : f^[minimalPeriod f x] x = f (f^[minimalPeriod f x - 1] x) := by
      rw [← iterate_succ_apply' f]
      congr 1
      omega
    rw [iterate_zero_apply]
    conv_lhs => rw [← (iterate_minimalPeriod (f := f) (x := x)), h1, hgf]
  | succ a =>
    exact ⟨a, by rw [iterate_succ_apply', hgf]⟩

include hH hadj in
/-- **Every node is an iterate of `f` at `x`.** -/
theorem iterate_cover (x y : V) : ∃ a, f^[a] x = y := by
  have hwalk : ∀ (u v : V) (p : H.Walk u v), (∃ a, f^[a] x = u) → ∃ a, f^[a] x = v := by
    intro u v p
    induction p with
    | nil => exact id
    | cons h _ ih =>
      intro ⟨a, ha⟩
      apply ih
      rcases hadj _ _ h with h' | h'
      · exact ⟨a + 1, by rw [iterate_succ_apply', ha, h']⟩
      · obtain ⟨b, hb⟩ := g_iterate f g hgf hfg x a
        exact ⟨b, by rw [h', ← ha, hb]⟩
  obtain ⟨p⟩ := hH.preconnected x y
  exact hwalk x y p ⟨0, rfl⟩

include hH hadj in
/-- **The minimal period is the number of nodes.** -/
theorem cycle_period (x : V) : minimalPeriod f x = Fintype.card V := by
  have hp := period_pos f g hgf hfg x
  apply le_antisymm
  · have hinj : Injective fun j : Fin (minimalPeriod f x) => f^[j.val] x := by
      intro i j hij
      exact Fin.ext (iterate_injOn_Iio_minimalPeriod (Set.mem_Iio.2 i.isLt)
        (Set.mem_Iio.2 j.isLt) hij)
    simpa using Fintype.card_le_of_injective _ hinj
  · have hsurj : Surjective fun j : Fin (minimalPeriod f x) => f^[j.val] x := by
      intro y
      obtain ⟨a, ha⟩ := iterate_cover f g hgf hfg H hH hadj x y
      exact ⟨⟨a % minimalPeriod f x, Nat.mod_lt _ hp⟩, by
        show f^[a % minimalPeriod f x] x = y
        rw [iterate_mod_minimalPeriod_eq, ha]⟩
    simpa using Fintype.card_le_of_surjective _ hsurj

end abstract

/-! ## The ring of an instance -/

/-- The clockwise neighbour: through the port `0`. -/
noncomputable def succ (w : GraphAgentInstance) (v : Fin w.n) : Fin w.n := (ringStep w v 0).1

/-- The anticlockwise neighbour: through the port `1`. -/
noncomputable def pred (w : GraphAgentInstance) (v : Fin w.n) : Fin w.n := (ringStep w v 1).1

section inst

variable {axes : GraphAgentAxes} {goal : GraphAgentGoal} (ht : axes.topology = .ring)
  {w : GraphAgentInstance} (hw : (partsOf axes goal).instanceOk axes w)
include ht hw

/-- On an admitted instance with topology `ring`, the footprint `w.H` is connected and 2-regular. It is read off the instance's topology field and is the starting point for `degree_two`, `adj_iff` and the period results. -/
theorem isRing : w.H.Connected ∧ (letI := w.hAdj; w.H.IsRegularOfDegree 2) := by
  have h : (topologyOfAxes axes.topology goal.family axes.orientation).ok w := hw.2.2.2.2.2.1
  exact (show (topologyOf .ring).ok w from by simpa [topologyOfAxes, ht] using h)

/-- **Every node has two ports.** -/
theorem degree_two (v : Fin w.n) : w.G.degree v = 2 := by
  classical
  let _ := w.hAdj
  have hreg : w.H.degree v = 2 := (isRing ht hw).2 v
  rw [← SimpleGraph.card_neighborFinset_eq_degree] at hreg
  have hset : w.H.neighborFinset v =
      (Finset.univ.filter fun q : Fin w.D => q.val < w.G.degree v).image (w.G.nbr v) := by
    ext y
    rw [SimpleGraph.mem_neighborFinset, w.compat, Finset.mem_image]
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact ⟨q, Finset.mem_filter.2 ⟨Finset.mem_univ _, hq⟩, rfl⟩
    · rintro ⟨q, hq, rfl⟩
      exact ⟨q, (Finset.mem_filter.1 hq).2, rfl⟩
  have hinj : Set.InjOn (w.G.nbr v)
      ↑(Finset.univ.filter fun q : Fin w.D => q.val < w.G.degree v) := by
    intro p hp q hq hpq
    by_contra hne
    exact w.G.nbr_inj v p q (Finset.mem_filter.1 hp).2 (Finset.mem_filter.1 hq).2 hne hpq
  rw [hset, Finset.card_image_of_injOn hinj] at hreg
  have hc : (Finset.univ.filter fun q : Fin w.D => q.val < w.G.degree v).card =
      min w.D (w.G.degree v) := by
    have := Fin.card_filter_val_lt (n := w.D) (m := w.G.degree v)
    simpa using this
  rw [hc] at hreg
  have := w.G.degree_le v
  omega

/-- The port bound `w.D` is at least `2`: every node has degree `2` (`degree_two`) and the degree never exceeds `w.D`. It guarantees that ports `0` and `1` exist, so `succ_eq`, `pred_eq` and the reverse-port lemmas are well formed. -/
theorem two_le_D (v : Fin w.n) : 2 ≤ w.D := degree_two ht hw v ▸ w.G.degree_le v

theorem succ_eq (v : Fin w.n) : succ w v = w.G.nbr v ⟨0, by have := two_le_D ht hw v; omega⟩ := by
  have h : 0 < w.D := by have := two_le_D ht hw v; omega
  unfold succ ringStep
  rw [dite_eq_left h]

theorem pred_eq (v : Fin w.n) : pred w v = w.G.nbr v ⟨1, by have := two_le_D ht hw v; omega⟩ := by
  have h : 1 < w.D := by have := two_le_D ht hw v; omega
  unfold pred ringStep
  rw [dite_eq_left h]

/-- **The footprint's neighbours of `v` are `succ v` and `pred v`.** -/
theorem adj_iff (v y : Fin w.n) : w.H.Adj v y ↔ y = succ w v ∨ y = pred w v := by
  rw [w.compat, succ_eq ht hw, pred_eq ht hw, degree_two ht hw]
  constructor
  · rintro ⟨q, hq, rfl⟩
    rcases (show q.val = 0 ∨ q.val = 1 by omega) with h | h
    · left; congr 1; exact Fin.ext h
    · right; congr 1; exact Fin.ext h
  · rintro (rfl | rfl)
    · exact ⟨_, by show 0 < 2; norm_num, rfl⟩
    · exact ⟨_, by show 1 < 2; norm_num, rfl⟩

variable (hc : PortsChiral w)
include hc

theorem rev0 (v : Fin w.n) :
    (w.G.rev v ⟨0, by have := two_le_D ht hw v; omega⟩).val = 1 := by
  have := hc v ⟨0, by have := two_le_D ht hw v; omega⟩ (by rw [degree_two ht hw]; norm_num)
  simpa using this

theorem rev1 (v : Fin w.n) :
    (w.G.rev v ⟨1, by have := two_le_D ht hw v; omega⟩).val = 0 := by
  have := hc v ⟨1, by have := two_le_D ht hw v; omega⟩ (by rw [degree_two ht hw]; norm_num)
  simp at this
  omega

theorem pred_succ (v : Fin w.n) : pred w (succ w v) = v := by
  have hs := w.G.rev_spec v ⟨0, by have := two_le_D ht hw v; omega⟩
    (by rw [degree_two ht hw]; norm_num)
  rw [pred_eq ht hw, succ_eq ht hw]
  convert hs using 2
  exact Fin.ext (rev0 ht hw hc v).symm

theorem succ_pred (v : Fin w.n) : succ w (pred w v) = v := by
  have hs := w.G.rev_spec v ⟨1, by have := two_le_D ht hw v; omega⟩
    (by rw [degree_two ht hw]; norm_num)
  rw [succ_eq ht hw, pred_eq ht hw]
  convert hs using 2
  exact Fin.ext (rev1 ht hw hc v).symm

/-- **The walk of the ring view is the iterate of `succ`.** -/
theorem ringWalk_eq (v : Fin w.n) (d : ℕ) : ringWalk w v d = ((succ w)^[d] v, 0) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    have h : 0 < w.D := by have := two_le_D ht hw v; omega
    show ringStep w (ringWalk w v d).1 (ringWalk w v d).2 = _
    rw [ih, Function.iterate_succ_apply']
    unfold ringStep
    rw [dite_eq_left h]
    have hr := rev0 ht hw hc ((succ w)^[d] v)
    congr 1
    · exact (succ_eq ht hw _).symm
    · split_ifs with h'
      · exact absurd (h'.symm.trans hr) (by norm_num)
      · rfl

/-- **`succ` has minimal period `n`.** -/
theorem period (v : Fin w.n) : Function.minimalPeriod (succ w) v = w.n := by
  have := cycle_period (succ w) (pred w) (pred_succ ht hw hc) (succ_pred ht hw hc) w.H
    (isRing ht hw).1 (fun x y h => (adj_iff ht hw x y).1 h) v
  simpa using this

theorem iterate_n (v : Fin w.n) : (succ w)^[w.n] v = v := by
  have := Function.iterate_minimalPeriod (f := succ w) (x := v)
  rwa [period ht hw hc] at this

theorem iterate_inj (v : Fin w.n) {a b : ℕ} (ha : a < w.n) (hb : b < w.n)
    (h : (succ w)^[a] v = (succ w)^[b] v) : a = b :=
  Function.iterate_injOn_Iio_minimalPeriod (f := succ w) (x := v)
    (Set.mem_Iio.2 (by rw [period ht hw hc]; exact ha))
    (Set.mem_Iio.2 (by rw [period ht hw hc]; exact hb)) h

theorem iterate_surj (v y : Fin w.n) : ∃ a < w.n, (succ w)^[a] v = y := by
  obtain ⟨a, ha⟩ := iterate_cover (succ w) (pred w) (pred_succ ht hw hc) (succ_pred ht hw hc) w.H
    (isRing ht hw).1 (fun x y h => (adj_iff ht hw x y).1 h) v y
  have hp : 0 < w.n := by
    rw [← period ht hw hc v]
    exact period_pos _ _ (pred_succ ht hw hc) (succ_pred ht hw hc) v
  refine ⟨a % w.n, Nat.mod_lt _ hp, ?_⟩
  have hper := period ht hw hc v
  have := Function.iterate_mod_minimalPeriod_eq (f := succ w) (x := v) (n := a)
  rw [hper] at this
  rw [this, ha]

theorem pred_iterate (v : Fin w.n) (a : ℕ) : pred w ((succ w)^[a + 1] v) = (succ w)^[a] v := by
  rw [Function.iterate_succ_apply', pred_succ ht hw hc]

/-- **A round's graph misses at most one edge of the ring.** -/
theorem one_missing (G : SimpleGraph (Fin w.n)) (hG : G ≤ w.H) (hconn : G.Connected) (v : Fin w.n)
    {a b : ℕ} (hab : a < b) (hb : b < w.n)
    (ha : ¬ G.Adj ((succ w)^[a] v) ((succ w)^[a + 1] v)) :
    G.Adj ((succ w)^[b] v) ((succ w)^[b + 1] v) := by
  by_contra hb'
  -- the arc `a + 1 … b` is closed under the round's graph
  let A : Fin w.n → Prop := fun x => ∃ c, a < c ∧ c ≤ b ∧ (succ w)^[c] v = x
  have hclosed : ∀ x y, A x → G.Adj x y → A y := by
    rintro x y ⟨c, hac, hcb, rfl⟩ hxy
    rcases (adj_iff ht hw _ y).1 (hG hxy) with rfl | rfl
    · by_cases hcb' : c = b
      · subst hcb'
        exact absurd (by rwa [← Function.iterate_succ_apply' (succ w)] at hxy) hb'
      · exact ⟨c + 1, by omega, by omega, Function.iterate_succ_apply' _ _ _⟩
    · obtain ⟨c', rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
      rw [pred_iterate ht hw hc]
      by_cases hca : c' = a
      · subst hca
        rw [pred_iterate ht hw hc] at hxy
        exact absurd hxy.symm ha
      · exact ⟨c', by omega, by omega, rfl⟩
  have hwalk : ∀ (x y : Fin w.n) (p : G.Walk x y), A x → A y := by
    intro x y p
    induction p with
    | nil => exact id
    | cons h _ ih => exact fun hx => ih (hclosed _ _ hx h)
  obtain ⟨p⟩ := hconn.preconnected ((succ w)^[b] v) ((succ w)^[a] v)
  obtain ⟨c, hac, hcb, hceq⟩ := hwalk _ _ p ⟨b, hab, le_rfl, rfl⟩
  have := iterate_inj ht hw hc v (by omega) (by omega) hceq
  omega

end inst

end MobilityMatters.Survey.Dispersion.DynRingCycle
