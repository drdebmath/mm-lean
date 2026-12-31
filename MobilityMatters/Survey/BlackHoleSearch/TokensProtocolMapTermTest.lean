module

public import MobilityMatters.Survey.BlackHoleSearch.TokensProtocolImplementation

@[expose] public section

/-!
# The termination test of Algorithm 1 gives an accurate map (hub #3133 split)

Source: Dobrev, Flocchini, Královič, Santoro, *Exploring an unknown dangerous graph using
tokens*, TCS 472 (2013) 28–45: the termination condition of Algorithm 1 (p. 31–32: the local map
has `N − 1` nodes and at most `Δ` unexplored ports) and the reading of the output map.

`MapCorrect w b mp` says that the local map `mp` of an agent embeds into the graph without the
black hole: an injective `φ` from map nodes to nodes, `φ 0 = H`, the right degrees, a port list
of the right length, and every identified port (tag `≠ 0`, safe or quasi-safe) leads to the right
map node through the right reverse port and is identified at the far end too. `Informed` is the
paper's notion (pp. 39–41, 44): the agent knows that both storerooms are safe, or only one of
them is safe.

With `MapCorrect`, the termination test makes the output `Accurate`: the map nodes are exactly
the safe nodes (`N − 1` of them, injective), the `deg b` ports leading into the black hole are
unexplored ports of the map, and each safe link that is not identified is unexplored at both
ends (`NoLoops`, `nbr_inj`, `rev_spec`), so at most `Δ − deg b` such links remain.

| source | Lean name | status |
|---|---|---|
| map correctness (Lemma 10, p. 41, as a predicate) | `MapCorrect` | DEFINED |
| informed agent (pp. 39–41, 44) | `Informed` | DEFINED |
| p. 31 termination test ⇒ accurate output | `accurate_of_mapCorrect` | PROVED |
| reading of `count0` and of the output map (helpers) | `card_le_count0`, `list_sum_map_eq`, `list_filter_length_eq`, `out_target` … `out_reverse` | PROVED |
-/

namespace MobilityMatters.Survey.BlackHoleSearch.TokensProtocolMapTermTest
open MobilityMatters.Assemble.BlackHole
open MobilityMatters.Papers.BlackHoleModel hiding Protocol
open TokenPlaces TokensProtocolImplementation

/-- The record `(tag, far map node, far port)` of port `p` of map node `x`. -/
def portRec (mp : List NodeRec) (x p : ℕ) : ℕ × ℕ × ℕ := (nodeAt mp x).ports.getD p (0, 0, 0)

/-- `φ` embeds the local map `mp` into the graph of `w` without the black hole `b`. -/
def MapEmbeds (w : GraphInst) (b : Fin w.n) (mp : List NodeRec) (φ : ℕ → Fin w.n) : Prop :=
  φ 0 = w.h ∧
  (∀ x, x < mp.length → φ x ≠ b) ∧
  (∀ x y, x < mp.length → y < mp.length → φ x = φ y → x = y) ∧
  (∀ x, x < mp.length → (nodeAt mp x).deg = w.G.degree (φ x) ∧
    (nodeAt mp x).ports.length = (nodeAt mp x).deg) ∧
  (∀ x, x < mp.length → ∀ p : Fin w.D, p.val < w.G.degree (φ x) →
    (portRec mp x p.val).1 ≠ 0 →
    (portRec mp x p.val).2.1 < mp.length ∧
    φ (portRec mp x p.val).2.1 = w.G.nbr (φ x) p ∧
    (portRec mp x p.val).2.2 = (w.G.rev (φ x) p).val ∧
    (portRec mp (portRec mp x p.val).2.1 (portRec mp x p.val).2.2).1 ≠ 0)

/-- The local map is correct (Lemmas 8 and 10, pp. 40–41). -/
def MapCorrect (w : GraphInst) (b : Fin w.n) (mp : List NodeRec) : Prop :=
  ∃ φ, MapEmbeds w b mp φ

/-- **Informed agent** (pp. 39–41, 44): it knows that both storerooms (`Sr1`, `Sr2`, the
neighbours of H through ports `0`, `1`) are safe, or one of them is the black hole. -/
def Informed (w : GraphInst) (b : Fin w.n) (m : Mem) : Prop :=
  (m.sr1 = true ∧ m.sr2 = true) ∨ ∃ p : Fin w.D, p.val ≤ 1 ∧ w.G.nbr w.h p = b

/-! ## Counting lemmas for `count0` -/

/-- Sum of a mapped list, read off as a `Finset` sum over its positions:
`(l.map f).sum = ∑ i ∈ range l.length, f (l.getD i d)`. The default `d` is inert: a position
`i < l.length` never reaches `getD`'s fallback. This is the bridge between the `List.sum` that
defines `count0` (the number of unexplored ports of the local map) and a sum over the map nodes
`x < mp.length`, which `card_le_count0` then compares with a `Finset` cardinality.
-/
theorem list_sum_map_eq {α : Type*} (l : List α) (f : α → ℕ) (d : α) :
    (l.map f).sum = ∑ i ∈ Finset.range l.length, f (l.getD i d) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.length_cons, Finset.sum_range_succ']
    simp [ih, add_comm]

/-- Length of a filtered list as a `Finset` cardinality: `(l.filter p).length` is the number of
positions `i < l.length` whose entry satisfies the boolean predicate `p` (the default `d` is
inert here too, as in `list_sum_map_eq`). Together with `list_sum_map_eq` it turns the filtered
port lists that `count0` sums, node by node, into `Finset.card`s, so that `card_le_count0`
becomes the same sum read on the `Finset` side.
-/
theorem list_filter_length_eq {α : Type*} (l : List α) (p : α → Bool) (d : α) :
    (l.filter p).length =
      ((Finset.range l.length).filter (fun i => p (l.getD i d) = true)).card := by
  rw [Finset.card_filter]
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.length_cons, Finset.sum_range_succ', List.filter_cons]
    simp only [List.getD_cons_succ, List.getD_cons_zero, ← ih]
    split_ifs <;> simp_all

/-- A set of (map node, port) pairs whose ports are unexplored (tag `0`) has at most
`count0` elements. -/
theorem card_le_count0 (mp : List NodeRec) (Z : Finset (ℕ × ℕ))
    (hZ : ∀ xi ∈ Z, xi.1 < mp.length ∧ xi.2 < (nodeAt mp xi.1).ports.length ∧
      (portRec mp xi.1 xi.2).1 = 0) :
    Z.card ≤ count0 mp := by
  classical
  let Z0 : Finset (Σ _ : ℕ, ℕ) := (Finset.range mp.length).sigma (fun x =>
    (Finset.range (nodeAt mp x).ports.length).filter
      (fun i => decide (((nodeAt mp x).ports.getD i (0, 0, 0)).1 = 0) = true))
  have h1 : Z.card ≤ Z0.card := by
    apply Finset.card_le_card_of_injOn (fun xi => (⟨xi.1, xi.2⟩ : Σ _ : ℕ, ℕ))
    · intro xi hxi
      obtain ⟨a, b, c⟩ := hZ xi hxi
      simp only [Z0, Finset.coe_sigma, Set.mem_sigma_iff, Finset.mem_coe, Finset.mem_range,
        Finset.mem_filter, decide_eq_true_eq]
      exact ⟨a, b, c⟩
    · intro x _ y _ h
      simp only [Sigma.mk.inj_iff, heq_eq_eq] at h
      exact Prod.ext h.1 h.2
  have h2 : Z0.card = count0 mp := by
    rw [Finset.card_sigma, count0, list_sum_map_eq _ _ default]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [list_filter_length_eq _ _ (0, 0, 0)]
    rfl
  omega

/-! ## Reading the output map -/

/-- Reading of the output map's targets (`GMap.target` seen through `toMapOutput`): port `p`
of map node `u` leads to the far map node recorded in that port's entry when `u` is a map node
and the port is identified (tag `≠ 0`), and otherwise to the entry `m.map.length`, which
`out_black` reads as the black hole. Indices are reduced modulo `w.n` by `toFin`.
-/
theorem out_target (w : GraphInst) (m : Mem) (u : Fin w.n) (p : Fin w.D) :
    (toMapOutput w (output m)).target u p =
      toFin w (if u.val < m.map.length ∧ (portRec m.map u.val p.val).1 ≠ 0 then
        (portRec m.map u.val p.val).2.1 else m.map.length) := rfl

/-- Reading of the output map's black entry: the index `m.map.length`, one past the last
identified map node, is the entry that stands for the black hole. -/
theorem out_black (w : GraphInst) (m : Mem) :
    (toMapOutput w (output m)).black = toFin w m.map.length := rfl

/-- Reading of the output map's home entry: the local map is rooted at the homebase, which is
map node `0` (`mem0` starts the map at `H`, and `addNode` appends). -/
theorem out_home (w : GraphInst) (m : Mem) : (toMapOutput w (output m)).home = toFin w 0 := rfl

/-- Reading of the output map's current entry: the map is output only at the homebase (the
termination test of Algorithm 1 is run at `H`), so map node `0` is where the agent stands
when it outputs. -/
theorem out_current (w : GraphInst) (m : Mem) :
    (toMapOutput w (output m)).current = toFin w 0 := rfl

/-- Reading of the output map's degrees: a map node below `m.map.length` has the degree stored
in its record and any other index has degree `0`, so only identified nodes carry a degree. -/
theorem out_degree (w : GraphInst) (m : Mem) (u : Fin w.n) :
    (toMapOutput w (output m)).degree u =
      if u.val < m.map.length then (nodeAt m.map u.val).deg else 0 := rfl

/-- Reading of the output map's reverse ports: the reverse of port `p` of map node `u` is the
third component of that port's record, reduced modulo `w.D` (as `toMapOutput` does). The
reverse clause of `Accurate` is checked through this identity. -/
theorem out_reverse (w : GraphInst) (m : Mem) (u : Fin w.n) (p : Fin w.D) :
    ((toMapOutput w (output m)).reverse u p).val = (portRec m.map u.val p.val).2.2 % w.D := rfl

/-- **Termination test of Algorithm 1 (p. 31).** A correct local map with `N − 1` nodes and at
most `Δ` unexplored ports is output as an `Accurate` map of `w` for the black hole `b`, the agent
being at the homebase. -/
theorem accurate_of_mapCorrect (w : GraphInst) (b : Fin w.n) (m : Mem)
    (hc : MapCorrect w b m.map) (hlen : m.map.length + 1 = w.n)
    (h0 : count0 m.map ≤ delta w) :
    Accurate w b w.h (toMapOutput w (output m)) := by
  classical
  obtain ⟨φ, hφ0, hφb, hφinj, hφdeg, hφport⟩ := hc
  have hn3 : 3 ≤ w.n := by simpa using w.twoConnected.1
  have htf : ∀ x, x < w.n → (toFin w x).val = x := fun x hx => Nat.mod_eq_of_lt hx
  let f : Fin w.n → Fin w.n := fun u => if u.val < m.map.length then φ u.val else b
  have hfinj : Function.Injective f := by
    intro u v huv
    simp only [f] at huv
    split_ifs at huv with hu hv hv
    · exact Fin.ext (hφinj _ _ hu hv huv)
    · exact absurd huv (hφb _ hu)
    · exact absurd huv.symm (hφb _ hv)
    · have := u.isLt; have := v.isLt; exact Fin.ext (by omega)
  let e : Fin w.n ≃ Fin w.n := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj)
  have heφ : ∀ u : Fin w.n, u.val < m.map.length → e u = φ u.val := fun u hu => by
    show f u = _
    simp only [f, ite_eq_left hu]
  have heb' : ∀ u : Fin w.n, ¬ u.val < m.map.length → e u = b := fun u hu => by
    show f u = _
    simp only [f, ite_eq_right hu]
  have heb : ∀ u : Fin w.n, e u ≠ b ↔ u.val < m.map.length := by
    intro u
    constructor
    · intro h
      by_contra hu
      exact h (heb' u hu)
    · intro hu
      rw [heφ u hu]
      exact hφb _ hu
  have hsy : ∀ v, v ≠ b → (e.symm v).val < m.map.length ∧ φ (e.symm v).val = v := by
    intro v hv
    have hy : (e.symm v).val < m.map.length := (heb (e.symm v)).1 (by simpa using hv)
    refine ⟨hy, ?_⟩
    rw [← heφ _ hy]
    simp
  -- the output's targets
  have hT : ∀ (u : Fin w.n) (p : Fin w.D), (portRec m.map u.val p.val).1 = 0 →
      (toMapOutput w (output m)).target u p = (toMapOutput w (output m)).black := by
    intro u p ht
    rw [out_target, out_black, ite_eq_right (by tauto)]
  have hT' : ∀ (u : Fin w.n) (p : Fin w.D), u.val < m.map.length →
      (portRec m.map u.val p.val).1 ≠ 0 →
      (toMapOutput w (output m)).target u p = toFin w (portRec m.map u.val p.val).2.1 := by
    intro u p hu ht
    rw [out_target, ite_eq_left ⟨hu, ht⟩]
  have hTB : ∀ (u : Fin w.n) (p : Fin w.D), u.val < m.map.length →
      p.val < w.G.degree (φ u.val) →
      ((toMapOutput w (output m)).target u p = (toMapOutput w (output m)).black ↔
        (portRec m.map u.val p.val).1 = 0) := by
    intro u p hu hp
    constructor
    · intro h
      by_contra ht
      have h1 := (hφport _ hu p hp ht).1
      rw [hT' u p hu ht, out_black] at h
      have := congrArg Fin.val h
      rw [htf _ (by omega), htf _ (by omega)] at this
      omega
    · exact hT u p
  -- identified ports are identified at the far end, and conversely
  have hsymA : ∀ (u : Fin w.n) (p : Fin w.D), u.val < m.map.length →
      p.val < w.G.degree (φ u.val) → (portRec m.map u.val p.val).1 ≠ 0 →
      (portRec m.map (e.symm (w.G.nbr (φ u.val) p)).val (w.G.rev (φ u.val) p).val).1 ≠ 0 := by
    intro u p hu hp ht
    obtain ⟨h1, h2, h3, h4⟩ := hφport _ hu p hp ht
    have hs : e.symm (w.G.nbr (φ u.val) p) = toFin w (portRec m.map u.val p.val).2.1 := by
      rw [Equiv.symm_apply_eq, heφ _ (by rw [htf _ (by omega)]; exact h1), htf _ (by omega)]
      exact h2.symm
    rw [hs, htf _ (by omega), ← h3]
    exact h4
  have hsymB : ∀ (u : Fin w.n) (p : Fin w.D), u.val < m.map.length →
      p.val < w.G.degree (φ u.val) → w.G.nbr (φ u.val) p ≠ b →
      (portRec m.map u.val p.val).1 = 0 →
      (portRec m.map (e.symm (w.G.nbr (φ u.val) p)).val (w.G.rev (φ u.val) p).val).1 = 0 := by
    intro u p hu hp hnb ht
    obtain ⟨hy, hφy⟩ := hsy _ hnb
    by_contra ht'
    have hq : (w.G.rev (φ u.val) p).val < w.G.degree (φ (e.symm (w.G.nbr (φ u.val) p)).val) := by
      rw [hφy]
      exact w.G.rev_valid _ p hp
    obtain ⟨h1, h2, h3, h4⟩ := hφport _ hy _ hq ht'
    rw [hφy, w.G.rev_spec _ p hp] at h2
    have hx : (portRec m.map (e.symm (w.G.nbr (φ u.val) p)).val
        (w.G.rev (φ u.val) p).val).2.1 = u.val := hφinj _ _ h1 hu h2
    rw [hx, h3, hφy] at h4
    have hqv := w.G.rev_valid _ p hp
    have hq' := w.G.rev_valid _ _ hqv
    rw [w.G.rev_spec _ _ hp] at hq'
    have hpq : w.G.rev (w.G.nbr (φ u.val) p) (w.G.rev (φ u.val) p) = p := by
      by_contra hne
      apply w.G.nbr_inj (φ u.val) _ p hq' hp hne
      have := w.G.rev_spec _ _ hqv
      rw [w.G.rev_spec _ _ hp] at this
      exact this
    rw [hpq] at h4
    exact h4 ht
  refine ⟨e, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [out_home, heφ _ (by rw [htf 0 (by omega)]; omega), htf 0 (by omega)]
    exact hφ0
  · rw [out_current, heφ _ (by rw [htf 0 (by omega)]; omega), htf 0 (by omega)]
    exact hφ0
  · rw [out_black]
    exact heb' _ (by rw [htf _ (by omega)]; omega)
  · intro u hu
    rw [heb] at hu
    rw [out_degree, ite_eq_left hu, heφ u hu]
    exact (hφdeg _ hu).1
  · intro u p hu hp
    rw [heb] at hu
    rw [out_degree, ite_eq_left hu, (hφdeg _ hu).1] at hp
    rw [heφ u hu]
    by_cases ht : (portRec m.map u.val p.val).1 = 0
    · exact ⟨fun _ => hT u p ht, fun h => absurd (hT u p ht) h⟩
    · obtain ⟨h1, h2, h3, _⟩ := hφport _ hu p hp ht
      refine ⟨fun hb' => absurd (h2.trans hb') (hφb _ h1), fun _ => ⟨?_, ?_⟩⟩
      · rw [hT' u p hu ht, heφ _ (by rw [htf _ (by omega)]; exact h1), htf _ (by omega)]
        exact h2
      · apply Fin.ext
        rw [out_reverse, h3]
        exact Nat.mod_eq_of_lt (Fin.isLt _)
  · -- the count of unidentified safe links
    let Z : Finset (Fin w.n × Fin w.D) := Finset.univ.filter (fun a =>
      a.1.val < m.map.length ∧ a.2.val < w.G.degree (φ a.1.val) ∧
        (portRec m.map a.1.val a.2.val).1 = 0)
    let T : Finset (Fin w.n × Fin w.D) := Finset.univ.filter (fun a =>
      a.1.val < m.map.length ∧ a.2.val < w.G.degree (φ a.1.val) ∧
        (φ a.1.val).val < (w.G.nbr (φ a.1.val) a.2).val ∧ w.G.nbr (φ a.1.val) a.2 ≠ b ∧
        (portRec m.map a.1.val a.2.val).1 = 0)
    let g2 : Fin w.n × Fin w.D → Fin w.n × Fin w.D := fun a =>
      (e.symm (w.G.nbr (φ a.1.val) a.2), w.G.rev (φ a.1.val) a.2)
    let g3 : Fin (w.G.degree b) → Fin w.n × Fin w.D := fun i =>
      (e.symm (w.G.nbr b (Fin.castLE (w.G.degree_le b) i)),
        w.G.rev b (Fin.castLE (w.G.degree_le b) i))
    let B : Finset (Fin w.n × Fin w.D) := Finset.univ.image g3
    have hST : (Finset.univ.filter (fun up : Fin w.n × Fin w.D =>
        e up.1 ≠ b ∧ up.2.val < w.G.degree (e up.1) ∧
        (e up.1).val < (w.G.nbr (e up.1) up.2).val ∧
        w.G.nbr (e up.1) up.2 ≠ b ∧ ((toMapOutput w (output m)).target up.1 up.2 =
          (toMapOutput w (output m)).black ∨
          (toMapOutput w (output m)).target (e.symm (w.G.nbr (e up.1) up.2))
            (w.G.rev (e up.1) up.2) = (toMapOutput w (output m)).black))) ⊆ T := by
      intro a ha
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
      obtain ⟨hu, hp, hlt, hnb, hor⟩ := ha
      rw [heb] at hu
      rw [heφ _ hu] at hp hlt hnb hor
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨hu, hp, hlt, hnb, ?_⟩
      rcases hor with h | h
      · exact (hTB _ _ hu hp).1 h
      · obtain ⟨hy, hφy⟩ := hsy _ hnb
        have hq : (w.G.rev (φ a.1.val) a.2).val <
            w.G.degree (φ (e.symm (w.G.nbr (φ a.1.val) a.2)).val) := by
          rw [hφy]
          exact w.G.rev_valid _ _ hp
        have h0' := (hTB _ _ hy hq).1 h
        by_contra ht
        exact hsymA _ _ hu hp ht h0'
    have hTZ : T ⊆ Z := by
      intro a ha
      simp only [T, Z, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
      exact ⟨ha.1, ha.2.1, ha.2.2.2.2⟩
    have hg2Z : ∀ a ∈ T, g2 a ∈ Z := by
      intro a ha
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at ha
      obtain ⟨hu, hp, _, hnb, ht⟩ := ha
      obtain ⟨hy, hφy⟩ := hsy _ hnb
      simp only [g2, Z, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨hy, ?_, hsymB _ _ hu hp hnb ht⟩
      rw [hφy]
      exact w.G.rev_valid _ _ hp
    have hg3Z : ∀ i, g3 i ∈ Z := by
      intro i
      have hq : (Fin.castLE (w.G.degree_le b) i).val < w.G.degree b := i.isLt
      have hnb := w.noLoops b _ hq
      obtain ⟨hy, hφy⟩ := hsy _ hnb
      simp only [g3, Z, Finset.mem_filter, Finset.mem_univ, true_and]
      have hq' := w.G.rev_valid _ _ hq
      rw [← hφy] at hq'
      refine ⟨hy, hq', ?_⟩
      by_contra ht
      obtain ⟨h1, h2, _, _⟩ := hφport _ hy _ hq' ht
      rw [hφy, w.G.rev_spec _ _ hq] at h2
      exact hφb _ h1 h2
    have hinj2 : Set.InjOn g2 (T : Set (Fin w.n × Fin w.D)) := by
      intro a ha a' ha' h
      simp only [Finset.coe_filter, T, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at ha ha'
      simp only [g2, Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq] at h
      obtain ⟨h1, h2⟩ := h
      have hx : φ a.1.val = φ a'.1.val := by
        rw [← w.G.rev_spec _ _ ha.2.1, ← w.G.rev_spec _ _ ha'.2.1, h1, h2]
      have hu : a.1 = a'.1 := Fin.ext (hφinj _ _ ha.1 ha'.1 hx)
      have hp : a.2 = a'.2 := by
        by_contra hne
        apply w.G.nbr_inj (φ a.1.val) _ _ ha.2.1 (by rw [hu]; exact ha'.2.1) hne
        rw [h1, hu]
      exact Prod.ext hu hp
    have hinj3 : Function.Injective g3 := by
      intro i j h
      simp only [g3, Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq] at h
      have hc : Fin.castLE (w.G.degree_le b) i = Fin.castLE (w.G.degree_le b) j := by
        by_contra hne
        exact w.G.nbr_inj b _ _ i.isLt j.isLt hne h.1
      exact Fin.castLE_injective _ hc
    have hd1 : Disjoint T (T.image g2) := by
      rw [Finset.disjoint_left]
      intro a ha ha2
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp ha2
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at ha hc
      obtain ⟨_, hφy⟩ := hsy _ hc.2.2.2.1
      simp only [g2] at ha
      rw [hφy, w.G.rev_spec _ _ hc.2.1] at ha
      have := ha.2.2.1
      have := hc.2.2.1
      omega
    have hd2 : Disjoint (T ∪ T.image g2) B := by
      rw [Finset.disjoint_left]
      intro a ha hB
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hB
      have hq : (Fin.castLE (w.G.degree_le b) i).val < w.G.degree b := i.isLt
      obtain ⟨_, hφy⟩ := hsy _ (w.noLoops b _ hq)
      rcases Finset.mem_union.mp ha with ha | ha
      · simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, g3] at ha
        rw [hφy, w.G.rev_spec _ _ hq] at ha
        exact ha.2.2.2.1 rfl
      · obtain ⟨c, hc, hce⟩ := Finset.mem_image.mp ha
        simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hc
        simp only [g2, g3, Prod.mk.injEq] at hce
        have h1 := congrArg e hce.1
        simp only [Equiv.apply_symm_apply] at h1
        have h2 := w.G.rev_spec _ _ hc.2.1
        rw [hce.2, h1, w.G.rev_spec _ _ hq] at h2
        exact hφb _ hc.1 h2.symm
    have hU : (T ∪ T.image g2 ∪ B).card = T.card + T.card + w.G.degree b := by
      rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1,
        Finset.card_image_of_injOn hinj2, Finset.card_image_of_injective _ hinj3,
        Finset.card_univ, Fintype.card_fin]
    have hUZ : T ∪ T.image g2 ∪ B ⊆ Z := by
      intro a ha
      rcases Finset.mem_union.mp ha with ha | ha
      · rcases Finset.mem_union.mp ha with ha | ha
        · exact hTZ ha
        · obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp ha
          exact hg2Z c hc
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
        exact hg3Z i
    have hZc : Z.card ≤ count0 m.map := by
      have himg : (Z.image (fun a => (a.1.val, a.2.val))).card = Z.card := by
        apply Finset.card_image_of_injective
        intro a a' h
        simp only [Prod.mk.injEq] at h
        exact Prod.ext (Fin.ext h.1) (Fin.ext h.2)
      rw [← himg]
      apply card_le_count0
      intro xi hxi
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hxi
      simp only [Z, Finset.mem_filter, Finset.mem_univ, true_and] at ha
      obtain ⟨hu, hp, ht⟩ := ha
      refine ⟨hu, ?_, ht⟩
      rw [(hφdeg _ hu).2, (hφdeg _ hu).1]
      exact hp
    have hbd : w.G.degree b ≤ delta w := Finset.le_sup (f := w.G.degree) (Finset.mem_univ b)
    have h1 := Finset.card_le_card hST
    have h2 := Finset.card_le_card hUZ
    omega

end MobilityMatters.Survey.BlackHoleSearch.TokensProtocolMapTermTest
