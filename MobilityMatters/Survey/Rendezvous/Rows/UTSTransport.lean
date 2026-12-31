module

public import MobilityMatters.Survey.Rendezvous.Rows.UTSWalkDefs
public import MobilityMatters.Survey.Rendezvous.DelayRowsWalk

@[expose] public section

/-! Hub task #2302 piece: a connected port-labelled simple graph on `V` with at most `N` nodes is, through an equivalence `V ≃ Fin n`, the walk of a good code. -/

/-!
# Transport of a connected port-labelled graph to a code on `Fin n`

The graph `A` on `Fin (card V)` is the image of `H` under `e : V ≃ Fin (card V)`
(`trGraph`), and the code `trCode` records the degree of a node and, for each port, the
neighbour reached through it (the node itself at an invalid port).  The step function of the
code reads a port modulo the degree, so the walk of the code from `e s` is `e` of the walk of
`G` from `s` (`map_follow_walk`).  Distinct ports lead to distinct neighbours, so the ports
are uniform on `Fin M` when every degree divides `M` (`card_filter_mod`, `isSRW_trCode`), and
the code is `Good`.

| source | Lean name | status |
|---|---|---|
| [Aleliunas1979Random]: the random walk of a connected port-labelled graph is a code | `UTSWalk.transport` | PROVED |
| the degree bound `deg v < n`, so that degrees fit in `Fin (N+1)` | `UTSWalk.degree_lt_card` | PROVED |
| the code reads the ports modulo the degree | `UTSWalk.stCode_trCode` | PROVED |
| the walk of the code from `e s` is `e` of the walk of the graph from `s` | `UTSWalk.map_follow_walk` | PROVED |
| the ports of a node are its neighbours | `UTSWalk.neighborFinset_eq_image`, `UTSWalk.trGraph_degree` | PROVED |
| distinct ports lead to distinct neighbours: each residue modulo the degree occurs `M / deg` times | `UTSWalk.card_filter_mod`, `UTSWalk.card_filter_stCode` | PROVED |
| the code is the simple random walk of the image graph | `UTSWalk.isSRW_trCode` | PROVED |
-/

namespace MobilityMatters.Survey.Rendezvous.Rows.UTSWalk

variable {n M : ℕ}

open MobilityMatters.Graphs.AgentsRound in
/-- **The degree is smaller than the number of nodes.**  The valid ports of a node lead to
distinct neighbours, and none of them is the node itself. -/
lemma degree_lt_card {V : Type*} [Fintype V] {D : ℕ} (G : PortGraph V D) {H : SimpleGraph V}
    (compat : ∀ v w, H.Adj v w ↔ ∃ p : Fin D, p.val < G.degree v ∧ G.nbr v p = w) (v : V) :
    G.degree v < Fintype.card V := by
  classical
  have hdeg : (Finset.univ.filter (fun p : Fin D => p.val < G.degree v)).card = G.degree v := by
    rw [Fin.card_filter_val_lt, min_eq_right (G.degree_le v)]
  have hsub : (Finset.univ.filter (fun p : Fin D => p.val < G.degree v)).image (G.nbr v) ⊆
      Finset.univ.erase v := by
    intro w hw
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hw
    obtain ⟨p, hp, rfl⟩ := hw
    rw [Finset.mem_erase]
    refine ⟨?_, Finset.mem_univ _⟩
    intro hve
    have hadj : H.Adj v (G.nbr v p) := (compat v (G.nbr v p)).2 ⟨p, hp, rfl⟩
    exact H.irrefl (hve ▸ hadj)
  have hinj : ∀ p ∈ Finset.univ.filter (fun p : Fin D => p.val < G.degree v),
      ∀ q ∈ Finset.univ.filter (fun p : Fin D => p.val < G.degree v),
      G.nbr v p = G.nbr v q → p = q := by
    intro p hp q hq heq
    by_contra hne
    exact G.nbr_inj v p q (by simpa using hp) (by simpa using hq) hne heq
  have hle : G.degree v ≤ (Finset.univ.erase v : Finset V).card := by
    calc G.degree v
        = ((Finset.univ.filter (fun p : Fin D => p.val < G.degree v)).image (G.nbr v)).card := by
          rw [Finset.card_image_of_injOn hinj, hdeg]
      _ ≤ _ := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ] at hle
  have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.2 ⟨v⟩
  omega

/-- The graph on `Fin (card V)` obtained from `H` through the equivalence `e`. -/
def trGraph {V : Type*} [Fintype V] (H : SimpleGraph V) (e : V ≃ Fin (Fintype.card V)) :
    SimpleGraph (Fin (Fintype.card V)) :=
  SimpleGraph.comap (fun u => e.symm u) H

open MobilityMatters.Graphs.AgentsRound in
/-- **The ports of a node are its neighbours.** -/
lemma neighborFinset_eq_image {V : Type*} [Fintype V] [DecidableEq V] {D : ℕ}
    (G : PortGraph V D) {H : SimpleGraph V} [DecidableRel H.Adj]
    (compat : ∀ v w, H.Adj v w ↔ ∃ p : Fin D, p.val < G.degree v ∧ G.nbr v p = w) (v : V) :
    H.neighborFinset v =
      (Finset.univ.filter (fun p : Fin D => p.val < G.degree v)).image (G.nbr v) := by
  ext u
  simp only [SimpleGraph.mem_neighborFinset, Finset.mem_image, Finset.mem_filter,
    Finset.mem_univ, true_and, compat]

open MobilityMatters.Graphs.AgentsRound in
/-- **The degree of the image graph is the degree of the port graph.** -/
lemma trGraph_degree {V : Type*} [Fintype V] [DecidableEq V] {D : ℕ} {G : PortGraph V D}
    {H : SimpleGraph V} [DecidableRel H.Adj]
    (compat : ∀ v w, H.Adj v w ↔ ∃ p : Fin D, p.val < G.degree v ∧ G.nbr v p = w)
    (e : V ≃ Fin (Fintype.card V)) [dec : DecidableRel (trGraph H e).Adj]
    (u : Fin (Fintype.card V)) :
    (trGraph H e).degree u = G.degree (e.symm u) := by
  classical
  have h1 : (trGraph H e).degree u = H.degree (e.symm u) := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun w (_ : w ∈ (trGraph H e).neighborFinset u) => e.symm w) ?_ ?_ ?_
    · intro w hw
      rw [SimpleGraph.mem_neighborFinset] at hw ⊢
      exact hw
    · intro a _ b _ hab
      exact e.symm.injective hab
    · intro b hb
      refine ⟨e b, ?_, by simp⟩
      rw [SimpleGraph.mem_neighborFinset] at hb ⊢
      show H.Adj (e.symm u) (e.symm (e b))
      simpa using hb
  have h2 : H.degree (e.symm u) = G.degree (e.symm u) := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, neighborFinset_eq_image G compat,
      Finset.card_image_of_injOn ?_, Fin.card_filter_val_lt, min_eq_right (G.degree_le _)]
    intro p hp q hq hpq
    have hp' : p.val < G.degree (e.symm u) := by simpa using hp
    have hq' : q.val < G.degree (e.symm u) := by simpa using hq
    by_contra hne
    exact G.nbr_inj (e.symm u) p q hp' hq' hne hpq
  rw [h1, h2]

open MobilityMatters.Graphs.AgentsRound in
/-- **The code of a port graph** through an equivalence: the degree of a node and, for each
port, the neighbour it leads to (the node itself at an invalid port). -/
def trCode {V : Type*} [Fintype V] {D : ℕ} (G : PortGraph V D) (N : ℕ) {H : SimpleGraph V}
    (compat : ∀ v w, H.Adj v w ↔ ∃ p : Fin D, p.val < G.degree v ∧ G.nbr v p = w)
    (hN : Fintype.card V ≤ N) (e : V ≃ Fin (Fintype.card V)) : Code (Fintype.card V) N :=
  (fun u => ⟨G.degree (e.symm u), by
      have h := degree_lt_card G compat (e.symm u)
      omega⟩,
    fun u q => if h : q.val < G.degree (e.symm u) then
      e (G.nbr (e.symm u) ⟨q.val, lt_of_lt_of_le h (G.degree_le (e.symm u))⟩) else u)

open MobilityMatters.Graphs.AgentsRound in
/-- **One step of the code is one step of the graph.** -/
lemma stCode_trCode {V : Type*} [Fintype V] {D : ℕ} (G : PortGraph V D) (N : ℕ)
    {H : SimpleGraph V}
    (compat : ∀ v w, H.Adj v w ↔ ∃ p : Fin D, p.val < G.degree v ∧ G.nbr v p = w)
    (hN : Fintype.card V ≤ N) (e : V ≃ Fin (Fintype.card V))
    (u : Fin (Fintype.card V)) (p : Fin M) :
    stCode (M := M) (trCode G N compat hN e) u p =
      e (if h : p.val % G.degree (e.symm u) < G.degree (e.symm u) ∧
            p.val % G.degree (e.symm u) < D then
          G.nbr (e.symm u) ⟨p.val % G.degree (e.symm u), h.2⟩ else e.symm u) := by
  classical
  by_cases hd : 0 < G.degree (e.symm u)
  · have hmod : p.val % G.degree (e.symm u) < G.degree (e.symm u) := Nat.mod_lt _ hd
    have hmodD : p.val % G.degree (e.symm u) < D :=
      lt_of_lt_of_le hmod (G.degree_le (e.symm u))
    rw [dite_eq_left (show p.val % G.degree (e.symm u) < G.degree (e.symm u) ∧
        p.val % G.degree (e.symm u) < D from ⟨hmod, hmodD⟩)]
    simp only [stCode, trCode, dite_eq_left hd, dite_eq_left hmod]
  · have hzero : G.degree (e.symm u) = 0 := Nat.eq_zero_of_not_pos hd
    rw [dite_eq_right (show ¬ (p.val % G.degree (e.symm u) < G.degree (e.symm u) ∧
        p.val % G.degree (e.symm u) < D) from fun h => hd (by omega))]
    simp only [stCode, trCode, dite_eq_right hd]
    exact (Equiv.apply_symm_apply e u).symm

open MobilityMatters.Graphs.AgentsRound in
/-- **The walk of the code is the walk of the graph.** -/
lemma map_follow_walk {V : Type*} [Fintype V] {D : ℕ} (G : PortGraph V D) (N : ℕ)
    {H : SimpleGraph V}
    (compat : ∀ v w, H.Adj v w ↔ ∃ p : Fin D, p.val < G.degree v ∧ G.nbr v p = w)
    (hN : Fintype.card V ≤ N) (e : V ≃ Fin (Fintype.card V)) :
    ∀ (ℓ : List (Fin M)) (s : V),
      e (DelayRows.follow G s (ℓ.map Fin.val)) =
        walk (stCode (M := M) (trCode G N compat hN e)) (e s) ℓ := by
  intro ℓ
  induction ℓ with
  | nil =>
      intro s
      rw [List.map_nil, DelayRows.follow, walk]
  | cons p ℓ ih =>
      intro s
      rw [List.map_cons, DelayRows.follow, walk]
      have hstep := stCode_trCode (M := M) G N compat hN e (e s) p
      rw [show e.symm (e s) = s from Equiv.symm_apply_apply e s] at hstep
      rw [hstep]
      by_cases h : p.val % G.degree s < G.degree s ∧ p.val % G.degree s < D
      · rw [dite_eq_left h, dite_eq_left h]
        exact ih (G.nbr s ⟨p.val % G.degree s, h.2⟩)
      · rw [dite_eq_right h, dite_eq_right h]
        exact ih s

/-- **Each residue modulo `d` occurs `M / d` times among `0, …, M - 1`** when `d ∣ M`. -/
lemma card_filter_mod {M' d : ℕ} (hd : 0 < d) (hdvd : d ∣ M') (r : ℕ) (hr : r < d) :
    ((Finset.univ : Finset (Fin M')).filter (fun p => p.val % d = r)).card = M' / d := by
  classical
  have hM : d * (M' / d) = M' := by
    rw [Nat.mul_comm]
    exact Nat.div_mul_cancel hdvd
  rw [show M' / d = (Finset.univ : Finset (Fin (M' / d))).card from by simp]
  refine Finset.card_bij (fun p (_ : p ∈ Finset.univ.filter (fun p : Fin M' => p.val % d = r)) =>
    (⟨p.val / d, ?_⟩ : Fin (M' / d))) ?_ ?_ ?_
  · rw [Nat.div_lt_iff_lt_mul hd, Nat.mul_comm (M' / d) d, hM]
    exact p.isLt
  · intro p _
    exact Finset.mem_univ _
  · intro p hp q hq hpq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp hq
    have hdiv : p.val / d = q.val / d := congrArg Fin.val hpq
    have h1 : d * (p.val / d) + p.val % d = p.val := Nat.div_add_mod p.val d
    have h2 : d * (q.val / d) + q.val % d = q.val := Nat.div_add_mod q.val d
    have : p.val = q.val := by rw [← h1, ← h2, hdiv, hp, hq]
    exact Fin.ext this
  · intro b _
    refine ⟨⟨r + d * b.val, ?_⟩, ?_, ?_⟩
    · have hb : b.val + 1 ≤ M' / d := by omega
      have hm : d * (b.val + 1) ≤ d * (M' / d) := Nat.mul_le_mul_left d hb
      rw [Nat.mul_succ] at hm
      omega
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
    · apply Fin.ext
      show (r + d * b.val) / d = b.val
      rw [Nat.add_mul_div_left _ _ hd, Nat.div_eq_of_lt hr, Nat.zero_add]

open MobilityMatters.Graphs.AgentsRound in
/-- **The ports at a neighbour are `M / deg v` of the `M` ports.** -/
lemma card_filter_stCode {V : Type*} [Fintype V] [DecidableEq V] {D : ℕ} (G : PortGraph V D)
    {H : SimpleGraph V} [DecidableRel H.Adj]
    (compat : ∀ v w, H.Adj v w ↔ ∃ p : Fin D, p.val < G.degree v ∧ G.nbr v p = w)
    (hN : Fintype.card V ≤ N) (hM : ∀ d, 1 ≤ d → d ≤ N → d ∣ M)
    (e : V ≃ Fin (Fintype.card V)) (u w : Fin (Fintype.card V))
    (hdpos : 0 < G.degree (e.symm u)) (hadj : H.Adj (e.symm u) (e.symm w)) :
    (Finset.univ.filter (fun p : Fin M =>
        stCode (M := M) (trCode G N compat hN e) u p = w)).card = M / G.degree (e.symm u) := by
  classical
  obtain ⟨p0, hp0, hp0w⟩ := (compat (e.symm u) (e.symm w)).1 hadj
  have hset : (Finset.univ.filter (fun p : Fin M =>
        stCode (M := M) (trCode G N compat hN e) u p = w)) =
      (Finset.univ.filter (fun p : Fin M => p.val % G.degree (e.symm u) = p0.val)) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hmod : p.val % G.degree (e.symm u) < G.degree (e.symm u) := Nat.mod_lt _ hdpos
    rw [stCode_trCode, dite_eq_left (show p.val % G.degree (e.symm u) < G.degree (e.symm u) ∧
        p.val % G.degree (e.symm u) < D from
      ⟨hmod, lt_of_lt_of_le hmod (G.degree_le _)⟩)]
    have hmodD : p.val % G.degree (e.symm u) < D := lt_of_lt_of_le hmod (G.degree_le _)
    constructor
    · intro h
      have h2 : G.nbr (e.symm u) ⟨p.val % G.degree (e.symm u), hmodD⟩ = e.symm w := by
        apply e.injective
        rw [Equiv.apply_symm_apply]
        exact h
      have h3 : (⟨p.val % G.degree (e.symm u), hmodD⟩ : Fin D) = p0 := by
        by_contra hne
        exact G.nbr_inj (e.symm u) _ p0 hmod hp0 hne (h2.trans hp0w.symm)
      exact congrArg Fin.val h3
    · intro h
      have h4 : (⟨p.val % G.degree (e.symm u), hmodD⟩ : Fin D) = p0 := Fin.ext h
      rw [h4, hp0w, Equiv.apply_symm_apply]
  have hle : G.degree (e.symm u) ≤ N := by
    have h := degree_lt_card G compat (e.symm u)
    omega
  rw [hset, card_filter_mod hdpos (hM _ hdpos hle) p0.val hp0]

open MobilityMatters.Graphs.AgentsRound in
/-- **The ports are uniform**: the code of a connected graph is the simple random walk. -/
lemma isSRW_trCode {V : Type*} [Fintype V] [DecidableEq V] {D : ℕ} (G : PortGraph V D)
    {H : SimpleGraph V} [DecidableRel H.Adj]
    (compat : ∀ v w, H.Adj v w ↔ ∃ p : Fin D, p.val < G.degree v ∧ G.nbr v p = w)
    (hN : Fintype.card V ≤ N) (hM : ∀ d, 1 ≤ d → d ≤ N → d ∣ M)
    (e : V ≃ Fin (Fintype.card V)) [dec : DecidableRel (trGraph H e).Adj] :
    IsSRW (trGraph H e) (stCode (M := M) (trCode G N compat hN e)) := by
  classical
  intro u w
  rw [trGraph_degree compat e u]
  by_cases hd : G.degree (e.symm u) = 0
  · have hnot : ¬ (trGraph H e).Adj u w := by
      show ¬ H.Adj (e.symm u) (e.symm w)
      intro h
      obtain ⟨p, hp, -⟩ := (compat _ _).1 h
      omega
    rw [ite_eq_right hnot, hd, Nat.zero_mul]
  · have hdpos : 0 < G.degree (e.symm u) := Nat.pos_of_ne_zero hd
    by_cases hadj : H.Adj (e.symm u) (e.symm w)
    · have hadj' : (trGraph H e).Adj u w := hadj
      rw [ite_eq_left hadj', card_filter_stCode G compat hN hM e u w hdpos hadj]
      have hle : G.degree (e.symm u) ≤ N := by
        have h := degree_lt_card G compat (e.symm u)
        omega
      exact Nat.mul_div_cancel' (hM _ hdpos hle)
    · have hnot : ¬ (trGraph H e).Adj u w := hadj
      have hempty : (Finset.univ.filter (fun p : Fin M =>
          stCode (M := M) (trCode G N compat hN e) u p = w)) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro p _ hst
        apply hadj
        have hmod : p.val % G.degree (e.symm u) < G.degree (e.symm u) := Nat.mod_lt _ hdpos
        have hmodD : p.val % G.degree (e.symm u) < D := lt_of_lt_of_le hmod (G.degree_le _)
        rw [stCode_trCode, dite_eq_left (show p.val % G.degree (e.symm u) < G.degree (e.symm u) ∧
            p.val % G.degree (e.symm u) < D from ⟨hmod, hmodD⟩)] at hst
        have h2 : G.nbr (e.symm u) ⟨p.val % G.degree (e.symm u), hmodD⟩ = e.symm w := by
          apply e.injective
          rw [Equiv.apply_symm_apply]
          exact hst
        exact (compat _ _).2 ⟨_, hmod, h2⟩
      rw [ite_eq_right hnot, hempty, Finset.card_empty, Nat.mul_zero]

open MobilityMatters.Graphs.AgentsRound in
theorem transport {V : Type} [Fintype V] {D : ℕ} (G : PortGraph V D) (H : SimpleGraph V)
    (compat : ∀ v w, H.Adj v w ↔ ∃ p : Fin D, p.val < G.degree v ∧ G.nbr v p = w)
    (hconn : H.Connected) (N : ℕ) (hN : Fintype.card V ≤ N) (M : ℕ)
    (hM : ∀ d, 1 ≤ d → d ≤ N → d ∣ M) :
    ∃ (e : V ≃ Fin (Fintype.card V)) (c : Code (Fintype.card V) N), Good M c ∧
      ∀ (s : V) (ℓ : List (Fin M)),
        DelayRows.follow G s (ℓ.map Fin.val) = e.symm (walk (stCode c) (e s) ℓ) := by
  classical
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let dec : DecidableRel (trGraph H e).Adj := fun a b => Classical.propDecidable _
  refine ⟨e, trCode G N compat hN e, ?_, ?_⟩
  · refine ⟨trGraph H e, dec, ?_, ?_⟩
    · exact (SimpleGraph.Iso.connected_iff (SimpleGraph.Iso.comap e.symm H)).2 hconn
    · exact isSRW_trCode G compat hN hM e (dec := dec)
  · intro s ℓ
    have h := map_follow_walk (M := M) G N compat hN e ℓ s
    rw [← h, Equiv.symm_apply_apply]

end MobilityMatters.Survey.Rendezvous.Rows.UTSWalk
