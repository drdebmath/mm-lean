module

public import MobilityMatters.Survey.Dispersion.DynGlobalProgram
public import MobilityMatters.Survey.Dispersion.DynGlobalPath

@[expose] public section

/-!
# The solver of `dynamic-global`: one round (11 Nov 2026)

Lemmas (c) and (d) of the plan of `proof/dispersion-dynamics.md` §6.  In a round whose graph `G`
is connected and a spanning subgraph of the instance's graph, with the keys of the agents
pairwise distinct and `k ≤ n`:

* (d) when the agents are dispersed, nobody moves (`round_stay`);
* (c) otherwise the occupied nodes grow strictly (`round_grow`): every occupied node stays occupied
  (a node off the list keeps its agents, the first node of the list keeps an agent that is not the
  least, every other node of the list receives the least agent of the node before it), and the
  least agent of the last node moves to an empty node.
-/

namespace MobilityMatters.Survey.Dispersion.DynGlobalSolver

open MobilityMatters.Formalization MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Graphs.AgentsRound MobilityMatters.Survey.Dispersion.DynGlobalPath

section round

variable (w : GraphAgentInstance) {k : ℕ} (c : Fin k → Fin w.n × Mem w.D)
  (G : SimpleGraph (Fin w.n)) (board : Fin w.n → ℕ)

/-! ## The moves -/

/-- A `.stay` action moves nowhere: `capMove` returns the current node (by `rfl`); the same definitional unfolding closes the final `rfl` in `round_stay` and `stays_of_not_mover`, which do not cite it by name. -/
theorem capMove_stay (x : Fin w.n) : capMove w G x .stay = x := rfl

/-- Leaving through a port `q` that is present in the round's graph `G` (`portPresent`) lands at the instance's neighbour `w.G.nbr x q`. Used by `mover_mid` and `mover_last`. -/
theorem capMove_leave {x : Fin w.n} {q : Fin w.D} (h : portPresent w G x q = true) :
    capMove w G x (.leave q) = w.G.nbr x q := by
  have h' : q.val < w.G.degree x ∧ G.Adj x (w.G.nbr x q) := by
    unfold portPresent at h
    simpa using h
  unfold capMove
  exact ite_eq_left h'

/-- A port of the round's graph: an edge of `G` leaves through a present port. -/
theorem port_of_adj (hsub : G ≤ w.H) {x y : Fin w.n} (h : G.Adj x y) :
    ∃ q : Fin w.D, portPresent w G x q = true ∧ w.G.nbr x q = y := by
  obtain ⟨q, hq, hy⟩ := (w.compat x y).1 (hsub h)
  refine ⟨q, ?_, hy⟩
  unfold portPresent
  simpa using (⟨hq, hy ▸ h⟩ : q.val < w.G.degree x ∧ G.Adj x (w.G.nbr x q))

/-! ## The action -/

/-- The position of agent `i` after the round. -/
noncomputable def pos' (i : Fin k) : Fin w.n :=
  capMove w G (c i).1 (act (view w c G board i))

/-- If no `Valid` list exists for the round's packets, every agent's action is `.stay`. Used by `round_stay`. -/
theorem act_of_not_valid (h : ¬ ∃ L, Valid (glob w c G) L) (i : Fin k) :
    act (view w c G board i) = .stay := by
  unfold act
  split_ifs with h'
  · exact absurd h' h
  · rfl

/-- If a `Valid` list exists, every agent acts by `shiftAct` along the list chosen by `Classical.choose`, the same list for all agents. Used by `mover_mid`, `mover_last` and `stays_of_not_mover`. -/
theorem act_of_valid (hL : ∃ L, Valid (glob w c G) L) (i : Fin k) :
    act (view w c G board i) = shiftAct (view w c G board i) (Classical.choose hL) := by
  unfold act
  split_ifs with h'
  · rfl
  · exact absurd hL h'

/-- An agent that is not a mover for `L` (its node is off `L`, or it is not the least key at its node) stays under `shiftAct`. Used by `stays_of_not_mover`. -/
theorem shift_notMover (L : List (Finset ℕ)) (i : Fin k)
    (h : ¬ IsMover (view w c G board i) L) : shiftAct (view w c G board i) L = .stay := by
  unfold shiftAct
  split_ifs
  rfl

/-- The name `labSet` read from agent `i`'s view is `phi w c (c i).1`, the set of keys at its node (restatement of `labSet_at`). Used by `shift_mid`, `shift_last`, `exists_mover` and `not_both_movers`. -/
theorem labSet_view (i : Fin k) :
    labSet (view w c G board i).base.own (view w c G board i).base.others = phi w c (c i).1 :=
  labSet_at w c i

/-- A mover at index `j` of `L` with `j + 1 < L.length`, having a present port to a node named `L[j+1]`, leaves through such a port: the action is `.leave q` for a port `q` with that property. Used by `mover_mid`. -/
theorem shift_mid (L : List (Finset ℕ)) (i : Fin k) (hm : IsMover (view w c G board i) L)
    (j : ℕ) (hidx : L.idxOf (phi w c (c i).1) = j) (hi : j + 1 < L.length)
    (hq : ∃ q, portPresent w G (c i).1 q = true ∧ nbrL w c G (c i).1 q ≠ 0 ∧
      keysOf (nbrL w c G (c i).1 q) = L[j + 1]) :
    ∃ q, portPresent w G (c i).1 q = true ∧ nbrL w c G (c i).1 q ≠ 0 ∧
      keysOf (nbrL w c G (c i).1 q) = L[j + 1] ∧
      shiftAct (view w c G board i) L = .leave q := by
  have hA := labSet_view w c G board i
  unfold shiftAct
  rw [ite_eq_left hm]
  simp only [hA, hidx]
  rw [dite_eq_left hi]
  obtain ⟨h1, h2, h3⟩ := Classical.choose_spec hq
  exact ⟨Classical.choose hq, h1, h2, h3, dite_eq_left hq⟩

/-- A mover at the last index of `L` (`¬ j + 1 < L.length`), having a present port to an empty node (`nbrL = 0`), leaves through such a port. Used by `mover_last`. -/
theorem shift_last (L : List (Finset ℕ)) (i : Fin k) (hm : IsMover (view w c G board i) L)
    (j : ℕ) (hidx : L.idxOf (phi w c (c i).1) = j) (hi : ¬ j + 1 < L.length)
    (hq : ∃ q, portPresent w G (c i).1 q = true ∧ nbrL w c G (c i).1 q = 0) :
    ∃ q, portPresent w G (c i).1 q = true ∧ nbrL w c G (c i).1 q = 0 ∧
      shiftAct (view w c G board i) L = .leave q := by
  have hA := labSet_view w c G board i
  unfold shiftAct
  rw [ite_eq_left hm]
  simp only [hA, hidx]
  rw [dite_eq_right hi]
  obtain ⟨h1, h2⟩ := Classical.choose_spec hq
  exact ⟨Classical.choose hq, h1, h2, dite_eq_left hq⟩

/-! ## The least agent of a node -/

variable {w c G} in
/-- The least agent of an occupied node is a mover for any list containing the node's name. -/
theorem exists_mover (L : List (Finset ℕ))
    {y : Fin w.n} (hy : ∃ a, (c a).1 = y) (hL : phi w c y ∈ L) :
    ∃ b, (c b).1 = y ∧ IsMover (view w c G board b) L := by
  have hne : (phi w c y).Nonempty := (phi_nonempty w c y).2 hy
  obtain ⟨b, hb, hkb⟩ := (mem_phi w c y _).1 ((phi w c y).min'_mem hne)
  refine ⟨b, hb, ?_, ?_⟩
  · rw [labSet_view, hb]; exact hL
  · rw [labSet_view, hb]
    intro x hx
    rw [view_own, hkb]
    exact (phi w c y).min'_le x hx

variable {w c G} in
/-- Two agents of one node are not both movers. -/
theorem not_both_movers (hkey : Function.Injective fun a => key (c a).2) (L : List (Finset ℕ))
    {a b : Fin k} (hab : a ≠ b) (hpos : (c a).1 = (c b).1)
    (ha : IsMover (view w c G board a) L) (hb : IsMover (view w c G board b) L) : False := by
  have hka : key (c a).2 ∈ phi w c (c b).1 := (mem_phi w c _ _).2 ⟨a, hpos, rfl⟩
  have hkb : key (c b).2 ∈ phi w c (c a).1 := (mem_phi w c _ _).2 ⟨b, hpos.symm, rfl⟩
  have h1 := ha.2 (key (c b).2) (by rw [labSet_view]; exact hkb)
  have h2 := hb.2 (key (c a).2) (by rw [labSet_view]; exact hka)
  rw [view_own] at h1 h2
  exact hab (hkey (le_antisymm h1 h2))

/-! ## The round -/

variable {w c G} in
/-- **(d) Dispersed agents stay.** -/
theorem round_stay (hkey : Function.Injective fun a => key (c a).2)
    (hinj : Function.Injective fun i => (c i).1) (i : Fin k) :
    pos' w c G board i = (c i).1 := by
  have hnv : ¬ ∃ L, Valid (glob w c G) L := by
    rintro ⟨L, hne, _, hin, hhead, _, _⟩
    obtain ⟨x, ⟨a, ha⟩, hx⟩ := (inNodes_iff w c G _).1 (hin _ (List.head_mem hne))
    have hcard : 1 < (capAgentsAt w c x).card := by
      rw [← phi_card hkey, hx]; omega
    obtain ⟨a₁, h₁, a₂, h₂, hne'⟩ := Finset.one_lt_card.1 hcard
    rw [mem_capAgentsAt] at h₁ h₂
    exact hne' (hinj (h₁.trans h₂.symm))
  unfold pos'
  rw [act_of_not_valid w c G board hnv]
  rfl

variable {w c G} in
/-- A valid list exists when the agents are not dispersed. -/
theorem exists_valid (hkey : Function.Injective fun a => key (c a).2) (hconn : G.Connected)
    (hsub : G ≤ w.H) (hkn : k ≤ w.n) (hnot : ¬ Function.Injective fun i => (c i).1) :
    ∃ L, Valid (glob w c G) L := by
  classical
  -- a node with two agents
  obtain ⟨a, b, hab, hpos⟩ : ∃ a b : Fin k, a ≠ b ∧ (c a).1 = (c b).1 := by
    by_contra h
    push Not at h
    exact hnot fun a b hp => by_contra fun hne => h a b hne hp
  -- an empty node
  obtain ⟨z, hz⟩ : ∃ z, ¬ ∃ a, (c a).1 = z := by
    by_contra h
    push Not at h
    have hsurj : Function.Surjective fun i => (c i).1 := fun z => h z
    have hcard : Fintype.card (Fin w.n) ≤ Fintype.card (Fin k) :=
      Fintype.card_le_of_surjective _ hsurj
    simp only [Fintype.card_fin] at hcard
    have hbij : Function.Bijective fun i => (c i).1 :=
      (Fintype.bijective_iff_surjective_and_card _).2 ⟨hsurj, by simp; omega⟩
    exact hnot hbij.1
  obtain ⟨xs, hnd, hall, hch, z', hz', hadj⟩ :=
    exists_shift_path G hconn (fun x => ∃ a, (c a).1 = x) (c a).1 z ⟨a, rfl⟩ hz
  refine ⟨((c a).1 :: xs).map (phi w c), by simp, ?_, ?_, ?_, ?_, ?_⟩
  · exact hnd.map_on fun x hx y _ hxy => phi_inj hkey (hall x hx) hxy
  · intro A hA
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hA
    exact (inNodes_iff w c G _).2 ⟨x, hall x hx, rfl⟩
  · change 2 ≤ (phi w c (c a).1).card
    rw [phi_card hkey]
    exact Finset.one_lt_card.2 ⟨a, (mem_capAgentsAt w c _ a).2 rfl, b,
      (mem_capAgentsAt w c _ b).2 hpos.symm, hab⟩
  · rw [List.isChain_map]
    refine hch.imp fun x y ⟨hxy, ⟨j, hj⟩, hy⟩ => ?_
    obtain ⟨q, hq, hnbr⟩ := port_of_adj w G hsub hxy
    subst hj
    have := edge_of_port w c G j q hq (hnbr ▸ hy)
    rwa [hnbr] at this
  · rw [List.getLast_map]
    obtain ⟨j, hj⟩ := hall _ (List.getLast_mem (List.cons_ne_nil _ _))
    obtain ⟨q, hq, hnbr⟩ := port_of_adj w G hsub hadj
    rw [← hj] at hq hnbr ⊢
    exact frontier_of_port w c G j q hq (hnbr ▸ hz')

variable {w c G} in
/-- **The least agent of the node named `L[j]` moves to the node named `L[j+1]`**, for the chosen
list `L`. -/
theorem mover_mid (hkey : Function.Injective fun a => key (c a).2)
    (hL : ∃ L, Valid (glob w c G) L) {j : ℕ} (hj : j + 1 < (Classical.choose hL).length) :
    ∃ b, phi w c (pos' w c G board b) = (Classical.choose hL)[j + 1] := by
  obtain ⟨hne, hnd, hin, _, hch, _⟩ := Classical.choose_spec hL
  have hjl : j < (Classical.choose hL).length := by omega
  obtain ⟨y, hy, hyA⟩ := (inNodes_iff w c G _).1 (hin _ (List.getElem_mem hjl))
  obtain ⟨b, hb, hmov⟩ := exists_mover board (Classical.choose hL) hy (hyA ▸ List.getElem_mem hjl)
  have hidx : (Classical.choose hL).idxOf (phi w c (c b).1) = j := by
    rw [hb, hyA]; exact hnd.idxOf_getElem j hjl
  obtain ⟨j0, hj0, q, hq1, hq2, hq3⟩ := edge_real w c G (hch.getElem j hj)
  have hj0y : (c j0).1 = (c b).1 := phi_inj hkey ⟨j0, rfl⟩ (hj0.trans (hb ▸ hyA).symm)
  rw [hj0y] at hq1 hq2 hq3
  obtain ⟨q', hp, _, hk, hact⟩ :=
    shift_mid w c G board _ b hmov j hidx hj ⟨q, hq1, hq2, hq3⟩
  refine ⟨b, ?_⟩
  unfold pos'
  rw [act_of_valid w c G board hL, hact, capMove_leave w G hp, ← hk,
    nbrL_of_present w c G hp, keysOf_lights]

variable {w c G} in
/-- **The least agent of the last node of the chosen list moves to an empty node.** -/
theorem mover_last (hkey : Function.Injective fun a => key (c a).2)
    (hL : ∃ L, Valid (glob w c G) L) :
    ∃ b, ¬ ∃ a, (c a).1 = pos' w c G board b := by
  obtain ⟨hne, hnd, hin, _, _, hfr⟩ := Classical.choose_spec hL
  set L := Classical.choose hL with hLdef
  have hlen : 0 < L.length := List.length_pos_iff.2 hne
  have hml : L.length - 1 < L.length := by omega
  have hlast : L.getLast hne = L[L.length - 1] := List.getLast_eq_getElem hne
  obtain ⟨y, hy, hyA⟩ := (inNodes_iff w c G _).1 (hin _ (List.getElem_mem hml))
  obtain ⟨b, hb, hmov⟩ := exists_mover board L hy (hyA ▸ List.getElem_mem hml)
  have hidx : L.idxOf (phi w c (c b).1) = L.length - 1 := by
    rw [hb, hyA]; exact hnd.idxOf_getElem _ hml
  obtain ⟨j0, hj0, q, hq1, hq2⟩ := frontier_real w c G hfr
  have hj0y : (c j0).1 = (c b).1 :=
    phi_inj hkey ⟨j0, rfl⟩ (hj0.trans (hlast.trans (hb ▸ hyA).symm))
  rw [hj0y] at hq1 hq2
  obtain ⟨q', hp, hz, hact⟩ :=
    shift_last w c G board L b hmov _ hidx (by omega) ⟨q, hq1, hq2⟩
  refine ⟨b, ?_⟩
  unfold pos'
  rw [act_of_valid w c G board hL, hact, capMove_leave w G hp]
  rw [nbrL_of_present w c G hp] at hz
  exact (lights_eq_zero w c _).1 hz

variable {w c G} in
/-- An agent that is not a mover stays. -/
theorem stays_of_not_mover (hL : ∃ L, Valid (glob w c G) L) (a : Fin k)
    (h : ¬ IsMover (view w c G board a) (Classical.choose hL)) :
    pos' w c G board a = (c a).1 := by
  unfold pos'
  rw [act_of_valid w c G board hL, shift_notMover w c G board _ a h]
  rfl

variable {w c G} in
/-- **(c) The occupied nodes grow strictly** when the agents are not dispersed. -/
theorem round_grow (hkey : Function.Injective fun a => key (c a).2) (hconn : G.Connected)
    (hsub : G ≤ w.H) (hkn : k ≤ w.n) (hnot : ¬ Function.Injective fun i => (c i).1) :
    (Finset.univ.image fun i => (c i).1) ⊂ Finset.univ.image (pos' w c G board) := by
  have hL := exists_valid hkey hconn hsub hkn hnot
  obtain ⟨hne, hnd, hin, hhead, _, _⟩ := Classical.choose_spec hL
  have hsub' : (Finset.univ.image fun i => (c i).1) ⊆ Finset.univ.image (pos' w c G board) := by
    intro x hx
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hx
    rw [Finset.mem_image]
    by_cases hxL : phi w c (c a).1 ∈ Classical.choose hL
    · obtain ⟨i, hi, hLi⟩ := List.mem_iff_getElem.1 hxL
      rcases i with _ | j
      · -- the first node of the list: an agent there that is not the least stays
        have hcard : 2 ≤ (phi w c (c a).1).card := by
          rw [← hLi, ← List.head_eq_getElem hne]; exact hhead
        rw [phi_card hkey] at hcard
        obtain ⟨a₁, h₁, a₂, h₂, h₁₂⟩ := Finset.one_lt_card.1 hcard
        rw [mem_capAgentsAt] at h₁ h₂
        by_cases hm₁ : IsMover (view w c G board a₁) (Classical.choose hL)
        · have hm₂ : ¬ IsMover (view w c G board a₂) (Classical.choose hL) := fun hm₂ =>
            not_both_movers board hkey _ h₁₂ (h₁.trans h₂.symm) hm₁ hm₂
          exact ⟨a₂, Finset.mem_univ _, (stays_of_not_mover board hL a₂ hm₂).trans h₂⟩
        · exact ⟨a₁, Finset.mem_univ _, (stays_of_not_mover board hL a₁ hm₁).trans h₁⟩
      · -- a later node: the least agent of the node before it arrives
        obtain ⟨b, hb⟩ := mover_mid board hkey hL (j := j) hi
        refine ⟨b, Finset.mem_univ _, ?_⟩
        exact (phi_inj hkey ⟨a, rfl⟩ (hLi.symm.trans hb.symm)).symm
    · -- a node off the list keeps its agents
      refine ⟨a, Finset.mem_univ _, stays_of_not_mover board hL a fun hm => hxL ?_⟩
      have := hm.1
      rwa [labSet_view] at this
  rw [Finset.ssubset_iff_of_subset hsub']
  obtain ⟨b, hb⟩ := mover_last board hkey hL
  refine ⟨pos' w c G board b, Finset.mem_image_of_mem _ (Finset.mem_univ _), fun h => hb ?_⟩
  obtain ⟨a, -, ha⟩ := Finset.mem_image.1 h
  exact ⟨a, ha⟩

end round

end MobilityMatters.Survey.Dispersion.DynGlobalSolver
