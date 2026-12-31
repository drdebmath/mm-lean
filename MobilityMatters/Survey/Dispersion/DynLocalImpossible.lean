module

public import MobilityMatters.Assemble.GraphAgents.ComposeFacts
public import MobilityMatters.Assemble.GraphAgents.DynCap
public import MobilityMatters.Assemble.GraphAgents.Dynamic
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Dynamics.Static
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Dynamics.OneInterval
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Dynamics.Temporal
public import MobilityMatters.Survey.Dispersion.Models.Dynamic
public import MobilityMatters.Survey.Dispersion.Models.Assumptions.Dynamic

@[expose] public section

/-!
# Dispersion with local communication is impossible on dynamic graphs (11 Nov 2026)

[Kshemkalyani2020Dynamic] Theorem 1: `k ≥ 5` agents with local communication, 1-neighbourhood
knowledge and unlimited memory cannot disperse on 1-interval connected graphs.  The source's proof
is informal (it calls the views of two middle robots identical, which unique identifiers and
memory contradict, and it lets the adversary force moves); this file proves the theorem in the
capability model of `dynamic` (`model_dynamic`: present-edge sensing, the lights of the neighbours
through present edges), on the complete footprint, by the following adversary.

Let `O` be the occupied nodes, `e` an empty node.

* `|O| ≤ k - 2`: the round's graph joins the occupied nodes among themselves and hangs the empty
  nodes from `e`, joined to one occupied node only (`gSmall`).  The agents can reach `e` only, so at
  most `|O| + 1 ≤ k - 1` nodes are occupied after the round.
* `|O| = k - 1`: there are `k - 2 ≥ 3` nodes with one agent; take three, `A`, `B`, `C`.  The graph
  `gShift A B C` is a clique on `O \ {B, C}`, the path `A – B – C – e`, and the empty nodes hung from
  `e`.  Dispersed after the round forces the agent of `C` to `e` and the agent of `B` to `C`.  In
  `gShift C B A` it forces the agent of `B` to `A`.  The agent of `B` sees the same in both graphs
  (the same present ports, the same lights at the start of the round), so it does the same, and
  one of the two graphs leaves the agents undispersed.

So the adversary keeps the agents undispersed forever from a start with every agent on one node.
-/

namespace MobilityMatters.Survey.Dispersion.DynLocalImpossible

open MobilityMatters.Formalization MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Graphs.AgentsRound MobilityMatters.Survey.Dispersion.Models
open MobilityMatters.Assemble.GraphAgents.Compose

/-! ## The graphs of the adversary -/

section graphs

variable {V : Type} [DecidableEq V]

/-- `|O| ≤ k - 2`: a clique on `O`, the edge `c₀ – e`, the empty nodes hung from `e`. -/
def gSmall (O : Finset V) (c₀ e : V) : SimpleGraph V :=
  SimpleGraph.fromRel fun x y => (x ∈ O ∧ y ∈ O) ∨ (x = c₀ ∧ y = e) ∨ (x = e ∧ y ∉ O)

/-- `|O| = k - 1`: a clique on `O \ {B, C}`, the path `A – B – C – e`, the empty nodes hung from
`e`. -/
def gShift (O : Finset V) (A B C e : V) : SimpleGraph V :=
  SimpleGraph.fromRel fun x y =>
    (x ∈ O ∧ x ≠ B ∧ x ≠ C ∧ y ∈ O ∧ y ≠ B ∧ y ≠ C) ∨ (x = A ∧ y = B) ∨ (x = B ∧ y = C) ∨
      (x = C ∧ y = e) ∨ (x = e ∧ y ∉ O)

variable {O : Finset V}

theorem gSmall_nbr {c₀ e x y : V} (he : e ∉ O) (hx : x ∈ O) (h : (gSmall O c₀ e).Adj x y) :
    y ∈ O ∨ y = e := by
  simp only [gSmall, SimpleGraph.fromRel_adj] at h
  by_cases hy : y ∈ O
  · exact Or.inl hy
  · right
    rcases h with ⟨_, h | h⟩ <;> aesop

theorem gSmall_connected {c₀ e : V} (hc : c₀ ∈ O) (he : e ∉ O) : (gSmall O c₀ e).Connected := by
  have hce : c₀ ≠ e := fun h => he (h ▸ hc)
  have hreach : ∀ y, (gSmall O c₀ e).Reachable e y := by
    intro y
    have hec : (gSmall O c₀ e).Adj e c₀ := by
      rw [gSmall, SimpleGraph.fromRel_adj]
      exact ⟨hce.symm, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
    by_cases hy : y ∈ O
    · by_cases hyc : y = c₀
      · subst hyc; exact hec.reachable
      · have : (gSmall O c₀ e).Adj c₀ y := by
          rw [gSmall, SimpleGraph.fromRel_adj]
          exact ⟨Ne.symm hyc, Or.inl (Or.inl ⟨hc, hy⟩)⟩
        exact hec.reachable.trans this.reachable
    · by_cases hye : y = e
      · subst hye; rfl
      · have : (gSmall O c₀ e).Adj e y := by
          rw [gSmall, SimpleGraph.fromRel_adj]
          exact ⟨Ne.symm hye, Or.inl (Or.inr (Or.inr ⟨rfl, hy⟩))⟩
        exact this.reachable
  have : Nonempty V := ⟨e⟩
  exact ⟨fun u v => (hreach u).symm.trans (hreach v)⟩

variable {A B C e : V} (hA : A ∈ O) (hB : B ∈ O) (hC : C ∈ O) (he : e ∉ O)
  (hAB : A ≠ B) (hAC : A ≠ C) (hBC : B ≠ C)
include hA hB hC he hAB hAC hBC

theorem gShift_adjB (y : V) : (gShift O A B C e).Adj B y ↔ y = A ∨ y = C := by
  have hBe : B ≠ e := fun h => he (h ▸ hB)
  simp only [gShift, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨_, h | h⟩ <;> aesop
  · rintro (rfl | rfl) <;> aesop

theorem gShift_nbr {x y : V} (hx : x ∈ O) (h : (gShift O A B C e).Adj x y) : y ∈ O ∨ y = e := by
  simp only [gShift, SimpleGraph.fromRel_adj] at h
  by_cases hy : y ∈ O
  · exact Or.inl hy
  · right
    rcases h with ⟨_, h | h⟩ <;> aesop

theorem gShift_adj_e {x : V} (hx : x ∈ O) (h : (gShift O A B C e).Adj x e) : x = C := by
  simp only [gShift, SimpleGraph.fromRel_adj] at h
  rcases h with ⟨_, h | h⟩ <;> aesop

theorem gShift_adj_C {x : V} (hx : x ∈ O) (h : (gShift O A B C e).Adj x C) : x = B := by
  simp only [gShift, SimpleGraph.fromRel_adj] at h
  rcases h with ⟨_, h | h⟩ <;> aesop

theorem gShift_connected : (gShift O A B C e).Connected := by
  have hCe : C ≠ e := fun h => he (h ▸ hC)
  have hadj : ∀ x y, (x = A ∧ y = B) ∨ (x = B ∧ y = C) ∨ (x = C ∧ y = e) ∨ (x = e ∧ y ∉ O) →
      x ≠ y → (gShift O A B C e).Adj x y := by
    intro x y h hxy
    rw [gShift, SimpleGraph.fromRel_adj]
    exact ⟨hxy, Or.inl (Or.inr h)⟩
  have eC : (gShift O A B C e).Reachable e C :=
    (hadj C e (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))) hCe).reachable.symm
  have eB : (gShift O A B C e).Reachable e B :=
    eC.trans (hadj B C (Or.inr (Or.inl ⟨rfl, rfl⟩)) hBC).reachable.symm
  have eA : (gShift O A B C e).Reachable e A :=
    eB.trans (hadj A B (Or.inl ⟨rfl, rfl⟩) hAB).reachable.symm
  have hreach : ∀ y, (gShift O A B C e).Reachable e y := by
    intro y
    by_cases hy : y ∈ O
    · by_cases hyB : y = B
      · subst hyB; exact eB
      by_cases hyC : y = C
      · subst hyC; exact eC
      by_cases hyA : y = A
      · subst hyA; exact eA
      have : (gShift O A B C e).Adj A y := by
        rw [gShift, SimpleGraph.fromRel_adj]
        exact ⟨Ne.symm hyA, Or.inl (Or.inl ⟨hA, hAB, hAC, hy, hyB, hyC⟩)⟩
      exact eA.trans this.reachable
    · by_cases hye : y = e
      · subst hye; rfl
      · exact (hadj e y (Or.inr (Or.inr (Or.inr ⟨rfl, hy⟩))) (Ne.symm hye)).reachable
  have : Nonempty V := ⟨e⟩
  exact ⟨fun u v => (hreach u).symm.trans (hreach v)⟩

end graphs

/-! ## The counting -/

section counting

variable {V : Type} [Fintype V] [DecidableEq V] {k : ℕ} (p : Fin k → V)

/-- The number of agents at the node `x`. -/
def cnt (x : V) : ℕ := (Finset.univ.filter fun i => p i = x).card

theorem singleton_unique {x : V} (h : cnt p x = 1) {i j : Fin k} (hi : p i = x) (hj : p j = x) :
    i = j := by
  obtain ⟨a, ha⟩ := Finset.card_eq_one.1 h
  have hi' : i ∈ Finset.univ.filter fun i => p i = x := Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩
  have hj' : j ∈ Finset.univ.filter fun i => p i = x := Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩
  rw [ha, Finset.mem_singleton] at hi' hj'
  exact hi'.trans hj'.symm

theorem cnt_pos {x : V} (hx : x ∈ Finset.univ.image p) : 1 ≤ cnt p x := by
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
  exact Finset.card_pos.2 ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩⟩

/-- With `k - 1` occupied nodes there are `k - 2` nodes with one agent. -/
theorem three_singletons (hO : (Finset.univ.image p).card + 1 = k) (h5 : 5 ≤ k) :
    2 < ((Finset.univ.image p).filter fun x => cnt p x = 1).card := by
  set O := Finset.univ.image p with hOdef
  have hsum : k = ∑ x ∈ O, cnt p x := by
    have := Finset.card_eq_sum_card_image p (Finset.univ : Finset (Fin k))
    simpa [cnt, hOdef] using this
  have hle : ∑ x ∈ O, 2 ≤ ∑ x ∈ O, (cnt p x + if cnt p x = 1 then 1 else 0) := by
    apply Finset.sum_le_sum
    intro x hx
    have := cnt_pos p hx
    split_ifs with h <;> omega
  rw [Finset.sum_add_distrib, Finset.sum_boole, Finset.sum_const, smul_eq_mul, ← hsum] at hle
  simp only [Nat.cast_id] at hle
  omega

variable {p} (p' : Fin k → V) (G : SimpleGraph V) (e : V)
  (hmove : ∀ i, p' i = p i ∨ G.Adj (p i) (p' i)) (he : e ∉ Finset.univ.image p)
  (hnbr : ∀ x ∈ Finset.univ.image p, ∀ y, G.Adj x y → y ∈ Finset.univ.image p ∨ y = e)
include hmove hnbr

/-- **The agents reach `e` at most**: the next positions are occupied nodes or `e`. -/
theorem image_sub : Finset.univ.image p' ⊆ insert e (Finset.univ.image p) := by
  intro z hz
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hz
  have hpi : p i ∈ Finset.univ.image p := Finset.mem_image_of_mem _ (Finset.mem_univ _)
  rw [Finset.mem_insert]
  rcases hmove i with h | h
  · exact Or.inr (h ▸ hpi)
  · rcases hnbr _ hpi _ h with h' | h'
    · exact Or.inr h'
    · exact Or.inl h'

include he in
/-- **Few occupied nodes stay few.** -/
theorem not_inj_small (hsmall : (Finset.univ.image p).card + 2 ≤ k) :
    ¬ Function.Injective p' := by
  intro hinj
  have h1 := Finset.card_le_card (image_sub p' G e hmove hnbr)
  rw [Finset.card_insert_of_notMem he, Finset.card_image_of_injective _ hinj] at h1
  simp at h1
  omega

include he in
/-- **The forced moves**: dispersed after the round, with `k - 1` occupied nodes, when `C` is the
only occupied node next to `e` and `B` the only occupied node next to `C`, both with one agent, the
agent of `B` moves to `C`. -/
theorem forced {B C : V} (hcard : (Finset.univ.image p).card + 1 = k) (hinj : Function.Injective p')
    (hC : C ∈ Finset.univ.image p)
    (hadjE : ∀ x ∈ Finset.univ.image p, G.Adj x e → x = C)
    (hadjC : ∀ x ∈ Finset.univ.image p, G.Adj x C → x = B)
    (hC1 : cnt p C = 1) (hB1 : cnt p B = 1) {b : Fin k} (hb : p b = B) : p' b = C := by
  have hsub := image_sub p' G e hmove hnbr
  have heq : Finset.univ.image p' = insert e (Finset.univ.image p) := by
    apply Finset.eq_of_subset_of_card_le hsub
    rw [Finset.card_insert_of_notMem he, Finset.card_image_of_injective _ hinj]
    simp; omega
  have hmem : ∀ i, p i ∈ Finset.univ.image p := fun i => Finset.mem_image_of_mem _ (Finset.mem_univ _)
  -- the agent that ends at `e` came from `C`
  obtain ⟨i, -, hi⟩ := Finset.mem_image.1 (heq ▸ Finset.mem_insert_self e _ :
    e ∈ Finset.univ.image p')
  have hiC : p i = C := by
    rcases hmove i with h | h
    · exact absurd (by rw [← hi, h]; exact hmem i) he
    · exact hadjE _ (hmem i) (hi ▸ h)
  -- the agent that ends at `C` came from `B`
  obtain ⟨j, -, hj⟩ := Finset.mem_image.1 (heq ▸ Finset.mem_insert_of_mem hC :
    C ∈ Finset.univ.image p')
  have hjB : p j = B := by
    rcases hmove j with h | h
    · have hji : j = i := singleton_unique p hC1 (h ▸ hj) hiC
      subst hji
      exact absurd (hj.symm.trans hi) (fun h' => he (h' ▸ hC))
    · exact hadjC _ (hmem j) (hj ▸ h)
  have : j = b := singleton_unique p hB1 hjB hb
  subst this
  exact hj

end counting

/-! ## The round in the engine -/

section engine

variable (caps : DynCaps) (w : GraphAgentInstance) (u : CapProgram)

/-- A configuration of the team of the instance. -/
abbrev Conf := Common.Configuration (capSystem caps w u w.team) (Fin u.states)

/-- The positions of a configuration. -/
def posOf (c : Conf caps w u) : Fin w.team → Fin w.n := fun i => (c i).1.1

/-- The synchronous round in which the graph is `G` and the whiteboards are empty. -/
noncomputable def nextConf (G : SimpleGraph (Fin w.n)) (c : Conf caps w u) : Conf caps w u :=
  Common.step (capSystem caps w u w.team) (u.toAlgorithm caps w w.team) Set.univ
    ⟨fun _ => 0, G⟩ c

theorem nextConf_pos (G : SimpleGraph (Fin w.n)) (c : Conf caps w u) (i : Fin w.team) :
    posOf caps w u (nextConf caps w u G c) i =
      capMove w G (c i).1.1 ((u.toAlgorithm caps w w.team).compute (c i).2
        (capLook caps w G (fun _ => 0) (fun j => (c j).1) i)).2.2 :=
  Common.step_active_position _ _ _ _ _ (Set.mem_univ i)

omit u in
theorem capMove_adj (G : SimpleGraph (Fin w.n)) (x : Fin w.n) (a : AgentAct (Fin w.D)) :
    capMove w G x a = x ∨ G.Adj x (capMove w G x a) := by
  unfold capMove
  cases a with
  | leave q =>
    dsimp only
    split_ifs with h
    · exact Or.inr h.2
    · exact Or.inl rfl
  | stay => exact Or.inl rfl
  | terminate => exact Or.inl rfl

omit u in
/-- A move depends on the round's graph only through the edges at the agent's node. -/
theorem capMove_congr {G₁ G₂ : SimpleGraph (Fin w.n)} {x : Fin w.n}
    (h : ∀ y, G₁.Adj x y ↔ G₂.Adj x y) (a : AgentAct (Fin w.D)) :
    capMove w G₁ x a = capMove w G₂ x a := by
  unfold capMove
  cases a with
  | leave q =>
    dsimp only
    by_cases hc : q.val < w.G.degree x ∧ G₁.Adj x (w.G.nbr x q)
    · have hc' : q.val < w.G.degree x ∧ G₂.Adj x (w.G.nbr x q) := ⟨hc.1, (h _).1 hc.2⟩
      rw [ite_eq_left hc, ite_eq_left hc']
    · have hc' : ¬ (q.val < w.G.degree x ∧ G₂.Adj x (w.G.nbr x q)) :=
        fun h' => hc ⟨h'.1, (h _).2 h'.2⟩
      rw [ite_eq_right hc, ite_eq_right hc']
  | stay => rfl
  | terminate => rfl

omit u in
theorem portPresent_congr {G₁ G₂ : SimpleGraph (Fin w.n)} {x : Fin w.n}
    (h : ∀ y, G₁.Adj x y ↔ G₂.Adj x y) (q : Fin w.D) :
    portPresent w G₁ x q = portPresent w G₂ x q := by
  apply Bool.eq_iff_iff.2
  unfold portPresent
  simp only [decide_eq_true_eq, h]

omit u in
/-- **A view depends on the round's graph only through the edges at the agent's node**, without
global communication and ring visibility. -/
theorem capLook_congr (hg : caps.global = false) (hr : caps.ring = false) {d : ℕ} {R : Type}
    {G₁ G₂ : SimpleGraph (Fin w.n)} (board : Fin w.n → ℕ)
    (c : Fin w.team → Fin w.n × GraphAgentMem d w.D R) (i : Fin w.team)
    (h : ∀ y, G₁.Adj (c i).1 y ↔ G₂.Adj (c i).1 y) :
    capLook caps w G₁ board c i = capLook caps w G₂ board c i := by
  have hp := portPresent_congr w h
  simp only [capLook, hg, hr, Bool.false_eq_true, ite_false, hp]

theorem nextPos_congr (hg : caps.global = false) (hr : caps.ring = false)
    {G₁ G₂ : SimpleGraph (Fin w.n)} (c : Conf caps w u) (i : Fin w.team)
    (h : ∀ y, G₁.Adj (c i).1.1 y ↔ G₂.Adj (c i).1.1 y) :
    posOf caps w u (nextConf caps w u G₁ c) i = posOf caps w u (nextConf caps w u G₂ c) i := by
  have hl : capLook caps w G₁ (fun _ => 0) (fun j => (c j).1) i =
      capLook caps w G₂ (fun _ => 0) (fun j => (c j).1) i :=
    capLook_congr caps w hg hr _ (fun j => (c j).1) i h
  rw [nextConf_pos, nextConf_pos, hl]
  exact capMove_congr w h _

/-- **The adversary's round**: from an undispersed configuration, some admitted graph of the
round leaves the agents undispersed. -/
theorem exists_bad_graph (hg : caps.global = false) (hr : caps.ring = false)
    (hH : ∀ x y, x ≠ y → w.H.Adj x y) (hkn : w.team < w.n) (h5 : 5 ≤ w.team)
    (c : Conf caps w u) (hnot : ¬ Function.Injective (posOf caps w u c)) :
    ∃ G : SimpleGraph (Fin w.n), G ≤ w.H ∧ G.Connected ∧
      ¬ Function.Injective (posOf caps w u (nextConf caps w u G c)) := by
  classical
  set p := posOf caps w u c with hpdef
  set O := Finset.univ.image p with hOdef
  have hOle : O.card ≤ w.team := by
    have := Finset.card_image_le (s := (Finset.univ : Finset (Fin w.team))) (f := p)
    simpa using this
  have hOlt : O.card < w.team := by
    refine lt_of_le_of_ne hOle fun h => hnot ?_
    have hinj : Set.InjOn p (Finset.univ : Finset (Fin w.team)) :=
      Finset.card_image_iff.1 (by simpa using h)
    exact fun a b hab => hinj (Finset.mem_coe.2 (Finset.mem_univ a))
      (Finset.mem_coe.2 (Finset.mem_univ b)) hab
  obtain ⟨e, -, he⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := O)
    (t := (Finset.univ : Finset (Fin w.n))) (by simp; omega)
  have hle : ∀ G : SimpleGraph (Fin w.n), G ≤ w.H := fun G x y h => hH x y (G.ne_of_adj h)
  have hmove : ∀ G i, posOf caps w u (nextConf caps w u G c) i = p i ∨
      G.Adj (p i) (posOf caps w u (nextConf caps w u G c) i) := by
    intro G i
    rw [nextConf_pos]
    exact capMove_adj w G _ _
  have hmem : ∀ i, p i ∈ O := fun i => Finset.mem_image_of_mem _ (Finset.mem_univ _)
  by_cases hsmall : O.card + 2 ≤ w.team
  · let i₀ : Fin w.team := ⟨0, by omega⟩
    exact ⟨gSmall O (p i₀) e, hle _, gSmall_connected (hmem i₀) he,
      not_inj_small _ (gSmall O (p i₀) e) e (hmove _) he (fun x hx y h => gSmall_nbr he hx h)
        hsmall⟩
  · have hcard : O.card + 1 = w.team := by omega
    obtain ⟨A, B, C, hA, hB, hC, hAB, hAC, hBC⟩ :=
      Finset.two_lt_card_iff.1 (three_singletons p hcard h5)
    rw [Finset.mem_filter] at hA hB hC
    obtain ⟨b, -, hb⟩ := Finset.mem_image.1 hB.1
    by_contra hall
    push Not at hall
    have hinj₁ := hall _ (hle (gShift O A B C e))
      (gShift_connected hA.1 hB.1 hC.1 he hAB hAC hBC)
    have hinj₂ := hall _ (hle (gShift O C B A e))
      (gShift_connected hC.1 hB.1 hA.1 he hBC.symm hAC.symm hAB.symm)
    have h₁ := forced _ (gShift O A B C e) e (hmove _) he
      (fun x hx y h => gShift_nbr hA.1 hB.1 hC.1 he hAB hAC hBC hx h) hcard hinj₁ hC.1
      (fun x hx h => gShift_adj_e hA.1 hB.1 hC.1 he hAB hAC hBC hx h)
      (fun x hx h => gShift_adj_C hA.1 hB.1 hC.1 he hAB hAC hBC hx h) hC.2 hB.2 hb
    have h₂ := forced _ (gShift O C B A e) e (hmove _) he
      (fun x hx y h => gShift_nbr hC.1 hB.1 hA.1 he hBC.symm hAC.symm hAB.symm hx h) hcard
      hinj₂ hA.1
      (fun x hx h => gShift_adj_e hC.1 hB.1 hA.1 he hBC.symm hAC.symm hAB.symm hx h)
      (fun x hx h => gShift_adj_C hC.1 hB.1 hA.1 he hBC.symm hAC.symm hAB.symm hx h) hA.2 hB.2 hb
    have h₁₂ := nextPos_congr caps w u hg hr (G₁ := gShift O A B C e) (G₂ := gShift O C B A e)
      c b (by
        intro y
        change (gShift O A B C e).Adj (p b) y ↔ (gShift O C B A e).Adj (p b) y
        rw [hb, gShift_adjB hA.1 hB.1 hC.1 he hAB hAC hBC,
          gShift_adjB hC.1 hB.1 hA.1 he hBC.symm hAC.symm hAB.symm]
        exact or_comm)
    exact hAC (h₂.symm.trans (h₁₂.symm.trans h₁))

end engine

/-! ## The adversary's run -/

/-- The reading of the round graphs of a value of the axis `dynamics`: its value file's reading
(task 90; the legacy `RoundGraphsOk`, value by value, `RestateCheck.dynamicsOf_eq`; since
round 2 the shared map `Compose.dynamicsReading` of `Assemble/GraphAgents/Dynamic.lean`).  The
statements below that are generic over the axes record read the dynamics through it. -/
def dynamicsOf : Graphs.Dynamics → Compose.GraphReading :=
  Compose.dynamicsReading

section run

variable (axes : GraphAgentAxes) (caps : DynCaps) (w : GraphAgentInstance) (u : CapProgram)

/-- The adversary's graph for the round: one that leaves the agents undispersed, if there is one. -/
noncomputable def advGraph (c : Conf caps w u) : SimpleGraph (Fin w.n) := by
  classical
  exact if h : ∃ G : SimpleGraph (Fin w.n), G ≤ w.H ∧ G.Connected ∧
      ¬ Function.Injective (posOf caps w u (nextConf caps w u G c)) then Classical.choose h
    else w.H

/-- The configurations of the adversary's run. -/
noncomputable def advConf : ℕ → Conf caps w u
  | 0 => (partsOf axes dispersionGoal).capInitialConf axes caps u w
  | t + 1 => nextConf caps w u (advGraph caps w u (advConf t)) (advConf t)

/-- **The adversary's run**: synchronous, the whiteboards empty, the graph `advGraph`. -/
noncomputable def advRun : CapRun caps u w where
  conf := advConf axes caps w u
  sched := fun _ => Set.univ
  adv := fun t => ⟨fun _ => 0, advGraph caps w u (advConf axes caps w u t)⟩

theorem advGraph_ok (hHc : w.H.Connected) (c : Conf caps w u) :
    advGraph caps w u c ≤ w.H ∧ (advGraph caps w u c).Connected := by
  classical
  unfold advGraph
  split_ifs with h
  · exact ⟨(Classical.choose_spec h).1, (Classical.choose_spec h).2.1⟩
  · exact ⟨le_rfl, hHc⟩

theorem advRun_admitted (hsync : axes.timing = .sync) (hdyn : axes.dynamics = .oneInterval)
    (hHc : w.H.Connected) :
    (partsOf axes dispersionGoal).CapAdmitted (dynamicsOf axes.dynamics) axes caps u w
      (advRun axes caps w u) := by
  refine ⟨?_, rfl, fun _ _ => rfl, fun _ _ _ => rfl, fun _ => rfl, ?_⟩
  · show (timingOf axes.timing).predicate _
    rw [hsync]; intro t; rfl
  · show dynamicsOf axes.dynamics w _
    rw [hdyn]
    exact ⟨fun t => (advGraph_ok caps w u hHc _).1, fun t => (advGraph_ok caps w u hHc _).2⟩

/-- **The agents are never dispersed** in the adversary's run. -/
theorem advRun_never (hg : caps.global = false) (hr : caps.ring = false)
    (hH : ∀ x y, x ≠ y → w.H.Adj x y) (hkn : w.team < w.n) (h5 : 5 ≤ w.team)
    (hstart : ¬ Function.Injective w.start) (t : ℕ) :
    ¬ Function.Injective (posOf caps w u (advConf axes caps w u t)) := by
  classical
  induction t with
  | zero => exact hstart
  | succ t ih =>
    have h := exists_bad_graph caps w u hg hr hH hkn h5 _ ih
    show ¬ Function.Injective (posOf caps w u (nextConf caps w u
      (advGraph caps w u (advConf axes caps w u t)) (advConf axes caps w u t)))
    unfold advGraph
    rw [dite_eq_left h]
    exact (Classical.choose_spec h).2.2

/-- **No program disperses** on an instance with a complete footprint, more nodes than agents,
five agents or more, and an undispersed start. -/
theorem not_capTask (hsync : axes.timing = .sync) (hdyn : axes.dynamics = .oneInterval)
    (hg : caps.global = false) (hr : caps.ring = false) (hHc : w.H.Connected)
    (hH : ∀ x y, x ≠ y → w.H.Adj x y) (hkn : w.team < w.n) (h5 : 5 ≤ w.team)
    (hstart : ¬ Function.Injective w.start) :
    ¬ (partsOf axes dispersionGoal).capTask (dynamicsOf axes.dynamics) axes caps u w := by
  rintro ⟨-, hd⟩
  obtain ⟨r, hinj, -⟩ := hd _ (advRun_admitted axes caps w u hsync hdyn hHc)
  exact advRun_never axes caps w u hg hr hH hkn h5 hstart r hinj

end run

/-! ## The instance and the rows -/

/-- The complete port graph on six nodes: the port `q` of `v` leads to `v + q + 1`. -/
def k6 : PortGraph (Fin 6) 5 where
  degree := fun _ => 5
  degree_le := fun _ => le_rfl
  nbr := fun v q => ⟨(v.val + q.val + 1) % 6, Nat.mod_lt _ (by norm_num)⟩
  nbr_inj := by decide
  rev := fun _ q => ⟨4 - q.val, by omega⟩
  rev_valid := by decide
  rev_spec := by decide

/-- **Five agents on the complete graph `K₆`**, starting where `start` says. -/
def k6Inst (start : Fin 5 → Fin 6) : GraphAgentInstance where
  n := 6
  D := 5
  G := k6
  H := ⊤
  hAdj := inferInstance
  compat := by decide
  team := 5
  hteam := by norm_num
  start := start
  labels := fun i => i.val
  blackHole := 0
  goodCount := 5
  hgoodCount := le_rfl
  weights := fun _ => 0
  treasure := 0

theorem k6Inst_connected (start : Fin 5 → Fin 6) : (k6Inst start).H.Connected := by
  have : Nonempty (Fin 6) := ⟨0⟩
  exact (SimpleGraph.connected_top : (⊤ : SimpleGraph (Fin 6)).Connected)

theorem k6Inst_ok (start : Fin 5 → Fin 6) :
    parts_dynamic.instanceOk axes_dynamic (k6Inst start) := by
  refine ⟨⟨show (1 : ℕ) ≤ 5 by norm_num, show (5 : ℕ) ≤ 6 by norm_num⟩, ?_, fun i => i.isLt,
    ⟨show (1 : ℕ) ≤ 5 by norm_num, le_rfl, fun _ => rfl⟩,
    trivial, k6Inst_connected start, fun _ => k6Inst_connected start,
    fun _ u v huv => huv.symm, show (1 : ℕ) ≤ 5 by norm_num, ComposeFacts.countable_ok _, by first | rfl | decide, LabelSpaceOk.of_zero _ _ rfl⟩
  intro a b hab
  exact Fin.val_injective hab

/-- The capabilities of `dynamic`. -/
def capsL : DynCaps := { sensing := true, hop1 := true }

/-- The admitted instance of `model_dynamic` on which every program fails: all five agents on one
node of `K₆`. -/
theorem fails (u : CapProgram) : ¬ model_dynamic.Solves u (k6Inst fun _ => 0) :=
  not_capTask axes_dynamic capsL _ u rfl rfl rfl rfl (k6Inst_connected _)
    (fun _ _ h => h) (show (5 : ℕ) < 6 by norm_num) le_rfl (fun h => by
      have := @h ⟨0, show 0 < 5 by norm_num⟩ ⟨1, show 1 < 5 by norm_num⟩ rfl
      exact absurd (congrArg Fin.val this) (by decide))

theorem admits_k6 (u : CapProgram) (start : Fin 5 → Fin 6) :
    model_dynamic.admits u (k6Inst start) :=
  ⟨k6Inst_ok start, fun h => by cases h⟩

/-- **Dispersion is impossible in `model_dynamic`** ([Kshemkalyani2020Dynamic] Theorem 1): no
program meets the goal on every admitted instance with five agents or more. -/
theorem impossible :
    QuestionOnT model_dynamic (fun _ => True) (Bound.atLeast fun _ => 5) Bound.finite Bound.finite
      Bound.finite := by
  apply QuestionOnT.of_forall
  intro u C _
  exact ⟨k6Inst fun _ => 0, ⟨admits_k6 u _, le_rfl⟩, trivial, fails u⟩

/-- No program solves `model_dynamic`. -/
theorem no_solver : ¬ ∃ u : model_dynamic.Algo, ∀ w, model_dynamic.admits u w →
    model_dynamic.Solves u w :=
  fun ⟨u, hu⟩ => fails u (hu _ (admits_k6 u _))

/-! ### The class is met: five agents that start dispersed stay dispersed -/

/-- The program that always stays. -/
noncomputable def stayProgram : CapProgram where
  states := 1
  hstates := le_rfl
  dataStates := 1
  hdata := le_rfl
  usesReg := false
  init := 0
  initLight := fun _ => ⟨⟨none, 0⟩, none, ()⟩
  compute := fun _ s v => (s, v.base.own, .stay)

/-- The dispersed start. -/
def spread : Fin 5 → Fin 6 := fun i => ⟨i.val, by omega⟩

theorem stay_solves : model_dynamic.Solves stayProgram (k6Inst spread) := by
  refine ⟨⟨0, ?_⟩, fun e hadm => ⟨0, ?_, ?_⟩⟩
  · rintro _ ⟨r, -, rfl⟩
    show Nat.size (regCode false r) ≤ 0
    simp [regCode]
  · have hc : ∀ t i, (e.conf (t + 1) i).1.1 = (e.conf t i).1.1 := by
      intro t i
      have hstep := hadm.2.2.1 t i
      have hi : i ∈ e.sched t := by
        have : e.sched t = Set.univ := hadm.1 t
        rw [this]; trivial
      unfold Common.RelaxedExecution.FollowsStep at hstep
      rw [hstep]
      unfold Common.step
      rw [ite_eq_left hi]
      rfl
    have h0 : ∀ t i, (e.conf t i).1.1 = spread i := by
      intro t i
      induction t with
      | zero => rw [hadm.2.1]; rfl
      | succ t ih => rw [hc, ih]
    intro a b hab
    have := (h0 0 a).symm.trans (hab.trans (h0 0 b))
    have h2 : (spread a).val = (spread b).val := congrArg Fin.val this
    exact Fin.ext h2
  · intro t _ i
    have hc : ∀ t, (e.conf t i).1.1 = (e.conf 0 i).1.1 := by
      intro t
      induction t with
      | zero => rfl
      | succ t ih =>
        have hstep := hadm.2.2.1 t i
        have hi : i ∈ e.sched t := by
          have : e.sched t = Set.univ := hadm.1 t
          rw [this]; trivial
        unfold Common.RelaxedExecution.FollowsStep at hstep
        rw [hstep]
        unfold Common.step
        rw [ite_eq_left hi]
        exact ih
    exact hc t

/-- **The class of the rows is met** (`QuestionOnT.Met`): on an admitted instance with five agents,
the program that stays meets the goal. -/
theorem met : QuestionOnT.Met model_dynamic (fun _ => True) (Bound.atLeast fun _ => 5) :=
  ⟨stayProgram, 0, k6Inst spread, ⟨admits_k6 _ _, le_rfl⟩, trivial, stay_solves⟩

/-! ## The rows

The four rows are one result, the impossibility (`impossible`), each paired with the framework's
non-vacuity witness for the shape `QuestionOnT` (`met`: the class is met). -/

/-- **Row `lb_Kshemkalyani2020Dynamic_dynamic_0`** (time: impossible for `k ≥ 5`), exactly as generated, with the class met. -/
theorem obligation_lb_Kshemkalyani2020Dynamic_dynamic_0 :
    Claims.dispersion.obligation_lb_Kshemkalyani2020Dynamic_dynamic_0 model_dynamic model_dynamic_assumptions ∧
      QuestionOnT.Met model_dynamic (fun _ => True) (Bound.atLeast fun _ => 5) :=
  ⟨impossible, met⟩

/-- **Row `lb_Kshemkalyani2020Dynamic_dynamic_1`** (memory: impossible for `k ≥ 5`), exactly as generated, with the class met. -/
theorem obligation_lb_Kshemkalyani2020Dynamic_dynamic_1 :
    Claims.dispersion.obligation_lb_Kshemkalyani2020Dynamic_dynamic_1 model_dynamic model_dynamic_assumptions ∧
      QuestionOnT.Met model_dynamic (fun _ => True) (Bound.atLeast fun _ => 5) :=
  ⟨impossible, met⟩

/-- **Row `optimal_memory_dynamic`** (memory: impossible for `k ≥ 5`), exactly as generated, with the class met. -/
theorem obligation_optimal_memory_dynamic :
    Claims.dispersion.obligation_optimal_memory_dynamic model_dynamic model_dynamic_assumptions ∧
      QuestionOnT.Met model_dynamic (fun _ => True) (Bound.atLeast fun _ => 5) :=
  ⟨impossible, met⟩

/-- **Row `optimal_time_dynamic`** (time: impossible for `k ≥ 5`), exactly as generated, with the class met. -/
theorem obligation_optimal_time_dynamic :
    Claims.dispersion.obligation_optimal_time_dynamic model_dynamic model_dynamic_assumptions ∧
      QuestionOnT.Met model_dynamic (fun _ => True) (Bound.atLeast fun _ => 5) :=
  ⟨impossible, met⟩

#print axioms impossible
#print axioms no_solver
#print axioms met
#print axioms obligation_lb_Kshemkalyani2020Dynamic_dynamic_0
#print axioms obligation_lb_Kshemkalyani2020Dynamic_dynamic_1
#print axioms obligation_optimal_memory_dynamic
#print axioms obligation_optimal_time_dynamic

end MobilityMatters.Survey.Dispersion.DynLocalImpossible
