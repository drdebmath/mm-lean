module

public import MobilityMatters.Assemble.Matter.ObjectView
public import MobilityMatters.Survey.CoatingAmoebots.Goal

@[expose] public section

/-!
# Coating readings over the object-aware engine (task #144 split, D1/D2/D10)

Universal coating ([Derakhshandeh2017Coating] §1.2 pp.4-5; [Daymude2018Coating] §1.2 p.4)
and SILBOT coating ([Navarra2023Coating] §2 pp.4-7, Def. 2) stated over
`ObjectView.run`, with the tunnel-width reading of item 4 (coordinator ruling (a),
4 Dec 2026) in place of `KConnectedOutside`.

| Item | Lean name | Status |
|---|---|---|
| universal valid input, tunnel-width reading | `ValidUniversalTunnel`, `universalInput` | DEFINED |
| universal stable goal over the full state | `universalGoal` | DEFINED |
| SILBOT input and goal | `silbotInput`, `silbotGoal` | DEFINED |
| S1/S2 universal: legal ring meets, chain fails | `universal_sanity_meets`, `universal_sanity_fails` | STATED |
| S1/S2 SILBOT | `silbot_sanity_meets`, `silbot_sanity_fails` | STATED |
-/

namespace MobilityMatters.Assemble.Matter.ObjectView.Coating

open MobilityMatters.Matter
open MobilityMatters.Assemble.Matter.ObjectView
open MobilityMatters.Survey.CoatingAmoebots

/-- Items 1-4 of the universal valid instance, item 4 read as "no tunnel narrower than
`2(⌈B/n⌉+1)`" (ruling (a)). -/
def ValidUniversalTunnel {ι : Type*} [Fintype ι] (O : Set Node) (init : ι → Amp) : Prop :=
  O.Finite ∧ O.Nonempty ∧ Disjoint (occupiedNodes init) O ∧ AllContracted init ∧
    ConnectedShape O ∧ ConnectedShape (occupiedNodes init ∪ O) ∧ ConnectedShape Oᶜ ∧
    NoNarrowTunnel O (coatingTunnelWidth (ExternalPerimeter O).ncard (Fintype.card ι))

/-- Universal input: a nonempty team, uniform idle memory, a valid instance. -/
def universalInput {ι Q : Type*} [Fintype ι] (idle : Q) (O : Set Node) (c0 : Config ι Q) :
    Prop :=
  0 < Fintype.card ι ∧ UniformIdle idle c0 ∧ ValidUniversalTunnel O c0.body

/-- Universal goal: a stable legal configuration, memories and bodies included. -/
def universalGoal {ι Q : Type*} [DecidableEq ι] [Fintype Q] (O : Set Node)
    (frame : ι → LocalOrientation) (P : Program Q) (c0 : Config ι Q) (actor : ℕ → ι) : Prop :=
  GoalUniversalStable O (run O frame P c0 actor) (fun t => (run O frame P c0 actor t).body)

/-- SILBOT input: uniform idle memory and a valid SILBOT instance. -/
def silbotInput {ι Q : Type*} [Fintype ι] (idle : Q) (O : Set Node) (c0 : Config ι Q) :
    Prop :=
  UniformIdle idle c0 ∧ ValidSilbot O c0.body

/-- SILBOT goal ([Navarra2023Coating] Def. 2). -/
def silbotGoal {ι Q : Type*} [DecidableEq ι] [Fintype Q] (O : Set Node)
    (frame : ι → LocalOrientation) (P : Program Q) (c0 : Config ι Q) (actor : ℕ → ι) : Prop :=
  GoalSilbotStable O (fun t => (run O frame P c0 actor t).body)

/-- The program that never acts. -/
def stayProgram : Program Unit := ⟨fun q _ => (q, fun _ => none, .stay)⟩

/-- The stay program preserves the full configuration at every activation. -/
private theorem stay_run {ι : Type*} [DecidableEq ι] (O : Set Node)
    (frame : ι → LocalOrientation) (c : Config ι Unit) (actor : ℕ → ι) (t : ℕ) :
    run O frame stayProgram c actor t = c := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [run, ih]
    cases c
    congr

def ringConfig : Config (Fin 6) Unit := ⟨ringShape, fun _ => ()⟩

def chainConfig : Config (Fin 6) Unit :=
  ⟨fun i => ⟨((i.val : ℤ) + 1, 0), none⟩, fun _ => ()⟩

private theorem perimeter_singleton : ExternalPerimeter singleNodeObject = firstLayer := by
  ext x
  exact inLayer_singleNode.trans SimpleGraph.dist_eq_one_iff_adj

private theorem perimeter_card_le :
    (ExternalPerimeter singleNodeObject).ncard ≤ Fintype.card (Fin 6) := by
  classical
  have h : firstLayer = ↑(Finset.univ.image dirVec) := by
    ext x
    simp only [mem_firstLayer_iff, Finset.mem_coe, Finset.mem_image, Finset.mem_univ, true_and]
    exact exists_congr (fun _ => eq_comm)
  rw [perimeter_singleton, h, Set.ncard_coe_finset]
  simpa using Finset.card_image_le (s := (Finset.univ : Finset (ZMod 6))) (f := dirVec)

private theorem singleton_connected : ConnectedShape singleNodeObject := by
  have : Nonempty ↥singleNodeObject := ⟨⟨(0, 0), rfl⟩⟩
  refine ⟨?_⟩
  rintro ⟨x, hx⟩ ⟨y, hy⟩
  change x = ((0, 0) : Node) at hx
  change y = ((0, 0) : Node) at hy
  subst x
  subst y
  exact SimpleGraph.Reachable.refl _

private theorem singleton_convex : GeodesicallyConvex singleNodeObject := by
  intro a ha b hb x hd
  change a = ((0, 0) : Node) at ha
  change b = ((0, 0) : Node) at hb
  subst a
  subst b
  by_contra hx
  have hne : x ≠ ((0, 0) : Node) := hx
  have hp := lattice_dist_pos hne.symm
  rw [SimpleGraph.dist_self] at hd
  omega

/-- A row or column that avoids the object can be traversed in either direction. -/
private theorem integer_line_reachable {V : Type*} (G : SimpleGraph V) (f : ℤ → V)
    (stepAdj : ∀ n, G.Adj (f n) (f (n + 1))) (a b : ℤ) :
    G.Reachable (f a) (f b) := by
  have forward (p : ℤ) (k : ℕ) : G.Reachable (f p) (f (p + (k : ℤ))) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.cast_succ, ← add_assoc]
      exact ih.trans (stepAdj _).reachable
  by_cases hab : a ≤ b
  · have h := forward a (b - a).toNat
    have he : a + ((b - a).toNat : ℤ) = b := by omega
    simpa only [he] using h
  · have h := forward b (a - b).toNat
    have he : b + ((a - b).toNat : ℤ) = a := by omega
    simpa only [he] using h.symm

private theorem singleton_outside_connected : ConnectedShape singleNodeObjectᶜ := by
  let S := singleNodeObjectᶜ
  let row (b : ℤ) (hb : b ≠ 0) (a : ℤ) : S :=
    ⟨(a, b), by change (a, b) ∉ singleNodeObject; simp [singleNodeObject, hb]⟩
  let col (a : ℤ) (ha : a ≠ 0) (b : ℤ) : S :=
    ⟨(a, b), by change (a, b) ∉ singleNodeObject; simp [singleNodeObject, ha]⟩
  have rowReach (b : ℤ) (hb : b ≠ 0) (a a' : ℤ) :
      (induced S).Reachable (row b hb a) (row b hb a') := by
    apply integer_line_reachable
    intro n
    change lattice.Adj (n, b) (n + 1, b)
    exact ⟨0, by change (n + 1, b) = (n, b) + (1, 0); simp [Prod.mk_add_mk]⟩
  have colReach (a : ℤ) (ha : a ≠ 0) (b b' : ℤ) :
      (induced S).Reachable (col a ha b) (col a ha b') := by
    apply integer_line_reachable
    intro n
    change lattice.Adj (a, n) (a, n + 1)
    exact ⟨1, by change (a, n + 1) = (a, n) + (0, 1); simp [Prod.mk_add_mk]⟩
  let base : S := row 1 one_ne_zero 1
  have reach : ∀ x : S, (induced S).Reachable x base := by
    rintro ⟨⟨a, b⟩, hx⟩
    by_cases hb : b = 0
    · subst b
      have ha : a ≠ 0 := by
        rintro rfl
        exact hx rfl
      exact (colReach a ha 0 1).trans (rowReach 1 one_ne_zero a 1)
    · exact (rowReach b hb a 1).trans (colReach 1 one_ne_zero b 1)
  have : Nonempty S := ⟨base⟩
  exact ⟨fun x y => (reach x).trans (reach y).symm⟩

private theorem chain_mem (x : Node) :
    x ∈ occupiedNodes chainConfig.body ↔ x.2 = 0 ∧ 1 ≤ x.1 ∧ x.1 ≤ 6 := by
  rcases x with ⟨a, b⟩
  change (∃ i : Fin 6, (a, b) ∈ (Amp.mk ((i.val : ℤ) + 1, 0) none).occupied) ↔
    b = 0 ∧ 1 ≤ a ∧ a ≤ 6
  simp only [Amp.occupied, Finset.mem_singleton, Prod.mk.injEq]
  constructor
  · rintro ⟨i, ha, hb⟩
    have hi := i.isLt
    exact ⟨hb, by omega, by omega⟩
  · rintro ⟨hb, ha, ha'⟩
    refine ⟨⟨(a - 1).toNat, by omega⟩, ?_, hb⟩
    change a = ((a - 1).toNat : ℤ) + 1
    omega

private theorem chain_union_mem (x : Node) :
    x ∈ occupiedNodes chainConfig.body ∪ singleNodeObject ↔
      x.2 = 0 ∧ 0 ≤ x.1 ∧ x.1 ≤ 6 := by
  rcases x with ⟨a, b⟩
  simp only [Set.mem_union, chain_mem, singleNodeObject, Set.mem_singleton_iff, Prod.mk.injEq]
  omega

private theorem chain_connected : ConnectedShape (occupiedNodes chainConfig.body ∪ singleNodeObject) := by
  let S := occupiedNodes chainConfig.body ∪ singleNodeObject
  let node (k : ℕ) (hk : k ≤ 6) : S :=
    ⟨((k : ℤ), 0), (chain_union_mem _).mpr ⟨rfl, by omega, by omega⟩⟩
  let base : S := node 0 (by decide)
  have steps (k : ℕ) (hk : k ≤ 6) : (induced S).Reachable base (node k hk) := by
    induction k with
    | zero => exact SimpleGraph.Reachable.refl _
    | succ k ih =>
      refine (ih (by omega)).trans (SimpleGraph.Adj.reachable ?_)
      change lattice.Adj ((k : ℤ), 0) (((k + 1 : ℕ) : ℤ), 0)
      refine ⟨0, ?_⟩
      change (((k + 1 : ℕ) : ℤ), (0 : ℤ)) = ((k : ℤ), 0) + (1, 0)
      simp [Prod.mk_add_mk]
  have reach : ∀ x : S, (induced S).Reachable base x := by
    rintro ⟨⟨a, b⟩, hx⟩
    obtain ⟨hb, ha, ha'⟩ := (chain_union_mem _).mp hx
    change b = 0 at hb
    subst b
    have hn : a.toNat ≤ 6 := by omega
    have he : node a.toNat hn = ⟨(a, 0), hx⟩ :=
      Subtype.ext (congrArg (fun z : ℤ => (z, (0 : ℤ))) (by omega))
    exact he ▸ steps _ hn
  have : Nonempty S := ⟨base⟩
  exact ⟨fun x y => (reach x).symm.trans (reach y)⟩

private theorem not_hole_of_ray {S : Set Node} {x : Node} (f : ℕ → Node)
    (h0 : f 0 = x) (hinj : Function.Injective f)
    (hstep : ∀ k, lattice.Adj (f k) (f (k + 1))) (hfree : ∀ k, f k ∉ S) :
    ¬ IsHoleNode S x := by
  rintro ⟨hx, hfin⟩
  have hsub : Set.range f ⊆ emptyComponent S x := by
    rintro _ ⟨k, rfl⟩
    refine ⟨hx, hfree k, ?_⟩
    have he : (⟨x, hx⟩ : (Sᶜ : Set Node)) = ⟨f 0, hfree 0⟩ := Subtype.ext h0.symm
    rw [he]
    exact ⟨(rayWalk f hstep hfree k).reverse⟩
  exact (((Set.infinite_range_iff hinj).2 inferInstance).mono hsub) hfin

private theorem chain_no_hole (x : Node) :
    ¬ IsHoleNode (occupiedNodes chainConfig.body ∪ singleNodeObject) x := by
  by_cases hx : x ∈ occupiedNodes chainConfig.body ∪ singleNodeObject
  · exact fun h => h.1 hx
  have hout := fun h => hx ((chain_union_mem x).mpr h)
  by_cases hw : x.2 = 0 ∧ x.1 < 0
  · refine not_hole_of_ray (westRay x) (by simp [westRay]) (westRay_injective x)
      (westRay_adj x) ?_
    intro k hk
    have h := ((chain_union_mem _).mp hk).2.1
    change 0 ≤ x.1 - (k : ℤ) at h
    omega
  · refine not_hole_of_ray (eastRay x) (by simp [eastRay]) (eastRay_injective x)
      (eastRay_adj x) ?_
    intro k hk
    obtain ⟨hb, hlo, hhi⟩ := (chain_union_mem _).mp hk
    change x.2 = 0 at hb
    change x.1 + (k : ℤ) ≤ 6 at hhi
    exact hout ⟨hb, by omega, by omega⟩

private theorem chain_disjoint : Disjoint (occupiedNodes chainConfig.body) singleNodeObject := by
  refine Set.disjoint_left.mpr ?_
  intro x hx hO
  change x = ((0, 0) : Node) at hO
  subst x
  have h := ((chain_mem _).mp hx).2.1
  omega

private theorem universal_input_singleton (c : Config (Fin 6) Unit)
    (hd : Disjoint (occupiedNodes c.body) singleNodeObject) (hc : AllContracted c.body)
    (hu : ConnectedShape (occupiedNodes c.body ∪ singleNodeObject)) :
    universalInput () singleNodeObject c :=
  ⟨by decide, fun _ => Subsingleton.elim _ _, Set.finite_singleton _, ⟨(0, 0), rfl⟩,
    hd, hc, singleton_connected, hu, singleton_outside_connected, noNarrowTunnel_singleton _ _⟩

private theorem silbot_input_singleton (c : Config (Fin 6) Unit)
    (hd : Disjoint (occupiedNodes c.body) singleNodeObject) (hc : AllContracted c.body)
    (hu : ConnectedShape (occupiedNodes c.body ∪ singleNodeObject))
    (hno : ∀ x, ¬ IsHoleNode (occupiedNodes c.body ∪ singleNodeObject) x) :
    silbotInput () singleNodeObject c := by
  refine ⟨fun _ => Subsingleton.elim _ _, Set.finite_singleton _, ⟨(0, 0), rfl⟩,
    singleton_connected, singleton_convex, hd, hc, ?_, perimeter_card_le⟩
  have hholes : {x | IsHoleNode (occupiedNodes c.body ∪ singleNodeObject) x} = ∅ := by
    ext x
    simp [hno x]
  simpa only [hholes, Set.union_empty] using hu

private theorem ring_occupied : occupiedNodes ringConfig.body = firstLayer :=
  occupiedNodes_ringShape

private theorem ring_legal : LegalAt singleNodeObject ringConfig.body := legalAt_ring

private theorem chain_misses_perimeter :
    (-1, 0) ∈ ExternalPerimeter singleNodeObject ∧ (-1, 0) ∉ occupiedNodes chainConfig.body := by
  rw [perimeter_singleton]
  refine ⟨firstLayer_dirVec 3, ?_⟩
  rw [chain_mem]
  simp

/-- S1 (universal): some admitted start meets the goal under the stay program
(a legal ring around a single object node). -/
theorem universal_sanity_meets :
    ∃ (O : Set Node) (c0 : Config (Fin 6) Unit) (frame : Fin 6 → LocalOrientation)
      (actor : ℕ → Fin 6),
      universalInput () O c0 ∧ universalGoal O frame stayProgram c0 actor := by
  refine ⟨singleNodeObject, ringConfig, fun _ => ⟨0, false⟩, fun t => ⟨t % 6, by omega⟩, ?_, ?_⟩
  · apply universal_input_singleton _ ring_legal.2.1 ring_legal.1
    rw [ring_occupied]
    exact ring_connected
  · refine ⟨0, fun t _ => ?_⟩
    simpa only [stay_run] using And.intro (rfl : ringConfig = ringConfig)
      (And.intro (rfl : ringConfig.body = ringConfig.body) ring_legal)

/-- S2 (universal): an admitted start of the same size around the same object fails the
goal under the stay program (a connected chain leaving nearer nodes empty). -/
theorem universal_sanity_fails :
    ∃ (O : Set Node) (c0 : Config (Fin 6) Unit) (frame : Fin 6 → LocalOrientation)
      (actor : ℕ → Fin 6),
      universalInput () O c0 ∧ ¬ universalGoal O frame stayProgram c0 actor := by
  refine ⟨singleNodeObject, chainConfig, fun _ => ⟨0, false⟩, fun t => ⟨t % 6, by omega⟩,
    universal_input_singleton _ chain_disjoint (fun _ => rfl) chain_connected, ?_⟩
  rintro ⟨T, hT⟩
  have hl : LegalAt singleNodeObject chainConfig.body := by
    simpa only [stay_run] using (hT T le_rfl).2.2
  have hnear : Specs.InLayer singleNodeObject 1 (-1, 0) := chain_misses_perimeter.1
  have hfar : Specs.InLayer singleNodeObject 2 (2, 0) := inLayer_singleNode.mpr dist_origin_two
  have hv : (-1, 0) ∉ singleNodeObject := by simp [singleNodeObject]
  have hp : (2, 0) ∈ occupiedNodes chainConfig.body := by rw [chain_mem]; decide
  have h := hl.2.2 (-1, 0) chain_misses_perimeter.2 hv (2, 0) hp
  exact (by decide : ¬ 2 ≤ 1) ((closerToObject_iff hfar hnear).mp h)

/-- S1 (SILBOT): a ring filling `EP` of a single object node meets the goal. -/
theorem silbot_sanity_meets :
    ∃ (O : Set Node) (c0 : Config (Fin 6) Unit) (frame : Fin 6 → LocalOrientation)
      (actor : ℕ → Fin 6),
      silbotInput () O c0 ∧ silbotGoal O frame stayProgram c0 actor := by
  have hu : ConnectedShape (occupiedNodes ringConfig.body ∪ singleNodeObject) := by
    rw [ring_occupied]
    exact ring_connected
  have hn : ∀ x, ¬ IsHoleNode (occupiedNodes ringConfig.body ∪ singleNodeObject) x := by
    rw [ring_occupied]
    exact not_isHoleNode_ring
  refine ⟨singleNodeObject, ringConfig, fun _ => ⟨0, false⟩, fun t => ⟨t % 6, by omega⟩,
    silbot_input_singleton _ ring_legal.2.1 ring_legal.1 hu hn, ?_⟩
  refine ⟨0, fun t _ => ?_⟩
  have hEP : ExternalPerimeter singleNodeObject ⊆ occupiedNodes ringConfig.body := by
    rw [perimeter_singleton, ring_occupied]
  simp only [stay_run]
  exact ⟨fun _ h => h, ⟨hu, hn⟩, hEP⟩

/-- S2 (SILBOT): a same-size contracted connected chain leaving `EP` unfilled fails. -/
theorem silbot_sanity_fails :
    ∃ (O : Set Node) (c0 : Config (Fin 6) Unit) (frame : Fin 6 → LocalOrientation)
      (actor : ℕ → Fin 6),
      silbotInput () O c0 ∧ ¬ silbotGoal O frame stayProgram c0 actor := by
  refine ⟨singleNodeObject, chainConfig, fun _ => ⟨0, false⟩, fun t => ⟨t % 6, by omega⟩,
    silbot_input_singleton _ chain_disjoint (fun _ => rfl) chain_connected chain_no_hole, ?_⟩
  rintro ⟨T, hT⟩
  have hEP : ExternalPerimeter singleNodeObject ⊆ occupiedNodes chainConfig.body := by
    simpa only [stay_run] using (hT T le_rfl).2.2
  exact chain_misses_perimeter.2 (hEP chain_misses_perimeter.1)

end MobilityMatters.Assemble.Matter.ObjectView.Coating
