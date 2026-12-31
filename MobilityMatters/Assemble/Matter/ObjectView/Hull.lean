module

public import MobilityMatters.Assemble.Matter.ObjectView
public import MobilityMatters.Survey.ConvexHullAmoebots.Goal

@[expose] public section

/-!
# Convex-hull readings over the object-aware engine (task #144 split, ruling (b))

[Daymude2020Hull]: a finite nonempty simply connected object without width-1 tunnels, a
finite connected contracted team off the object with a unique leader adjacent to it, and
`|P| ≥ |H(O)|` (full-hull row only, Thm 25 p.27 / Thm 33 p.30). The goal is stable
coverage of the strong `O_Δ`-hull by contracted particles, extras allowed off the hull.

| Item | Lean name | Status |
|---|---|---|
| hull input, hull goal | `hullInput`, `hullGoal` | DEFINED |
| S1: pre-coated start meets under stay | `hull_sanity_meets` | STATED |
| S2: same-size chain missing a hull node fails | `hull_sanity_fails` | STATED |

The two sanity checks from the stub table are now PROVED. Both use six particles
and the singleton object at the origin. In S2 the chain leaves `(0, 1)` empty.
-/

namespace MobilityMatters.Assemble.Matter.ObjectView.Hull

open MobilityMatters.Matter
open MobilityMatters.Assemble.Matter.ObjectView
open MobilityMatters.Survey.ConvexHullAmoebots

/-- The full-hull input of [Daymude2020Hull]. -/
def hullInput {ι Q : Type*} [Fintype ι] (idle leader : Q) (O : Set Node) (c0 : Config ι Q) :
    Prop :=
  O.Finite ∧ O.Nonempty ∧ SimplyConnectedShape O ∧ NoNarrowTunnel O 2 ∧
    (∀ i, (c0.body i).contracted) ∧ Disjoint (occupiedNodes c0.body) O ∧
    ConnectedShape (occupiedNodes c0.body) ∧ HullInitial idle leader O c0 ∧
    (oDeltaHull O).ncard ≤ Fintype.card ι

/-- Stable coverage of `H(O)` by contracted particles. -/
def hullGoal {ι Q : Type*} [DecidableEq ι] [Fintype Q] (O : Set Node)
    (frame : ι → LocalOrientation) (P : Program Q) (c0 : Config ι Q) (actor : ℕ → ι) : Prop :=
  CoversHullContracted O (fun t => (run O frame P c0 actor t).body)

/-- The program that never acts; memory `false` is idle, `true` is the leader. -/
def stayProgram : Program Bool := ⟨fun q _ => (q, fun _ => none, .stay)⟩

def singleObject : Set Node := {(0, 0)}

private theorem singleton_no_hole (x : Node) : ¬ IsHoleNode singleObject x := by
  rintro ⟨hx, hfinite⟩
  -- Walk along a row or column that misses the origin.
  let ray (k : ℕ) : Node :=
    if x.2 = 0 then (x.1, x.2 + k) else (x.1 + k, x.2)
  have horigin : ray 0 = x := by simp [ray]
  have hfree (k : ℕ) : ray k ∉ singleObject := by
    rcases x with ⟨a, b⟩
    by_cases hb : b = 0
    · subst b
      have ha : a ≠ 0 := fun h => hx (by simp [singleObject, h])
      simp [ray, singleObject, ha]
    · simp [ray, singleObject, hb]
  have hstep (k : ℕ) : lattice.Adj (ray k) (ray (k + 1)) := by
    by_cases h : x.2 = 0
    · exact ⟨1, by simp [ray, h, dirVec, Prod.mk_add_mk]⟩
    · exact ⟨0, by simp [ray, h, dirVec, Prod.mk_add_mk, add_assoc]⟩
  have reach (k : ℕ) : (lattice.induce singleObjectᶜ).Reachable ⟨x, hx⟩ ⟨ray k, hfree k⟩ := by
    induction k with
    | zero =>
      have he : (⟨ray 0, hfree 0⟩ : ↥(singleObjectᶜ : Set Node)) = ⟨x, hx⟩ := Subtype.ext horigin
      rw [he]
    | succ k ih =>
      exact ih.trans (SimpleGraph.Adj.reachable (SimpleGraph.induce_adj.mpr (hstep k)))
  apply Set.infinite_of_injective_forall_mem (f := ray) _ _ hfinite
  · intro i j hij
    by_cases h : x.2 = 0
    · simpa [ray, h] using congrArg Prod.snd hij
    · simpa [ray, h] using congrArg Prod.fst hij
  · intro k
    exact ⟨hx, hfree k, reach k⟩

private theorem singleton_simply_connected : SimplyConnectedShape singleObject := by
  refine ⟨?_, singleton_no_hole⟩
  have : Nonempty singleObject := ⟨⟨(0, 0), rfl⟩⟩
  refine ⟨?_⟩
  rintro ⟨x, hx⟩ ⟨y, hy⟩
  change x = ((0, 0) : Node) at hx
  change y = ((0, 0) : Node) at hy
  subst x
  subst y
  exact SimpleGraph.Reachable.refl _

private theorem dirVec_ne_origin : ∀ d : ZMod 6, dirVec d ≠ ((0, 0) : Node) := by decide

private theorem singleton_hull : oDeltaHull singleObject = Set.range (dirVec : Fin 6 → Node) := by
  have hstrong : Specs.strongODeltaHull singleObject = singleObject := by
    apply le_antisymm _ (Specs.strongODeltaHull_contains _)
    rintro ⟨a, b⟩ h
    simp only [Specs.strongODeltaHull, singleObject, Set.mem_ofPred_eq, Set.mem_singleton_iff,
      exists_eq_left] at h
    exact Prod.ext (le_antisymm h.1 h.2.1) (le_antisymm h.2.2.1 h.2.2.2.1)
  ext x
  change (x ∉ Specs.strongODeltaHull singleObject ∧
    ∃ y ∈ Specs.strongODeltaHull singleObject, lattice.Adj x y) ↔ _
  rw [hstrong]
  simp only [singleObject, Set.mem_singleton_iff, exists_eq_left, Set.mem_range]
  constructor
  · rintro ⟨_, h⟩
    obtain ⟨d, hd⟩ := h.symm
    change x = 0 + dirVec d at hd
    exact ⟨d, by simpa only [zero_add] using hd.symm⟩
  · rintro ⟨d, rfl⟩
    have h : lattice.Adj (0, 0) (dirVec d) := ⟨d, (zero_add _).symm⟩
    exact ⟨dirVec_ne_origin d, h.symm⟩

private theorem singleton_hull_card :
    (oDeltaHull singleObject).ncard ≤ Fintype.card (Fin 6) := by
  have himage : Set.range (dirVec : Fin 6 → Node) = ↑(Finset.univ.image dirVec) := by
    ext x
    simp only [Set.mem_range, Finset.mem_coe, Finset.mem_image, Finset.mem_univ, true_and]
  rw [singleton_hull, himage, Set.ncard_coe_finset]
  simpa using Finset.card_image_le (s := (Finset.univ : Finset (ZMod 6))) (f := dirVec)

private theorem connected_of_consecutive (site : Fin 6 → Node)
    (hadj : ∀ i : Fin 5, lattice.Adj (site i.castSucc) (site i.succ)) :
    ConnectedShape (Set.range site) := by
  let node (i : Fin 6) : Set.range site := ⟨site i, ⟨i, rfl⟩⟩
  have reach (i : Fin 6) : (induced (Set.range site)).Reachable (node 0) (node i) := by
    refine Fin.induction ?_ ?_ i
    · exact SimpleGraph.Reachable.refl _
    · intro j hj
      exact hj.trans (SimpleGraph.Adj.reachable (SimpleGraph.induce_adj.mpr (hadj j)))
  have : Nonempty (Set.range site) := ⟨node 0⟩
  refine ⟨?_⟩
  rintro ⟨_, ⟨i, rfl⟩⟩ ⟨_, ⟨j, rfl⟩⟩
  exact (reach i).symm.trans (reach j)

def chainSite (i : Fin 6) : Node := ((i.val : ℤ) + 1, 0)

def contractedTeam (site : Fin 6 → Node) : Config (Fin 6) Bool :=
  ⟨fun i => ⟨site i, none⟩, fun i => decide (i = 0)⟩

private theorem contractedTeam_input (site : Fin 6 → Node)
    (hoff : ∀ i, site i ≠ ((0, 0) : Node)) (hleader : site 0 = ((1, 0) : Node))
    (hconnected : ConnectedShape (Set.range site)) :
    hullInput false true singleObject (contractedTeam site) := by
  have hoccupied : occupiedNodes (contractedTeam site).body = Set.range site := by
    ext x
    change (∃ i : Fin 6, x ∈ (Amp.mk (site i) none).occupied) ↔ _
    simp only [Amp.occupied, Finset.mem_singleton, Set.mem_range]
    exact exists_congr (fun _ => eq_comm)
  refine ⟨Set.finite_singleton _, Set.singleton_nonempty _, singleton_simply_connected,
    noNarrowTunnel_singleton _ _, fun _ => rfl, ?_, by rwa [hoccupied], ?_, singleton_hull_card⟩
  · rw [hoccupied]
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨i, rfl⟩ hx
    exact hoff i hx
  · refine ⟨by decide, 0, rfl, ?_, ?_⟩
    · refine ⟨site 0, by simp [contractedTeam, Amp.occupied], (0, 0), rfl, ?_⟩
      rw [hleader]
      exact ⟨3, by decide⟩
    · intro i hi
      simp [contractedTeam, hi]

private theorem stay_body {ι : Type*} [DecidableEq ι] (O : Set Node)
    (frame : ι → LocalOrientation) (c0 : Config ι Bool) (actor : ℕ → ι) (t : ℕ) :
    (run O frame stayProgram c0 actor t).body = c0.body := by
  induction t with
  | zero => rfl
  | succ t ih => exact ih

/-- S1: some admitted start (the hull of a single object node, pre-coated) meets the goal. -/
theorem hull_sanity_meets :
    ∃ (O : Set Node) (n : ℕ) (c0 : Config (Fin n) Bool) (frame : Fin n → LocalOrientation)
      (actor : ℕ → Fin n),
      hullInput false true O c0 ∧ hullGoal O frame stayProgram c0 actor := by
  refine ⟨singleObject, 6, contractedTeam dirVec, fun _ => ⟨0, false⟩, fun t => ⟨t % 6, Nat.mod_lt _ (by decide)⟩, ?_, ?_⟩
  · apply contractedTeam_input dirVec dirVec_ne_origin rfl
    apply connected_of_consecutive
    have hstep : ∀ i : Fin 5, ∃ d : ZMod 6,
        dirVec i.succ = dirVec i.castSucc + dirVec d := by decide
    exact hstep
  · refine ⟨0, fun t _ x hx => ?_⟩
    rw [singleton_hull] at hx
    obtain ⟨i, rfl⟩ := hx
    simpa only [stay_body] using
      (show ∃ j : Fin 6, ((contractedTeam dirVec).body j).head = dirVec i ∧
        ((contractedTeam dirVec).body j).tail = none from ⟨i, rfl, rfl⟩)

/-- S2: an admitted connected start of the same size, with the leader adjacent to `O` but
a hull node empty, fails the goal under the stay program. -/
theorem hull_sanity_fails :
    ∃ (O : Set Node) (n : ℕ) (c0 : Config (Fin n) Bool) (frame : Fin n → LocalOrientation)
      (actor : ℕ → Fin n),
      hullInput false true O c0 ∧ ¬ hullGoal O frame stayProgram c0 actor := by
  refine ⟨singleObject, 6, contractedTeam chainSite, fun _ => ⟨0, false⟩, fun t => ⟨t % 6, Nat.mod_lt _ (by decide)⟩, ?_, ?_⟩
  · refine contractedTeam_input chainSite ?_ rfl (connected_of_consecutive _ ?_)
    · intro i hi
      have he := congrArg Prod.fst hi
      change (i.val : ℤ) + 1 = 0 at he
      omega
    · intro i
      refine ⟨0, ?_⟩
      change chainSite i.succ = chainSite i.castSucc + (1, 0)
      simp [chainSite, Prod.mk_add_mk, add_assoc]
  · rintro ⟨T, hT⟩
    have hx : ((0, 1) : Node) ∈ oDeltaHull singleObject := by
      rw [singleton_hull]
      exact ⟨1, rfl⟩
    obtain ⟨i, hi, _⟩ := hT T le_rfl (0, 1) hx
    simp only [stay_body] at hi
    exact (by decide : (0 : ℤ) ≠ 1) (congrArg Prod.snd hi)

end MobilityMatters.Assemble.Matter.ObjectView.Hull
