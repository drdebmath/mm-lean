module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.Common
public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.ThreeConsecutiveOutCore

@[expose] public section

/-!
# The 5-ring with one hole: forced pair views, the centre stays

Navarra2025Oblivious, Corollary III.1 (pp. 5–6). Piece of hub task #1395 (for #1374) under no
multiplicity detection and round robin.

| Source | Lean theorem | Status |
| --- | --- | --- |
| Navarra2025Oblivious, Corollary III.1 (pp. 5–6) | `fiveFour_endInThreeOutForcedStay` | PROVED (CONDITIONAL: the stated view answers) |

The adversary fixes a cyclic robot order and chooses each activation's orientation
to preserve at least three occupied nodes.
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC

open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs

def ffsBad {n k : ℕ} (c : Fin k → ZMod n) : Prop :=
  ∃ u v, ∀ j, c j = u ∨ c j = v

private theorem ffs_three {α : Type*} {x y z u v : α}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hx : x = u ∨ x = v) (hy : y = u ∨ y = v) (hz : z = u ∨ z = v) : False := by
  rcases hx with hx | hx <;> rcases hy with hy | hy <;> rcases hz with hz | hz <;>
    first
    | exact hxy (hx.trans hy.symm)
    | exact hxz (hx.trans hz.symm)
    | exact hyz (hy.trans hz.symm)

private theorem ffs_start {n k : ℕ} (hn : n = 5) (c : Fin k → ZMod n)
    (hc : ∃ y : ZMod n, (∀ j, c j ≠ y) ∧ ∀ x, x ≠ y → ∃ j, c j = x) :
    ¬ ffsBad c := by
  subst n
  obtain ⟨y, _, hy⟩ := hc
  rintro ⟨u, v, huv⟩
  have distinct (r s : ZMod 5) (h : r ≠ s) : y + r ≠ y + s :=
    fun h' => h (add_left_cancel h')
  obtain ⟨i, hi⟩ := hy (y + 1) (by simpa only [add_zero] using distinct 1 0 (by decide))
  obtain ⟨j, hj⟩ := hy (y + 2) (by simpa only [add_zero] using distinct 2 0 (by decide))
  obtain ⟨l, hl⟩ := hy (y + 3) (by simpa only [add_zero] using distinct 3 0 (by decide))
  exact ffs_three (distinct 1 2 (by decide)) (distinct 1 3 (by decide))
    (distinct 2 3 (by decide)) (by simpa only [hi] using huv i)
    (by simpa only [hj] using huv j) (by simpa only [hl] using huv l)

private theorem ffs_node_cases (z : ZMod 5) :
    z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4 := by
  have h (i : Fin 5) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by
    fin_cases i <;> decide
  exact h z

private theorem ffs_forall_nodes (P : ZMod 5 → Prop)
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) : ∀ z, P z := by
  intro z
  rcases ffs_node_cases z with rfl | rfl | rfl | rfl | rfl <;> assumption

abbrev ffsSeen (x y z : ZMod 5) : Prop :=
  z = 0 ∨ z = x ∨ z = y

private theorem ffs_offsets :
    ∀ x y d e : ZMod 5,
      (d = 0 ∨ d = 1 ∨ d = -1) → (e = 0 ∨ e = 1 ∨ e = -1) →
      x ≠ 0 → y ≠ 0 → x ≠ y →
      (d = x ∨ d = y) → (-e = x ∨ -e = y) →
      ((∀ z, ffsSeen x y z ↔ ffsSeen 1 2 z) → d = -1) →
      ((∀ z, ffsSeen x y (-z) ↔ ffsSeen 1 2 z) → e = -1) →
      ((∀ z, ffsSeen x y z ↔ (z = -1 ∨ z = 0 ∨ z = 1)) → d = 0) →
      ((∀ z, ffsSeen x y z ↔ ffsSeen 1 (-2) z) →
        (∀ z, ffsSeen x y (-z) ↔ ffsSeen (-1) 2 z) → ¬ (d = 1 ∧ e = -1)) →
      ((∀ z, ffsSeen x y (-z) ↔ ffsSeen 1 (-2) z) →
        (∀ z, ffsSeen x y z ↔ ffsSeen (-1) 2 z) → ¬ (e = 1 ∧ d = -1)) →
      False := by
  intro x y d e hd he hx hy hxy hland hland' hE hE' hS hV hV'
  -- Offsets are measured from the active robot. A two-node result requires
  -- landing on one of the two other occupied nodes in both orientations.
  rcases ffs_node_cases x with rfl | rfl | rfl | rfl | rfl <;>
    rcases ffs_node_cases y with rfl | rfl | rfl | rfl | rfl <;> try contradiction
  all_goals
    first
    -- A consecutive triple, seen from an endpoint.
    | have move : d = -1
      · apply hE
        apply ffs_forall_nodes <;> decide
      · rw [move] at hland
        exact absurd hland (by decide)
    | have move : e = -1
      · apply hE'
        apply ffs_forall_nodes <;> decide
      · rw [move] at hland'
        exact absurd hland' (by decide)
    -- The centre of a consecutive triple stays.
    | have move : d = 0
      · apply hS
        apply ffs_forall_nodes <;> decide
      · rw [move] at hland
        exact absurd hland (by decide)
    -- On the adjacent pair of a split triple, only the neighbour is reachable.
    | apply hV
      · apply ffs_forall_nodes <;> decide
      · apply ffs_forall_nodes <;> decide
      · constructor
        · rcases hd with rfl | rfl | rfl <;> first | rfl | exact absurd hland (by decide)
        · rcases he with rfl | rfl | rfl <;> first | rfl | exact absurd hland' (by decide)
    | apply hV'
      · apply ffs_forall_nodes <;> decide
      · apply ffs_forall_nodes <;> decide
      · constructor
        · rcases he with rfl | rfl | rfl <;> first | rfl | exact absurd hland' (by decide)
        · rcases hd with rfl | rfl | rfl <;> first | rfl | exact absurd hland (by decide)
    -- The isolated robot of a split triple is adjacent to neither node.
    | rcases hd with rfl | rfl | rfl <;> exact absurd hland (by decide)

private theorem ffs_delta_cases (m : Move) :
    Move.delta (n := 5) m = 0 ∨ Move.delta (n := 5) m = 1 ∨ Move.delta (n := 5) m = -1 := by
  cases m <;> simp [Move.delta]

private theorem ffs_delta_iff (m : Move) :
    (Move.delta (n := 5) m = 1 ↔ m = .fwd) ∧ (Move.delta (n := 5) m = -1 ↔ m = .bwd) := by
  have h01 : (0 : ZMod 5) ≠ 1 := by decide
  have h0n : (0 : ZMod 5) ≠ -1 := by decide
  have h1n : (1 : ZMod 5) ≠ -1 := by decide
  cases m <;> simp [Move.delta, h01, h0n, h1n, Ne.symm h1n]

private theorem ffs_step {n : ℕ} (hn : n = 5) (alg : RingProgram)
    (hE : alg.move n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 then 1 else 0) = .bwd)
    (hS : alg.move n (fun z => if z = -1 ∨ z = 0 ∨ z = 1 then 1 else 0) = .stay)
    (hV : ¬ (alg.move n (fun z => if z = 0 ∨ z = 1 ∨ z = -2 then 1 else 0) = .fwd ∧
      alg.move n (fun z => if z = 0 ∨ z = -1 ∨ z = 2 then 1 else 0) = .bwd)) :
    ∀ (c : Fin alg.robots → ZMod n) (a : Fin alg.robots), ¬ ffsBad c →
      ¬ (ffsBad (oc_new alg c true a) ∧ ffsBad (oc_new alg c false a)) := by
  subst n
  intro c a hgood hbad
  let p := c a
  obtain ⟨u, v, huv⟩ := hbad.1
  have hrest : ∀ j, j ≠ a → c j = u ∨ c j = v := by
    intro j hj
    simpa only [oc_new_other alg c true a j hj] using huv j
  have hp : ¬ (p = u ∨ p = v) := by
    intro h
    refine hgood ⟨u, v, fun j => ?_⟩
    by_cases hj : j = a
    · simpa only [hj] using h
    · exact hrest j hj
  have huv' : u ≠ v := by
    intro h
    refine hgood ⟨p, v, fun j => ?_⟩
    by_cases hj : j = a
    · exact Or.inl (congrArg c hj)
    · exact Or.inr ((hrest j hj).elim (fun e => e.trans h) id)
  have seen (s t : ZMod 5) (h : ∀ j, j ≠ a → c j = s ∨ c j = t) :
      ∃ j, j ≠ a ∧ c j = s := by
    by_contra h'
    refine hgood ⟨p, t, fun j => ?_⟩
    by_cases hj : j = a
    · exact Or.inl (congrArg c hj)
    · rcases h j hj with hs | ht
      · exact (h' ⟨j, hj, hs⟩).elim
      · exact Or.inr ht
  obtain ⟨i, hia, hi⟩ := seen u v hrest
  obtain ⟨j, hja, hj⟩ := seen v u (fun l hl => (hrest l hl).symm)
  have land (o : Bool) (hb : ffsBad (oc_new alg c o a)) :
      dest .none alg c o a = u ∨ dest .none alg c o a = v := by
    by_contra h
    obtain ⟨s, t, hst⟩ := hb
    exact ffs_three huv' (fun e => h (Or.inl e.symm)) (fun e => h (Or.inr e.symm))
      (by simpa only [oc_new_other alg c o a i hia, hi] using hst i)
      (by simpa only [oc_new_other alg c o a j hja, hj] using hst j)
      (by simpa only [oc_new_self] using hst a)
  let x := u - p
  let y := v - p
  have hpx : p + x = u := by dsimp [x]; ring
  have hpy : p + y = v := by dsimp [y]; ring
  have hx : x ≠ 0 := fun h => hp (Or.inl (by simpa only [h, add_zero] using hpx))
  have hy : y ≠ 0 := fun h => hp (Or.inr (by simpa only [h, add_zero] using hpy))
  have hxy : x ≠ y := fun h => huv' (by simpa only [h, hpy] using hpx.symm)
  have hv := oc_view_pat c p true (ffsSeen x y) (fun q => by
    have ht : (sign true : ZMod 5) = 1 := rfl
    simp only [ht, one_mul]
    constructor
    · rintro ⟨l, rfl⟩
      by_cases hl : l = a
      · exact ⟨0, Or.inl rfl, by simp [p, hl]⟩
      · rcases hrest l hl with hu | hv
        · exact ⟨x, Or.inr (Or.inl rfl), hu.trans hpx.symm⟩
        · exact ⟨y, Or.inr (Or.inr rfl), hv.trans hpy.symm⟩
    · rintro ⟨z, hz, hq⟩
      change z = 0 ∨ z = x ∨ z = y at hz
      rcases hz with hz | hz | hz
      · exact ⟨a, by simpa only [hz, add_zero] using hq.symm⟩
      · exact ⟨i, hi.trans (by simpa only [hz, hpx] using hq.symm)⟩
      · exact ⟨j, hj.trans (by simpa only [hz, hpy] using hq.symm)⟩)
  have viewTrue (P : ZMod 5 → Prop) [DecidablePred P]
      (h : ∀ z, ffsSeen x y z ↔ P z) :
      view .none c p true = (fun z => if P z then 1 else 0) := by
    rw [hv.1]
    funext z
    exact if_congr (h z) rfl rfl
  have viewFalse (P : ZMod 5 → Prop) [DecidablePred P]
      (h : ∀ z, ffsSeen x y (-z) ↔ P z) :
      view .none c p false = (fun z => if P z then 1 else 0) := by
    have hv' : view .none c p false = (fun z => if ffsSeen x y (-z) then 1 else 0) := hv.2
    rw [hv']
    funext z
    exact if_congr (h z) rfl rfl
  let d (o : Bool) := Move.delta (n := 5) (alg.move 5 (view .none c p o))
  have offset (o : Bool) (hb : ffsBad (oc_new alg c o a)) :
      sign o * d o = x ∨ sign o * d o = y := by
    have h := land o hb
    change p + sign o * d o = u ∨ p + sign o * d o = v at h
    rw [← hpx, ← hpy] at h
    exact h.elim (fun e => Or.inl (add_left_cancel e)) (fun e => Or.inr (add_left_cancel e))
  have ht : (sign true : ZMod 5) = 1 := rfl
  have hf : (sign false : ZMod 5) = -1 := rfl
  have dt : d true = x ∨ d true = y := by
    simpa only [ht, one_mul] using offset true hbad.1
  have df : -d false = x ∨ -d false = y := by
    simpa only [hf, neg_one_mul] using offset false hbad.2
  have splitForbidden (o : Bool)
      (h : view .none c p o = (fun z => if ffsSeen 1 (-2) z then 1 else 0))
      (h' : view .none c p (!o) = (fun z => if ffsSeen (-1) 2 z then 1 else 0)) :
      ¬ (d o = 1 ∧ d (!o) = -1) := by
    rintro ⟨hd, hd'⟩
    apply hV
    exact ⟨by simpa only [h] using (ffs_delta_iff _).1.mp hd,
      by simpa only [h'] using (ffs_delta_iff _).2.mp hd'⟩
  refine ffs_offsets x y (d true) (d false) (ffs_delta_cases _) (ffs_delta_cases _)
    hx hy hxy dt df ?_ ?_ ?_ ?_ ?_
  · intro h
    have hvE := viewTrue (ffsSeen 1 2) h
    simp only [d, hvE, hE, Move.delta]
  · intro h
    have hvE := viewFalse (ffsSeen 1 2) h
    simp only [d, hvE, hE, Move.delta]
  · intro h
    have hvS := viewTrue (fun z => z = -1 ∨ z = 0 ∨ z = 1) h
    simp only [d, hvS, hS, Move.delta]
  · intro h h'
    exact splitForbidden true (viewTrue (ffsSeen 1 (-2)) h) (viewFalse (ffsSeen (-1) 2) h')
  · intro h h'
    exact splitForbidden false (viewFalse (ffsSeen 1 (-2)) h) (viewTrue (ffsSeen (-1) 2) h')

/-- **Forced case, the centre stays**: `T`, `D` forced toward, `E'` not `bwd`, the centre view
`S = {-1,0,1}` answers `stay`, and the split-shape view `V = {0,1,-2}` is not forced toward its
neighbour (`V` → `fwd` and `V' = {0,-1,2}` → `bwd` do not both hold). -/
theorem fiveFour_endInThreeOutForcedStay (axes : GatherAxes) (hm : axes.multiplicity = .none)
    (hs : axes.scheduler = .sequential) (ho : axes.order = .roundRobin)
    (alg : RingProgram) (w : RingInstance)
    (h5 : w.n = 5) (hk : 5 ≤ alg.robots) (hng : ¬ Gathered (w.start alg.robots))
    (hc : ∃ y : ZMod w.n, (∀ j, w.start alg.robots j ≠ y) ∧ ∀ x, x ≠ y → ∃ j, w.start alg.robots j = x)
    (h0 : alg.move w.n (fun z => if z = -1 then 0 else 1) = .fwd)
    (h1 : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 then 1 else 0) = .bwd)
    (hE' : ¬ alg.move w.n (fun z => if z = 0 ∨ z = -1 ∨ z = -2 then 1 else 0) = .bwd)
    (hT : alg.move w.n (fun z => if z = 0 ∨ z = 1 then 1 else 0) = .fwd)
    (hT' : alg.move w.n (fun z => if z = 0 ∨ z = -1 then 1 else 0) = .bwd)
    (hD : alg.move w.n (fun z => if z = 0 ∨ z = 2 then 1 else 0) = .fwd)
    (hD' : alg.move w.n (fun z => if z = 0 ∨ z = -2 then 1 else 0) = .bwd)
    (hS : alg.move w.n (fun z => if z = -1 ∨ z = 0 ∨ z = 1 then 1 else 0) = .stay)
    (hV : ¬ (alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = -2 then 1 else 0) = .fwd ∧
      alg.move w.n (fun z => if z = 0 ∨ z = -1 ∨ z = 2 then 1 else 0) = .bwd)) :
    ∃ e : Execution axes w alg, ¬ Gathers e.pos := by
  -- Only the three-node view answers are needed to preserve the invariant.
  refine oc_exec axes hm hs ho alg w (by omega) ffsBad
    (ffs_start h5 _ hc) (ffs_step h5 alg h1 hS hV) ?_
  intro c hgood hg
  apply hgood
  let a : Fin alg.robots := ⟨0, by omega⟩
  exact ⟨c a, c a, fun j => Or.inl (hg j a)⟩

end MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC
