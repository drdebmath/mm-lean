module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.Common
public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.Shared.Helpers10

@[expose] public section

/-!
# The 5-ring tower start, the robot on 3 stays, EndAway: OutCtrStay

[Navarra2025Oblivious] Theorem III.3, p.5 → `fiveTower_awayStay_endAway_OutCtrStay` → PROVED (CONDITIONAL: OutCtrStay move profile, V3 stays).

The adversary keeps the round-robin order by index and, at each activation, picks the orientation
so that the number of occupied nodes stays three or four: a three-node view stays or moves to an
empty node, a four-node view moves onto an occupied node.  So the robots are never gathered.
Adapted from the sibling `fiveTower_moveA_endAway_OutCtrStay` (V3 moves there; here V3 = {0,2,3}
stays, which keeps the support).
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC

open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs

/-- The view on the 5-ring seen with orientation `o`, as a multiplicity-free indicator function: `awsOcs_relativeView s o z` is `1` if `sign o * z ∈ s` and `0` otherwise, where `s : Finset (ZMod 5)` is the set of occupied nodes expressed relative to the observing robot (which sits at `0`). -/
def awsOcs_relativeView (s : Finset (ZMod 5)) (o : Bool) : ZMod 5 → ℕ :=
  fun z => if sign o * z ∈ s then 1 else 0

/-- Each three-node view permits staying or moving to an empty node.
Each four-node view permits a destination within the occupied nodes. -/
private theorem awsOcs_frame (f : (ZMod 5 → ℕ) → Move)
    (h3 : f (fun z : ZMod 5 => if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0) = .stay)
    (h1 : f (fun z : ZMod 5 => if z = 0 ∨ z = 1 ∨ z = 3 then 1 else 0) = .bwd)
    (h2 : f (fun z : ZMod 5 => if z = 0 ∨ z = 2 ∨ z = 4 then 1 else 0) = .fwd)
    (hE1 : f (fun z : ZMod 5 => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 then 1 else 0) = .fwd)
    (hE2 : f (fun z : ZMod 5 => if z = 0 ∨ z = 2 ∨ z = 3 ∨ z = 4 then 1 else 0) = .bwd)
    (hIs : f (fun z : ZMod 5 => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 4 then 1 else 0) = .stay ∨
      f (fun z : ZMod 5 => if z = 0 ∨ z = 1 ∨ z = 3 ∨ z = 4 then 1 else 0) = .stay)
    (hceOut : f (fun z : ZMod 5 => if z = 0 ∨ z = 1 ∨ z = 2 then 1 else 0) = .bwd ∧
      f (fun z : ZMod 5 => if z = 0 ∨ z = 3 ∨ z = 4 then 1 else 0) = .fwd)
    (hctrStay : f (fun z : ZMod 5 => if z = 0 ∨ z = 1 ∨ z = 4 then 1 else 0) = .stay)
    (s : Finset (ZMod 5)) (h0 : 0 ∈ s) (hs : s.card = 3 ∨ s.card = 4) :
    ∃ o : Bool, let d := sign o * (f (awsOcs_relativeView s o)).delta
      (s.card = 3 → d = 0 ∨ d ∉ s) ∧ (s.card = 4 → d ∈ s) := by
  have hu : (Finset.univ : Finset (ZMod 5)) = {0, 1, 2, 3, 4} := by decide
  have he : s = ({0, 1, 2, 3, 4} : Finset (ZMod 5)).filter (· ∈ s) := by
    rw [← hu]
    ext z
    simp
  have hsingle (x : ZMod 5) : insert x (∅ : Finset (ZMod 5)) = {x} := by
    ext z
    simp
  by_cases ha : (1 : ZMod 5) ∈ s <;> by_cases hb : (2 : ZMod 5) ∈ s <;>
    by_cases hc : (3 : ZMod 5) ∈ s <;> by_cases hd : (4 : ZMod 5) ∈ s
  all_goals
    simp only [Finset.filter_insert, Finset.filter_singleton, h0, ha, hb, hc, hd,
      ite_true, ite_false, hsingle] at he
    subst s
    try (exfalso; revert hs; decide)
  · refine ⟨true, ?_⟩
    have hv : awsOcs_relativeView ({0, 1, 2, 3} : Finset (ZMod 5)) true =
        (fun z : ZMod 5 => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 then 1 else 0) := by
      funext z
      fin_cases z <;> decide
    dsimp only
    rw [hv, hE1]
    decide
  · rcases hIs with h | h
    · refine ⟨true, ?_⟩
      have hv : awsOcs_relativeView ({0, 1, 2, 4} : Finset (ZMod 5)) true =
          (fun z : ZMod 5 => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 4 then 1 else 0) := by
        funext z
        fin_cases z <;> decide
      dsimp only
      rw [hv, h]
      decide
    · refine ⟨false, ?_⟩
      have hv : awsOcs_relativeView ({0, 1, 2, 4} : Finset (ZMod 5)) false =
          (fun z : ZMod 5 => if z = 0 ∨ z = 1 ∨ z = 3 ∨ z = 4 then 1 else 0) := by
        funext z
        fin_cases z <;> decide
      dsimp only
      rw [hv, h]
      decide
  · refine ⟨true, ?_⟩
    have hv : awsOcs_relativeView ({0, 1, 2} : Finset (ZMod 5)) true =
        (fun z : ZMod 5 => if z = 0 ∨ z = 1 ∨ z = 2 then 1 else 0) := by
      funext z
      fin_cases z <;> decide
    dsimp only
    rw [hv, hceOut.1]
    decide
  · rcases hIs with h | h
    · refine ⟨false, ?_⟩
      have hv : awsOcs_relativeView ({0, 1, 3, 4} : Finset (ZMod 5)) false =
          (fun z : ZMod 5 => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 4 then 1 else 0) := by
        funext z
        fin_cases z <;> decide
      dsimp only
      rw [hv, h]
      decide
    · refine ⟨true, ?_⟩
      have hv : awsOcs_relativeView ({0, 1, 3, 4} : Finset (ZMod 5)) true =
          (fun z : ZMod 5 => if z = 0 ∨ z = 1 ∨ z = 3 ∨ z = 4 then 1 else 0) := by
        funext z
        fin_cases z <;> decide
      dsimp only
      rw [hv, h]
      decide
  · refine ⟨true, ?_⟩
    have hv : awsOcs_relativeView ({0, 1, 3} : Finset (ZMod 5)) true =
        (fun z : ZMod 5 => if z = 0 ∨ z = 1 ∨ z = 3 then 1 else 0) := by
      funext z
      fin_cases z <;> decide
    dsimp only
    rw [hv, h1]
    decide
  · refine ⟨true, ?_⟩
    have hv : awsOcs_relativeView ({0, 1, 4} : Finset (ZMod 5)) true =
        (fun z : ZMod 5 => if z = 0 ∨ z = 1 ∨ z = 4 then 1 else 0) := by
      funext z
      fin_cases z <;> decide
    dsimp only
    rw [hv, hctrStay]
    decide
  · refine ⟨true, ?_⟩
    have hv : awsOcs_relativeView ({0, 2, 3, 4} : Finset (ZMod 5)) true =
        (fun z : ZMod 5 => if z = 0 ∨ z = 2 ∨ z = 3 ∨ z = 4 then 1 else 0) := by
      funext z
      fin_cases z <;> decide
    dsimp only
    rw [hv, hE2]
    decide
  · refine ⟨true, ?_⟩
    have hv : awsOcs_relativeView ({0, 2, 3} : Finset (ZMod 5)) true =
        (fun z : ZMod 5 => if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0) := by
      funext z
      fin_cases z <;> decide
    dsimp only
    rw [hv, h3]
    decide
  · refine ⟨true, ?_⟩
    have hv : awsOcs_relativeView ({0, 2, 4} : Finset (ZMod 5)) true =
        (fun z : ZMod 5 => if z = 0 ∨ z = 2 ∨ z = 4 then 1 else 0) := by
      funext z
      fin_cases z <;> decide
    dsimp only
    rw [hv, h2]
    decide
  · refine ⟨true, ?_⟩
    have hv : awsOcs_relativeView ({0, 3, 4} : Finset (ZMod 5)) true =
        (fun z : ZMod 5 => if z = 0 ∨ z = 3 ∨ z = 4 then 1 else 0) := by
      funext z
      fin_cases z <;> decide
    dsimp only
    rw [hv, hceOut.2]
    decide

/-- The support of the configuration `c : Fin k → ZMod 5`: the finite set of nodes occupied by at least one robot, namely the image of `c` over all robots. -/
def awsOcs_support {k : ℕ} (c : Fin k → ZMod 5) : Finset (ZMod 5) :=
  Finset.univ.image c

/-- A node `x` lies in `awsOcs_support c` exactly when some robot `i` has `c i = x`. -/
private theorem awsOcs_mem_support {k : ℕ} {c : Fin k → ZMod 5} {x : ZMod 5} :
    x ∈ awsOcs_support c ↔ ∃ i, c i = x := by
  simp [awsOcs_support]

/-- Shifting the support by `p` with `Equiv.subRight p` (the occupied nodes seen from `p`): `d` belongs to the shifted support exactly when the absolute node `p + d` belongs to `awsOcs_support c`. -/
private theorem awsOcs_mem_relative {k : ℕ} (c : Fin k → ZMod 5) (p d : ZMod 5) :
    d ∈ (awsOcs_support c).map (Equiv.subRight p).toEmbedding ↔
      p + d ∈ awsOcs_support c := by
  rw [Finset.mem_map]
  constructor
  · rintro ⟨x, hx, hxd⟩
    change x - p = d at hxd
    rwa [← hxd, add_sub_cancel]
  · intro hd
    exact ⟨p + d, hd, add_sub_cancel_left p d⟩

/-- The view `view .none c p o` of a robot at node `p` in configuration `c` (no multiplicity detection, orientation `o`) equals `awsOcs_relativeView` of the support of `c` shifted by `p`, with the same orientation `o`. -/
private theorem awsOcs_view {k : ℕ} (c : Fin k → ZMod 5) (p : ZMod 5) (o : Bool) :
    view .none c p o = awsOcs_relativeView
      ((awsOcs_support c).map (Equiv.subRight p).toEmbedding) o := by
  rw [tower5_view_indicator c (fun x => x ∈ awsOcs_support c) (fun _ => awsOcs_mem_support)]
  funext z
  simp only [awsOcs_relativeView, awsOcs_mem_relative]

/-- Occupancy stays at three or four nodes after one robot moves. Assume the robot `j` moves to node `d` in configuration `c` under the hypothesis `h`: either the support has three nodes and `d` is the robot's current node `c j` or an unoccupied node, or the support has four nodes and `d` is already occupied. Then `n`, the number of nodes in `awsOcs_support (Function.update c j d)`, is `3` or `4`. -/
private theorem awsOcs_update {k : ℕ} (c : Fin k → ZMod 5) (j : Fin k) (d : ZMod 5)
    (h :
      let s := awsOcs_support c
      (s.card = 3 ∧ (d = c j ∨ d ∉ s)) ∨ (s.card = 4 ∧ d ∈ s)) :
    let n := (awsOcs_support (Function.update c j d)).card
    n = 3 ∨ n = 4 := by
  let s := awsOcs_support c
  let next := awsOcs_support (Function.update c j d)
  have hlarge : next ⊆ insert d s := by
    intro x hx
    obtain ⟨i, hi⟩ := awsOcs_mem_support.mp hx
    by_cases hij : i = j
    · subst i
      exact Finset.mem_insert.mpr (Or.inl (by simpa only [Function.update_self] using hi.symm))
    · exact Finset.mem_insert.mpr (Or.inr (awsOcs_mem_support.mpr
        ⟨i, by simpa only [Function.update_of_ne hij] using hi⟩))
  have hsmall : s.erase (c j) ⊆ next := by
    intro x hx
    obtain ⟨hne, hx⟩ := Finset.mem_erase.mp hx
    obtain ⟨i, hi⟩ := awsOcs_mem_support.mp hx
    have hij : i ≠ j := fun e => hne (e ▸ hi.symm)
    exact awsOcs_mem_support.mpr ⟨i, by simpa only [Function.update_of_ne hij] using hi⟩
  have hdnext : d ∈ next := awsOcs_mem_support.mpr ⟨j, Function.update_self _ _ _⟩
  have hp : c j ∈ s := awsOcs_mem_support.mpr ⟨j, rfl⟩
  have herase := Finset.card_erase_of_mem hp
  change next.card = 3 ∨ next.card = 4
  change (s.card = 3 ∧ (d = c j ∨ d ∉ s)) ∨ (s.card = 4 ∧ d ∈ s) at h
  rcases h with ⟨hcard, rfl | hnew⟩ | ⟨hcard, hmem⟩
  · left
    simpa [next, s] using hcard
  · have hlo := Finset.card_le_card (Finset.insert_subset hdnext hsmall)
    have hhi := Finset.card_le_card hlarge
    have hnew' : d ∉ s.erase (c j) := fun he => hnew (Finset.mem_of_mem_erase he)
    rw [Finset.card_insert_of_notMem hnew', herase] at hlo
    rw [Finset.card_insert_of_notMem hnew] at hhi
    omega
  · rw [Finset.insert_eq_of_mem hmem] at hlarge
    have hlo := Finset.card_le_card hsmall
    have hhi := Finset.card_le_card hlarge
    omega

/-- [Navarra2025Oblivious] Theorem III.3, p.5. On the 5-ring (`h5 : w.n = 5`) with no multiplicity detection (`hm`), a sequential scheduler (`hs`) and round-robin order (`ho`), start from the tower configuration `hn`: robots only on nodes 0, 1, 3, with at least two robots at 0 and at least one each at 1 and 3. Suppose the move profile of `alg` is: `h3` stays on view {0,2,3}; `h1` goes `.bwd` on {0,1,3}; `h2` goes `.fwd` on {0,2,4}; `hE1` goes `.fwd` on {0,1,2,3}; `hE2` goes `.bwd` on {0,2,3,4}; `hIs` stays on {0,1,2,4} or on {0,1,3,4}; `hceOut` goes `.bwd` on {0,1,2} and `.fwd` on {0,3,4}; `hctrStay` stays on {0,1,4}. Then there is an execution `e : Execution axes w alg` whose positions never gather (`¬ Gathers e.pos`): the adversary picks the orientation at each activation so that three or four nodes remain occupied. -/
theorem fiveTower_awayStay_endAway_OutCtrStay
    (axes : GatherAxes) (hm : axes.multiplicity = .none)
    (hs : axes.scheduler = .sequential) (ho : axes.order = .roundRobin)
    (alg : RingProgram) (w : RingInstance) (h5 : w.n = 5)
    (hn : (∀ j, w.start alg.robots j = 0 ∨ w.start alg.robots j = 1 ∨ w.start alg.robots j = 3) ∧
      (∃ i j, i ≠ j ∧ w.start alg.robots i = 0 ∧ w.start alg.robots j = 0) ∧ (∃ j, w.start alg.robots j = 1) ∧ (∃ j, w.start alg.robots j = 3))
    (h3 : alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0) = .stay)
    (h1 : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 3 then 1 else 0) = .bwd) (h2 : alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 4 then 1 else 0) = .fwd)
    (hE1 : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 then 1 else 0) = .fwd) (hE2 : alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 3 ∨ z = 4 then 1 else 0) = .bwd)
    (hIs : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 4 then 1 else 0) = .stay ∨ alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 3 ∨ z = 4 then 1 else 0) = .stay)
    (hceOut : (alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 then 1 else 0) = .bwd ∧
      alg.move w.n (fun z => if z = 0 ∨ z = 3 ∨ z = 4 then 1 else 0) = .fwd))
    (hctrStay : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 4 then 1 else 0) = .stay) :
    ∃ e : Execution axes w alg, ¬ Gathers e.pos := by
  classical
  rcases w with ⟨n, hnge, start⟩
  change n = 5 at h5
  subst n
  let w : RingInstance := ⟨5, hnge, start⟩
  have hstep (c : Fin alg.robots → ZMod 5)
      (hc : (awsOcs_support c).card = 3 ∨ (awsOcs_support c).card = 4)
      (j : Fin alg.robots) :
      ∃ o : Bool, let n := (awsOcs_support
        (Function.update c j (dest .none alg c o j))).card
        n = 3 ∨ n = 4 := by
    let s := (awsOcs_support c).map (Equiv.subRight (c j)).toEmbedding
    have hc' : s.card = 3 ∨ s.card = 4 := by simpa only [s, Finset.card_map] using hc
    have h0 : 0 ∈ s := Finset.mem_map.mpr
      ⟨c j, awsOcs_mem_support.mpr ⟨j, rfl⟩, sub_self (c j)⟩
    obtain ⟨o, hf⟩ := awsOcs_frame (alg.move 5) h3 h1 h2 hE1 hE2 hIs
      hceOut hctrStay s h0 hc'
    refine ⟨o, awsOcs_update c j _ ?_⟩
    let d : ZMod 5 := sign o * (alg.move 5 (awsOcs_relativeView s o)).delta
    change (s.card = 3 → d = 0 ∨ d ∉ s) ∧ (s.card = 4 → d ∈ s) at hf
    have hdest : dest .none alg c o j = c j + d := by
      unfold dest
      rw [awsOcs_view]
    have hmem : d ∈ s ↔ c j + d ∈ awsOcs_support c :=
      awsOcs_mem_relative c (c j) d
    dsimp only
    rw [hdest]
    rcases hc with hl | hr
    · left
      refine ⟨hl, ?_⟩
      rcases hf.1 (by simpa only [s, Finset.card_map] using hl) with hz | he
      · left
        rw [hz, add_zero]
      · exact Or.inr (he ∘ hmem.mpr)
    · exact Or.inr ⟨hr, hmem.mp (hf.2 (by simpa only [s, Finset.card_map] using hr))⟩
  obtain ⟨hall, ⟨i0, _, _, hi0, _⟩, ⟨i1, hi1⟩, ⟨i3, hi3⟩⟩ := hn
  have hstart : (awsOcs_support (start alg.robots)).card = 3 := by
    have he : awsOcs_support (start alg.robots) = {0, 1, 3} := by
      ext z
      rw [awsOcs_mem_support]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨i, rfl⟩
        exact hall i
      · rintro (rfl | rfl | rfl)
        · exact ⟨i0, hi0⟩
        · exact ⟨i1, hi1⟩
        · exact ⟨i3, hi3⟩
    rw [he]
    decide
  have hk : 0 < alg.robots := Nat.zero_lt_of_lt i0.isLt
  let j (t : ℕ) : Fin alg.robots := ⟨t % alg.robots, Nat.mod_lt t hk⟩
  let state := {c : Fin alg.robots → ZMod 5 //
    (awsOcs_support c).card = 3 ∨ (awsOcs_support c).card = 4}
  let orient (t : ℕ) (c : state) := Classical.choose (hstep c.val c.property (j t))
  let run : ℕ → state := Nat.rec ⟨start alg.robots, Or.inl hstart⟩ fun t c =>
    ⟨Function.update c.val (j t) (dest .none alg c.val (orient t c) (j t)),
      Classical.choose_spec (hstep c.val c.property (j t))⟩
  let e : Execution axes w alg := {
    pos := fun t => (run t).val
    active := rrSchedule alg.robots hk
    orient := fun t _ => orient t (run t)
    start := rfl
    step_active := fun t i hi => by
      have h : i = j t := Set.mem_singleton_iff.mp hi
      subst i
      rw [hm]
      exact Function.update_self _ _ _
    step_idle := fun t i hi =>
      Function.update_of_ne (fun h : i = j t => hi (Set.mem_singleton_iff.mpr h)) _ _
    sched := by
      rw [hs, ho]
      refine ⟨⟨fun t => ⟨j t, rfl⟩, rrSchedule_fair _ hk⟩, Equiv.refl _, ?_⟩
      intro t i hi
      simp only [rrSchedule, Equiv.refl_apply]
      congr 1
      exact Fin.ext hi }
  refine ⟨e, not_gathers_of_forall fun t ht => ?_⟩
  have hsupp : awsOcs_support (run t).val = {(run t).val i0} := by
    ext z
    rw [awsOcs_mem_support, Finset.mem_singleton]
    exact ⟨fun ⟨i, hi⟩ => hi.symm.trans (ht i i0), fun hz => ⟨i0, hz.symm⟩⟩
  have h := (run t).property
  simp [hsupp] at h

end MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC
