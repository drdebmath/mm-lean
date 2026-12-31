module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.Common
public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.Shared.Helpers10

@[expose] public section

/-!
# The 5-ring tower start, EndAway: OutCtrStay

[Navarra2025Oblivious] Theorem III.3, p.5 → `fiveTower_moveA_endAway_OutCtrStay` → PROVED (CONDITIONAL: OutCtrStay move profile).

The fixed order visits robots by index. At each activation, the frame
keeps the number of occupied nodes at three or four. The proof applies
to any team whose initial support is the separated triple.
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC

open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs

/-- The occupancy indicator of `s` in the frame with orientation `o`: at offset `z`, it is `1` when `sign o * z ∈ s` and `0` otherwise. The factor `sign o` mirrors the occupied set when `o` is `false`. -/
def outCtrStay_relativeView (s : Finset (ZMod 5)) (o : Bool) : ZMod 5 → ℕ :=
  fun z => if sign o * z ∈ s then 1 else 0

/-- Each three-node view permits staying or moving to an empty node.
Each four-node view permits a destination within the occupied nodes. -/
private theorem outCtrStay_frame (f : (ZMod 5 → ℕ) → Move)
    (h3 : f (fun z : ZMod 5 => if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0) ≠ .stay)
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
    ∃ o : Bool, let d := sign o * (f (outCtrStay_relativeView s o)).delta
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
    have hv : outCtrStay_relativeView ({0, 1, 2, 3} : Finset (ZMod 5)) true =
        (fun z : ZMod 5 => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 then 1 else 0) := by
      funext z
      fin_cases z <;> decide
    dsimp only
    rw [hv, hE1]
    decide
  · rcases hIs with h | h
    · refine ⟨true, ?_⟩
      have hv : outCtrStay_relativeView ({0, 1, 2, 4} : Finset (ZMod 5)) true =
          (fun z : ZMod 5 => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 4 then 1 else 0) := by
        funext z
        fin_cases z <;> decide
      dsimp only
      rw [hv, h]
      decide
    · refine ⟨false, ?_⟩
      have hv : outCtrStay_relativeView ({0, 1, 2, 4} : Finset (ZMod 5)) false =
          (fun z : ZMod 5 => if z = 0 ∨ z = 1 ∨ z = 3 ∨ z = 4 then 1 else 0) := by
        funext z
        fin_cases z <;> decide
      dsimp only
      rw [hv, h]
      decide
  · refine ⟨true, ?_⟩
    have hv : outCtrStay_relativeView ({0, 1, 2} : Finset (ZMod 5)) true =
        (fun z : ZMod 5 => if z = 0 ∨ z = 1 ∨ z = 2 then 1 else 0) := by
      funext z
      fin_cases z <;> decide
    dsimp only
    rw [hv, hceOut.1]
    decide
  · rcases hIs with h | h
    · refine ⟨false, ?_⟩
      have hv : outCtrStay_relativeView ({0, 1, 3, 4} : Finset (ZMod 5)) false =
          (fun z : ZMod 5 => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 4 then 1 else 0) := by
        funext z
        fin_cases z <;> decide
      dsimp only
      rw [hv, h]
      decide
    · refine ⟨true, ?_⟩
      have hv : outCtrStay_relativeView ({0, 1, 3, 4} : Finset (ZMod 5)) true =
          (fun z : ZMod 5 => if z = 0 ∨ z = 1 ∨ z = 3 ∨ z = 4 then 1 else 0) := by
        funext z
        fin_cases z <;> decide
      dsimp only
      rw [hv, h]
      decide
  · refine ⟨true, ?_⟩
    have hv : outCtrStay_relativeView ({0, 1, 3} : Finset (ZMod 5)) true =
        (fun z : ZMod 5 => if z = 0 ∨ z = 1 ∨ z = 3 then 1 else 0) := by
      funext z
      fin_cases z <;> decide
    dsimp only
    rw [hv, h1]
    decide
  · refine ⟨true, ?_⟩
    have hv : outCtrStay_relativeView ({0, 1, 4} : Finset (ZMod 5)) true =
        (fun z : ZMod 5 => if z = 0 ∨ z = 1 ∨ z = 4 then 1 else 0) := by
      funext z
      fin_cases z <;> decide
    dsimp only
    rw [hv, hctrStay]
    decide
  · refine ⟨true, ?_⟩
    have hv : outCtrStay_relativeView ({0, 2, 3, 4} : Finset (ZMod 5)) true =
        (fun z : ZMod 5 => if z = 0 ∨ z = 2 ∨ z = 3 ∨ z = 4 then 1 else 0) := by
      funext z
      fin_cases z <;> decide
    dsimp only
    rw [hv, hE2]
    decide
  · refine ⟨true, ?_⟩
    have hv : outCtrStay_relativeView ({0, 2, 3} : Finset (ZMod 5)) true =
        (fun z : ZMod 5 => if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0) := by
      funext z
      fin_cases z <;> decide
    dsimp only
    rw [hv]
    cases h : f (fun z : ZMod 5 => if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0) with
    | stay => exact (h3 h).elim
    | fwd => decide
    | bwd => decide
  · refine ⟨true, ?_⟩
    have hv : outCtrStay_relativeView ({0, 2, 4} : Finset (ZMod 5)) true =
        (fun z : ZMod 5 => if z = 0 ∨ z = 2 ∨ z = 4 then 1 else 0) := by
      funext z
      fin_cases z <;> decide
    dsimp only
    rw [hv, h2]
    decide
  · refine ⟨true, ?_⟩
    have hv : outCtrStay_relativeView ({0, 3, 4} : Finset (ZMod 5)) true =
        (fun z : ZMod 5 => if z = 0 ∨ z = 3 ∨ z = 4 then 1 else 0) := by
      funext z
      fin_cases z <;> decide
    dsimp only
    rw [hv, hceOut.2]
    decide

/-- The set of nodes occupied by configuration `c`, i.e. the image of `c` over all robot indices `Fin k`. Multiplicity is forgotten: a node occupied by several robots occurs once. -/
def outCtrStay_support {k : ℕ} (c : Fin k → ZMod 5) : Finset (ZMod 5) :=
  Finset.univ.image c

/-- Membership in `outCtrStay_support c` holds exactly when some robot index `i` has `c i = x`. -/
private theorem outCtrStay_mem_support {k : ℕ} {c : Fin k → ZMod 5} {x : ZMod 5} :
    x ∈ outCtrStay_support c ↔ ∃ i, c i = x := by
  simp [outCtrStay_support]

/-- Rebasing the support at `p` by `Equiv.subRight p` shifts membership by `p`: an offset `d` lies in the rebased support exactly when the absolute node `p + d` lies in `outCtrStay_support c`. -/
private theorem outCtrStay_mem_relative {k : ℕ} (c : Fin k → ZMod 5) (p d : ZMod 5) :
    d ∈ (outCtrStay_support c).map (Equiv.subRight p).toEmbedding ↔
      p + d ∈ outCtrStay_support c := by
  rw [Finset.mem_map]
  constructor
  · rintro ⟨x, hx, hxd⟩
    change x - p = d at hxd
    rwa [← hxd, add_sub_cancel]
  · intro hd
    exact ⟨p + d, hd, add_sub_cancel_left p d⟩

/-- With no multiplicity detection, the view `view .none c p o` of the robot at `p` under orientation `o` is the indicator `outCtrStay_relativeView` of the support rebased at `p` by `Equiv.subRight p`. -/
private theorem outCtrStay_view {k : ℕ} (c : Fin k → ZMod 5) (p : ZMod 5) (o : Bool) :
    view .none c p o = outCtrStay_relativeView
      ((outCtrStay_support c).map (Equiv.subRight p).toEmbedding) o := by
  rw [tower5_view_indicator c (fun x => x ∈ outCtrStay_support c)
    (fun _ => outCtrStay_mem_support)]
  funext z
  simp only [outCtrStay_relativeView, outCtrStay_mem_relative]

/-- Moving robot `j` of `c` to `d` preserves the three-or-four occupied-node invariant, provided `h` holds for `s = outCtrStay_support c`: from cardinality `3` the destination either stays at `c j` or leaves `s`, and from cardinality `4` the destination already lies in `s`. The conclusion is that the updated configuration's support has cardinality `3` or `4`. -/
private theorem outCtrStay_update {k : ℕ} (c : Fin k → ZMod 5) (j : Fin k) (d : ZMod 5)
    (h :
      let s := outCtrStay_support c
      (s.card = 3 ∧ (d = c j ∨ d ∉ s)) ∨ (s.card = 4 ∧ d ∈ s)) :
    let n := (outCtrStay_support (Function.update c j d)).card
    n = 3 ∨ n = 4 := by
  let s := outCtrStay_support c
  let next := outCtrStay_support (Function.update c j d)
  have hlarge : next ⊆ insert d s := by
    intro x hx
    obtain ⟨i, hi⟩ := outCtrStay_mem_support.mp hx
    by_cases hij : i = j
    · subst i
      exact Finset.mem_insert.mpr (Or.inl (by simpa only [Function.update_self] using hi.symm))
    · exact Finset.mem_insert.mpr (Or.inr (outCtrStay_mem_support.mpr
        ⟨i, by simpa only [Function.update_of_ne hij] using hi⟩))
  have hsmall : s.erase (c j) ⊆ next := by
    intro x hx
    obtain ⟨hne, hx⟩ := Finset.mem_erase.mp hx
    obtain ⟨i, hi⟩ := outCtrStay_mem_support.mp hx
    have hij : i ≠ j := fun e => hne (e ▸ hi.symm)
    exact outCtrStay_mem_support.mpr ⟨i, by simpa only [Function.update_of_ne hij] using hi⟩
  have hdnext : d ∈ next := outCtrStay_mem_support.mpr ⟨j, Function.update_self _ _ _⟩
  have hp : c j ∈ s := outCtrStay_mem_support.mpr ⟨j, rfl⟩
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

/-- Conditional impossibility for the five-tower start on the 5-ring. Under `hm`, `hs` and `ho`, the axes have no multiplicity detection, a sequential scheduler and round-robin order; `h5` says the ring has five nodes, and `hn` says every start is `0`, `1` or `3`, with at least two robots at `0` and at least one robot each at `1` and `3`, so the initial support is `{0, 1, 3}`. The hypotheses `h3`, `h1`, `h2`, `hE1`, `hE2`, `hIs`, `hceOut` and `hctrStay` fix `alg.move w.n` on the listed three- and four-node indicator views (the OutCtrStay move profile). Then there is an execution `e` of `alg` on `w` under `axes` that never gathers: at each activation a frame is chosen so the occupied-node count stays at `3` or `4`. -/
theorem fiveTower_moveA_endAway_OutCtrStay
    (axes : GatherAxes) (hm : axes.multiplicity = .none)
    (hs : axes.scheduler = .sequential) (ho : axes.order = .roundRobin)
    (alg : RingProgram) (w : RingInstance) (h5 : w.n = 5)
    (hn : (∀ j, w.start alg.robots j = 0 ∨ w.start alg.robots j = 1 ∨ w.start alg.robots j = 3) ∧
      (∃ i j, i ≠ j ∧ w.start alg.robots i = 0 ∧ w.start alg.robots j = 0) ∧ (∃ j, w.start alg.robots j = 1) ∧ (∃ j, w.start alg.robots j = 3))
    (h3 : alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0) ≠ .stay)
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
      (hc : (outCtrStay_support c).card = 3 ∨ (outCtrStay_support c).card = 4)
      (j : Fin alg.robots) :
      ∃ o : Bool, let n := (outCtrStay_support
        (Function.update c j (dest .none alg c o j))).card
        n = 3 ∨ n = 4 := by
    let s := (outCtrStay_support c).map (Equiv.subRight (c j)).toEmbedding
    have hc' : s.card = 3 ∨ s.card = 4 := by simpa only [s, Finset.card_map] using hc
    have h0 : 0 ∈ s := Finset.mem_map.mpr
      ⟨c j, outCtrStay_mem_support.mpr ⟨j, rfl⟩, sub_self (c j)⟩
    obtain ⟨o, hf⟩ := outCtrStay_frame (alg.move 5) h3 h1 h2 hE1 hE2 hIs
      hceOut hctrStay s h0 hc'
    refine ⟨o, outCtrStay_update c j _ ?_⟩
    let d : ZMod 5 := sign o * (alg.move 5 (outCtrStay_relativeView s o)).delta
    change (s.card = 3 → d = 0 ∨ d ∉ s) ∧ (s.card = 4 → d ∈ s) at hf
    have hdest : dest .none alg c o j = c j + d := by
      unfold dest
      rw [outCtrStay_view]
    have hmem : d ∈ s ↔ c j + d ∈ outCtrStay_support c :=
      outCtrStay_mem_relative c (c j) d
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
  have hstart : (outCtrStay_support (start alg.robots)).card = 3 := by
    have he : outCtrStay_support (start alg.robots) = {0, 1, 3} := by
      ext z
      rw [outCtrStay_mem_support]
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
    (outCtrStay_support c).card = 3 ∨ (outCtrStay_support c).card = 4}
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
  have hsupp : outCtrStay_support (run t).val = {(run t).val i0} := by
    ext z
    rw [outCtrStay_mem_support, Finset.mem_singleton]
    exact ⟨fun ⟨i, hi⟩ => hi.symm.trans (ht i i0), fun hz => ⟨i0, hz.symm⟩⟩
  have h := (run t).property
  simp [hsupp] at h

end MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC
