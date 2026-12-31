module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.Common
public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.Shared.Helpers10

@[expose] public section

/-!
# The 5-ring tower start, EndAway: OutCtrMove

[Navarra2025Oblivious] Theorem III.3, p.5 → `fiveTower_moveA_endAway_OutCtrMove` → PROVED (CONDITIONAL: OutCtrMove move profile).

Within a fixed round-robin order, a singleton centre moves onto the next robot.
The resulting pair can stay in place or return to three occupied nodes on the next activation.
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC

open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs

/-- The set of nodes of the 5-ring occupied by at least one robot in the configuration `c`, i.e. the image of `c`. -/
def outCtrMove_support {k : ℕ} (c : Fin k → ZMod 5) : Finset (ZMod 5) :=
  Finset.univ.image c

/-- A node `x` lies in `outCtrMove_support c` exactly when some robot `i` has `c i = x`. -/
private theorem outCtrMove_mem {k : ℕ} {c : Fin k → ZMod 5} {x : ZMod 5} :
    x ∈ outCtrMove_support c ↔ ∃ i, c i = x := by
  simp [outCtrMove_support]

/-- The occupied nodes of `c` seen from node `p`: `outCtrMove_support c` shifted by `-p`, so that `p` itself becomes offset `0`. -/
def outCtrMove_relative {k : ℕ} (c : Fin k → ZMod 5) (p : ZMod 5) :
    Finset (ZMod 5) :=
  (outCtrMove_support c).map (Equiv.subRight p).toEmbedding

/-- An offset `d` belongs to `outCtrMove_relative c p` exactly when the node `p + d` is in `outCtrMove_support c`. -/
private theorem outCtrMove_mem_relative {k : ℕ} (c : Fin k → ZMod 5) (p d : ZMod 5) :
    d ∈ outCtrMove_relative c p ↔ p + d ∈ outCtrMove_support c := by
  rw [outCtrMove_relative, Finset.mem_map]
  constructor
  · rintro ⟨x, hx, hxd⟩
    change x - p = d at hxd
    rwa [← hxd, add_sub_cancel]
  · intro hd
    exact ⟨p + d, hd, add_sub_cancel_left p d⟩

/-- The view (0/1 occupancy indicator over offsets) of the relative set `s` in the orientation `o`: offset `z` is marked `1` when `sign o * z` is in `s`. -/
def outCtrMove_view (s : Finset (ZMod 5)) (o : Bool) : ZMod 5 → ℕ :=
  fun z => if sign o * z ∈ s then 1 else 0

/-- With `.none` multiplicity, the destination of robot `j` in orientation `o` is `c j` plus `sign o` times the delta of the move that `alg` makes on `outCtrMove_view (outCtrMove_relative c (c j)) o`. -/
private theorem outCtrMove_dest (alg : RingProgram) (c : Fin alg.robots → ZMod 5)
    (o : Bool) (j : Fin alg.robots) :
    dest .none alg c o j =
      c j + sign o * (alg.move 5 (outCtrMove_view (outCtrMove_relative c (c j)) o)).delta := by
  have hv : view .none c (c j) o = outCtrMove_view (outCtrMove_relative c (c j)) o := by
    rw [tower5_view_indicator c (fun x => x ∈ outCtrMove_support c) (fun _ => outCtrMove_mem)]
    funext z
    simp only [outCtrMove_view, outCtrMove_mem_relative]
  rw [dest, hv]

/-- Given the move profile of `f` (hypotheses `h3`, `h1`, `h2`, `hE1`, `hE2`, `hIs`, `hceOut`), every relative set `s` containing `0` with `s.card` 3 or 4 is either `{0, 1, 4}` (the centre case) or admits an orientation `o` such that the step `d = sign o * (f (outCtrMove_view s o)).delta` leaves `s` when `s.card = 3` and stays in `s` when `s.card = 4`. -/
private theorem outCtrMove_frames (f : (ZMod 5 → ℕ) → Move)
    (h3 : f (fun z => if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0) ≠ .stay)
    (h1 : f (fun z => if z = 0 ∨ z = 1 ∨ z = 3 then 1 else 0) = .bwd)
    (h2 : f (fun z => if z = 0 ∨ z = 2 ∨ z = 4 then 1 else 0) = .fwd)
    (hE1 : f (fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 then 1 else 0) = .fwd)
    (hE2 : f (fun z => if z = 0 ∨ z = 2 ∨ z = 3 ∨ z = 4 then 1 else 0) = .bwd)
    (hIs : f (fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 4 then 1 else 0) = .stay ∨
      f (fun z => if z = 0 ∨ z = 1 ∨ z = 3 ∨ z = 4 then 1 else 0) = .stay)
    (hceOut : (f (fun z => if z = 0 ∨ z = 1 ∨ z = 2 then 1 else 0) = .bwd ∧
      f (fun z => if z = 0 ∨ z = 3 ∨ z = 4 then 1 else 0) = .fwd))
    (s : Finset (ZMod 5)) (h0 : 0 ∈ s) (hs : s.card = 3 ∨ s.card = 4) :
    s = {0, 1, 4} ∨ ∃ o : Bool, let d := sign o * (f (outCtrMove_view s o)).delta
      (s.card = 3 → d ∉ s) ∧ (s.card = 4 → d ∈ s) := by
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
  all_goals first | exact Or.inl rfl | right
  · refine ⟨true, ?_⟩
    have hv : outCtrMove_view {0, 1, 2, 3} true =
        (fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 then 1 else 0) := by
      funext z
      fin_cases z <;> decide
    dsimp only
    rw [hv, hE1]
    decide
  · rcases hIs with h | h
    · refine ⟨true, ?_⟩
      have hv : outCtrMove_view {0, 1, 2, 4} true =
          (fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 4 then 1 else 0) := by
        funext z
        fin_cases z <;> decide
      dsimp only
      rw [hv, h]
      decide
    · refine ⟨false, ?_⟩
      have hv : outCtrMove_view {0, 1, 2, 4} false =
          (fun z => if z = 0 ∨ z = 1 ∨ z = 3 ∨ z = 4 then 1 else 0) := by
        funext z
        fin_cases z <;> decide
      dsimp only
      rw [hv, h]
      decide
  · refine ⟨true, ?_⟩
    have hv : outCtrMove_view {0, 1, 2} true =
        (fun z => if z = 0 ∨ z = 1 ∨ z = 2 then 1 else 0) := by
      funext z
      fin_cases z <;> decide
    dsimp only
    rw [hv, hceOut.1]
    decide
  · rcases hIs with h | h
    · refine ⟨false, ?_⟩
      have hv : outCtrMove_view {0, 1, 3, 4} false =
          (fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 4 then 1 else 0) := by
        funext z
        fin_cases z <;> decide
      dsimp only
      rw [hv, h]
      decide
    · refine ⟨true, ?_⟩
      have hv : outCtrMove_view {0, 1, 3, 4} true =
          (fun z => if z = 0 ∨ z = 1 ∨ z = 3 ∨ z = 4 then 1 else 0) := by
        funext z
        fin_cases z <;> decide
      dsimp only
      rw [hv, h]
      decide
  · refine ⟨true, ?_⟩
    have hv : outCtrMove_view {0, 1, 3} true =
        (fun z => if z = 0 ∨ z = 1 ∨ z = 3 then 1 else 0) := by
      funext z
      fin_cases z <;> decide
    dsimp only
    rw [hv, h1]
    decide
  · refine ⟨true, ?_⟩
    have hv : outCtrMove_view {0, 2, 3, 4} true =
        (fun z => if z = 0 ∨ z = 2 ∨ z = 3 ∨ z = 4 then 1 else 0) := by
      funext z
      fin_cases z <;> decide
    dsimp only
    rw [hv, hE2]
    decide
  · refine ⟨true, ?_⟩
    have hv : outCtrMove_view {0, 2, 3} true =
        (fun z => if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0) := by
      funext z
      fin_cases z <;> decide
    dsimp only
    rw [hv]
    cases h : f (fun z => if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0) with
    | stay => exact (h3 h).elim
    | fwd => decide
    | bwd => decide
  · refine ⟨true, ?_⟩
    have hv : outCtrMove_view {0, 2, 4} true =
        (fun z => if z = 0 ∨ z = 2 ∨ z = 4 then 1 else 0) := by
      funext z
      fin_cases z <;> decide
    dsimp only
    rw [hv, h2]
    decide
  · refine ⟨true, ?_⟩
    have hv : outCtrMove_view {0, 3, 4} true =
        (fun z => if z = 0 ∨ z = 3 ∨ z = 4 then 1 else 0) := by
      funext z
      fin_cases z <;> decide
    dsimp only
    rw [hv, hceOut.2]
    decide

/-- Moving robot `j` to `d` gives the support `insert d S`, where `S` is the old support if another robot shares the node `c j`, and otherwise the old support with `c j` erased. -/
private theorem outCtrMove_update {k : ℕ} (c : Fin k → ZMod 5) (j : Fin k) (d : ZMod 5) :
    outCtrMove_support (Function.update c j d) =
      insert d (if ∃ i ≠ j, c i = c j then outCtrMove_support c
        else (outCtrMove_support c).erase (c j)) := by
  classical
  ext x
  rw [outCtrMove_mem, Finset.mem_insert]
  by_cases ht : ∃ i ≠ j, c i = c j
  · rw [ite_eq_left ht, outCtrMove_mem]
    constructor
    · rintro ⟨i, hi⟩
      by_cases h : i = j
      · subst i
        exact Or.inl (by simpa using hi.symm)
      · exact Or.inr ⟨i, by simpa [Function.update_of_ne h] using hi⟩
    · rintro (rfl | ⟨i, hi⟩)
      · exact ⟨j, Function.update_self ..⟩
      · by_cases h : i = j
        · subst i
          obtain ⟨i, hij, he⟩ := ht
          exact ⟨i, by simpa [Function.update_of_ne hij, he] using hi⟩
        · exact ⟨i, by simpa [Function.update_of_ne h] using hi⟩
  · rw [ite_eq_right ht, Finset.mem_erase, outCtrMove_mem]
    constructor
    · rintro ⟨i, hi⟩
      by_cases h : i = j
      · subst i
        exact Or.inl (by simpa using hi.symm)
      · rw [Function.update_of_ne h] at hi
        exact Or.inr ⟨fun e => ht ⟨i, h, hi.trans e⟩, i, hi⟩
    · rintro (rfl | ⟨hx, i, hi⟩)
      · exact ⟨j, Function.update_self ..⟩
      · have h : i ≠ j := fun e => hx (e ▸ hi.symm)
        exact ⟨i, by simpa [Function.update_of_ne h] using hi⟩

/-- The view of a distance-two pair: occupied offsets `0` and `2`, all others empty. -/
def outCtrMove_distView : ZMod 5 → ℕ :=
  fun z => if z = 0 ∨ z = 2 then 1 else 0

/-- Invariant of the execution for the robot `j` about to be activated: the support has 3 or 4 nodes, or it is a distance-two pair `{a, a + 2}` and either `alg` stays on `outCtrMove_distView` or another robot shares the node of `j`. -/
def outCtrMove_good (alg : RingProgram) (c : Fin alg.robots → ZMod 5)
    (j : Fin alg.robots) : Prop :=
  let s := outCtrMove_support c
  (s.card = 3 ∨ s.card = 4) ∨
    (∃ a : ZMod 5, s = {a, a + 2}) ∧
      (alg.move 5 outCtrMove_distView = .stay ∨ ∃ i ≠ j, c i = c j)

/-- For each end of a distance-two pair, face the other end at local offset 2. -/
private theorem outCtrMove_pair_frame (alg : RingProgram) (c : Fin alg.robots → ZMod 5)
    (j : Fin alg.robots) (a : ZMod 5) (ha : outCtrMove_support c = {a, a + 2}) :
    ∃ o : Bool,
      (alg.move 5 outCtrMove_distView = .stay → dest .none alg c o j = c j) ∧
      (alg.move 5 outCtrMove_distView ≠ .stay → dest .none alg c o j ∉ outCtrMove_support c) := by
  have hmem : c j ∈ outCtrMove_support c := outCtrMove_mem.mpr ⟨j, rfl⟩
  rw [ha, Finset.mem_insert, Finset.mem_singleton] at hmem
  let r := outCtrMove_relative c (c j)
  have aligned : ∃ o : Bool, outCtrMove_view r o = outCtrMove_distView ∧
      ∀ m : Move, m ≠ .stay → sign o * m.delta ∉ r := by
    rcases hmem with hj | hj
    · have hr : r = {0, 2} := by
        simp [r, outCtrMove_relative, ha, hj]
      rw [hr]
      refine ⟨true, ?_, ?_⟩
      · funext z
        fin_cases z <;> decide
      · intro m hm
        cases m
        · exact (hm rfl).elim
        · decide
        · decide
    · have hr : r = {3, 0} := by
        simp [r, outCtrMove_relative, ha, hj, show (-(2 : ZMod 5)) = 3 by decide]
      rw [hr]
      refine ⟨false, ?_, ?_⟩
      · funext z
        fin_cases z <;> decide
      · intro m hm
        cases m
        · exact (hm rfl).elim
        · decide
        · decide
  obtain ⟨o, hv, hd⟩ := aligned
  have hdest : dest .none alg c o j = c j + sign o * (alg.move 5 outCtrMove_distView).delta := by
    rw [outCtrMove_dest, show outCtrMove_relative c (c j) = r from rfl, hv]
  refine ⟨o, ?_, ?_⟩
  · intro h
    rw [hdest, h]
    simp [Move.delta]
  · intro h hmem
    rw [hdest] at hmem
    exact hd _ h ((outCtrMove_mem_relative c (c j) _).mpr hmem)

/-- If the relative set of `c j` is `{0, 1, 4}` and `alg` moves on that view (`hm`), then for any `d` equal to `1` or `4` some orientation `o` sends robot `j` to `c j + d`. -/
private theorem outCtrMove_center_frame (alg : RingProgram) (c : Fin alg.robots → ZMod 5)
    (j : Fin alg.robots) (hr : outCtrMove_relative c (c j) = {0, 1, 4})
    (hm : alg.move 5 (fun z => if z = 0 ∨ z = 1 ∨ z = 4 then 1 else 0) ≠ .stay)
    (d : ZMod 5) (hd : d = 1 ∨ d = 4) :
    ∃ o : Bool, dest .none alg c o j = c j + d := by
  have hv (o : Bool) : outCtrMove_view {0, 1, 4} o =
      (fun z => if z = 0 ∨ z = 1 ∨ z = 4 then 1 else 0) := by
    funext z
    cases o <;> fin_cases z <;> decide
  cases h : alg.move 5 (fun z => if z = 0 ∨ z = 1 ∨ z = 4 then 1 else 0) with
  | stay => exact (hm h).elim
  | fwd =>
    rcases hd with rfl | rfl
    · exact ⟨true, by rw [outCtrMove_dest, hr, hv, h]; rfl⟩
    · exact ⟨false, by rw [outCtrMove_dest, hr, hv, h]; congr 1⟩
  | bwd =>
    rcases hd with rfl | rfl
    · exact ⟨false, by rw [outCtrMove_dest, hr, hv, h]; congr 1⟩
    · exact ⟨true, by rw [outCtrMove_dest, hr, hv, h]; congr 1⟩

/-- If the relative set of `c j` is `{0, 1, 4}`, the support without `c j` is the pair `{c j - 1, c j - 1 + 2}`, at distance two. -/
private theorem outCtrMove_center_pair {k : ℕ} (c : Fin k → ZMod 5) (j : Fin k)
    (hr : outCtrMove_relative c (c j) = {0, 1, 4}) :
    (outCtrMove_support c).erase (c j) = {c j - 1, c j - 1 + 2} := by
  ext x
  have hmem := outCtrMove_mem_relative c (c j) (x - c j)
  rw [hr, add_sub_cancel] at hmem
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rw [Finset.mem_erase, ← hmem, Finset.mem_insert, Finset.mem_singleton]
  have h4 : (4 : ZMod 5) = -1 := by decide
  rw [h4]
  constructor
  · rintro ⟨hne, h | h | h⟩
    · exact (hne (sub_eq_zero.mp h)).elim
    · right
      linear_combination h
    · left
      linear_combination h
  · rintro (h | h)
    · refine ⟨?_, Or.inr (Or.inr (by linear_combination h))⟩
      intro e
      rw [e] at h
      exact (by decide : (1 : ZMod 5) ≠ 0) (by linear_combination h)
    · refine ⟨?_, Or.inr (Or.inl (by linear_combination h))⟩
      intro e
      rw [e] at h
      exact (by decide : (1 : ZMod 5) ≠ 0) (by linear_combination -h)

private theorem outCtrMove_step (alg : RingProgram)
    (h3 : alg.move 5 (fun z => if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0) ≠ .stay)
    (h1 : alg.move 5 (fun z => if z = 0 ∨ z = 1 ∨ z = 3 then 1 else 0) = .bwd)
    (h2 : alg.move 5 (fun z => if z = 0 ∨ z = 2 ∨ z = 4 then 1 else 0) = .fwd)
    (hE1 : alg.move 5 (fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 then 1 else 0) = .fwd)
    (hE2 : alg.move 5 (fun z => if z = 0 ∨ z = 2 ∨ z = 3 ∨ z = 4 then 1 else 0) = .bwd)
    (hIs : alg.move 5 (fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 4 then 1 else 0) = .stay ∨
      alg.move 5 (fun z => if z = 0 ∨ z = 1 ∨ z = 3 ∨ z = 4 then 1 else 0) = .stay)
    (hceOut : alg.move 5 (fun z => if z = 0 ∨ z = 1 ∨ z = 2 then 1 else 0) = .bwd ∧
      alg.move 5 (fun z => if z = 0 ∨ z = 3 ∨ z = 4 then 1 else 0) = .fwd)
    (hmoves : alg.move 5 (fun z => if z = 0 ∨ z = 1 ∨ z = 4 then 1 else 0) ≠ .stay)
    (c : Fin alg.robots → ZMod 5) (j next : Fin alg.robots) (hn : next ≠ j)
    (hc : outCtrMove_good alg c j) :
    ∃ o : Bool, outCtrMove_good alg (Function.update c j (dest .none alg c o j)) next := by
  classical
  let s := outCtrMove_support c
  let r := outCtrMove_relative c (c j)
  have hj : c j ∈ s := outCtrMove_mem.mpr ⟨j, rfl⟩
  have h0 : 0 ∈ r := (outCtrMove_mem_relative c (c j) 0).mpr (by simpa using hj)
  have hrcard : r.card = s.card := Finset.card_map _
  have hecard : (s.erase (c j)).card = s.card - 1 := Finset.card_erase_of_mem hj
  have hdest (o : Bool) :
      dest .none alg c o j = c j + sign o * (alg.move 5 (outCtrMove_view r o)).delta :=
    outCtrMove_dest alg c o j
  rcases hc with hc | ⟨⟨a, ha⟩, hpair⟩
  · have hcr : r.card = 3 ∨ r.card = 4 := by rwa [hrcard]
    rcases outCtrMove_frames (alg.move 5) h3 h1 h2 hE1 hE2 hIs hceOut r h0 hcr with
      hr | ⟨o, hf⟩
    · have hcard : s.card = 3 := by rw [← hrcard, hr]; decide
      by_cases ht : ∃ i ≠ j, c i = c j
      · obtain ⟨o, ho⟩ := outCtrMove_center_frame alg c j hr hmoves 1 (Or.inl rfl)
        have h1r : 1 ∈ r := by rw [hr]; decide
        have hd : dest .none alg c o j ∈ s := by
          rw [ho]
          exact (outCtrMove_mem_relative c (c j) 1).mp h1r
        refine ⟨o, Or.inl (Or.inl ?_)⟩
        rw [outCtrMove_update, ite_eq_left ht, Finset.insert_eq_of_mem hd]
        exact hcard
      · have hne : c next ≠ c j := fun h => ht ⟨next, hn, h⟩
        have hnr : c next - c j ∈ r :=
          (outCtrMove_mem_relative c (c j) _).mpr
            (by simpa using (outCtrMove_mem.mpr ⟨next, rfl⟩ :
              c next ∈ outCtrMove_support c))
        rw [hr, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hnr
        have hd := hnr.resolve_left (sub_ne_zero.mpr hne)
        obtain ⟨o, ho⟩ := outCtrMove_center_frame alg c j hr hmoves _ hd
        have hd' : dest .none alg c o j = c next := by rw [ho, add_sub_cancel]
        have hdn : c next ∈ s.erase (c j) :=
          Finset.mem_erase.mpr ⟨hne, outCtrMove_mem.mpr ⟨next, rfl⟩⟩
        refine ⟨o, Or.inr ⟨⟨c j - 1, ?_⟩, Or.inr ⟨j, Ne.symm hn, ?_⟩⟩⟩
        · rw [outCtrMove_update, ite_eq_right ht, hd', Finset.insert_eq_of_mem hdn]
          exact outCtrMove_center_pair c j hr
        · rw [Function.update_self, Function.update_of_ne hn, hd']
    · let d := dest .none alg c o j
      refine ⟨o, Or.inl ?_⟩
      rcases hc with h3c | h4c
      · have hd : d ∉ s := by
          rw [show d = _ from hdest o]
          exact fun h => hf.1 (hrcard.trans h3c)
            ((outCtrMove_mem_relative c (c j) _).mpr h)
        rw [outCtrMove_update]
        by_cases ht : ∃ i ≠ j, c i = c j
        · right
          rw [ite_eq_left ht, Finset.card_insert_of_notMem hd]
          exact congrArg (· + 1) h3c
        · left
          rw [ite_eq_right ht, Finset.card_insert_of_notMem (fun h => hd (Finset.mem_of_mem_erase h))]
          rw [hecard, h3c]
      · have hd : d ∈ s := by
          rw [show d = _ from hdest o]
          exact (outCtrMove_mem_relative c (c j) _).mp (hf.2 (hrcard.trans h4c))
        rw [outCtrMove_update]
        by_cases ht : ∃ i ≠ j, c i = c j
        · right
          rw [ite_eq_left ht, Finset.insert_eq_of_mem hd]
          exact h4c
        · rw [ite_eq_right ht]
          by_cases hd' : d ∈ s.erase (c j)
          · left
            rw [Finset.insert_eq_of_mem hd']
            rw [hecard, h4c]
          · right
            rw [Finset.card_insert_of_notMem hd']
            rw [hecard, h4c]
  · obtain ⟨o, hstay, hmove⟩ := outCtrMove_pair_frame alg c j a ha
    by_cases hf : alg.move 5 outCtrMove_distView = .stay
    · refine ⟨o, ?_⟩
      rw [hstay hf, Function.update_eq_self]
      exact Or.inr ⟨⟨a, ha⟩, Or.inl hf⟩
    · have hd := hmove hf
      have ht := hpair.resolve_left hf
      refine ⟨o, Or.inl (Or.inl ?_)⟩
      rw [outCtrMove_update, ite_eq_left ht, Finset.card_insert_of_notMem hd, ha]
      have hne : a ≠ a + 2 := by
        intro e
        exact (by decide : (2 : ZMod 5) ≠ 0) (by linear_combination -e)
      rw [Finset.card_insert_of_notMem (by simpa using hne), Finset.card_singleton]

theorem fiveTower_moveA_endAway_OutCtrMove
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
    (hctrMoves : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 4 then 1 else 0) ≠ .stay) :
    ∃ e : Execution axes w alg, ¬ Gathers e.pos := by
  classical
  rcases w with ⟨n, hnge, start⟩
  change n = 5 at h5
  subst n
  let w : RingInstance := ⟨5, hnge, start⟩
  obtain ⟨hall, ⟨i0, i0', hne, hi0, _⟩, ⟨i1, hi1⟩, ⟨i3, hi3⟩⟩ := hn
  have hstart : (outCtrMove_support (start alg.robots)).card = 3 := by
    have he : outCtrMove_support (start alg.robots) = {0, 1, 3} := by
      ext z
      rw [outCtrMove_mem]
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
  have hk1 : 1 < alg.robots := by
    have h := i0.isLt
    have h' := i0'.isLt
    have hv : i0.val ≠ i0'.val := fun e => hne (Fin.ext e)
    omega
  let j (t : ℕ) : Fin alg.robots := ⟨t % alg.robots, Nat.mod_lt t hk⟩
  have hnext (t : ℕ) : j (t + 1) ≠ j t := by
    intro h
    have he : (t + 1) % alg.robots = t % alg.robots := congrArg Fin.val h
    rw [Nat.add_mod, Nat.mod_eq_of_lt hk1] at he
    have ht := Nat.mod_lt t hk
    by_cases hb : t % alg.robots + 1 < alg.robots
    · rw [Nat.mod_eq_of_lt hb] at he
      omega
    · have hb' : t % alg.robots + 1 = alg.robots := by omega
      rw [hb', Nat.mod_self] at he
      omega
  let state (t : ℕ) := {c : Fin alg.robots → ZMod 5 // outCtrMove_good alg c (j t)}
  have hstep (t : ℕ) (c : state t) :=
    outCtrMove_step alg h3 h1 h2 hE1 hE2 hIs hceOut hctrMoves c.val (j t) (j (t + 1))
      (hnext t) c.property
  let orient (t : ℕ) (c : state t) := Classical.choose (hstep t c)
  let run : (t : ℕ) → state t := Nat.rec ⟨start alg.robots, Or.inl (Or.inl hstart)⟩ fun t c =>
    ⟨Function.update c.val (j t) (dest .none alg c.val (orient t c) (j t)),
      Classical.choose_spec (hstep t c)⟩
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
  have hsupp : outCtrMove_support (run t).val = {(run t).val i0} := by
    ext z
    rw [outCtrMove_mem, Finset.mem_singleton]
    exact ⟨fun ⟨i, hi⟩ => hi.symm.trans (ht i i0), fun hz => ⟨i0, hz.symm⟩⟩
  rcases (run t).property with h | ⟨⟨a, ha⟩, _⟩
  · simp [hsupp] at h
  · have hne : a ≠ a + 2 := by
      intro he
      exact (by decide : (2 : ZMod 5) ≠ 0) (by linear_combination -he)
    have hc := congrArg Finset.card (hsupp.symm.trans ha)
    simp [Finset.card_insert_of_notMem, hne] at hc


end MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC
