module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.Common
public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.Shared.Helpers10

@[expose] public section

/-!
# The 5-ring tower start, the robot on 3 stays, EndAway: OutCtrMove

[Navarra2025Oblivious] Theorem III.3, p.5 → `fiveTower_awayStay_endAway_OutCtrMove` → PROVED (CONDITIONAL: OutCtrMove move profile, V3 stays).
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC

open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs

/--
The set of occupied nodes of the placement `c`, i.e. the image of `c` under all robot indices. Multiplicity is discarded: `x` occurs once whether one robot or several occupy it.
-/
def awayCtrSupport {k : ℕ} (c : Fin k → ZMod 5) : Finset (ZMod 5) :=
  Finset.univ.image c

/--
Membership in `awayCtrSupport c` is exactly the existence of a robot index `i` with `c i = x`.
-/
private theorem awayCtrMem {k : ℕ} {c : Fin k → ZMod 5} {x : ZMod 5} :
    x ∈ awayCtrSupport c ↔ ∃ i, c i = x := by
  simp [awayCtrSupport]

/--
The embedding sending `x` to `x - p`, re-centring the ring at `p`: after applying it, `p` itself becomes `0`.
-/
def awayCtrShift (p : ZMod 5) : ZMod 5 ↪ ZMod 5 :=
  ⟨fun x => x - p, by
    intro x y h
    change x - p = y - p at h
    linear_combination h⟩

/--
The support `awayCtrSupport c`, re-centred at `p` by `awayCtrShift p`; thus a node `x` appears at offset `x - p`.
-/
def awayCtrRelative {k : ℕ} (c : Fin k → ZMod 5) (p : ZMod 5) :
    Finset (ZMod 5) :=
  (awayCtrSupport c).map (awayCtrShift p)

/--
An offset `z` lies in the re-centred support `awayCtrRelative c p` exactly when the absolute node `p + z` lies in `awayCtrSupport c`.
-/
private theorem awayCtrMemRelative {k : ℕ} (c : Fin k → ZMod 5) (p z : ZMod 5) :
    z ∈ awayCtrRelative c p ↔ p + z ∈ awayCtrSupport c := by
  rw [awayCtrRelative, Finset.mem_map]
  constructor
  · rintro ⟨x, hx, he⟩
    change x - p = z at he
    have hz : p + z = x := by linear_combination -he
    simpa only [hz] using hx
  · intro hz
    refine ⟨p + z, hz, ?_⟩
    change p + z - p = z
    abel

/--
The indicator view of a re-centred occupied set `r` under orientation `o`: at offset `z` it is `1` when `sign o * z ∈ r` and `0` otherwise.
-/
def awayCtrView (r : Finset (ZMod 5)) (o : Bool) : ZMod 5 → ℕ :=
  fun z => if sign o * z ∈ r then 1 else 0

/--
The destination of robot `j` under orientation `o` is its current node `c j` plus `sign o` times the displacement chosen by `alg.move 5` on the re-centred view `awayCtrView (awayCtrRelative c (c j)) o`.
-/
private theorem awayCtrDest (alg : RingProgram) (c : Fin alg.robots → ZMod 5)
    (j : Fin alg.robots) (o : Bool) :
    dest .none alg c o j =
      c j + sign o * (alg.move 5 (awayCtrView (awayCtrRelative c (c j)) o)).delta := by
  have hv : view .none c (c j) o = awayCtrView (awayCtrRelative c (c j)) o := by
    rw [tower5_view_indicator c (fun x => x ∈ awayCtrSupport c) (fun _ => awayCtrMem)]
    funext z
    simp only [awayCtrView, awayCtrMemRelative]
  simp only [dest, hv]

/--
Updating robot `j` to node `d` inserts `d` into the support and removes the old node `c j` only when no other robot `i ≠ j` also occupies `c j`; if another robot shares `c j`, the old support is retained unchanged apart from the inserted `d`.
-/
private theorem awayCtrUpdate {k : ℕ} (c : Fin k → ZMod 5) (j : Fin k) (d : ZMod 5) :
    awayCtrSupport (Function.update c j d) =
      insert d (if ∃ i ≠ j, c i = c j then awayCtrSupport c
        else (awayCtrSupport c).erase (c j)) := by
  classical
  ext x
  have hrest : (∃ i ≠ j, c i = x) ↔
      x ∈ (if ∃ i ≠ j, c i = c j then awayCtrSupport c
        else (awayCtrSupport c).erase (c j)) := by
    split_ifs with ht
    · rw [awayCtrMem]
      constructor
      · rintro ⟨i, _, hi⟩
        exact ⟨i, hi⟩
      · rintro ⟨i, hi⟩
        by_cases hij : i = j
        · subst i
          obtain ⟨l, hlj, hl⟩ := ht
          exact ⟨l, hlj, hl.trans hi⟩
        · exact ⟨i, hij, hi⟩
    · rw [Finset.mem_erase, awayCtrMem]
      constructor
      · rintro ⟨i, hij, rfl⟩
        exact ⟨fun hi => ht ⟨i, hij, hi⟩, ⟨i, rfl⟩⟩
      · rintro ⟨hx, ⟨i, hi⟩⟩
        exact ⟨i, fun e => hx (hi.symm.trans (congrArg c e)), hi⟩
  rw [awayCtrMem, Finset.mem_insert, ← hrest]
  constructor
  · rintro ⟨i, hi⟩
    by_cases hij : i = j
    · subst i
      left
      simpa only [Function.update_self] using hi.symm
    · right
      exact ⟨i, hij, by simpa only [Function.update_of_ne hij] using hi⟩
  · rintro (rfl | ⟨i, hij, hi⟩)
    · exact ⟨j, Function.update_self _ _ _⟩
    · exact ⟨i, by rwa [Function.update_of_ne hij]⟩

/--
A subset `r` of `ZMod 5` containing `0` with `r.card = 3` or `r.card = 4` is one of the ten explicitly listed sets. Hypothesis `h0` fixes `0` as the reference point and `hc` restricts the cardinality.
-/
private theorem awayCtrShapes (r : Finset (ZMod 5)) (h0 : 0 ∈ r)
    (hc : r.card = 3 ∨ r.card = 4) :
    r = {0, 1, 2} ∨ r = {0, 1, 3} ∨ r = {0, 1, 4} ∨
    r = {0, 2, 3} ∨ r = {0, 2, 4} ∨ r = {0, 3, 4} ∨
    r = {0, 1, 2, 3} ∨ r = {0, 2, 3, 4} ∨ r = {0, 1, 2, 4} ∨
    r = {0, 1, 3, 4} := by
  let ring : Finset (ZMod 5) := {0, 1, 2, 3, 4}
  let shapes : Finset (Finset (ZMod 5)) :=
    {{0, 1, 2}, {0, 1, 3}, {0, 1, 4}, {0, 2, 3}, {0, 2, 4}, {0, 3, 4},
      {0, 1, 2, 3}, {0, 2, 3, 4}, {0, 1, 2, 4}, {0, 1, 3, 4}}
  have hall : ∀ x : ZMod 5, x ∈ ring := by decide
  have hcheck : ∀ s ∈ ring.powerset, 0 ∈ s →
      (s.card = 3 ∨ s.card = 4) → s ∈ shapes := by decide
  have hr := hcheck r (Finset.mem_powerset.mpr (fun x _ => hall x)) h0 hc
  simpa only [shapes, Finset.mem_insert, Finset.mem_singleton] using hr

/--
Under the prescribed move profile `h3`, `h1`, `h2`, `hE1`, `hE2`, `hIs` and `hOut` for the listed views, a re-centred set `r` with `0 ∈ r` (`h0`) of cardinality `3` or `4` (`hc`) is either the exceptional shape `{0, 1, 4}` or admits an orientation `o` whose signed displacement `d = sign o * (m (awayCtrView r o)).delta` is `0`, or moves off `r` when `r.card = 3` and stays in `r` when `r.card = 4`.
-/
private theorem awayCtrFrames (m : (ZMod 5 → ℕ) → Move)
    (h3 : m (fun z => if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0) = .stay)
    (h1 : m (fun z => if z = 0 ∨ z = 1 ∨ z = 3 then 1 else 0) = .bwd)
    (h2 : m (fun z => if z = 0 ∨ z = 2 ∨ z = 4 then 1 else 0) = .fwd)
    (hE1 : m (fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 then 1 else 0) = .fwd)
    (hE2 : m (fun z => if z = 0 ∨ z = 2 ∨ z = 3 ∨ z = 4 then 1 else 0) = .bwd)
    (hIs : m (fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 4 then 1 else 0) = .stay ∨
      m (fun z => if z = 0 ∨ z = 1 ∨ z = 3 ∨ z = 4 then 1 else 0) = .stay)
    (hOut : m (fun z => if z = 0 ∨ z = 1 ∨ z = 2 then 1 else 0) = .bwd ∧
      m (fun z => if z = 0 ∨ z = 3 ∨ z = 4 then 1 else 0) = .fwd)
    (r : Finset (ZMod 5)) (h0 : 0 ∈ r) (hc : r.card = 3 ∨ r.card = 4) :
    r = {0, 1, 4} ∨ ∃ o : Bool,
      let d : ZMod 5 := sign o * (m (awayCtrView r o)).delta
      d = 0 ∨ (r.card = 3 → d ∉ r) ∧ (r.card = 4 → d ∈ r) := by
  rcases awayCtrShapes r h0 hc with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hv : awayCtrView {0, 1, 2} true =
        (fun z => if z = 0 ∨ z = 1 ∨ z = 2 then 1 else 0) := funext (by decide)
    refine Or.inr ⟨true, ?_⟩
    simp only [hv, hOut.1]
    decide
  · have hv : awayCtrView {0, 1, 3} true =
        (fun z => if z = 0 ∨ z = 1 ∨ z = 3 then 1 else 0) := funext (by decide)
    refine Or.inr ⟨true, ?_⟩
    simp only [hv, h1]
    decide
  · exact Or.inl rfl
  · have hv : awayCtrView {0, 2, 3} true =
        (fun z => if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0) := funext (by decide)
    refine Or.inr ⟨true, ?_⟩
    simp only [hv, h3]
    decide
  · have hv : awayCtrView {0, 2, 4} true =
        (fun z => if z = 0 ∨ z = 2 ∨ z = 4 then 1 else 0) := funext (by decide)
    refine Or.inr ⟨true, ?_⟩
    simp only [hv, h2]
    decide
  · have hv : awayCtrView {0, 3, 4} true =
        (fun z => if z = 0 ∨ z = 3 ∨ z = 4 then 1 else 0) := funext (by decide)
    refine Or.inr ⟨true, ?_⟩
    simp only [hv, hOut.2]
    decide
  · have hv : awayCtrView {0, 1, 2, 3} true =
        (fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 then 1 else 0) := funext (by decide)
    refine Or.inr ⟨true, ?_⟩
    simp only [hv, hE1]
    decide
  · have hv : awayCtrView {0, 2, 3, 4} true =
        (fun z => if z = 0 ∨ z = 2 ∨ z = 3 ∨ z = 4 then 1 else 0) := funext (by decide)
    refine Or.inr ⟨true, ?_⟩
    simp only [hv, hE2]
    decide
  · rcases hIs with hI | hI
    · have hv : awayCtrView {0, 1, 2, 4} true =
          (fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 4 then 1 else 0) := funext (by decide)
      refine Or.inr ⟨true, ?_⟩
      simp only [hv, hI]
      decide
    · have hv : awayCtrView {0, 1, 2, 4} false =
          (fun z => if z = 0 ∨ z = 1 ∨ z = 3 ∨ z = 4 then 1 else 0) := funext (by decide)
      refine Or.inr ⟨false, ?_⟩
      simp only [hv, hI]
      decide
  · rcases hIs with hI | hI
    · have hv : awayCtrView {0, 1, 3, 4} false =
          (fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 4 then 1 else 0) := funext (by decide)
      refine Or.inr ⟨false, ?_⟩
      simp only [hv, hI]
      decide
    · have hv : awayCtrView {0, 1, 3, 4} true =
          (fun z => if z = 0 ∨ z = 1 ∨ z = 3 ∨ z = 4 then 1 else 0) := funext (by decide)
      refine Or.inr ⟨true, ?_⟩
      simp only [hv, hI]
      decide

/--
If the support re-centred at robot `j` is `{0, 1, 4}` (`hr`) and the move on the corresponding view is not `.stay` (`hm`), then for a prescribed offset `d` with `d = 1 ∨ d = 4` (`hd`) some orientation `o` sends robot `j` from `c j` to `c j + d`.
-/
private theorem awayCtrCenter (alg : RingProgram) (c : Fin alg.robots → ZMod 5)
    (j : Fin alg.robots) (hr : awayCtrRelative c (c j) = {0, 1, 4})
    (hm : alg.move 5 (fun z => if z = 0 ∨ z = 1 ∨ z = 4 then 1 else 0) ≠ .stay)
    (d : ZMod 5) (hd : d = 1 ∨ d = 4) :
    ∃ o : Bool, dest .none alg c o j = c j + d := by
  have hv (o : Bool) : awayCtrView {0, 1, 4} o =
      (fun z => if z = 0 ∨ z = 1 ∨ z = 4 then 1 else 0) := by
    cases o <;> exact funext (by decide)
  have hchoices (a : Move) (ha : a ≠ .stay) :
      ∀ u : ZMod 5, (u = 1 ∨ u = 4) → ∃ o : Bool, sign o * a.delta = u := by
    cases a <;> first | exact (ha rfl).elim | decide
  obtain ⟨o, ho⟩ := hchoices _ hm d hd
  exact ⟨o, by rw [awayCtrDest, hr, hv o, ho]⟩

/--
If the support re-centred at robot `j` is `{0, 1, 4}` (`hr`), deleting `c j` from the support leaves exactly the two other occupied nodes, written as `{c j - 1, (c j - 1) + 2}` (the offsets `4 = -1` and `1` from `c j`).
-/
private theorem awayCtrCenterPair {k : ℕ} (c : Fin k → ZMod 5) (j : Fin k)
    (hr : awayCtrRelative c (c j) = {0, 1, 4}) :
    (awayCtrSupport c).erase (c j) = {c j - 1, (c j - 1) + 2} := by
  ext x
  have hx := awayCtrMemRelative c (c j) (x - c j)
  have he : c j + (x - c j) = x := by abel
  rw [hr, he] at hx
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rw [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
  have hfour : (4 : ZMod 5) = -1 := by decide
  constructor
  · rintro ⟨hne, hs⟩
    rcases ((hx.mpr hs).resolve_left (sub_ne_zero.mpr hne)) with h | h
    · right
      linear_combination h
    · left
      rw [hfour] at h
      linear_combination h
  · intro h
    have hrx : x - c j = 1 ∨ x - c j = 4 := by
      rcases h with h | h
      · right
        rw [hfour]
        linear_combination h
      · left
        linear_combination h
    refine ⟨?_, hx.mp (Or.inr hrx)⟩
    intro e
    rw [e, sub_self] at hrx
    exact (by decide : ¬ ((0 : ZMod 5) = 1 ∨ (0 : ZMod 5) = 4)) hrx

def awayCtrDistView : ZMod 5 → ℕ :=
  fun z => if z = 0 ∨ z = 2 then 1 else 0

private theorem awayCtrPairFrame (alg : RingProgram) (c : Fin alg.robots → ZMod 5)
    (j : Fin alg.robots) (a : ZMod 5) (ha : awayCtrSupport c = {a, a + 2}) :
    ∃ o : Bool,
      (alg.move 5 awayCtrDistView = .stay → dest .none alg c o j = c j) ∧
      (alg.move 5 awayCtrDistView ≠ .stay → dest .none alg c o j ∉ awayCtrSupport c) := by
  let r := awayCtrRelative c (c j)
  have hj : c j ∈ awayCtrSupport c := awayCtrMem.mpr ⟨j, rfl⟩
  rw [ha, Finset.mem_insert, Finset.mem_singleton] at hj
  obtain ⟨o, hv, hr⟩ : ∃ o : Bool, awayCtrView r o = awayCtrDistView ∧
      (r = {0, 2} ∨ r = {0, 3}) := by
    rcases hj with hj | hj
    · have hr : r = {0, 2} := by
        have he : a + 2 - a = 2 := by abel
        simp only [r, awayCtrRelative, hj, ha, Finset.map_insert, Finset.map_singleton]
        change {a - a, a + 2 - a} = ({0, 2} : Finset (ZMod 5))
        rw [sub_self, he]
      refine ⟨true, ?_, Or.inl hr⟩
      rw [hr]
      exact funext (by decide)
    · have hr : r = {0, 3} := by
        have he : a - (a + 2) = 3 := by
          rw [← (by decide : (-(2 : ZMod 5)) = 3)]
          abel
        simp only [r, awayCtrRelative, hj, ha, Finset.map_insert, Finset.map_singleton]
        change {a - (a + 2), (a + 2) - (a + 2)} = ({0, 3} : Finset (ZMod 5))
        rw [he, sub_self]
        decide
      refine ⟨false, ?_, Or.inr hr⟩
      rw [hr]
      exact funext (by decide)
  have hd :
      dest .none alg c o j = c j + sign o * (alg.move 5 awayCtrDistView).delta := by
    rw [awayCtrDest]
    change c j + sign o * (alg.move 5 (awayCtrView r o)).delta = _
    rw [hv]
  refine ⟨o, ?_, ?_⟩
  · intro hs
    have hzero : (sign o * Move.stay.delta : ZMod 5) = 0 := by
      cases o <;> decide
    rw [hd, hs, hzero, add_zero]
  · intro hn
    have houtside (b : Move) (hb : b ≠ .stay) (f : Bool) :
        (sign f * b.delta : ZMod 5) ∉ ({0, 2} : Finset (ZMod 5)) ∧
        (sign f * b.delta : ZMod 5) ∉ ({0, 3} : Finset (ZMod 5)) := by
      cases b <;> first | exact (hb rfl).elim | (cases f <;> decide)
    have h := houtside _ hn o
    rw [hd, ← awayCtrMemRelative]
    change (sign o * (alg.move 5 awayCtrDistView).delta : ZMod 5) ∉ r
    rcases hr with hr | hr
    · exact hr ▸ h.1
    · exact hr ▸ h.2

def awayCtrGood (alg : RingProgram) (c : Fin alg.robots → ZMod 5)
    (j : Fin alg.robots) : Prop :=
  let s := awayCtrSupport c
  (s.card = 3 ∨ s.card = 4) ∨
    (∃ a : ZMod 5, s = {a, a + 2}) ∧
      (alg.move 5 awayCtrDistView = .stay ∨ ∃ i ≠ j, c i = c j)

private theorem awayCtrStep (alg : RingProgram)
    (h3 : alg.move 5 (fun z => if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0) = .stay)
    (h1 : alg.move 5 (fun z => if z = 0 ∨ z = 1 ∨ z = 3 then 1 else 0) = .bwd)
    (h2 : alg.move 5 (fun z => if z = 0 ∨ z = 2 ∨ z = 4 then 1 else 0) = .fwd)
    (hE1 : alg.move 5 (fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 then 1 else 0) = .fwd)
    (hE2 : alg.move 5 (fun z => if z = 0 ∨ z = 2 ∨ z = 3 ∨ z = 4 then 1 else 0) = .bwd)
    (hIs : alg.move 5 (fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 4 then 1 else 0) = .stay ∨
      alg.move 5 (fun z => if z = 0 ∨ z = 1 ∨ z = 3 ∨ z = 4 then 1 else 0) = .stay)
    (hOut : alg.move 5 (fun z => if z = 0 ∨ z = 1 ∨ z = 2 then 1 else 0) = .bwd ∧
      alg.move 5 (fun z => if z = 0 ∨ z = 3 ∨ z = 4 then 1 else 0) = .fwd)
    (hm : alg.move 5 (fun z => if z = 0 ∨ z = 1 ∨ z = 4 then 1 else 0) ≠ .stay)
    (c : Fin alg.robots → ZMod 5) (j next : Fin alg.robots) (hn : next ≠ j)
    (hc : awayCtrGood alg c j) :
    ∃ o : Bool, awayCtrGood alg (Function.update c j (dest .none alg c o j)) next := by
  classical
  let s := awayCtrSupport c
  let r := awayCtrRelative c (c j)
  have hj : c j ∈ s := awayCtrMem.mpr ⟨j, rfl⟩
  have h0 : 0 ∈ r := (awayCtrMemRelative c (c j) 0).mpr (by simpa using hj)
  have hcard : r.card = s.card := Finset.card_map _
  have herase : (s.erase (c j)).card = s.card - 1 := Finset.card_erase_of_mem hj
  rcases hc with hc | ⟨⟨a, ha⟩, hpair⟩
  · have hrCard : r.card = 3 ∨ r.card = 4 := by rwa [hcard]
    rcases awayCtrFrames (alg.move 5) h3 h1 h2 hE1 hE2 hIs hOut r h0 hrCard with
      hr | ⟨o, hf⟩
    · have hs3 : s.card = 3 := by rw [← hcard, hr]; decide
      by_cases ht : ∃ i ≠ j, c i = c j
      · obtain ⟨o, ho⟩ := awayCtrCenter alg c j hr hm 1 (Or.inl rfl)
        have hd : dest .none alg c o j ∈ s := by
          rw [ho]
          apply (awayCtrMemRelative c (c j) 1).mp
          change (1 : ZMod 5) ∈ r
          rw [hr] <;> decide
        refine ⟨o, Or.inl (Or.inl ?_)⟩
        rw [awayCtrUpdate, if_pos ht, Finset.insert_eq_of_mem hd]
        exact hs3
      · have hne : c next ≠ c j := fun h => ht ⟨next, hn, h⟩
        have hnrel : c next - c j ∈ r := by
          apply (awayCtrMemRelative c (c j) _).mpr
          have he : c j + (c next - c j) = c next := by abel
          rw [he]
          exact awayCtrMem.mpr ⟨next, rfl⟩
        rw [hr, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hnrel
        obtain ⟨o, ho⟩ := awayCtrCenter alg c j hr hm _
          (hnrel.resolve_left (sub_ne_zero.mpr hne))
        have hd : dest .none alg c o j = c next := by
          rw [ho]
          abel
        have hdmem : c next ∈ s.erase (c j) :=
          Finset.mem_erase.mpr ⟨hne, awayCtrMem.mpr ⟨next, rfl⟩⟩
        refine ⟨o, Or.inr ⟨⟨c j - 1, ?_⟩, Or.inr ⟨j, Ne.symm hn, ?_⟩⟩⟩
        · rw [awayCtrUpdate, if_neg ht, hd, Finset.insert_eq_of_mem hdmem]
          exact awayCtrCenterPair c j hr
        · rw [Function.update_self, Function.update_of_ne hn, hd]
    · let d := dest .none alg c o j
      have hd : d = c j + sign o * (alg.move 5 (awayCtrView r o)).delta :=
        awayCtrDest alg c j o
      rcases hf with hz | hf
      · have hstay : dest .none alg c o j = c j := by
          change d = c j
          rw [hd, hz, add_zero]
        refine ⟨o, ?_⟩
        rw [hstay, Function.update_eq_self]
        exact Or.inl hc
      · refine ⟨o, Or.inl ?_⟩
        change (awayCtrSupport (Function.update c j d)).card = 3 ∨
          (awayCtrSupport (Function.update c j d)).card = 4
        rcases hc with hsc | hsc
        · have hout : d ∉ s := by
            rw [hd, ← awayCtrMemRelative]
            exact hf.1 (hcard.trans hsc)
          rw [awayCtrUpdate]
          by_cases ht : ∃ i ≠ j, c i = c j
          · right
            rw [if_pos ht, Finset.card_insert_of_notMem hout]
            exact congrArg (· + 1) hsc
          · left
            rw [if_neg ht,
              Finset.card_insert_of_notMem (fun h => hout (Finset.mem_of_mem_erase h)),
              herase, hsc]
        · have hin : d ∈ s := by
            rw [hd, ← awayCtrMemRelative]
            exact hf.2 (hcard.trans hsc)
          rw [awayCtrUpdate]
          by_cases ht : ∃ i ≠ j, c i = c j
          · right
            rw [if_pos ht, Finset.insert_eq_of_mem hin]
            exact hsc
          · rw [if_neg ht]
            by_cases he : d ∈ s.erase (c j)
            · left
              rw [Finset.insert_eq_of_mem he, herase, hsc]
            · right
              rw [Finset.card_insert_of_notMem he, herase, hsc]
  · obtain ⟨o, hstay, hmove⟩ := awayCtrPairFrame alg c j a ha
    by_cases h : alg.move 5 awayCtrDistView = .stay
    · refine ⟨o, ?_⟩
      rw [hstay h, Function.update_eq_self]
      exact Or.inr ⟨⟨a, ha⟩, Or.inl h⟩
    · have ht := hpair.resolve_left h
      refine ⟨o, Or.inl (Or.inl ?_)⟩
      rw [awayCtrUpdate, if_pos ht, Finset.card_insert_of_notMem (hmove h), ha]
      have hne : a ≠ a + 2 := by
        intro he
        exact (by decide : (2 : ZMod 5) ≠ 0) (by linear_combination -he)
      rw [Finset.card_insert_of_notMem (by simpa only [Finset.mem_singleton] using hne),
        Finset.card_singleton]

theorem fiveTower_awayStay_endAway_OutCtrMove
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
    (hctrMoves : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 4 then 1 else 0) ≠ .stay) :
    ∃ e : Execution axes w alg, ¬ Gathers e.pos := by
  classical
  rcases w with ⟨n, hnge, start⟩
  change n = 5 at h5
  subst n
  let w : RingInstance := ⟨5, hnge, start⟩
  obtain ⟨hall, ⟨i0, i0', hne, hi0, _⟩, ⟨i1, hi1⟩, ⟨i3, hi3⟩⟩ := hn
  have hstart : (awayCtrSupport (start alg.robots)).card = 3 := by
    have he : awayCtrSupport (start alg.robots) = {0, 1, 3} := by
      ext z
      rw [awayCtrMem]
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
  let state (t : ℕ) := {c : Fin alg.robots → ZMod 5 // awayCtrGood alg c (j t)}
  have hstep (t : ℕ) (c : state t) :=
    awayCtrStep alg h3 h1 h2 hE1 hE2 hIs hceOut hctrMoves c.val (j t) (j (t + 1))
      (hnext t) c.property
  let orient (t : ℕ) (c : state t) := Classical.choose (hstep t c)
  let run : (t : ℕ) → state t := Nat.rec ⟨start alg.robots, Or.inl (Or.inl hstart)⟩ fun t c =>
    ⟨Function.update c.val (j t) (dest .none alg c.val (orient t c) (j t)),
      Classical.choose_spec (hstep t c)⟩
  let active (t : ℕ) : Set (Fin alg.robots) := {j t}
  let e : Execution axes w alg := {
    pos := fun t => (run t).val
    active := active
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
      refine ⟨⟨fun t => ⟨j t, rfl⟩, ?_⟩, Equiv.refl _, ?_⟩
      · intro i t
        have hle : t ≤ t * alg.robots := by
          simpa only [Nat.mul_one] using Nat.mul_le_mul_left t (Nat.succ_le_of_lt hk)
        have hzero : (t * alg.robots) % alg.robots = 0 := by
          rw [Nat.mul_mod]
          simp
        have hmod : (t * alg.robots + i.val) % alg.robots = i.val := by
          rw [Nat.add_mod, hzero, Nat.mod_eq_of_lt i.isLt, Nat.zero_add,
            Nat.mod_eq_of_lt i.isLt]
        exact ⟨t * alg.robots + i.val, by omega,
          Set.mem_singleton_iff.mpr (Fin.ext hmod.symm)⟩
      · intro t i hi
        have he : j t = i := Fin.ext hi
        simp only [active, Equiv.refl_apply, he] }
  refine ⟨e, not_gathers_of_forall fun t ht => ?_⟩
  have hsupp : awayCtrSupport (run t).val = {(run t).val i0} := by
    ext z
    rw [awayCtrMem, Finset.mem_singleton]
    exact ⟨fun ⟨i, hi⟩ => hi.symm.trans (ht i i0), fun hz => ⟨i0, hz.symm⟩⟩
  rcases (run t).property with h | ⟨⟨a, ha⟩, _⟩
  · simp [hsupp] at h
  · have hne : a ≠ a + 2 := by
      intro he
      exact (by decide : (2 : ZMod 5) ≠ 0) (by linear_combination -he)
    have hc := congrArg Finset.card (hsupp.symm.trans ha)
    simp [Finset.card_insert_of_notMem, hne] at hc

end MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC
