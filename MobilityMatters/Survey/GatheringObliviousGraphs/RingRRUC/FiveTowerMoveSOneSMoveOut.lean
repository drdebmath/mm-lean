module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.Common

@[expose] public section

/-!
# The 5-ring tower start, the robot on 3 moves, a pair robot may stay: case OneSMoveOut

Piece of hub task 1402 (`RingRRUC.fiveTower_moveS`, [Navarra2025Oblivious] Theorem III.3, p.5).
Normalised start on the 5-ring: every robot on `0`, `1` or `3`, at least two robots on `0`, at
least one on `1` and on `3`; no multiplicity detection, sequential round robin (ONE cyclic order
for the whole run, chosen by the adversary; orientation free per activation).  Views (frame `z`,
node `p + sign o * z`): `V1 = {0,1,3}`, `V2 = {0,2,4}` (pair robots), `V3 = {0,2,3}` (robot on `3`).
Here `V3` moves (the adversary picks the side) and a pair robot can be made to stay (`hS`).

Case: one robot on `3`; a centre robot moves; end robots only step outward.
After the first robot on `3` moves (to `4`, say), the occupied nodes are three consecutive nodes
`4, 0, 1` (one robot on `3`: centre view `S = {-1,0,1}` on `0`, end views `E = {0,1,2}` /
`E' = {0,-1,-2}` on `4` and `1`) or four nodes with hole `2` (two or more on `3`: every robot
sees the hole behind it at distance one, `F1`, or two, `F2`, in a suitable frame).
WARNING: the sibling from-start theorems (`threeConsecutive_never`, `fiveFour_never`) cannot be
chained after a prefix, because the round-robin order is fixed from round 0: build the
adversary directly (closed-form positions plus an invariant, as in `RingRRUC/FullTower.lean`,
`RingRRUC/FiveTowerToggle.lean`), or prove a continuation lemma here.  Helpers proved in
`RingRRUC/FiveTowerMoveS.lean` (`mvs_view`, `mvs_stay_of`, `mvsSched_allows`, `mvs_oneMove`,
`mvs_to4`) show the pattern; copy what you need (do not import that file: it imports this one).
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC

open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs

/-- The configuration obtained by activating robot `a` once, in orientation `o`: robot `a` moves to `dest .none alg c o a` and every other robot stays at its position in `c`. -/
noncomputable def ftOutStep {n : ℕ} (alg : RingProgram)
    (c : Fin alg.robots → ZMod n) (a : Fin alg.robots) (o : Bool) :
    Fin alg.robots → ZMod n :=
  Function.update c a (dest .none alg c o a)

/-- The configuration `c` occupies at least three distinct nodes: there are robots `i`, `j` and `l` whose positions `c i`, `c j` and `c l` are pairwise different. -/
def ftOutThree {n k : ℕ} (c : Fin k → ZMod n) : Prop :=
  ∃ i j l, c i ≠ c j ∧ c i ≠ c l ∧ c j ≠ c l

/-- The configuration `c` occupies only the two neighbours `x - 1` and `x + 1` of some node `x`, with both neighbours occupied, and either some robot `j ≠ a` shares the position of `a` or `alg` stays on the pair view `if z = 0 ∨ z = 2 then 1 else 0`. -/
def ftOutPair {n : ℕ} (alg : RingProgram) (a : Fin alg.robots)
    (c : Fin alg.robots → ZMod n) : Prop :=
  ∃ x : ZMod n, (∀ j, c j = x - 1 ∨ c j = x + 1) ∧
    (∃ j, c j = x - 1) ∧ (∃ j, c j = x + 1) ∧
    ((∃ j, j ≠ a ∧ c j = c a) ∨
      alg.move n (fun z => if z = 0 ∨ z = 2 then 1 else 0) = .stay)

/-- If `hP` says that a node `p + sign o * z` is occupied in `c` exactly when `P z` holds, then the view of a robot at `p` in orientation `o` is the indicator function of `P`. -/
private theorem ftOutRead {n k : ℕ} (c : Fin k → ZMod n) (p : ZMod n) (o : Bool)
    (P : ZMod n → Prop) [DecidablePred P]
    (hP : ∀ z, (∃ j, c j = p + sign o * z) ↔ P z) :
    view .none c p o = fun z => if P z then 1 else 0 := by
  funext z
  simp only [view, cap]
  by_cases h : P z
  · obtain ⟨j, hj⟩ := (hP z).2 h
    have hpos : 0 < count c (p + sign o * z) :=
      Finset.card_pos.mpr ⟨j, by simp [hj]⟩
    simp only [h, ↓reduceIte]
    exact Nat.min_eq_right hpos
  · have hz : count c (p + sign o * z) = 0 := by
      simp only [count, Finset.card_eq_zero, Finset.filter_eq_empty_iff,
        Finset.mem_univ, true_implies]
      intro j hj
      exact h ((hP z).1 ⟨j, hj⟩)
    simp only [h, hz, ↓reduceIte]
    rfl

/-- Whether, seen from `p` in orientation `o`, the offset `z` points at one of the three nodes `p`, `q` or `r`, i.e. `p + sign o * z` equals `p`, `q` or `r`. -/
abbrev ftOutMarked {n : ℕ} (p q r : ZMod n) (o : Bool) (z : ZMod n) : Prop :=
  p + sign o * z = p ∨ p + sign o * z = q ∨ p + sign o * z = r

/-- For three pairwise distinct nodes `p`, `q` and `r` on the `5`-ring (`h5 : n = 5`), exactly one of four shapes occurs: `q` and `r` are the two neighbours `p - 1` and `p + 1` in either order; or some orientation `o` sees the marked nodes at offsets `0`, `1` and `2` only, with the node at offset `-1` different from both `q` and `r`; or some orientation `o` sees them at offsets `0`, `1` and `3` while `!o` sees them at offsets `0`, `2` and `4`; or neither neighbour `p + 1` nor `p - 1` equals `q` or `r`. -/
private theorem ftOutTripleGeometry (n : ℕ) (h5 : n = 5) :
    ∀ p q r : ZMod n, p ≠ q → p ≠ r → q ≠ r →
      ((q = p - 1 ∧ r = p + 1) ∨ (q = p + 1 ∧ r = p - 1)) ∨
      (∃ o : Bool, (∀ z, ftOutMarked p q r o z ↔ z = 0 ∨ z = 1 ∨ z = 2) ∧
        p + sign o * (-1) ≠ q ∧ p + sign o * (-1) ≠ r) ∨
      (∃ o : Bool, (∀ z, ftOutMarked p q r o z ↔ z = 0 ∨ z = 1 ∨ z = 3) ∧
        (∀ z, ftOutMarked p q r (!o) z ↔ z = 0 ∨ z = 2 ∨ z = 4)) ∨
      ((p + 1 ≠ q ∧ p + 1 ≠ r) ∧ (p - 1 ≠ q ∧ p - 1 ≠ r)) := by
  subst n
  decide

/-- On the `5`-ring (`h5 : n = 5`), from any node `p`, in either orientation `o`, the three marked nodes `p`, `p - 1` and `p + 1` are seen exactly at offsets `-1`, `0` and `1`. -/
private theorem ftOutCentreGeometry (n : ℕ) (h5 : n = 5) :
    ∀ (p : ZMod n) (o : Bool) (z : ZMod n),
      ftOutMarked p (p - 1) (p + 1) o z ↔ z = -1 ∨ z = 0 ∨ z = 1 := by
  subst n
  decide

/-- On the `5`-ring (`h5 : n = 5`), the two neighbours `x - 1` and `x + 1` of `x` are distinct; seen from `x - 1` in orientation `true`, or from `x + 1` in orientation `false`, the pair is seen exactly at offsets `0` and `2`; and a robot at either member `p` of the pair has both neighbours `p + 1` and `p - 1` outside the pair. -/
private theorem ftOutPairGeometry (n : ℕ) (h5 : n = 5) :
    ∀ x : ZMod n, x - 1 ≠ x + 1 ∧
      (∀ z, ((x - 1) + sign true * z = x - 1 ∨ (x - 1) + sign true * z = x + 1) ↔
        z = 0 ∨ z = 2) ∧
      (∀ z, ((x + 1) + sign false * z = x - 1 ∨ (x + 1) + sign false * z = x + 1) ↔
        z = 0 ∨ z = 2) ∧
      (∀ p : ZMod n, p = x - 1 ∨ p = x + 1 →
        (p + 1 ≠ x - 1 ∧ p + 1 ≠ x + 1) ∧ (p - 1 ≠ x - 1 ∧ p - 1 ≠ x + 1)) := by
  subst n
  decide

/-- On the `5`-ring (`h5 : n = 5`), the initial nodes `0`, `1` and `3` are pairwise distinct. -/
private theorem ftOutInitialGeometry (n : ℕ) (h5 : n = 5) :
    (0 : ZMod n) ≠ 1 ∧ (0 : ZMod n) ≠ 3 ∧ (1 : ZMod n) ≠ 3 := by
  subst n
  decide

/-- Activating robot `a` in orientation `o` either leaves it in place because `alg.move` on its view is `.stay`, or moves it one step to `c a + 1`, or one step to `c a - 1`. -/
private theorem ftOutLanding {n : ℕ} (alg : RingProgram)
    (c : Fin alg.robots → ZMod n) (a : Fin alg.robots) (o : Bool) :
    (dest .none alg c o a = c a ∧ alg.move n (view .none c (c a) o) = .stay) ∨
      dest .none alg c o a = c a + 1 ∨ dest .none alg c o a = c a - 1 := by
  cases h : alg.move n (view .none c (c a) o) <;> cases o <;>
    norm_num [dest, h, Move.delta, sign, sub_eq_add_neg]

/-- If `alg.move` on the view of robot `a` in orientation `o` is `.stay` (hypothesis `h`), then activating `a` in orientation `o` leaves the whole configuration `c` unchanged. -/
private theorem ftOutStay {n : ℕ} (alg : RingProgram)
    (c : Fin alg.robots → ZMod n) (a : Fin alg.robots) (o : Bool)
    (h : alg.move n (view .none c (c a) o) = .stay) : ftOutStep alg c a o = c := by
  have hd : dest .none alg c o a = c a := by simp [dest, h, Move.delta]
  funext j
  by_cases hj : j = a <;> simp [ftOutStep, hd, hj]

/-- Suppose every orientation `o` gives robot `a` the centre view `if z = -1 ∨ z = 0 ∨ z = 1 then 1 else 0` (hypothesis `hv`) and `alg` does not stay on that view (hypothesis `hm`). Then for a target `x` equal to one of the neighbours `c a - 1` or `c a + 1` (hypothesis `hx`), some orientation `o` makes `dest .none alg c o a = x`. -/
private theorem ftOutChooseCentre {n : ℕ} (alg : RingProgram)
    (c : Fin alg.robots → ZMod n) (a : Fin alg.robots)
    (hv : ∀ o, view .none c (c a) o = fun z => if z = -1 ∨ z = 0 ∨ z = 1 then 1 else 0)
    (hm : alg.move n (fun z => if z = -1 ∨ z = 0 ∨ z = 1 then 1 else 0) ≠ .stay)
    {x : ZMod n} (hx : x = c a - 1 ∨ x = c a + 1) :
    ∃ o, dest .none alg c o a = x := by
  cases h : alg.move n (fun z => if z = -1 ∨ z = 0 ∨ z = 1 then 1 else 0) with
  | stay => exact (hm h).elim
  | fwd =>
    rcases hx with rfl | rfl
    · exact ⟨false, by norm_num [dest, hv, h, Move.delta, sign, sub_eq_add_neg]⟩
    · exact ⟨true, by norm_num [dest, hv, h, Move.delta, sign]⟩
  | bwd =>
    rcases hx with rfl | rfl
    · exact ⟨true, by norm_num [dest, hv, h, Move.delta, sign, sub_eq_add_neg]⟩
    · exact ⟨false, by norm_num [dest, hv, h, Move.delta, sign]⟩

private theorem ftOutOtherTwo {n k : ℕ} {c : Fin k → ZMod n} (a : Fin k)
    (h : ftOutThree c) : ∃ i j, c i ≠ c a ∧ c j ≠ c a ∧ c i ≠ c j := by
  obtain ⟨i, j, l, hij, hil, hjl⟩ := h
  by_cases hi : c i = c a
  · exact ⟨j, l, by simpa only [hi] using hij.symm,
      by simpa only [hi] using hil.symm, hjl⟩
  by_cases hj : c j = c a
  · exact ⟨i, l, hi, by simpa only [hj] using hjl.symm, hil⟩
  · exact ⟨i, j, hi, hj, hij⟩

private theorem ftOutThreeStep {n : ℕ} (alg : RingProgram) (h5 : n = 5)
    (hS : alg.move n (fun z => if z = 0 ∨ z = 1 ∨ z = 3 then 1 else 0) = .stay ∨
      alg.move n (fun z => if z = 0 ∨ z = 2 ∨ z = 4 then 1 else 0) = .stay)
    (hSm : alg.move n (fun z => if z = -1 ∨ z = 0 ∨ z = 1 then 1 else 0) ≠ .stay)
    (hEo : alg.move n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 then 1 else 0) = .bwd)
    {c : Fin alg.robots → ZMod n} {a b : Fin alg.robots} (hba : b ≠ a)
    (hthree : ftOutThree c) :
    ∃ o, ftOutThree (ftOutStep alg c a o) ∨ ftOutPair alg b (ftOutStep alg c a o) := by
  classical
  obtain ⟨i, j, hip, hjp, hij⟩ := ftOutOtherTwo a hthree
  have hi : i ≠ a := fun h => hip (congrArg c h)
  have hj : j ≠ a := fun h => hjp (congrArg c h)
  have hkeep (o : Bool) (x : ZMod n) (hx : x ≠ c i) (hy : x ≠ c j)
      (l : Fin alg.robots) (hl : ftOutStep alg c a o l = x) :
      ftOutThree (ftOutStep alg c a o) := by
    refine ⟨l, i, j, ?_, ?_, ?_⟩
    · rw [hl]
      simpa only [ftOutStep, Function.update_of_ne hi] using hx
    · rw [hl]
      simpa only [ftOutStep, Function.update_of_ne hj] using hy
    · simpa only [ftOutStep, Function.update_of_ne hi, Function.update_of_ne hj] using hij
  by_cases hcompany : ∃ l, l ≠ a ∧ c l = c a
  · obtain ⟨l, hla, hl⟩ := hcompany
    exact ⟨true, Or.inl (hkeep true (c a) hip.symm hjp.symm l
      (by simpa only [ftOutStep, Function.update_of_ne hla] using hl))⟩
  by_cases hfour : ∃ l, c l ≠ c a ∧ c l ≠ c i ∧ c l ≠ c j
  · obtain ⟨l, hlp, hli, hlj⟩ := hfour
    have hla : l ≠ a := fun h => hlp (congrArg c h)
    exact ⟨true, Or.inl (hkeep true (c l) hli hlj l
      (by simp only [ftOutStep, Function.update_of_ne hla]))⟩
  have hocc (x : ZMod n) : (∃ l, c l = x) ↔ x = c a ∨ x = c i ∨ x = c j := by
    constructor
    · rintro ⟨l, rfl⟩
      by_cases h₀ : c l = c a
      · exact Or.inl h₀
      by_cases h₁ : c l = c i
      · exact Or.inr (Or.inl h₁)
      by_cases h₂ : c l = c j
      · exact Or.inr (Or.inr h₂)
      exact (hfour ⟨l, h₀, h₁, h₂⟩).elim
    · rintro (h | h | h)
      · exact ⟨a, h.symm⟩
      · exact ⟨i, h.symm⟩
      · exact ⟨j, h.symm⟩
  rcases ftOutTripleGeometry n h5 (c a) (c i) (c j) hip.symm hjp.symm hij with
    hc | ⟨o, hf, hqi, hqj⟩ | ⟨o, hf, hg⟩ | ⟨hp, hm⟩
  · have hends (x : ZMod n) :
        (∃ l, c l = x) ↔ x = c a ∨ x = c a - 1 ∨ x = c a + 1 := by
      rcases hc with ⟨hli, hlj⟩ | ⟨hli, hlj⟩
      · simpa only [hli, hlj] using hocc x
      · have h := hocc x
        rw [hli, hlj] at h
        exact h.trans (or_congr Iff.rfl or_comm)
    have hside (l : Fin alg.robots) (hla : l ≠ a) : c l = c a - 1 ∨ c l = c a + 1 :=
      ((hends (c l)).1 ⟨l, rfl⟩).resolve_left (fun h => hcompany ⟨l, hla, h⟩)
    have hv (o : Bool) :
        view .none c (c a) o = fun z => if z = -1 ∨ z = 0 ∨ z = 1 then 1 else 0 :=
      ftOutRead c (c a) o (fun z => z = -1 ∨ z = 0 ∨ z = 1)
        (fun z => (hends _).trans (ftOutCentreGeometry n h5 (c a) o z))
    -- The centre joins the robot whose turn comes next.
    obtain ⟨o, ho⟩ := ftOutChooseCentre alg c a hv hSm (hside b hba)
    have ha' : ftOutStep alg c a o a = c b := by
      simpa only [ftOutStep, Function.update_self] using ho
    have hb' : ftOutStep alg c a o b = c b := by
      simp only [ftOutStep, Function.update_of_ne hba]
    have hi' : ftOutStep alg c a o i = c i := by
      simp only [ftOutStep, Function.update_of_ne hi]
    have hj' : ftOutStep alg c a o j = c j := by
      simp only [ftOutStep, Function.update_of_ne hj]
    have hboth : (∃ l, ftOutStep alg c a o l = c a - 1) ∧
        (∃ l, ftOutStep alg c a o l = c a + 1) := by
      rcases hc with ⟨hli, hlj⟩ | ⟨hli, hlj⟩
      · exact ⟨⟨i, hi'.trans hli⟩, ⟨j, hj'.trans hlj⟩⟩
      · exact ⟨⟨j, hj'.trans hlj⟩, ⟨i, hi'.trans hli⟩⟩
    refine ⟨o, Or.inr ⟨c a, ?_, hboth.1, hboth.2, Or.inl ⟨a, hba.symm, ha'.trans hb'.symm⟩⟩⟩
    intro l
    by_cases hl : l = a
    · subst l
      rw [ha']
      exact hside b hba
    · simpa only [ftOutStep, Function.update_of_ne hl] using hside l hl
  · have hv := ftOutRead c (c a) o (fun z => z = 0 ∨ z = 1 ∨ z = 2)
        (fun z => (hocc _).trans (hf z))
    have hd : dest .none alg c o a = c a + sign o * (-1) := by
      cases o <;> norm_num [dest, hv, hEo, Move.delta, sign]
    exact ⟨o, Or.inl (hkeep o _ hqi hqj a
      (by simpa only [ftOutStep, Function.update_self] using hd))⟩
  · have hstay : ∃ v, alg.move n (view .none c (c a) v) = .stay := by
      rcases hS with hs | hs
      · have hv := ftOutRead c (c a) o (fun z => z = 0 ∨ z = 1 ∨ z = 3)
            (fun z => (hocc _).trans (hf z))
        exact ⟨o, hv ▸ hs⟩
      · have hv := ftOutRead c (c a) (!o) (fun z => z = 0 ∨ z = 2 ∨ z = 4)
            (fun z => (hocc _).trans (hg z))
        exact ⟨!o, hv ▸ hs⟩
    obtain ⟨v, hv⟩ := hstay
    refine ⟨v, Or.inl ?_⟩
    rwa [ftOutStay alg c a v hv]
  · have hd : dest .none alg c true a ≠ c i ∧ dest .none alg c true a ≠ c j := by
      rcases ftOutLanding alg c a true with ⟨hd, _⟩ | hd | hd
      · rw [hd]
        exact ⟨hip.symm, hjp.symm⟩
      · rw [hd]
        exact hp
      · rw [hd]
        exact hm
    exact ⟨true, Or.inl (hkeep true _ hd.1 hd.2 a
      (by simp only [ftOutStep, Function.update_self]))⟩

private theorem ftOutPairStep {n : ℕ} (alg : RingProgram) (h5 : n = 5)
    {c : Fin alg.robots → ZMod n} {a : Fin alg.robots} (b : Fin alg.robots)
    (hpair : ftOutPair alg a c) :
    ∃ o, ftOutThree (ftOutStep alg c a o) ∨ ftOutPair alg b (ftOutStep alg c a o) := by
  classical
  obtain ⟨x, hside, hleft, hright, ht⟩ := hpair
  obtain ⟨_, hvl, hvr, hstep⟩ := ftOutPairGeometry n h5 x
  have hocc (y : ZMod n) : (∃ j, c j = y) ↔ y = x - 1 ∨ y = x + 1 := by
    constructor
    · rintro ⟨j, rfl⟩
      exact hside j
    · rintro (rfl | rfl)
      · exact hleft
      · exact hright
  have hview : ∃ o, view .none c (c a) o = fun z => if z = 0 ∨ z = 2 then 1 else 0 := by
    rcases hside a with hl | hr
    · refine ⟨true, ftOutRead c (c a) true (fun z => z = 0 ∨ z = 2) ?_⟩
      intro z
      rw [hl]
      exact (hocc _).trans (hvl z)
    · refine ⟨false, ftOutRead c (c a) false (fun z => z = 0 ∨ z = 2) ?_⟩
      intro z
      rw [hr]
      exact (hocc _).trans (hvr z)
  obtain ⟨o, hv⟩ := hview
  by_cases hm : alg.move n (fun z => if z = 0 ∨ z = 2 then 1 else 0) = .stay
  · refine ⟨o, Or.inr ?_⟩
    rw [ftOutStay alg c a o (hv ▸ hm)]
    exact ⟨x, hside, hleft, hright, Or.inr hm⟩
  · obtain ⟨l, hla, hl⟩ := ht.resolve_right hm
    have hsurvive (y : ZMod n) (hy : ∃ j, c j = y) :
        ∃ j, j ≠ a ∧ c j = y := by
      obtain ⟨j, hj⟩ := hy
      by_cases hja : j = a
      · subst j
        exact ⟨l, hla, hl.trans hj⟩
      · exact ⟨j, hja, hj⟩
    obtain ⟨i, hia, hi⟩ := hsurvive (x - 1) hleft
    obtain ⟨j, hja, hj⟩ := hsurvive (x + 1) hright
    have hd : dest .none alg c o a ≠ x - 1 ∧ dest .none alg c o a ≠ x + 1 := by
      rcases ftOutLanding alg c a o with ⟨_, hs⟩ | hf | hb
      · exact (hm (by simpa only [hv] using hs)).elim
      · rw [hf]
        exact (hstep (c a) (hside a)).1
      · rw [hb]
        exact (hstep (c a) (hside a)).2
    refine ⟨o, Or.inl ⟨a, i, j, ?_, ?_, ?_⟩⟩
    · simpa only [ftOutStep, Function.update_self, Function.update_of_ne hia, hi] using hd.1
    · simpa only [ftOutStep, Function.update_self, Function.update_of_ne hja, hj] using hd.2
    · simp only [ftOutStep, Function.update_of_ne hia, Function.update_of_ne hja, hi, hj]
      exact (ftOutPairGeometry n h5 x).1

def ftOutWho (k : ℕ) (hk : 0 < k) (t : ℕ) : Fin k :=
  ⟨t % k, Nat.mod_lt t hk⟩

private theorem ftOutNextNe (k : ℕ) (hk : 0 < k) (hk₂ : 1 < k) (t : ℕ) :
    ftOutWho k hk (t + 1) ≠ ftOutWho k hk t := by
  intro h
  have he : (t + 1) % k = t % k := congrArg Fin.val h
  rw [Nat.add_mod, Nat.mod_eq_of_lt hk₂] at he
  by_cases hlt : t % k + 1 < k
  · rw [Nat.mod_eq_of_lt hlt] at he
    omega
  · have hwrap : t % k + 1 = k := by
      have := Nat.mod_lt t hk
      omega
    rw [hwrap, Nat.mod_self] at he
    omega

private theorem ftOutSchedule (axes : GatherAxes) (hs : axes.scheduler = .sequential)
    (ho : axes.order = .roundRobin) (k : ℕ) (hk : 0 < k) :
    axes.scheduler.allows axes.order (fun t => {ftOutWho k hk t}) := by
  rw [hs, ho]
  refine ⟨⟨fun t => ⟨_, rfl⟩, ?_⟩, Equiv.refl _, ?_⟩
  · intro a t
    obtain ⟨t', ht', hmem⟩ := rrSchedule_fair k hk a t
    exact ⟨t', ht', by simpa only [rrSchedule, ftOutWho] using hmem⟩
  · intro t j hj
    have he : ftOutWho k hk t = j := Fin.ext hj
    simp only [he, Equiv.refl_apply]

private theorem ftOutUnequal {n k : ℕ} {c : Fin k → ZMod n} {i j : Fin k}
    (h : c i ≠ c j) : ¬ Gathered c := by
  intro hg
  exact h (hg i j)

private theorem ftOutRun (axes : GatherAxes) (hm : axes.multiplicity = .none)
    (hs : axes.scheduler = .sequential) (ho : axes.order = .roundRobin)
    (alg : RingProgram) (w : RingInstance) (hk : 0 < alg.robots)
    (Inv : ℕ → (Fin alg.robots → ZMod w.n) → Prop)
    (h0 : Inv 0 (w.start alg.robots))
    (hstep : ∀ t c, Inv t c → ∃ o, Inv (t + 1) (ftOutStep alg c (ftOutWho alg.robots hk t) o))
    (hng : ∀ t c, Inv t c → ¬ Gathered c) :
    ∃ e : Execution axes w alg, ¬ Gathers e.pos := by
  let S (t : ℕ) : {c : Fin alg.robots → ZMod w.n // Inv t c} :=
    Nat.rec (motive := fun s => {c : Fin alg.robots → ZMod w.n // Inv s c})
      ⟨w.start alg.robots, h0⟩
      (fun s c => ⟨ftOutStep alg c.1 (ftOutWho alg.robots hk s)
        (Classical.choose (hstep s c.1 c.2)), Classical.choose_spec (hstep s c.1 c.2)⟩) t
  refine ⟨{ pos := fun t => (S t).1
            active := fun t => {ftOutWho alg.robots hk t}
            orient := fun t _ => Classical.choose (hstep t (S t).1 (S t).2)
            start := rfl
            step_active := ?_
            step_idle := ?_
            sched := ftOutSchedule axes hs ho alg.robots hk },
    not_gathers_of_forall (fun t => hng t (S t).1 (S t).2)⟩
  · intro t j hj
    have he : j = ftOutWho alg.robots hk t := Set.mem_singleton_iff.mp hj
    subst j
    rw [hm]
    change Function.update (S t).1 _ _ _ = _
    rw [Function.update_self]
  · intro t j hj
    have he : j ≠ ftOutWho alg.robots hk t := fun h => hj (Set.mem_singleton_iff.mpr h)
    change Function.update (S t).1 _ _ j = _
    rw [Function.update_of_ne he]

/-- **The 5-ring tower start, the robot on 3 moves, a pair robot may stay: OneSMoveOut**
([Navarra2025Oblivious] Theorem III.3). -/
theorem fiveTowerMoveS_oneSMoveOut (axes : GatherAxes) (hm : axes.multiplicity = .none)
    (hs : axes.scheduler = .sequential) (ho : axes.order = .roundRobin)
    (alg : RingProgram) (w : RingInstance) (h5 : w.n = 5)
    (hn : (∀ j, w.start alg.robots j = 0 ∨ w.start alg.robots j = 1 ∨ w.start alg.robots j = 3) ∧
      (∃ i j, i ≠ j ∧ w.start alg.robots i = 0 ∧ w.start alg.robots j = 0) ∧ (∃ j, w.start alg.robots j = 1) ∧ (∃ j, w.start alg.robots j = 3))
    (h3 : alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0) ≠ .stay)
    (hS : (alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 3 then 1 else 0) = .stay ∨ alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 4 then 1 else 0) = .stay))
    (hc1 : ∀ i j, w.start alg.robots i = 3 → w.start alg.robots j = 3 → i = j)
    (hSm : alg.move w.n (fun z => if z = -1 ∨ z = 0 ∨ z = 1 then 1 else 0) ≠ .stay)
    (hEo : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 then 1 else 0) = .bwd) (hE'o : alg.move w.n (fun z => if z = 0 ∨ z = -1 ∨ z = -2 then 1 else 0) = .fwd) :
    ∃ e : Execution axes w alg, ¬ Gathers e.pos := by
  obtain ⟨i, j, hij, hi, _⟩ := hn.2.1
  obtain ⟨b, hb⟩ := hn.2.2.1
  obtain ⟨r, hr⟩ := hn.2.2.2
  have hk₂ : 1 < alg.robots := by
    have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
    have := i.isLt
    have := j.isLt
    omega
  have hk : 0 < alg.robots := by omega
  let Inv (t : ℕ) (c : Fin alg.robots → ZMod w.n) : Prop :=
    ftOutThree c ∨ ftOutPair alg (ftOutWho alg.robots hk t) c
  refine ftOutRun axes hm hs ho alg w hk Inv ?_ ?_ ?_
  · obtain ⟨h01, h03, h13⟩ := ftOutInitialGeometry w.n h5
    exact Or.inl ⟨i, b, r, by simpa only [hi, hb] using h01,
      by simpa only [hi, hr] using h03, by simpa only [hb, hr] using h13⟩
  · intro t c hc
    rcases hc with hthree | hpair
    · exact ftOutThreeStep alg h5 hS hSm hEo (ftOutNextNe alg.robots hk hk₂ t) hthree
    · exact ftOutPairStep alg h5 (ftOutWho alg.robots hk (t + 1)) hpair
  · intro t c hc
    rcases hc with ⟨i', j', _, hne, _, _⟩ | ⟨x, _, ⟨i', hi'⟩, ⟨j', hj'⟩, _⟩
    · exact ftOutUnequal hne
    · apply ftOutUnequal (i := i') (j := j')
      rw [hi', hj']
      exact (ftOutPairGeometry w.n h5 x).1

end MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC
