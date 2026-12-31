module

public import MobilityMatters.Survey.ExplorationLuminous.GridRauchRules

@[expose] public section

/-!
# [Rauch2021Chirality] `V^one_33`: the steps of one sweep

The configurations of one sweep of `V^one_33` on the grid `a × b` (`3 ≤ a, b`), from the corner
configuration `K = L(0,0) F(0,1) F(0,2)` (the round before rule C4 fires), and the abstract
round from each (`AStep voneRules`), computed from the rule table (`robot_tac`: the code of each
robot, then the outcomes the table allows).  The lines are the rows `1, …, a − 2`; the landmark
`λ` stands on `(x − 1, 0)` while the pair `L`, `F` travels the line `x`:

* `travelR`, `travelL`: one step along the line (rules M1, M2);
* `turnT1`, `turnUp`, `turnDown`, `turnT4`: the turn-around at the far wall (T1 — the adversary
  chooses the side —, then T2 with U1, then T3 with T4; Fig. 7);
* `stepU9`, `stepU5`: the pair arrives at the landmark (U9 with the corner landmark `X`; U5 with
  U6 otherwise); `stepU7`, `stepU2`: the landmark moves one line on (Fig. 9);
* `cornerC1`, `cornerC2`, `cornerC4`: the corner turn (Figs. 10, 11);
* `start0`, `enter4`, `enter3a`–`enter3c`: from the designated start, and the first line
  (rule G1 when the lines have length 3, Fig. 14).
-/

namespace MobilityMatters.Survey.ExplorationLuminous.GridRauch

open MobilityMatters.Graphs MobilityMatters.Common MobilityMatters.Assemble.GraphRobots
open MobilityMatters.Assemble.GridEgo Cell

theorem relCode_far (w : Fin 4 → Bool) (c : Col) (N : Multiset (Option (Option (Fin 4)) × Col)) :
    relCode w ((none, c) ::ₘ N) = relCode w N := by
  simp [relCode]

theorem relCode_far1 (w : Fin 4 → Bool) (c : Col) :
    relCode w {(none, c)} = relCode w 0 := by
  rw [← Multiset.cons_zero, relCode_far]

/-- The outcomes of one robot of a configuration of three: compute its code, then the outcomes
the table allows on it. -/
macro "robot_tac" : tactic => `(tactic| (
    rw [outs_rel]
    simp (disch := omega) only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
      Prod.mk_sub_mk, near_00, near_U, near_L, near_D, near_R, near_far, wl_eq, bw_t, bw_f,
      relCode_far, relCode_far1]
    exact outs_check _ (by decide)))

/-- Two robots are equal when their nodes agree up to `ring` and their colours agree. -/
macro "ent_eq" : tactic => `(tactic| (
    refine Prod.ext (Prod.ext ?_ ?_) rfl <;> simp only [Prod.fst_add, Prod.snd_add] <;> ring))

theorem ms3_congr {e1 e2 e3 f1 f2 f3 : Ent} (h1 : e1 = f1) (h2 : e2 = f2) (h3 : e3 = f3) :
    ({e1, e2, e3} : Multiset Ent) = {f1, f2, f3} := by rw [h1, h2, h3]

theorem ms_swap23 (e1 e2 e3 : Ent) : ({e1, e2, e3} : Multiset Ent) = {e1, e3, e2} := by
  simp only [Multiset.insert_eq_cons, ← Multiset.cons_zero]
  rw [Multiset.cons_swap e2 e3]

theorem ms_swap12 (e1 e2 e3 : Ent) : ({e1, e2, e3} : Multiset Ent) = {e2, e1, e3} := by
  simp only [Multiset.insert_eq_cons]
  rw [Multiset.cons_swap]

/-- The rule table of the large grids. -/
abbrev V := voneRules

/-- A landmark is coloured `L` or `X`. -/
def LM (l : Col) : Prop := l = cL ∨ l = cX

section steps
variable {a b : ℕ} {S' : Multiset Ent}

/-! ### Along a line -/

theorem travelR {x y : ℤ} {l : Col} (hl : LM l) (hx : 1 ≤ x) (hx' : x + 2 ≤ a) (hy : 2 ≤ y)
    (hy' : y + 2 ≤ b)
    (h : AStep V a b {((x - 1, 0), l), ((x, y - 1), cF), ((x, y), cL)} S') :
    S' = {((x - 1, 0), l), ((x, y), cF), ((x, y + 1), cL)} := by
  rcases (show x = 1 ∨ 2 ≤ x by omega) with hx1 | hx2 <;>
  · obtain ⟨v1, h1, v2, h2, v3, h3, rfl⟩ := step3 [((0, 0), l)] [((0, 1), cF)] [((0, 1), cL)] h
      (by rcases hl with rfl | rfl <;> robot_tac) (by robot_tac) (by robot_tac)
    simp only [List.mem_singleton] at h1 h2 h3; subst h1 h2 h3
    apply ms3_congr <;> ent_eq

theorem travelL {x y : ℤ} {l : Col} (hl : LM l) (hx : 1 ≤ x) (hx' : x + 2 ≤ a) (hy : 1 ≤ y)
    (hy' : y + 2 ≤ b)
    (h : AStep V a b {((x - 1, 0), l), ((x, y), cL), ((x, y + 1), cF)} S') :
    S' = {((x - 1, 0), l), ((x, y - 1), cL), ((x, y), cF)} := by
  rcases (show x = 1 ∨ 2 ≤ x by omega) with hx1 | hx2 <;>
  rcases (show y + 2 = b ∨ y + 3 ≤ b by omega) with hyb | hyb <;>
  · obtain ⟨v1, h1, v2, h2, v3, h3, rfl⟩ := step3 [((0, 0), l)] [((0, -1), cL)] [((0, -1), cF)] h
      (by rcases hl with rfl | rfl <;> robot_tac) (by robot_tac) (by robot_tac)
    simp only [List.mem_singleton] at h1 h2 h3; subst h1 h2 h3
    apply ms3_congr <;> ent_eq

/-! ### The turn-around at the far wall -/

/-- Rule T1: the adversary chooses the side. -/
theorem turnT1 {x : ℤ} {l : Col} (hl : LM l) (hx : 1 ≤ x) (hx' : x + 2 ≤ a) (hb : 3 ≤ b)
    (h : AStep V a b {((x - 1, 0), l), ((x, (b : ℤ) - 2), cF), ((x, (b : ℤ) - 1), cL)} S') :
    S' = {((x - 1, 0), l), ((x, (b : ℤ) - 1), cF), ((x - 1, (b : ℤ) - 1), cX)} ∨
      S' = {((x - 1, 0), l), ((x, (b : ℤ) - 1), cF), ((x + 1, (b : ℤ) - 1), cX)} := by
  rcases (show x = 1 ∨ 2 ≤ x by omega) with hx1 | hx2 <;>
  · obtain ⟨v1, h1, v2, h2, v3, h3, rfl⟩ := step3 [((0, 0), l)] [((0, 1), cF)]
      [((-1, 0), cX), ((1, 0), cX)] h (by rcases hl with rfl | rfl <;> robot_tac) (by robot_tac) (by robot_tac)
    simp only [List.mem_singleton, List.mem_cons, List.not_mem_nil, or_false] at h1 h2 h3
    subst h1 h2
    rcases h3 with rfl | rfl
    · left; apply ms3_congr <;> ent_eq
    · right; apply ms3_congr <;> ent_eq

theorem turnUp {x : ℤ} {l : Col} (hl : LM l) (hx : 1 ≤ x) (hx' : x + 2 ≤ a) (hb : 3 ≤ b)
    (h : AStep V a b {((x - 1, 0), l), ((x, (b : ℤ) - 1), cF), ((x - 1, (b : ℤ) - 1), cX)} S') :
    S' = {((x - 1, 0), l), ((x, (b : ℤ) - 2), cF), ((x, (b : ℤ) - 1), cX)} := by
  rcases (show x = 1 ∨ 2 ≤ x by omega) with hx1 | hx2 <;>
  · obtain ⟨v1, h1, v2, h2, v3, h3, rfl⟩ := step3 [((0, 0), l)] [((0, -1), cF)] [((1, 0), cX)] h
      (by rcases hl with rfl | rfl <;> robot_tac) (by robot_tac) (by robot_tac)
    simp only [List.mem_singleton] at h1 h2 h3; subst h1 h2 h3
    apply ms3_congr <;> ent_eq

theorem turnDown {x : ℤ} {l : Col} (hl : LM l) (hx : 1 ≤ x) (hx' : x + 2 ≤ a) (hb : 3 ≤ b)
    (h : AStep V a b {((x - 1, 0), l), ((x, (b : ℤ) - 1), cF), ((x + 1, (b : ℤ) - 1), cX)} S') :
    S' = {((x - 1, 0), l), ((x, (b : ℤ) - 2), cF), ((x, (b : ℤ) - 1), cX)} := by
  rcases (show x = 1 ∨ 2 ≤ x by omega) with hx1 | hx2 <;>
  rcases (show x + 2 = a ∨ x + 3 ≤ a by omega) with hxa | hxa <;>
  · obtain ⟨v1, h1, v2, h2, v3, h3, rfl⟩ := step3 [((0, 0), l)] [((0, -1), cF)] [((-1, 0), cX)] h
      (by rcases hl with rfl | rfl <;> robot_tac) (by robot_tac) (by robot_tac)
    simp only [List.mem_singleton] at h1 h2 h3; subst h1 h2 h3
    apply ms3_congr <;> ent_eq

theorem turnT4 {x : ℤ} {l : Col} (hl : LM l) (hx : 1 ≤ x) (hx' : x + 2 ≤ a) (hb : 3 ≤ b)
    (h : AStep V a b {((x - 1, 0), l), ((x, (b : ℤ) - 2), cF), ((x, (b : ℤ) - 1), cX)} S') :
    S' = {((x - 1, 0), l), ((x, (b : ℤ) - 3), cL), ((x, (b : ℤ) - 2), cF)} := by
  rcases (show x = 1 ∨ 2 ≤ x by omega) with hx1 | hx2 <;>
  · obtain ⟨v1, h1, v2, h2, v3, h3, rfl⟩ := step3 [((0, 0), l)] [((0, -1), cL)] [((0, -1), cF)] h
      (by rcases hl with rfl | rfl <;> robot_tac) (by robot_tac) (by robot_tac)
    simp only [List.mem_singleton] at h1 h2 h3; subst h1 h2 h3
    apply ms3_congr <;> ent_eq

/-! ### At the landmark: the next line -/

/-- Rule U9: the pair meets the corner landmark `X`. -/
theorem stepU9 {x : ℤ} (hx : x = 1) (ha : 3 ≤ a) (hb : 3 ≤ b)
    (h : AStep V a b {((x - 1, 0), cX), ((x, 0), cL), ((x, 1), cF)} S') :
    S' = {((x - 1, 0), cX), ((x + 1, 0), cF), ((x, 0), cF)} := by
  obtain ⟨v1, h1, v2, h2, v3, h3, rfl⟩ := step3 [((0, 0), cX)] [((1, 0), cF)] [((0, -1), cF)] h
    (by robot_tac) (by robot_tac) (by robot_tac)
  simp only [List.mem_singleton] at h1 h2 h3; subst h1 h2 h3
  apply ms3_congr <;> ent_eq

/-- Rules U5 and U6: the pair meets the landmark `L`, which turns `X`. -/
theorem stepU5 {x : ℤ} (hx : 2 ≤ x) (hx' : x + 2 ≤ a) (hb : 3 ≤ b)
    (h : AStep V a b {((x - 1, 0), cL), ((x, 0), cL), ((x, 1), cF)} S') :
    S' = {((x - 1, 0), cX), ((x + 1, 0), cF), ((x, 0), cF)} := by
  obtain ⟨v1, h1, v2, h2, v3, h3, rfl⟩ := step3 [((0, 0), cX)] [((1, 0), cF)] [((0, -1), cF)] h
    (by robot_tac) (by robot_tac) (by robot_tac)
  simp only [List.mem_singleton] at h1 h2 h3; subst h1 h2 h3
  apply ms3_congr <;> ent_eq

/-- Rules U1, U7, U8: the landmark moves on. -/
theorem stepU7 {x : ℤ} (hx : 1 ≤ x) (hx' : x + 3 ≤ a) (hb : 3 ≤ b)
    (h : AStep V a b {((x - 1, 0), cX), ((x + 1, 0), cF), ((x, 0), cF)} S') :
    S' = {((x, 0), cX), ((x + 1, 1), cL), ((x + 1, 0), cX)} := by
  rcases (show x = 1 ∨ 2 ≤ x by omega) with hx1 | hx2 <;>
  · obtain ⟨v1, h1, v2, h2, v3, h3, rfl⟩ := step3 [((1, 0), cX)] [((0, 1), cL)] [((1, 0), cX)] h
      (by robot_tac) (by robot_tac) (by robot_tac)
    simp only [List.mem_singleton] at h1 h2 h3; subst h1 h2 h3
    apply ms3_congr <;> ent_eq

/-- Rules U2, U3, U4: the pair starts the next line, the landmark turns `L`. -/
theorem stepU2 {x : ℤ} (hx : 1 ≤ x) (hx' : x + 3 ≤ a) (hb : 3 ≤ b)
    (h : AStep V a b {((x, 0), cX), ((x + 1, 1), cL), ((x + 1, 0), cX)} S') :
    S' = {((x + 1 - 1, 0), cL), ((x + 1, 1), cF), ((x + 1, 2), cL)} := by
  obtain ⟨v1, h1, v2, h2, v3, h3, rfl⟩ := step3 [((0, 0), cL)] [((0, 1), cL)] [((0, 1), cF)] h
    (by robot_tac) (by robot_tac) (by robot_tac)
  simp only [List.mem_singleton] at h1 h2 h3; subst h1 h2 h3
  rw [ms_swap23]
  apply ms3_congr <;> ent_eq

/-! ### The corner turn -/

/-- Rules C1, U1, U8. -/
theorem cornerC1 {x : ℤ} (hx : 1 ≤ x) (hx' : x + 2 = a) (hb : 3 ≤ b)
    (h : AStep V a b {((x - 1, 0), cX), ((x + 1, 0), cF), ((x, 0), cF)} S') :
    S' = {((x, 0), cX), ((x + 1, 1), cF), ((x + 1, 0), cX)} := by
  rcases (show x = 1 ∨ 2 ≤ x by omega) with hx1 | hx2 <;>
  · obtain ⟨v1, h1, v2, h2, v3, h3, rfl⟩ := step3 [((1, 0), cX)] [((0, 1), cF)] [((1, 0), cX)] h
      (by robot_tac) (by robot_tac) (by robot_tac)
    simp only [List.mem_singleton] at h1 h2 h3; subst h1 h2 h3
    apply ms3_congr <;> ent_eq

/-- Rules C2, T2, U3. -/
theorem cornerC2 {x : ℤ} (hx : 1 ≤ x) (hx' : x + 2 = a) (hb : 3 ≤ b)
    (h : AStep V a b {((x, 0), cX), ((x + 1, 1), cF), ((x + 1, 0), cX)} S') :
    S' = {((x, 0), cL), ((x, 1), cF), ((x + 1, 0), cL)} := by
  obtain ⟨v1, h1, v2, h2, v3, h3, rfl⟩ := step3 [((0, 0), cL)] [((-1, 0), cF)] [((0, 0), cL)] h
    (by robot_tac) (by robot_tac) (by robot_tac)
  simp only [List.mem_singleton] at h1 h2 h3; subst h1 h2 h3
  apply ms3_congr <;> ent_eq

/-- Rules U5 (and M2): the corner configuration of the next sweep (C4 fires next). -/
theorem cornerC4 {x : ℤ} (hx : 1 ≤ x) (hx' : x + 2 = a) (hb : 3 ≤ b)
    (h : AStep V a b {((x, 0), cL), ((x, 1), cF), ((x + 1, 0), cL)} S') :
    S' = {((x - 1, 0), cF), ((x, 0), cF), ((x + 1, 0), cL)} := by
  obtain ⟨v1, h1, v2, h2, v3, h3, rfl⟩ := step3 [((-1, 0), cF)] [((0, -1), cF)] [((0, 0), cL)] h
    (by robot_tac) (by robot_tac) (by robot_tac)
  simp only [List.mem_singleton] at h1 h2 h3; subst h1 h2 h3
  apply ms3_congr <;> ent_eq

/-! ### The start and the first line -/

/-- From the designated start `L(0,0) L(0,1) F(1,1)` to the corner configuration. -/
theorem start0 (ha : 3 ≤ a) (hb : 3 ≤ b)
    (h : AStep V a b {((0, 0), cL), ((0, 1), cL), ((1, 1), cF)} S') :
    S' = {((0, 0), cL), ((0, 1), cF), ((0, 2), cF)} := by
  obtain ⟨v1, h1, v2, h2, v3, h3, rfl⟩ := step3 [((0, 0), cL)] [((0, 1), cF)] [((-1, 0), cF)] h
    (by robot_tac) (by robot_tac) (by robot_tac)
  simp only [List.mem_singleton] at h1 h2 h3; subst h1 h2 h3
  rw [ms_swap23]
  apply ms3_congr <;> ent_eq

/-- Rules C4, C3, U7: the corner landmark `X`, the pair on the first line (lines of length at
least 4). -/
theorem enter4 (ha : 3 ≤ a) (hb : 4 ≤ b)
    (h : AStep V a b {((0, 0), cL), ((0, 1), cF), ((0, 2), cF)} S') :
    S' = {(((1 : ℤ) - 1, 0), cX), ((1, 1), cF), ((1, 2), cL)} := by
  obtain ⟨v1, h1, v2, h2, v3, h3, rfl⟩ := step3 [((0, 0), cX)] [((1, 0), cF)] [((1, 0), cL)] h
    (by robot_tac) (by robot_tac) (by robot_tac)
  simp only [List.mem_singleton] at h1 h2 h3; subst h1 h2 h3
  apply ms3_congr <;> ent_eq

/-- Rules C4, C3, C1 (lines of length 3). -/
theorem enter3a (ha : 3 ≤ a) (hb : b = 3)
    (h : AStep V a b {((0, 0), cL), ((0, 1), cF), ((0, 2), cF)} S') :
    S' = {((0, 0), cX), ((1, 1), cF), ((1, 2), cF)} := by
  obtain ⟨v1, h1, v2, h2, v3, h3, rfl⟩ := step3 [((0, 0), cX)] [((1, 0), cF)] [((1, 0), cF)] h
    (by robot_tac) (by robot_tac) (by robot_tac)
  simp only [List.mem_singleton] at h1 h2 h3; subst h1 h2 h3
  apply ms3_congr <;> ent_eq

/-- Rule G1 (Fig. 14). -/
theorem enter3b (ha : 3 ≤ a) (hb : b = 3)
    (h : AStep V a b {((0, 0), cX), ((1, 1), cF), ((1, 2), cF)} S') :
    S' = {((0, 0), cX), ((1, 1), cL), ((1, 2), cF)} := by
  obtain ⟨v1, h1, v2, h2, v3, h3, rfl⟩ := step3 [((0, 0), cX)] [((0, 0), cL)] [((0, 0), cF)] h
    (by robot_tac) (by robot_tac) (by robot_tac)
  simp only [List.mem_singleton] at h1 h2 h3; subst h1 h2 h3
  apply ms3_congr <;> ent_eq

/-- Rules M1, M2: the pair reaches the landmark (lines of length 3). -/
theorem enter3c (ha : 3 ≤ a) (hb : b = 3)
    (h : AStep V a b {((0, 0), cX), ((1, 1), cL), ((1, 2), cF)} S') :
    S' = {(((1 : ℤ) - 1, 0), cX), ((1, 0), cL), ((1, 1), cF)} := by
  obtain ⟨v1, h1, v2, h2, v3, h3, rfl⟩ := step3 [((0, 0), cX)] [((0, -1), cL)] [((0, -1), cF)] h
    (by robot_tac) (by robot_tac) (by robot_tac)
  simp only [List.mem_singleton] at h1 h2 h3; subst h1 h2 h3
  apply ms3_congr <;> ent_eq

end steps

end MobilityMatters.Survey.ExplorationLuminous.GridRauch
