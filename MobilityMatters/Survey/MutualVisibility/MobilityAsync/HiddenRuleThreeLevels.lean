module

public import MobilityMatters.Survey.MutualVisibility.MobilityAsync.HiddenRuleThreeSight

@[expose] public section

/-!
# Mutual visibility with mobility faults: the levels C1 to C4 of the third table, and at most `2 N` restarts

Hub task 7199, after `HiddenRuleThreeSight.lean` (#7187).  Source of the survey row: [Pramanick2026Mutual], publisher PDF, pp. 470-486;
Theorem 1 is on p. 486, mobility faults are on pp. 472 and 474.  **This file is about our own table, not the program of the paper.  The
theorem of the paper is not treated here, and no survey row is booked.**

A run is `Run3 old pos col c`: ASYNC, stale Looks, colours of `robotRule` and `centreRule`; the positions are *not* tied to a rule.
Everything about the hops is therefore a hypothesis, listed below.

## What is proved

* (1) Colours: `hcen_of_run`, `cen_of_run`, `hcV_of_run`: from C1 on no robot but `c` shows a centre colour, and `c` shows only centre
  colours or E0.  Asked: `isCen (old x S).1 = false`, and the same facts about time 0.
* (2) Levels: `level_inv`, `level_after`, `levelStart_succ` (Cj to C(j+1)), `czPhase_of_level` (C4 to CZ gives the state at `A` that
  `CZPhase` asks for), `c1_inv`, `c1_static` (nobody moves at C1), `levelStart_of_c1` (C1 to C2), `c1Phase_of_level` (Cj back to C1),
  `levelStart_of_cz` (CZ, CN, C1, then C2), `c1Phase_first` (the first C1).
* (3) A restart from C2, C3 or C4 brings a new robot into the sight of `c`: `level_restart_gain`.
* A restart from CN: nobody has moved since the CZ began, and a hidden robot that did not show HD shows it at the end of the C1:
  `cn_static`, `cn_new_dead`.  HD is kept until the robot sees `c`: `level_hd`, `c1_hd`, `cz_hd`.
* **(5) `restartsBounded_of_geo`: at most `2 N` restarts in the whole run**, `N` the number of robots.  Every robot but `c` has weight
  2 if it sees `c`, 1 if it is hidden with HD, 0 otherwise (`wt`); the sum never falls and each restart raises it.
* `loop_not_restartsBounded`: **over `Run3` alone the bound is false.**  A run of `Run3` with five robots and period 20
  restarts for ever: a robot leaves its ray and comes back to it.  This run starts at C2, so it does not have the state at time 0
  that `restartsBounded_of_geo` asks for either; that the hypotheses on the hops alone are needed is not proved.
* Instances: `loop_level` (`LevelPhase`), `loop_czPhase` (`CZPhase` with a hidden robot in its hop; that hop has length zero).

## What is assumed

* `OldClean old`, `OldKeeps old`: about the rule for the start and the free levels.  The `old` of #7069 has another type of colours; no
  concrete `old` is shown to have these properties here, except the one of the example (`keepOld`).
* `RunGeo pos col c`, about the whole run: the team is never on a line; each level C2, C3, C4 has `LevelGeo` (no new block, hops
  perpendicular to the line to `c`, no return to a place that was left); each CZ phase makes no new block and has `CZGeo` (if a robot
  has moved, `c` sees one that moved; no return).  `cert_of_ruleHop` gives the first half of `CZGeo` for hops of the rule about a balanced
  `c`, if there is no new block.  **`RunGeo` is not shown for any run or program.**
* `restartsBounded_of_geo` also asks for the state at time 0: `c` at C1, the robots that see `c` at NF, the others at NF, NX, HU or HD.

## What is open

* Item (4): `RunGeo` for the hops of a program.  Mobility faults and hops from stale Looks have to be covered there.
* `ThreeHops`, the program itself and the final assembly (all robots see each other, all stop).

Tests, not proofs: 14 exact replays of the table by script (7 schedules, atomic and stale, 8 or 9 robots) had at most 4 restarts and no
loss of sight.  They were chosen by hand; there was no random search.
-/

namespace MobilityMatters.Survey.MutualVisibility.MobilityAsync.HiddenRuleThree

open MobilityMatters.Assemble.Plane MobilityMatters.Plane
open MobilityMatters.Survey.MutualVisibility.MobilityAsync.HiddenRuleTwo
open MobilityMatters.Survey.MutualVisibility.MobilityAsync.SteeringForced
open MobilityMatters.Survey.MutualVisibility.MobilityAsync.RepairedLayer

attribute [local simp] ColZ ColVZ ColS ColA ColK ColB ColW ColL IsV3

/-! ## Groups of colours -/

/-- HU or HD. -/
abbrev ColU (x : Col3) : Prop := x = .hu ∨ x = .hd
/-- The colours of a hidden robot that is not hopping. -/
abbrev ColO (x : Col3) : Prop := x = .nf ∨ x = .nx ∨ x = .hu ∨ x = .hd ∨ x = .hr ∨ x = .hw ∨ x = .hx

attribute [local simp] ColU ColO

/-- The colours of the robots other than `c` at C1 to C4, except at the C1 after CZ: no ZG, no ZF, and no hidden hop. -/
def calm : Col3 → Bool
  | .vm | .va | .vb | .nf | .nx | .hu | .hr | .hw | .hx | .hd => true
  | _ => false

/-- The colours only a centre shows, from C1 on. -/
def isCen : Col3 → Bool
  | .c _ | .cz | .cn | .ce => true
  | _ => false

theorem ColO.calm {x : Col3} (h : ColO x) : calm x = true := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem ColO.not_old {x : Col3} (h : ColO x) : isOld x = false := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem ColO.not_hop {x : Col3} (h : ColO x) : hopping x = false := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem ColU.toO {x : Col3} (h : ColU x) : ColO x := by rcases h with rfl | rfl <;> simp

theorem ColS.toO {x : Col3} (h : ColS x) : ColO x := by rcases h with rfl | rfl | rfl | rfl <;> simp

theorem done3_calm (j : Fin 4) : calm (done3 j) = true ∧ isOld (done3 j) = false ∧ hopping (done3 j) = false := by
  rcases done3_cases j with e | e <;> rw [e] <;> exact ⟨rfl, rfl, rfl⟩

theorem done3_prev_ne : ∀ j : Fin 4, 0 < (j : ℕ) → done3 j ≠ done3 (j - 1) := by decide

theorem fin4_cases : ∀ j : Fin 4, j = 3 ∨ j = 2 ∨ j = 1 ∨ j = 0 := by decide

/-! ## The table at C1 to C4 -/

section Rule

variable {old : Col3 → Finset Col3 → Col3 × Hop3} {x : Col3} {S : Finset Col3} {j : Fin 4}

theorem calm_none (hx : isOld x = false) (h : ∀ y ∈ S, calm y = true) : robotRule old x S = noCentre old x S := by
  have n : ∀ y, calm y = false → y ∉ S := fun y hy hm => by simp [h y hm] at hy
  have e : cen S = none := by
    simp [cen, n .ce rfl, n .cn rfl, n .cz rfl, n (.c 3) rfl, n (.c 2) rfl, n (.c 1) rfl, n (.c 0) rfl, n .cm rfl]
  have f : ¬ ((∃ y ∈ S, isFree y = true) ∧ hopping x = false) := by
    rintro ⟨⟨y, hy, hf⟩, -⟩
    have := h y hy
    cases y <;> simp [calm, isFree] at this hf
  unfold robotRule
  rw [ite_eq_right f, hx, e]
  simp only [Bool.false_eq_true, ite_false]

theorem calm_c (hx : isOld x = false) (h : ∀ y ∈ S, calm y = true ∨ y = .c j) (h0 : Col3.c j ∈ S) :
    robotRule old x S = atC j x S := by
  have n : ∀ y, calm y = false → y ≠ .c j → y ∉ S := fun y hy hn hm => by
    rcases h y hm with h | h
    · simp [h] at hy
    · exact hn h
  have k : ∀ i, i ≠ j → Col3.c i ∉ S := fun i hi => n _ rfl (by simpa using hi)
  have e : cen S = some (.c j) := by
    unfold cen
    rw [ite_eq_right (n .ce rfl (by simp)), ite_eq_right (n .cn rfl (by simp)), ite_eq_right (n .cz rfl (by simp))]
    rcases fin4_cases j with rfl | rfl | rfl | rfl
    · rw [ite_eq_left h0]
    · rw [ite_eq_right (k 3 (by decide)), ite_eq_left h0]
    · rw [ite_eq_right (k 3 (by decide)), ite_eq_right (k 2 (by decide)), ite_eq_left h0]
    · rw [ite_eq_right (k 3 (by decide)), ite_eq_right (k 2 (by decide)), ite_eq_right (k 1 (by decide)), ite_eq_left h0]
  have f : ¬ ((∃ y ∈ S, isFree y = true) ∧ hopping x = false) := by
    rintro ⟨⟨y, hy, hf⟩, -⟩
    rcases h y hy with h | rfl
    · cases y <;> simp [calm, isFree] at h hf
    · simp [isFree] at hf
  unfold robotRule
  rw [ite_eq_right f, hx, e]
  simp only [Bool.false_eq_true, ite_false]

/-- C2 to C4 seen by a robot with a V colour. -/
theorem atC_prev (hj : 0 < (j : ℕ)) : (atC j (done3 (j - 1)) S).1 = done3 (j - 1) ∨
    ((atC j (done3 (j - 1)) S).1 = .vm ∧ ∀ y ∈ S, y ∉ waitSet j) := by
  unfold atC
  rw [ite_eq_right (done3_prev_ne j hj).symm, ite_eq_left ⟨hj, rfl⟩]
  split_ifs with q
  · exact Or.inl rfl
  · refine Or.inr ⟨rfl, fun y hy hm => q ?_⟩
    unfold waitSet at hm
    rw [ite_eq_left hj] at hm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl <;> tauto

theorem atC_vm : (atC j .vm S).1 = done3 j := by
  rcases fin4_cases j with rfl | rfl | rfl | rfl <;> simp [atC, done3]

theorem atC_done : (atC j (done3 j) S).1 = done3 j := by simp [atC]

/-- C2 to C4 seen by a robot with a hidden colour. -/
theorem atC_o (hj : 0 < (j : ℕ)) (hx : ColO x) : (atC j x S).1 = .hu := by
  rcases fin4_cases j with rfl | rfl | rfl | rfl
  · rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [atC, done3]
  · rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [atC, done3]
  · rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [atC, done3]
  · simp at hj

/-- C1 seen by a robot with VA, VB, NF, NX, HU, HD. -/
theorem atC0_b (hx : ColB x ∨ ColS x) : ColB (atC 0 x S).1 ∧ (x = .va → (atC 0 x S).1 = .va) := by
  rcases hx with (rfl | rfl) | (rfl | rfl | rfl | rfl) <;> simp [atC, done3]
  split_ifs <;> simp

/-- No centre, but a V colour in sight, and no ZG, ZF: a hidden robot takes HU or HD, and HD stays. -/
theorem noCentre_o (hx : ColO x) (hb : back S) (hz : ¬ zz S) :
    ColU (noCentre old x S).1 ∧ (x = .hd → (noCentre old x S).1 = .hd) := by
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [noCentre]
  · rw [ite_eq_left hb]; simp
  · rw [ite_eq_left hb]; simp
  · rw [ite_eq_left (Or.inr hb)]; simp
  · simp [isOld]
  · rw [ite_eq_left ⟨hb, hz⟩]; simp
  · rw [ite_eq_left ⟨hb, hz⟩]; split_ifs <;> simp
  · rw [ite_eq_left ⟨hb, hz⟩]; simp

/-- No ZG, ZF in sight: HU and HD do not change. -/
theorem noCentre_u (hx : ColU x) (hz : ¬ zz S) : (noCentre old x S).1 = x := by
  rcases hx with rfl | rfl <;> simp only [noCentre]
  · rw [ite_eq_left (by tauto)]
  · simp [isOld]

/-- **What is asked of `old`**, the rule of #7069 for the start phase and the free levels: it gives no V colour, no centre colour from
C1 on, and NF, NX stay NF or NX while NF is in sight and no V colour is. -/
structure OldClean (old : Col3 → Finset Col3 → Col3 × Hop3) : Prop where
  noV : ∀ x S, ¬ IsV3 (old x S).1
  noC : ∀ x S, isCen (old x S).1 = false
  nf : ∀ S x, x = .nf ∨ x = .nx → Col3.nf ∈ S → (old x S).1 = .nf ∨ (old x S).1 = .nx

/-- **No robot but the centre takes a centre colour** from C1 on. -/
theorem robotRule_not_cen (hold : ∀ x S, isCen (old x S).1 = false) (hx : isCen x = false) :
    isCen (robotRule old x S).1 = false := by
  unfold robotRule
  split_ifs with h1 h2
  · rfl
  · exact hold _ _
  · rcases cen S with _ | (_ | j | _ | _ | _)
    · cases x <;> simp only [noCentre] <;> (try split_ifs) <;> first | rfl | exact hold _ _ | exact hx
    · exact hx
    · have d : ∀ i, isCen (done3 i) = false := fun i => by rcases done3_cases i with e | e <;> rw [e] <;> rfl
      simp only [atC]
      split_ifs <;> first | rfl | exact hx | exact d _
    · cases x <;> simp only [atCZ] <;> (try split_ifs) <;> first | rfl | exact hx
    · cases x <;> simp only [atCN] <;> (try split_ifs) <;> first | rfl | exact hx
    · exact hx

/-- The centre keeps to the centre colours and E0. -/
theorem centreRule_cen (nf : Bool) (hx : isCen x = true ∨ x = .e 0) :
    isCen (centreRule nf x S).1 = true ∨ (centreRule nf x S).1 = .e 0 := by
  rcases hx with hx | rfl
  · cases x <;> simp [isCen] at hx <;> simp only [centreRule] <;> (try split_ifs) <;> simp [isCen]
  · simp [centreRule]

end Rule

/-! ## Runs: who shows a centre colour -/

section Runs

variable {k : ℕ} {old : Col3 → Finset Col3 → Col3 × Hop3} {pos : ℕ → Config k} {col : ℕ → Fin k → Col3} {c : Fin k}

/-- **`hcen` for the runs of the rule**: if at time 0 only `c` shows a centre colour, then no other robot ever shows C1. -/
theorem hcen_of_run (R : Run3 old pos col c) (hold : ∀ x S, isCen (old x S).1 = false) (h0 : ∀ i, i ≠ c → isCen (col 0 i) = false) :
    ∀ t i, i ≠ c → isCen (col t i) = false := by
  intro t
  induction t with
  | zero => exact h0
  | succ t ih =>
    intro i hi
    rcases R.robot t i hi with e | ⟨ℓ, -, -, e⟩
    · rw [e]; exact ih i hi
    · rw [e]; exact robotRule_not_cen hold (ih i hi)

theorem cen_of_run (R : Run3 old pos col c) (h0 : isCen (col 0 c) = true) : ∀ t, isCen (col t c) = true ∨ col t c = .e 0 := by
  intro t
  induction t with
  | zero => exact Or.inl h0
  | succ t ih =>
    rcases R.centre t with e | ⟨nf, ℓ, -, -, e⟩
    · rw [e]; exact ih
    · rw [e]; exact centreRule_cen nf ih

/-- **`hcV` for the runs of the rule**: a centre that starts with a centre colour never shows a V colour. -/
theorem hcV_of_run (R : Run3 old pos col c) (h0 : isCen (col 0 c) = true) (t : ℕ) : ¬ IsV3 (col t c) := by
  intro h
  rcases cen_of_run R h0 t with e | e
  · rcases h with h | h | h | h | h <;> rw [h] at e <;> simp [isCen] at e
  · rw [e] at h; simp at h

/-! ## Looks -/

/-- `r` is the colour that robot `i`, with the colour it has at time `t`, takes from a Look at time `ℓ ≤ t` since which its colour has
not changed. -/
def LookAt (old : Col3 → Finset Col3 → Col3 × Hop3) (pos : ℕ → Config k) (col : ℕ → Fin k → Col3) (ℓ t : ℕ) (i : Fin k)
    (r : Col3) : Prop :=
  ℓ ≤ t ∧ (∀ u, ℓ ≤ u → u ≤ t → col u i = col t i) ∧ r = (robotRule old (col t i) (view (pos ℓ) (col ℓ) i)).1

theorem LookAt.mono {ℓ t u : ℕ} {i : Fin k} {r : Col3} (h : LookAt old pos col ℓ t i r) (h1 : ℓ ≤ u) (h2 : u ≤ t) :
    LookAt old pos col ℓ u i r := by
  have e := h.2.1 u h1 h2
  exact ⟨h1, fun v v1 v2 => (h.2.1 v v1 (v2.trans h2)).trans e.symm, by rw [e]; exact h.2.2⟩

theorem LookAt.col_eq {ℓ t : ℕ} {i : Fin k} {r : Col3} (h : LookAt old pos col ℓ t i r) {u : ℕ} (h1 : ℓ ≤ u) (h2 : u ≤ t) :
    col u i = col t i := h.2.1 u h1 h2

theorem LookAt.eq {ℓ t : ℕ} {i : Fin k} {r : Col3} (h : LookAt old pos col ℓ t i r) :
    r = (robotRule old (col ℓ i) (view (pos ℓ) (col ℓ) i)).1 := by rw [h.2.1 ℓ le_rfl h.1]; exact h.2.2

theorem Run3.look (R : Run3 old pos col c) (t : ℕ) {i : Fin k} (hi : i ≠ c) :
    col (t + 1) i = col t i ∨ ∃ ℓ, LookAt old pos col ℓ t i (col (t + 1) i) := by
  rcases R.robot t i hi with e | ⟨ℓ, h1, h2, h3⟩
  · exact Or.inl e
  · exact Or.inr ⟨ℓ, h1, h2, h3⟩

theorem view_calm {p : Config k} {x : Fin k → Col3} {j : Fin 4} (i : Fin k) (hp : ∀ l, l ≠ c → calm (x l) = true) (hc : x c = .c j) :
    ∀ y ∈ view p x i, calm y = true ∨ y = .c j := by
  intro y hy
  obtain ⟨l, -, -, rfl⟩ := mem_view.1 hy
  by_cases hl : l = c
  · exact Or.inr (hl ▸ hc)
  · exact Or.inl (hp l hl)

theorem view_calm' {p : Config k} {x : Fin k → Col3} {i : Fin k} (hp : ∀ l, l ≠ c → calm (x l) = true) (hi : ¬ SeesOpaque p i c) :
    ∀ y ∈ view p x i, calm y = true := by
  intro y hy
  obtain ⟨l, -, hs, rfl⟩ := mem_view.1 hy
  exact hp l fun e => hi (e ▸ hs)

theorem not_zz {S : Finset Col3} (h : ∀ y ∈ S, calm y = true) : ¬ zz S := by
  rintro (h' | h') <;> have := h _ h' <;> simp [calm] at this

/-- The Look with which `c` leaves Cj. -/
theorem leave_look (R : Run3 old pos col c) {j : Fin 4} {T M : ℕ} (TM : T ≤ M) (lev : ∀ u, T ≤ u → u ≤ M → col u c = .c j)
    (fresh : ∀ u, u + 1 = T → col u c ≠ .c j) (leave : col (M + 1) c ≠ .c j) : ∃ ℓ, T ≤ ℓ ∧ ℓ ≤ M ∧
      (∀ y ∈ view (pos ℓ) (col ℓ) c, y = done3 j ∨ (0 < (j : ℕ) ∧ y = .hu)) ∧
      (col (M + 1) c = .e 0 ∨ (col (M + 1) c = .c 0 ∧ 0 < (j : ℕ) ∧ Col3.hu ∈ view (pos ℓ) (col ℓ) c) ∨
        (¬ (0 < (j : ℕ) ∧ Col3.hu ∈ view (pos ℓ) (col ℓ) c) ∧ col (M + 1) c = if (j : ℕ) = 3 then .cz else .c (j + 1))) := by
  have hM := lev M TM le_rfl
  rcases R.centre M with e | ⟨nf, ℓ, l1, l2, e⟩
  · exact absurd (e.trans hM) leave
  have hT : T ≤ ℓ := by
    by_contra h
    exact fresh (T - 1) (by omega) ((l2 (T - 1) (by omega) (by omega)).trans hM)
  rw [hM] at e
  have hall : ∀ y ∈ view (pos ℓ) (col ℓ) c, y = done3 j ∨ (0 < (j : ℕ) ∧ y = .hu) := by
    by_contra h
    simp only [centreRule] at e
    rw [ite_eq_right h] at e
    exact leave e
  refine ⟨ℓ, hT, l1, hall, ?_⟩
  simp only [centreRule] at e
  rw [ite_eq_left hall] at e
  split_ifs at e with a b d
  · exact Or.inl e
  · exact Or.inr (Or.inl ⟨e, b⟩)
  · exact Or.inr (Or.inr ⟨b, by rw [ite_eq_left d]; exact e⟩)
  · exact Or.inr (Or.inr ⟨b, by rw [ite_eq_right d]; exact e⟩)

/-! ## The geometry of a level C2, C3 or C4 -/

/-- **What is asked of the hops of a level** from `T` to `E` (item (4): not shown for a program): no new block; every robot is moved
perpendicular to its line to `c`; a robot that has left its place does not come back to it; the team is not on a line. -/
structure LevelGeo (pos : ℕ → Config k) (c : Fin k) (T E : ℕ) : Prop where
  block : ∀ t, T ≤ t → t ≤ E → NoNewBlock (pos T) (pos t)
  perp : ∀ t, T ≤ t → t ≤ E → ∀ i, PerpHop (pos T) (pos t) c i
  once : ∀ u t i, T ≤ u → u ≤ t → t ≤ E → pos t i = pos T i → pos u i = pos T i
  nonLinear : NonLinear (pos T)

/-- **In such a level a robot that stands still keeps the sight of `c`**, also when it came to see `c` within the level. -/
theorem LevelGeo.stay {T E : ℕ} (G : LevelGeo pos c T E) (inj : ∀ t, Function.Injective (pos t)) {u t : ℕ} (h1 : T ≤ u)
    (h2 : u ≤ t) (h3 : t ≤ E) {p : Fin k} (hp : p ≠ c) (pu : pos u p = pos T p) (pt : pos t p = pos T p) (cu : pos u c = pos T c)
    (ct : pos t c = pos T c) (h : SeesOpaque (pos u) p c) : SeesOpaque (pos t) p c := by
  intro l hl hlc hm
  have hT : pos T l ∈ openSegment ℝ (pos T p) (pos T c) := by
    rw [openSegment_eq_image_lineMap] at hm ⊢
    exact (sbtw_iff_mem_image_Ioo_and_ne.1
      (G.block t (h1.trans h2) h3 p l c (sbtw_iff_mem_image_Ioo_and_ne.2 ⟨hm, (inj t).ne hp⟩))).1
  have hm' := hm
  have hT' := hT
  rw [pt, ct, openSegment_symm, openSegment_eq_image'] at hm'
  rw [openSegment_symm, openSegment_eq_image'] at hT'
  obtain ⟨a, -, ea⟩ := hm'
  obtain ⟨b, ⟨b0, -⟩, eb⟩ := hT'
  have ea' : pos t l = pos T c + a • (pos T p - pos T c) := ea.symm
  have eb' : pos T l = pos T c + b • (pos T p - pos T c) := eb.symm
  have e1 : pos t l - pos T l = (a - b) • (pos T p - pos T c) := by rw [ea', eb']; module
  have e2 : pos T l - pos T c = b • (pos T p - pos T c) := by rw [eb']; module
  have hpe := G.perp t (h1.trans h2) h3 l
  unfold PerpHop at hpe
  rw [e1, e2, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq] at hpe
  have hn : 0 < ‖pos T p - pos T c‖ := norm_pos_iff.2 (sub_ne_zero.2 ((inj T).ne hp))
  have hab : a - b = 0 := by
    rcases mul_eq_zero.1 hpe with q | q
    · exact q
    · exact absurd q (by positivity)
  have hret : pos t l = pos T l := by rw [← sub_eq_zero, e1, hab, zero_smul]
  have hu := G.once u t l h1 h2 h3 hret
  exact h l hl hlc (by rw [hu, pu, cu]; exact hT)

/-! ## A level C2, C3 or C4 -/

/-- **The state at the start `T` of the level Cj**, `j > 1`: the robots that see `c` show `done (j-1)`, the others a hidden colour but HM;
the Looks still pending give the same kinds of colours, and HD only gives HD. -/
structure LevelStart (old : Col3 → Finset Col3 → Col3 × Hop3) (pos : ℕ → Config k) (col : ℕ → Fin k → Col3) (c : Fin k)
    (j : Fin 4) (T : ℕ) : Prop where
  seers : ∀ i, i ≠ c → SeesOpaque (pos T) i c → col T i = done3 (j - 1)
  hidden : ∀ i, i ≠ c → ¬ SeesOpaque (pos T) i c → ColO (col T i)
  pendV : ∀ ℓ < T, ∀ i r, i ≠ c → SeesOpaque (pos T) i c → LookAt old pos col ℓ T i r → r = done3 (j - 1)
  pendO : ∀ ℓ < T, ∀ i r, i ≠ c → ¬ SeesOpaque (pos T) i c → LookAt old pos col ℓ T i r →
    ColO r ∧ (ColU (col T i) → ColU r) ∧ (col T i = .hd → r = .hd)

/-- **A level Cj**, `j > 1`: `c` shows Cj exactly from `T` to `M`. -/
structure LevelPhase (old : Col3 → Finset Col3 → Col3 × Hop3) (pos : ℕ → Config k) (col : ℕ → Fin k → Col3) (c : Fin k)
    (j : Fin 4) (T M : ℕ) : Prop where
  hj : 0 < (j : ℕ)
  TM : T ≤ M
  lev : ∀ u, T ≤ u → u ≤ M → col u c = .c j
  fresh : ∀ u, u + 1 = T → col u c ≠ .c j
  leave : col (M + 1) c ≠ .c j
  start : LevelStart old pos col c j T
  geo : LevelGeo pos c T (M + 1)

/-- The invariant of a level C2, C3, C4 at time `t`. -/
structure InvP (pos : ℕ → Config k) (col : ℕ → Fin k → Col3) (c : Fin k) (j : Fin 4) (T t : ℕ) : Prop where
  static : ∀ i, i = c ∨ ¬ SeesOpaque (pos T) i c → pos t i = pos T i
  v : ∀ i, i ≠ c → SeesOpaque (pos T) i c → col t i = done3 (j - 1) ∨ col t i = .vm ∨ col t i = done3 j
  d : ∀ i, i ≠ c → SeesOpaque (pos T) i c → ∀ u, T ≤ u → u ≤ t → col u i = done3 j → col t i = done3 j
  clean : ∀ i, i ≠ c → SeesOpaque (pos T) i c → col t i ≠ done3 (j - 1) → ∃ ℓ, T ≤ ℓ ∧ ℓ ≤ t ∧
    ∀ y ∈ view (pos ℓ) (col ℓ) i, y ∉ waitSet j
  o : ∀ i, i ≠ c → ¬ SeesOpaque (pos T) i c → ColO (col t i)
  u : ∀ i, i ≠ c → ¬ SeesOpaque (pos T) i c → ∀ u, T ≤ u → u ≤ t → ColU (col u i) → ColU (col t i)

variable {j : Fin 4} {T M : ℕ}

theorem InvP.calm {t : ℕ} (I : InvP pos col c j T t) (i : Fin k) (hi : i ≠ c) : calm (col t i) = true := by
  by_cases h : SeesOpaque (pos T) i c
  · rcases I.v i hi h with e | e | e <;> rw [e]
    · exact (done3_calm _).1
    · rfl
    · exact (done3_calm _).1
  · exact (I.o i hi h).calm

theorem LevelPhase.keep (R : Run3 old pos col c) (P : LevelPhase old pos col c j T M) {t : ℕ} (h1 : T ≤ t) (h2 : t ≤ M + 1)
    {i l : Fin k} (h : SeesOpaque (pos T) i l) : SeesOpaque (pos t) i l :=
  sees_of_noNewBlock (R.inj t) (P.geo.block t h1 h2) h

/-- A Look within the level by a robot that saw `c` at its start. -/
theorem levelLookV (R : Run3 old pos col c) (P : LevelPhase old pos col c j T M) {ℓ t : ℕ} (I : InvP pos col c j T ℓ) (h1 : T ≤ ℓ)
    (h2 : ℓ ≤ M) {i : Fin k} (hi : i ≠ c) (hs : SeesOpaque (pos T) i c) {r : Col3} (hr : LookAt old pos col ℓ t i r) :
    r = col t i ∨ (col t i = done3 (j - 1) ∧ r = .vm ∧ ∀ y ∈ view (pos ℓ) (col ℓ) i, y ∉ waitSet j) ∨
      (col t i = .vm ∧ r = done3 j) := by
  have e := hr.eq
  have hx := hr.col_eq le_rfl hr.1
  have hv := I.v i hi hs
  have old0 : isOld (col ℓ i) = false := by
    rcases hv with e | e | e <;> rw [e]
    · exact (done3_calm _).2.1
    · rfl
    · exact (done3_calm _).2.1
  rw [calm_c old0 (view_calm i I.calm (P.lev ℓ h1 h2))
    (mem_view.2 ⟨c, hi.symm, P.keep R h1 (by omega) hs, P.lev ℓ h1 h2⟩)] at e
  rw [hx] at e hv
  rcases hv with q | q | q <;> rw [q] at e ⊢
  · rcases atC_prev (S := view (pos ℓ) (col ℓ) i) P.hj with a | ⟨a, b⟩
    · exact Or.inl (e.trans a)
    · exact Or.inr (Or.inl ⟨rfl, e.trans a, b⟩)
  · exact Or.inr (Or.inr ⟨rfl, e.trans atC_vm⟩)
  · exact Or.inl (e.trans atC_done)

/-- A Look within the level by a robot that did not see `c` at its start. -/
theorem levelLookO (R : Run3 old pos col c) (P : LevelPhase old pos col c j T M) {ℓ t : ℕ} (I : InvP pos col c j T ℓ) (h1 : T ≤ ℓ)
    (h2 : ℓ ≤ M) {p : Fin k} (hp : p ≠ c) (hs : ¬ SeesOpaque (pos T) p c) {r : Col3} (hr : LookAt old pos col ℓ t p r) :
    ColU r ∧ (col t p = .hd → r = .hd ∨ SeesOpaque (pos ℓ) p c) := by
  have e := hr.eq
  have ho := I.o p hp hs
  rw [← hr.col_eq le_rfl hr.1]
  by_cases hc : SeesOpaque (pos ℓ) p c
  · rw [calm_c ho.not_old (view_calm p I.calm (P.lev ℓ h1 h2)) (mem_view.2 ⟨c, hp.symm, hc, P.lev ℓ h1 h2⟩), atC_o P.hj ho] at e
    exact ⟨Or.inl e, fun _ => Or.inr hc⟩
  · have hcalm := view_calm' (p := pos ℓ) I.calm hc
    rw [calm_none ho.not_old hcalm] at e
    obtain ⟨g, g1, g2, g3, g4⟩ := exists_witness (R.inj T) P.geo.nonLinear hp
    have hg : col ℓ g ∈ view (pos ℓ) (col ℓ) p := mem_view.2 ⟨g, g2, P.keep R h1 (by omega) g4, rfl⟩
    have hb : back (view (pos ℓ) (col ℓ) p) := by
      rcases I.v g g1 g3 with q | q | q
      · rcases done3_cases (j - 1) with q' | q' <;> rw [q, q'] at hg <;> tauto
      · rw [q] at hg; tauto
      · rcases done3_cases j with q' | q' <;> rw [q, q'] at hg <;> tauto
    obtain ⟨a, b⟩ := noCentre_o (old := old) ho hb (not_zz hcalm)
    rw [← e] at a b
    exact ⟨a, fun q => Or.inl (b q)⟩

theorem level_inv_start (P : LevelPhase old pos col c j T M) : InvP pos col c j T T where
  static _ _ := rfl
  v i hi hs := Or.inl (P.start.seers i hi hs)
  d i _ _ u u1 u2 h := by obtain rfl := le_antisymm u1 u2; exact h
  clean i hi hs h := absurd (P.start.seers i hi hs) h
  o := P.start.hidden
  u i _ _ u u1 u2 h := by obtain rfl := le_antisymm u1 u2; exact h

theorem level_inv_step (R : Run3 old pos col c) (P : LevelPhase old pos col c j T M) {t : ℕ} (h1 : T ≤ t) (h2 : t ≤ M)
    (IH : ∀ u, T ≤ u → u ≤ t → InvP pos col c j T u) : InvP pos col c j T (t + 1) := by
  have I := IH t h1 le_rfl
  have ne := done3_prev_ne j P.hj
  have nvm : ∀ i, done3 i ≠ .vm := fun i => by rcases done3_cases i with e | e <;> rw [e] <;> decide
  have V : ∀ i, i ≠ c → SeesOpaque (pos T) i c → col (t + 1) i = col t i ∨ (col t i = done3 (j - 1) ∧ col (t + 1) i = .vm ∧
      ∃ ℓ, T ≤ ℓ ∧ ℓ ≤ t ∧ ∀ y ∈ view (pos ℓ) (col ℓ) i, y ∉ waitSet j) ∨ (col t i = .vm ∧ col (t + 1) i = done3 j) := by
    intro i hi hs
    rcases R.look t hi with e | ⟨ℓ, hr⟩
    · exact Or.inl e
    rcases lt_or_ge ℓ T with hl | hl
    · refine Or.inl ((P.start.pendV ℓ hl i _ hi hs (hr.mono hl.le h1)).trans ?_)
      rw [← hr.col_eq hl.le h1]; exact (P.start.seers i hi hs).symm
    · rcases levelLookV R P (IH ℓ hl hr.1) hl (hr.1.trans h2) hi hs hr with a | ⟨a, b, d⟩ | a
      · exact Or.inl a
      · exact Or.inr (Or.inl ⟨a, b, ℓ, hl, hr.1, d⟩)
      · exact Or.inr (Or.inr a)
  have O : ∀ i, i ≠ c → ¬ SeesOpaque (pos T) i c → ColO (col (t + 1) i) ∧ (ColU (col t i) → ColU (col (t + 1) i)) := by
    intro i hi hs
    rcases R.look t hi with e | ⟨ℓ, hr⟩
    · rw [e]; exact ⟨I.o i hi hs, id⟩
    rcases lt_or_ge ℓ T with hl | hl
    · obtain ⟨a, b, -⟩ := P.start.pendO ℓ hl i _ hi hs (hr.mono hl.le h1)
      rw [hr.col_eq hl.le h1] at b
      exact ⟨a, b⟩
    · have a := (levelLookO R P (IH ℓ hl hr.1) hl (hr.1.trans h2) hi hs hr).1
      exact ⟨a.toO, fun _ => a⟩
  refine ⟨fun i hi => ?_, fun i hi hs => ?_, fun i hi hs u u1 u2 h => ?_, fun i hi hs h => ?_, fun i hi hs => (O i hi hs).1,
    fun i hi hs u u1 u2 h => ?_⟩
  · rw [R.move t i ?_, I.static i hi]
    by_cases hc : i = c
    · rw [hc, P.lev t h1 h2]; rfl
    · exact (I.o i hc (hi.resolve_left hc)).not_hop
  · rcases V i hi hs with e | ⟨-, e, -⟩ | ⟨-, e⟩
    · rw [e]; exact I.v i hi hs
    · exact Or.inr (Or.inl e)
    · exact Or.inr (Or.inr e)
  · rcases Nat.le_succ_iff.1 u2 with u3 | rfl
    · have := I.d i hi hs u u1 u3 h
      rcases V i hi hs with e | ⟨e, -⟩ | ⟨-, e⟩
      · rw [e]; exact this
      · exact absurd (this.symm.trans e) ne
      · exact e
    · exact h
  · by_cases ht : col t i = done3 (j - 1)
    · rcases V i hi hs with e | ⟨-, -, ℓ, a, b, d⟩ | ⟨e, -⟩
      · exact absurd (e.trans ht) h
      · exact ⟨ℓ, a, b.trans t.le_succ, d⟩
      · exact absurd (ht.symm.trans e) (nvm _)
    · obtain ⟨ℓ, a, b, d⟩ := I.clean i hi hs ht
      exact ⟨ℓ, a, b.trans t.le_succ, d⟩
  · rcases Nat.le_succ_iff.1 u2 with u3 | rfl
    · exact (O i hi hs).2 (I.u i hi hs u u1 u3 h)
    · exact h

/-- **The invariant holds while `c` shows Cj, and one step longer.** -/
theorem level_inv (R : Run3 old pos col c) (P : LevelPhase old pos col c j T M) :
    ∀ t, T ≤ t → t ≤ M + 1 → InvP pos col c j T t := by
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    intro h1 h2
    rcases h1.eq_or_lt with rfl | h
    · exact level_inv_start P
    · obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
      exact level_inv_step R P (by omega) (by omega) fun u u1 u2 => ih u (by omega) u1 (by omega)

/-- **From the Look with which `c` leaves Cj on**: the robots that saw `c` at the start of the level show `done j`, the others HU or HD,
and nobody moves. -/
theorem level_end (R : Run3 old pos col c) (P : LevelPhase old pos col c j T M) {ℓ : ℕ} (h1 : T ≤ ℓ) (h2 : ℓ ≤ M)
    (hall : ∀ y ∈ view (pos ℓ) (col ℓ) c, y = done3 j ∨ (0 < (j : ℕ) ∧ y = .hu)) :
    (∀ t, ℓ ≤ t → t ≤ M + 1 → ∀ i, i ≠ c → SeesOpaque (pos T) i c → col t i = done3 j) ∧
    (∀ t, ℓ ≤ t → t ≤ M + 1 → ∀ i, i ≠ c → ¬ SeesOpaque (pos T) i c → ColU (col t i)) ∧
    ∀ t, ℓ ≤ t → t ≤ M + 1 → pos t = pos ℓ := by
  have I := level_inv R P ℓ h1 (by omega)
  have a : ∀ i, i ≠ c → SeesOpaque (pos T) i c → col ℓ i = done3 j := fun i hi hs => by
    rcases hall _ (mem_view.2 ⟨i, hi, P.keep R h1 (by omega) (sees_swap hs), rfl⟩) with e | ⟨-, e⟩
    · exact e
    · rcases I.v i hi hs with q | q | q
      · rcases done3_cases (j - 1) with q' | q' <;> rw [q, q'] at e <;> simp at e
      · rw [q] at e; simp at e
      · exact q
  have A : ∀ t, ℓ ≤ t → t ≤ M + 1 → ∀ i, i ≠ c → SeesOpaque (pos T) i c → col t i = done3 j := fun t t1 t2 i hi hs =>
    (level_inv R P t (h1.trans t1) t2).d i hi hs ℓ h1 t1 (a i hi hs)
  have B : ∀ t, ℓ ≤ t → t ≤ M + 1 → ∀ i, i ≠ c → ¬ SeesOpaque (pos T) i c → ColU (col t i) := fun t t1 t2 p hp hs => by
    obtain ⟨g, g1, g2, g3, g4⟩ := exists_witness (R.inj T) P.geo.nonLinear hp
    obtain ⟨l, l1, l2, hl⟩ := I.clean g g1 g3 (by rw [a g g1 g3]; exact done3_prev_ne j P.hj)
    have hn := hl _ (mem_view.2 ⟨p, g2.symm, P.keep R l1 (by omega) (sees_swap g4), rfl⟩)
    refine (level_inv R P t (h1.trans t1) t2).u p hp hs l l1 (l2.trans t1) ?_
    have ho := (level_inv R P l l1 (by omega)).o p hp hs
    unfold waitSet at hn
    rw [ite_eq_left P.hj] at hn
    rcases ho with q | q | q | q | q | q | q <;> rw [q] at hn ⊢ <;> simp at hn ⊢
  refine ⟨A, B, fun t t1 => ?_⟩
  induction t, t1 using Nat.le_induction with
  | base => exact fun _ => rfl
  | succ t t1 ih =>
    intro t2
    rw [← ih (by omega)]
    funext i
    refine R.move t i ?_
    by_cases hc : i = c
    · rw [hc, P.lev t (h1.trans t1) (by omega)]; rfl
    by_cases hs : SeesOpaque (pos T) i c
    · rw [A t t1 (by omega) i hc hs]; exact (done3_calm _).2.2
    · exact (B t t1 (by omega) i hc hs).toO.not_hop

/-- **The state after the level**, whatever `c` shows then. -/
theorem level_after (R : Run3 old pos col c) (P : LevelPhase old pos col c j T M) :
    (∀ i, i ≠ c → SeesOpaque (pos T) i c → SeesOpaque (pos (M + 1)) i c ∧ col (M + 1) i = done3 j) ∧
    (∀ i, i ≠ c → ¬ SeesOpaque (pos T) i c → ColU (col (M + 1) i)) ∧
    (∀ ℓ < M + 1, ∀ i r, i ≠ c → LookAt old pos col ℓ (M + 1) i r → (SeesOpaque (pos T) i c → r = done3 j) ∧
      (¬ SeesOpaque (pos T) i c → ColU r ∧ (¬ SeesOpaque (pos (M + 1)) i c → col (M + 1) i = .hd → r = .hd))) := by
  obtain ⟨ℓc, c1, c2, hall, -⟩ := leave_look R P.TM P.lev P.fresh P.leave
  obtain ⟨A, B, -⟩ := level_end R P c1 c2 hall
  have TM := P.TM
  refine ⟨fun i hi hs => ⟨P.keep R (by omega) le_rfl hs, A _ (by omega) le_rfl i hi hs⟩, B _ (by omega) le_rfl,
    fun ℓ hl i r hi hr => ⟨fun hs => ?_, fun hs => ?_⟩⟩
  · have hd := A _ (by omega) le_rfl i hi hs
    rcases lt_or_ge ℓ T with h | h
    · have := (hr.col_eq h.le (by omega)).symm.trans (P.start.seers i hi hs)
      exact absurd (hd.symm.trans this) (done3_prev_ne j P.hj)
    · rcases levelLookV R P (level_inv R P ℓ h (by omega)) h (by omega) hi hs hr with q | ⟨q, -⟩ | ⟨-, q⟩
      · exact q.trans hd
      · exact absurd (hd.symm.trans q) (done3_prev_ne j P.hj)
      · exact q
  · have hu := B _ (by omega) le_rfl i hi hs
    rcases lt_or_ge ℓ T with h | h
    · obtain ⟨-, a, b⟩ := P.start.pendO ℓ h i r hi hs (hr.mono h.le (by omega))
      rw [hr.col_eq h.le (by omega)] at a b
      exact ⟨a hu, fun _ => b⟩
    · obtain ⟨a, b⟩ := levelLookO R P (level_inv R P ℓ h (by omega)) h (by omega) hi hs hr
      refine ⟨a, fun hn q => (b q).resolve_right fun hsee => hn ?_⟩
      have st := fun u u1 u2 => (level_inv R P u u1 u2).static
      exact P.geo.stay R.inj h hl.le le_rfl hi (st ℓ h hl.le i (Or.inr hs)) (st _ (by omega) le_rfl i (Or.inr hs))
        (st ℓ h hl.le c (Or.inl rfl)) (st _ (by omega) le_rfl c (Or.inl rfl)) hsee

/-- If `c` goes on to the next level or to CZ, no robot that was hidden at the start of the level sees `c`. -/
theorem level_same (R : Run3 old pos col c) (P : LevelPhase old pos col c j T M) (h0 : col (M + 1) c ≠ .c 0)
    (he : col (M + 1) c ≠ .e 0) {i : Fin k} (hi : i ≠ c) (hs : SeesOpaque (pos (M + 1)) i c) : SeesOpaque (pos T) i c := by
  obtain ⟨ℓ, c1, c2, hall, h⟩ := leave_look R P.TM P.lev P.fresh P.leave
  obtain ⟨-, B, C⟩ := level_end R P c1 c2 hall
  by_contra hn
  have hm : col ℓ i ∈ view (pos ℓ) (col ℓ) c :=
    mem_view.2 ⟨i, hi, sees_swap (C (M + 1) (by omega) le_rfl ▸ hs), rfl⟩
  have hu : Col3.hu ∉ view (pos ℓ) (col ℓ) c := by
    rcases h with h | h | h
    · exact absurd h he
    · exact absurd h.1 h0
    · exact fun q => h.1 ⟨P.hj, q⟩
  rcases B ℓ le_rfl (by omega) i hi hn with q | q <;> rw [q] at hm
  · exact hu hm
  · rcases hall _ hm with q' | ⟨-, q'⟩
    · rcases done3_cases j with e | e <;> rw [e] at q' <;> simp at q'
    · simp at q'

/-- **Cj to C(j+1)**: the state at the start of the next level. -/
theorem levelStart_succ (R : Run3 old pos col c) (P : LevelPhase old pos col c j T M) (h : col (M + 1) c = .c (j + 1))
    (h3 : (j : ℕ) ≠ 3) : LevelStart old pos col c (j + 1) (M + 1) := by
  obtain ⟨A, B, C⟩ := level_after R P
  have h0 : col (M + 1) c ≠ .c 0 := by
    rw [h]
    have : ∀ j : Fin 4, (j : ℕ) ≠ 3 → Col3.c (j + 1) ≠ .c 0 := by decide
    exact this j h3
  have S := fun {i : Fin k} (hi : i ≠ c) => level_same R P h0 (by rw [h]; simp) (i := i) hi
  have e : done3 (j + 1 - 1) = done3 j := by rw [add_sub_cancel_right]
  refine ⟨fun i hi hs => ?_, fun i hi hs => (B i hi fun q => hs (A i hi q).1).toO, fun ℓ hl i r hi hs hr => ?_,
    fun ℓ hl i r hi hs hr => ?_⟩
  · rw [e]; exact (A i hi (S hi hs)).2
  · rw [e]; exact (C ℓ hl i r hi hr).1 (S hi hs)
  · obtain ⟨a, b⟩ := (C ℓ hl i r hi hr).2 fun q => hs (A i hi q).1
    exact ⟨a.toO, fun _ => a, b hs⟩

/-- **C4 to CZ**: the state that `CZPhase` asks for at the beginning of CZ.  Left as hypotheses: how long CZ and the CN and C1 after it
last, and the geometry of the CZ phase. -/
theorem czPhase_of_level (R : Run3 old pos col c) (P : LevelPhase old pos col c 3 T M) {L E : ℕ} (AL : M + 1 ≤ L) (LE : L < E)
    (cz : ∀ u, M + 1 ≤ u → u ≤ L → col u c = .cz) (after : ∀ u, L < u → u ≤ E → col u c = .cn ∨ col u c = .c 0)
    (block : ∀ t, M + 1 ≤ t → t ≤ E → NoNewBlock (pos (M + 1)) (pos t)) (nonLinear : NonLinear (pos (M + 1))) :
    CZPhase old pos col c (M + 1) L E := by
  obtain ⟨A, B, C⟩ := level_after R P
  have h := cz _ le_rfl AL
  have S := fun {i : Fin k} (hi : i ≠ c) => level_same R P (by rw [h]; simp) (by rw [h]; simp) (i := i) hi
  have s : ∀ x, ColU x → ColS x := fun x hx => by rcases hx with rfl | rfl <;> simp
  refine ⟨AL, LE, cz, fun u hu => ?_, after, fun i hi hs => (A i hi (S hi hs)).2, fun i hi hs => s _ (B i hi fun q => hs (A i hi q).1),
    fun ℓ hl i hi hc => ⟨fun hs => ?_, fun hs => ?_⟩, block, nonLinear⟩
  · obtain rfl : u = M := by omega
    rw [P.lev u P.TM le_rfl]; simp
  · exact (C ℓ hl i _ hi ⟨hl.le, hc, rfl⟩).1 (S hi hs)
  · obtain ⟨a, b⟩ := (C ℓ hl i _ hi ⟨hl.le, hc, rfl⟩).2 fun q => hs (A i hi q).1
    exact ⟨s _ a, b hs⟩

/-- **A restart at C2, C3 or C4 pays with a new robot in sight**: some robot that did not see `c` at the start of the level sees it when C1
begins.  (By `LevelPhase.keep` those that saw it still see it.) -/
theorem level_restart_gain (R : Run3 old pos col c) (P : LevelPhase old pos col c j T M) (h : col (M + 1) c = .c 0) :
    ∃ p, p ≠ c ∧ ¬ SeesOpaque (pos T) p c ∧ SeesOpaque (pos (M + 1)) p c := by
  obtain ⟨ℓ, c1, c2, hall, h'⟩ := leave_look R P.TM P.lev P.fresh P.leave
  obtain ⟨A, -, C⟩ := level_end R P c1 c2 hall
  have hu : Col3.hu ∈ view (pos ℓ) (col ℓ) c := by
    rcases h' with h' | h' | h'
    · rw [h] at h'; simp at h'
    · exact h'.2.2
    · have : ∀ j : Fin 4, 0 < (j : ℕ) → (Col3.c 0) ≠ if (j : ℕ) = 3 then .cz else .c (j + 1) := by decide
      exact absurd (h.symm.trans h'.2) (this j P.hj)
  obtain ⟨p, hp, hs, e⟩ := mem_view.1 hu
  refine ⟨p, hp, fun hT => ?_, ?_⟩
  · have := A ℓ le_rfl (by omega) p hp hT
    rw [e] at this
    rcases done3_cases j with q | q <;> rw [q] at this <;> simp at this
  · rw [C (M + 1) (by omega) le_rfl]; exact sees_swap hs

/-! ## The first C1, and the C1 after C2, C3, C4 -/

/-- **A C1 level without ZG, ZF at its start**: `c` shows C1 exactly from `T` to `M`; a robot with VA or VB sees `c`, the others show NF,
NX, HU or HD; pending Looks change nothing of this.  `front`: NF, NX occur only at the C1 at time 0, and there `c` sees only NF. -/
structure C1Phase (old : Col3 → Finset Col3 → Col3 × Hop3) (pos : ℕ → Config k) (col : ℕ → Fin k → Col3) (c : Fin k)
    (T M : ℕ) : Prop where
  TM : T ≤ M
  lev : ∀ u, T ≤ u → u ≤ M → col u c = .c 0
  fresh : ∀ u, u + 1 = T → col u c ≠ .c 0
  leave : col (M + 1) c ≠ .c 0
  start : ∀ i, i ≠ c → (ColB (col T i) ∧ SeesOpaque (pos T) i c) ∨ ColS (col T i)
  pend : ∀ ℓ < T, ∀ i r, i ≠ c → LookAt old pos col ℓ T i r → (ColB (col T i) → r = col T i) ∧
    (ColU (col T i) → ColU r ∧ (¬ SeesOpaque (pos T) i c → col T i = .hd → r = .hd))
  front : (∀ i, i ≠ c → ColB (col T i) ∨ ColU (col T i)) ∨ (T = 0 ∧ ∀ i, i ≠ c → SeesOpaque (pos T) i c → col T i = .nf)
  nonLinear : NonLinear (pos T)

/-- The invariant of such a C1 level: nobody has moved. -/
structure InvC (pos : ℕ → Config k) (col : ℕ → Fin k → Col3) (c : Fin k) (T t : ℕ) : Prop where
  static : pos t = pos T
  kind : ∀ i, i ≠ c → (ColB (col t i) ∧ SeesOpaque (pos T) i c) ∨ ColS (col t i)
  front : (∀ i, i ≠ c → ColB (col t i) ∨ ColU (col t i)) ∨
    (T = 0 ∧ ∀ i, i ≠ c → SeesOpaque (pos T) i c → col t i = .nf ∨ ColB (col t i))

theorem InvC.calm {t : ℕ} (I : InvC pos col c T t) (i : Fin k) (hi : i ≠ c) :
    calm (col t i) = true ∧ isOld (col t i) = false ∧ hopping (col t i) = false := by
  rcases I.kind i hi with ⟨e | e, -⟩ | (e | e | e | e) <;> rw [e] <;> exact ⟨rfl, rfl, rfl⟩

/-- A Look within such a C1 level. -/
theorem c1Look (R : Run3 old pos col c) (hold : OldClean old) (P : C1Phase old pos col c T M) {ℓ t : ℕ} (I : InvC pos col c T ℓ)
    (h1 : T ≤ ℓ) (h2 : ℓ ≤ M) {i : Fin k} (hi : i ≠ c) {r : Col3} (hr : LookAt old pos col ℓ t i r) :
    (SeesOpaque (pos T) i c → ColB r ∧ (col t i = .va → r = .va)) ∧
      (¬ SeesOpaque (pos T) i c → ColS r ∧ (ColU (col t i) → r = col t i)) := by
  have e := hr.eq
  have hk := I.kind i hi
  have old0 := (I.calm i hi).2.1
  rw [← hr.col_eq le_rfl hr.1]
  constructor <;> intro hs <;> rw [← I.static] at hs
  · rw [calm_c old0 (view_calm i (fun l hl => (I.calm l hl).1) (P.lev ℓ h1 h2)) (mem_view.2 ⟨c, hi.symm, hs, P.lev ℓ h1 h2⟩)] at e
    rw [e]; exact atC0_b (hk.imp_left And.left)
  · have hcalm := view_calm' (p := pos ℓ) (fun l hl => (I.calm l hl).1) hs
    rw [calm_none old0 hcalm] at e
    have hS : ColS (col ℓ i) := hk.resolve_left fun q => hs (I.static ▸ q.2)
    have hu : ColU (col ℓ i) → r = col ℓ i := fun q => e.trans (noCentre_u q (not_zz hcalm))
    refine ⟨?_, hu⟩
    have key : col ℓ i = .nf ∨ col ℓ i = .nx → ColS r := by
      intro q
      by_cases hb : back (view (pos ℓ) (col ℓ) i)
      · rcases q with q | q <;> rw [q] at e <;> simp only [noCentre] at e <;> rw [ite_eq_left hb] at e <;> rw [e] <;> simp
      · have hf : Col3.nf ∈ view (pos ℓ) (col ℓ) i := by
          rcases I.front with f | ⟨-, f⟩
          · rcases f i hi with f | f <;> rcases q with q | q <;> rw [q] at f <;> simp at f
          · obtain ⟨g, g1, g2, g3, g4⟩ := exists_witness (R.inj T) P.nonLinear hi
            have hg : col ℓ g ∈ view (pos ℓ) (col ℓ) i := mem_view.2 ⟨g, g2, I.static ▸ g4, rfl⟩
            rcases f g g1 g3 with f | f | f <;> rw [f] at hg
            · exact hg
            · exact absurd (Or.inr (Or.inr hg)) hb
            · exact absurd (Or.inr (Or.inl hg)) hb
        rcases q with q | q <;> rw [q] at e <;> simp only [noCentre] at e <;> rw [ite_eq_right hb] at e
        · rcases hold.nf _ .nf (Or.inl rfl) hf with a | a <;> rw [e, a] <;> simp
        · rcases hold.nf _ .nx (Or.inr rfl) hf with a | a <;> rw [e, a] <;> simp
    rcases hS with q | q | q | q
    · exact key (Or.inl q)
    · exact key (Or.inr q)
    · rw [hu (Or.inl q), q]; simp
    · rw [hu (Or.inr q), q]; simp

theorem c1_inv (R : Run3 old pos col c) (hold : OldClean old) (P : C1Phase old pos col c T M) :
    ∀ t, T ≤ t → t ≤ M + 1 → InvC pos col c T t := by
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    intro h1 h2
    rcases h1.eq_or_lt with rfl | h
    · exact ⟨rfl, P.start, P.front.imp_right fun q => ⟨q.1, fun i hi hs => Or.inl (q.2 i hi hs)⟩⟩
    obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
    have I := ih s (by omega) (by omega) (by omega)
    have key : ∀ i, i ≠ c → col (s + 1) i = col s i ∨
        (SeesOpaque (pos T) i c ∧ ColB (col (s + 1) i)) ∨
        (T ≠ 0 ∧ ColU (col s i) ∧ ColU (col (s + 1) i)) ∨
        (¬ SeesOpaque (pos T) i c ∧ ColS (col (s + 1) i) ∧ (ColU (col s i) → ColU (col (s + 1) i))) := by
      intro i hi
      rcases R.look s hi with e | ⟨ℓ, hr⟩
      · exact Or.inl e
      rcases lt_or_ge ℓ T with hl | hl
      · obtain ⟨a, b⟩ := P.pend ℓ hl i _ hi (hr.mono hl.le (by omega))
        have hx := hr.col_eq hl.le (by omega)
        rw [hx] at a b
        rcases P.front with f | ⟨f, -⟩
        · rcases f i hi with f | f <;> rw [hx] at f
          · exact Or.inl (a f)
          · exact Or.inr (Or.inr (Or.inl ⟨by omega, f, (b f).1⟩))
        · omega
      · obtain ⟨a, b⟩ := c1Look R hold P (ih ℓ (by have := hr.1; omega) hl (by have := hr.1; omega)) hl
          (by have := hr.1; omega) hi hr
        by_cases hs : SeesOpaque (pos T) i c
        · exact Or.inr (Or.inl ⟨hs, (a hs).1⟩)
        · exact Or.inr (Or.inr (Or.inr ⟨hs, (b hs).1, fun q => (b hs).2 q ▸ q⟩))
    refine ⟨?_, fun i hi => ?_, ?_⟩
    · rw [← I.static]
      funext i
      refine R.move s i ?_
      by_cases hc : i = c
      · rw [hc, P.lev s (by omega) (by omega)]; rfl
      · exact (I.calm i hc).2.2
    · rcases key i hi with e | ⟨a, b⟩ | ⟨-, -, b⟩ | ⟨-, b, -⟩
      · rw [e]; exact I.kind i hi
      · exact Or.inl ⟨b, a⟩
      · right; rcases b with b | b <;> rw [b] <;> simp
      · exact Or.inr b
    · rcases I.front with f | ⟨f0, f⟩
      · refine Or.inl fun i hi => ?_
        rcases key i hi with e | ⟨a, b⟩ | ⟨-, -, b⟩ | ⟨a, b, d⟩
        · rw [e]; exact f i hi
        · exact Or.inl b
        · exact Or.inr b
        · rcases f i hi with q | q
          · rcases I.kind i hi with q' | q'
            · exact absurd q'.2 a
            · rcases q with q | q <;> rw [q] at q' <;> simp at q'
          · exact Or.inr (d q)
      · refine Or.inr ⟨f0, fun i hi hs => ?_⟩
        rcases key i hi with e | ⟨-, b⟩ | ⟨a, -⟩ | ⟨a, -⟩
        · rw [e]; exact f i hi hs
        · exact Or.inr b
        · exact absurd f0 a
        · exact absurd hs a

/-- **`hC1` for the first C1 and for the C1 after C2, C3, C4**: in the whole level nobody moves and nobody shows a hop colour; no hop is
decided there, nor carried out from an older Look. -/
theorem c1_static (R : Run3 old pos col c) (hold : OldClean old) (P : C1Phase old pos col c T M) {t : ℕ} (h1 : T ≤ t)
    (h2 : t ≤ M + 1) : pos t = pos T ∧ ∀ i, i ≠ c → hopping (col t i) = false :=
  ⟨(c1_inv R hold P t h1 h2).static, fun i hi => ((c1_inv R hold P t h1 h2).calm i hi).2.2⟩

/-- **C1 to C2**: the state at the start of C2. -/
theorem levelStart_of_c1 (R : Run3 old pos col c) (hold : OldClean old) (P : C1Phase old pos col c T M) :
    LevelStart old pos col c 1 (M + 1) := by
  obtain ⟨ℓc, c1, c2, hall, -⟩ := leave_look R P.TM P.lev P.fresh P.leave
  have TM := P.TM
  have I := c1_inv R hold P
  have IM := I (M + 1) (by omega) le_rfl
  have d0 : done3 (1 - 1) = .va := by decide
  have va : ∀ t, ℓc ≤ t → t ≤ M + 1 → ∀ i, i ≠ c → SeesOpaque (pos T) i c → col t i = .va := by
    intro t t1
    induction t, t1 using Nat.le_induction with
    | base =>
      intro _ i hi hs
      rcases hall _ (mem_view.2 ⟨i, hi, sees_swap ((I ℓc c1 (by omega)).static ▸ hs), rfl⟩) with e | ⟨e, -⟩
      · exact e
      · simp at e
    | succ t t1 ih =>
      intro t2 i hi hs
      have hx := ih (by omega) i hi hs
      rcases R.look t hi with e | ⟨ℓ, hr⟩
      · exact e.trans hx
      rcases lt_or_ge ℓ T with hl | hl
      · have hT := (hr.col_eq hl.le (by omega)).trans hx
        exact ((P.pend ℓ hl i _ hi (hr.mono hl.le (by omega))).1 (by rw [hT]; simp)).trans hT
      · exact ((c1Look R hold P (I ℓ hl (by have := hr.1; omega)) hl (by have := hr.1; omega) hi hr).1 hs).2 hx
  refine ⟨fun i hi hs => ?_, fun i hi hs => ?_, fun ℓ hl i r hi hs hr => ?_, fun ℓ hl i r hi hs hr => ?_⟩ <;>
    rw [IM.static] at hs
  · rw [d0]; exact va _ (by omega) le_rfl i hi hs
  · exact ((IM.kind i hi).resolve_left fun q => hs q.2).toO
  · rw [d0]
    have hx := va _ (by omega) le_rfl i hi hs
    rcases lt_or_ge ℓ T with h | h
    · have hT := (hr.col_eq h.le (by omega)).trans hx
      exact ((P.pend ℓ h i _ hi (hr.mono h.le (by omega))).1 (by rw [hT]; simp)).trans hT
    · exact ((c1Look R hold P (I ℓ h (by omega)) h (by omega) hi hr).1 hs).2 hx
  · rcases lt_or_ge ℓ T with h | h
    · have hx := hr.col_eq h.le (by omega : T ≤ M + 1)
      have hU : ColU (col T i) := by
        rcases P.front with f | ⟨f, -⟩
        · refine (f i hi).resolve_left fun q => ?_
          rcases P.start i hi with q' | q'
          · exact hs q'.2
          · rcases q with q | q <;> rw [q] at q' <;> simp at q'
        · omega
      obtain ⟨a, b⟩ := (P.pend ℓ h i _ hi (hr.mono h.le (by omega))).2 hU
      exact ⟨a.toO, fun _ => a, fun q => b hs (hx.trans q)⟩
    · obtain ⟨a, b⟩ := (c1Look R hold P (I ℓ h (by omega)) h (by omega) hi hr).2 hs
      exact ⟨a.toO, fun q => b q ▸ q, fun q => (b (Or.inr q)).trans q⟩

/-- **C2, C3, C4 to C1**: the C1 after the level is a `C1Phase`. -/
theorem c1Phase_of_level (R : Run3 old pos col c) (P : LevelPhase old pos col c j T M) {M' : ℕ} (h1 : M + 1 ≤ M')
    (lev : ∀ u, M + 1 ≤ u → u ≤ M' → col u c = .c 0) (leave : col (M' + 1) c ≠ .c 0) (nonLinear : NonLinear (pos (M + 1))) :
    C1Phase old pos col c (M + 1) M' := by
  obtain ⟨A, B, C⟩ := level_after R P
  have b : ColB (done3 j) := (done3_cases j).symm
  have k : ∀ i, i ≠ c → ColB (col (M + 1) i) → SeesOpaque (pos T) i c := fun i hi q => by
    by_contra hs
    rcases B i hi hs with e | e <;> rw [e] at q <;> simp at q
  have k' : ∀ i, i ≠ c → ColU (col (M + 1) i) → ¬ SeesOpaque (pos T) i c := fun i hi q hs => by
    rw [(A i hi hs).2] at q
    rcases b with e | e <;> rw [e] at q <;> simp at q
  refine ⟨h1, lev, fun u hu => ?_, leave, fun i hi => ?_, fun ℓ hl i r hi hr => ⟨fun q => ?_, fun q => ?_⟩, Or.inl fun i hi => ?_,
    nonLinear⟩
  · obtain rfl : u = M := by omega
    rw [P.lev u P.TM le_rfl]
    intro q
    have := P.hj
    simp only [Col3.c.injEq] at q
    rw [q] at this; simp at this
  · by_cases hs : SeesOpaque (pos T) i c
    · exact Or.inl ⟨by rw [(A i hi hs).2]; exact b, (A i hi hs).1⟩
    · right; rcases B i hi hs with e | e <;> rw [e] <;> simp
  · have hs := k i hi q
    rw [(A i hi hs).2]; exact (C ℓ hl i r hi hr).1 hs
  · exact (C ℓ hl i r hi hr).2 (k' i hi q)
  · by_cases hs : SeesOpaque (pos T) i c
    · left; rw [(A i hi hs).2]; exact b
    · exact Or.inr (B i hi hs)

/-- **The first C1**, taken at time 0: `c` sees only NF, the others show NF, NX, HU or HD. -/
theorem c1Phase_first (lev : ∀ u, u ≤ M → col u c = .c 0) (leave : col (M + 1) c ≠ .c 0)
    (hN : ∀ i, i ≠ c → ColS (col 0 i)) (hf : ∀ i, i ≠ c → SeesOpaque (pos 0) i c → col 0 i = .nf) (nonLinear : NonLinear (pos 0)) :
    C1Phase old pos col c 0 M :=
  ⟨Nat.zero_le _, fun u _ => lev u, fun u hu => by omega, leave, fun i hi => Or.inr (hN i hi), fun ℓ hl => by omega,
    Or.inr ⟨rfl, hf⟩, nonLinear⟩

/-! ## The C1 after CZ -/

variable {A L E : ℕ}

/-- A Look, up to the end of the C1 after CZ, by a robot that does not see `c` there. -/
theorem lateLook (R : Run3 old pos col c) (Z : CZPhase old pos col c A L E) (hold : OldKeeps old) {ℓ t : ℕ} (h1 : ℓ ≤ E)
    (h2 : L + 1 ≤ t) {p : Fin k} (hp : p ≠ c) (hs : ¬ SeesOpaque (pos (L + 1)) p c) {r : Col3} (hr : LookAt old pos col ℓ t p r) :
    ColO r ∧ (ColU (col t p) → ColU r) ∧ (col t p = .hd → r = .hd) := by
  have AL := Z.AL
  have LE := Z.LE
  have hA : ¬ SeesOpaque (pos A) p c := fun q => hs (Z.keep R (by omega) (by omega) q)
  obtain ⟨ℓc, c1, c2, hall, -⟩ := centre_look R Z
  have hB := (end_cz R Z hold c1 c2 hall (by omega : ℓc ≤ L + 1) le_rfl).2 p hp hA
  rcases lt_or_ge ℓ (L + 1) with hl | hl
  · have hx := hr.col_eq hl.le h2
    rw [hx] at hB
    rcases lt_or_ge ℓ A with h | h
    · have hA' := hr.col_eq h.le (by omega : A ≤ t)
      have hS := Z.hidden p hp hA
      rw [hA'] at hS
      have hd : col t p = .hd := by
        rcases hB with q | q | q | q
        · rw [q] at hS; simp at hS
        · rw [q] at hS; simp at hS
        · rw [q] at hS; simp at hS
        · exact q
      have hm := hr.mono h.le (by omega : A ≤ t)
      have := ((Z.pend ℓ h p hp hm.2.1).2 hA).2 (hA'.trans hd)
      rw [← hm.2.2] at this
      rw [this]; simp
    · have I := inv_cz R Z hold ℓ h (by omega)
      obtain ⟨a, b⟩ := lookH R Z hold I h (by omega) hp hA hr.eq
      rw [hr.col_eq le_rfl hr.1] at a b
      rcases ColK.cases hB with q | q
      · have := (a (by rw [q]; simp)).2 q
        rw [this]; simp
      · obtain ⟨d, f⟩ := b (by rcases q with q | q | q <;> rw [q] <;> simp)
        refine ⟨?_, fun q' => ?_, fun q' => ?_⟩
        · rcases ColA.cases d f with d | d | d <;> rw [d] <;> simp
        · rcases q with q | q | q <;> rw [q] at q' <;> simp at q'
        · rcases q with q | q | q <;> rw [q] at q' <;> simp at q'
  · have I := inv_after R Z hold ℓ hl h1
    have e := hr.eq
    have hv := I.h p hp hA
    have nva : col ℓ p ≠ .va := fun q => hs (I.va p hp hA q)
    have hsee : ¬ SeesOpaque (pos ℓ) p c := by rw [I.static]; exact hs
    have old0 : isOld (col ℓ p) = false := by rcases hv with e | e | e | e | e | e <;> rw [e] <;> rfl
    rw [rule_none old0 (view_plain' I.pl hsee)] at e
    rw [← hr.col_eq le_rfl hr.1]
    have hu : col ℓ p = .hu → back (view (pos ℓ) (col ℓ) p) := fun q => by
      obtain ⟨g, g1, g2, g3, g4⟩ := exists_witness (R.inj A) Z.nonLinear hp
      have hg : col ℓ g ∈ view (pos ℓ) (col ℓ) p := mem_view.2 ⟨g, g2, Z.keep R (by omega) (by omega) g4, rfl⟩
      rcases I.hu p hp hA q g g1 g2 g3 g4 with e | e <;> rw [e] at hg <;> tauto
    rcases hv with q | q | q | q | q | q
    · rw [q] at e ⊢; simp only [noCentre] at e; split_ifs at e <;> rw [e] <;> simp
    · rw [q] at e ⊢; simp only [noCentre] at e; split_ifs at e <;> rw [e] <;> simp
    · rw [q] at e ⊢; simp only [noCentre] at e; split_ifs at e <;> rw [e] <;> simp
    · rw [q] at e ⊢; simp [noCentre, isOld] at e; rw [e]; simp
    · have hb := hu q
      rw [q] at e ⊢; simp only [noCentre] at e; rw [ite_eq_left (Or.inr hb)] at e; rw [e]; simp
    · exact absurd q nva

/-- **CZ, or CZ and CN, then C1, then C2**: the state at the start of that C2. -/
theorem levelStart_of_cz (R : Run3 old pos col c) (Z : CZPhase old pos col c A L E) (hold : OldKeeps old)
    (hE : col E c = .c 0) (leave : col (E + 1) c ≠ .c 0) : LevelStart old pos col c 1 (E + 1) := by
  have AL := Z.AL
  have LE := Z.LE
  have d0 : done3 (1 - 1) = .va := by decide
  have st := fun t h1 h2 => (static_after R Z hold (t := t) h1 h2).1
  have stE : pos (E + 1) = pos (L + 1) := by
    rw [← st E (by omega) le_rfl]
    funext i
    exact R.move E i ((static_after R Z hold (t := E) (by omega) le_rfl).2 i)
  -- the Look with which `c` leaves this C1
  obtain ⟨ℓc, c1, c2, hall⟩ : ∃ ℓ, L + 1 ≤ ℓ ∧ ℓ ≤ E ∧ ∀ y ∈ view (pos ℓ) (col ℓ) c, y = .va := by
    rcases R.centre E with e | ⟨nf, ℓ, l1, l2, e⟩
    · exact absurd (e.trans hE) leave
    refine ⟨ℓ, ?_, l1, ?_⟩
    · by_contra h
      have := (l2 L (by omega) (by omega)).trans hE
      rw [Z.cz L AL le_rfl] at this; simp at this
    · rw [hE] at e
      by_contra h
      simp only [centreRule] at e
      rw [ite_eq_right] at e
      · exact leave e
      · intro q
        refine h fun y hy => ?_
        rcases q y hy with q | ⟨q, -⟩
        · exact q
        · simp at q
  -- a Look by a robot that sees `c` there and shows VA
  have look : ∀ ℓ t i r, ℓ ≤ E → L + 1 ≤ t → i ≠ c → SeesOpaque (pos (L + 1)) i c → col t i = .va → LookAt old pos col ℓ t i r →
      r = .va := by
    intro ℓ t i r h1 h2 hi hs hx hr
    rcases lt_or_ge ℓ (L + 1) with hl | hl
    · exfalso
      have hB := (hr.col_eq hl.le h2).trans hx
      obtain ⟨ℓz, z1, z2, zall, -⟩ := centre_look R Z
      obtain ⟨a, b⟩ := end_cz R Z hold z1 z2 zall (by omega : ℓz ≤ L + 1) le_rfl
      by_cases hA : SeesOpaque (pos A) i c
      · have := a i hi hA; rw [hB] at this; simp at this
      · have := b i hi hA; rw [hB] at this; simp at this
    · have I := inv_after R Z hold ℓ hl h1
      have e := hr.eq
      rw [hr.col_eq le_rfl hr.1, hx] at e
      have hsee : SeesOpaque (pos ℓ) i c := by rw [I.static]; exact hs
      rcases Z.after ℓ (by omega) h1 with hc | hc
      · rw [rule_cn rfl (view_plain i I.pl hc) (mem_view.2 ⟨c, hi.symm, hsee, hc⟩)] at e
        exact e
      · rw [rule_c0 rfl (view_plain i I.pl hc) (mem_view.2 ⟨c, hi.symm, hsee, hc⟩)] at e
        rw [e]; simp [atC, done3]
  have va : ∀ t, ℓc ≤ t → t ≤ E + 1 → ∀ i, i ≠ c → SeesOpaque (pos (L + 1)) i c → col t i = .va := by
    intro t t1
    induction t, t1 using Nat.le_induction with
    | base =>
      intro _ i hi hs
      exact hall _ (mem_view.2 ⟨i, hi, sees_swap (by rw [st ℓc c1 c2]; exact hs), rfl⟩)
    | succ t t1 ih =>
      intro t2 i hi hs
      have hx := ih (by omega) i hi hs
      rcases R.look t hi with e | ⟨ℓ, hr⟩
      · exact e.trans hx
      · exact look ℓ t i _ (by have := hr.1; omega) (by omega) hi hs hx hr
  refine ⟨fun i hi hs => ?_, fun i hi hs => ?_, fun ℓ hl i r hi hs hr => ?_, fun ℓ hl i r hi hs hr => ?_⟩ <;> rw [stE] at hs
  · rw [d0]; exact va _ (by omega) le_rfl i hi hs
  · rcases R.look E hi with e | ⟨ℓ, hr⟩
    · have hA : ¬ SeesOpaque (pos A) i c := fun q => hs (Z.keep R (by omega) (by omega) q)
      have I := inv_after R Z hold E (by omega) le_rfl
      rw [e]
      rcases I.h i hi hA with q | q | q | q | q | q
      · rw [q]; simp
      · rw [q]; simp
      · rw [q]; simp
      · rw [q]; simp
      · rw [q]; simp
      · exact absurd (I.va i hi hA q) hs
    · exact (lateLook R Z hold hr.1 (by omega) hi hs hr).1
  · rw [d0]; exact look ℓ _ i r (by omega) (by omega) hi hs (va _ (by omega) le_rfl i hi hs) hr
  · exact lateLook R Z hold (by omega) (by omega) hi hs hr

/-! ## A restart from CN -/

/-- **If a hidden round moves a robot, `c` sees a robot that moved** (the certificate (c) of the notes of #7134): on the ray from `c` to
a moved robot, the robot next to `c` has moved, too; otherwise the hop went along its own line to `c`, against `rule_clear_centre`. -/
theorem cert_of_ruleHop (ρ : HopRule) {s s' : Config k} (hs : Function.Injective s) (hs' : Function.Injective s') (hN : NonLinear s)
    (hb : Balanced s c) (hc : s' c = s c) (hB : NoNewBlock s s') (hop : ∀ i, s' i = s i ∨ RuleHop ρ s s' c i) {m : Fin k}
    (hm : s' m ≠ s m) : ∃ l, l ≠ c ∧ s' l ≠ s l ∧ SeesOpaque s' l c := by
  have hmc : m ≠ c := fun e => hm (by rw [e]; exact hc)
  obtain ⟨l, hl, hsee, r, r0, r1, e⟩ := exists_seen s' (hs'.ne hmc.symm)
  have hlc : l ≠ c := fun q => hl (by rw [q])
  by_cases h : s' l = s l
  · exfalso
    have hlm : l ≠ m := fun q => hm (q ▸ h)
    have r2 : r < 1 := lt_of_le_of_ne r1 fun q => hlm (hs' (by rw [q, one_smul] at e; exact sub_left_injective e))
    have h1 : Sbtw ℝ (s' c) (s' l) (s' m) := by
      refine sbtw_iff_mem_image_Ioo_and_ne.2 ⟨?_, hs'.ne hmc.symm⟩
      rw [← openSegment_eq_image_lineMap, openSegment_eq_image']
      exact ⟨r, ⟨r0, r2⟩, by simp only [← e]; abel⟩
    have m2 := (sbtw_iff_mem_image_Ioo_and_ne.1 (hB c l m h1)).1
    rw [← openSegment_eq_image_lineMap, openSegment_eq_image'] at m2
    obtain ⟨q, -, e2⟩ := m2
    have e2' : s l - s c = q • (s m - s c) := by
      have : s l = s c + q • (s m - s c) := e2.symm
      rw [this]; abel
    rcases hop m with a | ⟨-, v, hv, δ, δ0, e3, e4⟩
    · exact hm a
    have E : r • (s' m - s c) = q • (s m - s c) := by rw [← e2', ← h, ← hc]; exact e.symm
    have e3' : δ • v = s' m - s m := by rw [e3]; abel
    have f : (r * δ) • v = (q - r) • (s m - s c) := by
      rw [mul_smul, e3', show s' m - s m = (s' m - s c) - (s m - s c) by abel, smul_sub, E, sub_smul]
    have g0 := congrArg (fun x : P => x 0) f
    have g1 := congrArg (fun x : P => x 1) f
    simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul] at g0 g1
    have W : wedge v (s c - s m) = 0 := by
      refine mul_left_cancel₀ (mul_pos r0 δ0).ne' ?_
      simp only [wedge, PiLp.sub_apply]
      linear_combination (s c 1 - s m 1) * g0 - (s c 0 - s m 0) * g1
    have h3 := rule_clear_centre ρ hs hN hb hmc.symm hv 1
    rw [one_smul, W, abs_zero] at h3
    exact absurd h3 (not_le.2 (mul_pos (rule_margin_pos ρ δ0 (e4 c hmc.symm)) (norm_pos_iff.2 (sub_ne_zero.2 (hs.ne hmc.symm)))))
  · exact ⟨l, hlc, h, sees_swap hsee⟩

/-- **What is asked of the hidden hops of a CZ phase** (item (4): not shown for a program): if a robot moved, `c` sees one that moved
(`cert_of_ruleHop` gives this for hops of the rule about a balanced `c`), and a robot that left its place does not come back to it. -/
structure CZGeo (pos : ℕ → Config k) (c : Fin k) (A L : ℕ) : Prop where
  cert : ∀ t, A ≤ t → t ≤ L → ∀ i, pos t i ≠ pos A i → ∃ m, m ≠ c ∧ pos t m ≠ pos A m ∧ SeesOpaque (pos t) m c
  once : ∀ u t i, A ≤ u → u ≤ t → t ≤ L → pos t i = pos A i → pos u i = pos A i

/-- **If `c` goes from CZ to CN, nobody moved in the CZ phase.** -/
theorem cn_static (R : Run3 old pos col c) (Z : CZPhase old pos col c A L E) (hold : OldKeeps old) (G : CZGeo pos c A L)
    (h : col (L + 1) c = .cn) {t : ℕ} (t1 : A ≤ t) (t2 : t ≤ L + 1) : pos t = pos A := by
  have hL := Z.cz L Z.AL le_rfl
  obtain ⟨ℓ, h1, h2, hall, hx⟩ : ∃ ℓ, A ≤ ℓ ∧ ℓ ≤ L ∧ (∀ y ∈ view (pos ℓ) (col ℓ) c, y = .zf ∨ y = .hx) ∧
      Col3.hx ∉ view (pos ℓ) (col ℓ) c := by
    rcases R.centre L with e | ⟨nf, ℓ, l1, l2, e⟩
    · rw [h, hL] at e; simp at e
    refine ⟨ℓ, ?_, l1, ?_⟩
    · by_contra q
      exact Z.fresh (A - 1) (by omega) ((l2 (A - 1) (by omega) (by have := Z.AL; omega)).trans hL)
    · rw [hL, h] at e
      simp only [centreRule] at e
      split_ifs at e with a b d
      exact ⟨a, d⟩
  have hE := Z.LE
  have e : pos ℓ = pos A := by
    funext i
    by_contra q
    obtain ⟨m, m1, m2, m3⟩ := G.cert ℓ h1 h2 i q
    have hs : ¬ SeesOpaque (pos A) m c := fun q => m2 ((inv_cz R Z hold ℓ h1 (by omega)).static m (Or.inr q))
    have hK := (end_cz R Z hold h1 h2 hall le_rfl (by omega)).2 m m1 hs
    have hv : col ℓ m ∈ view (pos ℓ) (col ℓ) c := mem_view.2 ⟨m, m1, sees_swap m3, rfl⟩
    rcases hall _ hv with a | a
    · rw [a] at hK; simp at hK
    · rw [a] at hv; exact hx hv
  rcases le_total t ℓ with q | q
  · funext i; exact G.once t ℓ i t1 q h2 (congrFun e i)
  · exact (static_cz R Z hold h1 h2 hall q t2).trans e

theorem noCentre_hr {x : Col3} {S : Finset Col3} (hold : ∀ x, x = .nf ∨ x = .nx → zz S → (old x S).1 = .nf ∨ (old x S).1 = .nx)
    (hx : ColS x) (hb : back S ∨ zz S) (h : (noCentre old x S).1 = .hr) : Col3.hm ∈ S ∨ Col3.hx ∈ S ∨ Col3.hw ∈ S := by
  rcases hx with rfl | rfl | rfl | rfl <;> simp only [noCentre] at h
  · split_ifs at h with b
    rcases hold .nf (Or.inl rfl) (hb.resolve_left b) with e | e <;> rw [e] at h <;> simp at h
  · split_ifs at h with b
    rcases hold .nx (Or.inr rfl) (hb.resolve_left b) with e | e <;> rw [e] at h <;> simp at h
  · split_ifs at h with b d
    exact d
  · simp [isOld] at h

/-- A Look in a CZ phase that ends in CN, by a robot that does not see `c`. -/
theorem cnLook (R : Run3 old pos col c) (Z : CZPhase old pos col c A L E) (hold : OldKeeps old) (G : CZGeo pos c A L)
    (h : col (L + 1) c = .cn) {ℓ t : ℕ} (h1 : A ≤ ℓ) (h2 : ℓ ≤ L) {p : Fin k} (hp : p ≠ c) (hs : ¬ SeesOpaque (pos A) p c) {r : Col3}
    (hr : LookAt old pos col ℓ t p r) :
    (ColS (col t p) → ColS r ∨ r = .hm ∨ (r = .hr ∧ ∃ l, l ≠ c ∧ ¬ SeesOpaque (pos A) l c ∧
      (col ℓ l = .hm ∨ col ℓ l = .hx ∨ col ℓ l = .hw))) ∧ (col t p = .hr → r = .hr) ∧
      (col t p = .hm ∨ col t p = .hw → r = .hw) := by
  have hE := Z.LE
  have I := inv_cz R Z hold ℓ h1 (by omega)
  have e := hr.eq
  have hst := cn_static R Z hold G h h1 (by omega)
  have old0 : isOld (col ℓ p) = false := by
    rcases I.h p hp hs with (e | e | e | e) | (e | e | e | e) <;> rw [e] <;> rfl
  have hns : ¬ SeesOpaque (pos ℓ) p c := by rw [hst]; exact hs
  rw [rule_none old0 (view_plain' I.pl hns)] at e
  rw [← hr.col_eq le_rfl hr.1]
  obtain ⟨g, g1, g2, g3, g4⟩ := exists_witness (R.inj A) Z.nonLinear hp
  have hg : col ℓ g ∈ view (pos ℓ) (col ℓ) p := mem_view.2 ⟨g, g2, Z.keep R h1 (by omega) g4, rfl⟩
  have zzA : ColA (col ℓ p) → ¬ (back (view (pos ℓ) (col ℓ) p) ∧ ¬ zz (view (pos ℓ) (col ℓ) p)) := fun q q' => q'.2 (by
    rcases I.e p hp hs q g g1 g2 g3 g4 with e | e <;> rw [e] at hg <;> tauto)
  refine ⟨fun hx => ?_, fun hx => ?_, fun hx => ?_⟩
  · have hb : back (view (pos ℓ) (col ℓ) p) ∨ zz (view (pos ℓ) (col ℓ) p) := by
      rcases I.v g g1 g3 with e | e | e <;> rw [e] at hg <;> tauto
    have a := (noCentre_s (hold _) hx hb).1
    rw [← e] at a
    rcases a with a | ⟨a | a, -⟩
    · exact Or.inl a
    · refine Or.inr (Or.inr ⟨a, ?_⟩)
      have key : ∀ y, y = .hm ∨ y = .hx ∨ y = .hw → y ∈ view (pos ℓ) (col ℓ) p → ∃ l, l ≠ c ∧ ¬ SeesOpaque (pos A) l c ∧
          (col ℓ l = .hm ∨ col ℓ l = .hx ∨ col ℓ l = .hw) := by
        rintro y hy hm
        obtain ⟨l, -, -, rfl⟩ := mem_view.1 hm
        have lc : l ≠ c := fun q => by rw [q, Z.cz ℓ h1 h2] at hy; simp at hy
        refine ⟨l, lc, fun q => ?_, hy⟩
        rcases I.v l lc q with e | e | e <;> rw [e] at hy <;> simp at hy
      rcases noCentre_hr (hold _) hx hb (e.symm.trans a) with q | q | q
      · exact key _ (by simp) q
      · exact key _ (by simp) q
      · exact key _ (by simp) q
    · exact Or.inr (Or.inl a)
  · have := zzA (by rw [hx]; simp)
    rw [hx] at e; simp only [noCentre] at e
    rw [ite_eq_right this] at e; exact e
  · have := zzA (by rcases hx with hx | hx <;> rw [hx] <;> simp)
    rcases hx with hx | hx <;> rw [hx] at e <;> simp only [noCentre] at e
    · exact e
    · rw [ite_eq_right this] at e; exact e

/-- **In a CZ phase that ends in CN**: a hidden robot with HR, HW or HX at its end means that a hidden robot hopped, and this one shows
HW. -/
theorem cn_hopped (R : Run3 old pos col c) (Z : CZPhase old pos col c A L E) (hold : OldKeeps old) (G : CZGeo pos c A L)
    (h : col (L + 1) c = .cn) {p : Fin k} (hp : p ≠ c) (hs : ¬ SeesOpaque (pos A) p c) (hd : col (L + 1) p ≠ .hd) :
    ∃ q, q ≠ c ∧ ¬ SeesOpaque (pos A) q c ∧ col (L + 1) q = .hw := by
  have AL := Z.AL
  -- who shows HM or HW goes on doing so
  have stay : ∀ q, q ≠ c → ¬ SeesOpaque (pos A) q c → ∀ u t, A ≤ u → u ≤ t → t ≤ L + 1 → (col u q = .hm ∨ col u q = .hw) →
      (col t q = .hm ∨ col t q = .hw) := by
    intro q hq hqs u t u1 u2
    induction t, u2 using Nat.le_induction with
    | base => exact fun _ a => a
    | succ t t1 ih =>
      intro t2 a
      have b := ih (by omega) a
      rcases R.look t hq with e | ⟨ℓ, hr⟩
      · rw [e]; exact b
      rcases lt_or_ge ℓ A with hl | hl
      · have := Z.hidden q hq hqs
        rw [hr.col_eq hl.le (by omega)] at this
        rcases b with b | b <;> rw [b] at this <;> simp at this
      · exact Or.inr ((cnLook R Z hold G h hl (by have := hr.1; omega) hq hqs hr).2.2 b)
  have J : ∀ t, A ≤ t → t ≤ L + 1 → ∀ p, p ≠ c → ¬ SeesOpaque (pos A) p c → col t p ≠ .hx ∧
      (col t p = .hr ∨ col t p = .hm ∨ col t p = .hw → ∃ q, q ≠ c ∧ ¬ SeesOpaque (pos A) q c ∧ (col t q = .hm ∨ col t q = .hw)) := by
    intro t
    induction t using Nat.strong_induction_on with
    | _ t ih =>
      intro t1 t2 p hp hs
      rcases t1.eq_or_lt with rfl | t3
      · have := Z.hidden p hp hs
        rcases this with e | e | e | e <;> rw [e] <;> simp
      obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
      obtain ⟨a, b⟩ := ih s (by omega) (by omega) (by omega) p hp hs
      have lift : ∀ u, A ≤ u → u ≤ s → (∃ q, q ≠ c ∧ ¬ SeesOpaque (pos A) q c ∧ (col u q = .hm ∨ col u q = .hw)) →
          ∃ q, q ≠ c ∧ ¬ SeesOpaque (pos A) q c ∧ (col (s + 1) q = .hm ∨ col (s + 1) q = .hw) := fun u u1 u2 ⟨q, q1, q2, q3⟩ =>
        ⟨q, q1, q2, stay q q1 q2 u (s + 1) u1 (by omega) t2 q3⟩
      rcases R.look s hp with e | ⟨ℓ, hr⟩
      · rw [e]; exact ⟨a, fun q => lift s (by omega) le_rfl (b q)⟩
      rcases lt_or_ge ℓ A with hl | hl
      · have hm := hr.mono hl.le (by omega : A ≤ s)
        have := ((Z.pend ℓ hl p hp hm.2.1).2 hs).1
        rw [← hm.2.2] at this
        rcases this with e | e | e | e <;> rw [e] <;> simp
      · obtain ⟨d, f, g⟩ := cnLook R Z hold G h hl (by have := hr.1; omega) hp hs hr
        rcases (inv_cz R Z hold s (by omega) (by omega)).h p hp hs with q | q
        · rcases d q with d | d | ⟨d, l, l1, l2, l3⟩
          · rcases d with e | e | e | e <;> rw [e] <;> simp
          · exact ⟨by rw [d]; simp, fun _ => ⟨p, hp, hs, Or.inl d⟩⟩
          · refine ⟨by rw [d]; simp, fun _ => lift ℓ hl hr.1 ?_⟩
            have hne := (ih ℓ (by have := hr.1; omega) hl (by have := hr.1; omega) l l1 l2).1
            exact ⟨l, l1, l2, l3.elim Or.inl fun q => q.elim (fun q => absurd q hne) Or.inr⟩
        · rcases q with q | q | q | q
          · exact ⟨by rw [g (Or.inl q)]; simp, fun _ => ⟨p, hp, hs, Or.inr (g (Or.inl q))⟩⟩
          · exact ⟨by rw [f q]; simp, fun _ => lift s (by omega) le_rfl (b (Or.inl q))⟩
          · exact ⟨by rw [g (Or.inr q)]; simp, fun _ => ⟨p, hp, hs, Or.inr (g (Or.inr q))⟩⟩
          · exact absurd q a
  obtain ⟨ℓc, c1, c2, hall, -⟩ := centre_look R Z
  have hK := (end_cz R Z hold c1 c2 hall (by omega : ℓc ≤ L + 1) le_rfl).2
  obtain ⟨a, b⟩ := J (L + 1) (by omega) le_rfl p hp hs
  obtain ⟨q, q1, q2, q3⟩ := b (by
    rcases hK p hp hs with e | e | e | e
    · exact Or.inl e
    · exact Or.inr (Or.inr e)
    · exact absurd e a
    · exact absurd e hd)
  refine ⟨q, q1, q2, q3.resolve_left fun e => ?_⟩
  have := hK q q1 q2
  rw [e] at this; simp at this

/-- A Look before the end of CZ that is still pending after it, by a robot that saw `c`: ZF stays. -/
theorem lateLookV (R : Run3 old pos col c) (Z : CZPhase old pos col c A L E) (hold : OldKeeps old) {ℓ t : ℕ} (h1 : ℓ < L + 1)
    (h2 : L + 1 ≤ t) {i : Fin k} (hi : i ≠ c) (hs : SeesOpaque (pos A) i c) {r : Col3} (hr : LookAt old pos col ℓ t i r) :
    col t i = .zf ∧ r = .zf := by
  have AL := Z.AL
  obtain ⟨ℓc, c1, c2, hall, -⟩ := centre_look R Z
  have hB := (end_cz R Z hold c1 c2 hall (by omega : ℓc ≤ L + 1) le_rfl).1 i hi hs
  have hx : col t i = .zf := (hr.col_eq h1.le h2).symm.trans hB
  refine ⟨hx, ?_⟩
  rcases lt_or_ge ℓ A with hA | hA
  · have := (hr.col_eq hA.le (by omega)).symm.trans (Z.seers i hi hs)
    rw [hx] at this; simp at this
  · have e := hr.eq
    rw [lookV R Z (inv_cz R Z hold ℓ hA (by omega)) hA (by omega) hi hs, hr.col_eq le_rfl hr.1, hx] at e
    rw [e]; simp [atCZ]

/-- HD, taken by a robot that does not see `c` after CZ, stays until the end of the C1. -/
theorem hd_after (R : Run3 old pos col c) (Z : CZPhase old pos col c A L E) (hold : OldKeeps old) {p : Fin k} (hp : p ≠ c)
    (hs : ¬ SeesOpaque (pos (L + 1)) p c) {u t : ℕ} (h1 : L + 1 ≤ u) (h2 : u ≤ t) (h3 : t ≤ E + 1) (h : col u p = .hd) :
    col t p = .hd := by
  induction t, h2 using Nat.le_induction with
  | base => exact h
  | succ t t1 ih =>
    have hx := ih (by omega)
    rcases R.look t hp with e | ⟨ℓ, hr⟩
    · exact e.trans hx
    · exact (lateLook R Z hold (by have := hr.1; omega) (by omega) hp hs hr).2.2 hx

/-- **A restart from CN pays with a new HD robot.**  `c` shows CZ from `A` to `L`, CN from `L+1` to `N`, C1 from `N+1` to `E`.  Then nobody
has moved, and some hidden robot that did not show HD at the beginning of CZ shows HD when this C1 ends. -/
theorem cn_new_dead (R : Run3 old pos col c) (Z : CZPhase old pos col c A L E) (hold : OldKeeps old) (G : CZGeo pos c A L) {N : ℕ}
    (h1 : L + 1 ≤ N) (h2 : N < E) (hcn : ∀ u, L + 1 ≤ u → u ≤ N → col u c = .cn) (hc0 : ∀ u, N + 1 ≤ u → u ≤ E → col u c = .c 0)
    (leave : col (E + 1) c ≠ .c 0) : pos (E + 1) = pos A ∧
      ∃ q, q ≠ c ∧ ¬ SeesOpaque (pos A) q c ∧ col A q ≠ .hd ∧ col (E + 1) q = .hd := by
  have AL := Z.AL
  have hc := hcn (L + 1) le_rfl h1
  have sA := cn_static R Z hold G hc (by omega : A ≤ L + 1) le_rfl
  have st : ∀ t, L + 1 ≤ t → t ≤ E → pos t = pos A := fun t t1 t2 => ((static_after R Z hold t1 t2).1).trans sA
  have stE : pos (E + 1) = pos A := by
    rw [← st E (by omega) le_rfl]
    funext i
    exact R.move E i ((static_after R Z hold (t := E) (by omega) le_rfl).2 i)
  refine ⟨stE, ?_⟩
  have hL1 : ∀ p, ¬ SeesOpaque (pos A) p c → ¬ SeesOpaque (pos (L + 1)) p c := fun p hp => by rwa [sA]
  obtain ⟨ℓc, c1, c2, hall, -⟩ := centre_look R Z
  obtain ⟨zf, hK⟩ := end_cz R Z hold c1 c2 hall (by omega : ℓc ≤ L + 1) le_rfl
  -- the Look with which `c` leaves CN
  obtain ⟨n, n1, n2, nall, nvb⟩ : ∃ n, L + 1 ≤ n ∧ n ≤ N ∧ (∀ y ∈ view (pos n) (col n) c, y = .vb ∨ y = .zg) ∧
      Col3.vb ∈ view (pos n) (col n) c := by
    have hN := hcn N h1 le_rfl
    have hN1 := hc0 (N + 1) le_rfl h2
    rcases R.centre N with e | ⟨nf, ℓ, l1, l2, e⟩
    · rw [hN, hN1] at e; simp at e
    refine ⟨ℓ, ?_, l1, ?_⟩
    · by_contra q
      have := (l2 L (by omega) (by omega)).trans hN
      rw [Z.cz L AL le_rfl] at this; simp at this
    · rw [hN, hN1] at e
      simp only [centreRule] at e
      split_ifs at e with a b
      exact ⟨a, b⟩
  -- a Look at CN by a robot that sees `c`
  have look : ∀ ℓ i, L + 1 ≤ ℓ → ℓ ≤ N → i ≠ c → SeesOpaque (pos A) i c → ∀ t r, LookAt old pos col ℓ t i r →
      r = (atCN (col ℓ i) (view (pos ℓ) (col ℓ) i)).1 := by
    intro ℓ i a b hi hs t r hr
    have I := inv_after R Z hold ℓ a (by omega)
    rw [hr.eq, rule_cn (by rcases I.v i hi hs with e | e | e | e <;> rw [e] <;> rfl) (view_plain i I.pl (hcn ℓ a b))
      (mem_view.2 ⟨c, hi.symm, by rw [st ℓ a (by omega)]; exact hs, hcn ℓ a b⟩)]
  -- some hidden robot does not show HD when CZ ends
  obtain ⟨p, p1, p2, p3⟩ : ∃ p, p ≠ c ∧ ¬ SeesOpaque (pos A) p c ∧ col (L + 1) p ≠ .hd := by
    by_contra hn
    push Not at hn
    have hd : ∀ t, L + 1 ≤ t → t ≤ N → ∀ p, p ≠ c → ¬ SeesOpaque (pos A) p c → col t p = .hd := fun t t1 t2 p hp hs =>
      hd_after R Z hold hp (hL1 p hs) le_rfl t1 (by omega) (hn p hp hs)
    have key : ∀ t, L + 1 ≤ t → t ≤ N → ∀ i, i ≠ c → SeesOpaque (pos A) i c → ColZ (col t i) := by
      intro t
      induction t using Nat.strong_induction_on with
      | _ t ih =>
        intro t1 t2 i hi hs
        rcases t1.eq_or_lt with rfl | t3
        · exact Or.inr (zf i hi hs)
        obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
        rcases R.look s hi with e | ⟨ℓ, hr⟩
        · rw [e]; exact ih s (by omega) (by omega) (by omega) i hi hs
        rcases lt_or_ge ℓ (L + 1) with hl | hl
        · exact Or.inr (lateLookV R Z hold hl (by omega) hi hs hr).2
        · have := hr.1
          have IH := ih ℓ (by omega) hl (by omega)
          rw [look ℓ i hl (by omega) hi hs _ _ hr]
          have nm : ∀ y ∈ view (pos ℓ) (col ℓ) i, y = .cn ∨ y = .hd ∨ ColZ y := by
            intro y hy
            obtain ⟨l, -, -, rfl⟩ := mem_view.1 hy
            by_cases lc : l = c
            · left; rw [lc]; exact hcn ℓ hl (by omega)
            by_cases ls : SeesOpaque (pos A) l c
            · exact Or.inr (Or.inr (IH l lc ls))
            · exact Or.inr (Or.inl (hd ℓ hl (by omega) l lc ls))
          rcases IH i hi hs with e | e <;> rw [e] <;> simp only [atCN]
          · simp
          · rw [ite_eq_right]
            · simp
            · rintro (q | q | q | q | q | q | q) <;> have := nm _ q <;> simp at this
    obtain ⟨g, g1, g2, g3⟩ := mem_view.1 nvb
    have := key n n1 n2 g g1 (by rw [← st n n1 (by omega)]; exact sees_swap g2)
    rw [g3] at this; simp at this
  obtain ⟨q, q1, q2, q3⟩ := cn_hopped R Z hold G hc p1 p2 p3
  -- until this robot takes HD, the robots that see it and `c` show ZF or VB, after CN only VB
  have K : ∀ t, L + 1 ≤ t → t ≤ E → col t q = .hd ∨ (col t q = .hw ∧ ∀ g, g ≠ c → g ≠ q → SeesOpaque (pos A) g c →
      SeesOpaque (pos A) q g → (col t g = .zf ∧ t ≤ N) ∨ col t g = .vb) := by
    intro t
    induction t using Nat.strong_induction_on with
    | _ t ih =>
      intro t1 t2
      rcases t1.eq_or_lt with rfl | t3
      · exact Or.inr ⟨q3, fun g g1 _ g3 _ => Or.inl ⟨zf g g1 g3, h1⟩⟩
      obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
      rcases ih s (by omega) (by omega) (by omega) with a | ⟨a, b⟩
      · exact Or.inl (hd_after R Z hold q1 (hL1 q q2) (by omega) (Nat.le_succ s) (by omega) a)
      have hw : ∀ u, L + 1 ≤ u → u ≤ s → col u q = .hw := fun u u1 u2 =>
        ((ih u (by omega) u1 (by omega)).resolve_left fun e => by
          have := hd_after R Z hold q1 (hL1 q q2) u1 u2 (by omega) e
          rw [a] at this; simp at this).1
      by_cases hq : col (s + 1) q = .hd
      · exact Or.inl hq
      refine Or.inr ⟨?_, fun g g1 g2 g3 g4 => ?_⟩
      · rcases R.look s q1 with e | ⟨ℓ, hr⟩
        · exact e.trans a
        have hl1 := hr.1
        rcases lt_or_ge ℓ (L + 1) with hl | hl
        · have hA : A ≤ ℓ := by
            by_contra hA
            have := Z.hidden q q1 q2
            rw [hr.col_eq (by omega) (by omega), a] at this
            simp at this
          exact (cnLook R Z hold G hc hA (by omega) q1 q2 hr).2.2 (Or.inr a)
        · have I := inv_after R Z hold ℓ hl (by omega)
          have e := hr.eq
          have hns : ¬ SeesOpaque (pos ℓ) q c := by rw [st ℓ hl (by omega)]; exact q2
          have hwl := hw ℓ hl hl1
          rw [hwl, rule_none rfl (view_plain' I.pl hns)] at e
          simp only [noCentre] at e
          have nva : Col3.va ∉ view (pos ℓ) (col ℓ) q := fun hm => by
            obtain ⟨l, l1, l2, l3⟩ := mem_view.1 hm
            have lc : l ≠ c := fun e => hns (e ▸ l2)
            by_cases ls : SeesOpaque (pos A) l c
            · rcases ih ℓ (by omega) hl (by omega) with d | ⟨-, d⟩
              · rw [hwl] at d; simp at d
              · rcases d l lc l1 ls (by rw [← st ℓ hl (by omega)]; exact l2) with d | d
                · rw [l3] at d; simp at d
                · rw [l3] at d; simp at d
            · exact hL1 l ls (I.va l lc ls l3)
          rw [ite_eq_right nva] at e
          split_ifs at e with d
          · exact absurd e hq
          · exact e
      · have hB : N < s + 1 → col (s + 1) g ≠ .zf := fun hs e => by
          have hn : col n g = .vb := by
            have hv := nall _ (mem_view.2 ⟨g, g1, by rw [st n n1 (by omega)]; exact sees_swap g3, rfl⟩)
            rcases ih n (by omega) n1 (by omega) with d | ⟨-, d⟩
            · have := hw n n1 (by omega); rw [d] at this; simp at this
            · rcases d g g1 g2 g3 g4 with d | d
              · rw [d.1] at hv; simp at hv
              · exact d
          have := (inv_after R Z hold (s + 1) (by omega) t2).mono g g1 g3 n n1 (by omega) (Or.inl hn)
          rw [e] at this; simp at this
        have main : col (s + 1) g = .zf ∨ col (s + 1) g = .vb := by
          have b' : col s g = .zf ∨ col s g = .vb := (b g g1 g2 g3 g4).imp_left And.left
          rcases R.look s g1 with e | ⟨ℓ, hr⟩
          · rw [e]; exact b'
          have hl1 := hr.1
          rcases lt_or_ge ℓ (L + 1) with hl | hl
          · exact Or.inl (lateLookV R Z hold hl (by omega) g1 g3 hr).2
          have hqv : Col3.hw ∈ view (pos ℓ) (col ℓ) g :=
            mem_view.2 ⟨q, g2.symm, by rw [st ℓ hl (by omega)]; exact sees_swap g4, hw ℓ hl hl1⟩
          rw [← hr.col_eq le_rfl hl1] at b'
          rcases le_or_gt ℓ N with hN | hN
          · rw [look ℓ g hl hN g1 g3 _ _ hr]
            rcases b' with b' | b' <;> rw [b'] <;> simp only [atCN]
            · rw [ite_eq_left (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hqv))))))]; simp
            · simp
          · have I := inv_after R Z hold ℓ hl (by omega)
            have hv : col ℓ g = .vb := by
              rcases ih ℓ (by omega) hl (by omega) with d | ⟨-, d⟩
              · have := hw ℓ hl hl1; rw [d] at this; simp at this
              · exact (d g g1 g2 g3 g4).resolve_left fun d => by omega
            have hcc := hc0 ℓ (by omega) (by omega)
            have e := hr.eq
            rw [hv, rule_c0 rfl (view_plain g I.pl hcc)
              (mem_view.2 ⟨c, g1.symm, by rw [st ℓ hl (by omega)]; exact g3, hcc⟩)] at e
            right
            rw [e]
            simp [atC, done3, hqv]
        rcases main with e | e
        · refine Or.inl ⟨e, ?_⟩
          by_contra hN
          exact hB (by omega) e
        · exact Or.inr e
  refine ⟨q, q1, q2, fun e => ?_, ?_⟩
  · have : ∀ t, A ≤ t → t ≤ L + 1 → col t q = .hd := by
      intro t t1
      induction t, t1 using Nat.le_induction with
      | base => exact fun _ => e
      | succ t t1 ih =>
        intro t2
        have hx := ih (by omega)
        exact ((stepH R Z hold t1 (by omega) (fun u u1 u2 => inv_cz R Z hold u u1 (by omega)) q1 q2).1 (by rw [hx]; simp)).2 hx
    have := this (L + 1) (by omega) le_rfl
    rw [q3] at this; simp at this
  · -- `c` leaves C1 only when the witness shows VA
    obtain ⟨m, m1, m2, mall⟩ : ∃ ℓ, N + 1 ≤ ℓ ∧ ℓ ≤ E ∧ ∀ y ∈ view (pos ℓ) (col ℓ) c, y = .va := by
      obtain ⟨ℓ, l1, l2, l3, -⟩ := leave_look R (j := 0) (T := N + 1) (M := E) (by omega) hc0
        (fun u hu => by obtain rfl : u = N := by omega
                        rw [hcn u h1 le_rfl]; simp) leave
      refine ⟨ℓ, l1, l2, fun y hy => ?_⟩
      rcases l3 y hy with d | ⟨d, -⟩
      · exact d
      · simp at d
    obtain ⟨g, g1, g2, g3, g4⟩ := exists_witness (R.inj A) Z.nonLinear q1
    have hv := mall _ (mem_view.2 ⟨g, g1, by rw [st m (by omega) m2]; exact sees_swap g3, rfl⟩)
    refine hd_after R Z hold q1 (hL1 q q2) (by omega : L + 1 ≤ m) (by omega) le_rfl ?_
    rcases K m (by omega) m2 with d | ⟨-, d⟩
    · exact d
    · rcases d g g1 g2 g3 g4 with d | d
      · omega
      · rw [hv] at d; simp at d

/-! ## HD is kept until the robot sees `c` -/

theorem level_hd (R : Run3 old pos col c) (P : LevelPhase old pos col c j T M) {i : Fin k} (hi : i ≠ c)
    (hs : ¬ SeesOpaque (pos T) i c) (hd : col T i = .hd) (hs' : ¬ SeesOpaque (pos (M + 1)) i c) : col (M + 1) i = .hd := by
  have TM := P.TM
  have key : ∀ t, T ≤ t → t ≤ M + 1 → col t i = .hd := by
    intro t t1
    induction t, t1 using Nat.le_induction with
    | base => exact fun _ => hd
    | succ t t1 ih =>
      intro t2
      have hx := ih (by omega)
      rcases R.look t hi with e | ⟨ℓ, hr⟩
      · exact e.trans hx
      have hl1 := hr.1
      rcases lt_or_ge ℓ T with hl | hl
      · exact (P.start.pendO ℓ hl i _ hi hs (hr.mono hl.le t1)).2.2 hd
      · refine ((levelLookO R P (level_inv R P ℓ hl (by omega)) hl (by omega) hi hs hr).2 hx).resolve_right fun hsee => hs' ?_
        have st := fun u u1 u2 => (level_inv R P u u1 u2).static
        exact P.geo.stay R.inj hl (by omega) le_rfl hi (st ℓ hl (by omega) i (Or.inr hs)) (st _ (by omega) le_rfl i (Or.inr hs))
          (st ℓ hl (by omega) c (Or.inl rfl)) (st _ (by omega) le_rfl c (Or.inl rfl)) hsee
  exact key _ (by omega) le_rfl

theorem c1_hd (R : Run3 old pos col c) (hold : OldClean old) (P : C1Phase old pos col c T M) {i : Fin k} (hi : i ≠ c)
    (hs : ¬ SeesOpaque (pos T) i c) (hd : col T i = .hd) : col (M + 1) i = .hd := by
  have TM := P.TM
  have key : ∀ t, T ≤ t → t ≤ M + 1 → col t i = .hd := by
    intro t t1
    induction t, t1 using Nat.le_induction with
    | base => exact fun _ => hd
    | succ t t1 ih =>
      intro t2
      have hx := ih (by omega)
      rcases R.look t hi with e | ⟨ℓ, hr⟩
      · exact e.trans hx
      have hl1 := hr.1
      rcases lt_or_ge ℓ T with hl | hl
      · exact ((P.pend ℓ hl i _ hi (hr.mono hl.le t1)).2 (Or.inr hd)).2 hs hd
      · exact (((c1Look R hold P (c1_inv R hold P ℓ hl (by omega)) hl (by omega) hi hr).2 hs).2 (Or.inr hx)).trans hx
  exact key _ (by omega) le_rfl

theorem cz_hd (R : Run3 old pos col c) (Z : CZPhase old pos col c A L E) (hold : OldKeeps old) {i : Fin k} (hi : i ≠ c)
    (hs : ¬ SeesOpaque (pos A) i c) (hd : col A i = .hd) (hs' : ¬ SeesOpaque (pos (L + 1)) i c) : col (E + 1) i = .hd := by
  have AL := Z.AL
  have LE := Z.LE
  have key : ∀ t, A ≤ t → t ≤ L + 1 → col t i = .hd := by
    intro t t1
    induction t, t1 using Nat.le_induction with
    | base => exact fun _ => hd
    | succ t t1 ih =>
      intro t2
      have hx := ih (by omega)
      exact ((stepH R Z hold t1 (by omega) (fun u u1 u2 => inv_cz R Z hold u u1 (by omega)) hi hs).1 (by rw [hx]; simp)).2 hx
  exact hd_after R Z hold hi hs' le_rfl (by omega) le_rfl (key _ (by omega) le_rfl)

theorem cz_pos_end (R : Run3 old pos col c) (Z : CZPhase old pos col c A L E) (hold : OldKeeps old) : pos (E + 1) = pos (L + 1) := by
  have LE := Z.LE
  rw [← (static_after R Z hold (t := E) (by omega) le_rfl).1]
  funext i
  exact R.move E i ((static_after R Z hold (t := E) (by omega) le_rfl).2 i)

/-- The CN and C1 after CZ may be made longer: nobody moves in them. -/
theorem cz_extend (R : Run3 old pos col c) (hold : OldKeeps old) (Z : CZPhase old pos col c A L (L + 1)) {E : ℕ} (h1 : L + 1 ≤ E)
    (after : ∀ u, L < u → u ≤ E → col u c = .cn ∨ col u c = .c 0) : CZPhase old pos col c A L E := by
  induction E, h1 using Nat.le_induction with
  | base => exact Z
  | succ E h1 ih =>
    have Z' := ih fun u u1 u2 => after u u1 (by omega)
    refine ⟨Z'.AL, by omega, Z'.cz, Z'.fresh, after, Z'.seers, Z'.hidden, Z'.pend, fun t t1 t2 => ?_, Z'.nonLinear⟩
    rcases Nat.le_succ_iff.1 t2 with t3 | rfl
    · exact Z'.block t t1 t3
    · rw [cz_pos_end R Z' hold]; exact Z.block _ (by have := Z.AL; omega) le_rfl

/-! ## At most `2 N` restarts -/

/-- **The geometry asked of the whole run**: the team is never on a line; every level C2, C3, C4 obeys `LevelGeo`; every CZ phase makes no
new block and obeys `CZGeo`.  Not shown for a program. -/
structure RunGeo (pos : ℕ → Config k) (col : ℕ → Fin k → Col3) (c : Fin k) : Prop where
  nonLinear : ∀ t, NonLinear (pos t)
  level : ∀ (j : Fin 4) (T M : ℕ), 0 < (j : ℕ) → T ≤ M → (∀ u, T ≤ u → u ≤ M → col u c = .c j) → (∀ u, u + 1 = T → col u c ≠ .c j) →
    LevelGeo pos c T (M + 1)
  cz : ∀ A L : ℕ, A ≤ L → (∀ u, A ≤ u → u ≤ L → col u c = .cz) → (∀ u, u + 1 = A → col u c ≠ .cz) →
    (∀ t, A ≤ t → t ≤ L + 1 → NoNewBlock (pos A) (pos t)) ∧ CZGeo pos c A L

open scoped Classical in
/-- The weight of a robot: 2 if it sees `c`, 1 if it does not and shows HD, else 0. -/
noncomputable def wt (pos : ℕ → Config k) (col : ℕ → Fin k → Col3) (c : Fin k) (t : ℕ) (i : Fin k) : ℕ :=
  if SeesOpaque (pos t) i c then 2 else if col t i = .hd then 1 else 0

/-- The weight of the team. -/
noncomputable def mu (pos : ℕ → Config k) (col : ℕ → Fin k → Col3) (c : Fin k) (t : ℕ) : ℕ := ∑ i ∈ Finset.univ.erase c, wt pos col c t i

theorem mu_le (t : ℕ) : mu pos col c t ≤ 2 * (k - 1) := by
  have h := Finset.sum_le_card_nsmul (Finset.univ.erase c) (wt pos col c t) 2 fun i _ => by unfold wt; split_ifs <;> omega
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h
  exact h.trans (le_of_eq (mul_comm _ _))

theorem wt_le {t t' : ℕ} {i : Fin k} (h1 : SeesOpaque (pos t) i c → SeesOpaque (pos t') i c)
    (h2 : ¬ SeesOpaque (pos t) i c → col t i = .hd → ¬ SeesOpaque (pos t') i c → col t' i = .hd) : wt pos col c t i ≤ wt pos col c t' i := by
  unfold wt
  by_cases a : SeesOpaque (pos t) i c
  · rw [ite_eq_left a, ite_eq_left (h1 a)]
  · rw [ite_eq_right a]
    by_cases b : SeesOpaque (pos t') i c
    · rw [ite_eq_left b]; split_ifs <;> omega
    · rw [ite_eq_right b]
      by_cases d : col t i = .hd
      · rw [ite_eq_left d, ite_eq_left (h2 a d b)]
      · rw [ite_eq_right d]; omega

theorem mu_mono {t t' : ℕ} (h : ∀ i, i ≠ c → wt pos col c t i ≤ wt pos col c t' i) : mu pos col c t ≤ mu pos col c t' :=
  Finset.sum_le_sum fun i hi => h i (Finset.ne_of_mem_erase hi)

theorem mu_lt {t t' : ℕ} (h : ∀ i, i ≠ c → wt pos col c t i ≤ wt pos col c t' i) {p : Fin k} (hp : p ≠ c)
    (h' : wt pos col c t p < wt pos col c t' p) : mu pos col c t < mu pos col c t' :=
  Finset.sum_lt_sum (fun i hi => h i (Finset.ne_of_mem_erase hi)) ⟨p, Finset.mem_erase.2 ⟨hp, Finset.mem_univ _⟩, h'⟩

theorem wt_gain {t t' : ℕ} {p : Fin k} (h1 : ¬ SeesOpaque (pos t) p c) (h2 : SeesOpaque (pos t') p c) :
    wt pos col c t p < wt pos col c t' p := by
  unfold wt; rw [ite_eq_right h1, ite_eq_left h2]; split_ifs <;> omega

/-- From time `T` on there are at most `n` restarts. -/
def Few (col : ℕ → Fin k → Col3) (c : Fin k) (T n : ℕ) : Prop := (restarts col c ∩ Set.Ici T).encard ≤ (n : ℕ∞)

theorem few_skip {T' n : ℕ} (h : ∀ t, T ≤ t → t < T' → t ∉ restarts col c) (h' : Few col c T' n) : Few col c T n := by
  have sub : restarts col c ∩ Set.Ici T ⊆ restarts col c ∩ Set.Ici T' := fun t ht => by
    refine ⟨ht.1, ?_⟩
    by_contra q
    exact h t ht.2 (not_le.1 q) ht.1
  exact le_trans (Set.encard_le_encard sub) h'

theorem few_none {n : ℕ} (h : ∀ t, T ≤ t → t ∉ restarts col c) : Few col c T n := by
  unfold Few
  rw [Set.eq_empty_of_forall_notMem fun t (ht : t ∈ restarts col c ∩ Set.Ici T) => h t ht.2 ht.1, Set.encard_empty]
  exact zero_le

theorem few_succ {n : ℕ} (h : Few col c (T + 1) n) : Few col c T (n + 1) := by
  unfold Few at h ⊢
  have sub : restarts col c ∩ Set.Ici T ⊆ insert T (restarts col c ∩ Set.Ici (T + 1)) := fun t ht => by
    rcases (Set.mem_Ici.1 ht.2).eq_or_lt with e | e
    · exact Or.inl e.symm
    · exact Or.inr ⟨ht.1, e⟩
  refine (Set.encard_le_encard sub).trans ((Set.encard_insert_le _ _).trans ?_)
  push_cast
  exact add_le_add_left h 1

theorem not_restart_to {t : ℕ} (h : col (t + 1) c ≠ .c 0) : t ∉ restarts col c := fun q => h q.1

theorem not_restart_from {t : ℕ} (h : col t c = .c 0 ∨ col t c = .e 0 ∨ col t c = .ce) : t ∉ restarts col c := by
  rintro ⟨-, q | q | ⟨j, j0, q⟩⟩ <;> rcases h with h | h | h <;> rw [h] at q <;> simp at q
  exact j0 q.symm

theorem hold_or_leave {x : Col3} (hx : col T c = x) : (∀ u, T ≤ u → col u c = x) ∨
    ∃ M, T ≤ M ∧ (∀ u, T ≤ u → u ≤ M → col u c = x) ∧ col (M + 1) c ≠ x := by
  classical
  by_cases h : ∀ u, T ≤ u → col u c = x
  · exact Or.inl h
  push Not at h
  obtain ⟨a, b⟩ := Nat.find_spec h
  have hm : ∀ u, T ≤ u → u < Nat.find h → col u c = x := fun u u1 u2 => by
    by_contra q
    exact Nat.find_min h u2 ⟨u1, q⟩
  have hne : Nat.find h ≠ T := fun e => b (by rw [e]; exact hx)
  refine Or.inr ⟨Nat.find h - 1, by omega, fun u u1 u2 => hm u u1 (by omega), ?_⟩
  rw [show Nat.find h - 1 + 1 = Nat.find h by omega]; exact b

/-- E0 and CE are final. -/
theorem few_final (R : Run3 old pos col c) {x : Col3} (hx : x = .e 0 ∨ x = .ce) (h : col T c = x) (n : ℕ) : Few col c T n := by
  have key : ∀ t, T ≤ t → col t c = x := by
    intro t t1
    induction t, t1 using Nat.le_induction with
    | base => exact h
    | succ t t1 ih =>
      rcases R.centre t with e | ⟨nf, ℓ, -, -, e⟩
      · exact e.trans ih
      · rw [ih] at e; rcases hx with rfl | rfl <;> exact e
  refine few_none fun t t1 => not_restart_from ?_
  rw [key t t1]; exact Or.inr hx

/-- After a restart: enough is a bound from the end of the C1 on. -/
theorem few_after (r n : ℕ) (h0 : col (r + 1) c = .c 0) (H : ∀ E, r + 1 ≤ E → (∀ u, r + 1 ≤ u → u ≤ E → col u c = .c 0) →
    col (E + 1) c ≠ .c 0 → Few col c (E + 1) n) : Few col c r (n + 1) := by
  refine few_succ ?_
  rcases hold_or_leave h0 with h | ⟨E, e1, e2, e3⟩
  · exact few_none fun t t1 => not_restart_from (Or.inl (h t t1))
  · exact few_skip (fun t t1 t2 => not_restart_from (Or.inl (e2 t t1 (by omega)))) (H E e1 e2 e3)

theorem c1_exit (R : Run3 old pos col c) (TM : T ≤ M) (lev : ∀ u, T ≤ u → u ≤ M → col u c = .c 0)
    (fresh : ∀ u, u + 1 = T → col u c ≠ .c 0) (leave : col (M + 1) c ≠ .c 0) : col (M + 1) c = .e 0 ∨ col (M + 1) c = .c 1 := by
  obtain ⟨_, _, _, _, h | h | h⟩ := leave_look R TM lev fresh leave
  · exact Or.inl h
  · exact absurd h.1 leave
  · right; rw [h.2]; decide

/-- `T` is the first time of a level Cj, in the state asked for. -/
def Beg (old : Col3 → Finset Col3 → Col3 × Hop3) (pos : ℕ → Config k) (col : ℕ → Fin k → Col3) (c : Fin k) (j : Fin 4) (T : ℕ) : Prop :=
  LevelStart old pos col c j T ∧ col T c = .c j ∧ ∀ u, u + 1 = T → col u c ≠ .c j

/-- One level, for the count: a restart at its end is paid by the weight. -/
theorem few_level (R : Run3 old pos col c) (hold : OldClean old) (G : RunGeo pos col c) {n : ℕ}
    (Q : ∀ B, Beg old pos col c 1 B → 2 * (k - 1) < mu pos col c B + n → Few col c B n) (hj : 0 < (j : ℕ))
    (B : Beg old pos col c j T) (hm : 2 * (k - 1) < mu pos col c T + (n + 1))
    (next : ∀ M, LevelPhase old pos col c j T M → (col (M + 1) c = if (j : ℕ) = 3 then .cz else .c (j + 1)) →
      mu pos col c T ≤ mu pos col c (M + 1) → Few col c (M + 1) (n + 1)) : Few col c T (n + 1) := by
  obtain ⟨B1, B2, B3⟩ := B
  have j0 : (Col3.c j) ≠ .c 0 := fun q => by
    simp only [Col3.c.injEq] at q; rw [q] at hj; simp at hj
  rcases hold_or_leave B2 with h | ⟨M, e1, e2, e3⟩
  · exact few_none fun t t1 => not_restart_to (by rw [h (t + 1) (by omega)]; exact j0)
  have P : LevelPhase old pos col c j T M := ⟨hj, e1, e2, B3, e3, B1, G.level j T M hj e1 e2 B3⟩
  have A := (level_after R P).1
  have le : ∀ i, i ≠ c → wt pos col c T i ≤ wt pos col c (M + 1) i := fun i hi =>
    wt_le (fun q => (A i hi q).1) (level_hd R P hi)
  refine few_skip (T' := M) (fun t t1 t2 => not_restart_to (by rw [e2 (t + 1) (by omega) (by omega)]; exact j0)) ?_
  have one : col (M + 1) c ≠ .c 0 → M ∉ restarts col c := not_restart_to
  obtain ⟨_, _, _, _, h | h | h⟩ := leave_look R e1 e2 B3 e3
  · exact few_skip (T' := M + 1) (fun t t1 t2 => by obtain rfl : t = M := by omega
                                                    exact one (by rw [h]; simp)) (few_final R (Or.inl rfl) h _)
  · obtain ⟨p, p1, p2, p3⟩ := level_restart_gain R P h.1
    refine few_after M n h.1 fun E a b d => ?_
    have C := c1Phase_of_level R P a b d (G.nonLinear _)
    have st := (c1_static R hold C (t := E + 1) (by omega) le_rfl).1
    rcases c1_exit R a b (fun u hu => by obtain rfl : u = M := by omega
                                         rw [e2 u e1 le_rfl]; exact j0) d with q | q
    · exact few_final R (Or.inl rfl) q _
    · refine Q (E + 1) ⟨levelStart_of_c1 R hold C, q, fun u hu => ?_⟩ ?_
      · obtain rfl : u = E := by omega
        rw [b u a le_rfl]; simp
      · have := mu_lt (t' := E + 1) (fun i hi => (le i hi).trans (wt_le (fun q => by rw [st]; exact q)
          fun q q' _ => c1_hd R hold C hi q q')) p1 (wt_gain p2 (by rw [st]; exact p3))
        omega
  · refine few_skip (T' := M + 1) (fun t t1 t2 => ?_) (next M P h.2 (mu_mono le))
    obtain rfl : t = M := by omega
    refine one ?_
    rw [h.2]
    have : ∀ j : Fin 4, 0 < (j : ℕ) → (if (j : ℕ) = 3 then Col3.cz else .c (j + 1)) ≠ .c 0 := by decide
    exact this j hj

/-- A CZ phase and the CN after it, for the count. -/
theorem few_cz (R : Run3 old pos col c) (hold' : OldKeeps old) (G : RunGeo pos col c) {n : ℕ}
    (Q : ∀ B, Beg old pos col c 1 B → 2 * (k - 1) < mu pos col c B + n → Few col c B n) (P : LevelPhase old pos col c 3 T M)
    (h : col (M + 1) c = .cz) (hm : 2 * (k - 1) < mu pos col c (M + 1) + (n + 1)) : Few col c (M + 1) (n + 1) := by
  have fr : ∀ u, u + 1 = M + 1 → col u c ≠ .cz := fun u hu => by
    obtain rfl : u = M := by omega
    rw [P.lev u P.TM le_rfl]; simp
  rcases hold_or_leave h with a | ⟨L, l1, l2, l3⟩
  · exact few_none fun t t1 => not_restart_to (by rw [a (t + 1) (by omega)]; simp)
  obtain ⟨g1, g2⟩ := G.cz (M + 1) L l1 l2 fr
  have build : ∀ E, L + 1 ≤ E → (∀ u, L < u → u ≤ E → col u c = .cn ∨ col u c = .c 0) → CZPhase old pos col c (M + 1) L E :=
    fun E e1 e2 => cz_extend R hold' (czPhase_of_level R P l1 (Nat.lt_succ_self L) l2 (fun u u1 u2 => e2 u u1 (by omega)) g1
      (G.nonLinear _)) e1 e2
  -- what happens after a restart, at time `r`
  have fin : ∀ r E, L ≤ r → r + 1 ≤ E → (∀ u, L < u → u ≤ r → col u c = .cn) → (∀ u, r + 1 ≤ u → u ≤ E → col u c = .c 0) →
      col (E + 1) c ≠ .c 0 → (∀ Z : CZPhase old pos col c (M + 1) L E, ∃ p, p ≠ c ∧
        wt pos col c (M + 1) p < wt pos col c (E + 1) p) → Few col c (E + 1) n := by
    intro r E r1 r2 hcn hc0 leave gain
    have Z := build E (by omega) fun u u1 u2 => by
      rcases le_or_gt u r with q | q
      · exact Or.inl (hcn u u1 q)
      · exact Or.inr (hc0 u q u2)
    have st := cz_pos_end R Z hold'
    have fr' : ∀ u, u + 1 = r + 1 → col u c ≠ .c 0 := fun u hu => by
      obtain rfl : u = r := by omega
      rcases r1.eq_or_lt with q | q
      · rw [← q, l2 L l1 le_rfl]; simp
      · rw [hcn u q le_rfl]; simp
    rcases c1_exit R r2 hc0 fr' leave with q | q
    · exact few_final R (Or.inl rfl) q _
    · refine Q (E + 1) ⟨levelStart_of_cz R Z hold' (hc0 E r2 le_rfl) leave, q, fun u hu => ?_⟩ ?_
      · obtain rfl : u = E := by omega
        rw [hc0 u r2 le_rfl]; simp
      · obtain ⟨p, p1, p2⟩ := gain Z
        have := mu_lt (t' := E + 1) (fun i hi => wt_le (fun q => by rw [st]; exact Z.keep R (by omega) (by omega) q)
          fun q q' q2 => cz_hd R Z hold' hi q q' (by rwa [st] at q2)) p1 p2
        omega
  refine few_skip (T' := L) (fun t t1 t2 => not_restart_to (by rw [l2 (t + 1) (by omega) (by omega)]; simp)) ?_
  have ex : col (L + 1) c = .e 0 ∨ col (L + 1) c = .c 0 ∨ col (L + 1) c = .cn := by
    rcases R.centre L with e | ⟨nf, ℓ, -, -, e⟩
    · exact absurd (e.trans (l2 L l1 le_rfl)) l3
    · rw [l2 L l1 le_rfl] at e
      simp only [centreRule] at e
      split_ifs at e
      · exact Or.inl e
      · exact Or.inr (Or.inl e)
      · exact Or.inr (Or.inr e)
      · exact absurd e l3
  rcases ex with q | q | q
  · exact few_skip (T' := L + 1) (fun t t1 t2 => by obtain rfl : t = L := by omega
                                                    exact not_restart_to (by rw [q]; simp)) (few_final R (Or.inl rfl) q _)
  · refine few_after L n q fun E a b d => fin L E le_rfl a (fun u u1 u2 => by omega) b d fun Z => ?_
    obtain ⟨p, p1, p2, p3⟩ := restart_gain R Z hold' q
    exact ⟨p, p1, wt_gain p2 (by rw [cz_pos_end R Z hold']; exact p3)⟩
  · refine few_skip (T' := L + 1) (fun t t1 t2 => by obtain rfl : t = L := by omega
                                                     exact not_restart_to (by rw [q]; simp)) ?_
    rcases hold_or_leave q with a | ⟨N, n1, n2, n3⟩
    · exact few_none fun t t1 => not_restart_to (by rw [a (t + 1) (by omega)]; simp)
    refine few_skip (T' := N) (fun t t1 t2 => not_restart_to (by rw [n2 (t + 1) (by omega) (by omega)]; simp)) ?_
    have ex : col (N + 1) c = .c 0 ∨ col (N + 1) c = .ce := by
      rcases R.centre N with e | ⟨nf, ℓ, -, -, e⟩
      · exact absurd (e.trans (n2 N n1 le_rfl)) n3
      · rw [n2 N n1 le_rfl] at e
        simp only [centreRule] at e
        split_ifs at e
        · exact Or.inl e
        · exact Or.inr e
        · exact absurd e n3
    rcases ex with q' | q'
    · refine few_after N n q' fun E a b d => fin N E (by omega) a (fun u u1 u2 => n2 u u1 u2) b d fun Z => ?_
      obtain ⟨s, p, p1, p2, p3, p4⟩ := cn_new_dead R Z hold' g2 n1 a n2 b d
      refine ⟨p, p1, ?_⟩
      unfold wt
      rw [s, ite_eq_right p2, ite_eq_right p2, ite_eq_right p3, ite_eq_left p4]
      omega
    · exact few_skip (T' := N + 1) (fun t t1 t2 => by obtain rfl : t = N := by omega
                                                      exact not_restart_to (by rw [q']; simp)) (few_final R (Or.inr rfl) q' _)

/-- The count, from the start of a C2 on. -/
theorem few_beg (R : Run3 old pos col c) (hold : OldClean old) (hold' : OldKeeps old) (G : RunGeo pos col c) (n : ℕ) :
    ∀ B, Beg old pos col c 1 B → 2 * (k - 1) < mu pos col c B + n → Few col c B n := by
  induction n with
  | zero => exact fun B _ h => absurd (mu_le (pos := pos) (col := col) (c := c) B) (by omega)
  | succ n Q =>
    intro B hB hm
    have succ : ∀ {j : Fin 4} {T M : ℕ}, (j : ℕ) ≠ 3 → LevelPhase old pos col c j T M → col (M + 1) c = .c (j + 1) →
        Beg old pos col c (j + 1) (M + 1) := fun {j T M} h3 P h => by
      refine ⟨levelStart_succ R P h h3, h, fun u hu => ?_⟩
      obtain rfl : u = M := by omega
      rw [P.lev u P.TM le_rfl]
      have : ∀ j : Fin 4, Col3.c j ≠ .c (j + 1) := by decide
      exact this j
    refine few_level R hold G Q (by decide) hB hm fun M1 P1 h1 le1 => ?_
    have B2 := succ (by decide) P1 (h1.trans (by decide))
    refine few_level R hold G Q (j := 1 + 1) (by decide) B2 (by omega) fun M2 P2 h2 le2 => ?_
    have B3 := succ (by decide) P2 (h2.trans (by decide))
    refine few_level R hold G Q (j := 1 + 1 + 1) (by decide) B3 (by omega) fun M3 P3 h3 le3 => ?_
    exact few_cz R hold' G Q P3 (h3.trans (by decide)) (by omega)

/-- **(iii) RestartsBounded for the runs of the rule**, given the geometry: a run that starts at time 0 with `c` at C1, the robots that see
`c` at NF, the others at NF, NX, HU or HD, has at most `2 N` restarts, `N` the number of robots. -/
theorem restartsBounded_of_geo (R : Run3 old pos col c) (hold : OldClean old) (hold' : OldKeeps old) (G : RunGeo pos col c)
    (hc : col 0 c = .c 0) (hN : ∀ i, i ≠ c → ColS (col 0 i)) (hf : ∀ i, i ≠ c → SeesOpaque (pos 0) i c → col 0 i = .nf) :
    RestartsBounded col c k := by
  have hk : 0 < k := Fin.pos c
  have main : Few col c 0 (2 * k) := by
    rcases hold_or_leave hc with h | ⟨M, e1, e2, e3⟩
    · exact few_none fun t t1 => not_restart_from (Or.inl (h t t1))
    have P : C1Phase old pos col c 0 M := c1Phase_first (fun u hu => e2 u (Nat.zero_le _) hu) e3 hN hf (G.nonLinear 0)
    refine few_skip (T' := M + 1) (fun t t1 t2 => not_restart_from (Or.inl (e2 t t1 (by omega)))) ?_
    rcases c1_exit R e1 e2 (fun u hu => by omega) e3 with q | q
    · exact few_final R (Or.inl rfl) q _
    · refine few_beg R hold hold' G _ (M + 1) ⟨levelStart_of_c1 R hold P, q, fun u hu => ?_⟩ (by omega)
      obtain rfl : u = M := by omega
      rw [e2 u e1 le_rfl]; simp
  unfold RestartsBounded
  have sub : restarts col c ⊆ restarts col c ∩ Set.Ici 0 := fun t ht => ⟨ht, Nat.zero_le t⟩
  exact (Set.encard_le_encard sub).trans (main.trans (le_of_eq (by push_cast; rfl)))

end Runs

/-! ## A run with period 20 -/

section Loop

/-- The rule used for `old` in the example: NF and NX stay, everything else becomes OFF (this line is never used in the run). -/
def keepOld (x : Col3) (_ : Finset Col3) : Col3 × Hop3 := if x = .nf ∨ x = .nx then (x, .stay) else (.off, .stay)

theorem keepOld_clean : OldClean keepOld ∧ OldKeeps keepOld := by
  have h : ∀ x S, x = .nf ∨ x = .nx → (keepOld x S).1 = .nf ∨ (keepOld x S).1 = .nx := fun x S hx => by
    unfold keepOld; rw [ite_eq_left hx]; exact hx
  refine ⟨⟨fun x S => ?_, fun x S => ?_, fun S x hx _ => h x S hx⟩, fun S x hx _ => h x S hx⟩
  · unfold keepOld; split_ifs with q
    · rcases q with rfl | rfl <;> simp
    · simp
  · unfold keepOld; split_ifs with q
    · rcases q with rfl | rfl <;> rfl
    · rfl

/-- The five places, in integers: `c`, `g1`, `g2`, `g3`, and `p` behind `g1`.  At time 2 of each period `g1` stands beside the ray. -/
def loopInt (τ : Fin 20) : Fin 5 → ℤ × ℤ :=
  if τ = 2 then ![(0, 0), (2, 1), (0, 2), (-2, -2), (4, 0)] else ![(0, 0), (2, 0), (0, 2), (-2, -2), (4, 0)]

/-- The colours of `c`, `g1`, `g2`, `g3`, `p`. -/
def loopCol : Fin 20 → Fin 5 → Col3 := ![
  ![.c 1, .va, .va, .va, .hd], ![.c 1, .vm, .vm, .vm, .hd], ![.c 1, .vm, .vb, .vb, .hd], ![.c 1, .vm, .vb, .vb, .hu],
  ![.c 1, .vb, .vb, .vb, .hu], ![.c 2, .vb, .vb, .vb, .hu], ![.c 2, .vm, .vm, .vm, .hu], ![.c 2, .va, .va, .va, .hu],
  ![.c 3, .va, .va, .va, .hu], ![.c 3, .vm, .vm, .vm, .hu], ![.c 3, .vb, .vb, .vb, .hu], ![.cz, .vb, .vb, .vb, .hu],
  ![.cz, .zg, .zg, .zg, .hu], ![.cz, .zg, .zg, .zg, .hm], ![.cz, .zg, .zg, .zg, .hw], ![.cz, .zf, .zf, .zf, .hw],
  ![.cn, .zf, .zf, .zf, .hw], ![.cn, .vb, .vb, .vb, .hw], ![.c 0, .vb, .vb, .vb, .hd], ![.c 0, .va, .va, .va, .hd]]

/-- The time within the period. -/
def loopIdx (t : ℕ) : Fin 20 := ⟨t % 20, Nat.mod_lt _ (by norm_num)⟩

theorem loopIdx_succ (t : ℕ) : loopIdx (t + 1) = loopIdx t + 1 :=
  Fin.ext (by show (t + 1) % 20 = (t % 20 + 1 % 20) % 20; omega)

theorem loopIdx_val (u : Fin 20) : loopIdx u = u := Fin.ext (Nat.mod_eq_of_lt u.2)

/-- The positions of the run. -/
noncomputable def loopPos (t : ℕ) : Config 5 := fun i => ip (loopInt (loopIdx t) i)

/-- Sight between integer points. -/
def seesI (s : Fin 5 → ℤ × ℤ) (i j : Fin 5) : Bool :=
  decide (∀ l, l ≠ i → l ≠ j → ¬ (((s i).1 - (s l).1) * ((s j).2 - (s l).2) = ((s i).2 - (s l).2) * ((s j).1 - (s l).1) ∧
    ((s i).1 - (s l).1) * ((s j).1 - (s l).1) + ((s i).2 - (s l).2) * ((s j).2 - (s l).2) < 0))

theorem seesI_iff {s : Fin 5 → ℤ × ℤ} (hs : Function.Injective s) (i j : Fin 5) :
    SeesOpaque (fun i => ip (s i) : Config 5) i j ↔ seesI s i j = true := by
  unfold seesI
  rw [decide_eq_true_iff]
  constructor
  · rintro h l h1 h2 ⟨h3, h4⟩
    exact not_sees_of_sbtw (s := (fun i => ip (s i) : Config 5)) (sbtw_ip h3 h4) h
  · exact fun h l h1 h2 hm => h l h1 h2 (int_of_mem (hs.ne h2.symm) hm)

/-- The view, computed. -/
def viewI (s : Fin 5 → ℤ × ℤ) (x : Fin 5 → Col3) (i : Fin 5) : Finset Col3 :=
  (Finset.univ.filter fun j => j ≠ i ∧ seesI s i j = true).image x

theorem loopInt_injective (τ : Fin 20) : Function.Injective (loopInt τ) := by
  have : ∀ τ i j, loopInt τ i = loopInt τ j → i = j := by decide +kernel
  exact fun i j => this τ i j

theorem loop_sees (t : ℕ) (i j : Fin 5) : SeesOpaque (loopPos t) i j ↔ seesI (loopInt (loopIdx t)) i j = true :=
  seesI_iff (loopInt_injective _) i j

theorem loop_view (t : ℕ) (i : Fin 5) :
    view (loopPos t) (loopCol (loopIdx t)) i = viewI (loopInt (loopIdx t)) (loopCol (loopIdx t)) i := by
  ext y
  rw [mem_view]
  simp only [viewI, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, and_assoc, loop_sees]

theorem loop_robot : ∀ τ : Fin 20, ∀ i, i ≠ 0 → loopCol (τ + 1) i = loopCol τ i ∨
    loopCol (τ + 1) i = (robotRule keepOld (loopCol τ i) (viewI (loopInt τ) (loopCol τ) i)).1 := by decide +kernel

theorem loop_centre : ∀ τ : Fin 20, loopCol (τ + 1) 0 = (centreRule false (loopCol τ 0) (viewI (loopInt τ) (loopCol τ) 0)).1 := by
  decide +kernel

theorem loop_move : ∀ τ : Fin 20, ∀ i, hopping (loopCol τ i) = false → loopInt (τ + 1) i = loopInt τ i := by decide +kernel

/-- **The run of the example** obeys the rule at every step, for ever. -/
theorem loop_run : Run3 keepOld loopPos (fun t => loopCol (loopIdx t)) 0 where
  inj t := ip_injective.comp (loopInt_injective _)
  move t i h := by
    simp only [loopPos, loopIdx_succ]
    rw [loop_move _ i h]
  robot t i hi := by
    rcases loop_robot (loopIdx t) i hi with e | e
    · left; show loopCol (loopIdx (t + 1)) i = _; rw [loopIdx_succ]; exact e
    · refine Or.inr ⟨t, le_rfl, fun u h1 h2 => by rw [le_antisymm h2 h1], ?_⟩
      show loopCol (loopIdx (t + 1)) i = _
      rw [loopIdx_succ, loop_view]; exact e
  centre t := by
    refine Or.inr ⟨false, t, le_rfl, fun u h1 h2 => by rw [le_antisymm h2 h1], ?_⟩
    show loopCol (loopIdx (t + 1)) 0 = _
    rw [loopIdx_succ, loop_view]; exact loop_centre _

/-- **RestartsBounded is false over `Run3` alone**: here `c` goes from CN back to C1 in every period, with a rule `old` as asked. -/
theorem loop_not_restartsBounded (N : ℕ) : ¬ RestartsBounded (fun t => loopCol (loopIdx t)) 0 N := by
  have hinf : (restarts (fun t => loopCol (loopIdx t)) 0).Infinite := by
    refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ => 20 * n + 17) (fun a b h => by simp at h; exact h) fun n => ?_
    have e : loopIdx (20 * n + 17) = 17 := Fin.ext (by show (20 * n + 17) % 20 = 17; omega)
    refine ⟨?_, Or.inr (Or.inl ?_)⟩
    · show loopCol (loopIdx (20 * n + 17 + 1)) 0 = _
      rw [loopIdx_succ, e]; decide +kernel
    · show loopCol (loopIdx (20 * n + 17)) 0 = _
      rw [e]; decide +kernel
  unfold RestartsBounded
  rw [hinf.encard_eq]
  exact fun h => absurd (top_le_iff.1 h) (ENat.natCast_ne_top _)

theorem loop_pos_eq {t u : ℕ} (ht : loopIdx t ≠ 2) (hu : loopIdx u ≠ 2) : loopPos t = loopPos u := by
  unfold loopPos loopInt
  rw [ite_eq_right ht, ite_eq_right hu]

theorem loop_idx_eq {t : ℕ} (h : t < 20) : loopIdx t = ⟨t, h⟩ := Fin.ext (Nat.mod_eq_of_lt h)

theorem loop_pend : ∀ τ : Fin 20, τ < 8 → ∀ i, i ≠ 0 → (∀ u, τ ≤ u → u ≤ 8 → loopCol u i = loopCol 8 i) →
    (robotRule keepOld (loopCol 8 i) (viewI (loopInt τ) (loopCol τ) i)).1 = loopCol 8 i := by decide +kernel

theorem loop_start : ∀ i, i ≠ 0 → (seesI (loopInt 8) i 0 = true → loopCol 8 i = .va) ∧
    (seesI (loopInt 8) i 0 = false → loopCol 8 i = .hu) := by decide +kernel

theorem loop_nonLinear (t : ℕ) (ht : loopIdx t ≠ 2) : NonLinear (loopPos t) := by
  refine ⟨0, 1, 2, ?_⟩
  unfold loopPos loopInt
  rw [ite_eq_right ht]
  simp [cr, wedge, ip]

/-- **The hypotheses of a level hold in the example**: C4 of the first period, from time 8 to 10, with the hidden robot `p`. -/
theorem loop_level : LevelPhase keepOld loopPos (fun t => loopCol (loopIdx t)) 0 3 8 10 := by
  have i8 : loopIdx 8 = 8 := loop_idx_eq (by norm_num)
  have n2 : ∀ t, 8 ≤ t → t ≤ 19 → loopIdx t ≠ 2 := fun t h1 h2 h => by
    have := congrArg Fin.val h
    rw [loop_idx_eq (by omega)] at this
    have : t = 2 := this
    omega
  have peq : ∀ t, 8 ≤ t → t ≤ 10 + 1 → loopPos t = loopPos 8 := fun t h1 h2 =>
    loop_pos_eq (n2 t h1 (by omega)) (n2 8 le_rfl (by omega))
  have pend : ∀ ℓ < 8, ∀ i r, i ≠ 0 → LookAt keepOld loopPos (fun t => loopCol (loopIdx t)) ℓ 8 i r → r = loopCol 8 i := by
    rintro ℓ hl i r hi ⟨-, h2, h3⟩
    dsimp only at h2 h3
    rw [i8] at h2
    rw [h3, i8, loop_view, loop_idx_eq (by omega : ℓ < 20)]
    refine loop_pend _ (by show ℓ < 8; exact hl) i hi fun u u1 u2 => ?_
    have := h2 (u : ℕ) u1 u2
    rwa [loopIdx_val] at this
  have sf : ∀ i, ¬ SeesOpaque (loopPos 8) i 0 → seesI (loopInt 8) i 0 = false := fun i h => by
    rw [loop_sees, i8] at h; simpa using h
  have st : ∀ i, SeesOpaque (loopPos 8) i 0 → seesI (loopInt 8) i 0 = true := fun i h => by rwa [loop_sees, i8] at h
  refine ⟨by decide, by norm_num, fun u h1 h2 => ?_, fun u hu => ?_, ?_, ⟨fun i hi hs => ?_, fun i hi hs => ?_, fun ℓ hl i r hi hs hr => ?_,
    fun ℓ hl i r hi hs hr => ?_⟩, ⟨fun t h1 h2 => ?_, fun t h1 h2 i => ?_, fun u t i h1 h2 h3 _ => ?_, ?_⟩⟩
  · interval_cases u <;> decide +kernel
  · obtain rfl : u = 7 := by omega
    decide +kernel
  · decide +kernel
  · show loopCol (loopIdx 8) i = _
    rw [i8, (loop_start i hi).1 (st i hs)]; decide
  · show ColO (loopCol (loopIdx 8) i)
    rw [i8, (loop_start i hi).2 (sf i hs)]; simp
  · rw [pend ℓ hl i r hi hr, (loop_start i hi).1 (st i hs)]; decide
  · have e := pend ℓ hl i r hi hr
    have e' := (loop_start i hi).2 (sf i hs)
    show ColO r ∧ (ColU (loopCol (loopIdx 8) i) → ColU r) ∧ (loopCol (loopIdx 8) i = .hd → r = .hd)
    rw [i8, e, e']; simp
  · rw [peq t h1 h2]; exact fun _ _ _ h => h
  · unfold PerpHop; rw [peq t h1 h2]; simp
  · rw [peq u h1 (h2.trans h3)]
  · exact loop_nonLinear 8 (n2 8 le_rfl (by omega))

/-- **An instance of `CZPhase`** with a hidden robot that hops: CZ from time 11 to 15, CN and C1 up to time 19. -/
theorem loop_czPhase : CZPhase keepOld loopPos (fun t => loopCol (loopIdx t)) 0 11 15 19 := by
  have n2 : ∀ t, 11 ≤ t → t ≤ 19 → loopIdx t ≠ 2 := fun t h1 h2 h => by
    have := congrArg Fin.val h
    rw [loop_idx_eq (by omega)] at this
    have : t = 2 := this
    omega
  refine czPhase_of_level loop_run loop_level (by norm_num) (by norm_num) (fun u h1 h2 => ?_) (fun u h1 h2 => ?_)
    (fun t h1 h2 => ?_) (loop_nonLinear 11 (n2 11 le_rfl (by omega)))
  · interval_cases u <;> decide +kernel
  · interval_cases u <;> decide +kernel
  · rw [loop_pos_eq (n2 t h1 h2) (n2 11 le_rfl (by omega))]; exact fun _ _ _ h => h

end Loop

end MobilityMatters.Survey.MutualVisibility.MobilityAsync.HiddenRuleThree
