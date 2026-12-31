module

public import MobilityMatters.Survey.Separation.Opaque.RevisedFive

@[expose] public section

/-!
# Fifth revision: from a leader with true codes to the goal of Lemma 5

Hub task #7094, for [Pyati2026Separation], Theorem 1 (arXiv version 2510.22434, pp. 17-23; Lemma 5 on p. 21; the journal
version was not read).  **All statements are about our revised program, never the algorithm as printed.  `LedEnds5`, as it is
named in `RevisedFive`, is neither proved nor refuted here.**  Proved is its part from true codes, for every step rule that is
the third revision on full semicircles.  No survey row is booked.

| source | Lean name | status |
|---|---|---|
| Lemma 5, p. 21, from a leader when all shown codes are true, `12 n` epochs | `trueLed_ends` | PROVED for our revised program, hypothesis: `OnCircle3 St` |
| the same for the fifth revision | `trueLed_step5` | PROVED for every choice `χ` |
| Lemma 5, p. 21, first part as named | `RevisedFive.LedEnds5 c` | STATED ONLY, **open** |
| the same, from two statements | `ledEnds_of_true`, `ledEnds5_of_true` | PROVED (CONDITIONAL: `StaleTrue`, `UnledTrue`; `OnCircle3 St`, or every `Chooser χ`) |
| Lemma 5, p. 21 | `lemma5R_of_true` | PROVED (CONDITIONAL: `StaleTrue`, `UnledTrue`; `OnCircle3 St`) |
| second and third part, with true codes in the goal | `StaleTrue`, `UnledTrue` | STATED ONLY |

`LeadsTo` speaks of admitted runs only (`Run`): distinct robots, each colour at least twice, every robot active again and again.

## Why the named statement is left open

`FourStates.Led5` has two alternatives: no leader shows a quiet code, or all codes are true.  The first one allows a **false**
command.  A run of two rounds, `n = 5`, two colours, `I = 20`, found by a program on whole numbers and checked by hand, **not in
Lean**: the ends have the colour with number 2.  Leader `l` (number 2) and `x` (number 1, index 1) are in the right half, `y`
(number 1, index 2) in the left one; `l` shows `mv 1 6`, and 6 is the marked slot of sector 1.
1. `l` and `x` are active: `l` sees all others sorted and unmarked and shows code 1; `x` goes to 6.
2. `l` is active: it takes the mark of `x` for its own number and goes to sector 1, which is wrong.

Now nobody leads, and `l` is unsorted.  This does not refute `LedEnds5`, since the false command is used up.  But a proof needs the
count of the third part (`UnledDrops`) too.  So `TrueLed` takes the place of `Led5` here, and the false commands belong to the
other two statements.

**The three gaps of #7038.**  From true codes none is needed: until the goal there is a leader (`Tru.ex`, `round_true`), so
nobody dives.  For `LedEnds5` as named the first gap (other movers in the round of the wrong dive) is real, by the run above.
The other two concern what follows a dive; they come in with the count of the third part and were not studied here.

**Tests**, by a program on whole numbers, not Lean: 22566 starts with true codes, 2 to 5 robots between the ends (`n` from 4 to
7), 2 or 3 colours, every subset of the robots in every round, 228859 states: no failure of `round_true` or `round_pot`.  An
earlier potential did fail in the same search.

## The proof

1. `Core`: a state is, for each robot between the ends, whether it leads, its half, its index and its code (`Shape`).  `Rnd` says
   what a round may do, for any set of active robots.  `round_true`: the next state is the goal (`Fin5`: no leader, all sorted,
   somebody marked) or has a leader and only true codes.  `round_pot`: `Phi` never grows and drops if somebody moves.
   `phi_lt`: `Phi < 12 n`; the constant 12 comes from this potential, not from the paper.
2. `Act`: what `act3` does is what `Rnd` allows (`lead_does`, `fol_does`).
3. `Plane`: one round of the program (`grid_step`); the ends stay.
4. `Ends`: in each epoch before the goal somebody moves (`ThreeWaiting.waiting_revStep3`), so `Phi` drops.

No property of the free choice is used: on full semicircles the step does not depend on it (`onCircle_step5`).
-/

namespace MobilityMatters.Survey.Separation.Opaque.FiveLed

open MobilityMatters.Plane
open MobilityMatters.Schedule
open MobilityMatters.Assemble.Plane
open MobilityMatters.Assemble.Plane.Separation
open MobilityMatters.Survey.Separation
open MobilityMatters.Survey.Separation.OpaqueModel
open MobilityMatters.Survey.Separation.Opaque.Program
open MobilityMatters.Survey.Separation.Opaque.Revised
open MobilityMatters.Survey.Separation.Opaque.InnerPoint (refl Diam unitOf mem_pos allOthers eq_polar)
open MobilityMatters.Survey.Separation.Opaque.Stages
open MobilityMatters.Survey.Separation.Opaque.StageGrid
open MobilityMatters.Survey.Separation.Opaque.RevisedTwo
open MobilityMatters.Survey.Separation.Opaque.RevisedThree
open MobilityMatters.Survey.Separation.Opaque.ThreeDistinct
open MobilityMatters.Survey.Separation.Opaque.ThreeWaiting (Fr Wd act3_grid pl pl_world frame world_k two_card
  waiting_revStep3 InFr rv_reads task2_same can_cmd heir_idx view_all other_mid)
open MobilityMatters.Survey.Separation.Opaque.ThreeInside (Fix Phase)
open MobilityMatters.Survey.Separation.Opaque.ThreeGrid (Low low_warp low_of_cp unit_put unit_hat rule3At dest3_eq)
open MobilityMatters.Survey.Separation.Opaque.RevisedFour (OnCircle3)
open MobilityMatters.Survey.Separation.Opaque.FourLevel (Choice Chooser)
open MobilityMatters.Survey.Separation.Opaque.FourStates
open MobilityMatters.Survey.Separation.Opaque.RevisedFive (step5 onCircle_step5)

noncomputable section

/-! ## The states between the ends, in whole numbers -/

section Core

open Classical

/-- What counts of a state on the grid: for each robot whether it is a leader, its half, its index, and its code. -/
structure Shape (n : ℕ) where
  /-- the robot is a leader -/
  ld : Fin n → Prop
  /-- the sign of its half -/
  h : Fin n → ℝ
  /-- its index on the grid -/
  x : Fin n → ℕ
  /-- the code that it shows -/
  c : Fin n → ℕ

variable {n m : ℕ} (R : View m) (N : Fin n → ℕ) (B : Finset (Fin n)) (S S' : Shape n) (ch : Fin n → Prop)

/-- Robot `j` is on a slot of its sector. -/
def Srt (j : Fin n) : Prop := R.Slot (S.x j) ∧ R.sect (S.x j) = N j
/-- Robot `j` is on a plain slot of its sector. -/
def Gd (j : Fin n) : Prop := R.Plain (S.x j) ∧ R.sect (S.x j) = N j
/-- All robots that are no leaders are sorted. -/
def AllS : Prop := ∀ j ∈ B, ¬ S.ld j → Srt R N S j
/-- Robot `j` needs a command. -/
def Cm (j : Fin n) : Prop := ¬ Srt R N S j ∨ (AllS R N B S ∧ ¬ R.Plain (S.x j))
/-- Leader `l` shows the command that robot `j` of its half goes to `t`. -/
def Ad (l j : Fin n) (t : ℕ) : Prop := j ∈ B ∧ ¬ S.ld j ∧ S.h j = S.h l ∧ t < R.M ∧ S.c l = R.mv (S.x j) t
/-- The grid point `t` of the half `e` is free. -/
def Fre (e : ℝ) (t : ℕ) : Prop := ∀ j ∈ B, ¬ S.ld j → S.h j = e → S.x j ≠ t
/-- There is no leader but `l`. -/
def Sole (l : Fin n) : Prop := ∀ o ∈ B, S.ld o → o = l

/-- What holds in every state on the grid. -/
structure Geo : Prop where
  uniq : ∀ l ∈ B, ∀ o ∈ B, S.ld l → S.ld o → S.h l = S.h o → l = o
  two : ∀ l ∈ B, ∀ o ∈ B, S.ld l → S.ld o → o ≠ l → ∀ j ∈ B, ¬ S.ld j → S.h j = S.h l ∨ S.h j = S.h o
  most : ∀ l ∈ B, ∀ o ∈ B, S.ld l → S.ld o → o ≠ l → ∀ z ∈ B, S.ld z → z = l ∨ z = o
  plc : ∀ i ∈ B, ∀ j ∈ B, ¬ S.ld i → ¬ S.ld j → S.h i = S.h j → S.x i = S.x j → i = j

/-- **There is a leader, and all codes are true** (`FourStates.Honest5` for every leader). -/
structure Tru : Prop where
  ex : ∃ l ∈ B, S.ld l
  cmd : ∀ l ∈ B, S.ld l → ∀ j t, Ad R B S l j t → R.Plain t ∧ R.sect t = N j
  quiet : ∀ l ∈ B, S.ld l → R.Quiet (S.c l) → AllS R N B S ∧
    (Sole B S l → ∀ j ∈ B, ¬ S.ld j → R.mark (S.x j) = 0 ∨ R.mark (S.x j) = N l) ∧
    ∀ o ∈ B, S.ld o → o ≠ l → (S.c l = 1 ∨ S.c l = 1 + N o) ∧
      ∀ j ∈ B, ¬ S.ld j → S.h j = S.h l → R.mark (S.x j) = 0

/-- What a round does to a robot `i` that is no leader. -/
inductive Fol (i : Fin n) : Prop
  | stay (hc : ¬ ch i) (hx : S'.x i = S.x i)
  | told (l : Fin n) (hl : l ∈ B) (hL : S.ld l) (t : ℕ) (ha : Ad R B S l i t) (hx : S'.x i = t) (hf : Fre B S (S.h i) t)
  | mark (l : Fin n) (hl : l ∈ B) (hL : S.ld l) (hs : Sole B S l) (hq : R.Quiet (S.c l))
      (hx : S'.x i = R.markSlot (R.sect (S.x i)) (N l)) (hne : S'.x i ≠ S.x i)

/-- What a round does to a leader `l`. -/
inductive Lea (l : Fin n) : Prop
  | stay (hc : ¬ ch l) (h1 : S'.ld l) (h2 : S'.h l = S.h l) (h3 : S'.c l = S.c l)
  | cmd (h1 : S'.ld l) (nq : R.Quiet (S.c l) → ¬ AllS R N B S) (j : Fin n) (hj : j ∈ B) (hjl : ¬ S.ld j) (t : ℕ)
      (ht : t < R.M) (hc : S'.c l = R.mv (S.x j) t) (hh : S'.h l = S.h j) (hp : R.Plain t) (hs : R.sect t = N j)
      (hf : Fre B S (S.h j) t) (hm : Cm R N B S j) (h2 : ¬ Sole B S l → S'.h l = S.h l)
      (nk : ∀ j' t', Ad R B S l j' t' → Cm R N B S j' → R.Plain t' → R.sect t' = N j' → ¬ Fre B S (S.h l) t')
  | none (h1 : S'.ld l) (h2 : S'.h l = S.h l) (h3 : S'.c l = 0) (h0 : S.c l ≠ 0) (hu : ¬ AllS R N B S)
      (hn : ∀ j ∈ B, ¬ S.ld j → S.h j = S.h l → ¬ Cm R N B S j)
  | say (h1 : S'.ld l) (nq : ¬ R.Quiet (S.c l)) (h3 : S'.c l = 1) (ha : AllS R N B S)
      (h2 : ¬ Sole B S l → S'.h l = S.h l)
      (hn : ∀ j ∈ B, ¬ S.ld j → (¬ Sole B S l → S.h j = S.h l) → R.Plain (S.x j))
  | tell (o : Fin n) (ho : o ∈ B) (hoL : S.ld o) (hol : o ≠ l) (h1 : S'.ld l) (h2 : S'.h l = S.h l)
      (h3 : S'.c l = 1 + N o) (hne : S'.c l ≠ S.c l) (ha : AllS R N B S)
      (hq : R.Quiet (S.c l) ∨ ∀ j ∈ B, ¬ S.ld j → R.Plain (S.x j))
  | two (o : Fin n) (ho : o ∈ B) (hoL : S.ld o) (hol : o ≠ l) (h1 : ¬ S'.ld l) (ha : AllS R N B S)
      (hc : S.c l = 1 + N o) (hco : 2 ≤ S.c o ∧ S.c o ≤ 1 + R.k)
      (hx : S'.x l = R.markSlot (S.c o - 1) (N o) ∨
        ∃ j ∈ B, ¬ S.ld j ∧ S.h j = S.h l ∧ S.x j = R.markSlot (S.c o - 1) (N o))
  | one (h1 : ¬ S'.ld l) (hs : Sole B S l) (hq : R.Quiet (S.c l)) (ha : AllS R N B S) (j : Fin n) (hj : j ∈ B)
      (hjl : ¬ S.ld j) (hm : 0 < R.mark (S.x j)) (hx : R.Plain (S'.x l) ∧ R.sect (S'.x l) = R.mark (S.x j))

/-- **One round.** -/
structure Rnd : Prop where
  fol : ∀ i ∈ B, ¬ S.ld i → ¬ S'.ld i ∧ S'.h i = S.h i ∧ Fol R N B S S' ch i
  lead : ∀ l ∈ B, S.ld l → Lea R N B S S' ch l

/-- The numbers of the colours fit to the grid. -/
structure Fit : Prop where
  hm : 0 < m
  hk : R.k + 2 ≤ R.n
  hN : ∀ j ∈ B, 1 ≤ N j ∧ N j ≤ R.k

/-- The goal: no leader, all sorted, somebody marked. -/
def Fin5 : Prop := (∀ j ∈ B, ¬ S.ld j) ∧ AllS R N B S ∧ ∃ j ∈ B, 0 < R.mark (S.x j)

variable {R N B S S' ch}

theorem plain_mark {x : ℕ} (h : R.Plain x) : R.mark x = 0 := by
  unfold View.mark; exact ite_eq_right fun h' => absurd h.2.2 (not_le.2 h'.2.2.1)

theorem slot_mark {x : ℕ} (h : R.Slot x) (h' : ¬ R.Plain x) : 0 < R.mark x := h.resolve_left h'

theorem mark_ms {x : ℕ} (h : 0 < R.mark x) : x = R.markSlot (R.sect x) (R.mark x) := by
  unfold View.mark at h ⊢
  split_ifs at h ⊢ with h1
  · obtain ⟨h1, -, h3, -⟩ := h1
    unfold View.markSlot View.sect
    unfold View.off at h3 ⊢
    have h5 := Nat.div_add_mod (x - 1) (2 * R.n)
    rw [Nat.add_sub_cancel, mul_comm]
    omega
  · exact absurd h (lt_irrefl _)

theorem ms_facts (hk : R.k + 2 ≤ R.n) {j v : ℕ} (hj : 1 ≤ j) (hj' : j ≤ m) (hv : 1 ≤ v) (hv' : v ≤ R.k) :
    R.mark (R.markSlot j v) = v ∧ R.sect (R.markSlot j v) = j ∧ R.Slot (R.markSlot j v) := by
  obtain ⟨f1, -, f3⟩ := slot_facts (E := R) hj hj' (t := R.n + v) (by omega) (by omega)
  obtain ⟨-, g2, -⟩ := slot_facts (E := R) hj hj' (t := R.n + v + 1) (by omega) (by omega)
  have e : R.markSlot j v = (j - 1) * (2 * R.n) + (R.n + v) := by unfold View.markSlot; omega
  have h1 : R.mark (R.markSlot j v) = v := by
    unfold View.mark; rw [e, f3, ite_eq_left ⟨f1, by omega, by omega, by omega⟩]; omega
  refine ⟨h1, ?_, Or.inr (by rw [h1]; exact hv)⟩
  unfold View.sect
  rw [e, show (j - 1) * (2 * R.n) + (R.n + v) - 1 = (R.n + v - 1) + (j - 1) * (2 * R.n) by omega,
    Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega)]
  omega

theorem not_quiet_mv (i t : ℕ) : ¬ R.Quiet (R.mv i t) := fun h => by
  have := mv_ge (E := R) i t; have := h.2; omega

theorem Gd.srt {j : Fin n} (h : Gd R N S j) : Srt R N S j := ⟨Or.inl h.1, h.2⟩

theorem Gd.not_cm {j : Fin n} (h : Gd R N S j) : ¬ Cm R N B S j := by
  rintro (h' | h')
  · exact h' h.srt
  · exact h'.2 h.1

section Round

variable (F : Fit R N B) (G : Geo B S) (T : Tru R N B S) (D : Rnd R N B S S' ch)
include F G T D

omit G T D in
theorem quiet_num {j : Fin n} (hj : j ∈ B) : R.Quiet (1 + N j) := by
  have := F.hN j hj; have := k_le R; exact ⟨by omega, by omega⟩

omit F G T in
theorem ld_old {l : Fin n} (hl : l ∈ B) (h : S'.ld l) : S.ld l := by_contra fun h' => (D.fol l hl h').1 h

omit F G D in
theorem told_good {l i : Fin n} (hl : l ∈ B) (hL : S.ld l) {t : ℕ} (ha : Ad R B S l i t) (hx : S'.x i = t) :
    Gd R N S' i := by unfold Gd; rw [hx]; exact T.cmd l hl hL i t ha

omit G in
/-- Sorted robots stay sorted. -/
theorem srt_next (hA : AllS R N B S) {i : Fin n} (hi : i ∈ B) (hL : ¬ S.ld i) : Srt R N S' i := by
  obtain ⟨-, -, h⟩ := D.fol i hi hL
  have h0 := hA i hi hL
  rcases h with ⟨-, hx⟩ | ⟨l, hl, hl', t, ha, hx, -⟩ | ⟨l, hl, hl', -, -, hx, -⟩
  · unfold Srt; rw [hx]; exact h0
  · exact (told_good T hl hl' ha hx).srt
  · have h1 := F.hN i hi
    have h2 := F.hN l hl
    have hkm := k_le R
    rw [h0.2] at hx
    obtain ⟨-, k2, k3⟩ := ms_facts F.hk h1.1 (h1.2.trans hkm) h2.1 h2.2
    unfold Srt; rw [hx]; exact ⟨k3, k2⟩

omit F G in
/-- A marked robot keeps its place if there is one leader, with a quiet code. -/
theorem quiet_mark {l : Fin n} (hl : l ∈ B) (hL : S.ld l) (hs : Sole B S l) (hq : R.Quiet (S.c l)) {j : Fin n}
    (hj : j ∈ B) (hjL : ¬ S.ld j) (hm : 0 < R.mark (S.x j)) : S'.x j = S.x j := by
  obtain ⟨-, -, h⟩ := D.fol j hj hjL
  rcases h with ⟨-, hx⟩ | ⟨l', hl', hL', t, ha, hx, -⟩ | ⟨l', hl', hL', -, -, hx, -⟩
  · exact hx
  · rw [hs l' hl' hL'] at ha; exact absurd (ha.2.2.2.2 ▸ hq) (not_quiet_mv _ _)
  · have h1 := ((T.quiet l hl hL hq).2.1 hs j hj hjL).resolve_left hm.ne'
    rw [hs l' hl' hL', ← h1] at hx
    rw [hx]; exact (mark_ms hm).symm

omit G in
/-- A leader that leaves goes to a slot of its sector. -/
theorem leave_srt {l : Fin n} (hl : l ∈ B) (hL : S.ld l) (h' : ¬ S'.ld l) : AllS R N B S ∧ Srt R N S' l := by
  have hkm := k_le R
  cases D.lead l hl hL with
  | stay _ h1 => exact absurd h1 h'
  | cmd h1 => exact absurd h1 h'
  | none h1 => exact absurd h1 h'
  | say h1 => exact absurd h1 h'
  | tell _ _ _ _ h1 => exact absurd h1 h'
  | two o ho hoL hol h1 ha hc hco hx =>
    have q1 := (T.quiet o ho hoL ⟨by omega, by omega⟩).2.2 l hl hL hol.symm
    have q2 := (T.quiet l hl hL (hc ▸ quiet_num F ho)).2.2 o ho hoL hol
    have e : S.c o - 1 = N l := by rcases q1.1 with h | h <;> omega
    have n1 := F.hN l hl
    have n2 := F.hN o ho
    obtain ⟨k1, k2, k3⟩ := ms_facts F.hk n1.1 (n1.2.trans hkm) n2.1 n2.2
    rw [e] at hx
    refine ⟨ha, ?_⟩
    rcases hx with hx | ⟨j, hj, hjL, hjh, hx⟩
    · unfold Srt; rw [hx]; exact ⟨k3, k2⟩
    · have := q2.2 j hj hjL hjh
      rw [hx, k1] at this; omega
  | one h1 hs hq ha j hj hjL hm hx =>
    refine ⟨ha, Or.inl hx.1, ?_⟩
    rw [hx.2]; exact ((T.quiet l hl hL hq).2.1 hs j hj hjL).resolve_left hm.ne'

/-- If a leader leaves and another one stays, the other one is the only leader and shows a quiet code. -/
theorem leave_other {l o : Fin n} (hl : l ∈ B) (hL : S.ld l) (h' : ¬ S'.ld l) (ho : o ∈ B) (ho' : S'.ld o) :
    o ≠ l ∧ S.ld o ∧ S'.c o = S.c o ∧ S'.h o = S.h o ∧ R.Quiet (S.c o) ∧ R.Quiet (S.c l) ∧ Sole B S' o ∧
      R.mark (S'.x l) = N o := by
  have hoL := ld_old D ho ho'
  have hol : o ≠ l := fun e => h' (e ▸ ho')
  have hkm := k_le R
  have hso : Sole B S' o := fun z hz hz' => by
    rcases G.most l hl o ho hL hoL hol z hz (ld_old D hz hz') with rfl | rfl
    · exact absurd hz' h'
    · rfl
  cases D.lead l hl hL with
  | stay _ h1 => exact absurd h1 h'
  | cmd h1 => exact absurd h1 h'
  | none h1 => exact absurd h1 h'
  | say h1 => exact absurd h1 h'
  | tell _ _ _ _ h1 => exact absurd h1 h'
  | one h1 hs => exact absurd (hs o ho hoL) hol
  | two o2 ho2 hoL2 hol2 h1 ha hc hco hx =>
    obtain rfl : o2 = o := (G.most l hl o ho hL hoL hol o2 ho2 hoL2).resolve_left hol2
    have hqo : R.Quiet (S.c o2) := ⟨by omega, by omega⟩
    have hql : R.Quiet (S.c l) := hc ▸ quiet_num F ho2
    have q1 := (T.quiet o2 ho hoL hqo).2.2 l hl hL hol.symm
    have q2 := (T.quiet l hl hL hql).2.2 o2 ho hoL hol
    have e : S.c o2 = 1 + N l := by rcases q1.1 with h | h <;> omega
    have n1 := F.hN l hl
    have n2 := F.hN o2 ho
    obtain ⟨k1, k2, k3⟩ := ms_facts F.hk n1.1 (n1.2.trans hkm) n2.1 n2.2
    rw [show S.c o2 - 1 = N l by omega] at hx
    have hmk : R.mark (S'.x l) = N o2 := by
      rcases hx with hx | ⟨j, hj, hjL, hjh, hx⟩
      · rw [hx, k1]
      · have := q2.2 j hj hjL hjh
        rw [hx, k1] at this; omega
    cases D.lead o2 ho hoL with
    | stay _ _ h2 h3 => exact ⟨hol, hoL, h3, h2, hqo, hql, hso, hmk⟩
    | cmd _ nq => exact absurd ha (nq hqo)
    | none _ _ _ _ hu => exact absurd ha hu
    | say _ nq => exact absurd hqo nq
    | tell z hz hzL hzo _ _ h3 hne =>
      obtain rfl : z = l := (G.most l hl o2 ho hL hoL hol z hz hzL).resolve_right hzo
      exact absurd (h3.trans e.symm) hne
    | two _ _ _ _ h1 => exact absurd ho' h1
    | one h1 => exact absurd ho' h1

/-- **True codes stay true**, until the goal is reached. -/
theorem round_true : Fin5 R N B S' ∨ Tru R N B S' := by
  have hkm := k_le R
  by_cases hE : ∃ l ∈ B, S'.ld l
  swap
  · left
    have hno : ∀ j ∈ B, ¬ S'.ld j := fun j hj h => hE ⟨j, hj, h⟩
    obtain ⟨l, hl, hL⟩ := T.ex
    have hA := (leave_srt F T D hl hL (hno l hl)).1
    refine ⟨hno, fun j hj _ => ?_, ?_⟩
    · by_cases hj' : S.ld j
      · exact (leave_srt F T D hj hj' (hno j hj)).2
      · exact srt_next F T D hA hj hj'
    · cases D.lead l hl hL with
      | stay _ h1 => exact absurd h1 (hno l hl)
      | cmd h1 => exact absurd h1 (hno l hl)
      | none h1 => exact absurd h1 (hno l hl)
      | say h1 => exact absurd h1 (hno l hl)
      | tell _ _ _ _ h1 => exact absurd h1 (hno l hl)
      | two o ho hoL hol h1 ha hc hco hx =>
        have n2 := F.hN o ho
        obtain ⟨k1, -, -⟩ := ms_facts F.hk (j := S.c o - 1) (v := N o) (by omega) (by omega) n2.1 n2.2
        rcases hx with hx | ⟨j, hj, hjL, hjh, hx⟩
        · exact ⟨l, hl, by rw [hx, k1]; exact n2.1⟩
        · have := ((T.quiet l hl hL (hc ▸ quiet_num F ho)).2.2 o ho hoL hol).2 j hj hjL hjh
          rw [hx, k1] at this; omega
      | one h1 hs hq ha j hj hjL hm hx =>
        exact ⟨j, hj, by rw [quiet_mark T D hl hL hs hq hj hjL hm]; exact hm⟩
  right
  obtain ⟨o, ho, ho'⟩ := hE
  by_cases hlv : ∃ l ∈ B, S.ld l ∧ ¬ S'.ld l
  · obtain ⟨l, hl, hL, hl'⟩ := hlv
    obtain ⟨hol, hoL, ec, -, hqo, hql, hso, hmk⟩ := leave_other F G T D hl hL hl' ho ho'
    have hA := (T.quiet o ho hoL hqo).1
    refine ⟨⟨o, ho, ho'⟩, fun z hz hz' j t ha => ?_, fun z hz hz' _ => ?_⟩
    · have h1 := ha.2.2.2.2
      rw [hso z hz hz', ec] at h1
      exact absurd (h1 ▸ hqo) (not_quiet_mv _ _)
    · obtain rfl := hso z hz hz'
      refine ⟨fun j hj hj' => ?_, fun _ j hj hj' => ?_, fun y hy hy' hyz => absurd (hso y hy hy') hyz⟩
      · by_cases hjL : S.ld j
        · exact (leave_srt F T D hj hjL hj').2
        · exact srt_next F T D hA hj hjL
      · by_cases hjL : S.ld j
        · rcases G.most l hl z ho hL hoL hol j hj hjL with rfl | rfl
          · exact Or.inr hmk
          · exact absurd ho' hj'
        · obtain ⟨-, -, h⟩ := D.fol j hj hjL
          rcases h with ⟨-, hx⟩ | ⟨y, hy, hyL, t, ha, -, -⟩ | ⟨y, hy, hyL, hs, -⟩
          · rw [hx]
            rcases G.two l hl z ho hL hoL hol j hj hjL with h | h
            · exact Or.inl (((T.quiet l hl hL hql).2.2 z ho hoL hol).2 j hj hjL h)
            · exact Or.inl (((T.quiet z ho hoL hqo).2.2 l hl hL hol.symm).2 j hj hjL h)
          · have h1 := ha.2.2.2.2
            rcases G.most l hl z ho hL hoL hol y hy hyL with rfl | rfl
            · exact absurd (h1 ▸ hql) (not_quiet_mv _ _)
            · exact absurd (h1 ▸ hqo) (not_quiet_mv _ _)
          · exact absurd ((hs z ho hoL).trans (hs l hl hL).symm) hol
  have hst : ∀ l ∈ B, S.ld l → S'.ld l := fun l hl hL => by_contra fun h => hlv ⟨l, hl, hL, h⟩
  have hnl : ∀ j ∈ B, ¬ S'.ld j → ¬ S.ld j := fun j hj h h' => h (hst j hj h')
  have hsl : ∀ l, Sole B S' l → Sole B S l := fun l h z hz hz' => h z hz (hst z hz hz')
  refine ⟨⟨o, ho, ho'⟩, fun l hl hl' j t ha => ?_, fun l hl hl' hq => ?_⟩
  · obtain ⟨hj, hj', hh, ht, hc⟩ := ha
    have hL := ld_old D hl hl'
    have hjL := hnl j hj hj'
    obtain ⟨-, eh, hF⟩ := D.fol j hj hjL
    rw [eh] at hh
    have big := mv_ge (E := R) (S'.x j) t
    cases D.lead l hl hL with
    | stay _ _ h2 h3 =>
      rw [h2] at hh; rw [h3] at hc
      rcases hF with ⟨-, hx⟩ | ⟨y, hy, hyL, t', hy', hx, hf⟩ | ⟨y, hy, hyL, hs, hyq, -⟩
      · rw [hx] at hc; exact T.cmd l hl hL j t ⟨hj, hjL, hh, ht, hc⟩
      · obtain rfl : y = l := G.uniq y hy l hl hyL hL (hy'.2.2.1.symm.trans hh)
        have := (mv_inj ht hy'.2.2.2.1 (hc.symm.trans hy'.2.2.2.2)).1
        exact absurd (this.symm.trans hx) (hf j hj hjL rfl)
      · rw [← hs l hl hL, hc] at hyq; exact absurd hyq (not_quiet_mv _ _)
    | cmd _ nq j0 hj0 hj0L t0 ht0 hc0 hh0 hp hs hf0 hm =>
      rw [hc0] at hc
      obtain ⟨e1, rfl⟩ := mv_inj ht0 ht hc
      rw [hh0] at hh
      rcases hF with ⟨-, hx⟩ | ⟨y, hy, hyL, t', hy', hx, hf⟩ | ⟨y, hy, hyL, hsy, hyq, -⟩
      · obtain rfl := G.plc j hj j0 hj0 hjL hj0L hh (hx.symm.trans e1.symm)
        exact ⟨hp, hs⟩
      · exact absurd (e1.trans hx) (hf j0 hj0 hj0L hh.symm)
      · rw [← hsy l hl hL] at hyq
        exact absurd (T.quiet l hl hL hyq).1 (nq hyq)
    | none _ _ h3 => omega
    | say _ _ h3 => omega
    | tell z hz _ _ _ _ h3 => have := F.hN z hz; omega
    | two _ _ _ _ h1 => exact absurd hl' h1
    | one h1 => exact absurd hl' h1
  · have hL := ld_old D hl hl'
    -- the state before the round
    have key : AllS R N B S ∧ (¬ Sole B S l → S'.h l = S.h l) ∧
        (Sole B S l → ∀ j ∈ B, ¬ S.ld j → R.mark (S.x j) = 0 ∨ (R.Quiet (S.c l) ∧ R.mark (S.x j) = N l)) ∧
        ∀ z ∈ B, S.ld z → z ≠ l → (S'.c l = 1 ∨ S'.c l = 1 + N z) ∧
          ∀ j ∈ B, ¬ S.ld j → S.h j = S.h l → R.mark (S.x j) = 0 := by
      cases D.lead l hl hL with
      | stay _ _ h2 h3 =>
        rw [h3] at hq
        obtain ⟨q1, q2, q3⟩ := T.quiet l hl hL hq
        refine ⟨q1, fun _ => h2, fun h j hj hjL => (q2 h j hj hjL).imp_right fun h => ⟨hq, h⟩, ?_⟩
        rw [h3]; exact q3
      | cmd _ _ _ _ _ _ _ hc => rw [hc] at hq; exact absurd hq (not_quiet_mv _ _)
      | none _ _ h3 => rw [h3] at hq; exact absurd hq.1 (by norm_num)
      | say _ nq h3 ha h2 hn =>
        exact ⟨ha, h2, fun h j hj hjL => Or.inl (plain_mark (hn j hj hjL fun h' => absurd h h')), fun z hz hzL hzl =>
          ⟨Or.inl h3, fun j hj hjL hjh => plain_mark (hn j hj hjL fun _ => hjh)⟩⟩
      | tell y hy hyL hyl _ h2 h3 _ ha hor =>
        refine ⟨ha, fun _ => h2, fun h => absurd (h y hy hyL) hyl, fun z hz hzL hzl => ?_⟩
        obtain rfl := (G.most l hl y hy hL hyL hyl z hz hzL).resolve_left hzl
        refine ⟨Or.inr h3, fun j hj hjL hjh => ?_⟩
        rcases hor with h | h
        · exact ((T.quiet l hl hL h).2.2 z hz hzL hzl).2 j hj hjL hjh
        · exact plain_mark (h j hj hjL)
      | two _ _ _ _ h1 => exact absurd hl' h1
      | one h1 => exact absurd hl' h1
    obtain ⟨q1, q2, q3, q4⟩ := key
    refine ⟨fun j hj hj' => srt_next F T D q1 hj (hnl j hj hj'), fun hs j hj hj' => ?_, fun z hz hz' hzl => ?_⟩
    · have hs := hsl l hs
      have hjL := hnl j hj hj'
      rcases (D.fol j hj hjL).2.2 with ⟨-, hx⟩ | ⟨y, hy, hyL, t, ha, hx, -⟩ | ⟨y, hy, hyL, -, -, hx, -⟩
      · rw [hx]; exact (q3 hs j hj hjL).imp_right fun h => h.2
      · exact Or.inl (plain_mark (told_good T hy hyL ha hx).1)
      · right
        have n1 := F.hN j hj
        have n2 := F.hN l hl
        rw [hx, hs y hy hyL, (q1 j hj hjL).2]
        exact (ms_facts F.hk n1.1 (n1.2.trans hkm) n2.1 n2.2).1
    · have hzL := ld_old D hz hz'
      have hns : ¬ Sole B S l := fun h => hzl (h z hz hzL)
      refine ⟨(q4 z hz hzL hzl).1, fun j hj hj' hjh => ?_⟩
      have hjL := hnl j hj hj'
      obtain ⟨-, eh, hF⟩ := D.fol j hj hjL
      rcases hF with ⟨-, hx⟩ | ⟨y, hy, hyL, t, ha, hx, -⟩ | ⟨y, hy, hyL, hs, -⟩
      · rw [hx]; exact (q4 z hz hzL hzl).2 j hj hjL (by rw [← eh, hjh, q2 hns])
      · exact plain_mark (told_good T hy hyL ha hx).1
      · exact absurd ((hs z hz hzL).trans (hs l hl hL).symm) hzl

end Round

/-! ### The potential -/

section Potential

variable (R N B S)

/-- What the leader `l` counts, by its code: a command that is needed and can be obeyed `0`, one that is needed `1`, one
that is not needed `5`, one for nobody `3`; nothing `2`, \"all are sorted\" `1`, the number of the other leader `0`. -/
def val (l : Fin n) : ℕ :=
  if S.c l = 0 then 2 else if R.Quiet (S.c l) then (if S.c l = 1 then 1 else 0)
  else if ∃ j t, Ad R B S l j t ∧ Cm R N B S j ∧ Fre B S (S.h l) t then 0
  else if ∃ j t, Ad R B S l j t ∧ Cm R N B S j then 1
  else if ∃ j t, Ad R B S l j t then 5 else 3

/-- What robot `j` counts: a robot that is not on a plain slot of its sector `11`. -/
def pay (j : Fin n) : ℕ := if S.ld j then val R N B S j else if Gd R N S j then 0 else 11

/-- There is one leader, and it shows a quiet code. -/
def QS : Prop := ∃ l ∈ B, S.ld l ∧ Sole B S l ∧ R.Quiet (S.c l)

/-- **The potential.** -/
def Phi : ℕ := if QS R B S then (B.filter fun j => ¬ S.ld j ∧ R.mark (S.x j) = 0).card
  else n + 1 + ∑ j ∈ B, pay R N B S j

variable {R N B S}

theorem val_le (l : Fin n) : val R N B S l ≤ 5 := by unfold val; split_ifs <;> omega

theorem val_le3 {l : Fin n} (h : ¬ ∃ j t, Ad R B S l j t) : val R N B S l ≤ 3 := by
  unfold val; rw [ite_eq_right h]; split_ifs <;> omega

theorem val_small {l : Fin n} (h : S.c l = 0 ∨ R.Quiet (S.c l)) : val R N B S l ≤ 2 := by
  unfold val; split_ifs <;> first | omega | (exfalso; tauto)

theorem val_cmd {l j : Fin n} {t : ℕ} (h : Ad R B S l j t) (h' : Cm R N B S j) : val R N B S l ≤ 1 := by
  have h1 : ¬ R.Quiet (S.c l) := by rw [h.2.2.2.2]; exact not_quiet_mv _ _
  have h2 : S.c l ≠ 0 := by rw [h.2.2.2.2]; have := mv_ge (E := R) (S.x j) t; omega
  unfold val
  rw [ite_eq_right h2, ite_eq_right h1]
  split_ifs with h3 h4
  · omega
  · exact le_rfl
  · exact absurd ⟨j, t, h, h'⟩ h4
  · exact absurd ⟨j, t, h, h'⟩ h4

theorem val_free {l j : Fin n} {t : ℕ} (h : Ad R B S l j t) (h' : Cm R N B S j) (hf : Fre B S (S.h l) t) :
    val R N B S l = 0 := by
  have h1 : ¬ R.Quiet (S.c l) := by rw [h.2.2.2.2]; exact not_quiet_mv _ _
  have h2 : S.c l ≠ 0 := by rw [h.2.2.2.2]; have := mv_ge (E := R) (S.x j) t; omega
  unfold val
  rw [ite_eq_right h2, ite_eq_right h1, ite_eq_left ⟨j, t, h, h', hf⟩]

theorem val_ge1 {l : Fin n} (h : R.Quiet (S.c l) → S.c l = 1)
    (hK : ¬ ∃ j t, Ad R B S l j t ∧ Cm R N B S j ∧ Fre B S (S.h l) t) : 1 ≤ val R N B S l := by
  unfold val; rw [ite_eq_right hK]; split_ifs <;> first | omega | (exfalso; tauto)

theorem val_ge2 {l : Fin n} (h : ¬ R.Quiet (S.c l)) (hC : ¬ ∃ j t, Ad R B S l j t ∧ Cm R N B S j) :
    2 ≤ val R N B S l := by
  have hK : ¬ ∃ j t, Ad R B S l j t ∧ Cm R N B S j ∧ Fre B S (S.h l) t := fun ⟨j, t, h1, h2, _⟩ => hC ⟨j, t, h1, h2⟩
  unfold val
  rw [ite_eq_right h, ite_eq_right hK, ite_eq_right hC]
  split_ifs <;> omega

theorem val_ge3 {l : Fin n} (h0 : S.c l ≠ 0) (h : ¬ R.Quiet (S.c l))
    (hC : ¬ ∃ j t, Ad R B S l j t ∧ Cm R N B S j) : 3 ≤ val R N B S l := by
  unfold val
  rw [ite_eq_right h0, ite_eq_right h, ite_eq_right fun ⟨j, t, h1, h2, _⟩ => hC ⟨j, t, h1, h2⟩, ite_eq_right hC]
  split_ifs <;> omega

theorem val_mono {l : Fin n} (hc : S'.c l = S.c l)
    (hK : (∃ j t, Ad R B S l j t ∧ Cm R N B S j ∧ Fre B S (S.h l) t) →
      ∃ j t, Ad R B S' l j t ∧ Cm R N B S' j ∧ Fre B S' (S'.h l) t)
    (hC : (∃ j t, Ad R B S l j t ∧ Cm R N B S j) → ∃ j t, Ad R B S' l j t ∧ Cm R N B S' j)
    (hA : (∃ j t, Ad R B S' l j t) → ∃ j t, Ad R B S l j t) : val R N B S' l ≤ val R N B S l := by
  unfold val; rw [hc]
  by_cases h0 : S.c l = 0
  · rw [ite_eq_left h0, ite_eq_left h0]
  rw [ite_eq_right h0, ite_eq_right h0]
  by_cases hq : R.Quiet (S.c l)
  · rw [ite_eq_left hq, ite_eq_left hq]
  rw [ite_eq_right hq, ite_eq_right hq]
  by_cases k : ∃ j t, Ad R B S l j t ∧ Cm R N B S j ∧ Fre B S (S.h l) t
  · rw [ite_eq_left (hK k)]; exact Nat.zero_le _
  rw [ite_eq_right k]
  by_cases c : ∃ j t, Ad R B S l j t ∧ Cm R N B S j
  · rw [ite_eq_left c, ite_eq_left (hC c)]; split_ifs <;> omega
  rw [ite_eq_right c]
  by_cases a : ∃ j t, Ad R B S' l j t
  · rw [ite_eq_left (hA a), ite_eq_left a]; split_ifs <;> omega
  · rw [ite_eq_right a]; split_ifs <;> omega

/-- If each robot gives away what it gets rid of, the sum does not grow. -/
theorem sum_drop {f g : Fin n → ℕ} {τ : Fin n → Fin n → ℕ}
    (h : ∀ i ∈ B, f i + ∑ l ∈ B, τ l i ≤ g i + ∑ j ∈ B, τ i j) :
    ∑ i ∈ B, f i ≤ ∑ i ∈ B, g i ∧
      ((∃ i ∈ B, f i + ∑ l ∈ B, τ l i < g i + ∑ j ∈ B, τ i j) → ∑ i ∈ B, f i < ∑ i ∈ B, g i) := by
  have e : ∑ i ∈ B, ∑ l ∈ B, τ l i = ∑ i ∈ B, ∑ j ∈ B, τ i j := Finset.sum_comm
  constructor
  · have h1 := Finset.sum_le_sum h
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, e] at h1
    omega
  · intro h2
    have h1 := Finset.sum_lt_sum h h2
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, e] at h1
    omega

theorem phi_lt (h : B.card + 2 ≤ n) : Phi R N B S < 12 * n := by
  unfold Phi
  split_ifs
  · have := Finset.card_filter_le B fun j => ¬ S.ld j ∧ R.mark (S.x j) = 0
    omega
  · have h1 : ∑ j ∈ B, pay R N B S j ≤ ∑ _j ∈ B, 11 := Finset.sum_le_sum fun j _ => by
      have := val_le (R := R) (N := N) (B := B) (S := S) j
      unfold pay; split_ifs <;> omega
    rw [Finset.sum_const, smul_eq_mul] at h1
    omega

/-- Leader `l` tells robot `j` to move, and it does. -/
def Tm (R : View m) (B : Finset (Fin n)) (S S' : Shape n) (l j : Fin n) : Prop :=
  ∃ t, Ad R B S l j t ∧ S'.x j = t ∧ Fre B S (S.h j) t

variable (F : Fit R N B) (G : Geo B S) (T : Tru R N B S) (D : Rnd R N B S S' ch) (T' : Tru R N B S')
include F G T D T'

omit G in
/-- The potential while there is one leader with a quiet code. -/
theorem pot_quiet (hq : QS R B S) : QS R B S' ∧ Phi R N B S' ≤ Phi R N B S ∧
    ((∃ i ∈ B, ch i) → Phi R N B S' < Phi R N B S) := by
  have hq0 := hq
  obtain ⟨l, hl, hL, hs, hql⟩ := hq
  obtain ⟨l', hl', hL'⟩ := T'.ex
  obtain rfl : l' = l := hs l' hl' (ld_old D hl' hL')
  have hA := (T.quiet l' hl hL hql).1
  have hst : ¬ ch l' ∧ S'.c l' = S.c l' := by
    cases D.lead l' hl hL with
    | stay hc _ _ h3 => exact ⟨hc, h3⟩
    | cmd _ nq => exact absurd hA (nq hql)
    | none _ _ _ _ hu => exact absurd hA hu
    | say _ nq => exact absurd hql nq
    | tell o ho hoL hol => exact absurd (hs o ho hoL) hol
    | two _ _ _ _ h1 => exact absurd hL' h1
    | one h1 => exact absurd hL' h1
  have hq' : QS R B S' := ⟨l', hl, hL', fun z hz hz' => hs z hz (ld_old D hz hz'), by rw [hst.2]; exact hql⟩
  have hnl : ∀ j ∈ B, ¬ S'.ld j → ¬ S.ld j := fun j hj h h' => h (hs j hj h' ▸ hL')
  have sub : ∀ j ∈ B, ¬ S.ld j → R.mark (S'.x j) = 0 → R.mark (S.x j) = 0 ∧ ¬ ch j := fun j hj hjL h0 => by
    have h1 : R.mark (S.x j) = 0 := by
      by_contra h
      rw [quiet_mark T D hl hL hs hql hj hjL (Nat.pos_of_ne_zero h)] at h0; exact h h0
    refine ⟨h1, ?_⟩
    rcases (D.fol j hj hjL).2.2 with ⟨hc, -⟩ | ⟨y, hy, hyL, t, ha, -, -⟩ | ⟨y, hy, hyL, -, -, hx, -⟩
    · exact hc
    · rw [hs y hy hyL] at ha; exact absurd (ha.2.2.2.2 ▸ hql) (not_quiet_mv _ _)
    · have n1 := F.hN j hj
      have n2 := F.hN y hy
      rw [hx, (hA j hj hjL).2, (ms_facts F.hk n1.1 (n1.2.trans (k_le R)) n2.1 n2.2).1] at h0
      omega
  have hsub : (B.filter fun j => ¬ S'.ld j ∧ R.mark (S'.x j) = 0) ⊆ B.filter fun j => ¬ S.ld j ∧ R.mark (S.x j) = 0 :=
    fun j hj => by
      obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.1 hj
      exact Finset.mem_filter.2 ⟨h1, hnl j h1 h2, (sub j h1 (hnl j h1 h2) h3).1⟩
  refine ⟨hq', ?_, ?_⟩
  · unfold Phi; rw [ite_eq_left hq', ite_eq_left hq0]; exact Finset.card_le_card hsub
  · rintro ⟨i, hi, hc⟩
    unfold Phi; rw [ite_eq_left hq', ite_eq_left hq0]
    have hiL : ¬ S.ld i := fun h => hst.1 (hs i hi h ▸ hc)
    refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset hsub).2 ⟨i, Finset.mem_filter.2 ⟨hi, hiL, ?_⟩, fun h => ?_⟩)
    · by_contra h
      have h2 := quiet_mark T D hl hL hs hql hi hiL (Nat.pos_of_ne_zero h)
      rcases (D.fol i hi hiL).2.2 with ⟨hc', -⟩ | ⟨y, hy, hyL, t, ha, -, -⟩ | ⟨y, hy, hyL, -, -, -, hne⟩
      · exact hc' hc
      · rw [hs y hy hyL] at ha; exact not_quiet_mv _ _ (ha.2.2.2.2 ▸ hql)
      · exact hne h2
    · obtain ⟨-, -, h3⟩ := Finset.mem_filter.1 h
      exact (sub i hi hiL h3).2 hc

omit T' in
/-- What leader `l` counts, if nobody leaves and it is not alone with a quiet code. -/
theorem pot_lead (hq : ¬ QS R B S) (hst : ∀ l ∈ B, S.ld l → S'.ld l) {l : Fin n} (hl : l ∈ B) (hL : S.ld l) :
    (val R N B S' l ≤ val R N B S l ∧ ((ch l ∨ ∃ j ∈ B, Tm R B S S' l j) → val R N B S' l < val R N B S l)) ∨
      ∃ j ∈ B, ¬ Gd R N S j ∧ Tm R B S S' l j := by
  have hl' := hst l hl hL
  have hnl : ∀ j ∈ B, ¬ S'.ld j → ¬ S.ld j := fun j hj h h' => h (hst j hj h')
  have hh : ¬ Sole B S l → S'.h l = S.h l := by
    cases D.lead l hl hL with
    | stay _ _ h2 => exact fun _ => h2
    | cmd _ _ _ _ _ _ _ _ _ _ _ _ _ h2 => exact h2
    | none _ h2 => exact fun _ => h2
    | say _ _ _ _ h2 => exact h2
    | tell _ _ _ _ _ h2 => exact fun _ => h2
    | two _ _ _ _ h1 => exact absurd hl' h1
    | one h1 => exact absurd hl' h1
  have tl : ∀ y ∈ B, ¬ S.ld y → S.h y = S'.h l → S'.x y = S.x y ∨ Tm R B S S' l y := fun y hy hyL hyh => by
    rcases (D.fol y hy hyL).2.2 with ⟨-, hx⟩ | ⟨z, hz, hzL, t, ha, hx, hf⟩ | ⟨z, hz, hzL, hs, hzq, -⟩
    · exact Or.inl hx
    · obtain rfl : z = l := by
        by_cases hs : Sole B S l
        · exact hs z hz hzL
        · exact G.uniq z hz l hl hzL hL (ha.2.2.1.symm.trans (hyh.trans (hh hs)))
      exact Or.inr ⟨t, ha, hx, hf⟩
    · exact absurd ⟨z, hz, hzL, hs, hzq⟩ hq
  have cmn : ∀ y ∈ B, S'.x y = S.x y → Cm R N B S y → Cm R N B S' y := fun y hy hx h => by
    unfold Cm Srt; rw [hx]
    exact h.imp_right fun h => ⟨fun z hz hz' => srt_next F T D h.1 hz (hnl z hz hz'), h.2⟩
  have adn : ∀ y ∈ B, ¬ S.ld y → ∀ t < R.M, S.h y = S'.h l → S'.x y = S.x y → S'.c l = R.mv (S.x y) t →
      Ad R B S' l y t := fun y hy hyL t ht hyh hx hc =>
    ⟨hy, (D.fol y hy hyL).1, (D.fol y hy hyL).2.1.trans hyh, ht, by rw [hx]; exact hc⟩
  by_cases hT : ∃ j ∈ B, Tm R B S S' l j
  · obtain ⟨j, hj, t, ha, hx, hf⟩ := id hT
    by_cases hg : Gd R N S j
    swap
    · exact Or.inr ⟨j, hj, hg, t, ha, hx, hf⟩
    left
    have uj : ∀ j2 t2, Ad R B S l j2 t2 → j2 = j := fun j2 t2 h => G.plc j2 h.1 j hj h.2.1 ha.2.1
      (h.2.2.1.trans ha.2.2.1.symm) (mv_inj h.2.2.2.1 ha.2.2.2.1 (h.2.2.2.2.symm.trans ha.2.2.2.2)).1
    have nq : ¬ R.Quiet (S.c l) := by rw [ha.2.2.2.2]; exact not_quiet_mv _ _
    have n0 : S.c l ≠ 0 := by rw [ha.2.2.2.2]; have := mv_ge (E := R) (S.x j) t; omega
    have nC : ¬ ∃ j t, Ad R B S l j t ∧ Cm R N B S j := fun ⟨j2, t2, h1, h2⟩ => hg.not_cm (uj j2 t2 h1 ▸ h2)
    have v5 : val R N B S l = 5 := by
      unfold val
      rw [ite_eq_right n0, ite_eq_right nq, ite_eq_right fun ⟨j, t, h1, h2, _⟩ => nC ⟨j, t, h1, h2⟩, ite_eq_right nC,
        ite_eq_left ⟨j, t, ha⟩]
    have v3 : val R N B S' l ≤ 3 := by
      cases D.lead l hl hL with
      | stay _ _ h2 h3 =>
        refine val_le3 fun ⟨j2, t2, k1, k2, k3, k4, k5⟩ => ?_
        have k2 := hnl j2 k1 k2
        rw [(D.fol j2 k1 k2).2.1] at k3
        rw [h3, ha.2.2.2.2] at k5
        have k6 := (mv_inj ha.2.2.2.1 k4 k5).1
        rcases tl j2 k1 k2 k3 with h | ⟨t3, h, h', h''⟩
        · have : j2 = j := G.plc j2 k1 j hj k2 ha.2.1 (k3.trans (h2.trans ha.2.2.1.symm)) (h.symm.trans k6.symm)
          subst this
          exact hf j2 hj k2 rfl (h.symm.trans hx)
        · exact h'' j hj ha.2.1 (ha.2.2.1.trans (h2.symm.trans k3.symm)) (k6.trans h')
      | cmd _ _ j0 hj0 hj0L t0 ht0 hc0 hh0 _ _ _ hm =>
        have h1 : S'.x j0 = S.x j0 := (tl j0 hj0 hj0L hh0.symm).resolve_right fun ⟨t3, h, _⟩ =>
          hg.not_cm (uj j0 t3 h ▸ hm)
        exact (val_cmd (adn j0 hj0 hj0L t0 ht0 hh0.symm h1 hc0) (cmn j0 hj0 h1 hm)).trans (by norm_num)
      | none _ _ h3 => exact (val_small (Or.inl h3)).trans (by norm_num)
      | say _ _ h3 => exact (val_small (Or.inr (by rw [h3]; exact ⟨le_rfl, by omega⟩))).trans (by norm_num)
      | tell o ho _ _ _ _ h3 => exact (val_small (Or.inr (by rw [h3]; exact quiet_num F ho))).trans (by norm_num)
      | two _ _ _ _ h1 => exact absurd hl' h1
      | one h1 => exact absurd hl' h1
    exact ⟨by omega, fun _ => by omega⟩
  left
  have fx : ∀ y ∈ B, ¬ S.ld y → S.h y = S'.h l → S'.x y = S.x y := fun y hy hyL hyh =>
    (tl y hy hyL hyh).resolve_right fun h => hT ⟨y, hy, h⟩
  have frn : ∀ t, Fre B S (S'.h l) t → Fre B S' (S'.h l) t := fun t h y hy hy' hyh => by
    have hyL := hnl y hy hy'
    have h1 := (D.fol y hy hyL).2.1.symm.trans hyh
    rw [fx y hy hyL h1]; exact h y hy hyL h1
  cases D.lead l hl hL with
  | stay hc _ h2 h3 =>
    refine ⟨val_mono h3 ?_ ?_ ?_, fun h => absurd h (not_or.2 ⟨hc, hT⟩)⟩
    · rintro ⟨j, t, ⟨h4, h5, h6, h7, h8⟩, h9, h10⟩
      have h1 := fx j h4 h5 (h6.trans h2.symm)
      exact ⟨j, t, adn j h4 h5 t h7 (h6.trans h2.symm) h1 (h3.trans h8), cmn j h4 h1 h9, frn t (h2.symm ▸ h10)⟩
    · rintro ⟨j, t, ⟨h4, h5, h6, h7, h8⟩, h9⟩
      have h1 := fx j h4 h5 (h6.trans h2.symm)
      exact ⟨j, t, adn j h4 h5 t h7 (h6.trans h2.symm) h1 (h3.trans h8), cmn j h4 h1 h9⟩
    · rintro ⟨j, t, h4, h5, h6, h7, h8⟩
      have h5 := hnl j h4 h5
      rw [(D.fol j h4 h5).2.1] at h6
      rw [fx j h4 h5 h6, h3] at h8
      exact ⟨j, t, h4, h5, h6.trans h2, h7, h8⟩
  | cmd _ nq j0 hj0 hj0L t0 ht0 hc0 hh0 _ _ hf0 hm _ nk =>
    have h1 := fx j0 hj0 hj0L hh0.symm
    have v0 := val_free (adn j0 hj0 hj0L t0 ht0 hh0.symm h1 hc0) (cmn j0 hj0 h1 hm) (frn t0 (hh0.symm ▸ hf0))
    have v1 : 1 ≤ val R N B S l := val_ge1 (fun h => absurd (T.quiet l hl hL h).1 (nq h))
      fun ⟨j, t, k1, k2, k3⟩ => nk j t k1 k2 (T.cmd l hl hL j t k1).1 (T.cmd l hl hL j t k1).2 k3
    exact ⟨by omega, fun _ => by omega⟩
  | none _ _ h3 h0 hu hn =>
    have v0 : val R N B S' l ≤ 2 := val_small (Or.inl h3)
    have v1 := val_ge3 (N := N) h0 (fun h => hu (T.quiet l hl hL h).1) fun ⟨j, t, k1, k2⟩ => hn j k1.1 k1.2.1 k1.2.2.1 k2
    exact ⟨by omega, fun _ => by omega⟩
  | say _ nq h3 hA _ hn =>
    have v0 : val R N B S' l = 1 := by
      unfold val; rw [h3, ite_eq_right one_ne_zero, ite_eq_left ⟨le_rfl, by omega⟩, ite_eq_left rfl]
    have v1 := val_ge2 (N := N) nq fun ⟨j, t, k1, k2⟩ => Gd.not_cm (S := S) (R := R) (N := N)
      ⟨hn j k1.1 k1.2.1 fun _ => k1.2.2.1, (hA j k1.1 k1.2.1).2⟩ k2
    exact ⟨by omega, fun _ => by omega⟩
  | tell o ho hoL hol _ _ h3 hne hA hor =>
    have no := F.hN o ho
    have v0 : val R N B S' l = 0 := by
      unfold val; rw [h3, ite_eq_right (by omega), ite_eq_left (quiet_num F ho), ite_eq_right (by omega)]
    have v1 : 1 ≤ val R N B S l := by
      by_cases h : R.Quiet (S.c l)
      · refine val_ge1 (fun _ => ?_) fun ⟨j, t, k1, _⟩ => not_quiet_mv _ _ (k1.2.2.2.2 ▸ h)
        exact ((T.quiet l hl hL h).2.2 o ho hoL hol).1.resolve_right fun h' => hne (h3.trans h'.symm)
      · exact le_trans (by norm_num) (val_ge2 (N := N) h fun ⟨j, t, k1, k2⟩ => Gd.not_cm (S := S) (R := R) (N := N)
          ⟨hor.resolve_left h j k1.1 k1.2.1, (hA j k1.1 k1.2.1).2⟩ k2)
    exact ⟨by omega, fun _ => by omega⟩
  | two _ _ _ _ h1 => exact absurd hl' h1
  | one h1 => exact absurd hl' h1

/-- **The potential never grows, and drops in every round in which a robot between the ends moves.** -/
theorem round_pot : Phi R N B S' ≤ Phi R N B S ∧ ((∃ i ∈ B, ch i) → Phi R N B S' < Phi R N B S) := by
  by_cases hq : QS R B S
  · exact (pot_quiet F T D T' hq).2
  by_cases hq' : QS R B S'
  · have h : Phi R N B S' < Phi R N B S := by
      unfold Phi; rw [ite_eq_left hq', ite_eq_right hq]
      have h1 := Finset.card_le_univ (B.filter fun j => ¬ S'.ld j ∧ R.mark (S'.x j) = 0)
      rw [Fintype.card_fin] at h1; omega
    exact ⟨h.le, fun _ => h⟩
  have hst : ∀ l ∈ B, S.ld l → S'.ld l := fun l hl hL => by_contra fun h => by
    obtain ⟨o, ho, ho'⟩ := T'.ex
    obtain ⟨-, -, h1, -, h2, -, h3, -⟩ := leave_other F G T D hl hL h ho ho'
    exact hq' ⟨o, ho, ho', h3, by rw [h1]; exact h2⟩
  let τ : Fin n → Fin n → ℕ := fun l j => if S.ld l ∧ ¬ Gd R N S j ∧ Tm R B S S' l j then 11 else 0
  have big : ∀ l j, j ∈ B → S.ld l → ¬ Gd R N S j → Tm R B S S' l j → 11 ≤ ∑ j ∈ B, τ l j := fun l j hj h1 h2 h3 => by
    have e : τ l j = 11 := ite_eq_left ⟨h1, h2, h3⟩
    rw [← e]; exact Finset.single_le_sum (f := fun j => τ l j) (fun _ _ => Nat.zero_le _) hj
  have lead : ∀ l ∈ B, S.ld l → pay R N B S' l + ∑ y ∈ B, τ y l ≤ pay R N B S l + ∑ j ∈ B, τ l j ∧
      ((ch l ∨ ∃ j ∈ B, Tm R B S S' l j) → pay R N B S' l + ∑ y ∈ B, τ y l < pay R N B S l + ∑ j ∈ B, τ l j) := by
    intro l hl hL
    have e : ∑ y ∈ B, τ y l = 0 := Finset.sum_eq_zero fun y _ => ite_eq_right fun h => by
      obtain ⟨-, -, t, h, -⟩ := h; exact h.2.1 hL
    have e1 : pay R N B S' l = val R N B S' l := ite_eq_left (hst l hl hL)
    have e2 : pay R N B S l = val R N B S l := ite_eq_left hL
    rw [e, e1, e2]
    rcases pot_lead F G T D hq hst hl hL with ⟨h1, h2⟩ | ⟨j, hj, h1, h2⟩
    · exact ⟨by omega, fun h => by have := h2 h; omega⟩
    · have := big l j hj hL h1 h2
      have := val_le (R := R) (N := N) (B := B) (S := S') l
      exact ⟨by omega, fun _ => by omega⟩
  have all : ∀ i ∈ B, pay R N B S' i + ∑ y ∈ B, τ y i ≤ pay R N B S i + ∑ j ∈ B, τ i j := by
    intro i hi
    by_cases hL : S.ld i
    · exact (lead i hi hL).1
    refine le_trans ?_ (Nat.le_add_right _ _)
    obtain ⟨hL', -, hF⟩ := D.fol i hi hL
    have e1 : pay R N B S' i = if Gd R N S' i then 0 else 11 := ite_eq_right hL'
    have e2 : pay R N B S i = if Gd R N S i then 0 else 11 := ite_eq_right hL
    rw [e1, e2]
    rcases hF with ⟨-, hx⟩ | ⟨l, hl, hlL, t, ha, hx, hf⟩ | ⟨z, hz, hzL, hs, hzq, -⟩
    · have e : ∑ y ∈ B, τ y i = 0 := Finset.sum_eq_zero fun y _ => ite_eq_right fun h => by
        obtain ⟨-, -, t, -, h1, h2⟩ := h; exact h2 i hi hL rfl (hx.symm.trans h1)
      have e3 : Gd R N S' i ↔ Gd R N S i := by unfold Gd; rw [hx]
      rw [e, if_congr e3 rfl rfl]
      exact (Nat.add_zero _).le
    · rw [ite_eq_left (told_good T hl hlL ha hx)]
      have e : ∑ y ∈ B, τ y i = τ l i := Finset.sum_eq_single_of_mem l hl fun y hy hyl => ite_eq_right fun h => by
        obtain ⟨h1, -, t', h2, -⟩ := h
        exact hyl (G.uniq y hy l hl h1 hlL (h2.2.2.1.symm.trans ha.2.2.1))
      rw [e]
      by_cases hg : Gd R N S i
      · have : τ l i = 0 := ite_eq_right fun h => h.2.1 hg
        omega
      · rw [ite_eq_right hg]
        show 0 + (if _ then 11 else 0) ≤ 11
        split_ifs <;> omega
    · exact absurd ⟨z, hz, hzL, hs, hzq⟩ hq
  obtain ⟨s1, s2⟩ := sum_drop all
  unfold Phi
  rw [ite_eq_right hq', ite_eq_right hq]
  refine ⟨by omega, fun ⟨i, hi, hc⟩ => ?_⟩
  have := s2 (by
    by_cases hL : S.ld i
    · exact ⟨i, hi, (lead i hi hL).2 (Or.inl hc)⟩
    rcases (D.fol i hi hL).2.2 with ⟨h, -⟩ | ⟨l, hl, hlL, t, ha, hx, hf⟩ | ⟨z, hz, hzL, hs, hzq, -⟩
    · exact absurd hc h
    · exact ⟨l, hl, (lead l hl hlL).2 (Or.inr ⟨i, hi, t, ha, hx, hf⟩)⟩
    · exact absurd ⟨z, hz, hzL, hs, hzq⟩ hq)
  omega

end Potential

end Core

/-! ## What the protocol does, in whole numbers -/

section Act

open Classical

/-- A free plain slot. -/
theorem free_facts {m : ℕ} {R : View m} (hk : R.k + 2 ≤ R.n) {j t : ℕ} (hj : 1 ≤ j) (hj' : j ≤ m) (ht : 1 ≤ t)
    (ht' : t ≤ R.n) : R.Plain ((j - 1) * (2 * R.n) + t) ∧ R.sect ((j - 1) * (2 * R.n) + t) = j := by
  obtain ⟨f1, -, f3⟩ := slot_facts (E := R) hj hj' (t := t) (by omega) (by omega)
  obtain ⟨-, g2, -⟩ := slot_facts (E := R) hj hj' (t := t + 1) (by omega) (by omega)
  refine ⟨⟨f1, by omega, by rw [f3]; exact ht'⟩, ?_⟩
  unfold View.sect
  rw [show (j - 1) * (2 * R.n) + t - 1 = (t - 1) + (j - 1) * (2 * R.n) by omega,
    Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega)]
  omega

/-- A place with a code is the point of this code in its half. -/
theorem code_place {m : ℕ} {E : View m} (hm : 0 < m) {z : ℝ × ℝ} (hC : OnC z) (hg : E.code z < E.G) (h : 0 < E.code z) :
    z = E.codePt (side z) (E.code z) := by
  obtain ⟨-, h2⟩ := code_spec h
  obtain ⟨e, he, h3⟩ := eq_polar hC h2
  have h4 : z = E.codePt e (E.code z) := h3
  have h5 : side z = e := by rw [h4]; exact side_codePt hm he hg
  rw [h5]; exact h4

section View

variable {n m : ℕ} {E : View m} {w : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {B : Finset (Fin n)} {a b i : Fin n}

/-- **What a leader shows**, ends of one colour (`Reads.cmd2_spec`, with the target of the command). -/
theorem cmd2_cases (H : Reads E w col B a b i) (hm : 0 < m) (hS : E.SameEnds) (hA : E.Arc (w i)) (two : Prop) :
    cmd2 E two = w i ∨ (E.Arc (cmd2 E two) ∧ Target (cmd2 E two) ∧
      ((¬ Keep2 E two ∧ ∃ j ∈ B, j ≠ i ∧ ¬ E.Arc (w j) ∧ (two → side (w j) = ownSide (w i)) ∧
          (¬ E.Sorted (w j, col j) ∨ ((∀ o ∈ E.onW, E.Sorted o) ∧ ¬ E.Plain (E.idx (w j)))) ∧
          side (cmd2 E two) = side (w j) ∧
          E.code (cmd2 E two) = E.mv (E.idx (w j)) (E.freeSlot (side (w j)) (E.rank (col j)))) ∨
        ((¬ ∃ k e, CanCmd2 E two e k) ∧ (∃ o ∈ E.onW, ¬ E.Sorted o) ∧ side (cmd2 E two) = ownSide (w i) ∧
          E.code (cmd2 E two) = 0 ∧ ¬ (side (w i) = ownSide (w i) ∧ E.code (w i) = 0)) ∨
        ((¬ ∃ k e, CanCmd2 E two e k) ∧ (∀ o ∈ E.onW, E.Sorted o) ∧ side (cmd2 E two) = ownSide (w i) ∧
          E.code (cmd2 E two) = 1))) := by
  have hown : ownSide E.me = ownSide (w i) := by rw [H.me]
  have ho := InnerPoint.ownSide_pm (w i)
  have cmd : ∀ s : ℝ, ∀ k, CanCmd2 E two s k → E.Arc (E.codePt s (task2 E s k)) ∧ Target (E.codePt s (task2 E s k)) ∧
      ∃ j ∈ B, j ≠ i ∧ ¬ E.Arc (w j) ∧ (two → side (w j) = ownSide (w i)) ∧
          (¬ E.Sorted (w j, col j) ∨ ((∀ o ∈ E.onW, E.Sorted o) ∧ ¬ E.Plain (E.idx (w j)))) ∧
          side (E.codePt s (task2 E s k)) = side (w j) ∧
          E.code (E.codePt s (task2 E s k)) = E.mv (E.idx (w j)) (E.freeSlot (side (w j)) (E.rank (col j))) := by
    rintro s k ⟨h1, h2, hs, h3, h4⟩
    obtain ⟨j, j1, j2, j3, j4, ⟨t, t1, t2⟩, j5⟩ := H.task2_spec hm h4
    have hx : E.idx (w j) = k := by rw [j4]; exact idx_grid s h1 h2
    have hsd : side (w j) = s := by rw [j4]; exact side_grid hs h2
    have hg : task2 E s k < E.G := by rw [t2]; exact mv_lt h2 t1
    obtain ⟨c1, c2, c3, c4⟩ := Reads.codePt_spec (E := E) hm hs hg
    obtain ⟨c, hc, hv⟩ := task2_same hS h4
    obtain ⟨y, y1, -, -, y4, rfl⟩ := H.colAt_some hc
    obtain rfl := H.inj y y1 j j1 (y4.trans j4.symm)
    refine ⟨c1, c2, y, j1, j2, j3, fun h => by rw [hsd, h3 h, hown], ?_, by rw [c3, hsd], by rw [c4, hv, hx, hsd]⟩
    by_cases hall : ∀ o ∈ E.onW, E.Sorted o
    · refine Or.inr ⟨hall, fun hP => ?_⟩
      have h6 := (hall _ (H.mem_onW.2 ⟨y, j1, j2, j3, rfl⟩)).2
      simp only at h6
      rw [hx] at hP h6
      unfold task2 at h4
      rw [hc] at h4; simp only at h4
      rw [ite_eq_left ⟨hS, hall⟩, ite_eq_left ⟨hP, h6⟩] at h4
      exact lt_irrefl _ h4
    · push Not at hall
      exact Or.inl (j5 hS hall hx.symm)
  by_cases h1 : Keep2 E two
  · left; unfold cmd2; rw [ite_eq_left h1]; exact H.me
  by_cases h2 : ∃ k s, CanCmd2 E two s k
  · right
    have h3 : ∃ s k, CanCmd2 E two s k ∧ cmd2 E two = E.codePt s (task2 E s k) := by
      unfold cmd2
      rw [ite_eq_right h1, dite_eq_left h2]
      by_cases h3 : CanCmd2 E two (ownSide E.me) (Nat.find h2)
      · rw [ite_eq_left h3]; exact ⟨_, _, h3, rfl⟩
      · rw [ite_eq_right h3]
        obtain ⟨s, hs⟩ := Nat.find_spec h2
        have e : s = -ownSide E.me := by
          have h5 : s ≠ ownSide E.me := fun h => h3 (h ▸ hs)
          rcases hs.2.2.1 with h | h <;> rcases hown ▸ ho with h' | h' <;>
            first | exact absurd (h.trans h'.symm) h5 | (rw [h, h']; norm_num) | rw [h, h']
        rw [e] at hs
        exact ⟨_, _, hs, rfl⟩
    obtain ⟨s, k, h3, h4⟩ := h3
    obtain ⟨c1, c2, c3⟩ := cmd s k h3
    rw [h4]; exact ⟨c1, c2, Or.inl ⟨h1, c3⟩⟩
  by_cases h3 : ∃ o ∈ E.onW, ¬ E.Sorted o
  · have e : cmd2 E two = E.nothing (ownSide (w i)) := by
      unfold cmd2; rw [ite_eq_right h1, dite_eq_right h2, ite_eq_left (Or.inr h3), hown]
    by_cases h4 : side (w i) = ownSide (w i) ∧ E.code (w i) = 0
    · left; rw [e]; unfold View.nothing
      rw [H.me, ite_eq_left ⟨hA, h4.1, h4.2⟩]
    rcases H.nothing_spec hm ho with h | ⟨c1, c2, c3, c4⟩
    · left; rw [e]; exact h
    · right; rw [e]; exact ⟨c1, c2, Or.inr (Or.inl ⟨h2, h3, c3, c4, h4⟩)⟩
  · have e : cmd2 E two = E.codePt (ownSide (w i)) 1 := by
      unfold cmd2; rw [ite_eq_right h1, dite_eq_right h2, ite_eq_right (not_or.2 ⟨not_not.2 hS, h3⟩), hown]
    obtain ⟨c1, c2, c3, c4⟩ := Reads.codePt_spec (E := E) hm ho (Reads.small_lt_G (g := 1) (by omega))
    push Not at h3
    right; rw [e]; exact ⟨c1, c2, Or.inr (Or.inr ⟨h2, h3, c3, c4⟩)⟩

end View

/-- The state of the places `w`, in whole numbers. -/
def shp {n m : ℕ} (R : View m) (w : Fin n → ℝ × ℝ) : Shape n :=
  ⟨fun j => R.Arc (w j), fun j => side (w j), fun j => R.idx (w j), fun j => R.code (w j)⟩

variable {n m : ℕ} {R : View m} {w w' : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {B : Finset (Fin n)} {a b : Fin n}

theorem side_three (z : ℝ × ℝ) : side z = 1 ∨ side z = -1 ∨ side z = 0 := by unfold side; split_ifs <;> simp

theorem geo_of (hC : ∀ j ∈ B, OnC (w j)) (hinj : ∀ j ∈ B, ∀ j' ∈ B, w j = w j' → j = j') (hG : GridB R w B) :
    Geo B (shp R w) where
  uniq l hl o ho h1 h2 h := Reads.arc_side hG hl ho h1 h2 h
  two l hl o ho h1 h2 hne j hj hjA := by
    have h3 := hG.1 l hl o ho hne.symm h1 h2
    have h4 := InnerPoint.side_pm (grid_off_axis (hC j hj) ((hG.2 j hj).resolve_left hjA))
    show side (w j) = side (w l) ∨ side (w j) = side (w o)
    rcases side_three (w l) with h | h | h <;> rcases side_three (w o) with h' | h' | h' <;> rw [h, h'] at h3 ⊢ <;>
      first | (exfalso; norm_num at h3; done) | tauto
  most l hl o ho h1 h2 hne z hz h3 := by
    by_contra h
    push Not at h
    exact no_three (hG.1 l hl o ho hne.symm h1 h2) (hG.1 l hl z hz h.1.symm h1 h3) (hG.1 o ho z hz h.2.symm h2 h3)
  plc x hx j hj h1 h2 h3 h4 := same_idx hC hinj hG hx hj h1 h2 h3 h4

section Robot

variable {E : View m} {s : ℝ} {i : Fin n} (F : Fr R w col B a b E s i)
include F

theorem arcz (z : ℝ × ℝ) : E.Arc (refl s z) ↔ R.Arc z := by rw [arc_refl F.hs, arc_num F.hn]
theorem idxz (z : ℝ × ℝ) : E.idx (refl s z) = R.idx z := by rw [idx_refl, idx_num F.hn]
theorem codez (z : ℝ × ℝ) : E.code (refl s z) = R.code z := by rw [code_refl F.hs, code_num F.hn]
theorem sidez (z z' : ℝ × ℝ) : side (refl s z) = side (refl s z') ↔ side z = side z' := by
  rw [Codes.side_refl F.hs, Codes.side_refl F.hs]
  rcases F.hs with h | h <;> rw [h] <;> constructor <;> intro h <;> linarith
theorem plainz (x : ℕ) : E.Plain x ↔ R.Plain x := by unfold View.Plain View.off; rw [I_num F.hn, F.hn]

variable (W : Wd R w col B a b) (hab : col a = col b) (K : Fit R (fun j => R.rank (col j)) B) (hi : i ∈ B)
include W hab K hi

omit W K hi in
/-- The nonleaders are sorted, as the leader `i` sees it. -/
theorem alls_iff (hA : R.Arc (w i)) : AllS R (fun j => R.rank (col j)) B (shp R w) ↔ ∀ o ∈ E.onW, E.Sorted o := by
  constructor
  · intro h o ho
    obtain ⟨j, h1, -, h3, rfl⟩ := F.onW.1 ho
    exact (F.sorted hab _).2 (h j h1 h3)
  · intro h j hj hj'
    exact (F.sorted hab _).1 (h _ (F.onW.2 ⟨j, hj, fun e => hj' (e ▸ hA), hj', rfl⟩))

omit W K hi in
theorem cm_iff (hA : R.Arc (w i)) (j : Fin n) : Cm R (fun j => R.rank (col j)) B (shp R w) j ↔
    (¬ E.Sorted (refl s (w j), col j) ∨ ((∀ o ∈ E.onW, E.Sorted o) ∧ ¬ E.Plain (E.idx (refl s (w j))))) := by
  unfold Cm
  rw [alls_iff F hab hA, F.idx, plainz F, F.sorted hab]; rfl

omit hab hi in
/-- The free slot that a view names, in the numbers of `R`. -/
theorem freez {j : ℕ} (hj : 1 ≤ j) (hj' : j ≤ m) (e : ℝ) : R.Plain (E.freeSlot e j) ∧ R.sect (E.freeSlot e j) = j ∧
    1 ≤ E.freeSlot e j ∧ E.freeSlot e j < E.I ∧ ∀ o ∈ E.rest, o.1 ≠ E.grid e (E.freeSlot e j) := by
  obtain ⟨t, t1, t2, h, hf⟩ := free_spec (E := E) W.hm hj hj' e
  obtain ⟨p1, p2⟩ := free_facts (R := E) (by rw [F.hk, F.hn]; exact K.hk) hj hj' t1 t2
  rw [← h] at p1 p2
  exact ⟨(plainz F _).1 p1, by rw [← F.sect]; exact p2, p1.1, by have := p1.2.1; omega, hf⟩

omit hab K hi in
/-- A robot that is no leader, on the grid point that the view shows for its half and index. -/
theorem rest_place {y : Fin n} (hy : y ∈ B) (hyi : y ≠ i) (hyA : ¬ R.Arc (w y)) : (refl s (w y), col y) ∈ E.rest ∧
    refl s (w y) = E.grid (side (refl s (w y))) (R.idx (w y)) := by
  obtain ⟨a', b', -, H⟩ := F.rd
  refine ⟨H.mem_rest.2 ⟨y, hy, hyi, fun h => hyA (F.arc.1 h), rfl⟩, ?_⟩
  have h := (H.place hy (by rw [F.idx]; exact (W.grid.2 y hy).resolve_left hyA)).2
  simp only [F.idx] at h
  exact h

/-- **A leader that shows a command, nothing, or that all are sorted.** -/
theorem lea_cmd (hA : R.Arc (w i)) (nq : R.Quiet (R.code (w i)) → ¬ AllS R (fun j => R.rank (col j)) B (shp R w))
    (hu : refl s (w' i) = cmd2 E E.arcs.Nonempty) :
    Lea R (fun j => R.rank (col j)) B (shp R w) (shp R w') (fun j => w' j ≠ w j) i ∧
      (w' i = w i ∨ Target (refl s (w' i))) := by
  have hm := W.hm
  have hSE := F.ends.2 hab
  obtain ⟨a', b', -, H⟩ := id F.rd
  have two_iff : ¬ Sole B (shp R w) i → E.arcs.Nonempty := fun h => F.arcs_ne.2 (by
    unfold Sole at h; push Not at h
    obtain ⟨o, h1, h2, h3⟩ := h; exact ⟨o, h1, h3, h2⟩)
  have own : ¬ Sole B (shp R w) i → ownSide (refl s (w i)) = side (refl s (w i)) := fun h => by
    obtain ⟨o, h1, h2, h3⟩ := F.arcs_ne.1 (two_iff h)
    have h4 := W.grid.1 o h1 i hi h2 h3 hA
    refine side_own ?_
    rw [Codes.side_refl F.hs]
    rcases side_three (w i) with h5 | h5 | h5
    · rw [h5]; rcases F.hs with h | h <;> rw [h] <;> norm_num
    · rw [h5]; rcases F.hs with h | h <;> rw [h] <;> norm_num
    · rw [h5, mul_zero] at h4; norm_num at h4
  have nocan : (¬ ∃ k e, CanCmd2 E E.arcs.Nonempty e k) → ∀ j ∈ B, ¬ R.Arc (w j) →
      (¬ Sole B (shp R w) i → side (w j) = side (w i)) → ¬ Cm R (fun j => R.rank (col j)) B (shp R w) j := by
    intro h j hj hjA hsd hcm
    have hji : j ≠ i := fun e => hjA (e ▸ hA)
    have hx := (W.grid.2 j hj).resolve_left hjA
    have hjA' : ¬ E.Arc (refl s (w j)) := fun h => hjA (F.arc.1 h)
    have hx' : 0 < E.idx (refl s (w j)) := by rw [F.idx]; exact hx
    refine h (can_cmd H hj hx' (fun h' => ?_) ?_)
    · have hns : ¬ Sole B (shp R w) i := fun hs => by
        obtain ⟨o, h1, h2, h3⟩ := F.arcs_ne.1 h'; exact h2 (hs o h1 h3)
      show side (refl s (w j)) = ownSide (refl s (w i))
      rw [own hns]; exact (sidez F _ _).2 (hsd hns)
    · rcases (cm_iff F hab hA j).1 hcm with h1 | ⟨h1, h2⟩
      · exact H.task2_pos hj hji hjA' hx' hSE h1
      · exact ThreeWaiting.task2_marked H hj hji hjA' hx' h2 hSE h1
  rcases cmd2_cases H hm hSE (F.arc.2 hA) E.arcs.Nonempty with h | ⟨c1, c2, h⟩
  · have e : w' i = w i := InnerPoint.refl_inj F.hs (hu.trans h)
    refine ⟨.stay (not_not.2 e) ?_ ?_ ?_, Or.inl e⟩ <;> simp only [shp, e]
    exact hA
  rw [← hu] at c1 c2 h
  have hA' := (arcz F _).1 c1
  refine ⟨?_, Or.inr c2⟩
  rcases h with ⟨nk, j, hj, hji, hjA, hsd, hcm, e1, e2⟩ | ⟨h1, h2, e1, e2, h3⟩ | ⟨h1, h2, e1, e2⟩
  · have hjA : ¬ R.Arc (w j) := fun h => hjA (F.arc.2 h)
    have hr := F.rank_le hj hji
    obtain ⟨p1, p2, p3, p4, p5⟩ := freez F W K hr.1 (hr.2.trans (k_le E)) (side (refl s (w j)))
    rw [codez F, mv_num F.hn, F.idx] at e2
    have hjs := (sidez F _ _).1 e1
    refine .cmd hA' nq j hj hjA (E.freeSlot (side (refl s (w j))) (E.rank (col j))) ?_ e2 hjs p1
      (p2.trans (F.rk hab _)) ?_ ((cm_iff F hab hA j).2 hcm) ?_ ?_
    · rw [← M_num F.hn]; unfold View.M; omega
    · intro y hy hyA hys hyx
      have hyi : y ≠ i := fun e => hyA (e ▸ hA)
      obtain ⟨r1, r2⟩ := rest_place F W hy hyi hyA
      change side (w y) = side (w j) at hys
      change R.idx (w y) = _ at hyx
      rw [hyx, (sidez F _ _).2 hys] at r2
      exact p5 _ r1 r2
    · intro hns
      have h5 := hsd (two_iff hns)
      show side (w' i) = side (w i)
      rw [hjs]; exact (sidez F _ _).1 (h5.trans (own hns))
    · rintro j' t' ⟨k1, k2, k3, k4, k5⟩ kc kp ks kf
      change ¬ R.Arc (w j') at k2
      change side (w j') = side (w i) at k3
      change R.code (w i) = R.mv (R.idx (w j')) t' at k5
      have hji' : j' ≠ i := fun e => k2 (e ▸ hA)
      have hx := (W.grid.2 j' k1).resolve_left k2
      have k2' : ¬ E.Arc (refl s (w j')) := fun h => k2 (F.arc.1 h)
      have hx' : 0 < E.idx (refl s (w j')) := by rw [F.idx]; exact hx
      have hsd' : side (refl s (w i)) = side (refl s (w j')) := (sidez F _ _).2 k3.symm
      have hpl := H.place k1 hx'
      simp only [F.idx] at hpl
      have htk : 0 < task2 E (side (refl s (w j'))) (R.idx (w j')) := by
        rcases (cm_iff F hab hA j').1 kc with h1 | ⟨h1, h2⟩
        · have := H.task2_pos k1 hji' k2' hx' hSE h1; simpa only [F.idx] using this
        · have := ThreeWaiting.task2_marked H k1 hji' k2' hx' h2 hSE h1; simpa only [F.idx] using this
      have hI : R.idx (w j') < E.I := by rw [I_num F.hn]; exact (idx_spec hx).1
      refine nk ⟨by rw [H.me]; exact F.arc.2 hA, R.idx (w j'), t', by rw [M_num F.hn]; exact k4, ?_, ?_, Or.inr ⟨hSE, col j',
        ?_, (plainz F _).2 kp, ?_, ?_⟩⟩
      · rw [H.me, F.code, mv_num F.hn]; exact k5
      · rw [H.me, hsd']
        exact ⟨hx, hI, hpl.1, fun _ => by rw [H.me, ← hsd']; exact (side_own (hsd' ▸ hpl.1)).symm, htk⟩
      · rw [H.me, hsd', ← hpl.2]; exact H.colAt_eq k1 hji' k2'
      · rw [F.sect, F.rk hab]; exact ks
      · intro o ho e
        obtain ⟨y, y1, y2, y3, rfl⟩ := H.mem_rest.1 ho
        have y3 : ¬ R.Arc (w y) := fun h => y3 (F.arc.2 h)
        simp only [H.me] at e
        have hsw : side (refl s (w i)) = 1 ∨ side (refl s (w i)) = -1 := hsd' ▸ hpl.1
        have ht : 1 ≤ t' ∧ t' < E.I := ⟨kp.1, by rw [I_num F.hn]; have := kp.2.1; omega⟩
        refine kf y y1 y3 ((sidez F _ _).1 ?_) ?_
        · rw [e]; exact side_grid hsw ht.2
        · show R.idx (w y) = t'
          rw [← F.idx, e]; exact idx_grid _ ht.1 ht.2
  · have hu' : ¬ AllS R (fun j => R.rank (col j)) B (shp R w) := fun h => by
      obtain ⟨o, h4, h5⟩ := h2; exact h5 ((alls_iff F hab hA).1 h o h4)
    have hns : ¬ Sole B (shp R w) i := fun hs => by
      refine hu' fun j hj hjA => by_contra fun h => ?_
      exact nocan h1 j hj hjA (fun h => absurd hs h) (Or.inl h)
    refine .none hA' ((sidez F _ _).1 (e1.trans (own hns))) (by rw [codez F] at e2; exact e2) (fun h => h3 ⟨(own hns).symm, ?_⟩)
      hu' fun j hj hjA hs => nocan h1 j hj hjA fun _ => hs
    rw [F.code]; exact h
  · have hal := (alls_iff F hab hA).2 h2
    refine .say hA' (fun h => nq h hal) (by rw [codez F] at e2; exact e2) hal
      (fun hns => (sidez F _ _).1 (e1.trans (own hns))) fun j hj hjA hs => by_contra fun h => ?_
    exact nocan h1 j hj hjA hs (Or.inr ⟨hal, h⟩)

omit hab K in
/-- A robot that goes to a grid point of its half. -/
theorem grid_go (hsr : side (refl s (w i)) = 1 ∨ side (refl s (w i)) = -1) {t : ℕ} (h1 : 1 ≤ t) (h2 : t < E.I)
    (h : refl s (w' i) = E.grid (side (refl s (w i))) t) : ¬ R.Arc (w' i) ∧ R.idx (w' i) = t ∧
      side (w' i) = side (w i) ∧ Target (refl s (w' i)) ∧ (t = R.idx (w i) → w' i = w i) := by
  refine ⟨fun h' => not_arc_grid h1 h2 (by rw [h, grid_snd, grid_snd]) ((arcz F _).2 h'), ?_, ?_, ?_, fun e => ?_⟩
  · rw [← idxz F, h]; exact idx_grid _ h1 h2
  · exact (sidez F _ _).1 (by rw [h]; exact side_grid hsr h2)
  · rw [h]; exact target_grid W.hm hsr h1 h2.le
  · obtain ⟨a', b', -, H⟩ := F.rd
    have hp := (H.place hi (by rw [F.idx, ← e]; exact h1)).2
    simp only [F.idx] at hp
    rw [← e, ← h] at hp
    exact InnerPoint.refl_inj F.hs hp.symm

/-- **What a leader does**, ends of one colour, on the grid. -/
theorem lead_does (hA : R.Arc (w i)) (hb : ∃ j ∈ B, j ≠ i) {g : Prop}
    (hv : w' i = w i ∨ ∃ u, act3 E g = .go u ∧ refl s (w' i) = u) :
    Lea R (fun j => R.rank (col j)) B (shp R w) (shp R w') (fun j => w' j ≠ w j) i ∧
      (w' i = w i ∨ Target (refl s (w' i))) := by
  have stayL : w' i = w i → Lea R (fun j => R.rank (col j)) B (shp R w) (shp R w') (fun j => w' j ≠ w j) i ∧
      (w' i = w i ∨ Target (refl s (w' i))) := fun e => by
    refine ⟨.stay (not_not.2 e) ?_ ?_ ?_, Or.inl e⟩ <;> simp only [shp, e]
    exact hA
  rcases hv with h | ⟨u, hu, e⟩
  · exact stayL h
  rw [F.act_lead W hA] at hu
  have hm := W.hm
  have hcd : E.code E.me = R.code (w i) := by rw [F.me, F.code]
  have G := geo_of W.onC W.inj W.grid
  obtain ⟨a', b', -, H⟩ := id F.rd
  have cmdc := fun nq (h : u = cmd2 E E.arcs.Nonempty) => lea_cmd (w' := w') F W hab K hi hA nq (e.trans h)
  unfold lead3 at hu
  split_ifs at hu with c1 c2 c3 c4 c5
  · exact cmdc (fun h => absurd (by rw [hcd]; exact h) c1.2.1) (Act.go.inj hu).symm
  · exact absurd (F.ends.2 hab) c2.2
  · exact absurd (F.ends.2 hab) c2.2
  rotate_left 2
  · exact cmdc (fun _ h => c4 ((F.othersOK W hab).2 fun j h1 _ h3 => h j h1 h3)) (Act.go.inj hu).symm
  all_goals
    have hal : AllS R (fun j => R.rank (col j)) B (shp R w) := fun j hj hjA =>
      (F.othersOK W hab).1 c4 j hj (fun e => hjA (e ▸ hA)) hjA
    have nomark : ¬ R.Quiet (R.code (w i)) → ∀ j ∈ B, ¬ R.Arc (w j) → R.Plain (R.idx (w j)) := fun nq j hj hjA =>
      by_contra fun hP => c1 ⟨F.ends.2 hab, by rw [hcd]; exact nq, c4, _,
        F.onW.2 ⟨j, hj, fun e => hjA (e ▸ hA), hjA, rfl⟩, by rw [F.idx, F.mark]; exact slot_mark (hal j hj hjA).1 hP⟩
  · -- two leaders
    obtain ⟨l, hl, hne, hlA⟩ := F.arcs_ne.1 c5
    have hex : ∃ o, o ∈ E.arcs := c5
    have he : hex.choose = (refl s (w l), col l) := by
      obtain ⟨x, x1, x2, x3, e⟩ := F.arcs.1 hex.choose_spec
      rw [e, (G.most i hi l hl hA hlA hne x x1 x3).resolve_left x2]
    have hsr : side (refl s (w i)) = 1 ∨ side (refl s (w i)) = -1 := by
      have h4 := W.grid.1 l hl i hi hne hlA hA
      rw [Codes.side_refl F.hs]
      rcases side_three (w i) with h5 | h5 | h5
      · rw [h5]; rcases F.hs with h | h <;> rw [h] <;> norm_num
      · rw [h5]; rcases F.hs with h | h <;> rw [h] <;> norm_num
      · rw [h5, mul_zero] at h4; norm_num at h4
    have hr := F.rank_le hl hne
    have hkm := k_le E
    have hkn := k_lt_n (E := E)
    have ms : ∀ j v, E.markSlot j v = R.markSlot j v := fun j v => by unfold View.markSlot; rw [F.hn]
    unfold leadTwo3 at hu
    rw [dite_eq_left hex, he, F.me] at hu
    simp only [F.code] at hu
    by_cases d : 2 ≤ R.code (w l) ∧ R.code (w l) ≤ 1 + E.k ∧ R.code (w i) = 1 + E.rank (col l)
    · rw [ite_eq_left d] at hu
      have hu := (Act.go.inj hu).symm
      unfold View.leaveTo at hu
      rw [F.me] at hu
      obtain ⟨f1, f2, -⟩ := slot_facts (E := E) (j := R.code (w l) - 1) (t := E.n + E.rank (col l))
        (by omega) (by omega) (by omega) (by omega)
      rw [← add_assoc] at f1 f2
      change 1 ≤ E.markSlot _ _ at f1
      change E.markSlot _ _ < _ at f2
      have dk : 2 ≤ R.code (w l) ∧ R.code (w l) ≤ 1 + R.k := ⟨d.1, by rw [← F.hk]; exact d.2.1⟩
      have dc : R.code (w i) = 1 + R.rank (col l) := by rw [← F.rk hab]; exact d.2.2
      by_cases d3 : ∃ o' ∈ E.onW, o'.1 = E.grid (side (refl s (w i))) (E.markSlot (R.code (w l) - 1) (E.rank (col l)))
      · rw [ite_eq_left d3] at hu
        obtain ⟨-, -, p3, p4, -⟩ := freez F W K (j := R.code (w l) - 1) (by omega) (by omega) (side (refl s (w i)))
        obtain ⟨g1, -, -, g4, -⟩ := grid_go F W hi hsr p3 p4 (e.trans hu)
        obtain ⟨o', ho', h6⟩ := d3
        obtain ⟨y, y1, -, y3, rfl⟩ := F.onW.1 ho'
        simp only at h6
        refine ⟨.two l hl hlA hne g1 hal dc dk (Or.inr ⟨y, y1, y3, (sidez F _ _).1 ?_, ?_⟩), Or.inr g4⟩
        · rw [h6]; exact side_grid hsr f2
        · show R.idx (w y) = _
          rw [← F.idx, h6, idx_grid _ f1 f2, ms, F.rk hab]; rfl
      · rw [ite_eq_right d3] at hu
        obtain ⟨g1, g2, -, g4, -⟩ := grid_go F W hi hsr f1 f2 (e.trans hu)
        rw [ms, F.rk hab] at g2
        exact ⟨.two l hl hlA hne g1 hal dc dk (Or.inl g2), Or.inr g4⟩
    · rw [ite_eq_right d] at hu
      have hu := e.trans (Act.go.inj hu).symm
      have hg : 1 + E.rank (col l) < E.G := Reads.small_lt_G (by omega)
      obtain ⟨k1, k2, k3, k4⟩ := Reads.codePt_spec (E := E) hm hsr hg
      rw [← hu] at k1 k2 k3 k4
      rw [codez F, F.rk hab] at k4
      by_cases hc : R.code (w i) = 1 + R.rank (col l)
      · refine stayL (InnerPoint.refl_inj F.hs (hu.trans ?_))
        have hc' : E.code (refl s (w i)) = 1 + E.rank (col l) := by rw [F.code, F.rk hab]; exact hc
        have := code_place (E := E) hm (H.onC i hi) (by rw [hc']; exact hg) (by rw [hc']; omega)
        rw [hc'] at this; exact this.symm
      · refine ⟨.tell l hl hlA hne ((arcz F _).1 k1) ((sidez F _ _).1 k3) k4 ?_ hal ?_, Or.inr k2⟩
        · show R.code (w' i) ≠ R.code (w i)
          rw [k4]; exact Ne.symm hc
        · by_cases h : R.Quiet (R.code (w i))
          · exact Or.inl h
          · exact Or.inr (nomark h)
  · -- one leader
    have hs : Sole B (shp R w) i := fun o ho hoA => by_contra fun h => c5 (F.arcs_ne.2 ⟨o, ho, h, hoA⟩)
    obtain ⟨j0, hj0, hj0i⟩ := hb
    have hW : E.onW.Nonempty := ⟨_, F.onW.2 ⟨j0, hj0, hj0i, fun h => hj0i (hs j0 hj0 h), rfl⟩⟩
    unfold leadOne3 at hu
    by_cases hq : R.Quiet (R.code (w i))
    · rw [ite_eq_left ⟨hW, by rw [hcd]; exact hq⟩] at hu
      by_cases d2 : ∃ v, Mark3 E v
      · rw [dite_eq_left d2] at hu
        have sp := Nat.find_spec d2
        generalize Nat.find d2 = v at hu sp
        obtain ⟨v0, o, ho, -, hv⟩ := sp
        obtain ⟨y, y1, -, y3, rfl⟩ := F.onW.1 ho
        have hmk := mark_bounds (E := E) (x := E.idx (refl s (w y))) (by simp only at hv; rw [hv]; exact v0)
        simp only at hv
        rw [hv] at hmk
        have hsr : side (refl s (w i)) = 1 ∨ side (refl s (w i)) = -1 :=
          InnerPoint.side_pm (code_spec (by rw [F.code]; exact hq.1)).1
        obtain ⟨p1, p2, p3, p4, -⟩ := freez F W K (j := v) v0 (hmk.trans (k_le E)) (side (refl s (w i)))
        rw [F.me] at hu
        obtain ⟨g1, g2, -, g4, -⟩ := grid_go F W hi hsr p3 p4 (e.trans (Act.go.inj hu).symm)
        rw [F.idx, F.mark] at hv
        refine ⟨.one g1 hs hq hal y y1 y3 (by show 0 < R.mark (R.idx (w y)); rw [hv]; exact v0) ?_, Or.inr g4⟩
        show R.Plain (R.idx (w' i)) ∧ R.sect (R.idx (w' i)) = R.mark (R.idx (w y))
        rw [g2, hv]; exact ⟨p1, p2⟩
      · rw [dite_eq_right d2] at hu; cases hu
    · rw [ite_eq_right fun h => hq (by have := h.2; rw [hcd] at this; exact this)] at hu
      have hu := e.trans (Act.go.inj hu).symm
      obtain ⟨k1, k2, -, k4⟩ := Reads.codePt_spec (E := E) hm (InnerPoint.ownSide_pm E.me)
        (Reads.small_lt_G (g := 1) (by omega))
      rw [← hu] at k1 k2 k4
      rw [codez F] at k4
      exact ⟨.say ((arcz F _).1 k1) hq k4 hal (fun h => absurd hs h) fun j hj hjA _ => nomark hq j hj hjA, Or.inr k2⟩

omit K in
/-- **What a robot does that sees a leader**, ends of one colour, on the grid. -/
theorem fol_does (hA : ¬ R.Arc (w i)) (hL : ∃ l ∈ B, R.Arc (w l)) {g : Prop}
    (hv : w' i = w i ∨ ∃ u, act3 E g = .go u ∧ refl s (w' i) = u) :
    ¬ R.Arc (w' i) ∧ side (w' i) = side (w i) ∧
      Fol R (fun j => R.rank (col j)) B (shp R w) (shp R w') (fun j => w' j ≠ w j) i ∧
      (w' i = w i ∨ Target (refl s (w' i))) := by
  have stayF : w' i = w i → ¬ R.Arc (w' i) ∧ side (w' i) = side (w i) ∧
      Fol R (fun j => R.rank (col j)) B (shp R w) (shp R w') (fun j => w' j ≠ w j) i ∧
      (w' i = w i ∨ Target (refl s (w' i))) := fun e =>
    ⟨by rw [e]; exact hA, by rw [e], .stay (not_not.2 e) (by simp only [shp, e]), Or.inl e⟩
  rcases hv with h | ⟨u, hu, e⟩
  · exact stayF h
  have hne : E.arcs.Nonempty := F.arcs_ne.2 (by
    obtain ⟨l, h1, h2⟩ := hL; exact ⟨l, h1, fun h => hA (h ▸ h2), h2⟩)
  rw [act3_grid W.hm (F.hk ▸ W.two) (F.gridOK W), ite_eq_right (by rw [F.me]; exact fun h => hA (F.arc.1 h)),
    ite_eq_left hne] at hu
  have hsr : side (refl s (w i)) = 1 ∨ side (refl s (w i)) = -1 := by
    rw [Codes.side_refl F.hs]
    rcases W.side_pm hi hA with h5 | h5 <;> rw [h5] <;> rcases F.hs with h | h <;> rw [h] <;> norm_num
  unfold follow3 at hu
  by_cases h1 : ∃ t, E.Told2 t
  · rw [dite_eq_left h1] at hu
    have sp := Nat.find_spec h1
    generalize Nat.find h1 = t at hu sp
    obtain ⟨-, ht, ⟨o, ho, o1, o2⟩, hor⟩ := sp
    obtain ⟨-, t1, t2, t3⟩ := hor.resolve_right fun h => h.1 (F.ends.2 hab)
    rw [ite_eq_right (not_lt.2 t2.le), F.me] at hu
    obtain ⟨l, hl, -, hlA, rfl⟩ := F.arcs.1 ho
    obtain ⟨g1, g2, g3, g4, g5⟩ := grid_go F W hi hsr t1 t2 (e.trans (Act.go.inj hu).symm)
    by_cases ht' : t = R.idx (w i)
    · exact stayF (g5 ht')
    rw [F.me] at o1 t3
    simp only [F.me, F.code, F.idx, mv_num F.hn] at o2
    refine ⟨g1, g3, .told l hl hlA t ⟨hi, hA, ((sidez F _ _).1 o1).symm, by rw [← M_num F.hn]; exact ht, o2⟩ g2 ?_, Or.inr g4⟩
    intro y hy hyA hys hyx
    change side (w y) = side (w i) at hys
    change R.idx (w y) = t at hyx
    by_cases hyi : y = i
    · rw [hyi] at hyx; exact ht' hyx.symm
    · obtain ⟨r1, r2⟩ := rest_place F W hy hyi hyA
      rw [hyx, (sidez F _ _).2 hys] at r2
      exact t3 _ (Finset.mem_filter.1 r1).1 r2
  rw [dite_eq_right h1] at hu
  by_cases h2 : Legit3 E g ∧ E.arcs.card = 1 ∧ ∀ o ∈ E.onW, E.me.2 ≤ o.1.2
  swap
  · rw [ite_eq_right h2] at hu; cases hu
  rw [ite_eq_left h2] at hu
  have h3 : ∃ v, ∃ o ∈ E.arcs, E.rank o.2 = v := by obtain ⟨o, ho⟩ := hne; exact ⟨_, o, ho, rfl⟩
  rw [dite_eq_left h3] at hu
  have sp := Nat.find_spec h3
  generalize Nat.find h3 = v at hu sp
  obtain ⟨o, ho, rfl⟩ := sp
  obtain ⟨l, hl, hli, hlA, rfl⟩ := F.arcs.1 ho
  split_ifs at hu with c
  rw [F.me] at hu
  have hx := (W.grid.2 i hi).resolve_left hA
  have hr := F.rank_le hl hli
  have hkn := k_lt_n (E := E)
  obtain ⟨b1, b2⟩ := sect_bounds (E := E) (i := E.idx (refl s (w i))) (by rw [F.idx, I_num F.hn]; exact (idx_spec hx).1)
  obtain ⟨f1, f2, -⟩ := slot_facts (E := E) (t := E.n + E.rank (col l)) b1 b2 (by omega) (by omega)
  rw [← add_assoc] at f1 f2
  change 1 ≤ E.markSlot _ _ at f1
  change E.markSlot _ _ < _ at f2
  obtain ⟨g1, g2, g3, g4, -⟩ := grid_go F W hi hsr f1 f2 (e.trans (Act.go.inj hu).symm)
  have ms : E.markSlot (E.sect (E.idx (refl s (w i)))) (E.rank (col l)) =
      R.markSlot (R.sect (R.idx (w i))) (R.rank (col l)) := by
    unfold View.markSlot; rw [F.hn, F.idx, F.sect, F.rk hab]
  have hL4 := h2.1.2.2.2
  rw [ite_eq_left (Or.inr hne)] at hL4
  have hq := hL4.2.2.1 _ ho
  simp only [F.code] at hq
  refine ⟨g1, g3, .mark l hl hlA (fun y hy hyA => ?_) hq (g2.trans ms) ?_, Or.inr g4⟩
  · have hyi : y ≠ i := fun e => hA (e ▸ hyA)
    have := Finset.card_le_one.1 h2.2.1.le _ (F.arcs.2 ⟨y, hy, hyi, hyA, rfl⟩) _ ho
    exact W.inj y hy l hl (InnerPoint.refl_inj F.hs (congrArg Prod.fst this))
  · show R.idx (w' i) ≠ R.idx (w i)
    rw [g2]
    intro h
    refine c (Or.inl ?_)
    simp only [F.me]
    rw [h, F.idx]

omit hab K hi in
/-- With a leader about, the protocol names a place or stays. -/
theorem act_go (hA : R.Arc (w i) ∨ ∃ l ∈ B, l ≠ i ∧ R.Arc (w l)) (g : Prop) :
    act3 E g = .stay ∨ ∃ u, act3 E g = .go u := by
  by_cases h : R.Arc (w i)
  · rw [F.act_lead W h]
    unfold lead3 leadTwo3 leadOne3
    split_ifs <;> first | exact Or.inl rfl | exact Or.inr ⟨_, rfl⟩
  · rw [act3_grid W.hm (F.hk ▸ W.two) (F.gridOK W), ite_eq_right (by rw [F.me]; exact fun h' => h (F.arc.1 h')),
      ite_eq_left (F.arcs_ne.2 (hA.resolve_left h))]
    unfold follow3
    split_ifs <;> first | exact Or.inl rfl | exact Or.inr ⟨_, rfl⟩

end Robot

end Act

/-! ## One round in the plane -/

section Plane

open Classical

variable {n m : ℕ} {p q : Config n} {col : Fin n → Fin m} {a b i : Fin n} {σ : Set (Fin n)} {s : Fin n → ℝ} {R : View m}

theorem target_neg {u : ℝ × ℝ} (h : Target u) : Low u := by
  refine ⟨h.onC, ?_⟩
  obtain ⟨e, -, r, h1, h2, rfl⟩ := h
  have := Real.sin_pos_of_pos_of_lt_pi h1 (by linarith [Real.pi_pos])
  simpa [polar] using this

/-- **Where a robot between the ends goes**, on a full semicircle, in the places of the chart. -/
theorem mid_go (H : Ring p a b) (hp : Function.Injective p) (ha : i ≠ a) (hb : i ≠ b) {t : ℝ} (ht : t = 1 ∨ t = -1) :
    ∃ g : Prop, (act3 (rv (pl m p a b) col t i) g = .stay → Revised.destOf revisedThree col t p i = p i) ∧
      ∀ u, act3 (rv (pl m p a b) col t i) g = .go u → Low u →
        refl t (cp (numV n m) (p a) (p b) (Revised.destOf revisedThree col t p i)) = u := by
  have hm : 0 < m := (col a).pos
  obtain ⟨a', b', hf, H', hun, hch⟩ := frame (col := col) hm H.diam hp ht
  have hq : Function.Injective fun j => Program.flip t (p j) := (Distinct.flip_injective ht).comp hp
  have hC' : ∀ j, OnC (unitOf (fun j => Program.flip t (p j)) a' b' j) := fun j => by
    rw [hun]; exact (ThreeWaiting.onC_frame ht _).2 (H.onC j)
  have hab : i ≠ a' ∧ i ≠ b' := by
    rcases hf with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩
    · exact ⟨ha, hb⟩
    · exact ⟨hb, ha⟩
  have key := rule3_circle (col := col) H' hC' hab.1 hab.2
  rw [hch i] at key
  have e : Revised.destOf revisedThree col t p i = Program.flip t
      (rule3 (Program.flip t (p i)) (allOthers (fun j => Program.flip t (p j)) col i)) := dest3_eq H.circle hp t i
  refine ⟨Apart3 (Revised.viewIn (fun j => Program.flip t (p j)) a' b' col i), fun h => ?_, fun u h hu => ?_⟩
  rotate_left
  · rw [e, key, h]
    have h1 : (Revised.viewIn (fun j => Program.flip t (p j)) a' b' col i).n = (numV n m).n := by
      rw [ThreeWaiting.vin_n H' hq i, numV_n i.pos hm]
    have h2 : perform3 (Revised.viewIn (fun j => Program.flip t (p j)) a' b' col i) (Program.flip t (p a'))
        (Program.flip t (p b')) (Program.flip t (p i))
        ((allOthers (fun j => Program.flip t (p j)) col i).image Prod.fst) (.go u) =
        !₂[midX (Program.flip t (p a')) (Program.flip t (p b')) +
            radius (Program.flip t (p a')) (Program.flip t (p b')) * (bend (warp (numV n m)) u).1,
          Program.flip t (p a') 1 +
            radius (Program.flip t (p a')) (Program.flip t (p b')) * (bend (warp (numV n m)) u).2] := by
      rw [← ThreeGrid.warp_num h1]; rfl
    rw [h2]
    have h3 : cp (numV n m) (Program.flip t (p a')) (Program.flip t (p b'))
        !₂[midX (Program.flip t (p a')) (Program.flip t (p b')) +
            radius (Program.flip t (p a')) (Program.flip t (p b')) * (bend (warp (numV n m)) u).1,
          Program.flip t (p a') 1 +
            radius (Program.flip t (p a')) (Program.flip t (p b')) * (bend (warp (numV n m)) u).2] = u := by
      unfold cp; rw [unit_put H'.radius_pos.ne']; exact (low_warp hm hu).2
    refine Eq.trans ?_ h3
    generalize (!₂[midX (Program.flip t (p a')) (Program.flip t (p b')) +
            radius (Program.flip t (p a')) (Program.flip t (p b')) * (bend (warp (numV n m)) u).1,
          Program.flip t (p a') 1 +
            radius (Program.flip t (p a')) (Program.flip t (p b')) * (bend (warp (numV n m)) u).2] : P) = y
    rcases hf with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · simp only [Distinct.flip_id, InnerPoint.refl_one]
    · have := cp_flip (numV n m) (a := p a') (b := p b') H.diam.level.symm (Program.flip (-1) y)
      rw [← this, flip_flip (Or.inr rfl)]
  · rw [e, key, h]; exact flip_flip ht _

/-- The numbers of the grid and of the colours, for one run. -/
structure Nums (R : View m) (col : Fin n → Fin m) (a b : Fin n) : Prop where
  tw : Twice col
  two : TwoColours col
  ends : col a = col b
  hn : R.n = n
  hk : R.k = (Finset.univ.image col).card
  hr : ∀ c, R.rank c = Codes.number col (col a) c

variable (M : Nums R col a b)
include M

theorem Nums.fit : Fit R (fun j => R.rank (col j)) (body a b) where
  hm := (col a).pos
  hk := by
    have h1 : 2 * (Finset.univ.image col).card ≤ (Finset.univ : Finset (Fin n)).card :=
      Finset.mul_card_image_le_card _ _ fun c hc => by
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hc
        obtain ⟨j, h1, h2⟩ := M.tw i
        exact Finset.one_lt_card.2 ⟨i, by simp, j, by simp [h2], h1.symm⟩
    have h2 := two_card M.two
    rw [Finset.card_univ, Fintype.card_fin] at h1
    rw [M.hk, M.hn]; omega
  hN j _ := by simp only [M.hr, M.hk]; exact Codes.number_le (col a) j

theorem Nums.world (H : Ring p a b) (hp : Function.Injective p) : SemiWorld (pl m p a b) col a b :=
  ThreeSectors.semi_pl (col a).pos H.diam hp M.tw H.onC

theorem Nums.wd (H : Ring p a b) (hp : Function.Injective p) (hG : GridB R (pl m p a b) (body a b)) :
    Wd R (pl m p a b) col (body a b) a b where
  hm := (col a).pos
  onC j _ := (M.world H hp).onC j
  inj _ _ _ _ h := (M.world H hp).inj h
  grid := hG
  two := by rw [M.hk]; exact two_card M.two
  diff h := absurd M.ends h
  same _ l := by obtain ⟨j, h1, h2, -⟩ := other_mid M.tw M.two M.ends l; exact ⟨j, h1, h2⟩
  low _ := by
    obtain ⟨j, h1, -, h2⟩ := other_mid M.tw M.two M.ends a
    exact ⟨j, h1, by rw [M.hr, M.hk]; exact ThreeWaiting.number_low h2⟩

theorem Nums.fr (H : Ring p a b) (hp : Function.Injective p) {t : ℝ} (ht : t = 1 ∨ t = -1) (hi : i ∈ body a b) :
    Fr R (pl m p a b) col (body a b) a b (rv (pl m p a b) col t i) t i where
  hs := ht
  rd := by
    rcases ht with rfl | rfl
    · exact ⟨a, b, Or.inl ⟨rfl, rfl, rfl⟩, rv_reads (M.world H hp) (Or.inl ⟨rfl, rfl, rfl⟩) hi⟩
    · exact ⟨b, a, Or.inr ⟨rfl, rfl, rfl⟩, rv_reads (M.world H hp) (Or.inr ⟨rfl, rfl, rfl⟩) hi⟩
  hn := (rv_n (M.world H hp) ht i).trans M.hn.symm
  hk := (world_k (M.world H hp).toUnitWorld t i).trans M.hk.symm
  rk hab c := (Codes.rank_eq (M.world H hp).toUnitWorld hab ht (mem_body.1 hi).1 (mem_body.1 hi).2 c).trans (M.hr c).symm

omit M in
theorem slot_pos {x : ℕ} (h : R.Slot x) : 0 < x := by
  rcases h with h | h
  · exact h.1
  · unfold View.mark at h; split_ifs at h with h1
    · exact h1.1
    · exact absurd h (lt_irrefl _)

/-- **One round from a state with a leader and true codes**: the ends stay, and either the goal of Lemma 5 is reached, or
all codes are true again, and the potential has dropped if anybody has moved. -/
theorem grid_step (H : Ring p a b) (hp : Function.Injective p) (hqi : Function.Injective q)
    (hG : GridB R (pl m p a b) (body a b))
    (T : Tru R (fun j => R.rank (col j)) (body a b) (shp R (pl m p a b)))
    (hs : ∀ i, s i = 1 ∨ s i = -1) (hq : q = revStep3 n m col σ s p) :
    Ring q a b ∧ (Last3 col q ∨ (GridB R (pl m q a b) (body a b) ∧
      Tru R (fun j => R.rank (col j)) (body a b) (shp R (pl m q a b)) ∧
      Phi R (fun j => R.rank (col j)) (body a b) (shp R (pl m q a b)) ≤
        Phi R (fun j => R.rank (col j)) (body a b) (shp R (pl m p a b)) ∧
      (q ≠ p → Phi R (fun j => R.rank (col j)) (body a b) (shp R (pl m q a b)) <
        Phi R (fun j => R.rank (col j)) (body a b) (shp R (pl m p a b))))) := by
  have hm : 0 < m := (col a).pos
  have W := M.wd H hp hG
  have K := M.fit
  have hRn : (numV n m).n = R.n := (numV_n a.pos hm).trans M.hn.symm
  have hN : TwoGrid.NoH (numV n m) (unitOf (ThreeGrid.hat m p a b) a b) a b := fun j ha hb e he h => by
    rw [unit_hat H.diam] at h
    have h2 : (heirPt (numV n m) e).2 = (heirPt (numV n m) 1).2 := by rw [heir_snd, heir_snd]
    have h3 : (pl m p a b j).2 = (heirPt (numV n m) 1).2 := (congrArg Prod.snd h).trans h2
    rcases hG.2 j (mem_body.2 ⟨ha, hb⟩) with h4 | h4
    · rw [← arc_num hRn] at h4; exact not_arc_heir hm h3 h4
    · rw [← idx_num hRn, heir_idx hm h3] at h4; exact lt_irrefl _ h4
  obtain ⟨hqa, hqb⟩ := ThreeGrid.ends_stay M.tw M.two hs hp H hN hq
  have eq : ∀ j, pl m q a b j = cp (numV n m) (p a) (p b) (q j) := fun j => by unfold pl; rw [hqa, hqb]
  have hb : ∀ i : Fin n, ∃ j ∈ body a b, j ≠ i := fun i => by
    obtain ⟨j, h1, h2, -⟩ := other_mid M.tw M.two M.ends i; exact ⟨j, h1, h2⟩
  have hin : ∀ i, i ∈ σ → q i = Revised.destOf revisedThree col (s i) p i := fun i hi => by
    rw [hq]; exact ite_eq_left hi
  have hout : ∀ i, i ∉ σ → q i = p i := fun i hi => by rw [hq]; exact ite_eq_right hi
  have low0 : ∀ i ∈ body a b, Low (pl m p a b i) := fun i hi =>
    ⟨(M.world H hp).onC i, (M.world H hp).below i (mem_body.1 hi).1 (mem_body.1 hi).2⟩
  have lowr : ∀ {t : ℝ} {z : ℝ × ℝ}, (t = 1 ∨ t = -1) → (Low (refl t z) ↔ Low z) := fun ht => by
    unfold Low; rw [ThreeWaiting.onC_frame ht]; rfl
  -- what each robot between the ends does
  have act : ∀ i ∈ body a b, ∃ g : Prop, pl m q a b i = pl m p a b i ∨
      ∃ u, act3 (rv (pl m p a b) col (s i) i) g = .go u ∧ refl (s i) (pl m q a b i) = u := fun i hi => by
    obtain ⟨ia, ib⟩ := mem_body.1 hi
    have F := M.fr H hp (hs i) hi
    by_cases hA : i ∈ σ
    swap
    · exact ⟨True, Or.inl (by rw [eq, hout i hA]; rfl)⟩
    obtain ⟨g, g1, g2⟩ := mid_go (m := m) (col := col) H hp ia ib (hs i)
    rw [← hin i hA] at g1 g2
    refine ⟨g, ?_⟩
    have hld : R.Arc (pl m p a b i) ∨ ∃ l ∈ body a b, l ≠ i ∧ R.Arc (pl m p a b l) := by
      obtain ⟨l, h1, h2⟩ := T.ex
      by_cases e : l = i
      · rw [← e]; exact Or.inl h2
      · exact Or.inr ⟨l, h1, e, h2⟩
    rcases act_go F W hld g with h | ⟨u, h⟩
    · exact Or.inl (by rw [eq, g1 h]; rfl)
    · refine Or.inr ⟨u, h, ?_⟩
      rw [eq]
      refine g2 u h ?_
      have e : refl (s i) ((fun _ : Fin n => refl (s i) u) i) = u := InnerPoint.refl_refl (hs i) u
      have : (fun _ : Fin n => refl (s i) u) i = pl m p a b i ∨ Target (refl (s i) ((fun _ : Fin n => refl (s i) u) i)) := by
        by_cases hAi : R.Arc (pl m p a b i)
        · exact (lead_does (w' := fun _ => refl (s i) u) F W M.ends K hi hAi (hb i) (Or.inr ⟨u, h, e⟩)).2
        · exact (fol_does (w' := fun _ => refl (s i) u) F W M.ends hi hAi T.ex (Or.inr ⟨u, h, e⟩)).2.2.2
      rw [e] at this
      rcases this with h' | h'
      · exact (lowr (hs i)).1 (by show Low (refl (s i) u); have := low0 i hi; rwa [← h'] at this)
      · exact target_neg h'
  let ch : Fin n → Prop := fun j => pl m q a b j ≠ pl m p a b j
  have D : Rnd R (fun j => R.rank (col j)) (body a b) (shp R (pl m p a b)) (shp R (pl m q a b)) ch := by
    constructor
    · intro i hi hA
      obtain ⟨g, h⟩ := act i hi
      obtain ⟨h1, h2, h3, -⟩ := fol_does (M.fr H hp (hs i) hi) W M.ends hi hA T.ex h
      exact ⟨h1, h2, h3⟩
    · intro i hi hA
      obtain ⟨g, h⟩ := act i hi
      exact (lead_does (M.fr H hp (hs i) hi) W M.ends K hi hA (hb i) h).1
  have hlow : ∀ i ∈ body a b, Low (pl m q a b i) := fun i hi => by
    obtain ⟨g, h⟩ := act i hi
    have : pl m q a b i = pl m p a b i ∨ Target (refl (s i) (pl m q a b i)) := by
      by_cases hAi : R.Arc (pl m p a b i)
      · exact (lead_does (M.fr H hp (hs i) hi) W M.ends K hi hAi (hb i) h).2
      · exact (fol_does (M.fr H hp (hs i) hi) W M.ends hi hAi T.ex h).2.2.2
    rcases this with h' | h'
    · rw [h']; exact low0 i hi
    · exact (lowr (hs i)).1 (target_neg h')
  have H' : Ring q a b := ring_next H hqa hqb fun j ha hb =>
    low_of_cp (D := numV n m) hm H.diam.left H.diam.radius_pos.ne' (by rw [← eq]; exact hlow j (mem_body.2 ⟨ha, hb⟩))
  refine ⟨H', ?_⟩
  have G := geo_of W.onC W.inj W.grid
  have hx : ∀ j ∈ body a b, ¬ R.Arc (pl m q a b j) → 0 < R.idx (pl m q a b j) := fun j hj hjA => by
    by_cases hA : R.Arc (pl m p a b j)
    · exact slot_pos (leave_srt K T D hj hA hjA).2.1
    · rcases (D.fol j hj hA).2.2 with ⟨-, h⟩ | ⟨l, hl, hlA, t, h1, h2, -⟩ | ⟨l, hl, hlA, -, hql, -⟩
      · exact lt_of_lt_of_eq ((hG.2 j hj).resolve_left hA) h.symm
      · exact (told_good T hl hlA h1 h2).1.1
      · exact slot_pos (srt_next K T D (T.quiet l hl hlA hql).1 hj hA).1
  have W' := M.world H' hqi
  have hG' : GridB R (pl m q a b) (body a b) := by
    refine ⟨fun l hl o ho hne h1 h2 => ?_, fun j hj => or_iff_not_imp_left.2 (hx j hj)⟩
    have o1 := ld_old D hl h1
    have o2 := ld_old D ho h2
    have sd : ∀ y ∈ body a b, R.Arc (pl m p a b y) → R.Arc (pl m q a b y) →
        ¬ Sole (body a b) (shp R (pl m p a b)) y → side (pl m q a b y) = side (pl m p a b y) := by
      intro y hy hyA hyA' hns
      cases D.lead y hy hyA with
      | stay _ _ h2 => exact h2
      | cmd _ _ _ _ _ _ _ _ _ _ _ _ _ h2 => exact h2 hns
      | none _ h2 => exact h2
      | say _ _ _ _ h2 => exact h2 hns
      | tell _ _ _ _ _ h2 => exact h2
      | two _ _ _ _ h1 => exact absurd hyA' h1
      | one h1 => exact absurd hyA' h1
    rw [sd l hl o1 h1 fun h => hne (h o ho o2).symm, sd o ho o2 h2 fun h => hne (h l hl o1)]
    exact hG.1 l hl o ho hne o1 o2
  rcases round_true K G T D with ⟨f1, f2, j, f3, f4⟩ | T'
  · left
    refine Phase.last (R := R) (a := a) (b := b) ⟨hm, M.tw, M.two, M.ends, M.hn, M.hk⟩
      ⟨H'.diam, hqi, fun x _ h => absurd (H'.onC x) h, fun y hy => Or.inl ?_, Or.inr ⟨j, f3, f4⟩⟩
    have h1 := f2 y hy (f1 y hy)
    exact ⟨W'.onC y, f1 y hy, hx y hy (f1 y hy), h1.1, h1.2.trans (M.hr _)⟩
  · right
    obtain ⟨k1, k2⟩ := round_pot K G T D T'
    refine ⟨hG', T', k1, fun hne => k2 ?_⟩
    by_contra h
    push Not at h
    refine hne (funext fun j => ?_)
    by_cases ha : j = a
    · rw [ha, hqa]
    by_cases hb : j = b
    · rw [hb, hqb]
    have h1 : pl m q a b j = pl m p a b j := not_not.1 (h j (mem_body.2 ⟨ha, hb⟩))
    rw [eq] at h1
    exact cp_inj hm H.diam.left h1

end Plane

/-! ## The first part of Lemma 5, from true codes -/

section Ends

open Classical

/-- **A leader, and all shown codes are true**: `FourStates.Led5` without its first alternative. -/
def TrueLed : Stage := fun n m col p => Grid5 n m col p ∧ ∃ a b, Diam p a b ∧ (∃ i, i ≠ a ∧ i ≠ b ∧ IsLead col p i) ∧
  ∀ i, i ≠ a → i ≠ b → IsLead col p i → Honest5 col p i

theorem TrueLed.led {n m : ℕ} {col : Fin n → Fin m} {p : Config n} (h : TrueLed n m col p) : Led5 n m col p := by
  obtain ⟨h1, a, b, h2, h3, h4⟩ := h; exact ⟨h1, a, b, h2, h3, Or.inr h4⟩

/-- `TrueLed` in the words of this file. -/
theorem TrueLed.start {n m : ℕ} {col : Fin n → Fin m} {p : Config n} (htw : Twice col) (hp : Function.Injective p)
    (h : TrueLed n m col p) : ∃ (a b : Fin n) (R : View m), Nums R col a b ∧ Ring p a b ∧
      GridB R (pl m p a b) (body a b) ∧ Tru R (fun j => R.rank (col j)) (body a b) (shp R (pl m p a b)) := by
  obtain ⟨⟨h2, hG, hSE⟩, a, b, H, ⟨l, la, lb, hl⟩, hon⟩ := h
  have hm : 0 < m := (col a).pos
  have hab := (sameExt_iff H).1 hSE.1
  obtain ⟨a1, b1, H1, hC, hG⟩ := hG
  obtain ⟨rfl, rfl⟩ := ThreeSectors.diam_unique H H1
  have Rg : Ring p a1 b1 := ⟨H, hC⟩
  have W := ThreeSectors.semi_pl hm H hp htw hC
  have h1 : (1 : ℝ) = 1 ∨ (1 : ℝ) = -1 := Or.inl rfl
  have hlB : l ∈ body a1 b1 := mem_body.2 ⟨la, lb⟩
  have M : Nums (rv (pl m p a1 b1) col 1 l) col a1 b1 := ⟨htw, h2, hab, rv_n W h1 l, world_k W.toUnitWorld 1 l,
    Codes.rank_eq W.toUnitWorld hab h1 la lb⟩
  have ec : ∀ i ∈ body a1 b1, chartOf col p i = rv (pl m p a1 b1) col 1 i := fun i hi => by
    unfold chartOf
    rw [StageInside.viewOf_all H (fun _ _ hij => Rg.circle.sees hp hij) (mem_body.1 hi).1 (mem_body.1 hi).2]
    exact ThreeSectors.chart_rv hm H hp i
  generalize hR : rv (pl m p a1 b1) col 1 l = R at M
  have hGB : GridB R (pl m p a1 b1) (body a1 b1) := by
    have F := M.fr Rg hp h1 hlB
    have h3 := hG l la lb
    rw [ec l hlB] at h3
    obtain ⟨a', b', -, Q⟩ := id F.rd
    exact F.gridB.1 (Q.gridOK.1 h3)
  have Wd := M.wd Rg hp hGB
  refine ⟨a1, b1, R, M, Rg, hGB, ⟨l, hlB, ?_⟩, fun i hi hA j t ⟨hj, hjA, hjs, ht, hc⟩ => ?_, fun i hi hA hq => ?_⟩
  · unfold IsLead at hl
    have F := M.fr Rg hp h1 hlB
    rw [ec l hlB, F.me] at hl; exact F.arc.1 hl
  all_goals
    obtain ⟨ia, ib⟩ := mem_body.1 hi
    have F := M.fr Rg hp h1 hi
    have h3 := hon i ia ib (by unfold IsLead; rw [ec i hi, F.me]; exact F.arc.2 hA)
    unfold Honest5 at h3
    rw [ec i hi] at h3
  · have hji : j ≠ i := fun e => hjA (e ▸ hA)
    have h4 := h3.1 (R.idx (pl m p a1 b1 j)) t (by rw [M_num F.hn]; exact ht)
      (by rw [F.me, F.code, mv_num F.hn]; exact hc) _ (F.onW.2 ⟨j, hj, hji, hjA, rfl⟩)
      (by rw [F.me]; exact (F.side_eq j i).2 hjs) F.idx
    exact ⟨(plainz F _).1 h4.1, by rw [← F.sect, ← F.rk hab]; exact h4.2⟩
  · obtain ⟨q1, q2, q3⟩ := h3.2 (by rw [F.me, F.code]; exact hq)
    refine ⟨fun j hj hjA => (F.othersOK Wd hab).1 q1 j hj (fun e => hjA (e ▸ hA)) hjA, fun hs j hj hjA => ?_,
      fun o ho hoA hoi => ?_⟩
    · have hji : j ≠ i := fun e => hjA (e ▸ hA)
      have he : (rv (pl m p a1 b1) col 1 i).arcs = ∅ := Finset.not_nonempty_iff_eq_empty.1 fun h => by
        obtain ⟨o, o1, o2, o3⟩ := F.arcs_ne.1 h; exact o2 (hs o o1 o3)
      have := q2 _ (F.onW.2 ⟨j, hj, hji, hjA, rfl⟩) (Or.inl he)
      simp only [F.idx, F.mark, F.rk hab] at this
      exact this.imp_right fun h => h.2
    · constructor
      · have := q3 _ (F.arcs.2 ⟨o, ho, hoi, hoA, rfl⟩)
        simp only [F.me, F.code, F.rk hab] at this; exact this
      · intro j hj hjA hjs
        have hji : j ≠ i := fun e => hjA (e ▸ hA)
        have := q2 _ (F.onW.2 ⟨j, hj, hji, hjA, rfl⟩) (Or.inr (by rw [F.me]; exact (F.side_eq j i).2 hjs))
        simp only [F.idx, F.mark] at this
        exact this.resolve_right fun h => (Finset.nonempty_iff_ne_empty.1 (F.arcs_ne.2 ⟨o, ho, hoi, hoA⟩)) h.1

/-- **First part of Lemma 5 (p. 21) from true codes**: within `12 n` epochs the goal of `Lemma5R` is reached, for every step
rule that is the third revision on a full semicircle. -/
theorem trueLed_ends {St : StepRule} (hS : OnCircle3 St) : LeadsTo St 12 TrueLed (Goal5 St) := by
  intro n m col σ p hr t T hA hT
  obtain ⟨a, b, R, M, H0, hG0, T0⟩ := hA.start hr.twice (hr.inj t)
  let Φ : ℕ → ℕ := fun r => Phi R (fun j => R.rank (col j)) (body a b) (shp R (pl m (p r) a b))
  let I : ℕ → Prop := fun r => Ring (p r) a b ∧ GridB R (pl m (p r) a b) (body a b) ∧
    Tru R (fun j => R.rank (col j)) (body a b) (shp R (pl m (p r) a b))
  have one : ∀ r, I r → ¬ Goal5 St n m col (p (r + 1)) →
      I (r + 1) ∧ Φ (r + 1) ≤ Φ r ∧ (p (r + 1) ≠ p r → Φ (r + 1) < Φ r) := fun r ⟨h1, h2, h3⟩ hB => by
    obtain ⟨s, hs, e⟩ := hS.step hr h1
    obtain ⟨k1, k2 | ⟨k2, k3, k4⟩⟩ := grid_step M h1 (hr.inj r) (hr.inj (r + 1)) h2 h3 hs e
    · exact absurd (Or.inr ⟨M.two, k2⟩) hB
    · exact ⟨⟨k1, k2, k3⟩, k4⟩
  have epoch : ∀ s u, I s → RoundEpoch σ s u → (∀ r, s ≤ r → r ≤ u → ¬ Goal5 St n m col (p r)) → I u ∧ Φ u < Φ s := by
    intro s u hs hu hB
    have inv : ∀ r, s ≤ r → r ≤ u → I r := fun r h => by
      induction r, h using Nat.le_induction with
      | base => exact fun _ => hs
      | succ r h ih => exact fun h' => (one r (ih (by omega)) (hB _ (by omega) h')).1
    have mono : ∀ r v, s ≤ r → r ≤ v → v ≤ u → Φ v ≤ Φ r := fun r v h h' => by
      induction v, h' using Nat.le_induction with
      | base => exact fun _ => le_rfl
      | succ v h1 ih => exact fun h2 => (one v (inv v (by omega) (by omega)) (hB _ (by omega) h2)).2.1.trans (ih (by omega))
    refine ⟨inv u hu.1 le_rfl, ?_⟩
    obtain ⟨i, hi⟩ := waiting_revStep3 n m col (p s) hr.twice (hr.inj s) fun h => hB s le_rfl hu.1
      (Or.inl ⟨h.1, fun τ f hf => by rw [hS n m col τ f (p s) (hr.inj s) hs.1.circle hf]; exact h.2 τ f hf⟩)
    obtain ⟨r, hsr, hru, hir⟩ := hu.2 i
    have ex : ∃ v, s ≤ v ∧ v < u ∧ p (v + 1) ≠ p v := by
      by_contra h
      push Not at h
      have e : ∀ v, s ≤ v → v ≤ u → p v = p s := fun v hv => by
        induction v, hv using Nat.le_induction with
        | base => exact fun _ => rfl
        | succ v h1 ih => exact fun h2 => (h v h1 (by omega)).trans (ih (by omega))
      obtain ⟨f, hf, e1⟩ := hS.step hr (inv r hsr hru.le).1
      refine hi (σ r) f hf hir ?_
      have e2 := e r hsr hru.le
      rw [e2] at e1
      rw [← e1, e (r + 1) (by omega) hru]
    obtain ⟨v, v1, v2, v3⟩ := ex
    exact (mono (v + 1) u (by omega) v2 le_rfl).trans_lt
      (((one v (inv v v1 v2.le) (hB _ (by omega) v2)).2.2 v3).trans_le (mono s v le_rfl v1 v2.le))
  have key : ∀ k s, I s → Φ s < k → EpochsBetween σ k s T → ∃ u, s ≤ u ∧ u ≤ T ∧ Goal5 St n m col (p u) := by
    intro k
    induction k with
    | zero => intro s _ h; omega
    | succ k ih =>
      rintro s hs hk ⟨v, hv, hrest⟩
      by_cases hB : ∃ r, s ≤ r ∧ r ≤ v ∧ Goal5 St n m col (p r)
      · obtain ⟨r, h1, h2, h3⟩ := hB
        exact ⟨r, h1, h2.trans hrest.le, h3⟩
      · push Not at hB
        obtain ⟨h1, h2⟩ := epoch s v hs hv hB
        obtain ⟨u, u1, u2, u3⟩ := ih v h1 (by omega) hrest
        exact ⟨u, hv.1.trans u1, u2, u3⟩
  refine key _ t ⟨H0, hG0, T0⟩ (phi_lt ?_) hT
  have h1 : (body a b).card + 2 ≤ (Finset.univ : Finset (Fin n)).card := by
    have h2 : insert a (insert b (body a b)) ⊆ Finset.univ := Finset.subset_univ _
    have h3 := Finset.card_le_card h2
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem] at h3
    · exact h3
    · exact fun h => (mem_body.1 h).2 rfl
    · rw [Finset.mem_insert]
      rintro (h | h)
      · exact H0.diam.ne h
      · exact (mem_body.1 h).1 rfl
  rwa [Finset.card_univ, Fintype.card_fin] at h1

/-- **The fifth revision**, for every choice. -/
theorem trueLed_step5 (χ : Choice) : LeadsTo (step5 χ) 12 TrueLed (Goal5 (step5 χ)) := trueLed_ends (onCircle_step5 χ)

/-! ### `Lemma5R` from two statements -/

/-- Second statement of `FourStates`, with true codes in the goal. -/
def StaleTrue (St : StepRule) (c : ℕ) : Prop :=
  LeadsTo St c Grid5 fun n m col p => Goal5 St n m col p ∨ TrueLed n m col p ∨ Unled5 n m col p

/-- Third statement of `FourStates`, with true codes in the goal. -/
def UnledTrue (St : StepRule) (c : ℕ) : Prop :=
  ∀ (n m : ℕ) (col : Fin n → Fin m) (σ : RoundSchedule (Fin n)) (p : ℕ → Config n), Run St col σ p → ∀ t,
    Unled5 n m col (p t) → ∃ u, t ≤ u ∧
      (((Goal5 St n m col (p u) ∨ TrueLed n m col (p u)) ∧
          ∀ T, EpochsBetween σ (c * (Psi5 col (p t) + 1)) t T → u ≤ T) ∨
        (Unled5 n m col (p u) ∧ Psi5 col (p u) < Psi5 col (p t) ∧
          ∀ T, EpochsBetween σ (c * (Psi5 col (p t) - Psi5 col (p u))) t T → u ≤ T))

/-- `FourStates.unled_ends` with true codes in the goal. -/
theorem unledTrue_ends {St : StepRule} {c : ℕ} (h : UnledTrue St c) {n m : ℕ} {col : Fin n → Fin m}
    {σ : RoundSchedule (Fin n)} {p : ℕ → Config n} (hr : Run St col σ p) :
    ∀ N t T, Psi5 col (p t) ≤ N → Unled5 n m col (p t) → EpochsBetween σ (c * (Psi5 col (p t) + 1)) t T →
      ∃ u, t ≤ u ∧ u ≤ T ∧ (Goal5 St n m col (p u) ∨ TrueLed n m col (p u)) := by
  intro N
  induction N with
  | zero =>
    intro t T hN hU hT
    obtain ⟨u, h1, ⟨h2, h3⟩ | ⟨-, h2, -⟩⟩ := h n m col σ p hr t hU
    · exact ⟨u, h1, h3 T hT, h2⟩
    · omega
  | succ N ih =>
    intro t T hN hU hT
    obtain ⟨u, h1, ⟨h2, h3⟩ | ⟨h2, h3, h4⟩⟩ := h n m col σ p hr t hU
    · exact ⟨u, h1, h3 T hT, h2⟩
    · have e : c * (Psi5 col (p t) + 1) = c * (Psi5 col (p t) - Psi5 col (p u)) + c * (Psi5 col (p u) + 1) := by
        rw [← Nat.mul_add]; congr 1; omega
      rw [e] at hT
      obtain ⟨v, v1, v2⟩ := Counting.epochsBetween_split hT
      obtain ⟨x, x1, x2, x3⟩ := ih u T (by omega) h2 (epochsBetween_start (h4 v v1) v2)
      exact ⟨x, h1.trans x1, x2, x3⟩

/-- **`Lemma5R` from the other two statements**, both with true codes in the goal; the first one is proved here. -/
theorem lemma5R_of_true {St : StepRule} (hS : OnCircle3 St) {c₂ c₃ : ℕ} (h2 : StaleTrue St c₂) (h3 : UnledTrue St c₃) :
    Lemma5R St (c₂ + 3 * c₃ + 12) := by
  intro n m col σ p hr t T hA hT
  rw [Nat.add_mul, Nat.add_mul] at hT
  obtain ⟨v, hv, hT1⟩ := Counting.epochsBetween_split hT
  obtain ⟨w, hw, hT2⟩ := Counting.epochsBetween_split hv
  have led : ∀ x, x ≤ v → t ≤ x → TrueLed n m col (p x) → ∃ u, t ≤ u ∧ u ≤ T ∧ Goal5 St n m col (p u) :=
    fun x x1 x2 hx => by
      obtain ⟨u, k1, k2, k3⟩ := trueLed_ends hS n m col σ p hr x T hx (epochsBetween_start x1 hT1)
      exact ⟨u, x2.trans k1, k2, k3⟩
  obtain ⟨u, u1, u2, u3⟩ := h2 n m col σ p hr t w hA hw
  have hwv := hT2.le
  have hvT := hT1.le
  rcases u3 with u3 | u3 | u3
  · exact ⟨u, u1, by omega, u3⟩
  · exact led u (by omega) u1 u3
  · obtain ⟨a, -⟩ := u3.2
    have hn : 0 < n := a.pos
    have hle : c₃ * (Psi5 col (p u) + 1) ≤ 3 * c₃ * n := by
      have := psi_le col (p u)
      calc c₃ * (Psi5 col (p u) + 1) ≤ c₃ * (3 * n) := Nat.mul_le_mul_left _ (by omega)
        _ = 3 * c₃ * n := by ring
    obtain ⟨x, x1, x2, x3 | x3⟩ := unledTrue_ends h3 hr _ u v le_rfl u3 ((epochsBetween_start u2 hT2).mono hle)
    · exact ⟨x, u1.trans x1, x2.trans hvT, x3⟩
    · exact led x x2 (u1.trans x1) x3

/-- **What the named statement `LedEnds` still needs**: nothing but the same two statements.  A false command of the start is
no concern of `trueLed_ends`. -/
theorem ledEnds_of_true {St : StepRule} (hS : OnCircle3 St) {c₂ c₃ : ℕ} (h2 : StaleTrue St c₂) (h3 : UnledTrue St c₃) :
    LedEnds St (c₂ + 3 * c₃ + 12) :=
  fun n m col σ p hr t T hA hT => lemma5R_of_true hS h2 h3 n m col σ p hr t T hA.1 hT

/-- `LedEnds5`, conditional on the two statements for `step5 χ`. -/
theorem ledEnds5_of_true {c₂ c₃ : ℕ} (h2 : ∀ χ, Chooser χ → StaleTrue (step5 χ) c₂)
    (h3 : ∀ χ, Chooser χ → UnledTrue (step5 χ) c₃) : RevisedFive.LedEnds5 (c₂ + 3 * c₃ + 12) :=
  fun χ hχ => ledEnds_of_true (onCircle_step5 χ) (h2 χ hχ) (h3 χ hχ)

end Ends

end

end MobilityMatters.Survey.Separation.Opaque.FiveLed
