module

public import MobilityMatters.Survey.Separation.Opaque.FiveLed
public import MobilityMatters.Survey.Separation.Opaque.FiveUnled

@[expose] public section

/-!
# Fifth revision: false commands, and the rest of Lemma 5

Hub task #7097, for [Pyati2026Separation], Theorem 1 (arXiv version 2510.22434, pp. 17-23; Lemma 5 on p. 21; the journal version was
not read).  **All statements are about our revised program (`Opaque/RevisedFive.lean`, #7046), never the algorithm as printed.**
**Proved: `LedEnds5 90`, and `Lemma5R (step5 χ) 90`, for every choice of the free places.**  With `StaleEnds5 5` (#7095) and
`UnledDrops5 20` (#7096) all three parts of Lemma 5 are now proved.  The constant 90 is ours and not optimised.  No survey row is booked.

| source | Lean name | status |
|---|---|---|
| Lemma 5, p. 21, first part as named in `RevisedFive` | `ledEnds5`, `exists_ledEnds5` | PROVED for our revised program and every `Chooser χ`: `LedEnds5 90` |
| Lemma 5, p. 21, from the grid points to the end phase | `lemma5R_step5` | PROVED for our revised program; hypothesis: `Chooser χ` |
| from the grid points to a state without a leader, whatever the leaders show, `15 n` epochs | `grid_unled` | PROVED, hypothesis: `OnCircle3 St` |
| the same, in rounds, with a leader until then | `lead_gone` | PROVED, hypotheses: `OnCircle3 St`, a run, `Nums`, `Lead` at the start |
| second part of Lemma 5 with true codes in the goal (`FiveLed.StaleTrue`) | `staleTrue_circle` | PROVED: `StaleTrue St 15`, hypothesis: `OnCircle3 St` |
| commands become right, quiet codes become true about the sorting | `rt_next`, `qt_next`, `lead_stays` | PROVED; `rt_next`, `qt_next` in whole numbers, hypotheses: `Fit`, `Geo`, `Rnd`, and for `rt_next` `Sec`, for `qt_next` right commands and `Lv`; `lead_stays` for `act3`, hypotheses: `Fr`, `Wd`, `Fit`, ends of one colour |
| one round from a grid state with a leader | `led_round` | PROVED for `revStep3`, hypotheses: `Nums`, `Lead`, distinct robots, signs `1` or `-1` |
| a potential that drops in every round in which somebody moves | `pot_round` | PROVED in whole numbers, hypotheses: `Fit`, `Geo`, `Rnd`, right commands (`Rt`), true quiet codes (`Qt`), a leader afterwards |
| codes of the kind `Hon` last, and the leaders are lost only in the goal | `hon_next`, `hon_fin`, `hon_round`, `hon_ends` | PROVED; `hon_round` for `revStep3`, `hon_ends` for every `OnCircle3` rule, hypotheses: `Nums`, `Lead`, `Hon` |
| a new leader names a plain slot | `new_plain` | PROVED for `revStep3`, hypotheses: `Nums`, a grid state without a leader, `FiveUnled.Sig` |
| the states of a run after a state without a leader | `Kp`, `kp_step`, `kp_run` | DEFINED; PROVED for `step5 χ`, hypotheses: `Chooser χ`, `Nums`, a run |
| third part with true codes in the goal | `FiveLed.UnledTrue` | not used, STATED ONLY |
| Theorem 1, p. 23 | `OpaqueModel.Theorem1` | STATED ONLY |

`LeadsTo` speaks of admitted runs only (`Stages.Run`): distinct robots, each colour at least twice, every robot active again and again.

## The argument

`FourStates.Led5` allows a false command, and the run of #7094 (`n = 5`) shows what it can do: a robot obeys it and goes to a *marked* slot,
the leader takes the mark for its own number, and leaves for a wrong sector.  No count of the false commands is needed.
1. **No leader lasts** (`grid_unled`).  After one epoch each leader has acted, so all commands are right, and this lasts (`Rt`).  After a second
   one the quiet codes are true about the sorting and the number of the other leader (`Qt`), or a leader has left; after a third one
   they are true in any case.  Marks may still be false.  Then a potential below `12 n` drops in every epoch.
2. **After a state without a leader** (`Kp`) all codes are new.  A new leader names plain slots only (`new_plain`).  This lasts through a wrong dive
   and through stage 3, since a robot that makes a short move shows no code, and the others keep their places or go to grid points.
   So a command may name a wrong sector later, but never a marked slot.
3. **From such codes** (`Hon`) every mark is true, so the leaders leave for their own sectors, and only when all are sorted: that is the goal.
4. **The time**: `15 n` epochs to a state without a leader; `60 n` to the goal or to a leader (`FourStates.unled_ends` with
   `FiveUnled.unledDrops5`); `15 n` to the goal.

`Led5` is used only as a grid state: the proof starts from every state of `Grid5`.  `FiveStale` is not imported, since the import closure would be
75 files, and 74 are allowed.  Item 1 does not need it.  `lead_pot` and `pot_round` follow `FiveLed.pot_lead` and `FiveLed.round_pot` closely; those
ask for codes that are true about the marks, too, which a start need not have.

## Search before the proof (`ownscratch/lane1/t7097/led.py`, whole numbers; no proof)

The moves are those of `stale_sym.py` (#7095), compared there with the program in the plane.
* From any start with a leader, over all fair schedules: at most 3, 8, 10 epochs for 5, 6, 7 robots until there is no leader or all codes are true
  (369037, 145394, 80916 starts outside this goal); no cycle.
* From 417877 starts of the kind `Hon`, 5 to 8 robots, every subset of the robots in every round, 16.8 million states: `Hon` lasts, and the
  leaders are lost only in the goal.
* Control: without "plain" the same search finds the wrong leave of #7094, in 2042 starts for 5 robots and 565 for 6.
* Stage 3 and the dive were not in this search.
-/

namespace MobilityMatters.Survey.Separation.Opaque.FiveLemma5

open MobilityMatters.Plane
open MobilityMatters.Schedule
open MobilityMatters.Assemble.Plane
open MobilityMatters.Assemble.Plane.Separation
open MobilityMatters.Survey.Separation
open MobilityMatters.Survey.Separation.OpaqueModel
open MobilityMatters.Survey.Separation.Opaque.Program
open MobilityMatters.Survey.Separation.Opaque.Revised
open MobilityMatters.Survey.Separation.Opaque.InnerPoint (refl refl_refl refl_inj Diam unitOf ownSide_pm eq_polar)
open MobilityMatters.Survey.Separation.Opaque.Stages
open MobilityMatters.Survey.Separation.Opaque.StageGrid
open MobilityMatters.Survey.Separation.Opaque.RevisedTwo
open MobilityMatters.Survey.Separation.Opaque.RevisedThree
open MobilityMatters.Survey.Separation.Opaque.ThreeDistinct
open MobilityMatters.Survey.Separation.Opaque.ThreeWaiting (Fr Wd pl task2_same waiting_revStep3 act3_grid)
open MobilityMatters.Survey.Separation.Opaque.ThreeInside (Fix Phase)
open MobilityMatters.Survey.Separation.Opaque.ThreeGrid (Low low_of_cp low_refl)
open MobilityMatters.Survey.Separation.Opaque.RevisedFour (OnCircle3)
open MobilityMatters.Survey.Separation.Opaque.FourLevel (Choice Chooser)
open MobilityMatters.Survey.Separation.Opaque.FourStates
open MobilityMatters.Survey.Separation.Opaque.RevisedFive (step5 onCircle_step5)
open MobilityMatters.Survey.Separation.Opaque.FiveLed

noncomputable section

/-! ## A round with a leader, in whole numbers

The states and rounds of `FiveLed`, but with no assumption that the codes are true. -/

section Core

open Classical

variable {n m : ℕ} (R : View m) (N : Fin n → ℕ) (B : Finset (Fin n)) (S S' : Shape n) (ch : Fin n → Prop)

/-- What leader `l` commands is right: a plain slot of the sector of the robot. -/
def Rt (l : Fin n) : Prop := ∀ j t, Ad R B S l j t → R.Plain t ∧ R.sect t = N j

/-- If leader `l` is quiet, all others are sorted, and it says nothing false about the number of the other leader. -/
def Qt (l : Fin n) : Prop := R.Quiet (S.c l) → AllS R N B S ∧ ∀ o ∈ B, S.ld o → o ≠ l → S.c l = 1 ∨ S.c l = 1 + N o

/-- **Codes that new leaders and their successors show**: commands name plain slots, maybe of a wrong sector, and quiet codes are true
about the marks and about the other leader.  Nothing is said about who is sorted. -/
structure Hon : Prop where
  cmd : ∀ l ∈ B, S.ld l → ∀ j t, Ad R B S l j t → R.Plain t
  quiet : ∀ l ∈ B, S.ld l → R.Quiet (S.c l) →
    (Sole B S l → ∀ j ∈ B, ¬ S.ld j → R.mark (S.x j) = 0 ∨ R.mark (S.x j) = N l) ∧
    ∀ o ∈ B, S.ld o → o ≠ l → (S.c l = 1 ∨ S.c l = 1 + N o) ∧ ∀ j ∈ B, ¬ S.ld j → S.h j = S.h l → R.mark (S.x j) = 0

/-- The sectors of the robots exist. -/
def Sec : Prop := ∀ j ∈ B, ¬ S.ld j → 1 ≤ R.sect (S.x j) ∧ R.sect (S.x j) ≤ m

/-- A leader that leaves while there is a second one goes to a slot of the sector that this one names. -/
def Lv : Prop := ∀ l ∈ B, ∀ o ∈ B, S.ld l → S.ld o → o ≠ l → ¬ S'.ld l →
  2 ≤ S.c o ∧ R.Slot (S'.x l) ∧ R.sect (S'.x l) = S.c o - 1

variable {R N B S S' ch}

section Round

variable (F : Fit R N B) (G : Geo B S) (D : Rnd R N B S S' ch)
include D

theorem was_ld {l : Fin n} (hl : l ∈ B) (h : S'.ld l) : S.ld l := by_contra fun h' => (D.fol l hl h').1 h

include F G in
/-- If a leader leaves, all others are sorted and all leaders are quiet. -/
theorem left_all {j : Fin n} (hj : j ∈ B) (hL : S.ld j) (h' : ¬ S'.ld j) :
    AllS R N B S ∧ ∀ z ∈ B, S.ld z → R.Quiet (S.c z) := by
  have hkm := k_le R
  cases D.lead j hj hL with
  | stay _ h1 => exact absurd h1 h'
  | cmd h1 => exact absurd h1 h'
  | none h1 => exact absurd h1 h'
  | say h1 => exact absurd h1 h'
  | tell _ _ _ _ h1 => exact absurd h1 h'
  | two o ho hoL hol h1 ha hc hco hx =>
    refine ⟨ha, fun z hz hzL => ?_⟩
    rcases G.most j hj o ho hL hoL hol z hz hzL with rfl | rfl
    · rw [hc]; exact quiet_num F ho
    · exact ⟨by omega, by omega⟩
  | one h1 hs hq ha => exact ⟨ha, fun z hz hzL => by rw [hs z hz hzL]; exact hq⟩

include F G in
/-- **Right commands.**  Leader `l` commands rightly after the round, if it did before or has got a new code. -/
theorem rt_next (G' : Geo B S') (hsc : Sec R B S) {l : Fin n} (hl : l ∈ B) (hl' : S'.ld l) (h : ¬ ch l → Rt R N B S l) :
    Rt R N B S' l := by
  rintro j t ⟨hj, hj', hh, ht, hc⟩
  have hL := was_ld D hl hl'
  have big := mv_ge (E := R) (S'.x j) t
  have hkm := k_le R
  cases D.lead l hl hL with
  | stay hch _ h2 h3 =>
    have nq : ¬ R.Quiet (S.c l) := by rw [← h3, hc]; exact not_quiet_mv _ _
    have hjL : ¬ S.ld j := fun hjL => nq ((left_all F G D hj hjL hj').2 l hl hL)
    obtain ⟨-, eh, hF⟩ := D.fol j hj hjL
    rw [eh, h2] at hh; rw [h3] at hc
    rcases hF with ⟨-, hx⟩ | ⟨y, hy, hyL, t', hy', hx, hf⟩ | ⟨y, hy, hyL, hs, hyq, -⟩
    · rw [hx] at hc; exact h hch j t ⟨hj, hjL, hh, ht, hc⟩
    · obtain rfl : y = l := G.uniq y hy l hl hyL hL (hy'.2.2.1.symm.trans hh)
      have := (mv_inj ht hy'.2.2.2.1 (hc.symm.trans hy'.2.2.2.2)).1
      exact absurd (this.symm.trans hx) (hf j hj hjL rfl)
    · rw [← hs l hl hL] at hyq; exact absurd hyq nq
  | cmd _ nq j0 hj0 hj0L t0 ht0 hc0 hh0 hp hs hf0 hm =>
    have hjL : ¬ S.ld j := fun hjL => by
      obtain ⟨k1, k2⟩ := left_all F G D hj hjL hj'
      exact nq (k2 l hl hL) k1
    obtain ⟨-, eh, hF⟩ := D.fol j hj hjL
    rw [hc0] at hc
    obtain ⟨e1, rfl⟩ := mv_inj ht0 ht hc
    rw [eh, hh0] at hh
    rcases hF with ⟨-, hx⟩ | ⟨y, hy, hyL, t', hy', hx, hf⟩ | ⟨y, hy, hyL, hsy, hyq, hx, hne⟩
    · obtain rfl := G.plc j hj j0 hj0 hjL hj0L hh (hx.symm.trans e1.symm)
      exact ⟨hp, hs⟩
    · exact absurd (e1.trans hx) (hf j0 hj0 hj0L hh.symm)
    · -- `j` marked its slot: then the robot that was there has not moved
      suffices e : j = j0 by rw [e]; exact ⟨hp, hs⟩
      by_contra hjj
      obtain ⟨hj0L', eh0, hF0⟩ := D.fol j0 hj0 hj0L
      refine hjj (G'.plc j hj j0 hj0 hj' hj0L' (by rw [eh, eh0, hh]) ?_)
      rcases hF0 with ⟨-, hx0⟩ | ⟨z, hz, hzL, t', hz', -, -⟩ | ⟨z, hz, hzL, -, -, hx0, hne0⟩
      · exact e1.symm.trans hx0.symm
      · rw [hsy z hz hzL] at hz'; exact absurd (hz'.2.2.2.2 ▸ hyq) (not_quiet_mv _ _)
      · obtain ⟨b1, b2⟩ := hsc j hj hjL
        have n2 := F.hN y hy
        rw [hsy z hz hzL, e1, hx, (ms_facts F.hk b1 b2 n2.1 n2.2).2.1, ← hx, ← e1] at hx0
        exact absurd hx0 hne0
  | none _ _ h3 => omega
  | say _ _ h3 => omega
  | tell z hz _ _ _ _ h3 => have := F.hN z hz; omega
  | two _ _ _ _ h1 => exact absurd hl' h1
  | one h1 => exact absurd hl' h1

include F in
/-- With right commands sorted robots stay sorted. -/
theorem srt_keep (hR : ∀ l ∈ B, S.ld l → Rt R N B S l) (hA : AllS R N B S) {i : Fin n} (hi : i ∈ B) (hL : ¬ S.ld i) :
    Srt R N S' i := by
  obtain ⟨-, -, h⟩ := D.fol i hi hL
  have h0 := hA i hi hL
  rcases h with ⟨-, hx⟩ | ⟨l, hl, hl', t, ha, hx, -⟩ | ⟨l, hl, hl', -, -, hx, -⟩
  · unfold Srt; rw [hx]; exact h0
  · have := hR l hl hl' i t ha
    unfold Srt; rw [hx]; exact ⟨Or.inl this.1, this.2⟩
  · have h1 := F.hN i hi
    have h2 := F.hN l hl
    rw [h0.2] at hx
    obtain ⟨-, k2, k3⟩ := ms_facts F.hk h1.1 (h1.2.trans (k_le R)) h2.1 h2.2
    unfold Srt; rw [hx]; exact ⟨k3, k2⟩

include F G in
/-- **True quiet codes** of leader `l` after a round with right commands, if they were true before, or if it has got a new code and nobody
has left. -/
theorem qt_next (hR : ∀ l ∈ B, S.ld l → Rt R N B S l) (hv : Lv R B S S') {l : Fin n} (hl : l ∈ B) (hl' : S'.ld l)
    (h : Qt R N B S l ∨ ((¬ ch l → Qt R N B S l) ∧ ∀ j ∈ B, S.ld j → S'.ld j)) : Qt R N B S' l := by
  intro hq
  have hL := was_ld D hl hl'
  have all : AllS R N B S → (∀ j ∈ B, S.ld j → ¬ S'.ld j → S.c l = 1 ∨ S.c l = 1 + N j) → AllS R N B S' := by
    intro hA hj j hjB hj'
    by_cases hjL : S.ld j
    · have hlj : l ≠ j := fun e => hj' (e ▸ hl')
      obtain ⟨k1, k2, k3⟩ := hv j hjB l hl hjL hL hlj hj'
      refine ⟨k2, k3.trans ?_⟩
      rcases hj j hjB hjL hj' with e | e <;> omega
    · exact srt_keep F D hR hA hjB hjL
  have num : ∀ {j}, j ∈ B → S.ld j → ¬ S'.ld j → j ≠ l := fun _ _ h2 e => h2 (e ▸ hl')
  cases D.lead l hl hL with
  | stay hc _ _ h3 =>
    rw [h3] at hq
    obtain ⟨q1, q2⟩ := (h.elim id fun h => h.1 hc) hq
    refine ⟨all q1 fun j j1 j2 j3 => q2 j j1 j2 (num j1 j2 j3), fun o ho ho' hol => ?_⟩
    rw [h3]; exact q2 o ho (was_ld D ho ho') hol
  | cmd _ _ _ _ _ _ _ hc => rw [hc] at hq; exact absurd hq (not_quiet_mv _ _)
  | none _ _ h3 => rw [h3] at hq; exact absurd hq.1 (by norm_num)
  | say _ nq h3 ha =>
    exact ⟨all ha fun j j1 j2 j3 => absurd ((left_all F G D j1 j2 j3).2 l hl hL) nq, fun _ _ _ _ => Or.inl h3⟩
  | tell y hy hyL hyl _ _ h3 hne ha =>
    refine ⟨all ha fun j j1 j2 j3 => ?_, fun o ho ho' hol => ?_⟩
    · obtain hQ | ⟨-, hQ⟩ := h
      · exact (hQ ((left_all F G D j1 j2 j3).2 l hl hL)).2 j j1 j2 (num j1 j2 j3)
      · exact absurd (hQ j j1 j2) j3
    · obtain rfl := (G.most l hl y hy hL hyL hyl o ho (was_ld D ho ho')).resolve_left hol
      exact Or.inr h3
  | two _ _ _ _ h1 => exact absurd hl' h1
  | one h1 => exact absurd hl' h1

/-- After a leader has left, there is at most one. -/
theorem sole_next (G : Geo B S) {j l : Fin n} (hj : j ∈ B) (hL : S.ld j) (h' : ¬ S'.ld j) (hl : l ∈ B) (hl' : S'.ld l) : Sole B S' l :=
  fun z hz hz' => ((G.most j hj l hl hL (was_ld D hl hl') (fun e => h' (e ▸ hl')) z hz (was_ld D hz hz')).resolve_left
    fun e => h' (e ▸ hz'))

variable (H : Hon R N B S)
include F G H

/-- **From such codes the leaders are lost only in the goal.** -/
theorem hon_fin (hex : ∃ l ∈ B, S.ld l) (hno : ∀ j ∈ B, ¬ S'.ld j) : Fin5 R N B S' := by
  have hkm := k_le R
  obtain ⟨l, hl, hL⟩ := hex
  obtain ⟨hA, hQ⟩ := left_all F G D hl hL (hno l hl)
  have nt : ∀ {z i t}, z ∈ B → S.ld z → ¬ Ad R B S z i t := fun hz hzL ha =>
    absurd (ha.2.2.2.2 ▸ hQ _ hz hzL) (not_quiet_mv _ _)
  have hA' : AllS R N B S' := fun j hj _ => by
    by_cases hjL : S.ld j
    · cases D.lead j hj hjL with
      | stay _ h1 => exact absurd h1 (hno j hj)
      | cmd h1 => exact absurd h1 (hno j hj)
      | none h1 => exact absurd h1 (hno j hj)
      | say h1 => exact absurd h1 (hno j hj)
      | tell _ _ _ _ h1 => exact absurd h1 (hno j hj)
      | two o ho hoL hol h1 ha hc hco hx =>
        have q1 := ((H.quiet o ho hoL (hQ o ho hoL)).2 j hj hjL hol.symm).1
        have q2 := ((H.quiet j hj hjL (hQ j hj hjL)).2 o ho hoL hol).2
        have e : S.c o - 1 = N j := by rcases q1 with h | h <;> omega
        have n1 := F.hN j hj
        have n2 := F.hN o ho
        obtain ⟨k1, k2, k3⟩ := ms_facts F.hk n1.1 (n1.2.trans hkm) n2.1 n2.2
        rw [e] at hx
        rcases hx with hx | ⟨i, hi, hiL, hih, hx⟩
        · unfold Srt; rw [hx]; exact ⟨k3, k2⟩
        · have := q2 i hi hiL hih
          rw [hx, k1] at this; omega
      | one h1 hs hq ha i hi hiL hm hx =>
        exact ⟨Or.inl hx.1, hx.2.trans (((H.quiet j hj hjL hq).1 hs i hi hiL).resolve_left hm.ne')⟩
    · exact srt_keep F D (fun z hz hzL i t ha => absurd ha (nt hz hzL)) hA hj hjL
  refine ⟨hno, hA', ?_⟩
  cases D.lead l hl hL with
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
    · have := ((H.quiet l hl hL (hQ l hl hL)).2 o ho hoL hol).2 j hj hjL hjh
      rw [hx, k1] at this; omega
  | one h1 hs hq ha j hj hjL hm hx =>
    refine ⟨j, hj, ?_⟩
    rcases (D.fol j hj hjL).2.2 with ⟨-, h⟩ | ⟨z, hz, hzL, t, h, -, -⟩ | ⟨z, hz, hzL, -, -, h, -⟩
    · rw [h]; exact hm
    · exact absurd h (nt hz hzL)
    · have n1 := F.hN j hj
      have n2 := F.hN z hz
      rw [h, (hA j hj hjL).2, (ms_facts F.hk n1.1 (n1.2.trans hkm) n2.1 n2.2).1]; exact n2.1

/-- **Such codes last.** -/
theorem hon_next (hsc : Sec R B S) : Hon R N B S' := by
  have hkm := k_le R
  refine ⟨fun l hl hl' j t ⟨hj, hj', hh, ht, hc⟩ => ?_, fun l hl hl' hq => ?_⟩
  · have hL := was_ld D hl hl'
    have big := mv_ge (E := R) (S'.x j) t
    cases D.lead l hl hL with
    | stay _ _ h2 h3 =>
      have nq : ¬ R.Quiet (S.c l) := by rw [← h3, hc]; exact not_quiet_mv _ _
      have hjL : ¬ S.ld j := fun hjL => nq ((left_all F G D hj hjL hj').2 l hl hL)
      obtain ⟨-, eh, hF⟩ := D.fol j hj hjL
      rw [eh, h2] at hh; rw [h3] at hc
      rcases hF with ⟨-, hx⟩ | ⟨y, hy, hyL, t', hy', hx, hf⟩ | ⟨y, hy, hyL, hs, hyq, -⟩
      · rw [hx] at hc; exact H.cmd l hl hL j t ⟨hj, hjL, hh, ht, hc⟩
      · obtain rfl : y = l := G.uniq y hy l hl hyL hL (hy'.2.2.1.symm.trans hh)
        have := (mv_inj ht hy'.2.2.2.1 (hc.symm.trans hy'.2.2.2.2)).1
        exact absurd (this.symm.trans hx) (hf j hj hjL rfl)
      · rw [← hs l hl hL] at hyq; exact absurd hyq nq
    | cmd _ _ _ _ _ t0 ht0 hc0 _ hp =>
      rw [hc0] at hc
      obtain ⟨-, rfl⟩ := mv_inj ht0 ht hc
      exact hp
    | none _ _ h3 => omega
    | say _ _ h3 => omega
    | tell z hz _ _ _ _ h3 => have := F.hN z hz; omega
    | two _ _ _ _ h1 => exact absurd hl' h1
    | one h1 => exact absurd hl' h1
  · have hL := was_ld D hl hl'
    -- the state before the round
    obtain ⟨q2, q3, q4⟩ : (¬ Sole B S l → S'.h l = S.h l) ∧
        (Sole B S l → ∀ j ∈ B, ¬ S.ld j → R.mark (S.x j) = 0 ∨ R.mark (S.x j) = N l) ∧
        ∀ z ∈ B, S.ld z → z ≠ l → (S'.c l = 1 ∨ S'.c l = 1 + N z) ∧
          ∀ j ∈ B, ¬ S.ld j → S.h j = S.h l → R.mark (S.x j) = 0 := by
      cases D.lead l hl hL with
      | stay _ _ h2 h3 =>
        rw [h3] at hq ⊢
        obtain ⟨q2, q3⟩ := H.quiet l hl hL hq
        exact ⟨fun _ => h2, q2, q3⟩
      | cmd _ _ _ _ _ _ _ hc => rw [hc] at hq; exact absurd hq (not_quiet_mv _ _)
      | none _ _ h3 => rw [h3] at hq; exact absurd hq.1 (by norm_num)
      | say _ nq h3 ha h2 hn =>
        exact ⟨h2, fun h j hj hjL => Or.inl (plain_mark (hn j hj hjL fun h' => absurd h h')), fun z hz hzL hzl =>
          ⟨Or.inl h3, fun j hj hjL hjh => plain_mark (hn j hj hjL fun _ => hjh)⟩⟩
      | tell y hy hyL hyl _ h2 h3 _ ha hor =>
        refine ⟨fun _ => h2, fun h => absurd (h y hy hyL) hyl, fun z hz hzL hzl => ?_⟩
        obtain rfl := (G.most l hl y hy hL hyL hyl z hz hzL).resolve_left hzl
        refine ⟨Or.inr h3, fun j hj hjL hjh => ?_⟩
        rcases hor with h | h
        · exact ((H.quiet l hl hL h).2 z hz hzL hzl).2 j hj hjL hjh
        · exact plain_mark (h j hj hjL)
      | two _ _ _ _ h1 => exact absurd hl' h1
      | one h1 => exact absurd hl' h1
    refine ⟨fun hs j hj hj' => ?_, fun z hz hz' hzl => ⟨(q4 z hz (was_ld D hz hz') hzl).1, fun j hj hj' hjh => ?_⟩⟩
    · by_cases hS : Sole B S l
      · have hjL : ¬ S.ld j := fun h => hj' (hS j hj h ▸ hl')
        rcases (D.fol j hj hjL).2.2 with ⟨-, hx⟩ | ⟨y, hy, hyL, t, ha, hx, -⟩ | ⟨y, hy, hyL, -, -, hx, -⟩
        · rw [hx]; exact q3 hS j hj hjL
        · rw [hx]; exact Or.inl (plain_mark (H.cmd y hy hyL j t ha))
        · right
          obtain ⟨b1, b2⟩ := hsc j hj hjL
          have n2 := F.hN l hl
          rw [hx, hS y hy hyL]; exact (ms_facts F.hk b1 b2 n2.1 n2.2).1
      · unfold FiveLed.Sole at hS
        push Not at hS
        obtain ⟨z, hz, hzL, hzl⟩ := hS
        have hz' : ¬ S'.ld z := fun h => hzl (hs z hz h)
        obtain ⟨-, hQ⟩ := left_all F G D hz hzL hz'
        have m1 := ((H.quiet l hl hL (hQ l hl hL)).2 z hz hzL hzl).2
        have m2 := (H.quiet z hz hzL (hQ z hz hzL)).2 l hl hL hzl.symm
        by_cases hjL : S.ld j
        · obtain rfl : j = z := (G.most l hl z hz hL hzL hzl j hj hjL).resolve_left fun e => hj' (e ▸ hl')
          right
          cases D.lead j hj hjL with
          | stay _ h1 => exact absurd h1 hj'
          | cmd h1 => exact absurd h1 hj'
          | none h1 => exact absurd h1 hj'
          | say h1 => exact absurd h1 hj'
          | tell _ _ _ _ h1 => exact absurd h1 hj'
          | one _ h1 => exact absurd (h1 l hl hL) hzl.symm
          | two o ho hoL hol h1 ha hc hco hx =>
            obtain rfl : o = l := (G.most l hl j hz hL hzL hzl o ho hoL).resolve_right hol
            have n2 := F.hN o ho
            obtain ⟨k1, -, -⟩ := ms_facts F.hk (j := S.c o - 1) (v := N o) (by omega) (by omega) n2.1 n2.2
            rcases hx with hx | ⟨i, hi, hiL, hih, hx⟩
            · rw [hx, k1]
            · have := m2.2 i hi hiL hih
              rw [hx, k1] at this; omega
        · left
          have h0 : R.mark (S.x j) = 0 := (G.two l hl z hz hL hzL hzl j hj hjL).elim (m1 j hj hjL) (m2.2 j hj hjL)
          rcases (D.fol j hj hjL).2.2 with ⟨-, hx⟩ | ⟨y, hy, hyL, t, ha, -, -⟩ | ⟨y, hy, hyL, h1, -⟩
          · rw [hx]; exact h0
          · exact absurd (ha.2.2.2.2 ▸ hQ y hy hyL) (not_quiet_mv _ _)
          · exact absurd ((h1 z hz hzL).trans (h1 l hl hL).symm) hzl
    · have hzL := was_ld D hz hz'
      have hns : ¬ Sole B S l := fun h => hzl (h z hz hzL)
      have hjL : ¬ S.ld j := fun h => by
        rcases G.most l hl z hz hL hzL hzl j hj h with rfl | rfl
        · exact hj' hl'
        · exact hj' hz'
      obtain ⟨-, eh, hF⟩ := D.fol j hj hjL
      rcases hF with ⟨-, hx⟩ | ⟨y, hy, hyL, t, ha, hx, -⟩ | ⟨y, hy, hyL, hs, -⟩
      · rw [hx]; exact (q4 z hz hzL hzl).2 j hj hjL (by rw [← eh, hjh, q2 hns])
      · rw [hx]; exact plain_mark (H.cmd y hy hyL j t ha)
      · exact absurd ((hs z hz hzL).trans (hs l hl hL).symm) hzl

end Round

/-! ### The potential, with codes that are true about the sorting only -/

section Potential

/-- **The potential**: with one leader, which is quiet, the robots that are not marked with its number; otherwise as in
`FiveLed.Phi`. -/
def Pot (R : View m) (N : Fin n → ℕ) (B : Finset (Fin n)) (S : Shape n) : ℕ :=
  if QS R B S then (B.filter fun j => ¬ S.ld j ∧ ∀ l ∈ B, S.ld l → R.mark (S.x j) ≠ N l).card
  else n + 1 + ∑ j ∈ B, pay R N B S j

theorem pot_lt (h : B.card + 2 ≤ n) : Pot R N B S < 12 * n := by
  unfold Pot
  split_ifs
  · have := Finset.card_filter_le B fun j => ¬ S.ld j ∧ ∀ l ∈ B, S.ld l → R.mark (S.x j) ≠ N l
    omega
  · have h1 : ∑ j ∈ B, pay R N B S j ≤ ∑ _j ∈ B, 11 := Finset.sum_le_sum fun j _ => by
      have := val_le (R := R) (N := N) (B := B) (S := S) j
      unfold pay; split_ifs <;> omega
    rw [Finset.sum_const, smul_eq_mul] at h1
    omega

variable (F : Fit R N B) (G : Geo B S) (D : Rnd R N B S S' ch) (T : ∀ l ∈ B, S.ld l → Rt R N B S l)
  (T' : ∀ l ∈ B, S.ld l → Qt R N B S l)
include F D T'

/-- The potential while there is one leader with a quiet code. -/
theorem pot_sole (hq : QS R B S) (hex : ∃ l ∈ B, S'.ld l) : Pot R N B S' ≤ Pot R N B S ∧
    ((∃ i ∈ B, ch i) → Pot R N B S' < Pot R N B S) := by
  have hq0 := hq
  obtain ⟨l, hl, hL, hs, hql⟩ := hq
  obtain ⟨l', hl', hL'⟩ := hex
  obtain rfl : l' = l := hs l' hl' (was_ld D hl' hL')
  have hA := (T' l' hl hL hql).1
  have hst : ¬ ch l' ∧ S'.c l' = S.c l' := by
    cases D.lead l' hl hL with
    | stay hc _ _ h3 => exact ⟨hc, h3⟩
    | cmd _ nq => exact absurd hA (nq hql)
    | none _ _ _ _ hu => exact absurd hA hu
    | say _ nq => exact absurd hql nq
    | tell o ho hoL hol => exact absurd (hs o ho hoL) hol
    | two _ _ _ _ h1 => exact absurd hL' h1
    | one h1 => exact absurd hL' h1
  have hq' : QS R B S' := ⟨l', hl, hL', fun z hz hz' => hs z hz (was_ld D hz hz'), by rw [hst.2]; exact hql⟩
  have hnl : ∀ j ∈ B, ¬ S'.ld j → ¬ S.ld j := fun j hj h h' => h (hs j hj h' ▸ hL')
  -- a robot that moves is marked with the number of the leader afterwards, and was not before
  have mv : ∀ j ∈ B, ¬ S.ld j → (¬ ch j ∧ S'.x j = S.x j) ∨ (R.mark (S'.x j) = N l' ∧ R.mark (S.x j) ≠ N l') := fun j hj hjL => by
    have n2 := F.hN l' hl
    rcases (D.fol j hj hjL).2.2 with ⟨hc, hx⟩ | ⟨y, hy, hyL, t, ha, -, -⟩ | ⟨y, hy, hyL, -, -, hx, hne⟩
    · exact Or.inl ⟨hc, hx⟩
    · rw [hs y hy hyL] at ha; exact absurd (ha.2.2.2.2 ▸ hql) (not_quiet_mv _ _)
    · right
      have n1 := F.hN j hj
      rw [hs y hy hyL] at hx
      refine ⟨by rw [hx, (hA j hj hjL).2]; exact (ms_facts F.hk n1.1 (n1.2.trans (k_le R)) n2.1 n2.2).1, fun h => hne ?_⟩
      rw [hx, ← h]; exact (mark_ms (by omega)).symm
  have hsub : (B.filter fun j => ¬ S'.ld j ∧ ∀ l ∈ B, S'.ld l → R.mark (S'.x j) ≠ N l) ⊆
      B.filter fun j => ¬ S.ld j ∧ ∀ l ∈ B, S.ld l → R.mark (S.x j) ≠ N l := fun j hj => by
    obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.1 hj
    refine Finset.mem_filter.2 ⟨h1, hnl j h1 h2, fun z hz hzL => ?_⟩
    rw [hs z hz hzL]
    rcases mv j h1 (hnl j h1 h2) with h | h
    · rw [← h.2]; exact h3 l' hl hL'
    · exact h.2
  unfold Pot; rw [ite_eq_left hq', ite_eq_left hq0]
  refine ⟨Finset.card_le_card hsub, ?_⟩
  rintro ⟨i, hi, hc⟩
  have hiL : ¬ S.ld i := fun h => hst.1 (hs i hi h ▸ hc)
  obtain ⟨m1, m2⟩ := (mv i hi hiL).resolve_left fun h => h.1 hc
  exact Finset.card_lt_card ((Finset.ssubset_iff_of_subset hsub).2 ⟨i, Finset.mem_filter.2 ⟨hi, hiL, fun z hz hzL => by
    rw [hs z hz hzL]; exact m2⟩, fun h => (Finset.mem_filter.1 h).2.2 l' hl hL' m1⟩)

include G T

/-- What leader `l` counts, if nobody leaves and it is not alone with a quiet code. -/
theorem lead_pot (hq : ¬ QS R B S) (hst : ∀ l ∈ B, S.ld l → S'.ld l) {l : Fin n} (hl : l ∈ B) (hL : S.ld l) :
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
    exact h.imp_right fun h => ⟨fun z hz hz' => srt_keep F D T h.1 hz (hnl z hz hz'), h.2⟩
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
    have v1 : 1 ≤ val R N B S l := val_ge1 (fun h => absurd (T' l hl hL h).1 (nq h))
      fun ⟨j, t, k1, k2, k3⟩ => nk j t k1 k2 (T l hl hL j t k1).1 (T l hl hL j t k1).2 k3
    exact ⟨by omega, fun _ => by omega⟩
  | none _ _ h3 h0 hu hn =>
    have v0 : val R N B S' l ≤ 2 := val_small (Or.inl h3)
    have v1 := val_ge3 (N := N) h0 (fun h => hu (T' l hl hL h).1) fun ⟨j, t, k1, k2⟩ => hn j k1.1 k1.2.1 k1.2.2.1 k2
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
        exact ((T' l hl hL h).2 o ho hoL hol).resolve_right fun h' => hne (h3.trans h'.symm)
      · exact le_trans (by norm_num) (val_ge2 (N := N) h fun ⟨j, t, k1, k2⟩ => Gd.not_cm (S := S) (R := R) (N := N)
          ⟨hor.resolve_left h j k1.1 k1.2.1, (hA j k1.1 k1.2.1).2⟩ k2)
    exact ⟨by omega, fun _ => by omega⟩
  | two _ _ _ _ h1 => exact absurd hl' h1
  | one h1 => exact absurd hl' h1
/-- **The potential never grows, and drops in every round in which a robot between the ends moves.** -/
theorem pot_round (hex : ∃ l ∈ B, S'.ld l) : Pot R N B S' ≤ Pot R N B S ∧
    ((∃ i ∈ B, ch i) → Pot R N B S' < Pot R N B S) := by
  by_cases hq : QS R B S
  · exact pot_sole F D T' hq hex
  by_cases hq' : QS R B S'
  · have h : Pot R N B S' < Pot R N B S := by
      unfold Pot; rw [ite_eq_left hq', ite_eq_right hq]
      have h1 := Finset.card_le_univ (B.filter fun j => ¬ S'.ld j ∧ ∀ l ∈ B, S'.ld l → R.mark (S'.x j) ≠ N l)
      rw [Fintype.card_fin] at h1; omega
    exact ⟨h.le, fun _ => h⟩
  have hst : ∀ l ∈ B, S.ld l → S'.ld l := fun l hl hL => by_contra fun h => by
    obtain ⟨o, ho, ho'⟩ := hex
    have hoL := was_ld D ho ho'
    refine hq' ⟨o, ho, ho', sole_next D G hl hL h ho ho', ?_⟩
    have h1 := (left_all F G D hl hL h).2 o ho hoL
    cases D.lead o ho hoL with
    | stay _ _ _ h3 => rw [h3]; exact h1
    | cmd _ nq => exact absurd (left_all F G D hl hL h).1 (nq h1)
    | none _ _ _ _ hu => exact absurd (left_all F G D hl hL h).1 hu
    | say _ nq => exact absurd h1 nq
    | tell z hz _ _ _ _ h3 => rw [h3]; exact quiet_num F hz
    | two _ _ _ _ h1 => exact absurd ho' h1
    | one h1 => exact absurd ho' h1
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
    rcases lead_pot F G D T T' hq hst hl hL with ⟨h1, h2⟩ | ⟨j, hj, h1, h2⟩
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
    · rw [ite_eq_left (show Gd R N S' i by unfold Gd; rw [hx]; exact T l hl hlL i t ha)]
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
  unfold Pot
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

/-! ## What one robot does, in its own view -/

section Act

open Classical

variable {n m : ℕ}

/-- **What the signalling procedure shows**, for a leader and for a new one: a command is right, and a quiet code means that all others
are sorted. -/
theorem cmd_right {E : View m} {w : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {B : Finset (Fin n)} {a b i : Fin n}
    (H : Reads E w col B a b i) (hm : 0 < m) (hkn : E.k + 2 ≤ E.n) (hS : E.SameEnds) (two : Prop) :
    (∀ x t, t < E.M → E.code (cmd2 E two) = E.mv x t → ∃ j ∈ B, j ≠ i ∧ ¬ E.Arc (w j) ∧ E.idx (w j) = x ∧
      side (w j) = side (cmd2 E two) ∧ E.Plain t ∧ E.sect t = E.rank (col j)) ∧
    (E.Quiet (E.code (cmd2 E two)) → ∀ o ∈ E.onW, E.Sorted o) := by
  have ho := ownSide_pm E.me
  -- a command by `task2`
  have key : ∀ s k, CanCmd2 E two s k → ∀ x t, t < E.M → task2 E s k = E.mv x t → ∃ j ∈ B, j ≠ i ∧ ¬ E.Arc (w j) ∧
      E.idx (w j) = x ∧ side (w j) = s ∧ E.Plain t ∧ E.sect t = E.rank (col j) := by
    rintro s k ⟨h1, h2, hs, -, h4⟩ x t ht hc
    obtain ⟨c, hcol, hv⟩ := task2_same hS h4
    obtain ⟨j, j1, j2, j3, j4, rfl⟩ := H.colAt_some hcol
    have hseen : (w j, col j) ∈ E.seen := rest_seen (H.mem_rest.2 ⟨j, j1, j2, j3, rfl⟩)
    have hr := rank_bounds hseen
    obtain ⟨rfl, rfl⟩ := mv_inj (Reads.slot_lt_M hm hseen s) ht (hv.symm.trans hc)
    obtain ⟨t', t1, t2, t3, -⟩ := free_spec (E := E) hm hr.1 (hr.2.trans (k_le E)) s
    obtain ⟨p1, p2⟩ := free_facts hkn hr.1 (hr.2.trans (k_le E)) t1 t2
    exact ⟨j, j1, j2, j3, by rw [j4]; exact idx_grid s h1 h2, by rw [j4]; exact side_grid hs h2, by rw [t3]; exact p1,
      by rw [t3]; exact p2⟩
  by_cases h1 : Keep2 E two
  · have e : cmd2 E two = E.me := by unfold cmd2; exact ite_eq_left h1
    rw [e]
    obtain ⟨-, k, t', ht', hc', hcan, hor⟩ := h1
    refine ⟨fun x t ht hc => ?_, fun hq => absurd (hc' ▸ hq) (not_quiet_mv _ _)⟩
    rcases hor with h | ⟨-, c, hcol, hP, hs, -⟩
    · exact key _ k hcan x t ht (h.symm.trans hc)
    · obtain ⟨rfl, rfl⟩ := mv_inj ht' ht (hc'.symm.trans hc)
      obtain ⟨j, j1, j2, j3, j4, rfl⟩ := H.colAt_some hcol
      exact ⟨j, j1, j2, j3, by rw [j4]; exact idx_grid _ hcan.1 hcan.2.1, by rw [j4]; exact side_grid hcan.2.2.1 hcan.2.1, hP, hs⟩
  by_cases h2 : ∃ k s, CanCmd2 E two s k
  · obtain ⟨s, k, h3, h4⟩ : ∃ s k, CanCmd2 E two s k ∧ cmd2 E two = E.codePt s (task2 E s k) := by
      unfold cmd2
      rw [ite_eq_right h1, dite_eq_left h2]
      by_cases h3 : CanCmd2 E two (ownSide E.me) (Nat.find h2)
      · rw [ite_eq_left h3]; exact ⟨_, _, h3, rfl⟩
      · rw [ite_eq_right h3]
        obtain ⟨s, hs⟩ := Nat.find_spec h2
        have e : s = -ownSide E.me := by
          have h5 : s ≠ ownSide E.me := fun h => h3 (h ▸ hs)
          rcases hs.2.2.1 with h | h <;> rcases ho with h' | h' <;>
            first | exact absurd (h.trans h'.symm) h5 | (rw [h, h']; norm_num) | rw [h, h']
        rw [e] at hs
        exact ⟨_, _, hs, rfl⟩
    obtain ⟨-, -, -, -, -, ⟨t0, t1, t2⟩, -⟩ := H.task2_spec hm h3.2.2.2.2
    obtain ⟨-, -, c3, c4⟩ := Reads.codePt_spec (E := E) hm h3.2.2.1 (show task2 E s k < E.G by rw [t2]; exact mv_lt h3.2.1 t1)
    rw [h4, c3, c4]
    exact ⟨key s k h3, fun hq => absurd (t2 ▸ hq) (not_quiet_mv _ _)⟩
  by_cases h3 : ∃ o ∈ E.onW, ¬ E.Sorted o
  · have e : cmd2 E two = E.nothing (ownSide E.me) := by
      unfold cmd2; rw [ite_eq_right h1, dite_eq_right h2, ite_eq_left (Or.inr h3)]
    have e0 : E.code (cmd2 E two) = 0 := by
      rw [e]; unfold View.nothing
      split_ifs with h h'
      · exact h.2.2
      · exact (lowPt_spec (D := E) hm ho _).2.2
      · exact (lowPt_spec (D := E) hm ho _).2.2
    rw [e0]
    exact ⟨fun x t _ h => absurd h (by have := mv_ge (E := E) x t; omega), fun hq => absurd hq.1 (by norm_num)⟩
  · have e : cmd2 E two = E.codePt (ownSide E.me) 1 := by
      unfold cmd2; rw [ite_eq_right h1, dite_eq_right h2, ite_eq_right (not_or.2 ⟨not_not.2 hS, h3⟩)]
    obtain ⟨-, -, -, c4⟩ := Reads.codePt_spec (E := E) hm ho (Reads.small_lt_G (g := 1) (by omega))
    push Not at h3
    rw [e, c4]
    exact ⟨fun x t _ h => absurd h (by have := mv_ge (E := E) x t; omega), fun _ => h3⟩

variable {R : View m} {w w' : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {B : Finset (Fin n)} {a b : Fin n}
  {E : View m} {s : ℝ} {i : Fin n}

/-- What a view shows when the only other leader is `l`. -/
theorem choose_lead (F : Fr R w col B a b E s i) (G : Geo B (shp R w)) (hi : i ∈ B) (hA : R.Arc (w i)) (hex : ∃ o, o ∈ E.arcs)
    {l : Fin n} (hl : l ∈ B) (hne : l ≠ i) (hlA : R.Arc (w l)) : hex.choose = (refl s (w l), col l) := by
  obtain ⟨x, x1, x2, x3, e⟩ := F.arcs.1 hex.choose_spec
  rw [e, (G.most i hi l hl hA hlA hne x x1 x3).resolve_left x2]

variable (F : Fr R w col B a b E s i) (W : Wd R w col B a b) (hab : col a = col b)
  (K : Fit R (fun j => R.rank (col j)) B) (hi : i ∈ B)
include F W hab K hi

omit hi in
/-- The signalling procedure in the common places: right commands. -/
theorem cmd_fr (two : Prop) :
    (∀ x t, t < R.M → R.code (refl s (cmd2 E two)) = R.mv x t → ∃ j ∈ B, ¬ R.Arc (w j) ∧ R.idx (w j) = x ∧
      side (w j) = side (refl s (cmd2 E two)) ∧ R.Plain t ∧ R.sect t = R.rank (col j)) ∧
    (R.Quiet (R.code (refl s (cmd2 E two))) → ∀ o ∈ E.onW, E.Sorted o) := by
  obtain ⟨a', b', -, H⟩ := id F.rd
  have hc : R.code (refl s (cmd2 E two)) = E.code (cmd2 E two) := by rw [code_refl F.hs, code_num F.hn]
  obtain ⟨h1, h2⟩ := cmd_right H W.hm (by rw [F.hk, F.hn]; exact K.hk) (F.ends.2 hab) two
  rw [hc]
  refine ⟨fun x t ht h => ?_, h2⟩
  obtain ⟨j, j1, -, j3, j4, j5, j6, j7⟩ := h1 x t (by rw [M_num F.hn]; exact ht) (by rw [mv_num F.hn]; exact h)
  refine ⟨j, j1, fun h => j3 (F.arc.2 h), by rw [← F.idx]; exact j4, ?_, (plainz F t).1 j6, by rw [← F.sect, ← F.rk hab]; exact j7⟩
  refine (sidez F _ _).1 ?_
  rw [refl_refl F.hs]; exact j5

/-- **A leader that is active and keeps its place** shows a right command, or a quiet code that is true about the sorting and about the
number of the other leader. -/
theorem lead_stays (hA : R.Arc (w i)) {g : Prop} (h : act3 E g = .stay ∨ act3 E g = .go (refl s (w i))) :
    Rt R (fun j => R.rank (col j)) B (shp R w) i ∧ Qt R (fun j => R.rank (col j)) B (shp R w) i := by
  have hm := W.hm
  have G := geo_of W.onC W.inj W.grid
  have hcd : E.code E.me = R.code (w i) := by rw [F.me, F.code]
  have hqm : ∀ {c}, R.code (w i) = c → R.Quiet c → Rt R (fun j => R.rank (col j)) B (shp R w) i := fun e hq j t ha => by
    have h2 : R.code (w i) = R.mv (R.idx (w j)) t := ha.2.2.2.2
    rw [← e, h2] at hq; exact absurd hq (not_quiet_mv _ _)
  have cm : refl s (w i) = cmd2 E E.arcs.Nonempty → Rt R (fun j => R.rank (col j)) B (shp R w) i ∧
      (R.Quiet (R.code (w i)) → ∀ o ∈ E.onW, E.Sorted o) := fun e => by
    have hc := cmd_fr F W hab K E.arcs.Nonempty
    rw [← e, refl_refl F.hs] at hc
    refine ⟨fun j t ⟨h1, h2, h3, h4, h5⟩ => ?_, hc.2⟩
    obtain ⟨j', j1, j2, j3, j4, j5, j6⟩ := hc.1 _ t h4 h5
    obtain rfl := G.plc j' j1 j h1 j2 h2 (j4.trans h3.symm) j3
    exact ⟨j5, j6⟩
  rw [F.act_lead W hA] at h
  unfold lead3 at h
  split_ifs at h with c1 c2 c3 c4 c5
  · have h := Act.go.inj (h.resolve_left (by simp))
    exact ⟨(cm h.symm).1, fun hq => absurd (by rw [hcd]; exact hq) c1.2.1⟩
  · exact absurd (F.ends.2 hab) c2.2
  · exact absurd (F.ends.2 hab) c2.2
  rotate_left 2
  · have h := Act.go.inj (h.resolve_left (by simp))
    refine ⟨(cm h.symm).1, fun hq => absurd ?_ c4⟩
    refine (F.othersOK W hab).2 fun j h1 _ h3 => ?_
    exact (alls_iff F hab hA).2 ((cm h.symm).2 hq) j h1 h3
  all_goals
    have hal : AllS R (fun j => R.rank (col j)) B (shp R w) := fun j hj hjA =>
      (F.othersOK W hab).1 c4 j hj (fun e => hjA (e ▸ hA)) hjA
  · -- two leaders
    obtain ⟨l, hl, hne, hlA⟩ := F.arcs_ne.1 c5
    have hex : ∃ o, o ∈ E.arcs := c5
    have he := choose_lead F G hi hA hex hl hne hlA
    have hr := F.rank_le hl hne
    have hkm := k_le E
    have hsr : side E.me = 1 ∨ side E.me = -1 := by
      have h4 := W.grid.1 l hl i hi hne hlA hA
      rw [F.me, Codes.side_refl F.hs]
      rcases side_three (w i) with h5 | h5 | h5
      · rw [h5]; rcases F.hs with h | h <;> rw [h] <;> norm_num
      · rw [h5]; rcases F.hs with h | h <;> rw [h] <;> norm_num
      · rw [h5, mul_zero] at h4; norm_num at h4
    have hc : R.code (w i) = 1 + R.rank (col l) := by
      unfold leadTwo3 at h
      rw [dite_eq_left hex, he] at h
      split_ifs at h with d
      · rw [← hcd, ← F.rk hab]; exact d.2.2
      · have h := Act.go.inj (h.resolve_left (by simp))
        have hg : 1 + E.rank (col l) < E.G := Reads.small_lt_G (by omega)
        have := (Reads.codePt_spec (E := E) hm hsr hg).2.2.2
        rw [h, F.code, F.rk hab] at this; exact this
    refine ⟨hqm hc (quiet_num K hl), fun _ => ⟨hal, fun o ho hoA hoi => Or.inr ?_⟩⟩
    obtain rfl := (G.most i hi l hl hA hlA hne o ho hoA).resolve_left hoi
    exact hc
  · -- one leader
    have hq : R.Quiet (R.code (w i)) := by
      unfold leadOne3 at h
      by_cases d : E.onW.Nonempty ∧ E.Quiet (E.code E.me)
      · have := d.2; rw [hcd] at this; exact this
      · rw [ite_eq_right d] at h
        have h := Act.go.inj (h.resolve_left (by simp))
        have := (Reads.codePt_spec (E := E) hm (ownSide_pm E.me) (Reads.small_lt_G (g := 1) (by omega))).2.2.2
        rw [h, F.code] at this
        rw [this]; exact ⟨le_rfl, by omega⟩
    exact ⟨hqm rfl hq, fun _ => ⟨hal, fun o ho hoA hoi => absurd (F.arcs_ne.2 ⟨o, ho, hoi, hoA⟩) c5⟩⟩

/-- **A leader that leaves while there is another one** goes to a slot of the sector that the other one names. -/
theorem lead_leaves (hA : R.Arc (w i)) {g : Prop} {u : ℝ × ℝ} (h : act3 E g = .go u) (hu : refl s (w' i) = u)
    (hA' : ¬ R.Arc (w' i)) {l : Fin n} (hl : l ∈ B) (hlA : R.Arc (w l)) (hne : l ≠ i) :
    2 ≤ R.code (w l) ∧ R.Slot (R.idx (w' i)) ∧ R.sect (R.idx (w' i)) = R.code (w l) - 1 := by
  have hm := W.hm
  have G := geo_of W.onC W.inj W.grid
  have hAu : ¬ E.Arc u := by rw [← hu]; exact fun h => hA' ((arcz F _).1 h)
  obtain ⟨a', b', -, H⟩ := id F.rd
  have c5 : E.arcs.Nonempty := F.arcs_ne.2 ⟨l, hl, hne, hlA⟩
  have cm : u ≠ cmd2 E E.arcs.Nonempty := fun e => by
    rcases cmd2_cases H hm (F.ends.2 hab) (F.arc.2 hA) E.arcs.Nonempty with h' | h'
    · rw [e, h'] at hAu; exact hAu (F.arc.2 hA)
    · rw [e] at hAu; exact hAu h'.1
  rw [F.act_lead W hA] at h
  unfold lead3 at h
  split_ifs at h with c1 c2 c3 c4
  · exact absurd (Act.go.inj h).symm cm
  · exact absurd (F.ends.2 hab) c2.2
  · exact absurd (F.ends.2 hab) c2.2
  swap
  · exact absurd (Act.go.inj h).symm cm
  have hex : ∃ o, o ∈ E.arcs := c5
  have he := choose_lead F G hi hA hex hl hne hlA
  have hr := F.rank_le hl hne
  have hkm := k_le E
  have hsr : side (refl s (w i)) = 1 ∨ side (refl s (w i)) = -1 := by
    have h4 := W.grid.1 l hl i hi hne hlA hA
    rw [Codes.side_refl F.hs]
    rcases side_three (w i) with h5 | h5 | h5
    · rw [h5]; rcases F.hs with h | h <;> rw [h] <;> norm_num
    · rw [h5]; rcases F.hs with h | h <;> rw [h] <;> norm_num
    · rw [h5, mul_zero] at h4; norm_num at h4
  unfold leadTwo3 at h
  rw [dite_eq_left hex, he, F.me] at h
  simp only [F.code] at h
  split_ifs at h with d
  · have h := Act.go.inj h
    unfold View.leaveTo at h
    rw [F.me] at h
    have hkR : R.k = E.k := F.hk.symm
    refine ⟨d.1, ?_⟩
    split_ifs at h with d3
    · obtain ⟨p1, p2, p3, p4, -⟩ := freez F W K (j := R.code (w l) - 1) (by omega) (by omega) (side (refl s (w i)))
      obtain ⟨-, g2, -⟩ := grid_go F W hi hsr p3 p4 (hu.trans h.symm)
      rw [g2]; exact ⟨Or.inl p1, p2⟩
    · obtain ⟨f1, f2, -⟩ := slot_facts (E := E) (j := R.code (w l) - 1) (t := E.n + E.rank (col l))
        (by omega) (by omega) (by omega) (by have := k_lt_n (E := E); omega)
      rw [← add_assoc] at f1 f2
      obtain ⟨-, g2, -⟩ := grid_go F W hi hsr f1 f2 (hu.trans h.symm)
      have n2 := K.hN l hl
      obtain ⟨-, k2, k3⟩ := ms_facts K.hk (j := R.code (w l) - 1) (v := R.rank (col l)) (by omega) (by omega) n2.1 n2.2
      have e : R.idx (w' i) = R.markSlot (R.code (w l) - 1) (R.rank (col l)) := by
        rw [g2, F.rk hab, F.hn]; rfl
      rw [e]; exact ⟨k3, k2⟩
  · refine absurd ?_ hAu
    rw [← Act.go.inj h]
    exact (Reads.codePt_spec (E := E) hm hsr (Reads.small_lt_G (by omega))).1

omit K in
/-- A robot that sees a leader and moves goes to a grid point. -/
theorem fol_pos (hA : ¬ R.Arc (w i)) (hL : ∃ l ∈ B, R.Arc (w l)) {g : Prop} {u : ℝ × ℝ} (h : act3 E g = .go u)
    (hu : refl s (w' i) = u) : 0 < R.idx (w' i) := by
  have hne : E.arcs.Nonempty := F.arcs_ne.2 (by
    obtain ⟨l, h1, h2⟩ := hL; exact ⟨l, h1, fun h => hA (h ▸ h2), h2⟩)
  have hsr : side (refl s (w i)) = 1 ∨ side (refl s (w i)) = -1 := by
    rw [Codes.side_refl F.hs]
    rcases W.side_pm hi hA with h5 | h5 <;> rw [h5] <;> rcases F.hs with h | h <;> rw [h] <;> norm_num
  rw [act3_grid W.hm (F.hk ▸ W.two) (F.gridOK W), ite_eq_right (by rw [F.me]; exact fun h => hA (F.arc.1 h)),
    ite_eq_left hne] at h
  unfold follow3 at h
  by_cases h1 : ∃ t, E.Told2 t
  · rw [dite_eq_left h1] at h
    obtain ⟨-, -, -, hor⟩ := Nat.find_spec h1
    obtain ⟨-, t1, t2, -⟩ := hor.resolve_right fun h => h.1 (F.ends.2 hab)
    rw [ite_eq_right (not_lt.2 t2.le), F.me] at h
    rw [(grid_go F W hi hsr t1 t2 (hu.trans (Act.go.inj h).symm)).2.1]; exact t1
  rw [dite_eq_right h1] at h
  split_ifs at h with h2 h3 c
  obtain ⟨o, ho, hv⟩ := Nat.find_spec h3
  obtain ⟨l, hl, hli, hlA, rfl⟩ := F.arcs.1 ho
  rw [← hv, F.me] at h
  have hr := F.rank_le hl hli
  have hkn := k_lt_n (E := E)
  have hx := (W.grid.2 i hi).resolve_left hA
  obtain ⟨b1, b2⟩ := sect_bounds (E := E) (i := E.idx (refl s (w i))) (by rw [F.idx, I_num F.hn]; exact (idx_spec hx).1)
  obtain ⟨f1, f2, -⟩ := slot_facts (E := E) (t := E.n + E.rank (col l)) b1 b2 (by omega) (by omega)
  rw [← add_assoc] at f1 f2
  rw [(grid_go F W hi hsr f1 f2 (hu.trans (Act.go.inj h).symm)).2.1]; exact f1

end Act

/-! ## One round with a leader -/

section Plane

open Classical

variable {n m : ℕ} {p q : Config n} {col : Fin n → Fin m} {a b i : Fin n} {σ : Set (Fin n)} {s : Fin n → ℝ} {R : View m}

/-- The number of the colour of each robot. -/
abbrev Nr (R : View m) (col : Fin n → Fin m) : Fin n → ℕ := fun j => R.rank (col j)

/-- The state of the robots between the ends, in whole numbers. -/
abbrev Sh (R : View m) (p : Config n) (a b : Fin n) : Shape n := shp R (pl m p a b)

/-- **A grid state with a leader.** -/
structure Lead (R : View m) (p : Config n) (a b : Fin n) : Prop where
  ring : Ring p a b
  grid : GridB R (pl m p a b) (body a b)
  ex : ∃ l ∈ body a b, R.Arc (pl m p a b l)

variable (M : FiveLed.Nums R col a b)
include M

theorem geo_pl (H : Ring p a b) (hp : Function.Injective p) (hG : GridB R (pl m p a b) (body a b)) :
    Geo (body a b) (Sh R p a b) := by
  have W := M.wd H hp hG
  exact geo_of W.onC W.inj W.grid

/-- **One round from a grid state with a leader**, whatever the leaders show. -/
theorem led_round (L : Lead R p a b) (hp : Function.Injective p) (hs : ∀ i, s i = 1 ∨ s i = -1)
    (hq : q = revStep3 n m col σ s p) :
    Ring q a b ∧ GridB R (pl m q a b) (body a b) ∧
      Rnd R (Nr R col) (body a b) (Sh R p a b) (Sh R q a b) (fun j => pl m q a b j ≠ pl m p a b j) ∧
      Lv R (body a b) (Sh R p a b) (Sh R q a b) ∧ Sec R (body a b) (Sh R p a b) ∧
      (∀ l ∈ body a b, R.Arc (pl m p a b l) → l ∈ σ → pl m q a b l = pl m p a b l →
        Rt R (Nr R col) (body a b) (Sh R p a b) l ∧ Qt R (Nr R col) (body a b) (Sh R p a b) l) ∧
      (q ≠ p → ∃ i ∈ body a b, pl m q a b i ≠ pl m p a b i) := by
  obtain ⟨H, hG, hex⟩ := L
  have hm : 0 < m := (col a).pos
  have W := M.wd H hp hG
  have K := M.fit
  have hRn : (numV n m).n = R.n := (numV_n a.pos hm).trans M.hn.symm
  have hN : TwoGrid.NoH (numV n m) (unitOf (ThreeGrid.hat m p a b) a b) a b := by
    rw [FiveUnled.pl_hat H.diam]
    refine FiveUnled.noH_grid hm fun j hj => ?_
    rw [arc_num hRn, idx_num hRn]; exact hG.2 j hj
  obtain ⟨hqa, hqb⟩ := ThreeGrid.ends_stay M.tw M.two hs hp H hN hq
  have eq : ∀ j, pl m q a b j = cp (numV n m) (p a) (p b) (q j) := fun j => by unfold pl; rw [hqa, hqb]
  have hb : ∀ i : Fin n, ∃ j ∈ body a b, j ≠ i := fun i => by
    obtain ⟨j, h1, h2, -⟩ := ThreeWaiting.other_mid M.tw M.two M.ends i; exact ⟨j, h1, h2⟩
  have low0 : ∀ i ∈ body a b, Low (pl m p a b i) := fun i hi =>
    ⟨(M.world H hp).onC i, (M.world H hp).below i (mem_body.1 hi).1 (mem_body.1 hi).2⟩
  have lowr : ∀ {t : ℝ} {z : ℝ × ℝ}, (t = 1 ∨ t = -1) → (Low (refl t z) ↔ Low z) := fun ht => by
    unfold Low; rw [ThreeWaiting.onC_frame ht]; rfl
  -- what each robot between the ends does
  have act : ∀ i ∈ body a b, ∃ g : Prop, (pl m q a b i = pl m p a b i ∧
      (i ∈ σ → act3 (rv (pl m p a b) col (s i) i) g = .stay)) ∨
      ∃ u, act3 (rv (pl m p a b) col (s i) i) g = .go u ∧ refl (s i) (pl m q a b i) = u := fun i hi => by
    obtain ⟨ia, ib⟩ := mem_body.1 hi
    have F := M.fr H hp (hs i) hi
    by_cases hA : i ∈ σ
    swap
    · exact ⟨True, Or.inl ⟨by rw [eq, show q i = p i by rw [hq]; exact ite_eq_right hA]; rfl, fun h => absurd h hA⟩⟩
    obtain ⟨g, g1, g2⟩ := mid_go (m := m) (col := col) H hp ia ib (hs i)
    rw [← show q i = Revised.destOf revisedThree col (s i) p i by rw [hq]; exact ite_eq_left hA] at g1 g2
    refine ⟨g, ?_⟩
    have hld : R.Arc (pl m p a b i) ∨ ∃ l ∈ body a b, l ≠ i ∧ R.Arc (pl m p a b l) := by
      obtain ⟨l, h1, h2⟩ := hex
      by_cases e : l = i
      · rw [← e]; exact Or.inl h2
      · exact Or.inr ⟨l, h1, e, h2⟩
    rcases act_go F W hld g with h | ⟨u, h⟩
    · exact Or.inl ⟨by rw [eq, g1 h]; rfl, fun _ => h⟩
    · refine Or.inr ⟨u, h, ?_⟩
      rw [eq]
      refine g2 u h ?_
      have e : refl (s i) ((fun _ : Fin n => refl (s i) u) i) = u := refl_refl (hs i) u
      have : (fun _ : Fin n => refl (s i) u) i = pl m p a b i ∨ Target (refl (s i) ((fun _ : Fin n => refl (s i) u) i)) := by
        by_cases hAi : R.Arc (pl m p a b i)
        · exact (lead_does (w' := fun _ => refl (s i) u) F W M.ends K hi hAi (hb i) (Or.inr ⟨u, h, e⟩)).2
        · exact (fol_does (w' := fun _ => refl (s i) u) F W M.ends hi hAi hex (Or.inr ⟨u, h, e⟩)).2.2.2
      rw [e] at this
      rcases this with h' | h'
      · exact (lowr (hs i)).1 (by show Low (refl (s i) u); have := low0 i hi; rwa [← h'] at this)
      · exact target_neg h'
  have act' : ∀ i ∈ body a b, ∃ g : Prop, pl m q a b i = pl m p a b i ∨
      ∃ u, act3 (rv (pl m p a b) col (s i) i) g = .go u ∧ refl (s i) (pl m q a b i) = u := fun i hi => by
    obtain ⟨g, h⟩ := act i hi; exact ⟨g, h.imp_left fun h => h.1⟩
  have D : Rnd R (Nr R col) (body a b) (Sh R p a b) (Sh R q a b) (fun j => pl m q a b j ≠ pl m p a b j) := by
    constructor
    · intro i hi hA
      obtain ⟨g, h⟩ := act' i hi
      obtain ⟨h1, h2, h3, -⟩ := fol_does (M.fr H hp (hs i) hi) W M.ends hi hA hex h
      exact ⟨h1, h2, h3⟩
    · intro i hi hA
      obtain ⟨g, h⟩ := act' i hi
      exact (lead_does (M.fr H hp (hs i) hi) W M.ends K hi hA (hb i) h).1
  have hlow : ∀ i ∈ body a b, Low (pl m q a b i) := fun i hi => by
    obtain ⟨g, h⟩ := act' i hi
    have : pl m q a b i = pl m p a b i ∨ Target (refl (s i) (pl m q a b i)) := by
      by_cases hAi : R.Arc (pl m p a b i)
      · exact (lead_does (M.fr H hp (hs i) hi) W M.ends K hi hAi (hb i) h).2
      · exact (fol_does (M.fr H hp (hs i) hi) W M.ends hi hAi hex h).2.2.2
    rcases this with h' | h'
    · rw [h']; exact low0 i hi
    · exact (lowr (hs i)).1 (target_neg h')
  have H' : Ring q a b := ring_next H hqa hqb fun j ha hb =>
    low_of_cp (D := numV n m) hm H.diam.left H.diam.radius_pos.ne' (by rw [← eq]; exact hlow j (mem_body.2 ⟨ha, hb⟩))
  have G := geo_pl M H hp hG
  have hv : Lv R (body a b) (Sh R p a b) (Sh R q a b) := fun l hl o ho hL hoL hol hl' => by
    obtain ⟨g, h | ⟨u, h1, h2⟩⟩ := act' l hl
    · exact absurd (show R.Arc (pl m q a b l) by rw [h]; exact hL) hl'
    · exact lead_leaves (M.fr H hp (hs l) hl) W M.ends K hl hL h1 h2 hl' ho hoL hol
  have hx : ∀ j ∈ body a b, ¬ R.Arc (pl m q a b j) → 0 < R.idx (pl m q a b j) := fun j hj hjA => by
    by_cases hA : R.Arc (pl m p a b j)
    · cases D.lead j hj hA with
      | stay _ h1 => exact absurd h1 hjA
      | cmd h1 => exact absurd h1 hjA
      | none h1 => exact absurd h1 hjA
      | say h1 => exact absurd h1 hjA
      | tell _ _ _ _ h1 => exact absurd h1 hjA
      | two o ho hoL hol => exact slot_pos (hv j hj o ho hA hoL hol hjA).2.1
      | one _ _ _ _ _ _ _ _ hx => exact hx.1.1
    · obtain ⟨g, h | ⟨u, h1, h2⟩⟩ := act' j hj
      · rw [h]; exact (hG.2 j hj).resolve_left hA
      · exact fol_pos (M.fr H hp (hs j) hj) W M.ends hj hA hex h1 h2
  have hG' : GridB R (pl m q a b) (body a b) := by
    refine ⟨fun l hl o ho hne h1 h2 => ?_, fun j hj => or_iff_not_imp_left.2 (hx j hj)⟩
    have o1 := was_ld D hl h1
    have o2 := was_ld D ho h2
    have sd : ∀ y ∈ body a b, R.Arc (pl m p a b y) → R.Arc (pl m q a b y) →
        ¬ FiveLed.Sole (body a b) (Sh R p a b) y → side (pl m q a b y) = side (pl m p a b y) := by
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
  refine ⟨H', hG', D, hv, fun j hj hjA => ?_, fun l hl hL hlσ he => ?_, fun hne => ?_⟩
  · exact sect_bounds (E := R) (idx_spec ((hG.2 j hj).resolve_left hjA)).1
  · obtain ⟨g, ⟨-, h⟩ | ⟨u, h1, h2⟩⟩ := act l hl
    · exact lead_stays (M.fr H hp (hs l) hl) W M.ends K hl hL (Or.inl (h hlσ))
    · exact lead_stays (M.fr H hp (hs l) hl) W M.ends K hl hL (Or.inr (by rw [h1, ← h2, he]))
  · by_contra h
    push Not at h
    refine hne (funext fun j => ?_)
    by_cases ha : j = a
    · rw [ha, hqa]
    by_cases hb : j = b
    · rw [hb, hqb]
    have h1 := h j (mem_body.2 ⟨ha, hb⟩)
    rw [eq] at h1
    exact cp_inj hm H.diam.left h1

/-- **The end phase**: no leader, all sorted, somebody marked. -/
theorem fin_last (H : Ring p a b) (hp : Function.Injective p) (hG : GridB R (pl m p a b) (body a b))
    (h : Fin5 R (Nr R col) (body a b) (Sh R p a b)) : Last3 col p := by
  obtain ⟨f1, f2, j, f3, f4⟩ := h
  refine Phase.last (R := R) (a := a) (b := b) ⟨(col a).pos, M.tw, M.two, M.ends, M.hn, M.hk⟩
    ⟨H.diam, hp, fun x _ h => absurd (H.onC x) h, fun y hy => Or.inl ?_, Or.inr ⟨j, f3, f4⟩⟩
  have h1 := f2 y hy (f1 y hy)
  exact ⟨(M.world H hp).onC y, f1 y hy, (hG.2 y hy).resolve_left (f1 y hy), h1.1, h1.2.trans (M.hr _)⟩

/-- **From codes of the kind `Hon`**: they last, or the goal is reached. -/
theorem hon_round (L : Lead R p a b) (hp : Function.Injective p) (hqi : Function.Injective q)
    (hs : ∀ i, s i = 1 ∨ s i = -1) (hq : q = revStep3 n m col σ s p) (h : Hon R (Nr R col) (body a b) (Sh R p a b)) :
    (Lead R q a b ∧ Hon R (Nr R col) (body a b) (Sh R q a b)) ∨ Last3 col q := by
  obtain ⟨H', hG', D, -, hsc, -⟩ := led_round M L hp hs hq
  have G := geo_pl M L.ring hp L.grid
  by_cases hex : ∃ l ∈ body a b, R.Arc (pl m q a b l)
  · exact Or.inl ⟨⟨H', hG', hex⟩, hon_next M.fit G D h hsc⟩
  · push Not at hex
    exact Or.inr (fin_last M H' hqi hG' (hon_fin M.fit G D h L.ex hex))

end Plane

/-! ## From a grid state with a leader to one without -/

section Time

open Classical

variable {n m : ℕ} {col : Fin n → Fin m} {a b : Fin n} {R : View m} {St : StepRule} {σ : RoundSchedule (Fin n)}
  {p : ℕ → Config n} {t T u : ℕ}

/-- **No leader lasts**: from any grid state with a leader, whatever it shows, within `12 n + 3` epochs the run is final or on the grid
without a leader, and until then on the grid with a leader. -/
theorem lead_gone (hS : OnCircle3 St) (hr : Run St col σ p) (M : FiveLed.Nums R col a b) (L0 : Lead R (p t) a b)
    (hT : EpochsBetween σ (12 * n + 3) t T) : ∃ u, t ≤ u ∧ u ≤ T ∧ (Done St n m col (p u) ∨
      (Ring (p u) a b ∧ GridB R (pl m (p u) a b) (body a b) ∧ (∀ l ∈ body a b, ¬ R.Arc (pl m (p u) a b l)) ∧
        ∀ v, t ≤ v → v < u → Lead R (p v) a b)) := by
  by_contra hno
  have hno : ∀ u, t ≤ u → u ≤ T → ¬ (Done St n m col (p u) ∨
      (Ring (p u) a b ∧ GridB R (pl m (p u) a b) (body a b) ∧ (∀ l ∈ body a b, ¬ R.Arc (pl m (p u) a b l)) ∧
        ∀ v, t ≤ v → v < u → Lead R (p v) a b)) := fun u h1 h2 h3 => hno ⟨u, h1, h2, h3⟩
  have K := M.fit
  let B := body a b
  let N := Nr R col
  let S : ℕ → Shape n := fun r => Sh R (p r) a b
  have led' : ∀ d, t + d ≤ T → ∀ v, t ≤ v → v ≤ t + d → Lead R (p v) a b := fun d => by
    induction d with
    | zero => intro _ v h1 h2; rw [show v = t by omega]; exact L0
    | succ d ih =>
      intro hd v h1 h2
      have ih := ih (by omega)
      rcases Nat.lt_or_ge v (t + d + 1) with h3 | h3
      · exact ih v h1 (by omega)
      obtain rfl : v = t + d + 1 := by omega
      have L := ih (t + d) (by omega) le_rfl
      obtain ⟨s, hs, e⟩ := hS.step hr L.ring
      obtain ⟨k1, k2, -⟩ := led_round M L (hr.inj _) hs e
      refine ⟨k1, k2, ?_⟩
      by_contra h
      push Not at h
      exact hno _ h1 (by omega) (Or.inr ⟨k1, k2, h, fun v a b => ih v a (by omega)⟩)
  have led : ∀ r, t ≤ r → r ≤ T → Lead R (p r) a b := fun r h1 h2 => by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h1
    exact led' d h2 _ h1 le_rfl
  have geo : ∀ r, t ≤ r → r ≤ T → Geo B (S r) := fun r h1 h2 => geo_pl M (led r h1 h2).ring (hr.inj r) (led r h1 h2).grid
  let ch : ℕ → Fin n → Prop := fun r j => pl m (p (r + 1)) a b j ≠ pl m (p r) a b j
  have rd : ∀ r, t ≤ r → r < T → Rnd R N B (S r) (S (r + 1)) (ch r) ∧ Lv R B (S r) (S (r + 1)) ∧ Sec R B (S r) ∧
      (∀ l ∈ B, (S r).ld l → l ∈ σ r → ¬ ch r l → Rt R N B (S r) l ∧ Qt R N B (S r) l) ∧
      (p (r + 1) ≠ p r → ∃ i ∈ B, ch r i) := fun r h1 h2 => by
    have L := led r h1 h2.le
    obtain ⟨s, hs, e⟩ := hS.step hr L.ring
    obtain ⟨-, -, k3, k4, k5, k6, k7⟩ := led_round M L (hr.inj _) hs e
    exact ⟨k3, k4, k5, fun l h1 h2 h3 h4 => k6 l h1 h2 h3 (not_not.1 h4), k7⟩
  -- the epochs
  obtain ⟨e1, E1, hT⟩ : ∃ v, RoundEpoch σ t v ∧ EpochsBetween σ (12 * n + 2) v T := hT
  obtain ⟨e2, E2, hT⟩ : ∃ v, RoundEpoch σ e1 v ∧ EpochsBetween σ (12 * n + 1) v T := hT
  obtain ⟨e3, E3, hT⟩ : ∃ v, RoundEpoch σ e2 v ∧ EpochsBetween σ (12 * n) v T := hT
  have l1 := E1.1
  have l2 := E2.1
  have l3 := E3.1
  have l4 := hT.le
  -- after one epoch all commands are right
  have right : ∀ r, e1 ≤ r → r ≤ T → ∀ l ∈ B, (S r).ld l → Rt R N B (S r) l := by
    intro r h1 h2 l hl
    obtain ⟨z, z1, z2, z3⟩ := E1.2 l
    have key : ∀ q, z + 1 ≤ q → q ≤ r → (S q).ld l → Rt R N B (S q) l := by
      intro q q1
      induction q, q1 using Nat.le_induction with
      | base =>
        intro q2 hL
        obtain ⟨D, -, hsc, hst, -⟩ := rd z z1 (by omega)
        exact rt_next K (geo z z1 (by omega)) D (geo _ (by omega) (by omega)) hsc hl hL
          fun h => (hst l hl (was_ld D hl hL) z3 h).1
      | succ q q1 ih =>
        intro q2 hL
        obtain ⟨D, -, hsc, -⟩ := rd q (by omega) (by omega)
        exact rt_next K (geo q (by omega) (by omega)) D (geo _ (by omega) (by omega)) hsc hl hL
          fun _ => ih (by omega) (was_ld D hl hL)
    exact key r (by omega) le_rfl
  -- after one more the quiet codes are true, or a leader has left
  have qt1 : ∀ r, e2 ≤ r → r ≤ T → ∀ l ∈ B, (S r).ld l → Qt R N B (S r) l ∨ FiveLed.Sole B (S r) l := by
    intro r h1 h2 l hl
    obtain ⟨z, z1, z2, z3⟩ := E2.2 l
    have key : ∀ q, z + 1 ≤ q → q ≤ r → (S q).ld l → Qt R N B (S q) l ∨ FiveLed.Sole B (S q) l := by
      intro q q1
      induction q, q1 using Nat.le_induction with
      | base =>
        intro q2 hL
        obtain ⟨D, hv, -, hst, -⟩ := rd z (by omega) (by omega)
        have G := geo z (by omega) (by omega)
        by_cases h : ∀ j ∈ B, (S z).ld j → (S (z + 1)).ld j
        · exact Or.inl (qt_next K G D (right z z1 (by omega)) hv hl hL
            (Or.inr ⟨fun h => (hst l hl (was_ld D hl hL) z3 h).2, h⟩))
        · push Not at h
          obtain ⟨j, j1, j2, j3⟩ := h
          exact Or.inr (sole_next D G j1 j2 j3 hl hL)
      | succ q q1 ih =>
        intro q2 hL
        obtain ⟨D, hv, -⟩ := rd q (by omega) (by omega)
        rcases ih (by omega) (was_ld D hl hL) with h | h
        · exact Or.inl (qt_next K (geo q (by omega) (by omega)) D (right q (by omega) (by omega)) hv hl hL (Or.inl h))
        · exact Or.inr fun o ho ho' => h o ho (was_ld D ho ho')
    exact key r (by omega) le_rfl
  -- after a third one all quiet codes are true
  have qt : ∀ r, e3 ≤ r → r ≤ T → ∀ l ∈ B, (S r).ld l → Qt R N B (S r) l := by
    intro r h1 h2 l hl
    obtain ⟨z, z1, z2, z3⟩ := E3.2 l
    have key : ∀ q, z + 1 ≤ q → q ≤ r → (S q).ld l → Qt R N B (S q) l := by
      intro q q1
      induction q, q1 using Nat.le_induction with
      | base =>
        intro q2 hL
        obtain ⟨D, hv, -, hst, -⟩ := rd z (by omega) (by omega)
        have hL0 := was_ld D hl hL
        refine qt_next K (geo z (by omega) (by omega)) D (right z (by omega) (by omega)) hv hl hL ?_
        rcases qt1 z z1 (by omega) l hl hL0 with h | h
        · exact Or.inl h
        · exact Or.inr ⟨fun h' => (hst l hl hL0 z3 h').2, fun j hj hjL => by rw [h j hj hjL]; exact hL⟩
      | succ q q1 ih =>
        intro q2 hL
        obtain ⟨D, hv, -⟩ := rd q (by omega) (by omega)
        exact qt_next K (geo q (by omega) (by omega)) D (right q (by omega) (by omega)) hv hl hL
          (Or.inl (ih (by omega) (was_ld D hl hL)))
    exact key r (by omega) le_rfl
  -- the potential
  let Φ : ℕ → ℕ := fun r => Pot R N B (S r)
  have one : ∀ r, e3 ≤ r → r < T → Φ (r + 1) ≤ Φ r ∧ (p (r + 1) ≠ p r → Φ (r + 1) < Φ r) := fun r h1 h2 => by
    obtain ⟨D, -, -, -, hc⟩ := rd r (by omega) h2
    obtain ⟨k1, k2⟩ := pot_round K (geo r (by omega) h2.le) D (right r (by omega) h2.le) (qt r h1 h2.le)
      (led (r + 1) (by omega) h2).ex
    exact ⟨k1, fun h => k2 (hc h)⟩
  have mono : ∀ r v, e3 ≤ r → r ≤ v → v ≤ T → Φ v ≤ Φ r := fun r v h h' => by
    induction v, h' using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ v h1 ih => exact fun h2 => (one v (by omega) (by omega)).1.trans (ih (by omega))
  have epoch : ∀ s u, e3 ≤ s → u ≤ T → RoundEpoch σ s u → Φ u < Φ s := by
    intro s u h3 h4 hu
    have hsu := hu.1
    obtain ⟨i, hi⟩ := waiting_revStep3 n m col (p s) hr.twice (hr.inj s) fun h => hno s (by omega) (by omega)
      (Or.inl ⟨h.1, fun τ f hf => by
        rw [hS n m col τ f (p s) (hr.inj s) (led s (by omega) (by omega)).ring.circle hf]; exact h.2 τ f hf⟩)
    obtain ⟨r, hsr, hru, hir⟩ := hu.2 i
    have ex : ∃ v, s ≤ v ∧ v < u ∧ p (v + 1) ≠ p v := by
      by_contra h
      push Not at h
      have e : ∀ v, s ≤ v → v ≤ u → p v = p s := fun v hv => by
        induction v, hv using Nat.le_induction with
        | base => exact fun _ => rfl
        | succ v h1 ih => exact fun h2 => (h v h1 (by omega)).trans (ih (by omega))
      obtain ⟨f, hf, e1⟩ := hS.step hr (led r (by omega) (by omega)).ring
      refine hi (σ r) f hf hir ?_
      have e2 := e r hsr hru.le
      rw [e2] at e1
      rw [← e1, e (r + 1) (by omega) hru]
    obtain ⟨v, v1, v2, v3⟩ := ex
    exact (mono (v + 1) u (by omega) v2 h4).trans_lt
      (((one v (by omega) (by omega)).2 v3).trans_le (mono s v h3 v1 (by omega)))
  have key : ∀ k s, e3 ≤ s → EpochsBetween σ k s T → k ≤ Φ s := by
    intro k
    induction k with
    | zero => intro s _ _; exact Nat.zero_le _
    | succ k ih =>
      rintro s hs ⟨v, hv, hrest⟩
      have h1 := epoch s v hs hrest.le hv
      have h2 := ih v (hs.trans hv.1) hrest
      omega
  have h1 := key _ e3 le_rfl hT
  have h2 : Φ e3 < 12 * n := pot_lt (by
    have h2 : insert a (insert b (body a b)) ⊆ Finset.univ := Finset.subset_univ _
    have h3 := Finset.card_le_card h2
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem] at h3
    · rwa [Finset.card_univ, Fintype.card_fin] at h3
    · exact fun h => (mem_body.1 h).2 rfl
    · rw [Finset.mem_insert]
      rintro (h | h)
      · exact L0.ring.diam.ne h
      · exact (mem_body.1 h).1 rfl)
  omega

end Time

/-! ## Codes after a state without a leader -/

section After

open Classical

variable {n m : ℕ} {p q β : Config n} {col : Fin n → Fin m} {a b r i j : Fin n} {σ : Set (Fin n)} {s : Fin n → ℝ} {R : View m}
  {χ : Choice}

/-- Robot `i` commands, if anything, a plain slot, and shows no quiet code. -/
def Pl (R : View m) (p : Config n) (a b i : Fin n) : Prop :=
  ¬ R.Quiet (R.code (pl m p a b i)) ∧ ∀ x t, t < R.M → R.code (pl m p a b i) = R.mv x t → R.Plain t

theorem pl_zero (h : R.code (pl m p a b i) = 0) : Pl R p a b i := by
  unfold Pl
  rw [h]
  exact ⟨fun h => absurd h.1 (by norm_num), fun x t _ h' => absurd h' (by have := mv_ge (E := R) x t; omega)⟩

/-- **The states of a run after a state without a leader**, before the goal: no leader; or robot `r` is inside after a wrong dive, and the
others are where they were right after it (`β`) or have shifted; or stage 3; or a leader with codes of the kind `Hon`. -/
inductive Kp (R : View m) (col : Fin n → Fin m) (a b : Fin n) (p : Config n) : Prop
  | none (H : Ring p a b) (hG : Grid3 col p) (hn : ∀ x ∈ body a b, ¬ R.Arc (pl m p a b x))
  | dive (β : Config n) (r : Fin n) (C : FiveUnled.Base R col β a b r) (I : FiveUnled.Ins β p a b r)
      (old : ∀ j ∈ body a b, j ≠ r → (side (pl m β a b j) = 1 ∨ side (pl m β a b j) = -1) ∧
        ((R.Arc (pl m β a b j) ∧ Pl R β a b j) ∨ 0 < R.idx (pl m β a b j)))
  | stage (S : FiveUnled.Stg m p a b) (hP : ∀ j ∈ body a b, R.Arc (pl m p a b j) → Pl R p a b j)
  | lead (L : Lead R p a b) (h : Hon R (Nr R col) (body a b) (Sh R p a b))

variable (M : FiveLed.Nums R col a b)
include M

theorem num_of : FiveUnled.Num R col a b := ⟨⟨(col a).pos, M.tw, M.two, M.ends, M.hn, M.hk⟩, M.hr⟩

omit M in
/-- Codes that are not quiet and name plain slots are of the kind `Hon`. -/
theorem hon_of (h : ∀ j ∈ body a b, R.Arc (pl m p a b j) → Pl R p a b j) : Hon R (Nr R col) (body a b) (Sh R p a b) :=
  ⟨fun l hl hL _ t ha => (h l hl hL).2 _ t ha.2.2.2.1 ha.2.2.2.2, fun l hl hL hq => absurd hq (h l hl hL).1⟩

/-- **A new leader names a plain slot.** -/
theorem new_plain (H : Ring p a b) (hp : Function.Injective p) (hG : Grid3 col p)
    (hn : ∀ x ∈ body a b, ¬ R.Arc (pl m p a b x)) (hs : ∀ i, s i = 1 ∨ s i = -1) (hq : q = revStep3 n m col σ s p)
    (hi : i ∈ body a b) (hA : R.Arc (pl m q a b i))
    (hsg : FiveUnled.Sig R (pl m p a b) col (body a b) i) :
    ∀ x t, t < R.M → R.code (pl m q a b i) = R.mv x t → R.Plain t := by
  have hm : 0 < m := (col a).pos
  have hGB := ((num_of M).gridB H hp).1 hG
  have W := M.wd H hp hGB
  obtain ⟨ia, ib⟩ := mem_body.1 hi
  have F := M.fr H hp (hs i) hi
  have hN : TwoGrid.NoH (numV n m) (unitOf (ThreeGrid.hat m p a b) a b) a b := by
    rw [FiveUnled.pl_hat H.diam]
    refine FiveUnled.noH_grid hm fun j hj => ?_
    rw [arc_num (num_of M).numV, idx_num (num_of M).numV]; exact hGB.2 j hj
  obtain ⟨hqa, hqb⟩ := ThreeGrid.ends_stay M.tw M.two hs hp H hN hq
  have eq : pl m q a b i = cp (numV n m) (p a) (p b) (q i) := by unfold pl; rw [hqa, hqb]
  have hne : q i ≠ p i := fun e => hn i hi (by rw [eq, e] at hA; exact hA)
  have hσ : i ∈ σ := by by_contra h; exact hne (by rw [hq]; exact ite_eq_right h)
  obtain ⟨g, hg, d1, d2, -, d4⟩ := FiveUnled.mid_any (m := m) (t := s i) H hp M.tw (hs i) ia ib
  rw [← show q i = Revised.destOf revisedThree col (s i) p i by rw [hq]; exact ite_eq_left hσ] at d1 d2 d4
  have e0 : act3 (rv (pl m p a b) col (s i) i) g = unled3 (rv (pl m p a b) col (s i) i) g := by
    rw [act3_grid W.hm (F.hk ▸ W.two) (F.gridOK W), ite_eq_right (by rw [F.me]; exact fun h => hn i hi (F.arc.1 h)),
      ite_eq_right fun h => by obtain ⟨j, j1, -, j3⟩ := F.arcs_ne.1 h; exact hn j j1 j3]
  have low : ∀ two : Prop, act3 (rv (pl m p a b) col (s i) i) g = .go (cmd2 (rv (pl m p a b) col (s i) i) two) →
      pl m q a b i = refl (s i) (cmd2 (rv (pl m p a b) col (s i) i) two) := fun two h => by
    rw [eq]
    obtain ⟨a', b', -, HR⟩ := id F.rd
    refine d2 _ h ?_
    rcases HR.cmd2_spec hm two with h' | h'
    · rw [h']
      exact low_refl (hs i) ⟨(M.world H hp).onC i, (M.world H hp).below i ia ib⟩
    · exact target_neg h'.2.1
  have fin : ∀ two : Prop, act3 (rv (pl m p a b) col (s i) i) g = .go (cmd2 (rv (pl m p a b) col (s i) i) two) →
      ∀ x t, t < R.M → R.code (pl m q a b i) = R.mv x t → R.Plain t := fun two h x t ht hc => by
    rw [low two h] at hc
    obtain ⟨-, -, -, -, -, h6, -⟩ := (cmd_fr F W M.ends M.fit two).1 x t ht hc
    exact h6
  unfold unled3 at e0
  split_ifs at e0 with c1 c2 c3
  · obtain ⟨k1, k2, k3⟩ := (FiveUnled.legit_iff W M.ends hn F hg hi).1 c1
    exact absurd k2 (hsg.bad k1 k3)
  · exact absurd (d1 e0) hne
  · exact absurd (d1 e0) hne
  · exact fin _ e0

/-- **From a state without a leader**: the goal, or one of the states of `Kp`. -/
theorem none_step (H : Ring p a b) (hG : Grid3 col p) (hn : ∀ x ∈ body a b, ¬ R.Arc (pl m p a b x))
    (hp : Function.Injective p) (hqi : Function.Injective q) (hs : ∀ i, s i = 1 ∨ s i = -1)
    (hq : q = revStep3 n m col σ s p) : Last3 col p ∨ Kp R col a b q := by
  have M' := num_of M
  have hm : 0 < m := (col a).pos
  have hGB := (M'.gridB H hp).1 hG
  have W := M.wd H hp hGB
  by_cases hend : (∀ j ∈ body a b, R.Sorted (pl m p a b j, col j)) ∧ FiveUnled.Mk R (pl m p a b) (body a b)
  · exact Or.inl (fin_last M H hp hGB ⟨hn, fun j hj _ => hend.1 j hj, hend.2⟩)
  right
  obtain ⟨⟨qa, qb⟩, act⟩ := FiveUnled.first_round M' H hp hG hn hend hs hq
  have same : ∀ {j}, q j = p j → pl m q a b j = pl m p a b j := fun e => by unfold pl; rw [qa, qb, e]
  have hpl : ∀ j ∈ body a b, (q j = p j ∨ (FiveUnled.Sig R (pl m p a b) col (body a b) j ∧
      FiveUnled.Sgn R (pl m p a b) col (body a b) j (pl m q a b j))) → R.Arc (pl m q a b j) →
      ∀ x t, t < R.M → R.code (pl m q a b j) = R.mv x t → R.Plain t := fun j hj h hA => by
    rcases h with h | h
    · rw [same h] at hA; exact absurd hA (hn j hj)
    · exact new_plain M H hp hG hn hs hq hj hA h.1
  by_cases hdv : ∃ r ∈ body a b, FiveUnled.Dv R (pl m p a b) col (body a b) r ∧
      q r = ThreeInside.diveTo m (p a) (p b) (p r) (Finset.univ.image p) ((R.sect (R.idx (pl m p a b r)) : ℝ) / R.k)
  · obtain ⟨r, hrB, hrD, hrT⟩ := hdv
    have oth : ∀ j ∈ body a b, j ≠ r → q j = p j ∨ (FiveUnled.Sig R (pl m p a b) col (body a b) j ∧
        FiveUnled.Sgn R (pl m p a b) col (body a b) j (pl m q a b j)) := fun j hj hjr => by
      rcases act j hj with h | h | ⟨h, -⟩
      · exact Or.inl h
      · exact Or.inr h
      · exact absurd (hrD.others j hj hjr) h.self
    have D : FiveUnled.Dived R col p q a b r := ⟨M', H, hp, hG, hn, ⟨qa, qb⟩, hrD, hrT, oth⟩
    refine .dive q r (D.base hqi) ⟨⟨rfl, rfl, rfl⟩, fun j _ _ => Or.inl rfl⟩ fun j hj hjr => ?_
    rcases oth j hj hjr with h | h
    · rw [same h]
      exact ⟨W.side_pm hj (hn j hj), Or.inr ((hGB.2 j hj).resolve_left (hn j hj))⟩
    · exact ⟨h.2.half, Or.inl ⟨h.2.arc, fun hqu => (h.2.quiet hqu).2.1 hrD.marked, hpl j hj (Or.inr h) h.2.arc⟩⟩
  have act' : ∀ j ∈ body a b, q j = p j ∨ (FiveUnled.Sig R (pl m p a b) col (body a b) j ∧
      FiveUnled.Sgn R (pl m p a b) col (body a b) j (pl m q a b j)) := fun j hj => by
    rcases act j hj with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact absurd ⟨j, hj, h⟩ hdv
  by_cases hne : q = p
  · rw [hne]; exact .none H hG hn
  have hcirc := FiveUnled.first_circle M' H hp hqi hG hn qa qb hne act'
  by_cases hGq : Grid3 col q
  · have hrq : Ring q a b := by
      have hlow : ∀ j ∈ body a b, Low (pl m q a b j) := fun j hj => by
        rcases act' j hj with h | h
        · rw [same h]; exact ⟨(M.world H hp).onC j, (M.world H hp).below j (mem_body.1 hj).1 (mem_body.1 hj).2⟩
        · exact h.2.low
      refine ring_next H qa qb fun j ja jb => low_of_cp (D := numV n m) hm H.diam.left H.diam.radius_pos.ne' ?_
      have := hlow j (mem_body.2 ⟨ja, jb⟩)
      unfold pl at this; rwa [qa, qb] at this
    have hGqB := (M'.gridB hrq hqi).1 hGq
    by_cases hex : ∃ l ∈ body a b, R.Arc (pl m q a b l)
    · refine .lead ⟨hrq, hGqB, hex⟩ ⟨fun l hl hL j t ha => ?_, fun l hl hL hqu => ?_⟩
      · exact hpl l hl (act' l hl) hL _ t ha.2.2.2.1 ha.2.2.2.2
      · have hl' := (act' l hl).resolve_left fun h => hn l hl (by rw [← same h]; exact hL)
        obtain ⟨c1, c2, -⟩ := hl'.2.quiet hqu
        have m0 : ∀ j ∈ body a b, ¬ R.Arc (pl m q a b j) → R.mark (R.idx (pl m q a b j)) = 0 := fun j hj hjA => by
          have h := (act' j hj).resolve_right fun h => hjA h.2.arc
          rw [same h]
          by_contra h'
          exact c2 ⟨j, hj, Nat.pos_of_ne_zero h'⟩
        exact ⟨fun _ j hj hjA => Or.inl (m0 j hj hjA), fun o _ _ _ => ⟨Or.inl c1, fun j hj hjA _ => m0 j hj hjA⟩⟩
    · push Not at hex
      exact .none hrq hGq hex
  · rcases hcirc with h | ⟨Ex, E⟩
    · exact absurd h.1.2.1 hGq
    · refine .stage E.stg fun j hj hA => ⟨?_, hpl j hj (act' j hj) hA⟩
      have := E.stg.quiet j hj (by rw [arc_num M'.numV]; exact hA)
      rwa [code_num M'.numV] at this

omit M in
/-- A place at no rational multiple of `π` is not in the middle column. -/
theorem irr_side (hm : 0 < m) {A B y : P} (hab : A 0 < B 0) (h : OnCirc A B y ∧ y 1 < A 1)
    (hi : ¬ ∃ t : ℚ, (Program.unit A B y).2 = -Real.sin (t * Real.pi)) :
    side (cp (numV n m) A B y) = 1 ∨ side (cp (numV n m) A B y) = -1 := by
  obtain ⟨h1, h2⟩ := FiveUnled.chart_side (n := n) hm hab h
  rcases lt_trichotomy (y 0 - midX A B) 0 with h3 | h3 | h3
  · exact Or.inr (h2.2 h3)
  · exfalso
    refine hi ⟨1 / 2, ?_⟩
    have e1 : (Program.unit A B y).1 = 0 := by
      show (y 0 - midX A B) / radius A B = 0
      rw [h3, zero_div]
    have e2 : (Program.unit A B y).1 ^ 2 + (Program.unit A B y).2 ^ 2 = 1 := (unit_onC hab).2 h.1
    have e3 := (unit_neg hab).2 h.2
    rw [e1] at e2
    have e4 : ((1 / 2 : ℚ) : ℝ) * Real.pi = Real.pi / 2 := by push_cast; ring
    rw [e4, Real.sin_pi_div_two]
    nlinarith
  · exact Or.inl (h1.2 h3)

/-- **Robot `r` comes down**: then stage 3 begins, with codes that name plain slots. -/
theorem land_stage (C : FiveUnled.Base R col β a b r) (I : FiveUnled.Ins β p a b r) (hqe : q a = β a ∧ q b = β b)
    (old : ∀ j ∈ body a b, j ≠ r → (side (pl m β a b j) = 1 ∨ side (pl m β a b j) = -1) ∧
        ((R.Arc (pl m β a b j) ∧ Pl R β a b j) ∨ 0 < R.idx (pl m β a b j)))
    (hst : ∀ j ∈ body a b, j ≠ r → q j = β j ∨ FiveUnled.Sl β q a b r j) (hL : FiveUnled.Shf p a b r (-1) (q r)) :
    FiveUnled.Stg m q a b ∧ ∀ j ∈ body a b, R.Arc (pl m q a b j) → Pl R q a b j := by
  have hm : 0 < m := (col a).pos
  have hRn := (num_of M).numV
  have H := C.sit.diam
  have hab := H.left
  have eq : ∀ j, pl m q a b j = cp (numV n m) (β a) (β b) (q j) := fun j => by unfold pl; rw [hqe.1, hqe.2]
  -- an old place, or one at no rational multiple of `π`
  have cases : ∀ j ∈ body a b, (OnCirc (β a) (β b) (q j) ∧ q j 1 < β a 1) ∧ ((j ≠ r ∧ pl m q a b j = pl m β a b j) ∨
      ¬ ∃ t : ℚ, (Program.unit (β a) (β b) (q j)).2 = -Real.sin (t * Real.pi)) := fun j hj => by
    obtain ⟨ja, jb⟩ := mem_body.1 hj
    by_cases hjr : j = r
    · obtain ⟨l1, l2, l3, -⟩ := hL
      rw [I.ends.1, I.ends.2.1] at l1 l3
      rw [I.ends.1] at l2
      rw [hjr]; exact ⟨⟨l1, l2⟩, Or.inr l3⟩
    · rcases hst j hj hjr with h | h
      · exact ⟨by rw [h]; exact ⟨C.sit.on j ja jb hjr, (H.below j ja jb).1⟩, Or.inl ⟨hjr, by rw [eq, h]; rfl⟩⟩
      · exact ⟨h.1, Or.inr h.2.1⟩
  have hD : Diam q a b := ⟨by rw [hqe.1, hqe.2]; exact H.level, by rw [hqe.1, hqe.2]; exact hab, fun j ja jb => by
    rw [hqe.1, hqe.2]
    have h := (cases j (mem_body.2 ⟨ja, jb⟩)).1
    exact ⟨h.2, le_of_eq h.1⟩⟩
  have hR : Ring q a b := ⟨hD, fun j => by
    show OnC (Program.unit (q a) (q b) (q j))
    rw [unit_onC hD.left]
    obtain ⟨ca, cb⟩ := circ_ends (q := q) hD.level
    by_cases ja : j = a
    · rw [ja]; exact ca
    by_cases jb : j = b
    · rw [jb]; exact cb
    rw [hqe.1, hqe.2]; exact (cases j (mem_body.2 ⟨ja, jb⟩)).1.1⟩
  have irr : ∀ j ∈ body a b, (¬ ∃ t : ℚ, (Program.unit (β a) (β b) (q j)).2 = -Real.sin (t * Real.pi)) →
      (∀ e : ℝ, (e = 1 ∨ e = -1) → pl m q a b j ≠ heirPt (numV n m) e) ∧ R.code (pl m q a b j) = 0 := fun j hj h => by
    rw [eq, ← code_num hRn]
    exact (FiveUnled.irr_facts hm hab (cases j hj).1 h).2
  have hP : ∀ j ∈ body a b, R.Arc (pl m q a b j) → Pl R q a b j := fun j hj hA => by
    rcases (cases j hj).2 with ⟨hjr, h⟩ | h
    · rcases (old j hj hjr).2 with h' | h'
      · unfold Pl; rw [h]; exact h'.2
      · rw [h] at hA; rw [idx_of_arc hA] at h'; exact absurd h' (lt_irrefl _)
    · exact pl_zero (irr j hj h).2
  refine ⟨⟨hR, fun j ja jb e he h1 => ?_, fun j hj => ?_, fun j hj hA => ?_⟩, hP⟩
  · have hj := mem_body.2 ⟨ja, jb⟩
    rcases (cases j hj).2 with ⟨hjr, h⟩ | h
    · have h3 : (pl m β a b j).2 = (heirPt (numV n m) 1).2 := by rw [← h, h1, heir_snd, heir_snd]
      rcases (old j hj hjr).2 with h' | h'
      · exact not_arc_heir hm h3 (by rw [arc_num hRn]; exact h'.1)
      · rw [← idx_num hRn, ThreeWaiting.heir_idx hm h3] at h'; exact lt_irrefl _ h'
    · exact (irr j hj h).1 e he h1
  · rcases (cases j hj).2 with ⟨hjr, h⟩ | h
    · show side (pl m q a b j) = 1 ∨ side (pl m q a b j) = -1
      rw [h]; exact (old j hj hjr).1
    · show side (pl m q a b j) = 1 ∨ side (pl m q a b j) = -1
      rw [eq]; exact irr_side hm hab (cases j hj).1 h
  · rw [arc_num hRn] at hA
    rw [code_num hRn]; exact (hP j hj hA).1

/-- **One round of the fifth revision after a state without a leader.** -/
theorem kp_step (hχ : Chooser χ) (h : Kp R col a b p) (hp : Function.Injective p) (hqi : Function.Injective q)
    (hs : ∀ i, s i = 1 ∨ s i = -1) (hq : q = step5 χ n m col σ s p) : Last3 col p ∨ Last3 col q ∨ Kp R col a b q := by
  have M' := num_of M
  have circ : Ring p a b → q = revStep3 n m col σ s p := fun H => by
    rw [hq, onCircle_step5 χ n m col σ s p hp H.circle hs]
  have lead : Lead R p a b → Hon R (Nr R col) (body a b) (Sh R p a b) → Last3 col q ∨ Kp R col a b q := fun L h =>
    (hon_round M L hp hqi hs (circ L.ring) h).symm.imp_right fun h => .lead h.1 h.2
  cases h with
  | none H hG hn => exact (none_step M H hG hn hp hqi hs (circ H)).imp_right Or.inr
  | lead L h => exact Or.inr (lead L h)
  | dive β r C I old =>
    obtain ⟨he, h1, h2, -, -⟩ := C.next M'.fix hχ I hp hs hq
    rcases h2 with h2 | h2
    · exact Or.inr (Or.inr (.dive β r C ⟨⟨he.1, he.2, h2.trans I.ends.2.2⟩, h1⟩ old))
    · obtain ⟨k1, k2⟩ := land_stage M C I he old h1 h2
      exact Or.inr (Or.inr (.stage k1 k2))
  | stage S hP =>
    by_cases hG : Grid3 col p
    · by_cases hex : ∃ l ∈ body a b, R.Arc (pl m p a b l)
      · exact Or.inr (lead ⟨S.ring, (M'.gridB S.ring hp).1 hG, hex⟩ (hon_of hP))
      · push Not at hex
        exact (none_step M S.ring hG hex hp hqi hs (circ S.ring)).imp_right Or.inr
    · obtain ⟨k1, X, -, k2, k3, k4⟩ := FiveUnled.stage_round M.tw M.two hs hp S hG (circ S.ring)
      refine Or.inr (Or.inr (.stage k1 fun j hj hA => ?_))
      by_cases h0 : R.code (pl m q a b j) = 0
      · exact pl_zero h0
      have hS : FiveUnled.Shows m q a b j := ⟨by rw [arc_num M'.numV]; exact hA, by rw [code_num M'.numV]; exact h0⟩
      rcases k3 j hj fun h => (k2 j hj h).2.1 hS with h | h
      · have := hP j hj (by rw [← h]; exact hA)
        unfold Pl at this ⊢; rw [h]; exact this
      · rw [idx_of_arc hS.1] at h; exact absurd h (Nat.succ_ne_zero _).symm

end After

/-! ## Lemma 5 -/

section Main

open Classical

variable {n m : ℕ} {col : Fin n → Fin m} {a b : Fin n} {R : View m} {St : StepRule} {σ : RoundSchedule (Fin n)}
  {p : ℕ → Config n} {t u : ℕ} {χ : Choice}

/-- A grid state with ends of one colour, in the words of this file. -/
theorem start_of {q : Config n} (h : Grid5 n m col q) (htw : Twice col) (hq : Function.Injective q) :
    ∃ (a b : Fin n) (R : View m), FiveLed.Nums R col a b ∧ Ring q a b := by
  obtain ⟨h2, hG, hE⟩ := h
  obtain ⟨a, b, H, hC, -⟩ := hG
  obtain ⟨R, M⟩ := FiveUnled.exists_num ⟨H, hC⟩ hq htw h2 ((sameExt_iff H).1 hE.1)
  exact ⟨a, b, R, ⟨htw, h2, M.fix.ends, M.fix.n_eq, M.fix.k_eq, M.rk⟩, H, hC⟩

/-- Leaders in the view of a robot and in the common places. -/
theorem lead_pl (M : FiveLed.Nums R col a b) {q : Config n} (H : Ring q a b) (hq : Function.Injective q) {i : Fin n}
    (ha : i ≠ a) (hb : i ≠ b) : IsLead col q i ↔ R.Arc (pl m q a b i) := by
  rw [(FiveUnled.lead_iff H hq M.tw ha hb).1, arc_num (num_of M).numV]

/-- **From the grid points the leaders are lost within `15 n` epochs**, whatever they show, for every step rule that is the third
revision on a full semicircle. -/
theorem grid_unled (hS : OnCircle3 St) : LeadsTo St 15 Grid5 fun n m col p => Goal5 St n m col p ∨ Unled5 n m col p := by
  intro n m col σ p hr t T hA hT
  obtain ⟨a, b, R, M, H⟩ := start_of hA hr.twice (hr.inj t)
  have hn : 0 < n := a.pos
  have M' := num_of M
  have hG := (M'.gridB H (hr.inj t)).1 hA.2.1
  have unl : ∀ v, Ring (p v) a b → GridB R (pl m (p v) a b) (body a b) → (∀ l ∈ body a b, ¬ R.Arc (pl m (p v) a b l)) →
      Unled5 n m col (p v) := fun v h1 h2 h3 => by
    have hG3 := (M'.gridB h1 (hr.inj v)).2 h2
    refine ⟨⟨M.two, hG3, (ThreeGrid.gw_sameExt3 h1 ?_ M.ends).1⟩, a, b, h1.diam, fun i ia ib h => h3 i (mem_body.2 ⟨ia, ib⟩)
      ((lead_pl M h1 (hr.inj v) ia ib).1 h)⟩
    rw [FiveUnled.pl_hat h1.diam]; exact (FiveUnled.grid_pl h1 (hr.inj v) M.tw).1 hG3
  by_cases hex : ∃ l ∈ body a b, R.Arc (pl m (p t) a b l)
  · obtain ⟨u, u1, u2, h | ⟨h1, h2, h3, -⟩⟩ := lead_gone hS hr M ⟨H, hG, hex⟩ (hT.mono (show 12 * n + 3 ≤ 15 * n by omega))
    · exact ⟨u, u1, u2, Or.inl (Or.inl h)⟩
    · exact ⟨u, u1, u2, Or.inr (unl u h1 h2 h3)⟩
  · push Not at hex
    exact ⟨t, le_rfl, hT.le, Or.inr (unl t H hG hex)⟩

/-- The second part of Lemma 5 with true codes in the goal, for every such rule. -/
theorem staleTrue_circle (hS : OnCircle3 St) : StaleTrue St 15 :=
  (grid_unled hS).imp (fun _ _ _ _ h => h) fun _ _ _ _ h => h.imp_right Or.inr

/-- **After a state without a leader** every later state before the goal is one of `Kp`. -/
theorem kp_run (hχ : Chooser χ) (hr : Run (step5 χ) col σ p) (M : FiveLed.Nums R col a b) (h : Kp R col a b (p t)) {v : ℕ}
    (hv : t ≤ v) : (∃ g, t ≤ g ∧ g ≤ v ∧ Last3 col (p g)) ∨ Kp R col a b (p v) := by
  induction v, hv using Nat.le_induction with
  | base => exact Or.inr h
  | succ v hv ih =>
    rcases ih with ⟨g, g1, g2, g3⟩ | ih
    · exact Or.inl ⟨g, g1, by omega, g3⟩
    obtain ⟨s, hs, e⟩ := hr.step v
    rcases kp_step M hχ ih (hr.inj v) (hr.inj (v + 1)) hs e with h | h | h
    · exact Or.inl ⟨v, hv, by omega, h⟩
    · exact Or.inl ⟨v + 1, by omega, le_rfl, h⟩
    · exact Or.inr h

/-- A state of `Kp` that is on the grid with a leader has codes of the kind `Hon`. -/
theorem kp_lead (M : FiveLed.Nums R col a b) {q : Config n} (hq : Function.Injective q) (h : Kp R col a b q) (hL : Led5 n m col q) :
    Lead R q a b ∧ Hon R (Nr R col) (body a b) (Sh R q a b) := by
  obtain ⟨⟨-, hG, -⟩, a', b', H, ⟨i, ia, ib, hi⟩, -⟩ := hL
  have hRing : ∀ {c d : Fin n}, Diam q c d → Ring q c d := fun {c d} hD => by
    obtain ⟨c', d', H', hC, -⟩ := id hG
    obtain ⟨rfl, rfl⟩ := ThreeSectors.diam_unique hD H'
    exact ⟨H', hC⟩
  have fin : Ring q a b → Lead R q a b := fun hR => by
    obtain ⟨rfl, rfl⟩ := ThreeSectors.diam_unique hR.diam H
    exact ⟨hR, ((num_of M).gridB hR hq).1 hG, i, mem_body.2 ⟨ia, ib⟩, (lead_pl M hR hq ia ib).1 hi⟩
  cases h with
  | none hR _ hn => obtain ⟨-, -, l, hl, hA⟩ := fin hR; exact absurd hA (hn l hl)
  | dive β r C I =>
    have S := C.sit_of I hq
    exact absurd (onCirc_of_onC S.diam ((hRing S.diam).onC r)) S.off
  | stage S hP => exact ⟨fin S.ring, hon_of hP⟩
  | lead L h => exact ⟨L, h⟩

/-- **From codes of the kind `Hon` the goal is reached** within `12 n + 3` epochs, for every step rule that is the third revision on
a full semicircle. -/
theorem hon_ends (hS : OnCircle3 St) (hr : Run St col σ p) (M : FiveLed.Nums R col a b) (L : Lead R (p t) a b)
    (h : Hon R (Nr R col) (body a b) (Sh R (p t) a b)) {T : ℕ} (hT : EpochsBetween σ (12 * n + 3) t T) :
    ∃ u, t ≤ u ∧ u ≤ T ∧ Goal5 St n m col (p u) := by
  obtain ⟨u, u1, u2, hD | ⟨-, -, h3, h4⟩⟩ := lead_gone hS hr M L hT
  · exact ⟨u, u1, u2, Or.inl hD⟩
  have key : ∀ v, t ≤ v → v ≤ u → (∃ g, t ≤ g ∧ g ≤ v ∧ Last3 col (p g)) ∨
      (Lead R (p v) a b ∧ Hon R (Nr R col) (body a b) (Sh R (p v) a b)) := fun v hv => by
    induction v, hv using Nat.le_induction with
    | base => exact fun _ => Or.inr ⟨L, h⟩
    | succ v hv ih =>
      intro hvu
      rcases ih (by omega) with ⟨g, g1, g2, g3⟩ | ⟨k1, k2⟩
      · exact Or.inl ⟨g, g1, by omega, g3⟩
      obtain ⟨s, hs, e⟩ := hS.step hr k1.ring
      rcases hon_round M k1 (hr.inj v) (hr.inj (v + 1)) hs e k2 with k | k
      · exact Or.inr k
      · exact Or.inl ⟨v + 1, by omega, le_rfl, k⟩
  rcases key u u1 le_rfl with ⟨g, g1, g2, g3⟩ | ⟨⟨-, -, l, l1, l2⟩, -⟩
  · exact ⟨g, g1, g2.trans u2, Or.inr ⟨M.two, g3⟩⟩
  · exact absurd l2 (h3 l l1)

/-- **Lemma 5 (p. 21) for the fifth revision**, for every choice of the free places: from the grid points, with ends of one colour, the
end phase or the final configuration is reached within `90 n` epochs. -/
theorem lemma5R_step5 (hχ : Chooser χ) : Lemma5R (step5 χ) 90 := by
  intro n m col σ p hr t T hA hT
  have hS := onCircle_step5 χ
  rw [show 90 * n = 15 * n + 60 * n + 15 * n by ring] at hT
  obtain ⟨v, hv, hT1⟩ := Counting.epochsBetween_split hT
  obtain ⟨w, hw, hT2⟩ := Counting.epochsBetween_split hv
  have hvT := hT1.le
  have hwv := hT2.le
  obtain ⟨u, u1, u2, h | hU⟩ := grid_unled hS n m col σ p hr t w hA hw
  · exact ⟨u, u1, by omega, h⟩
  obtain ⟨a, b, R, M, H⟩ := start_of hU.1 hr.twice (hr.inj u)
  have hn : 0 < n := a.pos
  have hK : Kp R col a b (p u) := .none H hU.1.2.1 fun x hx hA => by
    obtain ⟨-, a', b', H', h⟩ := hU
    obtain ⟨rfl, rfl⟩ := ThreeSectors.diam_unique H.diam H'
    obtain ⟨xa, xb⟩ := mem_body.1 hx
    exact h x xa xb ((lead_pl M H (hr.inj u) xa xb).2 hA)
  have hle : 20 * (Psi5 col (p u) + 1) ≤ 60 * n := by have := psi_le col (p u); omega
  obtain ⟨x, x1, x2, h | hL⟩ := unled_ends (FiveUnled.unledDrops5 χ hχ) hr _ u v le_rfl hU ((epochsBetween_start u2 hT2).mono hle)
  · exact ⟨x, by omega, by omega, h⟩
  rcases kp_run hχ hr M hK x1 with ⟨g, g1, g2, g3⟩ | hK
  · exact ⟨g, by omega, by omega, Or.inr ⟨M.two, g3⟩⟩
  obtain ⟨k1, k2⟩ := kp_lead M (hr.inj x) hK hL
  obtain ⟨y, y1, y2, y3⟩ := hon_ends hS hr M k1 k2 ((epochsBetween_start x2 hT1).mono (show 12 * n + 3 ≤ 15 * n by omega))
  exact ⟨y, by omega, y2, y3⟩

/-- **`LedEnds5`, the first part of Lemma 5 (p. 21) for our revised program**, for every choice of the free places. -/
theorem ledEnds5 : RevisedFive.LedEnds5 90 := fun _ hχ n m col σ p hr t T hA hT =>
  lemma5R_step5 hχ n m col σ p hr t T hA.1 hT

theorem exists_ledEnds5 : ∃ c, RevisedFive.LedEnds5 c := ⟨90, ledEnds5⟩

end Main

end

end MobilityMatters.Survey.Separation.Opaque.FiveLemma5
