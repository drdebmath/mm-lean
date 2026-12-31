module

public import MobilityMatters.Survey.Separation.Opaque.Counting
public import MobilityMatters.Survey.Separation.Opaque.ThreeWaiting

@[expose] public section

/-!
# Separation of opaque robots in SSYNC: `Lemma5R` in three statements, and what a dive and a new mark are

Hub task #7038, on **our** revised programs, never the algorithm as printed, for [Pyati2026Separation], Theorem 1, p. 23,
and Lemma 5, p. 21 (arXiv version 2510.22434; the journal version was not read).  This file holds the part of the task that
names no rule on top of the protocol `RevisedThree.act3`, so that a next revision can import it alone.  The part on the
fourth revision, the tests and the hand argument are in `Opaque/FourSectors.lean`.

| source | Lean name | status |
|---|---|---|
| when the protocol dives | `jump_legit` | PROVED for `act3`, hypotheses: grid state of the view, two colours in sight, the palette is not empty |
| on the grid only one robot can dive wrongly; it is not lower than any other, and its sector is smaller than the number of its colour | `dive_wrong` | PROVED for `act3`, hypotheses: `Wd` (all on the semicircle, on the grid), ends of one colour, every colour that has to go inside is on two robots between the ends |
| "new marks come only from a quiet leader" (`RevisedFour`, by hand) | `new_mark` | PROVED IN A CORRECTED FORM for `act3`: or from a command that names this slot; hypotheses: all on the semicircle, grid state, two colours in sight |
| a grid point is at a rational multiple of `π` | `rat_of_idx` | PROVED, hypotheses: the palette is not empty, the place is on the semicircle |
| grid states with a leader that can be trusted, and without a leader; the potential | `Led5`, `Unled5`, `Psi5` | DEFINED |
| three statements | `LedEnds`, `StaleEnds`, `UnledDrops` | STATED ONLY, for any step rule |
| all wrong dives together are linear | `unled_ends` | PROVED (CONDITIONAL: `UnledDrops St c`) |
| Lemma 5, p. 21, third form, from the three | `lemma5R_of_stages` | PROVED (the implication only), for any step rule |

No survey row is booked.
-/

namespace MobilityMatters.Survey.Separation.Opaque.FourStates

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
open MobilityMatters.Survey.Separation.Opaque.ThreeWaiting (Fr Wd act3_grid)

noncomputable section

/-! ## What the protocol does, in one view (no rule on top of it is named) -/

section Protocol

open Classical

variable {m : ℕ} {E : View m} {g : Prop}

/-- **When a robot dives.**  Its view is legal, nobody is a leader, it takes its sector to be one that has to go inside,
and it is not lower than any other robot in sight that has to. -/
theorem jump_legit (hm : 0 < m) (hk : 1 < E.k) (hG : E.GridOK) {r : ℝ} (h : act3 E g = .jump r) :
    Legit3 E g ∧ ¬ E.Arc E.me ∧ E.arcs = ∅ ∧ E.MeU ∧ (∀ o ∈ E.U, o.1.2 ≤ E.me.2) ∧
      r = (E.sect (E.idx E.me) : ℝ) / E.k := by
  rw [act3_grid hm hk hG] at h
  by_cases h1 : E.Arc E.me
  · rw [ite_eq_left h1] at h
    unfold lead3 leadTwo3 leadOne3 at h
    split_ifs at h
  rw [ite_eq_right h1] at h
  by_cases h2 : E.arcs.Nonempty
  · rw [ite_eq_left h2] at h
    unfold follow3 at h
    split_ifs at h
  rw [ite_eq_right h2] at h
  unfold unled3 at h
  by_cases h3 : Legit3 E g
  · rw [ite_eq_left h3] at h
    unfold goIn3 at h
    split_ifs at h with h4
    exact ⟨h3, h1, Finset.not_nonempty_iff_eq_empty.1 h2, h4.1, h4.2, (Act.jump.inj h).symm⟩
  · rw [ite_eq_right h3] at h
    split_ifs at h

/-- A place of the signalling arc is no marked slot. -/
theorem mark_arc {u : ℝ × ℝ} (h : E.Arc u) : E.mark (E.idx u) = 0 := by
  rw [idx_of_arc h]; unfold View.mark; rw [ite_eq_right fun h => absurd h.1 (by norm_num)]

/-- A free plain slot is no marked one. -/
theorem mark_free (hm : 0 < m) {j : ℕ} (hj : 1 ≤ j) (hj' : j ≤ m) (e : ℝ) :
    E.mark (E.idx (E.grid e (E.freeSlot e j))) = 0 := by
  have hn : 0 < E.n := Nat.succ_pos _
  obtain ⟨t, t1, t2, h, -⟩ := free_spec (E := E) hm hj hj' e
  obtain ⟨h1, h2, h3⟩ := slot_facts (E := E) hj hj' t1 (by omega)
  rw [h, idx_grid e h1 h2]
  unfold View.mark; rw [ite_eq_right fun h4 => ?_]
  rw [h3] at h4; omega

/-- The signalling procedure never ends on a marked slot. -/
theorem mark_cmd {n : ℕ} {w : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {B : Finset (Fin n)} {a b i : Fin n}
    (H : Reads E w col B a b i) (hm : 0 < m) (two : Prop) (h0 : E.mark (E.idx (w i)) = 0) :
    E.mark (E.idx (cmd2 E two)) = 0 := by
  rcases H.cmd2_spec hm two with h | h
  · rw [h]; exact h0
  · exact mark_arc h.1

/-- **Where new marks come from.**  On the grid, with everybody on the semicircle, a robot goes to a marked slot only if a
leader in sight shows a quiet code, or if it obeys a command that names this very slot.  The second case is not in
the sentence of `Opaque/RevisedFour.lean` ("new marks are made only for a quiet leader"): a command of the program names
a plain slot, but the code that a leader shows at the start may name any slot. -/
theorem new_mark {n : ℕ} {w : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {B : Finset (Fin n)} {a b i : Fin n}
    (H : Reads E w col B a b i) (hm : 0 < m) (hk : 1 < E.k) (hG : E.GridOK) {u : ℝ × ℝ} (h : act3 E g = .go u)
    (hu : 0 < E.mark (E.idx u)) : (u = w i) ∨ (∃ o ∈ E.arcs, E.Quiet (E.code o.1)) ∨
      ∃ t, E.Told2 t ∧ u = E.grid (side E.me) t := by
  by_contra hc
  obtain ⟨c0, c1, c2⟩ : u ≠ w i ∧ (¬ ∃ o ∈ E.arcs, E.Quiet (E.code o.1)) ∧
      ¬ ∃ t, E.Told2 t ∧ u = E.grid (side E.me) t := by
    refine ⟨fun h => hc (Or.inl h), fun h => hc (Or.inr (Or.inl h)), fun h => hc (Or.inr (Or.inr h))⟩
  -- the signalling procedure
  have cmd : ∀ two, u ≠ cmd2 E two := fun two e => by
    rcases H.cmd2_spec hm two with h' | h'
    · exact c0 (e.trans h')
    · rw [e, mark_arc h'.1] at hu; exact lt_irrefl _ hu
  have pt : ∀ e : ℝ, (e = 1 ∨ e = -1) → ∀ c < E.G, u ≠ E.codePt e c := fun e he c hc e' => by
    rw [e', mark_arc (arc_codePt hm he hc)] at hu; exact lt_irrefl _ hu
  have hkm := k_le E
  rw [act3_grid hm hk hG] at h
  by_cases h1 : E.Arc E.me
  · rw [ite_eq_left h1] at h
    -- one of two leaders is not at the lowest point
    have hs : E.arcs.Nonempty → side E.me = 1 ∨ side E.me = -1 := fun hne => by
      refine InnerPoint.side_pm fun h0 => ?_
      rcases hG.1 with ⟨-, h2 | ⟨o, -, h2⟩⟩ | ⟨h2, -⟩
      · exact hne.ne_empty h2
      · rw [side_zero.2 h0] at h2; norm_num at h2
      · exact h2 h1
    unfold lead3 at h
    split_ifs at h with h2 h3 h4 h5 h6
    · exact cmd _ (Act.go.inj h).symm
    · rcases H.nothing_spec hm (hs h3.1) with h' | h'
      · exact c0 ((Act.go.inj h).symm.trans h')
      · rw [← Act.go.inj h, mark_arc h'.1] at hu; exact lt_irrefl _ hu
    · rw [← Act.go.inj h, mark_free hm le_rfl hm] at hu; exact lt_irrefl _ hu
    · unfold leadTwo3 at h
      rw [dite_eq_left (show ∃ o, o ∈ E.arcs from h6)] at h
      have hr := rank_bounds (Finset.mem_filter.1 (Finset.mem_filter.1 h6.choose_spec).1).1
      have hr2 : 1 + E.rank h6.choose.2 < 2 + m := lt_of_le_of_lt (Nat.add_le_add_left (hr.2.trans hkm) 1) (by omega)
      split_ifs at h with h7
      · exact c1 ⟨_, h6.choose_spec, by omega, h7.2.1.trans (by omega)⟩
      · exact pt _ (hs h6) _ (Reads.small_lt_G hr2) (Act.go.inj h).symm
    · unfold leadOne3 at h
      split_ifs at h with h7 h8
      · obtain ⟨h9, o, -, -, h10⟩ := Nat.find_spec h8
        have h11 := h10 ▸ mark_bounds (E := E) (x := E.idx o.1) (h10 ▸ h9)
        rw [← Act.go.inj h, mark_free hm h9 (h11.trans hkm)] at hu; exact lt_irrefl _ hu
      · exact pt _ (InnerPoint.ownSide_pm _) _ (Reads.small_lt_G (by omega)) (Act.go.inj h).symm
    · exact cmd _ (Act.go.inj h).symm
  rw [ite_eq_right h1] at h
  by_cases h2 : E.arcs.Nonempty
  · rw [ite_eq_left h2] at h
    unfold follow3 at h
    split_ifs at h with h3 h4 h5 h6 h7 h8 <;> try (cases h; done)
    · rw [← Act.go.inj h, ThreeWaiting.heir_idx hm (by rw [heir_snd, heir_snd])] at hu
      exact absurd hu (by unfold View.mark; norm_num)
    · rw [← Act.go.inj h, ThreeWaiting.heir_idx hm (by rw [heir_snd, heir_snd])] at hu
      exact absurd hu (by unfold View.mark; norm_num)
    · exact c2 ⟨_, Nat.find_spec h3, (Act.go.inj h).symm⟩
    all_goals
      obtain ⟨o, ho⟩ := h2
      refine c1 ⟨o, ho, ?_⟩
      have h9 := (by assumption : Legit3 E g ∧ _).1.2.2.2
      rw [ite_eq_left (Or.inr ⟨o, ho⟩)] at h9
      exact h9.2.2.1 o ho
  · rw [ite_eq_right h2] at h
    unfold unled3 goIn3 at h
    split_ifs at h
    exact cmd _ (Act.go.inj h).symm

end Protocol

/-! ## What a wrong dive is -/

section World

open Classical

variable {n m : ℕ} {R : View m} {w : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {B : Finset (Fin n)} {a b : Fin n}

theorem sect_mono {x y : ℕ} (h : R.sect x < R.sect y) : x < y := by
  by_contra h'
  unfold View.sect at h
  have := Nat.div_le_div_right (c := 2 * R.n) (Nat.sub_le_sub_right (not_lt.1 h') 1)
  omega

/-- **The structure of a dive on the grid**, ends of one colour and no leader in sight of the diver `i`.  All others are
sorted, somebody is marked, the radius is the sector of `i`, and nobody is higher than `i`.  And if the dive is wrong, i.e.
`i` is not sorted itself, then its sector is smaller than the number of its colour.  So `i` is the only robot at a wrong
place; and wherever it packs in sector 1 afterwards, it is still not sorted. -/
theorem dive_wrong (W : Wd R w col B a b) (hab : col a = col b) {E : View m} {s : ℝ} {i : Fin n}
    (F : Fr R w col B a b E s i) (hi : i ∈ B)
    (tw : ∀ j ∈ B, R.rank (col j) < R.k → ∃ j' ∈ B, j' ≠ j ∧ col j' = col j) {g : Prop} {r : ℝ}
    (h : act3 E g = .jump r) :
    g ∧ (∀ j ∈ B, ¬ R.Arc (w j)) ∧ r = (R.sect (R.idx (w i)) : ℝ) / R.k ∧ (∀ j ∈ B, j ≠ i → R.Sorted (w j, col j)) ∧
      (∃ j ∈ B, 0 < R.mark (R.idx (w j))) ∧ (∀ j ∈ B, (w j).2 ≤ (w i).2) ∧
      (¬ R.Sorted (w i, col i) → R.sect (R.idx (w i)) < R.rank (col i)) := by
  have hm := W.hm
  obtain ⟨hL, hA, hN, hU, hT, hr⟩ := jump_legit hm (F.hk ▸ W.two) (F.gridOK W) h
  rw [F.me] at hA hr
  have hAi : ¬ R.Arc (w i) := fun h => hA (F.arc.2 h)
  have hAj : ∀ j ∈ B, ¬ R.Arc (w j) := fun j hj hj' => by
    by_cases e : j = i
    · rw [e] at hj'; exact hAi hj'
    · exact (Finset.nonempty_iff_ne_empty.1 (F.arcs_ne.2 ⟨j, hj, e, hj'⟩)) hN
  have hS := (F.othersOK W hab).1 hL.1
  have hS' : ∀ j ∈ B, j ≠ i → R.Sorted (w j, col j) := fun j hj hji => hS j hj hji (hAj j hj)
  have hx : ∀ j ∈ B, 0 < R.idx (w j) := fun j hj => (W.grid.2 j hj).resolve_left (hAj j hj)
  -- the sector of the diver
  have hsi : R.sect (R.idx (w i)) < R.k := by
    have := hU.2
    rwa [F.me, F.idx, F.sect, F.hk] at this
  -- a smaller index is a higher place
  have low : ∀ j ∈ B, R.sect (R.idx (w i)) < R.sect (R.idx (w j)) → (w j).2 < (w i).2 := fun j hj hlt => by
    have h1 := grid_lt (D := R) hm 1 1 (sect_mono hlt) (idx_spec (hx j hj)).1.le
    rwa [grid_snd, grid_snd, ← (idx_spec (hx j hj)).2, ← (idx_spec (hx i hi)).2] at h1
  have low' : ∀ j ∈ B, R.sect (R.idx (w j)) < R.sect (R.idx (w i)) → (w i).2 < (w j).2 := fun j hj hlt => by
    have h1 := grid_lt (D := R) hm 1 1 (sect_mono hlt) (idx_spec (hx i hi)).1.le
    rwa [grid_snd, grid_snd, ← (idx_spec (hx j hj)).2, ← (idx_spec (hx i hi)).2] at h1
  have top : ∀ j ∈ B, j ≠ i → R.rank (col j) < R.k → (w j).2 ≤ (w i).2 := fun j hj hji hlt => by
    have h1 := hT (refl s (w j), col j) (Finset.mem_filter.2 ⟨F.onW.2 ⟨j, hj, hji, hAj j hj, rfl⟩, by
      rw [F.rk hab, F.hk]; exact hlt⟩)
    rwa [F.me] at h1
  refine ⟨hL.2.2.1, hAj, by rw [hr, F.idx, F.sect, F.hk], hS', ?_, fun j hj => ?_, fun hns => ?_⟩
  · -- somebody is marked
    have h1 := hL.2.2.2
    rw [ite_eq_right (by rw [F.me, hN]; rintro (h | h); exacts [hA h, Finset.not_nonempty_empty h])] at h1
    rcases h1 with h1 | h1 | ⟨o, ho, h1⟩ | ⟨-, h1⟩
    · exact absurd F.inner h1.ne_empty
    · exact absurd hU.1.1 h1
    · obtain ⟨j, hj, -, -, rfl⟩ := F.onW.1 ho
      rw [F.idx, F.mark] at h1; exact ⟨j, hj, h1⟩
    · rw [F.me, F.idx, F.mark] at h1; exact ⟨i, hi, h1⟩
  · by_cases e : j = i
    · rw [e]
    by_cases hlt : R.rank (col j) < R.k
    · exact top j hj e hlt
    · refine (low j hj ?_).le
      rw [(hS' j hj e).2]; exact hsi.trans_le (not_lt.1 hlt)
  · -- the smallest number of a colour between the ends is not below the sector of the diver
    obtain ⟨j0, hj0, hlt⟩ := W.low hab
    obtain ⟨j, hj, hmin⟩ := Finset.exists_min_image B (fun j => R.rank (col j)) ⟨j0, hj0⟩
    have hjk := (hmin j0 hj0).trans_lt hlt
    obtain ⟨j', hj', hne, hc⟩ : ∃ j' ∈ B, j' ≠ i ∧ col j' = col j := by
      by_cases e : j = i
      · obtain ⟨j', h1, h2, h3⟩ := tw j hj hjk
        exact ⟨j', h1, e ▸ h2, h3⟩
      · exact ⟨j, hj, e, rfl⟩
    have h1 := (hS' j' hj' hne).2
    simp only at h1
    have h2 : R.sect (R.idx (w i)) ≤ R.rank (col i) := by
      refine le_trans (not_lt.1 fun h3 => ?_) (hmin i hi)
      refine absurd (top j' hj' hne (hc ▸ hjk)) (not_le.2 (low' j' hj' ?_))
      rw [h1, hc]; exact h3
    refine lt_of_le_of_ne h2 fun h3 => hns ⟨?_, h3⟩
    rcases hL.2.1 with h4 | ⟨-, h4⟩ | ⟨h4, -⟩
    · exact absurd (F.me ▸ h4) hA
    · rwa [F.me, F.idx, F.slot] at h4
    · exact absurd hU.1.1 h4

end World

/-! ## Rational heights -/

section Heights

open Classical

variable {m : ℕ} {D : View m} {a b y : P}

/-- A place that the chart shows on a grid point is at a rational multiple of `π`. -/
theorem rat_of_idx (hm : 0 < m) (h : 0 < D.idx (cp D a b y)) (hC : OnC (cp D a b y)) :
    ∃ r : ℚ, (Program.unit a b y).2 = -Real.sin (r * Real.pi) := by
  obtain ⟨h1, h2⟩ := idx_spec h
  obtain ⟨e, he, h3⟩ := eq_polar hC h2
  have h4 : cp D a b y = D.grid e (D.idx (cp D a b y)) := h3
  have hT := (target_bend (D := D) hm (target_grid (E := D) hm he h h1.le)).1
  rw [← h4] at hT
  have h5 : bend (warp D) (cp D a b y) = Program.unit a b y := bend_back hm _
  rw [h5] at hT
  obtain ⟨_, -, r, -, -, h6⟩ := hT
  exact ⟨r, by rw [h6]; simp [polar]⟩

end Heights

/-! ## `Lemma5R` from three statements, for any step rule -/

section Stages

open Classical

variable {n m : ℕ}

/-- The goal of `Lemma5R`. -/
def Goal5 (St : StepRule) : Stage := fun n m col p => Done St n m col p ∨ (TwoColours col ∧ Last3 col p)

/-- The start of `Lemma5R`. -/
def Grid5 : Stage := fun _ _ col p => TwoColours col ∧ Grid3 col p ∧ SameExt3 col p

/-- Robot `i` is a leader. -/
def IsLead (col : Fin n → Fin m) (p : Config n) (i : Fin n) : Prop := (chartOf col p i).Arc (chartOf col p i).me

/-- **What the leader `i` shows is true.**  A command that it shows for a robot of its half names a plain slot of the sector of
that robot.  If its code is quiet, then all others are sorted, no robot of its half is marked (with two leaders), or every
mark is the number of its colour (if it is the only one), and with two leaders the code is `1` or tells the number of the
other one. -/
def Honest5 (col : Fin n → Fin m) (p : Config n) (i : Fin n) : Prop :=
  (∀ x t, t < (chartOf col p i).M → (chartOf col p i).code (chartOf col p i).me = (chartOf col p i).mv x t →
    ∀ o ∈ (chartOf col p i).onW, side o.1 = side (chartOf col p i).me → (chartOf col p i).idx o.1 = x →
      (chartOf col p i).Plain t ∧ (chartOf col p i).sect t = (chartOf col p i).rank o.2) ∧
  ((chartOf col p i).Quiet ((chartOf col p i).code (chartOf col p i).me) → (chartOf col p i).OthersOK ∧
    (∀ o ∈ (chartOf col p i).onW, (chartOf col p i).arcs = ∅ ∨ side o.1 = side (chartOf col p i).me →
      (chartOf col p i).mark ((chartOf col p i).idx o.1) = 0 ∨ ((chartOf col p i).arcs = ∅ ∧
        (chartOf col p i).mark ((chartOf col p i).idx o.1) = (chartOf col p i).rank (col i))) ∧
    ∀ o ∈ (chartOf col p i).arcs, (chartOf col p i).code (chartOf col p i).me = 1 ∨
      (chartOf col p i).code (chartOf col p i).me = 1 + (chartOf col p i).rank o.2)

/-- **A leader that can be trusted**: a grid state with a leader, and no leader shows a quiet code, or all shown codes
are true. -/
def Led5 : Stage := fun n m col p => Grid5 n m col p ∧ ∃ a b, Diam p a b ∧ (∃ i, i ≠ a ∧ i ≠ b ∧ IsLead col p i) ∧
  ((∀ i, i ≠ a → i ≠ b → IsLead col p i → ¬ (chartOf col p i).Quiet ((chartOf col p i).code (chartOf col p i).me)) ∨
    ∀ i, i ≠ a → i ≠ b → IsLead col p i → Honest5 col p i)

/-- A grid state without a leader. -/
def Unled5 : Stage := fun n m col p => Grid5 n m col p ∧ ∃ a b, Diam p a b ∧ ∀ i, i ≠ a → i ≠ b → ¬ IsLead col p i

/-- **The potential between two states without a leader**: the number of marked robots, and of robots that are not on
the grid point of their own rank in their half.  The two ends are not counted: nobody is higher than they are. -/
def Psi5 (col : Fin n → Fin m) (p : Config n) : ℕ :=
  (Finset.univ.filter fun i => (∃ j, p i 1 < p j 1) ∧ 0 < (chartOf col p i).mark ((chartOf col p i).idx (chartOf col p i).me)).card +
  (Finset.univ.filter fun i => (∃ j, p i 1 < p j 1) ∧ (chartOf col p i).idx (chartOf col p i).me ≠
    ((chartOf col p i).half.filter fun o => (chartOf col p i).me.2 < o.1.2).card + 1).card

theorem psi_le (col : Fin n → Fin m) (p : Config n) : Psi5 col p ≤ 2 * n := by
  have h : ∀ A : Finset (Fin n), A.card ≤ n := fun A => (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
  unfold Psi5; exact (Nat.add_le_add (h _) (h _)).trans_eq (two_mul n).symm

/-- **First statement**: with a leader that can be trusted, the goal is reached. -/
def LedEnds (St : StepRule) (c : ℕ) : Prop := LeadsTo St c Led5 (Goal5 St)

/-- **Second statement**: what the leaders of the start show does not matter for long. -/
def StaleEnds (St : StepRule) (c : ℕ) : Prop :=
  LeadsTo St c Grid5 fun n m col p => Goal5 St n m col p ∨ Led5 n m col p ∨ Unled5 n m col p

/-- **Third statement**, the amortised count of the wrong dives: from a state without a leader the goal or a leader that can be
trusted comes within `c (Psi + 1)` epochs, or a state without a leader and with a smaller `Psi` comes within `c` epochs for each
unit by which it is smaller. -/
def UnledDrops (St : StepRule) (c : ℕ) : Prop :=
  ∀ (n m : ℕ) (col : Fin n → Fin m) (σ : RoundSchedule (Fin n)) (p : ℕ → Config n), Run St col σ p → ∀ t,
    Unled5 n m col (p t) → ∃ u, t ≤ u ∧
      (((Goal5 St n m col (p u) ∨ Led5 n m col (p u)) ∧
          ∀ T, EpochsBetween σ (c * (Psi5 col (p t) + 1)) t T → u ≤ T) ∨
        (Unled5 n m col (p u) ∧ Psi5 col (p u) < Psi5 col (p t) ∧
          ∀ T, EpochsBetween σ (c * (Psi5 col (p t) - Psi5 col (p u))) t T → u ≤ T))

/-- **All wrong dives together cost a linear number of epochs**, if each stretch between two states without a leader is
paid by the potential. -/
theorem unled_ends {St : StepRule} {c : ℕ} (h : UnledDrops St c) {n m : ℕ} {col : Fin n → Fin m}
    {σ : RoundSchedule (Fin n)} {p : ℕ → Config n} (hr : Run St col σ p) :
    ∀ N t T, Psi5 col (p t) ≤ N → Unled5 n m col (p t) → EpochsBetween σ (c * (Psi5 col (p t) + 1)) t T →
      ∃ u, t ≤ u ∧ u ≤ T ∧ (Goal5 St n m col (p u) ∨ Led5 n m col (p u)) := by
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

/-- **The assembly**, for any step rule: the three statements give `Lemma5R`, with a constant that is linear in theirs.  It
proves none of them. -/
theorem lemma5R_of_stages {St : StepRule} {c₁ c₂ c₃ : ℕ} (h1 : LedEnds St c₁) (h2 : StaleEnds St c₂)
    (h3 : UnledDrops St c₃) : Lemma5R St (c₂ + 3 * c₃ + c₁) := by
  intro n m col σ p hr t T hA hT
  rw [Nat.add_mul, Nat.add_mul] at hT
  obtain ⟨v, hv, hT1⟩ := Counting.epochsBetween_split hT
  obtain ⟨w, hw, hT2⟩ := Counting.epochsBetween_split hv
  have led : ∀ x, x ≤ v → t ≤ x → Led5 n m col (p x) → ∃ u, t ≤ u ∧ u ≤ T ∧ Goal5 St n m col (p u) := fun x x1 x2 hx => by
    obtain ⟨u, k1, k2, k3⟩ := h1 n m col σ p hr x T hx (epochsBetween_start x1 hT1)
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
    obtain ⟨x, x1, x2, x3 | x3⟩ := unled_ends h3 hr _ u v le_rfl u3 ((epochsBetween_start u2 hT2).mono hle)
    · exact ⟨x, u1.trans x1, x2.trans hvT, x3⟩
    · exact led x x2 (u1.trans x1) x3

end Stages

end

end MobilityMatters.Survey.Separation.Opaque.FourStates
