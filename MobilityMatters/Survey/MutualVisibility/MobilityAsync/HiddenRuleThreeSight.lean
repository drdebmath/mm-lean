module

public import MobilityMatters.Survey.MutualVisibility.MobilityAsync.HiddenRuleThree

@[expose] public section

/-!
# The rule for a hidden robot, third colour table: no hop at the C1 after CZ, and SightKept' from static C1 levels

Hub task 7187, after `HiddenRuleThree.lean` (#7177).  Source of the survey row: [Pramanick2026Mutual], publisher PDF, pp. 470-486;
Theorem 1, p. 486; mobility faults at any time, pp. 472, 474.  **The program is our own; the printed algorithm of
[Pramanick2026Mutual] is not treated here.  No survey row is booked.**

## The attack on `hV`, and why it fails

The risk named in `HiddenRuleThree`: after CN -> C1 a hidden HU robot sees ZG and no VM, VA, VB, hops inside the level C1, and another
robot then takes VA without having seen `c` at the beginning of the level.  The start was replayed exactly (rational numbers, a port
of the table without `old`): `c` (0,0); (2,0), (0,3), (-2,-1) with VB; (3,0), (5,0) with HU behind (2,0); CZ just shown.  Five named
schedules: synchronous; the blocker asleep; both hidden robots asleep; NF and failed hops; one robot a round.  In each run every hidden
hop was decided while `c` showed CZ.  Five runs are no proof; the theorems below are.  The lines of the table that prevent the hop:
1. ZG -> ZF waits while NF, NX, HU or HM is seen (`atCZ_vz`), and `c` leaves CZ only when it sees nothing but ZF and HX.  Every hidden
   robot is seen by a robot that sees `c` (`exists_witness`; the team is not on a line).  So when `c` leaves CZ no robot shows HU or
   HM (`end_cz`).
2. HR, HW, HX return to HU only without ZG, ZF in sight (`noCentre_l`).  Then all robots that saw `c` and that this robot sees show VB
   or VA, and they keep these colours until the end of C1, so the HU robot stays (`inv_after`).

## Status

| source | Lean name | status |
|---|---|---|
| own, any two robots are both seen by a third one | `exists_witness` | PROVED (team not on a line) |
| own, colour runs with stale Looks | `Run3`, `CZPhase` | DEFINED |
| own, the invariant while `c` shows CZ | `inv_cz` | PROVED (hypotheses `CZPhase`, `OldKeeps`) |
| own, colours when `c` leaves CZ | `end_cz` | PROVED (same hypotheses) |
| own, the named risk: no hop at the CN and C1 after CZ | `static_after` | PROVED (same hypotheses): the attack fails |
| own, `hV` for CZ and the CN and C1 after it | `hV_phase` | PROVED (same hypotheses) |
| own, a V colour is new only for a robot that sees C1 | `v_new` | PROVED (`old` gives no V colour) |
| own, `hV` for a run; (ii) SightKept' | `hV_of_static`, `sightKept_of_static` | PROVED (CONDITIONAL: `hC1`, every C1 level is static; for `sightKept_of_static` also `RuleLevels`; and, not proved for the rule: `hold`, `old` gives no V colour; `hcen`, no robot but `c` shows C1; `hcV`, `c` never shows a V colour; `h0`, no V colour at time 0) |
| own, the entry gap of (i), C1 after CZ or CN | `no_new_wait`, with `static_after` | PROVED (hypotheses of `CZPhase`) |
| own, a restart at CZ brings a new robot into sight of `c` | `restart_gain` | PROVED (same hypotheses) |
| own, (iii) in part: at most `N` restarts at CZ | `cz_restarts_le` | PROVED (CONDITIONAL: `CZPhase` for each phase; `hnext`, sight of `c` is kept between the phases) |
| own, (iii) RestartsBounded, `2 N` | `restarts`, `RestartsBounded` | STATED ONLY, a bound for one colour run; not attacked |
| p. 486 Theorem 1, the row | none here | STATED ONLY elsewhere |

What is not shown (flat list):
* that the levels C1 to C4 end in a state as `CZPhase` asks at `A` (robots that see `c` with VB, the others NF, NX, HU, HD, and the
  same for pending Looks);
* `CZPhase.block` and `RuleLevels` for this table (that a hop decided at CZ is a `RuleHop` of the positions at the beginning of CZ);
* `hcen`, `hcV` and `h0` for the runs of the rule (they look routine);
* that a run of the table reaches a `CZPhase` at all (no instance is given);
* `hC1` for the first C1 and for a C1 that follows C2, C3 or C4;
* `OldKeeps` and 'no V colour' for the rule of #7069, which has another colour type (`HiddenRuleDesign`);
* `RestartsBounded`: the attack with losses of sight at C2 to C4 and with chains of restarts was not run; `cz_restarts_le` treats CZ -> C1 only; CN -> C1 and Cj -> C1 are not charged to anything here.  By hand, not
  Lean, for CN -> C1: a robot that shows ZG at CN saw no hidden colour but HD, so every robot that sees an HW robot shows VB and
  waits; the HW robot then sees VB and no VA and takes HD, which it keeps while it does not see `c`.  So one would charge CN -> C1
  to a new HD robot; HR and HX, and HD robots that come to see `c`, are still to be treated;
* (i) as a statement on whole runs; (iv) ThreeHops; the program over the model and the assembly.
-/

namespace MobilityMatters.Survey.MutualVisibility.MobilityAsync.HiddenRuleThree

open MobilityMatters.Assemble.Plane MobilityMatters.Plane
open MobilityMatters.Survey.MutualVisibility.MobilityAsync.HiddenRuleTwo
open MobilityMatters.Survey.MutualVisibility.MobilityAsync.SteeringForced
open MobilityMatters.Survey.MutualVisibility.MobilityAsync.RepairedLayer

/-! ## Groups of colours -/

/-- ZG or ZF. -/
abbrev ColZ (x : Col3) : Prop := x = .zg ∨ x = .zf
/-- The colours of a robot that saw `c` when CZ began, while `c` shows CZ. -/
abbrev ColVZ (x : Col3) : Prop := x = .vb ∨ x = .zg ∨ x = .zf
/-- The colours of a hidden robot that has not started to hop at this CZ. -/
abbrev ColS (x : Col3) : Prop := x = .nf ∨ x = .nx ∨ x = .hu ∨ x = .hd
/-- The colours of a hidden robot during and after its hop, or after it saw that another one hopped. -/
abbrev ColA (x : Col3) : Prop := x = .hm ∨ x = .hr ∨ x = .hw ∨ x = .hx
/-- The hidden colours for which ZG does not wait. -/
abbrev ColK (x : Col3) : Prop := x = .hr ∨ x = .hw ∨ x = .hx ∨ x = .hd
/-- VB or VA. -/
abbrev ColB (x : Col3) : Prop := x = .vb ∨ x = .va
/-- The colours of a robot that saw `c` when CZ began, at the CN and C1 after it. -/
abbrev ColW (x : Col3) : Prop := x = .zf ∨ x = .zg ∨ x = .vb ∨ x = .va
/-- The colours of the other robots at the CN and C1 after CZ. -/
abbrev ColL (x : Col3) : Prop := x = .hr ∨ x = .hw ∨ x = .hx ∨ x = .hd ∨ x = .hu ∨ x = .va

/-- The colours that occur, besides that of the centre, from CZ to the end of the next C1. -/
def plain : Col3 → Bool
  | .vb | .va | .zg | .zf | .nf | .nx | .hu | .hm | .hr | .hw | .hx | .hd => true
  | _ => false

attribute [local simp] ColZ ColVZ ColS ColA ColK ColB ColW ColL IsV3

theorem ColS.not_A {x : Col3} (h : ColS x) (h' : ColA x) : False := by
  rcases h with rfl | rfl | rfl | rfl <;> simp at h'

theorem ColK.cases {x : Col3} (h : ColK x) : x = .hd ∨ (x = .hr ∨ x = .hw ∨ x = .hx) := by
  rcases h with rfl | rfl | rfl | rfl <;> simp

theorem ColA.cases {x : Col3} (h : ColA x) (h' : x ≠ .hm) : x = .hr ∨ x = .hw ∨ x = .hx := h.resolve_left h'

theorem ColK.of_A {x : Col3} (h : ColA x) (h' : x ≠ .hm) : ColK x := by
  rcases h.resolve_left h' with rfl | rfl | rfl <;> simp

/-! ## The table, line by line -/

section Rule

variable {old : Col3 → Finset Col3 → Col3 × Hop3} {x y₀ : Col3} {S : Finset Col3}

theorem not_free (h : ∀ y ∈ S, plain y = true ∨ y = y₀) (h0 : isFree y₀ = false) :
    ¬ ((∃ y ∈ S, isFree y = true) ∧ hopping x = false) := by
  rintro ⟨⟨y, hy, hf⟩, -⟩
  rcases h y hy with h | rfl
  · cases y <;> simp [plain, isFree] at h hf
  · simp [h0] at hf

theorem cen_plain (h : ∀ y ∈ S, plain y = true) : cen S = none := by
  have n : ∀ y, plain y = false → y ∉ S := fun y hy hm => by simp [h y hm] at hy
  simp [cen, n .ce rfl, n .cn rfl, n .cz rfl, n (.c 3) rfl, n (.c 2) rfl, n (.c 1) rfl, n (.c 0) rfl, n .cm rfl]

theorem not_mem_of_plain (h : ∀ y ∈ S, plain y = true ∨ y = y₀) (y : Col3) (hy : plain y = false) (hn : y ≠ y₀) :
    y ∉ S := fun hm => by
  rcases h y hm with h | h
  · simp [h] at hy
  · exact hn h

theorem rule_none (hx : isOld x = false) (h : ∀ y ∈ S, plain y = true) :
    robotRule old x S = noCentre old x S := by
  unfold robotRule
  rw [ite_eq_right (not_free (y₀ := .cz) (fun y hy => Or.inl (h y hy)) rfl), hx, cen_plain h]
  simp only [Bool.false_eq_true, ite_false]

theorem rule_cz (hx : isOld x = false) (h : ∀ y ∈ S, plain y = true ∨ y = .cz) (h0 : Col3.cz ∈ S) :
    robotRule old x S = atCZ x S := by
  have n := not_mem_of_plain h
  have e : cen S = some .cz := by simp [cen, n .ce rfl (by decide), n .cn rfl (by decide), h0]
  unfold robotRule
  rw [ite_eq_right (not_free h rfl), hx, e]
  simp only [Bool.false_eq_true, ite_false]

theorem rule_cn (hx : isOld x = false) (h : ∀ y ∈ S, plain y = true ∨ y = .cn) (h0 : Col3.cn ∈ S) :
    robotRule old x S = atCN x S := by
  have n := not_mem_of_plain h
  have e : cen S = some .cn := by simp [cen, n .ce rfl (by decide), h0]
  unfold robotRule
  rw [ite_eq_right (not_free h rfl), hx, e]
  simp only [Bool.false_eq_true, ite_false]

theorem rule_c0 (hx : isOld x = false) (h : ∀ y ∈ S, plain y = true ∨ y = .c 0) (h0 : Col3.c 0 ∈ S) :
    robotRule old x S = atC 0 x S := by
  have n := not_mem_of_plain h
  have e : cen S = some (.c 0) := by
    simp [cen, n .ce rfl (by decide), n .cn rfl (by decide), n .cz rfl (by decide), n (.c 3) rfl (by decide),
      n (.c 2) rfl (by decide), n (.c 1) rfl (by decide), h0]
  unfold robotRule
  rw [ite_eq_right (not_free h rfl), hx, e]
  simp only [Bool.false_eq_true, ite_false]

/-- CZ seen by a robot with VB, ZG, ZF: ZF is taken only if no NF, NX, HU, HM is seen. -/
theorem atCZ_vz (hx : ColVZ x) : ColVZ (atCZ x S).1 ∧ (ColZ x → ColZ (atCZ x S).1) ∧ (x = .zf → (atCZ x S).1 = .zf) ∧
    ((atCZ x S).1 = .zf → x = .zf ∨ ∀ y ∈ S, y ≠ .nf ∧ y ≠ .nx ∧ y ≠ .hu ∧ y ≠ .hm) := by
  rcases hx with rfl | rfl | rfl
  · simp [atCZ]
  · simp only [atCZ]
    split_ifs with q
    · simp
    · refine ⟨by simp, by simp, by simp, fun _ => Or.inr fun y hy => ⟨?_, ?_, ?_, ?_⟩⟩ <;> rintro rfl <;> tauto
  · simp [atCZ]

theorem atCZ_a (hx : ColA x) : ColA (atCZ x S).1 ∧ (atCZ x S).1 ≠ .hm := by
  rcases hx with rfl | rfl | rfl | rfl <;> simp [atCZ]

/-- No centre in sight, before the hop: a robot starts (HM) or gives way (HR) only if it sees no VM, VA, VB. -/
theorem noCentre_s (hold : ∀ x, x = .nf ∨ x = .nx → zz S → (old x S).1 = .nf ∨ (old x S).1 = .nx)
    (hx : ColS x) (hb : back S ∨ zz S) :
    (ColS (noCentre old x S).1 ∨ (((noCentre old x S).1 = .hr ∨ (noCentre old x S).1 = .hm) ∧ ¬ back S)) ∧
      (x = .hd → (noCentre old x S).1 = .hd) := by
  rcases hx with rfl | rfl | rfl | rfl
  · simp only [noCentre]
    split_ifs with b
    · simp
    · rcases hold .nf (Or.inl rfl) (hb.resolve_left b) with e | e <;> simp [e]
  · simp only [noCentre]
    split_ifs with b
    · simp
    · rcases hold .nx (Or.inr rfl) (hb.resolve_left b) with e | e <;> simp [e]
  · simp only [noCentre]
    split_ifs with b d
    · simp
    · exact ⟨Or.inr ⟨Or.inl rfl, fun q => b (Or.inr q)⟩, by simp⟩
    · exact ⟨Or.inr ⟨Or.inr rfl, fun q => b (Or.inr q)⟩, by simp⟩
  · simp [noCentre, isOld]

/-- No centre in sight, after the hop: with ZG or ZF in sight nobody returns to HU. -/
theorem noCentre_a (hx : ColA x) (hz : zz S) : ColA (noCentre old x S).1 ∧ (noCentre old x S).1 ≠ .hm := by
  have n : ¬ (back S ∧ ¬ zz S) := fun q => q.2 hz
  rcases hx with rfl | rfl | rfl | rfl <;> simp only [noCentre]
  · simp
  all_goals rw [ite_eq_right n]; simp

theorem atCN_w (hx : ColW x) : ColW (atCN x S).1 ∧ (ColB x → ColB (atCN x S).1) := by
  rcases hx with rfl | rfl | rfl | rfl <;> simp only [atCN] <;> (try split_ifs) <;> simp

theorem atC0_w (hx : ColW x) : ColW (atC 0 x S).1 ∧ (ColB x → ColB (atC 0 x S).1) := by
  rcases hx with rfl | rfl | rfl | rfl <;> simp [atC, done3]
  split_ifs <;> simp

theorem atCN_l (hx : ColL x) : (atCN x S).1 = x := by
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem atC0_l (hx : ColL x) : (atC 0 x S).1 = .va := by
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [atC, done3]

/-- No centre in sight, at CN and C1: a robot returns to HU only if it sees no ZG, ZF; and nobody starts to hop. -/
theorem noCentre_l (hx : ColL x) (hu : x = .hu → back S) :
    ColL (noCentre old x S).1 ∧ ((noCentre old x S).1 = .hu → x = .hu ∨ ¬ zz S) ∧ ((noCentre old x S).1 = .va → x = .va) ∧
      ((noCentre old x S).1 = .hr ∨ (noCentre old x S).1 = .hw ∨ (noCentre old x S).1 = .hx →
        x = .hr ∨ x = .hw ∨ x = .hx) := by
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  · simp only [noCentre]
    split_ifs with q
    · exact ⟨by simp, fun _ => Or.inr q.2, by simp, by simp⟩
    · simp
  · simp only [noCentre]
    split_ifs with q
    · exact ⟨by simp, fun _ => Or.inr q.2, by simp, by simp⟩
    · simp
    · simp
  · simp only [noCentre]
    split_ifs with q
    · exact ⟨by simp, fun _ => Or.inr q.2, by simp, by simp⟩
    · simp
  · simp [noCentre, isOld]
  · simp only [noCentre]
    rw [ite_eq_left (Or.inr (hu rfl))]
    simp
  · simp [noCentre, isOld]

/-- **A V colour is new only for a robot that sees C1.** -/
theorem v_new (hold : ∀ x S, ¬ IsV3 (old x S).1) (h : IsV3 (robotRule old x S).1) :
    IsV3 x ∨ cen S = some (.c 0) := by
  by_cases hx : IsV3 x
  · exact Or.inl hx
  refine Or.inr ?_
  unfold robotRule at h
  split_ifs at h with h1 h2
  · simp at h
  · exact absurd h (hold _ _)
  · rcases hcs : cen S with _ | (_ | j | _ | _ | _) <;> rw [hcs] at h <;> (try dsimp only at h)
    · exfalso
      cases x <;> simp only [noCentre, isOld, ite_true, ite_false, Bool.false_eq_true] at h <;> (try split_ifs at h) <;>
        first | exact hold _ _ h | exact hx h | simp at h
    · exact absurd h hx
    · by_cases hj : j = 0
      · rw [hj]
      · exfalso
        have j0 : 0 < (j : ℕ) := Nat.pos_of_ne_zero fun e => hj (Fin.ext e)
        unfold atC at h
        by_cases a : x = done3 j
        · rcases done3_cases j with e | e <;> exact hx (by rw [a, e]; simp)
        by_cases b : x = done3 (j - 1)
        · rcases done3_cases (j - 1) with e | e <;> exact hx (by rw [b, e]; simp)
        by_cases v : x = .vm
        · exact hx (Or.inl v)
        rw [ite_eq_right a, ite_eq_right (fun q => b q.2), ite_eq_right (fun q => j0.ne' q.1), ite_eq_left ⟨j0, v⟩] at h
        simp at h
    · exfalso; cases x <;> simp only [atCZ] at h <;> (try split_ifs at h) <;> first | exact hx h | (refine hx ?_; simp; done) | simp at h
    · exfalso; cases x <;> simp only [atCN] at h <;> (try split_ifs at h) <;> first | exact hx h | (refine hx ?_; simp)
    · exact absurd h hx

theorem mem_of_cen_c0 (h : cen S = some (.c 0)) : Col3.c 0 ∈ S := by
  unfold cen at h
  split_ifs at h <;> first | assumption | simp at h

end Rule

/-! ## Geometry -/

section Geometry

variable {k : ℕ}

theorem sees_swap {s : Config k} {i j : Fin k} (h : SeesOpaque s i j) : SeesOpaque s j i := fun l h1 h2 => by
  rw [openSegment_symm]; exact h l h2 h1

/-- **The witness**: in a team that is not on a line, any two robots `p`, `c` are both seen by a third robot, namely one that is
nearest to the line `p c` among the robots off this line. -/
theorem exists_witness {s : Config k} (hs : Function.Injective s) (hN : NonLinear s) {p c : Fin k} (hpc : p ≠ c) :
    ∃ g, g ≠ c ∧ g ≠ p ∧ SeesOpaque s g c ∧ SeesOpaque s p g := by
  classical
  let T : Finset (Fin k) := Finset.univ.filter fun l => cr (s p) (s c) (s l) ≠ 0
  have hT : T.Nonempty := by
    obtain ⟨l, hl⟩ := exists_off_line hN (hs.ne hpc)
    exact ⟨l, by simpa [T] using hl⟩
  obtain ⟨g, hg, hmin⟩ := T.exists_min_image (fun l => |cr (s p) (s c) (s l)|) hT
  simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hg hmin
  have key : ∀ y, cr (s p) (s c) (s y) = 0 → SeesOpaque s g y := fun y hy m _ _ hm => by
    rw [openSegment_eq_image'] at hm
    obtain ⟨θ, ⟨t0, t1⟩, e⟩ := hm
    have e' : s m = s g + θ • (s y - s g) := e.symm
    have h1 : cr (s p) (s c) (s m) = (1 - θ) * cr (s p) (s c) (s g) + θ * cr (s p) (s c) (s y) := by
      rw [e']
      simp only [cr, wedge, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; ring
    rw [hy, mul_zero, add_zero] at h1
    have h2 := hmin m (by rw [h1]; exact mul_ne_zero (by linarith) hg)
    rw [h1, abs_mul, abs_of_pos (by linarith : (0 : ℝ) < 1 - θ)] at h2
    nlinarith [abs_pos.2 hg]
  have z1 : cr (s p) (s c) (s p) = 0 := by simp [cr, wedge]
  have z2 : cr (s p) (s c) (s c) = 0 := by simp only [cr, wedge]; ring
  exact ⟨g, fun e => hg (e ▸ z2), fun e => hg (e ▸ z1), key c z2, sees_swap (key p z1)⟩

/-- A hidden robot stays hidden as long as itself, `c`, and the robots that see `c` do not move. -/
theorem hidden_static {s s' : Config k} (hs : Function.Injective s) {p c : Fin k} (hpc : p ≠ c)
    (h : ¬ SeesOpaque s p c) (hp : s' p = s p) (hV : ∀ i, i = c ∨ SeesOpaque s i c → s' i = s i) :
    ¬ SeesOpaque s' p c := by
  intro h'
  obtain ⟨l, hl, hsee, r, r0, r1, e⟩ := exists_seen s (hs.ne hpc.symm)
  have hlc : l ≠ c := fun q => hl (by rw [q])
  have hlp : l ≠ p := fun q => h (sees_swap (q ▸ hsee))
  have r2 : r < 1 := lt_of_le_of_ne r1 fun q => hlp (hs (by rw [q, one_smul] at e; exact sub_left_injective e))
  refine h' l hlp hlc ?_
  rw [hV l (Or.inr (sees_swap hsee)), hp, hV c (Or.inl rfl), openSegment_symm, openSegment_eq_image']
  exact ⟨r, ⟨r0, r2⟩, by simp only [← e]; abel⟩

end Geometry

/-! ## Runs with stale Looks -/

section Runs

variable {k : ℕ}

open scoped Classical in
/-- The colours of the other robots that robot `i` sees. -/
noncomputable def view (p : Config k) (x : Fin k → Col3) (i : Fin k) : Finset Col3 :=
  (Finset.univ.filter fun j => j ≠ i ∧ SeesOpaque p i j).image x

theorem mem_view {p : Config k} {x : Fin k → Col3} {i : Fin k} {y : Col3} :
    y ∈ view p x i ↔ ∃ j, j ≠ i ∧ SeesOpaque p i j ∧ x j = y := by
  simp [view, and_assoc]

/-- **A run of the third table, as far as colours go**, with stale Looks: at each time a robot keeps its colour, or it takes the
colour that `robotRule` (for `c`: `centreRule`) gives for a Look at some earlier time since which its colour has not changed.  Only
robots with a hop colour move.  Where they move to is not fixed here. -/
structure Run3 (old : Col3 → Finset Col3 → Col3 × Hop3) (pos : ℕ → Config k) (col : ℕ → Fin k → Col3)
    (c : Fin k) : Prop where
  inj : ∀ t, Function.Injective (pos t)
  move : ∀ t i, hopping (col t i) = false → pos (t + 1) i = pos t i
  robot : ∀ t i, i ≠ c → col (t + 1) i = col t i ∨ ∃ ℓ ≤ t, (∀ u, ℓ ≤ u → u ≤ t → col u i = col t i) ∧
    col (t + 1) i = (robotRule old (col t i) (view (pos ℓ) (col ℓ) i)).1
  centre : ∀ t, col (t + 1) c = col t c ∨ ∃ nf, ∃ ℓ ≤ t, (∀ u, ℓ ≤ u → u ≤ t → col u c = col t c) ∧
    col (t + 1) c = (centreRule nf (col t c) (view (pos ℓ) (col ℓ) c)).1

/-- **A CZ phase and what follows it.**  `c` shows CZ exactly from `A` to `L`, then CN or C1 up to `E`.  At `A` the robots that see
`c` show VB, the others NF, NX, HU or HD, and the Looks still pending at `A` lead to colours of the same kind.  `block`: no hop puts
a robot between two others (the geometric part of `RuleLevel`). -/
structure CZPhase (old : Col3 → Finset Col3 → Col3 × Hop3) (pos : ℕ → Config k) (col : ℕ → Fin k → Col3) (c : Fin k)
    (A L E : ℕ) : Prop where
  AL : A ≤ L
  LE : L < E
  cz : ∀ u, A ≤ u → u ≤ L → col u c = .cz
  fresh : ∀ u, u + 1 = A → col u c ≠ .cz
  after : ∀ u, L < u → u ≤ E → col u c = .cn ∨ col u c = .c 0
  seers : ∀ i, i ≠ c → SeesOpaque (pos A) i c → col A i = .vb
  hidden : ∀ i, i ≠ c → ¬ SeesOpaque (pos A) i c → ColS (col A i)
  pend : ∀ ℓ < A, ∀ i, i ≠ c → (∀ u, ℓ ≤ u → u ≤ A → col u i = col A i) →
    (SeesOpaque (pos A) i c → (robotRule old (col A i) (view (pos ℓ) (col ℓ) i)).1 = .vb) ∧
    (¬ SeesOpaque (pos A) i c → ColS (robotRule old (col A i) (view (pos ℓ) (col ℓ) i)).1 ∧
      (col A i = .hd → (robotRule old (col A i) (view (pos ℓ) (col ℓ) i)).1 = .hd))
  block : ∀ t, A ≤ t → t ≤ E → NoNewBlock (pos A) (pos t)
  nonLinear : NonLinear (pos A)

/-- The property of the rule of #7069 used here: NF and NX stay NF or NX while ZG or ZF is in sight. -/
def OldKeeps (old : Col3 → Finset Col3 → Col3 × Hop3) : Prop :=
  ∀ S x, x = .nf ∨ x = .nx → zz S → (old x S).1 = .nf ∨ (old x S).1 = .nx

/-- The invariant of a CZ phase at time `t`. -/
structure InvZ (pos : ℕ → Config k) (col : ℕ → Fin k → Col3) (c : Fin k) (A t : ℕ) : Prop where
  static : ∀ i, i = c ∨ SeesOpaque (pos A) i c → pos t i = pos A i
  v : ∀ i, i ≠ c → SeesOpaque (pos A) i c → ColVZ (col t i)
  mono : ∀ i, i ≠ c → SeesOpaque (pos A) i c → ∀ u, A ≤ u → u ≤ t →
    (ColZ (col u i) → ColZ (col t i)) ∧ (col u i = .zf → col t i = .zf)
  clean : ∀ i, i ≠ c → SeesOpaque (pos A) i c → col t i = .zf → ∃ ℓ, A ≤ ℓ ∧ ℓ ≤ t ∧
    ∀ y ∈ view (pos ℓ) (col ℓ) i, y ≠ .nf ∧ y ≠ .nx ∧ y ≠ .hu ∧ y ≠ .hm
  h : ∀ p, p ≠ c → ¬ SeesOpaque (pos A) p c → ColS (col t p) ∨ ColA (col t p)
  hK : ∀ p, p ≠ c → ¬ SeesOpaque (pos A) p c → ∀ u, A ≤ u → u ≤ t → ColK (col u p) → ColK (col t p)
  e : ∀ p, p ≠ c → ¬ SeesOpaque (pos A) p c → ColA (col t p) → ∀ g, g ≠ c → g ≠ p → SeesOpaque (pos A) g c →
    SeesOpaque (pos A) p g → ColZ (col t g)
  m : ∀ p, p ≠ c → ¬ SeesOpaque (pos A) p c → ColS (col t p) → pos t p = pos A p

variable {old : Col3 → Finset Col3 → Col3 × Hop3} {pos : ℕ → Config k} {col : ℕ → Fin k → Col3} {c : Fin k}
  {A L E : ℕ}

theorem CZPhase.keep (R : Run3 old pos col c) (Z : CZPhase old pos col c A L E) {t : ℕ} (h1 : A ≤ t) (h2 : t ≤ E)
    {i j : Fin k} (h : SeesOpaque (pos A) i j) : SeesOpaque (pos t) i j :=
  sees_of_noNewBlock (R.inj t) (Z.block t h1 h2) h

theorem view_plain {p : Config k} {x : Fin k → Col3} {y₀ : Col3} (i : Fin k) (hp : ∀ j, j ≠ c → plain (x j) = true)
    (hc : x c = y₀) : ∀ y ∈ view p x i, plain y = true ∨ y = y₀ := by
  intro y hy
  obtain ⟨j, -, -, rfl⟩ := mem_view.1 hy
  by_cases hj : j = c
  · exact Or.inr (hj ▸ hc)
  · exact Or.inl (hp j hj)

theorem view_plain' {p : Config k} {x : Fin k → Col3} {i : Fin k} (hp : ∀ j, j ≠ c → plain (x j) = true)
    (hi : ¬ SeesOpaque p i c) : ∀ y ∈ view p x i, plain y = true := by
  intro y hy
  obtain ⟨j, -, hs, rfl⟩ := mem_view.1 hy
  exact hp j fun e => hi (e ▸ hs)

theorem InvZ.pl {t : ℕ} (I : InvZ pos col c A t) (j : Fin k) (hj : j ≠ c) : plain (col t j) = true := by
  by_cases h : SeesOpaque (pos A) j c
  · rcases I.v j hj h with e | e | e <;> rw [e] <;> rfl
  · rcases I.h j hj h with (e | e | e | e) | (e | e | e | e) <;> rw [e] <;> rfl

/-- A Look at CZ by a robot that saw `c` when CZ began. -/
theorem lookV (R : Run3 old pos col c) (Z : CZPhase old pos col c A L E) {ℓ : ℕ} (I : InvZ pos col c A ℓ) (h1 : A ≤ ℓ)
    (h2 : ℓ ≤ L) {i : Fin k} (hi : i ≠ c) (hs : SeesOpaque (pos A) i c) :
    robotRule old (col ℓ i) (view (pos ℓ) (col ℓ) i) = atCZ (col ℓ i) (view (pos ℓ) (col ℓ) i) :=
  rule_cz (by rcases I.v i hi hs with e | e | e <;> rw [e] <;> rfl) (view_plain i I.pl (Z.cz ℓ h1 h2))
    (mem_view.2 ⟨c, hi.symm, Z.keep R h1 (h2.trans Z.LE.le) hs, Z.cz ℓ h1 h2⟩)

/-- A Look at CZ by a robot that did not see `c` when CZ began. -/
theorem lookH (R : Run3 old pos col c) (Z : CZPhase old pos col c A L E) (hold : OldKeeps old) {ℓ : ℕ}
    (I : InvZ pos col c A ℓ) (h1 : A ≤ ℓ) (h2 : ℓ ≤ L) {p : Fin k} (hp : p ≠ c) (hs : ¬ SeesOpaque (pos A) p c)
    {r : Col3} (hr : r = (robotRule old (col ℓ p) (view (pos ℓ) (col ℓ) p)).1) :
    (ColS (col ℓ p) → (ColS r ∨ ((r = .hr ∨ r = .hm) ∧ ∀ g, g ≠ c → g ≠ p → SeesOpaque (pos A) g c →
      SeesOpaque (pos A) p g → ColZ (col ℓ g))) ∧ (col ℓ p = .hd → r = .hd)) ∧
    (ColA (col ℓ p) → ColA r ∧ r ≠ .hm) := by
  have hE : ℓ ≤ E := h2.trans Z.LE.le
  have old0 : isOld (col ℓ p) = false := by
    rcases I.h p hp hs with (e | e | e | e) | (e | e | e | e) <;> rw [e] <;> rfl
  obtain ⟨g, g1, g2, g3, g4⟩ := exists_witness (R.inj A) Z.nonLinear hp
  have hin : ∀ g, g ≠ p → SeesOpaque (pos A) p g → col ℓ g ∈ view (pos ℓ) (col ℓ) p := fun g h h' =>
    mem_view.2 ⟨g, h, Z.keep R h1 hE h', rfl⟩
  have hg := hin g g2 g4
  constructor
  · intro hx
    have hns := hidden_static (R.inj A) hp hs (I.m p hp hs hx) I.static
    rw [rule_none old0 (view_plain' I.pl hns)] at hr
    have hb : back (view (pos ℓ) (col ℓ) p) ∨ zz (view (pos ℓ) (col ℓ) p) := by
      rcases I.v g g1 g3 with e | e | e <;> rw [e] at hg <;> tauto
    obtain ⟨a, b⟩ := noCentre_s (hold _) hx hb
    rw [← hr] at a b
    refine ⟨a.imp_right fun q => ⟨q.1, fun g g1 g2 g3 g4 => ?_⟩, b⟩
    have := hin g g2 g4
    rcases I.v g g1 g3 with e | e
    · rw [e] at this; exact absurd (Or.inr (Or.inr this)) q.2
    · exact e
  · intro hx
    by_cases hc : SeesOpaque (pos ℓ) p c
    · rw [rule_cz old0 (view_plain p I.pl (Z.cz ℓ h1 h2)) (mem_view.2 ⟨c, hp.symm, hc, Z.cz ℓ h1 h2⟩)] at hr
      rw [hr]; exact atCZ_a hx
    · rw [rule_none old0 (view_plain' I.pl hc)] at hr
      rw [hr]
      refine noCentre_a hx ?_
      rcases I.e p hp hs hx g g1 g2 g3 g4 with e | e <;> rw [e] at hg <;> tauto

theorem stepV (R : Run3 old pos col c) (Z : CZPhase old pos col c A L E) {t : ℕ} (h1 : A ≤ t) (h2 : t ≤ L)
    (IH : ∀ u, A ≤ u → u ≤ t → InvZ pos col c A u) {i : Fin k} (hi : i ≠ c) (hs : SeesOpaque (pos A) i c) :
    ColVZ (col (t + 1) i) ∧ (ColZ (col t i) → ColZ (col (t + 1) i)) ∧ (col t i = .zf → col (t + 1) i = .zf) ∧
      (col (t + 1) i = .zf → col t i = .zf ∨ ∃ ℓ, A ≤ ℓ ∧ ℓ ≤ t ∧
        ∀ y ∈ view (pos ℓ) (col ℓ) i, y ≠ .nf ∧ y ≠ .nx ∧ y ≠ .hu ∧ y ≠ .hm) := by
  rcases R.robot t i hi with e | ⟨ℓ, l1, l2, e⟩
  · rw [e]; exact ⟨(IH t h1 le_rfl).v i hi hs, id, id, Or.inl⟩
  · rcases lt_or_ge ℓ A with hl | hl
    · have hA := l2 A hl.le h1
      have := (Z.pend ℓ hl i hi fun u u1 u2 => (l2 u u1 (u2.trans h1)).trans hA.symm).1 hs
      rw [hA, ← e] at this
      have hv := hA.symm.trans (Z.seers i hi hs)
      rw [this, hv]; simp
    · have hx := l2 ℓ le_rfl l1
      rw [← hx, lookV R Z (IH ℓ hl l1) hl (l1.trans h2) hi hs] at e
      obtain ⟨a, b, d, f⟩ := atCZ_vz (S := view (pos ℓ) (col ℓ) i) ((IH ℓ hl l1).v i hi hs)
      rw [← e] at a b d f
      rw [hx] at b d f
      exact ⟨a, b, d, fun q => (f q).imp_right fun q => ⟨ℓ, hl, l1, q⟩⟩

theorem stepH (R : Run3 old pos col c) (Z : CZPhase old pos col c A L E) (hold : OldKeeps old) {t : ℕ} (h1 : A ≤ t)
    (h2 : t ≤ L) (IH : ∀ u, A ≤ u → u ≤ t → InvZ pos col c A u) {p : Fin k} (hp : p ≠ c)
    (hs : ¬ SeesOpaque (pos A) p c) :
    (ColS (col t p) → (ColS (col (t + 1) p) ∨ ((col (t + 1) p = .hr ∨ col (t + 1) p = .hm) ∧ ∀ g, g ≠ c → g ≠ p →
      SeesOpaque (pos A) g c → SeesOpaque (pos A) p g → ColZ (col t g))) ∧ (col t p = .hd → col (t + 1) p = .hd)) ∧
    (ColA (col t p) → ColA (col (t + 1) p) ∧ (col t p = .hm ∨ col (t + 1) p ≠ .hm)) := by
  rcases R.robot t p hp with e | ⟨ℓ, l1, l2, e⟩
  · rw [e]; exact ⟨fun h => ⟨Or.inl h, id⟩, fun h => ⟨h, em _⟩⟩
  · rcases lt_or_ge ℓ A with hl | hl
    · have hA := l2 A hl.le h1
      have := (Z.pend ℓ hl p hp fun u u1 u2 => (l2 u u1 (u2.trans h1)).trans hA.symm).2 hs
      rw [hA, ← e] at this
      have hv := Z.hidden p hp hs
      rw [hA] at hv
      exact ⟨fun _ => ⟨Or.inl this.1, this.2⟩, fun h => (ColS.not_A hv h).elim⟩
    · have hx := l2 ℓ le_rfl l1
      rw [← hx] at e
      obtain ⟨a, b⟩ := lookH R Z hold (IH ℓ hl l1) hl (l1.trans h2) hp hs e
      rw [hx] at a b
      refine ⟨fun h => ⟨(a h).1.imp_right fun q => ⟨q.1, fun g g1 g2 g3 g4 => ?_⟩, (a h).2⟩,
        fun h => ⟨(b h).1, Or.inr (b h).2⟩⟩
      exact ((IH t h1 le_rfl).mono g g1 g3 ℓ hl l1).1 (q.2 g g1 g2 g3 g4)

theorem inv_start (Z : CZPhase old pos col c A L E) : InvZ pos col c A A where
  static _ _ := rfl
  v i hi hs := Or.inl (Z.seers i hi hs)
  mono i _ _ u u1 u2 := by obtain rfl := le_antisymm u1 u2; exact ⟨id, id⟩
  clean i hi hs h := by rw [Z.seers i hi hs] at h; simp at h
  h p hp hs := Or.inl (Z.hidden p hp hs)
  hK p _ _ u u1 u2 := by obtain rfl := le_antisymm u1 u2; exact id
  e p hp hs h := (ColS.not_A (Z.hidden p hp hs) h).elim
  m _ _ _ _ := rfl

theorem inv_step (R : Run3 old pos col c) (Z : CZPhase old pos col c A L E) (hold : OldKeeps old) {t : ℕ} (h1 : A ≤ t)
    (h2 : t ≤ L) (IH : ∀ u, A ≤ u → u ≤ t → InvZ pos col c A u) : InvZ pos col c A (t + 1) := by
  have I := IH t h1 le_rfl
  have V := fun i hi hs => stepV R Z h1 h2 IH (i := i) hi hs
  have H := fun p hp hs => stepH R Z hold h1 h2 IH (p := p) hp hs
  refine ⟨fun i hi => ?_, fun i hi hs => (V i hi hs).1, fun i hi hs u u1 u2 => ?_, fun i hi hs h => ?_, fun p hp hs => ?_,
    fun p hp hs u u1 u2 => ?_, fun p hp hs h g g1 g2 g3 g4 => ?_, fun p hp hs h => ?_⟩
  · rw [R.move t i ?_, I.static i hi]
    by_cases hc : i = c
    · rw [hc, Z.cz t h1 h2]; rfl
    · rcases I.v i hc (hi.resolve_left hc) with e | e | e <;> rw [e] <;> rfl
  · rcases Nat.le_succ_iff.1 u2 with u3 | rfl
    · have := I.mono i hi hs u u1 u3
      exact ⟨fun q => (V i hi hs).2.1 (this.1 q), fun q => (V i hi hs).2.2.1 (this.2 q)⟩
    · exact ⟨id, id⟩
  · rcases (V i hi hs).2.2.2 h with q | ⟨ℓ, a, b, d⟩
    · obtain ⟨ℓ, a, b, d⟩ := I.clean i hi hs q
      exact ⟨ℓ, a, b.trans t.le_succ, d⟩
    · exact ⟨ℓ, a, b.trans t.le_succ, d⟩
  · rcases I.h p hp hs with q | q
    · rcases ((H p hp hs).1 q).1 with a | ⟨a | a, -⟩
      · exact Or.inl a
      · exact Or.inr (Or.inr (Or.inl a))
      · exact Or.inr (Or.inl a)
    · exact Or.inr ((H p hp hs).2 q).1
  · rcases Nat.le_succ_iff.1 u2 with u3 | rfl
    · intro q
      have q := I.hK p hp hs u u1 u3 q
      have hm : col t p ≠ .hm := fun e => by rw [e] at q; simp at q
      rcases ColK.cases q with hd | hA
      · exact Or.inr (Or.inr (Or.inr (((H p hp hs).1 (Or.inr (Or.inr (Or.inr hd)))).2 hd)))
      · obtain ⟨a, b⟩ := (H p hp hs).2 (Or.inr hA)
        exact ColK.of_A a (b.resolve_left hm)
    · exact id
  · refine (V g g1 g3).2.1 ?_
    rcases I.h p hp hs with q | q
    · rcases ((H p hp hs).1 q).1 with a | ⟨-, a⟩
      · exact (ColS.not_A a h).elim
      · exact a g g1 g2 g3 g4
    · exact I.e p hp hs q g g1 g2 g3 g4
  · rcases I.h p hp hs with q | q
    · rw [R.move t p ?_, I.m p hp hs q]
      rcases q with e | e | e | e <;> rw [e] <;> rfl
    · exact (ColS.not_A h ((H p hp hs).2 q).1).elim

/-- **The invariant holds while `c` shows CZ, and one step longer.** -/
theorem inv_cz (R : Run3 old pos col c) (Z : CZPhase old pos col c A L E) (hold : OldKeeps old) :
    ∀ t, A ≤ t → t ≤ L + 1 → InvZ pos col c A t := by
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    intro h1 h2
    rcases h1.eq_or_lt with rfl | h
    · exact inv_start Z
    · obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
      exact inv_step R Z hold (by omega) (by omega) fun u u1 u2 => ih u (by omega) u1 (by omega)

/-! ## The end of CZ -/

/-- The Look with which `c` leaves CZ. -/
theorem centre_look (R : Run3 old pos col c) (Z : CZPhase old pos col c A L E) : ∃ ℓ, A ≤ ℓ ∧ ℓ ≤ L ∧
    (∀ y ∈ view (pos ℓ) (col ℓ) c, y = .zf ∨ y = .hx) ∧
    (col (L + 1) c = .c 0 → Col3.hx ∈ view (pos ℓ) (col ℓ) c) := by
  have hL := Z.cz L Z.AL le_rfl
  have hne : col (L + 1) c ≠ .cz := by
    rcases Z.after (L + 1) (by omega) Z.LE with e | e <;> rw [e] <;> decide
  rcases R.centre L with e | ⟨nf, ℓ, l1, l2, e⟩
  · exact absurd (e.trans hL) hne
  have hA : A ≤ ℓ := by
    by_contra h
    exact Z.fresh (A - 1) (by omega) ((l2 (A - 1) (by omega) (by have := Z.AL; omega)).trans hL)
  rw [hL] at e
  have hall : ∀ y ∈ view (pos ℓ) (col ℓ) c, y = .zf ∨ y = .hx := by
    by_contra h
    simp only [centreRule] at e
    rw [ite_eq_right h] at e
    exact hne e
  refine ⟨ℓ, hA, l1, hall, fun h0 => ?_⟩
  by_contra h
  simp only [centreRule] at e
  rw [ite_eq_left hall, h0] at e
  split_ifs at e

/-- **When `c` has made the Look with which it leaves CZ, every robot that saw `c` when CZ began shows ZF, and every other robot
shows HR, HW, HX or HD**: none shows HU or HM. -/
theorem end_cz (R : Run3 old pos col c) (Z : CZPhase old pos col c A L E) (hold : OldKeeps old) {ℓ : ℕ} (h1 : A ≤ ℓ)
    (h2 : ℓ ≤ L) (hall : ∀ y ∈ view (pos ℓ) (col ℓ) c, y = .zf ∨ y = .hx) {t : ℕ} (t1 : ℓ ≤ t) (t2 : t ≤ L + 1) :
    (∀ i, i ≠ c → SeesOpaque (pos A) i c → col t i = .zf) ∧
      ∀ p, p ≠ c → ¬ SeesOpaque (pos A) p c → ColK (col t p) := by
  have I := inv_cz R Z hold ℓ h1 (by omega)
  have It := inv_cz R Z hold t (h1.trans t1) t2
  have hz : ∀ i, i ≠ c → SeesOpaque (pos A) i c → col ℓ i = .zf := fun i hi hs => by
    have := hall _ (mem_view.2 ⟨i, hi, Z.keep R h1 (h2.trans Z.LE.le) (sees_swap hs), rfl⟩)
    rcases this with e | e
    · exact e
    · have := I.v i hi hs; rw [e] at this; simp at this
  refine ⟨fun i hi hs => (It.mono i hi hs ℓ h1 t1).2 (hz i hi hs), fun p hp hs => ?_⟩
  obtain ⟨g, g1, g2, g3, g4⟩ := exists_witness (R.inj A) Z.nonLinear hp
  obtain ⟨l, a, b, d⟩ := I.clean g g1 g3 (hz g g1 g3)
  have hn := d _ (mem_view.2 ⟨p, g2.symm, Z.keep R a (b.trans (h2.trans Z.LE.le)) (sees_swap g4), rfl⟩)
  refine It.hK p hp hs l a (b.trans t1) ?_
  have := (inv_cz R Z hold l a (by omega)).h p hp hs
  tauto

/-- **From that Look on nobody moves**, up to the end of CZ. -/
theorem static_cz (R : Run3 old pos col c) (Z : CZPhase old pos col c A L E) (hold : OldKeeps old) {ℓ : ℕ} (h1 : A ≤ ℓ)
    (h2 : ℓ ≤ L) (hall : ∀ y ∈ view (pos ℓ) (col ℓ) c, y = .zf ∨ y = .hx) {t : ℕ} (t1 : ℓ ≤ t) (t2 : t ≤ L + 1) :
    pos t = pos ℓ := by
  induction t, t1 using Nat.le_induction with
  | base => rfl
  | succ t t1 ih =>
    rw [← ih (by omega)]
    obtain ⟨a, b⟩ := end_cz R Z hold h1 h2 hall t1 (by omega)
    funext i
    refine R.move t i ?_
    by_cases hc : i = c
    · rw [hc, Z.cz t (h1.trans t1) (by omega)]; rfl
    by_cases hs : SeesOpaque (pos A) i c
    · rw [a i hc hs]; rfl
    · rcases b i hc hs with e | e | e | e <;> rw [e] <;> rfl

/-- **A restart at CZ pays with a new robot in sight**: if `c` goes from CZ to C1, some robot that did not see `c` when CZ began
sees it when C1 begins.  (By `CZPhase.keep` those that saw it still see it.) -/
theorem restart_gain (R : Run3 old pos col c) (Z : CZPhase old pos col c A L E) (hold : OldKeeps old)
    (h : col (L + 1) c = .c 0) :
    ∃ p, p ≠ c ∧ ¬ SeesOpaque (pos A) p c ∧ SeesOpaque (pos (L + 1)) p c := by
  obtain ⟨ℓ, h1, h2, hall, hx⟩ := centre_look R Z
  obtain ⟨p, hp, hs, e⟩ := mem_view.1 (hx h)
  refine ⟨p, hp, fun hA => ?_, ?_⟩
  · have := (end_cz R Z hold h1 h2 hall le_rfl (by omega)).1 p hp hA
    rw [e] at this; simp at this
  · rw [static_cz R Z hold h1 h2 hall (by omega : ℓ ≤ L + 1) le_rfl]; exact sees_swap hs

open scoped Classical in
/-- The robots that see `c`. -/
noncomputable def seersOf (p : Config k) (c : Fin k) : Finset (Fin k) := Finset.univ.filter fun i => i ≠ c ∧ SeesOpaque p i c

theorem mem_seersOf {p : Config k} {c i : Fin k} : i ∈ seersOf p c ↔ i ≠ c ∧ SeesOpaque p i c := by simp [seersOf]

/-- **At most `N` restarts at CZ**: a sequence of `n` CZ phases that all end with CZ -> C1 has `n ≤ k`, the number of robots, if a
robot that sees `c` at the end of one of these phases still sees it at the beginning of the next (`hnext`, a case of SightKept'). -/
theorem cz_restarts_le (R : Run3 old pos col c) (hold : OldKeeps old) {A L E : ℕ → ℕ} {n : ℕ}
    (Z : ∀ m < n, CZPhase old pos col c (A m) (L m) (E m)) (h : ∀ m < n, col (L m + 1) c = .c 0)
    (hnext : ∀ m, m + 1 < n → ∀ i, SeesOpaque (pos (L m + 1)) i c → SeesOpaque (pos (A (m + 1))) i c) : n ≤ k := by
  have lt : ∀ m < n, (seersOf (pos (A m)) c).card < (seersOf (pos (L m + 1)) c).card := fun m hm => by
    obtain ⟨p, p1, p2, p3⟩ := restart_gain R (Z m hm) hold (h m hm)
    refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun i hi => ?_).2 ⟨p, ?_, ?_⟩)
    · rw [mem_seersOf] at hi ⊢
      exact ⟨hi.1, (Z m hm).keep R (by have := (Z m hm).AL; omega) (Z m hm).LE hi.2⟩
    · exact mem_seersOf.2 ⟨p1, p3⟩
    · exact fun q => p2 (mem_seersOf.1 q).2
  have ge : ∀ m, m < n → m ≤ (seersOf (pos (A m)) c).card := by
    intro m
    induction m with
    | zero => exact fun _ => Nat.zero_le _
    | succ m ih =>
      intro hm
      have a := ih (by omega)
      have b := lt m (by omega)
      have d : (seersOf (pos (L m + 1)) c).card ≤ (seersOf (pos (A (m + 1))) c).card :=
        Finset.card_le_card fun i hi => by
          rw [mem_seersOf] at hi ⊢
          exact ⟨hi.1, hnext m hm i hi.2⟩
      omega
  rcases n with _ | n
  · exact Nat.zero_le _
  · have a := ge n (by omega)
    have b := lt n (by omega)
    have d := Finset.card_le_univ (seersOf (pos (L n + 1)) c)
    rw [Fintype.card_fin] at d
    omega

/-! ## CN and C1 after CZ -/

/-- The invariant of the CN and C1 after CZ. -/
structure InvL (pos : ℕ → Config k) (col : ℕ → Fin k → Col3) (c : Fin k) (A B t : ℕ) : Prop where
  static : pos t = pos B
  v : ∀ i, i ≠ c → SeesOpaque (pos A) i c → ColW (col t i)
  mono : ∀ i, i ≠ c → SeesOpaque (pos A) i c → ∀ u, B ≤ u → u ≤ t → ColB (col u i) → ColB (col t i)
  h : ∀ p, p ≠ c → ¬ SeesOpaque (pos A) p c → ColL (col t p)
  hu : ∀ p, p ≠ c → ¬ SeesOpaque (pos A) p c → col t p = .hu → ∀ g, g ≠ c → g ≠ p → SeesOpaque (pos A) g c →
    SeesOpaque (pos A) p g → ColB (col t g)
  va : ∀ p, p ≠ c → ¬ SeesOpaque (pos A) p c → col t p = .va → SeesOpaque (pos B) p c

theorem InvL.pl {B t : ℕ} (I : InvL pos col c A B t) (j : Fin k) (hj : j ≠ c) : plain (col t j) = true := by
  by_cases h : SeesOpaque (pos A) j c
  · rcases I.v j hj h with e | e | e | e <;> rw [e] <;> rfl
  · rcases I.h j hj h with e | e | e | e | e | e <;> rw [e] <;> rfl

theorem stepW (R : Run3 old pos col c) (Z : CZPhase old pos col c A L E) (hold : OldKeeps old) {t : ℕ} (h1 : L + 1 ≤ t)
    (h2 : t < E) (IH : ∀ u, L + 1 ≤ u → u ≤ t → InvL pos col c A (L + 1) u) {i : Fin k} (hi : i ≠ c)
    (hs : SeesOpaque (pos A) i c) : ColW (col (t + 1) i) ∧ (ColB (col t i) → ColB (col (t + 1) i)) := by
  have hAL := Z.AL
  obtain ⟨ℓc, c1, c2, hall, -⟩ := centre_look R Z
  have hB := (end_cz R Z hold c1 c2 hall (by omega : ℓc ≤ L + 1) le_rfl).1 i hi hs
  rcases R.robot t i hi with e | ⟨ℓ, l1, l2, e⟩
  · rw [e]; exact ⟨(IH t h1 le_rfl).v i hi hs, id⟩
  rcases lt_or_ge ℓ (L + 1) with hl | hl
  · have hx : col t i = .zf := (l2 (L + 1) hl.le h1).symm.trans hB
    rcases lt_or_ge ℓ A with hA | hA
    · have := (l2 A hA.le (by omega)).symm.trans (Z.seers i hi hs)
      rw [hx] at this; simp at this
    · have hx' := (l2 ℓ le_rfl l1).trans hx
      have hc := lookV R Z (inv_cz R Z hold ℓ hA (by omega)) hA (by omega) hi hs
      rw [hx'] at hc
      rw [hx, hc] at e
      rw [hx, e]; simp [atCZ]
  · have I := IH ℓ hl l1
    have hx := l2 ℓ le_rfl l1
    have hv := I.v i hi hs
    have old0 : isOld (col ℓ i) = false := by rcases hv with e | e | e | e <;> rw [e] <;> rfl
    have hsee := Z.keep R (by omega : A ≤ ℓ) (by omega) hs
    rw [← hx] at e ⊢
    rcases Z.after ℓ (by omega) (by omega) with hc | hc
    · rw [rule_cn old0 (view_plain i I.pl hc) (mem_view.2 ⟨c, hi.symm, hsee, hc⟩)] at e
      rw [e]; exact atCN_w hv
    · rw [rule_c0 old0 (view_plain i I.pl hc) (mem_view.2 ⟨c, hi.symm, hsee, hc⟩)] at e
      rw [e]; exact atC0_w hv

theorem stepL (R : Run3 old pos col c) (Z : CZPhase old pos col c A L E) (hold : OldKeeps old) {t : ℕ} (h1 : L + 1 ≤ t)
    (h2 : t < E) (IH : ∀ u, L + 1 ≤ u → u ≤ t → InvL pos col c A (L + 1) u) {p : Fin k} (hp : p ≠ c)
    (hs : ¬ SeesOpaque (pos A) p c) : ColL (col (t + 1) p) ∧
      (col (t + 1) p = .hu → col t p = .hu ∨ ∀ g, g ≠ c → g ≠ p → SeesOpaque (pos A) g c →
        SeesOpaque (pos A) p g → ColB (col t g)) ∧
      (col (t + 1) p = .va → col t p = .va ∨ SeesOpaque (pos (L + 1)) p c) ∧
      (col (t + 1) p = .hr ∨ col (t + 1) p = .hw ∨ col (t + 1) p = .hx →
        col t p = .hr ∨ col t p = .hw ∨ col t p = .hx) := by
  have hAL := Z.AL
  obtain ⟨ℓc, c1, c2, hall, -⟩ := centre_look R Z
  have hB := (end_cz R Z hold c1 c2 hall (by omega : ℓc ≤ L + 1) le_rfl).2 p hp hs
  rcases R.robot t p hp with e | ⟨ℓ, l1, l2, e⟩
  · rw [e]; exact ⟨(IH t h1 le_rfl).h p hp hs, Or.inl, Or.inl, id⟩
  rcases lt_or_ge ℓ (L + 1) with hl | hl
  · rw [l2 (L + 1) hl.le h1] at hB
    have key : (col t p = .hd ∧ col (t + 1) p = .hd) ∨
        ((col t p = .hr ∨ col t p = .hw ∨ col t p = .hx) ∧ ColA (col (t + 1) p) ∧ col (t + 1) p ≠ .hm) := by
      rcases lt_or_ge ℓ A with hA | hA
      · have hA' := l2 A hA.le (by omega)
        have hS := Z.hidden p hp hs
        have := ((Z.pend ℓ hA p hp fun u u1 u2 => (l2 u u1 (by omega)).trans hA'.symm).2 hs).2
        rw [hA', ← e] at this
        rw [hA'] at hS
        have hd : col t p = .hd := by
          rcases hB with q | q | q | q
          · exact (ColS.not_A hS (by simp [q])).elim
          · exact (ColS.not_A hS (by simp [q])).elim
          · exact (ColS.not_A hS (by simp [q])).elim
          · exact q
        exact Or.inl ⟨hd, this hd⟩
      · have hx := l2 ℓ le_rfl l1
        rw [← hx] at e
        obtain ⟨a, b⟩ := lookH R Z hold (inv_cz R Z hold ℓ hA (by omega)) hA (by omega) hp hs e
        rw [hx] at a b
        rcases ColK.cases hB with hd | hd
        · exact Or.inl ⟨hd, (a (Or.inr (Or.inr (Or.inr hd)))).2 hd⟩
        · exact Or.inr ⟨hd, b (Or.inr hd)⟩
    rcases key with ⟨-, k2⟩ | ⟨k1, k2, k3⟩
    · rw [k2]; simp
    · refine ⟨?_, fun q => ?_, fun q => ?_, fun _ => k1⟩
      · rcases ColA.cases k2 k3 with q | q | q <;> rw [q] <;> simp
      · rw [q] at k2; simp at k2
      · rw [q] at k2; simp at k2
  · have I := IH ℓ hl l1
    have hx := l2 ℓ le_rfl l1
    have hv := I.h p hp hs
    have old0 : isOld (col ℓ p) = false := by rcases hv with e | e | e | e | e | e <;> rw [e] <;> rfl
    have hin : ∀ g, g ≠ p → SeesOpaque (pos A) p g → col ℓ g ∈ view (pos ℓ) (col ℓ) p := fun g h h' =>
      mem_view.2 ⟨g, h, Z.keep R (by omega) (by omega) h', rfl⟩
    rw [← hx] at e ⊢
    by_cases hsee : SeesOpaque (pos ℓ) p c
    · have hsB : SeesOpaque (pos (L + 1)) p c := I.static ▸ hsee
      rcases Z.after ℓ (by omega) (by omega) with hc | hc
      · rw [rule_cn old0 (view_plain p I.pl hc) (mem_view.2 ⟨c, hp.symm, hsee, hc⟩), atCN_l hv] at e
        rw [e]; exact ⟨hv, Or.inl, Or.inl, id⟩
      · rw [rule_c0 old0 (view_plain p I.pl hc) (mem_view.2 ⟨c, hp.symm, hsee, hc⟩), atC0_l hv] at e
        rw [e]; exact ⟨by simp, by simp, fun _ => Or.inr hsB, by simp⟩
    · rw [rule_none old0 (view_plain' I.pl hsee)] at e
      have hu : col ℓ p = .hu → back (view (pos ℓ) (col ℓ) p) := fun q => by
        obtain ⟨g, g1, g2, g3, g4⟩ := exists_witness (R.inj A) Z.nonLinear hp
        have hg := hin g g2 g4
        rcases I.hu p hp hs q g g1 g2 g3 g4 with e | e <;> rw [e] at hg <;> tauto
      obtain ⟨a, b, d, f⟩ := noCentre_l (old := old) hv hu
      rw [← e] at a b d f
      refine ⟨a, fun q => (b q).imp_right fun z g g1 g2 g3 g4 => ?_, fun q => Or.inl (d q), f⟩
      have hg := hin g g2 g4
      refine (IH t h1 le_rfl).mono g g1 g3 ℓ hl l1 ?_
      rcases I.v g g1 g3 with e | e | e | e
      · rw [e] at hg; exact absurd (Or.inr hg) z
      · rw [e] at hg; exact absurd (Or.inl hg) z
      · exact Or.inl e
      · exact Or.inr e

theorem InvL.hop {t : ℕ} (Z : CZPhase old pos col c A L E) (h1 : L + 1 ≤ t) (h2 : t ≤ E)
    (I : InvL pos col c A (L + 1) t) (i : Fin k) : hopping (col t i) = false := by
  by_cases hc : i = c
  · rcases Z.after t h1 h2 with e | e <;> rw [hc, e] <;> rfl
  by_cases hs : SeesOpaque (pos A) i c
  · rcases I.v i hc hs with e | e | e | e <;> rw [e] <;> rfl
  · rcases I.h i hc hs with e | e | e | e | e | e <;> rw [e] <;> rfl

/-- **The invariant holds during the CN and C1 after CZ.** -/
theorem inv_after (R : Run3 old pos col c) (Z : CZPhase old pos col c A L E) (hold : OldKeeps old) :
    ∀ t, L + 1 ≤ t → t ≤ E → InvL pos col c A (L + 1) t := by
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    intro h1 h2
    rcases h1.eq_or_lt with rfl | h
    · obtain ⟨ℓc, c1, c2, hall, -⟩ := centre_look R Z
      obtain ⟨a, b⟩ := end_cz R Z hold c1 c2 hall (by omega : ℓc ≤ L + 1) le_rfl
      refine ⟨rfl, fun i hi hs => Or.inl (a i hi hs), fun i _ _ u u1 u2 => ?_, fun p hp hs => ?_, fun p hp hs q => ?_,
        fun p hp hs q => ?_⟩
      · obtain rfl := le_antisymm u1 u2; exact id
      · have := b p hp hs; tauto
      · have := b p hp hs; rw [q] at this; simp at this
      · have := b p hp hs; rw [q] at this; simp at this
    · obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
      have IH : ∀ u, L + 1 ≤ u → u ≤ s → InvL pos col c A (L + 1) u := fun u u1 u2 => ih u (by omega) u1 (by omega)
      have I := IH s (by omega) le_rfl
      have V := fun i hi hs => stepW R Z hold (by omega : L + 1 ≤ s) (by omega) IH (i := i) hi hs
      have H := fun p hp hs => stepL R Z hold (by omega : L + 1 ≤ s) (by omega) IH (p := p) hp hs
      refine ⟨?_, fun i hi hs => (V i hi hs).1, fun i hi hs u u1 u2 => ?_, fun p hp hs => (H p hp hs).1,
        fun p hp hs q g g1 g2 g3 g4 => ?_, fun p hp hs q => ?_⟩
      · rw [← I.static]; funext i; exact R.move s i (I.hop Z (by omega) (by omega) i)
      · rcases Nat.le_succ_iff.1 u2 with u3 | rfl
        · exact fun q => (V i hi hs).2 (I.mono i hi hs u u1 u3 q)
        · exact id
      · refine (V g g1 g3).2 ?_
        rcases (H p hp hs).2.1 q with a | a
        · exact I.hu p hp hs a g g1 g2 g3 g4
        · exact a g g1 g2 g3 g4
      · rcases (H p hp hs).2.2.1 q with a | a
        · exact I.va p hp hs a
        · exact a

/-- **At the CN and C1 after CZ nobody moves and nobody shows a hop colour.**  This refutes the risk for `hV` in `HiddenRuleThree`:
no hidden hop inside this C1. -/
theorem static_after (R : Run3 old pos col c) (Z : CZPhase old pos col c A L E) (hold : OldKeeps old) {t : ℕ}
    (h1 : L + 1 ≤ t) (h2 : t ≤ E) : pos t = pos (L + 1) ∧ ∀ i, hopping (col t i) = false :=
  ⟨(inv_after R Z hold t h1 h2).static, (inv_after R Z hold t h1 h2).hop Z h1 h2⟩

/-- **`hV` for a CZ phase and the CN and C1 after it**: a robot with a V colour saw `c` when CZ began, or sees it when CZ ends,
where by `static_after` everybody stands as at the beginning of the C1. -/
theorem hV_phase (R : Run3 old pos col c) (Z : CZPhase old pos col c A L E) (hold : OldKeeps old) {t : ℕ} (h1 : A ≤ t)
    (h2 : t ≤ E) {i : Fin k} (hi : i ≠ c) (h : IsV3 (col t i)) :
    SeesOpaque (pos A) i c ∨ (L + 1 ≤ t ∧ SeesOpaque (pos (L + 1)) i c) := by
  by_cases hs : SeesOpaque (pos A) i c
  · exact Or.inl hs
  refine Or.inr ?_
  rcases lt_or_ge t (L + 1) with hl | hl
  · rcases (inv_cz R Z hold t h1 hl.le).h i hi hs with (e | e | e | e) | (e | e | e | e) <;> rw [e] at h <;> simp at h
  · have I := inv_after R Z hold t hl h2
    refine ⟨hl, I.va i hi hs ?_⟩
    rcases I.h i hi hs with e | e | e | e | e | e
    all_goals first | exact e | (rw [e] at h; simp at h)

/-- **The entry gap of (i), for the C1 after CZ and CN**: nobody enters `waitSet 0` = {HR, HW, HX}.  With `static_after` no such
robot comes into view either. -/
theorem no_new_wait (R : Run3 old pos col c) (Z : CZPhase old pos col c A L E) (hold : OldKeeps old) {t : ℕ}
    (h1 : L + 1 ≤ t) (h2 : t < E) {i : Fin k} (hi : i ≠ c) (h : col (t + 1) i ∈ waitSet 0) : col t i ∈ waitSet 0 := by
  have IH : ∀ u, L + 1 ≤ u → u ≤ t → InvL pos col c A (L + 1) u := fun u u1 u2 => inv_after R Z hold u u1 (by omega)
  have e : ∀ x : Col3, x ∈ waitSet 0 ↔ x = .hr ∨ x = .hw ∨ x = .hx := fun x => by simp [waitSet]
  rw [e] at h ⊢
  by_cases hs : SeesOpaque (pos A) i c
  · rcases (stepW R Z hold h1 h2 IH hi hs).1 with q | q | q | q <;> rw [q] at h <;> simp at h
  · exact (stepL R Z hold h1 h2 IH hi hs).2.2.2 h

/-! ## The whole run -/

/-- **`hV` for a run, from static C1 levels.**  If at every time at which `c` shows C1 the robots stand where they stood at the
beginning of some level so far, then a V colour is shown only by a robot that saw `c` at the beginning of a level so far.  For the C1
after CZ and CN the hypothesis `hC1` is `static_after`. -/
theorem hV_of_static (R : Run3 old pos col c) (hold : ∀ x S, ¬ IsV3 (old x S).1) (hcen : ∀ t i, i ≠ c → col t i ≠ .c 0)
    (hcV : ∀ t, ¬ IsV3 (col t c)) (h0 : ∀ i, ¬ IsV3 (col 0 i)) {T : ℕ → ℕ}
    (hC1 : ∀ ℓ, col ℓ c = .c 0 → ∃ h, T h ≤ ℓ ∧ pos (T h) = pos ℓ) :
    ∀ t i, IsV3 (col t i) → ∃ h, T h ≤ t ∧ SeesOpaque (pos (T h)) i c := by
  intro t
  induction t with
  | zero => exact fun i h => absurd h (h0 i)
  | succ t ih =>
    intro i h
    have hi : i ≠ c := fun e => hcV (t + 1) (e ▸ h)
    have old' : IsV3 (col t i) → ∃ h, T h ≤ t + 1 ∧ SeesOpaque (pos (T h)) i c := fun q => by
      obtain ⟨n, a, b⟩ := ih i q
      exact ⟨n, a.trans t.le_succ, b⟩
    rcases R.robot t i hi with e | ⟨ℓ, l1, -, e⟩
    · rw [e] at h; exact old' h
    · rw [e] at h
      rcases v_new hold h with q | q
      · exact old' q
      · obtain ⟨j, -, hs, hj⟩ := mem_view.1 (mem_of_cen_c0 q)
        obtain rfl : j = c := by
          by_contra hne; exact hcen ℓ j hne hj
        obtain ⟨n, a, b⟩ := hC1 ℓ hj
        exact ⟨n, a.trans (l1.trans t.le_succ), b ▸ hs⟩

/-- **(ii) SightKept' for the third table**, from `RuleLevels` and static C1 levels: a robot that shows a V colour sees `c` at every
later time. -/
theorem sightKept_of_static {ρ : HopRule} {T₀ : ℕ} {T : ℕ → ℕ} (H : RuleLevels ρ pos T₀ T) (R : Run3 old pos col c)
    (hold : ∀ x S, ¬ IsV3 (old x S).1) (hcen : ∀ t i, i ≠ c → col t i ≠ .c 0) (hcV : ∀ t, ¬ IsV3 (col t c))
    (h0 : ∀ i, ¬ IsV3 (col 0 i)) (hC1 : ∀ ℓ, col ℓ c = .c 0 → ∃ h, T h ≤ ℓ ∧ pos (T h) = pos ℓ)
    {t : ℕ} {i : Fin k} (hi : IsV3 (col t i)) {t' : ℕ} (ht : t ≤ t') : SeesOpaque (pos t') i c :=
  sightKept_of_begin H col c (hV_of_static R hold hcen hcV h0 hC1) hi ht

/-- The restarts of a run: the steps at which `c` goes back to C1 from C2, C3, C4, CZ or CN. -/
def restarts (col : ℕ → Fin k → Col3) (c : Fin k) : Set ℕ :=
  {t | col (t + 1) c = .c 0 ∧ (col t c = .cz ∨ col t c = .cn ∨ ∃ j : Fin 4, j ≠ 0 ∧ col t c = .c j)}

/-- **(iii) RestartsBounded**, as a statement about one run with `N` robots: at most `2 N` restarts.  NOT proved. -/
def RestartsBounded (col : ℕ → Fin k → Col3) (c : Fin k) (N : ℕ) : Prop := (restarts col c).encard ≤ (2 * N : ℕ)

end Runs

end MobilityMatters.Survey.MutualVisibility.MobilityAsync.HiddenRuleThree
