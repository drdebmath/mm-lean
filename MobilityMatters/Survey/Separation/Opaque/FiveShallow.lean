module

public import MobilityMatters.Survey.Separation.Opaque.FiveLevel

@[expose] public section

/-!
# Separation of opaque robots in SSYNC, fifth revision: level ends keep the flag, for two colours

Hub task #7115, on **our** revised program (fifth revision, `Opaque/RevisedFive.lean`, #7046), never the algorithm as printed,
for [Pyati2026Separation], Theorem 1 (arXiv version 2510.22434, pp. 17-23).  The task is to prove or refute `FlagKept5` of
`Opaque/FiveLevel.lean` (#7099).  **For two colours or more it is proved; for one colour it is neither proved nor refuted.**

| source | Lean name | status |
|---|---|---|
| Lemma 1, p. 16: the flag is still set when the ends are level for the first time, `FlagKept5` | `flagKept5_two` | PROVED for `2 ≤ m` colours, hypotheses: those of `FlagKept5` and `2 ≤ m` |
| the same for one colour | `FlagKept5One` | STATED ONLY, NOT PROVED and not refuted |
| `FlagKept5` for every number of colours | `flagKept5_of_one` | PROVED (CONDITIONAL: `FlagKept5One`) |
| a bound on the depth, `Shallow5` | `FiveLevel.Shallow5` | STATED ONLY, open; not used here |
| a heir place is a quarter of the distance of its two ends away from both, for two colours or more | `heir_far` | PROVED, hypotheses: signs `1` or `-1`, the ends in two columns |
| the last round before level ends, for every step rule | `Alone.flag` | PROVED, hypotheses: distinct robots, `Acts`, `MidMove`, `2 ≤ m`; no bound on the depth |
| Lemma 1, p. 16, from the bound on the lifts | `lemma1_two` | PROVED, hypotheses: `Chooser χ`, the bound `EndEpochs`; with the flag `true` also two colours |
| `FromLifts5 1` | `fromLifts5_of_one` | PROVED (CONDITIONAL: `FlagKept5One`) |
| Lemma 4, p. 20, and the return G9, with Lemma 1 as proved here | `lemma4_of_half`, `returnG9_of_half` | PROVED (CONDITIONAL: `Lemma3R`, `Fresh3`, Lemma 1 for the flag `false`) |
| the assembly without `FromLifts5` | `theorem1_of_rest5`, `row_of_rest5` | PROVED (the implications only), hypothesis: `Rest5 c`, that is `Remaining5 c` without `fromLifts`; its field `widenings : Widenings5 c` is false for every `c` (#7859), so the hypothesis never holds and these say nothing |
| Theorem 1, p. 23 | `OpaqueModel.Theorem1` | STATED ONLY |

No survey row is booked.  `Rest5 c` is false for every `c`: its field `widenings : Widenings5 c` is false for every `c` (`SixGoalEndsThree.sixGoalEndsThree_widenings`, #7859), so `theorem1_of_rest5` and `row_of_rest5` say nothing.  This does not refute Theorem 1 for one fixed choice.

## Why the depth does not matter for two colours

Before the last round one end `e` is alone on the highest level, and the other end `f` is lower.  Let `D` be the distance of their
columns.  In the last round `f` sees `e` and at least one more robot, so it goes out by at least `3 D`.  The new semicircle over the
two ends has radius at least `2 D`.  A heir place on it is at least `1 - cos (brk m)` times the radius away from the column of `e`.
For two colours or more `brk m` is at least `3 π / 8`, so this is more than `D`.  But every other robot is nearer to `e` than `D`.
No other robot is on the highest level, so there is no other pair of ends to look at.

## What is left for one colour

Here `brk 1 = π / 4`, and `1 - cos (π / 4)` is about `0.29`, so a very deep robot could be on a heir place.  BY HAND, not formalised:
this needs that `f` sees, besides `e`, at most three robots, and a robot at depth at least `1.41 D`.
**The assembly does not need this case**: it uses the flag only after the return G9, which speaks of two colours
(`theorem1_of_rest5`).
-/

namespace MobilityMatters.Survey.Separation.Opaque.FiveShallow

open MobilityMatters.Plane
open MobilityMatters.Schedule
open MobilityMatters.Assemble.Plane
open MobilityMatters.Assemble.Plane.Separation
open MobilityMatters.Survey.Separation
open MobilityMatters.Survey.Separation.OpaqueModel
open MobilityMatters.Survey.Separation.Opaque.Program
open MobilityMatters.Survey.Separation.Opaque.Revised
open MobilityMatters.Survey.Separation.Opaque.Stages
open MobilityMatters.Survey.Separation.Opaque.StageGrid
open MobilityMatters.Survey.Separation.Opaque.RevisedTwo
open MobilityMatters.Survey.Separation.Opaque.RevisedThree
open MobilityMatters.Survey.Separation.Opaque.ThreeGrid
open MobilityMatters.Survey.Separation.Opaque.RevisedFour
open MobilityMatters.Survey.Separation.Opaque.Counting (epochsBetween_split holdsFrom_monotone)
open MobilityMatters.Survey.Separation.Opaque.FourLevel (Choice Chooser chooser_chooseTwo)
open MobilityMatters.Survey.Separation.Opaque.FourStates (lemma5R_of_stages)
open MobilityMatters.Survey.Separation.Opaque.RevisedFive
open MobilityMatters.Survey.Separation.Opaque.FiveLifts
open MobilityMatters.Survey.Separation.Opaque.FiveLevel

noncomputable section

open Classical

/-! ## Where a heir place is, for two colours or more -/

section Heir

/-- For two colours or more the angle of the heir place is at least `π / 3`. -/
theorem cos_brk {m : ℕ} (hm : 2 ≤ m) : Real.cos (brk m) ≤ 1 / 2 := by
  have hpi := Real.pi_pos
  have h1 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have h2 : Real.pi / (4 * m) ≤ Real.pi / 8 := div_le_div_of_nonneg_left hpi.le (by norm_num) (by linarith)
  have h3 : Real.pi / 3 ≤ brk m := by unfold brk; linarith
  rw [← Real.cos_pi_div_three]
  exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith [(brk_bounds m).2]) h3

/-- **A heir place is far from both of its ends**: at least a quarter of their distance, for two colours or more. -/
theorem heir_far {a b q : P} {m : ℕ} {s : ℝ} (hm : 2 ≤ m) (hs : s = 1 ∨ s = -1) (hab : a 0 < b 0)
    (h : Program.unit a b q = Program.polar s (brk m) 1) :
    b 0 - a 0 ≤ 4 * (q 0 - a 0) ∧ b 0 - a 0 ≤ 4 * (b 0 - q 0) := by
  obtain ⟨h1, h2⟩ := brk_bounds m
  have hpi := Real.pi_pos
  have hc : 0 ≤ Real.cos (brk m) := Real.cos_nonneg_of_mem_Icc ⟨by linarith, h2⟩
  have hle := cos_brk hm
  have e1 := congrArg Prod.fst h
  simp only [Program.unit, Program.polar] at e1
  generalize Real.cos (brk m) = x at hc hle e1
  have hr : radius a b = (b 0 - a 0) / 2 := by unfold radius; rw [abs_of_pos (by linarith)]
  have hr0 : 0 < radius a b := by rw [hr]; linarith
  rw [div_eq_iff hr0.ne'] at e1
  have hma : midX a b = a 0 + radius a b := by rw [hr]; unfold midX; ring
  have hb : b 0 = a 0 + 2 * radius a b := by rw [hr]; ring
  have k1 := mul_nonneg hr0.le hc
  have k2 := mul_le_mul_of_nonneg_left hle hr0.le
  rcases hs with rfl | rfl <;> constructor <;> nlinarith

end Heir

/-! ## The last round before level ends -/

section LastRound

variable {n m : ℕ} {p p' q : Config n} {col : Fin n → Fin m} {o : ℝ} {e f : Fin n}

/-- **The flag in the round that makes the ends level**, if one end is alone on top before it, for two colours or more.  As
`FiveLevel.Alone.next`, but without a bound on the depth. -/
theorem Alone.flag (N : Alone o q p e f) (hm : 2 ≤ m) (ho : o = 1 ∨ o = -1) (hp : Function.Injective p) (A : Acts p p')
    (hM : ∀ i, ¬ Outer 1 p i → ¬ Outer (-1) p i → MidMove p i (p' i)) (hcol : col e = col f) (hL : Level p') :
    SameExt3 col p' := by
  obtain ⟨S1, S2⟩ := N.stays ho A hM
  have fe := N.ext.ne.symm
  have G := A.goes (-o) f (by rcases ho with rfl | rfl <;> norm_num) (N.ext.broad ho) N.ext.outer' ⟨e, N.low f fe⟩
  have hf : o * p' f 0 ≤ o * p f 0 := by
    rcases G with h | ⟨⟨j, j1, j2, -⟩, -, g2, -⟩
    · rw [h]
    · linarith [g2 j j1 j2, abs_nonneg (p j 0 - p f 0)]
  have X := N.ext.step ho hM (by rw [S1]) hf
  have hl := (X.level ho).1 hL
  rw [S1] at hl
  rcases G with h | ⟨⟨j, j1, j2, j3⟩, -, -, g3⟩
  · rw [h] at hl; exact absurd hl (N.low f fe).ne'
  have hje : j = e := by_contra fun h => (N.low j h).ne (by rw [← j3, ← hl])
  rw [hje] at j2
  have hfe := N.ext.top f fe
  -- a robot between the ends is nearer to `e` than a quarter of the new distance of the ends
  have near : ∀ i, i ≠ e → i ≠ f → 4 * (o * p' e 0 - o * p' i 0) < o * p' e 0 - o * p' f 0 := fun i hi hif => by
    obtain ⟨k, k1, k2, t, t0, t1, k3, -⟩ := Distinct.exists_sees hp hif
    have a1 := N.ext.top i hi
    have a2 := N.ext.bot i hif
    have ke : k ≠ e := fun h => by
      have h1 : o * p k 0 - o * p f 0 = t * (o * p i 0 - o * p f 0) := by linear_combination o * k3
      rw [h] at h1
      nlinarith
    have b1 := g3 e k fe.symm k1 ke.symm j2 k2
    rw [abs_sub_comm, abs_o ho hfe.le] at b1
    have b2 := (N.ext.inside ho hi hif (hM i (N.ext.mid ho hi hif).1 (N.ext.mid ho hi hif).2)).1
    rw [S1]
    linarith [abs_nonneg (p e 1 - p k 1)]
  -- nobody else is on the level of the ends
  have only : ∀ i, p' i 1 = p e 1 → i = e ∨ i = f := fun i hi => by
    by_contra h
    obtain ⟨h1, h2⟩ := not_or.1 h
    exact (S2 i h1 h2).ne hi
  have ht := X.top f fe
  constructor
  · rcases X.ends ho with ⟨-, h1, h2⟩ | ⟨-, h1, h2⟩
    · exact ⟨f, e, h1, hcol.symm, h2⟩
    · exact ⟨e, f, h1, hcol, h2⟩
  · intro a b hE hab u v huv hlv i iu iv s hs hh
    have hh : Program.unit (p' u) (p' v) (p' i) = Program.polar s (brk m) 1 := hh
    have hlev : p' a 1 = p e 1 ∧ p' b 1 = p e 1 := by
      rcases X.ends_eq ho hE with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩
      · exact ⟨hl.symm, by rw [S1]⟩
      · exact ⟨by rw [S1], hl.symm⟩
    have huv' : u = a ∧ v = b := by
      have hu : p' u 1 = p e 1 := by
        rcases huv with ⟨h, -⟩ | ⟨h, -⟩
        · rw [h]; exact hlev.1
        · rw [hlv, h]; exact hlev.2
      have hv : p' v 1 = p e 1 := by rw [← hlv]; exact hu
      rcases X.ends_eq ho hE with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ <;>
        rcases huv with ⟨h, h'⟩ | ⟨h, h'⟩ <;>
        first
          | exact ⟨h, (only v hv).resolve_right h'⟩
          | exact ⟨h, (only v hv).resolve_left h'⟩
          | exact ⟨(only u hu).resolve_left h', h⟩
          | exact ⟨(only u hu).resolve_right h', h⟩
    obtain ⟨rfl, rfl⟩ := huv'
    rcases X.ends_eq ho hE with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · linarith [(heir_far hm hs (by linarith) hh).2, near i iv iu]
    · linarith [(heir_far hm hs (by linarith) hh).1, near i iu iv]

end LastRound

/-! ## `FlagKept5` for two colours or more -/

section Flag

variable {n m : ℕ} {p p' q : Config n} {col : Fin n → Fin m} {T : ℝ}

/-- **One round before level ends**, for two colours or more, for every step rule with such moves. -/
theorem before_two (hm : 2 ≤ m) (hO : OneCircle q) (hq : Function.Injective q) (hT : ∀ i, q i 1 ≤ T)
    (hp : Function.Injective p) {t : Fin n} (ht : q t 1 = T) (A : Acts p p')
    (hM : ∀ i, ¬ Outer 1 p i → ¬ Outer (-1) p i → MidMove p i (p' i)) (hL : ¬ Level p) (h : Before T col q p) :
    (Level p' → SameExt3 col p') ∧ (¬ Level p' → Before T col q p') := by
  by_cases hA : ∃ o e f, (o = 1 ∨ o = -1) ∧ col e = col f ∧ Alone o q p e f
  · obtain ⟨o, e, f, ho, hcol, N⟩ := hA
    exact ⟨fun hl => Alone.flag N hm ho hp A hM hcol hl, fun hl => ⟨o, e, f, ho, hcol, Or.inr (Or.inr
      ((N.next ho hp A hM hcol fun h => absurd h hl).2 hl))⟩⟩
  · refine before_step hO hq hT hp ht A hM hL (fun _ e f hE hm' hlow => ?_) h
    exfalso
    obtain ⟨o, e1, f1, ho, hcol, ⟨h, -⟩ | N | N⟩ := h
    · exact hm' (by rw [h])
    · have hef : e = e1 ∨ e = f1 := by
        rcases hE with hE | hE <;> rcases N.ext.ends_eq ho hE with ⟨-, h1, h2⟩ | ⟨-, h1, h2⟩ <;>
          first
            | exact Or.inl h1
            | exact Or.inr h1
            | exact Or.inl h2
            | exact Or.inr h2
      rcases hef with rfl | rfl
      · rcases N.src with h | ⟨-, k, k1, -, k2, k3⟩
        · exact hm' h
        · have := hlow k k1
          rw [k3, k2, N.eT] at this; exact lt_irrefl _ this
      · exact hm' N.pf
    · exact hA ⟨o, e1, f1, ho, hcol, N⟩

/-- **`FlagKept5` for two colours or more**, for every choice: from ends of one colour, nobody on a heir place, and all robots
on one circle, the flag is still set in the first round in which the ends are level. -/
theorem flagKept5_two : ∀ χ, Chooser χ → ∀ (n m : ℕ) (col : Fin n → Fin m) (σ : RoundSchedule (Fin n)) (p : ℕ → Config n),
    2 ≤ m → Run (step5 χ) col σ p → ∀ t u, t ≤ u → SameExt3 col (p t) → OneCircle (p t) →
      (∀ r, t ≤ r → r < u → ¬ Level (p r)) → Level (p u) → SameExt3 col (p u) := by
  intro χ hχ n m col σ p hm hr t u htu hS hO hno hL
  obtain ⟨a, b, hab, hcol, hE⟩ := hS.1
  have X : Ext 1 (p t) b a := by
    refine ⟨fun i hi => ?_, fun i hi => ?_, fun h => by rw [h] at hab; exact lt_irrefl _ hab⟩
    · by_cases h : i = a
      · rw [h]; linarith
      · linarith [(hE i h hi).2]
    · by_cases h : i = b
      · rw [h]; linarith
      · linarith [(hE i hi h).1]
  obtain ⟨k, -, hk⟩ := Finset.univ.exists_max_image (fun i => p t i 1) ⟨a, Finset.mem_univ a⟩
  have hT : ∀ i, p t i 1 ≤ p t k 1 := fun i => hk i (Finset.mem_univ _)
  have key : ∀ r, t ≤ r → r ≤ u → (Level (p r) → SameExt3 col (p r)) ∧ (¬ Level (p r) → Before (p t k 1) col (p t) (p r)) := by
    intro r htr
    induction r, htr using Nat.le_induction with
    | base =>
      refine fun _ => ⟨fun _ => hS, fun hn => ?_⟩
      have hl : p t b 1 ≠ p t a 1 := fun h => hn ((X.level (Or.inl rfl)).2 h)
      have near : ∀ {o : ℝ} {e f : Fin n}, Ext o (p t) e f → p t e 1 = p t k 1 → p t f 1 ≠ p t e 1 →
          Near o (p t k 1) (p t) (p t) e f := fun X h1 h2 =>
        ⟨X, X, h1, rfl, lt_of_le_of_ne (hT _) (h1 ▸ h2), fun _ _ _ => Or.inl rfl, Or.inl rfl⟩
      by_cases h1 : p t b 1 = p t k 1
      · exact ⟨1, b, a, Or.inl rfl, hcol.symm, Or.inr (Or.inl (near X h1 hl.symm))⟩
      by_cases h2 : p t a 1 = p t k 1
      · exact ⟨-1, a, b, Or.inr rfl, hcol, Or.inr (Or.inl (near X.flip h2 hl))⟩
      · exact ⟨1, b, a, Or.inl rfl, hcol.symm,
          Or.inl ⟨rfl, X, lt_of_le_of_ne (hT _) h1, lt_of_le_of_ne (hT _) h2⟩⟩
    | succ r htr ih =>
      intro hru
      have hn : ¬ Level (p r) := hno r htr hru
      obtain ⟨s, hs, e⟩ := hr.step r
      have A : Acts (p r) (p (r + 1)) := by rw [e]; exact acts5 hχ (hr.inj r) hs
      exact before_two hm hO (hr.inj t) hT (hr.inj r) rfl A (run_rounds hχ hr r).mid hn ((ih (by omega)).2 hn)
  exact (key u htu le_rfl).1 hL

/-- **What is left of `FlagKept5`**: the case of one colour.  NOT PROVED, and not refuted. -/
def FlagKept5One : Prop := ∀ χ, Chooser χ → ∀ (n : ℕ) (col : Fin n → Fin 1) (σ : RoundSchedule (Fin n)) (p : ℕ → Config n),
  Run (step5 χ) col σ p → ∀ t u, t ≤ u → SameExt3 col (p t) → OneCircle (p t) → (∀ r, t ≤ r → r < u → ¬ Level (p r)) →
    Level (p u) → SameExt3 col (p u)

/-- **`FlagKept5` from the case of one colour.** -/
theorem flagKept5_of_one (h : FlagKept5One) : FlagKept5 := by
  intro χ hχ n m col σ p hr t u htu hS hO hno hL
  obtain ⟨a, -⟩ := hS.1
  have hm := (col a).pos
  rcases Nat.lt_or_ge m 2 with h1 | h1
  · obtain rfl : m = 1 := by omega
    exact h χ hχ n col σ p hr t u htu hS hO hno hL
  · exact flagKept5_two χ hχ n m col σ p h1 hr t u htu hS hO hno hL

/-- `FromLifts5` from the case of one colour. -/
theorem fromLifts5_of_one (h : FlagKept5One) : FromLifts5 1 := fromLifts5_of_flagKept (flagKept5_of_one h)

theorem two_le_of_twoColours (h : TwoColours col) : 2 ≤ m := by
  obtain ⟨i, j, hij⟩ := h
  have h1 := (col i).isLt
  have h2 := (col j).isLt
  have h3 : (col i : ℕ) ≠ col j := fun h => hij (Fin.ext h)
  omega

end Flag

/-! ## Lemma 1, as far as the assembly needs it -/

section Lemma1

/-- **Lemma 1 (p. 16), the form that the assembly needs**: as `Lemma1R`, but with the flag `true` only for two colours. -/
def Lemma1Two (St : StepRule) (c : ℕ) : Prop := ∀ f, LeadsTo St c
  (fun _ _ col p => (f = true → TwoColours col) ∧ Start3 f col p) (fun _ _ col p => Level p ∧ Flag3 f col p)

/-- **Lemma 1 from the bound on the lifts**, for every choice, with the constant `1`. -/
theorem lemma1_two {χ : Choice} (hχ : Chooser χ) {c : ℕ}
    (hc : EndEpochs (step5 χ) c (fun _ _ _ _ => True) fun _ _ _ p => Level p) : Lemma1Two (step5 χ) (c + 1) := by
  intro f n m col σ p hr t T hA hE
  obtain ⟨e, -⟩ := hr.ssync.1 t
  have hn : 2 ≤ n := by
    obtain ⟨i, j, hij⟩ := two_robots hr e
    have h1 := i.isLt; have h2 := j.isLt
    have h3 : (i : ℕ) ≠ j := fun h => hij (Fin.ext h)
    omega
  have e1 : (c + 1) * n = c * n + 2 + (n - 2) := by rw [add_mul, one_mul]; omega
  rw [e1] at hE
  obtain ⟨T', hE', hT⟩ := epochsBetween_split hE
  obtain ⟨u, h1, h2, h3⟩ := level_of_endEpochs hχ hr hc hE'
  have hex : ∃ u, t ≤ u ∧ Level (p u) := ⟨u, h1, h3⟩
  obtain ⟨h4, h5⟩ := Nat.find_spec hex
  have h6 : Nat.find hex ≤ u := Nat.find_min' hex ⟨h1, h3⟩
  refine ⟨Nat.find hex, h4, h6.trans (h2.trans hT.le), h5, fun hf => ?_⟩
  obtain ⟨h7, h8⟩ := hA.2 hf
  exact flagKept5_two χ hχ n m col σ p (two_le_of_twoColours (hA.1 hf)) hr t _ h4 h7 h8
    (fun r h9 h10 h11 => Nat.find_min hex h10 ⟨h9, h11⟩) h5

end Lemma1

/-! ## The assembly without `FromLifts5`

As in `RevisedThree` and `RevisedFour`, with `Lemma1Two` in place of `Lemma1R`. -/

section Assembly

variable {St : StepRule} {c : ℕ}

/-- `RevisedFour.rebuild_of` from the flag `false` alone. -/
theorem rebuild_of_half {n m : ℕ} {col : Fin n → Fin m} {σ : RoundSchedule (Fin n)} {p : ℕ → Config n}
    (h1 : Lemma1Two St c) (h3 : Lemma3R St c) (hF : Fresh3 St) (hr : Run St col σ p)
    (h2 : TwoColours col) {t v T : ℕ} (hC : Circle (p t)) (hN : ¬ NoHeir3 m (p t)) (hO : ¬ Circle (p (t + 1)))
    (hv : t + 1 ≤ v) (hT : EpochsBetween σ ((c + c) * n) v T) :
    ∃ u, t + 1 ≤ u ∧ u ≤ T ∧ Circle (p u) ∧ NoHeir3 m (p u) ∧ Silent3 m (p u) := by
  have h4 : LeadsTo St (c + c) (fun _ _ _ _ => True)
      (fun _ _ col p => False ∨ ((Circle p ∧ Flag3 false col p) ∨ (TwoColours col ∧ Last3 col p))) :=
    ((h1 false).imp (fun _ _ _ _ _ => ⟨fun h => (by cases h), fun h => (by cases h)⟩) fun _ _ _ _ h => Or.inr h).trans_or
      ((h3 false).imp (fun _ _ _ _ h => h) fun _ _ _ _ h => Or.inr h)
  obtain ⟨u, h5, h6, h7⟩ := h4 n m col σ p hr (t + 1) T trivial (epochsBetween_start hv hT)
  have hex : ∃ u, t < u ∧ u ≤ T ∧ (Circle (p u) ∨ Last3 col (p u)) := by
    refine ⟨u, h5, h6, ?_⟩
    rcases h7 with h | h | h
    · exact h.elim
    · exact Or.inl h.1
    · exact Or.inr h.2
  obtain ⟨h8, h9, h10⟩ := Nat.find_spec hex
  refine ⟨Nat.find hex, h8, h9, hF n m col σ p hr h2 t _ h8 hC hN hO (fun w h11 h12 => ?_) h10⟩
  have h13 := Nat.find_min hex h12
  exact not_or.1 fun h => h13 ⟨h11, h12.le.trans h9, h⟩

/-- **Lemma 4** (p. 20), as `RevisedFour.lemma4R_circle`, from `Lemma1Two`. -/
theorem lemma4_of_half (hS : OnCircle3 St) (h1 : Lemma1Two St c) (h3 : Lemma3R St c) (hF : Fresh3 St) :
    Lemma4R St (2 * c + 3) := by
  intro f
  cases f with
  | true => exact (lemma4_flag_of hS).mono (by omega)
  | false =>
    have e0 : LeadsTo St 2 (fun _ m col p => TwoColours col ∧ Circle p ∧ NoHeir3 m p)
        (fun _ _ col p => Grid3 col p ∧ Flag3 false col p) :=
      (to_grid_noHeir_of hS).imp (fun _ _ _ _ h => h) fun _ _ _ _ h => ⟨h.1, fun h => (by cases h)⟩
    have e1 : LeadsTo St (1 + (c + c)) (fun _ m col p => TwoColours col ∧ Circle p ∧ ¬ NoHeir3 m p)
        (fun _ m col p => (Grid3 col p ∧ Flag3 false col p) ∨
          (TwoColours col ∧ Circle p ∧ NoHeir3 m p)) := by
      rintro n m col σ p hr t T ⟨h2, ⟨a, b, hD, hC⟩, hN⟩ hT
      have hm : 0 < m := (col a).pos
      have h : Ring (p t) a b := ⟨hD, hC⟩
      have hN' := hN
      rw [noHeir3_iff hm h] at hN'
      unfold TwoGrid.NoH at hN'
      push Not at hN'
      obtain ⟨j, hja, hjb, e, he, hj⟩ := hN'
      rw [Nat.add_mul] at hT
      obtain ⟨v, hT1, hT2⟩ := epochsBetween_split hT
      obtain ⟨u, hu, hu'⟩ := hT1.mono (show 1 ≤ 1 * n by have := a.pos; omega)
      have hu' : u ≤ v := hu'
      obtain ⟨r, h5, h6, h7, h8, -⟩ := leave_run_of hS hr h2 h he hja hjb hj hu
      obtain ⟨w, h9, h10, h11, h12, -⟩ := rebuild_of_half h1 h3 hF hr h2 (by rw [h7]; exact h.circle)
        (by rw [h7]; exact hN) h8.2 (h6.trans hu') hT2
      exact ⟨w, by omega, h10, Or.inr ⟨h2, h11, h12⟩⟩
    have e2 := (e1.trans_or (e0.imp (fun _ _ _ _ h => h) fun _ _ _ _ h => Or.inr h)).imp
      (fun _ _ _ _ h => h) fun _ _ _ _ h => h.elim id id
    refine ((e2.mono (show 1 + (c + c) + 2 ≤ 2 * c + 3 by omega)).or (e0.mono (by omega))).imp
      (fun n m col p h => ?_) fun _ _ _ _ h => h
    by_cases h1 : NoHeir3 m p
    · exact Or.inr ⟨h.1, h.2.1, h1⟩
    · exact Or.inl ⟨h.1, h.2.1, h1⟩

/-- **The return G9**, as `RevisedFour.returnG9R_circle`, from `Lemma1Two`. -/
theorem returnG9_of_half (hS : OnCircle3 St) (h1 : Lemma1Two St c) (h3 : Lemma3R St c) (hF : Fresh3 St) :
    ReturnG9R St (2 * c + 10) := by
  have e1 : LeadsTo St (4 + (c + c)) (fun _ _ col p => TwoColours col ∧ Grid3 col p)
      (fun _ m col p => (SameExt3 col p ∧ OneCircle p) ∨
        (TwoColours col ∧ Circle p ∧ NoHeir3 m p ∧ Silent3 m p)) := by
    rintro n m col σ p hr t T ⟨h2, hG⟩ hT
    obtain ⟨a, b, hD, hC, -⟩ := id hG
    have hm : 0 < m := (col a).pos
    have h : Ring (p t) a b := ⟨hD, hC⟩
    have hgw := (grid3_iff h (hr.inj t) hr.twice).1 hG
    by_cases hab : col a = col b
    · exact ⟨t, le_rfl, hT.le, Or.inl (gw_sameExt3 h hgw hab)⟩
    rw [Nat.add_mul] at hT
    obtain ⟨v, hT1, hT2⟩ := epochsBetween_split hT
    obtain ⟨r, h4, h5, h6, h7, h8, -⟩ := grid_run_of (X := False) hS hr h hab hgw (fun h => h.elim)
      (hT1.mono (show 4 ≤ 4 * n by have := a.pos; omega))
    obtain ⟨w, h9, h10, h11⟩ := rebuild_of_half h1 h3 hF hr h2 h6.circle
      (fun h' => h7 ((noHeir3_iff hm h6).1 h')) h8.2 h5 hT2
    exact ⟨w, by omega, h10, Or.inr ⟨h2, h11⟩⟩
  have e2 : LeadsTo St 4 (fun _ m col p => TwoColours col ∧ Grid3 col p ∧ Silent3 m p)
      (fun _ _ col p => (SameExt3 col p ∧ OneCircle p) ∨ (SameExt3 col p ∧ OneCircle p)) :=
    (returnG9_honest_of hS).imp (fun _ _ _ _ h => ⟨h.1, h.2.1, h.2.2.honest (by
      obtain ⟨a, b, hD, hC, -⟩ := h.2.1; exact ⟨a, b, hD, hC⟩)⟩) fun _ _ _ _ h => Or.inl h
  exact (((e1.trans_or ((to_grid_silent_of hS).imp (fun _ _ _ _ h => h)
    fun _ _ _ _ h => Or.inr h)).trans_or e2).mono (by omega)).imp (fun _ _ _ _ h => h)
      fun _ _ _ _ h => h.elim id id

/-- The stage statements with `Lemma1Two` in place of `Lemma1R`. -/
structure StagePropsTwo (St : StepRule) (c : ℕ) : Prop where
  distinct : KeepsDistinct St
  oneColour : OneColour St
  lemma1 : Lemma1Two St c
  lemma3 : Lemma3R St c
  lemma4 : Lemma4R St c
  returnG9 : ReturnG9R St c
  lemma5 : Lemma5R St c
  lemma6 : Lemma6R St c

/-- `RevisedThree.to_grid3` from `Lemma1Two`. -/
theorem to_grid_two (h : StagePropsTwo St c) (f : Bool) :
    LeadsTo St (4 * c) (fun _ _ col p => (f = true → TwoColours col) ∧ Start3 f col p) fun n m col p =>
      Done St n m col p ∨ (TwoColours col ∧ Grid3 col p ∧ Flag3 f col p) := by
  have e1 : LeadsTo St c (fun _ _ col p => (f = true → TwoColours col) ∧ Start3 f col p)
      fun n m col p => Done St n m col p ∨ (Level p ∧ Flag3 f col p) :=
    (h.lemma1 f).imp (fun _ _ _ _ h => h) fun _ _ _ _ h => Or.inr h
  have e2 : LeadsTo St c (fun _ _ col p => Level p ∧ Flag3 f col p)
      fun n m col p => Done St n m col p ∨
        ((Circle p ∧ Flag3 f col p) ∨ (TwoColours col ∧ Last3 col p)) :=
    (h.lemma3 f).imp (fun _ _ _ _ h => h) fun _ _ _ _ h => Or.inr h
  have e3 : LeadsTo St c (fun _ _ col p => (Circle p ∧ Flag3 f col p) ∨ (TwoColours col ∧ Last3 col p))
      fun n m col p => Done St n m col p ∨ (Circle p ∧ Flag3 f col p) :=
    LeadsTo.or (LeadsTo.of_imp fun _ _ _ _ h => Or.inr h)
      (h.lemma6.imp (fun _ _ _ _ h => h) fun _ _ _ _ h => Or.inl h)
  have e4 : LeadsTo St c (fun _ _ col p => Circle p ∧ Flag3 f col p)
      fun n m col p => Done St n m col p ∨ (TwoColours col ∧ Grid3 col p ∧ Flag3 f col p) := by
    intro n m col σ p hr t T hA hT
    by_cases h2 : TwoColours col
    · obtain ⟨u, h3, h4, h5⟩ := h.lemma4 f n m col σ p hr t T ⟨h2, hA⟩ hT
      exact ⟨u, h3, h4, Or.inr ⟨h2, h5⟩⟩
    · exact ⟨t, le_rfl, hT.le, Or.inl (h.oneColour n m col (p t) hr.twice h2 (hr.inj t) hA.1)⟩
  exact (((e1.trans_or e2).trans_or e3).trans_or e4).mono (by omega)

/-- `RevisedThree.to_done3` from `Lemma1Two`: the return G9 speaks of two colours, so the flag is needed only for them. -/
theorem to_done_two (h : StagePropsTwo St c) : LeadsTo St (11 * c) (fun _ _ _ _ => True) (Done St) := by
  have e1 : LeadsTo St (4 * c) (fun _ _ _ _ => True)
      fun n m col p => Done St n m col p ∨ (TwoColours col ∧ Grid3 col p) :=
    (to_grid_two h false).imp (fun _ _ _ _ _ => ⟨fun h => (by cases h), fun h => (by cases h)⟩)
      fun _ _ _ _ h => h.imp id fun h => ⟨h.1, h.2.1⟩
  have e2 : LeadsTo St c (fun _ _ col p => TwoColours col ∧ Grid3 col p)
      fun n m col p => Done St n m col p ∨ (TwoColours col ∧ SameExt3 col p ∧ OneCircle p) := by
    intro n m col σ p hr t T hA hT
    obtain ⟨u, h3, h4, h5⟩ := h.returnG9 n m col σ p hr t T hA hT
    exact ⟨u, h3, h4, Or.inr ⟨hA.1, h5⟩⟩
  have e3 : LeadsTo St (4 * c) (fun _ _ col p => TwoColours col ∧ SameExt3 col p ∧ OneCircle p)
      fun n m col p => Done St n m col p ∨ (TwoColours col ∧ Grid3 col p ∧ SameExt3 col p) :=
    (to_grid_two h true).imp (fun _ _ _ _ h => ⟨fun _ => h.1, fun _ => h.2⟩)
      fun _ _ _ _ h => h.imp id fun h => ⟨h.1, h.2.1, h.2.2 rfl⟩
  have e5 : LeadsTo St c (fun _ _ col p => TwoColours col ∧ Last3 col p)
      fun n m col p => Done St n m col p ∨ Done St n m col p :=
    h.lemma6.imp (fun _ _ _ _ h => h) fun _ _ _ _ h => Or.inl h
  exact ((((e1.trans_or e2).trans_or e3).trans_or h.lemma5).trans_or e5).mono (by omega) |>.imp
    (fun _ _ _ _ h => h) fun _ _ _ _ h => h.elim id id

/-- `RevisedThree.holdsFrom_of_stages3` from `Lemma1Two`. -/
theorem holdsFrom_two (h : StagePropsTwo St c) (w : model_v_opaque.World)
    (σ : RoundSchedule (Fin w.1.n)) (s : ℕ → Fin w.1.n → ℝ) (p : ℕ → Config w.1.n)
    (hσ : IsSSync σ) (hs : ∀ t i, s t i = 1 ∨ s t i = -1) (h0 : p 0 = w.1.start)
    (hp : ∀ t, p (t + 1) = St w.1.n w.1.m w.1.col (σ t) (s t) (p t)) (T : ℕ)
    (hT : EpochsBetween σ (11 * c * w.1.n) 0 T) : opaqueGoal.holdsFrom w.1.col p T := by
  obtain ⟨-, hinj, htw⟩ := w.2
  have hr : Run St w.1.col σ p := by
    refine ⟨htw, hσ, fun t => ?_, fun t => ⟨s t, hs t, hp t⟩⟩
    induction t with
    | zero => rw [h0]; exact hinj
    | succ t ih => rw [hp t]; exact h.distinct _ _ _ htw _ _ _ (hs t) ih
  obtain ⟨u, -, huT, hsep, hfix⟩ := to_done_two h _ _ _ σ p hr 0 T trivial hT
  refine holdsFrom_monotone w.1.col p huT ⟨fun t ht => ?_, hsep⟩
  induction t, ht using Nat.le_induction with
  | base => rfl
  | succ t _ ih => rw [hp t, ih]; exact hfix _ _ (hs t)

/-- **What is left for the fifth revision without `FromLifts5`**: `Remaining5` without its field `fromLifts`.  Proved nowhere
here, and false for every `c`: its field `widenings : Widenings5 c` is false for every `c` (`SixGoalEndsThree.sixGoalEndsThree_widenings`, #7859), so `Rest5 c` is false.  This does not refute Theorem 1 for one fixed choice. -/
structure Rest5 (c : ℕ) : Prop where
  distinct : Distinct5
  lifts : Lifts5 c
  widenings : Widenings5 c
  fromWidenings : FromWidenings5 c
  fresh : Fresh5
  led : LedEnds5 c
  stale : StaleEnds5 c
  unled : UnledDrops5 c

theorem Lemma1Two.mono {d : ℕ} (hcd : c ≤ d) (h : Lemma1Two St c) : Lemma1Two St d := fun f => (h f).mono hcd

/-- The stage statements from `Rest5`, for every choice.  The hypothesis is false for every `c` (its field `widenings : Widenings5 c` is false for every `c`, #7859), so this says nothing. -/
theorem stagePropsTwo_of_rest5 {χ : Choice} (h : Rest5 c) (hχ : Chooser χ) : StagePropsTwo (step5 χ) (5 * c + 20) := by
  have h1 : Lemma1Two (step5 χ) (2 * c + 1) := (lemma1_two hχ (h.lifts χ hχ)).mono (by omega)
  have h3 : Lemma3R (step5 χ) (2 * c + 1) := fun f => (h.fromWidenings χ hχ c (h.widenings χ hχ) f).mono (by omega)
  exact {
    distinct := h.distinct χ hχ
    oneColour := oneColour_step5 χ
    lemma1 := h1.mono (by omega)
    lemma3 := fun f => (h3 f).mono (by omega)
    lemma4 := fun f => (lemma4_of_half (onCircle_step5 χ) h1 h3 (h.fresh χ hχ) f).mono (by omega)
    returnG9 := (returnG9_of_half (onCircle_step5 χ) h1 h3 (h.fresh χ hχ)).mono (by omega)
    lemma5 := (lemma5R_of_stages (h.led χ hχ) (h.stale χ hχ) (h.unled χ hχ)).mono (by omega)
    lemma6 := (lemma6R_step5 χ).mono (by omega) }

/-- **The assembly without `FromLifts5`**: the statements of `Rest5` give `Theorem1` (p. 23), with `11 (5 c + 20) n` epochs.  The hypothesis `Rest5 c` is false for every `c` (its field `widenings : Widenings5 c` is false for every `c`, #7859), so the hypothesis never holds and this says nothing.  This does not refute Theorem 1 for one fixed choice. -/
theorem theorem1_of_rest5 (h : Rest5 c) : Theorem1 :=
  theorem1_of_rule (revisedFive_equivariant chooseTwo) (11 * (5 * c + 20)) fun w σ s p hσ hs h0 hp T hT =>
    holdsFrom_two (stagePropsTwo_of_rest5 h chooser_chooseTwo) w σ s p hσ hs h0 hp T hT

/-- **The assembly, down to the waiting row of the survey.**  The hypothesis `Rest5 c` is false for every `c` (its field `widenings : Widenings5 c` is false for every `c`, #7859), so the hypothesis never holds and this says nothing; the row stays open.  This does not refute Theorem 1 for one fixed choice. -/
theorem row_of_rest5 (h : Rest5 c) :
    Claims.separation.obligation_Pyati2026Separation_v_opaque_0 model_v_opaque model_v_opaque_assumptions :=
  row_iff_theorem1.2 (theorem1_of_rest5 h)

end Assembly

end

end MobilityMatters.Survey.Separation.Opaque.FiveShallow
