module

public import MobilityMatters.Survey.Separation.Async.Program
public import MobilityMatters.Survey.Separation.Shared.PosOfCompletes

@[expose] public section

/-!
# P3 for `separation/async`: distinct columns after `n` epochs

Hub task 6872.  Source: [Flocchini2025Separation], "Asynchronous Separation of Unconscious Colored
Robots", Section III, p. 187 (robots with one abscissa), in the repaired form of rule A (`Spread` in
`Async/Program.lean`: the lowest robot of a shared column moves sideways by a fifth of the distance to
the nearest other column).  This is a part of "Theorem 2, for SEPARATELINES with corrections D1, D3,
D4, D5, rule A and the rule for `n = 4`", never of the algorithm as printed.

| source | Lean name | status |
|---|---|---|
| rule A (repair of p. 187): one destination, at most `1/5` of the way to every other column | `Columns.spread_dest` | PROVED |
| the same for a *Look* of the model, with a non-rigid stop (p. 185) | `Columns.stopOf_spread` | PROVED |
| the invariant while two robots share an abscissa, for outdated *Looks* too | `Columns.Inv`, `Columns.invAt_succ` | PROVED |
| one epoch frees one more robot of every column | `Columns.freed_epoch` | PROVED |
| distinct abscissae at some time within `n` epochs | `Columns.exists_distinct_columns` | PROVED |
| P3: distinct abscissae after `C n` epochs, and for ever | `P3_columns` | STATED ONLY |
| P3 from P2, with `C = 1` | `P3_columns_of_P2_order` | PROVED (CONDITIONAL: P2, `P2_order` of `Async/Program.lean`) |
| Theorem 2 (p. 189), the survey row | none | NOT STATED here |

**The hypothesis.**  `P3_columns_of_P2_order` takes P2 (once the abscissae are distinct, their order is
kept for ever) as an explicit hypothesis; it is the subject of the sibling task 6871 and is not proved
here.  It is used only for the words "and for ever".  That distinct abscissae are reached within `n`
epochs is proved without it.

## The proof

As long as two robots share an abscissa, every *Look* applies rule A, so no other rule has a pending
move.  Let `S` be the start.  The invariant `Inv` says: nobody changes its height; each robot is
between its starting column and its target; a target is at most a fifth of the way to every other
starting column; the robots of one starting column leave it from the lowest one up, each less far than
the previous one already is; the highest robot of a starting column stays.  So two robots that share an
abscissa stand on their common starting column.

In one epoch the lowest robot left on a shared column looks, gets a target off the column and arrives.
Moves are non-rigid, but a stop is the target or at least `δ > 0` away, so the robot has left; a robot
that left never returns.  Hence after `k` epochs the `k` lowest robots of every starting column have
left it, except the highest one, and `n` epochs are enough.  With one column only, the first move goes
sideways by the vertical distance to the next robot, and the same argument applies.

## Check on small cases (evidence, not proof)

A simulation of rule A alone (exact fractions, outdated *Looks*, non-rigid stops; `n ≤ 16`, one to
three columns) never began more than `n - 1` epochs.  A column of many robots does need more epochs: with
one column and the higher robots activated first it was exactly `n - 1` for `n = 2, 3, 5, 8, 12, 16`.
-/

namespace MobilityMatters.Survey.Separation.Async.Columns

open MobilityMatters.Common
open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Assemble.Plane.Separation
open MobilityMatters.Assemble.Plane.SeparationAsync
open MobilityMatters.Assemble.PlaneEvents
open MobilityMatters.Survey.Separation.AsyncModel

noncomputable section

open scoped Classical

variable {m n : ℕ}

/-! ## Rule A: one destination, and how far it is -/

theorem sel_pos {A X Y : Prop} (h : A) : Sel A X Y ↔ X := by simp [Sel, h]

theorem sel_neg {A X Y : Prop} (h : ¬ A) : Sel A X Y ↔ Y := by simp [Sel, h]

/-- The robot is the lowest one of a shared column. -/
def Low (own : P) (O : Seen m) : Prop :=
  (∃ q ∈ O, q.1 0 = own 0) ∧ ∀ q ∈ O, q.1 0 = own 0 → own 1 < q.1 1

/-- There is a nearest other column. -/
theorem exists_nearest (σ : ℝ) {own : P} {O : Seen m} (h : ∃ q ∈ O, q.1 0 ≠ own 0) :
    ∃ q ∈ O, q.1 0 ≠ own 0 ∧ ∀ q' ∈ O, q'.1 0 ≠ own 0 → Nearer σ own q.1 q'.1 := by
  obtain ⟨q0, hq0, hne⟩ := h
  obtain ⟨q1, hq1, hmin⟩ := (O.filter fun q => q.1 0 ≠ own 0).exists_min_image
    (fun q => |q.1 0 - own 0|) ⟨q0, Finset.mem_filter.2 ⟨hq0, hne⟩⟩
  obtain ⟨q2, hq2, hmax⟩ := ((O.filter fun q => q.1 0 ≠ own 0).filter
    fun q => |q.1 0 - own 0| = |q1.1 0 - own 0|).exists_max_image
    (fun q => σ * (q.1 0 - own 0)) ⟨q1, Finset.mem_filter.2 ⟨hq1, rfl⟩⟩
  rw [Finset.mem_filter, Finset.mem_filter] at hq2
  refine ⟨q2, hq2.1.1, hq2.1.2, fun q' hq' hne' => ?_⟩
  have h1 := hmin q' (Finset.mem_filter.2 ⟨hq', hne'⟩)
  rcases h1.lt_or_eq with h | h
  · exact Or.inl (lt_of_eq_of_lt hq2.2 h)
  · exact Or.inr ⟨hq2.2.trans h,
      hmax q' (Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨hq', hne'⟩, h.symm⟩)⟩

/-- The nearest other column has one abscissa. -/
theorem nearer_antisymm {σ : ℝ} (hσ : σ ≠ 0) {own q q' : P} (h : Nearer σ own q q')
    (h' : Nearer σ own q' q) : q 0 = q' 0 := by
  rcases h with h | ⟨h1, h2⟩ <;> rcases h' with h' | ⟨h1', h2'⟩
  · exact absurd h h'.not_gt
  · exact absurd h1' h.ne'
  · exact absurd h1 h'.ne'
  · have := mul_left_cancel₀ hσ (le_antisymm h2 h2')
    linarith

theorem plane_ext {p q : P} (h0 : p 0 = q 0) (h1 : p 1 = q 1) : p = q := by
  ext i; fin_cases i
  · exact h0
  · exact h1

/-- **The destination of rule A**, with at least two colours in sight: the lowest robot of a shared
column goes sideways, at most a fifth of the way to every other column; all others stay. -/
theorem spread_dest {σ : ℝ} (hσ : σ ≠ 0) {own : P} {O : Seen m} (hK : ¬ (pal O).card ≤ 1)
    (hs : Shared own O) :
    (worldDest σ own O = own ∧ ¬ Low own O) ∨
      (Low own O ∧ worldDest σ own O 1 = own 1 ∧ worldDest σ own O 0 ≠ own 0 ∧
        ∀ q ∈ O, q.1 0 ≠ own 0 → 5 * |worldDest σ own O 0 - own 0| ≤ |q.1 0 - own 0|) := by
  have key : ∀ z, Step σ own O z ↔ Spread σ own O z := fun z => by
    unfold Step
    rw [sel_neg (fun h => hK h.1), sel_pos hs]
  by_cases hl : Low own O
  swap
  · refine Or.inl ⟨worldDest_eq ((key own).2 ((sel_neg hl).2 rfl)) fun t' h' => ?_, hl⟩
    exact (sel_neg hl).1 ((key t').1 h')
  right
  refine ⟨hl, ?_⟩
  by_cases hc : AllCol own O
  · obtain ⟨q0, hq0, -⟩ := hl.1
    obtain ⟨q, hq, hmin⟩ := O.exists_min_image (fun q => q.1 1) ⟨q0, hq0⟩
    have e : worldDest σ own O = !₂[own 0 + σ * (q.1 1 - own 1), own 1] := by
      refine worldDest_eq ((key _).2 ((sel_pos hl).2 ⟨by simp, (sel_pos hc).2
        ⟨q, hq, hmin, by simp⟩⟩)) fun t' h' => ?_
      obtain ⟨h1, h2⟩ := (sel_pos hl).1 ((key t').1 h')
      obtain ⟨q', hq', hmin', h3⟩ := (sel_pos hc).1 h2
      have : q'.1 1 = q.1 1 := le_antisymm (hmin' q hq) (hmin q' hq')
      rw [this] at h3
      exact plane_ext (by simp; linarith) (by simpa using h1)
    have hlt := hl.2 q hq (hc q hq)
    refine ⟨by rw [e]; simp, ?_, fun q' hq' hne => absurd (hc q' hq') hne⟩
    rw [e]
    simpa [hσ] using (sub_pos.2 hlt).ne'
  · have hex : ∃ q ∈ O, q.1 0 ≠ own 0 := by
      unfold AllCol at hc; push Not at hc; exact hc
    obtain ⟨q, hq, hne, hnear⟩ := exists_nearest σ hex
    have e : worldDest σ own O = !₂[own 0 + (q.1 0 - own 0) / 5, own 1] := by
      refine worldDest_eq ((key _).2 ((sel_pos hl).2 ⟨by simp, (sel_neg hc).2
        ⟨q, hq, hne, hnear, by simp⟩⟩)) fun t' h' => ?_
      obtain ⟨h1, h2⟩ := (sel_pos hl).1 ((key t').1 h')
      obtain ⟨q', hq', hne', hnear', h3⟩ := (sel_neg hc).1 h2
      have := nearer_antisymm hσ (hnear' q hq hne) (hnear q' hq' hne')
      rw [this] at h3
      exact plane_ext (by simp; linarith) (by simpa using h1)
    have e0 : worldDest σ own O 0 - own 0 = (q.1 0 - own 0) / 5 := by rw [e]; simp
    refine ⟨by rw [e]; simp, fun h => ?_, fun q' hq' hne' => ?_⟩
    · rw [h, sub_self] at e0
      exact hne (by linarith)
    · rw [e0, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 5), mul_div_cancel₀ _ (by norm_num)]
      rcases hnear q' hq' hne' with h | h
      · exact h.le
      · exact h.1.le

/-! ## Rule A for a robot of a configuration -/

/-- Robot `i` is the lowest one of a shared column. -/
def LowAt (p : Fin n → P) (i : Fin n) : Prop :=
  (∃ j, j ≠ i ∧ p j 0 = p i 0) ∧ ∀ j, j ≠ i → p j 0 = p i 0 → p i 1 < p j 1

theorem mem_othersOf {cfg : Fin n → P × Fin m} {i : Fin n} {q : P × Fin m} :
    q ∈ othersOf cfg i ↔ ∃ j, j ≠ i ∧ cfg j = q := by
  simp [othersOf]

/-- What robot `i` aims at after a *Look* of the configuration `cfg`: the stop point of the move to
the destination of the program. -/
def stopOf (δ : ℝ) (adv : PlaneAdv n) (cfg : Fin n → P × Fin m) (i : Fin n) : P :=
  (colouredSystem (axesAt δ) n m).move adv cfg i (program.dest m
    (ColouredView.ofSnapshot ((colouredSystem (axesAt δ) n m).look adv cfg i)))

/-- **A *Look* while two robots share an abscissa**: the lowest robot of a shared column gets a
target off its column, at most a fifth of the way to every other column; all others stay. -/
theorem stopOf_spread {δ : ℝ} (hδ : 0 < δ) {adv : PlaneAdv n}
    (hF : FramesOk (framesValue (axesAt δ).frames) adv) {p : Fin n → P} {c : Fin n → Fin m}
    (hc : ∀ i, ∃ j, j ≠ i ∧ c j = c i) (h2 : ∃ i j, c i ≠ c j) (hp : Function.Injective p)
    (hn : ∃ i j, i ≠ j ∧ p i 0 = p j 0) (i : Fin n) :
    (stopOf δ adv (fun j => (p j, c j)) i = p i ∧ ¬ LowAt p i) ∨
      (LowAt p i ∧ stopOf δ adv (fun j => (p j, c j)) i 1 = p i 1 ∧
        stopOf δ adv (fun j => (p j, c j)) i 0 ≠ p i 0 ∧
        ∀ j, p j 0 ≠ p i 0 →
          5 * |stopOf δ adv (fun j => (p j, c j)) i 0 - p i 0| ≤ |p j 0 - p i 0|) := by
  set cfg : Fin n → P × Fin m := fun j => (p j, c j) with hcfg
  have hσ : (adv.frames i).R 0 0 ≠ 0 := by
    have h : (adv.frames i).R 0 0 = 1 ∨ (adv.frames i).R 0 0 = -1 :=
      (AxisMap.ofFrame (adv.frames i) (hF i)).hε
    rcases h with h | h <;> rw [h] <;> norm_num
  have hK : ¬ (pal (othersOf cfg i)).card ≤ 1 := by
    intro h
    rw [Finset.card_le_one] at h
    have hm : ∀ k, c k ∈ pal (othersOf cfg i) := by
      intro k
      unfold pal
      rw [Finset.mem_image]
      by_cases hk : k = i
      · obtain ⟨j, hj, hjc⟩ := hc i
        exact ⟨cfg j, mem_othersOf.2 ⟨j, hj, rfl⟩, by rw [hk]; exact hjc⟩
      · exact ⟨cfg k, mem_othersOf.2 ⟨k, hk, rfl⟩, rfl⟩
    obtain ⟨a, b, hab⟩ := h2
    exact hab (h _ (hm a) _ (hm b))
  have hpos : ∀ k, p k ∈ pos (p i) (othersOf cfg i) := by
    intro k
    unfold pos
    by_cases hk : k = i
    · rw [hk]; exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem
        (Finset.mem_image.2 ⟨cfg k, mem_othersOf.2 ⟨k, hk, rfl⟩, rfl⟩)
  have hs : Shared (p i) (othersOf cfg i) := by
    obtain ⟨a, b, hab, h⟩ := hn
    exact ⟨p a, hpos a, p b, hpos b, fun h' => hab (hp h'), h⟩
  have hlow : Low (p i) (othersOf cfg i) ↔ LowAt p i := by
    constructor
    · rintro ⟨⟨q, hq, hq0⟩, h⟩
      obtain ⟨j, hj, rfl⟩ := mem_othersOf.1 hq
      exact ⟨⟨j, hj, hq0⟩, fun k hk hk0 => h (cfg k) (mem_othersOf.2 ⟨k, hk, rfl⟩) hk0⟩
    · rintro ⟨⟨j, hj, hj0⟩, h⟩
      refine ⟨⟨cfg j, mem_othersOf.2 ⟨j, hj, rfl⟩, hj0⟩, fun q hq hq0 => ?_⟩
      obtain ⟨k, hk, rfl⟩ := mem_othersOf.1 hq
      exact h k hk hq0
  have hmv : NonRigidMove δ (p i) (worldDest ((adv.frames i).R 0 0) (p i) (othersOf cfg i))
      (stopOf δ adv cfg i) := by
    have h := colouredSystem_move_nonRigid (axesAt δ) n m rfl adv cfg i (program.dest m
      (ColouredView.ofSnapshot ((colouredSystem (axesAt δ) n m).look adv cfg i)))
    rw [program_look δ adv cfg i hF] at h
    exact h
  generalize stopOf δ adv cfg i = z at hmv ⊢
  have hd := spread_dest hσ hK hs
  rw [hlow] at hd
  generalize worldDest ((adv.frames i).R 0 0) (p i) (othersOf cfg i) = D at hmv hd
  obtain ⟨hseg, hstop⟩ := hmv
  rcases hd with ⟨rfl, hl⟩ | ⟨hl, h1, h0, hq⟩
  · rw [segment_same] at hseg
    exact Or.inl ⟨hseg, hl⟩
  · right
    obtain ⟨a, b, ha, hb, hab, hz⟩ := hseg
    have z0 : z 0 - p i 0 = b * (D 0 - p i 0) := by
      rw [← hz]; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      rw [← eq_sub_iff_add_eq] at hab; rw [hab]; ring
    have z1 : z 1 = p i 1 := by
      rw [← hz]; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      rw [h1, ← add_mul, hab, one_mul]
    refine ⟨hl, z1, fun h => ?_, fun j hj => ?_⟩
    · have hzp : z = p i := plane_ext h z1
      rcases hstop with h' | h'
      · exact h0 (by rw [← h', h])
      · rw [hzp, dist_self] at h'; linarith
    · have hji : j ≠ i := fun h => hj (by rw [h])
      have h5 := hq (cfg j) (mem_othersOf.2 ⟨j, hji, rfl⟩) hj
      refine le_trans ?_ h5
      rw [z0, abs_mul, abs_of_nonneg hb]
      nlinarith [abs_nonneg (D 0 - p i 0)]

/-! ## The invariant

`S` is the start, `p` the present positions, `g` the targets: the target of a robot that is moving,
the stop point already fixed for a robot that has looked, the position of a waiting robot. -/

/-- **The invariant of rule A**, as long as two robots have shared an abscissa. -/
structure Inv (S p g : Fin n → P) : Prop where
  /-- nobody changes its height -/
  hp : ∀ i, p i 1 = S i 1
  /-- nobody will change its height -/
  hg : ∀ i, g i 1 = S i 1
  /-- a robot is between its starting column and its target -/
  btw : ∀ i, ∃ l : ℝ, 0 ≤ l ∧ l ≤ 1 ∧ p i 0 - S i 0 = l * (g i 0 - S i 0)
  /-- a target is at most a fifth of the way to every other starting column -/
  inter : ∀ i j, S j 0 ≠ S i 0 → 5 * |g i 0 - S i 0| ≤ |S j 0 - S i 0|
  /-- robots of one starting column leave it from the lowest one up, each less far than the
  previous one already is -/
  lower : ∀ i j, S i 0 = S j 0 → S i 1 < S j 1 → g j 0 ≠ S j 0 → |g j 0 - S j 0| < |p i 0 - S j 0|
  /-- the highest robot of a starting column has no target off it -/
  top : ∀ i, g i 0 ≠ S i 0 → ∃ j, S j 0 = S i 0 ∧ S i 1 < S j 1

theorem Inv.start (S : Fin n → P) : Inv S S S where
  hp _ := rfl
  hg _ := rfl
  btw _ := ⟨0, le_rfl, zero_le_one, by simp⟩
  inter i j _ := by simp
  lower _ _ _ _ h := absurd rfl h
  top _ h := absurd rfl h

namespace Inv

variable {S p g : Fin n → P}

theorem le (h : Inv S p g) (i : Fin n) : |p i 0 - S i 0| ≤ |g i 0 - S i 0| := by
  obtain ⟨l, h0, h1, e⟩ := h.btw i
  rw [e, abs_mul, abs_of_nonneg h0]
  nlinarith [abs_nonneg (g i 0 - S i 0)]

theorem target_home (h : Inv S p g) {i : Fin n} (hi : g i 0 = S i 0) : p i 0 = S i 0 := by
  have := h.le i
  rw [hi, sub_self, abs_zero] at this
  exact sub_eq_zero.1 (abs_nonpos_iff.1 this)

/-- A robot that is not the lowest one of its column still stands on its starting column. -/
theorem home_of_lt (h : Inv S p g) {i j : Fin n} (hS : S i 0 = S j 0) (hlt : S i 1 < S j 1)
    (hij : p i 0 = p j 0) : p j 0 = S j 0 := by
  by_contra hne
  have := h.lower i j hS hlt fun h' => hne (h.target_home h')
  rw [hij] at this
  exact absurd this (h.le j).not_gt

/-- **Robots that share an abscissa stand on their common starting column.** -/
theorem home (h : Inv S p g) (hS : Function.Injective S) {i j : Fin n} (hne : i ≠ j)
    (hij : p i 0 = p j 0) : S i 0 = S j 0 ∧ p i 0 = S i 0 := by
  have hs : S i 0 = S j 0 := by
    by_contra hs
    have h1 := h.inter i j (Ne.symm hs)
    have h2 := h.inter j i hs
    have h3 := h.le i
    have h4 := h.le j
    have h5 : |S j 0 - S i 0| ≤ |p i 0 - S i 0| + |p j 0 - S j 0| := by
      have := abs_sub (p i 0 - S i 0) (p j 0 - S j 0)
      rwa [show p i 0 - S i 0 - (p j 0 - S j 0) = S j 0 - S i 0 by rw [hij]; ring] at this
    have h6 : 0 < |S j 0 - S i 0| := abs_pos.2 (sub_ne_zero.2 (Ne.symm hs))
    rw [abs_sub_comm (S i 0)] at h2
    linarith
  refine ⟨hs, ?_⟩
  rcases lt_trichotomy (S i 1) (S j 1) with hl | hl | hl
  · rw [hij, hs]; exact h.home_of_lt hs hl hij
  · exact absurd (hS (plane_ext hs hl)) hne
  · exact h.home_of_lt hs.symm hl hij.symm

theorem injective (h : Inv S p g) (hS : Function.Injective S) : Function.Injective p := by
  intro i j hij
  by_contra hne
  have h1 := (h.home hS hne (by rw [hij])).1
  exact hne (hS (plane_ext h1 (by rw [← h.hp, ← h.hp, hij])))

/-- The highest robot of a starting column stands on it. -/
theorem exists_top (h : Inv S p g) (i : Fin n) :
    ∃ k, S k 0 = S i 0 ∧ p k 0 = S i 0 ∧ ∀ j, S j 0 = S i 0 → S j 1 ≤ S k 1 := by
  obtain ⟨k, hk, hmax⟩ := (Finset.univ.filter fun j => S j 0 = S i 0).exists_max_image
    (fun j => S j 1) ⟨i, by simp⟩
  have hk' : S k 0 = S i 0 := (Finset.mem_filter.1 hk).2
  have hmax' : ∀ j, S j 0 = S i 0 → S j 1 ≤ S k 1 := fun j hj =>
    hmax j (Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩)
  refine ⟨k, hk', ?_, hmax'⟩
  rw [← hk']
  apply h.target_home
  by_contra hne
  obtain ⟨j, hj, hlt⟩ := h.top k hne
  exact absurd (hmax' j (hj.trans hk')) hlt.not_ge

/-- One robot advances towards its target. -/
theorem move (h : Inv S p g) {i : Fin n} {q : P} (hq : q ∈ segment ℝ (p i) (g i)) :
    Inv S (Function.update p i q) g ∧ |p i 0 - S i 0| ≤ |q 0 - S i 0| := by
  obtain ⟨a, b, ha, hb, hab, hz⟩ := hq
  obtain ⟨l, l0, l1, e⟩ := h.btw i
  have ha' : a = 1 - b := by linarith
  have q1 : q 1 = S i 1 := by
    rw [← hz]; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rw [h.hp, h.hg, ← add_mul, hab, one_mul]
  have q0 : q 0 - S i 0 = (l + b * (1 - l)) * (g i 0 - S i 0) := by
    rw [← hz]; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rw [ha']; linear_combination (1 - b) * e
  have hb1 : b ≤ 1 := by linarith
  have hl : l ≤ l + b * (1 - l) := by nlinarith
  have hle : |p i 0 - S i 0| ≤ |q 0 - S i 0| := by
    rw [e, q0, abs_mul, abs_mul, abs_of_nonneg l0, abs_of_nonneg (l0.trans hl)]
    exact mul_le_mul_of_nonneg_right hl (abs_nonneg _)
  refine ⟨⟨fun j => ?_, h.hg, fun j => ?_, h.inter, fun j k hS hlt hk => ?_, h.top⟩, hle⟩
  · by_cases hj : j = i
    · subst hj; rw [Function.update_self]; exact q1
    · rw [Function.update_of_ne hj]; exact h.hp j
  · by_cases hj : j = i
    · subst hj; rw [Function.update_self]
      exact ⟨_, l0.trans hl, by nlinarith, q0⟩
    · rw [Function.update_of_ne hj]; exact h.btw j
  · have := h.lower j k hS hlt hk
    by_cases hj : j = i
    · subst hj; rw [Function.update_self, ← hS]
      rw [← hS] at this
      exact this.trans_le hle
    · rw [Function.update_of_ne hj]; exact this

/-- The lowest robot of a shared column gets a target by rule A. -/
theorem look (h : Inv S p g) (hS : Function.Injective S) {i : Fin n} {z : P} (hl : LowAt p i)
    (z1 : z 1 = p i 1) (hz : ∀ j, p j 0 ≠ p i 0 → 5 * |z 0 - p i 0| ≤ |p j 0 - p i 0|) :
    Inv S p (Function.update g i z) := by
  obtain ⟨⟨a, hai, ha0⟩, hlow⟩ := hl
  have hi : p i 0 = S i 0 := (h.home hS (Ne.symm hai) ha0.symm).2
  refine ⟨h.hp, fun j => ?_, fun j => ?_, fun j k hjk => ?_, fun j k hjk hlt hk => ?_,
    fun j hj => ?_⟩
  · by_cases hj : j = i
    · subst hj; rw [Function.update_self, z1]; exact h.hp j
    · rw [Function.update_of_ne hj]; exact h.hg j
  · by_cases hj : j = i
    · subst hj; exact ⟨0, le_rfl, zero_le_one, by rw [hi]; ring⟩
    · rw [Function.update_of_ne hj]; exact h.btw j
  · by_cases hj : j = i
    · subst hj; rw [Function.update_self]
      obtain ⟨t, -, ht, -⟩ := h.exists_top k
      have := hz t (by rw [ht, hi]; exact hjk)
      rwa [ht, hi] at this
    · rw [Function.update_of_ne hj]; exact h.inter j k hjk
  · by_cases hki : k = i
    · subst hki
      rw [Function.update_self] at hk ⊢
      have hjk' : j ≠ k := fun e => by rw [e] at hlt; exact lt_irrefl _ hlt
      have hne : p j 0 ≠ p k 0 := fun e => by
        have := hlow j hjk' e
        rw [h.hp, h.hp] at this
        exact absurd this hlt.not_gt
      have h5 := hz j hne
      rw [hi] at h5 hne
      have : 0 < |p j 0 - S k 0| := abs_pos.2 (sub_ne_zero.2 hne)
      have := abs_nonneg (z 0 - S k 0)
      linarith
    · rw [Function.update_of_ne hki] at hk ⊢
      exact h.lower j k hjk hlt hk
  · by_cases hji : j = i
    · subst hji
      have hh := h.home hS hai ha0
      refine ⟨a, hh.1, ?_⟩
      have := hlow a hai ha0
      rwa [h.hp, h.hp] at this
    · rw [Function.update_of_ne hji] at hj
      exact h.top j hj

end Inv

/-! ## One event -/

/-- The target of robot `i` in the state `s`. -/
def aimOf {δ : ℝ} (s : EState (colouredSystem (axesAt δ) n m) (Fin m)) (i : Fin n) : P :=
  match s.phase i with
  | .idle => (s.conf i).1.1
  | .looked a cf => stopOf δ a cf i
  | .moving y => y

/-- The position of robot `i` in the state `s`. -/
def placeOf {δ : ℝ} (s : EState (colouredSystem (axesAt δ) n m) (Fin m)) (i : Fin n) : P :=
  (s.conf i).1.1

/-- Lights and internal states are the fixed colours. -/
def Coloured {δ : ℝ} (c : Fin n → Fin m) (s : EState (colouredSystem (axesAt δ) n m) (Fin m)) :
    Prop :=
  ∀ i, (s.conf i).1.2 = c i ∧ (s.conf i).2 = c i

/-- A property of an updated function at one place. -/
theorem update_ind {α : Type*} {f : Fin n → α} {i j : Fin n} {v : α} (F : α → Prop)
    (h1 : j = i → F v) (h2 : j ≠ i → F (f j)) : F (Function.update f i v j) := by
  by_cases h : j = i
  · subst h; rw [Function.update_self]; exact h1 rfl
  · rw [Function.update_of_ne h]; exact h2 h

/-- **One event**: nothing changes, or one robot advances towards its target, or one waiting robot
looks and gets a target. -/
theorem run_cases {δ : ℝ} {c : Fin n → Fin m} (j0 : Fin m)
    (s : EState (colouredSystem (axesAt δ) n m) (Fin m)) (hc : Coloured c s) (adv : PlaneAdv n)
    (e : Ev n P) (s' : EState (colouredSystem (axesAt δ) n m) (Fin m))
    (hs' : s' = s.run (progAlg (axesAt δ) program n m j0) (colouredPaths (axesAt δ) n m) adv e) :
    Coloured c s' ∧ ((placeOf s' = placeOf s ∧ aimOf s' = aimOf s) ∨
      (∃ i, ∃ q ∈ segment ℝ (placeOf s i) (aimOf s i),
        placeOf s' = Function.update (placeOf s) i q ∧ aimOf s' = aimOf s) ∨
      ∃ i, s.phase i = .idle ∧ placeOf s' = placeOf s ∧
        aimOf s' = Function.update (aimOf s) i (stopOf δ adv s.seen i)) := by
  have stay : s' = s → Coloured c s' ∧ ((placeOf s' = placeOf s ∧ aimOf s' = aimOf s) ∨
      (∃ i, ∃ q ∈ segment ℝ (placeOf s i) (aimOf s i),
        placeOf s' = Function.update (placeOf s) i q ∧ aimOf s' = aimOf s) ∨
      ∃ i, s.phase i = .idle ∧ placeOf s' = placeOf s ∧
        aimOf s' = Function.update (aimOf s) i (stopOf δ adv s.seen i)) := by
    rintro rfl; exact ⟨hc, Or.inl ⟨rfl, rfl⟩⟩
  -- the robot `i` moves to `q` on its way to `y`, and its phase becomes `f`
  have advance : ∀ (i : Fin n) (q y : P) (f : Phase (colouredSystem (axesAt δ) n m)),
      s.phase i = .moving y → q ∈ segment ℝ (placeOf s i) y → (f = .moving y ∨ (f = .idle ∧ q = y)) →
      s' = ⟨Function.update s.conf i ((q, (s.conf i).1.2), (s.conf i).2),
        Function.update s.phase i f⟩ → Coloured c s' ∧
      ∃ i, ∃ q ∈ segment ℝ (placeOf s i) (aimOf s i),
        placeOf s' = Function.update (placeOf s) i q ∧ aimOf s' = aimOf s := by
    intro i q y f hpi hq hf hs
    have haim : aimOf s i = y := by unfold aimOf; rw [hpi]
    have hplace : ∀ j, placeOf s' j = Function.update (placeOf s) i q j := by
      intro j
      rw [hs]
      by_cases hj : j = i
      · subst hj
        rw [Function.update_self]
        exact update_ind (α := (P × Fin m) × Fin m) (fun x => x.1.1 = q) (fun _ => rfl)
          (fun h => absurd rfl h)
      · rw [Function.update_of_ne hj]
        exact update_ind (α := (P × Fin m) × Fin m) (fun x => x.1.1 = placeOf s j)
          (fun h => absurd h hj) (fun _ => rfl)
    refine ⟨fun j => ?_, i, q, by rw [haim]; exact hq, funext hplace, funext fun j => ?_⟩
    · rw [hs]
      exact update_ind (α := (P × Fin m) × Fin m) (fun x => x.1.2 = c j ∧ x.2 = c j)
        (fun h => by subst h; exact hc j) (fun _ => hc j)
    · have hph : s'.phase j = Function.update s.phase i f j := by rw [hs]
      by_cases hj : j = i
      · subst hj
        rw [Function.update_self] at hph
        rw [haim]
        have h1 := hplace j
        rw [Function.update_self] at h1
        unfold aimOf
        rcases hf with hf | ⟨hf, hqy⟩
        · rw [hph, hf]
        · rw [hph, hf]; exact h1.trans hqy
      · rw [Function.update_of_ne hj] at hph
        have h1 := hplace j
        rw [Function.update_of_ne hj] at h1
        unfold aimOf
        rw [hph]
        cases s.phase j with
        | idle => exact h1
        | looked a cf => rfl
        | moving y => rfl
  cases e with
  | idle => exact stay hs'
  | look i =>
    cases hpi : s.phase i with
    | idle =>
      have e' : s' = ⟨s.conf, Function.update s.phase i (.looked adv s.seen)⟩ := by
        rw [hs']; simp only [EState.run, hpi]
      subst e'
      refine ⟨hc, Or.inr (Or.inr ⟨i, hpi, rfl, funext fun j => ?_⟩)⟩
      by_cases hj : j = i
      · subst hj
        rw [Function.update_self]
        simp only [aimOf, Function.update_self]
      · rw [Function.update_of_ne hj]
        simp only [aimOf, Function.update_of_ne hj]
    | looked a cf => exact stay (by rw [hs']; simp only [EState.run, hpi])
    | moving y => exact stay (by rw [hs']; simp only [EState.run, hpi])
  | compute i =>
    cases hpi : s.phase i with
    | idle => exact stay (by rw [hs']; simp only [EState.run, hpi])
    | moving y => exact stay (by rw [hs']; simp only [EState.run, hpi])
    | looked a cf =>
      have e' : s' = ⟨Function.update s.conf i
          (((s.conf i).1.1, (s.conf i).2), (s.conf i).2),
          Function.update s.phase i (.moving (stopOf δ a cf i))⟩ := by
        rw [hs']; simp only [EState.run, hpi]; rfl
      have hplace : ∀ j, placeOf s' j = placeOf s j := by
        intro j
        rw [e']
        exact update_ind (α := (P × Fin m) × Fin m) (fun x => x.1.1 = placeOf s j)
          (fun h => by subst h; rfl) (fun _ => rfl)
      refine ⟨fun j => ?_, Or.inl ⟨funext hplace, funext fun j => ?_⟩⟩
      · rw [e']
        exact update_ind (α := (P × Fin m) × Fin m) (fun x => x.1.2 = c j ∧ x.2 = c j)
          (fun h => by subst h; exact ⟨(hc j).2, (hc j).2⟩) (fun _ => hc j)
      · have hph : s'.phase j = Function.update s.phase i (.moving (stopOf δ a cf i)) j := by
          rw [e']
        have h1 := hplace j
        by_cases hj : j = i
        · subst hj
          rw [Function.update_self] at hph
          unfold aimOf; rw [hph, hpi]
        · rw [Function.update_of_ne hj] at hph
          unfold aimOf
          rw [hph]
          cases s.phase j with
          | idle => exact h1
          | looked a cf => rfl
          | moving y => rfl
  | progress i q =>
    cases hpi : s.phase i with
    | idle => exact stay (by rw [hs']; simp only [EState.run, hpi])
    | looked a cf => exact stay (by rw [hs']; simp only [EState.run, hpi])
    | moving y =>
      by_cases hq : (colouredPaths (axesAt δ) n m).on (s.conf i).1.1 y q
      · have h := advance i q y (.moving y) hpi hq (Or.inl rfl) (by
          rw [hs', ← hpi, Function.update_eq_self]
          simp only [EState.run, hpi, ite_eq_left hq])
        exact ⟨h.1, Or.inr (Or.inl h.2)⟩
      · exact stay (by rw [hs']; simp only [EState.run, hpi, ite_eq_right hq])
  | arrive i =>
    cases hpi : s.phase i with
    | idle => exact stay (by rw [hs']; simp only [EState.run, hpi])
    | looked a cf => exact stay (by rw [hs']; simp only [EState.run, hpi])
    | moving y =>
      have h := advance i y y .idle hpi (right_mem_segment ℝ _ _) (Or.inr ⟨rfl, rfl⟩) (by
        rw [hs']; simp only [EState.run, hpi])
      exact ⟨h.1, Or.inr (Or.inl h.2)⟩

/-! ## Runs -/

section Run

variable {δ : ℝ} {w : SepWorld} (r : SepERun (axesAt δ) program w.1 w.junk)

/-- The target of robot `i` at time `t`. -/
def aimAt (t : ℕ) (i : Fin w.1.n) : P := aimOf (r.state t) i

/-- Two robots have one abscissa at time `t`. -/
def SharedAt (t : ℕ) : Prop := ∃ i j, i ≠ j ∧ r.posAt t i 0 = r.posAt t j 0

/-- The invariant at time `t`. -/
def InvAt (t : ℕ) : Prop :=
  Inv w.1.start (r.posAt t) (aimAt r t) ∧ Coloured w.1.col (r.state t)

variable {r}

theorem invAt_zero (hr : EAdmitted (axesAt δ) w.1 r) : InvAt r 0 := by
  have hp : r.posAt 0 = w.1.start := by
    funext i
    show (r.c₀ i).1.1 = _
    rw [hr.1]; rfl
  have hg : aimAt r 0 = w.1.start := by rw [← hp]; rfl
  refine ⟨?_, fun i => ?_⟩
  · rw [hp, hg]; exact Inv.start _
  · show (r.c₀ i).1.2 = _ ∧ (r.c₀ i).2 = _
    rw [hr.1]; exact ⟨rfl, rfl⟩

/-- The target that a *Look* at time `t` gives, while two robots share an abscissa. -/
theorem look_target (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r)
    (h2 : ∃ i j, w.1.col i ≠ w.1.col j) {t : ℕ} (h : InvAt r t) (hs : SharedAt r t)
    (i : Fin w.1.n) :
    (stopOf δ (r.adv t) (r.state t).seen i = r.posAt t i ∧ ¬ LowAt (r.posAt t) i) ∨
      (LowAt (r.posAt t) i ∧ stopOf δ (r.adv t) (r.state t).seen i 1 = r.posAt t i 1 ∧
        stopOf δ (r.adv t) (r.state t).seen i 0 ≠ r.posAt t i 0 ∧
        ∀ j, r.posAt t j 0 ≠ r.posAt t i 0 →
          5 * |stopOf δ (r.adv t) (r.state t).seen i 0 - r.posAt t i 0| ≤
            |r.posAt t j 0 - r.posAt t i 0|) := by
  have e : (r.state t).seen = fun j => (r.posAt t j, w.1.col j) := by
    funext j
    exact Prod.ext rfl (h.2 j).1
  rw [e]
  exact stopOf_spread hδ (hr.2.2.left t) w.2.2.2 h2 (h.1.injective w.2.2.1) hs i

/-- **One event while two robots share an abscissa**: the invariant is kept, no robot returns to its
starting column, no target returns to it, and a *Look* of the lowest robot of a shared column gives
a target off the column. -/
theorem invAt_succ (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r)
    (h2 : ∃ i j, w.1.col i ≠ w.1.col j) {t : ℕ} (h : InvAt r t) (hs : SharedAt r t) :
    InvAt r (t + 1) ∧
      (∀ i, r.posAt t i 0 ≠ w.1.start i 0 → r.posAt (t + 1) i 0 ≠ w.1.start i 0) ∧
      (∀ i, aimAt r t i 0 ≠ w.1.start i 0 → aimAt r (t + 1) i 0 ≠ w.1.start i 0) := by
  obtain ⟨hc, hcase⟩ := run_cases w.junk (r.state t) h.2 (r.adv t) (r.ev t) (r.state (t + 1)) rfl
  change (r.posAt (t + 1) = r.posAt t ∧ aimAt r (t + 1) = aimAt r t) ∨
    (∃ i, ∃ q ∈ segment ℝ (r.posAt t i) (aimAt r t i),
      r.posAt (t + 1) = Function.update (r.posAt t) i q ∧ aimAt r (t + 1) = aimAt r t) ∨
    (∃ i, (r.state t).phase i = .idle ∧ r.posAt (t + 1) = r.posAt t ∧
      aimAt r (t + 1) = Function.update (aimAt r t) i
        (stopOf δ (r.adv t) (r.state t).seen i)) at hcase
  unfold InvAt
  rcases hcase with ⟨hp, hg⟩ | ⟨i, q, hq, hp, hg⟩ | ⟨i, hph, hp, hg⟩
  · rw [hp, hg]
    exact ⟨⟨h.1, hc⟩, fun _ h => h, fun _ h => h⟩
  · obtain ⟨h1, hle⟩ := h.1.move hq
    rw [hp, hg]
    refine ⟨⟨h1, hc⟩, fun j hj => ?_, fun _ h => h⟩
    by_cases hji : j = i
    · subst hji
      rw [Function.update_self]
      have := (abs_pos.2 (sub_ne_zero.2 hj)).trans_le hle
      exact sub_ne_zero.1 (abs_pos.1 this)
    · rwa [Function.update_of_ne hji]
  · have hidle : aimAt r t i = r.posAt t i := by
      show aimOf (r.state t) i = _
      unfold aimOf; rw [hph]; rfl
    rcases look_target hδ hr h2 h hs i with ⟨e, -⟩ | ⟨hl, e1, e0, e5⟩
    · have hg' : aimAt r (t + 1) = aimAt r t := by
        rw [hg, e, ← hidle, Function.update_eq_self]
      rw [hp, hg']
      exact ⟨⟨h.1, hc⟩, fun _ h => h, fun _ h => h⟩
    · rw [hp, hg]
      refine ⟨⟨h.1.look w.2.2.1 hl e1 e5, hc⟩, fun _ h => h, fun j hj => ?_⟩
      by_cases hji : j = i
      · subst hji
        rw [Function.update_self]
        obtain ⟨a, ha, ha0⟩ := hl.1
        rwa [← (h.1.home w.2.2.1 (Ne.symm ha) ha0.symm).2]
      · rwa [Function.update_of_ne hji]

theorem aim_of_looks (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r)
    (h2 : ∃ i j, w.1.col i ≠ w.1.col j) {t : ℕ} (h : InvAt r t) (hs : SharedAt r t)
    {i : Fin w.1.n} (hi : r.Looks t i) (hl : LowAt (r.posAt t) i) :
    aimAt r (t + 1) i 0 ≠ w.1.start i 0 := by
  have e : aimAt r (t + 1) i = stopOf δ (r.adv t) (r.state t).seen i := by
    show aimOf ((r.state t).run _ _ (r.adv t) (r.ev t)) i = _
    rw [hi.1]
    simp [EState.run, hi.2, aimOf]
  rw [e]
  rcases look_target hδ hr h2 h hs i with ⟨-, h'⟩ | ⟨-, -, e0, -⟩
  · exact absurd hl h'
  · obtain ⟨a, ha, ha0⟩ := hl.1
    rwa [← (h.1.home w.2.2.1 (Ne.symm ha) ha0.symm).2]

theorem pos_of_completes {t : ℕ} {i : Fin w.1.n} (hi : r.Completes t i) :
    r.posAt (t + 1) i = aimAt r t i := by
  obtain ⟨y, hy, h⟩ := pos_of_completes_moving hi
  have e : aimAt r t i = y := by
    show aimOf (r.state t) i = y
    unfold aimOf; rw [hy]
  rw [e]; exact h

theorem epochsBetween_le {k : ℕ} : ∀ {s t : ℕ}, r.EpochsBetween k s t → s ≤ t := by
  induction k with
  | zero => exact fun h => h
  | succ k ih =>
    rintro s t ⟨u, hu, h⟩
    exact hu.1.trans (ih h)

/-! ### Each epoch frees one more robot of every column -/

/-- Some robot of the starting column of `i` is above `i`. -/
def Below (S : Fin n → P) (i : Fin n) : Prop := ∃ j, S j 0 = S i 0 ∧ S i 1 < S j 1

/-- The number of robots below `i` in its starting column. -/
def rankOf (S : Fin n → P) (i : Fin n) : ℕ :=
  (Finset.univ.filter fun k => S k 0 = S i 0 ∧ S k 1 < S i 1).card

theorem rankOf_lt (S : Fin n → P) {i j : Fin n} (h : S j 0 = S i 0) (hlt : S j 1 < S i 1) :
    rankOf S j < rankOf S i := by
  refine Finset.card_lt_card (Finset.ssubset_iff_of_subset ?_ |>.2 ⟨j, ?_, ?_⟩)
  · intro k hk
    obtain ⟨-, h1, h2⟩ := Finset.mem_filter.1 hk
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, h1.trans h, h2.trans hlt⟩
  · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, h, hlt⟩
  · intro hk
    exact lt_irrefl _ (Finset.mem_filter.1 hk).2.2

theorem rankOf_lt_n (S : Fin n → P) (i : Fin n) : rankOf S i < n := by
  have h : rankOf S i < (Finset.univ : Finset (Fin n)).card :=
    Finset.card_lt_card (Finset.ssubset_univ_iff.2 fun h => by
      have := h ▸ Finset.mem_univ i
      exact lt_irrefl _ (Finset.mem_filter.1 this).2.2)
  simpa using h

variable (r) in
/-- At time `t` the `k` lowest robots of every starting column have left it, except its highest
robot. -/
def Freed (k t : ℕ) : Prop :=
  ∀ i, Below w.1.start i → rankOf w.1.start i < k → r.posAt t i 0 ≠ w.1.start i 0

section Until

variable (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
  {T : ℕ} (hT : ∀ t ≤ T, SharedAt r t)

include hδ hr h2 hT

theorem invAt_until : ∀ t ≤ T, InvAt r t
  | 0, _ => invAt_zero hr
  | t + 1, ht => (invAt_succ hδ hr h2 (invAt_until t (by omega)) (hT t (by omega))).1

theorem pos_stays_off {s t : ℕ} (hst : s ≤ t) (ht : t ≤ T) {i : Fin w.1.n}
    (h : r.posAt s i 0 ≠ w.1.start i 0) : r.posAt t i 0 ≠ w.1.start i 0 := by
  induction t, hst using Nat.le_induction with
  | base => exact h
  | succ t _ ih =>
    exact (invAt_succ hδ hr h2 (invAt_until hδ hr h2 hT t (by omega)) (hT t (by omega))).2.1 i
      (ih (by omega))

theorem aim_stays_off {s t : ℕ} (hst : s ≤ t) (ht : t ≤ T) {i : Fin w.1.n}
    (h : aimAt r s i 0 ≠ w.1.start i 0) : aimAt r t i 0 ≠ w.1.start i 0 := by
  induction t, hst using Nat.le_induction with
  | base => exact h
  | succ t _ ih =>
    exact (invAt_succ hδ hr h2 (invAt_until hδ hr h2 hT t (by omega)) (hT t (by omega))).2.2 i
      (ih (by omega))

/-- **One epoch frees one more robot of every column.** -/
theorem freed_epoch {k s u : ℕ} (hu : u ≤ T) (he : r.Epoch s u) (h : Freed r k s) :
    Freed r (k + 1) u := by
  intro i hi hrk hhome
  obtain ⟨a, b, hsa, hab, hbu, hla, hcb⟩ := he.2 i
  have hne : a ≠ b := by
    rintro rfl
    have := hla.1.symm.trans hcb.1
    cases this
  have hIa := invAt_until hδ hr h2 hT a (by omega)
  have hpa : r.posAt a i 0 = w.1.start i 0 := by
    by_contra h'
    exact pos_stays_off hδ hr h2 hT (by omega : a ≤ u) hu h' hhome
  have hlow : LowAt (r.posAt a) i := by
    constructor
    · obtain ⟨k', hk0, hkp, hmax⟩ := hIa.1.exists_top i
      obtain ⟨j, hj, hlt⟩ := hi
      refine ⟨k', fun e => ?_, hkp.trans hpa.symm⟩
      have := hmax j hj
      rw [e] at this
      exact absurd this hlt.not_ge
    · intro j hji hj
      have hS := (hIa.1.home w.2.2.1 hji hj).1
      rw [hIa.1.hp, hIa.1.hp]
      rcases lt_trichotomy (w.1.start j 1) (w.1.start i 1) with hl | hl | hl
      · have hj' := h j ⟨i, hS.symm, hl⟩ (by have := rankOf_lt w.1.start hS hl; omega)
        exact absurd (hj.trans (hpa.trans hS.symm))
          (pos_stays_off hδ hr h2 hT hsa (by omega) hj')
      · exact absurd (w.2.2.1 (plane_ext hS hl)) hji
      · exact hl
  have h1 := aim_of_looks hδ hr h2 hIa (hT a (by omega)) hla hlow
  have h3 := aim_stays_off hδ hr h2 hT (by omega : a + 1 ≤ b) (by omega) h1
  rw [← pos_of_completes hcb] at h3
  exact pos_stays_off hδ hr h2 hT (by omega : b + 1 ≤ u) hu h3 hhome

theorem freed_epochs {l : ℕ} : ∀ {k s : ℕ}, r.EpochsBetween l s T → Freed r k s →
    Freed r (k + l) T := by
  induction l with
  | zero => exact fun hs h i hi hk => pos_stays_off hδ hr h2 hT hs le_rfl (h i hi hk)
  | succ l ih =>
    rintro k s ⟨u, hu, hl⟩ h
    have := ih hl (freed_epoch hδ hr h2 hT (epochsBetween_le hl) hu h)
    rwa [Nat.add_right_comm] at this

end Until

/-- **Rule A in `n` epochs**, without any hypothesis on the other rules: with at least two colours,
at some time within the first `n` epochs the abscissae are pairwise distinct. -/
theorem exists_distinct_columns (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r)
    (h2 : ∃ i j, w.1.col i ≠ w.1.col j) {T : ℕ} (hE : r.EpochsBetween w.1.n 0 T) :
    ∃ t ≤ T, Function.Injective (fun i => r.posAt t i 0) := by
  by_contra hcon
  have hT : ∀ t ≤ T, SharedAt r t := by
    intro t ht
    by_contra hs
    refine hcon ⟨t, ht, fun i j hij => ?_⟩
    by_contra hne
    exact hs ⟨i, j, hne, hij⟩
  have hF := freed_epochs hδ hr h2 hT hE (k := 0) fun i _ h => absurd h (Nat.not_lt_zero _)
  rw [Nat.zero_add] at hF
  have hI := (invAt_until hδ hr h2 hT T le_rfl).1
  obtain ⟨i, j, hij, h⟩ := hT T le_rfl
  obtain ⟨hS, hi⟩ := hI.home w.2.2.1 hij h
  rcases lt_trichotomy (w.1.start i 1) (w.1.start j 1) with hl | hl | hl
  · exact hF i ⟨j, hS.symm, hl⟩ (rankOf_lt_n _ _) hi
  · exact hij (w.2.2.1 (plane_ext hS hl))
  · exact hF j ⟨i, hS, hl⟩ (rankOf_lt_n _ _) (h.symm.trans (hi.trans hS))

end Run

end

end MobilityMatters.Survey.Separation.Async.Columns

/-! ## P3 -/

namespace MobilityMatters.Survey.Separation.Async

open MobilityMatters.Assemble.Plane.Separation
open MobilityMatters.Assemble.Plane.SeparationAsync
open MobilityMatters.Assemble.PlaneEvents
open MobilityMatters.Survey.Separation.AsyncModel

/-- **P3**, as stated in `Async/Program.lean`: with at least two colours the abscissae are pairwise
distinct after `C n` epochs, and for ever. -/
def P3_columns : Prop := ∃ C : ℕ, ∀ δ : ℝ, 0 < δ → ∀ (w : SepWorld)
  (r : SepERun (axesAt δ) program w.1 w.junk), EAdmitted (axesAt δ) w.1 r →
  (∃ i j, w.1.col i ≠ w.1.col j) → ∀ T, r.EpochsBetween (C * w.1.n) 0 T →
    ∀ t ≥ T, Function.Injective (fun i => r.posAt t i 0)

/-- **P3 from P2**, with `C = 1`.  The hypothesis `hP2` is `P2_order` of `Async/Program.lean`, word
for word: once the abscissae are distinct, their order is kept for ever. -/
theorem P3_columns_of_P2_order
    (hP2 : ∀ δ : ℝ, 0 < δ → ∀ (w : SepWorld)
      (r : SepERun (axesAt δ) program w.1 w.junk), EAdmitted (axesAt δ) w.1 r → ∀ t,
      Function.Injective (fun i => r.posAt t i 0) → ∀ t' ≥ t, ∀ i j,
        r.posAt t i 0 < r.posAt t j 0 → r.posAt t' i 0 < r.posAt t' j 0) :
    P3_columns := by
  refine ⟨1, fun δ hδ w r hr h2 T hE t ht i j hij => ?_⟩
  rw [one_mul] at hE
  obtain ⟨t0, ht0, hinj⟩ := Columns.exists_distinct_columns hδ hr h2 hE
  have hij' : r.posAt t i 0 = r.posAt t j 0 := hij
  by_contra hne
  rcases lt_or_gt_of_ne (fun h => hne (hinj h) : r.posAt t0 i 0 ≠ r.posAt t0 j 0) with h | h
  · exact absurd hij' (hP2 δ hδ w r hr t0 hinj t (by omega) i j h).ne
  · exact absurd hij' (hP2 δ hδ w r hr t0 hinj t (by omega) j i h).ne'

end MobilityMatters.Survey.Separation.Async
