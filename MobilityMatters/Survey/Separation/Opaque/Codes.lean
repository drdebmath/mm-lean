module

public import MobilityMatters.Survey.Separation.Opaque.InnerPoint

@[expose] public section

/-!
# Separation of opaque robots in SSYNC: codes, slots and marks can be read

Hub task #6880, part of the plan of #6840 for [Pyati2026Separation], Theorem 1, for the **repaired**
Con-SemCirc-Separation of `Opaque/Program.lean` (repairs G1 to G14, #6853).  **Neither Lemma 5, nor
Theorem 1, nor the survey's row is proved here.**

## Source

[Pyati2026Separation], arXiv version 2510.22434 (the journal version was not read), pp. 11 to 14:
grid points and sectors (p. 11), leaders and the signalling arc (p. 12), `g = s1 * nk + s2` and its
decoding (p. 12), what a leader signals (p. 13), telling a leader its sector (p. 14).  The paper states
that the numbers can be read and gives no proof.

| source | Lean name | status |
|---|---|---|
| p. 11, grid points of different index are different places | `grid_inj`, `idx_grid` | PROVED |
| p. 12, G10: different codes are different places, a code is read back | `codePt_inj`, `code_codePt` | PROVED |
| p. 12, a robot that shows a code is known as a leader | `arc_codePt` | PROVED |
| no leader is taken for a sorted robot, no robot on a grid point for a leader | `not_sorted_of_arc`, `code_of_idx`, `codePt_ne_grid` | PROVED |
| p. 12, `s1` and `s2` are obtained from `g` | `mv_inj`, `mv_lt`, `mv_not_quiet` | PROVED (repaired code) |
| pp. 12-13, only the robot that is meant obeys, and it reads one target | `told2_iff`, `not_told2_of_ne`, `not_told2_of_quiet` | PROVED |
| G3, G10: a mark is read back, different marks are different places | `mark_markSlot`, `markSlot_inj`, `mark_unique`, `mark_iff` | PROVED |
| p. 13, a free slot of the sector exists | `freeSlot_spec` | PROVED |
| p. 13, everything the leader shows is one of the codes | `task_spec`, `cmd_spec`, `keep_spec` | PROVED |
| G9: the numbers of the colours | `number_le`, `number_inj`, `rank_eq` | PROVED |
| two observers read the same | `views_agree` | PROVED |
| shown in one round of `absStep`, read by all in the next | `code_read`, `idx_read`, `command_read` | PROVED (CONDITIONAL: `Round`) |
| G3: a leader reads the number of its own colour | `number_read_code`, `number_read_mark` | PROVED (CONDITIONAL: `Round`, diameter robots of one colour) |
| the tie-break elects exactly one of two robots | `smallerEnd_one` | PROVED |
| Lemma 5, p. 15, O(n) epochs, no collision | none | NOT STATED |
| Theorem 1, p. 23 | `OpaqueModel.Theorem1` | STATED ONLY |

## The hypotheses

`Round` says: every colour is on two robots; before and after the round the positions are distinct,
`a` and `b` are the diameter robots with all others below them (`Diam`), and all robots see each
other.  It is an assumption on the state **after** the round too.  `round_of_legit` gives all of it for a
round of the last stage, and `round_of_onC` while all robots are on the semicircle, except that the
new positions are distinct, which is false for some rounds (#6878, `collision_stage4`).  A robot that is
hidden, or two robots at one place, change the numbers `n` and `k` an observer counts, and then
nothing here applies.  The reader is never a diameter robot.

The statements say what is **read**.  That a leader shows the right thing at the right time, and that the
robot then arrives alone, belongs to the stage proofs.  `command_read` also covers the target `I`
(the lowest point, one place for both halves, CE3 of #6878): the target is read correctly there, and the
collision comes from the move.

## Three more changes against pp. 11 to 14 (ruling on #6853, point 4)

The list of repairs in `Program.lean` does not have these.

* **`SmallerEnd`: not in the paper.**  The paper has two leaders whenever no robot is at the lowest
  point (p. 12), and "both leaders ... initiate signalling procedure within their respective halves", also
  while the diameter robots have a wrong colour (Case 2, p. 13).  In the program, if the diameter robots
  have **different** colours, only one leader works: of two lowest robots on one level, only the one on
  the side of the diameter robot of the smaller colour is elected (`unled`), and of two leaders the other
  one goes back to a free slot of sector 1 (`lead`).  The reason is G9: one new diameter robot at a time.
  The order of the colours is known to all robots (p. 11).  `smallerEnd_one`: exactly one is chosen,
  whatever the frames.
* **`Keep`: only partly in the paper.**  The paper's leader restarts the procedure when "the grid point
  indexed `s1` is unoccupied" (p. 13), so it holds a command while that robot has not left.  The program
  holds it while it is **useful**: a robot that needs a command is still at `s1`, and the target is the
  one the leader would choose now, or any free plain slot of the right sector.  So it also gives up a
  command whose target was taken, and it does not change a target because a higher slot became free.
* **The election itself** (found in this comparison).  The paper makes the lowest robot of **each** half
  a leader if nobody is at the lowest point (p. 12).  The program elects the lowest robot of the whole
  semicircle, and two only if they are on one level (`unled`, `Tie`).  A single leader away from the
  lowest point commands both halves, as in Case 1.
-/

namespace MobilityMatters.Survey.Separation.Opaque.Codes

open MobilityMatters.Plane
open MobilityMatters.Survey.Separation.Opaque.Program
open MobilityMatters.Survey.Separation.Opaque.Program.DiscView
open MobilityMatters.Survey.Separation.Opaque.InnerPoint

noncomputable section

open Classical

section View

variable {m : ℕ} {D : DiscView m}

/-! ## Grid points -/

theorem grid_ang (hk : 0 < D.k) {i : ℕ} (hi : i ≤ D.I) :
    0 ≤ (i : ℝ) * D.alpha ∧ (i : ℝ) * D.alpha ≤ Real.pi / 2 := by
  have ha := alpha_pos hk
  refine ⟨by positivity, ?_⟩
  rw [← I_alpha hk]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hi) ha.le

/-- Grid points of different indices have different heights. -/
theorem grid_height_inj (hk : 0 < D.k) {i i' : ℕ} (hi : i ≤ D.I) (hi' : i' ≤ D.I)
    (h : Real.sin (i * D.alpha) = Real.sin (i' * D.alpha)) : i = i' := by
  have e := sin_inj (grid_ang hk hi).1 (grid_ang hk hi).2 (grid_ang hk hi').1 (grid_ang hk hi').2 h
  exact_mod_cast mul_right_cancel₀ (alpha_pos hk).ne' e

theorem side_polar {s θ : ℝ} (hs : s = 1 ∨ s = -1) (hc : 0 < Real.cos θ) :
    side (polar s θ 1) = s := by
  unfold side polar
  rcases hs with rfl | rfl
  · rw [ite_eq_left (by simpa using hc)]
  · rw [ite_eq_right (by simp only [mul_one]; linarith), ite_eq_left (by simp only [mul_one]; linarith)]

theorem grid_cos {i : ℕ} (hi : i < D.I) : 0 < Real.cos (i * D.alpha) := by
  have hk := k_pos_of_I hi
  have h1 := (grid_ang hk hi.le).1
  have h2 : (i : ℝ) * D.alpha < Real.pi / 2 := by
    rw [← I_alpha hk]
    exact mul_lt_mul_of_pos_right (by exact_mod_cast hi) (alpha_pos hk)
  exact Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], h2⟩

theorem side_grid {s : ℝ} (hs : s = 1 ∨ s = -1) {i : ℕ} (hi : i < D.I) :
    side (D.grid s i) = s := side_polar hs (grid_cos hi)

/-- **Different grid points are different places**: the index can be read, and the half too, except at
the lowest point, which belongs to both halves. -/
theorem grid_inj (hk : 0 < D.k) {s s' : ℝ} {i i' : ℕ} (hi : i ≤ D.I) (hi' : i' ≤ D.I)
    (h : D.grid s i = D.grid s' i') : i = i' ∧ (i < D.I → s = s') := by
  have e2 := congrArg Prod.snd h
  simp only [DiscView.grid, polar, one_mul, neg_inj] at e2
  obtain rfl := grid_height_inj hk hi hi' e2
  refine ⟨rfl, fun h3 => ?_⟩
  have e1 := congrArg Prod.fst h
  simp only [DiscView.grid, polar, mul_one] at e1
  exact mul_right_cancel₀ (grid_cos h3).ne' e1

theorem idx_eq {z : ℝ × ℝ} {i : ℕ} (h0 : 0 < i) (hi : i < D.I)
    (h : z.2 = -Real.sin (i * D.alpha)) : D.idx z = i := by
  have hex : ∃ i : ℕ, 0 < i ∧ i < D.I ∧ z.2 = -Real.sin (i * D.alpha) := ⟨i, h0, hi, h⟩
  have hp : 0 < D.idx z := by
    unfold DiscView.idx
    rw [dite_eq_left hex]
    exact (Nat.find_spec hex).1
  obtain ⟨h1, h2⟩ := idx_spec hp
  exact grid_height_inj (k_pos_of_I hi) h1.le hi.le (neg_inj.1 (h2.symm.trans h))

/-- **The index of a grid point is read back.** -/
theorem idx_grid (s : ℝ) {i : ℕ} (h0 : 0 < i) (hi : i < D.I) : D.idx (D.grid s i) = i :=
  idx_eq h0 hi (by simp [DiscView.grid, polar])

/-! ## Codes -/

/-- The angle of the code `g`. -/
def codeAng (D : DiscView m) (g : ℕ) : ℝ := Real.pi / 2 - D.alpha * (g + 1) / (D.G + 1)

/-- The codes lie strictly between the last grid point before the lowest point and the lowest
point. -/
theorem codeAng_mem (hk : 0 < D.k) {g : ℕ} (hg : g < D.G) :
    ((D.I : ℝ) - 1) * D.alpha < codeAng D g ∧ codeAng D g < Real.pi / 2 := by
  have ha := alpha_pos hk
  have hG : (0 : ℝ) < (D.G : ℝ) + 1 := by positivity
  have h1 : D.alpha * ((g : ℝ) + 1) / ((D.G : ℝ) + 1) < D.alpha := by
    rw [div_lt_iff₀ hG]
    have : (g : ℝ) < D.G := by exact_mod_cast hg
    exact mul_lt_mul_of_pos_left (by linarith) ha
  have h2 : 0 < D.alpha * ((g : ℝ) + 1) / ((D.G : ℝ) + 1) := by positivity
  have h3 := I_alpha hk
  unfold codeAng
  constructor
  · rw [sub_mul, h3]; linarith
  · linarith

theorem codeAng_nonneg (hk : 0 < D.k) {g : ℕ} (hg : g < D.G) : 0 ≤ codeAng D g := by
  have h := (codeAng_mem hk hg).1
  have hI : (1 : ℝ) ≤ D.I := by exact_mod_cast I_pos hk
  have : 0 ≤ ((D.I : ℝ) - 1) * D.alpha := mul_nonneg (by linarith) (alpha_pos hk).le
  linarith

theorem codeAng_inj (hk : 0 < D.k) {g g' : ℕ} (h : codeAng D g = codeAng D g') : g = g' := by
  have hG : (D.G : ℝ) + 1 ≠ 0 := by positivity
  unfold codeAng at h
  have h1 := (div_left_inj' hG).1 (sub_right_inj.1 h)
  have h2 := mul_left_cancel₀ (alpha_pos hk).ne' h1
  exact_mod_cast add_right_cancel h2

theorem code_height_inj (hk : 0 < D.k) {g g' : ℕ} (hg : g < D.G) (hg' : g' < D.G)
    (h : Real.sin (codeAng D g) = Real.sin (codeAng D g')) : g = g' :=
  codeAng_inj hk (sin_inj (codeAng_nonneg hk hg) (codeAng_mem hk hg).2.le (codeAng_nonneg hk hg')
    (codeAng_mem hk hg').2.le h)

theorem code_cos (hk : 0 < D.k) {g : ℕ} (hg : g < D.G) : 0 < Real.cos (codeAng D g) :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, codeAng_nonneg hk hg], (codeAng_mem hk hg).2⟩

theorem side_codePt (hk : 0 < D.k) {s : ℝ} (hs : s = 1 ∨ s = -1) {g : ℕ} (hg : g < D.G) :
    side (D.codePt s g) = s := side_polar hs (code_cos hk hg)

/-- **Different codes are different places**, and the half of the leader can be read. -/
theorem codePt_inj (hk : 0 < D.k) {s s' : ℝ} {g g' : ℕ} (hg : g < D.G) (hg' : g' < D.G)
    (h : D.codePt s g = D.codePt s' g') : g = g' ∧ s = s' := by
  have e2 := congrArg Prod.snd h
  simp only [DiscView.codePt, polar, one_mul, neg_inj] at e2
  obtain rfl := code_height_inj hk hg hg' e2
  refine ⟨rfl, ?_⟩
  have e1 := congrArg Prod.fst h
  simp only [DiscView.codePt, polar, mul_one] at e1
  exact mul_right_cancel₀ (code_cos hk hg).ne' e1

theorem code_lt {z : ℝ × ℝ} (h : 0 < D.code z) : D.code z < D.G := by
  unfold DiscView.code at *
  split_ifs at h ⊢ with h'
  · exact (Nat.find_spec h').1
  · exact absurd h (lt_irrefl _)

/-- **The code that is shown is read back**, for every one of the `G` codes. -/
theorem code_codePt (hk : 0 < D.k) {s : ℝ} (hs : s = 1 ∨ s = -1) {g : ℕ} (hg : g < D.G) :
    D.code (D.codePt s g) = g := by
  have h1 : (D.codePt s g).1 ≠ 0 := by
    have hc := (code_cos hk hg).ne'
    show s * 1 * Real.cos (codeAng D g) ≠ 0
    rcases hs with rfl | rfl <;> simpa using hc
  have h2 : (D.codePt s g).2 = -Real.sin (codeAng D g) := by
    simp [DiscView.codePt, polar, codeAng]
  have hex : ∃ g' : ℕ, g' < D.G ∧ (D.codePt s g).1 ≠ 0 ∧
      (D.codePt s g).2 = -Real.sin (Real.pi / 2 - D.alpha * (g' + 1) / (D.G + 1)) :=
    ⟨g, hg, h1, h2⟩
  unfold DiscView.code
  rw [dite_eq_left hex]
  obtain ⟨h3, -, h4⟩ := Nat.find_spec hex
  exact code_height_inj hk h3 hg (neg_inj.1 (h4.symm.trans h2))

/-- A robot that shows a code is on the signalling arc, so it is known as a leader. -/
theorem arc_codePt (hk : 0 < D.k) {s : ℝ} (hs : s = 1 ∨ s = -1) {g : ℕ} (hg : g < D.G) :
    D.Arc (D.codePt s g) := by
  refine ⟨by have := polar_sq hs (codeAng D g) 1; rw [one_pow] at this; exact this, ?_⟩
  have h := codeAng_mem hk hg
  have hI : (1 : ℝ) ≤ D.I := by exact_mod_cast I_pos hk
  have h0 : 0 ≤ ((D.I : ℝ) - 1) * D.alpha := mul_nonneg (by linarith) (alpha_pos hk).le
  have := Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [Real.pi_pos]) h.2.le h.1
  show -(1 * Real.sin (codeAng D g)) < _
  linarith

/-! ## No code is taken for a slot, and no slot for a code -/

/-- A place on the signalling arc has no index. -/
theorem idx_of_arc {z : ℝ × ℝ} (h : D.Arc z) : D.idx z = 0 := by
  by_contra h0
  obtain ⟨h1, h2⟩ := idx_spec (Nat.pos_of_ne_zero h0)
  have hk := k_pos_of_I h1
  have hle : (D.idx z : ℝ) ≤ (D.I : ℝ) - 1 := by
    have : ((D.idx z + 1 : ℕ) : ℝ) ≤ D.I := by exact_mod_cast h1
    push_cast at this; linarith
  have h3 : ((D.I : ℝ) - 1) * D.alpha ≤ Real.pi / 2 := by
    rw [← I_alpha hk]; exact mul_le_mul_of_nonneg_right (by linarith) (alpha_pos hk).le
  have := Real.sin_le_sin_of_le_of_le_pi_div_two
    (by linarith [Real.pi_pos, (grid_ang hk h1.le).1]) h3
    (mul_le_mul_of_nonneg_right hle (alpha_pos hk).le)
  have h4 := h.2
  linarith

/-- **No leader is taken for a sorted robot**, whatever it shows and whatever its colour. -/
theorem not_sorted_of_arc {o : (ℝ × ℝ) × Fin m} (h : D.Arc o.1) :
    ¬ D.Slot (D.idx o.1) ∧ ¬ D.Sorted o := by
  have h1 : ¬ D.Slot (D.idx o.1) := by
    rw [idx_of_arc h, slot_iff]; omega
  exact ⟨h1, fun h2 => h1 h2.1⟩

/-- **No robot on a grid point is taken for a leader, and it shows no code.** -/
theorem code_of_idx {z : ℝ × ℝ} (h : 0 < D.idx z) : ¬ D.Arc z ∧ D.code z = 0 := by
  refine ⟨fun h1 => h.ne' (idx_of_arc h1), ?_⟩
  by_contra h0
  have hc := code_lt (Nat.pos_of_ne_zero h0)
  obtain ⟨-, h2⟩ := code_spec (Nat.pos_of_ne_zero h0)
  obtain ⟨h3, h4⟩ := idx_spec h
  have hk := k_pos_of_I h3
  have h5 : Real.sin (D.idx z * D.alpha) = Real.sin (codeAng D (D.code z)) :=
    neg_inj.1 (h4.symm.trans h2)
  have h6 := sin_inj (grid_ang hk h3.le).1 (grid_ang hk h3.le).2 (codeAng_nonneg hk hc)
    (codeAng_mem hk hc).2.le h5
  have h7 := (codeAng_mem hk hc).1
  rw [← h6] at h7
  have h8 := lt_of_mul_lt_mul_right h7 (alpha_pos hk).le
  have : ((D.idx z + 1 : ℕ) : ℝ) ≤ D.I := by exact_mod_cast h3
  push_cast at this; linarith

/-- A code point is no grid point, the lowest point included. -/
theorem codePt_ne_grid (hk : 0 < D.k) (s s' : ℝ) {g i : ℕ} (hg : g < D.G) (hi : i ≤ D.I) :
    D.codePt s g ≠ D.grid s' i := by
  intro h
  have e2 := congrArg Prod.snd h
  have e3 : Real.sin (codeAng D g) = Real.sin (i * D.alpha) := by
    simpa [DiscView.grid, DiscView.codePt, polar, codeAng] using e2
  have e4 := sin_inj (codeAng_nonneg hk hg) (codeAng_mem hk hg).2.le (grid_ang hk hi).1
    (grid_ang hk hi).2 e3
  have h1 := codeAng_mem hk hg
  rw [e4] at h1
  rw [← I_alpha hk] at h1
  have h2 := lt_of_mul_lt_mul_right h1.1 (alpha_pos hk).le
  have h3 := lt_of_mul_lt_mul_right h1.2 (alpha_pos hk).le
  have h4 : i < D.I := by exact_mod_cast h3
  have : ((i + 1 : ℕ) : ℝ) ≤ D.I := by exact_mod_cast h4
  push_cast at this; linarith

/-! ## Commands -/

/-- **A command is read back**: index and target. -/
theorem mv_inj {i i' t t' : ℕ} (ht : t < D.M) (ht' : t' < D.M) (h : D.mv i t = D.mv i' t') :
    i = i' ∧ t = t' := by
  unfold DiscView.mv at h
  have hi : i = i' := by
    rcases lt_trichotomy i i' with h1 | h1 | h1
    · have := Nat.mul_le_mul_right D.M (Nat.succ_le_of_lt h1)
      rw [Nat.succ_mul] at this; omega
    · exact h1
    · have := Nat.mul_le_mul_right D.M (Nat.succ_le_of_lt h1)
      rw [Nat.succ_mul] at this; omega
  subst hi
  exact ⟨rfl, by omega⟩

/-- Every command is one of the codes. -/
theorem mv_lt {i t : ℕ} (hi : i < D.I) (ht : t < D.M) : D.mv i t < D.G := by
  have := Nat.mul_le_mul_right D.M (Nat.succ_le_of_lt hi)
  rw [Nat.succ_mul] at this
  unfold DiscView.mv DiscView.G; omega

/-- No command is a code of the last stage ("sorted", or a colour number), and none is "nothing". -/
theorem mv_not_quiet (i t : ℕ) : ¬ D.Quiet (D.mv i t) ∧ 0 < D.mv i t := by
  unfold DiscView.Quiet DiscView.mv; omega

/-- The codes of the last stage are codes. -/
theorem quiet_lt (hk : 0 < D.k) {g : ℕ} (h : g ≤ 1 + D.k) : g < D.G := by
  have : 0 < D.I * D.M := Nat.mul_pos (I_pos hk) (by unfold DiscView.M; omega)
  unfold DiscView.G; omega

/-- Two leaders in sight of a robot that is none are in different halves. -/
theorem arcs_unique (hA : D.ArcsOK) (hm : ¬ D.Arc D.me) {o o' : (ℝ × ℝ) × Fin m}
    (ho : o ∈ D.arcs) (ho' : o' ∈ D.arcs) (h : side o.1 = side o'.1) : o = o' := by
  rcases hA with hA | ⟨-, hA | ⟨x, y, e, hxy⟩⟩
  · exact absurd hA.1 hm
  · exact Finset.card_le_one.1 hA o ho o' ho'
  · rw [e, Finset.mem_insert, Finset.mem_singleton] at ho ho'
    rcases ho with rfl | rfl <;> rcases ho' with rfl | rfl
    · rfl
    · rw [h] at hxy; nlinarith [mul_self_nonneg (side o'.1)]
    · rw [h] at hxy; nlinarith [mul_self_nonneg (side o'.1)]
    · rfl

/-- **The robot that is meant reads exactly its command**: if the leader of its half shows
`mv i t` for its own index `i`, then `t` is the only target it can read. -/
theorem told2_iff (hA : D.ArcsOK) (hm : ¬ D.Arc D.me) {o : (ℝ × ℝ) × Fin m} (ho : o ∈ D.arcs)
    (hside : side o.1 = side D.me) {t : ℕ} (ht : t < D.M)
    (hc : D.code o.1 = D.mv (D.idx D.me) t) (t' : ℕ) :
    D.Told2 t' ↔ t' = t ∧ D.inner = ∅ ∧
      (D.I < t ∨ (1 ≤ t ∧ ∀ o ∈ D.others, o.1 ≠ D.grid (side D.me) t)) := by
  constructor
  · rintro ⟨h1, h2, ⟨o', ho', h3, h4⟩, h5⟩
    obtain rfl := arcs_unique hA hm ho ho' (hside.trans h3.symm)
    obtain ⟨-, rfl⟩ := mv_inj ht h2 (hc.symm.trans h4)
    exact ⟨rfl, h1, h5⟩
  · rintro ⟨rfl, h1, h5⟩
    exact ⟨h1, ht, ⟨o, ho, hside, hc⟩, h5⟩

/-- **Nobody else obeys**: a command for another index is no command for the observer. -/
theorem not_told2_of_ne (hA : D.ArcsOK) (hm : ¬ D.Arc D.me) {o : (ℝ × ℝ) × Fin m}
    (ho : o ∈ D.arcs) (hside : side o.1 = side D.me) {i t : ℕ} (ht : t < D.M)
    (hc : D.code o.1 = D.mv i t) (hi : i ≠ D.idx D.me) (t' : ℕ) : ¬ D.Told2 t' := by
  rintro ⟨-, h2, ⟨o', ho', h3, h4⟩, -⟩
  obtain rfl := arcs_unique hA hm ho ho' (hside.trans h3.symm)
  exact hi (mv_inj ht h2 (hc.symm.trans h4)).1

/-- A code of the last stage, or "nothing", is no command for anybody. -/
theorem not_told2_of_quiet (hA : D.ArcsOK) (hm : ¬ D.Arc D.me) {o : (ℝ × ℝ) × Fin m}
    (ho : o ∈ D.arcs) (hside : side o.1 = side D.me) (hc : D.code o.1 ≤ 1 + D.k) (t' : ℕ) :
    ¬ D.Told2 t' := by
  rintro ⟨-, h2, ⟨o', ho', h3, h4⟩, -⟩
  obtain rfl := arcs_unique hA hm ho ho' (hside.trans h3.symm)
  unfold DiscView.mv at h4; omega

/-! ## Slots and marks -/

theorem sect_eq {j t : ℕ} (hj : 1 ≤ j) (h1 : 1 ≤ t) (h2 : t ≤ 2 * D.n) :
    D.sect ((j - 1) * (2 * D.n) + t) = j := by
  have e : (j - 1) * (2 * D.n) + t - 1 = (t - 1) + (2 * D.n) * (j - 1) := by
    rw [Nat.mul_comm (2 * D.n)]; omega
  unfold DiscView.sect
  rw [e, Nat.add_mul_div_left _ _ (by have := n_pos D; omega), Nat.div_eq_of_lt (by omega)]
  omega

/-- A plain slot has no mark. -/
theorem mark_of_plain {i : ℕ} (h : D.Plain i) : D.mark i = 0 := by
  unfold DiscView.mark
  rw [ite_eq_right (by have := h.2.2; omega)]

/-- **A mark is read back**: the slot of sector `j` for the number `v` is a slot of sector `j`, is no
plain slot, and shows `v`. -/
theorem mark_markSlot {j v : ℕ} (hj1 : 1 ≤ j) (hj : j ≤ D.k) (hv1 : 1 ≤ v) (hv : v ≤ D.k)
    (hn : D.k + 2 ≤ D.n) : D.mark (D.markSlot j v) = v ∧ D.sect (D.markSlot j v) = j ∧
      ¬ D.Plain (D.markSlot j v) ∧ 0 < D.markSlot j v ∧ D.markSlot j v < D.I := by
  have hs := (slot_iff _).1 (markSlot_slot (D := D) hj1 hj hv hn)
  have e : D.markSlot j v = (j - 1) * (2 * D.n) + (D.n + v) := by
    unfold DiscView.markSlot; omega
  have ho : D.off (D.markSlot j v) = D.n + v := by rw [e]; exact off_eq (by omega) (by omega)
  refine ⟨?_, by rw [e]; exact sect_eq hj1 (by omega) (by omega), ?_, by omega, by omega⟩
  · unfold DiscView.mark
    rw [ite_eq_left ⟨hs.1, hs.2.1, by omega, by omega⟩]; omega
  · intro h; have := h.2.2; omega

/-- **Marks of different numbers or sectors are different places.** -/
theorem markSlot_inj {s s' : ℝ} {j j' v v' : ℕ} (hj1 : 1 ≤ j) (hj : j ≤ D.k) (hv1 : 1 ≤ v)
    (hv : v ≤ D.k) (hj1' : 1 ≤ j') (hj' : j' ≤ D.k) (hv1' : 1 ≤ v') (hv' : v' ≤ D.k)
    (hn : D.k + 2 ≤ D.n) (h : D.grid s (D.markSlot j v) = D.grid s' (D.markSlot j' v')) :
    s = s' ∧ j = j' ∧ v = v' := by
  have h1 := mark_markSlot hj1 hj hv1 hv hn
  have h2 := mark_markSlot hj1' hj' hv1' hv' hn
  obtain ⟨e, es⟩ := grid_inj (by omega) h1.2.2.2.2.le h2.2.2.2.2.le h
  exact ⟨es h1.2.2.2.2, by rw [← h1.2.1, e, h2.2.1], by rw [← h1.1, e, h2.1]⟩

/-- **The first free slot** of a sector exists, is a plain slot of that sector (so it shows no
mark), and nobody in sight stands on it. -/
theorem freeSlot_spec {j : ℕ} (hj1 : 1 ≤ j) (hj : j ≤ D.k) (hn : 2 ≤ D.n) (s : ℝ) :
    D.Plain (D.freeSlot s j) ∧ D.sect (D.freeSlot s j) = j ∧ D.mark (D.freeSlot s j) = 0 ∧
      ∀ o ∈ D.rest, o.1 ≠ D.grid s (D.freeSlot s j) := by
  have hk : 0 < D.k := by omega
  have hsec := sector_le (D := D) hj1 hj
  obtain ⟨t, ht1, ht2, hfree⟩ : ∃ t : ℕ, 1 ≤ t ∧ t ≤ D.n ∧
      ∀ o ∈ D.rest, o.1 ≠ D.grid s ((j - 1) * (2 * D.n) + t) := by
    have hinj : Set.InjOn (fun t => D.grid s ((j - 1) * (2 * D.n) + t)) (Finset.Icc 1 D.n) := by
      intro t ht t' ht' e
      have ht := Finset.mem_Icc.1 (Finset.mem_coe.1 ht)
      have ht' := Finset.mem_Icc.1 (Finset.mem_coe.1 ht')
      have := (grid_inj hk (by omega) (by omega) e).1
      omega
    have hc : (D.rest.image Prod.fst).card <
        ((Finset.Icc 1 D.n).image fun t => D.grid s ((j - 1) * (2 * D.n) + t)).card := by
      rw [Finset.card_image_of_injOn hinj, Nat.card_Icc]
      have := (Finset.card_image_le (s := D.rest) (f := Prod.fst)).trans_lt rest_card
      omega
    obtain ⟨z, hz, hz'⟩ := Finset.exists_mem_notMem_of_card_lt_card hc
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hz
    exact ⟨t, (Finset.mem_Icc.1 ht).1, (Finset.mem_Icc.1 ht).2,
      fun o ho e => hz' (Finset.mem_image.2 ⟨o, ho, e⟩)⟩
  have hex : ∃ t : ℕ, 1 ≤ t ∧ ∀ o ∈ D.rest, o.1 ≠ D.grid s ((j - 1) * (2 * D.n) + t) :=
    ⟨t, ht1, hfree⟩
  have e : D.freeSlot s j = (j - 1) * (2 * D.n) + Nat.find hex := by
    unfold DiscView.freeSlot; rw [dite_eq_left hex]
  have h3 : Nat.find hex ≤ t := Nat.find_min' hex ⟨ht1, hfree⟩
  obtain ⟨h4, h5⟩ := Nat.find_spec hex
  have hP : D.Plain (D.freeSlot s j) := by
    rw [e]
    exact ⟨by omega, by omega, by rw [off_eq h4 (by omega)]; omega⟩
  refine ⟨hP, ?_, mark_of_plain hP, ?_⟩
  · rw [e]; exact sect_eq hj1 h4 (by omega)
  · rw [e]; exact h5

/-- **At most one number is told by a mark**: two lowest robots, one in each half, are on one height,
so they have one index. -/
theorem mark_unique {v v' : ℕ} (h : D.Mark v) (h' : D.Mark v') : v = v' := by
  obtain ⟨-, o, ho, hlow, -, rfl⟩ := h
  obtain ⟨-, o', ho', hlow', -, rfl⟩ := h'
  have e : o.1.2 = o'.1.2 := le_antisymm (hlow o' ho') (hlow' o ho)
  rw [idx_same rfl rfl e]

/-- **The single leader reads the number of the marked robot**: if the lowest robot of the semicircle
is on the slot of sector `j` marked `v`, and nobody lower has to go inside, then the leader reads
`v` and nothing else. -/
theorem mark_iff {o : (ℝ × ℝ) × Fin m} (ho : o ∈ D.onW) (hlow : ∀ o' ∈ D.onW, o.1.2 ≤ o'.1.2)
    (hU : ∀ o ∈ D.U, ∀ o' ∈ D.onW, o.1.2 ≤ o'.1.2) {s : ℝ} {j v : ℕ} (hj1 : 1 ≤ j) (hj : j ≤ D.k)
    (hv1 : 1 ≤ v) (hv : v ≤ D.k) (hn : D.k + 2 ≤ D.n) (e : o.1 = D.grid s (D.markSlot j v))
    (v' : ℕ) : D.Mark v' ↔ v' = v := by
  have h1 := mark_markSlot hj1 hj hv1 hv hn
  have hM : D.Mark v :=
    ⟨hU, o, ho, hlow, hv1, by rw [e, idx_grid s h1.2.2.2.1 h1.2.2.2.2]; exact h1.1⟩
  exact ⟨fun h => mark_unique h hM, fun h => h ▸ hM⟩

/-! ## What a leader shows -/

/-- **Every command of a leader can be shown and read**: `task s i` is a command for the index `i`
with a target below the base `M`, so it is one of the `G` codes.  If the diameter robots have one
colour, the target is a free plain slot of the sector of the robot's colour. -/
theorem task_spec (hn : 2 ≤ D.n) {s : ℝ} {i : ℕ} (hi : i < D.I) (h : 0 < D.task s i) :
    ∃ c t, D.colAt (D.grid s i) = some c ∧ t < D.M ∧ D.task s i = D.mv i t ∧ D.task s i < D.G ∧
      ((D.SameEnds ∧ D.Plain t ∧ D.sect t = D.rank c ∧ ∀ o ∈ D.rest, o.1 ≠ D.grid s t) ∨
        (¬ D.SameEnds ∧ ((t = D.I + 1 ∧ (endAt (-s), c) ∈ D.seen) ∨
          (t = D.I + 2 ∧ (endAt s, c) ∈ D.seen)))) := by
  have hcol : ∀ c, D.colAt (D.grid s i) = some c → (D.grid s i, c) ∈ D.seen := by
    intro c hc
    unfold DiscView.colAt at hc
    split_ifs at hc with hex
    have := hex.choose_spec
    rw [Option.some.inj hc] at this
    exact rest_seen this
  unfold DiscView.task at h ⊢
  cases hc : D.colAt (D.grid s i) with
  | none => rw [hc] at h; exact absurd h (lt_irrefl _)
  | some c =>
    rw [hc] at h
    simp only at h ⊢
    split_ifs at h ⊢ with h1 h2 h3 h4
    · exact absurd h (lt_irrefl _)
    · have hr : 1 ≤ D.rank c ∧ D.rank c ≤ D.k := rank_le (hcol c hc)
      have hf := freeSlot_spec hr.1 hr.2 hn s
      have ht : D.freeSlot s (D.rank c) < D.M := by
        have := hf.1.2.1; unfold DiscView.M; omega
      exact ⟨c, _, rfl, ht, rfl, mv_lt hi ht, Or.inl ⟨h1, hf.1, hf.2.1, hf.2.2.2⟩⟩
    · have ht : D.I + 1 < D.M := by unfold DiscView.M; omega
      exact ⟨c, _, rfl, ht, rfl, mv_lt hi ht, Or.inr ⟨h1, Or.inl ⟨rfl, h3⟩⟩⟩
    · have ht : D.I + 2 < D.M := by unfold DiscView.M; omega
      exact ⟨c, _, rfl, ht, rfl, mv_lt hi ht, Or.inr ⟨h1, Or.inr ⟨rfl, h4⟩⟩⟩
    · exact absurd h (lt_irrefl _)

/-- **The signalling procedure always shows a readable code**: the leader keeps its command
(`Keep`), or goes to the point of a code that is "nothing", "sorted" or a command it may give. -/
theorem cmd_spec (hk : 0 < D.k) (hn : 2 ≤ D.n) (two : Prop) :
    (D.cmd two = D.me ∧ D.Keep two) ∨ ∃ s g, (s = 1 ∨ s = -1) ∧ g < D.G ∧
      D.cmd two = D.codePt s g ∧ (g = 0 ∨ g = 1 ∨ ∃ i, D.CanCmd two s i ∧ g = D.task s i) := by
  have ho := ownSide_pm D.me
  have ho' : -ownSide D.me = 1 ∨ -ownSide D.me = -1 := by
    rcases ho with h | h <;> rw [h] <;> norm_num
  have h0 : 0 < D.G := quiet_lt hk (by omega)
  have h1 : 1 < D.G := quiet_lt hk (by omega)
  have ht : ∀ s i, D.CanCmd two s i → D.task s i < D.G := fun s i h => by
    obtain ⟨_, _, _, _, _, h6, _⟩ := task_spec hn h.2.1 h.2.2.2.2
    exact h6
  unfold DiscView.cmd
  split_ifs with c1 c2 c3 c4 c5
  · exact Or.inr ⟨_, 0, ho, h0, rfl, Or.inl rfl⟩
  · exact Or.inl ⟨rfl, c2⟩
  · exact Or.inr ⟨_, _, ho, ht _ _ c4, rfl, Or.inr (Or.inr ⟨_, c4, rfl⟩)⟩
  · obtain ⟨s, hs⟩ := Nat.find_spec c3
    have e : s = -ownSide D.me := by
      have hne : s ≠ ownSide D.me := fun e => c4 (e ▸ hs)
      rcases hs.2.2.1 with h | h <;> rcases ho with h' | h' <;>
        first | exact absurd (h.trans h'.symm) hne | simp [h, h']
    rw [e] at hs
    exact Or.inr ⟨_, _, ho', ht _ _ hs, rfl, Or.inr (Or.inr ⟨_, hs, rfl⟩)⟩
  · exact Or.inr ⟨_, 0, ho, h0, rfl, Or.inl rfl⟩
  · exact Or.inr ⟨_, 1, ho, h1, rfl, Or.inr (Or.inl rfl)⟩

/-- A command that is kept is still a command the leader may give, and it is read in one way. -/
theorem keep_spec {two : Prop} (h : D.Keep two) : ∃ i t, t < D.M ∧ D.code D.me = D.mv i t ∧
    D.CanCmd two (side D.me) i ∧ ∀ i' t', t' < D.M → D.code D.me = D.mv i' t' → i' = i ∧ t' = t := by
  obtain ⟨-, i, t, h1, h2, h3, -⟩ := h
  exact ⟨i, t, h1, h2, h3, fun i' t' h4 h5 => mv_inj h4 h1 (h5.symm.trans h2)⟩

end View

/-! ## All robots read the same -/

section World

variable {n m : ℕ} {w : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {a b : Fin n}

/-- The number of the colour `c` if the diameter robots have the colour `c₀`: `k` for `c₀`, and
`1, ..., k - 1` in the colour order for the others (repair G9). -/
def number (col : Fin n → Fin m) (c₀ c : Fin m) : ℕ :=
  if c = c₀ then (Finset.univ.image col).card
  else ((Finset.univ.image col).filter fun c' => c' ≠ c₀ ∧ c' < c).card + 1

/-- The numbers are `1, ..., k`. -/
theorem number_le (c₀ : Fin m) (i : Fin n) :
    1 ≤ number col c₀ (col i) ∧ number col c₀ (col i) ≤ (Finset.univ.image col).card := by
  have hc : col i ∈ Finset.univ.image col := Finset.mem_image_of_mem _ (Finset.mem_univ i)
  unfold number
  split_ifs with h
  · exact ⟨Finset.card_pos.2 ⟨_, hc⟩, le_rfl⟩
  · exact ⟨Nat.succ_pos _, Finset.card_lt_card
      (Finset.filter_ssubset.2 ⟨col i, hc, fun h' => lt_irrefl _ h'.2⟩)⟩

/-- **Different colours have different numbers**, so a number tells the colour. -/
theorem number_inj (r i j : Fin n) (h : number col (col r) (col i) = number col (col r) (col j)) :
    col i = col j := by
  have hmem : ∀ x, col x ∈ Finset.univ.image col := fun x =>
    Finset.mem_image_of_mem _ (Finset.mem_univ x)
  -- a colour other than that of the diameter robots has a number below `k`
  have hlt : ∀ x, col x ≠ col r →
      ((Finset.univ.image col).filter fun c' => c' ≠ col r ∧ c' < col x).card + 1 <
        (Finset.univ.image col).card := by
    intro x hx
    have h1 : (Finset.univ.image col).filter (fun c' => c' ≠ col r ∧ c' < col x) ⊂
        (Finset.univ.image col).erase (col r) := by
      refine (Finset.ssubset_iff_of_subset fun c hc => ?_).2
        ⟨col x, Finset.mem_erase.2 ⟨hx, hmem x⟩, fun h' => lt_irrefl _ (Finset.mem_filter.1 h').2.2⟩
      have := Finset.mem_filter.1 hc
      exact Finset.mem_erase.2 ⟨this.2.1, this.1⟩
    have h2 := Finset.card_lt_card h1
    rw [Finset.card_erase_of_mem (hmem r)] at h2
    omega
  -- the numbers of two other colours are in the colour order
  have hmono : ∀ x y, col x ≠ col r → col x < col y →
      ((Finset.univ.image col).filter fun c' => c' ≠ col r ∧ c' < col x).card <
        ((Finset.univ.image col).filter fun c' => c' ≠ col r ∧ c' < col y).card := by
    intro x y hx hxy
    refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun c hc => ?_).2
      ⟨col x, Finset.mem_filter.2 ⟨hmem x, hx, hxy⟩,
        fun h' => lt_irrefl _ (Finset.mem_filter.1 h').2.2⟩)
    have := Finset.mem_filter.1 hc
    exact Finset.mem_filter.2 ⟨this.1, this.2.1, this.2.2.trans hxy⟩
  unfold number at h
  split_ifs at h with h1 h2 h2
  · exact h1.trans h2.symm
  · have := hlt j h2; omega
  · have := hlt i h1; omega
  · rcases lt_trichotomy (col i) (col j) with h3 | h3 | h3
    · have := hmono i j h1 h3; omega
    · exact h3
    · have := hmono j i h2 h3; omega

theorem viewIn_colours (H : UnitWorld w col a b) (s : ℝ) (i : Fin n) :
    (viewIn w col s i).seen.image Prod.snd = Finset.univ.image col := by
  ext c
  simp only [viewIn, discOf, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨_, ⟨j, -, rfl⟩, h⟩; exact ⟨j, h⟩
  · rintro ⟨j, h⟩
    by_cases e : j = i
    · obtain ⟨j', h1, h2⟩ := H.twice j
      exact ⟨_, ⟨j', e ▸ h1, rfl⟩, h2.trans h⟩
    · exact ⟨_, ⟨j, e, rfl⟩, h⟩

/-- The robot at the end `e` of the diameter in a frame of sign `s`. -/
theorem mem_end (H : UnitWorld w col a b) {s e : ℝ} (hs : s = 1 ∨ s = -1) (he : e = 1 ∨ e = -1)
    {i : Fin n} (ha : i ≠ a) (hb : i ≠ b) (c : Fin m) :
    (endAt e, c) ∈ (viewIn w col s i).seen ↔ c = col (if 0 < s * e then b else a) := by
  have key : refl s (w (if 0 < s * e then b else a)) = endAt e := by
    rcases hs with rfl | rfl <;> rcases he with rfl | rfl <;>
      norm_num [InnerPoint.refl, H.left, H.right, endAt, endL, endR]
  have hne : (if 0 < s * e then b else a) ≠ i := by
    split_ifs
    · exact hb.symm
    · exact ha.symm
  simp only [viewIn, discOf, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
    Prod.mk.injEq]
  constructor
  · rintro ⟨j, -, h1, rfl⟩
    rw [H.inj (refl_inj hs (h1.trans key.symm))]
  · rintro rfl
    exact ⟨_, hne, key, rfl⟩

theorem sameEnds_iff (H : UnitWorld w col a b) {s : ℝ} (hs : s = 1 ∨ s = -1) {i : Fin n}
    (ha : i ≠ a) (hb : i ≠ b) : (viewIn w col s i).SameEnds ↔ col a = col b := by
  have hL := mem_end H hs (e := -1) (Or.inr rfl) ha hb
  have hR := mem_end H hs (e := 1) (Or.inl rfl) ha hb
  have eL : endAt (-1) = endL := by unfold endAt; rw [ite_eq_right (by norm_num)]
  have eR : endAt 1 = endR := by unfold endAt; rw [ite_eq_left (by norm_num)]
  rw [eL] at hL
  rw [eR] at hR
  unfold DiscView.SameEnds
  simp only [hL, hR]
  rcases hs with rfl | rfl <;> norm_num
  exact eq_comm

/-- **All robots number the colours in the same way**, whatever their frames, if the diameter robots
have one colour. -/
theorem rank_eq (H : UnitWorld w col a b) (hab : col a = col b) {s : ℝ} (hs : s = 1 ∨ s = -1)
    {i : Fin n} (ha : i ≠ a) (hb : i ≠ b) (c : Fin m) :
    (viewIn w col s i).rank c = number col (col a) c := by
  have eL : endAt (-1) = endL := by unfold endAt; rw [ite_eq_right (by norm_num)]
  have hL : ∀ c, (endL, c) ∈ (viewIn w col s i).seen ↔ c = col a := by
    intro c
    rw [← eL, mem_end H hs (Or.inr rfl) ha hb]
    split_ifs
    · rw [hab]
    · rfl
  unfold DiscView.rank number
  simp only [hL, viewIn_colours H, viewIn_k H, ne_eq]

/-! ### The tie-break by the colours of the diameter robots -/

theorem side_refl {s : ℝ} (hs : s = 1 ∨ s = -1) (z : ℝ × ℝ) : side (refl s z) = s * side z := by
  unfold side InnerPoint.refl
  rcases hs with rfl | rfl
  · simp
  · rcases lt_trichotomy z.1 0 with h | h | h
    · simp [h, not_lt.2 h.le]
    · simp [h]
    · simp [h, not_lt.2 h.le]

theorem smallerEnd_iff (H : UnitWorld w col a b) {s e : ℝ} (hs : s = 1 ∨ s = -1)
    (he : e = 1 ∨ e = -1) {i : Fin n} (ha : i ≠ a) (hb : i ≠ b) :
    (viewIn w col s i).SmallerEnd e ↔
      if 0 < s * e then col b < col a else col a < col b := by
  have he' : -e = 1 ∨ -e = -1 := by rcases he with rfl | rfl <;> norm_num
  unfold DiscView.SmallerEnd
  simp only [mem_end H hs he ha hb, mem_end H hs he' ha hb]
  rcases hs with rfl | rfl <;> rcases he with rfl | rfl <;> norm_num

/-- **The tie-break elects exactly one** (`SmallerEnd`): if the diameter robots have different colours
and two robots are in different halves, exactly one of them is on the side of the smaller colour,
each judging in its own frame. -/
theorem smallerEnd_one (H : UnitWorld w col a b) (hab : col a ≠ col b) {i i' : Fin n}
    (ha : i ≠ a) (hb : i ≠ b) (ha' : i' ≠ a) (hb' : i' ≠ b) {s s' : ℝ} (hs : s = 1 ∨ s = -1)
    (hs' : s' = 1 ∨ s' = -1) (h : side (w i) * side (w i') = -1) :
    (viewIn w col s i).SmallerEnd (side (viewIn w col s i).me) ↔
      ¬ (viewIn w col s' i').SmallerEnd (side (viewIn w col s' i').me) := by
  have h1 : (w i).1 ≠ 0 := fun h0 => by
    have : side (w i) = 0 := by unfold side; simp [h0]
    rw [this] at h; norm_num at h
  have h2 : (w i').1 ≠ 0 := fun h0 => by
    have : side (w i') = 0 := by unfold side; simp [h0]
    rw [this] at h; norm_num at h
  have key : ∀ {t : ℝ} {j : Fin n}, (t = 1 ∨ t = -1) → j ≠ a → j ≠ b → (w j).1 ≠ 0 →
      ((viewIn w col t j).SmallerEnd (side (viewIn w col t j).me) ↔
        if 0 < side (w j) then col b < col a else col a < col b) := by
    intro t j ht hja hjb hj
    have e : side (viewIn w col t j).me = t * side (w j) := side_refl ht (w j)
    have e2 : t * (t * side (w j)) = side (w j) := by rcases ht with rfl | rfl <;> ring
    have e3 : t * side (w j) = 1 ∨ t * side (w j) = -1 := by
      rcases ht with rfl | rfl <;> rcases side_pm hj with h | h <;> rw [h] <;> norm_num
    rw [e, smallerEnd_iff H ht e3 hja hjb, e2]
  rw [key hs ha hb h1, key hs' ha' hb' h2]
  rcases side_pm h1 with e | e <;> rcases side_pm h2 with e' | e' <;> rw [e, e'] at h ⊢ <;>
    first | (exfalso; norm_num at h; done) | norm_num
  · exact ⟨fun h => h.le, fun h => lt_of_le_of_ne h hab.symm⟩
  · exact ⟨fun h => h.le, fun h => lt_of_le_of_ne h hab⟩

/-! ### Reading does not depend on the reader -/

section Same

variable {D D' : DiscView m} (hn : D.n = D'.n) (hk : D.k = D'.k)
include hn hk

theorem I_same : D.I = D'.I := by unfold DiscView.I; rw [hn, hk]
theorem alpha_same : D.alpha = D'.alpha := by unfold DiscView.alpha; rw [I_same hn hk]
theorem G_same : D.G = D'.G := by unfold DiscView.G DiscView.M; rw [I_same hn hk, hk]

theorem grid_same (s : ℝ) (i : ℕ) : D.grid s i = D'.grid s i := by
  unfold DiscView.grid; rw [alpha_same hn hk]
theorem codePt_same (s : ℝ) (g : ℕ) : D.codePt s g = D'.codePt s g := by
  unfold DiscView.codePt; rw [alpha_same hn hk, G_same hn hk]
omit hk in
theorem markSlot_same (j v : ℕ) : D.markSlot j v = D'.markSlot j v := by
  unfold DiscView.markSlot; rw [hn]
theorem mv_same (i t : ℕ) : D.mv i t = D'.mv i t := by
  unfold DiscView.mv DiscView.M; rw [I_same hn hk, hk]

theorem code_same {z z' : ℝ × ℝ} (h1 : z.1 = 0 ↔ z'.1 = 0) (h : z.2 = z'.2) :
    D.code z = D'.code z' := by
  unfold DiscView.code
  simp only [G_same hn hk, alpha_same hn hk, h, ne_eq, h1]

end Same

theorem refl_polar' (s e θ r : ℝ) : refl s (polar e θ r) = polar (s * e) θ r := by
  refine Prod.ext ?_ rfl
  simp only [InnerPoint.refl, polar]; ring

theorem sign_mul {s e : ℝ} (hs : s = 1 ∨ s = -1) (he : e = 1 ∨ e = -1) :
    s * e = 1 ∨ s * e = -1 := by
  rcases hs with rfl | rfl <;> rcases he with rfl | rfl <;> norm_num

/-- **Two observers read the same** at one robot `j`, in any two frames: leader or not, code, index
and mark. -/
theorem views_agree (H : UnitWorld w col a b) {s s' : ℝ} (hs : s = 1 ∨ s = -1)
    (hs' : s' = 1 ∨ s' = -1) (i i' j : Fin n) :
    ((viewIn w col s i).Arc (refl s (w j)) ↔ (viewIn w col s' i').Arc (refl s' (w j))) ∧
      (viewIn w col s i).code (refl s (w j)) = (viewIn w col s' i').code (refl s' (w j)) ∧
      (viewIn w col s i).idx (refl s (w j)) = (viewIn w col s' i').idx (refl s' (w j)) ∧
      (viewIn w col s i).mark ((viewIn w col s i).idx (refl s (w j))) =
        (viewIn w col s' i').mark ((viewIn w col s' i').idx (refl s' (w j))) := by
  have hn : (viewIn w col s i).n = (viewIn w col s' i').n := by
    rw [viewIn_n H hs, viewIn_n H hs']
  have hk : (viewIn w col s i).k = (viewIn w col s' i').k := by rw [viewIn_k H, viewIn_k H]
  have e : (viewIn w col s i).idx (refl s (w j)) = (viewIn w col s' i').idx (refl s' (w j)) :=
    idx_same hn hk rfl
  refine ⟨arc_same hn hk ?_ rfl, code_same hn hk ?_ rfl, e, ?_⟩
  · rcases hs with rfl | rfl <;> rcases hs' with rfl | rfl <;> simp [InnerPoint.refl]
  · rcases hs with rfl | rfl <;> rcases hs' with rfl | rfl <;> simp [InnerPoint.refl]
  · rw [e]; exact mark_same hn hk _

end World

/-! ## Shown in one round, read in the next -/

section Round

variable {n m : ℕ} {p : Config n} {a b : Fin n} {col : Fin n → Fin m}

/-- The hypotheses on one round: `a` and `b` are the diameter robots before and after it, all robots
see each other before and after it, every colour is on two robots, and the positions after it are
distinct. -/
structure Round (col : Fin n → Fin m) (a b : Fin n) (σ : Set (Fin n)) (s : Fin n → ℝ)
    (p : Config n) : Prop where
  twice : ∀ i, ∃ j, j ≠ i ∧ col j = col i
  sign : ∀ i, s i = 1 ∨ s i = -1
  inj : Function.Injective p
  diam : Diam p a b
  sight : ∀ i j, i ≠ j → SeesOpaque p i j
  inj' : Function.Injective (absStep col σ s p)
  diam' : Diam (absStep col σ s p) a b
  sight' : ∀ i j, i ≠ j → SeesOpaque (absStep col σ s p) i j

variable {σ : Set (Fin n)} {s : Fin n → ℝ}

/-- One round of the last stage satisfies the hypotheses (from #6879), if the positions after it are
distinct. -/
theorem round_of_legit (hcol : ∀ i, ∃ j, j ≠ i ∧ col j = col i) (hp : Function.Injective p)
    (H : Diam p a b) (hW : Wide col p a b) (hs : ∀ i, s i = 1 ∨ s i = -1)
    (hL : ∀ i ∈ σ, i ≠ a → i ≠ b → (viewOf col (s i) p i).Legit)
    (hq : Function.Injective (absStep col σ s p)) : Round col a b σ s p where
  twice := hcol
  sign := hs
  inj := hp
  diam := H
  sight _ _ h := sees_of_wide H hW (hp.ne h)
  inj' := hq
  diam' := (lastStage_step hcol hp H hW σ s hs hL).2.2.1
  sight' i j h := (lastStage_sight hcol hp H hW σ s hs hL).2.2 i j (hq.ne h)

/-- The same while all robots are on the semicircle, before and after the round. -/
theorem round_of_onC (hcol : ∀ i, ∃ j, j ≠ i ∧ col j = col i) (hp : Function.Injective p)
    (H : Diam p a b) (hs : ∀ i, s i = 1 ∨ s i = -1) (hC : ∀ i, OnC (unitOf p a b i))
    (hq : Function.Injective (absStep col σ s p)) (H' : Diam (absStep col σ s p) a b)
    (hC' : ∀ i, OnC (unitOf (absStep col σ s p) a b i)) : Round col a b σ s p where
  twice := hcol
  sign := hs
  inj := hp
  diam := H
  sight _ _ h := sees_of_wide H (wide_of_onC (col := col) hC) (hp.ne h)
  inj' := hq
  diam' := H'
  sight' _ _ h := sees_of_wide H' (wide_of_onC (col := col) hC') (hq.ne h)

/-- The place of robot `j` after the round, in the frame of sign `s'`. -/
def placeAfter (col : Fin n → Fin m) (a b : Fin n) (σ : Set (Fin n)) (s : Fin n → ℝ)
    (p : Config n) (s' : ℝ) (j : Fin n) : ℝ × ℝ := refl s' (unitOf (absStep col σ s p) a b j)

/-- **A destination is seen by all others in the next round.**  Robot `j` was active and went to the
point `u` of its own unit coordinates.  Then robot `i` sees it, with its colour, at the point `u`
taken over to its own frame. -/
theorem seen_after (R : Round col a b σ s p) {j : Fin n} (hj : j ∈ σ) (hja : j ≠ a) (hjb : j ≠ b)
    {u : ℝ × ℝ} (hact : (viewOf col (s j) p j).act = .go u) {i : Fin n} (hia : i ≠ a) (hib : i ≠ b)
    (hij : j ≠ i) {s' : ℝ} (hs' : s' = 1 ∨ s' = -1) :
    placeAfter col a b σ s p s' j = refl s' (refl (s j) u) ∧
      (placeAfter col a b σ s p s' j, col j) ∈
        (viewOf col s' (absStep col σ s p) i).others := by
  have ea : absStep col σ s p a = p a := by
    unfold absStep; split_ifs
    · exact (absDest_ends R.diam R.sight (R.sign a)).1
    · rfl
  have eb : absStep col σ s p b = p b := by
    unfold absStep; split_ifs
    · exact (absDest_ends R.diam R.sight (R.sign b)).2
    · rfl
  have ej : absStep col σ s p j = absDest col (s j) p j := by
    unfold absStep; rw [ite_eq_left hj]
  refine ⟨?_, ?_⟩
  · unfold placeAfter unitOf
    rw [ea, eb, ej, (absDest_below R.diam R.sight (R.sign j) hja hjb).2 u hact]
  · rw [viewOf_eq R.diam' R.sight' hs' hia hib,
      mem_others (unitWorld R.diam' R.inj' R.twice) hs']
    exact ⟨j, hij, hja, hjb, rfl⟩

/-- The views before and after the round have the same numbers of robots and of colours. -/
theorem nk_after (R : Round col a b σ s p) {i j : Fin n} (hja : j ≠ a) (hjb : j ≠ b) (hia : i ≠ a)
    (hib : i ≠ b) {s' : ℝ} (hs' : s' = 1 ∨ s' = -1) :
    (viewOf col (s j) p j).n = (viewOf col s' (absStep col σ s p) i).n ∧
      (viewOf col (s j) p j).k = (viewOf col s' (absStep col σ s p) i).k ∧
      (viewOf col s' (absStep col σ s p) i).k = (Finset.univ.image col).card ∧
      0 < (viewOf col s' (absStep col σ s p) i).k := by
  have U := unitWorld (col := col) R.diam R.inj R.twice
  have U' := unitWorld (col := col) R.diam' R.inj' R.twice
  rw [viewOf_eq R.diam R.sight (R.sign j) hja hjb, viewOf_eq R.diam' R.sight' hs' hia hib,
    viewIn_n U (R.sign j), viewIn_n U' hs', viewIn_k U, viewIn_k U']
  exact ⟨rfl, rfl, rfl, Finset.card_pos.2 ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩⟩

/-- **A code that is shown is read by every robot** (p. 12, repairs G3, G9, G10).  If robot `j` was
active and went to the point of the code `g` in the half `e` of its frame, then in the next round
every other robot `i` below the diameter sees it as a leader, in that half, and reads `g`. -/
theorem code_read (R : Round col a b σ s p) {j : Fin n} (hj : j ∈ σ) (hja : j ≠ a) (hjb : j ≠ b)
    {e : ℝ} (he : e = 1 ∨ e = -1) {g : ℕ} (hg : g < (viewOf col (s j) p j).G)
    (hact : (viewOf col (s j) p j).act = .go ((viewOf col (s j) p j).codePt e g)) {i : Fin n}
    (hia : i ≠ a) (hib : i ≠ b) (hij : j ≠ i) {s' : ℝ} (hs' : s' = 1 ∨ s' = -1) :
    (placeAfter col a b σ s p s' j, col j) ∈ (viewOf col s' (absStep col σ s p) i).arcs ∧
      side (placeAfter col a b σ s p s' j) = s' * (s j * e) ∧
      (viewOf col s' (absStep col σ s p) i).code (placeAfter col a b σ s p s' j) = g := by
  obtain ⟨h1, h2⟩ := seen_after R hj hja hjb hact hia hib hij hs'
  obtain ⟨hn, hk, -, h0⟩ := nk_after R hja hjb hia hib hs'
  have hσ := sign_mul hs' (sign_mul (R.sign j) he)
  have e1 : placeAfter col a b σ s p s' j =
      (viewOf col s' (absStep col σ s p) i).codePt (s' * (s j * e)) g := by
    rw [h1, codePt_same hn hk]
    unfold DiscView.codePt
    rw [refl_polar', refl_polar']
  rw [G_same hn hk] at hg
  refine ⟨Finset.mem_filter.2 ⟨h2, ?_⟩, ?_, ?_⟩
  · show DiscView.Arc _ (placeAfter col a b σ s p s' j)
    rw [e1]; exact arc_codePt h0 hσ hg
  · rw [e1]; exact side_codePt h0 hσ hg
  · rw [e1]; exact code_codePt h0 hσ hg

/-- **A grid point that is taken is read by every robot**, with its index and its half; the robot on it
is not taken for a leader. -/
theorem idx_read (R : Round col a b σ s p) {j : Fin n} (hj : j ∈ σ) (hja : j ≠ a) (hjb : j ≠ b)
    {e : ℝ} (he : e = 1 ∨ e = -1) {x : ℕ} (hx0 : 0 < x) (hx : x < (viewOf col (s j) p j).I)
    (hact : (viewOf col (s j) p j).act = .go ((viewOf col (s j) p j).grid e x)) {i : Fin n}
    (hia : i ≠ a) (hib : i ≠ b) (hij : j ≠ i) {s' : ℝ} (hs' : s' = 1 ∨ s' = -1) :
    (placeAfter col a b σ s p s' j, col j) ∈ (viewOf col s' (absStep col σ s p) i).onW ∧
      side (placeAfter col a b σ s p s' j) = s' * (s j * e) ∧
      (viewOf col s' (absStep col σ s p) i).idx (placeAfter col a b σ s p s' j) = x := by
  obtain ⟨h1, h2⟩ := seen_after R hj hja hjb hact hia hib hij hs'
  obtain ⟨hn, hk, -, h0⟩ := nk_after R hja hjb hia hib hs'
  have hσ := sign_mul hs' (sign_mul (R.sign j) he)
  have e1 : placeAfter col a b σ s p s' j =
      (viewOf col s' (absStep col σ s p) i).grid (s' * (s j * e)) x := by
    rw [h1, grid_same hn hk]
    unfold DiscView.grid
    rw [refl_polar', refl_polar']
  rw [I_same hn hk] at hx
  have e2 : (viewOf col s' (absStep col σ s p) i).idx (placeAfter col a b σ s p s' j) = x := by
    rw [e1]; exact idx_grid _ hx0 hx
  refine ⟨Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨h2, ?_⟩, ?_⟩, ?_, e2⟩
  · exact (code_of_idx (by rw [e2]; exact hx0)).1
  · show OnC (placeAfter col a b σ s p s' j)
    rw [e1]
    have := polar_sq hσ (x * (viewOf col s' (absStep col σ s p) i).alpha) 1
    rw [one_pow] at this; exact this
  · rw [e1]; exact side_grid hσ hx

/-- **Two leaders: the number of the own colour is told by a code** (repair G3).  If leader `j` showed
the number of the colour of robot `i`, then `i`, which does not know its colour, reads a code of the
last stage between `2` and `1 + k`, and the code minus one is the number of its colour. -/
theorem number_read_code (R : Round col a b σ s p) (hab : col a = col b) {j : Fin n} (hj : j ∈ σ)
    (hja : j ≠ a) (hjb : j ≠ b) {i : Fin n} (hia : i ≠ a) (hib : i ≠ b) (hij : j ≠ i) {e : ℝ}
    (he : e = 1 ∨ e = -1)
    (hact : (viewOf col (s j) p j).act =
      .go ((viewOf col (s j) p j).codePt e (1 + (viewOf col (s j) p j).rank (col i))))
    {s' : ℝ} (hs' : s' = 1 ∨ s' = -1) :
    (viewOf col s' (absStep col σ s p) i).code (placeAfter col a b σ s p s' j) =
        1 + number col (col a) (col i) ∧
      2 ≤ (viewOf col s' (absStep col σ s p) i).code (placeAfter col a b σ s p s' j) ∧
      (viewOf col s' (absStep col σ s p) i).code (placeAfter col a b σ s p s' j) ≤
        1 + (viewOf col s' (absStep col σ s p) i).k := by
  obtain ⟨-, hk, hK, h0⟩ := nk_after R hja hjb hia hib hs'
  have er : (viewOf col (s j) p j).rank (col i) = number col (col a) (col i) := by
    rw [viewOf_eq R.diam R.sight (R.sign j) hja hjb]
    exact rank_eq (unitWorld R.diam R.inj R.twice) hab (R.sign j) hja hjb _
  have hle := number_le (col := col) (col a) i
  rw [er] at hact
  have h := (code_read R hj hja hjb he (quiet_lt (hk ▸ h0) (by omega)) hact hia hib hij hs').2.2
  exact ⟨h, by omega, by omega⟩

/-- **A single leader: the number of its colour is told by a mark** (repair G3).  If robot `j` went to
the slot of sector `t` marked with the number of the colour of robot `i`, then `i` reads the sector
`t` and, as the mark, the number of its own colour. -/
theorem number_read_mark (R : Round col a b σ s p) (hab : col a = col b) {j : Fin n} (hj : j ∈ σ)
    (hja : j ≠ a) (hjb : j ≠ b) {i : Fin n} (hia : i ≠ a) (hib : i ≠ b) (hij : j ≠ i) {e : ℝ}
    (he : e = 1 ∨ e = -1) {t : ℕ} (ht1 : 1 ≤ t) (ht : t ≤ (viewOf col (s j) p j).k)
    (hact : (viewOf col (s j) p j).act = .go ((viewOf col (s j) p j).grid e
      ((viewOf col (s j) p j).markSlot t ((viewOf col (s j) p j).rank (col i)))))
    {s' : ℝ} (hs' : s' = 1 ∨ s' = -1) :
    (placeAfter col a b σ s p s' j, col j) ∈ (viewOf col s' (absStep col σ s p) i).onW ∧
      (viewOf col s' (absStep col σ s p) i).sect
        ((viewOf col s' (absStep col σ s p) i).idx (placeAfter col a b σ s p s' j)) = t ∧
      (viewOf col s' (absStep col σ s p) i).mark
        ((viewOf col s' (absStep col σ s p) i).idx (placeAfter col a b σ s p s' j)) =
          number col (col a) (col i) := by
  obtain ⟨hn, hk, hK, h0⟩ := nk_after R hja hjb hia hib hs'
  have U := unitWorld (col := col) R.diam R.inj R.twice
  have er : (viewOf col (s j) p j).rank (col i) = number col (col a) (col i) := by
    rw [viewOf_eq R.diam R.sight (R.sign j) hja hjb]
    exact rank_eq U hab (R.sign j) hja hjb _
  have hkn : (viewOf col (s j) p j).k + 2 ≤ (viewOf col (s j) p j).n := by
    apply k_add_two_le
    rw [viewOf_eq R.diam R.sight (R.sign j) hja hjb]
    exact (sameEnds_iff U (R.sign j) hja hjb).2 hab
  have hle := number_le (col := col) (col a) i
  rw [er] at hact
  have hM := mark_markSlot (D := viewOf col (s j) p j) ht1 ht hle.1 (by omega) hkn
  obtain ⟨h1, -, h3⟩ := idx_read R hj hja hjb he hM.2.2.2.1 hM.2.2.2.2 hact hia hib hij hs'
  refine ⟨h1, ?_, ?_⟩
  · rw [h3, ← sect_same hn]; exact hM.2.1
  · rw [h3, ← mark_same hn hk]; exact hM.1

/-- **A command reaches the robot that is meant, and only this one** (pp. 12-13).  Leader `j` went to
the code "the robot at index `x` goes to `t`" in the half `e`.  Let robot `i` be in that half and no
leader, in a view with at most one leader in each half.  If its index is `x`, it can read the target
`t` only; otherwise it reads no command. -/
theorem command_read (R : Round col a b σ s p) {j : Fin n} (hj : j ∈ σ) (hja : j ≠ a) (hjb : j ≠ b)
    {e : ℝ} (he : e = 1 ∨ e = -1) {x t : ℕ} (hx : x < (viewOf col (s j) p j).I)
    (ht : t < (viewOf col (s j) p j).M)
    (hact : (viewOf col (s j) p j).act =
      .go ((viewOf col (s j) p j).codePt e ((viewOf col (s j) p j).mv x t)))
    {i : Fin n} (hia : i ≠ a) (hib : i ≠ b) (hij : j ≠ i) {s' : ℝ} (hs' : s' = 1 ∨ s' = -1)
    {D : DiscView m} (hD : D = viewOf col s' (absStep col σ s p) i) (hA : D.ArcsOK)
    (hm : ¬ D.Arc D.me) (hside : side D.me = s' * (s j * e)) (t' : ℕ) :
    (D.idx D.me = x → (D.Told2 t' ↔ t' = t ∧ D.inner = ∅ ∧
      (D.I < t ∨ (1 ≤ t ∧ ∀ o ∈ D.others, o.1 ≠ D.grid (side D.me) t)))) ∧
    (D.idx D.me ≠ x → ¬ D.Told2 t') := by
  subst hD
  obtain ⟨hn, hk, -, -⟩ := nk_after R hja hjb hia hib hs'
  obtain ⟨h1, h2, h3⟩ := code_read R hj hja hjb he (mv_lt hx ht) hact hia hib hij hs'
  rw [mv_same hn hk] at h3
  have ht' : t < (viewOf col s' (absStep col σ s p) i).M := by
    unfold DiscView.M at ht ⊢; rwa [← I_same hn hk]
  exact ⟨fun h => told2_iff hA hm h1 (h2.trans hside.symm) ht' (by rw [h]; exact h3) t',
    fun h => not_told2_of_ne hA hm h1 (h2.trans hside.symm) ht' h3 (Ne.symm h) t'⟩

end Round

end

end MobilityMatters.Survey.Separation.Opaque.Codes
