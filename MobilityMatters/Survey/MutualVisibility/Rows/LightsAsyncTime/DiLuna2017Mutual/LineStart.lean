module

public import MobilityMatters.Survey.MutualVisibility.Rows.LightsAsyncTime.DiLuna2017Mutual.Depletion

@[expose] public section

/-!
# Mutual visibility, Lights ASYNC rigid ([DiLuna2017Mutual]): starts on a line

Hub task #1862, part (L) of the argument in `Program.lean`, for three or more robots.  The ends
`r`, `s` of the row leave it at right angles, or one leaves and the other turns `Ext`.  The invariant
`L` follows the states of the two ends; the robots between them never move before both ends are
settled.

| source | Lean name | status |
|---|---|---|
| a row whose ends may be off the line: sight, corners, angles | `Geo` and its lemmas | PROVED |
| an end that has arrived has the robot next to it as a corner of the hull | `Geo.ext_near` | PROVED |
| every event keeps the invariant until both ends are settled | `L.step` | PROVED |
| both ends are settled at some time | `line_ends` | PROVED |

What follows (three robots on a line again, or a quiet configuration) is in
`DiLuna2017Mutual.lean`.
-/

namespace MobilityMatters.Survey.MutualVisibility.LightsAsyncTime.DiLuna2017Mutual.LineStart

open MobilityMatters MobilityMatters.Plane
open MobilityMatters.Survey.MutualVisibility.LightsAsyncTime.DiLuna2017Mutual.Program
open MobilityMatters.Survey.MutualVisibility.LightsAsyncTime.DiLuna2017Mutual.Run
open MobilityMatters.Survey.MutualVisibility.LightsAsyncTime.DiLuna2017Mutual.View
open MobilityMatters.Survey.MutualVisibility.LightsAsyncTime.DiLuna2017Mutual.VertexRun
open MobilityMatters.Survey.MutualVisibility.LightsAsyncTime.Sharma2015Optimal.Program (IsExt)

variable {k : ℕ}

/-! ## A row whose two ends may stand off the line -/

/-- The robots are at `(X i, Y i)` in the coordinates of the unit vector `e`; all but the ends `r`
and `s` are on the line `Y = 0`, between the ends; an end is off the line by at most its distance to
the nearest robot. -/
structure Geo (c : Config k) (r s : Fin k) (e : P) (X Y : Fin k → ℝ) : Prop where
  e1 : e 0 * e 0 + e 1 * e 1 = 1
  co : ∀ i j, c j - c i = (X j - X i) • e + (Y j - Y i) • perp e
  rs : X r < X s
  bt : ∀ i, i ≠ r → i ≠ s → X r < X i ∧ X i < X s
  inj : Function.Injective X
  zero : ∀ i, i ≠ r → i ≠ s → Y i = 0
  yr : ∀ i, i ≠ r → |Y r| ≤ |X i - X r|
  ys : ∀ i, i ≠ s → |Y s| ≤ |X i - X s|
  ex : ∃ i, i ≠ r ∧ i ≠ s

/-- Only one robot is between the ends. -/
def One (r s : Fin k) : Prop := ∀ i j, i ≠ r → i ≠ s → j ≠ r → j ≠ s → i = j

theorem One.sym {r s : Fin k} (h : One r s) : One s r :=
  fun i j h1 h2 h3 h4 => h i j h2 h1 h4 h3

theorem perp_neg (e : P) : perp (-e) = -perp e := by
  apply pext <;> simp

variable {c : Config k} {r s : Fin k} {e : P} {X Y : Fin k → ℝ}

theorem Geo.sym (G : Geo c r s e X Y) : Geo c s r (-e) (fun i => -X i) (fun i => -Y i) where
  e1 := by simp only [PiLp.neg_apply]; linarith [G.e1]
  co i j := by rw [G.co i j, perp_neg]; module
  rs := by linarith [G.rs]
  bt i h1 h2 := by obtain ⟨a, b⟩ := G.bt i h2 h1; constructor <;> linarith
  inj i j h := G.inj (neg_injective h)
  zero i h1 h2 := by rw [G.zero i h2 h1, neg_zero]
  yr i h := by rw [abs_neg, ← neg_sub', abs_neg]; exact G.ys i h
  ys i h := by rw [abs_neg, ← neg_sub', abs_neg]; exact G.yr i h
  ex := G.ex.imp fun _ h => ⟨h.2, h.1⟩

theorem Geo.lt (G : Geo c r s e X Y) {i : Fin k} (h : i ≠ r) : X r < X i := by
  by_cases hs : i = s
  · rw [hs]; exact G.rs
  · exact (G.bt i h hs).1

theorem Geo.ltS (G : Geo c r s e X Y) {i : Fin k} (h : i ≠ s) : X i < X s := by
  by_cases hs : i = r
  · rw [hs]; exact G.rs
  · exact (G.bt i hs h).2

theorem Geo.hrs (G : Geo c r s e X Y) : r ≠ s := fun h => by have := G.rs; rw [h] at this; exact lt_irrefl _ this

theorem Geo.inner_co (G : Geo c r s e X Y) (i j a b : Fin k) :
    inner ℝ (c j - c i) (c b - c a) = (X j - X i) * (X b - X a) + (Y j - Y i) * (Y b - Y a) := by
  rw [G.co i j, G.co a b]
  simp only [inn, perp0, perp1, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  linear_combination ((X j - X i) * (X b - X a) + (Y j - Y i) * (Y b - Y a)) * G.e1

theorem Geo.inner_dir (G : Geo c r s e X Y) (i j : Fin k) (u v : ℝ) :
    inner ℝ (c j - c i) (u • e + v • perp e) = (X j - X i) * u + (Y j - Y i) * v := by
  rw [G.co i j]
  simp only [inn, perp0, perp1, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  linear_combination ((X j - X i) * u + (Y j - Y i) * v) * G.e1

theorem dir_ne {e : P} (h1 : e 0 * e 0 + e 1 * e 1 = 1) {u v : ℝ} (h : u ≠ 0 ∨ v ≠ 0) :
    u • e + v • perp e ≠ 0 := by
  rw [ne_zero_iff]
  simp only [perp0, perp1, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have : (u * e 0 + v * -e 1) * (u * e 0 + v * -e 1) + (u * e 1 + v * e 0) * (u * e 1 + v * e 0) =
      u * u + v * v := by linear_combination (u * u + v * v) * h1
  rw [this]
  rcases h with h | h
  · have := mul_self_pos.2 h; have := mul_self_nonneg v; linarith
  · have := mul_self_pos.2 h; have := mul_self_nonneg u; linarith

theorem Geo.tri_co (G : Geo c r s e X Y) (i j l : Fin k) :
    tri (c i) (c j) (c l) = (X j - X i) * (Y l - Y i) - (Y j - Y i) * (X l - X i) := by
  have h1 := G.co i j
  have h2 := G.co i l
  have a0 := congrArg (fun v : P => v 0) h1
  have a1 := congrArg (fun v : P => v 1) h1
  have b0 := congrArg (fun v : P => v 0) h2
  have b1 := congrArg (fun v : P => v 1) h2
  simp only [perp0, perp1, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul] at a0 a1 b0 b1
  unfold tri
  rw [a0, a1, b0, b1]
  linear_combination ((X j - X i) * (Y l - Y i) - (Y j - Y i) * (X l - X i)) * G.e1

theorem Geo.cinj (G : Geo c r s e X Y) : Function.Injective c := by
  intro i j hij
  have h := G.inner_co i j i j
  rw [hij, sub_self, inner_zero_left] at h
  have h1 := mul_self_nonneg (X j - X i)
  have h2 := mul_self_nonneg (Y j - Y i)
  have h3 : (X j - X i) * (X j - X i) = 0 := by linarith
  exact G.inj (by linarith [mul_self_eq_zero.1 h3])

theorem Geo.ray (G : Geo c r s e X Y) {i j l : Fin k} {β : ℝ} (h : c l - c i = β • (c j - c i)) :
    X l - X i = β * (X j - X i) ∧ Y l - Y i = β * (Y j - Y i) := by
  have h1 := G.inner_dir i l 1 0
  have h2 := G.inner_dir i l 0 1
  rw [h, real_inner_smul_left, G.inner_dir] at h1 h2
  constructor <;> linarith

theorem Geo.btw (G : Geo c r s e X Y) {i j l : Fin k} (h : c l ∈ openSegment ℝ (c i) (c j)) :
    ∃ β : ℝ, 0 < β ∧ β < 1 ∧ X l - X i = β * (X j - X i) ∧ Y l - Y i = β * (Y j - Y i) := by
  obtain ⟨β, h1, h2, h3⟩ := MobilityMatters.Survey.MutualVisibility.Shared.openSegment_sub_common h
  exact ⟨β, h1, h2, G.ray h3⟩

theorem sees_symm {i j : Fin k} (h : SeesOpaque c i j) : SeesOpaque c j i := by
  intro l h1 h2 h3
  rw [openSegment_symm] at h3
  exact h l h2 h1 h3

/-- A robot between the ends sees an end that is off the line. -/
theorem Geo.sees_r (G : Geo c r s e X Y) {q : Fin k} (h1 : q ≠ r) (h2 : q ≠ s)
    (h : Y r ≠ 0 ∨ One r s) : SeesOpaque c q r := by
  intro l hl1 hl2 hl
  obtain ⟨β, hβ0, hβ1, hX, hY⟩ := G.btw hl
  obtain ⟨a1, a2⟩ := G.bt q h1 h2
  have hls : l ≠ s := by
    rintro rfl
    have := mul_pos hβ0 (sub_pos.2 a1)
    linarith
  rcases h with h | h
  · rw [G.zero l hl2 hls, G.zero q h1 h2, sub_zero, sub_zero] at hY
    rcases mul_eq_zero.1 hY.symm with h3 | h3
    · exact hβ0.ne' h3
    · exact h h3
  · exact hl1 (h l q hl2 hls h1 h2)

theorem Geo.sees_s (G : Geo c r s e X Y) {q : Fin k} (h1 : q ≠ r) (h2 : q ≠ s)
    (h : Y s ≠ 0 ∨ One r s) : SeesOpaque c q s :=
  G.sym.sees_r h2 h1 (h.imp (fun h => neg_ne_zero.2 h) One.sym)

/-- An end on the line sees the other end if that is off the line. -/
theorem Geo.sees_rs (G : Geo c r s e X Y) (h1 : Y r = 0) (h2 : Y s ≠ 0) : SeesOpaque c r s := by
  intro l hl1 hl2 hl
  obtain ⟨β, hβ0, hβ1, hX, hY⟩ := G.btw hl
  rw [G.zero l hl1 hl2, h1, sub_zero, sub_zero] at hY
  rcases mul_eq_zero.1 hY.symm with h3 | h3
  · exact hβ0.ne' h3
  · exact h2 h3

theorem Geo.supp_r (G : Geo c r s e X Y) : Supp c r := by
  refine ⟨(-1 : ℝ) • e + (0 : ℝ) • perp e, dir_ne G.e1 (Or.inl (by norm_num)), fun j => ?_⟩
  rw [G.inner_dir]
  by_cases h : j = r
  · rw [h]; simp
  · linarith [G.lt h]

/-- Someone is off the line, and not all robots are on a common line. -/
theorem Geo.nl_of (G : Geo c r s e X Y) (h : (Y r = 0 ∧ Y s ≠ 0) ∨ (Y r ≠ 0 ∧ Y s = 0) ∨
    (¬ One r s ∧ (Y r ≠ 0 ∨ Y s ≠ 0))) : NL c := by
  obtain ⟨q, h1, h2⟩ := G.ex
  obtain ⟨a1, a2⟩ := G.bt q h1 h2
  rcases h with ⟨h3, h4⟩ | ⟨h3, h4⟩ | ⟨h3, h4⟩
  · refine ⟨r, q, s, ?_⟩
    rw [G.tri_co, G.zero q h1 h2, h3]
    have := mul_ne_zero (sub_pos.2 a1).ne' h4
    intro h; apply this; linarith
  · refine ⟨s, q, r, ?_⟩
    rw [G.tri_co, G.zero q h1 h2, h4]
    have := mul_ne_zero (sub_neg.2 a2).ne h3
    intro h; apply this; linarith
  · unfold One at h3
    push Not at h3
    obtain ⟨a, b, b1, b2, b3, b4, b5⟩ := h3
    have hX : X b - X a ≠ 0 := fun h => b5 (G.inj (by linarith))
    rcases h4 with h4 | h4
    · refine ⟨a, b, r, ?_⟩
      rw [G.tri_co, G.zero a b1 b2, G.zero b b3 b4]
      have := mul_ne_zero hX h4
      intro h; apply this; linarith
    · refine ⟨a, b, s, ?_⟩
      rw [G.tri_co, G.zero a b1 b2, G.zero b b3 b4]
      have := mul_ne_zero hX h4
      intro h; apply this; linarith

theorem Geo.lined (G : Geo c r s e X Y) (h1 : Y r = 0) (h2 : Y s = 0) (i : Fin k) :
    ∃ n : P, n ≠ 0 ∧ ∀ j, inner ℝ (c j - c i) n = 0 := by
  have h : ∀ j, Y j = 0 := fun j => by
    by_cases hr : j = r
    · rw [hr, h1]
    by_cases hs : j = s
    · rw [hs, h2]
    · exact G.zero j hr hs
  refine ⟨(0 : ℝ) • e + (1 : ℝ) • perp e, dir_ne G.e1 (Or.inr one_ne_zero), fun j => ?_⟩
  rw [G.inner_dir, h, h]; ring

/-- Robot `m` is nearest to `r`. -/
def Near (X : Fin k → ℝ) (r m : Fin k) : Prop := m ≠ r ∧ ∀ j, j ≠ r → |X m - X r| ≤ |X j - X r|

theorem exists_near (X : Fin k → ℝ) {r i : Fin k} (h : i ≠ r) : ∃ m, Near X r m := by
  classical
  obtain ⟨m, hm, hm'⟩ := (Finset.univ.erase r).exists_min_image (fun j => |X j - X r|)
    ⟨i, Finset.mem_erase.2 ⟨h, Finset.mem_univ _⟩⟩
  exact ⟨m, (Finset.mem_erase.1 hm).1, fun j hj => hm' j (Finset.mem_erase.2 ⟨hj, Finset.mem_univ _⟩)⟩

theorem Geo.near_le (G : Geo c r s e X Y) {m : Fin k} (h : Near X r m) {j : Fin k} (hj : j ≠ r) :
    X m ≤ X j := by
  have := h.2 j hj
  rw [abs_of_pos (sub_pos.2 (G.lt h.1)), abs_of_pos (sub_pos.2 (G.lt hj))] at this
  linarith

theorem Geo.near_uniq (G : Geo c r s e X Y) {m m' : Fin k} (h : Near X r m) (h' : Near X r m') :
    m = m' := G.inj (le_antisymm (G.near_le h h'.1) (G.near_le h' h.1))

theorem Geo.near_s (G : Geo c r s e X Y) {m : Fin k} (h : Near X r m) : m ≠ s := by
  obtain ⟨q, h1, h2⟩ := G.ex
  intro hm
  have := G.near_le h h1
  rw [hm] at this
  linarith [(G.bt q h1 h2).2]

/-- An end on the line sees, of the robots on the line, only the nearest. -/
theorem Geo.seen_near (G : Geo c r s e X Y) (h0 : Y r = 0) {j : Fin k} (hj : j ≠ r) (hY : Y j = 0)
    (hs : SeesOpaque c r j) : Near X r j := by
  obtain ⟨m, hm⟩ := exists_near X hj
  by_cases hmj : m = j
  · rw [← hmj]; exact hm
  exfalso
  have h1 : X m < X j := lt_of_le_of_ne (G.near_le hm hj) fun h => hmj (G.inj h)
  have h2 := G.lt hm.1
  have h3 : 0 < X j - X r := by linarith
  refine hs m hm.1 hmj ?_
  set μ := (X m - X r) / (X j - X r) with hμ
  have hμ0 : 0 < μ := div_pos (by linarith) h3
  have hμ1 : μ < 1 := (div_lt_one h3).2 (by linarith)
  have e1 : c m - c r = μ • (c j - c r) := by
    rw [G.co, G.co, G.zero m hm.1 (G.near_s hm), h0, hY, sub_self, zero_smul, add_zero, add_zero,
      smul_smul, hμ, div_mul_cancel₀ _ h3.ne']
  refine ⟨1 - μ, μ, by linarith, hμ0, by ring, ?_⟩
  have : c m = c r + μ • (c j - c r) := by rw [← e1]; abel
  rw [this]; module

theorem Geo.sees_near (G : Geo c r s e X Y) (_h0 : Y r = 0) {m : Fin k} (hm : Near X r m) :
    SeesOpaque c r m := by
  intro l h1 h2 hl
  obtain ⟨β, hβ0, hβ1, hX, -⟩ := G.btw hl
  have a := G.near_le hm h1
  have b := G.lt hm.1
  have := mul_pos (sub_pos.2 hβ1) (sub_pos.2 b)
  linarith

/-- A row: an end sees one robot. -/
theorem Geo.others_one (G : Geo c r s e X Y) (h1 : Y r = 0) (h2 : Y s = 0) {l : Fin k → Fin 3}
    {m : Fin k} (hm : Near X r m) : others (c r) (view c l r) = {c m} := by
  ext y
  rw [mem_others G.cinj, Finset.mem_singleton]
  constructor
  · rintro ⟨j, hj, hs, rfl⟩
    have hY : Y j = 0 := by
      by_cases h : j = s
      · rw [h, h2]
      · exact G.zero j hj h
    rw [G.near_uniq (G.seen_near h1 hj hY hs) hm]
  · rintro rfl
    exact ⟨m, hm.1, G.sees_near h1 hm, rfl⟩

/-- The other end is off the line: an end sees two robots, at an acute angle. -/
theorem Geo.others_two (G : Geo c r s e X Y) (h1 : Y r = 0) (h2 : Y s ≠ 0) {l : Fin k → Fin 3} :
    (others (c r) (view c l r)).card = 2 ∧ Acute (c r) (others (c r) (view c l r)) := by
  obtain ⟨q, hq, -⟩ := G.ex
  obtain ⟨m, hm⟩ := exists_near X hq
  have hms := G.near_s hm
  have he : others (c r) (view c l r) = {c m, c s} := by
    ext y
    rw [mem_others G.cinj, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨j, hj, hs, rfl⟩
      by_cases h : j = s
      · right; rw [h]
      · left; rw [G.near_uniq (G.seen_near h1 hj (G.zero j hj h) hs) hm]
    · rintro (rfl | rfl)
      · exact ⟨m, hm.1, G.sees_near h1 hm, rfl⟩
      · exact ⟨s, G.hrs.symm, G.sees_rs h1 h2, rfl⟩
  have hne : c m ≠ c s := fun h => hms (G.cinj h)
  rw [he]
  refine ⟨Finset.card_pair hne, c m, by simp, c s, by simp, hne, ?_⟩
  rw [G.inner_co, G.zero m hm.1 hms, h1]
  have := mul_pos (sub_pos.2 (G.lt hm.1)) (sub_pos.2 G.rs)
  linarith

/-- A robot between the ends sees somebody on each side. -/
theorem Geo.sides (G : Geo c r s e X Y) {q : Fin k} (h1 : q ≠ r) (h2 : q ≠ s) :
    ∃ a b, a ≠ q ∧ b ≠ q ∧ SeesOpaque c q a ∧ SeesOpaque c q b ∧ X a < X q ∧ X q < X b := by
  obtain ⟨a1, a2⟩ := G.bt q h1 h2
  obtain ⟨a, b1, b2, μ, hμ, -, hμ'⟩ := first G.cinj (Ne.symm h1)
  obtain ⟨b, b3, b4, ν, hν, -, hν'⟩ := first G.cinj (Ne.symm h2)
  refine ⟨a, b, b1, b3, b2, b4, ?_, ?_⟩
  · have := (G.ray hμ').1
    linarith [mul_pos hμ (sub_pos.2 a1)]
  · have := (G.ray hν').1
    linarith [mul_pos hν (sub_pos.2 a2)]

theorem Geo.obtuse (G : Geo c r s e X Y) {q a b : Fin k} (h1 : q ≠ r) (h2 : q ≠ s) (ha : X a < X q)
    (hb : X q < X b) : inner ℝ (c a - c q) (c b - c q) ≤ 0 := by
  obtain ⟨a1, a2⟩ := G.bt q h1 h2
  rw [G.inner_co, G.zero q h1 h2, sub_zero, sub_zero]
  have hp := mul_pos (sub_pos.2 ha) (sub_pos.2 hb)
  have has : a ≠ s := by rintro rfl; linarith
  have hbr : b ≠ r := by rintro rfl; linarith
  by_cases har : a = r
  · by_cases hbs : b = s
    · subst har hbs
      have y1 := G.yr q h1
      have y2 := G.ys q h2
      rw [abs_of_pos (sub_pos.2 a1)] at y1
      rw [abs_of_neg (sub_neg.2 a2)] at y2
      have y3 : Y a * Y b ≤ |Y a| * |Y b| := by rw [← abs_mul]; exact le_abs_self _
      have y4 := mul_le_mul y1 y2 (abs_nonneg _) (by linarith)
      linarith
    · rw [G.zero b hbr hbs, mul_zero]; linarith
  · rw [G.zero a har has, zero_mul]; linarith

theorem Geo.card_ge (G : Geo c r s e X Y) {q : Fin k} (h1 : q ≠ r) (h2 : q ≠ s) {l : Fin k → Fin 3} :
    2 ≤ (others (c q) (view c l q)).card := by
  obtain ⟨a, b, b1, b2, b3, b4, b5, b6⟩ := G.sides h1 h2
  have hab : c a ≠ c b := fun h => by rw [G.cinj h] at b5; linarith
  rw [← Finset.card_pair hab]
  refine Finset.card_le_card fun y hy => ?_
  rw [Finset.mem_insert, Finset.mem_singleton] at hy
  rw [mem_others G.cinj]
  rcases hy with rfl | rfl
  · exact ⟨a, b1, b3, rfl⟩
  · exact ⟨b, b2, b4, rfl⟩

/-- **A robot between the ends that sees two robots sees them at no acute angle.** -/
theorem Geo.not_acute (G : Geo c r s e X Y) {q : Fin k} (h1 : q ≠ r) (h2 : q ≠ s)
    {l : Fin k → Fin 3} (hc : (others (c q) (view c l q)).card = 2) :
    ¬ Acute (c q) (others (c q) (view c l q)) := by
  obtain ⟨a, b, b1, b2, b3, b4, b5, b6⟩ := G.sides h1 h2
  have hab : c a ≠ c b := fun h => by rw [G.cinj h] at b5; linarith
  have he : others (c q) (view c l q) = {c a, c b} := by
    refine (Finset.eq_of_subset_of_card_le (fun y hy => ?_) (by rw [hc, Finset.card_pair hab])).symm
    rw [Finset.mem_insert, Finset.mem_singleton] at hy
    rw [mem_others G.cinj]
    rcases hy with rfl | rfl
    · exact ⟨a, b1, b3, rfl⟩
    · exact ⟨b, b2, b4, rfl⟩
  rw [he]
  have ho := G.obtuse h1 h2 b5 b6
  rintro ⟨x, hx, y, hy, hxy, hp⟩
  rw [Finset.mem_insert, Finset.mem_singleton] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · exact hxy rfl
  · linarith
  · rw [real_inner_comm] at hp; linarith
  · exact hxy rfl

/-- A corner between the ends is next to an end. -/
def EndRow (X : Fin k → ℝ) (r s i : Fin k) : Prop := Near X r i ∨ Near X s i

theorem Geo.between (G : Geo c r s e X Y) {a b q : Fin k} (ha : Y a = 0) (hb : Y b = 0)
    (hq : Y q = 0) (h1 : X a < X q) (h2 : X q < X b) :
    c q ∈ convexHull ℝ (c '' {j | j ≠ q}) := by
  have h3 : 0 < X b - X a := by linarith
  set μ := (X q - X a) / (X b - X a) with hμ
  have hμ0 : 0 < μ := div_pos (by linarith) h3
  have hμ1 : μ < 1 := (div_lt_one h3).2 (by linarith)
  have e1 : c q - c a = μ • (c b - c a) := by
    rw [G.co, G.co, ha, hb, hq, sub_self, zero_smul, add_zero, add_zero, smul_smul, hμ,
      div_mul_cancel₀ _ h3.ne']
  have haq : a ≠ q := by rintro rfl; exact lt_irrefl _ h1
  have hbq : b ≠ q := by rintro rfl; exact lt_irrefl _ h2
  refine segment_subset_convexHull (Set.mem_image_of_mem c (show a ∈ {j | j ≠ q} from haq))
    (Set.mem_image_of_mem c (show b ∈ {j | j ≠ q} from hbq)) ?_
  refine ⟨1 - μ, μ, by linarith, hμ0.le, by ring, ?_⟩
  have : c q = c a + μ • (c b - c a) := by rw [← e1]; abel
  rw [this]; module

theorem Geo.endRow (G : Geo c r s e X Y) {q : Fin k} (h1 : q ≠ r) (h2 : q ≠ s)
    (hx : c q ∉ convexHull ℝ (c '' {j | j ≠ q})) : EndRow X r s q := by
  obtain ⟨a, ha⟩ := exists_near X h1
  obtain ⟨b, hb⟩ := exists_near X h2
  have hb' : Near (fun i => -X i) s b := ⟨hb.1, fun j hj => by
    rw [← neg_sub', ← neg_sub', abs_neg, abs_neg]; exact hb.2 j hj⟩
  by_cases haq : a = q
  · left; rw [← haq]; exact ha
  by_cases hbq : b = q
  · right; rw [← hbq]; exact hb
  exfalso
  have has := G.near_s ha
  have hbr : b ≠ r := G.sym.near_s hb'
  have b1 : X a < X q := lt_of_le_of_ne (G.near_le ha h1) fun h => haq (G.inj h)
  have b2 : X q < X b := lt_of_le_of_ne (by linarith [G.sym.near_le hb' h2]) fun h => hbq (G.inj h).symm
  exact hx (G.between (G.zero a ha.1 has) (G.zero b hbr hb.1) (G.zero q h1 h2) b1 b2)

/-- A corner that sees both ends with a light on: an end on the line has no other robot between. -/
theorem Geo.off_of_sees (G : Geo c r s e X Y) {q : Fin k} (h1 : q ≠ r) (h2 : q ≠ s)
    (hx : c q ∉ convexHull ℝ (c '' {j | j ≠ q})) (hs : SeesOpaque c q s) : Y s ≠ 0 ∨ One r s := by
  by_contra hno
  push Not at hno
  obtain ⟨h0, h3⟩ := hno
  unfold One at h3
  push Not at h3
  obtain ⟨u, hu1, hu2, huq⟩ : ∃ u, u ≠ r ∧ u ≠ s ∧ u ≠ q := by
    obtain ⟨a, b, b1, b2, b3, b4, b5⟩ := h3
    by_cases h : a = q
    · exact ⟨b, b3, b4, fun h' => b5 (h.trans h'.symm)⟩
    · exact ⟨a, b1, b2, h⟩
  rcases lt_or_gt_of_ne (fun h => huq (G.inj h) : X u ≠ X q) with h4 | h4
  · exact hx (G.between (G.zero u hu1 hu2) h0 (G.zero q h1 h2) h4 (G.bt q h1 h2).2)
  · -- `u` hides `s`
    have h5 := (G.bt u hu1 hu2).2
    have h6 : 0 < X s - X q := by linarith
    refine hs u huq hu2 ?_
    set μ := (X u - X q) / (X s - X q) with hμ
    have hμ0 : 0 < μ := div_pos (by linarith) h6
    have hμ1 : μ < 1 := (div_lt_one h6).2 (by linarith)
    have e1 : c u - c q = μ • (c s - c q) := by
      rw [G.co, G.co, G.zero u hu1 hu2, h0, G.zero q h1 h2, sub_self, zero_smul, add_zero, add_zero,
        smul_smul, hμ, div_mul_cancel₀ _ h6.ne']
    refine ⟨1 - μ, μ, by linarith, hμ0, by ring, ?_⟩
    have : c u = c q + μ • (c s - c q) := by rw [← e1]; abel
    rw [this]; module

/-! ## The two ends at their targets -/

theorem strict_ext {q : Fin k} {w : P} (h : ∀ j, j ≠ q → 0 < inner ℝ (c j - c q) w) :
    c q ∉ convexHull ℝ (c '' {j | j ≠ q}) := by
  intro hx
  have hsub : c '' {j | j ≠ q} ⊆ {y | inner ℝ (c q) w < inner ℝ y w} := by
    rintro _ ⟨j, hj, rfl⟩
    have := h j hj
    rw [inner_sub_left] at this
    show inner ℝ (c q) w < inner ℝ (c j) w
    linarith
  have hcv : Convex ℝ {y : P | inner ℝ (c q) w < inner ℝ y w} := by
    intro y hy z hz a b ha hb hab
    simp only [Set.mem_ofPred_eq] at hy hz ⊢
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
    obtain rfl : b = 1 - a := by linarith
    rcases eq_or_lt_of_le ha with h1 | h1
    · rw [← h1]; linarith
    · have := mul_pos h1 (sub_pos.2 hy); have := mul_nonneg hb (sub_pos.2 hz).le; linarith
  have hm : inner ℝ (c q) w < inner ℝ (c q) w := convexHull_min hsub hcv hx
  exact lt_irrefl _ hm

/-- The end `r` is at its target: it is off the line by its distance to the nearest robot. -/
def AtT (X Y : Fin k → ℝ) (r : Fin k) : Prop := ∃ m, Near X r m ∧ |Y r| = |X m - X r|

/-- The two ends at their targets: sums `X + ε Y`, with `ε` the side of `r`. -/
theorem Geo.arrived (G : Geo c r s e X Y) {m : Fin k} (hm : Near X r m)
    (hr : |Y r| = |X m - X r|) : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ Y r = ε * (X m - X r) ∧
      (∀ j, 0 ≤ (X j - X m) + ε * (Y j - Y m)) ∧
      (∀ j, j ≠ r → j ≠ m → j ≠ s → 0 < (X j - X m) + ε * (Y j - Y m)) ∧
      (¬ One r s ∨ 0 < Y r * Y s → 0 < (X s - X m) + ε * Y s) := by
  have hms := G.near_s hm
  have hYm := G.zero m hm.1 hms
  have hp := G.lt hm.1
  rw [abs_of_pos (sub_pos.2 hp)] at hr
  have hs := G.ys m hms
  have hsm := G.ltS hms
  rw [abs_of_neg (sub_neg.2 hsm)] at hs
  have hs' := abs_le.1 hs
  obtain ⟨ε, hε, hY⟩ : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ Y r = ε * (X m - X r) := by
    rcases abs_choice (Y r) with h | h
    · exact ⟨1, Or.inl rfl, by linarith⟩
    · exact ⟨-1, Or.inr rfl, by linarith⟩
  refine ⟨ε, hε, hY, fun j => ?_, fun j h1 h2 h3 => ?_, fun h => ?_⟩
  · rw [hYm, sub_zero]
    by_cases h1 : j = r
    · rw [h1, hY]; rcases hε with rfl | rfl <;> linarith
    by_cases h2 : j = s
    · rw [h2]; rcases hε with rfl | rfl <;> linarith
    · rw [G.zero j h1 h2]; linarith [G.near_le hm h1]
  · rw [hYm, G.zero j h1 h3]
    have := lt_of_le_of_ne (G.near_le hm h1) fun h => h2 (G.inj h).symm
    linarith
  · rcases h with h | h
    · -- another robot is nearer to `s`
      unfold One at h
      push Not at h
      obtain ⟨u, hu1, hu2, hum⟩ : ∃ u, u ≠ r ∧ u ≠ s ∧ u ≠ m := by
        obtain ⟨a, b, b1, b2, b3, b4, b5⟩ := h
        by_cases h : a = m
        · exact ⟨b, b3, b4, fun h' => b5 (h.trans h'.symm)⟩
        · exact ⟨a, b1, b2, h⟩
      have h1 := lt_of_le_of_ne (G.near_le hm hu1) fun h => hum (G.inj h).symm
      have h2 := G.ys u hu2
      have h3 := (G.bt u hu1 hu2).2
      rw [abs_of_neg (sub_neg.2 h3)] at h2
      have h2' := abs_le.1 h2
      rcases hε with rfl | rfl <;> linarith
    · rw [hY] at h
      have hq : 0 < X m - X r := by linarith
      have h4 : 0 < ε * Y s := by
        have e1 : ε * (X m - X r) * Y s = (X m - X r) * (ε * Y s) := by ring
        rw [e1] at h
        exact (mul_pos_iff_of_pos_left hq).1 h
      linarith

/-- **The robot next to `r` is on the boundary** when `r` has arrived. -/
theorem Geo.supp_near (G : Geo c r s e X Y) {m : Fin k} (hm : Near X r m)
    (hr : |Y r| = |X m - X r|) : Supp c m := by
  obtain ⟨ε, -, -, h1, -⟩ := G.arrived hm hr
  refine ⟨(-1 : ℝ) • e + (-ε) • perp e, dir_ne G.e1 (Or.inl (by norm_num)), fun j => ?_⟩
  rw [G.inner_dir]; linarith [h1 j]

/-- **The robot next to `r` is a corner**, unless the three robots of a team of three are on a line. -/
theorem Geo.ext_near (G : Geo c r s e X Y) {m : Fin k} (hm : Near X r m)
    (hr : |Y r| = |X m - X r|) (h : ¬ One r s ∨ 0 < Y r * Y s) :
    c m ∉ convexHull ℝ (c '' {j | j ≠ m}) := by
  obtain ⟨ε, hε, hY, h1, h2, h3⟩ := G.arrived hm hr
  have h3 := h3 h
  have hms := G.near_s hm
  have hYm := G.zero m hm.1 hms
  have hp := G.lt hm.1
  obtain ⟨η, hη, hη'⟩ : ∃ η : ℝ, 0 < η ∧ 0 < (X s - X m) + ε * Y s + η * (ε * Y s) := by
    by_cases h4 : 0 ≤ ε * Y s
    · exact ⟨1, one_pos, by linarith⟩
    · have h4 := not_le.1 h4
      set A := (X s - X m) + ε * Y s with hA
      refine ⟨A / (2 * -(ε * Y s)), div_pos h3 (by linarith), ?_⟩
      have hz : ∀ z : ℝ, z ≠ 0 → A / (2 * -z) * z = -A / 2 := by
        intro z hz; field_simp
      have := hz _ h4.ne
      rw [this]; linarith
  refine strict_ext (w := (1 : ℝ) • e + (ε * (1 + η)) • perp e) fun j hj => ?_
  rw [G.inner_dir, hYm]
  by_cases h4 : j = r
  · rw [h4, hY]
    have h5 : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
    have e1 : (X r - X m) * 1 + (ε * (X m - X r) - 0) * (ε * (1 + η)) =
        (ε * ε - 1) * ((X m - X r) * (1 + η)) + η * (X m - X r) := by ring
    rw [e1, h5]
    have := mul_pos hη (sub_pos.2 hp)
    linarith
  by_cases h5 : j = s
  · rw [h5]; linarith
  · have := h2 j h4 hj h5
    rw [G.zero j h4 h5, hYm] at this
    rw [G.zero j h4 h5]; linarith

end MobilityMatters.Survey.MutualVisibility.LightsAsyncTime.DiLuna2017Mutual.LineStart

namespace MobilityMatters.Survey.MutualVisibility.LightsAsyncTime.DiLuna2017Mutual.LineStart

open MobilityMatters MobilityMatters.Plane
open MobilityMatters.Survey.MutualVisibility.LightsAsyncTime.DiLuna2017Mutual.Program
open MobilityMatters.Survey.MutualVisibility.LightsAsyncTime.DiLuna2017Mutual.Run
open MobilityMatters.Survey.MutualVisibility.LightsAsyncTime.DiLuna2017Mutual.View
open MobilityMatters.Survey.MutualVisibility.LightsAsyncTime.DiLuna2017Mutual.VertexRun

variable {k : ℕ}

/-! ## The invariant of the line phase -/

/-- The start on a line, with ends `r` and `s`. -/
structure Lin (start : Config k) (r s : Fin k) (e : P) (X : Fin k → ℝ) : Prop where
  e1 : e 0 * e 0 + e 1 * e 1 = 1
  co : ∀ i j, start j - start i = (X j - X i) • e
  rs : X r < X s
  bt : ∀ i, i ≠ r → i ≠ s → X r < X i ∧ X i < X s
  inj : Function.Injective X
  ex : ∃ i, i ≠ r ∧ i ≠ s

/-- `y` is a target of the first move of the end `i`. -/
def Tgt (start : Config k) (e : P) (X : Fin k → ℝ) (i : Fin k) (y : P) : Prop :=
  ∃ m w, Near X i m ∧ |w| = |X m - X i| ∧ y = start i + w • perp e

/-- The states of an end that starts at `x`: 0 waits, 1 has decided to go to `y`, 2 is on its way,
3 has arrived, 4 halts at `y`; 5 has decided to turn `Ext` at `x`, 6 shows `Ext` at `x`. -/
def EndSt (x y : P) (a : Fin 7) (p : P) (l : Fin 3) (φ : Ph) : Prop :=
  (a = 0 ∧ p = x ∧ l = cO ∧ φ = .idle) ∨
  (a = 1 ∧ p = x ∧ l = cO ∧ φ = .decided (cA, y) false) ∨
  (a = 2 ∧ p ∈ segment ℝ x y ∧ l = cA ∧ φ = .moving y) ∨
  (a = 3 ∧ p = y ∧ l = cA ∧ (φ = .idle ∨ φ = .decided (cA, y) false ∨ φ = .moving y)) ∨
  (a = 4 ∧ p = y ∧ ((l = cA ∧ φ = .decided (cE, y) true) ∨ (l = cE ∧ φ = .done))) ∨
  (a = 5 ∧ p = x ∧ l = cO ∧ φ = .decided (cE, x) false) ∨
  (a = 6 ∧ p = x ∧ l = cE ∧ (φ = .idle ∨ φ = .decided (cE, x) false ∨ φ = .moving x))

/-- The end has left, or is under way with light `Adj`. -/
def Lf (a : Fin 7) : Prop := a = 2 ∨ a = 3 ∨ a = 4
/-- The end stays. -/
def Sy (a : Fin 7) : Prop := a = 5 ∨ a = 6

/-- The robot shows `Ext` or is about to. -/
def Tok (g : GS k) (i : Fin k) : Prop :=
  g.lt i = cE ∨ ∃ o f, g.ph i = .decided o f ∧ o.1 = cE

/-- The end `i` is visible to the robots between the ends. -/
def Mv (start : Config k) (r s : Fin k) (g : GS k) (i : Fin k) : Prop :=
  g.pos i ≠ start i ∨ One r s

/-- What the halt of the end `r` says of the end `s`. -/
def C2 (start : Config k) (r s : Fin k) (g : GS k) (st : Fin k → Fin 7) (s' : Fin k) : Prop :=
  Sy (st s') ∨ (Lf (st s') ∧ Mv start r s g s' ∧
    (One r s ∨ ∃ i, i ≠ r ∧ i ≠ s ∧ g.lt i = cE))

/-- **The invariant of the line phase.** -/
structure L (start : Config k) (r s : Fin k) (e : P) (X : Fin k → ℝ) (g : GS k)
    (st : Fin k → Fin 7) (y : Config k) : Prop where
  inn : ∀ i, i ≠ r → i ≠ s → Rest (start i) False (g.pos i) (g.lt i) (g.ph i)
  tok : ∀ i, i ≠ r → i ≠ s → Tok g i → Lf (st r) ∧ Lf (st s) ∧ Mv start r s g r ∧
    Mv start r s g s ∧ EndRow X r s i
  er : EndSt (start r) (y r) (st r) (g.pos r) (g.lt r) (g.ph r)
  es : EndSt (start s) (y s) (st s) (g.pos s) (g.lt s) (g.ph s)
  tr : st r = 1 ∨ Lf (st r) → Tgt start e X r (y r)
  ts : st s = 1 ∨ Lf (st s) → Tgt start e X s (y s)
  c1r : Sy (st r) → Lf (st s) ∧ g.pos s ≠ start s
  c1s : Sy (st s) → Lf (st r) ∧ g.pos r ≠ start r
  c2r : st r = 4 → C2 start r s g st s
  c2s : st s = 4 → C2 start r s g st r

/-- The end of the line phase: each end has halted or stays. -/
def End (r s : Fin k) (g : GS k) (st : Fin k → Fin 7) : Prop :=
  (g.ph r = .done ∨ Sy (st r)) ∧ (g.ph s = .done ∨ Sy (st s))

variable {start y : Config k} {r s : Fin k} {e : P} {X : Fin k → ℝ} {g g' : GS k}
  {st : Fin k → Fin 7}

theorem Lin.sym (hL : Lin start r s e X) : Lin start s r (-e) (fun i => -X i) where
  e1 := by simp only [PiLp.neg_apply]; linarith [hL.e1]
  co i j := by rw [hL.co i j]; module
  rs := by linarith [hL.rs]
  bt i h1 h2 := by obtain ⟨a, b⟩ := hL.bt i h2 h1; constructor <;> linarith
  inj i j h := hL.inj (neg_injective h)
  ex := hL.ex.imp fun _ h => ⟨h.2, h.1⟩

theorem near_neg {i m : Fin k} (h : Near X i m) : Near (fun i => -X i) i m :=
  ⟨h.1, fun j hj => by rw [← neg_sub', ← neg_sub', abs_neg, abs_neg]; exact h.2 j hj⟩

theorem Tgt.sym {i : Fin k} {y : P} (h : Tgt start e X i y) :
    Tgt start (-e) (fun i => -X i) i y := by
  obtain ⟨m, w, h1, h2, h3⟩ := h
  refine ⟨m, -w, near_neg h1, by rw [← neg_sub', abs_neg, abs_neg]; exact h2, ?_⟩
  rw [h3, perp_neg]; module

theorem Mv.sym {i : Fin k} (h : Mv start r s g i) : Mv start s r g i := h.imp id One.sym

theorem C2.sym {i : Fin k} (h : C2 start r s g st i) : C2 start s r g st i :=
  h.imp id fun ⟨a, b, c⟩ => ⟨a, b.sym, c.imp One.sym fun ⟨i, h1, h2, h3⟩ => ⟨i, h2, h1, h3⟩⟩

theorem L.sym (h : L start r s e X g st y) : L start s r (-e) (fun i => -X i) g st y where
  inn i h1 h2 := h.inn i h2 h1
  tok i h1 h2 h3 := by
    obtain ⟨a, b, c, d, f⟩ := h.tok i h2 h1 h3
    exact ⟨b, a, d.sym, c.sym, f.symm.imp near_neg near_neg⟩
  er := h.es
  es := h.er
  tr h1 := (h.ts h1).sym
  ts h1 := (h.tr h1).sym
  c1r := h.c1s
  c1s := h.c1r
  c2r h1 := (h.c2s h1).sym
  c2s h1 := (h.c2r h1).sym

theorem lin_back (h : L start s r (-e) (fun i => -X i) g st y) : L start r s e X g st y := by
  have := h.sym
  simpa only [neg_neg] using this

/-! ### The coordinates in the line phase -/

theorem EndSt.form {x y n : P} {w : ℝ} {a : Fin 7} {p : P} {l : Fin 3} {φ : Ph}
    (h : EndSt x y a p l φ) (hy : a = 1 ∨ Lf a → y = x + w • n) :
    ∃ v : ℝ, p = x + v • n ∧ |v| ≤ |w| ∧ (a = 3 ∨ a = 4 → v = w) ∧ (¬ Lf a → v = 0) := by
  rcases h with ⟨h, hp, -⟩ | ⟨h, hp, -⟩ | ⟨h, hp, -⟩ | ⟨h, hp, -⟩ | ⟨h, hp, -⟩ | ⟨h, hp, -⟩ | ⟨h, hp, -⟩
  · exact ⟨0, by rw [hp]; simp, by simp, by rw [h]; exact fun h => absurd h (by decide), fun _ => rfl⟩
  · exact ⟨0, by rw [hp]; simp, by simp, by rw [h]; exact fun h => absurd h (by decide), fun _ => rfl⟩
  · have hL : Lf a := Or.inl h
    rw [hy (Or.inr hL), segment_eq_image'] at hp
    obtain ⟨θ, ⟨h1, h2⟩, h3⟩ := hp
    have h3 : x + θ • (x + w • n - x) = p := h3
    refine ⟨θ * w, by rw [← h3]; module, ?_, by rw [h]; exact fun h => absurd h (by decide), fun h => absurd hL h⟩
    rw [abs_mul, abs_of_nonneg h1]
    exact mul_le_of_le_one_left (abs_nonneg _) h2
  · have hL : Lf a := Or.inr (Or.inl h)
    exact ⟨w, by rw [hp, hy (Or.inr hL)], le_rfl, fun _ => rfl, fun h => absurd hL h⟩
  · have hL : Lf a := Or.inr (Or.inr h)
    exact ⟨w, by rw [hp, hy (Or.inr hL)], le_rfl, fun _ => rfl, fun h => absurd hL h⟩
  · exact ⟨0, by rw [hp]; simp, by simp, by rw [h]; exact fun h => absurd h (by decide), fun _ => rfl⟩
  · exact ⟨0, by rw [hp]; simp, by simp, by rw [h]; exact fun h => absurd h (by decide), fun _ => rfl⟩

theorem perp_ne {e : P} (h : e 0 * e 0 + e 1 * e 1 = 1) : perp e ≠ 0 := by
  rw [ne_zero_iff]; simp only [perp0, perp1]; linarith

theorem Lin.form (hL : Lin start r s e X) {i j : Fin k} (_hij : j ≠ i) {y : P} {a : Fin 7} {p : P}
    {l : Fin 3} {φ : Ph} (h : EndSt (start i) y a p l φ) (ht : a = 1 ∨ Lf a → Tgt start e X i y) :
    ∃ v : ℝ, p = start i + v • perp e ∧ (∀ j, j ≠ i → |v| ≤ |X j - X i|) ∧
      (a = 3 ∨ a = 4 → ∃ m, Near X i m ∧ |v| = |X m - X i|) ∧ (v = 0 ↔ p = start i) := by
  have hv : ∀ v : ℝ, p = start i + v • perp e → (v = 0 ↔ p = start i) := by
    intro v hv
    constructor
    · rintro rfl; rw [hv]; simp
    · intro h0
      rw [h0] at hv
      exact (smul_eq_zero.1 (left_eq_add.1 hv)).resolve_right (perp_ne hL.e1)
  by_cases h1 : a = 1 ∨ Lf a
  · obtain ⟨m, w, h2, h3, h4⟩ := ht h1
    obtain ⟨v, h5, h6, h7, -⟩ := h.form fun _ => h4
    exact ⟨v, h5, fun j hj => h6.trans (h3.le.trans (h2.2 j hj)),
      fun h8 => ⟨m, h2, by rw [h7 h8, h3]⟩, hv v h5⟩
  · obtain ⟨v, h5, h6, h7, -⟩ := h.form (n := perp e) (w := 0) fun h2 => absurd h2 h1
    have h0 : v = 0 := by
      rw [abs_zero] at h6; exact abs_eq_zero.1 (le_antisymm h6 (abs_nonneg _))
    refine ⟨v, h5, fun j _ => by rw [h0, abs_zero]; exact abs_nonneg _, fun h8 => ?_, hv v h5⟩
    exact absurd (Or.inr (h8.elim (fun h => Or.inr (Or.inl h)) fun h => Or.inr (Or.inr h))) h1

theorem L.geo (h : L start r s e X g st y) (hL : Lin start r s e X) :
    ∃ Y : Fin k → ℝ, Geo g.pos r s e X Y ∧ (Y r = 0 ↔ g.pos r = start r) ∧
      (Y s = 0 ↔ g.pos s = start s) ∧ (st r = 3 ∨ st r = 4 → AtT X Y r) ∧
        (st s = 3 ∨ st s = 4 → AtT X Y s) := by
  classical
  have hrs : r ≠ s := fun h => by have := hL.rs; rw [h] at this; exact lt_irrefl _ this
  obtain ⟨u, u1, u2, u3, u4⟩ := hL.form hrs.symm h.er h.tr
  obtain ⟨v, v1, v2, v3, v4⟩ := hL.form hrs h.es h.ts
  let Y : Fin k → ℝ := fun i => if i = r then u else if i = s then v else 0
  have hYr : Y r = u := ite_eq_left rfl
  have hYs : Y s = v := (ite_eq_right hrs.symm).trans (ite_eq_left rfl)
  have hY0 : ∀ i, i ≠ r → i ≠ s → Y i = 0 := fun i h1 h2 =>
    (ite_eq_right h1).trans (ite_eq_right h2)
  have hp : ∀ i, g.pos i = start i + Y i • perp e := by
    intro i
    by_cases h1 : i = r
    · rw [h1, hYr]; exact u1
    by_cases h2 : i = s
    · rw [h2, hYs]; exact v1
    · rw [hY0 i h1 h2, (h.inn i h1 h2).1]; simp
  refine ⟨Y, ⟨hL.e1, fun i j => ?_, hL.rs, hL.bt, hL.inj, hY0, fun i hi => by rw [hYr]; exact u2 i hi,
    fun i hi => by rw [hYs]; exact v2 i hi, hL.ex⟩, by rw [hYr]; exact u4, by rw [hYs]; exact v4, ?_, ?_⟩
  · rw [hp i, hp j]
    have : start j + Y j • perp e - (start i + Y i • perp e) =
        (start j - start i) + (Y j - Y i) • perp e := by module
    rw [this, hL.co]
  · intro h1; obtain ⟨m, h2, h3⟩ := u3 h1; exact ⟨m, h2, by rw [hYr]; exact h3⟩
  · intro h1; obtain ⟨m, h2, h3⟩ := v3 h1; exact ⟨m, h2, by rw [hYs]; exact h3⟩

/-- An end that is off its start has left. -/
theorem EndSt.lf {x y : P} {a : Fin 7} {p : P} {l : Fin 3} {φ : Ph} (h : EndSt x y a p l φ)
    (hp : p ≠ x) : Lf a := by
  rcases h with ⟨h, h', -⟩ | ⟨h, h', -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, h', -⟩ | ⟨h, h', -⟩
  · exact absurd h' hp
  · exact absurd h' hp
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)
  · exact absurd h' hp
  · exact absurd h' hp

theorem EndSt.lit {x y : P} {a : Fin 7} {p : P} {l : Fin 3} {φ : Ph} (h : EndSt x y a p l φ)
    (ha : Lf a) (hd : φ ≠ .done) : l = cA := by
  rcases h with ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, -, h, -⟩ | ⟨-, -, h, -⟩ | ⟨-, -, ⟨h, -⟩ | ⟨-, h⟩⟩ | ⟨h, -⟩ | ⟨h, -⟩
  · subst h; exact absurd ha (by unfold Lf; decide)
  · subst h; exact absurd ha (by unfold Lf; decide)
  · exact h
  · exact h
  · exact h
  · exact absurd h hd
  · subst h; exact absurd ha (by unfold Lf; decide)
  · subst h; exact absurd ha (by unfold Lf; decide)

theorem EndSt.lit' {x y : P} {a : Fin 7} {p : P} {l : Fin 3} {φ : Ph} (h : EndSt x y a p l φ)
    (hl : l = cA) : Lf a := by
  rcases h with ⟨-, -, h, -⟩ | ⟨-, -, h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, -, h, -⟩ | ⟨-, -, h, -⟩
  · rw [hl] at h; exact absurd h (by decide)
  · rw [hl] at h; exact absurd h (by decide)
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)
  · rw [hl] at h; exact absurd h (by decide)
  · rw [hl] at h; exact absurd h (by decide)

theorem EndSt.ext {x y : P} {a : Fin 7} {p : P} {l : Fin 3} {φ : Ph} (h : EndSt x y a p l φ)
    (hl : l = cE) : (a = 4 ∧ φ = .done) ∨ (a = 6 ∧ p = x) := by
  rcases h with ⟨-, -, h, -⟩ | ⟨-, -, h, -⟩ | ⟨-, -, h, -⟩ | ⟨-, -, h, -⟩ |
    ⟨h1, -, ⟨h, -⟩ | ⟨-, h⟩⟩ | ⟨-, -, h, -⟩ | ⟨h, h', -⟩
  · rw [hl] at h; exact absurd h (by decide)
  · rw [hl] at h; exact absurd h (by decide)
  · rw [hl] at h; exact absurd h (by decide)
  · rw [hl] at h; exact absurd h (by decide)
  · rw [hl] at h; exact absurd h (by decide)
  · exact Or.inl ⟨h1, h⟩
  · rw [hl] at h; exact absurd h (by decide)
  · exact Or.inr ⟨h, h'⟩

theorem EndSt.done {x y : P} {a : Fin 7} {p : P} {l : Fin 3} {φ : Ph} (h : EndSt x y a p l φ)
    (hd : φ = .done) : a = 4 ∧ l = cE := by
  subst hd
  rcases h with ⟨-, -, -, h⟩ | ⟨-, -, -, h⟩ | ⟨-, -, -, h⟩ | ⟨-, -, -, h | h | h⟩ |
    ⟨h, -, ⟨-, h'⟩ | ⟨h', -⟩⟩ | ⟨-, -, -, h⟩ | ⟨-, -, -, h | h | h⟩
  all_goals first | exact ⟨h, h'⟩ | cases h' | cases h

theorem Tgt.ne (hL : Lin start r s e X) {i : Fin k} {z : P} (h : Tgt start e X i z) :
    z ≠ start i := by
  obtain ⟨m, w, h1, h2, h3⟩ := h
  rw [h3]
  intro h
  have h4 := (smul_eq_zero.1 (add_eq_left.1 h)).resolve_right (perp_ne hL.e1)
  rw [h4, abs_zero] at h2
  exact h1.1 (hL.inj (by linarith [abs_eq_zero.1 h2.symm]))

/-- **A robot between the ends sees a robot with light `Adj`**, once somebody is off the line and
until both ends are settled. -/
theorem L.seesA (h : L start r s e X g st y) {Y : Fin k → ℝ} (G : Geo g.pos r s e X Y)
    (h1 : Y r = 0 ↔ g.pos r = start r) (h2 : Y s = 0 ↔ g.pos s = start s)
    (hE : ¬ End r s g st) (hr : Y r ≠ 0) {q : Fin k} (q1 : q ≠ r) (q2 : q ≠ s) :
    ∃ j, j ≠ q ∧ SeesOpaque g.pos q j ∧ g.lt j = cA := by
  have hlr := h.er.lf fun h => hr (h1.2 h)
  by_cases hd : g.ph r = .done
  · rcases h.c2r (h.er.done hd).1 with h3 | ⟨h3, h4, -⟩
    · exact absurd ⟨Or.inl hd, Or.inr h3⟩ hE
    · exact ⟨s, q2.symm, G.sees_s q1 q2 (h4.imp (fun h h' => h (h2.1 h')) id),
        h.es.lit h3 fun h5 => hE ⟨Or.inl hd, Or.inl h5⟩⟩
  · exact ⟨r, q1.symm, G.sees_r q1 q2 (Or.inl hr), h.er.lit hlr hd⟩

end MobilityMatters.Survey.MutualVisibility.LightsAsyncTime.DiLuna2017Mutual.LineStart

namespace MobilityMatters.Survey.MutualVisibility.LightsAsyncTime.DiLuna2017Mutual.LineStart

open MobilityMatters MobilityMatters.Plane
open MobilityMatters.Survey.MutualVisibility.LightsAsyncTime.DiLuna2017Mutual.Program
open MobilityMatters.Survey.MutualVisibility.LightsAsyncTime.DiLuna2017Mutual.Run
open MobilityMatters.Survey.MutualVisibility.LightsAsyncTime.DiLuna2017Mutual.View
open MobilityMatters.Survey.MutualVisibility.LightsAsyncTime.DiLuna2017Mutual.VertexRun

variable {k : ℕ} {start y : Config k} {r s : Fin k} {e : P} {X : Fin k → ℝ} {g g' : GS k}
  {st : Fin k → Fin 7}

/-! ### Events of the line phase -/

/-- What an event gives: the invariant, no step back of an end, and `Ext` is kept. -/
def Nxt (start : Config k) (r s : Fin k) (e : P) (X : Fin k → ℝ) (g g' : GS k)
    (st : Fin k → Fin 7) : Prop :=
  ∃ st' y', L start r s e X g' st' y' ∧ (st r).val ≤ (st' r).val ∧ (st s).val ≤ (st' s).val ∧
    ∀ i, i ≠ r → i ≠ s → g.lt i = cE → g'.lt i = cE

theorem nxt_back (h : Nxt start s r (-e) (fun i => -X i) g g' st) : Nxt start r s e X g g' st := by
  obtain ⟨st', y', h1, h2, h3, h4⟩ := h
  exact ⟨st', y', lin_back h1, h3, h2, fun i a b => h4 i b a⟩

theorem turn_tgt {c : Config k} {Y : Fin k → ℝ} (G : Geo c r s e X Y) (h1 : Y r = 0) {m : Fin k}
    (hm : Near X r m) {z : P} (ht : Turn (c r) (c m) z) (hs : c r = start r) : Tgt start e X r z := by
  obtain ⟨t1, t2⟩ := ht
  have he : ‖e‖ = 1 := by
    have := G.e1
    rw [← inn, real_inner_self_eq_norm_sq] at this
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg e) two_ne_zero).1 this
  have hD : X m - X r ≠ 0 := (sub_pos.2 (G.lt hm.1)).ne'
  have hc := G.co r m
  rw [h1, G.zero m hm.1 (G.near_s hm), sub_self, zero_smul, add_zero] at hc
  rw [hc, real_inner_smul_right] at t1
  have t3 := (mul_eq_zero.1 t1).resolve_left hD
  have hd := DepletionProgress.decomp (v := z - c r) he
  rw [t3, zero_smul, zero_add] at hd
  set w := inner ℝ (z - c r) (perp e) with hw
  refine ⟨m, w, hm, ?_, by rw [← hs, ← hd]; abel⟩
  have hp : ‖perp e‖ = 1 := by
    have : inner ℝ (perp e) (perp e) = (1 : ℝ) := by
      rw [inn, perp0, perp1]; linarith [G.e1]
    rw [real_inner_self_eq_norm_sq] at this
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 this
  rw [dist_eq_norm, dist_eq_norm, hd, hc, norm_smul, norm_smul, hp, he, mul_one, mul_one] at t2
  exact t2

/-- Only one end changes. -/
theorem L.updr (h : L start r s e X g st y) (hrs : r ≠ s) {a : Fin 7} {z : P}
    (hp : ∀ j, j ≠ r → g'.pos j = g.pos j) (hl : ∀ j, j ≠ r → g'.lt j = g.lt j)
    (hf : ∀ j, j ≠ r → g'.ph j = g.ph j)
    (hr : EndSt (start r) z a (g'.pos r) (g'.lt r) (g'.ph r))
    (ht : a = 1 ∨ Lf a → Tgt start e X r z)
    (hL : Lf (st r) → Lf a) (hS : Sy (st r) → Sy a) (hv : (st r).val ≤ a.val)
    (hm : g.pos r ≠ start r → g'.pos r ≠ start r)
    (hc1 : Sy a → Lf (st s) ∧ g.pos s ≠ start s) (hc2 : a = 4 → C2 start r s g st s) :
    Nxt start r s e X g g' st := by
  have es : ∀ j, j ≠ r → Function.update st r a j = st j := fun j hj => Function.update_of_ne hj _ _
  have es' : Function.update st r a r = a := Function.update_self ..
  have ey' : Function.update y r z r = z := Function.update_self ..
  have ey : Function.update y r z s = y s := Function.update_of_ne hrs.symm _ _
  have mr : Mv start r s g r → Mv start r s g' r := fun h => h.imp hm id
  have ms : Mv start r s g s → Mv start r s g' s := fun h => h.imp (by rw [hp s hrs.symm]; exact id) id
  have hex : (∃ i, i ≠ r ∧ i ≠ s ∧ g.lt i = cE) → ∃ i, i ≠ r ∧ i ≠ s ∧ g'.lt i = cE :=
    fun ⟨i, h1, h2, h3⟩ => ⟨i, h1, h2, by rw [hl i h1]; exact h3⟩
  refine ⟨Function.update st r a, Function.update y r z, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    by rw [es']; exact hv, by rw [es s hrs.symm], fun i h1 _ h3 => by rw [hl i h1]; exact h3⟩
  · intro i h1 h2; rw [hp i h1, hl i h1, hf i h1]; exact h.inn i h1 h2
  · intro i h1 h2 h3
    unfold Tok at h3
    rw [hl i h1, hf i h1] at h3
    obtain ⟨a1, a2, a3, a4, a5⟩ := h.tok i h1 h2 h3
    rw [es', es s hrs.symm]
    exact ⟨hL a1, a2, mr a3, ms a4, a5⟩
  · rw [es', ey']; exact hr
  · rw [es s hrs.symm, ey, hp s hrs.symm, hl s hrs.symm, hf s hrs.symm]; exact h.es
  · rw [es', ey']; exact ht
  · rw [es s hrs.symm, ey]; exact h.ts
  · rw [es', es s hrs.symm, hp s hrs.symm]; exact hc1
  · rw [es', es s hrs.symm]; exact fun h1 => ⟨hL (h.c1s h1).1, hm (h.c1s h1).2⟩
  · rw [es']; intro h1
    unfold C2; rw [es s hrs.symm]
    exact (hc2 h1).imp id fun ⟨a1, a2, a3⟩ => ⟨a1, ms a2, a3.imp id hex⟩
  · rw [es s hrs.symm]; intro h1
    unfold C2; rw [es']
    exact (h.c2s h1).imp hS fun ⟨a1, a2, a3⟩ => ⟨hL a1, mr a2, a3.imp id hex⟩

/-- Only one robot between the ends changes, and not its place. -/
theorem L.updi (h : L start r s e X g st y) {i : Fin k} (h1 : i ≠ r) (h2 : i ≠ s)
    (hp : g'.pos = g.pos) (hl : ∀ j, j ≠ i → g'.lt j = g.lt j)
    (hf : ∀ j, j ≠ i → g'.ph j = g.ph j)
    (hr : Rest (start i) False (g.pos i) (g'.lt i) (g'.ph i)) (hlE : g.lt i = cE → g'.lt i = cE)
    (ht : Tok g' i → Tok g i ∨ (Lf (st r) ∧ Lf (st s) ∧ Mv start r s g r ∧
      Mv start r s g s ∧ EndRow X r s i)) : Nxt start r s e X g g' st := by
  have hlE' : ∀ j, g.lt j = cE → g'.lt j = cE := by
    intro j hj
    by_cases hji : j = i
    · subst hji; exact hlE hj
    · rw [hl j hji]; exact hj
  have hex : (∃ i, i ≠ r ∧ i ≠ s ∧ g.lt i = cE) → ∃ i, i ≠ r ∧ i ≠ s ∧ g'.lt i = cE :=
    fun ⟨i, h1, h2, h3⟩ => ⟨i, h1, h2, hlE' i h3⟩
  have mv : ∀ j, Mv start r s g j → Mv start r s g' j := by
    intro j hj; unfold Mv; rw [hp]; exact hj
  refine ⟨st, y, ⟨?_, ?_, ?_, ?_, h.tr, h.ts, ?_, ?_, ?_, ?_⟩, le_rfl, le_rfl, fun j _ _ => hlE' j⟩
  · intro j h3 h4
    by_cases hji : j = i
    · subst hji; rw [hp]; exact hr
    · rw [hp, hl j hji, hf j hji]; exact h.inn j h3 h4
  · intro j h3 h4 h5
    have key : Lf (st r) ∧ Lf (st s) ∧ Mv start r s g r ∧ Mv start r s g s ∧ EndRow X r s j := by
      by_cases hji : j = i
      · subst hji
        rcases ht h5 with h6 | h6
        · exact h.tok j h3 h4 h6
        · exact h6
      · unfold Tok at h5
        rw [hl j hji, hf j hji] at h5
        exact h.tok j h3 h4 h5
    exact ⟨key.1, key.2.1, mv r key.2.2.1, mv s key.2.2.2.1, key.2.2.2.2⟩
  · rw [hp, hl r h1.symm, hf r h1.symm]; exact h.er
  · rw [hp, hl s h2.symm, hf s h2.symm]; exact h.es
  · rw [hp]; exact h.c1r
  · rw [hp]; exact h.c1s
  · exact fun h3 => (h.c2r h3).imp id fun ⟨a, b, c⟩ => ⟨a, mv s b, c.imp id hex⟩
  · exact fun h3 => (h.c2s h3).imp id fun ⟨a, b, c⟩ => ⟨a, mv r b, c.imp id hex⟩

theorem three (l : Fin 3) : l = cO ∨ l = cE ∨ l = cA := by revert l; decide

/-- An end that has arrived sees one robot, or the robots are not on a line. -/
theorem Geo.one_or_nl {c : Config k} {Y : Fin k → ℝ} (G : Geo c r s e X Y) (hY : Y r ≠ 0)
    (l : Fin k → Fin 3) : (others (c r) (view c l r)).card = 1 ∨
      (NL c ∧ (One r s → SeesOpaque c r s)) := by
  classical
  obtain ⟨q, h1, h2⟩ := G.ex
  obtain ⟨a1, a2⟩ := G.bt q h1 h2
  by_cases hO : One r s
  · by_cases hsee : SeesOpaque c r s
    · right
      refine ⟨⟨r, q, s, fun h0 => ?_⟩, fun _ => hsee⟩
      -- on a line `q` hides `s`
      rw [G.tri_co, G.zero q h1 h2] at h0
      have h3 : 0 < X s - X r := by linarith
      set μ := (X q - X r) / (X s - X r) with hμ
      have hμ0 : 0 < μ := div_pos (by linarith) h3
      have hμ1 : μ < 1 := (div_lt_one h3).2 (by linarith)
      have hX : X q - X r = μ * (X s - X r) := by rw [hμ, div_mul_cancel₀ _ h3.ne']
      have hYq : 0 - Y r = μ * (Y s - Y r) := by
        apply mul_right_cancel₀ h3.ne'
        rw [hX] at h0; linarith
      refine hsee q h1 h2 ⟨1 - μ, μ, by linarith, hμ0, by ring, ?_⟩
      have e1 : c q - c r = μ • (c s - c r) := by
        rw [G.co, G.co, G.zero q h1 h2, hX, hYq]; module
      have : c q = c r + μ • (c s - c r) := by rw [← e1]; abel
      rw [this]; module
    · left
      rw [Finset.card_eq_one]
      refine ⟨c q, ?_⟩
      have hsub : ∀ y ∈ others (c r) (view c l r), y = c q := by
        intro y hy
        obtain ⟨j, hj, hs, rfl⟩ := (mem_others G.cinj).1 hy
        by_cases hjs : j = s
        · rw [hjs] at hs; exact absurd hs hsee
        · rw [hO j q hj hjs h1 h2]
      obtain ⟨y, hy⟩ := others_nonempty (l := l) G.cinj h1
      refine Finset.eq_singleton_iff_unique_mem.2 ⟨?_, hsub⟩
      rw [← hsub y hy]; exact hy
  · right
    exact ⟨G.nl_of (Or.inr (Or.inr ⟨hO, Or.inl hY⟩)), fun h => absurd h hO⟩

/-- **When an end that has arrived halts**, the other end has left or stays. -/
theorem L.halt (h : L start r s e X g st y) (hL : Lin start r s e X) (h3 : st r = 3)
    (hT : TurnsExt (g.pos r) (g.lt r) (view g.pos g.lt r)) : C2 start r s g st s := by
  obtain ⟨Y, G, y1, y2, y3, y4⟩ := h.geo hL
  have hne : g.pos r ≠ start r := by
    rcases h.er with ⟨h', -⟩ | ⟨h', -⟩ | ⟨h', -⟩ | ⟨-, h', -⟩ | ⟨h', -⟩ | ⟨h', -⟩ | ⟨h', -⟩
    all_goals first
      | (rw [h']; exact (h.tr (Or.inr (Or.inr (Or.inl h3)))).ne hL)
      | (rw [h3] at h'; exact absurd h' (by decide))
  have hYr : Y r ≠ 0 := fun h => hne (y1.1 h)
  have hlA : g.lt r = cA := by
    rcases h.er with ⟨h', -⟩ | ⟨h', -⟩ | ⟨h', -⟩ | ⟨-, -, h', -⟩ | ⟨h', -⟩ | ⟨h', -⟩ | ⟨h', -⟩
    all_goals first
      | exact h'
      | (rw [h3] at h'; exact absurd h' (by decide))
  obtain ⟨q, q1, q2⟩ := G.ex
  have hsq : ∀ q, q ≠ r → q ≠ s → SeesOpaque g.pos r q := fun q h1 h2 =>
    sees_symm (G.sees_r h1 h2 (Or.inl hYr))
  -- somebody with light `Ext`
  have key : ∀ j, j ≠ r → g.lt j = cE → C2 start r s g st s := by
    intro j hj hl
    by_cases hjs : j = s
    · subst hjs
      rcases h.es.ext hl with ⟨h4, -⟩ | ⟨h4, -⟩
      · have h5 := (h.ts (Or.inr (Or.inr (Or.inr h4)))).ne hL
        have hps : g.pos j = y j := by
          rcases h.es with ⟨h', -⟩ | ⟨h', -⟩ | ⟨h', -⟩ | ⟨-, h', -⟩ | ⟨-, h', -⟩ | ⟨h', -⟩ | ⟨h', -⟩
          all_goals first
            | exact h'
            | (rw [h4] at h'; exact absurd h' (by decide))
        rcases h.c2s h4 with h6 | ⟨-, -, h6⟩
        · unfold Sy at h6; rw [h3] at h6; exact absurd h6 (by decide)
        · exact Or.inr ⟨Or.inr (Or.inr h4), Or.inl (by rw [hps]; exact h5), h6⟩
      · exact Or.inl (Or.inr h4)
    · obtain ⟨-, a2, -, a4, -⟩ := h.tok j hj hjs (Or.inl hl)
      exact Or.inr ⟨a2, a4, Or.inr ⟨j, hj, hjs, hl⟩⟩
  have cardO : One r s → (others (g.pos r) (view g.pos g.lt r)).card = 1 → C2 start r s g st s := by
    intro hO hc
    -- on a line with three robots both ends are off
    have hps : g.pos s ≠ start s := by
      intro h0
      have h0 := y2.2 h0
      have hsee : SeesOpaque g.pos r s := sees_symm (G.sym.sees_rs (by rw [h0, neg_zero])
        (neg_ne_zero.2 hYr))
      have hne : g.pos q ≠ g.pos s := fun h => q2 (G.cinj h)
      have : 2 ≤ (others (g.pos r) (view g.pos g.lt r)).card := by
        rw [← Finset.card_pair hne]
        refine Finset.card_le_card fun z hz => ?_
        rw [Finset.mem_insert, Finset.mem_singleton] at hz
        rw [mem_others G.cinj]
        rcases hz with rfl | rfl
        · exact ⟨q, q1, hsq q q1 q2, rfl⟩
        · exact ⟨s, G.hrs.symm, hsee, rfl⟩
      omega
    exact Or.inr ⟨h.es.lf hps, Or.inl hps, Or.inl hO⟩
  rcases hT with h4 | ⟨h4, -⟩ | ⟨-, -, ⟨-, h4 | ⟨x, hx, h4⟩⟩ | ⟨h4, -⟩⟩
  · exact absurd h4 (Finset.card_pos.2 (others_nonempty G.cinj q1)).ne'
  · by_cases hO : One r s
    · exact cardO hO h4
    · exfalso
      unfold One at hO
      push Not at hO
      obtain ⟨a, b, b1, b2, b3, b4, b5⟩ := hO
      have hne : g.pos a ≠ g.pos b := fun h => b5 (G.cinj h)
      have : 2 ≤ (others (g.pos r) (view g.pos g.lt r)).card := by
        rw [← Finset.card_pair hne]
        refine Finset.card_le_card fun z hz => ?_
        rw [Finset.mem_insert, Finset.mem_singleton] at hz
        rw [mem_others G.cinj]
        rcases hz with rfl | rfl
        · exact ⟨a, b1, hsq a b1 b2, rfl⟩
        · exact ⟨b, b3, hsq b b3 b4, rfl⟩
      omega
  · have h5 := h4 (g.pos q, g.lt q) (mem_view.2 ⟨q, Or.inr (hsq q q1 q2), rfl⟩)
    exact key q q1 (((h.inn q q1 q2).2.1).resolve_left h5)
  · obtain ⟨j, hj, rfl⟩ := mem_view.1 hx
    refine key j ?_ h4
    rintro rfl
    have := hlA.symm.trans h4
    exact absurd this (by decide)
  · have := hlA.symm.trans h4; exact absurd this (by decide)

/-- **A *Look* of an end.** -/
theorem L.look_end (h : L start r s e X g st y) (hL : Lin start r s e X) (hE : ¬ End r s g st)
    {out : Fin 3 × P} {fin : Bool} (hi : g.ph r = .idle)
    (ha : Allowed (g.pos r) (g.lt r) (view g.pos g.lt r) out)
    (hf : fin = true ↔ Halts (g.pos r) (g.lt r) (view g.pos g.lt r)) :
    Nxt start r s e X g ⟨g.pos, g.lt, Function.update g.ph r (.decided out fin)⟩ st := by
  obtain ⟨Y, G, y1, y2, y3, y4⟩ := h.geo hL
  obtain ⟨q, q1, q2⟩ := G.ex
  have v1 : (others (g.pos r) (view g.pos g.lt r)).card ≠ 0 :=
    (Finset.card_pos.2 (others_nonempty G.cinj q1)).ne'
  have v3 : OnBdry (g.pos r) (seen (view g.pos g.lt r)) := (onBdry_view G.cinj q1).2 G.supp_r
  have hof : ∀ j, j ≠ r → Function.update g.ph r (.decided out fin) j = g.ph j :=
    fun j hj => Function.update_of_ne hj _ _
  have hos : Function.update g.ph r (.decided out fin) r = .decided out fin := Function.update_self ..
  have go : ∀ (a : Fin 7) (z : P), EndSt (start r) z a (g.pos r) (g.lt r) (.decided out fin) →
      (a = 1 ∨ Lf a → Tgt start e X r z) → (Lf (st r) → Lf a) → (Sy (st r) → Sy a) →
      (st r).val ≤ a.val → (Sy a → Lf (st s) ∧ g.pos s ≠ start s) →
      (a = 4 → C2 start r s g st s) →
      Nxt start r s e X g ⟨g.pos, g.lt, Function.update g.ph r (.decided out fin)⟩ st := by
    intro a z b1 b2 b3 b4 b5 b6 b7
    refine h.updr G.hrs (fun _ _ => rfl) (fun _ _ => rfl) hof ?_ b2 b3 b4 b5 id b6 b7
    show EndSt _ _ _ _ _ (Function.update g.ph r (.decided out fin) r)
    rw [hos]; exact b1
  have hnA : g.lt r ≠ cA → fin = false := by
    intro hA
    rw [Bool.eq_false_iff]; intro h1
    rcases hf.1 h1 with h2 | h2
    · exact v1 h2
    · exact hA h2.1
  have R := h.er
  rw [hi] at R
  rcases R with ⟨h0, hp, hl, -⟩ | ⟨-, -, -, h1⟩ | ⟨-, -, -, h1⟩ | ⟨h0, hp, hl, -⟩ |
    ⟨-, -, ⟨-, h1⟩ | ⟨-, h1⟩⟩ | ⟨-, -, -, h1⟩ | ⟨h0, hp, hl, -⟩
  · -- the end waits
    have hY0 := y1.2 hp
    have hfin := hnA (by rw [hl]; decide)
    by_cases hYs : Y s = 0
    · -- all on the line: it leaves
      obtain ⟨m, hm⟩ := exists_near X q1
      have hoth := G.others_one (l := g.lt) hY0 hYs hm
      have hc1 : (others (g.pos r) (view g.pos g.lt r)).card = 1 := by
        rw [hoth]; exact Finset.card_singleton _
      have hln := lined_of_card_one hc1
      have hnT : ¬ TurnsExt (g.pos r) (g.lt r) (view g.pos g.lt r) := by
        rintro (h1 | ⟨-, h1⟩ | ⟨h1, -⟩)
        · exact v1 h1
        · rw [hl] at h1; exact absurd h1 (by decide)
        · exact h1 hln
      have hB : Breaks (g.pos r) (g.lt r) (view g.pos g.lt r) := Or.inl ⟨hc1, hl⟩
      rcases ha with ⟨h1, -⟩ | ⟨-, -, h1, q', hq', h2⟩ | ⟨-, h1, -⟩ | ⟨-, h1, -⟩ | ⟨-, h1, -⟩
      · exact absurd h1 hnT
      · rw [hoth, Finset.mem_singleton] at hq'
        rw [hq'] at h2
        refine go 1 out.2 (Or.inr (Or.inl ⟨rfl, hp, hl, by rw [hfin, ← h1]⟩))
          (fun _ => turn_tgt G hY0 hm h2 hp) ?_ ?_ (by rw [h0]; decide) ?_ (fun h => absurd h (by decide))
        · rw [h0]; exact fun h => absurd h (by unfold Lf; decide)
        · rw [h0]; exact fun h => absurd h (by unfold Sy; decide)
        · exact fun h => absurd h (by unfold Sy; decide)
      all_goals exact absurd hB h1
    · -- the other end is off the line: it stays
      have hps : g.pos s ≠ start s := fun h => hYs (y2.2 h)
      obtain ⟨hc, hac⟩ := G.others_two (l := g.lt) hY0 hYs
      have hnl : ¬ Lined (g.pos r) (seen (view g.pos g.lt r)) := by
        rw [lined_view G.cinj]
        exact (G.nl_of (Or.inl ⟨hY0, hYs⟩)).not_lined _
      have hTE : TurnsExt (g.pos r) (g.lt r) (view g.pos g.lt r) :=
        Or.inr (Or.inr ⟨hnl, v3, Or.inr ⟨hl, Or.inr (Or.inl ⟨hc, hac⟩)⟩⟩)
      rcases ha with ⟨-, h1⟩ | ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩
      · refine go 5 (y r) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨rfl, hp, hl, by rw [hfin, h1, hp]⟩)))))) ?_ ?_ (fun _ => Or.inl rfl) (by rw [h0]; decide)
          (fun _ => ⟨h.es.lf hps, hps⟩) (fun h => absurd h (by decide))
        · exact fun h => absurd h (by unfold Lf; decide)
        · rw [h0]; exact fun h => absurd h (by unfold Lf; decide)
      all_goals exact absurd hTE h1
  · cases h1
  · cases h1
  · -- the end has arrived
    have hLf : Lf (st r) := Or.inr (Or.inl h0)
    have hT := h.tr (Or.inr hLf)
    have hnS : ¬ Sy (st r) := by rw [h0]; unfold Sy; decide
    rcases ha with ⟨h1, h2⟩ | ⟨-, h1, -⟩ | ⟨-, -, h1, -⟩ | ⟨-, -, -, -, h1⟩ | ⟨h1, -, -, -, h2⟩
    · have hfin : fin = true := hf.2 (Or.inr ⟨hl, h1⟩)
      exact go 4 (y r) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨rfl, hp, Or.inl ⟨hl, by rw [hfin, h2, hp]⟩⟩))))) (fun _ => hT) (fun _ => Or.inr (Or.inr rfl))
        (fun h => absurd h hnS) (by rw [h0]; decide) (fun h => absurd h (by unfold Sy; decide))
        (fun _ => h.halt hL h0 h1)
    · rcases h1 with ⟨-, h1⟩ | ⟨-, -, h1, -⟩
      · rw [hl] at h1; exact absurd h1 (by decide)
      · exact absurd hl h1
    · have := hl.symm.trans h1.1; exact absurd this (by decide)
    · exact absurd v3 h1.2.2.1
    · have hfin : fin = false := by
        rw [Bool.eq_false_iff]; intro h3
        rcases hf.1 h3 with h4 | h4
        · exact v1 h4
        · exact h1 h4.2
      exact go 3 (y r) (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨rfl, hp, hl, Or.inr (Or.inl (by rw [hfin, h2, hp, hl]))⟩)))) (fun _ => hT)
        (fun _ => Or.inr (Or.inl rfl)) (fun h => absurd h hnS) (by rw [h0])
        (fun h => absurd h (by unfold Sy; decide)) (fun h => absurd h (by decide))
  · cases h1
  · cases h1
  · cases h1
  · -- the end stays and shows `Ext`
    have hSy : Sy (st r) := Or.inr h0
    obtain ⟨hLs, hps⟩ := h.c1r hSy
    have hY0 := y1.2 hp
    have hYs : Y s ≠ 0 := fun h => hps (y2.1 h)
    have hfin := hnA (by rw [hl]; decide)
    have hnl : ¬ Lined (g.pos r) (seen (view g.pos g.lt r)) := by
      rw [lined_view G.cinj]
      exact (G.nl_of (Or.inl ⟨hY0, hYs⟩)).not_lined _
    have hsA : g.lt s = cA := h.es.lit hLs fun h => hE ⟨Or.inr hSy, Or.inl h⟩
    have keep : out = (cE, g.pos r) → Nxt start r s e X g
        ⟨g.pos, g.lt, Function.update g.ph r (.decided out fin)⟩ st := by
      intro h1
      exact go 6 (y r) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨rfl, hp, hl, Or.inr (Or.inl (by rw [hfin, h1, hp]))⟩))))))
        (fun h => absurd h (by unfold Lf; decide)) (fun h => absurd h (by rw [h0]; unfold Lf; decide))
        (fun _ => Or.inr rfl) (by rw [h0]) (fun _ => ⟨hLs, hps⟩) (fun h => absurd h (by decide))
    rcases ha with ⟨-, h1⟩ | ⟨-, h1, -⟩ | ⟨-, -, h1, -⟩ | ⟨-, -, -, -, h1⟩ | ⟨-, -, -, -, h1⟩
    · exact keep h1
    · exact absurd h1 (not_breaks hnl)
    · have h2 := h1.2.2.2 (g.pos s, g.lt s) (mem_view.2 ⟨s, Or.inr (G.sees_rs hY0 hYs), rfl⟩)
      have := hsA.symm.trans h2
      exact absurd this (by decide)
    · exact absurd v3 h1.2.2.1
    · exact keep (by rw [h1, hl])

/-- **A *Look* of a robot between the ends.** -/
theorem L.look_inn (h : L start r s e X g st y) (hL : Lin start r s e X) (hE : ¬ End r s g st)
    {i : Fin k} (i1 : i ≠ r) (i2 : i ≠ s) {out : Fin 3 × P} {fin : Bool}
    (ha : Allowed (g.pos i) (g.lt i) (view g.pos g.lt i) out)
    (hf : fin = true ↔ Halts (g.pos i) (g.lt i) (view g.pos g.lt i)) :
    Nxt start r s e X g ⟨g.pos, g.lt, Function.update g.ph i (.decided out fin)⟩ st := by
  obtain ⟨Y, G, y1, y2, y3, y4⟩ := h.geo hL
  have v1 := G.card_ge (l := g.lt) i1 i2
  obtain ⟨hp, hl, -⟩ := h.inn i i1 i2
  have hlA : g.lt i ≠ cA := by rcases hl with hl | hl <;> rw [hl] <;> decide
  have hfin : fin = false := by
    rw [Bool.eq_false_iff]; intro h1
    rcases hf.1 h1 with h2 | h2
    · omega
    · exact hlA h2.1
  have hof : ∀ j, j ≠ i → Function.update g.ph i (.decided out fin) j = g.ph j :=
    fun j hj => Function.update_of_ne hj _ _
  have hos : Function.update g.ph i (.decided out fin) i = .decided out fin := Function.update_self ..
  have go : out.2 = start i → (out.1 = cO ∨ out.1 = cE) → (g.lt i = cE → out.1 = cE) →
      (out.1 = cE → Tok g i ∨ (Lf (st r) ∧ Lf (st s) ∧ Mv start r s g r ∧
        Mv start r s g s ∧ EndRow X r s i)) →
      Nxt start r s e X g ⟨g.pos, g.lt, Function.update g.ph i (.decided out fin)⟩ st := by
    intro b1 b2 b3 b4
    refine h.updi i1 i2 rfl (fun _ _ => rfl) hof ?_ id ?_
    · show Rest _ _ _ _ (Function.update g.ph i (.decided out fin) i)
      rw [hos, hfin]
      exact ⟨hp, hl, Or.inr (Or.inl ⟨out, rfl, b1, b2, b3⟩)⟩
    · rintro (h1 | ⟨o, f, h1, h2⟩)
      · exact Or.inl (Or.inl h1)
      · have h1 : Function.update g.ph i (.decided out fin) i = .decided o f := h1
        rw [hos] at h1
        obtain ⟨rfl, -⟩ := Ph.dec_inj h1
        exact b4 h2
  have keep : out = (g.lt i, g.pos i) → Nxt start r s e X g
      ⟨g.pos, g.lt, Function.update g.ph i (.decided out fin)⟩ st := by
    intro h1
    rw [h1] at go ⊢
    exact go hp hl id (fun h => Or.inl (Or.inl h))
  by_cases h0 : Y r = 0 ∧ Y s = 0
  · -- all on the line
    have hln : Lined (g.pos i) (seen (view g.pos g.lt i)) :=
      (lined_view G.cinj).2 (G.lined h0.1 h0.2 i)
    rcases ha with ⟨h1, -⟩ | ⟨-, h1, -⟩ | ⟨-, -, h1, -⟩ | ⟨-, -, -, -, h1⟩ | ⟨-, -, -, -, h1⟩
    · exfalso
      rcases h1 with h1 | ⟨h1, -⟩ | ⟨h1, -⟩
      · omega
      · omega
      · exact h1 hln
    · exfalso
      rcases h1 with ⟨h1, -⟩ | ⟨-, -, -, h1⟩
      · omega
      obtain ⟨a, b, b1, b2, b3, b4, b5, b6⟩ := G.sides i1 i2
      have hEa : ∀ a, a ≠ i → SeesOpaque g.pos i a → g.lt a = cE := fun a b1 b3 =>
        h1 (g.pos a, g.lt a) (mem_view.2 ⟨a, Or.inr b3, rfl⟩) fun h => b1 (G.cinj h)
      -- a robot between the ends shows `Off`
      have hin : ∀ a, a ≠ r → a ≠ s → a ≠ i → g.lt a = cE → False := by
        intro a c1 c2 c3 c4
        obtain ⟨-, -, c5 | c5, -⟩ := h.tok a c1 c2 (Or.inl c4)
        · exact c5 (y1.1 h0.1)
        · exact c3 (c5 a i c1 c2 i1 i2)
      have has : a ≠ s := by rintro rfl; linarith [(G.bt i i1 i2).2]
      have ha1 := hEa a b1 b3
      by_cases har : a = r
      · subst har
        rcases h.er.ext ha1 with ⟨h2, -⟩ | ⟨h2, -⟩
        · obtain ⟨m, hm1, hm2⟩ := y3 (Or.inr h2)
          rw [h0.1, abs_zero] at hm2
          exact hm1.1 (G.inj (by linarith [abs_eq_zero.1 hm2.symm]))
        · exact (h.c1r (Or.inr h2)).2 (y2.1 h0.2)
      · exact hin a har has b1 ha1
    · exact absurd hln h1.2.1
    · exact absurd hln h1.2.1
    · exact keep h1
  · -- somebody is off the line
    have hsA : ∃ j, j ≠ i ∧ SeesOpaque g.pos i j ∧ g.lt j = cA := by
      by_cases hr : Y r = 0
      · have hs : Y s ≠ 0 := fun h => h0 ⟨hr, h⟩
        exact h.sym.seesA G.sym (by rw [neg_eq_zero]; exact y2) (by rw [neg_eq_zero]; exact y1)
          (fun h => hE ⟨h.2, h.1⟩) (neg_ne_zero.2 hs) i2 i1
      · exact h.seesA G y1 y2 hE hr i1 i2
    obtain ⟨j, j1, j2, j3⟩ := hsA
    have hjv : (g.pos j, g.lt j) ∈ view g.pos g.lt i := mem_view.2 ⟨j, Or.inr j2, rfl⟩
    have hjE : g.lt j ≠ cE := by rw [j3]; decide
    rcases ha with ⟨h1, h2⟩ | ⟨-, h1, -⟩ | ⟨-, -, h1, -⟩ | ⟨-, -, -, -, h1⟩ | ⟨-, -, -, -, h1⟩
    · refine go (by rw [h2]; exact hp) (Or.inr (by rw [h2])) (fun _ => by rw [h2]) fun _ => ?_
      rcases h1 with h1 | ⟨h1, -⟩ | ⟨-, -, ⟨h1, -⟩ | ⟨-, h1 | ⟨h1, h3⟩ | ⟨h1, h3⟩⟩⟩
      · omega
      · omega
      · exact absurd h1 hlA
      · exact absurd j3 (h1 _ hjv)
      · exact absurd h3 (G.not_acute i1 i2 h1)
      · right
        have hx := (isExt_view G.cinj).1 h1
        obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.1 (show 1 < _ from h3)
        obtain ⟨hu, hu'⟩ := Finset.mem_filter.1 hu
        obtain ⟨hv, hv'⟩ := Finset.mem_filter.1 hv
        obtain ⟨a, a1, rfl⟩ := mem_view.1 hu
        obtain ⟨b, b1, rfl⟩ := mem_view.1 hv
        have hab : a ≠ b := fun h => huv (by rw [h])
        have only : ∀ a, g.lt a = cA → (a = i ∨ SeesOpaque g.pos i a) →
            SeesOpaque g.pos i a ∧ (a = r ∨ a = s) := by
          intro a c1 c2
          refine ⟨c2.resolve_left fun h => hlA (h ▸ c1), ?_⟩
          by_contra hno
          push Not at hno
          rcases (h.inn a hno.1 hno.2).2.1 with h | h <;> rw [c1] at h <;> exact absurd h (by decide)
        obtain ⟨a2, a3⟩ := only a hu' a1
        obtain ⟨b2, b3⟩ := only b hv' b1
        have both : (SeesOpaque g.pos i r ∧ g.lt r = cA) ∧ (SeesOpaque g.pos i s ∧ g.lt s = cA) := by
          rcases a3 with rfl | rfl <;> rcases b3 with rfl | rfl
          · exact absurd rfl hab
          · exact ⟨⟨a2, hu'⟩, b2, hv'⟩
          · exact ⟨⟨b2, hv'⟩, a2, hu'⟩
          · exact absurd rfl hab
        obtain ⟨⟨r1, r2⟩, s1, s2⟩ := both
        refine ⟨h.er.lit' r2, h.es.lit' s2, ?_, ?_, G.endRow i1 i2 hx⟩
        · rcases G.sym.off_of_sees i2 i1 hx r1 with h4 | h4
          · exact Or.inl fun h => h4 (by rw [y1.2 h, neg_zero])
          · exact Or.inr h4.sym
        · rcases G.off_of_sees i1 i2 hx s1 with h4 | h4
          · exact Or.inl fun h => h4 (y2.2 h)
          · exact Or.inr h4
    · exfalso
      rcases h1 with ⟨h1, -⟩ | ⟨-, -, -, h1⟩
      · omega
      · exact hjE (h1 _ hjv fun h => j1 (G.cinj h))
    · exact absurd (h1.2.2.2 _ hjv) hjE
    · exact absurd j3 (h1.2.2.2.1 _ hjv)
    · exact keep h1

end MobilityMatters.Survey.MutualVisibility.LightsAsyncTime.DiLuna2017Mutual.LineStart

namespace MobilityMatters.Survey.MutualVisibility.LightsAsyncTime.DiLuna2017Mutual.LineStart

open MobilityMatters MobilityMatters.Plane
open MobilityMatters.Survey.MutualVisibility.LightsAsyncTime.DiLuna2017Mutual.Program
open MobilityMatters.Survey.MutualVisibility.LightsAsyncTime.DiLuna2017Mutual.Run
open MobilityMatters.Survey.MutualVisibility.LightsAsyncTime.DiLuna2017Mutual.View
open MobilityMatters.Survey.MutualVisibility.LightsAsyncTime.DiLuna2017Mutual.VertexRun

variable {k : ℕ} {start y : Config k} {r s : Fin k} {e : P} {X : Fin k → ℝ} {g g' : GS k}
  {st : Fin k → Fin 7}

/-- On the way from `x` to `z`, one does not come back to `x`. -/
theorem seg_ne {x z p q : P} (hp : p ∈ segment ℝ x z) (hpx : p ≠ x) (hq : q ∈ segment ℝ p z) :
    q ≠ x := by
  rw [segment_eq_image'] at hp
  obtain ⟨a, ⟨a0, a1⟩, ha⟩ := hp
  have ha : x + a • (z - x) = p := ha
  rw [segment_eq_image'] at hq
  obtain ⟨b, ⟨b0, b1⟩, hb⟩ := hq
  have hb : p + b • (z - p) = q := hb
  intro h
  have h1 : (a + b * (1 - a)) • (z - x) = 0 := by
    have : (a + b * (1 - a)) • (z - x) = q - x := by rw [← hb, ← ha]; module
    rw [this, h, sub_self]
  rcases smul_eq_zero.1 h1 with h2 | h2
  · have h3 : a = 0 := by
      have := mul_nonneg b0 (sub_nonneg.2 a1); linarith
    apply hpx; rw [← ha, h3, zero_smul, add_zero]
  · apply hpx; rw [← ha, h2, smul_zero, add_zero]

/-- **An event of an end** that is not a *Look*. -/
theorem L.move_end (h : L start r s e X g st y) (hL : Lin start r s e X) (hrs : r ≠ s)
    (hp : ∀ j, j ≠ r → g'.pos j = g.pos j) (hl : ∀ j, j ≠ r → g'.lt j = g.lt j)
    (hf : ∀ j, j ≠ r → g'.ph j = g.ph j)
    (hc : (∃ o f, g.ph r = .decided o f ∧ g'.pos r = g.pos r ∧ g'.lt r = o.1 ∧
        g'.ph r = if f then .done else .moving o.2) ∨
      (∃ z, g.ph r = .moving z ∧ g'.lt r = g.lt r ∧
        ((g'.ph r = .moving z ∧ g'.pos r ∈ segment ℝ (g.pos r) z) ∨
          (g'.ph r = .idle ∧ g'.pos r = z)))) :
    Nxt start r s e X g g' st := by
  have go : ∀ (a : Fin 7), EndSt (start r) (y r) a (g'.pos r) (g'.lt r) (g'.ph r) →
      (a = 1 ∨ Lf a → st r = 1 ∨ Lf (st r)) → (Lf (st r) → Lf a) → (Sy (st r) ↔ Sy a) →
      (st r).val ≤ a.val → (g.pos r ≠ start r → g'.pos r ≠ start r) → (a = 4 → st r = 4) →
      Nxt start r s e X g g' st := by
    intro a b1 b2 b3 b4 b5 b6 b7
    exact h.updr hrs hp hl hf b1 (fun h1 => h.tr (b2 h1)) b3 b4.1 b5 b6
      (fun h1 => h.c1r (b4.2 h1)) (fun h1 => h.c2r (b7 h1))
  have R := h.er
  rcases hc with ⟨o, f, h1, h2, h3, h4⟩ | ⟨z, h1, h3, h4⟩
  · rw [h1] at R
    rcases R with ⟨-, -, -, a1⟩ | ⟨a0, a2, a3, a1⟩ | ⟨-, -, -, a1⟩ | ⟨a0, a2, a3, a1 | a1 | a1⟩ |
      ⟨a0, a2, ⟨a3, a1⟩ | ⟨-, a1⟩⟩ | ⟨a0, a2, a3, a1⟩ | ⟨a0, a2, a3, a1 | a1 | a1⟩
    · cases a1
    · obtain ⟨rfl, rfl⟩ := Ph.dec_inj a1
      refine go 2 (Or.inr (Or.inr (Or.inl ⟨rfl, ?_, h3, h4⟩))) (fun _ => Or.inl a0)
        (fun _ => Or.inl rfl) ?_ (by rw [a0]; decide) (by rw [h2]; exact id)
        (fun h => absurd h (by decide))
      · rw [h2, a2]; exact left_mem_segment ℝ _ _
      · rw [a0]; unfold Sy; decide
    · cases a1
    · cases a1
    · obtain ⟨rfl, rfl⟩ := Ph.dec_inj a1
      exact go 3 (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, h2.trans a2, h3, Or.inr (Or.inr h4)⟩))))
        (fun _ => Or.inr (Or.inr (Or.inl a0))) (fun _ => Or.inr (Or.inl rfl)) (by rw [a0])
        (by rw [a0]) (by rw [h2]; exact id) (fun h => absurd h (by decide))
    · cases a1
    · obtain ⟨rfl, rfl⟩ := Ph.dec_inj a1
      exact go 4 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, h2.trans a2, Or.inr ⟨h3, h4⟩⟩)))))
        (fun _ => Or.inr (Or.inr (Or.inr a0))) (fun _ => Or.inr (Or.inr rfl)) (by rw [a0])
        (by rw [a0]) (by rw [h2]; exact id) (fun _ => a0)
    · cases a1
    · obtain ⟨rfl, rfl⟩ := Ph.dec_inj a1
      refine go 6 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨rfl, h2.trans a2, h3, Or.inr (Or.inr h4)⟩)))))) (fun h => absurd h (by unfold Lf; decide))
        ?_ ?_ (by rw [a0]; decide) (by rw [h2]; exact id) (fun h => absurd h (by decide))
      · rw [a0]; unfold Lf; decide
      · rw [a0]; unfold Sy; decide
    · cases a1
    · obtain ⟨rfl, rfl⟩ := Ph.dec_inj a1
      exact go 6 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨rfl, h2.trans a2, h3, Or.inr (Or.inr h4)⟩)))))) (fun h => absurd h (by unfold Lf; decide))
        (by rw [a0]; exact id) (by rw [a0]) (by rw [a0]) (by rw [h2]; exact id)
        (fun h => absurd h (by decide))
    · cases a1
  · rw [h1] at R
    rcases R with ⟨-, -, -, a1⟩ | ⟨a0, a2, a3, a1⟩ | ⟨a0, a2, a3, a1⟩ | ⟨a0, a2, a3, a1 | a1 | a1⟩ |
      ⟨a0, a2, ⟨a3, a1⟩ | ⟨-, a1⟩⟩ | ⟨a0, a2, a3, a1⟩ | ⟨a0, a2, a3, a1 | a1 | a1⟩
    · cases a1
    · cases a1
    · obtain rfl : z = y r := by injection a1
      rcases h4 with ⟨h4, h5⟩ | ⟨h4, h5⟩
      · exact go 2 (Or.inr (Or.inr (Or.inl ⟨rfl, (convex_segment _ _).segment_subset a2
          (right_mem_segment ℝ _ _) h5, h3.trans a3, h4⟩))) (fun _ => Or.inr (Or.inl a0))
          (fun _ => Or.inl rfl) (by rw [a0]) (by rw [a0]) (fun h => seg_ne a2 h h5)
          (fun h => absurd h (by decide))
      · refine go 3 (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, h5, h3.trans a3, Or.inl h4⟩))))
          (fun _ => Or.inr (Or.inl a0)) (fun _ => Or.inr (Or.inl rfl)) ?_ (by rw [a0]; decide)
          (fun _ => ?_) (fun h => absurd h (by decide))
        · rw [a0]; unfold Sy; decide
        · rw [h5]; exact (h.tr (Or.inr (Or.inl a0))).ne hL
    · cases a1
    · cases a1
    · obtain rfl : z = y r := by injection a1
      have h5 : g'.pos r = g.pos r := by
        rcases h4 with ⟨-, h5⟩ | ⟨-, h5⟩
        · rw [a2, segment_same] at h5; exact h5.trans a2.symm
        · exact h5.trans a2.symm
      refine go 3 (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, h5.trans a2, h3.trans a3, ?_⟩))))
        (fun _ => Or.inr (Or.inr (Or.inl a0))) (fun _ => Or.inr (Or.inl rfl)) (by rw [a0])
        (by rw [a0]) (by rw [h5]; exact id) (fun h => absurd h (by decide))
      rcases h4 with ⟨h4, -⟩ | ⟨h4, -⟩
      · exact Or.inr (Or.inr h4)
      · exact Or.inl h4
    · cases a1
    · cases a1
    · cases a1
    · cases a1
    · cases a1
    · obtain rfl : z = start r := by injection a1
      have h5 : g'.pos r = g.pos r := by
        rcases h4 with ⟨-, h5⟩ | ⟨-, h5⟩
        · rw [a2, segment_same] at h5; exact h5.trans a2.symm
        · exact h5.trans a2.symm
      refine go 6 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨rfl, h5.trans a2, h3.trans a3, ?_⟩)))))) (fun h => absurd h (by unfold Lf; decide))
        (by rw [a0]; exact id) (by rw [a0]) (by rw [a0]) (by rw [h5]; exact id)
        (fun h => absurd h (by decide))
      rcases h4 with ⟨h4, -⟩ | ⟨h4, -⟩
      · exact Or.inr (Or.inr h4)
      · exact Or.inl h4

/-- **Every event keeps the invariant** until both ends are settled. -/
theorem L.step (h : L start r s e X g st y) (hL : Lin start r s e X) (hE : ¬ End r s g st)
    (hG : GStep g g') : Nxt start r s e X g g' st := by
  have hrs : r ≠ s := fun h => by have := hL.rs; rw [h] at this; exact lt_irrefl _ this
  have hE' : ¬ End s r g st := fun h => hE ⟨h.2, h.1⟩
  cases hG with
  | stay => exact ⟨st, y, h, le_rfl, le_rfl, fun _ _ _ => id⟩
  | look i out fin hi ha hf =>
    by_cases i1 : i = r
    · subst i1; exact h.look_end hL hE hi ha hf
    by_cases i2 : i = s
    · subst i2; exact nxt_back (h.sym.look_end hL.sym hE' hi ha hf)
    · exact h.look_inn hL hE i1 i2 ha hf
  | compute i out hi =>
    have o1 : ∀ j, j ≠ i → Function.update g.lt i out.1 j = g.lt j :=
      fun j hj => Function.update_of_ne hj _ _
    have o2 : ∀ j, j ≠ i → Function.update g.ph i (.moving out.2) j = g.ph j :=
      fun j hj => Function.update_of_ne hj _ _
    have u1 : Function.update g.lt i out.1 i = out.1 := Function.update_self ..
    have u2 : Function.update g.ph i (.moving out.2) i = .moving out.2 := Function.update_self ..
    by_cases i1 : i = r
    · subst i1
      exact h.move_end hL hrs (fun _ _ => rfl) o1 o2 (Or.inl ⟨out, false, hi, rfl, u1, u2⟩)
    by_cases i2 : i = s
    · subst i2
      exact nxt_back (h.sym.move_end hL.sym hrs.symm (fun _ _ => rfl) o1 o2
        (Or.inl ⟨out, false, hi, rfl, u1, u2⟩))
    · have R := h.inn i i1 i2
      rw [hi] at R
      obtain ⟨-, a1, a2⟩ := R.decided
      refine h.updi i1 i2 rfl o1 o2 ?_ ?_ ?_
      · show Rest _ _ _ (Function.update g.lt i out.1 i) (Function.update g.ph i _ i)
        rw [u1, u2]; exact a2
      · intro h1; show Function.update g.lt i out.1 i = cE
        rw [u1]; exact a1 (by rw [h1]; decide)
      · rintro (h1 | ⟨o, f, h1, -⟩)
        · have h1 : Function.update g.lt i out.1 i = cE := h1
          rw [u1] at h1
          exact Or.inl (Or.inr ⟨out, false, hi, h1⟩)
        · have h1 : Function.update g.ph i (.moving out.2) i = .decided o f := h1
          rw [u2] at h1; cases h1
  | finish i out hi =>
    have o1 : ∀ j, j ≠ i → Function.update g.lt i out.1 j = g.lt j :=
      fun j hj => Function.update_of_ne hj _ _
    have o2 : ∀ j, j ≠ i → Function.update g.ph i .done j = g.ph j :=
      fun j hj => Function.update_of_ne hj _ _
    have u1 : Function.update g.lt i out.1 i = out.1 := Function.update_self ..
    have u2 : Function.update g.ph i .done i = .done := Function.update_self ..
    by_cases i1 : i = r
    · subst i1
      exact h.move_end hL hrs (fun _ _ => rfl) o1 o2 (Or.inl ⟨out, true, hi, rfl, u1, u2⟩)
    by_cases i2 : i = s
    · subst i2
      exact nxt_back (h.sym.move_end hL.sym hrs.symm (fun _ _ => rfl) o1 o2
        (Or.inl ⟨out, true, hi, rfl, u1, u2⟩))
    · have R := h.inn i i1 i2
      rw [hi] at R
      exact absurd R.decided.1 (by decide)
  | progress i z q hi hq =>
    have o1 : ∀ j, j ≠ i → Function.update g.pos i q j = g.pos j :=
      fun j hj => Function.update_of_ne hj _ _
    have u1 : Function.update g.pos i q i = q := Function.update_self ..
    by_cases i1 : i = r
    · subst i1
      exact h.move_end hL hrs o1 (fun _ _ => rfl) (fun _ _ => rfl)
        (Or.inr ⟨z, hi, rfl, Or.inl ⟨hi, by show Function.update g.pos i q i ∈ _; rw [u1]; exact hq⟩⟩)
    by_cases i2 : i = s
    · subst i2
      exact nxt_back (h.sym.move_end hL.sym hrs.symm o1 (fun _ _ => rfl) (fun _ _ => rfl)
        (Or.inr ⟨z, hi, rfl, Or.inl ⟨hi, by show Function.update g.pos i q i ∈ _; rw [u1]; exact hq⟩⟩))
    · have R := h.inn i i1 i2
      rw [hi] at R
      obtain ⟨a1, a2, -⟩ := R.moving
      rw [a1, a2, segment_same] at hq
      have h1 : q = g.pos i := hq.trans a2.symm
      subst h1
      rw [Function.update_eq_self]
      exact ⟨st, y, h, le_rfl, le_rfl, fun _ _ _ => id⟩
  | arrive i z hi =>
    have o1 : ∀ j, j ≠ i → Function.update g.pos i z j = g.pos j :=
      fun j hj => Function.update_of_ne hj _ _
    have o2 : ∀ j, j ≠ i → Function.update g.ph i .idle j = g.ph j :=
      fun j hj => Function.update_of_ne hj _ _
    have u1 : Function.update g.pos i z i = z := Function.update_self ..
    have u2 : Function.update g.ph i .idle i = .idle := Function.update_self ..
    by_cases i1 : i = r
    · subst i1
      exact h.move_end hL hrs o1 (fun _ _ => rfl) o2
        (Or.inr ⟨z, hi, rfl, Or.inr ⟨u2, u1⟩⟩)
    by_cases i2 : i = s
    · subst i2
      exact nxt_back (h.sym.move_end hL.sym hrs.symm o1 (fun _ _ => rfl) o2
        (Or.inr ⟨z, hi, rfl, Or.inr ⟨u2, u1⟩⟩))
    · have R := h.inn i i1 i2
      rw [hi] at R
      obtain ⟨a1, a2, a3⟩ := R.moving
      have h1 : z = g.pos i := a1.trans a2.symm
      subst h1
      rw [Function.update_eq_self]
      refine h.updi i1 i2 rfl (fun _ _ => rfl) o2 ?_ id ?_
      · show Rest _ _ _ _ (Function.update g.ph i .idle i)
        rw [u2]; exact a3
      · rintro (h1 | ⟨o, f, h1, -⟩)
        · exact Or.inl (Or.inl h1)
        · have h1 : Function.update g.ph i .idle i = .decided o f := h1
          rw [u2] at h1; cases h1

end MobilityMatters.Survey.MutualVisibility.LightsAsyncTime.DiLuna2017Mutual.LineStart

namespace MobilityMatters.Survey.MutualVisibility.LightsAsyncTime.DiLuna2017Mutual.LineStart

open MobilityMatters MobilityMatters.Plane
open MobilityMatters.Survey.MutualVisibility.LightsAsyncTime.DiLuna2017Mutual.Program
open MobilityMatters.Survey.MutualVisibility.LightsAsyncTime.DiLuna2017Mutual.Run
open MobilityMatters.Survey.MutualVisibility.LightsAsyncTime.DiLuna2017Mutual.View
open MobilityMatters.Survey.MutualVisibility.LightsAsyncTime.DiLuna2017Mutual.VertexRun

variable {k : ℕ} {start : Config k} {r s : Fin k} {e : P} {X : Fin k → ℝ} {g : ℕ → GS k}

/-! ### The line phase ends -/

theorem const_end (hR : IsRun start g) {i : Fin k} {x : P} {a : Fin 7} {T : ℕ}
    (H : ∀ t ≥ T, ∃ z, EndSt x z a ((g t).pos i) ((g t).lt i) ((g t).ph i)) :
    a = 3 ∨ (a = 4 ∧ ∃ t₁ ≥ T, ∀ t ≥ t₁, (g t).ph i = .done) ∨
      (a = 6 ∧ ∀ t ≥ T, (g t).lt i = cE) := by
  obtain ⟨z, h⟩ := H T le_rfl
  rcases h with ⟨rfl, h1, h2, h3⟩ | ⟨rfl, h1, h2, h3⟩ | ⟨rfl, h1, h2, h3⟩ | ⟨rfl, -⟩ |
    ⟨rfl, h1, ⟨h2, h3⟩ | ⟨h2, h3⟩⟩ | ⟨rfl, h1, h2, h3⟩ | ⟨rfl, -⟩
  · exfalso
    have hidle : ∀ t ≥ T, (g t).ph i = .idle := by
      intro t ht
      obtain ⟨z, h⟩ := H t ht
      rcases h with ⟨-, -, -, h⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
      · exact h
      all_goals exact absurd h (by decide)
    rcases fair_from hR i T with ⟨t, ht, h⟩ | ⟨t, ht, -, o, f, h⟩
    · rw [hidle t ht] at h; cases h
    · rw [hidle (t + 1) (by omega)] at h; cases h
  · exfalso
    obtain ⟨t', h4, -, h5, -⟩ := decided_resolves hR h3
    obtain ⟨z, h⟩ := H (t' + 1) (by omega)
    rcases h with ⟨h, -⟩ | ⟨-, -, h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
    · exact absurd h (by decide)
    · rw [h5] at h; exact absurd h (show ¬ cA = cO by decide)
    all_goals exact absurd h (by decide)
  · exfalso
    obtain ⟨t', h4, -, -, h5⟩ := moving_resolves hR h3
    obtain ⟨z, h⟩ := H (t' + 1) (by omega)
    rcases h with ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, -, -, h⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
    · exact absurd h (by decide)
    · exact absurd h (by decide)
    · rw [h5] at h; cases h
    all_goals exact absurd h (by decide)
  · exact Or.inl rfl
  · obtain ⟨t', h4, -, -, h5⟩ := decided_resolves hR h3
    exact Or.inr (Or.inl ⟨rfl, t' + 1, by omega, done_from hR h5⟩)
  · exact Or.inr (Or.inl ⟨rfl, T, le_rfl, done_from hR h3⟩)
  · exfalso
    obtain ⟨t', h4, -, h5, -⟩ := decided_resolves hR h3
    obtain ⟨z, h⟩ := H (t' + 1) (by omega)
    rcases h with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, -, h, -⟩ | ⟨h, -⟩
    · exact absurd h (by decide)
    · exact absurd h (by decide)
    · exact absurd h (by decide)
    · exact absurd h (by decide)
    · exact absurd h (by decide)
    · rw [h5] at h; exact absurd h (show ¬ cE = cO by decide)
    · exact absurd h (by decide)
  · refine Or.inr (Or.inr ⟨rfl, fun t ht => ?_⟩)
    obtain ⟨z, h⟩ := H t ht
    rcases h with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, -, h, -⟩
    · exact absurd h (by decide)
    · exact absurd h (by decide)
    · exact absurd h (by decide)
    · exact absurd h (by decide)
    · exact absurd h (by decide)
    · exact absurd h (by decide)
    · exact h

/-- A robot that heads nowhere stays where it is. -/
theorem still {a b : GS k} (hG : GStep a b) {i : Fin k} (h : ∀ z, a.ph i = .moving z → z = a.pos i) :
    b.pos i = a.pos i := by
  cases hG with
  | stay => rfl
  | look j => rfl
  | compute j => rfl
  | finish j => rfl
  | progress j y q hj hq =>
    by_cases hij : i = j
    · subst hij
      rw [h _ hj, segment_same] at hq
      show Function.update a.pos i q i = _
      rw [Function.update_self]; exact hq
    · exact Function.update_of_ne hij _ _
  | arrive j y hj =>
    by_cases hij : i = j
    · subst hij
      show Function.update a.pos i y i = _
      rw [Function.update_self]; exact h _ hj
    · exact Function.update_of_ne hij _ _

theorem const_pos (hR : IsRun start g) {i : Fin k} {x : P} {T : ℕ}
    (H : ∀ t ≥ T, ∃ z, EndSt x z 3 ((g t).pos i) ((g t).lt i) ((g t).ph i)) :
    ∀ t ≥ T, (g t).pos i = (g T).pos i := by
  intro t ht
  obtain ⟨m, rfl⟩ : ∃ m, t = T + m := ⟨t - T, by omega⟩
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [← ih (Nat.le_add_right _ _)]
    refine still (hR.step (T + m)) fun w hw => ?_
    obtain ⟨z, h⟩ := H (T + m) (Nat.le_add_right _ _)
    rcases h with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, h1, -, h | h | h⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
    · exact absurd h (by decide)
    · exact absurd h (by decide)
    · exact absurd h (by decide)
    · rw [hw] at h; cases h
    · rw [hw] at h; cases h
    · rw [hw] at h; injection h with h; rw [h, h1]
    all_goals exact absurd h (by decide)

/-- Three robots with the two ends off the line on different sides, each by its distance to the
robot between: an end sees one robot only. -/
theorem Geo.one_hid {c : Config k} {Y : Fin k → ℝ} (G : Geo c r s e X Y) (hr : AtT X Y r)
    (hs : AtT X Y s) (hO : One r s) (hY : ¬ 0 < Y r * Y s) :
    (∀ q, q ≠ r → q ≠ s → c q ∈ openSegment ℝ (c r) (c s)) ∧ ∀ l : Fin k → Fin 3,
      (others (c r) (view c l r)).card = 1 := by
  obtain ⟨m, hm, hr⟩ := hr
  obtain ⟨m', hm', hs⟩ := hs
  have h1 := G.near_s hm
  have h2 : m' ≠ r := G.sym.near_s (near_neg hm')
  obtain rfl := hO m' m h2 hm'.1 hm.1 h1
  obtain ⟨a1, a2⟩ := G.bt m' h2 h1
  rw [abs_of_pos (sub_pos.2 a1)] at hr
  rw [abs_of_neg (sub_neg.2 a2)] at hs
  have hseg : ∀ q, q ≠ r → q ≠ s → c q ∈ openSegment ℝ (c r) (c s) := by
    intro q q1 q2
    rw [hO q m' q1 q2 h2 h1]
    have h3 : 0 < X s - X r := by linarith
    have h0 : (X s - X m') * Y r + (X m' - X r) * Y s = 0 := by
      rcases abs_cases (Y r) with ⟨b1, b2⟩ | ⟨b1, b2⟩ <;> rcases abs_cases (Y s) with ⟨b3, b4⟩ | ⟨b3, b4⟩
      · exfalso; apply hY
        refine mul_pos ?_ ?_ <;> linarith
      · have e1 : X m' - X r = Y r := by linarith
        have e2 : X s - X m' = -Y s := by linarith
        rw [e1, e2]; ring
      · have e1 : X m' - X r = -Y r := by linarith
        have e2 : X s - X m' = Y s := by linarith
        rw [e1, e2]; ring
      · exfalso; apply hY
        refine mul_pos_of_neg_of_neg ?_ ?_ <;> linarith
    set μ := (X m' - X r) / (X s - X r) with hμ
    have hμ0 : 0 < μ := div_pos (by linarith) h3
    have hμ1 : μ < 1 := (div_lt_one h3).2 (by linarith)
    have hX : X m' - X r = μ * (X s - X r) := by rw [hμ, div_mul_cancel₀ _ h3.ne']
    have hYq : 0 - Y r = μ * (Y s - Y r) := by
      apply mul_right_cancel₀ h3.ne'
      have : μ * (Y s - Y r) * (X s - X r) = (X m' - X r) * (Y s - Y r) := by rw [hX]; ring
      rw [this]; linarith
    refine ⟨1 - μ, μ, by linarith, hμ0, by ring, ?_⟩
    have e1 : c m' - c r = μ • (c s - c r) := by
      rw [G.co, G.co, G.zero m' h2 h1, hX, hYq]; module
    have : c m' = c r + μ • (c s - c r) := by rw [← e1]; abel
    rw [this]; module
  refine ⟨hseg, fun l => ?_⟩
  rw [Finset.card_eq_one]
  refine ⟨c m', ?_⟩
  have hsub : ∀ y ∈ others (c r) (view c l r), y = c m' := by
    intro y hy
    obtain ⟨j, hj, hsee, rfl⟩ := (mem_others G.cinj).1 hy
    by_cases hjs : j = s
    · rw [hjs] at hsee; exact absurd (hseg m' h2 h1) (hsee m' h2 h1)
    · rw [hO j m' hj hjs h2 h1]
  obtain ⟨y, hy⟩ := others_nonempty (l := l) G.cinj h2
  refine Finset.eq_singleton_iff_unique_mem.2 ⟨?_, hsub⟩
  rw [← hsub y hy]; exact hy

theorem Geo.nl_same {c : Config k} {Y : Fin k → ℝ} (G : Geo c r s e X Y) (hY : 0 < Y r * Y s) :
    NL c := by
  obtain ⟨q, h1, h2⟩ := G.ex
  obtain ⟨a1, a2⟩ := G.bt q h1 h2
  refine ⟨r, q, s, ?_⟩
  rw [G.tri_co, G.zero q h1 h2]
  have e1 : (X q - X r) * (Y s - Y r) - (0 - Y r) * (X s - X r) =
      (X q - X r) * Y s + (X s - X q) * Y r := by ring
  rw [e1]
  rcases pos_and_pos_or_neg_and_neg_of_mul_pos hY with ⟨b1, b2⟩ | ⟨b1, b2⟩
  · have := mul_pos (sub_pos.2 a1) b2; have := mul_pos (sub_pos.2 a2) b1; linarith
  · have := mul_neg_of_pos_of_neg (sub_pos.2 a1) b2
    have := mul_neg_of_pos_of_neg (sub_pos.2 a2) b1; linarith

theorem atT_ne {Y : Fin k → ℝ} (hX : Function.Injective X) (h : AtT X Y r) : Y r ≠ 0 := by
  obtain ⟨m, hm, h⟩ := h
  intro h0
  rw [h0, abs_zero] at h
  exact hm.1 (hX (by linarith [abs_eq_zero.1 h.symm]))

/-- An end that has arrived does not stay unsettled for ever. -/
theorem arrived_halts (hR : IsRun start g) (hL : Lin start r s e X) {T : ℕ} {b : Fin 7}
    (H : ∀ t ≥ T, ∃ st y, L start r s e X (g t) st y ∧ st r = 3 ∧ st s = b)
    (hE : ∀ i, i ≠ r → i ≠ s → ∀ t ≥ T, (g t).lt i = cE → ∀ t' ≥ t, (g t').lt i = cE) : False := by
  have HR : ∀ t ≥ T, ∃ z, EndSt (start r) z 3 ((g t).pos r) ((g t).lt r) ((g t).ph r) := by
    intro t ht
    obtain ⟨st, y, h, h1, -⟩ := H t ht
    exact ⟨y r, h1 ▸ h.er⟩
  have HS : ∀ t ≥ T, ∃ z, EndSt (start s) z b ((g t).pos s) ((g t).lt s) ((g t).ph s) := by
    intro t ht
    obtain ⟨st, y, h, -, h1⟩ := H t ht
    exact ⟨y s, h1 ▸ h.es⟩
  have hnd : ∀ t, (g t).ph r ≠ .done := by
    intro t h
    have h1 := done_from hR h (max t T) (le_max_left _ _)
    obtain ⟨z, h2⟩ := HR _ (le_max_right t T)
    exact absurd (h2.done h1).1 (by decide)
  have hlA : ∀ t ≥ T, (g t).lt r = cA := by
    intro t ht
    obtain ⟨z, h2⟩ := HR t ht
    exact h2.lit (Or.inr (Or.inl rfl)) (hnd t)
  -- at a late *Look* it does not turn `Ext`
  have look : ∀ t₁ ≥ T, ∃ t ≥ t₁, ¬ TurnsExt ((g t).pos r) ((g t).lt r)
      (view (g t).pos (g t).lt r) := by
    intro t₁ ht₁
    obtain ⟨t, ht, -, out, -, -, h, -⟩ := exists_look hR hnd t₁
    exact ⟨t, ht, fun h1 => h (Or.inr ⟨hlA t (by omega), h1⟩)⟩
  -- somebody it sees shows `Ext`
  have turn : ∀ t ≥ T, ∀ Y : Fin k → ℝ, Geo (g t).pos r s e X Y → Y r ≠ 0 →
      ((∃ i, i ≠ r ∧ i ≠ s ∧ (g t).lt i = cE) ∨
        ((g t).lt s = cE ∧ (One r s ∨ SeesOpaque (g t).pos r s))) →
      TurnsExt ((g t).pos r) ((g t).lt r) (view (g t).pos (g t).lt r) := by
    intro t ht Y G hY hx
    rcases G.one_or_nl hY (g t).lt with h1 | ⟨h1, h2⟩
    · exact Or.inr (Or.inl ⟨h1, hlA t ht⟩)
    obtain ⟨q, q1, q2⟩ := G.ex
    refine Or.inr (Or.inr ⟨?_, (onBdry_view G.cinj q1).2 G.supp_r, Or.inl ⟨hlA t ht, Or.inr ?_⟩⟩)
    · rw [lined_view G.cinj]; exact h1.not_lined _
    · rcases hx with ⟨i, i1, i2, i3⟩ | ⟨i3, h3⟩
      · exact ⟨((g t).pos i, (g t).lt i), mem_view.2
          ⟨i, Or.inr (sees_symm (G.sees_r i1 i2 (Or.inl hY))), rfl⟩, i3⟩
      · exact ⟨((g t).pos s, (g t).lt s), mem_view.2 ⟨s, Or.inr (h3.elim h2 id), rfl⟩, i3⟩
  rcases const_end hR HS with rfl | ⟨rfl, t₁, ht₁, hd⟩ | ⟨rfl, hsE⟩
  · -- both have arrived
    obtain ⟨st0, y0, h0, a1, a2⟩ := H T le_rfl
    obtain ⟨Y0, G0, -, -, b3, b4⟩ := h0.geo hL
    have b3 := b3 (Or.inl a1)
    have b4 := b4 (Or.inl a2)
    obtain ⟨q, q1, q2⟩ := hL.ex
    have pr := const_pos hR HR
    have ps := const_pos hR HS
    have hYc : ∀ t ≥ T, ∀ st y, L start r s e X (g t) st y → ∀ Y : Fin k → ℝ,
        Geo (g t).pos r s e X Y → Y r = Y0 r ∧ Y s = Y0 s := by
      intro t ht st y h Y G
      have pq : (g t).pos q = (g T).pos q := by
        rw [(h.inn q q1 q2).1, (h0.inn q q1 q2).1]
      have c1 := G.inner_dir q r 0 1
      have c2 := G.inner_dir q s 0 1
      rw [pr t ht, pq, G0.inner_dir, G0.zero q q1 q2, G.zero q q1 q2] at c1
      rw [ps t ht, pq, G0.inner_dir, G0.zero q q1 q2, G.zero q q1 q2] at c2
      constructor <;> linarith
    by_cases hcase : ¬ One r s ∨ 0 < Y0 r * Y0 s
    · -- the robot next to `r` turns `Ext`
      obtain ⟨m, hm, hmr⟩ := b3
      have m2 := G0.near_s hm
      have key : ∃ t ≥ T, (g t).lt m = cE := by
        by_contra hno
        push Not at hno
        have hmd : ∀ t, (g t).ph m ≠ .done := by
          intro t h
          have h1 := done_from hR h (max t T) (le_max_left _ _)
          obtain ⟨st, y, h2, -⟩ := H _ (le_max_right t T)
          rcases (h2.inn m hm.1 m2).2.2 with h3 | ⟨o, h3, -⟩ | h3 | ⟨-, -, h3⟩
          · rw [h1] at h3; cases h3
          · rw [h1] at h3; cases h3
          · rw [h1] at h3; cases h3
          · exact h3
        obtain ⟨t, ht, -, out, -, ha, -, t', ht', hlt', -⟩ := exists_look hR hmd T
        obtain ⟨st, y, h, c1, c2⟩ := H t ht
        obtain ⟨Y, G, -, -, c3, c4⟩ := h.geo hL
        obtain ⟨d1, d2⟩ := hYc t ht st y h Y G
        have hYr := atT_ne G.inj (c3 (Or.inl c1))
        have hYs := atT_ne G.inj (c4 (Or.inl c2))
        have hlO : (g t).lt m = cO := ((h.inn m hm.1 m2).2.1).resolve_right (hno t ht)
        have hx := G.ext_near hm (by rw [d1]; exact hmr) (by rw [d1, d2]; exact hcase)
        have hnl : NL (g t).pos := by
          rcases hcase with h1 | h1
          · exact G.nl_of (Or.inr (Or.inr ⟨h1, Or.inl hYr⟩))
          · exact G.nl_same (by rw [d1, d2]; exact h1)
        have hsA : (g t).lt s = cA := by
          refine h.es.lit (Or.inr (Or.inl c2)) fun h1 => ?_
          rw [(h.es.done h1).1] at c2; exact absurd c2 (by decide)
        have hTE : TurnsExt ((g t).pos m) ((g t).lt m) (view (g t).pos (g t).lt m) := by
          refine Or.inr (Or.inr ⟨?_, (onBdry_view G.cinj hm.1.symm).2
            (G.supp_near hm (by rw [d1]; exact hmr)), Or.inr ⟨hlO, Or.inr (Or.inr
              ⟨(isExt_view G.cinj).2 hx, ?_⟩)⟩⟩)
          · rw [lined_view G.cinj]; exact hnl.not_lined _
          · show 1 < _
            rw [Finset.one_lt_card]
            refine ⟨((g t).pos r, (g t).lt r), Finset.mem_filter.2 ⟨mem_view.2
              ⟨r, Or.inr (G.sees_r hm.1 m2 (Or.inl hYr)), rfl⟩, hlA t ht⟩,
              ((g t).pos s, (g t).lt s), Finset.mem_filter.2 ⟨mem_view.2
              ⟨s, Or.inr (G.sees_s hm.1 m2 (Or.inl hYs)), rfl⟩, hsA⟩, fun h => ?_⟩
            exact G.hrs (G.cinj (congrArg Prod.fst h))
        rcases ha with ⟨-, h1⟩ | ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩
        · rw [h1] at hlt'
          exact hno (t' + 1) (by omega) hlt'
        all_goals exact h1 hTE
      obtain ⟨t₁, ht₁, hmE⟩ := key
      obtain ⟨t, ht, hnT⟩ := look t₁ ht₁
      obtain ⟨st, y, h, c1, c2⟩ := H t (by omega)
      obtain ⟨Y, G, -, -, c3, -⟩ := h.geo hL
      exact hnT (turn t (by omega) Y G (atT_ne G.inj (c3 (Or.inl c1)))
        (Or.inl ⟨m, hm.1, m2, hE m hm.1 m2 t₁ ht₁ hmE t ht⟩))
    · push Not at hcase
      obtain ⟨t, ht, hnT⟩ := look T le_rfl
      obtain ⟨st, y, h, c1, c2⟩ := H t ht
      obtain ⟨Y, G, -, -, c3, c4⟩ := h.geo hL
      obtain ⟨d1, d2⟩ := hYc t ht st y h Y G
      exact hnT (Or.inr (Or.inl ⟨(G.one_hid (c3 (Or.inl c1)) (c4 (Or.inl c2)) hcase.1
        (by rw [d1, d2]; exact not_lt.2 hcase.2)).2 _, hlA t ht⟩))
  · -- the other end has halted
    obtain ⟨t, ht, hnT⟩ := look t₁ ht₁
    obtain ⟨st, y, h, c1, c2⟩ := H t (by omega)
    obtain ⟨Y, G, -, -, c3, -⟩ := h.geo hL
    refine hnT (turn t (by omega) Y G (atT_ne G.inj (c3 (Or.inl c1))) ?_)
    rcases h.c2s c2 with h1 | ⟨-, -, h1 | h1⟩
    · unfold Sy at h1; rw [c1] at h1; exact absurd h1 (by decide)
    · exact Or.inr ⟨(h.es.done (hd t ht)).2, Or.inl h1⟩
    · exact Or.inl h1
  · -- the other end stays
    obtain ⟨t, ht, hnT⟩ := look T le_rfl
    obtain ⟨st, y, h, c1, c2⟩ := H t ht
    obtain ⟨Y, G, -, d2, c3, -⟩ := h.geo hL
    have hYr := atT_ne G.inj (c3 (Or.inl c1))
    refine hnT (turn t ht Y G hYr (Or.inr ⟨hsE t ht, Or.inr ?_⟩))
    have h1 : (g t).pos s = start s := by
      rcases h.es with ⟨h', -⟩ | ⟨h', -⟩ | ⟨h', -⟩ | ⟨h', -⟩ | ⟨h', -⟩ | ⟨-, h', -⟩ | ⟨-, h', -⟩
      all_goals first
        | exact h'
        | (rw [c2] at h'; exact absurd h' (by decide))
    exact sees_symm (G.sym.sees_rs (by rw [d2.2 h1, neg_zero]) (neg_ne_zero.2 hYr))

/-- **The line phase ends.** -/
theorem line_ends (hR : IsRun start g) (hL : Lin start r s e X) {S : ℕ → (Fin k → Fin 7) × Config k}
    (hS : ∀ n, L start r s e X (g n) (S n).1 (S n).2)
    (h1 : ∀ n, ((S n).1 r).val ≤ ((S (n + 1)).1 r).val)
    (h2 : ∀ n, ((S n).1 s).val ≤ ((S (n + 1)).1 s).val)
    (h3 : ∀ n i, i ≠ r → i ≠ s → (g n).lt i = cE → (g (n + 1)).lt i = cE)
    (hE : ∀ n, ¬ End r s (g n) (S n).1) : False := by
  obtain ⟨N₁, hN₁⟩ := mono_const (fun n => ((S n).1 r).val) h1 6 (fun n => by have := ((S n).1 r).isLt; omega)
  obtain ⟨N₂, hN₂⟩ := mono_const (fun n => ((S n).1 s).val) h2 6 (fun n => by have := ((S n).1 s).isLt; omega)
  set T := max N₁ N₂ with hT
  have c1 : ∀ t ≥ T, (S t).1 r = (S T).1 r := fun t ht => Fin.ext
    ((hN₁ t ((le_max_left _ _).trans ht)).trans (hN₁ T (le_max_left _ _)).symm)
  have c2 : ∀ t ≥ T, (S t).1 s = (S T).1 s := fun t ht => Fin.ext
    ((hN₂ t ((le_max_right _ _).trans ht)).trans (hN₂ T (le_max_right _ _)).symm)
  have hst : ∀ i, i ≠ r → i ≠ s → ∀ t ≥ T, (g t).lt i = cE → ∀ t' ≥ t, (g t').lt i = cE := by
    intro i i1 i2 t _ h t' ht'
    obtain ⟨m, rfl⟩ : ∃ m, t' = t + m := ⟨t' - t, by omega⟩
    induction m with
    | zero => exact h
    | succ m ih => exact h3 (t + m) i i1 i2 (ih (Nat.le_add_right _ _))
  have cr := const_end hR (i := r) (x := start r) (a := (S T).1 r) (T := T)
    fun t ht => ⟨(S t).2 r, by rw [← c1 t ht]; exact (hS t).er⟩
  have cs := const_end hR (i := s) (x := start s) (a := (S T).1 s) (T := T)
    fun t ht => ⟨(S t).2 s, by rw [← c2 t ht]; exact (hS t).es⟩
  have settle : ∀ {i : Fin k} {a : Fin 7}, ((a = 4 ∧ ∃ t₁ ≥ T, ∀ t ≥ t₁, (g t).ph i = .done) ∨
      (a = 6 ∧ ∀ t ≥ T, (g t).lt i = cE)) → ∃ t₁ ≥ T, ∀ t ≥ t₁, (g t).ph i = .done ∨ Sy a := by
    rintro i a (⟨-, t₁, h4, h5⟩ | ⟨h4, -⟩)
    · exact ⟨t₁, h4, fun t ht => Or.inl (h5 t ht)⟩
    · exact ⟨T, le_rfl, fun _ _ => Or.inr (Or.inr h4)⟩
  rcases cr with cr | cr
  · exact arrived_halts hR hL (T := T) (b := (S T).1 s)
      (fun t ht => ⟨(S t).1, (S t).2, hS t, (c1 t ht).trans cr, c2 t ht⟩) hst
  rcases cs with cs | cs
  · exact arrived_halts hR hL.sym (T := T) (b := (S T).1 r)
      (fun t ht => ⟨(S t).1, (S t).2, (hS t).sym, (c2 t ht).trans cs, c1 t ht⟩)
      (fun i i1 i2 => hst i i2 i1)
  obtain ⟨t₁, a1, a2⟩ := settle cr
  obtain ⟨t₂, b1, b2⟩ := settle cs
  have hm : max t₁ t₂ ≥ T := a1.trans (le_max_left _ _)
  refine hE (max t₁ t₂) ⟨?_, ?_⟩
  · rw [c1 _ hm]; exact a2 _ (le_max_left _ _)
  · rw [c2 _ hm]; exact b2 _ (le_max_right _ _)

end MobilityMatters.Survey.MutualVisibility.LightsAsyncTime.DiLuna2017Mutual.LineStart
