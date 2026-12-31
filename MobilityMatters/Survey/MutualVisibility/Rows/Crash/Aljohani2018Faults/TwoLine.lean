module

public import MobilityMatters.Survey.MutualVisibility.Rows.Crash.Aljohani2018Faults.ProgramTwo

@[expose] public section

/-!
# Mutual visibility, variant `crash`: the repaired program from a collinear start (O2)

Hub task #6939, obligation O2 of the design #6921.  This is about **our own repaired program**
`alProgramTwo` and **our own invariant** `Inv` (`ProgramTwo.lean`), not about the program printed in
[Aljohani2018Faults].  The collinear step is that of Algorithm 1 (p. 37); the statement plays the part
of Lemma 5.1 (p. 43).  No survey row is booked.

**The argument.**  All robots are `Off` on a line.  A robot between two others sees one robot on each
side and stays.  An end sees one robot only, and moves perpendicular to the line; both ends move to
the same side.  So nothing changes until an end acts, and that happens: at most one robot crashes, so
one of the two ends is correct and the schedule is fair to it.  In the first round in which an end
acts, the points keep their coordinate along the line, so they stay distinct, and a robot between the
ends stays while an end leaves the line to one side, so the robots are not collinear any more.  All
robots are still `Off`, and the clauses of `Inv` on coloured robots hold trivially.  A crashed end,
also with three robots, is covered: then only the other end moves.

| source | Lean name | status |
|---|---|---|
| Alg. 1, p. 37: a robot between two others stays | `TwoLine.act_mid` | PROVED (hypotheses: distinct robots on a line, a robot on each side) |
| Alg. 1, p. 37: the two ends move to the same side of the line | `TwoLine.act_low`, `TwoLine.act_high` | PROVED (hypotheses: distinct robots on a line, all others on one side) |
| O2 of #6921, after Lemma 5.1, p. 43 (our program and invariant) | `line_stmt : LineStmt` | PROVED (at least three robots, collinear start, at most one crash and a fair schedule from `CRun`; no other hypothesis) |
| Theorem 1.1, p. 33 (the survey row) | — | NOT STATED here |
-/

namespace MobilityMatters.Survey.MutualVisibility.Crash.Aljohani2018Faults.ProgramTwo

open MobilityMatters MobilityMatters.Plane MobilityMatters.Common
open MobilityMatters.Survey.MutualVisibility.Crash.Aljohani2018Faults.Program

namespace TwoLine

/-- The robots stand at the parameters `s` on the line through `o` with direction `v`, distinct,
and `v` points up in the compass order. -/
structure OnLine {k : ℕ} (c : Cfg k) (o v : P) (s : Fin k → ℝ) : Prop where
  /-- the direction points up in the compass order -/
  up : LexLt 0 v
  /-- the points -/
  at_ : ∀ i, pos c i = o + s i • v
  /-- distinct parameters -/
  inj : Function.Injective s

variable {k : ℕ} {c : Cfg k} {o v : P} {s : Fin k → ℝ}

theorem OnLine.sub (h : OnLine c o v s) (i j : Fin k) :
    pos c j - pos c i = (s j - s i) • v := by
  rw [h.at_, h.at_]; module

/-- The direction is not zero. -/
theorem sq_pos_of_up (h : LexLt 0 v) : 0 < v 0 * v 0 + v 1 * v 1 := by
  rcases h with h | ⟨-, h⟩
  · have h' : 0 < v 0 := h
    nlinarith [mul_self_nonneg (v 1)]
  · have h' : 0 < v 1 := h
    nlinarith [mul_self_nonneg (v 0)]

theorem OnLine.pos_inj (h : OnLine c o v s) : Function.Injective (pos c) := by
  intro i j hij
  have h1 := h.sub i j
  rw [hij, sub_self] at h1
  have h2 := sq_pos_of_up h.up
  rcases smul_eq_zero.1 h1.symm with h3 | h3
  · exact h.inj (sub_eq_zero.1 h3).symm
  · rw [h3] at h2; simp at h2

/-- The compass order along the line is the order of the parameters. -/
theorem OnLine.lexLt_iff (h : OnLine c o v s) (i j : Fin k) :
    LexLt (pos c i) (pos c j) ↔ s i < s j := by
  have hu := h.up
  unfold LexLt at hu ⊢
  simp only [h.at_, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply] at hu ⊢
  rcases hu with hu | ⟨h0, h1⟩
  · constructor
    · rintro (h2 | ⟨h2, h3⟩)
      · by_contra h4
        push Not at h4
        nlinarith
      · have : s i = s j := mul_right_cancel₀ hu.ne' (by linarith)
        rw [this] at h3
        exact absurd h3 (lt_irrefl _)
    · intro h2
      exact Or.inl (by nlinarith)
  · rw [← h0]
    constructor
    · rintro (h2 | ⟨-, h3⟩)
      · simp at h2
      · by_contra h4
        push Not at h4
        nlinarith
    · intro h2
      exact Or.inr ⟨by simp, by nlinarith⟩

/-- A robot sees a robot on the side of every other robot. -/
theorem OnLine.sees_towards (h : OnLine c o v s) {i j : Fin k} (hji : j ≠ i) :
    ∃ l, pos c l ∈ ptsOf (seen c i) ∧ ∃ μ : ℝ, 0 < μ ∧ s l - s i = μ * (s j - s i) := by
  obtain ⟨l, hli, hs, μ, hμ, -, he⟩ := Shared.seen_first_common k (pos c) h.pos_inj i j hji
  refine ⟨l, (mem_ptsOf_seen h.pos_inj).2 ⟨l, hli, hs, rfl⟩, μ, hμ, ?_⟩
  rw [h.sub, h.sub, smul_smul] at he
  have hv : v ≠ 0 := by
    rintro rfl
    have := sq_pos_of_up h.up
    simp at this
  exact smul_left_injective ℝ hv he

/-- A robot strictly between two others on its line does nothing. -/
theorem act_mid (h : OnLine c o v s) {i a b : Fin k} (ha : s a < s i) (hb : s i < s b) :
    act c i = c i := by
  have hai : a ≠ i := fun e => ha.ne (by rw [e])
  have hbi : b ≠ i := fun e => hb.ne (by rw [e])
  have hcard : (ptsOf (seen c i)).card ≠ 1 := by
    intro h1
    obtain ⟨x, hx⟩ := Finset.card_eq_one.1 h1
    obtain ⟨l, hl, μ, hμ, hel⟩ := h.sees_towards hai
    obtain ⟨m, hm, ν, hν, hem⟩ := h.sees_towards hbi
    rw [hx, Finset.mem_singleton] at hl hm
    have hlm : l = m := h.pos_inj (hl.trans hm.symm)
    subst hlm
    nlinarith [mul_pos hμ (sub_pos.2 ha), mul_pos hν (sub_pos.2 hb)]
  have hcor : ¬ Corner c i := by
    intro h1
    refine h1 (segment_subset_convexHull (𝕜 := ℝ) (Set.mem_image_of_mem _ hai)
      (Set.mem_image_of_mem _ hbi) ?_)
    have hd : 0 < s b - s a := by linarith
    refine ⟨(s b - s i) / (s b - s a), (s i - s a) / (s b - s a),
      div_nonneg (by linarith) hd.le, div_nonneg (by linarith) hd.le, ?_, ?_⟩
    · field_simp; ring
    · rw [h.at_, h.at_, h.at_]
      have e1 : (s b - s i) / (s b - s a) = 1 - (s i - s a) / (s b - s a) := by
        field_simp; ring
      have e2 : s i = s a + (s i - s a) / (s b - s a) * (s b - s a) := by
        field_simp; ring
      rw [e1]
      conv_rhs => rw [e2]
      module
  unfold act ruleTwo
  rw [ite_eq_right hcard, ite_eq_right (fun h1 => hcor ((corner_iff_seen h.pos_inj i).1 h1))]
  rfl

/-- An end of the line sees exactly one robot. -/
theorem OnLine.end_sees (h : OnLine c o v s) {i j : Fin k} (hji : j ≠ i)
    (hend : (∀ l, l ≠ i → s i < s l) ∨ ∀ l, l ≠ i → s l < s i) :
    ∃ l, l ≠ i ∧ ptsOf (seen c i) = {pos c l} := by
  have key : ∀ l m : Fin k, l ≠ i → m ≠ i → SeesOpaque (pos c) i m →
      ¬ (0 < (s l - s i) / (s m - s i) ∧ (s l - s i) / (s m - s i) < 1) := by
    rintro l m hli hmi hs ⟨h0, h1⟩
    have hd : s m - s i ≠ 0 := sub_ne_zero.2 fun e => hmi (h.inj e)
    refine hs l hli (fun e => ?_) ?_
    · rw [e, div_self hd] at h1
      exact lt_irrefl _ h1
    · refine ⟨1 - (s l - s i) / (s m - s i), (s l - s i) / (s m - s i), by linarith, h0,
        by ring, ?_⟩
      rw [h.at_, h.at_, h.at_]
      have e2 : s l = s i + (s l - s i) / (s m - s i) * (s m - s i) := by
        field_simp; ring
      conv_rhs => rw [e2]
      module
  obtain ⟨l, hl, -⟩ := h.sees_towards hji
  obtain ⟨l', hli, hls, hle⟩ := (mem_ptsOf_seen h.pos_inj).1 hl
  refine ⟨l', hli, ?_⟩
  ext x
  rw [Finset.mem_singleton]
  constructor
  · intro hx
    obtain ⟨m, hmi, hms, rfl⟩ := (mem_ptsOf_seen h.pos_inj).1 hx
    by_contra hne
    have hsne : s m ≠ s l' := fun e => hne (by rw [h.inj e])
    have k1 := key l' m hli hmi hms
    have k2 := key m l' hmi hli hls
    rcases hend with he | he
    · have a1 := sub_pos.2 (he m hmi)
      have a2 := sub_pos.2 (he l' hli)
      rcases lt_or_gt_of_ne hsne with h3 | h3
      · exact k2 ⟨div_pos a1 a2, (div_lt_one a2).2 (by linarith)⟩
      · exact k1 ⟨div_pos a2 a1, (div_lt_one a1).2 (by linarith)⟩
    · have a1 := sub_neg.2 (he m hmi)
      have a2 := sub_neg.2 (he l' hli)
      rcases lt_or_gt_of_ne hsne with h3 | h3
      · exact k1 ⟨div_pos_of_neg_of_neg a2 a1, (div_lt_one_of_neg a1).2 (by linarith)⟩
      · exact k2 ⟨div_pos_of_neg_of_neg a1 a2, (div_lt_one_of_neg a2).2 (by linarith)⟩
  · rintro rfl
    rw [hle]; exact hl

/-- An end that sees the robot `l` only makes the collinear step. -/
theorem act_end {i l : Fin k} (hs : ptsOf (seen c i) = {pos c l}) :
    act c i = (lineDest (pos c i) (pos c l), (c i).2) := by
  unfold act ruleTwo
  rw [hs, ite_eq_left (Finset.card_singleton _), argminOn_singleton]

/-- The lower end moves to the clockwise side of the direction `v`. -/
theorem act_low (h : OnLine c o v s) {i j : Fin k} (hji : j ≠ i) (he : ∀ l, l ≠ i → s i < s l) :
    ∃ r : ℝ, 0 < r ∧ act c i = (pos c i + r • perpCW v, (c i).2) := by
  obtain ⟨l, hli, hs⟩ := h.end_sees hji (Or.inl he)
  refine ⟨(s l - s i) / 4, by linarith [he l hli], ?_⟩
  rw [act_end hs, lineDest, ite_eq_left ((h.lexLt_iff i l).2 (he l hli)), h.sub]
  congr 2
  apply pt_ext <;> simp [perpCW] <;> ring

/-- The upper end moves to the same side. -/
theorem act_high (h : OnLine c o v s) {i j : Fin k} (hji : j ≠ i)
    (he : ∀ l, l ≠ i → s l < s i) :
    ∃ r : ℝ, 0 < r ∧ act c i = (pos c i + r • perpCW v, (c i).2) := by
  obtain ⟨l, hli, hs⟩ := h.end_sees hji (Or.inr he)
  refine ⟨(s i - s l) / 4, by linarith [he l hli], ?_⟩
  rw [act_end hs, lineDest,
    ite_eq_right (fun h1 => absurd ((h.lexLt_iff i l).1 h1) (not_lt.2 (he l hli).le)), h.sub]
  congr 2
  apply pt_ext <;> simp [perpCW, perpCCW] <;> ring

/-- Robots on a line, some moved to the clockwise side of it, are still distinct. -/
theorem lifted_injective (hv : LexLt 0 v) (hs : Function.Injective s) {c' : Cfg k} {r : Fin k → ℝ}
    (hc : ∀ i, pos c' i = o + s i • v + r i • perpCW v) : Function.Injective (pos c') := by
  intro i j hij
  rw [hc, hc] at hij
  have h0 := congrArg (fun p : P => p 0) hij
  have h1 := congrArg (fun p : P => p 1) hij
  simp [perpCW] at h0 h1
  have h2 := sq_pos_of_up hv
  have h3 : (s i - s j) * (v 0 * v 0 + v 1 * v 1) = 0 := by
    linear_combination v 0 * h0 + v 1 * h1
  rcases mul_eq_zero.1 h3 with h4 | h4
  · exact hs (sub_eq_zero.1 h4)
  · exact absurd h4 h2.ne'

/-- If a robot between two others stays on the line and one of these leaves it, both to the same
side if both do, the robots are not collinear. -/
theorem lifted_nonflat (hv : LexLt 0 v) {c' : Cfg k} {r : Fin k → ℝ}
    (hc : ∀ i, pos c' i = o + s i • v + r i • perpCW v) {a m b : Fin k} (ham : s a < s m)
    (hmb : s m < s b) (hm : r m = 0) (ha : 0 ≤ r a) (hb : 0 ≤ r b) (hab : 0 < r a ∨ 0 < r b) :
    ¬ Collinear ℝ (Set.range (pos c')) := by
  intro hcol
  obtain ⟨w, hw⟩ := (collinear_iff_of_mem (p₀ := pos c' m) (Set.mem_range_self m)).1 hcol
  obtain ⟨x, hx⟩ := hw _ (Set.mem_range_self a)
  obtain ⟨y, hy⟩ := hw _ (Set.mem_range_self b)
  rw [hc, hc, hm] at hx hy
  have x0 := congrArg (fun p : P => p 0) hx
  have x1 := congrArg (fun p : P => p 1) hx
  have y0 := congrArg (fun p : P => p 0) hy
  have y1 := congrArg (fun p : P => p 1) hy
  simp [perpCW] at x0 x1 y0 y1
  have h2 := sq_pos_of_up hv
  have hx0 : (s a - s m) * v 0 + r a * v 1 = x * w 0 := by linarith
  have hx1 : (s a - s m) * v 1 - r a * v 0 = x * w 1 := by linarith
  have hy0 : (s b - s m) * v 0 + r b * v 1 = y * w 0 := by linarith
  have hy1 : (s b - s m) * v 1 - r b * v 0 = y * w 1 := by linarith
  have h3 : ((s m - s a) * r b + (s b - s m) * r a) * (v 0 * v 0 + v 1 * v 1) = 0 := by
    have e : ((s a - s m) * v 0 + r a * v 1) * ((s b - s m) * v 1 - r b * v 0) -
        ((s a - s m) * v 1 - r a * v 0) * ((s b - s m) * v 0 + r b * v 1) = 0 := by
      rw [hx0, hx1, hy0, hy1]; ring
    linear_combination e
  have h4 : 0 < (s m - s a) * r b + (s b - s m) * r a := by
    rcases hab with h5 | h5
    · linarith [mul_nonneg (sub_pos.2 ham).le hb, mul_pos (sub_pos.2 hmb) h5]
    · linarith [mul_pos (sub_pos.2 ham) h5, mul_nonneg (sub_pos.2 hmb).le ha]
  exact (mul_pos h4 h2).ne' h3

/-- Distinct collinear robots, at least two, stand on a line that points up. -/
theorem exists_onLine (hc : Function.Injective (pos c)) (hcol : Collinear ℝ (Set.range (pos c)))
    {i₀ i₁ : Fin k} (h01 : i₀ ≠ i₁) : ∃ (o v : P) (s : Fin k → ℝ), OnLine c o v s := by
  obtain ⟨o, w, hw⟩ := (collinear_iff_exists_forall_eq_smul_vadd (k := ℝ) _).1 hcol
  have hw' : ∀ i, ∃ x : ℝ, pos c i = x • w + o := fun i => hw _ (Set.mem_range_self i)
  choose s hs using hw'
  have hinj : Function.Injective s := fun i j h => hc (by rw [hs, hs, h])
  have hw0 : ¬ (w 0 = 0 ∧ w 1 = 0) := by
    rintro ⟨h0, h1⟩
    have hz : w = 0 := pt_ext h0 h1
    exact h01 (hc (by rw [hs, hs, hz, smul_zero, smul_zero]))
  by_cases hup : LexLt 0 w
  · exact ⟨o, w, s, hup, fun i => by rw [hs, add_comm], hinj⟩
  · refine ⟨o, -w, fun i => -s i, ?_, fun i => ?_, fun i j h => hinj (neg_injective h)⟩
    · unfold LexLt at hup ⊢
      simp only [PiLp.zero_apply, PiLp.neg_apply] at hup ⊢
      push Not at hup
      obtain ⟨h0, h1⟩ := hup
      rcases h0.lt_or_eq with h2 | h2
      · exact Or.inl (by linarith)
      · refine Or.inr ⟨by rw [h2, neg_zero], ?_⟩
        rcases (h1 h2.symm).lt_or_eq with h3 | h3
        · linarith
        · exact absurd ⟨h2, h3⟩ hw0
    · rw [hs]; module

end TwoLine

open TwoLine in
/-- **O2, collinear start**, for the repaired program (ours; after Lemma 5.1, p. 43): from a
collinear start of at least three robots the invariant holds after finitely many rounds, without a
collision before.  At most one robot crashes, possibly an end of the line. -/
theorem line_stmt : LineStmt := by
  classical
  intro k R hk hcol
  obtain ⟨o, v, s, h⟩ := exists_onLine R.start_inj hcol
    (i₀ := ⟨0, by omega⟩) (i₁ := ⟨1, by omega⟩) (by simp)
  have hne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  obtain ⟨a, -, ha⟩ := Finset.exists_min_image Finset.univ s hne
  obtain ⟨b, -, hb⟩ := Finset.exists_max_image Finset.univ s hne
  have ha' : ∀ l, l ≠ a → s a < s l := fun l hl =>
    lt_of_le_of_ne (ha l (Finset.mem_univ _)) fun e => hl (h.inj e).symm
  have hb' : ∀ l, l ≠ b → s l < s b := fun l hl =>
    lt_of_le_of_ne (hb l (Finset.mem_univ _)) fun e => hl (h.inj e)
  -- a robot between the ends
  obtain ⟨m, hm⟩ : ∃ m, m ∉ ({a, b} : Finset (Fin k)) := by
    by_contra hall
    push Not at hall
    have h1 : (Finset.univ : Finset (Fin k)).card ≤ ({a, b} : Finset (Fin k)).card :=
      Finset.card_le_card fun x _ => hall x
    have h2 := Finset.card_le_two (a := a) (b := b)
    rw [Finset.card_univ, Fintype.card_fin] at h1
    omega
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
  have hab : a ≠ b := by
    rintro rfl
    exact lt_asymm (ha' m hm.1) (hb' m hm.1)
  -- an end acts in some round
  have hex : ∃ t, a ∈ R.live t ∨ b ∈ R.live t := by
    by_cases hac : a ∈ R.crashed
    · have hbc : b ∉ R.crashed := fun hbc => hab (R.one hac hbc)
      obtain ⟨t, -, ht⟩ := R.fair b hbc 0
      exact ⟨t, Or.inr ht⟩
    · obtain ⟨t, -, ht⟩ := R.fair a hac 0
      exact ⟨t, Or.inl ht⟩
  have hinner : ∀ i, i ≠ a → i ≠ b → act (R.conf 0) i = R.conf 0 i := fun i hia hib =>
    act_mid h (ha' i hia) (hb' i hib)
  -- until then nothing changes
  have hsame : ∀ t, t ≤ Nat.find hex → R.conf t = R.conf 0 := by
    intro t
    induction t with
    | zero => intro _; rfl
    | succ t ih =>
      intro ht
      have h0 := ih (by omega)
      have hnot := Nat.find_min hex (show t < Nat.find hex by omega)
      push Not at hnot
      funext i
      by_cases hi : i ∈ R.live t
      · rw [R.acts t i hi, h0]
        exact hinner i (fun e => hnot.1 (e ▸ hi)) (fun e => hnot.2 (e ▸ hi))
      · rw [R.rests t i hi, h0]
  have hfind := Nat.find_spec hex
  set T := Nat.find hex with hT
  have hTs := hsame T le_rfl
  -- the first round in which an end acts
  have hstep : ∀ i, ∃ r : ℝ, R.conf (T + 1) i = (pos (R.conf 0) i + r • perpCW v, cOff) ∧
      0 ≤ r ∧ ((i = a ∨ i = b) → i ∈ R.live T → 0 < r) ∧ (i ≠ a → i ≠ b → r = 0) := by
    intro i
    have hstay : R.conf 0 i = (pos (R.conf 0) i + (0 : ℝ) • perpCW v, cOff) := by
      rw [zero_smul, add_zero, ← R.start_off i]
      rfl
    by_cases hi : i ∈ R.live T
    · by_cases hia : i = a
      · subst hia
        obtain ⟨r, hr, he⟩ := act_low h hm.1 ha'
        exact ⟨r, by rw [R.acts T i hi, hTs, he, R.start_off], hr.le, fun _ _ => hr,
          fun h1 => absurd rfl h1⟩
      · by_cases hib : i = b
        · subst hib
          obtain ⟨r, hr, he⟩ := act_high h hm.2 hb'
          exact ⟨r, by rw [R.acts T i hi, hTs, he, R.start_off], hr.le, fun _ _ => hr,
            fun _ h1 => absurd rfl h1⟩
        · refine ⟨0, ?_, le_rfl, fun h1 => absurd h1 (by tauto), fun _ _ => rfl⟩
          rw [R.acts T i hi, hTs, hinner i hia hib]
          exact hstay
    · refine ⟨0, ?_, le_rfl, fun _ h1 => absurd h1 hi, fun _ _ => rfl⟩
      rw [R.rests T i hi, hTs]
      exact hstay
  choose r hr hr0 hrend hrmid using hstep
  have hpos : ∀ i, pos (R.conf (T + 1)) i = o + s i • v + r i • perpCW v := by
    intro i
    rw [← h.at_ i]
    exact congrArg Prod.fst (hr i)
  have hoff : ∀ i, (R.conf (T + 1) i).2 = cOff := fun i => congrArg Prod.snd (hr i)
  have hinj := lifted_injective h.up h.inj hpos
  have hng : ∀ i, (R.conf (T + 1) i).2 ≠ cGreen := fun i => by
    rw [hoff i]; simp [cOff, cGreen]
  refine ⟨T + 1, fun t ht => ?_, hinj, ?_, fun i hi => absurd (hoff i) hi,
    fun i _ _ hi => absurd hi (hng i), fun i _ _ hi => absurd hi (hng i)⟩
  · rcases Nat.lt_or_ge T t with h1 | h1
    · rw [show t = T + 1 by omega]
      exact hinj
    · rw [hsame t h1]
      exact R.start_inj
  · exact lifted_nonflat h.up hpos (ha' m hm.1) (hb' m hm.2) (hrmid m hm.1 hm.2) (hr0 a) (hr0 b)
      (hfind.imp (hrend a (Or.inl rfl)) (hrend b (Or.inr rfl)))

end MobilityMatters.Survey.MutualVisibility.Crash.Aljohani2018Faults.ProgramTwo
