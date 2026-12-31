module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Tactic

/-!
# Near-gathering, ASYNC, one common axis: one move of Figure 2

Hub task 6836.  Plane geometry of one move of the protocol of [Pagli2015Near] (Figure 2, p. 10), in
coordinates relative to the robot that looks, with `V = 1` and `0 < ρ ≤ 1/4`.  No runs and no engine.
Only the direction `x` is treated; `y` follows by the exchange of the coordinates (Observation 4, p. 12).

| source | Lean name | status |
|---|---|---|
| Figure 2, p. 10: `R`, `H1`, `p1`, `s1` | `InR`, `InH`, `corner`, `leftEnd` | DEFINED |
| Figure 2, p. 10: `dp.x`, `dp.y` before the last line | `reach`, `reachY` | DEFINED |
| Lemma 1, p. 14 (awareness is kept), for one move to the right | `aware_right` | PROVED |
| the case of Lemma 4, p. 19, for two moves to the right | `disjoint_right` | PROVED |
| Lemmas 2 and 3 | none | NOT STATED (not needed, see `Runs.lean`) |

`cap ρ u` is the bound that one visible robot at `u` puts on `dp.x`, so that `dp.x` is one minimum over
the visible robots.  The stop test plays no part in this file.
-/

@[expose] public section

namespace MobilityMatters.Survey.NearGathering.OneAxis

noncomputable section

/-! ## The region `R`, the halt zone and the reach of a move -/

/-- The region `R = D₁ ∩ S` of Figure 2, around the observing robot. -/
def InR (ρ : ℝ) (u : ℝ × ℝ) : Prop :=
  |u.1| ≤ 1 - ρ ∧ |u.2| ≤ 1 - ρ ∧ u.1 ^ 2 + u.2 ^ 2 ≤ (1 - ρ / 2) ^ 2

/-- The `x`-coordinate of the point `p₁` of Figure 2. -/
def corner (ρ : ℝ) : ℝ := -√((1 - ρ / 2) ^ 2 - (1 - ρ) ^ 2)

/-- The halt zone `H₁` of Figure 2. -/
def InH (ρ : ℝ) (u : ℝ × ℝ) : Prop :=
  InR ρ u ∧ (1 - ρ) ^ 2 < u.1 ^ 2 + u.2 ^ 2 ∧ 0 < u.2 ∧ u.1 ≤ 0 ∧ u.1 < corner ρ

/-- The `x`-coordinate of the leftmost point `s₁` of `R \ H₁` at height `y`. -/
def leftEnd (ρ y : ℝ) : ℝ :=
  if y ≤ 0 then max (-(1 - ρ)) (-√((1 - ρ / 2) ^ 2 - y ^ 2))
  else min (corner ρ) (-√((1 - ρ) ^ 2 - y ^ 2))

open scoped Classical in
/-- The bound that one visible robot at `u` puts on `dp.x`. -/
def cap (ρ : ℝ) (u : ℝ × ℝ) : ℝ :=
  min (if 0 < u.1 ∧ u.2 ≤ 0 then u.1 else ρ / 2)
    (if InR ρ u then (if InH ρ u then 0 else u.1 - leftEnd ρ u.2) else ρ / 2)

/-- The value `dp.x` of Figure 2 before the last line, for the visible robots `Z`. -/
def reach (ρ : ℝ) (Z : Finset (ℝ × ℝ)) : ℝ :=
  min (min (ρ / 2) ((insert 0 Z).sup' (Finset.insert_nonempty _ _) Prod.fst))
    ((insert 0 Z).inf' (Finset.insert_nonempty _ _) (cap ρ))

/-- The value `dp.y` of Figure 2 before the last line. -/
def reachY (ρ : ℝ) (Z : Finset (ℝ × ℝ)) : ℝ := reach ρ (Z.image Prod.swap)

variable {ρ : ℝ}

theorem InR.swap {u : ℝ × ℝ} (h : InR ρ u) : InR ρ u.swap :=
  ⟨h.2.1, h.1, by have := h.2.2; simp only [Prod.fst_swap, Prod.snd_swap]; linarith⟩

theorem InR.neg {u : ℝ × ℝ} (h : InR ρ u) : InR ρ (-u) := by
  obtain ⟨h1, h2, h3⟩ := h
  exact ⟨by simpa using h1, by simpa using h2, by simpa using h3⟩

theorem InR.symm {p q : ℝ × ℝ} (h : InR ρ (p - q)) : InR ρ (q - p) := by
  simpa using h.neg

theorem corner_sq (h0 : 0 < ρ) (h1 : ρ ≤ 1 / 4) :
    corner ρ ^ 2 = (1 - ρ / 2) ^ 2 - (1 - ρ) ^ 2 := by
  rw [corner, neg_sq, Real.sq_sqrt]; nlinarith

theorem corner_le (h0 : 0 < ρ) (h1 : ρ ≤ 1 / 4) : corner ρ ≤ -ρ := by
  rw [corner, neg_le_neg_iff]
  exact Real.le_sqrt_of_sq_le (by nlinarith)

theorem le_corner (h0 : 0 < ρ) (h1 : ρ ≤ 1 / 4) : -(1 - ρ) ≤ corner ρ := by
  rw [corner, neg_le_neg_iff]
  exact Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩

theorem leftEnd_le (h0 : 0 < ρ) (h1 : ρ ≤ 1 / 4) {y : ℝ} (hy : |y| ≤ 1 - ρ) :
    leftEnd ρ y ≤ corner ρ := by
  have hy2 : y ^ 2 ≤ (1 - ρ) ^ 2 := sq_le_sq' (abs_le.1 hy).1 (abs_le.1 hy).2
  unfold leftEnd
  split_ifs
  · refine max_le (le_corner h0 h1) ?_
    rw [corner, neg_le_neg_iff]
    exact Real.sqrt_le_sqrt (by linarith)
  · exact min_le_left _ _

/-- What a point of `R` right of `leftEnd` satisfies. -/
theorem leftEnd_spec (h0 : 0 < ρ) (h1 : ρ ≤ 1 / 4) {x y : ℝ} (hy : |y| ≤ 1 - ρ)
    (hx : leftEnd ρ y ≤ x) (hx0 : x ≤ 0) :
    -(1 - ρ) ≤ x ∧ x ^ 2 + y ^ 2 ≤ (1 - ρ / 2) ^ 2 ∧
      (0 < y → corner ρ ≤ x ∨ x ^ 2 + y ^ 2 ≤ (1 - ρ) ^ 2) := by
  have hy2 : y ^ 2 ≤ (1 - ρ) ^ 2 := sq_le_sq' (abs_le.1 hy).1 (abs_le.1 hy).2
  have hr : (1 - ρ) ^ 2 ≤ (1 - ρ / 2) ^ 2 := by nlinarith
  have key : ∀ a : ℝ, 0 ≤ a → -√a ≤ x → x ^ 2 ≤ a := by
    intro a ha h
    have := Real.sq_sqrt ha
    nlinarith [Real.sqrt_nonneg a]
  unfold leftEnd at hx
  split_ifs at hx with h
  · obtain ⟨ha, hb⟩ := max_le_iff.1 hx
    exact ⟨ha, by linarith [key _ (by linarith) hb], fun h' => absurd h' (not_lt.2 h)⟩
  · rcases min_le_iff.1 hx with ha | ha
    · have := key _ (by linarith) (show -√((1 - ρ / 2) ^ 2 - (1 - ρ) ^ 2) ≤ x from ha)
      exact ⟨(le_corner h0 h1).trans ha, by linarith, fun _ => Or.inl ha⟩
    · have := key _ (by linarith) ha
      exact ⟨by nlinarith [sq_nonneg y], by linarith, fun _ => Or.inr (by linarith)⟩

theorem le_of_notInH (h0 : 0 < ρ) (h1 : ρ ≤ 1 / 4) {u : ℝ × ℝ} (h : InR ρ u) (hn : ¬ InH ρ u) :
    leftEnd ρ u.2 ≤ u.1 := by
  obtain ⟨hx, hy, hs⟩ := h
  have hc := leftEnd_le h0 h1 hy
  rcases le_or_gt (corner ρ) u.1 with hcu | hcu
  · exact hc.trans hcu
  have hc0 := corner_le h0 h1
  have key : ∀ a : ℝ, u.1 ^ 2 ≤ a → -√a ≤ u.1 := by
    intro a h
    have := Real.abs_le_sqrt h
    linarith [(abs_le.1 this).1]
  unfold leftEnd
  split_ifs with h
  · exact max_le (abs_le.1 hx).1 (key _ (by linarith))
  · refine (min_le_right _ _).trans (key _ ?_)
    by_contra hcon
    exact hn ⟨⟨hx, hy, hs⟩, by linarith, not_le.1 h, by linarith, hcu⟩

theorem cap_nonneg (h0 : 0 < ρ) (h1 : ρ ≤ 1 / 4) (u : ℝ × ℝ) : 0 ≤ cap ρ u := by
  unfold cap
  refine le_min ?_ ?_
  · split_ifs with h
    · exact h.1.le
    · linarith
  · split_ifs with h h'
    · exact le_rfl
    · linarith [le_of_notInH h0 h1 h h']
    · linarith

/-- Rule 2: a robot right of and not above the observer bounds the move. -/
theorem cap_le_fst {u : ℝ × ℝ} (h1 : 0 < u.1) (h2 : u.2 ≤ 0) : cap ρ u ≤ u.1 := by
  unfold cap
  rw [ite_eq_left ⟨h1, h2⟩]
  exact min_le_left _ _

/-- Rules 4 and 5: a robot in `R` is not in the halt zone, or there is no move. -/
theorem le_cap_inR {u : ℝ × ℝ} {d : ℝ} (hd : 0 < d) (hR : InR ρ u) (h : d ≤ cap ρ u) :
    ¬ InH ρ u ∧ leftEnd ρ u.2 ≤ u.1 - d := by
  have h' := h.trans (min_le_right _ _)
  rw [ite_eq_left hR] at h'
  split_ifs at h' with hH
  · linarith
  · exact ⟨hH, by linarith⟩

/-- A robot that bounds the move by less than `c ≤ ρ/2` is right of the observer, within `c`, and
not above it, or it is far to the left. -/
theorem of_cap_lt (h0 : 0 < ρ) (h1 : ρ ≤ 1 / 4) {u : ℝ × ℝ} {c : ℝ} (hc : c ≤ ρ / 2)
    (h : cap ρ u < c) : (0 < u.1 ∧ u.2 ≤ 0 ∧ u.1 < c) ∨ (InR ρ u ∧ u.1 < -(ρ / 2)) := by
  unfold cap at h
  rcases min_lt_iff.1 h with h | h
  · split_ifs at h with h'
    · exact Or.inl ⟨h'.1, h'.2, h⟩
    · linarith
  · split_ifs at h with hR hH
    · exact Or.inr ⟨hR, by linarith [hH.2.2.2.2, corner_le h0 h1]⟩
    · exact Or.inr ⟨hR, by linarith [leftEnd_le h0 h1 hR.2.1, corner_le h0 h1]⟩
    · linarith

theorem reach_le_half (Z : Finset (ℝ × ℝ)) : reach ρ Z ≤ ρ / 2 :=
  (min_le_left _ _).trans (min_le_left _ _)

theorem reach_le_cap {Z : Finset (ℝ × ℝ)} {u : ℝ × ℝ} (hu : u ∈ Z) : reach ρ Z ≤ cap ρ u :=
  (min_le_right _ _).trans (Finset.inf'_le _ (Finset.mem_insert_of_mem hu))

theorem reach_nonneg (h0 : 0 < ρ) (h1 : ρ ≤ 1 / 4) (Z : Finset (ℝ × ℝ)) : 0 ≤ reach ρ Z := by
  refine le_min (le_min (by linarith) ?_) (Finset.le_inf' _ _ fun u _ => cap_nonneg h0 h1 u)
  exact Finset.le_sup' Prod.fst (Finset.mem_insert_self (0 : ℝ × ℝ) Z)

/-- Rule 3: no move goes beyond the rightmost visible robot. -/
theorem reach_le_fst (Z : Finset (ℝ × ℝ)) (hZ : (0 : ℝ × ℝ) ∈ Z) : ∃ u ∈ Z, reach ρ Z ≤ u.1 := by
  obtain ⟨u, hu, h⟩ := Finset.exists_mem_eq_sup' (Finset.insert_nonempty 0 Z)
    (Prod.fst : ℝ × ℝ → ℝ)
  rw [Finset.insert_eq_of_mem hZ] at hu
  exact ⟨u, hu, h ▸ (min_le_left _ _).trans (min_le_right _ _)⟩

/-- If a move is short although some robot is far to the right, a visible robot blocks it. -/
theorem exists_cap_lt {Z : Finset (ℝ × ℝ)} (hZ : (0 : ℝ × ℝ) ∈ Z) {c : ℝ} (hc : c ≤ ρ / 2)
    (hs : ∃ u ∈ Z, c ≤ u.1) (h : reach ρ Z < c) : ∃ u ∈ Z, cap ρ u < c := by
  unfold reach at h
  rcases min_lt_iff.1 h with h | h
  · obtain ⟨u, hu, hcu⟩ := hs
    rcases min_lt_iff.1 h with h | h
    · linarith
    · have := Finset.le_sup' (Prod.fst : ℝ × ℝ → ℝ) (Finset.mem_insert_of_mem (b := (0 : ℝ × ℝ)) hu)
      linarith
  · obtain ⟨u, hu, hcu⟩ := (Finset.inf'_lt_iff _).1 h
    rw [Finset.insert_eq_of_mem hZ] at hu
    exact ⟨u, hu, hcu⟩

/-! ## Lemma 1: awareness -/

/-- A pending move: to the right or upwards, of length at most `ρ/4`. -/
structure Pend (ρ : ℝ) (p q : ℝ × ℝ) : Prop where
  fst : p.1 ≤ q.1
  snd : p.2 ≤ q.2
  axis : q.1 = p.1 ∨ q.2 = p.2
  short1 : q.1 - p.1 ≤ ρ / 4
  short2 : q.2 - p.2 ≤ ρ / 4

theorem Pend.swap {p q : ℝ × ℝ} (h : Pend ρ p q) : Pend ρ p.swap q.swap :=
  ⟨h.snd, h.fst, h.axis.symm, h.short2, h.short1⟩

/-- `R` is convex along a pending move. -/
theorem inR_between {p q r s : ℝ × ℝ} (ha : q.1 = p.1 ∨ q.2 = p.2) (hp : InR ρ (p - s))
    (hq : InR ρ (q - s)) (h1 : p.1 ≤ r.1) (h1' : r.1 ≤ q.1) (h2 : p.2 ≤ r.2) (h2' : r.2 ≤ q.2) :
    InR ρ (r - s) := by
  obtain ⟨a1, a2, a3⟩ := hp
  obtain ⟨b1, b2, b3⟩ := hq
  simp only [InR, Prod.fst_sub, Prod.snd_sub, abs_le] at *
  refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ?_⟩
  rcases ha with ha | ha
  · have : r.1 = p.1 := le_antisymm (by linarith) h1
    rw [this]
    rcases le_total 0 (r.2 - s.2) with h | h <;> [rw [ha] at b3; skip] <;> nlinarith
  · have : r.2 = p.2 := le_antisymm (by linarith) h2
    rw [this]
    rcases le_total 0 (r.1 - s.1) with h | h <;> [rw [ha] at b3; skip] <;> nlinarith

/-- The norm bound of Lemma 1 when the aware robot moves upwards (Figures 4 and 5, p. 14). -/
theorem up_norm (h0 : 0 < ρ) (h1 : ρ ≤ 1 / 4) {x y y' e : ℝ} (hy2 : y' ^ 2 ≤ (1 - ρ) ^ 2)
    (b3 : x ^ 2 + y' ^ 2 ≤ (1 - ρ / 2) ^ 2) (he : 0 < e) (p2 : y ≤ y') (p4 : y' - y ≤ ρ / 4)
    (hy : |y| ≤ 1 - ρ) (hl : leftEnd ρ y ≤ x - 2 * e) (hA : -(1 - ρ) ≤ x - e)
    (hB : (x - e) ^ 2 + y ^ 2 ≤ (1 - ρ / 2) ^ 2) (he4 : e ≤ ρ / 4) :
    (x - e) ^ 2 + y' ^ 2 ≤ (1 - ρ / 2) ^ 2 := by
  have hr : (1 - ρ) ^ 2 + (ρ / 4) ^ 2 ≤ (1 - ρ / 2) ^ 2 := by clear * - h0 h1; nlinarith
  rcases le_total e x with h | h
  · have : (x - e) ^ 2 ≤ x ^ 2 := sq_le_sq' (by linarith) (by linarith)
    linarith
  rcases le_total 0 x with h' | h'
  · have : (x - e) ^ 2 ≤ (ρ / 4) ^ 2 := sq_le_sq' (by linarith) (by linarith)
    linarith
  rcases le_or_gt y 0 with hy0 | hy0
  · rcases le_or_gt y' 0 with hy0' | hy0'
    · have : y' ^ 2 ≤ (-y) ^ 2 := sq_le_sq' (by linarith) (by linarith)
      rw [neg_sq] at this
      linarith
    · have h5 : (x - e) ^ 2 ≤ (1 - ρ) ^ 2 := sq_le_sq' (by linarith) (by linarith)
      have h6 : y' ^ 2 ≤ (ρ / 4) ^ 2 := sq_le_sq' (by linarith) (by linarith)
      linarith
  · rcases le_or_gt (corner ρ) (x - e) with hk | hk
    · have : (x - e) ^ 2 ≤ (-corner ρ) ^ 2 := sq_le_sq' (by linarith) (by linarith)
      rw [neg_sq, corner_sq h0 h1] at this
      linarith
    · rcases (leftEnd_spec h0 h1 hy hl (by linarith)).2.2 hy0 with h3 | h3
      · linarith
      · have h4 : (x - e) ^ 2 ≤ (-(x - 2 * e)) ^ 2 := sq_le_sq' (by linarith) (by linarith)
        have h5 : y' ^ 2 ≤ (y + ρ / 4) ^ 2 := sq_le_sq' (by linarith) (by linarith)
        have h7 : y * ρ ≤ (1 - ρ) * ρ :=
          mul_le_mul_of_nonneg_right (le_trans (le_abs_self y) hy) h0.le
        have h8 : (1 - ρ) ^ 2 + (1 - ρ) * ρ / 2 + (ρ / 4) ^ 2 ≤ (1 - ρ / 2) ^ 2 := by
          clear * - h0 h1; nlinarith
        rw [neg_sq] at h4
        linarith [show (y + ρ / 4) ^ 2 = y ^ 2 + y * ρ / 2 + (ρ / 4) ^ 2 by ring]

/-- **Lemma 1** (p. 14) for a move to the right by `e`, half the reach or less: the position `s` and
the pending destination `s'` of an aware robot stay in `R`. -/
theorem aware_right (h0 : 0 < ρ) (h1 : ρ ≤ 1 / 4) {u u' : ℝ × ℝ} (hu : InR ρ u) (hu' : InR ρ u')
    (hp : Pend ρ u u') {e : ℝ} (he : 0 ≤ e) (hc : 2 * e ≤ cap ρ u) (he4 : e ≤ ρ / 4) :
    InR ρ (u - (e, 0)) ∧ InR ρ (u' - (e, 0)) := by
  rcases he.eq_or_lt with rfl | he
  · have : ((0 : ℝ), (0 : ℝ)) = 0 := rfl
    rw [this, sub_zero, sub_zero]; exact ⟨hu, hu'⟩
  obtain ⟨-, hl⟩ := le_cap_inR (by linarith) hu hc
  obtain ⟨p1, p2, pa, p3, p4⟩ := hp
  obtain ⟨a1, a2, a3⟩ := hu
  obtain ⟨b1, b2, b3⟩ := hu'
  obtain ⟨x, y⟩ := u
  obtain ⟨x', y'⟩ := u'
  have hc2 := corner_sq h0 h1
  have hc0 := corner_le h0 h1
  simp only at *
  have hy := a2
  have hy' := b2
  rw [abs_le] at a1 a2 b1 b2
  have hy2 : y' ^ 2 ≤ (1 - ρ) ^ 2 := sq_le_sq' b2.1 b2.2
  -- the fibre at the height of `u`
  have hA : -(1 - ρ) ≤ x - e ∧ (x - e) ^ 2 + y ^ 2 ≤ (1 - ρ / 2) ^ 2 := by
    rcases le_total 0 (x - e) with h | h
    · exact ⟨by linarith, by nlinarith⟩
    · have := leftEnd_spec h0 h1 hy (x := x - e) (by linarith) h
      exact ⟨this.1, this.2.1⟩
  have hfirst : InR ρ ((x, y) - (e, 0)) := by
    refine ⟨abs_le.2 ⟨?_, ?_⟩, abs_le.2 ⟨?_, ?_⟩, ?_⟩ <;>
      simp only [Prod.mk_sub_mk, sub_zero] <;> linarith [hA.1, hA.2]
  refine ⟨hfirst, ?_⟩
  rcases pa with pa | pa
  · subst pa
    refine ⟨abs_le.2 ⟨?_, ?_⟩, abs_le.2 ⟨?_, ?_⟩, ?_⟩ <;>
      simp only [Prod.mk_sub_mk, sub_zero] <;> try linarith [hA.1]
    exact up_norm h0 h1 hy2 b3 he p2 p4 hy hl hA.1 hA.2 he4
  · subst pa
    refine inR_between (p := (x, y') - (e, 0)) (q := (x', y')) (s := 0) (Or.inr ?_) ?_ ?_ ?_ ?_ ?_ ?_
      |> fun h => by simpa using h
    all_goals try simp only [Prod.mk_sub_mk, sub_zero]
    all_goals try linarith
    · simpa using hfirst
    · exact ⟨abs_le.2 b1, hy', b3⟩

/-! ## Rule 2: pending moves stay disjoint -/

/-- **The step of Lemma 4** (p. 19): the new move to the right does not meet the pending move
`s → s'` of another robot, if the observer did not stand on it.  Coordinates relative to the
observer. -/
theorem disjoint_right {u u' : ℝ × ℝ} {d e : ℝ} (hd : 2 * e ≤ d)
    (hc : 0 < u.1 → u.1 ≤ e → u.2 ≤ 0 → d ≤ u.1)
    (hn : ¬ (u.1 ≤ 0 ∧ 0 ≤ u'.1 ∧ u.2 ≤ 0 ∧ 0 ≤ u'.2)) {t : ℝ} (ht : 0 ≤ t) (hte : t ≤ e)
    (h1 : u.1 ≤ t) (h1' : t ≤ u'.1) (h2 : u.2 ≤ 0) (h2' : 0 ≤ u'.2) : False := by
  rcases le_or_gt u.1 0 with h | h
  · exact hn ⟨h, by linarith, h2, h2'⟩
  · have := hc h (by linarith) h2
    linarith

end

end MobilityMatters.Survey.NearGathering.OneAxis
