module

public import MobilityMatters.Survey.PatternFormation.BoseFat.TwoPhaseTwoRule
public import MobilityMatters.Survey.PatternFormation.BoseFat.TwoPairProgress

@[expose] public section

/-!
# [Bose2020Fat] Phase 2 for the repaired program: step and progress of the `switchOff` robot

Hub task 6976 (piece of 6931).  The rule `phaseTwoRule` is our own (`BoseFat/TwoPhaseTwoRule`), not
the printed Algorithm 3; no survey row is booked here.

*Step.*  Only the `switchOff` robot `e` moves.  Its ways keep distance `2` from everybody: along the
axis up to distance `pairGap` from the eyes, vertically away from its mate or from the axis, and
horizontally at height difference at least `4`.

*Progress.*  Everybody sees to it once that no robot is `ready` or `symmetry`.  Then every cycle of `e`
gains height `1` away from its mate or the axis (`Origin.mid`), after at most finitely many cycles along
the axis; so `e` gets clear and stays clear.  From then on the number of lit robots plus the rank of the
column of `e` never grows and always drops again: a move of `e` lowers the rank, and if `e` only waits,
the robot it waits for sees it and turns `off`.

| Source | Lean declarations | Status |
| --- | --- | --- |
| obligation 6 of `TwoPhaseTwoRule` (ours; cf. Bose2020Fat Thm 6 pp.14-15) | `switchStep` | PROVED (CONDITIONAL: `SwitchLook`, the *Look* table, task 6974) |
| obligation 9 of `TwoPhaseTwoRule` (ours; cf. Bose2020Fat Thm 6 pp.14-15) | `switchProgress` | PROVED (CONDITIONAL: `SwitchLook`, the *Look* table, task 6974) |
-/

namespace MobilityMatters.Survey.PatternFormation.BoseFat.Two

open MobilityMatters.Common MobilityMatters.Plane
open MobilityMatters.Assemble.Plane MobilityMatters.Assemble.PlaneEvents
open MobilityMatters.Assemble.Plane.OpaqueEventAbs MobilityMatters.Assemble.Plane.FatEventAbs
open Classical

noncomputable section

/-- The height from which the `switchOff` robot moves away: that of its mate, or the axis. -/
def Origin.mid {n : ℕ} (h : Config n) : Origin n → ℝ
  | .mate f => h f 0
  | .axis _ _ L _ => L

/-! ## One event, read on one robot -/

private theorem unit_mul {a b : ℝ} (ha : a ≤ 1) (b0 : 0 ≤ b) (b1 : b ≤ 1) : a * b ≤ 1 := by
  nlinarith [mul_le_mul_of_nonneg_right ha b0]

/-- One event moves a robot towards its held destination. -/
private theorem event_pos {n : ℕ} {rule : Rule n} {g : GS n (Fin 10)} (hf : Fresh g)
    (fr : Fin n → Frame) (tr : Fin n → ℝ) (ev : Ev n P) (i : Fin n) :
    ∃ c : ℝ, 0 ≤ c ∧ c ≤ 1 ∧ ∀ k, (eventTwo rule g fr tr ev).pos i k =
      g.pos i k + c * (heldDest rule g i k - g.pos i k) := by
  have h0 : (eventTwo rule g fr tr ev).pos i = g.pos i → ∃ c : ℝ, 0 ≤ c ∧ c ≤ 1 ∧
      ∀ k, (eventTwo rule g fr tr ev).pos i k =
        g.pos i k + c * (heldDest rule g i k - g.pos i k) := fun h =>
    ⟨0, le_rfl, zero_le_one, fun k => by rw [h]; ring⟩
  rcases event_cases rule hf fr tr ev with he | ⟨j, ho, hj⟩
  · exact h0 (by rw [he])
  · by_cases hij : i = j
    · subst hij
      rcases hj with ⟨-, a1, -⟩ | ⟨-, -, a3, a4⟩
      · exact h0 a1
      · obtain ⟨u, u0, u1, hu⟩ := mem_segment_coord a3
        obtain ⟨w, w0, w1, hw⟩ := mem_segment_coord a4
        exact ⟨w * u, mul_nonneg w0 u0, unit_mul w1 u0 u1, fun k => by rw [hw k, hu k]; ring⟩
    · exact h0 (ho i hij).1

/-- One event keeps a light or sets the held one. -/
private theorem event_light {n : ℕ} {rule : Rule n} {g : GS n (Fin 10)} (hf : Fresh g)
    (fr : Fin n → Frame) (tr : Fin n → ℝ) (ev : Ev n P) (i : Fin n) :
    (eventTwo rule g fr tr ev).lt i = g.lt i ∨
      (eventTwo rule g fr tr ev).lt i = heldLight rule g i := by
  rcases event_cases rule hf fr tr ev with he | ⟨j, ho, hj⟩
  · exact Or.inl (by rw [he])
  · by_cases hij : i = j
    · subst hij
      rcases hj with ⟨-, -, a2, -⟩ | ⟨a1, -⟩
      exacts [Or.inl a2, Or.inr a1]
    · exact Or.inl (ho i hij).2.1

/-- A robot that holds no move and does not take a *Look* with a move holds no move afterwards. -/
private theorem event_rest {n : ℕ} {rule : Rule n} {g : GS n (Fin 10)} (hf : Fresh g)
    (fr : Fin n → Frame) (tr : Fin n → ℝ) (ev : Ev n P) (i : Fin n)
    (hd : heldDest rule g i = g.pos i)
    (hl : g.ph i = .idle → ev = .look i → lookDest rule (fr i) g i = g.pos i) :
    (eventTwo rule g fr tr ev).pos i = g.pos i ∧
      heldDest rule (eventTwo rule g fr tr ev) i = g.pos i := by
  by_cases he : g.ph i = .idle ∧ ev = .look i
  · obtain ⟨h1, rfl⟩ := he
    have e1 : eventTwo rule g fr tr (.look i) =
        { g with ph := Function.update g.ph i (.looked (fr i) (tr i) (cur g)) } := by
      simp [eventTwo, gstep, h1]
    rw [e1]
    refine ⟨rfl, ?_⟩
    rw [← hl h1 rfl]; simp [heldDest, lookDest]
  · rcases event_cases rule hf fr tr ev with h | ⟨j, ho, hj⟩
    · rw [h]; exact ⟨rfl, hd⟩
    · by_cases hij : i = j
      · subst hij
        rcases hj with ⟨a0, a1, -, -, -⟩ | ⟨-, -, a3, a4⟩
        · refine ⟨a1, ?_⟩
          have hev : ev ≠ .look i := fun h => he ⟨a0, h⟩
          have hp : (eventTwo rule g fr tr ev).ph i = .idle := by
            rcases ev with _ | k | k | ⟨k, q⟩ | k
            · exact a0
            · have hk : i ≠ k := fun h => hev (h ▸ rfl)
              simp only [eventTwo, gstep]
              split <;> simp [Function.update_of_ne hk, a0]
            all_goals
              by_cases hk : i = k
              · subst hk; simp [eventTwo, gstep, a0]
              · simp only [eventTwo, gstep]
                split <;> (try split_ifs) <;> simp [Function.update_of_ne hk, a0]
          simp only [heldDest, hp]; exact a1
        · rw [hd, segment_same, Set.mem_singleton_iff] at a3
          rw [a3, segment_same, Set.mem_singleton_iff] at a4
          exact ⟨a4, a3⟩
      · exact ⟨(ho i hij).1, (ho i hij).2.2.2.trans hd⟩

/-! ## The ways of the `switchOff` robot -/

private theorem lit_clash {x a b : Fin 10} (h1 : x = a) (h2 : x = b)
    (h : a ≠ b := by decide) : False := h (h1.symm.trans h2)

private theorem abs_away {a b : ℝ} (h : (0 ≤ a ∧ a ≤ b) ∨ (a ≤ 0 ∧ b ≤ a)) : |a| ≤ |b| := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [abs_of_nonneg h1, abs_of_nonneg (h1.trans h2)]; exact h2
  · rw [abs_of_nonpos h1, abs_of_nonpos (h2.trans h1)]; linarith

/-- The `switchOff` robot never moves to the right. -/
private theorem SwitchInv.dest_left {n : ℕ} {F : Multiset P} {rule : Rule n} {h : Config n}
    {e : Fin n} {X : ℝ} {o : Origin n} {g : GS n (Fin 10)} (I : SwitchInv F rule h e X o g) :
    heldDest rule g e 1 ≤ g.pos e 1 := by
  rcases I.stage with ⟨-, h1, -⟩ | ⟨-, ⟨-, -, -, h1⟩ | h1⟩
  · rw [h1]
  · exact h1
  · cases o with
    | mate f => exact (h1.2.1.trans h1.1.symm).le
    | axis a b L Y =>
      rcases h1 with ⟨-, -, -, h1, -⟩ | ⟨h1, h2, -⟩
      exacts [h1, (h2.trans h1.symm).le]

/-- The `switchOff` robot moves away from `Origin.mid`. -/
private theorem SwitchInv.away {n : ℕ} {F : Multiset P} {rule : Rule n} {h : Config n}
    {e : Fin n} {X : ℝ} {o : Origin n} {g : GS n (Fin 10)} (I : SwitchInv F rule h e X o g)
    {c : ℝ} (hc : 0 ≤ c) : |g.pos e 0 - o.mid h| ≤
      |g.pos e 0 + c * (heldDest rule g e 0 - g.pos e 0) - o.mid h| := by
  have h0 : heldDest rule g e 0 = g.pos e 0 → |g.pos e 0 - o.mid h| ≤
      |g.pos e 0 + c * (heldDest rule g e 0 - g.pos e 0) - o.mid h| := fun h => by
    rw [h, sub_self, mul_zero, add_zero]
  rcases I.stage with ⟨-, h1, -⟩ | ⟨-, ⟨-, -, h1, -⟩ | h1⟩
  · exact h0 (by rw [h1])
  · exact h0 h1
  · cases o with
    | mate f =>
      obtain ⟨-, -, h1⟩ := h1
      show |g.pos e 0 - h f 0| ≤ |g.pos e 0 + _ - h f 0|
      apply abs_away
      rcases h1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left; constructor <;> nlinarith [mul_nonneg hc (sub_nonneg.2 h2)]
      · right; constructor <;> nlinarith [mul_nonneg hc (sub_nonneg.2 h2)]
    | axis a b L Y =>
      rcases h1 with ⟨h1, h2, -⟩ | ⟨-, -, h1⟩
      · exact h0 (h2.trans h1.symm)
      · show |g.pos e 0 - L| ≤ |g.pos e 0 + _ - L|
        apply abs_away
        rcases h1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · left; constructor <;> nlinarith [mul_nonneg hc (sub_nonneg.2 h2)]
        · right; constructor <;> nlinarith [mul_nonneg hc (sub_nonneg.2 h2)]

/-- A clear `switchOff` robot stays clear on its way. -/
private theorem SwitchInv.stays_clear {n : ℕ} {F : Multiset P} {rule : Rule n} {h : Config n}
    {e : Fin n} {X : ℝ} {o : Origin n} {g : GS n (Fin 10)} (I : SwitchInv F rule h e X o g)
    (C : ClearOf h e (g.pos e 0)) {c : ℝ} (hc : 0 ≤ c) :
    ClearOf h e (g.pos e 0 + c * (heldDest rule g e 0 - g.pos e 0)) := by
  have h0 : heldDest rule g e 0 = g.pos e 0 →
      ClearOf h e (g.pos e 0 + c * (heldDest rule g e 0 - g.pos e 0)) := fun h => by
    rw [h, sub_self, mul_zero, add_zero]; exact C
  have up : ∀ j, j ≠ e → h j 0 ≤ g.pos e 0 → g.pos e 0 ≤ heldDest rule g e 0 →
      ClearOf h e (g.pos e 0 + c * (heldDest rule g e 0 - g.pos e 0)) := fun j hj h1 h2 => by
    rcases C with C | C
    · linarith [C j hj]
    · exact Or.inr fun i hi => by nlinarith [C i hi, mul_nonneg hc (sub_nonneg.2 h2)]
  have down : ∀ j, j ≠ e → g.pos e 0 ≤ h j 0 → heldDest rule g e 0 ≤ g.pos e 0 →
      ClearOf h e (g.pos e 0 + c * (heldDest rule g e 0 - g.pos e 0)) := fun j hj h1 h2 => by
    rcases C with C | C
    · exact Or.inl fun i hi => by nlinarith [C i hi, mul_nonneg hc (sub_nonneg.2 h2)]
    · linarith [C j hj]
  have hfit := I.fits
  rcases I.stage with ⟨-, h1, -⟩ | ⟨-, ⟨-, -, h1, -⟩ | h1⟩
  · exact h0 (by rw [h1])
  · exact h0 h1
  · cases o with
    | mate f =>
      obtain ⟨-, -, h1⟩ := h1
      rcases h1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact up f hfit.1 h1.le h2
      · exact down f hfit.1 h1.le h2
    | axis a b L Y =>
      obtain ⟨ha, hb, -, -, hL, hm, -⟩ := hfit
      rcases h1 with ⟨h1, h2, -⟩ | ⟨-, -, h1⟩
      · exact h0 (h2.trans h1.symm)
      · rcases h1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact up a ha (by linarith) h2
        · exact down b hb (by linarith) h2

/-- A clear `switchOff` robot is at most `pairGap` to the right of the eyes. -/
private theorem SwitchInv.clear_left {n : ℕ} {F : Multiset P} {rule : Rule n} {h : Config n}
    {e : Fin n} {X : ℝ} {o : Origin n} {g : GS n (Fin 10)} (I : SwitchInv F rule h e X o g)
    (hF : 0 < F.card) (hl : heldLight rule g e = switchOff) (C : ClearOf h e (g.pos e 0)) :
    g.pos e 1 ≤ X + pairGap F := by
  have hp := two_lt_pairGap hF
  have hfit := I.fits
  rcases I.stage with ⟨h1, -⟩ | ⟨-, ⟨-, h1, -⟩ | h1⟩
  · exact (lit_clash h1 hl).elim
  · exact h1
  · cases o with
    | mate f => rw [h1.1]; linarith
    | axis a b L Y =>
      obtain ⟨ha, hb, -, -, hL, hm, -⟩ := hfit
      rcases h1 with ⟨h1, -⟩ | ⟨h1, -⟩
      · rcases C with C | C
        · linarith [C a ha]
        · linarith [C b hb]
      · exact h1.le

/-- **On its way the `switchOff` robot keeps distance `2`** from everybody. -/
private theorem SwitchInv.apart {n : ℕ} {F : Multiset P} {rule : Rule n} {h : Config n}
    {e : Fin n} {X : ℝ} {o : Origin n} {g : GS n (Fin 10)} (I : SwitchInv F rule h e X o g)
    (hF : 0 < F.card) {j : Fin n} (hj : j ≠ e) {x : P} {c : ℝ} (c0 : 0 ≤ c) (c1 : c ≤ 1)
    (hx : ∀ k, x k = g.pos e k + c * (heldDest rule g e k - g.pos e k)) : 2 ≤ dist x (h j) := by
  have hG := two_lt_pairGap hF
  have hp := two_le_dist_iff.1 (I.fat e j hj.symm)
  rw [(I.rest j hj).1] at hp
  have hx0 := hx 0
  have hx1 := hx 1
  have hfit := I.fits
  have hr := I.right j hj
  rw [two_le_dist_iff]
  have far1 : 2 ≤ x 1 - h j 1 ∨ 2 ≤ h j 1 - x 1 →
      4 ≤ (x 0 - h j 0) ^ 2 + (x 1 - h j 1) ^ 2 := by
    rintro (k | k) <;> nlinarith [sq_nonneg (x 0 - h j 0)]
  have far0 : 2 ≤ x 0 - h j 0 ∨ 2 ≤ h j 0 - x 0 →
      4 ≤ (x 0 - h j 0) ^ 2 + (x 1 - h j 1) ^ 2 := by
    rintro (k | k) <;> nlinarith [sq_nonneg (x 1 - h j 1)]
  rcases I.stage with ⟨-, h1, -⟩ | ⟨-, ⟨C, -, h1, -⟩ | h1⟩
  · rw [h1, sub_self, mul_zero, add_zero] at hx0 hx1
    rw [hx0, hx1]; exact hp
  · rw [h1, sub_self, mul_zero, add_zero] at hx0
    apply far0
    rcases C with C | C
    · right; linarith [C j hj]
    · left; linarith [C j hj]
  · cases o with
    | mate f =>
      obtain ⟨hfe, hfX, honly⟩ := hfit
      obtain ⟨h1, h2, h3⟩ := h1
      rw [h2, h1, sub_self, mul_zero, add_zero] at hx1
      rcases lt_trichotomy (h j 1) X with hlt | heq | hgt
      · have := I.gaps j f hj hfe (by rw [hfX]; exact hlt) hfX.le
        apply far1; left; linarith
      · obtain rfl := honly j hj heq
        rw [h1, heq, sub_self] at hp
        rcases h3 with ⟨h3, h4⟩ | ⟨h3, h4⟩
        · have := mul_nonneg c0 (sub_nonneg.2 h4)
          apply far0; left; nlinarith
        · have := mul_nonneg c0 (sub_nonneg.2 h4)
          apply far0; right; nlinarith
      · have := (hr hgt).1
        apply far1; right; linarith
    | axis a b L Y =>
      obtain ⟨-, -, -, -, -, -, -, hY, hout⟩ := hfit
      rcases h1 with ⟨h1, h2, h3, h4, h5⟩ | ⟨h1, h2, -⟩
      · rw [h2, h1, sub_self, mul_zero, add_zero] at hx0
        have k1 := mul_nonneg c0 (sub_nonneg.2 h4)
        have k2 := mul_nonneg (sub_nonneg.2 c1) (sub_nonneg.2 h4)
        rcases le_or_gt (h j 1) X with hle | hgt
        · apply far1; left; nlinarith
        · have := hout j hj hgt
          have a1 : x 1 ≤ g.pos e 1 := by nlinarith
          rw [hx0, ← h1]
          nlinarith
      · rw [h2, h1, sub_self, mul_zero, add_zero] at hx1
        rcases le_or_gt (h j 1) X with hle | hgt
        · apply far1; left; linarith
        · have := (hr hgt).1
          apply far1; right; linarith

/-! ## One event keeps the invariant -/

/-- **Only lights of the others change**: `SwitchInv` is kept. -/
private theorem SwitchInv.of_others {n : ℕ} {F : Multiset P} {rule : Rule n} {h : Config n}
    {e : Fin n} {X : ℝ} {o : Origin n} {g g' : GS n (Fin 10)} (I : SwitchInv F rule h e X o g)
    (hf : Fresh g') (h1 : g'.pos e = g.pos e) (h2 : g'.lt e = g.lt e)
    (h3 : heldLight rule g' e = heldLight rule g e) (h4 : heldDest rule g' e = heldDest rule g e)
    (H : ∀ i, i ≠ e → (g'.pos i = h i ∧ heldDest rule g' i = h i) ∧
      ((g'.lt i = off ∧ heldLight rule g' i = off) ∨
        (g'.lt i = move ∧ (heldLight rule g' i = move ∨ heldLight rule g' i = off)) ∨
        ((g'.lt i = ready ∨ g'.lt i = symmetry) ∧
          (heldLight rule g' i = g'.lt i ∨ heldLight rule g' i = move))) ∧
      (g.lt i = off → g'.lt i = off) ∧
      (g'.lt i = off ∨ heldLight rule g' i = off →
        g.lt i = off ∨ heldLight rule g i = off ∨ g.pos e 1 < h i 1) ∧
      (g'.lt i = ready ∨ g'.lt i = symmetry → g'.lt i = g.lt i)) :
    SwitchInv F rule h e X o g' := by
  have hpos : g'.pos = g.pos := funext fun i => by
    by_cases hi : i = e
    · rw [hi]; exact h1
    · rw [(H i hi).1.1, (I.rest i hi).1]
  exact { I with
    fat := by rw [hpos]; exact I.fat
    fresh := hf
    light := h2.trans I.light
    rest := fun i hi => (H i hi).1
    lights := fun i hi => (H i hi).2.1
    right := fun i hi hX => ⟨(I.right i hi hX).1, (H i hi).2.2.1 (I.right i hi hX).2⟩
    front := fun i j hi hj hl hd =>
      I.front i j hi hj (fun hh => hl ((H i hi).2.2.1 hh)) (by rw [← h4]; exact hd)
    first := fun i hi hl hm => by
      rw [h1]
      rcases (H i hi).2.2.2.1 hl with hh | hh | hh
      exacts [I.first i hi (Or.inl hh) hm, I.first i hi (Or.inr hh) hm, hh]
    unaware := fun i hi => by
      have := I.unaware i ⟨hi.1, by rw [← (H i hi.1).2.2.2.2 hi.2]; exact hi.2⟩
      rw [h1, h3, h4]; exact this
    stage := by
      rw [h1, h3, h4]
      rcases I.stage with ⟨a, b, c, d⟩ | hs
      · exact Or.inl ⟨a, b, c, fun i hi => ⟨(H i hi).2.2.1 (d i hi).1, (d i hi).2⟩⟩
      · exact Or.inr hs }

/-- **Obligation 6** of `TwoPhaseTwoRule` from the *Looks*: one event keeps `SwitchInv` or gives the
leader boundary. -/
theorem switchStep (hL : SwitchLook) : SwitchStep := by
  intro s2 F n hn h3 h e X o g fr tr ev hfr I
  have hF : 0 < F.card := by omega
  have hsame : ∀ d : Config n, d = g.pos → SweptFree .touchAllowed g.pos d := fun d hd =>
    swept_of_one I.fat e (fun j _ => by rw [hd]) fun j hj x hx => by
      rw [hd, segment_same, Set.mem_singleton_iff] at hx
      rw [hx]; exact I.fat e j hj.symm
  have hfs : Fresh (eventTwo (ruleTwo s2 F n) g fr tr ev) := fresh_gstep I.fresh _ _ _
  rcases event_cases (ruleTwo s2 F n) I.fresh fr tr ev with he | ⟨i, ho, hi⟩
  · rw [he]; exact ⟨hsame _ rfl, Or.inl I⟩
  obtain ⟨L1, L2, L3, L4⟩ := hL s2 F n hn h3 h e X o g (fr i) (hfr i) I
  generalize eventTwo (ruleTwo s2 F n) g fr tr ev = g' at hfs ho hi ⊢
  generalize hrule : ruleTwo s2 F n = rule at *
  -- what is unchanged for the robots that take no part
  have keep : ∀ j, j ≠ e → j ≠ i → (g'.pos j = h j ∧ heldDest rule g' j = h j) ∧
      ((g'.lt j = off ∧ heldLight rule g' j = off) ∨
        (g'.lt j = move ∧ (heldLight rule g' j = move ∨ heldLight rule g' j = off)) ∨
        ((g'.lt j = ready ∨ g'.lt j = symmetry) ∧
          (heldLight rule g' j = g'.lt j ∨ heldLight rule g' j = move))) ∧
      (g.lt j = off → g'.lt j = off) ∧
      (g'.lt j = off ∨ heldLight rule g' j = off →
        g.lt j = off ∨ heldLight rule g j = off ∨ g.pos e 1 < h j 1) ∧
      (g'.lt j = ready ∨ g'.lt j = symmetry → g'.lt j = g.lt j) := fun j hj hji => by
    obtain ⟨a1, a2, a3, a4⟩ := ho j hji
    rw [a1, a2, a3, a4]
    exact ⟨I.rest j hj, I.lights j hj, id, by tauto, fun _ => rfl⟩
  by_cases hie : i = e
  swap
  · -- another robot
    obtain ⟨a1, a2, a3, a4⟩ := ho e (Ne.symm hie)
    obtain ⟨r1, r2⟩ := I.rest i hie
    have hpi : g'.pos i = h i := by
      rcases hi with ⟨-, b1, -⟩ | ⟨-, -, b3, b4⟩
      · exact b1.trans r1
      · rw [r1, r2, segment_same, Set.mem_singleton_iff] at b3
        rw [b3, r1, segment_same, Set.mem_singleton_iff] at b4
        exact b4
    have hJ : SwitchInv F rule h e X o g' := by
      refine I.of_others hfs a1 a2 a3 a4 fun j hj => ?_
      by_cases hji : j = i
      swap
      · exact keep j hj hji
      subst hji
      refine ⟨⟨hpi, ?_⟩, ?_⟩
      · rcases hi with ⟨-, -, -, -, b5⟩ | ⟨-, -, b3, -⟩
        · rw [b5, (L1 j hj).1, r1]
        · rwa [r1, r2, segment_same, Set.mem_singleton_iff] at b3
      · obtain ⟨-, l1, l2, l3⟩ := L1 j hj
        rcases hi with ⟨-, -, b2, b4, -⟩ | ⟨b1, b2, -⟩
        · rw [b2, b4]
          rcases I.lights j hj with ⟨k, -⟩ | ⟨k, -⟩ | ⟨k, -⟩
          · rw [l1 k]
            exact ⟨Or.inl ⟨k, rfl⟩, id, fun _ => Or.inl k, fun _ => rfl⟩
          · rw [l2 k]
            refine ⟨Or.inr (Or.inl ⟨k, ?_⟩), id, fun hh => ?_, fun _ => rfl⟩
            · split_ifs
              exacts [Or.inr rfl, Or.inl rfl]
            · split_ifs at hh with hs
              · exact Or.inr (Or.inr hs.2)
              · exact hh.elim Or.inl fun hh => (lit_clash hh rfl).elim
          · rw [l3 k]
            exact ⟨Or.inr (Or.inr ⟨k, Or.inr rfl⟩), id,
              fun hh => hh.elim Or.inl fun hh => (lit_clash hh rfl).elim, fun _ => rfl⟩
        · rw [b1, b2]
          rcases I.lights j hj with ⟨k, k'⟩ | ⟨k, k' | k'⟩ | ⟨k, k' | k'⟩
          · rw [k']; exact ⟨Or.inl ⟨rfl, rfl⟩, fun _ => rfl, fun _ => Or.inl k, fun _ => k.symm⟩
          · rw [k']; exact ⟨Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩), fun hh => (lit_clash hh k).elim,
              fun hh => (lit_clash (hh.elim id id) rfl).elim, fun _ => k.symm⟩
          · rw [k']; exact ⟨Or.inl ⟨rfl, rfl⟩, fun _ => rfl, fun _ => Or.inr (Or.inl rfl),
              fun hh => (hh.elim (fun h => lit_clash h rfl) fun h => lit_clash h rfl).elim⟩
          · rw [k']
            exact ⟨Or.inr (Or.inr ⟨k, Or.inl rfl⟩), id, fun hh => Or.inl (hh.elim id id),
              fun _ => rfl⟩
          · rw [k']; exact ⟨Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩),
              fun hh => (k.elim (fun h => lit_clash h hh) fun h => lit_clash h hh).elim,
              fun hh => (lit_clash (hh.elim id id) rfl).elim,
              fun hh => (hh.elim (fun h => lit_clash h rfl) fun h => lit_clash h rfl).elim⟩
    refine ⟨hsame _ (funext fun j => ?_), Or.inl hJ⟩
    by_cases hj : j = e
    · rw [hj]; exact a1
    · rw [(hJ.rest j hj).1, (I.rest j hj).1]
  -- the `switchOff` robot itself
  subst hie
  have Hrest : ∀ j, j ≠ i → g'.pos j = h j ∧ heldDest rule g' j = h j := fun j hj => by
    obtain ⟨a1, -, -, a4⟩ := ho j hj
    rw [a1, a4]; exact I.rest j hj
  have Hlights := fun j (hj : j ≠ i) => by
    have := I.lights j hj
    rw [← (ho j hj).2.1, ← (ho j hj).2.2.1] at this; exact this
  have Hun : ∀ j, Unaware i g' j → Unaware i g j := fun j hj =>
    ⟨hj.1, by rw [← (ho j hj.1).2.1]; exact hj.2⟩
  rcases hi with ⟨b0, b1, b2, b3, b4⟩ | ⟨b1, b2, b3, b4⟩
  · -- a *Look*
    have d0 : heldDest rule g i = g.pos i := by simp only [heldDest, b0]
    have l0 : heldLight rule g i = switchOff := by simp only [heldLight, b0]; exact I.light
    have hpos : g'.pos = g.pos := funext fun j => by
      by_cases hj : j = i
      · rw [hj]; exact b1
      · exact (ho j hj).1
    refine ⟨hsame _ hpos, Or.inl ?_⟩
    have mk : (∀ j k, j ≠ i → k ≠ i → g.lt j ≠ off →
          lookDest rule (fr i) g i 1 < h k 1 → h j 1 ≤ h k 1) →
        (∀ j, ¬ Unaware i g j) →
        ((lookLight rule (fr i) g i = leader ∧ lookDest rule (fr i) g i = g.pos i ∧
            ClearOf h i (g.pos i 0) ∧ ∀ j, j ≠ i → g.lt j = off ∧ g.pos i 1 < h j 1) ∨
          (lookLight rule (fr i) g i = switchOff ∧
            ((ClearOf h i (g.pos i 0) ∧ g.pos i 1 ≤ X + pairGap F ∧
                lookDest rule (fr i) g i 0 = g.pos i 0 ∧
                lookDest rule (fr i) g i 1 ≤ g.pos i 1) ∨
              o.Leaves F h X (g.pos i) (lookDest rule (fr i) g i)))) →
        SwitchInv F rule h i X o g' := fun m1 m2 m3 =>
      { I with
        fat := by rw [hpos]; exact I.fat
        fresh := hfs
        light := b2.trans I.light
        rest := Hrest
        lights := Hlights
        right := fun j hj hX => by rw [(ho j hj).2.1]; exact I.right j hj hX
        front := fun j k hj hk => by rw [(ho j hj).2.1, b4]; exact m1 j k hj hk
        first := fun j hj => by
          rw [(ho j hj).2.1, (ho j hj).2.2.1, b1]; exact I.first j hj
        unaware := fun j hj => (m2 j (Hun j hj)).elim
        stage := by
          rw [b1, b3, b4]
          rcases m3 with ⟨c1, c2, c3, c4⟩ | m3
          · exact Or.inl ⟨c1, c2, c3, fun j hj => by rw [(ho j hj).2.1]; exact c4 j hj⟩
          · exact Or.inr m3 }
    by_cases hU : ∃ j, Unaware i g j
    · obtain ⟨c1, c2⟩ := L2 b0 hU
      exact I.of_others hfs b1 b2 (b3.trans (c1.trans l0.symm)) (b4.trans (c2.trans d0.symm))
        fun j hj => keep j hj hj
    push Not at hU
    by_cases hC : ClearOf h i (g.pos i 0)
    · obtain ⟨c0, ⟨c1, c2, -⟩ | ⟨c2, c1, c3⟩ | ⟨c1, c2, c3⟩⟩ := L4 b0 hU hC
      · refine mk (fun j k hj hk hl hd => I.front j k hj hk hl ?_) hU
          (Or.inr ⟨c1, Or.inl ⟨hC, I.clear_left hF l0 hC, c0, c2.le⟩⟩)
        rw [d0, ← c2]; exact hd
      · refine mk c2 hU (Or.inr ⟨c1, Or.inl ⟨hC, I.clear_left hF l0 hC, c0, ?_⟩⟩)
        rcases c3 with ⟨j, -, c4, c5, -⟩ | ⟨j, -, -, -, c5, c6⟩
        · rw [c5]; exact c4.le
        · rw [c5]; linarith
      · exact mk (fun j k hj hk hl => (hl (c3 j hj).1).elim) hU
          (Or.inl ⟨c1, ext2 c0 c2, hC, c3⟩)
    · obtain ⟨c1, c2⟩ := L3 b0 hU hC
      have hlv : o.Leaves F h X (g.pos i) (heldDest rule g i) := by
        rcases I.stage with ⟨k, -⟩ | ⟨-, ⟨k, -⟩ | k⟩
        exacts [(lit_clash k l0).elim, (hC k).elim, k]
      have hfr' : lookDest rule (fr i) g i 1 = g.pos i 1 → ∀ j k, j ≠ i → k ≠ i → g.lt j ≠ off →
          lookDest rule (fr i) g i 1 < h k 1 → h j 1 ≤ h k 1 := fun hh j k hj hk hl hd =>
        I.front j k hj hk hl (by rw [d0, ← hh]; exact hd)
      cases o with
      | mate f =>
        obtain ⟨k1, -, -⟩ := hlv
        obtain ⟨c3, c4⟩ := c2
        refine mk (hfr' c3) hU (Or.inr ⟨c1, Or.inr ⟨k1, c3.trans k1, ?_⟩⟩)
        rcases c4 with ⟨c4, c5⟩ | ⟨c4, c5⟩
        · exact Or.inl ⟨c4, by linarith⟩
        · exact Or.inr ⟨c4, by linarith⟩
      | axis a b L Y =>
        rcases c2 with ⟨c3, c4, c5⟩ | ⟨c3, c4, c5⟩
        · rcases hlv with ⟨k1, -, -, -, k2⟩ | ⟨k1, -⟩
          · refine mk (fun j k hj hk hl hd => ?_) hU (Or.inr ⟨c1, Or.inr (Or.inl
              ⟨k1, c4.trans k1, c5.ge, c5.le.trans c3.le, k2⟩)⟩)
            have hG := two_lt_pairGap hF
            have : h j 1 ≤ X := by
              by_contra hh
              exact hl (I.right j hj (not_le.1 hh)).2
            rw [c5] at hd; linarith
          · exact absurd c3 (by rw [k1]; exact lt_irrefl _)
        · refine mk (hfr' c4) hU (Or.inr ⟨c1, Or.inr (Or.inr ⟨c3, c4.trans c3, ?_⟩)⟩)
          rcases c5 with ⟨c5, c6⟩ | ⟨c5, c6⟩
          · exact Or.inl ⟨c5, by linarith⟩
          · exact Or.inr ⟨c5, by linarith⟩
  · -- a *Compute* or a move
    obtain ⟨u, u0, u1, hu⟩ := mem_segment_coord b3
    obtain ⟨w, w0, w1, hw⟩ := mem_segment_coord b4
    have wu0 : 0 ≤ w * u := mul_nonneg w0 u0
    have hx : ∀ k, g'.pos i k = g.pos i k + w * u * (heldDest rule g i k - g.pos i k) :=
      fun k => by rw [hw k, hu k]; ring
    have hsw : SweptFree .touchAllowed g.pos g'.pos := by
      refine swept_of_one I.fat i (fun j hj => (ho j hj).1) fun j hj x hxs => ?_
      obtain ⟨v, v0, v1, hv⟩ := mem_segment_coord hxs
      rw [(I.rest j hj).1]
      exact I.apart hF hj (c := v * (w * u)) (mul_nonneg v0 wu0)
        (unit_mul v1 wu0 (unit_mul w1 u0 u1)) fun k => by rw [hv k, hx k]; ring
    refine ⟨hsw, ?_⟩
    have stay : heldDest rule g i = g.pos i →
        g'.pos i = g.pos i ∧ heldDest rule g' i = g.pos i := fun hd => by
      rw [hd, segment_same, Set.mem_singleton_iff] at b3
      rw [b3, segment_same, Set.mem_singleton_iff] at b4
      exact ⟨b4, b3⟩
    rcases I.stage with ⟨k1, k2, k3, k4⟩ | ⟨k1, k2⟩
    · right
      obtain ⟨s1, s2'⟩ := stay k2
      refine ⟨⟨i, b1.trans k1, fun j hj => ?_, ?_⟩, fat_of_swept hsw, pendingNoops_iff.2 fun j => ?_⟩
      · rw [(ho j hj).2.1, (Hrest j hj).1, s1]; exact k4 j hj
      · rw [s1]
        rcases k3 with k3 | k3
        · exact Or.inl fun j hj => by rw [(Hrest j hj).1]; exact k3 j hj
        · exact Or.inr fun j hj => by rw [(Hrest j hj).1]; exact k3 j hj
      · by_cases hj : j = i
        · rw [hj]; exact ⟨b2.trans b1.symm, s2'.trans s1.symm⟩
        · refine ⟨?_, (Hrest j hj).2.trans (Hrest j hj).1.symm⟩
          rw [(ho j hj).2.1, (ho j hj).2.2.1, (k4 j hj).1]
          rcases I.lights j hj with ⟨-, m⟩ | ⟨m, -⟩ | ⟨m, -⟩
          · exact m
          · exact (lit_clash m (k4 j hj).1).elim
          · exact (m.elim (fun m => lit_clash m (k4 j hj).1) fun m => lit_clash m (k4 j hj).1).elim
    · left
      have dl := I.dest_left
      have p1 : heldDest rule g i 1 ≤ heldDest rule g' i 1 := by
        rw [hu 1]; nlinarith [mul_nonneg (sub_nonneg.2 u1) (sub_nonneg.2 dl)]
      have p0 : heldDest rule g' i 1 ≤ g.pos i 1 := by
        rw [hu 1]; nlinarith [mul_nonneg u0 (sub_nonneg.2 dl)]
      have p2 : heldDest rule g' i 1 ≤ g'.pos i 1 := by
        rw [hw 1]; nlinarith [mul_nonneg (sub_nonneg.2 w1) (sub_nonneg.2 p0)]
      have p3 : g'.pos i 1 ≤ g.pos i 1 := by
        rw [hw 1]; nlinarith [mul_nonneg w0 (sub_nonneg.2 p0)]
      -- a coordinate that does not change
      have cst : ∀ k, heldDest rule g i k = g.pos i k →
          g'.pos i k = g.pos i k ∧ heldDest rule g' i k = g.pos i k := fun k hk => by
        have e1 : heldDest rule g' i k = g.pos i k := by rw [hu k, hk]; ring
        exact ⟨by rw [hw k, e1]; ring, e1⟩
      -- vertical moves away from the height `z`
      have vert : ∀ z, (z ≤ g.pos i 0 ∧ g.pos i 0 ≤ heldDest rule g i 0) →
          g.pos i 0 ≤ g'.pos i 0 ∧ g'.pos i 0 ≤ heldDest rule g' i 0 := fun z hz => by
        have q1 : g.pos i 0 ≤ heldDest rule g' i 0 := by
          rw [hu 0]; nlinarith [mul_nonneg u0 (sub_nonneg.2 hz.2)]
        constructor <;> rw [hw 0]
        · nlinarith [mul_nonneg w0 (sub_nonneg.2 q1)]
        · nlinarith [mul_nonneg (sub_nonneg.2 w1) (sub_nonneg.2 q1)]
      have vert' : ∀ z, (g.pos i 0 ≤ z ∧ heldDest rule g i 0 ≤ g.pos i 0) →
          g'.pos i 0 ≤ g.pos i 0 ∧ heldDest rule g' i 0 ≤ g'.pos i 0 := fun z hz => by
        have q1 : heldDest rule g' i 0 ≤ g.pos i 0 := by
          rw [hu 0]; nlinarith [mul_nonneg u0 (sub_nonneg.2 hz.2)]
        constructor <;> rw [hw 0]
        · nlinarith [mul_nonneg w0 (sub_nonneg.2 q1)]
        · nlinarith [mul_nonneg (sub_nonneg.2 w1) (sub_nonneg.2 q1)]
      exact { I with
        fat := fat_of_swept hsw
        fresh := hfs
        light := b1.trans k1
        rest := Hrest
        lights := Hlights
        right := fun j hj hX => by rw [(ho j hj).2.1]; exact I.right j hj hX
        front := fun j k hj hk hl hd =>
          I.front j k hj hk (by rw [← (ho j hj).2.1]; exact hl) (p1.trans_lt hd)
        first := fun j hj hl hm => p3.trans_lt
          (I.first j hj (by rw [← (ho j hj).2.1, ← (ho j hj).2.2.1]; exact hl) hm)
        unaware := fun j hj => by
          obtain ⟨m1, m2, m3, m4⟩ := I.unaware j (Hun j hj)
          obtain ⟨s1, s2'⟩ := stay m3
          rw [s1, s2', b2]; exact ⟨m1, m2, rfl, m4⟩
        stage := by
          refine Or.inr ⟨b2.trans k1, ?_⟩
          rcases k2 with ⟨m1, m2, m3, -⟩ | k2
          · obtain ⟨e1, e2⟩ := cst 0 m3
            exact Or.inl ⟨by rw [e1]; exact m1, p3.trans m2, e2.trans e1.symm, p2⟩
          · right
            cases o with
            | mate f =>
              obtain ⟨m1, m2, m3⟩ := k2
              obtain ⟨e1, e2⟩ := cst 1 (m2.trans m1.symm)
              refine ⟨e1.trans m1, e2.trans m1, ?_⟩
              rcases m3 with ⟨m3, m4⟩ | ⟨m3, m4⟩
              · obtain ⟨q1, q2⟩ := vert (h f 0) ⟨m3.le, m4⟩
                exact Or.inl ⟨m3.trans_le q1, q2⟩
              · obtain ⟨q1, q2⟩ := vert' (h f 0) ⟨m3.le, m4⟩
                exact Or.inr ⟨q1.trans_lt m3, q2⟩
            | axis a b L Y =>
              rcases k2 with ⟨m1, m2, m3, m4, m5⟩ | ⟨m1, m2, m3⟩
              · obtain ⟨e1, e2⟩ := cst 0 (m2.trans m1.symm)
                exact Or.inl ⟨e1.trans m1, e2.trans m1, m3.trans p1, p2, p3.trans m5⟩
              · obtain ⟨e1, e2⟩ := cst 1 (m2.trans m1.symm)
                refine Or.inr ⟨e1.trans m1, e2.trans m1, ?_⟩
                rcases m3 with ⟨m3, m4⟩ | ⟨m3, m4⟩
                · obtain ⟨q1, q2⟩ := vert L ⟨m3, m4⟩
                  exact Or.inl ⟨m3.trans q1, q2⟩
                · obtain ⟨q1, q2⟩ := vert' L ⟨m3, m4⟩
                  exact Or.inr ⟨q1.trans m3, q2⟩ }

/-! ## Progress -/

/-- A vertical move of length at least `1` away from `z` gains `1`. -/
private theorem stop_away {p D : P} {τ z : ℝ} (h1 : D 1 = p 1)
    (h : (z ≤ p 0 ∧ p 0 + 1 ≤ D 0) ∨ (p 0 ≤ z ∧ D 0 + 1 ≤ p 0)) :
    |p 0 - z| + 1 ≤ |stopPoint p D τ 1 0 - z| := by
  obtain ⟨c, c0, -, hc⟩ := mem_segment_coord (stopPoint_mem_segment p D τ 1)
  have hc0 := hc 0
  have key : (z ≤ p 0 ∧ p 0 + 1 ≤ stopPoint p D τ 1 0) ∨
      (p 0 ≤ z ∧ stopPoint p D τ 1 0 + 1 ≤ p 0) := by
    rcases stop_gain (p := p) (D := D) (τ := τ) (k := 0) (k' := 1) (by decide) h1.symm with hs | hs
    · rw [hs]; exact h
    · rcases h with ⟨h2, h3⟩ | ⟨h2, h3⟩
      · have : 0 ≤ c * (D 0 - p 0) := mul_nonneg c0 (by linarith)
        rw [abs_of_nonneg (by linarith)] at hs
        exact Or.inl ⟨h2, by linarith⟩
      · have : 0 ≤ c * (p 0 - D 0) := mul_nonneg c0 (by linarith)
        rw [abs_of_nonpos (by nlinarith)] at hs
        exact Or.inr ⟨h2, by linarith⟩
  rcases key with ⟨h2, h3⟩ | ⟨h2, h3⟩
  · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
  · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith

/-- **Obligation 9** of `TwoPhaseTwoRule` from the *Looks*: the `switchOff` robot becomes leader. -/
theorem switchProgress (hL : SwitchLook) : SwitchProgress := by
  intro s2 F n hn h3 h e X o g fr tr ev hR hfr I
  have hF : 0 < F.card := by omega
  have hG := two_lt_pairGap hF
  have look := fun t i => hL s2 F n hn h3 h e X o (g t) (fr t i) (hfr t i) (I t)
  have hpos : ∀ t, ∃ c : ℝ, 0 ≤ c ∧ c ≤ 1 ∧ ∀ k, (g (t + 1)).pos e k = (g t).pos e k +
      c * (heldDest (ruleTwo s2 F n) (g t) e k - (g t).pos e k) := fun t => by
    rw [hR.step t]; exact event_pos (I t).fresh _ _ _ e
  have hlt : ∀ t i, (g (t + 1)).lt i = (g t).lt i ∨
      (g (t + 1)).lt i = heldLight (ruleTwo s2 F n) (g t) i := fun t i => by
    rw [hR.step t]; exact event_light (I t).fresh _ _ _ i
  have hrest : ∀ t, heldDest (ruleTwo s2 F n) (g t) e = (g t).pos e →
      ((g t).ph e = .idle → ev t = .look e →
        lookDest (ruleTwo s2 F n) (fr t e) (g t) e = (g t).pos e) →
      (g (t + 1)).pos e = (g t).pos e ∧
        heldDest (ruleTwo s2 F n) (g (t + 1)) e = (g t).pos e := fun t h1 h2 => by
    rw [hR.step t]; exact event_rest (I t).fresh _ _ _ e h1 h2
  have cyc : ∀ {i : Fin n} {l : ℕ}, (g l).ph i = .idle → ev l = .look i →
      (∃ c > l, (g c).lt i = lookLight (ruleTwo s2 F n) (fr l i) (g l) i) ∧
        ∃ r > l, (g r).pos i = stopPoint ((g l).pos i)
          (lookDest (ruleTwo s2 F n) (fr l i) (g l) i) (tr l i) 1 := fun h1 h2 => cycle hR h1 h2
  generalize ruleTwo s2 F n = rule at *
  -- monotone quantities
  have left : ∀ t t', t ≤ t' → (g t').pos e 1 ≤ (g t).pos e 1 := fun t t' htt =>
    antitone_nat_of_succ_le (f := fun t => (g t).pos e 1) (fun t => by
      obtain ⟨c, c0, c1, hc⟩ := hpos t
      show (g (t + 1)).pos e 1 ≤ (g t).pos e 1
      rw [hc 1]; nlinarith [mul_nonneg c0 (sub_nonneg.2 (I t).dest_left)]) htt
  have away : ∀ t t', t ≤ t' → |(g t).pos e 0 - o.mid h| ≤ |(g t').pos e 0 - o.mid h| :=
    fun t t' htt => monotone_nat_of_le_succ (f := fun t => |(g t).pos e 0 - o.mid h|) (fun t => by
      obtain ⟨c, c0, c1, hc⟩ := hpos t
      show |(g t).pos e 0 - o.mid h| ≤ |(g (t + 1)).pos e 0 - o.mid h|
      rw [hc 0]; exact (I t).away c0) htt
  have clear : ∀ t t', t ≤ t' → ClearOf h e ((g t).pos e 0) → ClearOf h e ((g t').pos e 0) := by
    intro t t' htt hC
    induction t', htt using Nat.le_induction with
    | base => exact hC
    | succ t' _ ih =>
      obtain ⟨c, c0, c1, hc⟩ := hpos t'
      rw [hc 0]; exact (I t').stays_clear ih c0
  have dark : ∀ i, i ≠ e → ∀ t t', t ≤ t' → (g t).lt i = off → (g t').lt i = off := by
    intro i hi t t' htt h0
    induction t', htt using Nat.le_induction with
    | base => exact h0
    | succ t' _ ih =>
      rcases hlt t' i with h1 | h1
      · exact h1.trans ih
      · rcases (I t').lights i hi with ⟨-, h2⟩ | ⟨h2, -⟩ | ⟨h2, -⟩
        · exact h1.trans h2
        · exact (lit_clash h2 ih).elim
        · exact (h2.elim (fun h => lit_clash h ih) fun h => lit_clash h ih).elim
  have aware : ∀ i, ∀ t t', t ≤ t' → ¬ Unaware e (g t) i → ¬ Unaware e (g t') i := by
    intro i t t' htt h0
    induction t', htt using Nat.le_induction with
    | base => exact h0
    | succ t' _ ih =>
      rintro ⟨hi, h1⟩
      apply ih
      refine ⟨hi, ?_⟩
      rcases hlt t' i with h2 | h2
      · rw [← h2]; exact h1
      · rw [h2] at h1
        rcases (I t').lights i hi with ⟨-, h4⟩ | ⟨-, h4 | h4⟩ | ⟨h4, -⟩
        · rw [h4] at h1; exact absurd h1 (by decide)
        · rw [h4] at h1; exact absurd h1 (by decide)
        · rw [h4] at h1; exact absurd h1 (by decide)
        · exact h4
  -- (1) everybody gets aware
  obtain ⟨T1, hT1⟩ : ∃ T1, ∀ t ≥ T1, ∀ i, ¬ Unaware e (g t) i := by
    have : ∀ i, ∃ T, ¬ Unaware e (g T) i := fun i => by
      by_cases hi : i = e
      · exact ⟨0, fun h => h.1 hi⟩
      obtain ⟨l, -, h1, h2⟩ := next_look hR i 0
      obtain ⟨⟨c, -, hc⟩, -⟩ := cyc h1 h2
      refine ⟨c, fun hu => ?_⟩
      have hu := hu.2
      obtain ⟨-, l1, l2, l3⟩ := (look l i).1 i hi
      rw [hc] at hu
      rcases (I l).lights i hi with ⟨k, -⟩ | ⟨k, -⟩ | ⟨k, -⟩
      · rw [l1 k] at hu; exact absurd hu (by decide)
      · rw [l2 k] at hu
        split_ifs at hu <;> exact absurd hu (by decide)
      · rw [l3 k] at hu; exact absurd hu (by decide)
    choose T hT using this
    exact ⟨Finset.univ.sup T, fun t ht i =>
      aware i _ _ ((Finset.le_sup (Finset.mem_univ i)).trans ht) (hT i)⟩
  -- (2) the `switchOff` robot gets clear
  obtain ⟨T2, hT12, hT2⟩ : ∃ T2 ≥ T1, ClearOf h e ((g T2).pos e 0) := by
    by_contra hno
    push Not at hno
    have hlv : ∀ t ≥ T1, o.Leaves F h X ((g t).pos e) (heldDest rule (g t) e) := fun t ht => by
      rcases (I t).stage with ⟨-, -, k, -⟩ | ⟨-, ⟨k, -⟩ | k⟩
      exacts [(hno t ht k).elim, (hno t ht k).elim, k]
    have hgo : ∀ s ≥ T1, ∃ l ≥ s, ∃ r > l, ∃ y τ, o.Goes F h X ((g l).pos e) y ∧
        (g r).pos e = stopPoint ((g l).pos e) y τ 1 := fun s hs => by
      obtain ⟨l, hl, h1, h2⟩ := next_look hR e s
      obtain ⟨-, r, hr, hp⟩ := cyc h1 h2
      exact ⟨l, hl, r, hr, _, _,
        ((look l e).2.2.1 h1 (hT1 l (hs.trans hl)) (hno l (hs.trans hl))).2, hp⟩
    have hgain : ∀ s ≥ T1, ∃ t ≥ s,
        |(g s).pos e 0 - o.mid h| + 1 ≤ |(g t).pos e 0 - o.mid h| := by
      cases o with
      | mate f =>
        intro s hs
        obtain ⟨l, hl, r, hr, y, τ, ⟨h1, h2⟩, hp⟩ := hgo s hs
        refine ⟨r, hl.trans hr.le, ?_⟩
        have := away s l hl
        rw [hp]
        exact (add_le_add_left this 1).trans (stop_away h1
          (h2.imp (fun h => ⟨h.1.le, h.2⟩) fun h => ⟨h.1.le, h.2⟩))
      | axis a b L Y =>
        have low : ∀ t ≥ T1, X + pairGap F ≤ (g t).pos e 1 := fun t ht => by
          rcases hlv t ht with ⟨-, -, k1, k2, -⟩ | ⟨k1, -⟩
          exacts [k1.trans k2, k1.ge]
        have arrive : ∀ (m : ℕ) (s : ℕ), s ≥ T1 → (g s).pos e 1 ≤ X + pairGap F + m →
            ∃ t ≥ s, (g t).pos e 1 = X + pairGap F := by
          intro m
          induction m with
          | zero => exact fun s hs hm => ⟨s, le_rfl, le_antisymm (by simpa using hm) (low s hs)⟩
          | succ m ih =>
            intro s hs hm
            obtain ⟨l, hl, r, hr, y, τ, hy, hp⟩ := hgo s hs
            rcases hy with ⟨h1, h2, h4⟩ | ⟨h1, -⟩
            swap
            · exact ⟨l, hl, h1⟩
            have hsr : s ≤ r := hl.trans hr.le
            rcases stop_gain (p := (g l).pos e) (D := y) (τ := τ) (k := 1) (k' := 0) (by decide)
              h2.symm with h5 | h5
            · exact ⟨r, hsr, by rw [hp, h5, h4]⟩
            · rw [← hp, abs_of_nonpos (by linarith [left l r hr.le])] at h5
              push_cast at hm
              obtain ⟨t, ht, h6⟩ := ih r (hs.trans hsr) (by linarith [left s l hl])
              exact ⟨t, hsr.trans ht, h6⟩
        intro s hs
        obtain ⟨m, hm⟩ := exists_nat_ge ((g s).pos e 1 - (X + pairGap F))
        obtain ⟨t, ht, h1⟩ := arrive m s hs (by linarith)
        obtain ⟨l, hl, r, hr, y, τ, hy, hp⟩ := hgo t (hs.trans ht)
        have h2 := left t l hl
        rcases hy with ⟨h4, -⟩ | ⟨-, h4, h5⟩
        · linarith
        refine ⟨r, ht.trans (hl.trans hr.le), ?_⟩
        rw [hp]
        exact (add_le_add_left (away s l (ht.trans hl)) 1).trans (stop_away h4 h5)
    have hunb : ∀ m : ℕ, ∃ t ≥ T1, (m : ℝ) ≤ |(g t).pos e 0 - o.mid h| := by
      intro m
      induction m with
      | zero => exact ⟨T1, le_rfl, by simp⟩
      | succ m ih =>
        obtain ⟨t, ht, h1⟩ := ih
        obtain ⟨t', ht', h2⟩ := hgain t ht
        exact ⟨t', ht.trans ht', by push_cast; linarith⟩
    obtain ⟨B, hB⟩ := (Set.finite_range fun i => |h i 0 - o.mid h|).bddAbove
    obtain ⟨m, hm⟩ := exists_nat_ge (B + 4)
    obtain ⟨t, ht, h1⟩ := hunb m
    have hB' : ∀ i, |h i 0 - o.mid h| ≤ B := fun i => hB ⟨i, rfl⟩
    apply hno t ht
    rcases le_abs.1 h1 with h2 | h2
    · exact Or.inr fun i _ => by linarith [(abs_le.1 (hB' i)).2]
    · exact Or.inl fun i _ => by linarith [(abs_le.1 (hB' i)).1]
  -- (3) lit robots plus the rank of the column of `e`
  obtain ⟨m0, hm0, hmin⟩ : ∃ m0, m0 ≠ e ∧ ∀ l, l ≠ e → h m0 1 ≤ h l 1 := by
    have hne : (Finset.univ.filter fun i : Fin n => i ≠ e).Nonempty := by
      by_contra hh
      have h1 : ∀ i : Fin n, i = e := fun i => by
        by_contra hi; exact hh ⟨i, by simp [hi]⟩
      have h2 := congrArg Fin.val ((h1 ⟨0, by omega⟩).trans (h1 ⟨1, by omega⟩).symm)
      simp at h2
    obtain ⟨m, h1, h2⟩ := Finset.exists_min_image _ (fun i => h i 1) hne
    exact ⟨m, by simpa using h1, fun l hl => h2 l (by simpa using hl)⟩
  set K : ℕ → Finset (Fin n) := fun t =>
    Finset.univ.filter fun i => i ≠ e ∧ (g t).lt i ≠ off with hK
  set A : ℝ → Finset (Fin n) := fun x => Finset.univ.filter fun i => i ≠ e ∧ h i 1 < x with hA
  set R : ℝ → ℕ := fun x => ⌈x - (h m0 1 - 3)⌉₊ + (A x).card with hRk
  have Kmono : ∀ t t', t ≤ t' → K t' ⊆ K t := fun t t' htt i hi => by
    simp only [hK, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact ⟨hi.1, fun h0 => hi.2 (dark i hi.1 t t' htt h0)⟩
  have Amono : ∀ x y, x ≤ y → A x ⊆ A y := fun x y hxy i hi => by
    simp only [hA, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact ⟨hi.1, hi.2.trans_le hxy⟩
  have Rmono : ∀ x y, x ≤ y → R x ≤ R y := fun x y hxy =>
    add_le_add (Nat.ceil_mono (by linarith)) (Finset.card_le_card (Amono x y hxy))
  have Runit : ∀ x y, h m0 1 - 3 + 1 ≤ y → x ≤ y - 1 → R x < R y := fun x y h1 h2 => by
    refine add_lt_add_of_lt_of_le ?_ (Finset.card_le_card (Amono x y (by linarith)))
    have h4 : ⌈x - (h m0 1 - 3)⌉₊ ≤ ⌈y - (h m0 1 - 3) - 1⌉₊ := Nat.ceil_mono (by linarith)
    have h5 : ⌈y - (h m0 1 - 3) - 1⌉₊ + 1 = ⌈y - (h m0 1 - 3)⌉₊ := by
      rw [← Nat.ceil_add_one (by linarith)]; congr 1; ring
    omega
  have main : ∀ (k : ℕ) (t : ℕ), t ≥ T2 → (K t).card + R ((g t).pos e 1) ≤ k → False := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro t ht hk
      have drop : ∀ t' ≥ t, ((K t').card < (K t).card ∨ R ((g t').pos e 1) < R ((g t).pos e 1)) →
          False := fun t' htt hd => by
        have h1 := Finset.card_le_card (Kmono t t' htt)
        have h2 := Rmono _ _ (left t t' htt)
        exact ih _ (by omega) t' (ht.trans htt) le_rfl
      -- every *Look* of `e` is a wait
      have wait : ∀ l ≥ t, (g l).ph e = .idle → ev l = .look e →
          lookDest rule (fr l e) (g l) e = (g l).pos e ∧
            ∃ i, i ≠ e ∧ (g l).pos e 1 < h i 1 ∧ (g l).lt i ≠ off ∧
              SeesFatBoundary (g l).pos i e := by
        intro l hl h1 h2
        have hTl : T1 ≤ l := hT12.trans (ht.trans hl)
        obtain ⟨c0, hc⟩ := (look l e).2.2.2 h1 (hT1 l hTl) (clear T2 l (ht.trans hl) hT2)
        obtain ⟨⟨c, -, hcl⟩, r, hr, hp⟩ := cyc h1 h2
        rcases hc with ⟨-, c2, c3⟩ | ⟨-, -, c3⟩ | ⟨c1, -⟩
        · exact ⟨ext2 c0 c2, c3⟩
        · exfalso
          refine drop r (hl.trans hr.le) (Or.inr (lt_of_lt_of_le ?_ (Rmono _ _ (left t l hl))))
          have hge : h m0 1 - 3 + 1 ≤ (g l).pos e 1 := by
            rcases c3 with ⟨j, hj, c4, -, -⟩ | ⟨j, hj, -, -, -, c5⟩
            · linarith [hmin j hj]
            · linarith [hmin j hj]
          rcases stop_gain (p := (g l).pos e) (D := lookDest rule (fr l e) (g l) e) (τ := tr l e)
            (k := 1) (k' := 0) (by decide) c0.symm with h5 | h5
          · rw [hp, h5]
            rcases c3 with ⟨j, hj, c4, c5, -⟩ | ⟨j, -, -, -, c5, c6⟩
            · rw [c5]
              refine add_lt_add_of_le_of_lt (Nat.ceil_mono (by linarith))
                (Finset.card_lt_card ⟨Amono _ _ c4.le, fun hh => ?_⟩)
              have := hh (show j ∈ A ((g l).pos e 1) by simp [hA, hj, c4])
              simp [hA] at this
            · refine Runit _ _ hge ?_
              rw [c5]; linarith
          · rw [← hp, abs_of_nonpos (by linarith [left l r hr.le])] at h5
            exact Runit _ _ hge (by linarith)
        · exact (lit_clash (hcl.trans c1) (I c).light).elim
      obtain ⟨l, hl, h1, h2⟩ := next_look hR e t
      obtain ⟨hd, i, hi, w1, w2, w3⟩ := wait l hl h1 h2
      -- so `e` rests from `l` on
      have still : ∀ s ≥ l, (g s).pos e = (g l).pos e ∧ heldDest rule (g s) e = (g l).pos e := by
        intro s hs
        induction s, hs using Nat.le_induction with
        | base => exact ⟨rfl, by simp only [heldDest, h1]⟩
        | succ s hs ih' =>
          have := hrest s (ih'.2.trans ih'.1.symm) fun a b => (wait s (hl.trans hs) a b).1
          exact ⟨this.1.trans ih'.1, this.2.trans ih'.1⟩
      obtain ⟨l', hl', h1', h2'⟩ := next_look hR i l
      have hpe : (g l').pos = (g l).pos := funext fun j => by
        by_cases hj : j = e
        · rw [hj]; exact (still l' hl').1
        · rw [((I l').rest j hj).1, ((I l).rest j hj).1]
      obtain ⟨⟨c, hc, hcl⟩, -⟩ := cyc h1' h2'
      have hoff : (g c).lt i = off := by
        obtain ⟨-, l1, l2, -⟩ := (look l' i).1 i hi
        rcases (I l').lights i hi with ⟨k1, -⟩ | ⟨k1, -⟩ | ⟨k1, -⟩
        · rw [hcl]; exact l1 k1
        · rw [hcl, l2 k1, hpe]; exact ite_eq_left ⟨w3, w1⟩
        · exact (hT1 l' (hT12.trans (ht.trans (hl.trans hl'))) i ⟨hi, k1⟩).elim
      refine drop c (hl.trans (hl'.trans hc.le)) (Or.inl (Finset.card_lt_card
        ⟨Kmono _ _ (hl.trans (hl'.trans hc.le)), fun hh => ?_⟩))
      have := hh (show i ∈ K t by
        simp only [hK, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hi, fun h0 => w2 (dark i hi t l hl h0)⟩)
      simp [hK, hoff] at this
  exact main _ T2 le_rfl le_rfl

end

end MobilityMatters.Survey.PatternFormation.BoseFat.Two
