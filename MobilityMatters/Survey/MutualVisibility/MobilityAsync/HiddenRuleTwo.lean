module

public import MobilityMatters.Survey.MutualVisibility.MobilityAsync.StableSafe

@[expose] public section

/-!
# The rule for a hidden robot, second version: the hop rule and the level lemma

Hub task 7134, after `HiddenRuleDesign.lean` (#7069), `HiddenView.lean` (#7119), `StableSafe.lean` (#7120) and
`HiddenRuleWaiting.lean` (#7121).  Source of the survey row: [Pramanick2026Mutual], publisher PDF, pp. 470-486;
Theorem 1, p. 486; mobility faults at any time, pp. 472, 474.  **The program is our own; the printed algorithm of
[Pramanick2026Mutual] is not treated here.  No survey row is booked, and this file holds no program yet.**

**What this file proves.**  The two geometric statements of the second version that do not depend on its colour table:
* **A2** (`hopRuleStmt`): a rule for the direction of a hidden hop exists that has a line and a positive margin for *every* view that
  is not on a line, also for a rotational one.  In the first version a hidden robot with a rotational view stays for ever,
  and #7119 shows such a view.
* **C2** (`pairsFrom_of_ruleLevel`): a level over this rule makes no new opposite pair.

**The restricted `stable`.**  `StableRule.stable` bounds the change of the line between any two close views.  Here this is not
asked for exactly the pairs `BothRotational`: both views are rotational and show equally many robots.  For every other pair it is
proved: two views that are not rotational by the old rule; a rotational view and one that is not and shows equally many robots, since
they are not close (`rotational_far`); two views with different numbers of robots seen, since one of them shows two robots in close
directions (`twin_card`), and the margin is small there (`apart`).

**The lines.**  A view that is not rotational has the lines of a `StableRule`.  A rotational view has the lines of a `Selector`: off all
robots seen, the same in all coordinates; several lines only where a symmetry of the view exchanges them, and there the frame,
so the adversary, decides.  Neither the lines nor the margin are computable, and no formula is given.

**C2 for the pairs `BothRotational`** (`not_bothRotational`).  `z` and its partner have the longest displacement `S`, and `S` is not `0`.  Turn
the team by the half-turn about `c`.  In a rotational view the centre of gravity of the robots seen is the own point, so the
displacements of the robots seen have the mean `S`.  None is longer, so each is equal to `S`; each is along the line of its robot
to `c`, so all these robots are on the line `z c`, and then the whole team is.  **Two robots of one ray that change their order**: the
robot seen in the direction of `j` is another one, `f j`, in the second view (`front_match`).  `ray_swap` shows that the
coordinate along `S` of the robot seen does not become smaller, and if it is the same, then `j` or `f j` has the displacement `S`.

## The colour table is open

Two tables with 35 colours (notes of #7134) were approved and then **refuted by exact replays, not in Lean**.  Each run starts from
OFF, is admitted by hand check (E0 to E3 do not hold), and has a dead balanced centre `c`.
* **First table** (step 1, part 2; `ownscratch/lane1/7134/hide14.py`, 25 robots).  A robot that first sees `c` at C2 or C3 gets the done
  colour without a hop, so it has fewer than three hops in the pass, and the run ends at CE with two live robots hidden from each other.
* **Second table** (such a robot shows HX, and `c` goes back to C1; `ownscratch/lane2/7134s3/hide16.py`, 17 robots, two live).  'A live robot
  that has seen `c` sees it at every later Look' is false.  On the axis `c = (0,0)`, dead `(1,0)`, `(-3/2,0)`, faulty `z' = (2,0)`,
  `w' = (-2,0)`, live `z = (4,0)`, `w = (-4,0)`; dead `(±2,±5)`, `(±2,±14)`, `(0,10)`, `(0,-28)`.  In the hidden round all four hop from
  the view of the beginning.  `z`, `w` arrive first, see `c` and show HX; then `z'`, `w'` are stopped on the new line through `z`, `c`, `w`.
  The table has no rule for HX without a centre in sight, so `z`, `w` never act again, and the team repeats its state for ever:
  the run does not stop, and the live pair stays hidden.  The first table fails on this run, too.

What holds for every table is `sight_kept_of_ruleLevels`: who sees `c` at the *beginning* of a level keeps it.  Only a robot that came to see
`c` by its own hop in a hidden round can lose it (hand argument).  A third table without a new colour is a candidate only; it goes to a follow-up task (`HiddenRuleThree.lean`).  So
the obligations on the program (sight kept, restarts bounded, three hops suffice, view of the beginning, a round without HX moved
nobody, every live robot sees the centre at CE, the cut into levels, line phase, epochs) and the assembly to the row are not stated here.

## Status

| source | Lean name | status |
|---|---|---|
| own, the second hop rule and the pairs excluded from `stable` | `HopRule`, `BothRotational` | DEFINED |
| own, A2: such a rule exists | `HopRuleStmt`, `hopRuleStmt` | PROVED |
| own, weight 1 vanishes in a rotational view; its centre of gravity | `rotational_wd`, `rotational_sum` | PROVED (hypothesis: `Rotational`) |
| own, rotational views are far from a view that is not | `rotational_far` | PROVED (hypotheses: not rotational, equally many robots seen) |
| own, the level condition over the new rule | `RuleHop`, `RuleLevel`, `RuleLevels` | DEFINED |
| own, the pairs `BothRotational` in C2 | `not_bothRotational` | PROVED (hypotheses: distinct points, not on one line, `c` does not move, displacements along the lines to `c`, that of `z` longest and not `0`, close directions) |
| own, C2: a level makes no new opposite pair | `pairsFrom_of_ruleLevel` | PROVED (hypotheses: at least 3 robots, distinct points, not on one line, `RuleLevel`, the half-turn at the end) |
| own, no live pair is steered | `noLiveSteering_of_ruleLevels` | PROVED (CONDITIONAL: `RuleLevels` and off the line from `T₀` on, no steering up to `T₀`; not shown for any program) |
| own, no sight is lost without a new block | `sees_of_noNewBlock` | PROVED (hypotheses: distinct points, `NoNewBlock`) |
| own, sight of the centre is kept from the beginning of a level on | `sight_kept_of_ruleLevels` | PROVED (CONDITIONAL: `RuleLevels`; not shown for any program) |
| own, the colour table, its obligations, the assembly | none | NOT STATED (two approved tables are refuted by replays; a third one goes to a follow-up task) |
| p. 486 Theorem 1, the row | none here | STATED ONLY |
-/

namespace MobilityMatters.Survey.MutualVisibility.MobilityAsync.HiddenRuleTwo

open MobilityMatters.Formalization MobilityMatters.Assemble MobilityMatters.Assemble.Plane
open MobilityMatters.Common MobilityMatters.Plane MobilityMatters.Schedule
open MobilityMatters.Assemble.PlaneEvents
open MobilityMatters.Survey.MutualVisibility.Models
open MobilityMatters.Survey.MutualVisibility.MobilityAsync.RepairedLayer
open MobilityMatters.Survey.MutualVisibility.MobilityAsync.RepairedHop (Sim dirOf lin_sub)
open MobilityMatters.Survey.MutualVisibility.MobilityAsync.SteeringForced
  (Balanced NoNewBlock PerpHop PairsFrom balanced_of_halfTurn sbtw_iff_opp)
open MobilityMatters.Survey.MutualVisibility.MobilityAsync.HiddenRuleDesign

noncomputable section

open Classical

/-! ## The hop rule -/

/-- **The pairs of views for which `stable` is not asked**: both views have a rotational symmetry and they show
equally many robots. -/
def BothRotational (x y : HObs) : Prop := Rotational x ∧ Rotational y ∧ x.2.card = y.2.card

/-- **The rule for the direction of a hidden hop, second version**: lines (unit vectors up to sign), and a margin
in `[0, 1]`.  Differences from `StableRule`:
* `pos` holds for **every** view that is not on a line, rotational or not.
* `sep`: two lines are allowed only where a symmetry of the view exchanges them (up to sign).
* `apart`: the margin is at most one eighth of the distance of the unit vectors towards any two robots seen in different
  directions.
* `stable` is not asked for the pairs `BothRotational`.
Such a rule exists: `hopRuleStmt`. -/
structure HopRule where
  /-- the directions allowed -/
  line : HObs → Set P
  /-- the margin -/
  margin : HObs → ℝ
  unit : ∀ x, ∀ v ∈ line x, ‖v‖ = 1
  neg : ∀ x, ∀ v ∈ line x, -v ∈ line x
  margin_mem : ∀ x, margin x ∈ Set.Icc (0 : ℝ) 1
  pos : ∀ x, (∃ a ∈ x.2, ∃ b ∈ x.2, cr x.1 a b ≠ 0) → 0 < margin x ∧ (line x).Nonempty
  equiv : ∀ g s x, Sim g s → margin (hact g x) = margin x ∧
    ∀ v ∈ line x, dirOf g s v ∈ line (hact g x)
  sep : ∀ x, ∀ v ∈ line x, ∀ w ∈ line x,
    ∃ g s, Sim g s ∧ hact g x = x ∧ (dirOf g s v = w ∨ dirOf g s v = -w)
  clear : ∀ x, ∀ v ∈ line x, ∀ a ∈ x.2, margin x * dist a x.1 ≤ |wedge v (a - x.1)| ∨
    (wedge v (a - x.1) = 0 ∧ MirrorNormal x v)
  apart : ∀ x, ∀ a ∈ x.2, ∀ b ∈ x.2, dn (a - x.1) ≠ dn (b - x.1) →
    margin x * 8 ≤ ‖dn (a - x.1) - dn (b - x.1)‖
  stable : ∀ η x y, Twin η x y → ¬ BothRotational x y → ∀ v ∈ line x, ∀ w ∈ line y,
    min (margin x) (margin y) * |wedge v w| ≤ η

/-- **A2**: a hop rule of the second version exists.  Proved below, `hopRuleStmt`. -/
def HopRuleStmt : Prop := Nonempty HopRule

/-! ### Rotational views -/

/-- **In a rotational view all products of weight 1 vanish** (converse of `rotational_of`). -/
theorem rotational_wd {x : HObs} (h : Rotational x) {e : List (ℕ × ℕ)} (he : wt e = 1) :
    wd x e = 0 := by
  by_contra h0
  obtain ⟨g, s, hg, hx, hfix⟩ := h
  have gx : g x.1 = x.1 := congrArg Prod.fst hx
  have gV : x.2.image g = x.2 := congrArg Prod.snd hx
  -- some robot is seen at another point
  have hne : ∃ a ∈ x.2, a ≠ x.1 := by
    by_contra hn
    push Not at hn
    have key : ∀ e, wd x e ≠ 0 → wt e = 0 := by
      intro e
      induction e with
      | nil => intro _; simp [wt]
      | cons m e ih =>
        intro h
        rw [wd_cons] at h
        obtain ⟨a, ha, h1⟩ := Finset.exists_ne_zero_of_sum_ne_zero (left_ne_zero_of_mul h)
        rw [hn a ha, sub_self, map_zero, map_zero] at h1
        have h2 : m.1 = 0 := by
          by_contra h3; exact left_ne_zero_of_mul h1 (zero_pow h3)
        have h3 : m.2 = 0 := by
          by_contra h3; exact right_ne_zero_of_mul h1 (zero_pow h3)
        rw [wt_cons, ih (right_ne_zero_of_mul h), h2, h3]; rfl
    have := key e h0
    omega
  -- the similarity is an isometry
  have hs : s = 1 := by
    obtain ⟨b, hb, hbne⟩ := hne
    obtain ⟨a, ha, hmax⟩ := x.2.exists_max_image (fun a => dist a x.1) ⟨b, hb⟩
    have pa : 0 < dist a x.1 := (dist_pos.2 hbne).trans_le (hmax b hb)
    have h1 := hmax (g a) (by rw [← gV]; exact Finset.mem_image_of_mem _ ha)
    have h2 : a ∈ x.2.image g := by rw [gV]; exact ha
    obtain ⟨a', ha', h3⟩ := Finset.mem_image.1 h2
    have h4 := hmax a' ha'
    have h5 : dist (g a) x.1 = s * dist a x.1 := by
      calc dist (g a) x.1 = dist (g a) (g x.1) := by rw [gx]
        _ = _ := hg.dist _ _
    have h6 : dist a x.1 = s * dist a' x.1 := by
      calc dist a x.1 = dist (g a') (g x.1) := by rw [gx, h3]
        _ = _ := hg.dist _ _
    have hp := hg.pos
    have h7 : s ≤ 1 := by
      by_contra h8; push Not at h8; nlinarith
    have h8 : 1 ≤ s := by
      by_contra h9; push Not at h9; nlinarith
    exact le_antisymm h7 h8
  obtain ⟨c, τ, hc, hτ, hl⟩ := sim_cx hg
  obtain ⟨r, hr, h1⟩ := wd_act hc hτ hl x e
  rw [hx, he, zpow_one] at h1
  have h2 := hl (cx.symm (wd x e))
  rw [LinearIsometryEquiv.apply_symm_apply] at h2
  have h3 : wd x e = r * cx (g.linear (cx.symm (wd x e))) := by
    rw [h2, ← mul_assoc]; exact h1
  have h4 : r = 1 := by
    have h5 := congrArg norm h3
    rw [norm_mul, LinearIsometryEquiv.norm_map, hg.norm_lin, hs, one_mul,
      LinearIsometryEquiv.norm_map, Complex.norm_real, Real.norm_of_nonneg hr.le] at h5
    have h6 := norm_pos_iff.2 h0
    nlinarith
  rw [h4, Complex.ofReal_one, one_mul] at h3
  have h5 := hfix (cx.symm (wd x e)) (cx.injective (by
    rw [← h3, LinearIsometryEquiv.apply_symm_apply]))
  exact h0 ((LinearIsometryEquiv.map_eq_zero_iff cx.symm).1 h5)

/-- **In a rotational view the centre of gravity of the robots seen is the own point.** -/
theorem rotational_sum {x : HObs} (h : Rotational x) : ∑ a ∈ x.2, (a - x.1) = 0 := by
  have h1 := rotational_wd h (e := [(1, 0)]) (by simp [wt])
  have h2 : wd x [(1, 0)] = mom x (1, 0) := by simp [wd]
  rw [h2, mom_zero] at h1
  simp only [pow_one] at h1
  rw [← map_sum] at h1
  exact (LinearIsometryEquiv.map_eq_zero_iff cx).1 h1

theorem Rotational.act {g : P ≃ᵃ[ℝ] P} {s : ℝ} (h : Sim g s) {x : HObs} (H : Rotational x) :
    Rotational (hact g x) := by
  obtain ⟨m, t, h1, h2, h3⟩ := H
  refine ⟨(g.symm.trans m).trans g, _, sim_trans (sim_trans h.symm h1) h, ?_, fun v hv => ?_⟩
  · rw [← hact_trans, ← hact_trans, hact_symm, h2]
  · have hv' : g.linear (m.linear (g.linear.symm v)) = v := hv
    have h4 : m.linear (g.linear.symm v) = g.linear.symm v := by
      rw [LinearEquiv.eq_symm_apply]; exact hv'
    exact (LinearEquiv.map_eq_zero_iff _).1 (h3 _ h4)

theorem rotational_act_iff {g : P ≃ᵃ[ℝ] P} {s : ℝ} (h : Sim g s) (x : HObs) :
    Rotational (hact g x) ↔ Rotational x :=
  ⟨fun H => by have := Rotational.act h.symm H; rwa [hact_symm] at this, Rotational.act h⟩

/-- **Rotational views do not come close to a view that is not rotational** and shows as many robots. -/
theorem rotational_far {x : HObs} (h : ¬ Rotational x) : ∃ ε > 0, ∀ η y, Close η x y →
    Rotational y → y.2.card = x.2.card → ε ≤ η := by
  obtain ⟨e, h1, h2⟩ : ∃ e, wt e = 1 ∧ wd x e ≠ 0 := by
    by_contra hn
    push Not at hn
    exact h (rotational_of hn)
  obtain ⟨δ, hδ, C, hC, H⟩ := close_match x
  have hev : ∀ᶠ b in nhds (pt x), wdF e b ≠ 0 :=
    (wdF_diff e).continuous.continuousAt.eventually_ne (by rw [← wd_self]; exact h2)
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨min δ (ε / (C + 1)), lt_min hδ (by positivity), fun η y hc hr hcard => ?_⟩
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨-, -, b, h3, h4, -⟩ := H η y (hlt.trans_le (min_le_left _ _)) hc hcard.le
  refine hb (y := b) ?_ ((wd_eq h4 e).symm.trans (rotational_wd hr h1))
  rw [dist_eq_norm]
  have h6 : η < ε / (C + 1) := hlt.trans_le (min_le_right _ _)
  rw [lt_div_iff₀ (by linarith)] at h6
  have := hc.nonneg
  nlinarith

/-! ### Views that show different numbers of robots -/

section Merge

variable {k : ℕ}

theorem card_hview {s : Config k} (hs : Function.Injective s) (i : Fin k) :
    (hview s i).2.card = (seenBy s i).card := Finset.card_image_of_injective _ hs

theorem mem_seenBy {s : Config k} {i j : Fin k} :
    j ∈ seenBy s i ↔ j ≠ i ∧ SeesOpaque s i j := by simp [seenBy]

/-- If a robot sees more robots in `t` than in `s`, then in `t` it sees two of them in close directions. -/
theorem merge {s t : Config k} (hs : Function.Injective s) (ht : Function.Injective t) {i : Fin k}
    {η : ℝ} (hd : ∀ j, j ≠ i → ‖dn (t j - t i) - dn (s j - s i)‖ ≤ 4 * η)
    (hc : (seenBy s i).card < (seenBy t i).card) :
    ∃ a ∈ seenBy t i, ∃ b ∈ seenBy t i, dn (t a - t i) ≠ dn (t b - t i) ∧
      ‖dn (t a - t i) - dn (t b - t i)‖ ≤ 8 * η := by
  have ex : ∀ j : Fin k, ∃ m, j ≠ i → m ≠ i ∧ SeesOpaque s i m ∧
      dn (s m - s i) = dn (s j - s i) := fun j => by
    by_cases hj : j = i
    · exact ⟨j, fun h => absurd hj h⟩
    · obtain ⟨m, h1, h2, h3, -⟩ := exists_front hs hj
      exact ⟨m, fun _ => ⟨h1, h2, h3⟩⟩
  choose f hf using ex
  obtain ⟨a, ha, b, hb, hab, e⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hc
    (f := f) (fun j hj => by
      have := hf j (mem_seenBy.1 hj).1
      exact mem_seenBy.2 ⟨this.1, this.2.1⟩)
  obtain ⟨a1, a2⟩ := mem_seenBy.1 ha
  obtain ⟨b1, b2⟩ := mem_seenBy.1 hb
  refine ⟨a, ha, b, hb, fun h => hab (seen_unique ht a1 b1 a2 b2 h), ?_⟩
  have h1 : dn (s a - s i) = dn (s b - s i) := by
    rw [← (hf a a1).2.2, ← (hf b b1).2.2, e]
  calc ‖dn (t a - t i) - dn (t b - t i)‖
      = ‖(dn (t a - t i) - dn (s a - s i)) - (dn (t b - t i) - dn (s b - s i))‖ := by
        rw [h1]; congr 1; abel
    _ ≤ ‖dn (t a - t i) - dn (s a - s i)‖ + ‖dn (t b - t i) - dn (s b - s i)‖ := norm_sub_le _ _
    _ ≤ 8 * η := by linarith [hd a a1, hd b b1]

/-- In two close configurations the directions towards a robot are close. -/
theorem dn_twin {s t : Config k} (hs : Function.Injective s) {i : Fin k} {η : ℝ}
    (hd : ∀ j l, l ≠ i → dist (s j) (t j) ≤ η * dist (s i) (s l)) (j : Fin k) (hj : j ≠ i) :
    ‖dn (t j - t i) - dn (s j - s i)‖ ≤ 4 * η := by
  have h1 := hd j j hj
  have h2 := hd i j hj
  rw [dist_comm (s i) (s j), dist_eq_norm (s j) (s i), dist_eq_norm] at h1 h2
  have h3 : ‖(t j - t i) - (s j - s i)‖ ≤ 2 * η * ‖s j - s i‖ := by
    calc ‖(t j - t i) - (s j - s i)‖ = ‖(s i - t i) - (s j - t j)‖ := by congr 1; abel
      _ ≤ ‖s i - t i‖ + ‖s j - t j‖ := norm_sub_le _ _
      _ ≤ _ := by linarith
  have := dn_close (sub_ne_zero.2 (hs.ne hj)) h3
  linarith

end Merge

/-- Of two close views with different numbers of robots seen, one shows two robots in close directions. -/
theorem twin_card {η : ℝ} {x y : HObs} (h : Twin η x y) (hc : x.2.card ≠ y.2.card) :
    ∃ z, (z = x ∨ z = y) ∧ ∃ a ∈ z.2, ∃ b ∈ z.2, dn (a - z.1) ≠ dn (b - z.1) ∧
      ‖dn (a - z.1) - dn (b - z.1)‖ ≤ 8 * η := by
  obtain ⟨h0, k, s, t, i, hs, ht, hd, rfl, rfl⟩ := h
  have cl := dn_twin hs hd
  rw [card_hview hs, card_hview ht] at hc
  have ms : ∀ {u : Config k} {j}, j ∈ seenBy u i → u j ∈ (hview u i).2 := fun h =>
    Finset.mem_image_of_mem _ h
  rcases lt_or_gt_of_ne hc with h | h
  · obtain ⟨a, ha, b, hb, h1, h2⟩ := merge hs ht cl h
    exact ⟨_, .inr rfl, _, ms ha, _, ms hb, h1, h2⟩
  · obtain ⟨a, ha, b, hb, h1, h2⟩ := merge ht hs (fun j hj => by rw [norm_sub_rev]; exact cl j hj) h
    exact ⟨_, .inl rfl, _, ms ha, _, ms hb, h1, h2⟩

/-! ### The lines -/

/-- The view with one colour for all robots, for the selector. -/
def ob (x : HObs) : Obs := (x.1, .hu, x.2.image fun a => (a, .hu))

theorem pts_ob (x : HObs) : pts (ob x).2.2 = x.2 := by
  simp [ob, pts, Finset.image_image, Function.comp_def]

theorem act_ob (g : P ≃ᵃ[ℝ] P) (x : HObs) : act g (ob x) = ob (hact g x) := by
  simp [act, ob, hact, Finset.image_image, Function.comp_def]

theorem ob_inj {x y : HObs} (h : ob x = ob y) : x = y :=
  Prod.ext (congrArg (fun o : Obs => o.1) h) (by rw [← pts_ob x, ← pts_ob y, h])

theorem dirOf_neg (g : P ≃ᵃ[ℝ] P) (s : ℝ) (v : P) : dirOf g s (-v) = -dirOf g s v := by
  simp [dirOf]

/-- The lines of the new rule: those of a stable rule, and for a rotational view those of a selector. -/
def lines (sel : Selector) (ρ : StableRule) (x : HObs) : Set P :=
  if Rotational x then {v | v ∈ sel.dir (ob x) ∨ -v ∈ sel.dir (ob x)} else ρ.line x

section Rule

variable (sel : Selector) (ρ : StableRule)

theorem lines_rot {x : HObs} (h : Rotational x) {v : P} :
    v ∈ lines sel ρ x ↔ v ∈ sel.dir (ob x) ∨ -v ∈ sel.dir (ob x) := by
  unfold lines; rw [ite_eq_left h]; rfl

theorem lines_stable {x : HObs} (h : ¬ Rotational x) : lines sel ρ x = ρ.line x := by
  unfold lines; rw [ite_eq_right h]

theorem lines_unit {x : HObs} {v : P} (hv : v ∈ lines sel ρ x) : ‖v‖ = 1 := by
  by_cases h : Rotational x
  · rcases (lines_rot sel ρ h).1 hv with h1 | h1
    · exact sel.unit _ _ h1
    · rw [← norm_neg]; exact sel.unit _ _ h1
  · rw [lines_stable sel ρ h] at hv; exact ρ.unit _ _ hv

theorem lines_act {g : P ≃ᵃ[ℝ] P} {s : ℝ} (hg : Sim g s) {x : HObs} {v : P}
    (hv : v ∈ lines sel ρ x) : dirOf g s v ∈ lines sel ρ (hact g x) := by
  by_cases h : Rotational x
  · rw [lines_rot sel ρ (Rotational.act hg h), ← act_ob]
    rcases (lines_rot sel ρ h).1 hv with h1 | h1
    · exact .inl (sel.equiv g s _ hg _ h1)
    · exact .inr (by rw [← dirOf_neg]; exact sel.equiv g s _ hg _ h1)
  · rw [lines_stable sel ρ fun h' => h ((rotational_act_iff hg x).1 h')]
    rw [lines_stable sel ρ h] at hv
    exact (ρ.equiv g s x hg).2 v hv

theorem lines_sep {x : HObs} {v w : P} (hv : v ∈ lines sel ρ x) (hw : w ∈ lines sel ρ x) :
    ∃ g s, Sim g s ∧ hact g x = x ∧ (dirOf g s v = w ∨ dirOf g s v = -w) := by
  by_cases h : Rotational x
  · have key : ∀ a ∈ sel.dir (ob x), ∀ b ∈ sel.dir (ob x),
        ∃ g s, Sim g s ∧ hact g x = x ∧ dirOf g s a = b := fun a ha b hb => by
      obtain ⟨g, s, h1, h2, h3⟩ := sel.symm _ a ha b hb
      exact ⟨g, s, h1, ob_inj (by rw [← act_ob, h2]), h3⟩
    rcases (lines_rot sel ρ h).1 hv with h1 | h1 <;> rcases (lines_rot sel ρ h).1 hw with h2 | h2
    · obtain ⟨g, s, a, b, c⟩ := key _ h1 _ h2; exact ⟨g, s, a, b, .inl c⟩
    · obtain ⟨g, s, a, b, c⟩ := key _ h1 _ h2; exact ⟨g, s, a, b, .inr c⟩
    · obtain ⟨g, s, a, b, c⟩ := key _ h1 _ h2
      exact ⟨g, s, a, b, .inr (by rw [← c, dirOf_neg, neg_neg])⟩
    · obtain ⟨g, s, a, b, c⟩ := key _ h1 _ h2
      exact ⟨g, s, a, b, .inl (by rw [dirOf_neg] at c; exact neg_injective c)⟩
  · rw [lines_stable sel ρ h] at hv hw
    have triv : dirOf (AffineEquiv.refl ℝ P) 1 v = v := by simp [dirOf]
    have hx : hact (AffineEquiv.refl ℝ P) x = x := by simp [hact]
    rcases ρ.sep x v hv w hw with h1 | h1 | ⟨g, s, h1, h2, h3⟩
    · exact ⟨_, 1, sim_refl, hx, .inl (by rw [triv, h1])⟩
    · exact ⟨_, 1, sim_refl, hx, .inr (by rw [triv, h1, neg_neg])⟩
    · exact ⟨g, s, h1, h2, .inl h3⟩

/-! ### The margin -/

/-- `μ` can be used as the margin of `x`. -/
def Fits (x : HObs) (μ : ℝ) : Prop :=
  (Rotational x → ∀ a ∈ x.2, ∀ v ∈ lines sel ρ x, μ * dist a x.1 ≤ |wedge v (a - x.1)|) ∧
  (∀ a ∈ x.2, ∀ b ∈ x.2, dn (a - x.1) ≠ dn (b - x.1) →
    μ * 8 ≤ ‖dn (a - x.1) - dn (b - x.1)‖) ∧
  (¬ Rotational x → μ * 1 ≤ ρ.margin x ∧
    ∀ η y, Close η x y → Rotational y → y.2.card = x.2.card → μ * 1 ≤ η)

/-- The margin: the greatest number that can be used. -/
def marg (x : HObs) : ℝ := sSup {μ | μ ∈ Set.Icc (0 : ℝ) 1 ∧ Fits sel ρ x μ}

theorem fits_zero (x : HObs) : Fits sel ρ x 0 :=
  ⟨fun _ a _ v _ => by rw [zero_mul]; exact abs_nonneg _,
    fun a _ b _ _ => by rw [zero_mul]; exact norm_nonneg _,
    fun _ => ⟨by rw [zero_mul]; exact (ρ.margin_mem x).1,
      fun η y h _ _ => by rw [zero_mul]; exact h.nonneg⟩⟩

theorem marg_bdd (x : HObs) : BddAbove {μ | μ ∈ Set.Icc (0 : ℝ) 1 ∧ Fits sel ρ x μ} :=
  ⟨1, fun _ h => h.1.2⟩

theorem marg_mem (x : HObs) : marg sel ρ x ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨le_csSup (marg_bdd sel ρ x) ⟨⟨le_rfl, zero_le_one⟩, fits_zero sel ρ x⟩,
    csSup_le ⟨0, ⟨le_rfl, zero_le_one⟩, fits_zero sel ρ x⟩ fun _ h => h.1.2⟩

theorem marg_mul {x : HObs} {c d : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d)
    (h : ∀ μ, Fits sel ρ x μ → μ * c ≤ d) : marg sel ρ x * c ≤ d := by
  rcases hc.eq_or_lt with rfl | hc
  · rwa [mul_zero]
  · rw [← le_div_iff₀ hc]
    exact csSup_le ⟨0, ⟨le_rfl, zero_le_one⟩, fits_zero sel ρ x⟩
      fun μ hμ => (le_div_iff₀ hc).2 (h μ hμ.2)

/-- The margin itself can be used. -/
theorem fits_marg (x : HObs) : Fits sel ρ x (marg sel ρ x) :=
  ⟨fun h a ha v hv => marg_mul sel ρ dist_nonneg (abs_nonneg _) fun _ H => H.1 h a ha v hv,
    fun a ha b hb hne => marg_mul sel ρ (by norm_num) (norm_nonneg _) fun _ H => H.2.1 a ha b hb hne,
    fun h => ⟨marg_mul sel ρ zero_le_one (ρ.margin_mem x).1 fun _ H => (H.2.2 h).1,
      fun η y h1 h2 h3 => marg_mul sel ρ zero_le_one h1.nonneg fun _ H => (H.2.2 h).2 η y h1 h2 h3⟩⟩

theorem dn_lin {g : P ≃ᵃ[ℝ] P} {s : ℝ} (hg : Sim g s) (a b : P) :
    dn (g a - g b) = dirOf g s (dn (a - b)) := by
  rw [← lin_sub, dn, dn, dirOf, hg.norm_lin, map_smul, smul_smul, mul_inv]

theorem norm_dirOf_sub {g : P ≃ᵃ[ℝ] P} {s : ℝ} (hg : Sim g s) (v w : P) :
    ‖dirOf g s v - dirOf g s w‖ = ‖v - w‖ := by
  rw [dirOf, dirOf, ← smul_sub, ← map_sub, norm_smul, hg.norm_lin, norm_inv,
    Real.norm_of_nonneg hg.pos.le, inv_mul_cancel_left₀ hg.pos.ne']

theorem fits_act {g : P ≃ᵃ[ℝ] P} {s : ℝ} (h : Sim g s) {x : HObs} {μ : ℝ} (H : Fits sel ρ x μ) :
    Fits sel ρ (hact g x) μ := by
  refine ⟨fun hr b hb v hv => ?_, fun a ha b hb hne => ?_, fun hr => ⟨?_, fun η y hc hy hcard => ?_⟩⟩
  · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hb
    have hu := lines_act sel ρ h.symm hv
    rw [hact_symm] at hu
    have h1 := H.1 ((rotational_act_iff h x).1 hr) a ha _ hu
    have h2 := h.wedge_dir (dirOf g.symm s⁻¹ v) a x.1
    rw [h.dir_symm] at h2
    show μ * dist (g a) (g x.1) ≤ |wedge v (g a - g x.1)|
    rw [h2, h.dist]
    calc μ * (s * dist a x.1) = s * (μ * dist a x.1) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 h.pos.le
  · obtain ⟨a, ha', rfl⟩ := Finset.mem_image.1 ha
    obtain ⟨b, hb', rfl⟩ := Finset.mem_image.1 hb
    change dn (g a - g x.1) ≠ dn (g b - g x.1) at hne
    show μ * 8 ≤ ‖dn (g a - g x.1) - dn (g b - g x.1)‖
    rw [dn_lin h, dn_lin h] at hne ⊢
    rw [norm_dirOf_sub h]
    exact H.2.1 a ha' b hb' fun e => hne (by rw [e])
  · rw [(ρ.equiv g s x h).1]
    exact (H.2.2 fun h' => hr (Rotational.act h h')).1
  · have hc' := hc.act h.symm
    rw [hact_symm] at hc'
    exact (H.2.2 fun h' => hr (Rotational.act h h')).2 η _ hc' (Rotational.act h.symm hy)
      (by rw [card_act, hcard, card_act])

theorem marg_act {g : P ≃ᵃ[ℝ] P} {s : ℝ} (h : Sim g s) (x : HObs) :
    marg sel ρ (hact g x) = marg sel ρ x := by
  unfold marg
  congr 1
  ext μ
  refine and_congr_right fun _ => ⟨fun H => ?_, fits_act sel ρ h⟩
  have := fits_act sel ρ h.symm H
  rwa [hact_symm] at this

/-- **The margin is positive and a line exists** for every view that is not on a line. -/
theorem marg_pos {x : HObs} (hl : ∃ a ∈ x.2, ∃ b ∈ x.2, cr x.1 a b ≠ 0) :
    0 < marg sel ρ x ∧ (lines sel ρ x).Nonempty := by
  have e2 : ∀ᶠ μ in nhdsWithin (0 : ℝ) (Set.Ioi 0), ∀ a ∈ x.2, ∀ b ∈ x.2,
      dn (a - x.1) ≠ dn (b - x.1) → μ * 8 ≤ ‖dn (a - x.1) - dn (b - x.1)‖ := by
    refine (Filter.eventually_all_finset _).2 fun a _ => (Filter.eventually_all_finset _).2
      fun b _ => ?_
    by_cases h : dn (a - x.1) = dn (b - x.1)
    · exact Filter.Eventually.of_forall fun _ h' => absurd h h'
    · exact (ev_mul_le 8 (norm_pos_iff.2 (sub_ne_zero.2 h))).mono fun _ h _ => h
  have fin : (∀ᶠ μ in nhdsWithin (0 : ℝ) (Set.Ioi 0), Fits sel ρ x μ) → 0 < marg sel ρ x := by
    intro H
    obtain ⟨μ, ⟨h1, h2⟩, h3⟩ := ((H.and (ev_mul_le 1 one_pos)).and self_mem_nhdsWithin).exists
    have h3 : 0 < μ := h3
    exact h3.trans_le (le_csSup (marg_bdd sel ρ x) ⟨⟨h3.le, by simpa using h2⟩, h1⟩)
  by_cases hr : Rotational x
  · obtain ⟨a, ha, b, hb, hab⟩ := hl
    have hne : a ≠ x.1 := by rintro rfl; exact hab (by simp [cr, wedge])
    obtain ⟨v, hv⟩ := sel.nonempty (ob x) ⟨a, by rw [pts_ob]; exact ha, hne⟩
    have hv' : v ∈ lines sel ρ x := (lines_rot sel ρ hr).2 (.inl hv)
    refine ⟨fin ?_, v, hv'⟩
    have e1 : ∀ᶠ μ in nhdsWithin (0 : ℝ) (Set.Ioi 0), ∀ a ∈ x.2,
        μ * dist a x.1 ≤ |wedge v (a - x.1)| := by
      refine (Filter.eventually_all_finset _).2 fun a ha => ?_
      by_cases h0 : a = x.1
      · refine Filter.Eventually.of_forall fun μ => ?_
        rw [h0, dist_self, mul_zero]; exact abs_nonneg _
      · exact ev_mul_le _ (abs_pos.2 (sel.off _ v hv a (by rw [pts_ob]; exact ha) h0))
    refine (e1.and e2).mono fun μ ⟨h1, h2⟩ => ⟨fun _ c hc w hw => ?_, h2, fun h => absurd hr h⟩
    obtain ⟨g, s, hg, hx, hgw⟩ := lines_sep sel ρ hv' hw
    have gx : g x.1 = x.1 := congrArg Prod.fst hx
    have hc' : c ∈ x.2.image g := by rw [show x.2.image g = x.2 from congrArg Prod.snd hx]; exact hc
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 hc'
    have h3 : |wedge w (g d - x.1)| = s * |wedge v (d - x.1)| := by
      rw [← hg.wedge_dir v d x.1, gx]
      rcases hgw with h | h
      · rw [h]
      · rw [h, ← abs_neg]; congr 1; simp [wedge]; ring
    have h4 : dist (g d) x.1 = s * dist d x.1 := by
      calc dist (g d) x.1 = dist (g d) (g x.1) := by rw [gx]
        _ = _ := hg.dist _ _
    rw [h3, h4]
    calc μ * (s * dist d x.1) = s * (μ * dist d x.1) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (h1 d hd) hg.pos.le
  · obtain ⟨hm, hne⟩ := ρ.pos x hl hr
    refine ⟨fin ?_, by rw [lines_stable sel ρ hr]; exact hne⟩
    obtain ⟨ε, hε, H⟩ := rotational_far hr
    refine (e2.and ((ev_mul_le 1 hm).and (ev_mul_le 1 hε))).mono fun μ ⟨h1, h2, h3⟩ =>
      ⟨fun h => absurd h hr, h1, fun _ => ⟨h2, fun η y a b c => h3.trans (H η y a b c)⟩⟩

end Rule

/-- **A2: a hop rule of the second version exists.** -/
theorem hopRuleStmt : HopRuleStmt := by
  obtain ⟨ρ⟩ := stableDirStmt
  obtain ⟨sel⟩ := exists_selector
  have F := fits_marg sel ρ
  refine ⟨{ line := lines sel ρ, margin := marg sel ρ, unit := fun x v hv => lines_unit sel ρ hv,
            neg := ?_, margin_mem := marg_mem sel ρ, pos := fun x h => marg_pos sel ρ h,
            equiv := fun g s x h => ⟨marg_act sel ρ h x, fun v hv => lines_act sel ρ h hv⟩,
            sep := fun x v hv w hw => lines_sep sel ρ hv hw, clear := ?_,
            apart := fun x a ha b hb h => (F x).2.1 a ha b hb h, stable := ?_ }⟩
  · intro x v hv
    by_cases h : Rotational x
    · rw [lines_rot sel ρ h] at hv ⊢
      rw [neg_neg]; exact hv.symm
    · rw [lines_stable sel ρ h] at hv ⊢; exact ρ.neg x v hv
  · intro x v hv a ha
    by_cases h : Rotational x
    · exact .inl ((F x).1 h a ha v hv)
    · rw [lines_stable sel ρ h] at hv
      refine (ρ.clear x v hv a ha).imp (fun h1 => ?_) id
      have h2 := ((F x).2.2 h).1
      rw [mul_one] at h2
      exact (mul_le_mul_of_nonneg_right h2 dist_nonneg).trans h1
  · intro η x y H hb v hv w hw
    have h1 : |wedge v w| ≤ 1 := by
      simpa [lines_unit sel ρ hv, lines_unit sel ρ hw] using HiddenRuleDesign.abs_wedge_le v w
    have m0 : 0 ≤ min (marg sel ρ x) (marg sel ρ y) :=
      le_min (marg_mem sel ρ x).1 (marg_mem sel ρ y).1
    have red : min (marg sel ρ x) (marg sel ρ y) ≤ η →
        min (marg sel ρ x) (marg sel ρ y) * |wedge v w| ≤ η := fun h =>
      (mul_le_of_le_one_right m0 h1).trans h
    by_cases hc : x.2.card = y.2.card
    · by_cases hx : Rotational x <;> by_cases hy : Rotational y
      · exact absurd ⟨hx, hy, hc⟩ hb
      · have := ((F y).2.2 hy).2 η x (.inr H) hx hc
        rw [mul_one] at this
        exact red ((min_le_right _ _).trans this)
      · have := ((F x).2.2 hx).2 η y (.inl H) hy hc.symm
        rw [mul_one] at this
        exact red ((min_le_left _ _).trans this)
      · rw [lines_stable sel ρ hx] at hv
        rw [lines_stable sel ρ hy] at hw
        have h2 := ((F x).2.2 hx).1
        have h3 := ((F y).2.2 hy).1
        rw [mul_one] at h2 h3
        exact (mul_le_mul_of_nonneg_right (min_le_min h2 h3) (abs_nonneg _)).trans
          (ρ.stable η x y H v hv w hw)
    · obtain ⟨z, hz, a, ha, b, hb, hne, h2⟩ := twin_card H hc
      have h3 := (F z).2.1 a ha b hb hne
      have h4 : marg sel ρ z ≤ η := by linarith
      rcases hz with rfl | rfl
      · exact red ((min_le_left _ _).trans h4)
      · exact red ((min_le_right _ _).trans h4)

/-! ## One level over the new rule -/

section Level

variable {k : ℕ}

/-- Between `s` and `s'` robot `z`, which does not see the stuck centre `c` in `s`, made a real hop, or a part of one, along a
line of the new rule for its view in `s`, by at most the square of the margin times `1/128` of every distance to
another robot.  The view may be rotational.  (`StableHop` over a `HopRule`.) -/
def RuleHop (ρ : HopRule) (s s' : Config k) (c z : Fin k) : Prop :=
  ¬ SeesOpaque s z c ∧ ∃ v ∈ ρ.line (hview s z), ∃ δ > 0, s' z = s z + δ • v ∧
    ∀ j, j ≠ z → 128 * δ ≤ ρ.margin (hview s z) ^ 2 * dist (s z) (s j)

/-- **The condition on one level, over the new rule** (ruling Q3; the shape of `StableLevel`): distinct points, no new
blocking, and for a robot `c` that is balanced in `s`: either `c` is strictly between no two robots in `s'`, or `c` is at its
place and every robot stands still, or sees `c` and moved perpendicular to its line to `c`, or does not see `c` and
made a `RuleHop`. -/
structure RuleLevel (ρ : HopRule) (s s' : Config k) : Prop where
  inj : Function.Injective s'
  block : NoNewBlock s s'
  centre : ∀ c, Balanced s c → (∀ i j, ¬ Sbtw ℝ (s' i) (s' c) (s' j)) ∨
    (s' c = s c ∧ ∀ i, s' i = s i ∨ (SeesOpaque s i c ∧ PerpHop s s' c i) ∨ RuleHop ρ s s' c i)

/-- From time `T₀` on the run is cut into levels that obey `RuleLevel`, and a robot that is balanced at the beginning of a level
does not leave its place and come back within it. -/
def RuleLevels (ρ : HopRule) (pos : ℕ → Config k) (T₀ : ℕ) (T : ℕ → ℕ) : Prop :=
  T 0 = T₀ ∧ (∀ t ≥ T₀, ∃ h, T h ≤ t ∧ t ≤ T (h + 1)) ∧ (∀ h, T h ≤ T (h + 1)) ∧
    (∀ h t, T h ≤ t → t ≤ T (h + 1) → RuleLevel ρ (pos (T h)) (pos t)) ∧
    ∀ h u t c, T h ≤ u → u ≤ t → t ≤ T (h + 1) → Balanced (pos (T h)) c →
      pos t c = pos (T h) c → pos u c = pos (T h) c

/-- In a level a robot about which the team becomes symmetric is at its place. -/
theorem RuleLevel.fix {ρ : HopRule} {s s' : Config k} (hk : 2 ≤ k) (H : RuleLevel ρ s s')
    {c : Fin k} (h : HalfTurnAbout s' c) : Balanced s c ∧ s' c = s c := by
  obtain ⟨σ, hσ, hb⟩ := balanced_of_halfTurn H.inj H.block h
  refine ⟨⟨σ, hb⟩, ?_⟩
  rcases H.centre c ⟨σ, hb⟩ with h1 | h1
  · have : Nontrivial (Fin k) := Fin.nontrivial_iff_two_le.2 hk
    obtain ⟨i, hi⟩ := exists_ne c
    refine absurd (sbtw_iff_opp.2 ⟨H.inj.ne hi, 1, one_pos, ?_⟩) (h1 i (σ i))
    rw [hσ, pointReflection_eq]; module
  · exact h1.1

/-! ## Two rotational views -/

/-- **The robots seen in two close views that show equally many robots.**  To a robot `j` seen in `s` belongs the robot `f j`
that is seen in `t` in the direction of `j`; it may be another robot, and then both are on one ray in `s` and on one ray in `t`,
in the other order. -/
theorem front_match {s t : Config k} (hs : Function.Injective s) (ht : Function.Injective t)
    {i : Fin k} {η σ : ℝ} (hd : ∀ j, j ≠ i → ‖dn (t j - t i) - dn (s j - s i)‖ ≤ 4 * η)
    (h8 : 8 * η < σ)
    (hσ : ∀ j ∈ seenBy s i, ∀ l ∈ seenBy s i, dn (s j - s i) ≠ dn (s l - s i) →
      σ ≤ ‖dn (s j - s i) - dn (s l - s i)‖) (hc : (seenBy t i).card ≤ (seenBy s i).card) :
    ∃ f : Fin k → Fin k, (seenBy s i).image f = seenBy t i ∧
      (∀ a ∈ seenBy s i, ∀ b ∈ seenBy s i, f a = f b → a = b) ∧
      ∀ j ∈ seenBy s i, (∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ t (f j) - t i = r • (t j - t i)) ∧
        ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ s j - s i = r • (s (f j) - s i) := by
  have same : ∀ j ∈ seenBy s i, ∀ l ∈ seenBy s i,
      ‖dn (s j - s i) - dn (s l - s i)‖ ≤ 8 * η → j = l := by
    intro j hj l hl h
    by_contra hne
    have := hσ j hj l hl fun e => hne (seen_unique hs (mem_seenBy.1 hj).1 (mem_seenBy.1 hl).1
      (mem_seenBy.1 hj).2 (mem_seenBy.1 hl).2 e)
    linarith
  have tri : ∀ a b, a ≠ i → b ≠ i → dn (t a - t i) = dn (t b - t i) →
      ‖dn (s a - s i) - dn (s b - s i)‖ ≤ 8 * η := by
    intro a b ha hb e
    calc ‖dn (s a - s i) - dn (s b - s i)‖
        = ‖(dn (t b - t i) - dn (s b - s i)) - (dn (t a - t i) - dn (s a - s i))‖ := by
          rw [e]; congr 1; abel
      _ ≤ ‖dn (t b - t i) - dn (s b - s i)‖ + ‖dn (t a - t i) - dn (s a - s i)‖ := norm_sub_le _ _
      _ ≤ 8 * η := by linarith [hd a ha, hd b hb]
  have ex : ∀ j : Fin k, ∃ m, j ≠ i → m ≠ i ∧ SeesOpaque t i m ∧
      ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ t m - t i = r • (t j - t i) := fun j => by
    by_cases hj : j = i
    · exact ⟨j, fun h => absurd hj h⟩
    · obtain ⟨m, hm⟩ := front_ray ht hj
      exact ⟨m, fun _ => hm⟩
  choose f hf using ex
  have hdir : ∀ j, j ≠ i → dn (t (f j) - t i) = dn (t j - t i) := fun j hj => by
    obtain ⟨-, -, r, hr, -, e⟩ := hf j hj
    rw [e, dn_smul hr]
  have inj : ∀ a ∈ seenBy s i, ∀ b ∈ seenBy s i, f a = f b → a = b := fun a ha b hb e => by
    have ha' := (mem_seenBy.1 ha).1
    have hb' := (mem_seenBy.1 hb).1
    exact same a ha b hb (tri a b ha' hb' (by rw [← hdir a ha', ← hdir b hb', e]))
  refine ⟨f, Finset.eq_of_subset_of_card_le (fun m hm => ?_) ?_, inj, fun j hj => ?_⟩
  · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hm
    have := hf j (mem_seenBy.1 hj).1
    exact mem_seenBy.2 ⟨this.1, this.2.1⟩
  · rw [Finset.card_image_of_injOn fun a ha b hb h => inj a ha b hb h]; exact hc
  · have hji := (mem_seenBy.1 hj).1
    obtain ⟨g1, -, g3⟩ := hf j hji
    obtain ⟨m, m1, m2, r, hr, hr1, e⟩ := front_ray hs g1
    have hm : m = j := same m (mem_seenBy.2 ⟨m1, m2⟩) j hj (by
      rw [e, dn_smul hr]
      exact tri _ _ g1 hji (hdir j hji))
    subst hm
    exact ⟨g3, r, hr, hr1, e⟩

/-- Two robots on one ray that change their order: `p`, `q` are their coordinates before (the first one is seen), `P`, `Q` after (the
second one is seen).  No coordinate became smaller, so the coordinate of the robot seen did not either. -/
theorem ray_swap {p q P Q u t : ℝ} (hu : 0 < u) (hu1 : u ≤ 1) (ht : 0 < t) (ht1 : t ≤ 1)
    (e1 : p = u * q) (e2 : Q = t * P) (h1 : p ≤ P) (h2 : q ≤ Q) :
    p ≤ Q ∧ (Q = p → P = p ∨ Q = q) := by
  rcases le_or_gt 0 q with hq | hq
  · have h3 : p ≤ q := by rw [e1]; exact mul_le_of_le_one_left hq hu1
    exact ⟨h3.trans h2, fun h => .inr (le_antisymm (h.le.trans h3) h2)⟩
  · have h3 : p < 0 := by rw [e1]; exact mul_neg_of_pos_of_neg hu hq
    rcases le_or_gt 0 P with hP | hP
    · have h4 : 0 ≤ Q := by rw [e2]; positivity
      exact ⟨by linarith, fun h => by linarith⟩
    · have h4 : P ≤ Q := by rw [e2]; nlinarith
      exact ⟨h1.trans h4, fun h => .inl (le_antisymm (h4.trans h.le) h1)⟩

/-- **The pairs `BothRotational` in C2.**  `s i - t i` is the displacement of robot `i`; it is along the line to `c`, and
that of `z` is the longest one.  Then the two views of `z` are not both rotational, if they are close and show equally many robots.
In a rotational view the centre of gravity is the own point (`rotational_sum`), so the displacements of the robots seen
have the mean of the longest one, and each is equal to it; with `ray_swap` this also holds if two robots of a ray change
their order.  So all robots seen, and then all robots, are on the line `z c`. -/
theorem not_bothRotational {s t : Config k} (hs : Function.Injective s) (ht : Function.Injective t)
    (hN : NonLinear s) {c z : Fin k} (hcz : c ≠ z) {η σ : ℝ}
    (hd : ∀ j, j ≠ z → ‖dn (t j - t z) - dn (s j - s z)‖ ≤ 4 * η) (h8 : 8 * η < σ)
    (hσ : ∀ j ∈ seenBy s z, ∀ l ∈ seenBy s z, dn (s j - s z) ≠ dn (s l - s z) →
      σ ≤ ‖dn (s j - s z) - dn (s l - s z)‖)
    (h0 : s z - t z ≠ 0) (hc0 : s c - t c = 0)
    (hpar : ∀ i, i ≠ c → ∃ q : ℝ, s i - t i = q • (s c - s i))
    (hmax : ∀ i, ‖s i - t i‖ ≤ ‖s z - t z‖) : ¬ BothRotational (hview s z) (hview t z) := by
  rintro ⟨r1, r2, hcard⟩
  rw [card_hview hs, card_hview ht] at hcard
  obtain ⟨f, f1, f2, f3⟩ := front_match hs ht hd h8 hσ hcard.ge
  obtain ⟨S, hS⟩ : ∃ S, S = s z - t z := ⟨_, rfl⟩
  rw [← hS] at h0 hmax
  -- the two centres of gravity
  have sA : ∑ j ∈ seenBy s z, (s j - s z) = 0 := by
    have := rotational_sum r1
    rw [hview_snd, Finset.sum_image fun a _ b _ h => hs h] at this
    exact this
  have sB : ∑ j ∈ seenBy s z, (t (f j) - t z) = 0 := by
    have := rotational_sum r2
    rw [hview_snd, Finset.sum_image fun a _ b _ h => ht h, ← f1,
      Finset.sum_image fun a ha b hb h => f2 a ha b hb h] at this
    exact this
  -- no coordinate along `S` becomes smaller
  have co : ∀ i, inner ℝ S (t i - t z) - inner ℝ S (s i - s z) = ‖S‖ ^ 2 - inner ℝ S (s i - t i) := by
    intro i
    rw [← real_inner_self_eq_norm_sq, ← inner_sub_right, ← inner_sub_right]
    congr 1
    rw [hS]; abel
  have cs : ∀ i, inner ℝ S (s i - t i) ≤ ‖S‖ ^ 2 := fun i => by
    refine (real_inner_le_norm _ _).trans ?_
    rw [sq]; exact mul_le_mul_of_nonneg_left (hmax i) (norm_nonneg _)
  have eqS : ∀ i, inner ℝ S (t i - t z) = inner ℝ S (s i - s z) → s i - t i = S := fun i h => by
    have h1 := co i
    rw [h, sub_self] at h1
    have h2 := norm_sub_sq_real S (s i - t i)
    have h3 : ‖s i - t i‖ ^ 2 ≤ ‖S‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hmax i) 2
    have h4 : ‖S - (s i - t i)‖ = 0 := by
      have := norm_nonneg (S - (s i - t i))
      nlinarith
    exact (sub_eq_zero.1 (norm_eq_zero.1 h4)).symm
  have sw : ∀ j ∈ seenBy s z, inner ℝ S (s j - s z) ≤ inner ℝ S (t (f j) - t z) ∧
      (inner ℝ S (t (f j) - t z) = inner ℝ S (s j - s z) →
        inner ℝ S (t j - t z) = inner ℝ S (s j - s z) ∨
        inner ℝ S (t (f j) - t z) = inner ℝ S (s (f j) - s z)) := fun j hj => by
    obtain ⟨⟨a, ha, ha1, ea⟩, b, hb, hb1, eb⟩ := f3 j hj
    refine ray_swap hb hb1 ha ha1 ?_ ?_ ?_ ?_
    · conv_lhs => rw [eb]
      rw [inner_smul_right]
    · conv_lhs => rw [ea]
      rw [inner_smul_right]
    · linarith [co j, cs j]
    · linarith [co (f j), cs (f j)]
  have zero : ∑ j ∈ seenBy s z, (inner ℝ S (t (f j) - t z) - inner ℝ S (s j - s z)) = 0 := by
    rw [Finset.sum_sub_distrib, ← inner_sum, ← inner_sum, sA, sB, sub_self]
  rw [Finset.sum_eq_zero_iff_of_nonneg fun j hj => sub_nonneg.2 (sw j hj).1] at zero
  -- a robot with the longest displacement is on the line `z c`
  obtain ⟨q, hq⟩ := hpar z hcz.symm
  rw [← hS] at hq
  have onl : ∀ i, s i - t i = S → ∃ a : ℝ, s i - s z = a • (s c - s z) := fun i hi => by
    have hic : i ≠ c := by rintro rfl; exact h0 (hi.symm.trans hc0)
    obtain ⟨q', hq'⟩ := hpar i hic
    rw [hi] at hq'
    have hq0 : q' ≠ 0 := by rintro rfl; exact h0 (by rw [hq', zero_smul])
    refine ⟨1 - q'⁻¹ * q, ?_⟩
    have h1 : s c - s i = (q'⁻¹ * q) • (s c - s z) := by
      rw [mul_smul, ← hq, hq', smul_smul, inv_mul_cancel₀ hq0, one_smul]
    rw [sub_smul, one_smul, ← h1]; abel
  have seen : ∀ j ∈ seenBy s z, ∃ a : ℝ, s j - s z = a • (s c - s z) := fun j hj => by
    rcases (sw j hj).2 (sub_eq_zero.1 (zero j hj)) with h | h
    · exact onl j (eqS j h)
    · obtain ⟨a, ha⟩ := onl _ (eqS _ h)
      obtain ⟨-, b, -, -, eb⟩ := f3 j hj
      exact ⟨b * a, by rw [eb, ha, smul_smul]⟩
  have all : ∀ i, ∃ a : ℝ, s i - s z = a • (s c - s z) := fun i => by
    by_cases hi : i = z
    · exact ⟨0, by rw [hi, sub_self, zero_smul]⟩
    · obtain ⟨m, m1, m2, r, hr, -, e⟩ := front_ray hs hi
      obtain ⟨a, ha⟩ := seen m (mem_seenBy.2 ⟨m1, m2⟩)
      refine ⟨r⁻¹ * a, ?_⟩
      rw [mul_smul, ← ha, e, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
  obtain ⟨a, b, d, hne⟩ := hN
  have dif : ∀ i j, ∃ a : ℝ, s i - s j = a • (s c - s z) := fun i j => by
    obtain ⟨x, hx⟩ := all i
    obtain ⟨y, hy⟩ := all j
    exact ⟨x - y, by rw [sub_smul, ← hx, ← hy]; abel⟩
  obtain ⟨x, hx⟩ := dif b a
  obtain ⟨y, hy⟩ := dif d a
  refine hne ?_
  show wedge (s b - s a) (s d - s a) = 0
  rw [hx, hy]
  simp [wedge]; ring

/-! ## The longest gap is not closed -/

/-- The line of a hop rule keeps clear of the direction towards a balanced robot (`clear_centre` over a `HopRule`). -/
theorem rule_clear_centre (ρ : HopRule) {s : Config k} {c z : Fin k} (hs : Function.Injective s)
    (hN : NonLinear s) (hb : Balanced s c) (hz : c ≠ z) {v : P} (hv : v ∈ ρ.line (hview s z)) (q : ℝ) :
    ρ.margin (hview s z) * ‖q • (s c - s z)‖ ≤ |wedge v (q • (s c - s z))| := by
  obtain ⟨m, hm, hvm, r, hr, -, e⟩ := front_ray hs hz
  have h1 : ρ.margin (hview s z) * ‖s c - s z‖ ≤ |wedge v (s c - s z)| := by
    rcases ρ.clear _ v hv (s m) (mem_hview.2 ⟨m, hm, hvm, rfl⟩) with h | ⟨h, h'⟩
    · change _ * dist (s m) (s z) ≤ |wedge v (s m - s z)| at h
      rw [dist_eq_norm, e, norm_smul, Real.norm_of_nonneg hr.le, wedge_smul_right, abs_mul,
        abs_of_pos hr] at h
      refine le_of_mul_le_mul_left ?_ hr
      linarith
    · change wedge v (s m - s z) = 0 at h
      rw [e, wedge_smul_right] at h
      have h2 := eq_smul_of_wedge (ρ.unit _ v hv) ((mul_eq_zero.1 h).resolve_left hr.ne')
      obtain ⟨g, a, h3, h4, h5, h6⟩ := h'
      refine absurd ⟨g, a, h3, h4, ?_, h6⟩ (not_mirrorNormal hs hN hb hz)
      rw [h2, map_smul, h5, smul_neg]
  rw [norm_smul, Real.norm_eq_abs, wedge_smul_right, abs_mul]
  nlinarith [mul_le_mul_of_nonneg_left h1 (abs_nonneg q)]

/-- The margin of a robot that made a hop is positive. -/
theorem rule_margin_pos (ρ : HopRule) {x : HObs} {δ d : ℝ} (hδ : 0 < δ)
    (h : 128 * δ ≤ ρ.margin x ^ 2 * d) : 0 < ρ.margin x := by
  refine (ρ.margin_mem x).1.lt_of_ne fun e => ?_
  rw [← e] at h
  norm_num at h
  linarith

/-- **A hidden robot that hops and a partner that sees the centre and moves perpendicular to its line do not close the longest gap**,
whatever the direction of the hop is: only its length is used (`no_mixed` without a rule). -/
theorem no_mixed_short {s s' : Config k} {c z : Fin k} {σ : Equiv.Perm (Fin k)}
    (hs : Function.Injective s) (hσc : σ c = c) (hσ : ∀ i, i ≠ c → Sbtw ℝ (s i) (s c) (s (σ i)))
    (hzc : z ≠ c) (hmax : ∀ i, ‖gap s σ c i‖ ≤ ‖gap s σ c z‖)
    (hcl : (s' z - s z) + (s' (σ z) - s (σ z)) = -gap s σ c z)
    (hns : ¬ SeesOpaque s z c) (hl : ∀ j, j ≠ z → 128 * ‖s' z - s z‖ ≤ dist (s z) (s j))
    (h2 : SeesOpaque s (σ z) c) (h3 : PerpHop s s' c (σ z)) : False := by
  obtain ⟨b, hbz, hvb, r, hr, hr1, eb⟩ := front_ray hs hzc.symm
  have hbc : b ≠ c := fun h => hns (h ▸ hvb)
  have hr1 : r < 1 := hr1.lt_of_ne fun h => hbc (hs (by
    rw [h, one_smul] at eb; exact sub_left_injective eb))
  obtain ⟨x, hx⟩ : ∃ x, x = s z - s c := ⟨_, rfl⟩
  have xpos : 0 < ‖x‖ := norm_pos_iff.2 (by rw [hx]; exact sub_ne_zero.2 (hs.ne hzc))
  have eb' : s b - s c = (1 - r) • x := by
    rw [← sub_add_sub_cancel (s b) (s z) (s c), eb, hx]; module
  obtain ⟨-, t, ht, et⟩ := sbtw_iff_opp.1 (hσ z hzc)
  obtain ⟨-, t', ht', et'⟩ := sbtw_iff_opp.1 (hσ b hbc)
  rw [← hx] at et
  rw [eb', smul_smul] at et'
  -- the partner of `b` is behind the partner of `z`
  have hbeh : t ≤ t' * (1 - r) := by
    by_contra hlt
    rw [not_le] at hlt
    refine h2 (σ b) (σ.injective.ne hbz) (fun h => hbc (σ.injective (h.trans hσc.symm))) ?_
    rw [openSegment_eq_image_lineMap]
    have p1 : 0 < t' * (1 - r) := mul_pos ht' (by linarith)
    refine ⟨1 - t' * (1 - r) / t, ⟨?_, ?_⟩, ?_⟩
    · rw [sub_pos, div_lt_one ht]; exact hlt
    · have := div_pos p1 ht; linarith
    · have e3 : s (σ z) = s c - t • x := by rw [← sub_add_cancel (s (σ z)) (s c), et]; abel
      have e4 : s (σ b) = s c - (t' * (1 - r)) • x := by
        rw [← sub_add_cancel (s (σ b)) (s c), et']; abel
      rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, e3, e4]
      have e5 : t' * (1 - r) = t' * (1 - r) / t * t := by field_simp
      generalize t' * (1 - r) / t = u at e5 ⊢
      rw [e5]; module
  have gz : gap s σ c z = (1 - t) • x := by rw [gap, et, ← hx]; module
  have gb : gap s σ c b = ((1 - r) - t' * (1 - r)) • x := by rw [gap, et', eb']; module
  have hm := hmax b
  rw [gz, gb, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs] at hm
  have hm := le_of_mul_le_mul_right hm xpos
  -- the length of the hop bounds the gap of `z`
  have hperp : inner ℝ (s' (σ z) - s (σ z)) x = 0 := by
    have h4 : inner ℝ (s' (σ z) - s (σ z)) (s (σ z) - s c) = 0 := h3
    rw [et, inner_neg_right, inner_smul_right, neg_eq_zero] at h4
    exact (mul_eq_zero.1 h4).resolve_left ht.ne'
  have h5 : inner ℝ (s' z - s z) x = -((1 - t) * ‖x‖ ^ 2) := by
    have h6 := congrArg (fun y => inner ℝ y x) hcl
    simp only [inner_add_left, hperp, add_zero, gz, inner_neg_left] at h6
    rw [inner_smul_left, real_inner_self_eq_norm_sq] at h6
    simpa using h6
  have h7 : |1 - t| * ‖x‖ ≤ ‖s' z - s z‖ := by
    have h8 := abs_real_inner_le_norm (s' z - s z) x
    rw [h5, abs_neg, abs_mul, abs_of_nonneg (sq_nonneg ‖x‖)] at h8
    refine le_of_mul_le_mul_right ?_ xpos
    calc _ = |1 - t| * ‖x‖ ^ 2 := by ring
      _ ≤ _ := h8
  have h10 := hl b hbz
  rw [dist_comm, dist_eq_norm, eb, norm_smul, Real.norm_of_nonneg hr.le, norm_sub_rev (s c), ← hx] at h10
  have h12 : 128 * |1 - t| ≤ r := by
    refine le_of_mul_le_mul_right ?_ xpos
    linarith
  have h13 := neg_abs_le ((1 - r) - t' * (1 - r))
  have h14 := le_abs_self (1 - t)
  linarith

/-- **Two hidden robots that hop do not close the longest gap**, also if both views are rotational: the view of the
partner is turned by the half-turn about `c`; then either the margin bound holds (`stable`, or `apart`), and `stable_pair`
applies, or the pair is excluded by `not_bothRotational`. -/
theorem no_two_rule_hops (ρ : HopRule) {s s' : Config k} {c z : Fin k} {σ : Equiv.Perm (Fin k)}
    (hs : Function.Injective s) (hN : NonLinear s) (hb : Balanced s c)
    (hσc : σ c = c) (hσσ : ∀ i, σ (σ i) = i) (hzc : z ≠ c)
    (hpar : ∀ i, i ≠ c → ∃ q : ℝ, gap s σ c i = q • (s c - s i))
    (hmax : ∀ i, ‖gap s σ c i‖ ≤ ‖gap s σ c z‖) (h0 : gap s σ c z ≠ 0)
    (hcl : (s' z - s z) + (s' (σ z) - s (σ z)) = -gap s σ c z)
    (h1 : RuleHop ρ s s' c z) (h2 : RuleHop ρ s s' c (σ z)) : False := by
  obtain ⟨-, v, hv, δ, hδ, e, hl⟩ := h1
  obtain ⟨-, v', hv', δ', hδ', e', hl'⟩ := h2
  have hwc : σ z ≠ c := fun h => hzc (σ.injective (h.trans hσc.symm))
  have hm := rule_margin_pos ρ hδ (hl c hzc.symm)
  have hm' := rule_margin_pos ρ hδ' (hl' c hwc.symm)
  have m1 := (ρ.margin_mem (hview s z)).2
  have m1' := (ρ.margin_mem (hview s (σ z))).2
  rw [e, e', add_sub_cancel_left, add_sub_cancel_left] at hcl
  have hS : 0 < ‖gap s σ c z‖ := norm_pos_iff.2 h0
  obtain ⟨l, hl0, hmin⟩ := (Finset.univ.filter fun l => l ≠ z).exists_min_image
    (fun l => dist (s z) (s l)) ⟨c, by simp [hzc.symm]⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl0 hmin
  have hd : 0 < dist (s z) (s l) := dist_pos.2 (hs.ne hl0.symm)
  -- the turned team
  have hg : Sim (AffineEquiv.pointReflection ℝ (s c)) 1 :=
    ⟨one_pos, fun x y => by
      rw [one_mul, AffineEquiv.pointReflection_apply, AffineEquiv.pointReflection_apply]
      simp [dist_eq_norm, norm_sub_rev]⟩
  have hgl : ∀ u, (AffineEquiv.pointReflection ℝ (s c)).linear u = -u := fun u => by
    have h3 := lin_sub (AffineEquiv.pointReflection ℝ (s c)) u 0
    rw [sub_zero] at h3
    rw [h3, AffineEquiv.pointReflection_apply, AffineEquiv.pointReflection_apply]
    simp
  obtain ⟨t, htdef⟩ : ∃ t : Config k, t = fun i => AffineEquiv.pointReflection ℝ (s c) (s (σ i)) :=
    ⟨_, rfl⟩
  have ht : Function.Injective t := by
    rw [htdef]
    exact (AffineEquiv.pointReflection ℝ (s c)).injective.comp (hs.comp σ.injective)
  have htg : ∀ j, s j - t j = gap s σ c j := fun j => by
    rw [htdef]
    show s j - AffineEquiv.pointReflection ℝ (s c) (s (σ j)) = _
    rw [AffineEquiv.pointReflection_apply, vsub_eq_sub, vadd_eq_add, gap]
    abel
  have hview' : hview t z =
      hact (AffineEquiv.pointReflection ℝ (s c)) (hview s (σ z)) := by
    rw [htdef, hview_act (AffineEquiv.pointReflection ℝ (s c)) (fun i => s (σ i)) z, hview_perm]
  obtain ⟨hmg, hln⟩ := ρ.equiv _ _ (hview s (σ z)) hg
  have hln := hln v' hv'
  rw [dirOf, hgl, inv_one, one_smul, ← hview'] at hln
  rw [← hview'] at hmg
  have hcls : ∀ j i, i ≠ z → dist (s j) (t j) ≤ ‖gap s σ c z‖ / dist (s z) (s l) * dist (s z) (s i) := by
    intro j i hi
    rw [dist_eq_norm, htg]
    calc ‖gap s σ c j‖ ≤ ‖gap s σ c z‖ := hmax j
      _ = ‖gap s σ c z‖ / dist (s z) (s l) * dist (s z) (s l) := (div_mul_cancel₀ _ hd.ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (hmin i hi) (by positivity)
  have tw : Twin (‖gap s σ c z‖ / dist (s z) (s l)) (hview s z) (hview t z) :=
    ⟨by positivity, k, s, t, z, hs, ht, hcls, rfl, rfl⟩
  have st : min (ρ.margin (hview s z)) (ρ.margin (hview t z)) * |wedge v (-v')| ≤
      ‖gap s σ c z‖ / dist (s z) (s l) := by
    by_cases hrot : BothRotational (hview s z) (hview t z)
    · have h3 : ρ.margin (hview s z) ≤ ‖gap s σ c z‖ / dist (s z) (s l) := by
        by_contra hlt
        rw [not_le] at hlt
        refine not_bothRotational hs ht hN hzc.symm (dn_twin hs hcls)
          (σ := ρ.margin (hview s z) * 8) (by linarith) (fun a ha b hb hne =>
            ρ.apart (hview s z) _ (Finset.mem_image_of_mem _ ha) _ (Finset.mem_image_of_mem _ hb) hne)
          (by rwa [htg]) ?_ (fun i hi => by rw [htg]; exact hpar i hi)
          (fun i => by rw [htg, htg]; exact hmax i) hrot
        rw [htg, gap, hσc, sub_self, add_zero]
      have h4 : |wedge v (-v')| ≤ 1 := by
        simpa [ρ.unit _ v hv, ρ.unit _ v' hv'] using HiddenRuleDesign.abs_wedge_le v (-v')
      exact (mul_le_of_le_one_right (le_min (ρ.margin_mem _).1 (ρ.margin_mem _).1) h4).trans
        ((min_le_left _ _).trans h3)
    · exact ρ.stable _ _ _ tw hrot v hv _ hln
  rw [hmg] at st
  have st : min (ρ.margin (hview s z)) (ρ.margin (hview s (σ z))) * |wedge v v'| ≤
      ‖gap s σ c z‖ / dist (s z) (s l) := by
    have h3 : wedge v (-v') = -wedge v v' := by simp [wedge]; ring
    rwa [h3, abs_neg] at st
  have gsym : gap s σ c (σ z) = gap s σ c z := by rw [gap, gap, hσσ, add_comm]
  have cv : ρ.margin (hview s z) * ‖gap s σ c z‖ ≤ |wedge v (gap s σ c z)| := by
    obtain ⟨q, hq⟩ := hpar z hzc
    rw [hq]; exact rule_clear_centre ρ hs hN hb hzc.symm hv q
  have cw : ρ.margin (hview s (σ z)) * ‖gap s σ c z‖ ≤ |wedge v' (gap s σ c z)| := by
    obtain ⟨q, hq⟩ := hpar (σ z) hwc
    rw [← gsym, hq]; exact rule_clear_centre ρ hs hN hb hwc.symm hv' q
  -- the lengths
  have l1 := hl l hl0
  have l2 := hl' (σ l) (σ.injective.ne hl0)
  have hdist : dist (s (σ z)) (s (σ l)) ≤ dist (s z) (s l) + 2 * (δ + δ') := by
    have hSle : ‖gap s σ c z‖ ≤ δ + δ' := by
      rw [← norm_neg, ← hcl]
      refine (norm_add_le _ _).trans (le_of_eq ?_)
      rw [norm_smul, norm_smul, ρ.unit _ v hv, ρ.unit _ v' hv', Real.norm_of_nonneg hδ.le,
        Real.norm_of_nonneg hδ'.le, mul_one, mul_one]
    rw [dist_eq_norm, dist_eq_norm, show s (σ z) - s (σ l) =
      (gap s σ c z - gap s σ c l) - (s z - s l) by simp only [gap]; abel]
    have h3 := norm_sub_le (gap s σ c z - gap s σ c l) (s z - s l)
    have h4 := norm_sub_le (gap s σ c z) (gap s σ c l)
    have h5 := hmax l
    linarith
  have q1 : ρ.margin (hview s z) ^ 2 ≤ 1 := pow_le_one₀ hm.le m1
  have q2 : ρ.margin (hview s (σ z)) ^ 2 ≤ 1 := pow_le_one₀ hm'.le m1'
  have q0 : 0 ≤ ρ.margin (hview s (σ z)) ^ 2 := sq_nonneg _
  have k1 : 128 * δ ≤ dist (s z) (s l) := l1.trans (mul_le_of_le_one_left hd.le q1)
  have k2 := mul_le_mul_of_nonneg_left hdist q0
  have k3 := mul_le_mul_of_nonneg_left k1 q0
  have k4 := mul_le_mul_of_nonneg_right q2 hδ'.le
  exact stable_pair hS hm hm' hδ.le hδ'.le hd (by linarith) (by nlinarith) cv cw st hcl

/-! ## C2 -/

/-- **C2: a level over the new rule makes no new opposite pair.**  If the team is symmetric about `c` at some moment of a level
that obeys `RuleLevel`, then every pair that is opposite then was opposite at the beginning of the level.  Hidden robots with
a rotational view hop, too. -/
theorem pairsFrom_of_ruleLevel (ρ : HopRule) {s s' : Config k} {c : Fin k} (hk : 3 ≤ k)
    (hs : Function.Injective s) (hN : NonLinear s) (H : RuleLevel ρ s s')
    (h : HalfTurnAbout s' c) : PairsFrom s s' c := by
  obtain ⟨hbal, hc⟩ := H.fix (by omega) h
  obtain ⟨σ, hσ, hb⟩ := balanced_of_halfTurn H.inj H.block h
  have hσc : σ c = c := H.inj (by rw [hσ, pointReflection_eq]; abel)
  have hσσ : ∀ i, σ (σ i) = i := fun i => H.inj (by
    rw [hσ, hσ, pointReflection_eq, pointReflection_eq]; abel)
  have hop : ∀ i, s' i = s i ∨ (SeesOpaque s i c ∧ PerpHop s s' c i) ∨ RuleHop ρ s s' c i := by
    rcases H.centre c hbal with h1 | h1
    · have : Nontrivial (Fin k) := Fin.nontrivial_iff_two_le.2 (by omega)
      obtain ⟨i, hi⟩ := exists_ne c
      refine absurd (sbtw_iff_opp.2 ⟨H.inj.ne hi, 1, one_pos, ?_⟩) (h1 i (σ i))
      rw [hσ, pointReflection_eq]; module
    · exact h1.2
  have hcl : ∀ i, (s' i - s i) + (s' (σ i) - s (σ i)) = -gap s σ c i := fun i => by
    rw [hσ, pointReflection_eq, hc, gap]; abel
  have hpar : ∀ i, i ≠ c → ∃ q : ℝ, gap s σ c i = q • (s c - s i) := fun i hi => by
    obtain ⟨-, t, -, e⟩ := sbtw_iff_opp.1 (hb i hi)
    exact ⟨t - 1, by rw [gap, e]; module⟩
  suffices h0 : ∀ i, gap s σ c i = 0 by
    intro i j e
    have hj : j = σ i := H.inj (by rw [e, hσ])
    have h1 := h0 i
    rw [hj, pointReflection_eq, ← sub_eq_zero, ← h1, gap]; abel
  have : Nonempty (Fin k) := ⟨c⟩
  obtain ⟨z, hmax⟩ := Finite.exists_max fun i => ‖gap s σ c i‖
  by_contra hne
  have h0 : gap s σ c z ≠ 0 := fun h0 => hne fun i => by
    have := hmax i
    rw [h0, norm_zero] at this
    exact norm_le_zero_iff.1 this
  have hzc : z ≠ c := fun e => h0 (by rw [e, gap, hσc, sub_self, add_zero])
  have hwc : σ z ≠ c := fun h => hzc (σ.injective (h.trans hσc.symm))
  have gsym : gap s σ c (σ z) = gap s σ c z := by rw [gap, gap, hσσ, add_comm]
  -- one robot hops, the other one does not
  have one : ∀ z, z ≠ c → gap s σ c z ≠ 0 → (∀ i, ‖gap s σ c i‖ ≤ ‖gap s σ c z‖) →
      RuleHop ρ s s' c z →
      (s' (σ z) = s (σ z) ∨ (SeesOpaque s (σ z) c ∧ PerpHop s s' c (σ z))) → False := by
    rintro z hzc h0 hmax ⟨hns, v, hv, δ, hδ, e, hl⟩ (h2 | ⟨h2, h3⟩)
    · have hm := rule_margin_pos ρ hδ (hl c hzc.symm)
      have h3 := hcl z
      rw [h2, sub_self, add_zero, e, add_sub_cancel_left] at h3
      obtain ⟨q, hq⟩ := hpar z hzc
      have h4 := rule_clear_centre ρ hs hN hbal hzc.symm hv q
      have h5 : gap s σ c z = (-δ) • v := by rw [neg_smul, h3, neg_neg]
      have h6 : wedge v (gap s σ c z) = 0 := by rw [h5]; simp [wedge]; ring
      rw [← hq, h6, abs_zero] at h4
      have := mul_pos hm (norm_pos_iff.2 h0)
      linarith
    · refine no_mixed_short hs hσc hb hzc hmax (hcl z) hns (fun j hj => ?_) h2 h3
      rw [e, add_sub_cancel_left, norm_smul, ρ.unit _ v hv, mul_one, Real.norm_of_nonneg hδ.le]
      obtain ⟨m0, m1⟩ := ρ.margin_mem (hview s z)
      exact (hl j hj).trans (mul_le_of_le_one_left dist_nonneg (pow_le_one₀ m0 m1))
  have soft : ∀ i, (s' i = s i ∨ (SeesOpaque s i c ∧ PerpHop s s' c i)) → PerpHop s s' c i := by
    rintro i (h1 | h1)
    · simp [PerpHop, h1]
    · exact h1.2
  rcases or_assoc.2 (hop z) with h1 | h1 <;> rcases or_assoc.2 (hop (σ z)) with h2 | h2
  · refine h0 ?_
    have h3 := SteeringForced.perp_pair hc (hb z hzc) (soft _ h1) (soft _ h2) (hσ z)
    rw [gap, h3, pointReflection_eq]; abel
  · refine one (σ z) hwc (by rwa [gsym]) (by rwa [gsym]) h2 ?_
    rwa [hσσ]
  · exact one z hzc h0 hmax h1 h2
  · exact no_two_rule_hops ρ hs hN hbal hσc hσσ hzc hpar hmax h0 (hcl z) h1 h2

/-- **No live pair is ever steered**, if the run is cut into levels over the new rule.  This is what the assembly of the row needs
from A2 and C2; that the runs of a program are cut into such levels is not proved here. -/
theorem noLiveSteering_of_ruleLevels {alg : PlaneAlgo axes_mobility_async k} (hk : 3 ≤ k)
    {ρ : HopRule} {r : PlaneMobilityRun axes_mobility_async alg} {T₀ : ℕ} {T : ℕ → ℕ}
    (H : RuleLevels ρ r.posAt T₀ T) (hN : ∀ t ≥ T₀, NonLinear (r.posAt t))
    (h0 : ∀ t ≤ T₀, NoLiveSteering r t) (t : ℕ) : NoLiveSteering r t := by
  obtain ⟨hT0, hcov, hT, hL, hR⟩ := H
  have ge : ∀ h, T₀ ≤ T h := fun h => hT0.ge.trans (monotone_nat_of_le_succ hT (Nat.zero_le h))
  have step : ∀ h t, T h ≤ t → t ≤ T (h + 1) → NoLiveSteering r (T h) → NoLiveSteering r t := by
    intro h t h1 h2 ih c a b hac ha hb hs e
    have L := hL h t h1 h2
    obtain ⟨hbal, hfix⟩ := L.fix (by omega) hs
    have hp := pairsFrom_of_ruleLevel ρ hk (hL h _ le_rfl (hT h)).inj (hN _ (ge h)) L hs
    obtain ⟨g1, g2, g3⟩ := ih c a b hac ha hb (hp.halfTurn hs) (hp a b e)
    refine ⟨fun u hu => ?_, g2, g3⟩
    rcases le_total u (T h) with h3 | h3
    · exact g1 u h3
    · exact (hR h u t c h3 hu h2 hbal hfix).trans (g1 _ le_rfl)
  have base : ∀ h, NoLiveSteering r (T h) := fun h => by
    induction h with
    | zero => rw [hT0]; exact h0 _ le_rfl
    | succ h ih => exact step h _ (hT h) le_rfl ih
  rcases le_total t T₀ with h | h
  · exact h0 t h
  · obtain ⟨n, h1, h2⟩ := hcov t h
    exact step n t h1 h2 (base n)

/-! ## Sight of the centre is kept from the beginning of a level on -/

/-- **Without a new block no sight is lost**: a robot that sees `c` in `s` sees it in `s'`. -/
theorem sees_of_noNewBlock {s s' : Config k} (hs' : Function.Injective s') (H : NoNewBlock s s')
    {i c : Fin k} (h : SeesOpaque s i c) : SeesOpaque s' i c := by
  intro l hl hlc hm
  rw [openSegment_eq_image_lineMap] at hm
  by_cases hic : i = c
  · subst hic
    obtain ⟨r, -, hr⟩ := hm
    rw [AffineMap.lineMap_same_apply] at hr
    exact hl (hs' hr.symm)
  · refine h l hl hlc ?_
    rw [openSegment_eq_image_lineMap]
    exact (sbtw_iff_mem_image_Ioo_and_ne.1
      (H i l c (sbtw_iff_mem_image_Ioo_and_ne.2 ⟨hm, hs'.ne hic⟩))).1

/-- **The part of 'sight is kept' that holds for every table**: if the run is cut into levels, a robot that sees `c` at the
*beginning* of a level sees `c` at every later time.  A robot that comes to see `c` *within* a level can lose it again, see the
module docstring. -/
theorem sight_kept_of_ruleLevels {ρ : HopRule} {pos : ℕ → Config k} {T₀ : ℕ} {T : ℕ → ℕ}
    (H : RuleLevels ρ pos T₀ T) {h : ℕ} {i c : Fin k} (hi : SeesOpaque (pos (T h)) i c) {t : ℕ}
    (ht : T h ≤ t) : SeesOpaque (pos t) i c := by
  obtain ⟨hT0, hcov, hT, hL, -⟩ := H
  have mono := monotone_nat_of_le_succ hT
  have step : ∀ n t, T n ≤ t → t ≤ T (n + 1) → SeesOpaque (pos (T n)) i c →
      SeesOpaque (pos t) i c := fun n t h1 h2 h3 =>
    sees_of_noNewBlock (hL n t h1 h2).inj (hL n t h1 h2).block h3
  have base : ∀ n, h ≤ n → SeesOpaque (pos (T n)) i c := fun n hn => by
    induction n, hn using Nat.le_induction with
    | base => exact hi
    | succ n _ ih => exact step n _ (hT n) le_rfl ih
  obtain ⟨n, h1, h2⟩ := hcov t (hT0.ge.trans ((mono (Nat.zero_le h)).trans ht))
  rcases le_total h n with hn | hn
  · exact step n t h1 h2 (base n hn)
  · rcases hn.eq_or_lt with rfl | hlt
    · exact step _ t h1 h2 hi
    · have : t = T h := le_antisymm (h2.trans (mono hlt)) ht
      rw [this]; exact hi

end Level

end

end MobilityMatters.Survey.MutualVisibility.MobilityAsync.HiddenRuleTwo
