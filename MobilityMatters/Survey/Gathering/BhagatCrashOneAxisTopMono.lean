module

public import MobilityMatters.Survey.Gathering.BhagatCrashOneAxisProgram
public import MobilityMatters.Survey.Gathering.BhagatCrashOneAxisCapture

@[expose] public section

/-!
# `GatheringObstructed`: the maximal height never decreases

Hub task #1195 piece ([Bhagat2016Faulttolerant] §4.3, first step of Lemma 6 / Theorem 3): in an event
run whose every *Compute* follows the global rule `hrule` of `bhagatProg`, the maximal height of the
robots never decreases: for every robot `i` at time `t` some robot is at least as high at `t + 1`.

| Source | Lean name | Status |
|---|---|---|
| [Bhagat2016Faulttolerant] Algorithm GatheringObstructed p.58-59: every target is strictly North, straight South (only with seen points of the own line on both sides), or the own point | `tm_dest`, `tm_stop` | PROVED |
| [Bhagat2016Faulttolerant] §4.3, Lemma 6 / Theorem 3 p.60-61, first step (the northernmost line never moves down), task #1220 | `height_mono` | PROVED (over the ASYNC event runs, under `hrule`) |

Proof (task #1220; an inductive form of the argument of #1195): the invariant `TmInv` says (1) a
robot at the maximal height that is *committed downwards* (`TmDown`: moving to a target strictly
below it, or holding a snapshot with a point of its line strictly West of it) has, at that time, a
robot at the maximal height strictly West of it; (2) no robot moves horizontally (a target in
progress is the robot's point or at another height). By (1) the westmost robot at the maximal
height is not committed downwards, so by (2) it stays or rises (`tm_west`): the maximal height does
not decrease. The invariant is preserved: a new downward commitment comes from a *Look* (the West
point is a robot of the configuration) or from a *Compute* on a snapshot committing downwards
(`tm_stop`), and the westmost robot at the maximal height keeps its place while the maximal height
stays the same.
-/

namespace MobilityMatters.Survey.Gathering.BhagatCrashOneAxisTopMono

open MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Plane
open MobilityMatters.Survey.Gathering.BhagatCrashOneAxisProgram

/-- A point of a segment, by its parameter `b` (heights). -/
theorem tm_seg {x y z : P} (h : z ∈ segment ℝ x y) :
    ∃ b : ℝ, 0 ≤ b ∧ b ≤ 1 ∧ (b = 0 → z = x) ∧ (b = 1 → z = y) ∧
      z 1 = x 1 + b * (y 1 - x 1) := by
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := h
  have : a = 1 - b := by linarith
  subst this
  refine ⟨b, hb, by linarith, fun h0 => ?_, fun h1 => ?_, ?_⟩
  · subst h0; simp
  · subst h1; simp
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring

/-- **The destination** is the own point, strictly North, or strictly South with a seen point of
the own line strictly West. -/
theorem tm_dest (b : Bool) (p : P) (S : Finset P) :
    bdestB b p S = p ∨ p 1 < (bdestB b p S) 1 ∨
      ((bdestB b p S) 1 < p 1 ∧ ∃ x ∈ S, x 1 = p 1 ∧ x 0 < p 0) := by
  have hwest : ((linePts p S).filter (fun x => x 0 < p 0)).Nonempty →
      ∃ x ∈ S, x 1 = p 1 ∧ x 0 < p 0 := by
    rintro ⟨x, hx⟩
    simp only [linePts, Finset.mem_filter] at hx
    exact ⟨x, hx.1.1, hx.1.2.1, hx.2⟩
  by_cases hup : (upPts p S).Nonempty
  · unfold bdestB
    simp only [hup, ↓reduceDIte]
    split_ifs
    all_goals first
      | exact Or.inl rfl
      | exact Or.inr (Or.inl (by
          rw [bc_vec1]
          exact (Finset.lt_inf'_iff _).2 fun x hx => (Finset.mem_filter.1 hx).2))
  · by_cases hl : (linePts p S).Nonempty
    · have hd0 : 0 < (linePts p S).inf' hl (fun x => |x 0 - p 0|) := by
        refine (Finset.lt_inf'_iff hl).2 fun x hx => ?_
        simp only [linePts, Finset.mem_filter] at hx
        exact abs_pos.2 (sub_ne_zero.2 fun h => hx.2.2 (bc_ext h hx.2.1))
      have hs : ∀ hd : (downPts p S).Nonempty, (downPts p S).sup' hd (fun x => x 1) < p 1 :=
        fun hd => (Finset.sup'_lt_iff hd).2 fun x hx => (Finset.mem_filter.1 hx).2
      unfold bdestB
      simp only [hup, hl, ↓reduceDIte]
      split_ifs with hb hd hw
      · exact Or.inr (Or.inr ⟨by rw [bc_vec1]; linarith [hs hd], hwest hb.1⟩)
      · exact Or.inr (Or.inr ⟨by rw [bc_vec1]; linarith, hwest hb.1⟩)
      · exact Or.inr (Or.inl (by rw [bc_vec1]; linarith))
      · exact Or.inr (Or.inl (by rw [bc_vec1]; linarith))
    · have h : bdestB b p S = p := by
        unfold bdestB
        simp only [hup, hl, ↓reduceDIte]
      exact Or.inl h

/-- **The stop of a move** to the destination: the own point or at another height, and below the
robot only with a seen point of its line strictly West. -/
theorem tm_stop (b : Bool) (p : P) (S : Finset P) (τ : ℝ) :
    (stopPoint p (bdestB b p S) τ 1 = p ∨ (stopPoint p (bdestB b p S) τ 1) 1 ≠ p 1) ∧
      ((stopPoint p (bdestB b p S) τ 1) 1 < p 1 → ∃ x ∈ S, x 1 = p 1 ∧ x 0 < p 0) := by
  obtain ⟨c, hc0, -, hcz, -, hc⟩ := tm_seg (stopPoint_mem_segment p (bdestB b p S) τ 1)
  rcases tm_dest b p S with hd | hd | ⟨hd, hw⟩
  · have hc' : c * ((bdestB b p S) 1 - p 1) = 0 := by rw [hd, sub_self, mul_zero]
    refine ⟨?_, fun h => ?_⟩
    · left
      rw [hd]
      have h1 := stopPoint_mem_segment p p τ 1
      rw [segment_same] at h1
      exact Set.mem_singleton_iff.1 h1
    · linarith
  · refine ⟨?_, fun h => ?_⟩
    · by_cases hc0' : c = 0
      · exact Or.inl (hcz hc0')
      · right
        intro h
        nlinarith [mul_pos (lt_of_le_of_ne hc0 (Ne.symm hc0')) (sub_pos.2 hd)]
    · nlinarith [mul_nonneg hc0 (sub_nonneg.2 hd.le)]
  · refine ⟨?_, fun _ => hw⟩
    by_cases hc0' : c = 0
    · exact Or.inl (hcz hc0')
    · right
      intro h
      nlinarith [mul_pos (lt_of_le_of_ne hc0 (Ne.symm hc0')) (sub_pos.2 hd)]

/-- How a position changes in one event (`EState.pos_run` for an event run of the plane). -/
theorem tm_pos {axes : PlaneAxes} {k : ℕ} {alg : PlaneAlgo axes k}
    (r : PlaneEventRun axes alg) (t : ℕ) (i : Fin k) :
    r.posAt (t + 1) i = r.posAt t i ∨ ∃ y : P, (r.state t).phase i = .moving y ∧
      (r.posAt (t + 1) i ∈ segment ℝ (r.posAt t i) y ∨ r.posAt (t + 1) i = y) :=
  MobilityMatters.Assemble.PlaneEvents.EState.pos_run (alg := PlaneAlgo.algorithm axes alg)
    (paths := MobilityMatters.Assemble.PlaneEvents.planePaths axes alg)
    (r.state t) (r.adv t) (r.ev t) i

open MobilityMatters.Assemble.PlaneEvents in
/-- A robot holding a snapshot after an event held it before, or was waiting. -/
theorem tm_looked_prev {axes : PlaneAxes} {k : ℕ} {alg : PlaneAlgo axes k}
    (r : PlaneEventRun axes alg) (t : ℕ) (j : Fin k) :
    ∀ a cf, (r.state (t + 1)).phase j = .looked a cf →
      (r.state t).phase j = .looked a cf ∨ (r.state t).phase j = .idle := by
  intro a cf h
  have h' : ((r.state t).run (PlaneAlgo.algorithm axes alg)
      (planePaths axes alg) (r.adv t) (r.ev t)).phase j = .looked a cf := h
  generalize r.state t = s at h' ⊢
  generalize r.ev t = e at h' ⊢
  generalize r.adv t = adv at h'
  rcases e with _ | i | i | ⟨i, q⟩ | i
  · exact Or.inl h'
  · simp only [EState.run] at h'
    split at h'
    · next hpi =>
      dsimp only at h'
      by_cases hji : j = i
      · subst hji
        exact Or.inr hpi
      · rw [Function.update_of_ne hji] at h'
        exact Or.inl h'
    · exact Or.inl h'
  · simp only [EState.run] at h'
    split at h'
    · dsimp only at h'
      by_cases hji : j = i
      · subst hji
        rw [Function.update_self] at h'
        cases h'
      · rw [Function.update_of_ne hji] at h'
        exact Or.inl h'
    · exact Or.inl h'
  · simp only [EState.run] at h'
    split at h'
    · split at h' <;> (try dsimp only at h') <;> exact Or.inl h'
    · exact Or.inl h'
  · simp only [EState.run] at h'
    split at h'
    · dsimp only at h'
      by_cases hji : j = i
      · subst hji
        rw [Function.update_self] at h'
        cases h'
      · rw [Function.update_of_ne hji] at h'
        exact Or.inl h'
    · exact Or.inl h'

open MobilityMatters.Assemble.PlaneEvents in
/-- A robot holding a snapshot after an event did not move in it, and held the same snapshot
before or took it of the current configuration. -/
theorem tm_looked {axes : PlaneAxes} {k : ℕ} {alg : PlaneAlgo axes k}
    (r : PlaneEventRun axes alg) (t : ℕ) (i : Fin k) :
    ∀ a cf, (r.state (t + 1)).phase i = .looked a cf →
      r.posAt (t + 1) i = r.posAt t i ∧
        ((r.state t).phase i = .looked a cf ∨ cf = (r.state t).seen) := by
  intro a cf h
  have hprev := tm_looked_prev r t i a cf h
  refine ⟨?_, ?_⟩
  · rcases tm_pos r t i with hp | ⟨y, hy, -⟩
    · exact hp
    · rcases hprev with hp | hp <;> rw [hp] at hy <;> cases hy
  · rcases hprev with hp | hp
    · exact Or.inl hp
    · right
      have hph := EState.phase_run (alg := PlaneAlgo.algorithm axes alg)
        (paths := planePaths axes alg) (r.state t) (r.adv t) (r.ev t) i
      have h' : ((r.state t).run (PlaneAlgo.algorithm axes alg)
          (planePaths axes alg) (r.adv t) (r.ev t)).phase i = .looked a cf := h
      rw [h', hp] at hph
      rcases hph with h1 | h1 | h1 | ⟨a', cf', h1, -⟩
      · cases h1
      · cases h1
      · exact (Phase.looked.inj h1).2
      · cases h1

/-- A position of the event system as a point of the plane. -/
abbrev tmPt {axes : PlaneAxes} {k : ℕ} {alg : PlaneAlgo axes k}
    (x : (PlaneAlgo.system axes alg).Pos) : P := x

/-- Robot `i` is **committed downwards** at time `t`: it moves to a target strictly below it, or
it holds a snapshot with a point of its line strictly West of it. -/
abbrev TmDown {axes : PlaneAxes} {k : ℕ} {alg : PlaneAlgo axes k}
    (r : PlaneEventRun axes alg) (t : ℕ) (i : Fin k) : Prop :=
  (∃ y : P, (r.state t).phase i = .moving y ∧ y 1 < r.posAt t i 1) ∨
    ∃ (a : (PlaneAlgo.system axes alg).Adv)
      (cf : Fin k → (PlaneAlgo.system axes alg).Pos × (PlaneAlgo.system axes alg).Light),
      (r.state t).phase i = .looked a cf ∧
      ∃ j, tmPt (cf j).1 1 = r.posAt t i 1 ∧ tmPt (cf j).1 0 < r.posAt t i 0

/-- **The invariant**: a robot at the maximal height committed downwards has a robot at the
maximal height strictly West of it; no robot moves horizontally. -/
abbrev TmInv {axes : PlaneAxes} {k : ℕ} {alg : PlaneAlgo axes k}
    (r : PlaneEventRun axes alg) (t : ℕ) : Prop :=
  (∀ i, (∀ j, r.posAt t j 1 ≤ r.posAt t i 1) → TmDown r t i →
      ∃ j, r.posAt t j 1 = r.posAt t i 1 ∧ r.posAt t j 0 < r.posAt t i 0) ∧
    ∀ i (y : P), (r.state t).phase i = .moving y → y = r.posAt t i ∨ y 1 ≠ r.posAt t i 1

theorem tm_base {axes : PlaneAxes} {k : ℕ} {alg : PlaneAlgo axes k}
    (r : PlaneEventRun axes alg) : TmInv r 0 := by
  have h0 : ∀ i, (r.state 0).phase i = .idle := fun _ => rfl
  refine ⟨fun i _ hD => ?_, fun i y hy => ?_⟩
  · rcases hD with ⟨y, hy, -⟩ | ⟨a, cf, hl, -⟩
    · rw [h0] at hy; cases hy
    · rw [h0] at hl; cases hl
  · rw [h0] at hy; cases hy

/-- **The westmost robot at the maximal height** is not committed downwards: it stays or rises. -/
theorem tm_west {axes : PlaneAxes} {k : ℕ} {alg : PlaneAlgo axes k}
    (r : PlaneEventRun axes alg) (t : ℕ) (hI : TmInv r t) (i : Fin k) :
    ∃ w, (∀ j, r.posAt t j 1 ≤ r.posAt t w 1) ∧
      (∀ j, r.posAt t j 1 = r.posAt t w 1 → r.posAt t w 0 ≤ r.posAt t j 0) ∧
      (r.posAt (t + 1) w = r.posAt t w ∨ r.posAt t w 1 < r.posAt (t + 1) w 1) := by
  obtain ⟨m, -, hm⟩ := Finset.exists_max_image Finset.univ (fun j => r.posAt t j 1)
    ⟨i, Finset.mem_univ i⟩
  obtain ⟨w, hwT, hw⟩ := Finset.exists_min_image
    (Finset.univ.filter (fun j => r.posAt t j 1 = r.posAt t m 1)) (fun j => r.posAt t j 0)
    ⟨m, Finset.mem_filter.2 ⟨Finset.mem_univ m, rfl⟩⟩
  have hwm : r.posAt t w 1 = r.posAt t m 1 := (Finset.mem_filter.1 hwT).2
  have hmax : ∀ j, r.posAt t j 1 ≤ r.posAt t w 1 := fun j => by
    rw [hwm]; exact hm j (Finset.mem_univ j)
  have hmin : ∀ j, r.posAt t j 1 = r.posAt t w 1 → r.posAt t w 0 ≤ r.posAt t j 0 :=
    fun j hj => hw j (Finset.mem_filter.2 ⟨Finset.mem_univ j, hj.trans hwm⟩)
  have hnD : ¬ TmDown r t w := fun hD => by
    obtain ⟨j, hj1, hj0⟩ := hI.1 w hmax hD
    have := hmin j hj1
    linarith
  refine ⟨w, hmax, hmin, ?_⟩
  rcases tm_pos r t w with hp | ⟨y, hy, hz⟩
  · exact Or.inl hp
  · have hny : ¬ y 1 < r.posAt t w 1 := fun h => hnD (Or.inl ⟨y, hy, h⟩)
    rcases hI.2 w y hy with hyp | hne
    · left
      rcases hz with hz | hz
      · rw [hyp, segment_same] at hz
        exact Set.mem_singleton_iff.1 hz
      · rw [hz, hyp]
    · have hgt : r.posAt t w 1 < y 1 := lt_of_le_of_ne (not_lt.1 hny) (Ne.symm hne)
      rcases hz with hz | hz
      · obtain ⟨b, hb0, -, hbz, -, hz1⟩ := tm_seg hz
        by_cases hb : b = 0
        · exact Or.inl (hbz hb)
        · right
          rw [hz1]
          nlinarith [mul_pos (lt_of_le_of_ne hb0 (Ne.symm hb)) (sub_pos.2 hgt)]
      · right
        rw [hz]
        exact hgt

/-- **One step**: the maximal height does not decrease, and the invariant is preserved. -/
theorem tm_step {axes : PlaneAxes} {k : ℕ} {alg : PlaneAlgo axes k}
    (r : PlaneEventRun axes alg)
    (hrule : ∀ t i a cf, r.ev t = .compute i → (r.state t).phase i = .looked a cf →
      ∃ (b : Bool) (τ : ℝ), (r.state (t + 1)).phase i =
        .moving (stopPoint (r.posAt t i)
          (bdestB b (r.posAt t i) (Finset.univ.image fun j => ((cf j).1 : P))) τ 1))
    (t : ℕ) (hI : TmInv r t) :
    (∀ i, ∃ j, r.posAt t i 1 ≤ r.posAt (t + 1) j 1) ∧ TmInv r (t + 1) := by
  have hmono : ∀ i, ∃ j, r.posAt t i 1 ≤ r.posAt (t + 1) j 1 := by
    intro i
    obtain ⟨w, hwmax, -, hwmv⟩ := tm_west r t hI i
    refine ⟨w, (hwmax i).trans ?_⟩
    rcases hwmv with h | h
    · exact (congrArg (fun v : P => v 1) h).ge
    · exact h.le
  refine ⟨hmono, ?_, ?_⟩
  · intro i himax hD
    have hall : ∀ l, r.posAt t l 1 ≤ r.posAt (t + 1) i 1 := fun l => by
      obtain ⟨j, hj⟩ := hmono l
      exact hj.trans (himax j)
    have viaI : r.posAt (t + 1) i = r.posAt t i → TmDown r t i →
        ∃ j, r.posAt t j 1 = r.posAt (t + 1) i 1 ∧ r.posAt t j 0 < r.posAt (t + 1) i 0 := by
      intro hpi hDt
      have hmaxt : ∀ l, r.posAt t l 1 ≤ r.posAt t i 1 := fun l => by
        rw [← hpi]; exact hall l
      obtain ⟨j, hj1, hj0⟩ := hI.1 i hmaxt hDt
      exact ⟨j, by rw [hpi]; exact hj1, by rw [hpi]; exact hj0⟩
    have hkey : ∃ j, r.posAt t j 1 = r.posAt (t + 1) i 1 ∧
        r.posAt t j 0 < r.posAt (t + 1) i 0 := by
      rcases hD with ⟨y, hy, hylt⟩ | ⟨a, cf, hl, j, hj1, hj0⟩
      · rcases BhagatCrashOneAxisCapture.phase_moving_step r t i y hy with hm | ⟨hev, a, cf, hl⟩
        · rcases tm_pos r t i with hp | ⟨y', hy', hz | hz⟩
          · exact viaI hp (Or.inl ⟨y, hm, by rw [← hp]; exact hylt⟩)
          · rw [hm] at hy'
            have hyy := MobilityMatters.Assemble.PlaneEvents.Phase.moving.inj hy'
            rw [← hyy] at hz
            obtain ⟨b, hb0, hb1, hbz, -, hz1⟩ := tm_seg hz
            have hlt : y 1 < r.posAt t i 1 := by
              by_contra hc
              nlinarith [mul_nonneg (sub_nonneg.2 hb1) (sub_nonneg.2 (not_lt.1 hc))]
            have hle : r.posAt (t + 1) i 1 ≤ r.posAt t i 1 := by
              nlinarith [mul_nonneg hb0 (sub_nonneg.2 hlt.le)]
            have heq1 : r.posAt (t + 1) i 1 = r.posAt t i 1 := le_antisymm hle (hall i)
            have hb : b = 0 := by
              have h2 : b * (y 1 - r.posAt t i 1) = 0 := by linarith
              rcases mul_eq_zero.1 h2 with h3 | h3
              · exact h3
              · exact absurd h3 (sub_ne_zero.2 hlt.ne)
            exact viaI (hbz hb) (Or.inl ⟨y, hm, hlt⟩)
          · rw [hm] at hy'
            have hyy := MobilityMatters.Assemble.PlaneEvents.Phase.moving.inj hy'
            rw [hz, ← hyy] at hylt
            exact absurd hylt (lt_irrefl _)
        · obtain ⟨b, τ, hτ⟩ := hrule t i a cf hev hl
          rw [hτ] at hy
          have hyy := MobilityMatters.Assemble.PlaneEvents.Phase.moving.inj hy
          have hp : r.posAt (t + 1) i = r.posAt t i := by
            rcases tm_pos r t i with hp | ⟨y', hy', -⟩
            · exact hp
            · rw [hl] at hy'; cases hy'
          rw [hp, ← hyy] at hylt
          obtain ⟨x, hxS, hx1, hx0⟩ := (tm_stop b _ _ τ).2 hylt
          obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hxS
          exact viaI hp (Or.inr ⟨a, cf, hl, j, hx1, hx0⟩)
      · obtain ⟨hp, hprev | hcf⟩ := tm_looked r t i a cf hl
        · exact viaI hp (Or.inr ⟨a, cf, hprev, j, by rw [← hp]; exact hj1,
            by rw [← hp]; exact hj0⟩)
        · subst hcf
          exact ⟨j, hj1, hj0⟩
    obtain ⟨j, hj1, hj0⟩ := hkey
    obtain ⟨w, hwmax, hwmin, hwmv⟩ := tm_west r t hI i
    have hHw : r.posAt t w 1 = r.posAt (t + 1) i 1 :=
      le_antisymm (hall w) (by rw [← hj1]; exact hwmax j)
    have hwx : r.posAt t w 0 ≤ r.posAt t j 0 := hwmin j (by rw [hj1, hHw])
    rcases hwmv with hw | hw
    · exact ⟨w, by rw [hw]; exact hHw, by rw [hw]; linarith⟩
    · exfalso
      have := himax w
      linarith
  · intro i y hy
    rcases BhagatCrashOneAxisCapture.phase_moving_step r t i y hy with hm | ⟨hev, a, cf, hl⟩
    · have hM := hI.2 i y hm
      rcases tm_pos r t i with hp | ⟨y', hy', hz⟩
      · rw [hp]; exact hM
      · rw [hm] at hy'
        have hyy := MobilityMatters.Assemble.PlaneEvents.Phase.moving.inj hy'
        rw [← hyy] at hz
        rcases hz with hz | hz
        · rcases hM with hyp | hne
          · left
            rw [hyp, segment_same] at hz
            rw [Set.mem_singleton_iff.1 hz, hyp]
          · obtain ⟨b, -, -, -, hby, hz1⟩ := tm_seg hz
            by_cases hb : b = 1
            · exact Or.inl (hby hb).symm
            · right
              intro h
              have h2 : (1 - b) * (y 1 - r.posAt t i 1) = 0 := by linear_combination h + hz1
              rcases mul_eq_zero.1 h2 with h3 | h3
              · exact hb (by linarith)
              · exact hne (by linarith)
        · exact Or.inl hz.symm
    · obtain ⟨b, τ, hτ⟩ := hrule t i a cf hev hl
      rw [hτ] at hy
      have hyy := MobilityMatters.Assemble.PlaneEvents.Phase.moving.inj hy
      have hp : r.posAt (t + 1) i = r.posAt t i := by
        rcases tm_pos r t i with hp | ⟨y', hy', -⟩
        · exact hp
        · rw [hl] at hy'; cases hy'
      rw [hp, ← hyy]
      exact (tm_stop b _ _ τ).1

theorem height_mono {axes : PlaneAxes} {k : ℕ} {alg : PlaneAlgo axes k}
    (r : PlaneEventRun axes alg)
    (hrule : ∀ t i a cf, r.ev t = .compute i → (r.state t).phase i = .looked a cf →
      ∃ (b : Bool) (τ : ℝ), (r.state (t + 1)).phase i =
        .moving (stopPoint (r.posAt t i)
          (bdestB b (r.posAt t i) (Finset.univ.image fun j => ((cf j).1 : P))) τ 1)) :
    ∀ t i, ∃ j, r.posAt t i 1 ≤ r.posAt (t + 1) j 1 := by
  have hall : ∀ t, TmInv r t := by
    intro t
    induction t with
    | zero => exact tm_base r
    | succ t ih => exact (tm_step r hrule t ih).2
  intro t i
  exact (tm_step r hrule t (hall t)).1 i

end MobilityMatters.Survey.Gathering.BhagatCrashOneAxisTopMono
