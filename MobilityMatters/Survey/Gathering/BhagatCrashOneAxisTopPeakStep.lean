module

public import MobilityMatters.Survey.Gathering.BhagatCrashOneAxisTopPeakDest

@[expose] public section

/-!
# `GatheringObstructed`: the triangle invariant is preserved by every event

Hub task #1252 piece ([Bhagat2016Faulttolerant] §4.3, Observation 2, Lemmas 5-7, p.60-61): in an
event run whose every *Compute* follows `hrule`, the invariant `TopPeakDefs.PkInv` at time `t`,
with `TopMono.TmInv` at `t`, gives the invariant at `t + 1`.

| Source | Lean name | Status |
|---|---|---|
| [Bhagat2016Faulttolerant] §4.3, Observation 2 (task #1310): the configuration stays good | `step_good` | PROVED |
| held snapshots stay good | `step_looked` | PROVED |
| targets in progress keep the side / top / base conditions | `step_moving` | PROVED |
| the invariant step | `pk_step` | PROVED |

Proof: a robot moves along the segment to its target (`ps_param`); the sides of the triangle are
convex (`ps_onL`, `ps_onR`), and a point of a side is admissible at its own height (`ps_topok`).
`step_good`: the maximal height does not decrease (`tm_step`); a robot at the new maximal height
stayed (then it was a top robot), or rose to a target strictly above every robot (clause 1: on a
side) or to a target at the old maximum (clause 2); the base corners never move (no horizontal
move, `TmInv`; a corner never targets down, clause 3).  `step_moving`: a *Compute* moves nobody
(`ps_compute_pos`); its target is controlled by `TopPeakDest.dest_good` on the robot's good
snapshot.
-/

namespace MobilityMatters.Survey.Gathering.BhagatCrashOneAxisTopPeakStep

open MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Plane
open MobilityMatters.Survey.Gathering.BhagatCrashOneAxisProgram
open MobilityMatters.Survey.Gathering.BhagatCrashOneAxisTopMono
open MobilityMatters.Survey.Gathering.BhagatCrashOneAxisTopPeakDefs

/-- A point on the way from `p` to `y`, by its parameter. -/
theorem ps_param {p y z : P} (hz : z ∈ segment ℝ p y ∨ z = y) :
    ∃ b : ℝ, 0 ≤ b ∧ b ≤ 1 ∧ z 0 = p 0 + b * (y 0 - p 0) ∧ z 1 = p 1 + b * (y 1 - p 1) := by
  rcases hz with ⟨a, b, ha, hb, hab, rfl⟩ | rfl
  · have ha' : a = 1 - b := by linarith
    subst ha'
    refine ⟨b, hb, by linarith, ?_, ?_⟩ <;>
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;> ring
  · exact ⟨1, zero_le_one, le_rfl, by ring, by ring⟩

theorem ps_btw {p y z : P} (hz : z ∈ segment ℝ p y ∨ z = y) :
    (p 1 ≤ y 1 → p 1 ≤ z 1 ∧ z 1 ≤ y 1) ∧ (y 1 ≤ p 1 → y 1 ≤ z 1 ∧ z 1 ≤ p 1) := by
  obtain ⟨b, hb0, hb1, -, h1⟩ := ps_param hz
  rw [h1]
  refine ⟨fun h => ⟨?_, ?_⟩, fun h => ⟨?_, ?_⟩⟩ <;> nlinarith

theorem ps_eqp {p y z : P} (hz : z ∈ segment ℝ p y ∨ z = y) (h1 : z 1 = p 1)
    (hne : y 1 ≠ p 1) : z = p := by
  obtain ⟨b, hb0, hb1, h0, h1'⟩ := ps_param hz
  have hb : b = 0 := by
    have hm : b * (y 1 - p 1) = 0 := by linarith
    rcases mul_eq_zero.1 hm with h | h
    · exact h
    · exact absurd (sub_eq_zero.1 h) hne
  exact bc_ext (by rw [h0, hb]; ring) (by rw [h1', hb]; ring)

theorem ps_eqy {p y z : P} (hz : z ∈ segment ℝ p y ∨ z = y) (h1 : z 1 = y 1)
    (hne : y 1 ≠ p 1) : z = y := by
  obtain ⟨b, hb0, hb1, h0, h1'⟩ := ps_param hz
  have hb : b = 1 := by
    have hm : (b - 1) * (y 1 - p 1) = 0 := by linarith
    rcases mul_eq_zero.1 hm with h | h
    · linarith
    · exact absurd (sub_eq_zero.1 h) hne
  exact bc_ext (by rw [h0, hb]; ring) (by rw [h1', hb]; ring)

theorem ps_stay {p y z : P} (hz : z ∈ segment ℝ p y ∨ z = y) (hyp : y = p) : z = p := by
  rcases hz with hz | hz
  · rw [hyp, segment_same] at hz
    exact Set.mem_singleton_iff.1 hz
  · rw [hz, hyp]

theorem ps_eqp' {p y z : P} (hz : z ∈ segment ℝ p y ∨ z = y) (h1 : z 1 = p 1)
    (hT : y = p ∨ y 1 ≠ p 1) : z = p :=
  hT.elim (ps_stay hz) (ps_eqp hz h1)

/-- The left side is convex. -/
theorem ps_onL {H0 xL xR : ℝ} {p y z : P} (hp : OnLeft H0 xL xR p) (hy : OnLeft H0 xL xR y)
    (hz : z ∈ segment ℝ p y ∨ z = y) : OnLeft H0 xL xR z := by
  obtain ⟨b, hb0, hb1, h0, h1⟩ := ps_param hz
  obtain ⟨hp1, hp2, hp3⟩ := hp
  obtain ⟨hy1, hy2, hy3⟩ := hy
  refine ⟨?_, ?_, ?_⟩
  · rw [h1]
    nlinarith [mul_nonneg hb0 (sub_nonneg.2 hy1), mul_nonneg (sub_nonneg.2 hb1) (sub_nonneg.2 hp1)]
  · rw [h1]
    nlinarith [mul_nonneg hb0 (sub_nonneg.2 hy2), mul_nonneg (sub_nonneg.2 hb1) (sub_nonneg.2 hp2)]
  · rw [h0, h1]
    linear_combination (1 - b) * hp3 + b * hy3

/-- The right side is convex. -/
theorem ps_onR {H0 xL xR : ℝ} {p y z : P} (hp : OnRight H0 xL xR p) (hy : OnRight H0 xL xR y)
    (hz : z ∈ segment ℝ p y ∨ z = y) : OnRight H0 xL xR z := by
  obtain ⟨b, hb0, hb1, h0, h1⟩ := ps_param hz
  obtain ⟨hp1, hp2, hp3⟩ := hp
  obtain ⟨hy1, hy2, hy3⟩ := hy
  refine ⟨?_, ?_, ?_⟩
  · rw [h1]
    nlinarith [mul_nonneg hb0 (sub_nonneg.2 hy1), mul_nonneg (sub_nonneg.2 hb1) (sub_nonneg.2 hp1)]
  · rw [h1]
    nlinarith [mul_nonneg hb0 (sub_nonneg.2 hy2), mul_nonneg (sub_nonneg.2 hb1) (sub_nonneg.2 hp2)]
  · rw [h0, h1]
    linear_combination (1 - b) * hp3 + b * hy3

theorem ps_same_l {H0 xL xR : ℝ} {p y z : P} (h : SameSide H0 xL xR p y)
    (hz : z ∈ segment ℝ p y ∨ z = y) : SameSide H0 xL xR p z := by
  rcases h with ⟨hp, hy⟩ | ⟨hp, hy⟩
  · exact Or.inl ⟨hp, ps_onL hp hy hz⟩
  · exact Or.inr ⟨hp, ps_onR hp hy hz⟩

theorem ps_same_r {H0 xL xR : ℝ} {p y z : P} (h : SameSide H0 xL xR p y)
    (hz : z ∈ segment ℝ p y ∨ z = y) : SameSide H0 xL xR z y := by
  rcases h with ⟨hp, hy⟩ | ⟨hp, hy⟩
  · exact Or.inl ⟨ps_onL hp hy hz, hy⟩
  · exact Or.inr ⟨ps_onR hp hy hz, hy⟩

theorem ps_sideR {H0 xL xR : ℝ} {p y : P} (h : SameSide H0 xL xR p y) :
    OnLeft H0 xL xR y ∨ OnRight H0 xL xR y := by
  rcases h with ⟨-, hy⟩ | ⟨-, hy⟩
  · exact Or.inl hy
  · exact Or.inr hy

/-- A point of a side is admissible at its own height. -/
theorem ps_topok {H0 xL xR : ℝ} (hLR : xL ≤ xR) {y : P}
    (h : OnLeft H0 xL xR y ∨ OnRight H0 xL xR y) : TopOk H0 xL xR (y 1) y := by
  have hy1 : H0 ≤ y 1 := by rcases h with ⟨h1, -⟩ | ⟨h1, -⟩ <;> exact h1
  rcases hy1.lt_or_eq with hlt | heq
  · exact Or.inr ⟨hlt, h⟩
  · left
    refine ⟨heq.symm, heq.symm, ?_⟩
    rcases h with ⟨-, -, h3⟩ | ⟨-, -, h3⟩ <;> constructor <;> linarith

/-- A *Compute* moves nobody. -/
theorem ps_compute_pos {axes : PlaneAxes} {k : ℕ} {alg : PlaneAlgo axes k}
    (r : PlaneEventRun axes alg) (t : ℕ) (i : Fin k) (hev : r.ev t = .compute i) (j : Fin k) :
    r.posAt (t + 1) j = r.posAt t j := by
  show (((r.state t).run (PlaneAlgo.algorithm axes alg)
      (MobilityMatters.Assemble.PlaneEvents.planePaths axes alg) (r.adv t) (r.ev t)).conf j).1.1
    = ((r.state t).conf j).1.1
  rw [hev]
  simp only [MobilityMatters.Assemble.PlaneEvents.EState.run]
  split
  · dsimp only
    delta Function.update
    dsimp only
    split
    · next h => subst h; rfl
    · rfl
  · rfl

theorem step_good {axes : PlaneAxes} {k : ℕ} {alg : PlaneAlgo axes k}
    (r : PlaneEventRun axes alg)
    (hrule : ∀ t i a cf, r.ev t = .compute i → (r.state t).phase i = .looked a cf →
      ∃ (b : Bool) (τ : ℝ), (r.state (t + 1)).phase i =
        .moving (stopPoint (r.posAt t i)
          (bdestB b (r.posAt t i) (Finset.univ.image fun j => ((cf j).1 : P))) τ 1))
    {H0 xL xR : ℝ} (hLR : xL ≤ xR) (t : ℕ) (hI : PkInv r H0 xL xR t) (hT : TmInv r t) :
    Good H0 xL xR (r.posAt (t + 1)) := by
  obtain ⟨j₀, hmax, hH0, htopOk, hcorner⟩ := hI.1
  have hM := (tm_step r hrule t hT).1
  obtain ⟨m', -, hm'⟩ := Finset.exists_max_image Finset.univ
    (fun j => r.posAt (t + 1) j 1) ⟨j₀, Finset.mem_univ _⟩
  have hmax' : ∀ j, r.posAt (t + 1) j 1 ≤ r.posAt (t + 1) m' 1 :=
    fun j => hm' j (Finset.mem_univ j)
  have hMM : r.posAt t j₀ 1 ≤ r.posAt (t + 1) m' 1 := by
    obtain ⟨j, hj⟩ := hM j₀
    exact hj.trans (hmax' j)
  have hstay : ∀ j, r.posAt (t + 1) j = r.posAt t j →
      r.posAt (t + 1) j 1 = r.posAt (t + 1) m' 1 →
      TopOk H0 xL xR (r.posAt (t + 1) m' 1) (r.posAt (t + 1) j) := by
    intro j he hj
    have e1 : r.posAt t j 1 = r.posAt (t + 1) m' 1 := by rw [← he]; exact hj
    have e2 : r.posAt t j 1 = r.posAt t j₀ 1 := le_antisymm (hmax j) (by linarith)
    rw [he, ← e1, e2]
    exact htopOk j e2
  have htop' : ∀ j, r.posAt (t + 1) j 1 = r.posAt (t + 1) m' 1 →
      TopOk H0 xL xR (r.posAt (t + 1) m' 1) (r.posAt (t + 1) j) := by
    intro j hj
    rcases tm_pos r t j with he | ⟨y, hy, hz⟩
    · exact hstay j he hj
    · have hpz : r.posAt t j 1 ≤ r.posAt (t + 1) j 1 := by
        rw [hj]; exact (hmax j).trans hMM
      by_cases hzp : r.posAt (t + 1) j 1 = r.posAt t j 1
      · exact hstay j (ps_eqp' hz hzp (hT.2 j y hy)) hj
      · have hzgt : r.posAt t j 1 < r.posAt (t + 1) j 1 := lt_of_le_of_ne hpz (Ne.symm hzp)
        have hb := ps_btw hz
        have hpy : r.posAt t j 1 < y 1 := by
          by_contra hc
          have := (hb.2 (not_lt.1 hc)).2
          linarith
        have hzy : r.posAt (t + 1) j 1 ≤ y 1 := (hb.1 hpy.le).2
        obtain ⟨c1, c2, -⟩ := hI.2.2 j y hy
        by_cases hyM : ∀ l, r.posAt t l 1 < y 1
        · rw [← hj]
          exact ps_topok hLR (ps_sideR (ps_same_l (c1 hyM) hz))
        · obtain ⟨l, hl⟩ : ∃ l, y 1 ≤ r.posAt t l 1 := by
            by_contra hc
            exact hyM fun l => not_le.1 fun h => hc ⟨l, h⟩
          have hlj := hmax l
          have hyz : r.posAt (t + 1) j 1 = y 1 := by linarith
          have hzeq := ps_eqy hz hyz (ne_of_gt hpy)
          have hyM' : y 1 = r.posAt t j₀ 1 := by linarith
          have hok := c2 (fun l' => by rw [hyM']; exact hmax l') ⟨j₀, hyM'.symm⟩
          rw [← hj, hyz, hzeq]
          exact hok
  refine ⟨m', hmax', hH0.trans hMM, htop', fun hMH => ?_⟩
  have hMH0 : r.posAt t j₀ 1 = H0 := le_antisymm (hMM.trans hMH.le) hH0
  obtain ⟨⟨jl, hjl⟩, ⟨jr, hjr⟩⟩ := hcorner hMH0
  have hcst : ∀ jc, r.posAt t jc 1 = H0 → (r.posAt t jc 0 = xL ∨ r.posAt t jc 0 = xR) →
      r.posAt (t + 1) jc = r.posAt t jc := by
    intro jc hc1 hc0
    rcases tm_pos r t jc with he | ⟨y, hy, hz⟩
    · exact he
    · have hz1 : r.posAt (t + 1) jc 1 ≤ H0 := by rw [← hMH]; exact hmax' jc
      rcases hT.2 jc y hy with hyp | hne
      · exact ps_stay hz hyp
      · rcases lt_or_gt_of_ne hne with hlt | hgt
        · exfalso
          rcases (hI.2.2 jc y hy).2.2 hlt with h | ⟨-, h1, h2⟩
          · linarith
          · rcases hc0 with e | e <;> linarith
        · have hb := (ps_btw hz).1 hgt.le
          exact ps_eqp hz (by linarith [hb.1]) hne
  refine ⟨⟨jl, ?_⟩, ⟨jr, ?_⟩⟩
  · rw [hcst jl (by rw [hjl, bc_vec1]) (Or.inl (by rw [hjl, bc_vec0]))]
    exact hjl
  · rw [hcst jr (by rw [hjr, bc_vec1]) (Or.inr (by rw [hjr, bc_vec0]))]
    exact hjr

theorem step_looked {axes : PlaneAxes} {k : ℕ} {alg : PlaneAlgo axes k}
    (r : PlaneEventRun axes alg)
    (hrule : ∀ t i a cf, r.ev t = .compute i → (r.state t).phase i = .looked a cf →
      ∃ (b : Bool) (τ : ℝ), (r.state (t + 1)).phase i =
        .moving (stopPoint (r.posAt t i)
          (bdestB b (r.posAt t i) (Finset.univ.image fun j => ((cf j).1 : P))) τ 1))
    {H0 xL xR : ℝ} (hLR : xL ≤ xR) (t : ℕ) (hI : PkInv r H0 xL xR t) (hT : TmInv r t) :
    PkLooked r H0 xL xR (t + 1) := by
  have _h := hLR
  have hM := (tm_step r hrule t hT).1
  intro i a cf h
  obtain ⟨hp, hold | hnew⟩ := tm_looked r t i a cf h
  · obtain ⟨h1, h2, h3⟩ := hI.2.1 i a cf hold
    refine ⟨h1.trans hp.symm, h2, fun j => ?_⟩
    obtain ⟨l, hl⟩ := h3 j
    obtain ⟨l', hl'⟩ := hM l
    exact ⟨l', hl.trans hl'⟩
  · subst hnew
    exact ⟨hp.symm, hI.1, fun j => hM j⟩

theorem step_moving {axes : PlaneAxes} {k : ℕ} {alg : PlaneAlgo axes k}
    (r : PlaneEventRun axes alg)
    (hrule : ∀ t i a cf, r.ev t = .compute i → (r.state t).phase i = .looked a cf →
      ∃ (b : Bool) (τ : ℝ), (r.state (t + 1)).phase i =
        .moving (stopPoint (r.posAt t i)
          (bdestB b (r.posAt t i) (Finset.univ.image fun j => ((cf j).1 : P))) τ 1))
    {H0 xL xR : ℝ} (hLR : xL ≤ xR) (t : ℕ) (hI : PkInv r H0 xL xR t) (hT : TmInv r t) :
    PkMoving r H0 xL xR (t + 1) := by
  have hM := (tm_step r hrule t hT).1
  intro i y hy
  rcases BhagatCrashOneAxisCapture.phase_moving_step r t i y hy with hold | ⟨hev, a, cf, hl⟩
  · -- an old target
    obtain ⟨c1, c2, c3⟩ := hI.2.2 i y hold
    have hall : (∀ l, r.posAt (t + 1) l 1 < y 1) → ∀ l, r.posAt t l 1 < y 1 := fun h l => by
      obtain ⟨j, hj⟩ := hM l
      exact lt_of_le_of_lt hj (h j)
    refine ⟨fun h => ?_, fun h1 h2 => ?_, fun h => ?_⟩
    · have hss := c1 (hall h)
      rcases tm_pos r t i with he | ⟨y', hy', hz⟩
      · rw [he]; exact hss
      · rw [hold] at hy'
        have hyy := MobilityMatters.Assemble.PlaneEvents.Phase.moving.inj hy'
        subst hyy
        exact ps_same_r hss hz
    · by_cases hlt : ∀ l, r.posAt t l 1 < y 1
      · exact ps_topok hLR (ps_sideR (c1 hlt))
      · obtain ⟨l, hl⟩ : ∃ l, y 1 ≤ r.posAt t l 1 := by
          by_contra hc
          exact hlt fun l => not_le.1 fun h => hc ⟨l, h⟩
        refine c2 (fun l' => ?_) ⟨l, ?_⟩
        · obtain ⟨j, hj⟩ := hM l'
          exact hj.trans (h1 j)
        · obtain ⟨j, hj⟩ := hM l
          exact le_antisymm (hj.trans (h1 j)) hl
    · rcases tm_pos r t i with he | ⟨y', hy', hz⟩
      · rw [he] at h ⊢
        exact c3 h
      · rw [hold] at hy'
        have hyy := MobilityMatters.Assemble.PlaneEvents.Phase.moving.inj hy'
        subst hyy
        have hb := ps_btw hz
        have hyp : y 1 < r.posAt t i 1 := by
          by_contra hc
          have := (hb.1 (not_lt.1 hc)).2
          linarith
        have hzp : r.posAt (t + 1) i 1 ≤ r.posAt t i 1 := (hb.2 hyp.le).2
        rcases c3 hyp with hlow | ⟨heq, hx0, hx1⟩
        · left; linarith
        · by_cases hz1 : r.posAt (t + 1) i 1 = r.posAt t i 1
          · have hzeq := ps_eqp hz hz1 (ne_of_lt hyp)
            right
            rw [hzeq]
            exact ⟨heq, hx0, hx1⟩
          · left
            have := lt_of_le_of_ne hzp hz1
            linarith
  · -- a new target, from a *Compute* at `t`
    obtain ⟨hown, hgood, hbound⟩ := hI.2.1 i a cf hl
    obtain ⟨bb, τ, hτ⟩ := hrule t i a cf hev hl
    rw [hτ] at hy
    have hyy := MobilityMatters.Assemble.PlaneEvents.Phase.moving.inj hy
    have hfix : ∀ j, r.posAt (t + 1) j = r.posAt t j := ps_compute_pos r t i hev
    simp only [hfix]
    set c : Fin k → P := fun j => tmPt (cf j).1 with hcdef
    have hpi : r.posAt t i = c i := hown.symm
    have hyy' : stopPoint (c i) (bdestB bb (c i) (Finset.univ.image c)) τ 1 = y := by
      rw [← hpi]
      exact hyy
    have hgood' : Good H0 xL xR c := hgood
    have hbound' : ∀ j, ∃ l, c j 1 ≤ r.posAt t l 1 := hbound
    have hdg := BhagatCrashOneAxisTopPeakDest.dest_good hLR c hgood' i bb
    have htd := tm_dest bb (c i) (Finset.univ.image c)
    generalize bdestB bb (c i) (Finset.univ.image c) = D at hyy' hdg htd
    have hseg : y ∈ segment ℝ (c i) D := hyy' ▸ stopPoint_mem_segment _ _ _ _
    have hzD : y ∈ segment ℝ (c i) D ∨ y = D := Or.inl hseg
    have hb := ps_btw hzD
    rw [hpi]
    refine ⟨fun h => ?_, fun h1 h2 => ?_, fun h => ?_⟩
    · -- clause 1
      have hpy : c i 1 < y 1 := by rw [← hpi]; exact h i
      have hDp : c i 1 < D 1 := by
        by_contra hc
        have := (hb.2 (not_lt.1 hc)).2
        linarith
      by_cases hab : ∃ j, c i 1 < c j 1
      · exfalso
        obtain ⟨j, hj⟩ := hdg.2.1 hDp hab
        obtain ⟨l, hl⟩ := hbound' j
        have hyD := (hb.1 hDp.le).2
        rw [hj] at hyD
        linarith [h l]
      · have hall : ∀ j, c j 1 ≤ c i 1 := fun j => not_lt.1 fun hlt => hab ⟨j, hlt⟩
        exact ps_same_l (hdg.2.2.1 hDp hall).1 hzD
    · -- clause 2
      rcases lt_trichotomy (c i 1) (y 1) with hlt | heq | hgt
      · have hDp : c i 1 < D 1 := by
          by_contra hc
          have := (hb.2 (not_lt.1 hc)).2
          linarith
        by_cases hab : ∃ j, c i 1 < c j 1
        · obtain ⟨j, rfl⟩ := hdg.2.1 hDp hab
          obtain ⟨l, hl⟩ := hbound' j
          have hyD := (hb.1 hDp.le).2
          have hyc : y 1 = c j 1 := le_antisymm hyD (hl.trans (h1 l))
          have hyeq : y = c j := ps_eqy hzD hyc (ne_of_gt hDp)
          obtain ⟨s0, hsmax, -, hstop, -⟩ := hgood'
          have hs0 : c s0 1 = c j 1 := by
            obtain ⟨l', hl'⟩ := hbound' s0
            exact le_antisymm (by linarith [h1 l']) (hsmax j)
          rw [hyeq, ← hs0]
          exact hstop j hs0.symm
        · have hall : ∀ j, c j 1 ≤ c i 1 := fun j => not_lt.1 fun hlt => hab ⟨j, hlt⟩
          exact ps_topok hLR (ps_sideR (ps_same_l (hdg.2.2.1 hDp hall).1 hzD))
      · have hyeq : y = c i := by
          rcases htd with hD | hD | ⟨hD, -⟩
          · rw [hD, segment_same] at hseg
            exact Set.mem_singleton_iff.1 hseg
          · exact ps_eqp hzD heq.symm (ne_of_gt hD)
          · exact ps_eqp hzD heq.symm (ne_of_lt hD)
        obtain ⟨j₀, hmax, -, htopOk, -⟩ := hI.1
        obtain ⟨l, hl⟩ := h2
        have hMy : r.posAt t j₀ 1 = y 1 := le_antisymm (h1 j₀) (by rw [← hl]; exact hmax l)
        have hi : r.posAt t i 1 = r.posAt t j₀ 1 := by rw [hpi, hMy]; exact heq
        have hok := htopOk i hi
        rw [hMy, hpi, ← hyeq] at hok
        exact hok
      · exfalso
        have := h1 i
        rw [hpi] at this
        linarith
    · -- clause 3
      have hDl : D 1 < c i 1 := by
        by_contra hc
        have := (hb.1 (not_lt.1 hc)).1
        linarith
      exact Or.inr (hdg.1 hDl)

theorem pk_step {axes : PlaneAxes} {k : ℕ} {alg : PlaneAlgo axes k}
    (r : PlaneEventRun axes alg)
    (hrule : ∀ t i a cf, r.ev t = .compute i → (r.state t).phase i = .looked a cf →
      ∃ (b : Bool) (τ : ℝ), (r.state (t + 1)).phase i =
        .moving (stopPoint (r.posAt t i)
          (bdestB b (r.posAt t i) (Finset.univ.image fun j => ((cf j).1 : P))) τ 1))
    {H0 xL xR : ℝ} (hLR : xL ≤ xR) (t : ℕ) (hI : PkInv r H0 xL xR t) (hT : TmInv r t) :
    PkInv r H0 xL xR (t + 1) :=
  ⟨step_good r hrule hLR t hI hT, step_looked r hrule hLR t hI hT,
    step_moving r hrule hLR t hI hT⟩

end MobilityMatters.Survey.Gathering.BhagatCrashOneAxisTopPeakStep
