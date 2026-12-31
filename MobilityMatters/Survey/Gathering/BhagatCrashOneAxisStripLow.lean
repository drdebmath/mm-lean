module

public import MobilityMatters.Survey.Gathering.BhagatCrashOneAxisProgram
public import MobilityMatters.Survey.Gathering.BhagatCrashOneAxisCapture
public import MobilityMatters.Survey.Gathering.BhagatCrashOneAxisClimbMono
public import MobilityMatters.Survey.Gathering.BhagatCrashOneAxisTopHold
public import MobilityMatters.Survey.Gathering.BhagatCrashOneAxisTopFlush

@[expose] public section

/-!
# `GatheringObstructed`: strip of the climb, case 1 (heights stay below a level `m < ℓ`)

Hub task #1231 piece, [Bhagat2016Faulttolerant] (papers/Bhagat2016Faulttolerant.pdf) Algorithm GatheringObstructed p.58-59, Lemma 7 and Theorem 3 p.60-61.

| Source | Lean name | Status |
|---|---|---|
| [Bhagat2016Faulttolerant] Theorem 3 p.60-61, case 1 of the strip (task #1293) | `strip_low` | PROVED (over the ASYNC event runs, under the hypotheses of `BhagatCrashOneAxisClimbStrip.strip`) |

Proof.  `SlIn i`: `i` is correct and below `ℓ` for ever after `T₁` (`climb_mono`: heights of
correct robots never decrease); from `T₆` on a correct robot below `ℓ` is `SlIn`.  From `T₇` on,
a *Compute* of an `SlIn` robot on a fresh snapshot targets (`sl_up`, rule (a)) the lowest seen
point above it: an `SlIn` robot at height `≤ m`, or a point of the occupied line `ℓ` (no crashed
robot lies strictly between `lo` and `ℓ`).  A move of the second kind (`SlBc`) raises the robot by
at least `δ = (ℓ - m) / R`, `R = (X₁ - X₀) + (ℓ - lo) + 1` (the stop is not the line point, else
the robot would reach `ℓ`; the step is at least `1`; the distance is at most `R`), so each `SlIn`
robot makes finitely many of them (`hfin`).  Afterwards the heights of the `SlIn` robots never
exceed their maximum `M0` at `T9` (`hbelow`), and the robot at `M0`, looking again, sees no `SlIn`
robot above it: a move of the second kind, a contradiction.
-/

namespace MobilityMatters.Survey.Gathering.BhagatCrashOneAxisStripLow

open MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Plane
open MobilityMatters.Survey.Gathering.BhagatCrashOneAxisProgram

/-- Heights along a segment stay below a common bound of its ends. -/
theorem sl_seg_le {x y z : P} {M : ℝ} (h : z ∈ segment ℝ x y) (hx : x 1 ≤ M) (hy : y 1 ≤ M) :
    z 1 ≤ M := by
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := h
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have e : a * M + b * M = M := by rw [← add_mul, hab, one_mul]
  nlinarith [mul_le_mul_of_nonneg_left hx ha, mul_le_mul_of_nonneg_left hy hb]

/-- **Rule (a)**: with a seen point strictly North, the destination is a seen point strictly North,
on the lowest such line. -/
theorem sl_up (b : Bool) (p : P) (S : Finset P) (hup : (upPts p S).Nonempty) :
    bdestB b p S ∈ upPts p S ∧ ∀ y ∈ upPts p S, (bdestB b p S) 1 ≤ y 1 := by
  obtain ⟨x0, hx0, hx0e⟩ := Finset.exists_mem_eq_inf' hup (fun x => x 1)
  generalize hq : bdestB b p S = q
  rw [bdestB, dite_eq_left hup] at hq
  try dsimp only at hq
  split at hq
  · next hL' =>
    subst hq
    obtain ⟨x, hx, hxe⟩ := Finset.exists_mem_eq_inf' hL' (fun x : P => x 0)
    obtain ⟨y, hy, hye⟩ := Finset.exists_mem_eq_sup' hL' (fun x : P => x 0)
    rw [hxe, hye]
    have hxF := Finset.mem_filter.1 hx
    have hyF := Finset.mem_filter.1 hy
    split_ifs
    · refine ⟨?_, fun z hz => ?_⟩
      · convert hxF.1 using 1
        exact bc_ext (bc_vec0 _ _) (by rw [bc_vec1]; exact Eq.symm hxF.2)
      · rw [bc_vec1]
        exact Finset.inf'_le (fun x : P => x 1) hz
    · refine ⟨?_, fun z hz => ?_⟩
      · convert hyF.1 using 1
        exact bc_ext (bc_vec0 _ _) (by rw [bc_vec1]; exact Eq.symm hyF.2)
      · rw [bc_vec1]
        exact Finset.inf'_le (fun x : P => x 1) hz
  · next hL' =>
    exact absurd ⟨x0, Finset.mem_filter.2 ⟨hx0, hx0e.symm⟩⟩ hL'

/-- A correct robot below `ℓ` for ever after `T₁`. -/
abbrev SlIn {axes : PlaneAxes} {k : ℕ} {alg : PlaneAlgo axes k} (r : PlaneEventRun axes alg)
    (d : PlaneEventCrash r) (T₁ : ℕ) (ℓ : ℝ) (i : Fin k) : Prop :=
  i ∉ d.crashed ∧ ∀ t ≥ T₁, r.posAt t i 1 < ℓ

/-- A *Compute* at `t` towards a point of the line `ℓ` inside the box. -/
abbrev SlBc {axes : PlaneAxes} {k : ℕ} {alg : PlaneAlgo axes k} (r : PlaneEventRun axes alg)
    (ℓ X₀ X₁ : ℝ) (i : Fin k) (t : ℕ) : Prop :=
  ∃ D : P, ∃ τ : ℝ, D 1 = ℓ ∧ X₀ ≤ D 0 ∧ D 0 ≤ X₁ ∧
    (r.state (t + 1)).phase i = .moving (stopPoint (r.posAt t i) D τ 1)

theorem strip_low {axes : PlaneAxes} {k : ℕ} {alg : PlaneAlgo axes k}
    (r : PlaneEventRun axes alg) (d : PlaneEventCrash r)
    (hrule : ∀ t i a cf, r.ev t = .compute i → (r.state t).phase i = .looked a cf →
      ∃ (b : Bool) (τ : ℝ), (r.state (t + 1)).phase i =
        .moving (stopPoint (r.posAt t i)
          (bdestB b (r.posAt t i) (Finset.univ.image fun j => ((cf j).1 : P))) τ 1))
    (hfair : ∀ i, i ∉ d.crashed → ∀ T, ∃ t ≥ T, r.Completes t i)
    (T : ℕ) (g : P)
    (htop : ∀ t ≥ T,
      ((∃ j, r.posAt t j = g) ∧
        ∀ j, r.posAt t j 1 ≤ g 1 ∧ (r.posAt t j 1 = g 1 → r.posAt t j = g)) ∧
      (∀ j, j ∉ d.crashed → ∀ y : P, (r.state t).phase j = .moving y →
        y 1 ≤ g 1 ∧ (y 1 = g 1 → y = g)) ∧
      (∀ j, j ∉ d.crashed → ∀ a cf, (r.state t).phase j = .looked a cf →
        (∃ l, (show P from (cf l).1) = g) ∧
          ∀ l, (show P from (cf l).1) 1 ≤ g 1 ∧ ((show P from (cf l).1) 1 = g 1 → (show P from (cf l).1) = g)))
    (T₂ : ℕ) (hT₂ : T ≤ T₂) (hcr : ∀ j ∈ d.crashed, d.crashAt j ≤ T₂)
    (lo ℓ : ℝ) (hℓ : ℓ = g 1 ∨ ∃ j ∈ d.crashed, r.posAt T₂ j 1 = ℓ)
    (hgap : ∀ j ∈ d.crashed, ¬ (lo < r.posAt T₂ j 1 ∧ r.posAt T₂ j 1 < ℓ))
    (hlo : ∃ T₄ : ℕ, ∀ t ≥ T₄, ∀ i, i ∉ d.crashed → lo ≤ r.posAt t i 1)
    (hfrz : ∀ j ∈ d.crashed, ∀ t ≥ T₂, r.posAt t j = r.posAt T₂ j)
    (X₀ X₁ : ℝ) (TX : ℕ) (hbox : ∀ t ≥ TX, ∀ j, X₀ ≤ r.posAt t j 0 ∧ r.posAt t j 0 ≤ X₁)
    (i₀ : Fin k) (hi₀ : i₀ ∉ d.crashed) (Ts : ℕ) (hstuck : ∀ t ≥ Ts, r.posAt t i₀ 1 < ℓ)
    (m : ℝ) (hm : m < ℓ) (T₅ : ℕ)
    (hlow : ∀ t ≥ T₅, ∀ i, i ∉ d.crashed → r.posAt t i 1 < ℓ → r.posAt t i 1 ≤ m) :
    False := by
  classical
  have _hcr := hcr
  obtain ⟨T₁, -, hcm⟩ := BhagatCrashOneAxisClimbMono.climb_mono r d hrule hfair T g htop
  have hmono : ∀ i, i ∉ d.crashed → ∀ t ≥ T₁, ∀ u ≥ t, r.posAt t i 1 ≤ r.posAt u i 1 := by
    intro i hi t ht u hu
    induction u, hu using Nat.le_induction with
    | base => exact le_rfl
    | succ u hu ih => exact ih.trans (hcm u (by omega) i hi).1
  have hpos : ∀ t i, r.posAt (t + 1) i = r.posAt t i ∨ ∃ y : P, (r.state t).phase i = .moving y ∧
      (r.posAt (t + 1) i ∈ segment ℝ (r.posAt t i) y ∨ r.posAt (t + 1) i = y) := fun t i =>
    MobilityMatters.Assemble.PlaneEvents.EState.pos_run (alg := PlaneAlgo.algorithm axes alg)
      (paths := MobilityMatters.Assemble.PlaneEvents.planePaths axes alg)
      (r.state t) (r.adv t) (r.ev t) i
  obtain ⟨T₄, hT₄⟩ := hlo
  -- the line `ℓ` is occupied, and no crashed robot is strictly between `lo` and `ℓ`
  have hline : ∀ t ≥ T₂, ∃ j, r.posAt t j 1 = ℓ := by
    intro t ht
    rcases hℓ with h | ⟨j, hj, hjl⟩
    · obtain ⟨j, hj⟩ := (htop t (by omega)).1.1
      exact ⟨j, by rw [hj, h]⟩
    · exact ⟨j, by rw [hfrz j hj t ht, hjl]⟩
  have hgap' : ∀ t ≥ T₂, ∀ j ∈ d.crashed, ¬ (lo < r.posAt t j 1 ∧ r.posAt t j 1 < ℓ) := by
    intro t ht j hj
    rw [hfrz j hj t ht]
    exact hgap j hj
  -- correct robots below `ℓ` late enough are below `ℓ` for ever
  have hsplit : ∀ i, ∃ Ti, ∀ t ≥ Ti, i ∉ d.crashed → r.posAt t i 1 < ℓ → SlIn r d T₁ ℓ i := by
    intro i
    by_cases hhigh : ∃ t ≥ T₁, ℓ ≤ r.posAt t i 1
    · obtain ⟨ti, hti, hti'⟩ := hhigh
      exact ⟨ti, fun t ht hi hlt => absurd hlt (not_lt.2 (hti'.trans (hmono i hi ti hti t ht)))⟩
    · exact ⟨0, fun t _ hi _ => ⟨hi, fun u hu => not_le.1 fun hle => hhigh ⟨u, hu, hle⟩⟩⟩
  choose Tsp hTsp using hsplit
  set T₆ := Finset.univ.sup Tsp with hT₆
  have hS6 : ∀ t ≥ T₆, ∀ i, i ∉ d.crashed → r.posAt t i 1 < ℓ → SlIn r d T₁ ℓ i :=
    fun t ht i => hTsp i t (le_trans (Finset.le_sup (Finset.mem_univ i)) ht)
  set T₇ := T + T₁ + T₂ + T₄ + T₅ + T₆ + TX + Ts with hT₇
  -- the constants
  have hXle : X₀ ≤ X₁ := by
    have := hbox TX le_rfl i₀
    linarith [this.1, this.2]
  have hlol : lo < ℓ := by
    have h1 := hT₄ (Ts + T₄) (by omega) i₀ hi₀
    have h2 := hstuck (Ts + T₄) (by omega)
    linarith
  set R := (X₁ - X₀) + (ℓ - lo) + 1 with hR
  have hRpos : 0 < R := by linarith
  set δ := (ℓ - m) / R with hδ
  have hδpos : 0 < δ := div_pos (by linarith) hRpos
  -- a move towards the line `ℓ` raises the robot by `δ`
  have hgain : ∀ i, SlIn r d T₁ ℓ i → ∀ t ≥ T₇, SlBc r ℓ X₀ X₁ i t →
      ∃ u > t, r.posAt t i 1 + δ ≤ r.posAt u i 1 := by
    intro i hS t ht hB
    obtain ⟨D, τ, hD1, hD0, hD0', hmv⟩ := hB
    set p := r.posAt t i with hp
    set y := stopPoint p D τ 1 with hydef
    have hex2 : ∃ u, t + 1 ≤ u ∧ r.ev u = .arrive i := by
      obtain ⟨t2, ht2, hev2, -⟩ := hfair i hS.1 (t + 1)
      exact ⟨t2, ht2, hev2⟩
    obtain ⟨t2, ⟨ht2, hev2⟩, hmin2⟩ : ∃ t2, (t + 1 ≤ t2 ∧ r.ev t2 = .arrive i) ∧
        ∀ u, t + 1 ≤ u → u < t2 → r.ev u ≠ .arrive i :=
      ⟨Nat.find hex2, Nat.find_spec hex2, fun u hu hut hev => by
        have := Nat.find_min' hex2 ⟨hu, hev⟩
        omega⟩
    have hkeep : ∀ u, t + 1 ≤ u → u ≤ t2 → (r.state u).phase i = .moving y := by
      intro u hu
      induction u, hu using Nat.le_induction with
      | base => intro _; exact hmv
      | succ u hu ih =>
        intro h2
        exact BhagatCrashOneAxisTopHold.hold_moving_keep r u i y (ih (by omega))
          (hmin2 u hu (by omega))
    have harr : r.posAt (t2 + 1) i = y := by
      show (((r.state t2).run (PlaneAlgo.algorithm axes alg)
          (MobilityMatters.Assemble.PlaneEvents.planePaths axes alg) (r.adv t2) (r.ev t2)).conf
            i).1.1 = y
      rw [hev2]
      exact MobilityMatters.Assemble.PlaneEvents.EState.pos_arrive _ _ _ (hkeep t2 ht2 le_rfl)
    have hylt : y 1 < ℓ := by
      rw [← harr]
      exact hS.2 (t2 + 1) (by omega)
    have hyD : y ≠ D := fun h => by
      rw [h] at hylt
      linarith
    have hrf : y = D ∨ 1 ≤ dist p y := stopPoint_reaches_or_far p D τ 1
    have hfar : 1 ≤ dist p y := hrf.resolve_left hyD
    have hseg : y ∈ segment ℝ p D := stopPoint_mem_segment p D τ 1
    obtain ⟨a, b, ha, hb, hab, hy⟩ := hseg
    have hp1 : lo ≤ p 1 := hT₄ t (by omega) i hS.1
    have hpm : p 1 ≤ m := hlow t (by omega) i hS.1 (hS.2 t (by omega))
    have hpb := hbox t (by omega) i
    have hdist : dist p D ≤ (X₁ - X₀) + (ℓ - lo) := by
      have h0 : |p 0 - D 0| ≤ X₁ - X₀ :=
        abs_sub_le_iff.2 ⟨by linarith [hpb.2], by linarith [hpb.1]⟩
      have h1 : |p 1 - D 1| ≤ ℓ - lo := by
        rw [hD1, abs_sub_comm, abs_of_nonneg (show (0 : ℝ) ≤ ℓ - p 1 by linarith)]
        linarith
      have hm0 := mul_nonneg (abs_nonneg (p 0 - D 0)) (abs_nonneg (p 1 - D 1))
      have hsq : |p 0 - D 0| ^ 2 + |p 1 - D 1| ^ 2 ≤ (|p 0 - D 0| + |p 1 - D 1|) ^ 2 := by
        nlinarith
      have hnn : 0 ≤ |p 0 - D 0| + |p 1 - D 1| := by positivity
      rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq]
      calc Real.sqrt (|p 0 - D 0| ^ 2 + |p 1 - D 1| ^ 2)
          ≤ Real.sqrt ((|p 0 - D 0| + |p 1 - D 1|) ^ 2) := Real.sqrt_le_sqrt hsq
        _ = |p 0 - D 0| + |p 1 - D 1| := Real.sqrt_sq hnn
        _ ≤ (X₁ - X₀) + (ℓ - lo) := by linarith
    have hpy : dist p y = b * dist p D := by
      rw [dist_eq_norm, dist_eq_norm, ← hy]
      have hsub : p - (a • p + b • D) = b • (p - D) := by
        have ha' : a = 1 - b := by linarith
        rw [ha']
        module
      rw [hsub, norm_smul, Real.norm_of_nonneg hb]
    have hy1 : y 1 = p 1 + b * (ℓ - p 1) := by
      rw [← hy]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      rw [hD1]
      have ha' : a = 1 - b := by linarith
      rw [ha']
      ring
    have hbR : 1 ≤ b * R := by
      have hb1 := mul_le_mul_of_nonneg_left hdist hb
      have hRe : b * R = b * ((X₁ - X₀) + (ℓ - lo)) + b := by rw [hR]; ring
      linarith
    refine ⟨t2 + 1, by omega, ?_⟩
    rw [harr, hy1]
    have hgain' : δ ≤ b * (ℓ - p 1) := by
      rw [hδ, div_le_iff₀ hRpos]
      nlinarith [mul_le_mul_of_nonneg_right hbR (show (0 : ℝ) ≤ ℓ - p 1 by linarith)]
    linarith
  -- finitely many moves towards the line `ℓ`
  have hfin : ∀ i, SlIn r d T₁ ℓ i → ∃ Tb, ∀ t ≥ Tb, ¬ SlBc r ℓ X₀ X₁ i t := by
    intro i hS
    by_contra hno
    have hinf : ∀ T', ∃ t ≥ T', SlBc r ℓ X₀ X₁ i t := fun T' => by
      by_contra h
      exact hno ⟨T', fun t ht hb => h ⟨t, ht, hb⟩⟩
    have hclimb : ∀ n : ℕ, ∃ t ≥ T₇, lo + n * δ ≤ r.posAt t i 1 := by
      intro n
      induction n with
      | zero => exact ⟨T₇, le_rfl, by simpa using hT₄ T₇ (by omega) i hS.1⟩
      | succ n ih =>
        obtain ⟨t, ht, hlt⟩ := ih
        obtain ⟨t', ht', hb⟩ := hinf t
        obtain ⟨u, hu, hgu⟩ := hgain i hS t' (by omega) hb
        refine ⟨u, by omega, ?_⟩
        have := hmono i hS.1 t (by omega) t' ht'
        push_cast
        linarith
    obtain ⟨n, hn⟩ := exists_nat_gt ((m - lo) / δ)
    obtain ⟨t, ht, hlt⟩ := hclimb n
    have h1 : m - lo < n * δ := by rwa [div_lt_iff₀ hδpos] at hn
    have h2 := hlow t (by omega) i hS.1 (hS.2 t (by omega))
    linarith
  have hfin' : ∀ i, ∃ Tb, SlIn r d T₁ ℓ i → ∀ t ≥ Tb, ¬ SlBc r ℓ X₀ X₁ i t := fun i => by
    by_cases hS : SlIn r d T₁ ℓ i
    · obtain ⟨Tb, h⟩ := hfin i hS
      exact ⟨Tb, fun _ => h⟩
    · exact ⟨0, fun h => absurd h hS⟩
  choose Tb hTb using hfin'
  set T8 := Finset.univ.sup Tb + T₇ with hT8
  have hnoB : ∀ i, SlIn r d T₁ ℓ i → ∀ t ≥ T8, ¬ SlBc r ℓ X₀ X₁ i t := fun i hS t ht =>
    hTb i hS t (by have := Finset.le_sup (f := Tb) (Finset.mem_univ i); omega)
  -- the classification of a fresh *Compute* of an `SlIn` robot
  have hclass : ∀ i, SlIn r d T₁ ℓ i → ∀ c t, T₇ ≤ c → (r.state (c + 1)).phase i = .idle →
      c + 1 ≤ t → ∀ a cf, (r.state t).phase i = .looked a cf → ∀ bb : Bool,
      ∃ s, c + 1 ≤ s ∧ s < t ∧ ∃ j,
        bdestB bb (r.posAt t i) (Finset.univ.image fun l => ((cf l).1 : P)) = r.posAt s j ∧
        r.posAt t i 1 < r.posAt s j 1 ∧
        ((r.posAt s j 1 = ℓ ∧ X₀ ≤ r.posAt s j 0 ∧ r.posAt s j 0 ≤ X₁) ∨
          (SlIn r d T₁ ℓ j ∧ r.posAt s j 1 ≤ m)) := by
    intro i hS c t hc hidle hct a cf hl bb
    obtain ⟨s, hs1, hs2, hcf⟩ := BhagatCrashOneAxisTopFlush.looked_seen r i c hidle t hct a cf hl
    subst hcf
    have hpm : r.posAt t i 1 ≤ m := hlow t (by omega) i hS.1 (hS.2 t (by omega))
    have hplo : lo ≤ r.posAt t i 1 := hT₄ t (by omega) i hS.1
    obtain ⟨jl, hjl⟩ := hline s (by omega)
    have hjlU : r.posAt s jl ∈ upPts (r.posAt t i)
        (Finset.univ.image fun l => (((r.state s).seen l).1 : P)) :=
      Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨jl, Finset.mem_univ _, rfl⟩, by
        show r.posAt t i 1 < r.posAt s jl 1
        rw [hjl]
        linarith⟩
    obtain ⟨hDU, hDmin⟩ := sl_up bb (r.posAt t i)
      (Finset.univ.image fun l => (((r.state s).seen l).1 : P)) ⟨_, hjlU⟩
    set D := bdestB bb (r.posAt t i) (Finset.univ.image fun l => (((r.state s).seen l).1 : P))
      with hDdef
    have hDU' := hDU
    rw [upPts, Finset.mem_filter] at hDU'
    obtain ⟨j, -, hj⟩ := Finset.mem_image.1 hDU'.1
    have hjD : r.posAt s j = D := hj
    have hup : r.posAt t i 1 < r.posAt s j 1 := by
      rw [hjD]
      exact hDU'.2
    have hDle : r.posAt s j 1 ≤ ℓ := by
      have := hDmin _ hjlU
      rw [← hjD, hjl] at this
      exact this
    refine ⟨s, hs1, hs2, j, hjD.symm, hup, ?_⟩
    rcases hDle.lt_or_eq with hlt | heq
    · right
      have hjc : j ∉ d.crashed := fun hjc =>
        hgap' s (by omega) j hjc ⟨by linarith, hlt⟩
      exact ⟨hS6 s (by omega) j hjc hlt, hlow s (by omega) j hjc hlt⟩
    · left
      exact ⟨heq, hbox s (by omega) j⟩
  -- completions after `T8`
  have hf : ∀ i, ∃ c, T8 ≤ c ∧ (i ∉ d.crashed → r.Completes c i) := by
    intro i
    by_cases hi : i ∉ d.crashed
    · obtain ⟨c, hc, hC⟩ := hfair i hi T8
      exact ⟨c, hc, fun _ => hC⟩
    · exact ⟨T8, le_rfl, fun h => absurd h hi⟩
  choose f hfT hfC using hf
  set T9 := Finset.univ.sup f + 1 + T8 with hT9
  have hfT9 : ∀ i, f i + 1 ≤ T9 := fun i => by
    have := Finset.le_sup (f := f) (Finset.mem_univ i)
    omega
  -- the maximal height `M0` of the `SlIn` robots at `T9`
  have hS₀ : SlIn r d T₁ ℓ i₀ := ⟨hi₀, fun t ht => by
    rcases le_or_gt Ts t with h | h
    · exact hstuck t h
    · exact lt_of_le_of_lt (hmono i₀ hi₀ t ht Ts h.le) (hstuck Ts le_rfl)⟩
  have hSne : (Finset.univ.filter (fun i => SlIn r d T₁ ℓ i)).Nonempty :=
    ⟨i₀, Finset.mem_filter.2 ⟨Finset.mem_univ _, hS₀⟩⟩
  obtain ⟨jstar, hjsS, hjsM⟩ := Finset.exists_mem_eq_sup' hSne (fun j => r.posAt T9 j 1)
  set M0 := (Finset.univ.filter (fun i => SlIn r d T₁ ℓ i)).sup' hSne
    (fun j => r.posAt T9 j 1) with hM0
  have hleM0 : ∀ j, SlIn r d T₁ ℓ j → r.posAt T9 j 1 ≤ M0 := fun j hj =>
    Finset.le_sup' (fun j => r.posAt T9 j 1) (Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩)
  -- from `T9` on the `SlIn` robots stay at most at `M0`
  have hbelow : ∀ t ≥ T9, ∀ u, T9 ≤ u → u ≤ t → ∀ j, SlIn r d T₁ ℓ j →
      r.posAt u j 1 ≤ M0 := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base =>
      intro u h1 h2 j hj
      rw [show u = T9 by omega]
      exact hleM0 j hj
    | succ t ht ih =>
      intro u h1 h2 j hj
      rcases Nat.lt_or_ge u (t + 1) with hu | hu
      · exact ih u h1 (by omega) j hj
      · have hu' : u = t + 1 := by omega
        subst hu'
        have hpt : ∀ v j', v ≤ t → T₁ ≤ v → SlIn r d T₁ ℓ j' → r.posAt v j' 1 ≤ M0 := by
          intro v j' hv hv1 hj'
          rcases Nat.lt_or_ge v T9 with hv2 | hv2
          · exact (hmono j' hj'.1 v hv1 T9 hv2.le).trans (hleM0 j' hj')
          · exact ih v hv2 hv j' hj'
        have hidle := BhagatCrashOneAxisCapture.idle_after_complete r (f j) j (hfC j hj.1)
        have hyM : ∀ y : P, (r.state t).phase j = .moving y → y 1 ≤ M0 := by
          intro y hy
          obtain ⟨s', hs1, hs2, hev, ⟨a, cf, hl⟩, hmv⟩ :=
            BhagatCrashOneAxisCapture.compute_before r j (f j) hidle t
              (by have := hfT9 j; omega) y hy
          obtain ⟨bb, τ, hτ⟩ := hrule s' j a cf hev hl
          rw [hτ] at hmv
          have hyy := MobilityMatters.Assemble.PlaneEvents.Phase.moving.inj hmv
          obtain ⟨s, hs1', hs2', j', hD, -, hcase⟩ :=
            hclass j hj (f j) s' (by have := hfT j; omega) hidle hs1 a cf hl bb
          rw [hD] at hyy
          rcases hcase with ⟨hD1, hD0, hD0'⟩ | ⟨hj', -⟩
          · exact absurd ⟨r.posAt s j', τ, hD1, hD0, hD0', by rw [← hD]; exact hτ⟩
              (hnoB j hj s' (by have := hfT j; omega))
          · rw [← hyy]
            exact sl_seg_le (stopPoint_mem_segment _ _ _ _)
              (hpt s' j (by omega) (by have := hfT j; omega) hj)
              (hpt s j' (by omega) (by have := hfT j; omega) hj')
        rcases hpos t j with he | ⟨y, hy, he | he⟩
        · rw [he]
          exact hpt t j le_rfl (by omega) hj
        · exact sl_seg_le he (hpt t j le_rfl (by omega) hj) (hyM y hy)
        · rw [he]
          exact hyM y hy
  -- the robot at `M0` looks again: it sees no `SlIn` robot above it
  have hjsS' : SlIn r d T₁ ℓ jstar := (Finset.mem_filter.1 hjsS).2
  have hjsAt : ∀ t ≥ T9, r.posAt t jstar 1 = M0 := fun t ht =>
    le_antisymm (hbelow t ht t ht le_rfl jstar hjsS')
      (by rw [hjsM]; exact hmono jstar hjsS'.1 T9 (by omega) t ht)
  obtain ⟨c1, hc1, hC1⟩ := hfair jstar hjsS'.1 T9
  obtain ⟨c2, hc2, -, y, hy2⟩ := hfair jstar hjsS'.1 (c1 + 1)
  have hidle := BhagatCrashOneAxisCapture.idle_after_complete r c1 jstar hC1
  obtain ⟨s', hs1, hs2, hev, ⟨a, cf, hl⟩, -⟩ :=
    BhagatCrashOneAxisCapture.compute_before r jstar c1 hidle c2 hc2 y hy2
  obtain ⟨bb, τ, hτ⟩ := hrule s' jstar a cf hev hl
  obtain ⟨s, hs1', hs2', j', hD, hup, hcase⟩ :=
    hclass jstar hjsS' c1 s' (by omega) hidle hs1 a cf hl bb
  rcases hcase with ⟨hD1, hD0, hD0'⟩ | ⟨hj', -⟩
  · exact hnoB jstar hjsS' s' (by omega)
      ⟨r.posAt s j', τ, hD1, hD0, hD0', by rw [← hD]; exact hτ⟩
  · have h1 := hbelow s (by omega) s (by omega) le_rfl j' hj'
    have h2 := hjsAt s' (by omega)
    linarith

end MobilityMatters.Survey.Gathering.BhagatCrashOneAxisStripLow
