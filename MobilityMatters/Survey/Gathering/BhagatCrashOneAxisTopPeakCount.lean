module

public import MobilityMatters.Survey.Gathering.BhagatCrashOneAxisTopPeakDest

@[expose] public section

/-!
# `GatheringObstructed`: each robot computes only finitely many peaks

Hub task #1252 piece ([Bhagat2016Faulttolerant] Observation 2, Lemmas 5-7, Theorem 3 p.60-61):
under the triangle invariant `TopPeakDefs.PkInv` at every time, a robot above `H0` never moves
down (`rise_mono`), a robot that set a target above `H0` holds at its next snapshot a point at least
that high (`rise_after`), and every robot computes only finitely many targets above every point of
its snapshot (`robot_peaks_finite`): after its first peak every peak targets the apex, and its
non-rigid move (minimum step `1`) reaches the apex or rises by at least `1/2` along a slope-2 side,
while no peak is computed at the apex height.

| Source | Lean name | Status |
|---|---|---|
| [Bhagat2016Faulttolerant] Observation 2 p.60 (a robot above the base never moves down) | `rise_mono` | PROVED |
| [Bhagat2016Faulttolerant] Algorithm GatheringObstructed p.58-59 (a move ends at its target) | `rise_after` | PROVED |
| [Bhagat2016Faulttolerant] Lemmas 5-7, Theorem 3 p.60-61 (finitely many upward peak moves) | `robot_peaks_finite` | PROVED |

Proof: `moving_next` (only an *Arrive* ends a move, at the target); `peak_geom` (a peak target
from a good snapshot: the robot is at the top, strictly below the apex height, and from above `H0`
its stop is the apex or rises by `≥ 1/2` along a slope-2 side, since `dist² = 5/4 (Δy)² ≥ 1`);
`peak_pair` (between two peak *Computes* the height rises above `H0`, then by `≥ 1/2`); then the
heights of infinitely many peaks would exceed the apex height. `hT` is not used.
-/

namespace MobilityMatters.Survey.Gathering.BhagatCrashOneAxisTopPeakCount

open MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Plane
open MobilityMatters.Survey.Gathering.BhagatCrashOneAxisProgram
open MobilityMatters.Survey.Gathering.BhagatCrashOneAxisTopMono
open MobilityMatters.Survey.Gathering.BhagatCrashOneAxisTopPeakDefs

theorem rise_mono {axes : PlaneAxes} {k : ℕ} {alg : PlaneAlgo axes k}
    (r : PlaneEventRun axes alg) {H0 xL xR : ℝ} (hI : ∀ t, PkInv r H0 xL xR t)
    (hT : ∀ t, TmInv r t) (i : Fin k) (t : ℕ) (h : H0 < r.posAt t i 1) :
    ∀ u ≥ t, r.posAt t i 1 ≤ r.posAt u i 1 := by
  clear hT
  intro u hu
  induction u, hu using Nat.le_induction with
  | base => exact le_rfl
  | succ u hu ih =>
    rcases tm_pos r u i with hp | ⟨y, hy, hs⟩
    · rw [hp]; exact ih
    · have hyu : r.posAt u i 1 ≤ y 1 := by
        by_contra hcon
        push Not at hcon
        rcases ((hI u).2.2 i y hy).2.2 hcon with h1 | ⟨h1, -⟩ <;> linarith
      rcases hs with hs | hs
      · obtain ⟨β, hβ0, -, -, -, hz⟩ := tm_seg hs
        rw [hz]
        nlinarith [mul_nonneg hβ0 (sub_nonneg.2 hyu)]
      · rw [hs]; linarith

open MobilityMatters.Assemble.PlaneEvents in
/-- A moving robot keeps its target after an event, or the event put it at its target. -/
theorem moving_next {axes : PlaneAxes} {k : ℕ} {alg : PlaneAlgo axes k}
    (r : PlaneEventRun axes alg) (u : ℕ) (i : Fin k) (y : P)
    (h : (r.state u).phase i = .moving y) :
    (r.state (u + 1)).phase i = .moving y ∨ r.posAt (u + 1) i = y := by
  change ((r.state u).run (PlaneAlgo.algorithm axes alg) (planePaths axes alg) (r.adv u)
      (r.ev u)).phase i = .moving y ∨
    ((((r.state u).run (PlaneAlgo.algorithm axes alg) (planePaths axes alg) (r.adv u)
      (r.ev u)).conf i).1.1 : P) = y
  generalize r.state u = s at h ⊢
  generalize r.ev u = e
  generalize r.adv u = adv
  rcases e with _ | j | j | ⟨j, q⟩ | j
  · exact Or.inl h
  all_goals
    simp only [EState.run]
    split
    all_goals (try dsimp only)
    all_goals (try split)
    all_goals
      by_cases hji : i = j
      · subst hji
        first
          | (simp_all; done)
          | (rename_i y' heq
             rw [h] at heq
             injection heq with hh
             right
             subst hh
             exact congrArg (fun z => z.1.1) (Function.update_self (f := s.conf) i _))
      · simp [Function.update_of_ne hji, h]

theorem rise_after {axes : PlaneAxes} {k : ℕ} {alg : PlaneAlgo axes k}
    (r : PlaneEventRun axes alg) {H0 xL xR : ℝ} (hI : ∀ t, PkInv r H0 xL xR t)
    (hT : ∀ t, TmInv r t) (i : Fin k) (t₁ : ℕ) (y : P)
    (hy : (r.state (t₁ + 1)).phase i = .moving y) (hH : H0 < y 1) :
    ∀ t₂ > t₁, ∀ a cf, (r.state t₂).phase i = .looked a cf → y 1 ≤ r.posAt t₂ i 1 := by
  intro t₂ ht₂ a cf hl
  have key : ∀ u ≥ t₁ + 1, (r.state u).phase i = .moving y ∨ y 1 ≤ r.posAt u i 1 := by
    intro u hu
    induction u, hu using Nat.le_induction with
    | base => exact Or.inl hy
    | succ u hu ih =>
      rcases ih with hm | hle
      · rcases moving_next r u i y hm with h | h
        · exact Or.inl h
        · right; rw [h]
      · right
        exact hle.trans (rise_mono r hI hT i u (lt_of_lt_of_le hH hle) (u + 1) (by omega))
  rcases key t₂ (by omega) with hm | hle
  · rw [hl] at hm; cases hm
  · exact hle

/-- **A peak target** from a good snapshot `c` of robot `c i = p`. -/
theorem peak_geom {k : ℕ} {H0 xL xR : ℝ} (hLR : xL ≤ xR) (c : Fin k → P)
    (hc : Good H0 xL xR c) (i : Fin k) (p : P) (hp : c i = p) (b : Bool) (y : P)
    (hseg : y ∈ segment ℝ p (bdestB b p (Finset.univ.image c)))
    (hfar : y = bdestB b p (Finset.univ.image c) ∨ 1 ≤ dist p y)
    (hpk : ∀ j, c j 1 < y 1) :
    H0 ≤ p 1 ∧ p 1 < H0 + (xR - xL) ∧
      (H0 < p 1 → p 1 + 1 / 2 ≤ y 1 ∨ H0 + (xR - xL) ≤ y 1) := by
  subst hp
  obtain ⟨-, hd2, hd3, hd4⟩ := BhagatCrashOneAxisTopPeakDest.dest_good hLR c hc i b
  generalize bdestB b (c i) (Finset.univ.image c) = D at hseg hfar hd2 hd3 hd4
  obtain ⟨α, β, hα, hβ, hαβ, hyab⟩ := hseg
  have hy0 : y 0 = α * c i 0 + β * D 0 := by
    rw [← hyab]; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have hy1 : y 1 = α * c i 1 + β * D 1 := by
    rw [← hyab]; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have hα' : α = 1 - β := by linarith
  subst hα'
  have hpi := hpk i
  have hDup : c i 1 < D 1 := by
    by_contra hcon
    push Not at hcon
    rw [hy1] at hpi
    nlinarith [mul_nonneg hβ (sub_nonneg.2 hcon)]
  have hmax : ∀ j, c j 1 ≤ c i 1 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨j', hj'⟩ := hd2 hDup hcon
    have h' := hpk j'
    rw [← hj', hy1] at h'
    nlinarith [mul_nonneg hα (sub_nonneg.2 hDup.le)]
  obtain ⟨j₀, hm, hH0, htop, -⟩ := hc
  have hij : c i 1 = c j₀ 1 := le_antisymm (hm i) (hmax j₀)
  have hle : c i 1 ≤ H0 + (xR - xL) := by
    rcases htop i hij with ⟨h1, -⟩ | ⟨-, ⟨-, h2, -⟩ | ⟨-, h2, -⟩⟩
    · linarith
    · exact h2
    · exact h2
  have hlt : c i 1 < H0 + (xR - xL) := by
    refine lt_of_le_of_ne hle fun heq => ?_
    have := hd4 hmax heq
    rw [this] at hDup
    exact lt_irrefl _ hDup
  refine ⟨by linarith, hlt, fun hH => ?_⟩
  obtain ⟨hss, hA⟩ := hd3 hDup hmax
  have hDA := hA hH
  subst hDA
  rw [bc_vec0] at hy0
  rw [bc_vec1] at hy1
  rcases hfar with hfar | hfar
  · right
    rw [hfar, bc_vec1]
  · left
    have hd : dist (c i) y ^ 2 = (c i 0 - y 0) ^ 2 + (c i 1 - y 1) ^ 2 := by
      rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two,
        Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]
    have hd1 : 1 ≤ (c i 0 - y 0) ^ 2 + (c i 1 - y 1) ^ 2 := by
      rw [← hd]; nlinarith [dist_nonneg (x := c i) (y := y)]
    have e1 : y 1 - c i 1 = β * (H0 + (xR - xL) - c i 1) := by rw [hy1]; ring
    have e0 : y 0 - c i 0 = β * ((xL + xR) / 2 - c i 0) := by rw [hy0]; ring
    have hrel : (y 1 - c i 1) ^ 2 = 4 * (y 0 - c i 0) ^ 2 := by
      rcases hss with ⟨⟨-, -, hL⟩, -⟩ | ⟨⟨-, -, hR⟩, -⟩
      · have : H0 + (xR - xL) - c i 1 = 2 * ((xL + xR) / 2 - c i 0) := by linarith
        rw [e1, e0, this]; ring
      · have : H0 + (xR - xL) - c i 1 = -2 * ((xL + xR) / 2 - c i 0) := by linarith
        rw [e1, e0, this]; ring
    by_contra hcon
    push Not at hcon
    have hsq : (y 1 - c i 1) ^ 2 < 1 / 4 := by nlinarith
    nlinarith

/-- A peak *Compute* of robot `i` at time `t`. -/
def IsPeak {axes : PlaneAxes} {k : ℕ} {alg : PlaneAlgo axes k}
    (r : PlaneEventRun axes alg) (i : Fin k) (t : ℕ) : Prop :=
  r.ev t = .compute i ∧ ∃ (a : (PlaneAlgo.system axes alg).Adv)
    (cf : Fin k → (PlaneAlgo.system axes alg).Pos × (PlaneAlgo.system axes alg).Light),
    (r.state t).phase i = .looked a cf ∧ ∃ y : P, (r.state (t + 1)).phase i = .moving y ∧
      ∀ j, tmPt (cf j).1 1 < y 1

theorem peak_run {axes : PlaneAxes} {k : ℕ} {alg : PlaneAlgo axes k}
    (r : PlaneEventRun axes alg)
    (hrule : ∀ t i a cf, r.ev t = .compute i → (r.state t).phase i = .looked a cf →
      ∃ (b : Bool) (τ : ℝ), (r.state (t + 1)).phase i =
        .moving (stopPoint (r.posAt t i)
          (bdestB b (r.posAt t i) (Finset.univ.image fun j => ((cf j).1 : P))) τ 1))
    {H0 xL xR : ℝ} (hLR : xL ≤ xR) (hI : ∀ t, PkInv r H0 xL xR t) (i : Fin k) (t : ℕ)
    (a : (PlaneAlgo.system axes alg).Adv)
    (cf : Fin k → (PlaneAlgo.system axes alg).Pos × (PlaneAlgo.system axes alg).Light)
    (hev : r.ev t = .compute i) (hl : (r.state t).phase i = .looked a cf) (y : P)
    (hy : (r.state (t + 1)).phase i = .moving y) (hpk : ∀ j, tmPt (cf j).1 1 < y 1) :
    H0 ≤ r.posAt t i 1 ∧ r.posAt t i 1 < H0 + (xR - xL) ∧ H0 < y 1 ∧
      (H0 < r.posAt t i 1 → r.posAt t i 1 + 1 / 2 ≤ y 1 ∨ H0 + (xR - xL) ≤ y 1) := by
  obtain ⟨hci, hgood, -⟩ := (hI t).2.1 i a cf hl
  obtain ⟨b, τ, hm⟩ := hrule t i a cf hev hl
  rw [hy] at hm
  have hyz : y = stopPoint (r.posAt t i)
      (bdestB b (r.posAt t i) (Finset.univ.image fun j => ((cf j).1 : P))) τ 1 := by
    injection hm
  have hseg := stopPoint_mem_segment (r.posAt t i)
      (bdestB b (r.posAt t i) (Finset.univ.image fun j => ((cf j).1 : P))) τ 1
  have hfar := stopPoint_reaches_or_far (r.posAt t i)
      (bdestB b (r.posAt t i) (Finset.univ.image fun j => ((cf j).1 : P))) τ 1
  rw [← hyz] at hseg hfar
  obtain ⟨h1, h2, h3⟩ := peak_geom hLR (fun j => tmPt (cf j).1) hgood i (r.posAt t i) hci b y
    hseg hfar hpk
  have hpi := hpk i
  rw [hci] at hpi
  exact ⟨h1, h2, by linarith, h3⟩

theorem peak_pair {axes : PlaneAxes} {k : ℕ} {alg : PlaneAlgo axes k}
    (r : PlaneEventRun axes alg)
    (hrule : ∀ t i a cf, r.ev t = .compute i → (r.state t).phase i = .looked a cf →
      ∃ (b : Bool) (τ : ℝ), (r.state (t + 1)).phase i =
        .moving (stopPoint (r.posAt t i)
          (bdestB b (r.posAt t i) (Finset.univ.image fun j => ((cf j).1 : P))) τ 1))
    {H0 xL xR : ℝ} (hLR : xL ≤ xR) (hI : ∀ t, PkInv r H0 xL xR t)
    (hT : ∀ t, TmInv r t) (i : Fin k) (t t' : ℕ) (htt : t < t')
    (hp : IsPeak r i t) (hp' : IsPeak r i t') :
    H0 < r.posAt t' i 1 ∧ (H0 < r.posAt t i 1 → r.posAt t i 1 + 1 / 2 ≤ r.posAt t' i 1) ∧
      r.posAt t' i 1 < H0 + (xR - xL) := by
  obtain ⟨hev, a, cf, hl, y, hy, hpk⟩ := hp
  obtain ⟨hev', a', cf', hl', y', hy', hpk'⟩ := hp'
  obtain ⟨-, -, hH, h4⟩ := peak_run r hrule hLR hI i t a cf hev hl y hy hpk
  obtain ⟨-, h2', -, -⟩ := peak_run r hrule hLR hI i t' a' cf' hev' hl' y' hy' hpk'
  have hra := rise_after r hI hT i t y hy hH t' htt a' cf' hl'
  refine ⟨by linarith, fun hpos => ?_, h2'⟩
  rcases h4 hpos with h | h <;> linarith

theorem robot_peaks_finite {axes : PlaneAxes} {k : ℕ} {alg : PlaneAlgo axes k}
    (r : PlaneEventRun axes alg)
    (hrule : ∀ t i a cf, r.ev t = .compute i → (r.state t).phase i = .looked a cf →
      ∃ (b : Bool) (τ : ℝ), (r.state (t + 1)).phase i =
        .moving (stopPoint (r.posAt t i)
          (bdestB b (r.posAt t i) (Finset.univ.image fun j => ((cf j).1 : P))) τ 1))
    {H0 xL xR : ℝ} (hb : TriBase r H0 xL xR) (hI : ∀ t, PkInv r H0 xL xR t)
    (hT : ∀ t, TmInv r t) (i : Fin k) :
    ∃ T : ℕ, ∀ t ≥ T, ∀ a cf, r.ev t = .compute i → (r.state t).phase i = .looked a cf →
      ∀ y : P, (r.state (t + 1)).phase i = .moving y → ∃ j, y 1 ≤ tmPt (cf j).1 1 := by
  have hLR := hb.1
  by_contra hcon
  push Not at hcon
  have hP : ∀ T, ∃ t ≥ T, IsPeak r i t := fun T => by
    obtain ⟨t, ht, a, cf, hev, hl, y, hy, hpk⟩ := hcon T
    exact ⟨t, ht, hev, a, cf, hl, y, hy, hpk⟩
  have hn : ∀ n : ℕ, ∃ t, IsPeak r i t ∧ H0 + (n : ℝ) / 2 < r.posAt t i 1 := by
    intro n
    induction n with
    | zero =>
      obtain ⟨t0, -, hp0⟩ := hP 0
      obtain ⟨t1, ht1, hp1⟩ := hP (t0 + 1)
      obtain ⟨h1, -, -⟩ := peak_pair r hrule hLR hI hT i t0 t1 (by omega) hp0 hp1
      exact ⟨t1, hp1, by simpa using h1⟩
    | succ n ih =>
      obtain ⟨t, hpt, ht⟩ := ih
      obtain ⟨t', ht', hp'⟩ := hP (t + 1)
      obtain ⟨-, h2, -⟩ := peak_pair r hrule hLR hI hT i t t' (by omega) hpt hp'
      have hn0 : (0 : ℝ) ≤ (n : ℝ) / 2 := by positivity
      have := h2 (by linarith)
      refine ⟨t', hp', ?_⟩
      push_cast
      linarith
  obtain ⟨t, hpt, ht⟩ := hn ⌈2 * (xR - xL)⌉₊
  obtain ⟨hev, a, cf, hl, y, hy, hpk⟩ := hpt
  obtain ⟨-, h2, -, -⟩ := peak_run r hrule hLR hI i t a cf hev hl y hy hpk
  have hc := Nat.le_ceil (2 * (xR - xL))
  linarith

end MobilityMatters.Survey.Gathering.BhagatCrashOneAxisTopPeakCount
