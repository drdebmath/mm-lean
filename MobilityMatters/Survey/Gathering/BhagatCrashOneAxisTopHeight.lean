module

public import MobilityMatters.Survey.Gathering.BhagatCrashOneAxisTopMono
public import MobilityMatters.Survey.Gathering.BhagatCrashOneAxisTopPeak

@[expose] public section

/-!
# `GatheringObstructed`: the maximal height is eventually constant

Hub task #1195 piece ([Bhagat2016Faulttolerant] §4.3, Observation 2 and Lemmas 5-6): in an event run
whose every *Compute* follows `hrule`, with the correct robots fair, the maximal height `h` of the
robots is reached and never changes from some time `T` on (finitely many upward moves: nobody leaves
the peak triangle, each upward move is completed or covers distance at least `1`).
-/

namespace MobilityMatters.Survey.Gathering.BhagatCrashOneAxisTopHeight

open MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Plane
open MobilityMatters.Survey.Gathering.BhagatCrashOneAxisProgram

open MobilityMatters.Assemble.PlaneEvents in
/-- A robot that is not the robot of the event at time `t` (`(r.ev t).robot ≠ some i`) keeps its
position across that event. In `height_eventually_const` this bounds a crashed robot: from its
crash time on no event names it (`d.frozen`), so its height never exceeds the maximal height. -/
theorem th_other {axes : PlaneAxes} {k : ℕ} {alg : PlaneAlgo axes k}
    (r : PlaneEventRun axes alg) (t : ℕ) (i : Fin k) (h : (r.ev t).robot ≠ some i) :
    r.posAt (t + 1) i = r.posAt t i := by
  show (((r.state t).run (PlaneAlgo.algorithm axes alg) (planePaths axes alg) (r.adv t)
    (r.ev t)).conf i).1.1 = ((r.state t).conf i).1.1
  generalize r.ev t = e at h ⊢
  generalize r.state t = s
  generalize r.adv t = adv
  rcases e with _ | j | j | ⟨j, q⟩ | j
  · rfl
  all_goals
    have hne : i ≠ j := fun hij => h (by subst hij; rfl)
    simp only [EState.run]
    repeat' split
    all_goals first
      | rfl
      | (simp only [Function.update]; split <;> first | exact absurd ‹i = j› hne | rfl)

/-- If `M t` bounds the height of every robot at time `t` (`hle`) and never decreases from one
time to the next (`hmono1`), then every point of a snapshot held at time `t` is at most `M t`
high. By `tm_looked`, a snapshot held after an event was held before it or was just taken of the
configuration before it. In `height_eventually_const` this bounds the targets computed after
`T₀` by the maximal height. -/
theorem th_looked {axes : PlaneAxes} {k : ℕ} {alg : PlaneAlgo axes k}
    (r : PlaneEventRun axes alg) (M : ℕ → ℝ) (hle : ∀ t j, r.posAt t j 1 ≤ M t)
    (hmono1 : ∀ t, M t ≤ M (t + 1)) :
    ∀ t i a cf, (r.state t).phase i = .looked a cf →
      ∀ j, BhagatCrashOneAxisTopMono.tmPt (cf j).1 1 ≤ M t := by
  intro t
  induction t with
  | zero =>
    intro i a cf h
    have h0 : (r.state 0).phase i = .idle := rfl
    rw [h0] at h
    cases h
  | succ t ih =>
    intro i a cf h j
    obtain ⟨-, hprev | hcf⟩ := BhagatCrashOneAxisTopMono.tm_looked r t i a cf h
    · exact (ih i a cf hprev j).trans (hmono1 t)
    · subst hcf
      exact (hle t j).trans (hmono1 t)

/-- **The maximal height is eventually constant** ([Bhagat2016Faulttolerant] §4.3, Observation 2,
Lemmas 5-6). Assume every *Compute* follows `hrule`, every correct robot completes a cycle
infinitely often (`hfair`) and some robot is correct (`hcor`). Then there are a time `T` and a
height `h` such that from `T` on some robot is at height `h` and no robot is higher.

Proof: the maximal height `M t` never decreases (`height_mono`). From `T₀` on no *Compute*
targets above its snapshot (`peak_eventually_none`). After its crash time a crashed robot stays
put (`th_other`). After a correct robot's first completed cycle from `T₀` on, its target lies
at most as high as its snapshot, so at most `M t` (`th_looked`). Hence from some `T₁` on
`M (t + 1) ≤ M t`, and `M` is constant. -/
theorem height_eventually_const {axes : PlaneAxes} {k : ℕ} {alg : PlaneAlgo axes k}
    (r : PlaneEventRun axes alg) (d : PlaneEventCrash r)
    (hrule : ∀ t i a cf, r.ev t = .compute i → (r.state t).phase i = .looked a cf →
      ∃ (b : Bool) (τ : ℝ), (r.state (t + 1)).phase i =
        .moving (stopPoint (r.posAt t i)
          (bdestB b (r.posAt t i) (Finset.univ.image fun j => ((cf j).1 : P))) τ 1))
    (hfair : ∀ i, i ∉ d.crashed → ∀ T, ∃ t ≥ T, r.Completes t i)
    (hcor : ∃ i, i ∉ d.crashed) :
    ∃ (T : ℕ) (h : ℝ), ∀ t ≥ T, (∃ j, r.posAt t j 1 = h) ∧ ∀ j, r.posAt t j 1 ≤ h := by
  classical
  obtain ⟨i₀, -⟩ := hcor
  have hne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨i₀, Finset.mem_univ _⟩
  obtain ⟨M, hMdef⟩ : ∃ M : ℕ → ℝ,
      M = fun t => Finset.univ.sup' hne (fun j => r.posAt t j 1) := ⟨_, rfl⟩
  have hle : ∀ t j, r.posAt t j 1 ≤ M t := fun t j => by
    rw [hMdef]
    exact Finset.le_sup' (fun j => r.posAt t j 1) (Finset.mem_univ j)
  have hatt : ∀ t, ∃ j, r.posAt t j 1 = M t := fun t => by
    rw [hMdef]
    obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup' hne (fun j => r.posAt t j 1)
    exact ⟨j, hj.symm⟩
  have hmono1 : ∀ t, M t ≤ M (t + 1) := fun t => by
    obtain ⟨i, hi⟩ := hatt t
    obtain ⟨j, hj⟩ := BhagatCrashOneAxisTopMono.height_mono r hrule t i
    rw [← hi]
    exact hj.trans (hle (t + 1) j)
  have hmono : Monotone M := monotone_nat_of_le_succ hmono1
  have hLI := th_looked r M hle hmono1
  obtain ⟨T₀, hT₀⟩ := BhagatCrashOneAxisTopPeak.peak_eventually_none r hrule
  have hrob : ∀ i, ∃ Ti : ℕ, ∀ t ≥ Ti, r.posAt (t + 1) i 1 ≤ M t := by
    intro i
    by_cases hc : i ∈ d.crashed
    · refine ⟨d.crashAt i, fun t ht => ?_⟩
      rw [th_other r t i (d.frozen i hc t ht)]
      exact hle t i
    · obtain ⟨t₁, ht₁, hC⟩ := hfair i hc T₀
      have hidle := BhagatCrashOneAxisCapture.idle_after_complete r t₁ i hC
      refine ⟨t₁ + 1, fun t ht => ?_⟩
      rcases BhagatCrashOneAxisTopMono.tm_pos r t i with hp | ⟨y, hy, hz⟩
      · rw [hp]
        exact hle t i
      · obtain ⟨s, hs1, hs2, hev, ⟨a, cf, hl⟩, hmv⟩ :=
          BhagatCrashOneAxisCapture.compute_before r i t₁ hidle t ht y hy
        obtain ⟨j, hj⟩ := hT₀ s (by omega) i a cf hev hl y hmv
        have hy1 : y 1 ≤ M t :=
          hj.trans ((hLI s i a cf hl j).trans (hmono (by omega : s ≤ t)))
        rcases hz with hz | hz
        · obtain ⟨b, hb0, hb1, -, -, hz1⟩ := BhagatCrashOneAxisTopMono.tm_seg hz
          rw [hz1]
          nlinarith [mul_le_mul_of_nonneg_left hy1 hb0,
            mul_le_mul_of_nonneg_left (hle t i) (sub_nonneg.2 hb1)]
        · rw [hz]
          exact hy1
  choose Ti hTi using hrob
  have hTi1 : ∀ i, Ti i ≤ Finset.univ.sup Ti := fun i => Finset.le_sup (Finset.mem_univ i)
  generalize Finset.univ.sup Ti = T₁ at hTi1
  have hstep : ∀ t ≥ T₁, M (t + 1) ≤ M t := fun t ht => by
    obtain ⟨i, hi⟩ := hatt (t + 1)
    rw [← hi]
    exact hTi i t ((hTi1 i).trans ht)
  have hconst : ∀ t ≥ T₁, M t = M T₁ := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => rfl
    | succ t ht ih =>
      rw [← ih]
      exact le_antisymm (hstep t ht) (hmono1 t)
  refine ⟨T₁, M T₁, fun t ht => ⟨?_, fun j => ?_⟩⟩
  · obtain ⟨j, hj⟩ := hatt t
    exact ⟨j, hj.trans (hconst t ht)⟩
  · rw [← hconst t ht]
    exact hle t j

end MobilityMatters.Survey.Gathering.BhagatCrashOneAxisTopHeight

