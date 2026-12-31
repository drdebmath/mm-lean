module

public import MobilityMatters.Techniques.LineSearch.TwoSpeedsChain
public import MobilityMatters.Techniques.LineSearch.TwoSpeedsCowPath

@[expose] public section

/-!
# From a two-speed strategy of the engine to its runs on the line

For any face-to-face, fault-free line parts of the composed engine with one exit and distinct speeds:
the line instances of a fixed speed vector (`lineInstSp`, `lineInstSp_wf`), the runs of an admissible
strategy on them as `LineRuns` (`runsSp`) and, for two robots, as `TwoSpeedsChain.SRuns` (`ofStrat`),
and the bound as the rows write it (`fb`, `of_tau`).  A two-speed row needs only its own model's
deadline on top of these.

No model of a family is used.  Moved verbatim from `Survey/LinearSearch/TwoSpeedsLower.lean` and
`Survey/LinearSearch/TwoSpeedsLowerRows.lean` (hub task #4672; both namespaces are unchanged), which
keep the rows.
-/

namespace MobilityMatters.Survey.LinearSearch.TwoSpeedsLower

open MobilityMatters.Formalization
open MobilityMatters.Search
open MobilityMatters.Assemble.Search
open MobilityMatters.Assemble.Search.Compose
open MobilityMatters.Assemble.Search.Assumptions
open MobilityMatters.Survey.EvacuationRows.Cone
open MobilityMatters.Survey.EvacuationRows.LineF2FLower (LineRuns dist_on_line)

local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The line instance of `k` robots of speeds `sp` with the exit at `(x, 0)`. -/
noncomputable def lineInstSp (k : ℕ) (sp : ℕ → ℝ) (x : ℝ) : SearchInstance :=
  { instanceOf .line .one k with hidden := !₂[x, 0], exits := {!₂[x, 0]}, speeds := sp }

/-- Any two line instances `lineInstSp k sp x` and `lineInstSp k sp y` with the same robot count and speeds, differing only in the exit abscissa, have the same shape (`SameShape`). Used in `runsSp` to obtain the `causal` field of `LineRuns` from the face-to-face communication condition `Compose.CommOk`. -/
theorem lineInstSp_shape (k : ℕ) (sp : ℕ → ℝ) (x y : ℝ) :
    SameShape (lineInstSp k sp x) (lineInstSp k sp y) := by
  simp [SameShape, lineInstSp, instanceOf, exitsOf]

/-- Well formed for any line parts with one exit, two robots and no faults.  (The generic
statements of this file, `lineInstSp_wf`, `runsSp` and `speeds_eq`, are stated over the parts of
the composed engine since task 90, 16 Nov 2026: the weight condition, the positive team and the
common start, which the reference engine gave for the axes, are hypotheses on the meanings; each is
checked equivalent to its reference statement in `Assemble/Search/RestateCheckCleanup.lean`.) -/
theorem lineInstSp_wf (P : Parts) (hd : P.domain = Family.Domain.Line.meaning)
    (he : P.exits = Family.Exits.One.meaning)
    (hb : P.budget = 0) (hg : ∀ w : SearchInstance, P.goal.weightOk w)
    (hpos : P.robots.Positive) (k : ℕ)
    (hk : P.robots.ok k)
    (sp : ℕ → ℝ) (hsp : P.speeds.profile (P.domain.speedRange P.goal.everyRobot) sp) (x : ℝ)
    (hx : 1 ≤ |x|) :
    WellFormed P (lineInstSp k sp x) := by
  have hk1 := hpos k hk
  refine ⟨hk, ?_, ?_, ?_, ?_, ?_, hsp, hg _⟩
  · rw [he, hd]
    change ({!₂[x, 0]} : Finset E).card = 1
    simp
  · rw [hd]
    change (!₂[x, 0] : E) 1 = 0 ∧ LineExit ((!₂[x, 0] : E) 0) ∧ lineAxis = lineAxis ∧
      (0 : E) = 0 ∧ (!₂[x, 0] : E) ∈ ({!₂[x, 0]} : Finset E)
    exact ⟨by simp, by simpa [LineExit] using hx, rfl, rfl, Finset.mem_singleton_self _⟩
  · change 0 < k; omega
  · change 0 < k; omega
  · rw [hb]; change (∅ : Finset ℕ).card ≤ 0; simp

/-- In `lineInstSp k sp x` the distance from the start (the origin) to the hidden exit `(x, 0)` is `|x|`. Used in `nine_v_le_ls` and `nine_v_le_ev` to turn the deadline `speedBound / min speeds * dist start hidden` into `B * |x|` for the `hsol` field of `runsSp`. -/
theorem lineInstSp_dist (k : ℕ) (sp : ℕ → ℝ) (x : ℝ) :
    dist (lineInstSp k sp x).start (lineInstSp k sp x).hidden = |x| := by
  change dist (0 : E) (!₂[x, 0] : E) = |x|
  rw [dist_on_line (by simp) (by simp)]
  simp

/-- **The runs of an admissible face-to-face two-speed strategy** on the line instances of the
speeds `sp`, when every robot reaches every exit `x` by `B·|x|`. -/
noncomputable def runsSp (P : Parts) (hd : P.domain = Family.Domain.Line.meaning)
    (he : P.exits = Family.Exits.One.meaning)
    (hb : P.budget = 0) (hg : ∀ w : SearchInstance, P.goal.weightOk w)
    (hpos : P.robots.Positive)
    (hsd : P.speeds = Model.Speeds.Distinct.meaning) (hf : P.faults = Model.Faults.None.meaning)
    (hc : P.communication = Model.Communication.F2f.meaning)
    (hstart : P.goal.startOk = Goal.commonStart)
    (alg : SearchStrategy) (hadm : Admissible P alg)
    (sp : ℕ → ℝ) (hsp : P.speeds.profile (P.domain.speedRange P.goal.everyRobot) sp) (B : ℝ)
    (hsol : ∀ x, 1 ≤ |x| → ∀ i, ∃ t, 0 ≤ t ∧ t ≤ B * |x| ∧
      alg.γ (lineInstSp alg.k sp x) alg.coins i t = !₂[x, 0]) : LineRuns alg.k where
  γ x := alg.γ (lineInstSp alg.k sp x) alg.coins
  T := B
  start x hx i := by
    have h := hadm.2.1 _ (lineInstSp_wf P hd he hb hg hpos alg.k hadm.1 sp hsp x hx)
    rw [hstart] at h
    exact h alg.coins i
  speed x hx i := by
    have h := hadm.2.2.1 _ (lineInstSp_wf P hd he hb hg hpos alg.k hadm.1 sp hsp x hx)
    rw [hsd] at h
    have hprof := hsp
    rw [hsd, hd] at hprof
    obtain ⟨-, hrange⟩ := hprof
    obtain ⟨h0, h1, h2⟩ := hrange
    have hle : sp i.val ≤ 1 := by
      rcases Nat.lt_or_ge i.val 2 with hi | hi
      · interval_cases hv : i.val
        · rw [h0]
        · exact h1
      · rw [h2 _ hi]
    intro s t hs hst
    have := h.2 i s t hs hst
    change dist _ _ ≤ sp i.val * (t - s) at this
    nlinarith
  line x hx i t ht := by
    have h := hadm.2.2.2.1 _ (lineInstSp_wf P hd he hb hg hpos alg.k hadm.1 sp hsp x hx) alg.coins i t ht
    have hdom : (lineInstSp alg.k sp x).domain = lineAxis := rfl
    rw [hdom] at h
    exact h
  causal x y hx hy := F2FCausal.of_sameRun fun i s hne => by
    have h := hadm.2.2.2.2.1 _ _ (lineInstSp_wf P hd he hb hg hpos alg.k hadm.1 sp hsp x hx)
      (lineInstSp_wf P hd he hb hg hpos alg.k hadm.1 sp hsp y hy)
    unfold Compose.CommOk at h
    rw [hf, hc] at h
    exact h (lineInstSp_shape alg.k sp x y) alg.coins i s hne
  solve := hsol

/-- The speeds of an instance fit the profile of its axes. -/
theorem speeds_eq {P : Parts} (hd : P.domain = Family.Domain.Line.meaning)
    (hsd : P.speeds = Model.Speeds.Distinct.meaning)
    {w : SearchInstance} (hw : WellFormed P w) :
    w.speeds 0 = 1 ∧ 0 < w.speeds 1 ∧ w.speeds 1 ≤ 1 :=
  TwoSpeedsBampas.speeds_of hd hsd hw

end MobilityMatters.Survey.LinearSearch.TwoSpeedsLower

namespace MobilityMatters.Survey.LinearSearch.TwoSpeedsLowerRows

open MobilityMatters.Search
open MobilityMatters.Assemble.Search
open MobilityMatters.Assemble.Search.Compose
open MobilityMatters.Assemble.Search.Assumptions
open MobilityMatters.Formalization
open MobilityMatters.Survey.EvacuationRows.Cone
open MobilityMatters.Survey.LinearSearch.TwoSpeedsLower
open MobilityMatters.Survey.LinearSearch.TwoSpeedsChain
open MobilityMatters.Survey.LinearSearch.TwoSpeedsChain.BRuns (tauS)

local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Face-to-face causality survives a renaming of the robots. -/
theorem f2f_cast {k : ℕ} (e : Fin 2 ≃ Fin k) {γa γb : Fin k → ℝ → E} {va vb : E}
    (h : F2FCausal γa γb va vb) :
    F2FCausal (fun i => γa (e i)) (fun i => γb (e i)) va vb := by
  intro i s hne
  obtain ⟨j, u, hu0, hus, hm, hf⟩ := h (e i) s hne
  refine ⟨e.symm j, u, hu0, hus, ?_, ?_⟩
  · rcases hm with hm | hm
    · left
      rcases hm with hji | ⟨u', h1, h2, h3⟩
      · left; rw [hji]; simp
      · right; exact ⟨u', h1, h2, by simpa using h3⟩
    · right
      rcases hm with hji | ⟨u', h1, h2, h3⟩
      · left; rw [hji]; simp
      · right; exact ⟨u', h1, h2, by simpa using h3⟩
  · rcases hf with ⟨h', h1, h2, h3⟩ | ⟨h', h1, h2, h3⟩
    · left; exact ⟨h', h1, h2, by simpa using h3⟩
    · right; exact ⟨h', h1, h2, by simpa using h3⟩

/-- The speed facts of a profile of a line variant with distinct speeds.  (`profile_facts` and
`ofStrat` are stated over the parts of the composed engine since task 90, 16 Nov 2026; each is
checked against its reference statement in `Assemble/Search/RestateCheckCleanup.lean`.) -/
theorem profile_facts {P : Parts} (hd : P.domain = Family.Domain.Line.meaning)
    (hsd : P.speeds = Model.Speeds.Distinct.meaning) {sp : ℕ → ℝ}
    (hsp : P.speeds.profile (P.domain.speedRange P.goal.everyRobot) sp) :
    sp 0 = 1 ∧ 0 < sp 1 ∧ sp 1 ≤ 1 := by
  rw [hsd, hd] at hsp
  obtain ⟨hpos, h2⟩ := hsp
  exact ⟨h2.1, hpos 1, h2.2.1⟩

/-- **The runs of a two-speed face-to-face strategy** as `SRuns`. -/
noncomputable def ofStrat (P : Parts) (hd : P.domain = Family.Domain.Line.meaning)
    (he : P.exits = Family.Exits.One.meaning) (hb : P.budget = 0)
    (hg : ∀ w : SearchInstance, P.goal.weightOk w) (hpos : P.robots.Positive)
    (hsd : P.speeds = Model.Speeds.Distinct.meaning) (hf : P.faults = Model.Faults.None.meaning)
    (hc : P.communication = Model.Communication.F2f.meaning)
    (hstart : P.goal.startOk = Goal.commonStart)
    (alg : SearchStrategy) (hadm : Admissible P alg) (hk : alg.k = 2)
    (sp : ℕ → ℝ) (hsp : P.speeds.profile (P.domain.speedRange P.goal.everyRobot) sp) (B : ℝ)
    (hsol : ∀ x, 1 ≤ |x| → ∀ i, ∃ t, 0 ≤ t ∧ t ≤ B * |x| ∧
      alg.γ (lineInstSp alg.k sp x) alg.coins i t = !₂[x, 0]) : SRuns :=
  let L := runsSp P hd he hb hg hpos hsd hf hc hstart alg hadm sp hsp B hsol
  { γ := fun x i => alg.γ (lineInstSp alg.k sp x) alg.coins (finCongr hk.symm i)
    T := B
    v := sp 1
    hv0 := (profile_facts hd hsd hsp).2.1
    hv1 := (profile_facts hd hsd hsp).2.2
    start := fun x hx i => L.start x hx _
    speed := fun x hx i => L.speed x hx _
    slow := fun x hx => by
      have h := hadm.2.2.1 _ (lineInstSp_wf P hd he hb hg hpos alg.k hadm.1 sp hsp x hx)
      rw [hsd] at h
      exact h.2 (finCongr hk.symm 1)
    line := fun x hx i t ht => L.line x hx _ t ht
    wcausal := fun x y hx hy => MobilityMatters.Survey.LinearSearch.TwoSpeedsChain.F2FCausal.toW
      (f2f_cast (finCongr hk.symm) (L.causal x y hx hy))
    causal := fun x y hx hy => f2f_cast (finCongr hk.symm) (L.causal x y hx hy)
    solve := fun x hx i => L.solve x hx _ }

/-- The survey's bound, as the rows write it. -/
noncomputable def fb (v : ℝ) : ℝ :=
  if v ≤ (1 : ℝ) / (3 : ℝ) then ((1 : ℝ) + (3 : ℝ) * v) / ((1 : ℝ) - v) else (9 : ℝ) * v

/-- From `τ* ≤ B/v`, `(1+3v)/(1−v) ≤ B`. -/
theorem of_tau {v B : ℝ} (hv0 : 0 < v) (h : tauS v ≤ B / v) :
    (1 + 3 * v) / (1 - v) ≤ B := by
  rw [le_div_iff₀ hv0] at h
  have e : tauS v * v = (1 + 3 * v) / (1 - v) := by
    unfold tauS; field_simp
  linarith

end MobilityMatters.Survey.LinearSearch.TwoSpeedsLowerRows
