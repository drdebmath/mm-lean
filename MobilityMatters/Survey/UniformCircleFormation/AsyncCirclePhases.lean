module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleAlgorithm

@[expose] public section

/-!
# Uniform circle formation in ASYNC: the interface of the phase analysis

Source: [Flocchini2017Uniform] (arXiv version), §2 p. 5 (frozen), §5.3 pp. 57-72.

Vocabulary over the actual event runs of the generated axes (`axes_async`), shared by the
n > 5 (#732) and n = 5 (#731) proofs: the configuration of a run (`cfgAt`), frozen swarms
(`FrozenAt`; a robot holding a snapshot is frozen only if the *Move* computed from it ends where it
stands), the properties of a walker and finish rule that Lemmas 5.3.1-5.3.10 use (`RulesOk`), the
obligations on the critical-point rule for a cautious move (`CritOk`), and the sequence
`S_i = F(R(t_i))` of frozen Valid configurations of the proof of Lemma 5.3.13 (`nextS`,
`ValidChainLink`).

| Source | Lean name | Status |
| --- | --- | --- |
| §2 frozen swarm | `FrozenAt` | DEFINITION |
| Obs. 4.1.19, Props. 4.1.20-4.1.22, proof of Lemma 5.3.10 | `RulesOk` | DEFINITION (interface) |
| §4.2, §5.1–5.2 | `cautiousJob`, `CautiousPrefix`, `CritOk` | DEFINITION (interface) |
| §4.2 | `genDest_eq_cautiousDest` | PROVED |
| §5.2 parity of Pre-regular sets | `not_preRegular_cfgAt_of_odd` | PROVED |
| Lemma 5.1.1, finite-stop argument | `cautious_reaches_endpoints` | PROVED (CONDITIONAL: nonincreasing distances and strict progress supplied by the event-run proof) |
| Lemma 5.3.11 (`S''`), proof of Lemma 5.3.13 | `nextS`, `ValidChainLink` | DEFINITION |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

noncomputable section

/-- The set of positions of an event run after `t` events. -/
def cfgAt {n : ℕ} {tg : View .none → P} (r : PlaneEventRun axes_async (localAlgo n tg))
    (t : ℕ) : Finset P :=
  Finset.univ.image (r.posAt t)

/-- The swarm is **frozen** after `t` events (§2, p. 5): no robot has a trajectory other than its
position. A waiting robot is frozen; a robot holding a snapshot is frozen when the *Move* computed
from it ends where it stands; a moving robot is frozen when its path ends where it stands. -/
def FrozenAt {n : ℕ} {tg : View .none → P} (r : PlaneEventRun axes_async (localAlgo n tg))
    (t : ℕ) : Prop :=
  ∀ i, match (r.state t).phase i with
    | .idle => True
    | .looked a cf =>
        (PlaneAlgo.system axes_async (localAlgo n tg)).move a cf i
          ((PlaneAlgo.algorithm axes_async (localAlgo n tg)).compute ((r.state t).conf i).2
            ((PlaneAlgo.system axes_async (localAlgo n tg)).look a cf i)).2.2 =
          ((r.state t).conf i).1.1
    | .moving y => y = ((r.state t).conf i).1.1

/-- The interface that the phase analysis (Lemmas 5.3.1-5.3.10) needs from a walker rule and a
finish rule on teams of `n` robots: Observation 4.1.19 and Propositions 4.1.20-4.1.22, and the
stability of the finish set used in the proof of Lemma 5.3.10. -/
structure RulesOk (W : WalkerRule) (Fs : FinishRule) (n : ℕ) : Prop where
  /-- the walkers are read on the footprints (definition of `W(S)`, p. 29) -/
  walker_foot : ∀ S : Finset P, S.card = n → IsValid S → IsWaiting S →
    W S = S.filter fun x => foot S x ∈ W (footSet S)
  /-- a set with a single analogy class has no walkers -/
  walker_none : ∀ S : Finset P, S.card = n → IsValid S → IsWaiting S → numClasses S = 1 →
    W S = ∅
  /-- Observation 4.1.19, for sets on `SEC`: otherwise the walkers form a movable analogy
  class -/
  walker_movable : ∀ S : Finset P, S.card = n → IsValid S → IsWaiting S →
    (∀ x ∈ S, OnSEC S x) → 1 < numClasses S → IsMovable S (W S)
  /-- Proposition 4.1.20: the finish lines correspond to the internal points in order, within
  their occupied sectors, and meet `SEC` at the points `Fs S x` -/
  finish_corr : ∀ S : Finset P, S.card = n → IsValid S → IsReady S →
    IsFinishCorr S (Fs S) ((intPts S).image (Fs S)) ∧ ∀ x ∈ intPts S, OnSEC S (Fs S x)
  /-- Proposition 4.1.22: the relocation onto the finish lines is analogous -/
  finish_analogous : ∀ S : Finset P, S.card = n → IsValid S → IsReady S →
    ∀ x ∈ (intPts S).image (Fs S), ∀ y ∈ (intPts S).image (Fs S),
      mu (extPts S ∪ (intPts S).image (Fs S)) x = mu (extPts S ∪ (intPts S).image (Fs S)) y
  /-- Proposition 4.1.21, as used in Lemma 5.3.10: while some internal point is off its finish
  line, one such point can reach its finish line -/
  finish_reach : ∀ S : Finset P, S.card = n → IsValid S → IsReady S →
    (∃ x ∈ intPts S, ¬ OnFinishLine Fs S x) →
      ∃ x ∈ intPts S, ¬ OnFinishLine Fs S x ∧ ReachesFinish Fs S x
  /-- proof of Lemma 5.3.10: moving the internal points within their occupied sectors, keeping
  their order and the external points, does not change the finish set -/
  finish_stable : ∀ S S' : Finset P, S.card = n → S'.card = n → IsValid S → IsReady S →
    IsValid S' → IsReady S' → extPts S' = extPts S →
    (∃ g, IsOrderIso S S' g ∧ (∀ x ∈ extPts S, g x = x) ∧
      ∀ x ∈ intPts S, SameSector (center S) (extPts S) x (g x)) →
    (intPts S').image (Fs S') = (intPts S).image (Fs S)

/-- The cautious branch selected by Algorithm UCF, with its direction and moving points.
`none` means that the selected procedure is outside the radial Cautious Move protocol. -/
def cautiousJob (W : WalkerRule) (Fs : FinishRule) (S : Finset P) :
    Option (Bool × Finset P) :=
  let all := if ∃ x ∈ S, InInt3 S x then none else some (true, selectC S)
  let waiting := if intPts S ⊆ W S then some (false, W S) else all
  if IsRegular S then none
  else if IsPreRegular S then none
  else if IsCentral S then none
  else if IsHalfDisk S then none
  else if IsCoRadial S then none
  else if IsValid S ∧ IsReady S then
    if ∃ x ∈ S, InInt3 S x then none
    else if ∃ x ∈ intPts S, ¬ OnFinishLine Fs S x then none
    else waiting
  else if IsValid S ∧ IsWaiting S then waiting
  else all

/-- On a cautious branch the algorithm uses exactly the selected moving set and direction. -/
theorem genStep_eq_cautiousDest {W : WalkerRule} {Fs : FinishRule} {Cr : CritRule}
    {S M : Finset P} {dir : Bool} (h : cautiousJob W Fs S = some (dir, M)) (x : P) :
    genStep W Fs Cr S x = cautiousDest S M (Cr S) dir x := by
  have all (hj : (if ∃ z ∈ S, InInt3 S z then none else some (true, selectC S)) =
      some (dir, M)) : moveAllToSEC Cr S x = cautiousDest S M (Cr S) dir x := by
    by_cases hi : ∃ z ∈ S, InInt3 S z
    · simp only [ite_eq_left hi, reduceCtorEq] at hj
    rw [ite_eq_right hi] at hj
    obtain ⟨hd, hm⟩ := Prod.mk.inj (Option.some.inj hj)
    subst dir
    subst M
    simp only [moveAllToSEC, ite_eq_right hi]
  have waiting (hj : (if intPts S ⊆ W S then some (false, W S)
      else if ∃ z ∈ S, InInt3 S z then none else some (true, selectC S)) = some (dir, M)) :
      waitingDest W Cr S x = cautiousDest S M (Cr S) dir x := by
    by_cases hw : intPts S ⊆ W S
    · rw [ite_eq_left hw] at hj
      obtain ⟨hd, hm⟩ := Prod.mk.inj (Option.some.inj hj)
      subst dir
      subst M
      simp only [waitingDest, ite_eq_left hw, walkersToSEC3]
    rw [ite_eq_right hw] at hj
    rw [waitingDest, ite_eq_right hw]
    exact all hj
  simp only [cautiousJob] at h
  unfold genStep
  by_cases hreg : IsRegular S
  · simp only [ite_eq_left hreg, reduceCtorEq] at h
  rw [ite_eq_right hreg] at h ⊢
  by_cases hpre : IsPreRegular S
  · simp only [ite_eq_left hpre, reduceCtorEq] at h
  rw [ite_eq_right hpre] at h ⊢
  by_cases hcentral : IsCentral S
  · simp only [ite_eq_left hcentral, reduceCtorEq] at h
  rw [ite_eq_right hcentral] at h ⊢
  by_cases hhalf : IsHalfDisk S
  · simp only [ite_eq_left hhalf, reduceCtorEq] at h
  rw [ite_eq_right hhalf] at h ⊢
  by_cases hco : IsCoRadial S
  · simp only [ite_eq_left hco, reduceCtorEq] at h
  rw [ite_eq_right hco] at h ⊢
  by_cases hready : IsValid S ∧ IsReady S
  · rw [ite_eq_left hready] at h ⊢
    unfold readyDest
    by_cases hi : ∃ z ∈ S, InInt3 S z
    · simp only [ite_eq_left hi, reduceCtorEq] at h
    rw [ite_eq_right hi] at h ⊢
    by_cases hf : ∃ z ∈ intPts S, ¬ OnFinishLine Fs S z
    · simp only [ite_eq_left hf, reduceCtorEq] at h
    rw [ite_eq_right hf] at h ⊢
    exact waiting h
  rw [ite_eq_right hready] at h ⊢
  by_cases hw : IsValid S ∧ IsWaiting S
  · rw [ite_eq_left hw] at h ⊢
    exact waiting h
  rw [ite_eq_right hw] at h ⊢
  exact all h

/-- The cautious protocol either waits or selects a point of a nonempty finite set. -/
theorem cautiousDest_nonempty (S M C : Finset P) (dir : Bool) (x : P) :
    (cautiousDest S M C dir x).Nonempty := by
  unfold cautiousDest
  by_cases hx : x ∈ M
  · rw [ite_eq_left hx]
    by_cases hfar : if dir then ∀ y ∈ M, dist x (center S) ≤ dist y (center S)
        else ∀ y ∈ M, dist y (center S) ≤ dist x (center S)
    · rw [ite_eq_left hfar]
      dsimp only
      generalize (if dir then foot S x else antiFoot S x) = d
      split
      · rename_i hC
        obtain ⟨y, hy, hmin⟩ := Finset.exists_min_image _ (dist x) hC
        exact ⟨y, hy, hmin⟩
      · exact Set.singleton_nonempty _
    · rw [ite_eq_right hfar]
      exact Set.singleton_nonempty _
  · rw [ite_eq_right hx]
    exact Set.singleton_nonempty _

/-- The local rule's globalized output is a cautious command when a cautious job is selected. -/
theorem genDest_eq_cautiousDest {W : WalkerRule} {Fs : FinishRule} {Cr : CritRule}
    {S M : Finset P} {dir : Bool} (h : cautiousJob W Fs S = some (dir, M)) (x : P) :
    genDest W Fs Cr S x = cautiousDest S M (Cr S) dir x := by
  rw [genDest, genStep_eq_cautiousDest h, orStay,
    ite_eq_left (cautiousDest_nonempty S M (Cr S) dir x)]

/-- A prefix `[start, t]` of one cautious move. The jobs agree on the robot identities
and direction, the enclosing disk and both endpoints of each mover's radial interval
are fixed, and the other robots stay still. The first state outside this prefix can
switch procedure, for instance because the robots have formed a Pre-regular set. -/
def CautiousPrefix {n : ℕ} {tg : View .none → P} (W : WalkerRule) (Fs : FinishRule)
    (r : PlaneEventRun axes_async (localAlgo n tg)) (start t : ℕ)
    (dir : Bool) (movers : Finset (Fin n)) : Prop :=
  start ≤ t ∧
    ∀ s, start ≤ s → s ≤ t →
      let S := cfgAt r s
      let I := cfgAt r start
      cautiousJob W Fs S = some (dir, movers.image (r.posAt s)) ∧
        center S = center I ∧ radius S = radius I ∧
        (∀ i ∈ movers, foot S (r.posAt s i) = foot I (r.posAt start i) ∧
          antiFoot S (r.posAt s i) = antiFoot I (r.posAt start i)) ∧
        (∀ i ∉ movers, r.posAt s i = r.posAt start i)

/-- The obligations on the local critical-point rule (§5.1–5.2). The phase analysis proves
the frozen start and the disk, ray and mover invariants in `CautiousPrefix`. -/
structure CritOk (W : WalkerRule) (Fs : FinishRule) (Cr : CritRule) (n : ℕ) : Prop where
  /-- A robot leaving the opposite boundary stops in the open annulus, using the
  auxiliary critical point required in Lemmas 5.3.3, 5.3.8 and 5.3.9. -/
  annulus_stop : ∀ {S M : Finset P} {dir : Bool}, S.card = n →
    cautiousJob W Fs S = some (dir, M) → ∀ x ∈ M,
      (if dir then OnSEC3 S x else OnSEC S x) →
      ∀ y ∈ cautiousDest S M (Cr S) dir x, y ≠ x →
        radius S / 3 < dist y (center S) ∧ dist y (center S) < radius S
  /-- Lemma 5.1.1 uses a finite set of stops for each path across the whole cautious
  move. One envelope works for every prefix of the same move in the run. -/
  finite_stops : ∀ {tg : View .none → P}, GenSpec tg W Fs Cr →
    ∀ (r : PlaneEventRun axes_async (localAlgo n tg)) {start dir movers}, FrozenAt r start →
      ∃ stops : Fin n → Finset P, ∀ {t}, CautiousPrefix W Fs r start t dir movers →
        (∀ s ≤ t, Function.Injective (r.posAt s)) →
        ∀ i ∈ movers, ∀ y ∈ cautiousDest (cfgAt r t) (movers.image (r.posAt t))
          (Cr (cfgAt r t)) dir (r.posAt t i), y ≠ r.posAt t i → y ∈ stops i
  /-- §5.2 intercepts Pre-regular sets reached by a cautious move from a frozen
  configuration. The successor state is allowed to leave the cautious branch. -/
  intercept : ∀ {tg : View .none → P}, GenSpec tg W Fs Cr →
    ∀ (r : PlaneEventRun axes_async (localAlgo n tg)) {start t dir movers}, FrozenAt r start →
      CautiousPrefix W Fs r start t dir movers →
      (∀ s ≤ t + 1, Function.Injective (r.posAt s)) →
      IsPreRegular (cfgAt r (t + 1)) → FrozenAt r (t + 1)

/-- A distinct odd team cannot form a Pre-regular set (§5.2, p. 40). -/
theorem not_preRegular_cfgAt_of_odd {n : ℕ} (hn : Odd n) {tg : View .none → P}
    {r : PlaneEventRun axes_async (localAlgo n tg)} {t : ℕ}
    (hI : Function.Injective (r.posAt t)) : ¬ IsPreRegular (cfgAt r t) := by
  rintro ⟨_, o, ρ, φ, p, _, heven, _⟩
  have hc : (cfgAt r t).card = n := by
    simp [cfgAt, Finset.card_image_of_injective _ hI]
  rw [hc] at heven
  obtain ⟨a, ha⟩ := hn
  obtain ⟨b, hb⟩ := heven
  omega

/-- A rank for the remaining distance along a cautious path. A non-rigid move either
covers at least one unit or arrives at a commanded point from the finite stop set. -/
def cautiousRank (stops : Finset ℝ) (distance : ℝ) : ℕ :=
  ⌈distance⌉₊ + (stops.filter (· < distance)).card

theorem cautiousRank_mono (stops : Finset ℝ) : Monotone (cautiousRank stops) := by
  intro a b hab
  exact Nat.add_le_add (Nat.ceil_mono hab)
    (Finset.card_le_card fun d hd => Finset.mem_filter.mpr
      ⟨(Finset.mem_filter.mp hd).1, (Finset.mem_filter.mp hd).2.trans_le hab⟩)

theorem cautiousRank_lt (stops : Finset ℝ) {a b : ℝ} (hb : 0 ≤ b) (hba : b < a)
    (hmove : b + 1 ≤ a ∨ b ∈ stops) : cautiousRank stops b < cautiousRank stops a := by
  have hsub : stops.filter (· < b) ⊆ stops.filter (· < a) :=
    fun d hd => Finset.mem_filter.mpr
      ⟨(Finset.mem_filter.mp hd).1, (Finset.mem_filter.mp hd).2.trans hba⟩
  rcases hmove with hlen | hstop
  · have hceil : ⌈b⌉₊ + 1 ≤ ⌈a⌉₊ := by
      have h := Nat.ceil_mono hlen
      rwa [show (1 : ℝ) = (1 : ℕ) by norm_num, Nat.ceil_add_natCast hb] at h
    exact Nat.add_lt_add_of_lt_of_le (by omega) (Finset.card_le_card hsub)
  · have hmem : b ∈ stops.filter (· < a) := Finset.mem_filter.mpr ⟨hstop, hba⟩
    have hne : stops.filter (· < b) ≠ stops.filter (· < a) := by
      intro heq
      rw [← heq] at hmem
      exact lt_irrefl b (Finset.mem_filter.mp hmem).2
    have hcard := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩)
    exact Nat.add_lt_add_of_le_of_lt (Nat.ceil_mono hba.le) hcard

/-- The finite-stop part of Lemma 5.1.1. Distances to the endpoints are nonincreasing.
If a robot is still short of its endpoint, the event-level fairness argument must
supply a later strict decrease of some robot by a full unit or to a commanded stop. -/
theorem cautious_reaches_endpoints {n : ℕ} (stops : Fin n → Finset ℝ)
    (remaining : ℕ → Fin n → ℝ) (hnonneg : ∀ t i, 0 ≤ remaining t i)
    (hmono : ∀ i, Antitone (fun t => remaining t i))
    (hprogress : ∀ t, (∃ i, 0 < remaining t i) →
      ∃ u > t, ∃ i, remaining u i < remaining t i ∧
        (remaining u i + 1 ≤ remaining t i ∨ remaining u i ∈ stops i)) :
    ∃ t, ∀ i, remaining t i = 0 := by
  let rank (t : ℕ) := ∑ i, cautiousRank (stops i) (remaining t i)
  let h : ∃ k, ∃ t, rank t = k := ⟨rank 0, 0, rfl⟩
  obtain ⟨t, ht⟩ := Nat.find_spec h
  refine ⟨t, fun i => le_antisymm (le_of_not_gt ?_) (hnonneg t i)⟩
  intro hi
  obtain ⟨u, htu, j, hj, hmove⟩ := hprogress t ⟨i, hi⟩
  have hlt : rank u < rank t := Finset.sum_lt_sum
    (fun j _ => cautiousRank_mono (stops j) (hmono j htu.le))
    ⟨j, Finset.mem_univ j, cautiousRank_lt (stops j) (hnonneg u j) hj hmove⟩
  exact (Nat.not_lt_of_ge (Nat.find_min' h ⟨u, rfl⟩)) (ht ▸ hlt)

/-- The footprints of the next frozen configuration of the proof of Lemma 5.3.13: walkers to
`SEC/3`, then the internal points to their finish lines, then everything is read on `SEC`
(`S''` of Lemma 5.3.11). -/
def nextS (W : WalkerRule) (Fs : FinishRule) (S : Finset P) : Finset P :=
  let S' := (S \ W S) ∪ (W S).image (antiFoot S)
  extPts S' ∪ (intPts S').image (Fs S')

/-- One link of the sequence `S_i = F(R(t_i))` of the proof of Lemma 5.3.13. -/
def ValidChainLink (W : WalkerRule) (Fs : FinishRule) (n : ℕ) (S S'' : Finset P) : Prop :=
  S.card = n ∧ IsValid S ∧ (∀ x ∈ S, OnSEC S x) ∧ (W S).Nonempty ∧ S'' = nextS W Fs S

end

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

