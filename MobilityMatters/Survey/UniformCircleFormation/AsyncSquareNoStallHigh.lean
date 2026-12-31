module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncSquareClass5
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.LinearCombination

@[expose] public section

/-!
# Square formation in ASYNC: no fair run stays in Scissors, Flowing or One Discordant

This is about OUR OWN repaired program and invariant (`SquarePolicyTwo`, hub task #6923), not the
printed one of [Mamino2016Square]. The file proves `NoStallAt k` for `k = 5, 6, 7`, for the
intended vocabulary `squareVocab` only. No survey row is proved here.

| Source | Lean name | Status | Hypotheses |
| --- | --- | --- | --- |
| own rule and invariant #6923; the class is Scissors of Mamino2016Square §4, p. 4, and the progress claim is part of the proof of Theorem 8, p. 6 | `squareVocab_noStall_five` : `NoStallAt squareVocab 5` | PROVED | none beyond those in `NoStallAt` (`GoodRun`, `Fair`) |
| own rule and invariant #6923; the class is Flowing of Mamino2016Square §4, p. 4, and the progress claim is part of the proof of Theorem 8, p. 6 | `squareVocab_noStall_six` : `NoStallAt squareVocab 6` | PROVED | none beyond those in `NoStallAt` (`GoodRun`, `Fair`) |
| own rule and invariant #6923; the class is One Discordant of Mamino2016Square §4, p. 4, and the progress claim is part of the proof of Theorem 8, p. 6 | `squareVocab_noStall_seven` : `NoStallAt squareVocab 7` | PROVED | none beyond those in `NoStallAt` (`GoodRun`, `Fair`) |

`GoodRun` says that every Look–Compute step uses a waypoint of the rule, that the positions stay
distinct, and that every booked endpoint is `Held`. No `WayAt`, `StepAt` or `KeepAt` is assumed.
`NoStallAt` for `k = 2, 3, 4`, `ExitOnce` and `FinishOne` are NOT proved here.

## Proof

* `StallTrace` is all that the later sections use of a run that stays in one class. The targets are
  fixed and every step moves a robot towards its target. A robot that can only have its own position
  booked stays. Every late cycle ends exactly at a waypoint: a stop short of the
  waypoint uses up at least distance `1` of a finite supply (`trace_late`, `trace_of_run`).
* `StallTrace.to_target`: a robot cannot be sent to its target for ever without arriving.
  `StallTrace.to_change`: a robot cannot be the only one that moves, with the first class change as
  its waypoint. `settle`: a property of robots that is never lost is constant from some time on.
* Coordinates (`StallSc`): those of `FiveSc`, with offsets `d 0, …, d 3` of any sign.
  `StallSc.step`: the itineraries of classes 6 and 7 keep strictly convex position and only shrink
  the offset of the mover.
* Class 7 (`no_trace_seven`): the signs are strict, so the discordant robot does not depend on the
  labelling. It moves alone.
* Class 6 (`StallSix.elim`): take a time after which no robot arrives.
  * Two opposite robots finished: the nearer one of the others stays nearer and moves alone. A tie
    would make the configuration Orthogonal.
  * Otherwise robots `0` and `1` stay, and if only one of `2`, `3` moves, it moves alone. In class 6
    neither of them ever meets an obstacle (`six_free`).
  * If both move and their offsets are ever below `S = d 0 + d 1` in sum, they are sent to their
    targets. If not, each one ends a cycle with offset at most `S / 2`, so the sum is at most `S`.
* Class 5 (`StallFive.elim`): take a time after which no robot arrives and no external robot becomes
  internal. Two adjacent robots at opposite ends of a divergent pair are not both external.
  * At most one external robot, or both internal robots finished: some robot is always sent to its
    target.
  * Two adjacent internal robots, one finished: the other moves alone. Both unfinished: each cycle
    halves the turn that vanishes at the first obstacle (`StallFive.adj_half`), so both turns tend
    to zero. That contradicts strict convexity at the start (`StallFive.adj_both`).
  * Two opposite internal robots: each one enters the thin hexagon of the external robots and waits
    there. Both inside is class 2. If one is finished, the other then moves alone.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.SquarePolicyTwo

open MobilityMatters.Plane
open MobilityMatters.Survey.UniformCircleFormation.SquareGeometry
open MobilityMatters.Survey.UniformCircleFormation.SquareMotion
open MobilityMatters.Survey.UniformCircleFormation.SquareClasses
open MobilityMatters.Survey.UniformCircleFormation.SquarePlans
open MobilityMatters.Survey.UniformCircleFormation.SquareThinExit (sd_perm)

/-! ## Runs seen from a late time -/

/-- What a fair run that stays in one class looks like from some time on. `z t` is the
configuration, `I t j` says that robot `j` has nothing booked, `Z` holds the targets. -/
structure StallTrace (z : ℕ → Config 4) (I : ℕ → Fin 4 → Prop) (Z : Config 4) : Prop where
  /-- A robot with only empty reservations does not move. -/
  stay : ∀ t j, (∀ p, Held squareVocab (z t) j p → p = z t j) → z (t + 1) j = z t j
  /-- Every robot has nothing booked again and again. -/
  idle : ∀ j N, ∃ M ≥ N, I M j
  /-- The next cycle of a robot starts where the robot is, and ends at a waypoint. -/
  cyc : ∀ j N, I N j → ∃ s ≥ N, ∃ t > s, z s j = z N j ∧ Way squareVocab (z s) j (z t j) ∧ I t j
  /-- Robots only move towards their targets. -/
  seg : ∀ t j, z (t + 1) j ∈ segment ℝ (z t j) (Z j)

private theorem seg_trans {a b p q : P} (hp : p ∈ segment ℝ a b) (hq : q ∈ segment ℝ p b) :
    q ∈ segment ℝ a b :=
  (convex_segment a b).segment_subset hp (right_mem_segment ℝ a b) hq

section Run

variable {act : Finset P → P}

private theorem idle_step {s s' : MotionState} {c : Option (Fin 4)} (h : MotionStep act s c s')
    {j : Fin 4} (hj : s.pending j = none) : s'.pos j = s.pos j ∧ c ≠ some j ∧
      (s'.pending j = none ∨
        ∃ F τ, s'.pending j = some (stopPoint (s.pos j) (worldTarget act F s.pos j) τ 1)) := by
  cases h with
  | idle => exact ⟨rfl, by simp, Or.inl hj⟩
  | book i F τ hi =>
    refine ⟨rfl, by simp, ?_⟩
    by_cases hij : j = i
    · subst hij; exact Or.inr ⟨F, τ, by simp⟩
    · left; simpa [hij] using hj
  | progress i p q hp hq =>
    have hij : j ≠ i := by rintro rfl; rw [hj] at hp; cases hp
    exact ⟨by simp [hij], by simp, Or.inl hj⟩
  | arrive i p hp =>
    have hij : j ≠ i := by rintro rfl; rw [hj] at hp; cases hp
    exact ⟨by simp [hij], by simpa using hij.symm, Or.inl (by simpa [hij] using hj)⟩

private theorem busy_step {s s' : MotionState} {c : Option (Fin 4)} (h : MotionStep act s c s')
    {j : Fin 4} {p : P} (hj : s.pending j = some p) :
    (c ≠ some j ∧ s'.pending j = some p) ∨ (s'.pos j = p ∧ s'.pending j = none) := by
  cases h with
  | idle => exact Or.inl ⟨by simp, hj⟩
  | book i F τ hi =>
    have hij : j ≠ i := by rintro rfl; rw [hj] at hi; cases hi
    exact Or.inl ⟨by simp, by simpa [hij] using hj⟩
  | progress i p' q hp hq => exact Or.inl ⟨by simp, hj⟩
  | arrive i p' hp =>
    by_cases hij : j = i
    · subst hij
      rw [hj, Option.some.injEq] at hp
      subst hp
      exact Or.inr ⟨by simp, by simp⟩
    · exact Or.inl ⟨by simpa using fun h => hij h.symm, by simpa [hij] using hj⟩

/-- A robot whose booked endpoint, if any, is its position does not move. -/
private theorem null_step {s s' : MotionState} {c : Option (Fin 4)} (h : MotionStep act s c s')
    {j : Fin 4} (hp : ∀ p, s.pending j = some p → p = s.pos j) : s'.pos j = s.pos j := by
  cases h with
  | idle => rfl
  | book i F τ hi => rfl
  | progress i p q h1 hq =>
    by_cases hij : j = i
    · subst hij
      rw [hp p h1, segment_same, Set.mem_singleton_iff] at hq
      simp [hq]
    · simp [hij]
  | arrive i p h1 =>
    by_cases hij : j = i
    · subst hij
      simp [hp p h1]
    · simp [hij]

private theorem busy_run (r : MotionRun act) {j : Fin 4} {p : P} : ∀ n M : ℕ,
    (r.state M).pending j = some p → r.completed (M + n) = some j →
      ∃ t > M, r.pos t j = p ∧ (r.state t).pending j = none := by
  intro n
  induction n with
  | zero =>
    intro M hp hc
    rcases busy_step (r.step M) hp with ⟨h, -⟩ | h
    · exact absurd hc h
    · exact ⟨M + 1, Nat.lt_succ_self M, h⟩
  | succ n ih =>
    intro M hp hc
    rcases busy_step (r.step M) hp with ⟨-, h⟩ | h
    · obtain ⟨t, ht, h'⟩ := ih (M + 1) h (by rw [← hc]; congr 1; omega)
      exact ⟨t, by omega, h'⟩
    · exact ⟨M + 1, Nat.lt_succ_self M, h⟩

private theorem idle_run (r : MotionRun act) {j : Fin 4} : ∀ n N : ℕ,
    (r.state N).pending j = none → r.completed (N + n) = some j →
      ∃ s ≥ N, ∃ t > s, ∃ F τ, r.pos s j = r.pos N j ∧
        r.pos t j = stopPoint (r.pos s j) (worldTarget act F (r.pos s) j) τ 1 ∧
          (r.state t).pending j = none := by
  intro n
  induction n with
  | zero => intro N hp hc; exact absurd hc (idle_step (r.step N) hp).2.1
  | succ n ih =>
    intro N hp hc
    obtain ⟨h1, -, h2 | ⟨F, τ, h2⟩⟩ := idle_step (r.step N) hp
    · obtain ⟨s, hs, t, ht, F, τ, h3, h4⟩ := ih (N + 1) h2 (by rw [← hc]; congr 1; omega)
      exact ⟨s, by omega, t, ht, F, τ, h3.trans h1, h4⟩
    · obtain ⟨t, ht, h3, h4⟩ := busy_run r n (N + 1) h2 (by rw [← hc]; congr 1; omega)
      exact ⟨N, le_rfl, t, by omega, F, τ, rfl, h3, h4⟩

/-- A run whose robots only move towards fixed targets gives a trace from some time on. -/
private theorem trace_late {r : MotionRun act} (hg : GoodRun squareVocab act r) (hf : r.Fair)
    {T : ℕ} {Z : Config 4}
    (hs : ∀ t ≥ T, ∀ j, r.pos (t + 1) j ∈ segment ℝ (r.pos t j) (Z j)) :
    ∃ U ≥ T, StallTrace (fun t => r.pos (U + t)) (fun t j => (r.state (U + t)).pending j = none)
      Z := by
  have hseg : ∀ s ≥ T, ∀ t ≥ s, ∀ j, r.pos t j ∈ segment ℝ (r.pos s j) (Z j) := by
    intro s hs' t ht j
    induction t, ht using Nat.le_induction with
    | base => exact left_mem_segment ℝ _ _
    | succ t ht ih => exact seg_trans ih (hs t (hs'.trans ht) j)
  have hd : ∀ s ≥ T, ∀ t ≥ s, ∀ j, dist (r.pos s j) (r.pos t j) + dist (r.pos t j) (Z j) =
      dist (r.pos s j) (Z j) := fun s h1 t h2 j => dist_add_dist_of_mem_segment (hseg s h1 t h2 j)
  have hU : ∀ j, ∃ U ≥ T, ∀ s ≥ U, ∀ t ≥ s, dist (r.pos s j) (r.pos t j) < 1 := by
    intro j
    let S : Set ℝ := {y | ∃ t ≥ T, y = dist (r.pos t j) (Z j)}
    have hne : S.Nonempty := ⟨_, T, le_rfl, rfl⟩
    have hb : BddBelow S := ⟨0, by rintro _ ⟨t, -, rfl⟩; exact dist_nonneg⟩
    obtain ⟨_, ⟨U, hUT, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt hne (lt_add_one (sInf S))
    refine ⟨U, hUT, fun s h1 t h2 => ?_⟩
    have a1 := csInf_le hb ⟨t, by omega, rfl⟩
    have a2 := hd U hUT s h1 j
    have a3 := hd s (by omega) t h2 j
    have a4 : 0 ≤ dist (r.pos U j) (r.pos s j) := dist_nonneg
    linarith
  choose V hVT hV using hU
  let U := Finset.univ.sup V
  have hUV : ∀ j, V j ≤ U := fun j => Finset.le_sup (Finset.mem_univ j)
  have hUT : T ≤ U := (hVT 0).trans (hUV 0)
  refine ⟨U, hUT, ?_, ?_, ?_, fun t j => hs (U + t) (by omega) j⟩
  · intro t j hp
    exact null_step (r.step (U + t)) fun p h => hp p (hg.2.2 (U + t) j p h)
  · intro j N
    obtain ⟨t, ht, hc⟩ := hf j (U + N)
    refine ⟨t + 1 - U, by omega, ?_⟩
    have he : U + (t + 1 - U) = t + 1 := by omega
    change (r.state (U + (t + 1 - U))).pending j = none
    rw [he]
    rcases hh : (r.state t).pending j with _ | p
    · exact absurd hc (idle_step (r.step t) hh).2.1
    · rcases busy_step (r.step t) hh with ⟨h, -⟩ | h
      · exact absurd hc h
      · exact h.2
  · intro j N hN
    obtain ⟨t0, ht0, hc⟩ := hf j (U + N)
    obtain ⟨s, h1, t, h2, F, τ, h3, h4, h5⟩ := idle_run r (t0 - (U + N)) (U + N) hN
      (by rw [← hc]; congr 1; omega)
    have hw : r.pos t j = worldTarget act F (r.pos s) j := by
      rcases stopPoint_reaches_or_far (r.pos s j) (worldTarget act F (r.pos s) j) τ 1 with h | h
      · rw [h4, h]
      · rw [← h4] at h
        exact absurd (hV j s (by have := hUV j; omega) t h2.le) (not_lt.2 h)
    have e1 : U + (s - U) = s := by omega
    have e2 : U + (t - U) = t := by omega
    refine ⟨s - U, by omega, t - U, by omega, ?_, ?_, ?_⟩
    · rw [e1]; exact h3
    · rw [e1, e2, hw]
      exact hg.1 _ F j (hg.2.1 s)
    · rw [e2]; exact h5

end Run

private theorem way_comp {x : Config 4} (τ : Fin 4 ≃ Fin 4) {j : Fin 4} {w : P}
    (h : Way squareVocab x (τ j) w) : Way squareVocab (x ∘ τ) j w := by
  have h' : Way squareVocab ((x ∘ τ) ∘ τ.symm) (τ j) w := by
    have : (x ∘ τ) ∘ τ.symm = x := by funext k; simp
    rw [this]; exact h
  simpa using way_perm squareVocab_ok (x ∘ τ) τ.symm (τ j) w h'

section Trace

variable {z : ℕ → Config 4} {I : ℕ → Fin 4 → Prop} {Z : Config 4}

private theorem StallTrace.relabel (h : StallTrace z I Z) (τ : Fin 4 ≃ Fin 4) :
    StallTrace (fun t => z t ∘ τ) (fun t j => I t (τ j)) (Z ∘ τ) where
  stay := fun t j hp => h.stay t (τ j) fun p hh => hp p (held_perm' _ τ j p hh)
  idle := fun j N => h.idle (τ j) N
  cyc := fun j N hN => by
    obtain ⟨s, h1, t, h2, h3, h4, h5⟩ := h.cyc (τ j) N hN
    exact ⟨s, h1, t, h2, h3, way_comp τ h4, h5⟩
  seg := fun t j => h.seg t (τ j)

private theorem StallTrace.shift (h : StallTrace z I Z) (U : ℕ) :
    StallTrace (fun t => z (U + t)) (fun t j => I (U + t) j) Z where
  stay := fun t j => h.stay (U + t) j
  idle := fun j N => by
    obtain ⟨M, h1, h2⟩ := h.idle j (U + N)
    exact ⟨M - U, by omega, by rwa [show U + (M - U) = M by omega]⟩
  cyc := fun j N hN => by
    obtain ⟨s, h1, t, h2, h3, h4, h5⟩ := h.cyc j (U + N) hN
    refine ⟨s - U, by omega, t - U, by omega, ?_⟩
    rw [show U + (s - U) = s by omega, show U + (t - U) = t by omega]
    exact ⟨h3, h4, h5⟩
  seg := fun t j => h.seg (U + t) j

/-- Persistent properties of the robots are constant from some time on. -/
private theorem settle (Q : ℕ → Fin 4 → Prop) (hQ : ∀ t j, Q t j → Q (t + 1) j) :
    ∃ U, ∀ t ≥ U, ∀ j, Q t j → ∀ s ≥ U, Q s j := by
  classical
  have up : ∀ j t, Q t j → ∀ s ≥ t, Q s j := by
    intro j t ht s hs
    induction s, hs using Nat.le_induction with
    | base => exact ht
    | succ s _ ih => exact hQ s j ih
  choose V hV using fun j => (show ∃ V, (∃ t, Q t j) → Q V j by
    by_cases h : ∃ t, Q t j
    · exact ⟨h.choose, fun _ => h.choose_spec⟩
    · exact ⟨0, fun h' => absurd h' h⟩)
  exact ⟨Finset.univ.sup V, fun t _ j hq s hs =>
    up j _ (hV j ⟨t, hq⟩) s ((Finset.le_sup (Finset.mem_univ j)).trans hs)⟩

private theorem StallTrace.still (h : StallTrace z I Z) {t : ℕ} {j : Fin 4} (hj : z t j = Z j) :
    z (t + 1) j = z t j := by
  have := h.seg t j
  rwa [hj, segment_same, Set.mem_singleton_iff, ← hj] at this

private theorem const_from {j : Fin 4} {N : ℕ} (h : ∀ t ≥ N, z (t + 1) j = z t j) :
    ∀ s ≥ N, z s j = z N j := by
  intro s hs
  induction s, hs using Nat.le_induction with
  | base => rfl
  | succ s hs ih => rw [h s hs, ih]

/-- A robot that is sent to its target arrives there. -/
private theorem StallTrace.to_target (h : StallTrace z I Z) {j : Fin 4} {N : ℕ}
    (hn : ∀ t ≥ N, z t j ≠ Z j) (hw : ∀ s ≥ N, ∀ w, Way squareVocab (z s) j w → w = Z j) :
    False := by
  obtain ⟨M, h1, h2⟩ := h.idle j N
  obtain ⟨s, h3, t, h4, -, h5, -⟩ := h.cyc j M h2
  exact hn t (by omega) (hw s (by omega) _ h5)

/-- A robot that moves alone up to the first class change leaves the class or arrives. -/
private theorem StallTrace.to_change (h : StallTrace z I Z) {j : Fin 4} {N k : ℕ} (hN : I N j)
    (hk : ∀ t, classOf (z t) = k) (hn : ∀ t ≥ N, z t j ≠ Z j)
    (ho : ∀ i, i ≠ j → ∀ t ≥ N, z (t + 1) i = z t i)
    (hw : ∀ s ≥ N, z s j = z N j → ∀ w, Way squareVocab (z s) j w →
      FirstChange squareVocab (z s) j (Z j) w) : False := by
  obtain ⟨s, h1, t, h2, h3, h4, -⟩ := h.cyc j N hN
  obtain ⟨-, -, h5 | h5⟩ := hw s h1 h3 _ h4
  · exact hn t (by omega) h5
  · refine h5 ?_
    have : Function.update (z s) j (z t j) = z t := by
      funext i
      by_cases hi : i = j
      · subst hi; simp
      · rw [Function.update_of_ne hi, const_from (ho i hi) s h1, const_from (ho i hi) t (by omega)]
    rw [this]
    exact (hk t).trans (hk s).symm

/-- As `to_change`, from any time on. -/
private theorem StallTrace.to_change' (h : StallTrace z I Z) {j : Fin 4} {k : ℕ}
    (hk : ∀ t, classOf (z t) = k) (hn : ∀ t, z t j ≠ Z j)
    (ho : ∀ i, i ≠ j → ∀ t, z (t + 1) i = z t i)
    (hw : ∀ s w, Way squareVocab (z s) j w → FirstChange squareVocab (z s) j (Z j) w) : False := by
  obtain ⟨M, -, h2⟩ := h.idle j 0
  exact h.to_change h2 hk (fun t _ => hn t) (fun i hi t _ => ho i hi t) fun s _ _ => hw s

end Trace

/-- A fair run that stays in class `k` gives a trace, once a property `Q` of the relabelled
configuration is preserved by all moves that keep the class. -/
private theorem trace_of_run {act : Finset P → P} {r : MotionRun act}
    (hg : GoodRun squareVocab act r) (hf : r.Fair) {T k : ℕ}
    (hk : ∀ t ≥ T, squareVocab.cls (r.pos t) = k) (σ : Fin 4 ≃ Fin 4) (Z : Config 4)
    (Q : Config 4 → Prop) (h0 : Q (r.pos T ∘ σ))
    (hQ : ∀ (z : Config 4) (j : Fin 4) (p q : P), Q z → classOf z = k → Held squareVocab z j p →
      q ∈ segment ℝ (z j) p → classOf (Function.update z j q) = k →
        Q (Function.update z j q) ∧ q ∈ segment ℝ (z j) (Z j)) :
    ∃ (z : ℕ → Config 4) (I : ℕ → Fin 4 → Prop), StallTrace z I Z ∧
      ∀ t, Q (z t) ∧ classOf (z t) = k := by
  have hk' : ∀ t ≥ T, classOf (r.pos t ∘ σ) = k := fun t ht =>
    (squareVocab_ok.cls_perm _ σ).trans (hk t ht)
  have main : ∀ t ≥ T, Q (r.pos t ∘ σ) → Q (r.pos (t + 1) ∘ σ) ∧
      ∀ j, (r.pos (t + 1) ∘ σ) j ∈ segment ℝ ((r.pos t ∘ σ) j) (Z j) := by
    intro t ht hq
    rcases step_held (r.step t) (hg.2.2 t) with he | ⟨i, p, q, h1, h2, he⟩
    · change r.pos (t + 1) = r.pos t at he
      rw [he]
      exact ⟨hq, fun j => left_mem_segment ℝ _ _⟩
    · obtain ⟨i, rfl⟩ := σ.surjective i
      change r.pos (t + 1) = Function.update (r.pos t) (σ i) q at he
      have hc := hk' (t + 1) (by omega)
      rw [he, ← up_comp] at hc ⊢
      obtain ⟨h3, h4⟩ := hQ _ i p q hq (hk' t ht) (held_perm' _ σ i p h1) h2 hc
      refine ⟨h3, fun j => ?_⟩
      by_cases hj : j = i
      · subst hj; simpa using h4
      · rw [Function.update_of_ne hj]; exact left_mem_segment ℝ _ _
  have hall : ∀ t ≥ T, Q (r.pos t ∘ σ) := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact h0
    | succ t ht ih => exact (main t ht ih).1
  obtain ⟨U, hU, h⟩ := trace_late hg hf (Z := Z ∘ σ.symm) (T := T) (fun t ht j => by
    have := (main t ht (hall t ht)).2 (σ.symm j)
    simpa using this)
  have h' := h.relabel σ
  have hZ : (Z ∘ σ.symm) ∘ σ = Z := by funext j; simp
  rw [hZ] at h'
  exact ⟨_, _, h', fun t => ⟨hall _ (by omega), hk' _ (by omega)⟩⟩

/-! ## Signed coordinates along the guidelines -/

/-- The point of the guideline of robot `j` at signed offset `r` from its target. -/
noncomputable def stallPt (o u v : P) (j : Fin 4) (r : ℝ) : P :=
  ![fivePt o u v r (-1), fivePt o u v 1 (-r), fivePt o u v (-r) 1, fivePt o u v (-1) r] j

/-- A labelled configuration with signed offsets `d` from the targets. The Scissors class is the
case `0 ≤ d`. -/
def StallSc (z : Config 4) (o u v : P) (d : Fin 4 → ℝ) : Prop :=
  FiveSc z o u v (d 0) (d 1) (d 2) (d 3) ∧ FiveGood (d 0) (d 1) (d 2) (d 3) ∧
    d 0 + d 1 + d 2 + d 3 ≠ 0

private theorem fin4_cases (j : Fin 4) : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega

section Coord

variable {z : Config 4} {o u v : P} {d : Fin 4 → ℝ}

private theorem StallSc.pt (h : StallSc z o u v d) (j : Fin 4) : z j = stallPt o u v j (d j) := by
  obtain ⟨⟨-, h0, h1, h2, h3⟩, -⟩ := h
  rcases fin4_cases j with rfl | rfl | rfl | rfl
  · exact h0
  · exact h1
  · exact h2
  · exact h3

private theorem StallSc.label (h : StallSc z o u v d) : SquareLabelling z :=
  sc_label h.1 h.2.1 h.2.2

private theorem StallSc.target (h : StallSc z o u v d) (j : Fin 4) :
    vertexTarget z j = stallPt o u v j 0 := by
  obtain ⟨-, t0, t1, t2, t3⟩ := sc_targets h.1 h.2.1 h.2.2
  rcases fin4_cases j with rfl | rfl | rfl | rfl
  · exact t0
  · rw [t1]; simp [stallPt]
  · rw [t2]; simp [stallPt]
  · exact t3

private theorem StallSc.at_iff (h : StallSc z o u v d) (j : Fin 4) : AtTarget z j ↔ d j = 0 := by
  obtain ⟨t0, t1, t2, t3⟩ := sc_at h.1 h.2.1 h.2.2
  rcases fin4_cases j with rfl | rfl | rfl | rfl <;> assumption

private theorem StallSc.ne_target (h : StallSc z o u v d) (j : Fin 4) :
    z j ≠ stallPt o u v j 0 ↔ d j ≠ 0 := by
  rw [← h.target j, ne_comm, ne_eq, ne_eq]
  exact not_congr (h.at_iff j)

private theorem stallPt_dist (hx : FiveAx u v) (o : P) (j : Fin 4) (r s : ℝ) :
    dist (stallPt o u v j r) (stallPt o u v j s) = |r - s| * ‖u‖ := by
  rcases fin4_cases j with rfl | rfl | rfl | rfl
  · exact dist_x o u v r s (-1)
  · change dist (fivePt o u v 1 (-r)) (fivePt o u v 1 (-s)) = _
    rw [dist_y hx, ← abs_neg]; congr 2; ring
  · change dist (fivePt o u v (-r) 1) (fivePt o u v (-s) 1) = _
    rw [dist_x, ← abs_neg]; congr 2; ring
  · exact dist_y hx o (-1) r s

private theorem stallPt_line (o u v : P) (j : Fin 4) (r t : ℝ) :
    stallPt o u v j r + t • (stallPt o u v j 0 - stallPt o u v j r) =
      stallPt o u v j ((1 - t) * r) := by
  rcases fin4_cases j with rfl | rfl | rfl | rfl <;> simp [stallPt, fivePt] <;> module

private theorem seg_target {j : Fin 4} {r : ℝ} {q : P} :
    q ∈ segment ℝ (stallPt o u v j r) (stallPt o u v j 0) ↔
      ∃ m, 0 ≤ m ∧ m ≤ 1 ∧ q = stallPt o u v j (m * r) := by
  rw [segment_eq_image']
  constructor
  · rintro ⟨t, ⟨h0, h1⟩, rfl⟩
    exact ⟨1 - t, by linarith, by linarith, stallPt_line o u v j r t⟩
  · rintro ⟨m, h0, h1, rfl⟩
    refine ⟨1 - m, ⟨by linarith, by linarith⟩, ?_⟩
    simp only
    rw [stallPt_line, sub_sub_cancel]

/-- The excess is the size of the offset. -/
private theorem StallSc.excess (h : StallSc z o u v d) (j : Fin 4) : excess z j = |d j| := by
  obtain ⟨tc, -⟩ := sc_targets h.1 h.2.1 h.2.2
  have hx := h.1.ax
  have hu : ‖u‖ ≠ 0 := norm_ne_zero_iff.2 hx.1
  have ho : o = fivePt o u v 0 0 := by unfold fivePt; module
  have d0 : dist (stallPt o u v j 0) o = ‖u‖ := by
    rcases fin4_cases j with rfl | rfl | rfl | rfl
    · have := dist_y hx o 0 (-1) 0; rw [← ho] at this; simpa [stallPt] using this
    · have := dist_x o u v 1 0 0; rw [← ho] at this; simpa [stallPt] using this
    · have := dist_y hx o 0 1 0; rw [← ho] at this; simpa [stallPt] using this
    · have := dist_x o u v (-1) 0 0; rw [← ho] at this; simpa [stallPt] using this
  unfold SquarePolicyTwo.excess
  rw [tc, h.target j, h.pt j, d0, stallPt_dist hx, sub_zero, mul_div_assoc, div_self hu, mul_one]

/-! ### Turns while one robot moves -/

/-- Three robots of a configuration of class at least `4` are not on a line. -/
private theorem no_line {y : Config 4} (h : 4 ≤ classOf y) {i j k : Fin 4} (hij : i ≠ j)
    (hjk : j ≠ k) (hik : i ≠ k) : orient (y i) (y j) (y k) ≠ 0 := by
  obtain ⟨e, he⟩ : ∃ e : Fin 4 ≃ Fin 4, SquareLabelling (y ∘ e) := by
    unfold classOf at h
    split_ifs at h with h1 h2 h3 h4 h5 h6 h7
    all_goals first
      | omega
      | (obtain ⟨e, he⟩ := h4; exact ⟨e, he.1⟩)
      | (obtain ⟨e, he⟩ := h5; exact ⟨e, he.1⟩)
      | (obtain ⟨e, he⟩ := h6; exact ⟨e, he.1⟩)
      | (obtain ⟨e, he⟩ := h7; exact ⟨e, he.1⟩)
  have ht : ∀ m, orient (y (e m)) (y (e (m + 1))) (y (e (m + 2))) ≠ 0 := fun m => by
    rcases he.1 with h' | h'
    · exact (h' m).ne'
    · exact (h' m).ne
  have key : ∀ i j k : Fin 4, i ≠ j → j ≠ k → i ≠ k → ∃ m : Fin 4,
      (i = m ∧ j = m + 1 ∧ k = m + 2) ∨ (j = m ∧ k = m + 1 ∧ i = m + 2) ∨
      (k = m ∧ i = m + 1 ∧ j = m + 2) ∨ (k = m ∧ j = m + 1 ∧ i = m + 2) ∨
      (j = m ∧ i = m + 1 ∧ k = m + 2) ∨ (i = m ∧ k = m + 1 ∧ j = m + 2) := by decide
  obtain ⟨i, rfl⟩ := e.surjective i
  obtain ⟨j, rfl⟩ := e.surjective j
  obtain ⟨k, rfl⟩ := e.surjective k
  obtain ⟨m, hm⟩ := key i j k (fun h => hij (h ▸ rfl)) (fun h => hjk (h ▸ rfl))
    (fun h => hik (h ▸ rfl))
  have hm' := ht m
  rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact hm'
  · rwa [orient_cyc]
  · rwa [orient_cyc, orient_cyc]
  · rw [orient_rev]; exact neg_ne_zero.2 hm'
  · rw [orient_swap]; exact neg_ne_zero.2 hm'
  · rw [orient_swap23]; exact neg_ne_zero.2 hm'

/-- An affine function without a zero keeps its sign. -/
private theorem affine_pos {α β m : ℝ} (hm : m ≤ 1) (h1 : 0 < α + β)
    (h : ∀ t, m ≤ t → t ≤ 1 → α + β * t ≠ 0) : 0 < α + β * m := by
  by_contra hh
  have hc : ContinuousOn (fun t : ℝ => α + β * t) (Set.Icc m 1) := by fun_prop
  obtain ⟨t, ⟨h2, h3⟩, h4⟩ := intermediate_value_Icc hm hc
    (show (0 : ℝ) ∈ Set.Icc (α + β * m) (α + β * 1) from ⟨not_lt.1 hh, by linarith⟩)
  exact h t h2 h3 h4

private theorem strict_perp_one {y : Config 4} (h : StrictCycle y) (hp : DiagPerp y) :
    FitsClass 1 y := by
  refine ⟨Equiv.refl _, hp, ?_⟩
  exact cv_cross_core (y 0) (y 1) (y 2) (y 3) (orient (y 0) (y 1) (y 2))
    (orient (y 1) (y 2) (y 3)) (orient (y 2) (y 3) (y 0)) (orient (y 3) (y 0) (y 1))
    (strictCycle_iff.1 h) (by simp only [cv_orient_eq]; ring) (by simp only [cv_orient_eq]; ring)
    (by simp only [cv_orient_eq]; ring)

/-- Robot `j` moves towards its target and meets no line through two other robots. -/
private theorem StallSc.move (h : StallSc z o u v d) (j : Fin 4) {m : ℝ} (hm : m ≤ 1)
    (hl : ∀ t, m ≤ t → t ≤ 1 → ∀ k l, k ≠ l → k ≠ j → l ≠ j →
      orient (stallPt o u v j (t * d j)) (z k) (z l) ≠ 0)
    (hc : 4 ≤ classOf (Function.update z j (stallPt o u v j (m * d j)))) :
    StallSc (Function.update z j (stallPt o u v j (m * d j))) o u v
      (Function.update d j (m * d j)) := by
  obtain ⟨hz, hg, hs⟩ := h
  obtain ⟨κ, N, hN, hκ, -, ho, hd⟩ := ax_form hz.ax
  have hz' : FiveSc (Function.update z j (stallPt o u v j (m * d j))) o u v
      (Function.update d j (m * d j) 0) (Function.update d j (m * d j) 1)
      (Function.update d j (m * d j) 2) (Function.update d j (m * d j) 3) := by
    obtain ⟨hx, h0, h1, h2, h3⟩ := hz
    rcases fin4_cases j with rfl | rfl | rfl | rfl <;>
      exact ⟨hx, by simp [stallPt, h0], by simp [stallPt, h1], by simp [stallPt, h2],
        by simp [stallPt, h3]⟩
  have hg' : FiveGood (Function.update d j (m * d j) 0) (Function.update d j (m * d j) 1)
      (Function.update d j (m * d j) 2) (Function.update d j (m * d j) 3) := by
    obtain ⟨g0, g1, g2, g3⟩ := hg
    have aux : ∀ (k l : Fin 4) (α β : ℝ), k ≠ l → k ≠ j → l ≠ j → 0 < α + β →
        (∀ t, α + β * t = 0 → orient (stallPt o u v j (t * d j)) (z k) (z l) = 0) →
          0 < α + β * m := fun k l α β h1 h2 h3 h4 h5 =>
      affine_pos hm h4 fun t h6 h7 h8 => hl t h6 h7 k l h1 h2 h3 (h5 t h8)
    rcases fin4_cases j with rfl | rfl | rfl | rfl
    · have a1 := aux 3 1 (2 + d 3 - d 1) (-(d 0 * (d 3 + d 1))) (by decide) (by decide) (by decide)
        (by linarith) (fun t ht => by
          rw [hz.h3, hz.h1]; change orient (fivePt _ _ _ _ _) _ _ = 0
          rw [ho]; linear_combination (-κ) * ht)
      have a2 := aux 1 2 (2 + d 2 - d 1 * d 2) (-(d 0 * (1 + d 1))) (by decide) (by decide)
        (by decide) (by linarith) (fun t ht => by
          rw [hz.h1, hz.h2]; change orient (fivePt _ _ _ _ _) _ _ = 0
          rw [ho]; linear_combination κ * ht)
      have a3 := aux 2 3 (2 - d 2 - d 3 * d 2) (d 0 * (1 - d 3)) (by decide) (by decide)
        (by decide) (by linarith) (fun t ht => by
          rw [hz.h2, hz.h3]; change orient (fivePt _ _ _ _ _) _ _ = 0
          rw [ho]; linear_combination κ * ht)
      simp only [FiveGood, Function.update_self, ne_eq, Fin.reduceEq, not_false_eq_true,
        Function.update_of_ne]
      exact ⟨by linarith, by linarith, g2, by linarith⟩
    · have a1 := aux 3 0 (2 + d 3 - d 0 * d 3) (-(d 1 * (1 + d 0))) (by decide) (by decide)
        (by decide) (by linarith) (fun t ht => by
          rw [hz.h3, hz.h0]; change orient (fivePt _ _ _ _ _) _ _ = 0
          rw [ho]; linear_combination κ * ht)
      have a2 := aux 0 2 (2 - d 0 + d 2) (-(d 1 * (d 0 + d 2))) (by decide) (by decide)
        (by decide) (by linarith) (fun t ht => by
          rw [hz.h0, hz.h2]; change orient (fivePt _ _ _ _ _) _ _ = 0
          rw [ho]; linear_combination (-κ) * ht)
      have a3 := aux 2 3 (2 - d 3 - d 2 * d 3) (d 1 * (1 - d 2)) (by decide) (by decide)
        (by decide) (by linarith) (fun t ht => by
          rw [hz.h2, hz.h3]; change orient (fivePt _ _ _ _ _) _ _ = 0
          rw [ho]; linear_combination κ * ht)
      simp only [FiveGood, Function.update_self, ne_eq, Fin.reduceEq, not_false_eq_true,
        Function.update_of_ne]
      exact ⟨by linarith, by linarith, by linarith, g3⟩
    · have a1 := aux 0 1 (2 - d 0 - d 1 * d 0) (d 2 * (1 - d 1)) (by decide) (by decide)
        (by decide) (by linarith) (fun t ht => by
          rw [hz.h0, hz.h1]; change orient (fivePt _ _ _ _ _) _ _ = 0
          rw [ho]; linear_combination κ * ht)
      have a2 := aux 1 3 (2 + d 1 - d 3) (-(d 2 * (d 1 + d 3))) (by decide) (by decide)
        (by decide) (by linarith) (fun t ht => by
          rw [hz.h1, hz.h3]; change orient (fivePt _ _ _ _ _) _ _ = 0
          rw [ho]; linear_combination (-κ) * ht)
      have a3 := aux 3 0 (2 + d 0 - d 3 * d 0) (-(d 2 * (1 + d 3))) (by decide) (by decide)
        (by decide) (by linarith) (fun t ht => by
          rw [hz.h3, hz.h0]; change orient (fivePt _ _ _ _ _) _ _ = 0
          rw [ho]; linear_combination κ * ht)
      simp only [FiveGood, Function.update_self, ne_eq, Fin.reduceEq, not_false_eq_true,
        Function.update_of_ne]
      exact ⟨g0, by linarith, by linarith, by linarith⟩
    · have a1 := aux 0 1 (2 - d 1 - d 0 * d 1) (d 3 * (1 - d 0)) (by decide) (by decide)
        (by decide) (by linarith) (fun t ht => by
          rw [hz.h0, hz.h1]; change orient (fivePt _ _ _ _ _) _ _ = 0
          rw [ho]; linear_combination κ * ht)
      have a2 := aux 1 2 (2 + d 1 - d 2 * d 1) (-(d 3 * (1 + d 2))) (by decide) (by decide)
        (by decide) (by linarith) (fun t ht => by
          rw [hz.h1, hz.h2]; change orient (fivePt _ _ _ _ _) _ _ = 0
          rw [ho]; linear_combination κ * ht)
      have a3 := aux 2 0 (2 - d 2 + d 0) (-(d 3 * (d 0 + d 2))) (by decide) (by decide)
        (by decide) (by linarith) (fun t ht => by
          rw [hz.h2, hz.h0]; change orient (fivePt _ _ _ _ _) _ _ = 0
          rw [ho]; linear_combination (-κ) * ht)
      simp only [FiveGood, Function.update_self, ne_eq, Fin.reduceEq, not_false_eq_true,
        Function.update_of_ne]
      exact ⟨by linarith, g1, by linarith, by linarith⟩
  refine ⟨hz', hg', fun h0 => ?_⟩
  have h1 := class_le (strict_perp_one (sc_strict hz' hg') (by
    unfold DiagPerp
    rw [hz'.h0, hz'.h1, hz'.h2, hz'.h3, hd]
    linear_combination (2 * N) * h0))
  omega

/-- The three kinds of itinerary that keep strictly convex position. -/
private theorem StallSc.step (h : StallSc z o u v d) {j : Fin 4} {w q : P}
    (hz : 4 ≤ classOf z) (hw : w ∈ pathway z j) (hq : q ∈ segment ℝ (z j) w)
    (hc : 4 ≤ classOf (Function.update z j q))
    (hk : w = z j ∨ (∃ D, FirstChange squareVocab z j D w) ∨
      ∀ p, ¬ Obstacle squareVocab z j p) :
    q ∈ segment ℝ (z j) (stallPt o u v j 0) ∧
      ∃ m, 0 ≤ m ∧ m ≤ 1 ∧
        StallSc (Function.update z j q) o u v (Function.update d j (m * d j)) := by
  have hqp : q ∈ segment ℝ (z j) (stallPt o u v j 0) := by
    rw [← h.target j]
    exact (convex_segment _ _).segment_subset (left_mem_segment ℝ _ _) hw hq
  refine ⟨hqp, ?_⟩
  have hqp' := hqp
  rw [h.pt j, seg_target] at hqp'
  obtain ⟨m, h0, h1, rfl⟩ := hqp'
  refine ⟨m, h0, h1, h.move j h1 ?_ hc⟩
  intro t ht0 ht1 k l hkl hkj hlj
  -- the point is on the booked way
  have hon : stallPt o u v j (t * d j) ∈ segment ℝ (z j) (stallPt o u v j (m * d j)) := by
    rcases h1.eq_or_lt with rfl | hm1
    · rw [show t = 1 by linarith, one_mul]; exact right_mem_segment ℝ _ _
    · refine ⟨(t - m) / (1 - m), (1 - t) / (1 - m), div_nonneg (by linarith) (by linarith),
        div_nonneg (by linarith) (by linarith), ?_, ?_⟩
      · rw [← add_div]; exact div_eq_one_iff_eq (by linarith) |>.2 (by ring)
      · have e1 : (t - m) / (1 - m) + (1 - t) / (1 - m) = 1 := by
          rw [← add_div]; exact div_eq_one_iff_eq (by linarith) |>.2 (by ring)
        have e2 : t * d j = (t - m) / (1 - m) * d j + (1 - t) / (1 - m) * (m * d j) := by
          have : (1 - m) ≠ 0 := by linarith
          field_simp; ring
        rw [h.pt j, e2]
        generalize (t - m) / (1 - m) = x at *
        generalize (1 - t) / (1 - m) = y at *
        obtain rfl : x = 1 - y := by linarith
        rcases fin4_cases j with rfl | rfl | rfl | rfl <;> simp [stallPt, fivePt] <;> module
  have hon' : stallPt o u v j (t * d j) ∈ segment ℝ (z j) w :=
    (convex_segment _ _).segment_subset (left_mem_segment ℝ _ _) hq hon
  have hcl : 4 ≤ classOf (Function.update z j (stallPt o u v j (t * d j))) →
      orient (stallPt o u v j (t * d j)) (z k) (z l) ≠ 0 := fun h4 => by
    have := no_line h4 hkj.symm hkl hlj.symm
    rwa [Function.update_self, Function.update_of_ne hkj, Function.update_of_ne hlj] at this
  rcases hk with rfl | ⟨D, -, hD, -⟩ | hk
  · rw [segment_same, Set.mem_singleton_iff] at hon'
    refine hcl ?_
    rw [hon', Function.update_eq_self]; exact hz
  · by_cases he : stallPt o u v j (t * d j) = w
    · -- then the stop is `w` as well
      refine hcl ?_
      have : stallPt o u v j (m * d j) = w := by
        have d1 := dist_add_dist_of_mem_segment hon
        have d2 := dist_add_dist_of_mem_segment hq
        rw [he] at d1
        have : dist w (stallPt o u v j (m * d j)) = 0 := by
          have := dist_nonneg (x := w) (y := stallPt o u v j (m * d j))
          rw [dist_comm (stallPt o u v j (m * d j)) w] at d2
          linarith
        exact (dist_eq_zero.1 this).symm
      rw [he, ← this]; exact hc
    · exact hcl (hz.trans_eq (hD _ hon' he).symm)
  · intro h0
    have hp : stallPt o u v j (t * d j) ∈ pathway z j :=
      (convex_segment _ _).segment_subset (left_mem_segment ℝ _ _) hw hon'
    have hcol : Parallel (stallPt o u v j (t * d j) - z k) (z l - z k) := by
      change orient (z k) (stallPt o u v j (t * d j)) (z l) = 0
      rw [orient_swap, h0, neg_zero]
    refine hk (stallPt o u v j (t * d j)) ?_
    by_cases hs : stallPt o u v j (t * d j) ∈ segment ℝ (z k) (z l)
    · exact Or.inl ⟨hp, k, l, hkl, hkj, hlj, hs⟩
    · exact Or.inr ⟨hp, k, l, hkl, hkj, hlj, hcol, hs⟩

/-! ### Signs and classes -/

/-- The relabelling `i ↦ i + 1`. -/
def stallQ : Fin 4 ≃ Fin 4 := Equiv.addRight 1

private theorem q_vals : stallQ 0 = 1 ∧ stallQ 1 = 2 ∧ stallQ 2 = 3 ∧ stallQ 3 = 0 := by decide

private theorem StallSc.rot (h : StallSc z o u v d) :
    StallSc (z ∘ stallQ) o v (-u) ![-d 1, -d 2, -d 3, -d 0] := by
  obtain ⟨⟨hx, h0, h1, h2, h3⟩, ⟨g0, g1, g2, g3⟩, hs⟩ := h
  obtain ⟨s0, s1, s2, s3⟩ := q_vals
  have hx' : FiveAx v (-u) := by
    obtain ⟨hu, rfl | rfl⟩ := hx
    · exact ⟨qt_ne hu, Or.inl (qt_qt u).symm⟩
    · refine ⟨neg_ne_zero.2 (qt_ne hu), Or.inr ?_⟩
      have : quarterTurn (-quarterTurn u) = u := by
        have := qt_smul (-1) (quarterTurn u)
        rw [neg_one_smul, neg_one_smul, qt_qt, neg_neg] at this
        exact this
      rw [this]
  refine ⟨⟨hx', ?_, ?_, ?_, ?_⟩, ?_, fun h0 => hs ?_⟩
  · simp only [Function.comp, s0, h1, fivePt, Matrix.cons_val]; module
  · simp only [Function.comp, s1, h2, fivePt, Matrix.cons_val]; module
  · simp only [Function.comp, s2, h3, fivePt, Matrix.cons_val]; module
  · simp only [Function.comp, s3, h0, fivePt, Matrix.cons_val]; module
  · simp only [FiveGood, Matrix.cons_val]
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · simp only [Matrix.cons_val] at h0; linarith

private theorem StallSc.half (h : StallSc z o u v d) :
    StallSc (z ∘ fiveR) o (-u) (-v) ![d 2, d 3, d 0, d 1] :=
  ⟨sc_r h.1, good_r h.2.1, fun h0 => h.2.2 (by
    simp only [Matrix.cons_val] at h0; linarith)⟩

private theorem StallSc.flip (h : StallSc z o u v d) :
    StallSc (z ∘ fiveS) o (-v) (-u) ![d 1, d 0, d 3, d 2] :=
  ⟨sc_s h.1, good_s h.2.1, fun h0 => h.2.2 (by
    simp only [Matrix.cons_val] at h0; linarith)⟩

private theorem class_le_comp {k : ℕ} {x : Config 4} {τ : Fin 4 ≃ Fin 4}
    (h : LabelledClass k (x ∘ τ)) : classOf x ≤ k := class_le ⟨τ, h⟩

private theorem StallSc.le_five (h : StallSc z o u v d) (h0 : 0 ≤ d 0) (h1 : 0 ≤ d 1)
    (h2 : 0 ≤ d 2) (h3 : 0 ≤ d 3) : classOf z ≤ 5 :=
  class_le_comp (τ := Equiv.refl _) ⟨h.label, sc_div h.1 h.2.1 ⟨h0, h1, h2, h3⟩ h.2.2⟩

/-- All cyclic signs agree. -/
private theorem StallSc.le_four (h : StallSc z o u v d) (h01 : d 0 * d 1 ≤ 0)
    (h02 : 0 ≤ d 0 * d 2) (h03 : d 0 * d 3 ≤ 0) (h12 : d 1 * d 2 ≤ 0) (h13 : 0 ≤ d 1 * d 3)
    (h23 : d 2 * d 3 ≤ 0) : classOf z ≤ 4 := by
  obtain ⟨κ, -, d0, d1, d2, d3, -⟩ := sc_sd h.1 h.2.1 h.2.2
  have hk := mul_self_nonneg κ
  refine class_le_comp (τ := Equiv.refl _) ⟨h.label, fun i j => ?_⟩
  change 0 ≤ signedDistance z i * signedDistance z j
  have k0 := mul_nonneg hk (mul_self_nonneg (d 0))
  have k1 := mul_nonneg hk (mul_self_nonneg (d 1))
  have k2 := mul_nonneg hk (mul_self_nonneg (d 2))
  have k3 := mul_nonneg hk (mul_self_nonneg (d 3))
  have k01 := mul_nonneg hk (neg_nonneg.2 h01)
  have k02 := mul_nonneg hk h02
  have k03 := mul_nonneg hk (neg_nonneg.2 h03)
  have k12 := mul_nonneg hk (neg_nonneg.2 h12)
  have k13 := mul_nonneg hk h13
  have k23 := mul_nonneg hk (neg_nonneg.2 h23)
  rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
    rcases fin4_cases j with rfl | rfl | rfl | rfl <;>
      simp only [d0, d1, d2, d3] <;> linarith

private theorem pair_zero {κ p q T : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hT : 0 < κ * T)
    (h1 : 0 ≤ T * -(κ * p)) (h2 : T * (κ * q) ≤ 0) : p = 0 ∧ q = 0 := by
  constructor <;> nlinarith [mul_nonneg hp hT.le, mul_nonneg hq hT.le]

/-- The sign pattern of the Flowing class. -/
private theorem StallSc.six (h : StallSc z o u v d) (h0 : 0 ≤ d 0) (h1 : 0 ≤ d 1)
    (h2 : d 2 ≤ 0) (h3 : d 3 ≤ 0) : LabelledClass 6 z := by
  obtain ⟨κ, hk0, d0, d1, d2, d3, ht⟩ := sc_sd h.1 h.2.1 h.2.2
  have hl := h.label
  refine ⟨hl, ⟨?_, ?_⟩, (conv_of_neg h.1 h.2.1 h.2.2).2 h2 h3 ?_⟩
  · unfold Discordant; rw [d0, d1]
    nlinarith [mul_nonneg (mul_self_nonneg κ) (mul_nonneg h0 h1)]
  · by_cases hC : Convergent z 0 1
    · right
      obtain ⟨x1, x2⟩ := cyc_conv_sign hl hC.2
      change 0 ≤ _ * signedDistance z 0 at x1
      change _ * signedDistance z 1 ≤ 0 at x2
      rw [d0] at x1; rw [d1] at x2
      obtain ⟨y1, y2⟩ := pair_zero h0 h1 (ht 0) x1 x2
      unfold Finished
      rw [d0, d1, y1, y2]; simp
    · exact Or.inl hC
  · unfold Discordant; rw [d2, d3]
    nlinarith [mul_nonneg (mul_self_nonneg κ) (mul_nonneg_of_nonpos_of_nonpos h2 h3)]

/-- Conversely, the labels of the Flowing class fix the signs. -/
private theorem StallSc.six_signs (h : StallSc z o u v d) (hl : LabelledClass 6 z) :
    0 ≤ d 0 ∧ 0 ≤ d 1 ∧ d 2 ≤ 0 ∧ d 3 ≤ 0 := by
  obtain ⟨κ, hk0, d0, d1, d2, d3, ht⟩ := sc_sd h.1 h.2.1 h.2.2
  obtain ⟨hsq, ⟨hD, hD'⟩, hC, hC'⟩ := hl
  have hk : 0 < κ * κ := mul_self_pos.2 hk0
  have fz : ∀ p : ℝ, κ * p = 0 → p = 0 := fun p hp => (mul_eq_zero.1 hp).resolve_left hk0
  have same : ∀ p q : ℝ, 0 ≤ p * q → (0 ≤ p ∧ 0 ≤ q) ∨ (p ≤ 0 ∧ q ≤ 0) := fun p q hpq =>
    mul_nonneg_iff.1 hpq
  have h01 : 0 ≤ d 0 * d 1 := by
    unfold Discordant at hD; rw [d0, d1] at hD
    exact (mul_nonneg_iff_of_pos_left hk).1 (by linarith)
  have h23 : 0 ≤ d 2 * d 3 := by
    unfold Discordant at hC; rw [d2, d3] at hC
    exact (mul_nonneg_iff_of_pos_left hk).1 (by linarith)
  have hA : 0 ≤ d 0 ∧ 0 ≤ d 1 := by
    rcases same _ _ h01 with h' | ⟨h1, h2⟩
    · exact h'
    · rcases hD' with h' | ⟨f0, f1⟩
      · exact absurd ((conv_of_neg h.1 h.2.1 h.2.2).1 h1 h2 hD) h'
      · unfold Finished at f0 f1
        rw [d0] at f0; rw [d1] at f1
        exact ⟨(fz _ (by linarith)).ge, (fz _ f1).ge⟩
  have hB : d 2 ≤ 0 ∧ d 3 ≤ 0 := by
    rcases same _ _ h23 with ⟨h1, h2⟩ | h'
    · obtain ⟨x1, x2⟩ := cyc_conv_t hsq 2 hC'
      change 0 ≤ _ * signedDistance z 2 at x1
      change _ * signedDistance z 3 ≤ 0 at x2
      rw [d2] at x1; rw [d3] at x2
      obtain ⟨y1, y2⟩ := pair_zero h1 h2 (ht 2) x1 x2
      exact ⟨y1.le, y2.le⟩
    · exact h'
  exact ⟨hA.1, hA.2, hB.1, hB.2⟩

private theorem StallSc.le_six (h : StallSc z o u v d) (h0 : 0 ≤ d 0) (h1 : 0 ≤ d 1)
    (h2 : d 2 ≤ 0) (h3 : d 3 ≤ 0) : classOf z ≤ 6 :=
  class_le_comp (τ := Equiv.refl _) (h.six h0 h1 h2 h3)

end Coord

private theorem stall_exists {z : Config 4} (hz : SquareLabelling z) :
    ∃ o u v d, StallSc z o u v d := by
  obtain ⟨o, u, v, a, b, c, e, h, hg, hs⟩ := sc_exists hz
  exact ⟨o, u, v, ![a, b, c, e], h, hg, hs⟩

/-! ## Traces in coordinates -/

section TraceCoord

variable {z : ℕ → Config 4} {I : ℕ → Fin 4 → Prop} {o u v : P} {d : ℕ → Fin 4 → ℝ}

private theorem stallPt_inj (hx : FiveAx u v) (o : P) {j : Fin 4} {r s : ℝ}
    (h : stallPt o u v j r = stallPt o u v j s) : r = s := by
  have h1 := stallPt_dist hx o j r s
  rw [h, dist_self] at h1
  have := (mul_eq_zero.1 h1.symm).resolve_right (norm_ne_zero_iff.2 hx.1)
  linarith [abs_eq_zero.1 this]

/-- Each step shrinks the offset of each robot. -/
private theorem trace_mul (h : StallTrace z I (fun j => stallPt o u v j 0))
    (hs : ∀ t, StallSc (z t) o u v (d t)) (t : ℕ) (j : Fin 4) :
    ∃ m, 0 ≤ m ∧ m ≤ 1 ∧ d (t + 1) j = m * d t j := by
  have h1 := h.seg t j
  rw [(hs t).pt j, seg_target] at h1
  obtain ⟨m, h2, h3, h4⟩ := h1
  rw [(hs (t + 1)).pt j] at h4
  exact ⟨m, h2, h3, stallPt_inj (hs t).1.ax o h4⟩

/-- After some time no robot arrives any more and no external robot becomes internal. -/
private theorem trace_settle (h : StallTrace z I (fun j => stallPt o u v j 0))
    (hs : ∀ t, StallSc (z t) o u v (d t)) :
    ∃ U, ∀ t j, (d (U + t) j = 0 → d U j = 0) ∧ (1 ≤ |d U j| → 1 ≤ |d (U + t) j|) := by
  obtain ⟨U, hU⟩ := settle (fun t j => d t j = 0) fun t j h0 => by
    obtain ⟨m, -, -, h3⟩ := trace_mul h hs t j
    rw [h3, h0, mul_zero]
  obtain ⟨V, hV⟩ := settle (fun t j => |d t j| < 1) fun t j h0 => by
    obtain ⟨m, h1, h2, h3⟩ := trace_mul h hs t j
    rw [h3, abs_mul, abs_of_nonneg h1]
    exact (mul_le_of_le_one_left (abs_nonneg _) h2).trans_lt h0
  refine ⟨max U V, fun t j => ⟨fun h0 => ?_, fun h0 => ?_⟩⟩
  · exact hU _ ((le_max_left U V).trans (Nat.le_add_right _ _)) j h0 _ (le_max_left _ _)
  · by_contra h1
    exact absurd h0 (not_le.2 (hV _ ((le_max_right U V).trans (Nat.le_add_right _ _)) j
      (not_le.1 h1) _ (le_max_right _ _)))

end TraceCoord

/-! ## Class 7: One Discordant -/

private theorem held_way {z : Config 4} {j : Fin 4} {p : P} (h2 : classOf z ≠ 2)
    (h4 : classOf z ≠ 4) (h5 : classOf z ≠ 5) (h : Held squareVocab z j p) :
    ∃ w, Way squareVocab z j w ∧ p ∈ segment ℝ (z j) w := by
  rcases h with h | ⟨h, -⟩ | ⟨h | h, -⟩
  · exact h
  · exact absurd h h2
  · exact absurd h h4
  · exact absurd h h5

/-- The strict signs of class 7: robots `0`, `1`, `2` on one side, robot `3` on the other. -/
def StallSeven (d : Fin 4 → ℝ) : Prop :=
  (0 < d 0 ∧ d 1 < 0 ∧ 0 < d 2 ∧ 0 < d 3) ∨ (d 0 < 0 ∧ 0 < d 1 ∧ d 2 < 0 ∧ d 3 < 0)

section Seven

variable {z : Config 4} {o u v : P} {d : Fin 4 → ℝ}

private theorem StallSc.seven (h : StallSc z o u v d) (hl : LabelledClass 7 z)
    (hc : classOf z = 7) : StallSeven d := by
  obtain ⟨κ, hk0, d0, d1, d2, d3, -⟩ := sc_sd h.1 h.2.1 h.2.2
  obtain ⟨-, c01, c02, c12, c03, c13, c23⟩ := hl
  have hk : 0 < κ * κ := mul_self_pos.2 hk0
  have fz : ∀ {x : ℝ}, 0 ≤ κ * κ * x → 0 ≤ x := fun hx => (mul_nonneg_iff_of_pos_left hk).1 hx
  unfold Concordant at c01 c02 c12
  unfold Discordant at c03 c13 c23
  rw [d0, d1] at c01; rw [d0, d2] at c02; rw [d1, d2] at c12
  rw [d0, d3] at c03; rw [d1, d3] at c13; rw [d2, d3] at c23
  have k01 : 0 ≤ -(d 0 * d 1) := fz (by linarith)
  have k02 : 0 ≤ d 0 * d 2 := fz (by linarith)
  have k12 : 0 ≤ -(d 1 * d 2) := fz (by linarith)
  have k03 : 0 ≤ d 0 * d 3 := fz (by linarith)
  have k13 : 0 ≤ -(d 1 * d 3) := fz (by linarith)
  have k23 : 0 ≤ d 2 * d 3 := fz (by linarith)
  have hq : ∀ τ : Fin 4 ≃ Fin 4, classOf (z ∘ τ) = 7 := fun τ =>
    (squareVocab_ok.cls_perm z τ).trans hc
  rcases lt_trichotomy (d 3) 0 with h3 | h3 | h3
  · have a0 : d 0 ≤ 0 := by by_contra hh; nlinarith [mul_pos (not_le.1 hh) (neg_pos.2 h3)]
    have a1 : 0 ≤ d 1 := by
      by_contra hh; nlinarith [mul_pos (neg_pos.2 (not_le.1 hh)) (neg_pos.2 h3)]
    have a2 : d 2 ≤ 0 := by by_contra hh; nlinarith [mul_pos (not_le.1 hh) (neg_pos.2 h3)]
    right
    refine ⟨a0.lt_of_ne fun h0 => ?_, a1.lt_of_ne' fun h0 => ?_, a2.lt_of_ne fun h0 => ?_, h3⟩
    · have := h.le_six h0.ge a1 a2 h3.le; omega
    · have := h.rot.le_five (by simp [h0]) (by simpa using a2) (by simpa using h3.le)
        (by simpa using a0)
      rw [hq] at this; omega
    · have := h.rot.half.le_six (by simpa using h3.le) (by simpa using a0) (by simpa using a1)
        (by simp [h0])
      rw [show classOf ((z ∘ stallQ) ∘ fiveR) = 7 from
        (squareVocab_ok.cls_perm (z ∘ stallQ) fiveR).trans (hq _)] at this
      omega
  · have := h.le_four (by linarith) k02 (by simp [h3]) (by linarith) (by simp [h3]) (by simp [h3])
    omega
  · have a0 : 0 ≤ d 0 := by by_contra hh; nlinarith [mul_pos (neg_pos.2 (not_le.1 hh)) h3]
    have a1 : d 1 ≤ 0 := by by_contra hh; nlinarith [mul_pos (not_le.1 hh) h3]
    have a2 : 0 ≤ d 2 := by by_contra hh; nlinarith [mul_pos (neg_pos.2 (not_le.1 hh)) h3]
    left
    refine ⟨a0.lt_of_ne' fun h0 => ?_, a1.lt_of_ne fun h0 => ?_, a2.lt_of_ne' fun h0 => ?_, h3⟩
    · have := h.half.le_six (by simpa using a2) (by simpa using h3.le) (by simp [h0])
        (by simpa using a1)
      rw [hq] at this; omega
    · have := h.le_five a0 h0.ge a2 h3.le; omega
    · have := h.rot.le_six (by simpa using a1) (by simp [h0]) (by simpa using h3.le)
        (by simpa using a0)
      rw [hq] at this; omega

/-- The discordant robot does not depend on the labelling. -/
private theorem seven_label (h : StallSc z o u v d) (hp : StallSeven d) {e : Fin 4 ≃ Fin 4}
    (hl : LabelledClass 7 (z ∘ e)) : e 3 = 3 := by
  obtain ⟨κ, hk0, d0, d1, d2, d3, -⟩ := sc_sd h.1 h.2.1 h.2.2
  have hk : 0 < κ * κ := mul_self_pos.2 hk0
  obtain ⟨hs, -, -, -, c0, c1, c2⟩ := hl
  by_contra hne
  obtain ⟨i, h1, h2⟩ : ∃ i : Fin 4, i ≠ 3 ∧ i ≠ e 3 := by
    generalize e 3 = r at *
    revert r; decide
  obtain ⟨m, rfl⟩ := e.surjective i
  have hm : m ≠ 3 := fun h' => h2 (h' ▸ rfl)
  have hd : signedDistance z (e m) * signedDistance z (e 3) ≤ 0 := by
    rw [← sd_perm h.label hs, ← sd_perm h.label hs]
    have : m = 0 ∨ m = 1 ∨ m = 2 := by omega
    rcases this with rfl | rfl | rfl
    · exact c0
    · exact c1
    · exact c2
  have hpos : ∀ i j : Fin 4, i ≠ 3 → j ≠ 3 → 0 < signedDistance z i * signedDistance z j := by
    intro i j hi hj
    have p01 : 0 < -(d 0 * d 1) := by
      rcases hp with ⟨x, y, -⟩ | ⟨x, y, -⟩ <;> nlinarith
    have p02 : 0 < d 0 * d 2 := by
      rcases hp with ⟨x, -, y, -⟩ | ⟨x, -, y, -⟩ <;> nlinarith
    have p12 : 0 < -(d 1 * d 2) := by
      rcases hp with ⟨-, x, y, -⟩ | ⟨-, x, y, -⟩ <;> nlinarith
    have p00 : 0 < d 0 * d 0 := by rcases hp with ⟨x, -⟩ | ⟨x, -⟩ <;> nlinarith
    have p11 : 0 < d 1 * d 1 := by rcases hp with ⟨-, x, -⟩ | ⟨-, x, -⟩ <;> nlinarith
    have p22 : 0 < d 2 * d 2 := by rcases hp with ⟨-, -, x, -⟩ | ⟨-, -, x, -⟩ <;> nlinarith
    have k01 := mul_pos hk p01
    have k02 := mul_pos hk p02
    have k12 := mul_pos hk p12
    have k00 := mul_pos hk p00
    have k11 := mul_pos hk p11
    have k22 := mul_pos hk p22
    have hi' : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    have hj' : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases hi' with rfl | rfl | rfl <;> rcases hj' with rfl | rfl | rfl <;>
      simp only [d0, d1, d2] <;> linarith
  exact absurd (hpos _ _ h1 hne) (not_lt.2 hd)

private theorem seven_way (h : StallSc z o u v d) (hp : StallSeven d) (hc : classOf z = 7)
    {j : Fin 4} {w : P} (hw : Way squareVocab z j w) :
    j = 3 ∧ FirstChange squareVocab z 3 (vertexTarget z 3) w ∨ j ≠ 3 ∧ w = z j := by
  rcases hw with ⟨h1, -⟩ | ⟨-, e, hl, hr⟩
  · exact absurd (hc.symm.trans h1) (by norm_num)
  · change LabelledClass (classOf z) _ at hl
    change LabelledRule _ (classOf z) _ _ _ at hr
    rw [hc] at hl hr
    have he := seven_label h hp hl
    rcases hr with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left
      have hj : j = 3 := by rw [← e.apply_symm_apply j, h1, he]
      rw [h1, re_change, re_target h.label hl.1, he] at h2
      exact ⟨hj, h2⟩
    · right
      refine ⟨fun hj => h1 ?_, by simpa using h2⟩
      rw [hj]; exact e.symm_apply_eq.2 he.symm

end Seven

/-- The rule of class 7 cannot be run forever. -/
private theorem no_trace_seven {z : ℕ → Config 4} {I : ℕ → Fin 4 → Prop} {o u v : P}
    (h : StallTrace z I (fun j => stallPt o u v j 0))
    (hs : ∀ t, (∃ d, StallSc (z t) o u v d ∧ StallSeven d) ∧ classOf (z t) = 7) : False := by
  refine h.to_change' (j := 3) (fun t => (hs t).2) (fun t => ?_) (fun i hi t => ?_)
    fun s w hw => ?_
  · obtain ⟨⟨d, h1, h2⟩, -⟩ := hs t
    refine (h1.ne_target 3).2 ?_
    rcases h2 with ⟨-, -, -, h2⟩ | ⟨-, -, -, h2⟩
    · exact h2.ne'
    · exact h2.ne
  · obtain ⟨⟨d, h1, h2⟩, h3⟩ := hs t
    refine h.stay t i fun p hp => ?_
    obtain ⟨w, hw, hpw⟩ := held_way (by omega) (by omega) (by omega) hp
    rcases seven_way h1 h2 h3 hw with ⟨h4, -⟩ | ⟨-, rfl⟩
    · exact absurd h4 hi
    · simpa using hpw
  · obtain ⟨⟨d, h1, h2⟩, h3⟩ := hs s
    rcases seven_way h1 h2 h3 hw with ⟨-, h4⟩ | ⟨h4, -⟩
    · rwa [h1.target 3] at h4
    · exact absurd rfl h4

/-- **One Discordant, progress.** No fair run stays in class 7. -/
theorem squareVocab_noStall_seven : NoStallAt squareVocab 7 := by
  intro act r hg hf T hk
  obtain ⟨σ, hl⟩ : FitsClass 7 (r.pos T) := by
    have := (classOf_valid (hg.2.1 T)).2.2
    rwa [show classOf (r.pos T) = 7 from hk T le_rfl] at this
  obtain ⟨o, u, v, d, hd⟩ := stall_exists hl.1
  have h7 : classOf (r.pos T ∘ σ) = 7 := (squareVocab_ok.cls_perm _ σ).trans (hk T le_rfl)
  obtain ⟨z, I, h1, h2⟩ := trace_of_run hg hf hk σ (fun j => stallPt o u v j 0)
    (fun z => ∃ d, StallSc z o u v d ∧ StallSeven d) ⟨d, hd, hd.seven hl h7⟩ (by
      rintro z j p q ⟨d, h1, h2⟩ hc hp hq hc'
      obtain ⟨w, hw, hpw⟩ := held_way (by omega) (by omega) (by omega) hp
      have hqw : q ∈ segment ℝ (z j) w :=
        (convex_segment _ _).segment_subset (left_mem_segment ℝ _ _) hpw hq
      rcases seven_way h1 h2 hc hw with ⟨rfl, hw'⟩ | ⟨-, rfl⟩
      · obtain ⟨hq', m, m0, m1, h3⟩ := h1.step (by omega) hw'.1 hqw (by omega)
          (Or.inr (Or.inl ⟨_, hw'⟩))
        refine ⟨⟨_, h3, ?_⟩, hq'⟩
        have hm : m ≠ 0 := by
          rintro rfl
          have h4 : classOf (Function.update z 3 q) ≤ 4 := by
            refine h3.le_four ?_ ?_ ?_ ?_ ?_ ?_ <;>
              simp only [Function.update_self, ne_eq, Fin.reduceEq, not_false_eq_true,
                Function.update_of_ne, zero_mul, mul_zero, le_refl] <;>
              rcases h2 with ⟨x, y, w, -⟩ | ⟨x, y, w, -⟩ <;> nlinarith
          omega
        have hm' : 0 < m := lt_of_le_of_ne m0 (Ne.symm hm)
        unfold StallSeven at h2 ⊢
        simp only [Function.update_self, ne_eq, Fin.reduceEq, not_false_eq_true,
          Function.update_of_ne]
        rcases h2 with ⟨x, y, w, k⟩ | ⟨x, y, w, k⟩
        · exact Or.inl ⟨x, y, w, mul_pos hm' k⟩
        · exact Or.inr ⟨x, y, w, mul_neg_of_pos_of_neg hm' k⟩
      · rw [segment_same, Set.mem_singleton_iff] at hqw
        subst hqw
        rw [Function.update_eq_self]
        exact ⟨⟨d, h1, h2⟩, left_mem_segment ℝ _ _⟩)
  exact no_trace_seven h1 h2

/-! ## Class 6: Flowing -/

/-- The signs of class 6: robots `0`, `1` divergent and robots `2`, `3` convergent. -/
def StallSign (d : Fin 4 → ℝ) : Prop := 0 ≤ d 0 ∧ 0 ≤ d 1 ∧ d 2 ≤ 0 ∧ d 3 ≤ 0

section Six

variable {z : Config 4} {o u v : P} {d : Fin 4 → ℝ}

private theorem pos_right {x y : ℝ} (h : 0 < x * y) (hx : 0 ≤ x) : 0 < y := by
  by_contra hy
  nlinarith [mul_nonneg hx (neg_nonneg.2 (not_lt.1 hy))]

/-- No two adjacent robots are finished. -/
private theorem six_pairs (h : StallSc z o u v d) (hs : StallSign d) (hc : classOf z = 6) :
    ¬ (d 0 = 0 ∧ d 1 = 0) ∧ ¬ (d 2 = 0 ∧ d 3 = 0) ∧ ¬ (d 1 = 0 ∧ d 2 = 0) ∧
      ¬ (d 0 = 0 ∧ d 3 = 0) := by
  obtain ⟨s0, s1, s2, s3⟩ := hs
  refine ⟨fun ⟨h0, h1⟩ => ?_, fun ⟨h0, h1⟩ => ?_, fun ⟨h0, h1⟩ => ?_, fun ⟨h0, h1⟩ => ?_⟩
  · have := h.rot.le_five (by simp [h1]) (by simpa using s2) (by simpa using s3) (by simp [h0])
    have h' : classOf (z ∘ stallQ) = classOf z := squareVocab_ok.cls_perm z stallQ
    omega
  · have := h.le_five s0 s1 h0.ge h1.ge; omega
  · have := h.le_four (by simp [h0]) (by simp [h1]) (mul_nonpos_of_nonneg_of_nonpos s0 s3)
      (by simp [h0]) (by simp [h0]) (by simp [h1])
    omega
  · have := h.le_four (by simp [h0]) (by simp [h0]) (by simp [h0])
      (mul_nonpos_of_nonneg_of_nonpos s1 s2) (by simp [h1]) (by simp [h1])
    omega

/-- Two opposite robots are finished. -/
def SixOpp (y : Config 4) : Prop := (AtTarget y 0 ∧ AtTarget y 2) ∨ (AtTarget y 1 ∧ AtTarget y 3)

/-- Robot `i` is unfinished and no unfinished robot is nearer to its target. -/
def SixNear (y : Config 4) (i : Fin 4) : Prop :=
  ¬ AtTarget y i ∧ ∀ k, ¬ AtTarget y k →
    dist (y i) (vertexTarget y i) ≤ dist (y k) (vertexTarget y k)

/-- The labellings of class 6: at most the swap `fiveS`, unless opposite robots are finished. -/
private theorem six_label (h : StallSc z o u v d) (hs : StallSign d) {e : Fin 4 ≃ Fin 4}
    (hl : LabelledClass 6 (z ∘ e)) : (∀ i, e i = i) ∨ (∀ i, e i = fiveS i) ∨ SixOpp z := by
  obtain ⟨s0, s1, s2, s3⟩ := hs
  have e2 : e 2 = e 0 + 2 := perm_opp h.label.1 hl.1.1 0
  have e3 : e 3 = e 1 + 2 := perm_opp h.label.1 hl.1.1 1
  have n1 : e 1 ≠ e 0 := e.injective.ne (by decide)
  have n2 : e 1 ≠ e 0 + 2 := by rw [← e2]; exact e.injective.ne (by decide)
  have key : ∀ f : Fin 4 → Fin 4, e 0 = f 0 → e 1 = f 1 → f 2 = f 0 + 2 → f 3 = f 1 + 2 →
      ∀ i, e i = f i := by
    intro f h0 h1 h2 h3 i
    rcases fin4_cases i with rfl | rfl | rfl | rfl
    · exact h0
    · exact h1
    · rw [e2, h0, h2]
    · rw [e3, h1, h3]
  have lab : ∀ (f : Fin 4 → Fin 4) (o' u' v' : P) (d' : Fin 4 → ℝ), (∀ i, e i = f i) →
      StallSc (z ∘ f) o' u' v' d' → StallSign d' := by
    intro f o' u' v' d' h1 h2
    rw [show z ∘ e = z ∘ f from funext fun i => congrArg z (h1 i)] at hl
    exact h2.six_signs hl
  have fin : ∀ d' : Fin 4 → ℝ, StallSign d' →
      (StallSign d' → d 0 = 0 ∧ d 2 = 0 ∨ d 1 = 0 ∧ d 3 = 0) → SixOpp z := by
    intro d' h1 h2
    unfold SixOpp
    rw [h.at_iff, h.at_iff, h.at_iff, h.at_iff]
    exact h2 h1
  have hsum := h.2.2
  have non : ∀ {p : Prop}, 0 ≤ d 2 → 0 ≤ d 3 → d 0 ≤ 0 → d 1 ≤ 0 → p := fun h1 h2 h3 h4 =>
    absurd (by linarith) hsum
  rcases fin4_cases (e 0) with h0 | h0 | h0 | h0 <;>
    rcases fin4_cases (e 1) with h1 | h1 | h1 | h1 <;>
    first
    | exact absurd (h1.trans h0.symm) n1
    | exact absurd (h1.trans (by rw [h0]; decide)) n2
    | exact Or.inl (key id h0 h1 (by decide) (by decide))
    | exact Or.inr (Or.inl (key fiveS (h0.trans (by decide)) (h1.trans (by decide)) (by decide)
        (by decide)))
    | (have hf := key (fun i => fiveR i) (h0.trans (by decide)) (h1.trans (by decide)) (by decide)
        (by decide)
       obtain ⟨x0, x1, x2, x3⟩ := lab _ _ _ _ _ hf h.half
       exact non x0 x1 x2 x3)
    | (have hf := key (fun i => fiveR (fiveS i)) (h0.trans (by decide)) (h1.trans (by decide))
        (by decide) (by decide)
       obtain ⟨x0, x1, x2, x3⟩ := lab _ _ _ _ _ hf h.half.flip
       exact non x1 x0 x3 x2)
    | (have hf := key (fun i => stallQ i) (h0.trans (by decide)) (h1.trans (by decide))
        (by decide) (by decide)
       refine Or.inr (Or.inr (fin _ (lab _ _ _ _ _ hf h.rot) fun ⟨x0, x1, x2, x3⟩ => ?_))
       simp only [Matrix.cons_val] at x0 x1 x2 x3
       exact Or.inr ⟨by linarith, by linarith⟩)
    | (have hf := key (fun i => stallQ (fiveS i)) (h0.trans (by decide)) (h1.trans (by decide))
        (by decide) (by decide)
       refine Or.inr (Or.inr (fin _ (lab _ _ _ _ _ hf h.rot.flip) fun ⟨x0, x1, x2, x3⟩ => ?_))
       simp only [Matrix.cons_val] at x0 x1 x2 x3
       exact Or.inr ⟨by linarith, by linarith⟩)
    | (have hf := key (fun i => stallQ (fiveR i)) (h0.trans (by decide)) (h1.trans (by decide))
        (by decide) (by decide)
       refine Or.inr (Or.inr (fin _ (lab _ _ _ _ _ hf h.rot.half) fun ⟨x0, x1, x2, x3⟩ => ?_))
       simp only [Matrix.cons_val] at x0 x1 x2 x3
       exact Or.inl ⟨by linarith, by linarith⟩)
    | (have hf := key (fun i => stallQ (fiveR (fiveS i))) (h0.trans (by decide))
        (h1.trans (by decide)) (by decide) (by decide)
       refine Or.inr (Or.inr (fin _ (lab _ _ _ _ _ hf h.rot.half.flip)
        fun ⟨x0, x1, x2, x3⟩ => ?_))
       simp only [Matrix.cons_val] at x0 x1 x2 x3
       exact Or.inl ⟨by linarith, by linarith⟩)

private theorem pair_swap (hz : SquareLabelling z) (hS : SquareLabelling (z ∘ fiveS))
    {i j : Fin 4} {w : P} (h : FlowPair squareVocab (z ∘ fiveS) i j w) :
    FlowPair squareVocab z (fiveS i) (fiveS j) w := by
  obtain ⟨s0, s1, -, -⟩ := s_vals
  have hm : ∀ k, meetLevel (z ∘ fiveS) k = meetLevel z (fiveS k) := by
    intro k
    unfold meetLevel
    rw [re_excess hz hS, re_excess hz hS, re_excess hz hS, s0, s1, add_comm (excess z 1)]
  have hl : ∀ k r, slide (z ∘ fiveS) k r = slide z (fiveS k) r := by
    intro k r
    unfold slide
    rw [re_excess hz hS, re_target hz hS]; rfl
  unfold FlowPair at h ⊢
  simp only [re_at hz hS, re_obst hz hS, re_change, re_target hz hS, hm, hl, re_excess hz hS,
    s0, s1, Function.comp_apply] at h
  rwa [add_comm (excess z 1) (excess z 0)] at h

/-- The rule of class 6 can be read in any admissible labelling. -/
private theorem six_rule (h : StallSc z o u v d) (hs : StallSign d) (hc : classOf z = 6)
    {e : Fin 4 ≃ Fin 4} (hl : LabelledClass 6 (z ∘ e)) {i : Fin 4} {w : P}
    (hr : FlowingRule squareVocab (z ∘ e) i w) : FlowingRule squareVocab z (e i) w := by
  have hz := h.label
  have ht := hl.1
  have hat := fun k => re_at hz ht k
  by_cases ho : SixOpp z
  · have e2 : e 2 = e 0 + 2 := perm_opp hz.1 ht.1 0
    have e3 : e 3 = e 1 + 2 := perm_opp hz.1 ht.1 1
    have n1 : e 1 ≠ e 0 := e.injective.ne (by decide)
    have n2 : e 1 ≠ e 0 + 2 := by rw [← e2]; exact e.injective.ne (by decide)
    have ho' : SixOpp (z ∘ e) := by
      unfold SixOpp at ho ⊢
      rw [hat, hat, hat, hat, e2, e3]
      rcases fin4_cases (e 0) with h0 | h0 | h0 | h0 <;>
        rcases fin4_cases (e 1) with h1 | h1 | h1 | h1 <;> rw [h0, h1] at n1 n2 ⊢ <;>
        first
        | exact absurd rfl n1
        | exact absurd (by decide) n2
        | (simp only [Fin.isValue, Fin.reduceAdd] at *; tauto)
    have hn : SixNear (z ∘ e) i ↔ SixNear z (e i) := by
      unfold SixNear
      simp only [hat, re_target hz ht, Function.comp_apply]
      exact and_congr Iff.rfl ⟨fun h' k => by simpa using h' (e.symm k), fun h' k => h' (e k)⟩
    left
    rcases hr with ⟨-, hr⟩ | ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩
    · refine ⟨ho, ?_⟩
      rcases hr with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [re_change, re_target hz ht] at h2
        exact Or.inl ⟨hn.1 h1, h2⟩
      · exact Or.inr ⟨fun h' => h1 (hn.2 h'), h2⟩
    all_goals exact absurd ho' h1
  rcases six_label h hs hl with he | he | he
  · obtain rfl : e = Equiv.refl _ := Equiv.ext he
    exact hr
  · obtain rfl : e = fiveS := Equiv.ext he
    obtain ⟨s0, s1, s2, s3⟩ := s_vals
    have a0 := hat 0; have a1 := hat 1; have a2 := hat 2; have a3 := hat 3
    rw [s0] at a0; rw [s1] at a1; rw [s2] at a2; rw [s3] at a3
    have hnp : ¬ (AtTarget z 0 ∧ AtTarget z 1) := by
      rw [h.at_iff, h.at_iff]; exact (six_pairs h hs hc).1
    right
    rcases hr with ⟨h1, -⟩ | ⟨-, h1, hr⟩ | ⟨-, h1, h2, hr⟩ | ⟨-, h1, h2, hr⟩
    · rw [a0, a1, a2, a3] at h1
      exact absurd h1.symm ho
    · rw [a0] at h1
      refine Or.inr (Or.inl ⟨ho, fun h0 => hnp ⟨h0, h1⟩, h1, ?_⟩)
      rcases hr with ⟨rfl, hr⟩ | ⟨hi, hr⟩
      · rw [re_change, re_target hz ht] at hr
        exact Or.inl ⟨s2, hr⟩
      · exact Or.inr ⟨fun h' => hi (fiveS.injective (h'.trans s2.symm)), hr⟩
    · rw [a1] at h2
      refine Or.inl ⟨ho, h2, ?_⟩
      rcases hr with ⟨rfl, hr⟩ | ⟨hi, hr⟩
      · rw [re_change, re_target hz ht] at hr
        exact Or.inl ⟨s3, hr⟩
      · exact Or.inr ⟨fun h' => hi (fiveS.injective (h'.trans s3.symm)), hr⟩
    · rw [a0] at h1; rw [a1] at h2
      refine Or.inr (Or.inr ⟨ho, h2, h1, ?_⟩)
      rcases hr with ⟨hi, hr⟩ | ⟨rfl, hr⟩ | ⟨rfl, hr⟩
      · refine Or.inl ⟨?_, hr⟩
        rcases hi with rfl | rfl
        · exact Or.inr s0
        · exact Or.inl s1
      · have := pair_swap hz ht hr
        rw [s2, s3] at this
        rw [s2]
        exact Or.inr (Or.inr ⟨rfl, this⟩)
      · have := pair_swap hz ht hr
        rw [s3, s2] at this
        rw [s3]
        exact Or.inr (Or.inl ⟨rfl, this⟩)
  · exact absurd he ho

private theorem six_way (h : StallSc z o u v d) (hs : StallSign d) (hc : classOf z = 6)
    {j : Fin 4} {w : P} (hw : Way squareVocab z j w) : FlowingRule squareVocab z j w := by
  rcases hw with ⟨h1, -⟩ | ⟨-, e, hl, hr⟩
  · exact absurd (hc.symm.trans h1) (by norm_num)
  · change LabelledClass (classOf z) _ at hl
    change LabelledRule _ (classOf z) _ _ _ at hr
    rw [hc] at hl hr
    have := six_rule h hs hc hl hr
    rwa [Equiv.apply_symm_apply] at this

private theorem slide_pt (h : StallSc z o u v d) (j : Fin 4) (r : ℝ) :
    slide z j r = stallPt o u v j (r / |d j| * d j) := by
  unfold slide
  rw [h.excess, h.target, h.pt j]
  generalize r / |d j| = m
  rcases fin4_cases j with rfl | rfl | rfl | rfl <;> simp [stallPt, fivePt] <;> module

private theorem pair_shape (h : StallSc z o u v d) {i j : Fin 4} {w : P}
    (hp : FlowPair squareVocab z i j w) : w ∈ pathway z i ∧
      (w = z i ∨ (∃ D, FirstChange squareVocab z i D w) ∨ ∀ p, ¬ Obstacle squareVocab z i p) := by
  have h0 : z i ∈ pathway z i := left_mem_segment ℝ _ _
  rcases hp with ⟨-, rfl⟩ | ⟨-, -, hp⟩ | ⟨h1, -, ⟨-, rfl⟩ | ⟨-, -, hp⟩ | ⟨h2, hp⟩⟩
  · exact ⟨h0, Or.inl rfl⟩
  · exact ⟨hp.1, Or.inr (Or.inl ⟨_, hp⟩)⟩
  · exact ⟨h0, Or.inl rfl⟩
  · exact ⟨hp.1, Or.inr (Or.inl ⟨_, hp⟩)⟩
  · refine ⟨?_, Or.inr (Or.inr fun p => (h2 p).1)⟩
    rcases hp with ⟨-, rfl⟩ | ⟨-, ⟨h3, rfl⟩ | ⟨-, rfl⟩⟩
    · exact right_mem_segment ℝ _ _
    · have hd : 0 < |d i| := abs_pos.2 fun h' => h1 ((h.at_iff i).2 h')
      have hm : 0 ≤ meetLevel z j := by
        refine le_max_of_le_left ?_
        rw [h.excess, h.excess]; positivity
      rw [h.excess i] at h3
      rw [slide_pt h]
      unfold pathway
      rw [h.target, h.pt i, seg_target]
      exact ⟨_, div_nonneg hm hd.le, (div_le_one hd).2 h3.le, rfl⟩
    · exact h0

private theorem flow_shape (h : StallSc z o u v d) {j : Fin 4} {w : P}
    (hr : FlowingRule squareVocab z j w) : w ∈ pathway z j ∧
      (w = z j ∨ (∃ D, FirstChange squareVocab z j D w) ∨ ∀ p, ¬ Obstacle squareVocab z j p) := by
  have h0 : z j ∈ pathway z j := left_mem_segment ℝ _ _
  rcases hr with ⟨-, ⟨-, hr⟩ | ⟨-, rfl⟩⟩ | ⟨-, -, ⟨-, hr⟩ | ⟨-, rfl⟩⟩ |
    ⟨-, -, -, ⟨-, hr⟩ | ⟨-, rfl⟩⟩ | ⟨-, -, -, ⟨-, rfl⟩ | ⟨rfl, hr⟩ | ⟨rfl, hr⟩⟩
  · exact ⟨hr.1, Or.inr (Or.inl ⟨_, hr⟩)⟩
  · exact ⟨h0, Or.inl rfl⟩
  · exact ⟨hr.1, Or.inr (Or.inl ⟨_, hr⟩)⟩
  · exact ⟨h0, Or.inl rfl⟩
  · exact ⟨hr.1, Or.inr (Or.inl ⟨_, hr⟩)⟩
  · exact ⟨h0, Or.inl rfl⟩
  · exact ⟨h0, Or.inl rfl⟩
  · exact pair_shape h hr
  · exact pair_shape h hr

/-- Strict convexity keeps robot `2` in front of the line through `0` and `1`. -/
private theorem six_front (h : StallSc z o u v d) (hs : StallSign d)
    (h2 : 2 ≤ d 0 * (1 + d 1)) : False := by
  obtain ⟨s0, s1, s2, s3⟩ := hs
  obtain ⟨-, ⟨g0, g1, g2, g3⟩, -⟩ := h
  have hb : 1 < d 1 := by by_contra hh; nlinarith
  have ha : 1 < d 0 := by by_contra hh; nlinarith
  have hp : 0 < d 0 - 1 := by linarith
  have hq : 0 < d 1 - 1 := by linarith
  have k1 : (d 0 - 1) * (d 1 + 1) < (d 1 - 1) * (-d 2 - 1) := by nlinarith
  have k2 : 2 * (d 1 - 1) < (d 0 - 1) * (-d 3 - d 1) := by nlinarith
  have k3 : 0 < -d 2 - 1 := pos_right ((by positivity : (0:ℝ) < _).trans k1) hq.le
  have k4 : 0 < -d 3 - d 1 := pos_right ((by positivity : (0:ℝ) < _).trans k2) hp.le
  have k5 : (d 0 - 1) * (d 1 + 1) * (2 * (d 1 - 1)) <
      (d 1 - 1) * (-d 2 - 1) * ((d 0 - 1) * (-d 3 - d 1)) :=
    mul_lt_mul'' k1 k2 (by positivity) (by positivity)
  have k6 : 2 * (d 1 + 1) < (-d 2 - 1) * (-d 3 - d 1) := by
    refine lt_of_mul_lt_mul_left ?_ (mul_pos hp hq).le
    linarith
  nlinarith

/-- Robot `2` never meets an obstacle in class 6. -/
private theorem six_free (h : StallSc z o u v d) (hs : StallSign d) (p : P) :
    ¬ Obstacle squareVocab z 2 p := by
  intro hob
  refine six_front h hs ?_
  obtain ⟨s0, s1, s2, s3⟩ := hs
  obtain ⟨hz, ⟨-, g1, g2, g3⟩, -⟩ := id h
  obtain ⟨κ, N, hN, hκ, -, ho, -⟩ := ax_form hz.ax
  have hκ0 : κ ≠ 0 := by rintro rfl; rw [abs_zero] at hκ; exact hN.ne hκ
  have hpath : ∀ p, p ∈ pathway z 2 ↔ ∃ m, 0 ≤ m ∧ m ≤ 1 ∧ p = fivePt o u v (-(m * d 2)) 1 := by
    intro p
    unfold pathway
    rw [h.target, h.pt 2]
    exact seg_target
  change BlockedAt _ _ _ ∨ HinderedAt _ _ _ at hob
  have hp : p ∈ pathway z 2 := by rcases hob with h' | h' <;> exact h'.1
  obtain ⟨m, m0, m1, rfl⟩ := (hpath p).1 hp
  obtain ⟨j, k, h1, h2, h3, h4⟩ : ∃ j k : Fin 4, j ≠ k ∧ j ≠ 2 ∧ k ≠ 2 ∧
      orient (z j) (fivePt o u v (-(m * d 2)) 1) (z k) = 0 := by
    rcases hob with ⟨-, j, k, h1, h2, h3, m, n, -, -, hmn, h4⟩ | ⟨-, j, k, h1, h2, h3, h4, -⟩
    · refine ⟨j, k, h1, h2, h3, ?_⟩
      have := five_orient_mix (z j) (z k) (z j) (z k) hmn
      rw [h4, orient_left, orient_right] at this
      rw [orient_swap23, this]; ring
    · exact ⟨j, k, h1, h2, h3, h4⟩
  have n1 : 0 ≤ 1 - m := by linarith
  have q2 : 0 < 2 + d 1 - d 3 - m * d 2 * (d 1 + d 3) := by
    nlinarith [mul_nonneg m0 g2.le, mul_nonneg n1 (by linarith : 0 ≤ d 1 - d 3)]
  have q3 : 0 < 2 - m * d 2 + d 0 - d 3 * (d 0 + m * d 2) := by
    nlinarith [mul_nonneg m0 g3.le, mul_nonneg n1 s0,
      mul_nonneg n1 (mul_nonneg s0 (neg_nonneg.2 s3))]
  have q1 : 2 - d 0 + m * d 2 - d 1 * (d 0 + m * d 2) = 0 := by
    have n01 : ∀ i : Fin 4, i ≠ 2 → i = 0 ∨ i = 1 ∨ i = 3 := by decide
    rcases n01 j h2 with rfl | rfl | rfl <;> rcases n01 k h3 with rfl | rfl | rfl <;>
      first
      | exact absurd rfl h1
      | (simp only [hz.h0, hz.h1, hz.h3, ho] at h4
         have := (mul_eq_zero.1 h4).resolve_left hκ0
         linarith)
  have r1 : 0 < (1 - m) * (d 2 * (1 - d 1)) := by nlinarith
  have r2 : 0 < d 2 * (1 - d 1) := pos_right r1 n1
  nlinarith [mul_nonneg m0 r2.le]

end Six

/-- A trace in class 6, in coordinates, from a time on after which no robot arrives. -/
structure StallSix (z : ℕ → Config 4) (I : ℕ → Fin 4 → Prop) (o u v : P) (d : ℕ → Fin 4 → ℝ) :
    Prop where
  tr : StallTrace z I (fun j => stallPt o u v j 0)
  st : ∀ t, StallSc (z t) o u v (d t)
  sg : ∀ t, StallSign (d t)
  cl : ∀ t, classOf (z t) = 6
  zr : ∀ t j, d t j = 0 → d 0 j = 0

namespace StallSix

variable {z : ℕ → Config 4} {I : ℕ → Fin 4 → Prop} {o u v : P} {d : ℕ → Fin 4 → ℝ}

private theorem flip (h : StallSix z I o u v d) :
    StallSix (fun t => z t ∘ fiveS) (fun t j => I t (fiveS j)) o (-v) (-u)
      (fun t => ![d t 1, d t 0, d t 3, d t 2]) where
  tr := by
    have h' := h.tr.relabel fiveS
    have : ((fun j => stallPt o u v j 0) ∘ fiveS) = fun j => stallPt o (-v) (-u) j 0 := by
      obtain ⟨s0, s1, s2, s3⟩ := s_vals
      funext j
      rcases fin4_cases j with rfl | rfl | rfl | rfl <;>
        simp only [Function.comp, s0, s1, s2, s3] <;> simp [stallPt, fivePt]
    rwa [this] at h'
  st := fun t => (h.st t).flip
  sg := fun t => ⟨(h.sg t).2.1, (h.sg t).1, (h.sg t).2.2.2, (h.sg t).2.2.1⟩
  cl := fun t => (squareVocab_ok.cls_perm (z t) fiveS).trans (h.cl t)
  zr := fun t j => by
    rcases fin4_cases j with rfl | rfl | rfl | rfl
    · exact h.zr t 1
    · exact h.zr t 0
    · exact h.zr t 3
    · exact h.zr t 2

private theorem way (h : StallSix z I o u v d) {t : ℕ} {j : Fin 4} {w : P}
    (hw : Way squareVocab (z t) j w) : FlowingRule squareVocab (z t) j w :=
  six_way (h.st t) (h.sg t) (h.cl t) hw

private theorem pairs (h : StallSix z I o u v d) (t : ℕ) :
    ¬ (d t 0 = 0 ∧ d t 1 = 0) ∧ ¬ (d t 2 = 0 ∧ d t 3 = 0) ∧ ¬ (d t 1 = 0 ∧ d t 2 = 0) ∧
      ¬ (d t 0 = 0 ∧ d t 3 = 0) := six_pairs (h.st t) (h.sg t) (h.cl t)

/-- A robot whose waypoints are its own position stays. -/
private theorem stays (h : StallSix z I o u v d) {t : ℕ} {j : Fin 4}
    (hw : ∀ w, Way squareVocab (z t) j w → w = z t j) : z (t + 1) j = z t j := by
  have hc := h.cl t
  refine h.tr.stay t j fun p hp => ?_
  obtain ⟨w, h1, h2⟩ := held_way (by omega) (by omega) (by omega) hp
  rw [hw w h1, segment_same] at h2
  exact h2

private theorem mul (h : StallSix z I o u v d) (t : ℕ) (j : Fin 4) :
    ∃ m, 0 ≤ m ∧ m ≤ 1 ∧ d (t + 1) j = m * d t j := trace_mul h.tr h.st t j

private theorem zero (h : StallSix z I o u v d) {j : Fin 4} (h0 : d 0 j = 0) (t : ℕ) :
    d t j = 0 := by
  induction t with
  | zero => exact h0
  | succ t ih =>
    obtain ⟨m, -, -, h1⟩ := h.mul t j
    rw [h1, ih, mul_zero]

private theorem ne (h : StallSix z I o u v d) {j : Fin 4} (h0 : d 0 j ≠ 0) (t : ℕ) : d t j ≠ 0 :=
  fun h1 => h0 (h.zr t j h1)

private theorem off (h : StallSix z I o u v d) {j : Fin 4} (h0 : d 0 j ≠ 0) (t : ℕ) :
    z t j ≠ stallPt o u v j 0 := ((h.st t).ne_target j).2 (h.ne h0 t)

private theorem fixed (h : StallSix z I o u v d) {j : Fin 4} {t : ℕ} (hs : z (t + 1) j = z t j) :
    d (t + 1) j = d t j := by
  rw [(h.st t).pt j, (h.st (t + 1)).pt j] at hs
  exact stallPt_inj (h.st t).1.ax o hs

private theorem anti (h : StallSix z I o u v d) (j : Fin 4) : Antitone fun t => |d t j| := by
  refine antitone_nat_of_succ_le fun t => ?_
  obtain ⟨m, m0, m1, h1⟩ := h.mul t j
  change |d (t + 1) j| ≤ |d t j|
  rw [h1, abs_mul, abs_of_nonneg m0]
  exact mul_le_of_le_one_left (abs_nonneg _) m1

private theorem near_iff (h : StallSix z I o u v d) (t : ℕ) (i : Fin 4) :
    SixNear (z t) i ↔ d t i ≠ 0 ∧ ∀ k, d t k ≠ 0 → |d t i| ≤ |d t k| := by
  have hu : 0 < ‖u‖ := norm_pos_iff.2 (h.st t).1.ax.1
  have hd : ∀ k, dist (z t k) (vertexTarget (z t) k) = |d t k| * ‖u‖ := fun k => by
    rw [(h.st t).target, (h.st t).pt k, stallPt_dist (h.st t).1.ax, sub_zero]
  unfold SixNear
  simp only [hd, (h.st t).at_iff, mul_le_mul_iff_left₀ hu, ne_eq]

/-- Two opposite robots are finished: the nearer one of the other two moves alone. -/
private theorem opp_go (h : StallSix z I o u v d) {j k : Fin 4} (ho : ∀ t, SixOpp (z t))
    (hr : ∀ i, i ≠ j → i ≠ k → d 0 i = 0) (hj : d 0 j ≠ 0) (hlt : |d 0 j| < |d 0 k|) : False := by
  have hrule : ∀ {t i w}, Way squareVocab (z t) i w →
      SixNear (z t) i ∧ FirstChange squareVocab (z t) i (vertexTarget (z t) i) w ∨
        ¬ SixNear (z t) i ∧ w = z t i := by
    intro t i w hw
    rcases h.way hw with ⟨-, hr⟩ | ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩
    · exact hr
    all_goals exact absurd (ho t) h1
  have hk : ∀ t, |d t j| < |d t k| → z (t + 1) k = z t k := fun t ht => by
    refine h.stays fun w hw => ?_
    rcases hrule hw with ⟨h1, -⟩ | ⟨-, h1⟩
    · exact absurd (((h.near_iff t k).1 h1).2 j (h.ne hj t)) (not_le.2 ht)
    · exact h1
  have hall : ∀ t, |d t j| < |d t k| := by
    intro t
    induction t with
    | zero => exact hlt
    | succ t ih =>
      rw [h.fixed (hk t ih)]
      exact (h.anti j (Nat.le_succ t)).trans_lt ih
  refine h.tr.to_change' (j := j) h.cl (h.off hj) (fun i hi t => ?_) fun s w hw => ?_
  · by_cases hik : i = k
    · subst hik; exact hk t (hall t)
    · refine h.tr.still ?_
      rw [(h.st t).pt i, h.zero (hr i hi hik) t]
  · have hn : SixNear (z s) j := (h.near_iff s j).2 ⟨h.ne hj s, fun i hi => by
      by_cases h1 : i = j
      · rw [h1]
      · by_cases h2 : i = k
        · rw [h2]; exact (hall s).le
        · exact absurd (h.zero (hr i h1 h2) s) hi⟩
    rcases hrule hw with ⟨-, h1⟩ | ⟨h1, -⟩
    · rwa [(h.st s).target] at h1
    · exact absurd hn h1

private theorem opp_pair (h : StallSix z I o u v d) {j k : Fin 4} (ho : ∀ t, SixOpp (z t))
    (hr : ∀ i, i ≠ j → i ≠ k → d 0 i = 0) (hj : d 0 j ≠ 0) (hk : d 0 k ≠ 0)
    (hne : |d 0 j| ≠ |d 0 k|) : False := by
  rcases hne.lt_or_gt with h1 | h1
  · exact h.opp_go ho hr hj h1
  · exact h.opp_go ho (fun i h2 h3 => hr i h3 h2) hk h1

/-- Opposite robots are finished. -/
private theorem opp (h : StallSix z I o u v d) (ho : SixOpp (z 0)) : False := by
  obtain ⟨s0, s1, s2, s3⟩ := h.sg 0
  obtain ⟨p1, p2, p3, p4⟩ := h.pairs 0
  have hs := (h.st 0).2.2
  unfold SixOpp at ho
  rw [(h.st 0).at_iff, (h.st 0).at_iff, (h.st 0).at_iff, (h.st 0).at_iff] at ho
  rcases ho with ⟨x, y⟩ | ⟨x, y⟩
  · refine h.opp_pair (j := 1) (k := 3) (fun t => Or.inl ?_) (fun i h1 h2 => ?_)
      (fun h' => p1 ⟨x, h'⟩) (fun h' => p2 ⟨y, h'⟩) fun h' => ?_
    · rw [(h.st t).at_iff, (h.st t).at_iff]; exact ⟨h.zero x t, h.zero y t⟩
    · rcases fin4_cases i with rfl | rfl | rfl | rfl
      · exact x
      · exact absurd rfl h1
      · exact y
      · exact absurd rfl h2
    · rw [abs_of_nonneg s1, abs_of_nonpos s3] at h'
      exact hs (by linarith)
  · refine h.opp_pair (j := 0) (k := 2) (fun t => Or.inr ?_) (fun i h1 h2 => ?_)
      (fun h' => p1 ⟨h', x⟩) (fun h' => p2 ⟨h', y⟩) fun h' => ?_
    · rw [(h.st t).at_iff, (h.st t).at_iff]; exact ⟨h.zero x t, h.zero y t⟩
    · rcases fin4_cases i with rfl | rfl | rfl | rfl
      · exact absurd rfl h1
      · exact x
      · exact absurd rfl h2
      · exact y
    · rw [abs_of_nonneg s0, abs_of_nonpos s2] at h'
      exact hs (by linarith)

/-- Only robot `0` is finished: robot `2` moves alone. -/
private theorem one_done (h : StallSix z I o u v d) (h0 : d 0 0 = 0) (h2 : d 0 2 ≠ 0) :
    False := by
  have hrule : ∀ {t i w}, Way squareVocab (z t) i w →
      i = 2 ∧ FirstChange squareVocab (z t) i (vertexTarget (z t) i) w ∨ i ≠ 2 ∧ w = z t i := by
    intro t i w hw
    have a0 : AtTarget (z t) 0 := ((h.st t).at_iff 0).2 (h.zero h0 t)
    rcases h.way hw with ⟨h1 | h1, -⟩ | ⟨-, -, h1⟩ | ⟨-, h1, -⟩ | ⟨-, h1, -⟩
    · exact absurd (((h.st t).at_iff 2).1 h1.2) (h.ne h2 t)
    · exact absurd ⟨h.zero h0 t, ((h.st t).at_iff 1).1 h1.1⟩ (h.pairs t).1
    · exact h1
    · exact absurd a0 h1
    · exact absurd a0 h1
  refine h.tr.to_change' (j := 2) h.cl (h.off h2) (fun i hi t => h.stays fun w hw => ?_)
    fun s w hw => ?_
  · rcases hrule hw with ⟨h1, -⟩ | ⟨-, h1⟩
    · exact absurd h1 hi
    · exact h1
  · rcases hrule hw with ⟨-, h1⟩ | ⟨h1, -⟩
    · rwa [(h.st s).target] at h1
    · exact absurd rfl h1

section Pair

variable (h : StallSix z I o u v d) (h0 : d 0 0 ≠ 0) (h1 : d 0 1 ≠ 0)
include h h0 h1

private theorem pair_way {t : ℕ} {j : Fin 4} {w : P} (hw : Way squareVocab (z t) j w) :
    (j = 0 ∨ j = 1) ∧ w = z t j ∨ j = 2 ∧ FlowPair squareVocab (z t) 2 3 w ∨
      j = 3 ∧ FlowPair squareVocab (z t) 3 2 w := by
  have a0 : ¬ AtTarget (z t) 0 := fun h' => h.ne h0 t (((h.st t).at_iff 0).1 h')
  have a1 : ¬ AtTarget (z t) 1 := fun h' => h.ne h1 t (((h.st t).at_iff 1).1 h')
  rcases h.way hw with ⟨h1 | h1, -⟩ | ⟨-, h1, -⟩ | ⟨-, -, h1, -⟩ | ⟨-, -, -, h1⟩
  · exact absurd h1.1 a0
  · exact absurd h1.1 a1
  · exact absurd h1 a0
  · exact absurd h1 a1
  · exact h1

private theorem still01 (t : ℕ) : z (t + 1) 0 = z t 0 ∧ z (t + 1) 1 = z t 1 := by
  constructor <;> refine h.stays fun w hw => ?_ <;>
    rcases h.pair_way h0 h1 hw with ⟨-, h2⟩ | ⟨h2, -⟩ | ⟨h2, -⟩ <;>
    first | exact h2 | exact absurd h2 (by decide)

private theorem const01 (t : ℕ) : d t 0 = d 0 0 ∧ d t 1 = d 0 1 := by
  induction t with
  | zero => exact ⟨rfl, rfl⟩
  | succ t ih =>
    obtain ⟨h2, h3⟩ := h.still01 h0 h1 t
    exact ⟨(h.fixed h2).trans ih.1, (h.fixed h3).trans ih.2⟩

omit h0 h1 in
private theorem free3 (t : ℕ) (p : P) : ¬ Obstacle squareVocab (z t) 3 p := fun h' =>
  six_free (h.st t).flip (h.flip.sg t) p ((re_obst (h.st t).label (h.st t).flip.label 2 p).2 h')

/-- Robot `2` moves alone when robot `3` is finished. -/
private theorem alone (h2 : d 0 2 ≠ 0) (h3 : d 0 3 = 0) : False := by
  refine h.tr.to_change' (j := 2) h.cl (h.off h2) (fun i hi t => ?_) fun s w hw => ?_
  · rcases fin4_cases i with rfl | rfl | rfl | rfl
    · exact (h.still01 h0 h1 t).1
    · exact (h.still01 h0 h1 t).2
    · exact absurd rfl hi
    · refine h.tr.still ?_
      rw [(h.st t).pt 3, h.zero h3 t]
  · have a3 : AtTarget (z s) 3 := ((h.st s).at_iff 3).2 (h.zero h3 s)
    rw [← (h.st s).target]
    rcases h.pair_way h0 h1 hw with ⟨h6 | h6, -⟩ | ⟨-, h6⟩ | ⟨h6, -⟩
    · exact absurd h6 (by decide)
    · exact absurd h6 (by decide)
    · rcases h6 with ⟨h6, -⟩ | ⟨-, -, h6⟩ | ⟨-, h7, -⟩
      · exact absurd (((h.st s).at_iff 2).1 h6) (h.ne h2 s)
      · exact h6
      · exact absurd a3 h7
    · exact absurd h6 (by decide)

section Free

variable (h2 : d 0 2 ≠ 0) (h3 : d 0 3 ≠ 0)
include h2 h3

private theorem free_way {t : ℕ} {w : P} (hw : Way squareVocab (z t) 2 w) :
    -d t 2 - d t 3 < d 0 0 + d 0 1 ∧ w = stallPt o u v 2 0 ∨
      d 0 0 + d 0 1 ≤ -d t 2 - d t 3 ∧ ∃ r, w = stallPt o u v 2 r ∧
        -r ≤ max ((d 0 0 + d 0 1) / 2) (d 0 0 + d 0 1 + d t 3) := by
  have a2 : ¬ AtTarget (z t) 2 := fun h' => h.ne h2 t (((h.st t).at_iff 2).1 h')
  have a3 : ¬ AtTarget (z t) 3 := fun h' => h.ne h3 t (((h.st t).at_iff 3).1 h')
  obtain ⟨s0, s1, s2, s3⟩ := h.sg t
  obtain ⟨c0, c1⟩ := h.const01 h0 h1 t
  rcases h.pair_way h0 h1 hw with ⟨h6 | h6, -⟩ | ⟨-, h6⟩ | ⟨h6, -⟩
  · exact absurd h6 (by decide)
  · exact absurd h6 (by decide)
  · rcases h6 with ⟨h6, -⟩ | ⟨-, h6, -⟩ | ⟨-, -, ⟨h6, -⟩ | ⟨-, h6, -⟩ | ⟨-, h6⟩⟩
    · exact absurd h6 a2
    · exact absurd h6 a3
    · exact absurd h6 (not_exists.2 (six_free (h.st t) (h.sg t)))
    · exact absurd h6 (not_exists.2 (h.free3 t))
    · unfold meetLevel at h6
      rw [(h.st t).excess, (h.st t).excess, (h.st t).excess, (h.st t).excess, abs_of_nonneg s0,
        abs_of_nonneg s1, abs_of_nonpos s2, abs_of_nonpos s3, c0, c1, sub_neg_eq_add,
        (h.st t).target] at h6
      have hd : d t 2 < 0 := lt_of_le_of_ne s2 (h.ne h2 t)
      rcases h6 with ⟨h6, h7⟩ | ⟨h6, ⟨-, h7⟩ | ⟨h7, h8⟩⟩
      · exact Or.inl ⟨by linarith, h7⟩
      · refine Or.inr ⟨by linarith, _, h7.trans (slide_pt (h.st t) 2 _), ?_⟩
        rw [abs_of_neg hd, div_mul_eq_mul_div, div_neg, mul_div_assoc, div_self hd.ne]
        simp
      · exact Or.inr ⟨by linarith, _, h8.trans ((h.st t).pt 2), h7⟩
  · exact absurd h6 (by decide)

private theorem free_ge (t : ℕ) : d 0 0 + d 0 1 < -d t 2 - d t 3 := by
  have mono : ∀ {s t : ℕ}, s ≤ t → -d t 2 ≤ -d s 2 ∧ -d t 3 ≤ -d s 3 := by
    intro s t hst
    have k2 : |d t 2| ≤ |d s 2| := h.anti 2 hst
    have k3 : |d t 3| ≤ |d s 3| := h.anti 3 hst
    rw [abs_of_nonpos (h.sg t).2.2.1, abs_of_nonpos (h.sg s).2.2.1] at k2
    rw [abs_of_nonpos (h.sg t).2.2.2, abs_of_nonpos (h.sg s).2.2.2] at k3
    exact ⟨k2, k3⟩
  by_contra hh
  obtain ⟨c0, c1⟩ := h.const01 h0 h1 t
  have hs := (h.st t).2.2
  have hlt : -d t 2 - d t 3 < d 0 0 + d 0 1 :=
    lt_of_le_of_ne (not_lt.1 hh) fun h' => hs (by linarith)
  refine h.tr.to_target (j := 2) (N := t) (fun t _ => h.off h2 t) fun s hst w hw => ?_
  rcases h.free_way h0 h1 h2 h3 hw with ⟨-, h4⟩ | ⟨h4, -⟩
  · exact h4
  · obtain ⟨m2, m3⟩ := mono hst
    linarith

/-- After a cycle robot `2` has done its half. -/
private theorem free_half : ∃ N, ∀ t ≥ N, -d t 2 ≤ (d 0 0 + d 0 1) / 2 := by
  have hge := h.free_ge h0 h1 h2 h3
  obtain ⟨M, -, hM⟩ := h.tr.idle 2 0
  obtain ⟨s, -, t, hst, -, hw, -⟩ := h.tr.cyc 2 M hM
  refine ⟨t, fun t' ht' => ?_⟩
  have k2 : |d t' 2| ≤ |d t 2| := h.anti 2 ht'
  have k3 : |d t 3| ≤ |d s 3| := h.anti 3 hst.le
  rw [abs_of_nonpos (h.sg t').2.2.1, abs_of_nonpos (h.sg t).2.2.1] at k2
  rw [abs_of_nonpos (h.sg t).2.2.2, abs_of_nonpos (h.sg s).2.2.2] at k3
  rcases h.free_way h0 h1 h2 h3 hw with ⟨h4, -⟩ | ⟨-, r, h4, h5⟩
  · linarith [hge s]
  · rw [(h.st t).pt 2] at h4
    rw [← stallPt_inj (h.st t).1.ax o h4] at h5
    rcases le_max_iff.1 h5 with h5 | h5
    · linarith
    · linarith [hge t]

end Free

end Pair

/-- The rule of class 6 cannot be run forever. -/
private theorem elim (h : StallSix z I o u v d) : False := by
  obtain ⟨p1, p2, p3, p4⟩ := h.pairs 0
  have ho : ¬ SixOpp (z 0) := h.opp
  unfold SixOpp at ho
  rw [(h.st 0).at_iff, (h.st 0).at_iff, (h.st 0).at_iff, (h.st 0).at_iff] at ho
  by_cases h0 : d 0 0 = 0
  · exact h.one_done h0 fun h' => ho (Or.inl ⟨h0, h'⟩)
  by_cases h1 : d 0 1 = 0
  · exact h.flip.one_done h1 fun h' => ho (Or.inr ⟨h1, h'⟩)
  by_cases h2 : d 0 2 = 0
  · exact h.flip.alone h1 h0 (fun h' => p2 ⟨h2, h'⟩) h2
  by_cases h3 : d 0 3 = 0
  · exact h.alone h0 h1 h2 h3
  obtain ⟨N, hN⟩ := h.free_half h0 h1 h2 h3
  obtain ⟨M, hM⟩ := h.flip.free_half h1 h0 h3 h2
  have k1 := hN (max N M) (le_max_left _ _)
  have k2 : -d (max N M) 3 ≤ (d 0 1 + d 0 0) / 2 := hM (max N M) (le_max_right _ _)
  linarith [h.free_ge h0 h1 h2 h3 (max N M)]

end StallSix

/-- **Flowing, progress.** No fair run stays in class 6. -/
theorem squareVocab_noStall_six : NoStallAt squareVocab 6 := by
  intro act r hg hf T hk
  obtain ⟨σ, hl⟩ : FitsClass 6 (r.pos T) := by
    have := (classOf_valid (hg.2.1 T)).2.2
    rwa [show classOf (r.pos T) = 6 from hk T le_rfl] at this
  obtain ⟨o, u, v, d, hd⟩ := stall_exists hl.1
  obtain ⟨z, I, h1, h2⟩ := trace_of_run hg hf hk σ (fun j => stallPt o u v j 0)
    (fun z => ∃ d, StallSc z o u v d ∧ StallSign d) ⟨d, hd, hd.six_signs hl⟩ (by
      rintro z j p q ⟨d, h1, h2⟩ hc hp hq hc'
      obtain ⟨w, hw, hpw⟩ := held_way (by omega) (by omega) (by omega) hp
      have hqw : q ∈ segment ℝ (z j) w :=
        (convex_segment _ _).segment_subset (left_mem_segment ℝ _ _) hpw hq
      obtain ⟨k1, k2⟩ := flow_shape h1 (six_way h1 h2 hc hw)
      obtain ⟨hq', m, m0, m1, h3⟩ := h1.step (by omega) k1 hqw (by omega) k2
      refine ⟨⟨_, h3, ?_⟩, hq'⟩
      obtain ⟨s0, s1, s2, s3⟩ := h2
      unfold StallSign
      rcases fin4_cases j with rfl | rfl | rfl | rfl <;>
        simp only [Function.update_self, ne_eq, Fin.reduceEq, not_false_eq_true,
          Function.update_of_ne]
      · exact ⟨mul_nonneg m0 s0, s1, s2, s3⟩
      · exact ⟨s0, mul_nonneg m0 s1, s2, s3⟩
      · exact ⟨s0, s1, mul_nonpos_of_nonneg_of_nonpos m0 s2, s3⟩
      · exact ⟨s0, s1, s2, mul_nonpos_of_nonneg_of_nonpos m0 s3⟩)
  choose d' h3 using fun t => (h2 t).1
  obtain ⟨U, hU⟩ := trace_settle h1 fun t => (h3 t).1
  exact StallSix.elim (z := fun t => z (U + t)) (d := fun t => d' (U + t))
    ⟨h1.shift U, fun t => (h3 _).1, fun t => (h3 _).2, fun t => (h2 _).2, fun t j => (hU t j).1⟩

/-! ## Class 5: Scissors -/

/-- A trace in class 5, in coordinates, from a time on after which no robot arrives at its target
any more and no external robot becomes internal any more. -/
structure StallFive (z : ℕ → Config 4) (I : ℕ → Fin 4 → Prop) (o u v : P) (a b c e : ℕ → ℝ) :
    Prop where
  tr : StallTrace z I (fun j => stallPt o u v j 0)
  st : ∀ t, FiveState (z t) o u v (a t) (b t) (c t) (e t)
  zr : ∀ t, (a t = 0 → a 0 = 0) ∧ (b t = 0 → b 0 = 0) ∧ (c t = 0 → c 0 = 0) ∧
    (e t = 0 → e 0 = 0)
  ex : ∀ t, (1 ≤ a 0 → 1 ≤ a t) ∧ (1 ≤ b 0 → 1 ≤ b t) ∧ (1 ≤ c 0 → 1 ≤ c t) ∧
    (1 ≤ e 0 → 1 ≤ e t)

/-- In class 5 the waypoints can be read in any admissible labelling. -/
private theorem five_way {z : Config 4} (hz : LabelledClass 5 z) (hc : classOf z = 5) {j : Fin 4}
    {w : P} (hw : Way squareVocab z j w) : ScissorsRule squareVocab z j w := by
  rcases hw with ⟨h1, -⟩ | ⟨-, e, hl, hr⟩
  · exact absurd (hc.symm.trans h1) (by norm_num)
  · change LabelledClass (classOf z) _ at hl
    change LabelledRule _ (classOf z) _ _ _ at hr
    rw [hc] at hl hr
    have := re_rule hz.1 hl.1 _ _ hr
    rwa [Equiv.apply_symm_apply] at this

/-- With three unfinished robots there is no `SweepCarry`. -/
private theorem no_sweep {z : Config 4} {i j k l : Fin 4} {p : P} (hij : i ≠ j) (hik : i ≠ k)
    (hjk : j ≠ k) (hi : ¬ AtTarget z i) (hj : ¬ AtTarget z j) (hk : ¬ AtTarget z k) :
    ¬ SweepCarry squareVocab z l p := by
  rintro ⟨-, m, -, h, -⟩
  have a1 : i = l ∨ i = m := by by_contra hh; push Not at hh; exact hi (h i hh.1 hh.2)
  have a2 : j = l ∨ j = m := by by_contra hh; push Not at hh; exact hj (h j hh.1 hh.2)
  have a3 : k = l ∨ k = m := by by_contra hh; push Not at hh; exact hk (h k hh.1 hh.2)
  omega

namespace StallFive

variable {z : ℕ → Config 4} {I : ℕ → Fin 4 → Prop} {o u v : P} {a b c e : ℕ → ℝ}

private theorem flip (h : StallFive z I o u v a b c e) :
    StallFive (fun t => z t ∘ fiveS) (fun t j => I t (fiveS j)) o (-v) (-u) b a e c where
  tr := by
    have h' := h.tr.relabel fiveS
    have : ((fun j => stallPt o u v j 0) ∘ fiveS) = fun j => stallPt o (-v) (-u) j 0 := by
      obtain ⟨s0, s1, s2, s3⟩ := s_vals
      funext j
      rcases fin4_cases j with rfl | rfl | rfl | rfl <;>
        simp only [Function.comp, s0, s1, s2, s3] <;> simp [stallPt, fivePt]
    rwa [this] at h'
  st := fun t => st_s (h.st t)
  zr := fun t => ⟨(h.zr t).2.1, (h.zr t).1, (h.zr t).2.2.2, (h.zr t).2.2.1⟩
  ex := fun t => ⟨(h.ex t).2.1, (h.ex t).1, (h.ex t).2.2.2, (h.ex t).2.2.1⟩

private theorem half (h : StallFive z I o u v a b c e) :
    StallFive (fun t => z t ∘ fiveR) (fun t j => I t (fiveR j)) o (-u) (-v) c e a b where
  tr := by
    have h' := h.tr.relabel fiveR
    have : ((fun j => stallPt o u v j 0) ∘ fiveR) = fun j => stallPt o (-u) (-v) j 0 := by
      obtain ⟨s0, s1, s2, s3⟩ := r_vals
      funext j
      rcases fin4_cases j with rfl | rfl | rfl | rfl <;>
        simp only [Function.comp, s0, s1, s2, s3] <;> simp [stallPt, fivePt]
    rwa [this] at h'
  st := fun t => st_r (h.st t)
  zr := fun t => ⟨(h.zr t).2.2.1, (h.zr t).2.2.2, (h.zr t).1, (h.zr t).2.1⟩
  ex := fun t => ⟨(h.ex t).2.2.1, (h.ex t).2.2.2, (h.ex t).1, (h.ex t).2.1⟩

private theorem sc (h : StallFive z I o u v a b c e) (t : ℕ) :
    StallSc (z t) o u v ![a t, b t, c t, e t] := by
  obtain ⟨h1, h2, -, h3, h4, -⟩ := h.st t
  exact ⟨h1, h2, by simp only [Matrix.cons_val]; linarith⟩

private theorem anti0 (h : StallFive z I o u v a b c e) : Antitone a := by
  refine antitone_nat_of_succ_le fun t => ?_
  have h1 := h.tr.seg t 0
  rw [(h.st t).1.h0, (h.st (t + 1)).1.h0] at h1
  change _ ∈ segment ℝ _ (fivePt o u v 0 (-1)) at h1
  rw [seg_x (h.st t).2.2.1.1] at h1
  obtain ⟨s, -, h2, h3⟩ := h1
  rw [fivePt_inj (h.st t).1.ax.1 h3]; exact h2

private theorem const0 (h : StallFive z I o u v a b c e) (hs : ∀ t, z (t + 1) 0 = z t 0) :
    ∀ t, a t = a 0 := by
  intro t
  have := const_from (N := 0) (fun t _ => hs t) t (Nat.zero_le t)
  rw [(h.st t).1.h0, (h.st 0).1.h0] at this
  exact fivePt_inj (h.st t).1.ax.1 this

private theorem way (h : StallFive z I o u v a b c e) {t : ℕ} {j : Fin 4} {w : P}
    (hw : Way squareVocab (z t) j w) : ScissorsRule squareVocab (z t) j w :=
  five_way (st_class (h.st t)).2 (st_class (h.st t)).1 hw

/-- External robots wait while two of them wait for an unfinished internal robot. -/
private theorem ext_still (h : StallFive z I o u v a b c e) {t : ℕ} {i j k : Fin 4} (hij : i ≠ j)
    (hik : i ≠ k) (hjk : j ≠ k) (hi : 1 ≤ excess (z t) i) (hj : 1 ≤ excess (z t) j)
    (hk : excess (z t) k < 1) (hk0 : ¬ AtTarget (z t) k) : z (t + 1) i = z t i := by
  refine h.tr.stay t i fun p hp => ?_
  have hat : ∀ m, 1 ≤ excess (z t) m → ¬ AtTarget (z t) m := fun m hm h' => by
    rw [(h.sc t).excess, ((h.sc t).at_iff m).1 h', abs_zero] at hm
    linarith
  rcases (held_five_iff (st_class (h.st t)).2 (st_class (h.st t)).1 i p).1 hp with ⟨w, hw, hpw⟩ | hp
  · have : w = z t i := by
      rcases hw with ⟨h1, -⟩ | ⟨-, h1, -⟩ | ⟨-, -, ⟨h1, -⟩ | ⟨-, h1⟩ | ⟨h1, -⟩⟩
      · exact absurd h1 (two_ext hij hi hj)
      · exact absurd (h1 k hk) hk0
      · exact absurd (h1 i) (not_lt.2 hi)
      · exact h1
      · exact absurd h1 (not_lt.2 hi)
    rw [this, segment_same] at hpw
    exact hpw
  · exact absurd hp (no_sweep hij hik hjk (hat i hi) (hat j hj) hk0)

private theorem ne0 (h : StallFive z I o u v a b c e) (ha : a 0 ≠ 0) (t : ℕ) :
    z t 0 ≠ stallPt o u v 0 0 :=
  ((h.sc t).ne_target 0).2 fun h0 => ha ((h.zr t).1 h0)

private theorem zero_still (h : StallFive z I o u v a b c e) (ha : a 0 = 0) (t : ℕ) :
    a t = 0 ∧ z (t + 1) 0 = z t 0 := by
  have h1 : a t = 0 := le_antisymm (ha ▸ h.anti0 (Nat.zero_le t)) (h.st t).2.2.1.1
  refine ⟨h1, h.tr.still ?_⟩
  rw [(h.sc t).pt 0]
  simp [h1]

/-- A single external robot, or an unfinished robot when no robot is external, arrives. -/
private theorem one_goes (h : StallFive z I o u v a b c e) (hb : b 0 < 1) (hc : c 0 < 1)
    (he : e 0 < 1) (ha : a 0 ≠ 0) : False := by
  have hb' : ∀ t, b t < 1 := fun t => (h.flip.anti0 (Nat.zero_le t)).trans_lt hb
  have hc' : ∀ t, c t < 1 := fun t => (h.half.anti0 (Nat.zero_le t)).trans_lt hc
  have he' : ∀ t, e t < 1 := fun t => (h.flip.half.anti0 (Nat.zero_le t)).trans_lt he
  refine h.tr.to_target (j := 0) (N := 0) (fun t _ => h.ne0 ha t) fun s _ w hw => ?_
  obtain ⟨⟨x0, x1, x2, x3⟩, ⟨y0, -⟩, t0, -⟩ := st_facts (h.st s)
  have hZ : vertexTarget (z s) 0 = stallPt o u v 0 0 := t0
  rw [← hZ]
  have hoth : ∀ k, k ≠ 0 → excess (z s) k < 1 := by
    intro k hk
    rcases fin_ne0 hk with rfl | rfl | rfl
    · rw [x1]; exact hb' s
    · rw [x2]; exact hc' s
    · rw [x3]; exact he' s
  rcases h.way hw with ⟨hu, ⟨-, h2⟩ | ⟨h1, h2⟩⟩ | ⟨h1, hf, ⟨-, h2⟩ | ⟨h3, -⟩⟩ |
    ⟨h1, -, ⟨-, h2⟩ | ⟨h3, -⟩ | ⟨-, j, -, -, h3, -⟩⟩
  · exact h2
  · obtain ⟨k, hk, -⟩ := hu
    have hk0 : k = 0 := by by_contra hne; exact absurd (hoth k hne) (not_lt.2 hk)
    subst hk0
    exact absurd h1 (not_lt.2 hk)
  · exact h2
  · exact absurd ((h.zr s).1 (y0.1 (hf 0 h3))) ha
  · exact h2
  · exact absurd ⟨0, h3, fun k hk => by
      by_contra hne; exact absurd (hoth k hne) (not_lt.2 hk)⟩ h1
  · obtain ⟨k, k1, k2⟩ : ∃ k : Fin 4, k ≠ 0 ∧ k ≠ j :=
      (by decide : ∀ j : Fin 4, ∃ k : Fin 4, k ≠ 0 ∧ k ≠ j) j
    exact absurd (hoth k k1) (not_lt.2 (h3 k k1 k2))

/-- Two external robots whose partners are finished arrive. -/
private theorem two_go (h : StallFive z I o u v a b c e) (ha : a 0 = 0) (he : e 0 = 0)
    (hb : 1 ≤ b 0) (hc : 1 ≤ c 0) : False := by
  refine h.tr.to_target (j := 1) (N := 0) (fun t _ => ?_) fun s _ w hw => ?_
  · refine ((h.sc t).ne_target 1).2 fun h0 => ?_
    change b t = 0 at h0
    linarith [(h.ex t).2.1 hb]
  obtain ⟨⟨x0, x1, x2, x3⟩, ⟨y0, -, -, y3⟩, -, t1, -⟩ := st_facts (h.st s)
  have hZ : vertexTarget (z s) 1 = stallPt o u v 1 0 := by rw [t1]; simp [stallPt]
  rw [← hZ]
  have e1 : 1 ≤ excess (z s) 1 := by rw [x1]; exact (h.ex s).2.1 hb
  have e2 : 1 ≤ excess (z s) 2 := by rw [x2]; exact (h.ex s).2.2.1 hc
  have hf : ∀ k, excess (z s) k < 1 → AtTarget (z s) k := by
    intro k hk
    rcases fin4_cases k with rfl | rfl | rfl | rfl
    · exact y0.2 (h.zero_still ha s).1
    · exact absurd hk (not_lt.2 e1)
    · exact absurd hk (not_lt.2 e2)
    · exact y3.2 (h.flip.half.zero_still he s).1
  rcases h.way hw with ⟨h1, -⟩ | ⟨-, -, ⟨-, h2⟩ | ⟨h3, -⟩⟩ | ⟨-, h2, -⟩
  · exact absurd h1 (two_ext (by decide) e1 e2)
  · exact h2
  · exact absurd h3 (not_lt.2 e1)
  · exact absurd hf h2

/-! ### Two adjacent internal robots -/

section Adjacent

variable (h : StallFive z I o u v a b c e) (ha : a 0 ≠ 0) (ha1 : a 0 < 1) (he1 : e 0 < 1)
  (hb : 1 ≤ b 0) (hc : 1 ≤ c 0)
include h ha ha1 he1 hb hc

private theorem adj_ext (t : ℕ) : 1 ≤ excess (z t) 1 ∧ 1 ≤ excess (z t) 2 ∧
    excess (z t) 0 < 1 ∧ excess (z t) 3 < 1 ∧ ¬ AtTarget (z t) 0 := by
  obtain ⟨⟨x0, x1, x2, x3⟩, ⟨y0, -⟩, -⟩ := st_facts (h.st t)
  rw [x0, x1, x2, x3, y0]
  exact ⟨(h.ex t).2.1 hb, (h.ex t).2.2.1 hc, (h.anti0 (Nat.zero_le t)).trans_lt ha1,
    (h.flip.half.anti0 (Nat.zero_le t)).trans_lt he1, fun h0 => ha ((h.zr t).1 h0)⟩

private theorem adj_still (t : ℕ) : z (t + 1) 1 = z t 1 ∧ z (t + 1) 2 = z t 2 := by
  obtain ⟨x1, x2, x0, -, y0⟩ := h.adj_ext ha ha1 he1 hb hc t
  exact ⟨h.ext_still (j := 2) (k := 0) (by decide) (by decide) (by decide) x1 x2 x0 y0,
    h.ext_still (j := 1) (k := 0) (by decide) (by decide) (by decide) x2 x1 x0 y0⟩

/-- The rule of robot `0`. -/
private theorem adj_rule {t : ℕ} {w : P} (hw : Way squareVocab (z t) 0 w) :
    AtTarget (z t) 3 ∧ FirstChange squareVocab (z t) 0 (vertexTarget (z t) 0) w ∨
      ¬ AtTarget (z t) 3 ∧ (w = vertexTarget (z t) 0 ∨
        ∃ p, Obstacle squareVocab (z t) 0 p ∧ w = midpoint ℝ (z t 0) p) := by
  obtain ⟨x1, x2, x0, x3, y0⟩ := h.adj_ext ha ha1 he1 hb hc t
  rcases h.way hw with ⟨h1, -⟩ | ⟨-, h1, -⟩ |
    ⟨-, -, ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨-, j, h1, h2, h3, h4⟩⟩
  · exact absurd h1 (two_ext (by decide) x1 x2)
  · exact absurd (h1 0 x0) y0
  · exact absurd (h1 1) (not_lt.2 x1)
  · exact absurd x0 (not_lt.2 h1)
  · have hj : j = 3 := by
      by_contra hne
      exact absurd x3 (not_lt.2 (h3 3 (by decide) (Ne.symm hne)))
    subst hj
    rcases h4 with ⟨h4, -⟩ | ⟨-, h4 | ⟨h4, -, h5⟩ | ⟨h4, p, h5, -, h6⟩⟩
    · exact absurd h4 (by decide)
    · exact Or.inl h4
    · exact Or.inr ⟨h4, Or.inl h5⟩
    · exact Or.inr ⟨h4, Or.inr ⟨p, h5, h6⟩⟩

/-- The partner is finished: robot `0` moves alone. -/
private theorem adj_alone (he : e 0 = 0) : False := by
  have hst := h.adj_still ha ha1 he1 hb hc
  have h3 := h.flip.half.zero_still he
  refine h.tr.to_change' (j := 0) (fun t => (st_class (h.st t)).1) (h.ne0 ha) (fun i hi t => ?_)
    fun s w hw => ?_
  · rcases fin_ne0 hi with rfl | rfl | rfl
    · exact (hst t).1
    · exact (hst t).2
    · exact (h3 t).2
  · have y3 : AtTarget (z s) 3 := (st_facts (h.st s)).2.1.2.2.2.2 (h3 s).1
    rcases h.adj_rule ha ha1 he1 hb hc hw with ⟨-, h4⟩ | ⟨h4, -⟩
    · rwa [(h.sc s).target 0] at h4
    · exact absurd y3 h4

/-- Each late cycle of robot `0` halves its turn with respect to robots `2` and `3`. -/
private theorem adj_half (he : e 0 ≠ 0) (N : ℕ) : ∃ s ≥ N, ∃ t > s,
    2 * (2 - c 0 + a t - e s * (a t + c 0)) = 2 - c 0 + a s - e s * (a s + c 0) := by
  obtain ⟨M, h1, h2⟩ := h.tr.idle 0 N
  obtain ⟨s, h3, t, h4, -, h5, -⟩ := h.tr.cyc 0 M h2
  refine ⟨s, by omega, t, h4, ?_⟩
  have hcs : c s = c 0 := h.half.const0 (fun t => (h.adj_still ha ha1 he1 hb hc t).2) s
  have y3 : ¬ AtTarget (z s) 3 := fun h' =>
    he ((h.zr s).2.2.2 ((st_facts (h.st s)).2.1.2.2.2.1 h'))
  rcases h.adj_rule ha ha1 he1 hb hc h5 with ⟨h6, -⟩ | ⟨-, h6 | ⟨p, h6, h7⟩⟩
  · exact absurd h6 y3
  · rw [(h.sc s).target 0] at h6
    exact absurd h6 (h.ne0 ha t)
  · have hp : p ∈ pathway (z s) 0 := by
      rcases h6 with h6 | h6
      · exact h6.1
      · exact h6.1
    obtain ⟨x, x0, x1, rfl⟩ := (path_zero (h.st s) p).1 hp
    have h8 := (obst_iff (h.st s) x0 x1).1 h6
    rw [(h.st s).1.h0, mid_x, (h.st t).1.h0] at h7
    have h9 := fivePt_inj (h.st s).1.ax.1 h7
    rw [hcs] at h8
    rw [h9]
    linear_combination h8

end Adjacent

private theorem anti_lim {f : ℕ → ℝ} (hf : Antitone f) (h0 : ∀ t, 0 ≤ f t) :
    ∃ l, 0 ≤ l ∧ (∀ t, l ≤ f t) ∧ Filter.Tendsto f Filter.atTop (nhds l) := by
  have hb : BddBelow (Set.range f) := ⟨0, by rintro _ ⟨t, rfl⟩; exact h0 t⟩
  exact ⟨_, le_ciInf h0, fun t => ciInf_le hb t, tendsto_atTop_ciInf hf hb⟩

/-- A turn that is halved again and again tends to zero. -/
private theorem half_lim {f g : ℕ → ℝ} {l m c : ℝ} (hf : Filter.Tendsto f Filter.atTop (nhds l))
    (hg : Filter.Tendsto g Filter.atTop (nhds m))
    (h : ∀ N : ℕ, ∃ s ≥ N, ∃ t > s,
      2 * (2 - c + f t - g s * (f t + c)) = 2 - c + f s - g s * (f s + c)) :
    2 - c + l - m * (l + c) = 0 := by
  choose s hs t ht hst using h
  have hs' : Filter.Tendsto s Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_mono hs Filter.tendsto_id
  have ht' : Filter.Tendsto t Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_mono (fun N => (hs N).trans (ht N).le) Filter.tendsto_id
  have f1 := hf.comp hs'
  have f2 := hf.comp ht'
  have g1 := hg.comp hs'
  have k1 := ((f2.const_add (2 - c)).sub (g1.mul (f2.add_const c))).const_mul 2
  have k2 := (f1.const_add (2 - c)).sub (g1.mul (f1.add_const c))
  have := tendsto_nhds_unique k1 (k2.congr fun N => (hst N).symm)
  linarith

/-- Two adjacent internal robots, both unfinished: their halvings cannot go on. -/
private theorem adj_both (h : StallFive z I o u v a b c e) (ha : a 0 ≠ 0) (he : e 0 ≠ 0)
    (ha1 : a 0 < 1) (he1 : e 0 < 1) (hb : 1 ≤ b 0) (hc : 1 ≤ c 0) : False := by
  have h' := h.flip.half
  obtain ⟨l, l0, l1, l2⟩ := anti_lim h.anti0 fun t => (h.st t).2.2.1.1
  obtain ⟨m, m0, m1, m2⟩ := anti_lim h'.anti0 fun t => (h.st t).2.2.1.2.2.2
  have k1 := half_lim l2 m2 (h.adj_half ha ha1 he1 hb hc he)
  have k2 := half_lim m2 l2 (h'.adj_half he he1 ha1 hc hb ha)
  obtain ⟨g0, -, -, g3⟩ := (h.st 0).2.1
  have da := sub_nonneg.2 (l1 0)
  have de := sub_nonneg.2 (m1 0)
  nlinarith [mul_nonneg da de, mul_nonneg da m0, mul_nonneg de l0,
    mul_nonneg da (sub_nonneg.2 hb), mul_nonneg de (sub_nonneg.2 hc)]

/-! ### Two opposite internal robots -/

section Opposite

variable (h : StallFive z I o u v a b c e) (ha1 : a 0 < 1) (hc1 : c 0 < 1)
  (hb : 1 ≤ b 0) (he : 1 ≤ e 0)
include h ha1 hc1 hb he

private theorem opp_ext (t : ℕ) : 1 ≤ excess (z t) 1 ∧ 1 ≤ excess (z t) 3 ∧
    excess (z t) 0 < 1 ∧ excess (z t) 2 < 1 := by
  obtain ⟨⟨x0, x1, x2, x3⟩, -⟩ := st_facts (h.st t)
  rw [x0, x1, x2, x3]
  exact ⟨(h.ex t).2.1 hb, (h.ex t).2.2.2 he, (h.anti0 (Nat.zero_le t)).trans_lt ha1,
    (h.half.anti0 (Nat.zero_le t)).trans_lt hc1⟩

private theorem opp_still (hac : a 0 ≠ 0 ∨ c 0 ≠ 0) (t : ℕ) :
    z (t + 1) 1 = z t 1 ∧ z (t + 1) 3 = z t 3 := by
  obtain ⟨x1, x3, x0, x2⟩ := h.opp_ext ha1 hc1 hb he t
  obtain ⟨-, ⟨y0, -, y2, -⟩, -⟩ := st_facts (h.st t)
  rcases hac with ha | hc
  · have y : ¬ AtTarget (z t) 0 := fun h' => ha ((h.zr t).1 (y0.1 h'))
    exact ⟨h.ext_still (j := 3) (k := 0) (by decide) (by decide) (by decide) x1 x3 x0 y,
      h.ext_still (j := 1) (k := 0) (by decide) (by decide) (by decide) x3 x1 x0 y⟩
  · have y : ¬ AtTarget (z t) 2 := fun h' => hc ((h.zr t).2.2.1 (y2.1 h'))
    exact ⟨h.ext_still (j := 3) (k := 2) (by decide) (by decide) (by decide) x1 x3 x2 y,
      h.ext_still (j := 1) (k := 2) (by decide) (by decide) (by decide) x3 x1 x2 y⟩

private theorem opp_rule (ha : a 0 ≠ 0) {t : ℕ} {w : P}
    (hw : ScissorsRule squareVocab (z t) 0 w) : HexPair squareVocab (z t) 0 2 1 3 w := by
  obtain ⟨x1, x3, x0, x2⟩ := h.opp_ext ha1 hc1 hb he t
  have y0 : ¬ AtTarget (z t) 0 := fun h' =>
    ha ((h.zr t).1 ((st_facts (h.st t)).2.1.1.1 h'))
  rcases hw with ⟨h1, -⟩ | ⟨-, h1, -⟩ |
    ⟨-, -, ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨-, j, h1, h2, h3, h4⟩⟩
  · exact absurd h1 (two_ext (by decide) x1 x3)
  · exact absurd (h1 0 x0) y0
  · exact absurd (h1 1) (not_lt.2 x1)
  · exact absurd x0 (not_lt.2 h1)
  · have hj : j = 2 := by
      by_contra hne
      exact absurd x2 (not_lt.2 (h3 2 (by decide) (Ne.symm hne)))
    subst hj
    rcases h4 with ⟨-, h4⟩ | ⟨h4, -⟩
    · exact h4
    · exact absurd (by decide) h4

/-- From an idle time on, robot `0` gets into the hexagon of `1` and `3`. -/
private theorem opp_enter (ha : a 0 ≠ 0) (N : ℕ) : ∃ M ≥ N, I M 0 ∧
    InThin (z M 1) (z M 3) (z M 0) := by
  have hst := h.opp_still ha1 hc1 hb he (Or.inl ha)
  obtain ⟨M, h1, h2⟩ := h.tr.idle 0 N
  by_cases hM : InThin (z M 1) (z M 3) (z M 0)
  · exact ⟨M, h1, h2, hM⟩
  obtain ⟨s, h3, t, h4, h5, h6, h7⟩ := h.tr.cyc 0 M h2
  have e1 : ∀ s ≥ M, z s 1 = z M 1 := const_from fun t _ => (hst t).1
  have e3 : ∀ s ≥ M, z s 3 = z M 3 := const_from fun t _ => (hst t).2
  refine ⟨t, by omega, h7, ?_⟩
  have hs : ¬ InThin (z s 1) (z s 3) (z s 0) := by rw [e1 s h3, e3 s h3, h5]; exact hM
  rcases h.opp_rule ha1 hc1 hb he ha (h.way h6) with ⟨-, -, -, h8 | h8⟩ | ⟨h8, -⟩ | ⟨h8, -⟩
  · rw [(h.sc s).target 0] at h8
    exact absurd h8 (h.ne0 ha t)
  · change InThin (z s 1) (z s 3) (z t 0) at h8
    rwa [e1 s h3, e3 s h3, ← e1 t (by omega), ← e3 t (by omega)] at h8
  · exact absurd h8 hs
  · exact absurd h8 hs

/-- The partner is finished: robot `0` moves alone. -/
private theorem opp_alone (ha : a 0 ≠ 0) (hc : c 0 = 0) : False := by
  have hst := h.opp_still ha1 hc1 hb he (Or.inl ha)
  have h2 := h.half.zero_still hc
  obtain ⟨M, -, hM, hin⟩ := h.opp_enter ha1 hc1 hb he ha 0
  refine h.tr.to_change (j := 0) hM (fun t => (st_class (h.st t)).1) (fun t _ => h.ne0 ha t)
    (fun i hi t _ => ?_) fun s hs h0 w hw => ?_
  · rcases fin_ne0 hi with rfl | rfl | rfl
    · exact (hst t).1
    · exact (h2 t).2
    · exact (hst t).2
  · have hin' : InThin (z s 1) (z s 3) (z s 0) := by
      rw [const_from (fun t _ => (hst t).1) s hs, const_from (fun t _ => (hst t).2) s hs, h0]
      exact hin
    have y2 : AtTarget (z s) 2 := (st_facts (h.st s)).2.1.2.2.1.2 (h2 s).1
    rcases h.opp_rule ha1 hc1 hb he ha (h.way hw) with ⟨h8, -⟩ | ⟨-, -, h8⟩ | ⟨-, h8, -⟩
    · exact absurd hin' h8
    · rwa [(h.sc s).target 0] at h8
    · exact absurd y2 h8

/-- Inside the hexagon robot `0` waits for its unfinished partner. -/
private theorem opp_wait (ha : a 0 ≠ 0) (hc : c 0 ≠ 0) :
    ∃ M, ∀ t ≥ M, InThin (z t 1) (z t 3) (z t 0) := by
  have hst := h.opp_still ha1 hc1 hb he (Or.inl ha)
  obtain ⟨M, -, -, hin⟩ := h.opp_enter ha1 hc1 hb he ha 0
  refine ⟨M, fun t ht => ?_⟩
  induction t, ht using Nat.le_induction with
  | base => exact hin
  | succ t ht ih =>
    have h0 : z (t + 1) 0 = z t 0 := by
      refine h.tr.stay t 0 fun p hp => ?_
      obtain ⟨x1, x3, -, -⟩ := h.opp_ext ha1 hc1 hb he t
      obtain ⟨⟨-, x1', -, x3'⟩, ⟨y0, y1, y2, y3⟩, -⟩ := st_facts (h.st t)
      have y0' : ¬ AtTarget (z t) 0 := fun h' => ha ((h.zr t).1 (y0.1 h'))
      have y1' : ¬ AtTarget (z t) 1 := fun h' => by
        rw [x1', y1.1 h'] at x1; linarith
      have y2' : ¬ AtTarget (z t) 2 := fun h' => hc ((h.zr t).2.2.1 (y2.1 h'))
      rcases (held_five_iff (st_class (h.st t)).2 (st_class (h.st t)).1 0 p).1 hp with
        ⟨w, hw, hpw⟩ | hp
      · rcases h.opp_rule ha1 hc1 hb he ha hw with ⟨h8, -⟩ | ⟨-, h8, -⟩ | ⟨-, -, h8⟩
        · exact absurd ih h8
        · exact absurd h8 y2'
        · rw [h8, segment_same] at hpw
          exact hpw
      · exact absurd hp (no_sweep (by decide) (by decide) (by decide) y0' y1' y2')
    rw [(hst t).1, (hst t).2, h0]
    exact ih

end Opposite

/-- Two opposite internal robots cannot go on. -/
private theorem opp (h : StallFive z I o u v a b c e) (ha1 : a 0 < 1) (hc1 : c 0 < 1)
    (hb : 1 ≤ b 0) (he : 1 ≤ e 0) : False := by
  by_cases ha : a 0 = 0
  · refine h.half.opp_alone hc1 ha1 he hb (fun hc => ?_) ha
    have := (h.st 0).2.2.2.1
    linarith
  by_cases hc : c 0 = 0
  · exact h.opp_alone ha1 hc1 hb he ha hc
  obtain ⟨M, hM⟩ := h.opp_wait ha1 hc1 hb he ha hc
  obtain ⟨M', hM'⟩ := h.half.opp_wait hc1 ha1 he hb hc ha
  have h0 := hM (max M M') (le_max_left _ _)
  have h2 : InThin (z (max M M') 3) (z (max M M') 1) (z (max M M') 2) :=
    hM' (max M M') (le_max_right _ _)
  rw [thin_swap] at h2
  have hs := h.st (max M M')
  exact hs.2.2.2.2.2 (fits_diag hs.1 hs.2.1 h0 h2)

private theorem adjacent (h : StallFive z I o u v a b c e) (ha1 : a 0 < 1) (he1 : e 0 < 1)
    (hb : 1 ≤ b 0) (hc : 1 ≤ c 0) : False := by
  by_cases ha : a 0 = 0
  · by_cases he : e 0 = 0
    · exact h.two_go ha he hb hc
    · exact h.flip.half.adj_alone he he1 ha1 hc hb ha
  · by_cases he : e 0 = 0
    · exact h.adj_alone ha ha1 he1 hb hc he
    · exact h.adj_both ha he ha1 he1 hb hc

/-- The rule of class 5 cannot be run forever. -/
private theorem elim (h : StallFive z I o u v a b c e) : False := by
  obtain ⟨-, hg, hn, hac, hbe, -⟩ := h.st 0
  obtain ⟨g1, g2⟩ := good_ext hg hn
  rcases lt_or_ge (a 0) 1 with ha | ha
  · rcases lt_or_ge (b 0) 1 with hb | hb
    · rcases lt_or_ge (c 0) 1 with hc | hc
      · rcases lt_or_ge (e 0) 1 with he | he
        · by_cases ha0 : a 0 = 0
          · exact h.half.one_goes he ha hb (by linarith)
          · exact h.one_goes hb hc he ha0
        · exact h.flip.half.one_goes hc hb ha (by linarith)
      · have he : e 0 < 1 := not_le.1 fun he => g2 ⟨hc, he⟩
        exact h.half.one_goes he ha hb (by linarith)
    · rcases lt_or_ge (c 0) 1 with hc | hc
      · rcases lt_or_ge (e 0) 1 with he | he
        · exact h.flip.one_goes ha he hc (by linarith)
        · exact h.opp ha hc hb he
      · exact h.adjacent ha (not_le.1 fun he => g2 ⟨hc, he⟩) hb hc
  · have hb : b 0 < 1 := not_le.1 fun hb => g1 ⟨ha, hb⟩
    rcases lt_or_ge (c 0) 1 with hc | hc
    · rcases lt_or_ge (e 0) 1 with he | he
      · exact h.one_goes hb hc he (by linarith)
      · exact h.half.adjacent hc hb he ha
    · exact h.flip.opp hb (not_le.1 fun he => g2 ⟨hc, he⟩) ha hc

end StallFive

/-- One move of robot `0` that keeps class 5. -/
private theorem five_step_zero {z : Config 4} {o u v : P} {a b c e : ℝ}
    (h : FiveState z o u v a b c e) {p q : P} (hp : Held squareVocab z 0 p)
    (hq : q ∈ segment ℝ (z 0) p) (hc : classOf (Function.update z 0 q) = 5) :
    ∃ s, 0 ≤ s ∧ s ≤ a ∧ q = fivePt o u v s (-1) ∧
      FiveState (Function.update z 0 q) o u v s b c e := by
  obtain ⟨r, r0, ra, rfl, hgo⟩ := held_go h hp
  rw [h.1.h0, seg_x ra] at hq
  obtain ⟨s, rs, sa, rfl⟩ := hq
  refine ⟨s, r0.trans rs, sa, rfl, ?_⟩
  obtain ⟨hz, hg, hn, h1, h2, h3⟩ := h
  obtain ⟨t0, t1, t2⟩ := down_turns hg hn sa
  have hu := sc_up hz s
  have hg' : FiveGood s b c e := by
    refine ⟨t0, t1, t2, ?_⟩
    rcases sa.eq_or_lt with rfl | hlt
    · exact hg.2.2.2
    · rcases go_turn hg hn r0 hgo rs hlt with h4 | ⟨h4, h5, -⟩
      · exact h4
      · have := class_le (sc_line hu t1.ne' h4 h5.ge (by linarith))
        omega
  have hn' : FiveNn s b c e := ⟨r0.trans rs, hn.2⟩
  have hs : s + b + c + e ≠ 0 := by
    have := hn'.1; have := hn.2.2.1; linarith
  have hf2 : ¬ FitsClass 2 (Function.update z 0 (fivePt o u v s (-1))) :=
    not_fits_below _ (by omega)
  refine ⟨hu, hg', hn', ?_, h2, hf2⟩
  by_contra hh
  have := (sc_four hu hg' hn' hs (Or.inl ⟨by linarith [hn'.1, hn.2.2.1],
    by linarith [hn'.1, hn.2.2.1]⟩) hf2).1
  omega

private theorem comp_invol {τ : Fin 4 ≃ Fin 4} (hτ : ∀ i, τ (τ i) = i) (z : Config 4) :
    (z ∘ τ) ∘ τ = z := by
  funext i; exact congrArg z (hτ i)

/-- One move that keeps class 5. -/
private theorem five_step {z : Config 4} {o u v : P} {a b c e : ℝ}
    (h : FiveState z o u v a b c e) {j : Fin 4} {p q : P} (hp : Held squareVocab z j p)
    (hq : q ∈ segment ℝ (z j) p) (hc : classOf (Function.update z j q) = 5) :
    (∃ a b c e, FiveState (Function.update z j q) o u v a b c e) ∧
      q ∈ segment ℝ (z j) (stallPt o u v j 0) := by
  have key : ∀ (τ : Fin 4 ≃ Fin 4) {u' v' : P} {a' b' c' e' : ℝ}, τ 0 = j →
      FiveState (z ∘ τ) o u' v' a' b' c' e' → stallPt o u v j 0 = fivePt o u' v' 0 (-1) →
      (∃ s, FiveState (Function.update z j q ∘ τ) o u' v' s b' c' e') ∧
        q ∈ segment ℝ (z j) (stallPt o u v j 0) := by
    intro τ u' v' a' b' c' e' hτ h' hZ
    subst hτ
    have hc' : classOf (Function.update (z ∘ τ) 0 q) = 5 := by
      rw [up_comp]; exact (squareVocab_ok.cls_perm _ τ).trans hc
    obtain ⟨s, s0, s1, s2, s3⟩ := five_step_zero h' (held_perm' _ τ 0 p hp) hq hc'
    rw [up_comp] at s3
    refine ⟨⟨s, s3⟩, ?_⟩
    rw [hZ, show z (τ 0) = fivePt o u' v' a' (-1) from h'.1.h0, seg_x h'.2.2.1.1]
    exact ⟨s, s0, s1, s2⟩
  have iS : ∀ i, fiveS (fiveS i) = i := by decide
  have iR : ∀ i, fiveR (fiveR i) = i := by decide
  rcases fin4_cases j with rfl | rfl | rfl | rfl
  · obtain ⟨⟨s, h1⟩, h2⟩ := key (Equiv.refl _) rfl h rfl
    exact ⟨⟨_, _, _, _, h1⟩, h2⟩
  · obtain ⟨⟨s, h1⟩, h2⟩ := key fiveS s_vals.1 (st_s h) (by simp [stallPt, fivePt])
    have h3 := st_s h1
    rw [comp_invol iS, neg_neg, neg_neg] at h3
    exact ⟨⟨_, _, _, _, h3⟩, h2⟩
  · obtain ⟨⟨s, h1⟩, h2⟩ := key fiveR r_vals.1 (st_r h) (by simp [stallPt, fivePt])
    have h3 := st_r h1
    rw [comp_invol iR, neg_neg, neg_neg] at h3
    exact ⟨⟨_, _, _, _, h3⟩, h2⟩
  · obtain ⟨⟨s, h1⟩, h2⟩ := key (fiveR.trans fiveS) (by decide) (st_r (st_s h))
      (by simp [stallPt, fivePt])
    have h3 := st_s (st_r h1)
    have h4 : ((Function.update z 3 q ∘ (fiveR.trans fiveS)) ∘ fiveR) ∘ fiveS =
        Function.update z 3 q := by
      funext i
      exact congrArg (Function.update z 3 q)
        ((by decide : ∀ i, (fiveR.trans fiveS) (fiveR (fiveS i)) = i) i)
    rw [h4, neg_neg, neg_neg, neg_neg, neg_neg] at h3
    exact ⟨⟨_, _, _, _, h3⟩, h2⟩

/-- **Scissors, progress.** No fair run stays in class 5. -/
theorem squareVocab_noStall_five : NoStallAt squareVocab 5 := by
  intro act r hg hf T hk
  obtain ⟨σ, hl⟩ : FitsClass 5 (r.pos T) := by
    have := (classOf_valid (hg.2.1 T)).2.2
    rwa [show classOf (r.pos T) = 5 from hk T le_rfl] at this
  have h5 : classOf (r.pos T ∘ σ) = 5 := (squareVocab_ok.cls_perm _ σ).trans (hk T le_rfl)
  obtain ⟨o, u, v, h0⟩ := st_exists hl h5
  obtain ⟨z, I, h1, h2⟩ := trace_of_run hg hf hk σ (fun j => stallPt o u v j 0)
    (fun z => ∃ a b c e, FiveState z o u v a b c e) h0 (by
      rintro z j p q ⟨a, b, c, e, h⟩ - hp hq hc
      exact five_step h hp hq hc)
  choose a b c e h3 using fun t => (h2 t).1
  have hs : ∀ t, StallSc (z t) o u v ![a t, b t, c t, e t] := fun t => by
    obtain ⟨k1, k2, -, k3, k4, -⟩ := h3 t
    exact ⟨k1, k2, by simp only [Matrix.cons_val]; linarith⟩
  obtain ⟨U, hU⟩ := trace_settle h1 hs
  have hn : ∀ t, FiveNn (a t) (b t) (c t) (e t) := fun t => (h3 t).2.2.1
  refine StallFive.elim (z := fun t => z (U + t)) (a := fun t => a (U + t))
    (b := fun t => b (U + t)) (c := fun t => c (U + t)) (e := fun t => e (U + t))
    ⟨h1.shift U, fun t => h3 (U + t), fun t => ⟨(hU t 0).1, (hU t 1).1, (hU t 2).1, (hU t 3).1⟩,
      fun t => ⟨?_, ?_, ?_, ?_⟩⟩
  · have := (hU t 0).2
    change 1 ≤ |a U| → 1 ≤ |a (U + t)| at this
    rwa [abs_of_nonneg (hn _).1, abs_of_nonneg (hn _).1] at this
  · have := (hU t 1).2
    change 1 ≤ |b U| → 1 ≤ |b (U + t)| at this
    rwa [abs_of_nonneg (hn _).2.1, abs_of_nonneg (hn _).2.1] at this
  · have := (hU t 2).2
    change 1 ≤ |c U| → 1 ≤ |c (U + t)| at this
    rwa [abs_of_nonneg (hn _).2.2.1, abs_of_nonneg (hn _).2.2.1] at this
  · have := (hU t 3).2
    change 1 ≤ |e U| → 1 ≤ |e (U + t)| at this
    rwa [abs_of_nonneg (hn _).2.2.2, abs_of_nonneg (hn _).2.2.2] at this

end MobilityMatters.Survey.UniformCircleFormation.SquarePolicyTwo
