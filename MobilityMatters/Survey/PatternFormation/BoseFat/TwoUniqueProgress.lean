module

public import MobilityMatters.Survey.PatternFormation.BoseFat.ProtocolTwo

@[expose] public section

/-!
# [Bose2020Fat] Phase 1 repaired: progress with a unique leftmost robot

Hub task 6928 (obligations 4 to 7 of the design 6920).  **These are facts about our own repaired
program `BoseFat/ProtocolTwo` and our own invariant `UniqueInv`, not printed statements of the
paper**; no survey row is booked here.  The paper's counterpart is the proof of Thm 3 (App. A.1,
p. 11, `BecomeLeader`).

*Argument.*  Unless the leader boundary is reached, `UniqueStep` keeps `UniqueInv` for ever.  By
fairness the leftmost robot `a` goes through complete cycles *Look*, *Compute*, *Move*
(`idle_cycle`), and the snapshot of its *Look* shows `a` where it was idle and all others at their
start with light `off`.  On such a snapshot the program runs `becomeLeaderTwo` (`rule_eq`), whose
values are exact although some robots may be hidden: `sees_min_right` for the column
(`clear_effect`) and `sees_extreme_slope` for the side (`climb_effect`).  A non-rigid move reaches
its destination or has length at least `1` (`stop_coord`).

| Source | Lean declarations | Status |
| --- | --- | --- |
| obligation 4 of design 6920 (ours; for Bose2020Fat Thm 3 proof, p. 11) | `uniqueClears` | PROVED (CONDITIONAL: `SeesSomeLeft`, `UniqueStep`) |
| obligation 5 of design 6920 (ours; for Bose2020Fat Thm 3 proof, p. 11) | `uniqueTurns` | PROVED (CONDITIONAL: `SeesSomeLeft`, `UniqueStep`) |
| obligation 6 of design 6920 (ours; for Bose2020Fat Thm 3 proof, p. 11) | `uniqueClimbs` | PROVED (CONDITIONAL: `SeesSomeLeft`, `UniqueStep`) |
| obligation 7 of design 6920 (ours; for Bose2020Fat Thm 3 proof, p. 11) | `uniqueStops` | PROVED (CONDITIONAL: `SeesSomeLeft`, `UniqueStep`) |

`SeesSomeLeft` (obligation 1) is a hypothesis of the design's contract; the proofs here do not use
it, because the leftmost robot has nobody to its left.  `UniqueStep` is obligation 3.
-/

namespace MobilityMatters.Survey.PatternFormation.BoseFat.Two

open MobilityMatters.Common MobilityMatters.Plane
open MobilityMatters.Assemble.Plane MobilityMatters.Assemble.PlaneEvents
open MobilityMatters.Assemble.Plane.OpaqueEventAbs MobilityMatters.Assemble.Plane.FatEventAbs
open Classical

noncomputable section

/-! ## One complete cycle of a robot -/

/-- A property that each step keeps unless the event `Z` happens, and that fails later, is ended
by an event `Z`. -/
private theorem until_event {Q Z : ℕ → Prop} (hstep : ∀ t, Q t → Q (t + 1) ∨ Z t) {s : ℕ}
    (hs : Q s) (hex : ∃ t, s ≤ t ∧ ¬ Q t) : ∃ t, s ≤ t ∧ Q t ∧ Z t := by
  by_contra hn
  obtain ⟨t, ht, hq⟩ := hex
  refine hq ?_
  clear hq
  induction t, ht using Nat.le_induction with
  | base => exact hs
  | succ m hm ih => exact (hstep m ih).resolve_right fun hz => hn ⟨m, hm, ih, hz⟩

/-- A robot that is not moving keeps its position. -/
private theorem gstep_pos_still {n : ℕ} {rule : Rule n} {g : GS n (Fin 10)} {fr : Fin n → Frame}
    {tr : Fin n → ℝ} {e : Ev n P} {j : Fin n} (h : ∀ y, g.ph j ≠ .moving y) :
    (gstep .unlimited (fatSight n) (.nonRigid 1) rule g fr tr e).pos j = g.pos j := by
  rcases e with _ | i | i | ⟨i, q⟩ | i
  · rfl
  · cases hp : g.ph i <;> simp [gstep, hp]
  · cases hp : g.ph i <;> simp [gstep, hp]
  · cases hp : g.ph i with
    | moving y =>
      have hij : j ≠ i := fun e => h y (e ▸ hp)
      simp only [gstep, hp]
      split_ifs
      · exact Function.update_of_ne hij _ _
      · rfl
    | _ => simp [gstep, hp]
  · cases hp : g.ph i with
    | moving y =>
      have hij : j ≠ i := fun e => h y (e ▸ hp)
      simp only [gstep, hp]
      exact Function.update_of_ne hij _ _
    | _ => simp [gstep, hp]

/-- A moving robot keeps its stopping point until it arrives. -/
private theorem gstep_ph_moving {n : ℕ} {rule : Rule n} {g : GS n (Fin 10)} {fr : Fin n → Frame}
    {tr : Fin n → ℝ} {e : Ev n P} {j : Fin n} {y : P} (h : g.ph j = .moving y) :
    (gstep .unlimited (fatSight n) (.nonRigid 1) rule g fr tr e).ph j = .moving y ∨
      e = .arrive j := by
  rcases e with _ | i | i | ⟨i, q⟩ | i
  · exact Or.inl h
  · left
    by_cases hij : i = j
    · subst hij; simp [gstep, h]
    · cases hp : g.ph i <;> simp [gstep, hp, Function.update_of_ne (Ne.symm hij), h]
  · left
    by_cases hij : i = j
    · subst hij; simp [gstep, h]
    · cases hp : g.ph i <;> simp [gstep, hp, Function.update_of_ne (Ne.symm hij), h]
  · left
    cases hp : g.ph i with
    | moving z => simp only [gstep, hp]; split_ifs <;> exact h
    | _ => simp [gstep, hp, h]
  · by_cases hij : i = j
    · subst hij; exact Or.inr rfl
    · left; cases hp : g.ph i <;> simp [gstep, hp, Function.update_of_ne (Ne.symm hij), h]

/-- A robot becomes idle after any time. -/
private theorem idle_later {n : ℕ} {rule : Rule n} {g : ℕ → GS n (Fin 10)}
    {fr : ℕ → Fin n → Frame} {tr : ℕ → Fin n → ℝ} {ev : ℕ → Ev n P}
    (hR : FatRun rule g fr tr ev) (a : Fin n) (s : ℕ) : ∃ t, s ≤ t ∧ (g t).ph a = .idle := by
  obtain ⟨t, ht, he, y, hy⟩ := hR.fair a s
  exact ⟨t + 1, by omega, by rw [hR.step, he]; exact gstep_arrive_idle hy⟩

/-- **One complete cycle**: an idle robot looks (at `l`, from the same position), computes (the
light at `c + 1`) and is idle again at `T`, at the stopping point of its move. -/
private theorem idle_cycle {n : ℕ} {rule : Rule n} {g : ℕ → GS n (Fin 10)}
    {fr : ℕ → Fin n → Frame} {tr : ℕ → Fin n → ℝ} {ev : ℕ → Ev n P}
    (hR : FatRun rule g fr tr ev) {a : Fin n} {s : ℕ} (h : (g s).ph a = .idle) :
    ∃ l c T, s ≤ l ∧ s ≤ c ∧ s ≤ T ∧ (g l).pos a = (g s).pos a ∧
      (g (c + 1)).lt a =
        (rule (oview .unlimited (fatSight n) (fr l a) (cur (g l)) a)).1 ∧
      (g T).ph a = .idle ∧
      (g T).pos a = stopPoint ((g l).pos a) ((fr l a).toGlobal
        (rule (oview .unlimited (fatSight n) (fr l a) (cur (g l)) a)).2) (tr l a) 1 := by
  have mov : ∀ s, ∃ t, s ≤ t ∧ ∃ y, (g t).ph a = .moving y := fun s => by
    obtain ⟨t, ht, -, y, hy⟩ := hR.fair a s
    exact ⟨t, ht, y, hy⟩
  obtain ⟨l, hl, ⟨hli, hlp⟩, hle⟩ := until_event
    (Q := fun t => (g t).ph a = .idle ∧ (g t).pos a = (g s).pos a) (Z := fun t => ev t = .look a)
    (fun t ht => by
      rcases gstep_ph_idle (vis := .unlimited) (sight := fatSight n) (mv := .nonRigid 1)
        (rule := rule) (fr := fr t) (tr := tr t) (e := ev t) ht.1 with h' | ⟨h', -⟩
      · left
        rw [hR.step]
        exact ⟨h', (gstep_pos_still fun y hy => by rw [ht.1] at hy; cases hy).trans ht.2⟩
      · exact Or.inr h') ⟨h, rfl⟩ (by
      obtain ⟨t, ht, y, hy⟩ := mov s
      exact ⟨t, ht, fun hq => by rw [hq.1] at hy; cases hy⟩)
  have hl1 : (g (l + 1)).ph a = .looked (fr l a) (tr l a) (cur (g l)) := by
    rw [hR.step, hle]; simp [gstep, hli]
  obtain ⟨c, hc, hcp, hce⟩ := until_event
    (Q := fun t => (g t).ph a = .looked (fr l a) (tr l a) (cur (g l)))
    (Z := fun t => ev t = .compute a)
    (fun t ht => by rw [hR.step]; exact gstep_ph_looked ht) hl1 (by
      obtain ⟨t, ht, y, hy⟩ := mov (l + 1)
      exact ⟨t, ht, fun hq => by rw [hq] at hy; cases hy⟩)
  have hc1 := target_after hR hcp hce
  obtain ⟨T, hT, hTp, hTe⟩ := until_event
    (Q := fun t => (g t).ph a = .moving _) (Z := fun t => ev t = .arrive a)
    (fun t ht => by rw [hR.step]; exact gstep_ph_moving ht) hc1 (by
      obtain ⟨t, ht, hy⟩ := idle_later hR a (c + 1)
      exact ⟨t, ht, fun hq => by rw [hq] at hy; cases hy⟩)
  refine ⟨l, c, T + 1, hl, by omega, by omega, hlp, light_after hR hcp hce, ?_, ?_⟩
  · rw [hR.step, hTe]; exact gstep_arrive_idle hTp
  · rw [hR.step, hTe]; simp only [gstep, hTp, Function.update_self]; rfl

/-- Where a non-rigid move with `δ = 1` stops: at the fraction `r` of the way, which is the whole
way or a distance at least `1`. -/
private theorem stop_coord (p D : P) (τ : ℝ) : ∃ r : ℝ, 0 ≤ r ∧ r ≤ 1 ∧
    (r = 1 ∨ 1 ≤ r * dist p D) ∧ ∀ k, stopPoint p D τ 1 k = p k + r * (D k - p k) := by
  unfold stopPoint
  split_ifs with h1 h2 h3
  · exact ⟨1, zero_le_one, le_rfl, Or.inl rfl, fun k => by ring⟩
  · exact ⟨τ, h2.1, (not_le.1 h1).le, Or.inr h2.2, fun k => by simp⟩
  · have hd : 0 < dist p D := one_pos.trans_le h3.2
    exact ⟨1 / dist p D, by positivity, (div_le_one hd).2 h3.2,
      Or.inr (by rw [div_mul_cancel₀ _ hd.ne']), fun k => by simp⟩
  · exact ⟨1, zero_le_one, le_rfl, Or.inl rfl, fun k => by ring⟩

/-- A distance in coordinates. -/
private theorem dist_sq2 (p q : P) : dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]

/-! ## What the leftmost robot computes -/

/-- A one-axis frame of scale `1` is a translation, up to the sign `e` of the vertical axis. -/
private theorem frame_sign {Fr : Frame} (h0 : Fr.R 0 1 = 0) (h1 : Fr.R 1 1 = 1)
    (hs : Fr.scale = 1) : ∃ e : ℝ, (e = 1 ∨ e = -1) ∧
      (∀ x : P, Fr.toLocal x 0 = e * (x 0 - Fr.origin 0)) ∧
      ∀ y x : ℝ, Fr.toGlobal (pt2 y x) 0 = Fr.origin 0 + e * y ∧
        Fr.toGlobal (pt2 y x) 1 = Fr.origin 1 + x := by
  have h := congrFun (congrFun Fr.orthogonal 0) 1
  simp [Matrix.mul_apply, Fin.sum_univ_two, h0, h1] at h
  have h' := congrFun (congrFun Fr.orthogonal 0) 0
  simp [Matrix.mul_apply, Fin.sum_univ_two, h] at h'
  refine ⟨Fr.R 0 0, mul_self_eq_one_iff.1 h', fun x => ?_, fun y x => ⟨?_, ?_⟩⟩
  · simp [Frame.toLocal, h0, hs]
  · simp [Frame.toGlobal, pt2, h, hs]
  · simp [Frame.toGlobal, pt2, h0, h1, hs]

/-- The view that the program reads when robot `a` looks at the state `g` in the frame `Fr`. -/
abbrev lookView {n : ℕ} (Fr : Frame) (g : GS n (Fin 10)) (a : Fin n) : FView 0 :=
  reindexPlaneView (a := .both) (j := 0) (oview .unlimited (fatSight n) Fr (cur g) a)

section View

variable {n : ℕ} {g : GS n (Fin 10)} {p : Config n} {a : Fin n} {Fr : Frame}
  (h0 : Fr.R 0 1 = 0) (h1 : Fr.R 1 1 = 1) (hs : Fr.scale = 1)
  (hp : ∀ i, i ≠ a → g.pos i = p i) (hl : ∀ i, i ≠ a → g.pos a 1 < p i 1)
  (ho : ∀ i, g.lt i = off)

include h0 h1 hs hp hl ho in
/-- The lights that the leftmost robot sees. -/
private theorem lights_iff {q : P × Fin 10} : q ∈ lights (lookView Fr g a) ↔
    ∃ j, j ≠ a ∧ SeesFatBoundary g.pos a j ∧ q = (Fr.toLocal (p j), off) := by
  refine mem_lights.trans ⟨?_, ?_⟩
  · rintro ⟨⟨j, hj, hsee, rfl⟩, -⟩
    exact ⟨j, hj, hsee, by simp only [cur, hp j hj, ho j]⟩
  · rintro ⟨j, hj, hsee, rfl⟩
    refine ⟨⟨j, hj, hsee, by simp only [cur, hp j hj, ho j]⟩, fun e => ?_⟩
    have e' := congrArg (fun x : P => x 1) e
    simp only [cur, toLocal_axis h0 h1 hs] at e'
    linarith [hl j hj]

include h0 h1 hs hp hl ho in
/-- **The unique leftmost robot runs `becomeLeaderTwo`**, for all `p2` and `s2`. -/
private theorem rule_eq (p2 s2 : PatternRule) (F : Multiset P) :
    runRuleTwo p2 s2 F (oview .unlimited (fatSight n) Fr (cur g) a) =
      becomeLeaderTwo (lookView Fr g a) := by
  show dispatchTwo p2 s2 F (lookView Fr g a) = _
  have hlv : light (lookView Fr g a) = off := ho a
  have hoff : ∀ q ∈ lights (lookView Fr g a), q.2 = off := fun q hq => by
    obtain ⟨j, -, -, rfl⟩ := (lights_iff h0 h1 hs hp hl ho).1 hq
    rfl
  have hx : ∀ q ∈ lights (lookView Fr g a), (lookView Fr g a).own 1 < q.1 1 := fun q hq => by
    obtain ⟨j, hj, -, rfl⟩ := (lights_iff h0 h1 hs hp hl ho).1 hq
    show Fr.toLocal (g.pos a) 1 < Fr.toLocal (p j) 1
    rw [toLocal_axis h0 h1 hs, toLocal_axis h0 h1 hs]
    linarith [hl j hj]
  have hst : ¬ stageTwoRoute (lookView Fr g a) := by
    rintro (h | h | ⟨q, hq, h⟩ | ⟨q, hq, h⟩)
    · rw [hlv] at h; exact absurd h (by decide)
    · rw [hlv] at h; exact absurd h (by decide)
    · rw [hoff q hq] at h; exact absurd h (by decide)
    · rw [hoff q hq] at h; exact absurd h (by decide)
  have hcol : ¬ phaseTwoColour off := by unfold phaseTwoColour; decide
  have h2 : ¬ phaseTwoRouteTwo F (lookView Fr g a) := by
    rintro (⟨h, -⟩ | h | ⟨q, hq, h⟩)
    · rw [hlv] at h; exact absurd h (by decide)
    · rw [hlv] at h; exact hcol h
    · rw [hoff q hq] at h; exact hcol h
  have hb : light (lookView Fr g a) = off ∧ firstBatch (lookView Fr g a) ∧
      aloneInBatch (lookView Fr g a) :=
    ⟨hlv, fun q hq => (hx q hq).le, fun q hq => (hx q hq).ne'⟩
  unfold dispatchTwo phaseOneTwo
  split_ifs
  rfl

variable (hinj : Function.Injective g.pos)

include h0 h1 hs hp hl ho hinj in
/-- The leftmost of the other robots is in sight, so `minX` is exact. -/
private theorem minX_eq {k : Fin n} (hk : k ≠ a) (hmin : ∀ l, l ≠ a → p k 1 ≤ p l 1) :
    (lights (lookView Fr g a)).Nonempty ∧ minX (lookView Fr g a) = p k 1 - Fr.origin 1 := by
  have hsee : SeesFatBoundary g.pos a k := sees_min_right hinj (by rw [hp k hk]; exact hl k hk)
    fun l hla => by rw [hp k hk, hp l hla]; exact hmin l hla
  have hm : (Fr.toLocal (p k), off) ∈ lights (lookView Fr g a) :=
    (lights_iff h0 h1 hs hp hl ho).2 ⟨k, hk, hsee, rfl⟩
  have hne : (lights (lookView Fr g a)).Nonempty := ⟨_, hm⟩
  refine ⟨hne, ?_⟩
  unfold minX
  split_ifs
  rw [← toLocal_axis h0 h1 hs]
  refine le_antisymm (Finset.inf'_le (fun q : P × Fin 10 => q.1 1) hm)
    (Finset.le_inf' _ _ fun q hq => ?_)
  obtain ⟨j, hj, -, rfl⟩ := (lights_iff h0 h1 hs hp hl ho).1 hq
  simp only [toLocal_axis h0 h1 hs]
  linarith [hmin j hj]

include h0 h1 hs hp hl ho hinj in
/-- With some robot at horizontal distance less than `2`, the destination is `2` to the left of the
leftmost other robot. -/
private theorem clear_effect {k : Fin n} (hk : k ≠ a) (hmin : ∀ l, l ≠ a → p k 1 ≤ p l 1)
    (hc : p k 1 < g.pos a 1 + 2) :
    Fr.toGlobal (becomeLeaderTwo (lookView Fr g a)).2 0 = g.pos a 0 ∧
      Fr.toGlobal (becomeLeaderTwo (lookView Fr g a)).2 1 = p k 1 - 2 := by
  obtain ⟨-, hm⟩ := minX_eq h0 h1 hs hp hl ho hinj hk hmin
  obtain ⟨e, he, hloc, hglob⟩ := frame_sign h0 h1 hs
  have ho0 : (lookView Fr g a).own 0 = e * (g.pos a 0 - Fr.origin 0) := hloc _
  have ho1 : (lookView Fr g a).own 1 = g.pos a 1 - Fr.origin 1 := toLocal_axis h0 h1 hs _
  have hlt : minX (lookView Fr g a) < (lookView Fr g a).own 1 + 2 := by rw [hm, ho1]; linarith
  have e2 : (becomeLeaderTwo (lookView Fr g a)).2 =
      pt2 ((lookView Fr g a).own 0) (minX (lookView Fr g a) - 2) :=
    congrArg Prod.snd (ite_eq_left hlt)
  have hee : e * e = 1 := by rcases he with rfl | rfl <;> norm_num
  rw [e2, (hglob _ _).1, (hglob _ _).2, ho0, hm]
  constructor
  · rw [← mul_assoc, hee]; ring
  · ring

include h0 h1 hs hp hl ho hinj in
/-- The largest slope in sight towards the local side `d` is the largest over **all** robots. -/
private theorem steep_eq {e : ℝ} (hloc : ∀ x : P, Fr.toLocal x 0 = e * (x 0 - Fr.origin 0))
    (he : e = 1 ∨ e = -1) {d : ℝ} (hd : d = 1 ∨ d = -1) (hn : ∃ l, l ≠ a)
    (hne : (lights (lookView Fr g a)).Nonempty) :
    (∃ m, m ≠ a ∧ (lights (lookView Fr g a)).sup' hne (fun q => d * slopeAt (lookView Fr g a) q) =
        d * e * (p m 0 - g.pos a 0) / (p m 1 - g.pos a 1)) ∧
      ∀ l, l ≠ a → d * e * (p l 0 - g.pos a 0) / (p l 1 - g.pos a 1) ≤
        (lights (lookView Fr g a)).sup' hne (fun q => d * slopeAt (lookView Fr g a) q) := by
  have hsl : ∀ j, j ≠ a → d * slopeAt (lookView Fr g a) (Fr.toLocal (p j), off) =
      d * e * (p j 0 - g.pos a 0) / (p j 1 - g.pos a 1) := fun j hj => by
    show d * ((Fr.toLocal (p j) 0 - Fr.toLocal (g.pos a) 0) /
      |Fr.toLocal (p j) 1 - Fr.toLocal (g.pos a) 1|) = _
    rw [hloc, hloc, toLocal_axis h0 h1 hs, toLocal_axis h0 h1 hs, sub_sub_sub_cancel_right,
      abs_of_pos (sub_pos.2 (hl j hj)), mul_div_assoc']
    congr 1; ring
  constructor
  · obtain ⟨q, hq, hqe⟩ := Finset.exists_mem_eq_sup' hne
      (fun q => d * slopeAt (lookView Fr g a) q)
    obtain ⟨j, hj, -, rfl⟩ := (lights_iff h0 h1 hs hp hl ho).1 hq
    exact ⟨j, hj, hqe.trans (hsl j hj)⟩
  · have hde : d * e = 1 ∨ d * e = -1 := by
      rcases hd with rfl | rfl <;> rcases he with rfl | rfl <;> norm_num
    obtain ⟨j, hj, hsee, hmax⟩ := sees_extreme_slope hinj hde
      (fun l hla => by rw [hp l hla]; exact hl l hla) hn
    intro l hla
    have := hmax l hla
    rw [hp l hla, hp j hj, ← hsl j hj] at this
    exact this.trans (Finset.le_sup' (fun q => d * slopeAt (lookView Fr g a) q)
      ((lights_iff h0 h1 hs hp hl ho).2 ⟨j, hj, hsee, rfl⟩))

include h0 h1 hs hp hl ho hinj in
/-- **The climb.**  In a free column, a robot whose computed light is `off` is not past all robots
by `4`, and heads vertically by at least `1` to a side `d` whose largest slope over all robots is
not larger than that of the other side. -/
private theorem climb_effect {k : Fin n} (hk : k ≠ a) (hmin : ∀ l, l ≠ a → p k 1 ≤ p l 1)
    (hc : g.pos a 1 + 2 ≤ p k 1) (hoff : (becomeLeaderTwo (lookView Fr g a)).1 = off) :
    (∀ d : ℝ, d = 1 ∨ d = -1 → ¬ ∀ i, i ≠ a → d * p i 0 + 4 ≤ d * g.pos a 0) ∧
      ∃ d : ℝ, (d = 1 ∨ d = -1) ∧
        (∃ m, m ≠ a ∧ ∀ l, l ≠ a → d * (p l 0 - g.pos a 0) / (p l 1 - g.pos a 1) ≤
          -(d * (p m 0 - g.pos a 0) / (p m 1 - g.pos a 1))) ∧
        Fr.toGlobal (becomeLeaderTwo (lookView Fr g a)).2 1 = g.pos a 1 ∧
        1 ≤ d * (Fr.toGlobal (becomeLeaderTwo (lookView Fr g a)).2 0 - g.pos a 0) := by
  obtain ⟨hne, hm⟩ := minX_eq h0 h1 hs hp hl ho hinj hk hmin
  obtain ⟨e, he, hloc, hglob⟩ := frame_sign h0 h1 hs
  have ho0 : (lookView Fr g a).own 0 = e * (g.pos a 0 - Fr.origin 0) := hloc _
  have ho1 : (lookView Fr g a).own 1 = g.pos a 1 - Fr.origin 1 := toLocal_axis h0 h1 hs _
  have hee : e * e = 1 := by rcases he with rfl | rfl <;> norm_num
  have hlt : ¬ minX (lookView Fr g a) < (lookView Fr g a).own 1 + 2 := by
    rw [hm, ho1]; linarith
  have hnr : ¬ leaderReady (lookView Fr g a) := fun hr => by
    have e : becomeLeaderTwo (lookView Fr g a) = (leader, (lookView Fr g a).own) :=
      (ite_eq_right hlt).trans (ite_eq_left hr)
    rw [e] at hoff
    exact absurd (show leader = off from hoff) (by decide)
  have ecl : becomeLeaderTwo (lookView Fr g a) = climb (lookView Fr g a) off :=
    (ite_eq_right hlt).trans (ite_eq_right hnr)
  refine ⟨fun d hd hall => hnr ?_, ?_⟩
  · have key : ∀ q ∈ lights (lookView Fr g a), ∃ j, j ≠ a ∧ q.1 0 = e * (p j 0 - Fr.origin 0) :=
      fun q hq => by
        obtain ⟨j, hj, -, rfl⟩ := (lights_iff h0 h1 hs hp hl ho).1 hq
        exact ⟨j, hj, hloc _⟩
    unfold leaderReady
    rw [ho0]
    rcases he with rfl | rfl <;> rcases hd with rfl | rfl
    · right; intro q hq; obtain ⟨j, hj, hq0⟩ := key q hq; rw [hq0]; linarith [hall j hj]
    · left; intro q hq; obtain ⟨j, hj, hq0⟩ := key q hq; rw [hq0]; linarith [hall j hj]
    · left; intro q hq; obtain ⟨j, hj, hq0⟩ := key q hq; rw [hq0]; linarith [hall j hj]
    · right; intro q hq; obtain ⟨j, hj, hq0⟩ := key q hq; rw [hq0]; linarith [hall j hj]
  · obtain ⟨⟨m, hma, hmU⟩, hU⟩ := steep_eq h0 h1 hs hp hl ho hinj hloc he (Or.inl rfl) ⟨k, hk⟩ hne
    obtain ⟨⟨m', hma', hmD⟩, hD⟩ :=
      steep_eq h0 h1 hs hp hl ho hinj hloc he (Or.inr rfl) ⟨k, hk⟩ hne
    have eU : steepUp (lookView Fr g a) = (lights (lookView Fr g a)).sup' hne
        (fun q => 1 * slopeAt (lookView Fr g a) q) := by
      unfold steepUp; split_ifs; simp only [one_mul]
    have eD : steepDown (lookView Fr g a) = (lights (lookView Fr g a)).sup' hne
        (fun q => -1 * slopeAt (lookView Fr g a) q) := by
      unfold steepDown; split_ifs; simp only [neg_one_mul]
    rw [← eU] at hmU hU
    rw [← eD] at hmD hD
    simp only [one_mul, neg_one_mul] at hmU hU hmD hD
    rw [ecl]
    unfold climb
    split_ifs with hud
    · refine ⟨e, he, ⟨m', hma', fun l hla => ?_⟩, ?_, ?_⟩
      · have h3 := hU l hla
        have h4 : -(e * (p m' 0 - g.pos a 0) / (p m' 1 - g.pos a 1)) =
          steepDown (lookView Fr g a) := by rw [hmD]; ring
        rw [h4]; exact h3.trans hud.le
      · rw [(hglob _ _).2, ho1]; ring
      · rw [(hglob _ _).1]
        have h3 := le_max_right (topY (lookView Fr g a) + 4) ((lookView Fr g a).own 0 + 1)
        generalize max (topY (lookView Fr g a) + 4) ((lookView Fr g a).own 0 + 1) = Y at h3 ⊢
        rw [ho0] at h3
        have : e * (Fr.origin 0 + e * Y - g.pos a 0) =
          e * e * Y - e * (g.pos a 0 - Fr.origin 0) := by ring
        rw [this, hee]; linarith
    · refine ⟨-e, by rcases he with rfl | rfl <;> norm_num, ⟨m, hma, fun l hla => ?_⟩, ?_, ?_⟩
      · have h3 := hD l hla
        have h4 : -(-e * (p m 0 - g.pos a 0) / (p m 1 - g.pos a 1)) =
          steepUp (lookView Fr g a) := by rw [hmU]; ring
        rw [h4]; exact h3.trans (not_lt.1 hud)
      · rw [(hglob _ _).2, ho1]; ring
      · rw [(hglob _ _).1]
        have h3 := min_le_right (bottomY (lookView Fr g a) - 4) ((lookView Fr g a).own 0 - 1)
        generalize min (bottomY (lookView Fr g a) - 4) ((lookView Fr g a).own 0 - 1) = Y at h3 ⊢
        rw [ho0] at h3
        have : -e * (Fr.origin 0 + e * Y - g.pos a 0) =
          -(e * e * Y) + e * (g.pos a 0 - Fr.origin 0) := by ring
        rw [this, hee]; linarith

end View

/-! ## Cycles of the leftmost robot under the invariant -/

section Run

variable {n : ℕ} {p2 s2 : PatternRule} {F : Multiset P} {p : Config n}
  {g : ℕ → GS n (Fin 10)} {fr : ℕ → Fin n → Frame} {tr : ℕ → Fin n → ℝ} {ev : ℕ → Ev n P}

/-- Without a leader boundary, the invariant holds for ever. -/
private theorem inv_forever (h3 : UniqueStep) (S : Setting p2 s2 F p g fr tr ev) {a : Fin n}
    {t : ℕ} (hI : UniqueInv (runRuleTwo p2 s2 F) p a (g t))
    (hn : ¬ ∃ t', t' ≥ t ∧ LeaderBoundary (runRuleTwo p2 s2 F) (g t')) :
    ∀ t', t ≤ t' → UniqueInv (runRuleTwo p2 s2 F) p a (g t') := by
  intro t' ht
  induction t', ht using Nat.le_induction with
  | base => exact hI
  | succ m hm ih =>
    exact (h3 p2 s2 F p g fr tr ev S a m ih).2.resolve_right fun hb => hn ⟨m + 1, by omega, hb⟩

/-- A leftmost robot among the others. -/
private theorem exists_nearest (S : Setting p2 s2 F p g fr tr ev) (a : Fin n) :
    ∃ k, k ≠ a ∧ ∀ l, l ≠ a → p k 1 ≤ p l 1 := by
  have h3 := S.three
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 (by omega)
  obtain ⟨b, hb⟩ := exists_ne a
  obtain ⟨k, hk, hmin⟩ := (Finset.univ.filter fun i => i ≠ a).exists_min_image (fun i => p i 1)
    ⟨b, by simp [hb]⟩
  exact ⟨k, by simpa using hk, fun l hla => hmin l (by simp [hla])⟩

/-- **A cycle of the leftmost robot under the invariant**: from an idle time `s` to an idle time
`T`, with a *Look* from the same position whose computed light is `off`. -/
private theorem inv_cycle (S : Setting p2 s2 F p g fr tr ev) {a : Fin n} {s : ℕ}
    (hI : ∀ t, s ≤ t → UniqueInv (runRuleTwo p2 s2 F) p a (g t)) (h : (g s).ph a = .idle) :
    ∃ l T, s ≤ T ∧ (g T).ph a = .idle ∧ (g l).pos a = (g s).pos a ∧
      (∀ i, i ≠ a → (g l).pos i = p i) ∧ (∀ i, i ≠ a → (g l).pos a 1 < p i 1) ∧
      (∀ i, (g l).lt i = off) ∧ Function.Injective (g l).pos ∧
      (becomeLeaderTwo (lookView (fr l a) (g l) a)).1 = off ∧
      (g T).pos a = stopPoint ((g s).pos a)
        ((fr l a).toGlobal (becomeLeaderTwo (lookView (fr l a) (g l) a)).2) (tr l a) 1 := by
  obtain ⟨l, c, T, hl, hc, hT, hpos, hlt, hid, hst⟩ := idle_cycle S.run h
  have hIl := hI l hl
  have hp : ∀ i, i ≠ a → (g l).pos i = p i := fun i hi => (hIl.others i hi).1
  have hx : ∀ i, i ≠ a → (g l).pos a 1 < p i 1 := fun i hi => hIl.side.trans_lt (hIl.left i hi)
  have ho : ∀ i, (g l).lt i = off := fun i => by
    by_cases hi : i = a
    · rw [hi]; exact hIl.light
    · exact (hIl.others i hi).2.1
  obtain ⟨h0, h1, hs⟩ := S.axis l a
  have hr := rule_eq h0 h1 hs hp hx ho p2 s2 F
  have hinj : Function.Injective (g l).pos := fun i j hij => by
    by_cases hi : i = a
    · by_cases hj : j = a
      · rw [hi, hj]
      · rw [hi, hp j hj] at hij
        have := hx j hj
        rw [hij] at this; exact absurd this (lt_irrefl _)
    · by_cases hj : j = a
      · rw [hj, hp i hi] at hij
        have := hx i hi
        rw [← hij] at this; exact absurd this (lt_irrefl _)
      · rw [hp i hi, hp j hj] at hij; exact S.inj hij
  rw [hr] at hlt hst
  rw [hpos] at hst
  exact ⟨l, T, hT, hid, hpos, hp, hx, ho, hinj,
    hlt.symm.trans (hI (c + 1) (by omega)).light, hst⟩

/-- **A cycle in a free column**: the robot was not past all robots by `4`, and it is idle again in
the same column, at least `1` further on a side `d` that was not worse. -/
private theorem climb_cycle (S : Setting p2 s2 F p g fr tr ev) {a : Fin n} {s : ℕ}
    (hI : ∀ t, s ≤ t → UniqueInv (runRuleTwo p2 s2 F) p a (g t))
    (hC : UniqueCleared (runRuleTwo p2 s2 F) p a (g s)) :
    (∀ d : ℝ, d = 1 ∨ d = -1 → ¬ ∀ i, i ≠ a → d * p i 0 + 4 ≤ d * (g s).pos a 0) ∧
      ∃ T, s ≤ T ∧ UniqueCleared (runRuleTwo p2 s2 F) p a (g T) ∧
        ∃ d : ℝ, (d = 1 ∨ d = -1) ∧
          (∃ m, m ≠ a ∧ ∀ l, l ≠ a → d * (p l 0 - (g s).pos a 0) / (p l 1 - (g s).pos a 1) ≤
            -(d * (p m 0 - (g s).pos a 0) / (p m 1 - (g s).pos a 1))) ∧
          (g T).pos a 1 = (g s).pos a 1 ∧ 1 ≤ d * ((g T).pos a 0 - (g s).pos a 0) := by
  obtain ⟨-, hid, hcol⟩ := hC
  obtain ⟨l, T, hT, hTi, hpos, hp, hx, ho, hinj, hoff, hst⟩ := inv_cycle S hI hid
  obtain ⟨k, hk, hmin⟩ := exists_nearest S a
  obtain ⟨h0, h1, hs⟩ := S.axis l a
  obtain ⟨hnr, d, hd, hw, e1, e0⟩ := climb_effect h0 h1 hs hp hx ho hinj hk hmin
    (by rw [hpos]; exact hcol k hk) hoff
  rw [hpos] at hnr hw e1 e0
  generalize (fr l a).toGlobal (becomeLeaderTwo (lookView (fr l a) (g l) a)).2 = D at hst e1 e0
  obtain ⟨r, hr0, hr1, hr, hco⟩ := stop_coord ((g s).pos a) D (tr l a)
  have p1 : (g T).pos a 1 = (g s).pos a 1 := by rw [hst, hco, e1]; ring
  refine ⟨hnr, T, hT, ⟨hI T hT, hTi, fun i hi => by rw [p1]; exact hcol i hi⟩, d, hd, hw, p1, ?_⟩
  have p0 : d * ((g T).pos a 0 - (g s).pos a 0) = r * (d * (D 0 - (g s).pos a 0)) := by
    rw [hst, hco]; ring
  rw [p0]
  rcases hr with rfl | hr
  · linarith
  · have hd2 : d * d = 1 := by rcases hd with rfl | rfl <;> norm_num
    have hdist : dist ((g s).pos a) D = d * (D 0 - (g s).pos a 0) := by
      have h2 := dist_sq2 ((g s).pos a) D
      have h3 : (d * (D 0 - (g s).pos a 0)) ^ 2 = dist ((g s).pos a) D ^ 2 := by
        rw [h2, e1]
        calc _ = d * d * (D 0 - (g s).pos a 0) ^ 2 := by ring
          _ = _ := by rw [hd2]; ring
      exact ((sq_eq_sq₀ (by linarith) dist_nonneg).1 h3).symm
    rwa [hdist] at hr

/-- **Moving to the side `d` makes `d` strictly preferred**, if it was not worse before. -/
private theorem prefers_of_move {a : Fin n} {d : ℝ} {x y : P} (hx : ∀ l, l ≠ a → x 1 < p l 1)
    (hw : ∃ m, m ≠ a ∧ ∀ l, l ≠ a → d * (p l 0 - x 0) / (p l 1 - x 1) ≤
      -(d * (p m 0 - x 0) / (p m 1 - x 1)))
    (h1 : y 1 = x 1) (h0 : 1 ≤ d * (y 0 - x 0)) : Prefers d p a y := by
  obtain ⟨m, hm, hw⟩ := hw
  have key : ∀ l, l ≠ a → d * (p l 0 - y 0) / (p l 1 - y 1) <
      d * (p l 0 - x 0) / (p l 1 - x 1) := fun l hl => by
    rw [h1]
    exact div_lt_div_of_pos_right (by linarith) (sub_pos.2 (hx l hl))
  exact ⟨m, hm, fun l hl => ((key l hl).trans_le (hw l hl)).trans (neg_lt_neg (key m hm))⟩

end Run

/-! ## The four obligations -/

/-- **Obligation 4 of design 6920** (our repaired program): the leftmost robot makes a free column.
Every cycle ends in the free column or at least `1` further to the left. -/
theorem uniqueClears : SeesSomeLeft → UniqueStep → UniqueClears := by
  intro _ h3 n p2 s2 F p g fr tr ev S a t hI
  by_cases hB : ∃ t', t' ≥ t ∧ LeaderBoundary (runRuleTwo p2 s2 F) (g t')
  · obtain ⟨t', h, hb⟩ := hB; exact ⟨t', h, Or.inl hb⟩
  have hinv := inv_forever h3 S hI hB
  obtain ⟨k, hk, hmin⟩ := exists_nearest S a
  have main : ∀ N : ℕ, ∀ s, t ≤ s → (g s).ph a = .idle → (g s).pos a 1 ≤ p k 1 - 2 + N →
      ∃ t', t' ≥ t ∧ UniqueCleared (runRuleTwo p2 s2 F) p a (g t') := by
    intro N
    induction N with
    | zero =>
      intro s hs hid hle
      exact ⟨s, hs, hinv s hs, hid, fun i hi => by
        have := hmin i hi
        simp only [Nat.cast_zero] at hle
        linarith⟩
    | succ N ih =>
      intro s hs hid hle
      by_cases hc : p k 1 < (g s).pos a 1 + 2
      · obtain ⟨l, T, hT, hTi, hpos, hp, hx, ho, hinj, -, hst⟩ :=
          inv_cycle S (fun t' ht' => hinv t' (hs.trans ht')) hid
        obtain ⟨h0, h1, hsc⟩ := S.axis l a
        obtain ⟨e0, e1⟩ := clear_effect h0 h1 hsc hp hx ho hinj hk hmin (by rw [hpos]; exact hc)
        rw [hpos] at e0
        generalize (fr l a).toGlobal (becomeLeaderTwo (lookView (fr l a) (g l) a)).2 = D
          at hst e0 e1
        obtain ⟨r, hr0, hr1, hr, hco⟩ := stop_coord ((g s).pos a) D (tr l a)
        refine ih T (hs.trans hT) hTi ?_
        have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
        rw [hst, hco, e1]
        rcases hr with rfl | hr
        · linarith
        · have hdist : dist ((g s).pos a) D = (g s).pos a 1 - (p k 1 - 2) := by
            have h2 := dist_sq2 ((g s).pos a) D
            rw [e0, e1, sub_self, zero_pow two_ne_zero, zero_add] at h2
            exact (sq_eq_sq₀ dist_nonneg (by linarith)).1 h2
          rw [hdist] at hr
          push_cast at hle
          linarith
      · exact ⟨s, hs, hinv s hs, hid, fun i hi => by linarith [hmin i hi, not_lt.1 hc]⟩
  obtain ⟨s, hs, hid⟩ := idle_later S.run a t
  obtain ⟨N, hN⟩ := exists_nat_ge ((g s).pos a 1 - (p k 1 - 2))
  obtain ⟨t', h, hc⟩ := main N s hs hid (by linarith)
  exact ⟨t', h, Or.inr hc⟩

/-- **Obligation 5 of design 6920** (our repaired program): in a free column one side is preferred
strictly after at most one move. -/
theorem uniqueTurns : SeesSomeLeft → UniqueStep → UniqueTurns := by
  intro _ h3 n p2 s2 F p g fr tr ev S a t hC
  by_cases hB : ∃ t', t' ≥ t ∧ LeaderBoundary (runRuleTwo p2 s2 F) (g t')
  · obtain ⟨t', h, hb⟩ := hB; exact ⟨t', h, Or.inl hb⟩
  obtain ⟨-, T, hT, hCT, d, hd, hw, e1, e0⟩ := climb_cycle S (inv_forever h3 S hC.1 hB) hC
  exact ⟨T, hT, Or.inr ⟨d, hd, hCT,
    prefers_of_move (fun l hl => by linarith [hC.2.2 l hl]) hw e1 e0⟩⟩

/-- **Obligation 6 of design 6920** (our repaired program): a climbing robot keeps its side and
climbs by at least `1`. -/
theorem uniqueClimbs : SeesSomeLeft → UniqueStep → UniqueClimbs := by
  intro _ h3 n p2 s2 F p g fr tr ev S a t d hd hC
  by_cases hB : ∃ t', t' ≥ t ∧ LeaderBoundary (runRuleTwo p2 s2 F) (g t')
  · obtain ⟨t', h, hb⟩ := hB; exact ⟨t', h, Or.inl hb⟩
  obtain ⟨hC, m, hm, hpref⟩ := hC
  obtain ⟨-, T, hT, hCT, d', hd', hw, e1, e0⟩ := climb_cycle S (inv_forever h3 S hC.1 hB) hC
  have hdd : d' = d := by
    by_contra hne
    have hneg : d' = -d := by
      rcases hd with rfl | rfl <;> rcases hd' with rfl | rfl <;> first
        | exact absurd rfl hne
        | norm_num
    obtain ⟨m', hm', hw⟩ := hw
    have q1 := hpref m' hm'
    have q2 := hw m hm
    rw [hneg] at q2
    simp only [neg_mul, neg_div, neg_neg] at q2
    linarith
  subst hdd
  exact ⟨T, hT, Or.inr ⟨⟨hCT, prefers_of_move (fun l hl => by linarith [hC.2.2 l hl]) hw e1 e0⟩,
    by linarith⟩⟩

/-- **Obligation 7 of design 6920** (our repaired program): once the leftmost robot has passed all
robots by `4` it becomes leader. -/
theorem uniqueStops : SeesSomeLeft → UniqueStep → UniqueStops := by
  intro _ h3 n p2 s2 F p g fr tr ev S a t d hd hC hpast
  by_contra hB
  exact (climb_cycle S (inv_forever h3 S hC.1.1 hB) hC.1).1 d hd hpast

end

end MobilityMatters.Survey.PatternFormation.BoseFat.Two
