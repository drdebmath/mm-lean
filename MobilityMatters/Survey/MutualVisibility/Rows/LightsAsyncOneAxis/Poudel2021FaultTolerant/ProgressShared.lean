module

public import MobilityMatters.Survey.MutualVisibility.Rows.LightsAsyncOneAxis.Poudel2021FaultTolerant.SafetyDest
public import MobilityMatters.Survey.MutualVisibility.Rows.LightsAsyncOneAxis.Poudel2021FaultTolerant.SafetySight
public import MobilityMatters.Survey.MutualVisibility.Shared.PwRuleOff

@[expose] public section

/-!
# Mutual visibility, Lights ASYNC one axis ([Poudel2021FaultTolerant]): event facts shared by the `poudelProg` and `poudelProgNC` progress files

Cleanup tasks #6432 and #6481.  Status: PROVED.  Each declaration below was stated word for word in
`ProgressFacts` and `ProgressCoreNC` (`pf_*`) or in `ProgressWindow` and `ProgressCoreNC` (`pw_*`),
or in `ProgressOrder` and `ProgressCoreNC` (`po_*`); those files import this one and re-export the names (`export`), so every old name still resolves.

| source | Lean name | status |
| --- | --- | --- |
| event semantics: colour, snapshot and target of a robot after one event | `pf_col_run`, `pf_looked_run`, `pf_moving_run` | PROVED |
| a move to one's own position stays; `Final` is the largest colour | `pf_stop_self`, `pf_final_max` | PROVED |
| a *Look* stores the configuration; a snapshot is kept until the robot's *Compute* | `pw_look`, `pw_keep`, `pw_look_at`, `pw_look_compute` | PROVED |
| branches of `rule` that keep the colour; combinatorial core on a static configuration | `pw_rule_transit`, `pw_rule_off`, `pw_comb` | PROVED |
| order invariant: least colour, non-rigid stop at the start, what an unblocked robot sees | `po_off_min`, `po_stop_ne`, `po_key`, `po_line`, `po_moving_next` | PROVED |
-/

namespace MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.ProgressShared

open MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Common
  MobilityMatters.Formalization MobilityMatters.Plane
open MobilityMatters.Survey.MutualVisibility.Models
open MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.Program
open MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.SafetyDest
open MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.SafetySight

/-- The colour of a robot changes only at its own *Compute* on a snapshot it holds. -/
theorem pf_col_run {n : ℕ} {sys : MobilityMatters.Common.System (Fin n)} {S : Type*}
    {alg : MobilityMatters.Common.Algorithm sys S} {paths : Assemble.PlaneEvents.Paths sys}
    (s : Assemble.PlaneEvents.EState sys S) (adv : sys.Adv) (ev : Assemble.PlaneEvents.Ev n sys.Pos)
    (j : Fin n) :
    ((s.run alg paths adv ev).conf j).1.2 = (s.conf j).1.2 ∨
      (ev = .compute j ∧ ∃ a cf, s.phase j = .looked a cf) := by
  rcases ev with _ | i | i | ⟨i, q⟩ | i
  · exact Or.inl rfl
  · simp only [Assemble.PlaneEvents.EState.run]
    split <;> exact Or.inl rfl
  · simp only [Assemble.PlaneEvents.EState.run]
    split
    · next a cf hph =>
      by_cases hji : j = i
      · subst hji
        exact Or.inr ⟨rfl, a, cf, hph⟩
      · left
        dsimp only
        have h1 := Function.update_apply s.conf i
          (((s.conf i).1.1, paths.write (sys.look a cf i) (s.conf i).1.2
              (alg.compute (s.conf i).2 (sys.look a cf i)).2.1),
            (alg.compute (s.conf i).2 (sys.look a cf i)).1) j
        rw [h1]
        split_ifs
        rfl
    · exact Or.inl rfl
  · simp only [Assemble.PlaneEvents.EState.run]
    split
    · split
      · left
        dsimp only
        have h1 := Function.update_apply s.conf i ((q, (s.conf i).1.2), (s.conf i).2) j
        rw [h1]
        split_ifs with hji
        · subst hji; rfl
        · rfl
      · exact Or.inl rfl
    · exact Or.inl rfl
  · simp only [Assemble.PlaneEvents.EState.run]
    split
    · next y hph =>
      left
      dsimp only
      have h1 := Function.update_apply s.conf i ((y, (s.conf i).1.2), (s.conf i).2) j
      rw [h1]
      split_ifs with hji
      · subst hji; rfl
      · rfl
    · exact Or.inl rfl

/-- A snapshot held after an event was held before it, or is the configuration at the event. -/
theorem pf_looked_run {n : ℕ} {sys : MobilityMatters.Common.System (Fin n)} {S : Type*}
    {alg : MobilityMatters.Common.Algorithm sys S} {paths : Assemble.PlaneEvents.Paths sys}
    (s : Assemble.PlaneEvents.EState sys S) (adv : sys.Adv) (ev : Assemble.PlaneEvents.Ev n sys.Pos)
    (j : Fin n) (a : sys.Adv) (cf : Fin n → sys.Pos × sys.Light)
    (h : (s.run alg paths adv ev).phase j = .looked a cf) :
    s.phase j = .looked a cf ∨ cf = s.seen := by
  rcases ev with _ | i | i | ⟨i, q⟩ | i
  · exact Or.inl h
  · simp only [Assemble.PlaneEvents.EState.run] at h
    split at h
    · dsimp only at h
      by_cases hji : j = i
      · subst hji
        rw [Function.update_self] at h
        injection h with _ h2
        exact Or.inr h2.symm
      · rw [Function.update_of_ne hji] at h
        exact Or.inl h
    · exact Or.inl h
  · simp only [Assemble.PlaneEvents.EState.run] at h
    split at h
    · dsimp only at h
      by_cases hji : j = i
      · subst hji
        rw [Function.update_self] at h
        cases h
      · rw [Function.update_of_ne hji] at h
        exact Or.inl h
    · exact Or.inl h
  · simp only [Assemble.PlaneEvents.EState.run] at h
    split at h
    · split at h <;> exact Or.inl h
    · exact Or.inl h
  · simp only [Assemble.PlaneEvents.EState.run] at h
    split at h
    · dsimp only at h
      by_cases hji : j = i
      · subst hji
        rw [Function.update_self] at h
        cases h
      · rw [Function.update_of_ne hji] at h
        exact Or.inl h
    · exact Or.inl h

/-- A robot moving after an event was moving to the same target, or the event was its *Compute*
on a snapshot it held. -/
theorem pf_moving_run {n : ℕ} {sys : MobilityMatters.Common.System (Fin n)} {S : Type*}
    {alg : MobilityMatters.Common.Algorithm sys S} {paths : Assemble.PlaneEvents.Paths sys}
    (s : Assemble.PlaneEvents.EState sys S) (adv : sys.Adv) (ev : Assemble.PlaneEvents.Ev n sys.Pos)
    (j : Fin n) (y : sys.Pos) (h : (s.run alg paths adv ev).phase j = .moving y) :
    s.phase j = .moving y ∨ (ev = .compute j ∧ ∃ a cf, s.phase j = .looked a cf) := by
  rcases ev with _ | i | i | ⟨i, q⟩ | i
  · exact Or.inl h
  · simp only [Assemble.PlaneEvents.EState.run] at h
    split at h
    · dsimp only at h
      by_cases hji : j = i
      · subst hji
        rw [Function.update_self] at h
        cases h
      · rw [Function.update_of_ne hji] at h
        exact Or.inl h
    · exact Or.inl h
  · simp only [Assemble.PlaneEvents.EState.run] at h
    split at h
    · next a' cf' hph =>
      by_cases hji : j = i
      · subst hji
        exact Or.inr ⟨rfl, a', cf', hph⟩
      · dsimp only at h
        rw [Function.update_of_ne hji] at h
        exact Or.inl h
    · exact Or.inl h
  · simp only [Assemble.PlaneEvents.EState.run] at h
    split at h
    · split at h <;> exact Or.inl h
    · exact Or.inl h
  · simp only [Assemble.PlaneEvents.EState.run] at h
    split at h
    · dsimp only at h
      by_cases hji : j = i
      · subst hji
        rw [Function.update_self] at h
        cases h
      · rw [Function.update_of_ne hji] at h
        exact Or.inl h
    · exact Or.inl h

/-- A move to one's own position stays there (copy of `Compose.stopPoint_self_eq`). -/
theorem pf_stop_self (p : P) (τ δ : ℝ) : stopPoint p p τ δ = p := by
  unfold stopPoint
  split_ifs <;> simp

/-- `Final` is the largest colour. -/
theorem pf_final_max {x : Fin 3} (h : cFinal ≤ x) : x = cFinal := by
  revert h
  fin_cases x <;> decide

/-- A *Look* of a waiting robot stores the adversary's choice and the current configuration. -/
theorem pw_look {n : ℕ} {sys : MobilityMatters.Common.System (Fin n)} {S : Type*}
    {alg : MobilityMatters.Common.Algorithm sys S} {paths : Assemble.PlaneEvents.Paths sys}
    (s : Assemble.PlaneEvents.EState sys S) (adv : sys.Adv) (j : Fin n)
    (h : s.phase j = .idle) :
    (s.run alg paths adv (.look j)).phase j = .looked adv s.seen := by
  simp only [Assemble.PlaneEvents.EState.run, h]
  exact Function.update_self _ _ _

/-- A held snapshot is kept by every event other than the robot's *Compute*. -/
theorem pw_keep {n : ℕ} {sys : MobilityMatters.Common.System (Fin n)} {S : Type*}
    {alg : MobilityMatters.Common.Algorithm sys S} {paths : Assemble.PlaneEvents.Paths sys}
    (s : Assemble.PlaneEvents.EState sys S) (adv : sys.Adv) (ev : Assemble.PlaneEvents.Ev n sys.Pos)
    (j : Fin n) (a : sys.Adv) (cf : Fin n → sys.Pos × sys.Light)
    (h : s.phase j = .looked a cf) (hne : ev ≠ .compute j) :
    (s.run alg paths adv ev).phase j = .looked a cf := by
  rcases ev with _ | i | i | ⟨i, q⟩ | i
  · exact h
  · simp only [Assemble.PlaneEvents.EState.run]
    split
    · next hi =>
      have hji : j ≠ i := by
        rintro rfl
        rw [h] at hi
        cases hi
      dsimp only
      rw [Function.update_of_ne hji]
      exact h
    · exact h
  · have hji : j ≠ i := by
      rintro rfl
      exact hne rfl
    simp only [Assemble.PlaneEvents.EState.run]
    split
    · dsimp only
      rw [Function.update_of_ne hji]
      exact h
    · exact h
  · simp only [Assemble.PlaneEvents.EState.run]
    split
    · split
      · exact h
      · exact h
    · exact h
  · simp only [Assemble.PlaneEvents.EState.run]
    split
    · next y hi =>
      have hji : j ≠ i := by
        rintro rfl
        rw [h] at hi
        cases hi
      dsimp only
      rw [Function.update_of_ne hji]
      exact h
    · exact h

/-- After a *Look* the robot holds the configuration of that time. -/
theorem pw_look_at {n : ℕ} {sys : MobilityMatters.Common.System (Fin n)} {S : Type*}
    {alg : MobilityMatters.Common.Algorithm sys S} {paths : Assemble.PlaneEvents.Paths sys}
    (r : Assemble.PlaneEvents.ERun sys alg paths) {a : ℕ} {j : Fin n} (hl : r.Looks a j) :
    (r.state (a + 1)).phase j = .looked (r.adv a) (r.state a).seen := by
  show ((r.state a).run alg paths (r.adv a) (r.ev a)).phase j = _
  rw [hl.1]
  exact pw_look (r.state a) (r.adv a) j hl.2

/-- **Between a *Look* and a completed cycle there is a *Compute* on the snapshot of the
*Look*.** -/
theorem pw_look_compute {n : ℕ} {sys : MobilityMatters.Common.System (Fin n)} {S : Type*}
    {alg : MobilityMatters.Common.Algorithm sys S} {paths : Assemble.PlaneEvents.Paths sys}
    (r : Assemble.PlaneEvents.ERun sys alg paths) {a b : ℕ} {j : Fin n} (hl : r.Looks a j)
    (hab : a ≤ b) (hc : r.Completes b j) :
    ∃ c, a < c ∧ c < b ∧ r.ev c = .compute j ∧
      (r.state c).phase j = .looked (r.adv a) (r.state a).seen := by
  have h1 := pw_look_at r hl
  obtain ⟨-, y, hby⟩ := hc
  have hab' : a + 1 ≤ b := by
    by_contra hlt
    have hab2 : a = b := by omega
    have hidle := hl.2
    rw [hab2] at hidle
    rw [hidle] at hby
    cases hby
  have key : ∀ t, a + 1 ≤ t → t ≤ b →
      (r.state t).phase j = .looked (r.adv a) (r.state a).seen ∨
        ∃ c, a < c ∧ c < t ∧ r.ev c = .compute j ∧
          (r.state c).phase j = .looked (r.adv a) (r.state a).seen := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => intro _; exact Or.inl h1
    | succ t ht ih =>
      intro htb
      rcases ih (by omega) with h | ⟨c, hc1, hc2, hc3, hc4⟩
      · by_cases hce : r.ev t = .compute j
        · exact Or.inr ⟨t, by omega, by omega, hce, h⟩
        · exact Or.inl (pw_keep (r.state t) (r.adv t) (r.ev t) j _ _ h hce)
      · exact Or.inr ⟨c, hc1, by omega, hc3, hc4⟩
  rcases key b hab' le_rfl with h | h
  · rw [hby] at h
    cases h
  · exact h

/-- A `Transit` robot that stays `Transit` is blocked. -/
theorem pw_rule_transit (p : P) (O : Finset (P × Fin 3)) (h : (rule p cTransit O).1 = cTransit) :
    blocked p O := by
  unfold rule at h
  rw [ite_eq_right (by decide : ¬ cTransit = cFinal), ite_eq_left rfl] at h
  by_contra hb
  rw [ite_eq_right hb] at h
  exact absurd h (by show ¬ cFinal = cTransit; decide)

/-- An `Off` robot that is not blocked and is an endpoint of its line changes colour. -/
theorem pw_rule_off (p : P) (O : Finset (P × Fin 3)) (hb : ¬ blocked p O) (he : endpoint p O)
    (h : (rule p cOff O).1 = cOff) : False :=
  MobilityMatters.Survey.MutualVisibility.Shared.PwRuleOff.pw_rule_off p O hb he h

open MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.SafetySight in
/-- **The combinatorial core**: in a configuration where every robot that is not `Off` is strictly
South of every `Off` robot, the robots that are not `Final` cannot all keep their colour under
`rule`. -/
theorem pw_comb {k : ℕ} (C : Fin k → P × Fin 3)
    (hord : ∀ i j, (C i).2 ≠ cOff → (C j).2 = cOff → (C i).1 1 < (C j).1 1)
    (hrule : ∀ j, (C j).2 ≠ cFinal → (rule (C j).1 (C j).2 (gview C j)).1 = (C j).2)
    (hne : ∃ j, (C j).2 ≠ cFinal) : False := by
  classical
  by_cases hT : ∃ j, (C j).2 = cTransit
  · -- the lowest `Transit` robot would turn `Final`
    have hne' : (Finset.univ.filter (fun j => (C j).2 = cTransit)).Nonempty := by
      obtain ⟨j, hj⟩ := hT
      exact ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩⟩
    obtain ⟨j, hjm, hmin⟩ := Finset.exists_min_image _ (fun j => (C j).1 1) hne'
    have hjT : (C j).2 = cTransit := (Finset.mem_filter.1 hjm).2
    have hr := hrule j (by rw [hjT]; decide)
    rw [hjT] at hr
    obtain ⟨x, hx, hxF⟩ := pw_rule_transit _ _ hr
    unfold southL at hx
    rw [Finset.mem_filter] at hx
    obtain ⟨hxv, hxs⟩ := hx
    obtain ⟨m, -, rfl⟩ := (mem_gview C j x).1 hxv
    by_cases hmO : (C m).2 = cOff
    · have h1 := hord j m (by rw [hjT]; decide) hmO
      linarith
    · have hmT : (C m).2 = cTransit := by
        by_contra hmT
        exact hmO (pg_off hxF hmT)
      have h1 := hmin m (Finset.mem_filter.2 ⟨Finset.mem_univ _, hmT⟩)
      linarith
  · -- the leftmost robot of the lowest `Off` line would change colour
    have hnT : ∀ j, (C j).2 ≠ cTransit := fun j h => hT ⟨j, h⟩
    obtain ⟨i0, hi0⟩ := hne
    have hi0O : (C i0).2 = cOff := pg_off hi0 (hnT i0)
    have hO : (Finset.univ.filter (fun j => (C j).2 = cOff)).Nonempty :=
      ⟨i0, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi0O⟩⟩
    obtain ⟨m0, hm0, hmin0⟩ := Finset.exists_min_image _ (fun j => (C j).1 1) hO
    have hA : (Finset.univ.filter
        (fun j => (C j).2 = cOff ∧ (C j).1 1 = (C m0).1 1)).Nonempty :=
      ⟨m0, Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hm0).2, rfl⟩⟩
    obtain ⟨i, hi, hmini⟩ := Finset.exists_min_image _ (fun j => (C j).1 0) hA
    obtain ⟨hiO, hih⟩ := (Finset.mem_filter.1 hi).2
    have hr := hrule i (by rw [hiO]; decide)
    rw [hiO] at hr
    have hnb : ¬ blocked (C i).1 (gview C i) := by
      rintro ⟨x, hx, hxF⟩
      unfold southL at hx
      rw [Finset.mem_filter] at hx
      obtain ⟨hxv, hxs⟩ := hx
      obtain ⟨m, -, rfl⟩ := (mem_gview C i x).1 hxv
      have hmO : (C m).2 = cOff := pg_off hxF (hnT m)
      have h1 := hmin0 m (Finset.mem_filter.2 ⟨Finset.mem_univ _, hmO⟩)
      linarith
    have hend : endpoint (C i).1 (gview C i) := by
      unfold endpoint
      rintro ⟨⟨x, hx⟩, -⟩
      rw [Finset.mem_filter] at hx
      obtain ⟨hxl, hx0⟩ := hx
      unfold lineL at hxl
      rw [Finset.mem_filter] at hxl
      obtain ⟨hxv, hx1, -⟩ := hxl
      obtain ⟨m, -, rfl⟩ := (mem_gview C i x).1 hxv
      by_cases hmO : (C m).2 = cOff
      · have h1 := hmini m (Finset.mem_filter.2 ⟨Finset.mem_univ _, hmO, hx1.trans hih⟩)
        linarith
      · have h1 := hord m i hmO hiO
        linarith
    exact pw_rule_off _ _ hnb hend hr

/-! ## Order-invariant helpers shared by `ProgressOrder` and `ProgressCoreNC` (#6481) -/

/-- `Off` is the least colour. -/
theorem po_off_min {x : Fin 3} (h : x ≤ cOff) : x = cOff := by
  revert h
  fin_cases x <;> decide

/-- A non-rigid stop (minimum `1`) at the start point means the target is the start point. -/
theorem po_stop_ne {p D : P} {τ : ℝ} (h : stopPoint p D τ 1 = p) : D = p := by
  rcases stopPoint_reaches_or_far p D τ 1 with h1 | h1
  · exact h1.symm.trans h
  · rw [h, dist_self] at h1
    linarith

open MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.SafetySight in
/-- **What an unblocked robot sees South**: if some robot is South of `i`, a robot in sight South
of `i`, at least as high, is `Final`. -/
theorem po_key {k : ℕ} (cf : Fin k → P × Fin 3) (i j : Fin k)
    (hnb : ¬ blocked (cf i).1 (gview cf i)) (hj : (cf j).1 1 < (cf i).1 1) :
    ∃ m, (cf m).2 = cFinal ∧ (cf m).1 1 < (cf i).1 1 ∧ (cf j).1 1 ≤ (cf m).1 1 := by
  obtain ⟨m, hmi, hsee, hm1, hjm⟩ := exists_seen_south_above (fun l => (cf l).1) i j hj
  refine ⟨m, ?_, hm1, hjm⟩
  by_contra hne
  apply hnb
  refine ⟨cf m, ?_, hne⟩
  unfold southL
  rw [Finset.mem_filter]
  exact ⟨(mem_gview cf i (cf m)).2 ⟨m, Or.inr ⟨hmi, hsee⟩, rfl⟩, hm1⟩

open MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.SafetySight in
/-- **A robot that sees nobody on its line has nobody else on it.** -/
theorem po_line {k : ℕ} (cf : Fin k → P × Fin 3) (i j : Fin k)
    (hnl : ¬ (lineL (cf i).1 (gview cf i)).Nonempty) (hy : (cf j).1 1 = (cf i).1 1)
    (hne : (cf j).1 ≠ (cf i).1) : False := by
  have hx : (cf j).1 0 ≠ (cf i).1 0 := fun h0 => hne (Geometry.g_ext h0 hy)
  rcases lt_or_gt_of_ne hx with hlt | hlt
  · obtain ⟨m, hmi, hsee, hm1, hm0⟩ := exists_seen_line_left (fun l => (cf l).1) i j hy hlt
    apply hnl
    refine ⟨cf m, ?_⟩
    unfold lineL
    rw [Finset.mem_filter]
    refine ⟨(mem_gview cf i (cf m)).2 ⟨m, Or.inr ⟨hmi, hsee⟩, rfl⟩, hm1, fun h => ?_⟩
    have h' : (cf m).1 0 = (cf i).1 0 := by rw [h]
    exact absurd h' (ne_of_lt hm0)
  · obtain ⟨m, hmi, hsee, hm1, hm0⟩ := exists_seen_line_right (fun l => (cf l).1) i j hy hlt
    apply hnl
    refine ⟨cf m, ?_⟩
    unfold lineL
    rw [Finset.mem_filter]
    refine ⟨(mem_gview cf i (cf m)).2 ⟨m, Or.inr ⟨hmi, hsee⟩, rfl⟩, hm1, fun h => ?_⟩
    have h' : (cf m).1 0 = (cf i).1 0 := by rw [h]
    exact absurd h' (ne_of_gt hm0)

/-- A moving robot keeps its target after an event, or has reached it. -/
theorem po_moving_next {n : ℕ} {sys : MobilityMatters.Common.System (Fin n)} {S : Type*}
    {alg : MobilityMatters.Common.Algorithm sys S} {paths : Assemble.PlaneEvents.Paths sys}
    (s : Assemble.PlaneEvents.EState sys S) (adv : sys.Adv) (ev : Assemble.PlaneEvents.Ev n sys.Pos)
    (j : Fin n) (y0 : sys.Pos) (hph : s.phase j = .moving y0) :
    (s.run alg paths adv ev).phase j = .moving y0 ∨ ((s.run alg paths adv ev).conf j).1.1 = y0 := by
  rcases ev with _ | i | i | ⟨i, q⟩ | i
  · exact Or.inl hph
  · simp only [Assemble.PlaneEvents.EState.run]
    split
    · next hi =>
      have hji : j ≠ i := by
        rintro rfl
        rw [hph] at hi
        cases hi
      left
      dsimp only
      rw [Function.update_of_ne hji]
      exact hph
    · exact Or.inl hph
  · simp only [Assemble.PlaneEvents.EState.run]
    split
    · next a cf hi =>
      have hji : j ≠ i := by
        rintro rfl
        rw [hph] at hi
        cases hi
      left
      dsimp only
      rw [Function.update_of_ne hji]
      exact hph
    · exact Or.inl hph
  · simp only [Assemble.PlaneEvents.EState.run]
    split
    · split
      · exact Or.inl hph
      · exact Or.inl hph
    · exact Or.inl hph
  · simp only [Assemble.PlaneEvents.EState.run]
    split
    · next y hi =>
      have h1 := Function.update_apply s.conf i ((y, (s.conf i).1.2), (s.conf i).2) j
      by_cases hji : j = i
      · subst hji
        have hy : y = y0 := by
          rw [hph] at hi
          injection hi with h
          exact h.symm
        right
        dsimp only
        rw [h1]
        split_ifs <;> first | exact hy | exact absurd rfl ‹_›
      · left
        dsimp only
        rw [Function.update_of_ne hji]
        exact hph
    · exact Or.inl hph

end MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.ProgressShared
