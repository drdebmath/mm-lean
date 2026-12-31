module

public import MobilityMatters.Survey.Gathering.BhagatCrashOneAxisProgram

@[expose] public section

/-!
# `GatheringObstructed`: a correct robot at maximal height looks from that point

Hub task #1222 piece ([Bhagat2016Faulttolerant] §4.3, Lemma 6 and Theorem 3): from some time on, a correct robot standing at height `h` looks from that same point at some time `≥ T`.

Proof: after every correct robot has completed a cycle after `T`, a correct robot `c` at height
`h` is waiting (its next *Look* is at the same point), or has looked (from this point, at a time
`≥ T`), or moves to `y` from its *Look* point `q`.  Every target of a correct robot after `T₀` is at
height `≤ h` (it arrives there).  If `q` is below `h`, the point at height `h` of `[q, y]` is `y`:
the robot arrives and its next *Look* is at `y`.  If `q` is at height `h`, nothing is North of `q`,
so the destination is `q` or off the line of `q`, and the point at height `h` of `[q, y]` is `q`.

| Source | Lean name | Status |
|---|---|---|
| [Bhagat2016Faulttolerant] §4.3, step of Lemma 6 / Theorem 3 | `top_looks` | PROVED |
-/

namespace MobilityMatters.Survey.Gathering.BhagatCrashOneAxisTopRevisit

open MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Plane
open MobilityMatters.Survey.Gathering.BhagatCrashOneAxisProgram

/-- **One event, read on the phase of robot `j`**: unchanged; or `j` looks; or `j` computes; or
`j` completes its cycle. -/
theorem tr_phase_ev {n : ℕ} {sys : MobilityMatters.Common.System (Fin n)} {S : Type*}
    {alg : MobilityMatters.Common.Algorithm sys S} {paths : Assemble.PlaneEvents.Paths sys}
    (s : Assemble.PlaneEvents.EState sys S) (adv : sys.Adv) (e : Assemble.PlaneEvents.Ev n sys.Pos)
    (j : Fin n) :
    (s.run alg paths adv e).phase j = s.phase j ∨
    (e = .look j ∧ s.phase j = .idle ∧ (s.run alg paths adv e).phase j = .looked adv s.seen) ∨
    (e = .compute j ∧ (∃ a cf, s.phase j = .looked a cf) ∧
      ∃ y, (s.run alg paths adv e).phase j = .moving y) ∨
    (e = .arrive j ∧ (∃ y, s.phase j = .moving y) ∧ (s.run alg paths adv e).phase j = .idle) := by
  rcases e with _ | i | i | ⟨i, q⟩ | i
  · exact Or.inl rfl
  · simp only [Assemble.PlaneEvents.EState.run]
    split
    · next hph =>
      dsimp only
      by_cases hji : j = i
      · subst hji
        exact Or.inr (Or.inl ⟨rfl, hph, Function.update_self _ _ _⟩)
      · exact Or.inl (Function.update_of_ne hji _ _)
    · exact Or.inl rfl
  · simp only [Assemble.PlaneEvents.EState.run]
    split
    · next a cf hph =>
      dsimp only
      by_cases hji : j = i
      · subst hji
        exact Or.inr (Or.inr (Or.inl ⟨rfl, ⟨a, cf, hph⟩, _, Function.update_self _ _ _⟩))
      · exact Or.inl (Function.update_of_ne hji _ _)
    · exact Or.inl rfl
  · simp only [Assemble.PlaneEvents.EState.run]
    split
    · split <;> exact Or.inl rfl
    · exact Or.inl rfl
  · simp only [Assemble.PlaneEvents.EState.run]
    split
    · next y hph =>
      dsimp only
      by_cases hji : j = i
      · subst hji
        exact Or.inr (Or.inr (Or.inr ⟨rfl, ⟨y, hph⟩, Function.update_self _ _ _⟩))
      · exact Or.inl (Function.update_of_ne hji _ _)
    · exact Or.inl rfl

/-- **One event, seen by robot `c`**: nothing changes for `c`; or `c` looks; or `c` computes
(and stays put); or `c` moves along its segment; or `c` completes its cycle at its target. -/
theorem tr_step {axes : PlaneAxes} {k : ℕ} {alg : PlaneAlgo axes k}
    (r : PlaneEventRun axes alg) (t : ℕ) (c : Fin k) :
    ((r.state (t + 1)).phase c = (r.state t).phase c ∧ r.posAt (t + 1) c = r.posAt t c) ∨
    (r.Looks t c ∧ (r.state (t + 1)).phase c = .looked (r.adv t) (r.state t).seen ∧
      r.posAt (t + 1) c = r.posAt t c) ∨
    (r.ev t = .compute c ∧ (∃ a cf, (r.state t).phase c = .looked a cf) ∧
      (∃ y, (r.state (t + 1)).phase c = .moving y) ∧ r.posAt (t + 1) c = r.posAt t c) ∨
    (∃ y : P, (r.state t).phase c = .moving y ∧ (r.state (t + 1)).phase c = .moving y ∧
      r.posAt (t + 1) c ∈ segment ℝ (r.posAt t c) y) ∨
    (r.Completes t c ∧ (r.state (t + 1)).phase c = .idle ∧
      ∃ y : P, (r.state t).phase c = .moving y ∧ r.posAt (t + 1) c = y) := by
  have hpos : r.posAt (t + 1) c = r.posAt t c ∨ ∃ y : P, (r.state t).phase c = .moving y ∧
      (r.posAt (t + 1) c ∈ segment ℝ (r.posAt t c) y ∨ r.posAt (t + 1) c = y) :=
    Assemble.PlaneEvents.EState.pos_run (alg := PlaneAlgo.algorithm axes alg)
      (paths := MobilityMatters.Assemble.PlaneEvents.planePaths axes alg)
      (r.state t) (r.adv t) (r.ev t) c
  have hph : (r.state (t + 1)).phase c = (r.state t).phase c ∨
      (r.ev t = .look c ∧ (r.state t).phase c = .idle ∧
        (r.state (t + 1)).phase c = .looked (r.adv t) (r.state t).seen) ∨
      (r.ev t = .compute c ∧ (∃ a cf, (r.state t).phase c = .looked a cf) ∧
        ∃ y, (r.state (t + 1)).phase c = .moving y) ∨
      (r.ev t = .arrive c ∧ (∃ y, (r.state t).phase c = .moving y) ∧
        (r.state (t + 1)).phase c = .idle) :=
    tr_phase_ev (alg := PlaneAlgo.algorithm axes alg)
      (paths := MobilityMatters.Assemble.PlaneEvents.planePaths axes alg)
      (r.state t) (r.adv t) (r.ev t) c
  rcases hph with h1 | ⟨hev, hi, h1⟩ | ⟨hev, ⟨a, cf, hl⟩, ⟨y, h1⟩⟩ | ⟨hev, ⟨y, hy⟩, h1⟩
  · rcases hpos with h2 | ⟨y, hy, h2 | h2⟩
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨y, hy, h1.trans hy, h2⟩)))
    · refine Or.inr (Or.inr (Or.inr (Or.inl ⟨y, hy, h1.trans hy, ?_⟩)))
      rw [h2]
      exact right_mem_segment ℝ _ _
  · rcases hpos with h2 | ⟨y, hy, -⟩
    · exact Or.inr (Or.inl ⟨⟨hev, hi⟩, h1, h2⟩)
    · rw [hi] at hy; cases hy
  · rcases hpos with h2 | ⟨y', hy', -⟩
    · exact Or.inr (Or.inr (Or.inl ⟨hev, ⟨a, cf, hl⟩, ⟨y, h1⟩, h2⟩))
    · rw [hl] at hy'; cases hy'
  · have h2 : r.posAt (t + 1) c = y := by
      have := Assemble.PlaneEvents.EState.pos_arrive (alg := PlaneAlgo.algorithm axes alg)
        (paths := MobilityMatters.Assemble.PlaneEvents.planePaths axes alg)
        (r.state t) (r.adv t) c hy
      rw [← hev] at this
      exact this
    exact Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨hev, y, hy⟩, h1, y, hy, h2⟩)))

/-- The phase of a robot is waiting, a snapshot, or a target. -/
theorem tr_cases {axes : PlaneAxes} {k : ℕ} {alg : PlaneAlgo axes k}
    (r : PlaneEventRun axes alg) (t : ℕ) (c : Fin k) :
    (r.state t).phase c = .idle ∨ (∃ a cf, (r.state t).phase c = .looked a cf) ∨
      ∃ y : P, (r.state t).phase c = .moving y := by
  cases h : (r.state t).phase c with
  | idle => exact Or.inl rfl
  | looked a cf => exact Or.inr (Or.inl ⟨a, cf, rfl⟩)
  | moving y => exact Or.inr (Or.inr ⟨y, rfl⟩)

/-- After a completed cycle the robot waits. -/
theorem tr_idle_after {axes : PlaneAxes} {k : ℕ} {alg : PlaneAlgo axes k}
    (r : PlaneEventRun axes alg) (t : ℕ) (c : Fin k) (h : r.Completes t c) :
    (r.state (t + 1)).phase c = .idle := by
  rcases tr_step r t c with ⟨h1, -⟩ | ⟨⟨h0, -⟩, -⟩ | ⟨h0, -⟩ | ⟨y, -, -, -⟩ | ⟨-, h1, -⟩
  · obtain ⟨hev, y, hy⟩ := h
    exfalso
    have h' : ((r.state t).run (PlaneAlgo.algorithm axes alg)
        (MobilityMatters.Assemble.PlaneEvents.planePaths axes alg) (r.adv t) (.arrive c)).phase c
          = .idle := by
      simp [Assemble.PlaneEvents.EState.run, hy]
    rw [← hev] at h'
    have h'' : (r.state (t + 1)).phase c = .idle := h'
    rw [h1, hy] at h''
    cases h''
  · rw [h.1] at h0; cases h0
  · rw [h.1] at h0; cases h0
  · obtain ⟨hev, y', hy⟩ := h
    have h' : ((r.state t).run (PlaneAlgo.algorithm axes alg)
        (MobilityMatters.Assemble.PlaneEvents.planePaths axes alg) (r.adv t) (.arrive c)).phase c
          = .idle := by
      simp [Assemble.PlaneEvents.EState.run, hy]
    rw [← hev] at h'
    exact h'
  · exact h1

/-- A snapshot held at time `t`, after the robot waited at time `t₁`, comes from a *Look* at a time
in between, from the robot's present point. -/
theorem tr_looked_origin {axes : PlaneAxes} {k : ℕ} {alg : PlaneAlgo axes k}
    (r : PlaneEventRun axes alg) (c : Fin k) (t₁ : ℕ)
    (hidle : (r.state t₁).phase c = .idle) :
    ∀ t ≥ t₁, ∀ a cf, (r.state t).phase c = .looked a cf →
      ∃ s, t₁ ≤ s ∧ s < t ∧ r.Looks s c ∧ cf = (r.state s).seen ∧ r.posAt s c = r.posAt t c := by
  intro t ht
  induction t, ht using Nat.le_induction with
  | base =>
    intro a cf h
    rw [hidle] at h
    cases h
  | succ t ht ih =>
    intro a cf h
    rcases tr_step r t c with ⟨h1, h2⟩ | ⟨hL, h1, h2⟩ | ⟨-, -, ⟨y, h1⟩, -⟩ | ⟨y, -, h1, -⟩ |
        ⟨-, h1, -⟩
    · rw [h1] at h
      obtain ⟨s, a1, a2, a3, a4, a5⟩ := ih a cf h
      exact ⟨s, a1, by omega, a3, a4, a5.trans h2.symm⟩
    · rw [h1] at h
      cases h
      exact ⟨t, ht, by omega, hL, rfl, h2.symm⟩
    · rw [h1] at h; cases h
    · rw [h1] at h; cases h
    · rw [h1] at h; cases h

/-- A target held at time `t`, after the robot waited at time `t₁`, was set by a *Compute* at a time
`u` in between, and the robot is on the segment from its point at `u` to the target. -/
theorem tr_moving_origin {axes : PlaneAxes} {k : ℕ} {alg : PlaneAlgo axes k}
    (r : PlaneEventRun axes alg) (c : Fin k) (t₁ : ℕ)
    (hidle : (r.state t₁).phase c = .idle) :
    ∀ t ≥ t₁, ∀ y : P, (r.state t).phase c = .moving y →
      ∃ u, t₁ ≤ u ∧ u < t ∧ r.ev u = .compute c ∧ (∃ a cf, (r.state u).phase c = .looked a cf) ∧
        (r.state (u + 1)).phase c = .moving y ∧ r.posAt t c ∈ segment ℝ (r.posAt u c) y := by
  intro t ht
  induction t, ht using Nat.le_induction with
  | base =>
    intro y h
    rw [hidle] at h
    cases h
  | succ t ht ih =>
    intro y h
    rcases tr_step r t c with ⟨h1, h2⟩ | ⟨-, h1, -⟩ | ⟨hev, hl, -, h2⟩ | ⟨y', h0, h1, h2⟩ |
        ⟨-, h1, -⟩
    · rw [h1] at h
      obtain ⟨u, a1, a2, a3, a4, a5, a6⟩ := ih y h
      exact ⟨u, a1, by omega, a3, a4, a5, by rw [h2]; exact a6⟩
    · rw [h1] at h; cases h
    · exact ⟨t, ht, by omega, hev, hl, h, by rw [h2]; exact left_mem_segment ℝ _ _⟩
    · rw [h1] at h
      have hyy : y' = y := Assemble.PlaneEvents.Phase.moving.inj h
      rw [← hyy]
      obtain ⟨u, a1, a2, a3, a4, a5, a6⟩ := ih y' h0
      exact ⟨u, a1, by omega, a3, a4, a5,
        (convex_segment _ _).segment_subset a6 (right_mem_segment ℝ _ _) h2⟩
    · rw [h1] at h; cases h

/-- A robot moving to `y` keeps that target until it arrives at `y` and waits. -/
theorem tr_moving_until {axes : PlaneAxes} {k : ℕ} {alg : PlaneAlgo axes k}
    (r : PlaneEventRun axes alg) (c : Fin k) (t : ℕ) (y : P)
    (hp : (r.state t).phase c = .moving y) :
    ∀ v ≥ t, (r.state v).phase c = .moving y ∨
      ∃ w, t ≤ w ∧ w < v ∧ (r.state (w + 1)).phase c = .idle ∧ r.posAt (w + 1) c = y := by
  intro v hv
  induction v, hv using Nat.le_induction with
  | base => exact Or.inl hp
  | succ v hv ih =>
    rcases ih with hm | ⟨w, h1, h2, h3, h4⟩
    · rcases tr_step r v c with ⟨h1, -⟩ | ⟨⟨-, hi⟩, -, -⟩ | ⟨-, ⟨a, cf, hl⟩, -, -⟩ |
          ⟨y', h0, h1, -⟩ | ⟨-, h1, y', h0, h2⟩
      · left; rw [h1]; exact hm
      · rw [hm] at hi; cases hi
      · rw [hm] at hl; cases hl
      · rw [hm] at h0; cases h0; left; exact h1
      · rw [hm] at h0; cases h0; right; exact ⟨v, hv, by omega, h1, h2⟩
    · exact Or.inr ⟨w, h1, by omega, h3, h4⟩

/-- A waiting robot stays where it is until its next *Look*. -/
theorem tr_idle_until {axes : PlaneAxes} {k : ℕ} {alg : PlaneAlgo axes k}
    (r : PlaneEventRun axes alg) (c : Fin k) (t : ℕ)
    (hp : (r.state t).phase c = .idle) :
    ∀ v ≥ t, ((r.state v).phase c = .idle ∧ r.posAt v c = r.posAt t c) ∨
      ∃ s, t ≤ s ∧ s < v ∧ r.Looks s c ∧ r.posAt s c = r.posAt t c := by
  intro v hv
  induction v, hv using Nat.le_induction with
  | base => exact Or.inl ⟨hp, rfl⟩
  | succ v hv ih =>
    rcases ih with ⟨hi, hpv⟩ | ⟨s, h1, h2, h3, h4⟩
    · rcases tr_step r v c with ⟨h1, h2⟩ | ⟨hL, -, -⟩ | ⟨-, ⟨a, cf, hl⟩, -, -⟩ |
          ⟨y, h0, -, -⟩ | ⟨-, -, y, h0, -⟩
      · left; exact ⟨by rw [h1]; exact hi, h2.trans hpv⟩
      · right; exact ⟨v, hv, by omega, hL, hpv⟩
      · rw [hi] at hl; cases hl
      · rw [hi] at h0; cases h0
      · rw [hi] at h0; cases h0
    · exact Or.inr ⟨s, h1, by omega, h3, h4⟩

/-- A waiting correct robot looks later from the same point. -/
theorem tr_look_from_idle {axes : PlaneAxes} {k : ℕ} {alg : PlaneAlgo axes k}
    (r : PlaneEventRun axes alg) (d : PlaneEventCrash r)
    (hfair : ∀ i, i ∉ d.crashed → ∀ T, ∃ t ≥ T, r.Completes t i)
    (c : Fin k) (hc : c ∉ d.crashed) (t : ℕ) (hp : (r.state t).phase c = .idle) :
    ∃ s ≥ t, r.Looks s c ∧ r.posAt s c = r.posAt t c := by
  obtain ⟨w, hw, hcw⟩ := hfair c hc t
  rcases tr_idle_until r c t hp w hw with ⟨hi, -⟩ | ⟨s, h1, -, h3, h4⟩
  · obtain ⟨y, hy⟩ := hcw.2
    rw [hi] at hy
    cases hy
  · exact ⟨s, h1, h3, h4⟩

/-- A correct robot moving to `y` arrives at `y` and waits there. -/
theorem tr_arrive {axes : PlaneAxes} {k : ℕ} {alg : PlaneAlgo axes k}
    (r : PlaneEventRun axes alg) (d : PlaneEventCrash r)
    (hfair : ∀ i, i ∉ d.crashed → ∀ T, ∃ t ≥ T, r.Completes t i)
    (c : Fin k) (hc : c ∉ d.crashed) (t : ℕ) (y : P) (hp : (r.state t).phase c = .moving y) :
    ∃ w ≥ t, (r.state (w + 1)).phase c = .idle ∧ r.posAt (w + 1) c = y := by
  obtain ⟨w, hw, hcw⟩ := hfair c hc t
  have hi := tr_idle_after r w c hcw
  rcases tr_moving_until r c t y hp (w + 1) (by omega) with hm | ⟨w', h1, -, h3, h4⟩
  · rw [hi] at hm; cases hm
  · exact ⟨w', h1, h3, h4⟩

/-- A point of `[q, y]` at height `h`, with `q` below `h` and `y` not above, is `y`. -/
theorem tr_seg_top {q y z : P} {h : ℝ} (hz : z ∈ segment ℝ q y) (hz1 : z 1 = h)
    (hq : q 1 < h) (hy : y 1 ≤ h) : z = y := by
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hz
  have h1 : (a • q + b • y) 1 = a * q 1 + b * y 1 := by simp
  rw [h1] at hz1
  obtain rfl : b = 1 - a := by linarith
  have h3 : a * (h - q 1) ≤ 0 := by nlinarith [mul_nonneg hb (sub_nonneg.2 hy)]
  have ha0 : a = 0 := le_antisymm (by
    by_contra hc
    rw [not_le] at hc
    nlinarith [mul_pos hc (sub_pos.2 hq)]) ha
  subst ha0
  simp

/-- A point of `[p, w]` on the line of `p`, with `w` off that line, is `p`. -/
theorem tr_seg_flat {p w x : P} (hx : x ∈ segment ℝ p w) (hx1 : x 1 = p 1) (hw : w 1 ≠ p 1) :
    x = p := by
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hx
  have h1 : (a • p + b • w) 1 = a * p 1 + b * w 1 := by simp
  rw [h1] at hx1
  have hb0 : b * (w 1 - p 1) = 0 := by
    have : a = 1 - b := by linarith
    subst this
    linarith
  have hb0' : b = 0 := (mul_eq_zero.1 hb0).resolve_right (sub_ne_zero.2 hw)
  have ha1 : a = 1 := by linarith
  subst hb0' ha1
  simp

/-- With nothing seen strictly North, the destination is the own point or off its line. -/
theorem tr_bdest_flat (b : Bool) (p : P) (S : Finset P) (hn : ¬ (upPts p S).Nonempty) :
    bdestB b p S = p ∨ bdestB b p S 1 ≠ p 1 := by
  unfold bdestB
  rw [dite_eq_right hn]
  by_cases hl : (linePts p S).Nonempty
  · rw [dite_eq_left hl]
    have hd : 0 < (linePts p S).inf' hl (fun x => |x 0 - p 0|) := by
      rw [Finset.lt_inf'_iff]
      intro x hx
      simp only [linePts, Finset.mem_filter] at hx
      apply abs_pos.2
      intro h0
      exact hx.2.2 (bc_ext (by linarith) hx.2.1)
    right
    dsimp only
    split_ifs with h1 h2 h3
    · rw [bc_vec1]
      have : (downPts p S).sup' h2 (fun x => x 1) < p 1 := by
        rw [Finset.sup'_lt_iff]
        intro x hx
        simp only [downPts, Finset.mem_filter] at hx
        exact hx.2
      intro h
      linarith
    · rw [bc_vec1]; intro h; linarith
    · rw [bc_vec1]; intro h; linarith
    · rw [bc_vec1]; intro h; linarith
  · rw [dite_eq_right hl]
    exact Or.inl rfl

theorem top_looks {axes : PlaneAxes} {k : ℕ} {alg : PlaneAlgo axes k}
    (r : PlaneEventRun axes alg) (d : PlaneEventCrash r)
    (hrule : ∀ t i a cf, r.ev t = .compute i → (r.state t).phase i = .looked a cf →
      ∃ (b : Bool) (τ : ℝ), (r.state (t + 1)).phase i =
        .moving (stopPoint (r.posAt t i)
          (bdestB b (r.posAt t i) (Finset.univ.image fun j => ((cf j).1 : P))) τ 1))
    (hfair : ∀ i, i ∉ d.crashed → ∀ T, ∃ t ≥ T, r.Completes t i)
    (T₀ : ℕ) (h : ℝ)
    (hh : ∀ t ≥ T₀, (∃ j, r.posAt t j 1 = h) ∧ ∀ j, r.posAt t j 1 ≤ h)
    (T : ℕ) (hT : T₀ ≤ T) :
    ∃ T' ≥ T, ∀ t ≥ T', ∀ c, c ∉ d.crashed → r.posAt t c 1 = h →
      ∃ s ≥ T, r.Looks s c ∧ r.posAt s c = r.posAt t c := by
  have hW : ∀ i, ∃ w ≥ T, (i ∉ d.crashed → r.Completes w i) := by
    intro i
    by_cases hi : i ∈ d.crashed
    · exact ⟨T, le_rfl, fun h' => absurd hi h'⟩
    · obtain ⟨w, hw, hcw⟩ := hfair i hi T
      exact ⟨w, hw, fun _ => hcw⟩
  choose W hW1 hW2 using hW
  refine ⟨T + Finset.univ.sup W + 1, by omega, ?_⟩
  intro t ht c hc hct
  have hWc : W c ≤ Finset.univ.sup W := Finset.le_sup (Finset.mem_univ c)
  have hT1 : T ≤ W c := hW1 c
  have hidle : (r.state (W c + 1)).phase c = .idle := tr_idle_after r (W c) c (hW2 c hc)
  have hle : W c + 1 ≤ t := by omega
  -- every target of `c` after `T₀` is at height at most `h`
  have htgt : ∀ v ≥ T₀, ∀ y : P, (r.state v).phase c = .moving y → y 1 ≤ h := by
    intro v hv y hy
    obtain ⟨w, hw, -, hwp⟩ := tr_arrive r d hfair c hc v y hy
    have := (hh (w + 1) (by omega)).2 c
    rw [hwp] at this
    exact this
  rcases tr_cases r t c with hp | ⟨a, cf, hp⟩ | ⟨y, hp⟩
  · obtain ⟨s, hs, hL, hpos⟩ := tr_look_from_idle r d hfair c hc t hp
    exact ⟨s, by omega, hL, hpos⟩
  · obtain ⟨s, hs1, -, hL, -, hpos⟩ := tr_looked_origin r c (W c + 1) hidle t hle a cf hp
    exact ⟨s, by omega, hL, hpos⟩
  · obtain ⟨u, hu1, hu2, hev, ⟨a, cf, hla⟩, hmv, hseg⟩ :=
      tr_moving_origin r c (W c + 1) hidle t hle y hp
    obtain ⟨s, hs1, hs2, hL, hcf, hpos⟩ := tr_looked_origin r c (W c + 1) hidle u (by omega) a cf hla
    obtain ⟨b, τ, hrul⟩ := hrule u c a cf hev hla
    rw [hmv] at hrul
    have hyh : y 1 ≤ h := htgt t (by omega) y hp
    have hqh : r.posAt u c 1 ≤ h := (hh u (by omega)).2 c
    rcases lt_or_eq_of_le hqh with hlt | heq
    · -- the robot looked below `h`: it stands at its target `y`, and looks next from there
      have hz : r.posAt t c = y := tr_seg_top hseg hct hlt hyh
      obtain ⟨w, hw, hwi, hwp⟩ := tr_arrive r d hfair c hc t y hp
      obtain ⟨s', hs', hL', hpos'⟩ := tr_look_from_idle r d hfair c hc (w + 1) hwi
      exact ⟨s', by omega, hL', by rw [hpos', hwp, hz]⟩
    · -- the robot looked from height `h`: it is still at its *Look* point
      subst hcf
      have hnorth : ¬ (upPts (r.posAt u c)
          (Finset.univ.image fun j => (((r.state s).seen j).1 : P))).Nonempty := by
        rintro ⟨x, hx⟩
        rw [upPts, Finset.mem_filter] at hx
        obtain ⟨hx1, hlt⟩ := hx
        obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hx1
        have h2 := (hh s (by omega)).2 j
        change r.posAt u c 1 < r.posAt s j 1 at hlt
        linarith
      have hy : y = stopPoint (r.posAt u c) (bdestB b (r.posAt u c)
          (Finset.univ.image fun j => (((r.state s).seen j).1 : P))) τ 1 := by
        cases hrul
        rfl
      have hyq := stopPoint_mem_segment (r.posAt u c) (bdestB b (r.posAt u c)
          (Finset.univ.image fun j => (((r.state s).seen j).1 : P))) τ 1
      rw [← hy] at hyq
      have hz : r.posAt t c = r.posAt u c := by
        by_cases hy1 : y 1 = r.posAt u c 1
        · have hyu : y = r.posAt u c := by
            rcases tr_bdest_flat b _ _ hnorth with hD | hD
            · rw [hD, segment_same] at hyq
              exact hyq
            · exact tr_seg_flat hyq hy1 hD
          rw [hyu, segment_same] at hseg
          exact hseg
        · exact tr_seg_flat hseg (hct.trans heq.symm) hy1
      exact ⟨s, by omega, hL, by rw [hpos, hz]⟩

end MobilityMatters.Survey.Gathering.BhagatCrashOneAxisTopRevisit
