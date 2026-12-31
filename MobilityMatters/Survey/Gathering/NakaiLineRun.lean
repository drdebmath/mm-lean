module

public import MobilityMatters.Survey.Gathering.NakaiLine

@[expose] public section

/-!
# Nakai et al., three robots: line-phase runs in one dimension

`proof/gathering-lights-async.md` §8, step 3.  A **one-dimensional run model** for the line phase:
coordinates, colours, and per robot idle / a pending outcome `(w, d)` of its last *Look* (the colour
it will write and its destination, decided at the *Look* by `lumi1`) / a target.  The steps are
relations (`Look`, `Comp`, `Prog`, `Arr`): the non-rigid cut `Cut` and the intermediate positions
are left to the adversary.  `sim_step`: while every position, target and pending destination of an
`EventAbs` run lies on a line `ℓ`, the coordinates along `ℓ` form a run of this model; fairness
carries over.
-/

namespace MobilityMatters.Survey.Gathering.Nakai

open Classical MobilityMatters.Plane MobilityMatters.Assemble.PlaneEvents
open MobilityMatters.Survey.Gathering.EventAbs
open MobilityMatters.Variants.Gathering.ThreeColourWitness

set_option linter.unusedSectionVars false

/-! ## The model -/

/-- The phase of a robot in the one-dimensional model. -/
inductive Ph1 where
  | idle : Ph1
  | pend (w : Fin 3) (d : ℝ) : Ph1
  | mv (y : ℝ) : Ph1

/-- A state of the one-dimensional model. -/
structure S1 where
  x : Fin 3 → ℝ
  c : Fin 3 → Fin 3
  ph : Fin 3 → Ph1

/-- The current snapshot. -/
def cur1 (s : S1) : Cf1 := fun j => (s.x j, s.c j)

/-- **The non-rigid cut** in coordinates: the robot stops on its way, at the destination or at
least `δ = 1` from where it started. -/
def Cut (x d y : ℝ) : Prop := y ∈ Set.uIcc x d ∧ (y = d ∨ 1 ≤ |y - x|)

/-- A *Look* of robot `i` (the outcome is decided now, for some tie bit). -/
def Look (i : Fin 3) (s s' : S1) : Prop :=
  s.ph i = .idle ∧ ∃ b, s' =
    { s with ph := Function.update s.ph i (.pend (lumi1 (cur1 s) i b).1 (lumi1 (cur1 s) i b).2) }

/-- A *Compute* of robot `i`: the colour is written, the target is cut. -/
def Comp (i : Fin 3) (s s' : S1) : Prop :=
  ∃ w d, s.ph i = .pend w d ∧ ∃ y, Cut (s.x i) d y ∧
    s' = { s with c := Function.update s.c i w, ph := Function.update s.ph i (.mv y) }

/-- Robot `i` progresses toward its target. -/
def Prog (i : Fin 3) (s s' : S1) : Prop :=
  ∃ y, s.ph i = .mv y ∧ ∃ z ∈ Set.uIcc (s.x i) y, s' = { s with x := Function.update s.x i z }

/-- Robot `i` arrives at its target. -/
def Arr (i : Fin 3) (s s' : S1) : Prop :=
  ∃ y, s.ph i = .mv y ∧ s' = { s with x := Function.update s.x i y, ph := Function.update s.ph i .idle }

/-- One step of the model. -/
def Step1 (s s' : S1) : Prop :=
  s' = s ∨ ∃ i, Look i s s' ∨ Comp i s s' ∨ Prog i s s' ∨ Arr i s s'

/-- **A fair run of the model**: every robot arrives infinitely often. -/
structure IsRun1 (s : ℕ → S1) : Prop where
  step : ∀ t, Step1 (s t) (s (t + 1))
  fair : ∀ i T, ∃ t ≥ T, Arr i (s t) (s (t + 1))

/-! ## The line in the plane -/

/-- The coordinate of a point along the line. -/
noncomputable def prj (a u : P) (p : P) : ℝ := inner ℝ (p - a) u

/-- The point lies on the line. -/
def OnLn (a u : P) (p : P) : Prop := ∃ x, p = emb a u x

variable {a u : P}

theorem prj_emb (hu : ‖u‖ = 1) (x : ℝ) : prj a u (emb a u x) = x := by
  simp only [prj, emb, add_sub_cancel_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hu]
  ring

theorem emb_prj (hu : ‖u‖ = 1) {p : P} (h : OnLn a u p) : emb a u (prj a u p) = p := by
  obtain ⟨x, rfl⟩ := h; rw [prj_emb hu]

theorem onLn_emb (x : ℝ) : OnLn a u (emb a u x) := ⟨x, rfl⟩

/-- A point of a segment of the line is on the line, between the coordinates. -/
theorem seg_emb {x y : ℝ} {z : P} (hz : z ∈ segment ℝ (emb a u x) (emb a u y)) :
    ∃ w ∈ Set.uIcc x y, z = emb a u w := by
  rw [segment_eq_image'] at hz
  obtain ⟨θ, hθ, rfl⟩ := hz
  refine ⟨x + θ * (y - x), ?_, ?_⟩
  · rw [← segment_eq_uIcc, segment_eq_image']
    exact ⟨θ, hθ, by simp only [smul_eq_mul]⟩
  · simp only [emb_sub, emb, smul_smul]; module

/-- **Everything on the line**: positions, targets, and the destinations of held snapshots (whose own
entry is current). -/
structure OnL (a u : P) (g : G3) : Prop where
  pos : ∀ i, OnLn a u (g.pos i)
  mov : ∀ i y, g.ph i = .moving y → OnLn a u y
  lk : ∀ i τ b cf, g.ph i = .looked τ b cf → cf i = (g.pos i, g.lt i) ∧ OnLn a u (out4 cf i b).2

/-- The coordinates of a state of the global abstraction. -/
noncomputable def toS1 (a u : P) (g : G3) : S1 where
  x := fun i => prj a u (g.pos i)
  c := g.lt
  ph := fun i => match g.ph i with
    | .idle => .idle
    | .looked _ b cf => .pend (out4 cf i b).1 (prj a u (out4 cf i b).2)
    | .moving y => .mv (prj a u y)

theorem cur_embC (hu : ‖u‖ = 1) {g : G3} (hL : OnL a u g) :
    cur g = embC a u (cur1 (toS1 a u g)) := by
  funext j
  simp only [cur, embC, cur1, toS1, emb_prj hu (hL.pos j)]

theorem onLine_embC (cf : Cf1) : OnLine (embC a u cf) := by
  unfold OnLine orient cross
  simp only [embC, emb, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  ring

theorem S1.ext' {s s' : S1} (h1 : s.x = s'.x) (h2 : s.c = s'.c) (h3 : s.ph = s'.ph) : s = s' := by
  cases s; cases s'; simp_all

theorem toS1_ph_upd {g : G3} {i : Fin 3} {q : GPh 3 (Fin 3)} :
    (toS1 a u { g with ph := Function.update g.ph i q }).ph =
      Function.update (toS1 a u g).ph i ((toS1 a u { g with ph := fun _ => q }).ph i) := by
  funext j
  by_cases hj : j = i
  · subst hj; simp [toS1]
  · simp [toS1, Function.update_of_ne hj]

/-- The cut of a non-rigid move, in coordinates. -/
theorem cut_stopPoint (hu : ‖u‖ = 1) (x d : ℝ) (τ : ℝ) :
    OnLn a u (stopPoint (emb a u x) (emb a u d) τ 1) ∧
      Cut x d (prj a u (stopPoint (emb a u x) (emb a u d) τ 1)) := by
  obtain ⟨w, hw, he⟩ := seg_emb (stopPoint_mem_segment (emb a u x) (emb a u d) τ 1)
  refine ⟨⟨w, he⟩, ?_⟩
  rw [he, prj_emb hu]
  refine ⟨hw, ?_⟩
  rcases stopPoint_reaches_or_far (emb a u x) (emb a u d) τ 1 with h | h
  · left; rw [he] at h; exact emb_inj (by intro h0; rw [h0, norm_zero] at hu; exact zero_ne_one hu) h
  · right; rw [he, dist_emb hu, abs_sub_comm] at h; exact h

/-- **The simulation step**: an event of the global abstraction, taken while everything is on the
line, keeps everything on the line and is a step of the one-dimensional model. -/
theorem sim_step (hu : ‖u‖ = 1) {g : G3} (hL : OnL a u g) (tr : Fin 3 → ℝ) (bit : Fin 3 → Bool)
    (e : Ev 3 P) :
    OnL a u (gs g tr bit e) ∧ Step1 (toS1 a u g) (toS1 a u (gs g tr bit e)) := by
  have hu0 : u ≠ 0 := by intro h; rw [h, norm_zero] at hu; exact zero_ne_one hu
  cases e with
  | idle => exact ⟨hL, Or.inl rfl⟩
  | look i =>
    by_cases hi : g.ph i = .idle
    · rw [gs_look_idle hi]
      have hc := cur_embC hu hL
      obtain ⟨b', hb'⟩ := lumi_embC (a := a) hu (cur1 (toS1 a u g)) i (bit i)
      have hout : out4 (cur g) i (bit i) =
          ((lumi1 (cur1 (toS1 a u g)) i b').1, emb a u (lumi1 (cur1 (toS1 a u g)) i b').2) := by
        rw [hc, out4, if_pos (onLine_embC _), hb']
      refine ⟨⟨hL.pos, ?_, ?_⟩, Or.inr ⟨i, Or.inl ⟨by simp [toS1, hi], b', ?_⟩⟩⟩
      · intro j y hy
        dsimp only at hy
        by_cases hj : j = i
        · subst hj; simp at hy
        · rw [Function.update_of_ne hj] at hy; exact hL.mov j y hy
      · intro j τ b cf hj
        dsimp only at hj ⊢
        by_cases hji : j = i
        · subst hji
          simp only [Function.update_self, GPh.looked.injEq] at hj
          obtain ⟨rfl, rfl, rfl⟩ := hj
          exact ⟨rfl, by rw [hout]; exact onLn_emb _⟩
        · rw [Function.update_of_ne hji] at hj; exact hL.lk j τ b cf hj
      · refine S1.ext' rfl rfl ?_
        funext j
        by_cases hj : j = i
        · subst hj
          simp only [toS1, Function.update_self, hout, prj_emb hu]
        · simp [toS1, Function.update_of_ne hj]
    · rw [gs_look_not hi]; exact ⟨hL, Or.inl rfl⟩
  | compute i =>
    by_cases hi : ∃ τ b cf, g.ph i = .looked τ b cf
    · obtain ⟨τ, b, cf, hph⟩ := hi
      rw [gs_compute hph]
      obtain ⟨hown, hD⟩ := hL.lk i τ b cf hph
      have hcut := cut_stopPoint (a := a) hu (prj a u (g.pos i)) (prj a u (out4 cf i b).2) τ
      rw [emb_prj hu (hL.pos i), emb_prj hu hD] at hcut
      have hsp : stopPoint (cf i).1 (out4 cf i b).2 τ 1 = stopPoint (g.pos i) (out4 cf i b).2 τ 1 := by
        rw [hown]
      refine ⟨⟨hL.pos, ?_, ?_⟩, Or.inr ⟨i, Or.inr (Or.inl ⟨(out4 cf i b).1, prj a u (out4 cf i b).2,
        by simp [toS1, hph], _, hcut.2, ?_⟩)⟩⟩
      · intro j y hy
        dsimp only at hy
        by_cases hj : j = i
        · subst hj; simp only [Function.update_self, GPh.moving.injEq] at hy
          rw [← hy, hsp]; exact hcut.1
        · rw [Function.update_of_ne hj] at hy; exact hL.mov j y hy
      · intro j τ' b' cf' hj
        dsimp only at hj ⊢
        by_cases hji : j = i
        · subst hji; simp at hj
        · rw [Function.update_of_ne hji] at hj
          obtain ⟨h1, h2⟩ := hL.lk j τ' b' cf' hj
          exact ⟨by rw [h1, Function.update_of_ne hji], h2⟩
      · refine S1.ext' rfl rfl ?_
        funext j
        by_cases hj : j = i
        · subst hj; simp only [toS1, Function.update_self, hsp]
        · simp [toS1, Function.update_of_ne hj]
    · push_neg at hi
      rw [gs_compute_not hi]; exact ⟨hL, Or.inl rfl⟩
  | progress i q =>
    cases hph : g.ph i with
    | moving y =>
      by_cases hq : q ∈ segment ℝ (g.pos i) y
      · have hgs : gs g tr bit (.progress i q) = { g with pos := Function.update g.pos i q } := by
          simp [gs, EventAbs.gstep, hph, hq]
        rw [hgs]
        have hq' := hq
        rw [← emb_prj hu (hL.pos i), ← emb_prj hu (hL.mov i y hph)] at hq'
        obtain ⟨w, hw, hqw⟩ := seg_emb hq'
        refine ⟨⟨?_, hL.mov, ?_⟩, Or.inr ⟨i, Or.inr (Or.inr (Or.inl ⟨prj a u y,
          by simp [toS1, hph], w, hw, ?_⟩))⟩⟩
        · intro j
          dsimp only
          by_cases hj : j = i
          · subst hj; rw [Function.update_self, hqw]; exact onLn_emb w
          · rw [Function.update_of_ne hj]; exact hL.pos j
        · intro j τ b cf hj
          dsimp only at hj ⊢
          obtain ⟨h1, h2⟩ := hL.lk j τ b cf hj
          have hji : j ≠ i := by intro h; subst h; rw [hph] at hj; cases hj
          exact ⟨by rw [h1, Function.update_of_ne hji], h2⟩
        · refine S1.ext' ?_ rfl rfl
          funext j
          by_cases hj : j = i
          · subst hj; simp [toS1, hqw, prj_emb hu]
          · simp [toS1, Function.update_of_ne hj]
      · have hgs : gs g tr bit (.progress i q) = g := by simp [gs, EventAbs.gstep, hph, hq]
        rw [hgs]; exact ⟨hL, Or.inl rfl⟩
    | idle =>
      have hgs : gs g tr bit (.progress i q) = g := by simp [gs, EventAbs.gstep, hph]
      rw [hgs]; exact ⟨hL, Or.inl rfl⟩
    | looked τ b cf =>
      have hgs : gs g tr bit (.progress i q) = g := by simp [gs, EventAbs.gstep, hph]
      rw [hgs]; exact ⟨hL, Or.inl rfl⟩
  | arrive i =>
    cases hph : g.ph i with
    | moving y =>
      have hgs : gs g tr bit (.arrive i) =
          { g with pos := Function.update g.pos i y, ph := Function.update g.ph i .idle } := by
        simp [gs, EventAbs.gstep, hph]
      rw [hgs]
      refine ⟨⟨?_, ?_, ?_⟩, Or.inr ⟨i, Or.inr (Or.inr (Or.inr ⟨prj a u y, by simp [toS1, hph], ?_⟩))⟩⟩
      · intro j
        dsimp only
        by_cases hj : j = i
        · subst hj; rw [Function.update_self]; exact hL.mov j y hph
        · rw [Function.update_of_ne hj]; exact hL.pos j
      · intro j z hz
        dsimp only at hz
        by_cases hj : j = i
        · subst hj; simp at hz
        · rw [Function.update_of_ne hj] at hz; exact hL.mov j z hz
      · intro j τ b cf hj
        dsimp only at hj ⊢
        by_cases hji : j = i
        · subst hji; simp at hj
        · rw [Function.update_of_ne hji] at hj
          obtain ⟨h1, h2⟩ := hL.lk j τ b cf hj
          exact ⟨by rw [h1, Function.update_of_ne hji], h2⟩
      · refine S1.ext' ?_ rfl ?_
        · funext j
          by_cases hj : j = i
          · subst hj; simp [toS1]
          · simp [toS1, Function.update_of_ne hj]
        · funext j
          by_cases hj : j = i
          · subst hj; simp [toS1]
          · simp [toS1, Function.update_of_ne hj]
    | idle =>
      have hgs : gs g tr bit (.arrive i) = g := by simp [gs, EventAbs.gstep, hph]
      rw [hgs]; exact ⟨hL, Or.inl rfl⟩
    | looked τ b cf =>
      have hgs : gs g tr bit (.arrive i) = g := by simp [gs, EventAbs.gstep, hph]
      rw [hgs]; exact ⟨hL, Or.inl rfl⟩

/-- An arrival of the global abstraction is an arrival of the model. -/
theorem sim_arrive (hu : ‖u‖ = 1) {g : G3} (hL : OnL a u g) (tr : Fin 3 → ℝ) (bit : Fin 3 → Bool)
    {i : Fin 3} {y : P} (hph : g.ph i = .moving y) :
    Arr i (toS1 a u g) (toS1 a u (gs g tr bit (.arrive i))) := by
  have hgs : gs g tr bit (.arrive i) =
      { g with pos := Function.update g.pos i y, ph := Function.update g.ph i .idle } := by
    simp [gs, EventAbs.gstep, hph]
  rw [hgs]
  refine ⟨prj a u y, by simp [toS1, hph], ?_⟩
  refine S1.ext' ?_ rfl ?_
  · funext j
    by_cases hj : j = i
    · subst hj; simp [toS1]
    · simp [toS1, Function.update_of_ne hj]
  · funext j
    by_cases hj : j = i
    · subst hj; simp [toS1]
    · simp [toS1, Function.update_of_ne hj]

/-- **Runs on a line**: from a time at which everything is on the line, the coordinates form a fair
run of the one-dimensional model, and everything stays on the line. -/
theorem sim_run (hu : ‖u‖ = 1) {g : ℕ → G3} {tr : ℕ → Fin 3 → ℝ} {bit : ℕ → Fin 3 → Bool}
    {ev : ℕ → Ev 3 P} (hR : EventAbs.IsRun out4 g tr bit ev) {t₀ : ℕ} (h0 : OnL a u (g t₀)) :
    (∀ t, OnL a u (g (t₀ + t))) ∧ IsRun1 (fun t => toS1 a u (g (t₀ + t))) := by
  have hall : ∀ t, OnL a u (g (t₀ + t)) := by
    intro t
    induction t with
    | zero => simpa using h0
    | succ t ih =>
      rw [show t₀ + (t + 1) = t₀ + t + 1 by ring, hR.step]
      exact (sim_step hu ih _ _ _).1
  refine ⟨hall, ⟨fun t => ?_, fun i T => ?_⟩⟩
  · show Step1 (toS1 a u (g (t₀ + t))) (toS1 a u (g (t₀ + (t + 1))))
    rw [show t₀ + (t + 1) = t₀ + t + 1 by ring, hR.step]
    exact (sim_step hu (hall t) _ _ _).2
  · obtain ⟨t, ht, he, y, hy⟩ := hR.fair i (t₀ + T)
    refine ⟨t - t₀, by omega, ?_⟩
    show Arr i (toS1 a u (g (t₀ + (t - t₀)))) (toS1 a u (g (t₀ + (t - t₀) + 1)))
    rw [show t₀ + (t - t₀) = t by omega, hR.step, he]
    exact sim_arrive hu (by have := hall (t - t₀); rwa [show t₀ + (t - t₀) = t by omega] at this) _ _ hy

end MobilityMatters.Survey.Gathering.Nakai
