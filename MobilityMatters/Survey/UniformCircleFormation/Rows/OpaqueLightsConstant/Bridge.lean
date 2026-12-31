module

public import MobilityMatters.Survey.UniformCircleFormation.Rows.OpaqueLightsConstant.Compose
public import MobilityMatters.Formalization.Bound.UniformCircleFormation.OpaqueLights

@[expose] public section

/-!
# UCF, opaque robots with lights, ASYNC: from the abstract solver to the model (hub task #6287)

`claim_of_solvable`: a rule that takes every team of at least three from distinct points to a
regular polygon in the sense of `Contract.lean` (`Solvable Distinct Regular`) is a program of
`model_opaque_lights` with O(1) colours and O(1) epochs.

* `prog`: the rule as a team-free program. It reads the coloured local positions of its view,
  subtracts its own position, and returns its own position plus the displacement.
* `absSt`: a state of the engine's event model, read as a state of `Contract.lean`. A held snapshot
  becomes the pending outcome of the rule on it. `absSt_run`: one engine event is one abstract event.
* The model fixes the axes and the unit of each robot for the run (`framePersistence := .perRun`), so
  the abstract run uses the frames of time `0` (`next_congr`).

| Source | Lean name | Status |
|---|---|---|
| [Feletti2024Optimal] sect. 2 (the model of the abstract run is the survey's model) | `absSt_run`, `abs_arun` | PROVED |
| [Feletti2024Optimal] Thm 1 p. 20, from a solver in the abstract form | `claim_of_solvable` | PROVED (from the hypothesis `Solvable Distinct Regular`) |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.Rows.OpaqueLightsConstant

open MobilityMatters.Formalization
open MobilityMatters.Common
open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Assemble.Plane.Compose
open MobilityMatters.Assemble.PlaneEvents
open MobilityMatters.Survey.UniformCircleFormation.Models

noncomputable section

variable {n : ℕ} {C : Type}

/-! ## Frames -/

theorem toLocal_sub (f : Frame) (x y : P) : f.toLocal x - f.toLocal y = loc f (x - y) := by
  apply WithLp.ofLp_injective
  simp only [Frame.toLocal, loc, WithLp.ofLp_sub, Matrix.mulVec_sub, ← smul_sub]
  congr 1
  abel

theorem toGlobal_add (f : Frame) (x d : P) : f.toGlobal (f.toLocal x + d) = x + glo f d := by
  have h : f.toGlobal (f.toLocal x + d) = f.toGlobal (f.toLocal x) + glo f d := by
    apply WithLp.ofLp_injective
    simp only [Frame.toGlobal, glo, WithLp.ofLp_add, Matrix.mulVec_add, smul_add, add_assoc]
  rw [h, Frame.toGlobal_toLocal]

/-- An event depends only on the linear parts of the frames. -/
theorem next_congr (R : Rule C) {f f' : Fin n → Frame} (h : ∀ i, (f i).R = (f' i).R)
    (h' : ∀ i, (f i).scale = (f' i).scale) (s : ASt n C) (e : Ev n P) :
    s.next R f e = s.next R f' e := by
  have hl : ∀ i, loc (f i) = loc (f' i) := fun i => funext fun v => by simp only [loc, h, h']
  have hg : ∀ i, glo (f i) = glo (f' i) := fun i => funext fun v => by simp only [glo, h, h']
  have ho : ∀ i, out R (f i) s i = out R (f' i) s i := fun i => by simp only [out, lview, hl]
  cases e with
  | look i => simp only [ASt.next, ho, hg]
  | _ => rfl

/-! ## The program and the abstraction -/

open Classical in
/-- What a rule reads of an engine view. -/
def readView {c k : ℕ} (e : C ≃ Fin c) (v : LightView .none (Fin c) k) : Finset (P × C) :=
  (show Finset (P × Fin c) from v.othersLights).image fun x => (x.1 - v.own, e.symm x.2)

/-- **The rule as a team-free program**, with the first colour `a`. -/
def prog [Fintype C] (R : Rule C) (a : C) : PlaneUniformProgram axes_opaque_lights where
  c := Fintype.card C
  init := fun _ => false
  initLight := Fintype.equivFin C a
  compute := fun _ v =>
    let w : LightView .none (Fin (Fintype.card C)) 0 := v
    let o := R ((Fintype.equivFin C).symm (w.ownLight.getD (Fintype.equivFin C a)))
      (readView (Fintype.equivFin C) w)
    (fun _ => false, Fintype.equivFin C o.1, w.own + o.2)

variable [Fintype C] (R : Rule C) (a : C) (B : Multiset P)

/-- The engine's algorithm of a team of `n`. -/
abbrev alg (n : ℕ) : PlaneAlgo axes_opaque_lights n := ((prog R a).run n).at B

/-- The engine's event states. -/
abbrev Eng (n : ℕ) := EState (PlaneAlgo.system axes_opaque_lights (alg R a B n))
  (planeState axes_opaque_lights.memory)

/-- The outcome of the rule on a snapshot. -/
def snapOut (f : Frame) (cf : Fin n → P × Fin (Fintype.card C)) (i : Fin n) : C × P :=
  R ((Fintype.equivFin C).symm (cf i).2)
    (lview f (fun j => (cf j).1) (fun j => (Fintype.equivFin C).symm (cf j).2) i)

/-- A phase of the engine, read in the abstract model. -/
def absPh (i : Fin n) : Phase (PlaneAlgo.system axes_opaque_lights (alg R a B n)) → APh C
  | .idle => .idle
  | .looked v cf =>
    .pend (snapOut R ((show PlaneAdv n from v).frames i) cf i).1
      ((show P from (cf i).1) + glo ((show PlaneAdv n from v).frames i)
        (snapOut R ((show PlaneAdv n from v).frames i) cf i).2)
  | .moving y => .move y

/-- A state of the engine, read in the abstract model. -/
def absSt (s : Eng R a B n) : ASt n C :=
  ⟨fun j => (s.conf j).1.1, fun j => (Fintype.equivFin C).symm (s.conf j).1.2,
    fun j => absPh R a B j (s.phase j)⟩

/-- The engine's view of a snapshot is the abstract view. -/
theorem readView_look (v : PlaneAdv n) (cf : Fin n → P × Fin (Fintype.card C)) (i : Fin n) :
    readView (Fintype.equivFin C) (planeSnapshot.view .both
      (sightLook n .none .unlimited .both (Fintype.card C) SeesOpaque v cf i)) =
    lview (v.frames i) (fun j => (cf j).1) (fun j => (Fintype.equivFin C).symm (cf j).2) i := by
  classical
  ext x
  have hmem : ∀ y : P × Fin (Fintype.card C),
      y ∈ (show Finset (P × Fin (Fintype.card C)) from (planeSnapshot.view .both
        (sightLook n .none .unlimited .both (Fintype.card C) SeesOpaque v cf i)).othersLights) ↔
      ∃ j, (j = i ∨ SeesOpaque (fun j => (cf j).1) i j) ∧
        ((v.frames i).toLocal (cf j).1, (cf j).2) = y := by
    intro y
    change y ∈ Multiset.toFinset (_ ::ₘ sightColoredRobots .unlimited SeesOpaque (v.frames i)
      (fun j => (cf j).1) (fun j => (cf j).2) i) ↔ _
    simp only [Multiset.mem_toFinset, Multiset.mem_cons, sightColoredRobots, Multiset.mem_map,
      Finset.mem_val, sightRobots, visibleRobots, Visibility.Sees, SeesUnlimited,
      Finset.mem_filter, Finset.mem_univ, true_and, and_true]
    constructor
    · rintro (rfl | ⟨j, ⟨_, hj⟩, rfl⟩)
      · exact ⟨i, Or.inl rfl, rfl⟩
      · exact ⟨j, Or.inr hj, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      by_cases hji : j = i
      · subst hji; exact Or.inl rfl
      · exact Or.inr ⟨j, ⟨hji, hj.resolve_left hji⟩, rfl⟩
  simp only [readView, lview, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨j, hj, rfl⟩ := (hmem y).mp hy
    exact ⟨j, hj, Prod.ext (toLocal_sub _ _ _).symm rfl⟩
  · rintro ⟨j, hj, rfl⟩
    exact ⟨_, (hmem _).mpr ⟨j, hj, rfl⟩, Prod.ext (toLocal_sub _ _ _) rfl⟩

/-- The *Compute* of the engine is the rule. -/
theorem compute_eq (v : PlaneAdv n) (cf : Fin n → P × Fin (Fintype.card C)) (i : Fin n) :
    let w := planeSnapshot.view .both
      (sightLook n .none .unlimited .both (Fintype.card C) SeesOpaque v cf i)
    (Fintype.equivFin C).symm ((alg R a B n).compute w).2.1 = (snapOut R (v.frames i) cf i).1 ∧
    (v.frames i).toGlobal ((alg R a B n).compute w).2.2 =
      (cf i).1 + glo (v.frames i) (snapOut R (v.frames i) cf i).2 := by
  intro w
  have h : ((alg R a B n).compute w).2 =
      (Fintype.equivFin C (snapOut R (v.frames i) cf i).1,
        (v.frames i).toLocal (cf i).1 + (snapOut R (v.frames i) cf i).2) := by
    unfold snapOut
    rw [← readView_look v cf i]
    rfl
  rw [h]
  exact ⟨Equiv.symm_apply_apply _ _, toGlobal_add _ _ _⟩

omit [Fintype C] in
theorem ASt.ext' {s t : ASt n C} (h₁ : ∀ i, s.pos i = t.pos i) (h₂ : ∀ i, s.col i = t.col i)
    (h₃ : ∀ i, s.ph i = t.ph i) : s = t := by
  cases s; cases t
  simp only [ASt.mk.injEq]
  exact ⟨funext h₁, funext h₂, funext h₃⟩

/-- Reading an updated family is updating the family read. -/
theorem upd_proj {α β : Type} (c : Fin n → α) (g : Fin n → α → β) (i j : Fin n) (v : α) :
    g j (Function.update c i v j) = Function.update (fun j => g j (c j)) i (g i v) j := by
  by_cases h : j = i
  · subst h; simp
  · simp [h]

/-- An update that changes nothing. -/
theorem upd_same {β : Type} (c : Fin n → β) (i j : Fin n) : Function.update c i (c i) j = c j :=
  congrFun (Function.update_eq_self i c) j

/-- **One event of the engine is one event of the abstract model.** -/
theorem absSt_run (s : Eng R a B n) (v : PlaneAdv n) (ev : Ev n P) :
    absSt R a B (s.run (PlaneAlgo.algorithm axes_opaque_lights (alg R a B n))
      (planePaths axes_opaque_lights (alg R a B n)) v ev) =
      (absSt R a B s).next R v.frames ev := by
  classical
  have hp : ∀ j, (absSt R a B s).ph j = absPh R a B j (s.phase j) := fun _ => rfl
  cases ev with
  | idle => rfl
  | look i =>
    cases hph : s.phase i with
    | idle =>
      simp only [EState.run, ASt.next, hp, hph, absPh]
      exact ASt.ext' (fun _ => rfl) (fun _ => rfl) fun j => upd_proj s.phase (absPh R a B) i j _
    | _ => simp only [EState.run, ASt.next, hp, hph, absPh]
  | compute i =>
    cases hph : s.phase i with
    | looked u cf =>
      simp only [EState.run, ASt.next, hp, hph, absPh]
      have hc := compute_eq R a B u cf i
      refine ASt.ext' (fun j => ?_) (fun j => ?_) fun j => ?_
      · exact (upd_proj s.conf (fun _ z => z.1.1) i j _).trans
          (upd_same (fun j => (s.conf j).1.1) i j)
      · exact (upd_proj s.conf (fun _ z => (Fintype.equivFin C).symm z.1.2) i j _).trans
          (congrArg (fun z => Function.update
            (fun j => (Fintype.equivFin C).symm (s.conf j).1.2) i z j) hc.1)
      · exact (upd_proj s.phase (absPh R a B) i j _).trans
          (congrArg (fun z => Function.update
            (fun j => absPh R a B j (s.phase j)) i (APh.move z) j) hc.2)
    | _ => simp only [EState.run, ASt.next, hp, hph, absPh]
  | progress i q =>
    cases hph : s.phase i with
    | moving y =>
      simp only [EState.run, ASt.next, hp, hph, absPh]
      by_cases hq : q ∈ segment ℝ ((absSt R a B s).pos i) y
      · rw [ite_eq_left hq, ite_eq_left (show (planePaths axes_opaque_lights (alg R a B n)).on
          (s.conf i).1.1 y q from hq)]
        refine ASt.ext' (fun j => ?_) (fun j => ?_) fun j => rfl
        · exact upd_proj s.conf (fun _ z => z.1.1) i j _
        · exact (upd_proj s.conf (fun _ z => (Fintype.equivFin C).symm z.1.2) i j _).trans
            (upd_same (fun j => (Fintype.equivFin C).symm (s.conf j).1.2) i j)
      · rw [ite_eq_right hq, ite_eq_right (show ¬ (planePaths axes_opaque_lights
          (alg R a B n)).on (s.conf i).1.1 y q from hq)]
    | _ => simp only [EState.run, ASt.next, hp, hph, absPh]
  | arrive i =>
    cases hph : s.phase i with
    | moving y =>
      simp only [EState.run, ASt.next, hp, hph, absPh]
      refine ASt.ext' (fun j => ?_) (fun j => ?_) fun j => ?_
      · exact upd_proj s.conf (fun _ z => z.1.1) i j _
      · exact (upd_proj s.conf (fun _ z => (Fintype.equivFin C).symm z.1.2) i j _).trans
          (upd_same (fun j => (Fintype.equivFin C).symm (s.conf j).1.2) i j)
      · exact upd_proj s.phase (absPh R a B) i j _
    | _ => simp only [EState.run, ASt.next, hp, hph, absPh]

/-- **An event run whose frames keep their axes and units is an abstract run.** -/
theorem abs_arun (r : PlaneEventRun axes_opaque_lights (alg R a B n))
    (hfr : ∀ m i, Frame.similarity ((show PlaneAdv n from r.adv m).frames i) =
      Frame.similarity ((show PlaneAdv n from r.adv 0).frames i)) (t : ℕ) :
    absSt R a B (r.state t) =
      arun R (show PlaneAdv n from r.adv 0).frames (absSt R a B (r.state 0)) r.ev t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change absSt R a B ((r.state t).run _ _ (r.adv t) (r.ev t)) = ASt.next R _ (arun R _ _ _ t) _
    rw [← ih]
    refine (absSt_run R a B (r.state t) (r.adv t) (r.ev t)).trans (next_congr R (fun i => ?_)
      (fun i => ?_) _ _)
    · exact congrArg (fun s => (s.rot : Matrix (Fin 2) (Fin 2) ℝ)) (hfr t i)
    · exact congrArg (fun s => s.scale.val) (hfr t i)

/-- The epochs of the engine are epochs of the abstract run. -/
theorem abs_epochs (r : PlaneEventRun axes_opaque_lights (alg R a B n)) (σ : ℕ → ASt n C)
    (hσ : ∀ t, absSt R a B (r.state t) = σ t) :
    ∀ m s t, ERun.EpochsOn r Set.univ m s t → AEpochs σ r.ev m s t
  | 0, _, _, h => h
  | m + 1, s, t, ⟨u, ⟨h1, h2⟩, h3⟩ => by
    refine ⟨u, ⟨h1, fun i => ?_⟩, abs_epochs r σ hσ m u t h3⟩
    obtain ⟨x, y, hx, hxy, hy, ⟨e1, p1⟩, e2, z, p2⟩ := h2 i trivial
    refine ⟨x, y, hx, hxy, hy, ⟨e1, ?_⟩, e2, z, ?_⟩
    · rw [← hσ x]
      change absPh R a B i ((r.state x).phase i) = _
      rw [p1]; rfl
    · rw [← hσ y]
      change absPh R a B i ((r.state y).phase i) = _
      rw [p2]; rfl

/-! ## The quiet end -/

omit [Fintype C] in
/-- From a quiet state in a colour that does nothing, no robot moves. -/
theorem quiet_stays {b : C} (hs : ∀ V, R b V = (b, 0)) (f : Fin n → Frame) {s : ASt n C}
    (hq : Quiet b s) (e : Ev n P) :
    Quiet b (s.next R f e) ∧ (s.next R f e).pos = s.pos := by
  classical
  have h0 : ∀ i, out R (f i) s i = (b, 0) := fun i => by unfold out; rw [(hq i).1]; exact hs _
  have g0 : ∀ i, glo (f i) 0 = 0 := fun i => by ext k; simp [glo]
  cases e with
  | idle => exact ⟨hq, rfl⟩
  | look i =>
    cases hp : s.ph i with
    | idle =>
      simp only [ASt.next, hp, h0, g0, add_zero, and_true]
      refine fun j => ⟨(hq j).1, ?_⟩
      by_cases h : j = i
      · subst h; simp
      · simpa [h] using (hq j).2
    | _ => simpa only [ASt.next, hp, and_true] using hq
  | compute i =>
    cases hp : s.ph i with
    | pend c y =>
      have hcy : c = b ∧ y = s.pos i := by
        rcases (hq i).2 with h | h | h <;> rw [hp] at h <;> cases h
        exact ⟨rfl, rfl⟩
      obtain ⟨rfl, rfl⟩ := hcy
      simp only [ASt.next, hp, and_true]
      intro j
      by_cases h : j = i
      · subst h; simp
      · simpa [h] using hq j
    | _ => simpa only [ASt.next, hp, and_true] using hq
  | progress i q =>
    cases hp : s.ph i with
    | move y =>
      have hy : y = s.pos i := by
        rcases (hq i).2 with h | h | h <;> rw [hp] at h <;> cases h
        rfl
      subst hy
      simp only [ASt.next, hp]
      split_ifs with h
      · rw [segment_same] at h
        have h : q = s.pos i := h
        subst h
        simpa only [Function.update_eq_self, and_true] using hq
      · exact ⟨hq, rfl⟩
    | _ => simpa only [ASt.next, hp, and_true] using hq
  | arrive i =>
    cases hp : s.ph i with
    | move y =>
      have hy : y = s.pos i := by
        rcases (hq i).2 with h | h | h <;> rw [hp] at h <;> cases h
        rfl
      subst hy
      simp only [ASt.next, hp, Function.update_eq_self, and_true]
      intro j
      by_cases h : j = i
      · subst h; exact ⟨(hq j).1, Or.inl (by simp)⟩
      · simpa [h] using hq j
    | _ => simpa only [ASt.next, hp, and_true] using hq

omit [Fintype C] in
/-- A robot that waits at `s` and no longer waits at `t` has looked in between. -/
theorem look_between (f : Fin n → Frame) (s₀ : ASt n C) (ev : ℕ → Ev n P) (i : Fin n) (s : ℕ)
    (hs : (arun R f s₀ ev s).ph i = .idle) (t : ℕ) (ht : s ≤ t)
    (h : (arun R f s₀ ev t).ph i ≠ .idle) :
    ∃ a, s ≤ a ∧ a < t ∧ ev a = .look i ∧ (arun R f s₀ ev a).ph i = .idle := by
  induction t, ht using Nat.le_induction with
  | base => exact absurd hs h
  | succ t hst ih =>
    by_cases hi : (arun R f s₀ ev t).ph i = .idle
    · change ((arun R f s₀ ev t).next R f (ev t)).ph i ≠ _ at h
      rcases next_robot R f (arun R f s₀ ev t) (ev t) i with ⟨_, h2, _⟩ | ⟨h1, _⟩ |
        ⟨c, y, h0, _⟩ | ⟨y, h0, _⟩
      · exact absurd (h2.trans hi) h
      · exact ⟨t, hst, t.lt_succ_self, h1, hi⟩
      · rw [hi] at h0; cases h0
      · rw [hi] at h0; cases h0
    · obtain ⟨a, h1, h2, h3⟩ := ih hi
      exact ⟨a, h1, h2.trans t.lt_succ_self, h3⟩

omit [Fintype C] in
/-- **A fair run has as many epochs as one likes.** -/
theorem exists_epochs (f : Fin n → Frame) (s₀ : ASt n C) (ev : ℕ → Ev n P)
    (hfair : ∀ i T, ∃ t ≥ T, ev t = .arrive i ∧ ∃ y, (arun R f s₀ ev t).ph i = .move y) :
    ∀ m s, ∃ t, AEpochs (arun R f s₀ ev) ev m s t
  | 0, s => ⟨s, le_rfl⟩
  | m + 1, s => by
    have h : ∀ i, ∃ a b, s ≤ a ∧ a ≤ b ∧ (ev a = .look i ∧ (arun R f s₀ ev a).ph i = .idle) ∧
        (ev b = .arrive i ∧ ∃ y, (arun R f s₀ ev b).ph i = .move y) := by
      intro i
      obtain ⟨t₁, h1, h2, y, h3⟩ := hfair i s
      have hi : (arun R f s₀ ev (t₁ + 1)).ph i = .idle := by
        change ((arun R f s₀ ev t₁).next R f (ev t₁)).ph i = _
        rw [h2]
        simp [ASt.next, h3]
      obtain ⟨t₂, h4, h5, z, h6⟩ := hfair i (t₁ + 1)
      obtain ⟨a, h7, h8, h9⟩ := look_between R f s₀ ev i _ hi t₂ h4 (by rw [h6]; simp)
      exact ⟨a, t₂, by omega, h8.le, h9, h5, z, h6⟩
    choose x y h1 h2 h3 h4 using h
    let u := s + ∑ i, (y i + 1)
    have hu : ∀ i, y i < u := fun i => by
      have := Finset.single_le_sum (f := fun i => y i + 1) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ i)
      omega
    obtain ⟨t, ht⟩ := exists_epochs f s₀ ev hfair m u
    exact ⟨t, u, ⟨Nat.le_add_right _ _, fun i => ⟨x i, y i, h1 i, h2 i, hu i, h3 i, h4 i⟩⟩, ht⟩

omit [Fintype C] in
/-- **A solver of the abstract model finishes the regular polygon.** -/
theorem finished_of_spec {b : C} {K : ℕ} (S : Spec R a b K Distinct Regular) (hn : 3 ≤ n)
    (f : Fin n → Frame) (s₀ : ASt n C) (ev : ℕ → Ev n P) (hq : Quiet a s₀)
    (hinj : Function.Injective s₀.pos) (T : ℕ) (hE : AEpochs (arun R f s₀ ev) ev K 0 T) :
    FinishedAt (fun t => (arun R f s₀ ev t).pos) T := by
  have hall := S.reach n hn f s₀ ev hq hinj 0 T hE
  obtain ⟨hQ, hreg⟩ := S.exit n hn f s₀ ev hq hinj T ⟨0, by omega⟩ (hall _) fun j _ => hall j
  refine ⟨hreg, fun t ht => ?_⟩
  have key : ∀ t, T ≤ t → Quiet b (arun R f s₀ ev t) ∧
      (arun R f s₀ ev t).pos = (arun R f s₀ ev T).pos := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact ⟨hQ, rfl⟩
    | succ t _ ih =>
      have := quiet_stays R S.stay f ih.1 (ev t)
      exact ⟨this.1, this.2.trans ih.2⟩
  exact (key t ht).2

end

noncomputable section

open Classical in
/-- **From the abstract solver to the claim at the model**: O(1) epochs with O(1) colours. -/
theorem claim_of_solvable (h : Solvable Distinct Regular) :
    ClaimT model_opaque_lights (Bound.atLeast (fun _ => 3)) (Bound.bigO (fun _ => 1))
      Bound.finite (Bound.bigO (fun _ => 1)) := by
  obtain ⟨C, _, R, a, b, K, S⟩ := h
  let Q := parts_opaque_lights.readings axes_opaque_lights goal_opaque_lights
  let u : model_opaque_lights.Algo :=
    ⟨prog R a, fun k hk => ⟨Common.lightConstraint_both _, fun _ _ _ _ => rfl, hk⟩⟩
  have hidle := parts_opaque_lights.admitsIdle axes_opaque_lights goal_opaque_lights rfl
  have hrun : ∀ k (hk : 3 ≤ k), Compose.uniformRun axes_opaque_lights goal_opaque_lights Q hidle
      u () k = ⟨k, (prog R a).run k, u.2 k hk⟩ := fun k hk =>
    dite_eq_left (show TeamOk goal_opaque_lights.team k from hk)
  have hev : Q.events := ⟨rfl, rfl⟩
  -- every admitted event run has finished after `K` epochs
  have fin : ∀ w : model_opaque_lights.World, 3 ≤ w.1.1 →
      ∀ (r : PlaneEventRun axes_opaque_lights (((prog R a).run w.1.1).at w.1.2.pattern))
        (d : PlaneEventCrash r),
      parts_opaque_lights.eventAdmitted axes_opaque_lights (PlaneInstance.initialConf
        axes_opaque_lights (((prog R a).run w.1.1).at w.1.2.pattern) rfl w.1.2) r d →
      (∀ T, r.EpochsOn d.crashedᶜ K 0 T → FinishedAt r.posAt T) ∧ ∃ T, FinishedAt r.posAt T := by
    intro w hk r d hadm
    obtain ⟨h0, hfr, hcr, hfair, -⟩ := hadm
    have hcr' : d.crashed = ∅ := (Set.ncard_eq_zero hcr.1).1 (Nat.le_zero.1 hcr.2)
    have hsim := (PlaneUnit.withUnit.left hfr).2
    have hσ := abs_arun R a w.1.2.pattern r hsim
    have hst : absSt R a w.1.2.pattern (r.state 0) = ⟨w.1.2.start, fun _ => a, fun _ => .idle⟩ := by
      change absSt R a w.1.2.pattern ⟨r.c₀, fun _ => .idle⟩ = _
      rw [h0]
      exact ASt.ext' (fun _ => rfl) (fun _ => Equiv.symm_apply_apply _ _) (fun _ => rfl)
    have hF := finished_of_spec R a S hk (show PlaneAdv w.1.1 from r.adv 0).frames
      (absSt R a w.1.2.pattern (r.state 0)) r.ev
      (by rw [hst]; exact fun _ => ⟨rfl, Or.inl rfl⟩) (by rw [hst]; exact w.2.2.2)
    have hpos : r.posAt = fun t => (arun R (show PlaneAdv w.1.1 from r.adv 0).frames
        (absSt R a w.1.2.pattern (r.state 0)) r.ev t).pos := funext fun t => by
      rw [← hσ t]; rfl
    rw [hpos]
    refine ⟨fun T hE => ?_, ?_⟩
    · rw [hcr', Set.compl_empty, PlaneEventRun.epochsOn_iff (PlaneAlgo.noHalt_of_axes _ rfl)] at hE
      exact hF T (abs_epochs R a w.1.2.pattern r _ hσ K 0 T hE)
    · obtain ⟨T, hT⟩ := exists_epochs R (show PlaneAdv w.1.1 from r.adv 0).frames
        (absSt R a w.1.2.pattern (r.state 0)) r.ev (fun i T => by
          obtain ⟨t, ht, he, y, hy⟩ := hfair i (by rw [hcr']; exact Set.notMem_empty i)
            (PlaneEventRun.not_halts (PlaneAlgo.noHalt_of_axes _ rfl) r i) T
          refine ⟨t, ht, he, y, ?_⟩
          rw [← hσ t]
          change absPh R a w.1.2.pattern i ((r.state t).phase i) = _
          rw [hy]; rfl) K 0
      exact ⟨T, hF T hT⟩
  have hbound : ∀ w : model_opaque_lights.World, 3 ≤ w.1.1 →
      (parts_opaque_lights.events axes_opaque_lights).timeBound w.1.1 ((prog R a).run w.1.1) w.1 K :=
    fun w hk _ r d hadm => (fin w hk r d hadm).1
  let M := modelOf axes_opaque_lights goal_opaque_lights Q
  have main : ∀ w : model_opaque_lights.World, 3 ≤ w.1.1 →
      model_opaque_lights.coloursAt u w ≤ Fintype.card C ∧ model_opaque_lights.timeBounded u w ∧
      model_opaque_lights.time u w ≤ K ∧ model_opaque_lights.Solves u w := by
    intro w hk
    change M.colours (Compose.uniformRun _ _ Q hidle u () w.1.1) ≤ Fintype.card C ∧
      M.timeBounded (Compose.uniformRun _ _ Q hidle u () w.1.1) w ∧
      M.time (Compose.uniformRun _ _ Q hidle u () w.1.1) w ≤ K ∧
      M.Solves (Compose.uniformRun _ _ Q hidle u () w.1.1) w
    rw [hrun _ hk]
    simp only [M, modelOf, ite_eq_left hev]
    refine ⟨le_rfl, ⟨K, hbound w hk⟩, ?_, trivial, ?_⟩
    · rw [leastBound, dite_eq_left ⟨K, hbound w hk⟩]
      exact Nat.find_min' _ (hbound w hk)
    · intro _ r d hadm
      exact goal_iff_finishedAt.mpr (fin w hk r d hadm).2
  let w₀ : model_opaque_lights.World :=
    ⟨⟨3, ⟨Specs.ngonVertex 0 1 0, 0⟩⟩, le_rfl, trivial,
      fun _ _ h => ngonVertex_injective 0 (by norm_num) h⟩
  have hw₀ : model_opaque_lights.admits u w₀ := by
    change (Compose.uniformRun _ _ Q hidle u () 3).1 = 3
    rw [hrun 3 le_rfl]
  refine ⟨u, 0, ⟨⟨w₀, hw₀, le_refl 3⟩, ⟨Fintype.card C, fun w hw => ?_⟩, trivial,
    ⟨⟨K, fun w hw => ?_⟩, fun w hw => (main w hw.2).2.1⟩, fun w hw => (main w hw.2).2.2.2⟩⟩
  · have := (main w hw.2).1
    show model_opaque_lights.coloursAt u w ≤ Fintype.card C * 1 + Fintype.card C
    omega
  · have := (main w hw.2).2.2.1
    show model_opaque_lights.time u w ≤ K * 1 + K
    omega

end

end MobilityMatters.Survey.UniformCircleFormation.Rows.OpaqueLightsConstant
