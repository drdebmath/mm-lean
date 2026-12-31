module

public import MobilityMatters.Survey.PatternSequences.Lights.EventSteps
public import Mathlib.Analysis.Convex.Between
public import Mathlib.Analysis.Normed.Affine.Convex

@[expose] public section

/-!
# `pattern-sequences/lights-async`: turns, walks and arrivals for any rule

Hub task #6881, part of [Das2020Luminous] Theorem 17 (`model_lights_async`, #6844).  The lemmas say
what a fair ASYNC run does with stale *Looks* and non-rigid moves; they hold for every `Rule` of
`EventSteps.lean`.  `turn`, `later_turn`, `later_still` and `evt_walk` were first proved in
`Asymmetric.lean` (#6866), the last three only for its rule `Act`.  **No survey row is proved here.**

* **One robot.**  If only robot `i` has something to do, its action happens on a fresh *Look*, and
  afterwards no old decision is pending (`turn`).  A walk of one robot ends (`evt_walk`).
* **Several robots at once** (`arrive_all`).  Each robot `i` of a set `A` has a fixed colour `l i`
  and a fixed destination `D i`, and the other robots have nothing to do.  Then all robots of `A`
  arrive with their colours, in finite time, in every fair run, and no old decision is pending.
  A robot of `A` with another colour may first take the colour `l i` where it stands (`Heads`).
  The hypotheses are asked only in the configurations `Between` the first one and the last one, and
  not in the last one, where the next phase of a program can begin.  With `D i` the own point of
  `i` this is the lemma for a change of colour by several robots.

Why stale decisions do no harm in `arrive_all`: a robot of `A` holds either a decision that changes
nothing, or the colour `l i` and a stop between its point and `D i` (`Held`).  Every full cycle of a
robot with the colour `l i` brings it to `D i` or nearer by at least `1`.

## Table: source → Lean name → status

| source | Lean name | status |
|---|---|---|
| ASYNC cycles, p. 90580: a decision may rest on an old *Look* | `Harmless`, `Quiet`, `Held` | DEFINITION |
| non-rigid moves, p. 90579: a robot is stopped at its destination or after at least `δ` (here `1`) | `evt_walk`, `arrive_all` | PROVED (helpers for any rule) |
| helper: one robot acts | `harmless_step`, `turn`, `later_turn`, `later_still` | PROVED |
| helper: the robots of a set arrive (common lemma of the phases P1 to P4 of #6867) | `held_step`, `arrive_all`, `later_arrive` | PROVED |
| Theorem 17, p. 90595 | — | NOT STATED here (`LightsAsyncModel.Theorem17`) |

`Dir` and `First` stay in `Asymmetric.lean`: they need `Das2015/LeaderClass.lean`.
Import closure: 57 of 60 (`EventSteps.lean` alone has 56).  Axioms: `propext`, `Classical.choice`,
`Quot.sound`.
-/

namespace MobilityMatters.Survey.PatternSequences.Lights.Turns

open MobilityMatters.Common MobilityMatters.Formalization MobilityMatters.Plane
open MobilityMatters.Survey.PatternSequences.Lights.EventSteps

noncomputable section

/-! ## One robot has something to do -/

section Turn
variable {n c : ℕ} {R : Rule c} {g : ℕ → GS n c}

/-- In the configuration `C` robot `j` has nothing to do: every answer keeps colour and point. -/
def Null (R : Rule c) (C : Snap n c) (j : Fin n) : Prop :=
  ∀ o ∈ R (obs C) (C j).1 (C j).2, o = ((C j).2, (C j).1)

/-- What robot `j` still holds from an old *Look* changes nothing. -/
def Harmless (s : GS n c) (j : Fin n) : Prop :=
  (∀ cf l y, s.ph j = .looked cf l y → l = s.lt j ∧ y = s.pos j) ∧
    ∀ y, s.ph j = .moving y → y = s.pos j

/-- No robot holds a decision that changes something. -/
def Quiet (s : GS n c) : Prop := ∀ j, Harmless s j

theorem nonRigid_self {x y : P} (h : NonRigidMove 1 x x y) : y = x :=
  MobilityMatters.Survey.PatternSequences.Lights.EventSteps.move_self h

theorem harmless_step {a b : GS n c} (h : Step R a b) {j : Fin n} (hj : Harmless a j)
    (hn : a.ph j = .idle → Null R (cur a) j ∨ b.ph j = .idle) :
    Harmless b j ∧ b.pos j = a.pos j ∧ b.lt j = a.lt j := by
  cases hp : a.ph j with
  | idle =>
    obtain ⟨h1, h2, h3⟩ := h.of_idle hp
    refine ⟨?_, h1, h2⟩
    have hidle : b.ph j = .idle → Harmless b j := fun h => by
      constructor <;> intros <;> simp_all
    rcases h3 with h3 | ⟨l, y, h3, D, hD, hm⟩
    · exact hidle h3
    · rcases hn hp with hn | hn
      · have e := hn _ hD
        simp only [Prod.mk.injEq] at e
        obtain ⟨e1, e2⟩ := e
        have hy : y = a.pos j := by
          have hm' : NonRigidMove 1 (a.pos j) D y := hm
          rw [e2] at hm'
          exact nonRigid_self hm'
        have hl : l = a.lt j := e1
        constructor
        · intro cf' l' y' h'
          rw [h3] at h'
          cases h'
          exact ⟨hl.trans h2.symm, hy.trans h1.symm⟩
        · intro y' h'
          rw [h3] at h'
          cases h'
      · exact hidle hn
  | looked cf l y =>
    obtain ⟨e1, e2⟩ := hj.1 _ _ _ hp
    obtain ⟨h1, ⟨h2, h3⟩ | ⟨h2, h3⟩⟩ := h.of_looked hp
    · refine ⟨⟨fun cf' l' y' h' => ?_, fun y' h' => ?_⟩, h1, h2⟩ <;> rw [h3] at h' <;> cases h'
      exact ⟨e1.trans h2.symm, e2.trans h1.symm⟩
    · refine ⟨⟨fun cf' l' y' h' => ?_, fun y' h' => ?_⟩, h1, h2.trans e1⟩ <;> rw [h3] at h' <;>
        cases h'
      exact e2.trans h1.symm
  | moving y =>
    have e := hj.2 _ hp
    subst e
    obtain ⟨h1, ⟨h2, h3⟩ | ⟨h2, h3⟩⟩ := h.of_moving hp
    · rw [segment_same] at h3
      have h3 : b.pos j = a.pos j := h3
      refine ⟨⟨fun cf' l' y' h' => ?_, fun y' h' => ?_⟩, h3, h1⟩ <;> rw [h2] at h' <;> cases h'
      exact h3.symm
    · refine ⟨⟨fun cf' l' y' h' => ?_, fun y' h' => ?_⟩, h3, h1⟩ <;> rw [h2] at h' <;> cases h'

/-- **One turn.**  No old decision is pending, and in the configuration `C` only robot `i` has
something to do.  Either `i` only changes its colour, or the others keep having nothing to do
while `i` is on its way with its new colour.  Then `i` performs its action on a fresh *Look*, and
afterwards no decision is pending. -/
theorem turn (hg : Run R g) (hf : Fair g) {t : ℕ} {C : Snap n c} (hq : Quiet (g t))
    (hC : cur (g t) = C) (i : Fin n) (h1 : ∀ j ≠ i, Null R C j)
    (h2 : (∀ o ∈ R (obs C) (C i).1 (C i).2, o.2 = (C i).1) ∨
      ∀ l D q, (l, D) ∈ R (obs C) (C i).1 (C i).2 →
        ∀ j ≠ i, Null R (Function.update C i (q, l)) j) :
    ∃ t' > t, ∃ l y, (l, y) ∈ Outcome R (obs C) (C i).1 (C i).2 ∧ Quiet (g t') ∧
      cur (g t') = Function.update C i (y, l) := by
  classical
  have hex : ∃ a, t ≤ a ∧ Looks g a i := by
    obtain ⟨u, hu⟩ := hg.fair_iff_epoch.1 hf t
    obtain ⟨a, b, h3, -, -, h4, -⟩ := hu.2 i
    exact ⟨a, h3, h4⟩
  set a := Nat.find hex with ha
  obtain ⟨hta, hla⟩ : t ≤ a ∧ Looks g a i := Nat.find_spec hex
  have hmin : ∀ s, t ≤ s → s < a → ¬ Looks g s i := fun s hs h h' => Nat.find_min hex h ⟨hs, h'⟩
  -- before the Look of `i`
  have c1 : ∀ s, t ≤ s → s ≤ a → Quiet (g s) ∧ cur (g s) = C := by
    intro s hs
    induction s, hs using Nat.le_induction with
    | base => exact fun _ => ⟨hq, hC⟩
    | succ s hs ih =>
      intro hsa
      obtain ⟨q1, q2⟩ := ih (by omega)
      have key : ∀ j, Harmless (g (s + 1)) j ∧ (g (s + 1)).pos j = (g s).pos j ∧
          (g (s + 1)).lt j = (g s).lt j := fun j => by
        refine harmless_step (hg s) (q1 j) fun hid => ?_
        by_cases hj : j = i
        · subst hj
          refine Or.inr ?_
          rcases ((hg s).of_idle hid).2.2 with h | ⟨l, y, h, -⟩
          · exact h
          · exact absurd ⟨hid, l, y, h⟩ (hmin s hs (by omega))
        · exact Or.inl (q2 ▸ h1 j hj)
      refine ⟨fun j => (key j).1, ?_⟩
      rw [← q2]
      exact funext fun j => Prod.ext (key j).2.1 (key j).2.2
  obtain ⟨qa, Ca⟩ := c1 a hta le_rfl
  obtain ⟨e, hae, hce⟩ := hf i a
  obtain ⟨b, d, l, y, -, cy⟩ := hg.exists_cycle hla hae hce
  have hab := cy.look_lt
  have hbd := cy.compute_lt
  have Cpi : (g a).pos i = (C i).1 := congrArg Prod.fst (congrFun Ca i)
  have Cli : (g a).lt i = (C i).2 := congrArg Prod.snd (congrFun Ca i)
  have hout : (l, y) ∈ Outcome R (obs C) (C i).1 (C i).2 := by
    have := cy.outcome
    rwa [Ca, Cpi, Cli] at this
  -- the others, one step on
  have oth : ∀ s, (∀ j ≠ i, Harmless (g s) j ∧ cur (g s) j = C j) →
      (∀ j ≠ i, Null R (cur (g s)) j) →
      ∀ j ≠ i, Harmless (g (s + 1)) j ∧ cur (g (s + 1)) j = C j := fun s h h' j hj => by
    obtain ⟨k1, k2, k3⟩ := harmless_step (hg s) (h j hj).1 fun _ => Or.inl (h' j hj)
    exact ⟨k1, (Prod.ext k2 k3 : cur (g (s + 1)) j = cur (g s) j).trans (h j hj).2⟩
  have cq : ∀ s, a ≤ s → s ≤ b → (∀ j ≠ i, Harmless (g s) j ∧ cur (g s) j = C j) ∧
      cur (g s) = C := by
    intro s hs
    induction s, hs using Nat.le_induction with
    | base => exact fun _ => ⟨fun j _ => ⟨qa j, congrFun Ca j⟩, Ca⟩
    | succ s hs ih =>
      intro hsb
      obtain ⟨q1, q2⟩ := ih (by omega)
      have q3 := oth s q1 (q2 ▸ h1)
      refine ⟨q3, funext fun j => ?_⟩
      by_cases hj : j = i
      · subst hj
        obtain ⟨-, k2, k3⟩ := cy.hold (s + 1) (by omega) hsb
        exact Prod.ext (k2.trans Cpi) (k3.trans Cli)
      · exact (q3 j hj).2
  obtain ⟨b1, b2⟩ := cq b hab.le le_rfl
  have b3 := oth b b1 (b2 ▸ h1)
  rcases h2 with h2 | h2
  · -- only the colour changes
    have hy : y = (C i).1 := by
      obtain ⟨D, hD, hm⟩ := hout
      have e : D = (C i).1 := h2 _ hD
      rw [e] at hm
      exact nonRigid_self hm
    obtain ⟨k1, k2, k3⟩ := cy.move (b + 1) (by omega) (by omega)
    rw [Cpi, hy, segment_same] at k3
    have k3 : (g (b + 1)).pos i = (C i).1 := k3
    refine ⟨b + 1, by omega, l, y, hout, fun j => ?_, funext fun j => ?_⟩
    · by_cases hj : j = i
      · subst hj
        refine ⟨fun cf' l' y' h' => ?_, fun y' h' => ?_⟩ <;> rw [k1] at h' <;> cases h'
        exact hy.trans k3.symm
      · exact (b3 j hj).1
    · by_cases hj : j = i
      · subst hj
        rw [Function.update_self]
        exact Prod.ext (k3.trans hy.symm) k2
      · rw [Function.update_of_ne hj]
        exact (b3 j hj).2
  · obtain ⟨D, hD, -⟩ := id hout
    have cm : ∀ s, b + 1 ≤ s → s ≤ d + 1 → ∀ j ≠ i, Harmless (g s) j ∧ cur (g s) j = C j := by
      intro s hs
      induction s, hs using Nat.le_induction with
      | base => exact fun _ => b3
      | succ s hs ih =>
        intro hsd
        have q1 := ih (by omega)
        refine oth s q1 ?_
        have : cur (g s) = Function.update C i ((g s).pos i, l) := funext fun j => by
          by_cases hj : j = i
          · subst hj
            rw [Function.update_self]
            exact Prod.ext rfl (cy.move s (by omega) (by omega)).2.1
          · rw [Function.update_of_ne hj]
            exact (q1 j hj).2
        rw [this]
        exact h2 l D _ hD
    have q1 := cm (d + 1) (by omega) le_rfl
    obtain ⟨k1, k2, k3⟩ := cy.done
    refine ⟨d + 1, by omega, l, y, hout, fun j => ?_, funext fun j => ?_⟩
    · by_cases hj : j = i
      · subst hj
        refine ⟨fun cf' l' y' h' => ?_, fun y' h' => ?_⟩ <;> rw [k1] at h' <;> cases h'
      · exact (q1 j hj).1
    · by_cases hj : j = i
      · subst hj
        rw [Function.update_self]
        exact Prod.ext k2 k3
      · rw [Function.update_of_ne hj]
        exact (q1 j hj).2

end Turn

/-! ## From configuration to configuration -/

section Seq
variable {n c : ℕ} {R : Rule c} (g : ℕ → GS n c)

/-- At time `t` the configuration is `C` and no old decision is pending. -/
def At (t : ℕ) (C : Snap n c) : Prop := Quiet (g t) ∧ cur (g t) = C

/-- From `C` the run comes, now or later, to a configuration with `X`. -/
def Evt (C : Snap n c) (X : Snap n c → Prop) : Prop :=
  ∀ t, At g t C → ∃ t' ≥ t, ∃ C', At g t' C' ∧ X C'

/-- From `C` the run comes, strictly later, to a configuration with `X`. -/
def Later (C : Snap n c) (X : Snap n c → Prop) : Prop :=
  ∀ t, At g t C → ∃ t' > t, ∃ C', At g t' C' ∧ X C'

variable {g} {C : Snap n c} {X Y : Snap n c → Prop}

theorem Evt.refl (h : X C) : Evt g C X := fun t ht => ⟨t, le_rfl, C, ht, h⟩

theorem Later.evt (h : Later g C X) : Evt g C X := fun t ht => by
  obtain ⟨t', h1, h2⟩ := h t ht
  exact ⟨t', h1.le, h2⟩

theorem Evt.trans (h : Evt g C X) (h' : ∀ C', X C' → Evt g C' Y) : Evt g C Y := fun t ht => by
  obtain ⟨t', h1, C', h2, h3⟩ := h t ht
  obtain ⟨t'', h4, h5⟩ := h' C' h3 t' h2
  exact ⟨t'', h1.trans h4, h5⟩

theorem Later.trans (h : Later g C X) (h' : ∀ C', X C' → Evt g C' Y) : Later g C Y :=
  fun t ht => by
    obtain ⟨t', h1, C', h2, h3⟩ := h t ht
    obtain ⟨t'', h4, h5⟩ := h' C' h3 t' h2
    exact ⟨t'', lt_of_lt_of_le h1 h4, h5⟩

variable (hg : Run R g) (hf : Fair g)
include hg hf

/-- `turn` as a step from configuration to configuration. -/
theorem later_turn (i : Fin n) (h1 : ∀ j ≠ i, Null R C j)
    (h2 : (∀ o ∈ R (obs C) (C i).1 (C i).2, o.2 = (C i).1) ∨
      ∀ l D q, (l, D) ∈ R (obs C) (C i).1 (C i).2 →
        ∀ j ≠ i, Null R (Function.update C i (q, l)) j)
    (h : ∀ l D y, (l, D) ∈ R (obs C) (C i).1 (C i).2 → NonRigidMove 1 (C i).1 D y →
      Evt g (Function.update C i (y, l)) Y) : Later g C Y := by
  intro t ⟨hq, hc⟩
  obtain ⟨t', h3, l, y, ⟨D, hD, hm⟩, h5, h6⟩ := turn hg hf hq hc i h1 h2
  obtain ⟨t'', h7, h8⟩ := h l D y hD hm t' ⟨h5, h6⟩
  exact ⟨t'', lt_of_lt_of_le h3 h7, h8⟩

/-- Robot `i` can only change its colour to `l0`, and the others have nothing to do. -/
theorem later_still (i : Fin n) (l0 : Fin c)
    (hu : ∀ o ∈ R (obs C) (C i).1 (C i).2, o = (l0, (C i).1)) (h1 : ∀ j ≠ i, Null R C j)
    (h : Evt g (Function.update C i ((C i).1, l0)) Y) : Later g C Y := by
  refine later_turn hg hf i h1 (.inl fun o ho => by rw [hu o ho]) fun l D y hl hm => ?_
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (hu _ hl)
  rwa [nonRigid_self hm]

/-- **A walk ends.**  While robot `i` shows the colour `l0` the others have nothing to do, and `i`
goes to a point of `A` as long as it is not in `A`.  If `A` is one point, or if every departure
leads into `A`, then it reaches `A`, for all choices of the stops. -/
theorem evt_walk (i : Fin n) (l0 : Fin c)
    (hn : ∀ q, ∀ j ≠ i, Null R (Function.update C i (q, l0)) j) (A : Set P) (hne : A.Nonempty)
    (hact : ∀ x ∉ A, ∀ o ∈ R (obs (Function.update C i (x, l0))) x l0, o.1 = l0 ∧ o.2 ∈ A)
    (hA : A.Subsingleton ∨ ∀ x ∉ A, ∀ y ≠ x, y ∈ A) (x : P) :
    Evt g (Function.update C i (x, l0)) fun C' => ∃ y ∈ A, C' = Function.update C i (y, l0) := by
  have step : ∀ x ∉ A, ∀ Y, (∀ D ∈ A, ∀ y, NonRigidMove 1 x D y →
      Evt g (Function.update C i (y, l0)) Y) → Evt g (Function.update C i (x, l0)) Y := by
    intro x hx Y hY
    refine (later_turn hg hf i (hn x) (.inr ?_) ?_).evt
    · intro l D q hl
      rw [Function.update_self] at hl
      obtain ⟨rfl, -⟩ := hact x hx _ hl
      rw [Function.update_idem]
      exact hn q
    · intro l D y hl hm
      rw [Function.update_self] at hl hm
      obtain ⟨rfl, hD⟩ := hact x hx _ hl
      rw [Function.update_idem]
      exact hY D hD y hm
  rcases hA with hA | hA
  · obtain ⟨a, ha⟩ := hne
    have key : ∀ N : ℕ, ∀ x, dist x a ≤ N → Evt g (Function.update C i (x, l0))
        fun C' => ∃ y ∈ A, C' = Function.update C i (y, l0) := by
      intro N
      induction N with
      | zero =>
        intro x hx
        have : x = a := dist_le_zero.1 (by simpa using hx)
        exact .refl ⟨x, this ▸ ha, rfl⟩
      | succ N ih =>
        intro x hx
        by_cases hxA : x ∈ A
        · exact .refl ⟨x, hxA, rfl⟩
        refine step x hxA _ fun D hD y hm => ?_
        obtain rfl := hA hD ha
        rcases hm.2 with rfl | h1
        · exact .refl ⟨y, ha, rfl⟩
        · refine ih y ?_
          have := dist_add_dist_of_mem_segment hm.1
          push_cast at hx
          linarith
    obtain ⟨N, hN⟩ := exists_nat_ge (dist x a)
    exact key N x hN
  · by_cases hxA : x ∈ A
    · exact .refl ⟨x, hxA, rfl⟩
    refine step x hxA _ fun D hD y hm => .refl ⟨y, hA x hxA y ?_, rfl⟩
    rintro rfl
    rcases hm.2 with h | h
    · exact hxA (h ▸ hD)
    · rw [dist_self] at h
      linarith

end Seq

/-! ## Several robots on their way at once -/

section Arrive
variable {n c : ℕ} {R : Rule c} {g : ℕ → GS n c}

/-- In the configuration `C` every answer of robot `i` has the colour `l0`, and it leads to `D0`;
or robot `i` still has another colour and only changes it. -/
def Heads (R : Rule c) (C : Snap n c) (i : Fin n) (l0 : Fin c) (D0 : P) : Prop :=
  ∀ o ∈ R (obs C) (C i).1 (C i).2,
    o.1 = l0 ∧ (o.2 = D0 ∨ (C i).2 ≠ l0 ∧ o.2 = (C i).1)

/-- What robot `i` holds from an old *Look* changes nothing, or it is the colour `l0` with a stop
between its point and `D0`. -/
def Held (s : GS n c) (i : Fin n) (l0 : Fin c) (D0 : P) : Prop :=
  (∀ cf l y, s.ph i = .looked cf l y →
    (l = s.lt i ∧ y = s.pos i) ∨ (l = l0 ∧ y ∈ segment ℝ (s.pos i) D0)) ∧
    ∀ y, s.ph i = .moving y → y = s.pos i ∨ (s.lt i = l0 ∧ y ∈ segment ℝ (s.pos i) D0)

theorem Harmless.held {s : GS n c} {i : Fin n} (h : Harmless s i) (l0 : Fin c) (D0 : P) :
    Held s i l0 D0 := ⟨fun _ _ _ e => .inl (h.1 _ _ _ e), fun _ e => .inl (h.2 _ e)⟩

/-- At the destination, with its colour, a robot holds nothing that changes something. -/
theorem Held.harmless {s : GS n c} {i : Fin n} {l0 : Fin c} {D0 : P} (h : Held s i l0 D0)
    (hp : s.pos i = D0) (hl : s.lt i = l0) : Harmless s i := by
  have key : ∀ y ∈ segment ℝ (s.pos i) D0, y = s.pos i := fun y hy => by
    rw [← hp, segment_same] at hy
    exact hy
  refine ⟨fun cf l y e => ?_, fun y e => ?_⟩
  · rcases h.1 _ _ _ e with h | ⟨h1, h2⟩
    · exact h
    · exact ⟨h1.trans hl.symm, key y h2⟩
  · rcases h.2 _ e with h | ⟨-, h2⟩
    · exact h
    · exact key y h2

theorem segment_split {p q y D : P} (h1 : q ∈ segment ℝ p y) (h2 : y ∈ segment ℝ p D) :
    q ∈ segment ℝ p D ∧ y ∈ segment ℝ q D := by
  simp only [mem_segment_iff_wbtw] at *
  exact ⟨h2.trans_left h1, h2.trans_left_right h1⟩

/-- One step of a robot on its way: it keeps point and colour, or it has the colour `l0` and is
between its old point and `D0`. -/
theorem held_step {a b : GS n c} (h : Step R a b) {i : Fin n} {l0 : Fin c} {D0 : P}
    (hi : Held a i l0 D0) (hn : Heads R (cur a) i l0 D0) :
    Held b i l0 D0 ∧ ((b.pos i = a.pos i ∧ b.lt i = a.lt i) ∨
      (b.lt i = l0 ∧ b.pos i ∈ segment ℝ (a.pos i) D0)) := by
  cases hp : a.ph i with
  | idle =>
    obtain ⟨h1, h2, h3⟩ := h.of_idle hp
    refine ⟨?_, .inl ⟨h1, h2⟩⟩
    rcases h3 with h3 | ⟨l, y, h3, D, hD, hm⟩
    · constructor <;> intros <;> simp_all
    · have hm : NonRigidMove 1 (a.pos i) D y := hm
      obtain ⟨e1, e2⟩ := hn _ hD
      have e1 : l = l0 := e1
      refine ⟨fun cf' l' y' h' => ?_, fun y' h' => ?_⟩ <;> rw [h3] at h' <;> cases h'
      refine .inr ⟨e1, ?_⟩
      rw [h1]
      rcases e2 with e2 | ⟨-, e2⟩
      · have e2 : D = D0 := e2
        exact e2 ▸ hm.1
      · have e2 : D = a.pos i := e2
        rw [e2] at hm
        rw [nonRigid_self hm]
        exact left_mem_segment ℝ _ _
  | looked cf l y =>
    have e := hi.1 _ _ _ hp
    obtain ⟨h1, ⟨h2, h3⟩ | ⟨h2, h3⟩⟩ := h.of_looked hp
    · refine ⟨⟨fun cf' l' y' h' => ?_, fun y' h' => ?_⟩, .inl ⟨h1, h2⟩⟩ <;> rw [h3] at h' <;>
        cases h'
      rwa [h1, h2]
    · refine ⟨⟨fun cf' l' y' h' => ?_, fun y' h' => ?_⟩, ?_⟩
      · rw [h3] at h'; cases h'
      · rw [h3] at h'; cases h'
        rw [h1, h2]
        exact e.imp And.right id
      · rw [h1, h2]
        exact e.imp (fun e => ⟨rfl, e.1⟩) fun e => ⟨e.1, left_mem_segment ℝ _ _⟩
  | moving y =>
    have e := hi.2 _ hp
    obtain ⟨h1, ⟨h2, h3⟩ | ⟨h2, h3⟩⟩ := h.of_moving hp
    · rcases e with e | ⟨e1, e2⟩
      · rw [e, segment_same] at h3
        have h3 : b.pos i = a.pos i := h3
        refine ⟨⟨fun cf' l' y' h' => ?_, fun y' h' => ?_⟩, .inl ⟨h3, h1⟩⟩ <;> rw [h2] at h' <;>
          cases h'
        exact .inl (e.trans h3.symm)
      · obtain ⟨k1, k2⟩ := segment_split h3 e2
        refine ⟨⟨fun cf' l' y' h' => ?_, fun y' h' => ?_⟩, .inr ⟨h1.trans e1, k1⟩⟩ <;>
          rw [h2] at h' <;> cases h'
        exact .inr ⟨h1.trans e1, k2⟩
    · refine ⟨⟨fun cf' l' y' h' => ?_, fun y' h' => ?_⟩, ?_⟩
      · rw [h2] at h'; cases h'
      · rw [h2] at h'; cases h'
      · rw [h3, h1]
        exact e.imp (fun e => ⟨e, rfl⟩) id

open Classical in
/-- The robots of `A` stand at `D` with the colours `l`, the others are as in `C`. -/
def arrived (C : Snap n c) (A : Set (Fin n)) (l : Fin n → Fin c) (D : Fin n → P) : Snap n c :=
  fun i => if i ∈ A then (D i, l i) else C i

theorem arrived_of_mem {C : Snap n c} {A : Set (Fin n)} {l : Fin n → Fin c} {D : Fin n → P}
    {i : Fin n} (h : i ∈ A) : arrived C A l D i = (D i, l i) := ite_eq_left h

theorem arrived_of_notMem {C : Snap n c} {A : Set (Fin n)} {l : Fin n → Fin c} {D : Fin n → P}
    {i : Fin n} (h : i ∉ A) : arrived C A l D i = C i := ite_eq_right h

/-- `C'` is on the way from `C` to `arrived C A l D`: the robots outside `A` are as in `C`, and a
robot of `A` is as in `C`, or it has its colour `l i` and is between its point in `C` and `D i`. -/
def Between (C : Snap n c) (A : Set (Fin n)) (l : Fin n → Fin c) (D : Fin n → P)
    (C' : Snap n c) : Prop :=
  (∀ i ∉ A, C' i = C i) ∧
    ∀ i ∈ A, C' i = C i ∨ ((C' i).2 = l i ∧ (C' i).1 ∈ segment ℝ (C i).1 (D i))

/-- **All robots of a set arrive.**  No old decision is pending in the configuration `C`.  In every
configuration on the way, except the last one, the robots outside `A` have nothing to do, and each
robot `i` of `A` heads for its fixed destination `D i` with its fixed colour `l i`.  Then, in every
fair run and for all stops of the non-rigid moves, there is a time at which all robots of `A` stand
at their destinations with their colours, the others are as before, and no old decision is pending.
Until then every configuration is on the way. -/
theorem arrive_all (hg : Run R g) (hf : Fair g) {t : ℕ} {C : Snap n c} (hq : Quiet (g t))
    (hC : cur (g t) = C) (A : Set (Fin n)) (l : Fin n → Fin c) (D : Fin n → P)
    (hN : ∀ C', Between C A l D C' → C' ≠ arrived C A l D → ∀ j ∉ A, Null R C' j)
    (hA : ∀ C', Between C A l D C' → C' ≠ arrived C A l D → ∀ i ∈ A, Heads R C' i (l i) (D i)) :
    ∃ t' ≥ t, Quiet (g t') ∧ cur (g t') = arrived C A l D ∧
      ∀ s, t ≤ s → s ≤ t' → Between C A l D (cur (g s)) := by
  classical
  let I : ℕ → Prop := fun s => Between C A l D (cur (g s)) ∧ (∀ j ∉ A, Harmless (g s) j) ∧
    ∀ i ∈ A, Held (g s) i (l i) (D i)
  have h0 : I t := ⟨by rw [hC]; exact ⟨fun _ _ => rfl, fun _ _ => .inl rfl⟩, fun j _ => hq j,
    fun i _ => (hq i).held _ _⟩
  have hs : ∀ s, I s → cur (g s) ≠ arrived C A l D → I (s + 1) ∧ ∀ i ∈ A,
      ((g (s + 1)).pos i = (g s).pos i ∧ (g (s + 1)).lt i = (g s).lt i) ∨
      ((g (s + 1)).lt i = l i ∧ (g (s + 1)).pos i ∈ segment ℝ ((g s).pos i) (D i)) := by
    rintro s ⟨⟨b1, b2⟩, b3, b4⟩ hne
    have k1 := fun j (hj : j ∉ A) =>
      harmless_step (hg s) (b3 j hj) fun _ => .inl (hN _ ⟨b1, b2⟩ hne j hj)
    have k2 := fun i (hi : i ∈ A) => held_step (hg s) (b4 i hi) (hA _ ⟨b1, b2⟩ hne i hi)
    refine ⟨⟨⟨fun j hj => ?_, fun i hi => ?_⟩, fun j hj => (k1 j hj).1, fun i hi => (k2 i hi).1⟩,
      fun i hi => (k2 i hi).2⟩
    · exact (Prod.ext (k1 j hj).2.1 (k1 j hj).2.2 : cur (g (s + 1)) j = cur (g s) j).trans (b1 j hj)
    · rcases (k2 i hi).2 with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · have e : cur (g (s + 1)) i = cur (g s) i := Prod.ext e1 e2
        rw [e]
        exact b2 i hi
      · refine .inr ⟨e1, ?_⟩
        rcases b2 i hi with e | ⟨-, e⟩
        · rw [← e]
          exact e2
        · exact (convex_segment _ _).segment_subset e (right_mem_segment ℝ _ _) e2
  have hex : ∃ s, t ≤ s ∧ cur (g s) = arrived C A l D := by
    by_contra hcon
    have hne : ∀ s ≥ t, cur (g s) ≠ arrived C A l D := fun s h h' => hcon ⟨s, h, h'⟩
    have hI : ∀ s ≥ t, I s := fun s h => by
      induction s, h using Nat.le_induction with
      | base => exact h0
      | succ s h ih => exact (hs s ih (hne s h)).1
    have each : ∀ i, ∃ s ≥ t, ∀ u ≥ s, i ∈ A → cur (g u) i = (D i, l i) := by
      intro i
      by_cases hi : i ∈ A
      swap
      · exact ⟨t, le_rfl, fun _ _ h => absurd h hi⟩
      have mv := fun s (h : s ≥ t) => (hs s (hI s h) (hne s h)).2 i hi
      have col : ∀ s ≥ t, (g s).lt i = l i → ∀ u ≥ s, (g u).lt i = l i := fun s h e u hu => by
        induction u, hu using Nat.le_induction with
        | base => exact e
        | succ u hu ih =>
          rcases mv u (h.le.trans hu) with ⟨-, k⟩ | ⟨k, -⟩
          · exact k.trans ih
          · exact k
      have dst : ∀ s ≥ t, ∀ u ≥ s, dist ((g u).pos i) (D i) ≤ dist ((g s).pos i) (D i) :=
        fun s h u hu => by
          induction u, hu using Nat.le_induction with
          | base => exact le_rfl
          | succ u hu ih =>
            rcases mv u (h.le.trans hu) with ⟨k, -⟩ | ⟨-, k⟩
            · rwa [k]
            · have := dist_add_dist_of_mem_segment k
              have := dist_nonneg (x := (g u).pos i) (y := (g (u + 1)).pos i)
              linarith
      have cyc : ∀ s ≥ t, ∃ a ≥ s, ∃ d ≥ a, ∃ y D', (g (d + 1)).pos i = y ∧
          (g (d + 1)).lt i = l i ∧ (D' = D i ∨ (g a).lt i ≠ l i ∧ D' = (g a).pos i) ∧
          NonRigidMove 1 ((g a).pos i) D' y := fun s h => by
        obtain ⟨u, hu⟩ := hg.fair_iff_epoch.1 hf s
        obtain ⟨a, b, d, l', y, h1, -, cy⟩ := hu.cycle hg i
        obtain ⟨D', hD, hm⟩ := cy.outcome
        have h2 : a ≥ t := h.le.trans h1
        obtain ⟨e1, e2⟩ := hA _ (hI a h2).1 (hne a h2) i hi _ hD
        have hab := cy.look_lt
        have hbd := cy.compute_lt
        exact ⟨a, h1, d, by omega, y, D', cy.done.2.1, cy.done.2.2.trans e1, e2, hm⟩
      have key : ∀ N : ℕ, ∀ s ≥ t, (g s).lt i = l i → dist ((g s).pos i) (D i) ≤ N →
          ∃ u ≥ s, (g u).pos i = D i := by
        intro N
        induction N with
        | zero => exact fun s _ _ h => ⟨s, le_rfl, dist_le_zero.1 (by simpa using h)⟩
        | succ N ih =>
          intro s h hl hd
          obtain ⟨a, h1, d, h2, y, D', e1, e2, e3, hm⟩ := cyc s h
          have hla := col s h hl a h1
          have hda := dst s h a h1
          rcases e3 with rfl | ⟨e3, -⟩
          · rcases hm.2 with e | e
            · exact ⟨d + 1, by omega, e1.trans e⟩
            · have := dist_add_dist_of_mem_segment hm.1
              obtain ⟨u, h3, h4⟩ := ih (d + 1) (by omega) e2 (by
                rw [e1]; push_cast at hd; linarith)
              exact ⟨u, by omega, h4⟩
          · exact absurd hla e3
      obtain ⟨a, h1, d, h2, -, -, -, e2, -⟩ := cyc t le_rfl
      obtain ⟨N, hN⟩ := exists_nat_ge (dist ((g (d + 1)).pos i) (D i))
      obtain ⟨u, h3, h4⟩ := key N (d + 1) (by omega) e2 hN
      refine ⟨u, by omega, fun v hv _ => Prod.ext ?_ (col (d + 1) (by omega) e2 v (by omega))⟩
      have := dst u (by omega) v hv
      rw [h4, dist_self] at this
      exact dist_le_zero.1 this
    choose s hst hsa using each
    have hle : ∀ i, s i ≤ max t (Finset.univ.sup s) := fun i =>
      (Finset.le_sup (Finset.mem_univ i)).trans (le_max_right _ _)
    refine hne (max t (Finset.univ.sup s)) (le_max_left _ _) (funext fun i => ?_)
    by_cases hi : i ∈ A
    · rw [arrived_of_mem hi]
      exact hsa i _ (hle i) hi
    · rw [arrived_of_notMem hi]
      exact (hI _ (le_max_left _ _)).1.1 i hi
  obtain ⟨h1, h2⟩ := Nat.find_spec hex
  have hmin : ∀ s, t ≤ s → s < Nat.find hex → cur (g s) ≠ arrived C A l D :=
    fun s h h' e => Nat.find_min hex h' ⟨h, e⟩
  have hI : ∀ s, t ≤ s → s ≤ Nat.find hex → I s := fun s h => by
    induction s, h using Nat.le_induction with
    | base => exact fun _ => h0
    | succ s h ih => exact fun h' => (hs s (ih (by omega)) (hmin s h (by omega))).1
  obtain ⟨-, k2, k3⟩ := hI _ h1 le_rfl
  refine ⟨_, h1, fun j => ?_, h2, fun s h h' => (hI s h h').1⟩
  by_cases hj : j ∈ A
  · have e := congrFun h2 j
    rw [arrived_of_mem hj] at e
    exact (k3 j hj).harmless (congrArg Prod.fst e) (congrArg Prod.snd e)
  · exact k2 j hj

/-- `arrive_all` as a step from configuration to configuration, for the series of the phases of a
program: at least one robot of `A` is not yet at its destination with its colour. -/
theorem later_arrive (hg : Run R g) (hf : Fair g) {C : Snap n c} (A : Set (Fin n))
    (l : Fin n → Fin c) (D : Fin n → P) (hne : ∃ i ∈ A, C i ≠ (D i, l i))
    (hN : ∀ C', Between C A l D C' → C' ≠ arrived C A l D → ∀ j ∉ A, Null R C' j)
    (hA : ∀ C', Between C A l D C' → C' ≠ arrived C A l D → ∀ i ∈ A, Heads R C' i (l i) (D i)) :
    Later g C fun C' => C' = arrived C A l D := by
  rintro t ⟨hq, hC⟩
  obtain ⟨t', h1, h2, h3, -⟩ := arrive_all hg hf hq hC A l D hN hA
  refine ⟨t', lt_of_le_of_ne h1 ?_, _, ⟨h2, h3⟩, rfl⟩
  rintro rfl
  obtain ⟨i, hi, h⟩ := hne
  exact h (by rw [← hC, h3, arrived_of_mem hi])

end Arrive

end

end MobilityMatters.Survey.PatternSequences.Lights.Turns
