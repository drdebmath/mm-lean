module

public import MobilityMatters.Survey.PatternSequences.Lights.EventSteps

@[expose] public section

/-!
# `pattern-sequences/lights-async`, step S7: one rule from two, chosen by the start

Hub task #6870, part of [Das2020Luminous] Theorem 17 (p. 90595).  In `Theorem17` the protocol reads
the sequence `S` and not the start, but the rules of this library for `q(Γ) = 1`
(`AsymmetricColours.lean`) and for `q(Γ) > 1` (`SymmetricDesign.lean`, `Central.lean`,
`Mixed.lean`) are different programs.  The source merges its two cases in §IV-K (p. 90595): "the
distinction between these two cases is trivially done at the starting of the execution.  In any
subsequent configuration, it can be done depending on whether there are GOLD or RAINBOW robots."
This file does the same for any two rules: first by the start, then by the colours in view.

**The rule `switch A side`**, for two rule programs `A false`, `A true` and a property `side` of
finite sets of points that direct similarities do not change:
* The palette is one new first colour `raw` and the disjoint union of the two palettes.
* A robot that shows `raw` stays at its point and takes the first colour of `A k`.  If it sees a
  robot with a colour of `A k'`, then `k = k'`.  If all robots it sees show `raw`, then `k` is
  `side` of the set of points.
* A robot with a colour of `A k` keeps it and stays while it sees a robot that shows `raw`.
* When no robot shows `raw`, the robots with colours of `A k` follow `A k`.

**Stale *Looks*.**  No robot moves before the last `raw` robot has changed its colour.  So every
*Look* with a `raw` robot in view sees the points of the start, and a decision made from it (take
the first colour of `A k`, or stay) is right whenever it is carried out.  A robot can carry out such
a decision to stay after others have started to follow `A k`; for `A k` it is then a robot that
still waits.  `Rel.step` proves this for every step, so no simulation was made for this rule.

## Table: source → Lean name → status

| source | Lean name | status |
|---|---|---|
| §IV-K, p. 90595: the two cases in one algorithm | `switch` | DEFINED (for the rules of this library, not for the printed algorithms) |
| it reads only the pairs of a point and a colour, p. 90580, footnote 1 | `switch_readsPairs` | PROVED |
| its colours: one more than the two palettes together | `switch_c` | PROVED |
| each step of the switch is a step, or no step, of the chosen program | `Rel.step` | PROVED |
| each fair run of the switch has the motion of a fair run of the chosen program | `exists_run` | PROVED |
| the switch solves what the chosen program solves | `switch_solves` | PROVED |

This file has no plane geometry.  Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace MobilityMatters.Survey.PatternSequences.Lights.Switch

open MobilityMatters.Common MobilityMatters.Formalization MobilityMatters.Plane
open MobilityMatters.Assemble.Plane.Sequence
open MobilityMatters.Formalization.Symmetricity
open MobilityMatters.Survey.PatternSequences.LightsAsyncModel
open MobilityMatters.Survey.PatternSequences.Lights.EventSteps

noncomputable section

open Classical

/-! ## The palette -/

/-- The colours of the switch: a new first colour, or a colour of one of the two programs. -/
abbrev SCol (A : Bool → RuleProg) := Option (Σ k, Fin (A k).c)

/-- The number of the colours. -/
abbrev size (A : Bool → RuleProg) : ℕ := Fintype.card (SCol A)

/-- The new first colour, OFF. -/
def raw (A : Bool → RuleProg) : Fin (size A) := Fintype.equivFin (SCol A) none

/-- The colour `c` of the program `k`, as a colour of the switch. -/
def emb (A : Bool → RuleProg) (k : Bool) (c : Fin (A k).c) : Fin (size A) :=
  Fintype.equivFin (SCol A) (some ⟨k, c⟩)

variable {A : Bool → RuleProg} {k : Bool}

theorem emb_ne_raw (c : Fin (A k).c) : emb A k c ≠ raw A := fun h => by
  simpa using (Fintype.equivFin (SCol A)).injective h

theorem emb_side {k' : Bool} {c : Fin (A k).c} {c' : Fin (A k').c} (h : emb A k c = emb A k' c') :
    k = k' := by
  have h' := Option.some.inj ((Fintype.equivFin (SCol A)).injective h)
  exact congrArg Sigma.fst h'

theorem emb_inj {c c' : Fin (A k).c} (h : emb A k c = emb A k c') : c = c' := by
  have h' := Option.some.inj ((Fintype.equivFin (SCol A)).injective h)
  exact eq_of_heq (Sigma.mk.inj h').2

/-! ## The rule -/

/-- What the program `k` reads: the robots with its colours, all marked as single. -/
def part (A : Bool → RuleProg) (k : Bool) (V : Finset (P × Fin (size A))) : Obs (A k).c :=
  V.biUnion fun a => (Finset.univ.filter fun c => a.2 = emb A k c).image
    fun c => ((a.1, c), Occupancy.single)

theorem mem_part {V : Finset (P × Fin (size A))} {p : P} {c : Fin (A k).c} {o : Occupancy} :
    ((p, c), o) ∈ part A k V ↔ (p, emb A k c) ∈ V ∧ o = .single := by
  simp only [part, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
    true_and, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨q, l⟩, ha, c', hc, ⟨h1, h2⟩, h3⟩
    subst h2; subst h1
    exact ⟨by rw [← hc]; exact ha, h3.symm⟩
  · rintro ⟨h, rfl⟩
    exact ⟨_, h, c, rfl, ⟨rfl, rfl⟩, rfl⟩

/-- The rule of the switch, on the set of the occupied pairs. -/
def SAns (A : Bool → RuleProg) (side : Finset P → Bool) (V : Finset (P × Fin (size A))) (x : P)
    (l : Fin (size A)) : Set (Fin (size A) × P) :=
  {o | (l = raw A ∧ o.2 = x ∧ ∃ k, o.1 = emb A k (A k).off ∧
      ((∃ p c, (p, emb A k c) ∈ V) ∨ ((∀ a ∈ V, a.2 = raw A) ∧ side (V.image Prod.fst) = k))) ∨
    ((∀ a ∈ V, a.2 ≠ raw A) ∧ ∃ k c c', l = emb A k c ∧ o.1 = emb A k c' ∧
      (c', o.2) ∈ (A k).R (part A k V) x c)}

/-- `side` does not change under direct similarities. -/
def Inv (side : Finset P → Bool) : Prop := ∀ V : Finset P, V.Nonempty → ∀ r > 0, ∀ (θ : ℝ) (b : P),
  side (V.image (dirSim r θ b)) = side V

theorem part_image (V : Finset (P × Fin (size A))) (f : P → P) :
    part A k (V.image fun a => (f a.1, a.2)) = mapObs f (part A k V) := by
  ext ⟨⟨p, c⟩, o⟩
  rw [mem_part]
  simp only [mapObs, Finset.mem_image, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨⟨q, l⟩, h, h1, h2⟩, rfl⟩
    subst h2
    exact ⟨((q, c), .single), mem_part.2 ⟨h, rfl⟩, ⟨h1, rfl⟩, rfl⟩
  · rintro ⟨⟨⟨q, c'⟩, o'⟩, h, ⟨h1, h2⟩, h3⟩
    obtain ⟨h4, h5⟩ := mem_part.1 h
    subst h2
    exact ⟨⟨(q, _), h4, h1, rfl⟩, h3.symm.trans h5⟩

theorem SAns.mv {side : Finset P → Bool} (hside : Inv side) (r : ℝ) (hr : r > 0) (θ : ℝ) (b : P)
    (V : Finset (P × Fin (size A))) (x : P) (l l' : Fin (size A)) (D : P)
    (h : (l', D) ∈ SAns A side V x l) :
    (l', dirSim r θ b D) ∈
      SAns A side (V.image fun a => (dirSim r θ b a.1, a.2)) (dirSim r θ b x) l := by
  rcases h with ⟨h1, h2, k, h3, h4⟩ | ⟨h1, k, c, c', h2, h3, h4⟩
  · refine Or.inl ⟨h1, congrArg (dirSim r θ b) h2, k, h3, ?_⟩
    rcases h4 with ⟨p, c, h⟩ | ⟨h, h5⟩
    · exact Or.inl ⟨_, c, Finset.mem_image_of_mem _ h⟩
    · refine Or.inr ⟨Finset.forall_mem_image.2 h, ?_⟩
      have e : (V.image fun a => (dirSim r θ b a.1, a.2)).image Prod.fst =
          (V.image Prod.fst).image (dirSim r θ b) := by
        rw [Finset.image_image, Finset.image_image]; rfl
      rw [e]
      rcases (V.image Prod.fst).eq_empty_or_nonempty with h0 | h0
      · rw [h0] at h5 ⊢; exact h5
      · rw [hside _ h0 r hr θ b]; exact h5
  · refine Or.inr ⟨Finset.forall_mem_image.2 h1, k, c, c', h2, h3, ?_⟩
    rw [part_image]
    exact (A k).equivariant r hr θ b _ _ _ _ _ h4

/-- **The switch**: one rule program from two. -/
def switch (A : Bool → RuleProg) (side : Finset P → Bool) (hside : Inv side) : RuleProg :=
  .ofPairs (raw A) (SAns A side) (SAns.mv hside)

/-- The switch reads only the set of the occupied pairs. -/
theorem switch_readsPairs (side : Finset P → Bool) (hside : Inv side) :
    (switch A side hside).ReadsPairs := RuleProg.ofPairs_readsPairs _ _ _

/-- The palette of the switch: OFF and the two palettes. -/
theorem switch_c (side : Finset P → Bool) (hside : Inv side) :
    (switch A side hside).c = (A true).c + (A false).c + 1 := by
  show Fintype.card (SCol A) = _
  simp [Fintype.card_option, Fintype.card_sigma]

/-! ## The answers on a configuration -/

/-- The rule of the switch, with the palette written as `size A`. -/
def SR (A : Bool → RuleProg) (side : Finset P → Bool) (hside : Inv side) : Rule (size A) :=
  (switch A side hside).R

variable {n : ℕ} {side : Finset P → Bool} {hside : Inv side}

theorem sr_mem {cf : Snap n (size A)} {x : P} {l : Fin (size A)} {o : Fin (size A) × P}
    (h : o ∈ SR A side hside (obs cf) x l)
    (hne : (SAns A side (Finset.univ.image cf) x l).Nonempty) :
    o ∈ SAns A side (Finset.univ.image cf) x l := by
  have e := RuleProg.ofPairs_obs (raw A) (SAns A side) (SAns.mv hside) cf x l hne
  exact e ▸ h

theorem sr_stay {cf : Snap n (size A)} {x : P} {l : Fin (size A)} {o : Fin (size A) × P}
    (h : o ∈ SR A side hside (obs cf) x l)
    (hne : ¬ (SAns A side (Finset.univ.image cf) x l).Nonempty) : o = (l, x) := by
  have h' : o ∈ orStay (fun C => SAns A side (pairs C)) (obs cf) x l := h
  rw [orStay_of_empty (by rw [pairs_obs]; exact hne)] at h'
  exact h'

theorem move_self {x y : P} (h : NonRigidMove 1 x x y) : y = x :=
  MobilityMatters.Survey.PatternSequences.Lights.EventSteps.move_self h

/-- While all colours are `raw` or the first colour of `A k`, a `raw` robot takes that colour and
stays. -/
theorem look_raw {pos : Fin n → P} {lt : Fin n → Fin (size A)} {i : Fin n}
    (hl : ∀ j, lt j = emb A k (A k).off ∨ lt j = raw A) (hi : lt i = raw A)
    (hs : side (Finset.univ.image pos) = k) {l : Fin (size A)} {y : P}
    (h : (l, y) ∈ Outcome (SR A side hside) (obs fun j => (pos j, lt j)) (pos i) (lt i)) :
    l = emb A k (A k).off ∧ y = pos i := by
  obtain ⟨D, hD, hm⟩ := h
  have e : (Finset.univ.image fun j => (pos j, lt j)).image Prod.fst = Finset.univ.image pos := by
    rw [Finset.image_image]; rfl
  have hne : (SAns A side (Finset.univ.image fun j => (pos j, lt j)) (pos i) (lt i)).Nonempty := by
    refine ⟨(emb A k (A k).off, pos i), Or.inl ⟨hi, rfl, k, rfl, ?_⟩⟩
    by_cases ha : ∀ j, lt j = raw A
    · refine Or.inr ⟨?_, by rw [e]; exact hs⟩
      intro a h
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 h
      exact ha j
    · obtain ⟨j, hj⟩ := not_forall.1 ha
      exact Or.inl ⟨pos j, (A k).off, Finset.mem_image.2
        ⟨j, Finset.mem_univ _, by rw [(hl j).resolve_right hj]⟩⟩
  rcases sr_mem hD hne with ⟨-, h2, k', h3, h4⟩ | ⟨h1, -⟩
  · have hk : k' = k := by
      rcases h4 with ⟨p, c, h⟩ | ⟨-, h⟩
      · obtain ⟨j, -, hj⟩ := Finset.mem_image.1 h
        have hj := (Prod.mk.inj hj).2
        rcases hl j with h' | h'
        · exact emb_side (hj.symm.trans h')
        · exact absurd (hj.symm.trans h') (emb_ne_raw c)
      · rw [e, hs] at h; exact h.symm
    subst hk
    have h2 : D = pos i := h2
    subst h2
    exact ⟨h3, move_self hm⟩
  · exact absurd hi (h1 _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))

/-- A coloured robot that sees a `raw` robot keeps its colour and stays. -/
theorem look_wait {pos : Fin n → P} {lt : Fin n → Fin (size A)} {i j : Fin n}
    (hi : lt i ≠ raw A) (hj : lt j = raw A) {l : Fin (size A)} {y : P}
    (h : (l, y) ∈ Outcome (SR A side hside) (obs fun j => (pos j, lt j)) (pos i) (lt i)) :
    l = lt i ∧ y = pos i := by
  obtain ⟨D, hD, hm⟩ := h
  have e := sr_stay hD fun ⟨o, ho⟩ => by
    rcases ho with ⟨h1, -⟩ | ⟨h1, -⟩
    · exact hi h1
    · exact h1 _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)) hj
  obtain ⟨e1, e2⟩ := Prod.mk.inj e
  subst e2
  exact ⟨e1, move_self hm⟩

/-- When all robots have colours of `A k`, the outcomes are those of `A k`. -/
theorem look_act (hA : (A k).ReadsPairs) {pos : Fin n → P} {lt : Fin n → Fin (A k).c} {i : Fin n}
    {l : Fin (size A)} {y : P}
    (h : (l, y) ∈ Outcome (SR A side hside) (obs fun j => (pos j, emb A k (lt j))) (pos i)
      (emb A k (lt i))) :
    ∃ c, l = emb A k c ∧ (c, y) ∈ Outcome (A k).R (obs fun j => (pos j, lt j)) (pos i) (lt i) := by
  obtain ⟨D, hD, hm⟩ := h
  have e : (A k).R (part A k (Finset.univ.image fun j => (pos j, emb A k (lt j)))) =
      (A k).R (obs fun j => (pos j, lt j)) := by
    refine hA _ _ ?_
    rw [pairs_obs]
    ext ⟨p, c⟩
    simp only [pairs, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨⟨p', c'⟩, o⟩, h, h'⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h'
      obtain ⟨j, -, hj⟩ := Finset.mem_image.1 (mem_part.1 h).1
      obtain ⟨h1, h2⟩ := Prod.mk.inj hj
      exact ⟨j, by rw [h1, emb_inj h2]⟩
    · rintro ⟨j, hj⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hj
      exact ⟨((_, _), .single),
        mem_part.2 ⟨Finset.mem_image_of_mem _ (Finset.mem_univ j), rfl⟩, rfl⟩
  have hr : ∀ a ∈ Finset.univ.image fun j => (pos j, emb A k (lt j)), a.2 ≠ raw A := by
    intro a h
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 h
    exact emb_ne_raw _
  obtain ⟨⟨c', D'⟩, h'⟩ := (A k).total (obs fun j => (pos j, lt j)) (pos i) (lt i)
  have hne : (SAns A side (Finset.univ.image fun j => (pos j, emb A k (lt j))) (pos i)
      (emb A k (lt i))).Nonempty :=
    ⟨(emb A k c', D'), Or.inr ⟨hr, k, lt i, c', rfl, rfl, by rw [e]; exact h'⟩⟩
  rcases sr_mem hD hne with ⟨h1, -⟩ | ⟨-, k', c, c', h2, h3, h4⟩
  · exact absurd h1 (emb_ne_raw _)
  · have hk := emb_side h2
    subst hk
    rw [← emb_inj h2, e] at h4
    exact ⟨c', h3, D, h4, hm⟩

/-! ## A run of the switch is a run of the chosen program -/

/-- For the program `k` the robot waits; in the switch it waits too, or it carries out a decision to
stay. -/
def Lag (A : Bool → RuleProg) (k : Bool) (g : GS n (size A)) (h : GS n (A k).c) (j : Fin n) :
    Prop :=
  h.ph j = .idle ∧
    ((g.ph j = .idle ∧ (g.lt j = emb A k (h.lt j) ∨ g.lt j = raw A)) ∨
      (∃ cf, g.ph j = .looked cf (emb A k (h.lt j)) (h.pos j) ∧
        (g.lt j = emb A k (h.lt j) ∨ g.lt j = raw A)) ∨
      (g.ph j = .moving (h.pos j) ∧ g.lt j = emb A k (h.lt j)))

/-- The robot is in the same phase in both runs, after a *Look*. -/
def Same (A : Bool → RuleProg) (k : Bool) (g : GS n (size A)) (h : GS n (A k).c) (j : Fin n) :
    Prop :=
  g.lt j = emb A k (h.lt j) ∧
    ((∃ cf cf' l y, g.ph j = .looked cf (emb A k l) y ∧ h.ph j = .looked cf' l y) ∨
      ∃ y, g.ph j = .moving y ∧ h.ph j = .moving y)

/-- The state `g` of the switch corresponds to the state `h` of the program `k`. -/
structure Rel (A : Bool → RuleProg) (k : Bool) (p : Config n) (g : GS n (size A))
    (h : GS n (A k).c) : Prop where
  pos : g.pos = h.pos
  each : ∀ j, Lag A k g h j ∨ Same A k g h j
  first : (∃ j, g.lt j = raw A) → h = start p (A k).off

variable {p : Config n} {g g' : GS n (size A)} {h h' : GS n (A k).c}

theorem Rel.lt (H : Rel A k p g h) (j : Fin n) : g.lt j = emb A k (h.lt j) ∨ g.lt j = raw A := by
  rcases H.each j with ⟨-, ⟨-, a⟩ | ⟨-, -, a⟩ | ⟨-, a⟩⟩ | ⟨a, -⟩
  · exact a
  · exact a
  · exact Or.inl a
  · exact Or.inl a

/-- A moving robot has its colour. -/
theorem Rel.moving (H : Rel A k p g h) {j : Fin n} {y : P} (hj : g.ph j = .moving y) :
    g.lt j ≠ raw A := by
  rcases H.each j with ⟨-, ⟨a, -⟩ | ⟨_, a, -⟩ | ⟨-, a⟩⟩ | ⟨a, -⟩
  · rw [hj] at a; cases a
  · rw [hj] at a; cases a
  · rw [a]; exact emb_ne_raw _
  · rw [a]; exact emb_ne_raw _

/-- The robot is not in a decision to stay that the program does not know. -/
def Joined (g : GS n (size A)) (h : GS n (A k).c) (j : Fin n) : Prop :=
  g.ph j = .idle ∨ h.ph j ≠ .idle

/-- **One step.**  A step of the switch is a step, or no step, of the program `k`. -/
theorem Rel.step (hA : (A k).ReadsPairs) (hs : side (Finset.univ.image p) = k)
    (H : Rel A k p g h) (hg : Step (SR A side hside) g g') :
    ∃ h', Step (A k).R h h' ∧ Rel A k p g' h' ∧ (∀ j, g'.lt j = raw A → g.lt j = raw A) ∧
      ((∀ j, g.lt j ≠ raw A) → ∀ j, Joined g h j → Joined g' h' j) := by
  cases hg with
  | stay => exact ⟨h, .stay, H, fun _ a => a, fun _ _ a => a⟩
  | look i l y hi ho =>
    have hhi : h.ph i = .idle := by
      rcases H.each i with a | ⟨-, ⟨_, _, _, _, a, -⟩ | ⟨_, a, -⟩⟩
      · exact a.1
      · rw [hi] at a; cases a
      · rw [hi] at a; cases a
    by_cases hr : ∃ j, g.lt j = raw A
    · have h0 := H.first hr
      have key : l = emb A k (h.lt i) ∧ y = g.pos i := by
        by_cases hir : g.lt i = raw A
        · have := look_raw (k := k) (hside := hside) (pos := g.pos) (lt := g.lt) (i := i)
            (fun j => by have := H.lt j; rw [h0] at this; exact this) hir
            (by rw [H.pos, h0]; exact hs) ho
          rw [h0]; exact this
        · obtain ⟨j, hj⟩ := hr
          have := look_wait (hside := hside) (pos := g.pos) (lt := g.lt) hir hj ho
          exact ⟨this.1.trans ((H.lt i).resolve_right hir), this.2⟩
      refine ⟨h, .stay, ⟨H.pos, fun j => ?_, H.first⟩, fun _ a => a, fun a => ?_⟩
      · by_cases hj : j = i
        · subst hj
          refine Or.inl ⟨hhi, Or.inr (Or.inl ⟨cur g, ?_, H.lt j⟩)⟩
          show Function.update g.ph j _ j = _
          rw [Function.update_self, key.1, key.2, H.pos]
        · have := H.each j
          unfold Lag Same at this ⊢
          simpa only [Function.update_of_ne hj] using this
      · obtain ⟨j, hj⟩ := hr
        exact absurd hj (a j)
    · have hl : ∀ j, g.lt j = emb A k (h.lt j) := fun j =>
        (H.lt j).resolve_right fun a => hr ⟨j, a⟩
      have ho' : (l, y) ∈ Outcome (SR A side hside)
          (obs fun j => (h.pos j, emb A k (h.lt j))) (h.pos i) (emb A k (h.lt i)) := by
        have e : cur g = fun j => (h.pos j, emb A k (h.lt j)) := by
          funext j; show (g.pos j, g.lt j) = _; rw [H.pos, hl j]
        rw [← e, ← hl i, ← H.pos]; exact ho
      obtain ⟨c, rfl, hc⟩ := look_act hA ho'
      refine ⟨_, .look i c y hhi hc, ⟨H.pos, fun j => ?_, fun a => absurd a hr⟩, fun _ a => a,
        fun _ j a => ?_⟩
      · by_cases hj : j = i
        · subst hj
          exact Or.inr ⟨hl j, Or.inl ⟨cur g, cur h, c, y, Function.update_self ..,
            Function.update_self ..⟩⟩
        · have := H.each j
          unfold Lag Same at this ⊢
          simpa only [Function.update_of_ne hj] using this
      · unfold Joined at a ⊢
        by_cases hj : j = i
        · subst hj; right; simp
        · simpa only [Function.update_of_ne hj] using a
  | compute i cf l y hi =>
    rcases H.each i with ⟨a, b⟩ | ⟨a, b⟩
    · obtain ⟨rfl, rfl⟩ : l = emb A k (h.lt i) ∧ y = h.pos i := by
        rcases b with ⟨b, -⟩ | ⟨_, b, -⟩ | ⟨b, -⟩
        · rw [hi] at b; cases b
        · rw [hi] at b; cases b; exact ⟨rfl, rfl⟩
        · rw [hi] at b; cases b
      have hback : ∀ j, Function.update g.lt i (emb A k (h.lt i)) j = raw A → g.lt j = raw A := by
        intro j hj
        by_cases hji : j = i
        · subst hji; rw [Function.update_self] at hj; exact absurd hj (emb_ne_raw _)
        · rwa [Function.update_of_ne hji] at hj
      refine ⟨h, .stay, ⟨H.pos, fun j => ?_, fun ⟨j, hj⟩ => H.first ⟨j, hback j hj⟩⟩, hback,
        fun _ j c => ?_⟩
      · by_cases hj : j = i
        · subst hj
          exact Or.inl ⟨a, Or.inr (Or.inr ⟨Function.update_self .., Function.update_self ..⟩)⟩
        · have := H.each j
          unfold Lag Same at this ⊢
          simpa only [Function.update_of_ne hj] using this
      · unfold Joined at c ⊢
        by_cases hj : j = i
        · subst hj
          rcases c with c | c
          · rw [hi] at c; cases c
          · exact absurd a c
        · simpa only [Function.update_of_ne hj] using c
    · obtain ⟨cf', c, rfl, hh⟩ : ∃ cf' c, l = emb A k c ∧ h.ph i = .looked cf' c y := by
        rcases b with ⟨_, cf', c, _, b, b'⟩ | ⟨_, b, -⟩
        · rw [hi] at b; cases b; exact ⟨cf', c, rfl, b'⟩
        · rw [hi] at b; cases b
      have hback : ∀ j, Function.update g.lt i (emb A k c) j = raw A → g.lt j = raw A := by
        intro j hj
        by_cases hji : j = i
        · subst hji; rw [Function.update_self] at hj; exact absurd hj (emb_ne_raw _)
        · rwa [Function.update_of_ne hji] at hj
      refine ⟨_, .compute i cf' c y hh, ⟨H.pos, fun j => ?_, fun ⟨j, hj⟩ => ?_⟩, hback,
        fun _ j d => ?_⟩
      · by_cases hj : j = i
        · subst hj
          refine Or.inr ⟨?_, Or.inr ⟨y, Function.update_self .., Function.update_self ..⟩⟩
          show Function.update g.lt j _ j = emb A k (Function.update h.lt j c j)
          rw [Function.update_self, Function.update_self]
        · have := H.each j
          unfold Lag Same at this ⊢
          simpa only [Function.update_of_ne hj] using this
      · have h0 := H.first ⟨j, hback j hj⟩
        rw [h0] at hh; cases hh
      · unfold Joined at d ⊢
        by_cases hj : j = i
        · subst hj; right; simp
        · simpa only [Function.update_of_ne hj] using d
  | slide i y q hi hq =>
    rcases H.each i with ⟨a, b⟩ | ⟨a, b⟩
    · have hy : y = h.pos i := by
        rcases b with ⟨b, -⟩ | ⟨_, b, -⟩ | ⟨b, -⟩ <;> rw [hi] at b <;> cases b
        rfl
      rw [hy, H.pos, segment_same] at hq
      have hq : q = h.pos i := hq
      have e : Function.update g.pos i q = g.pos := by
        rw [hq, ← H.pos]; exact Function.update_eq_self i g.pos
      rw [e]
      exact ⟨h, .stay, H, fun _ a => a, fun _ _ a => a⟩
    · have hh : h.ph i = .moving y := by
        rcases b with ⟨_, _, _, _, b, -⟩ | ⟨_, b, b'⟩ <;> rw [hi] at b <;> cases b
        exact b'
      refine ⟨_, .slide i y q hh (by rw [← H.pos]; exact hq),
        ⟨by show Function.update g.pos i q = Function.update h.pos i q; rw [H.pos],
          fun j => ?_, fun c => ?_⟩, fun _ a => a, fun _ _ a => a⟩
      · by_cases hj : j = i
        · subst hj; exact Or.inr ⟨a, b⟩
        · have := H.each j
          unfold Lag Same at this ⊢
          simpa only [Function.update_of_ne hj] using this
      · have h0 := H.first c
        rw [h0] at hh; cases hh
  | arrive i y hi =>
    rcases H.each i with ⟨a, b⟩ | ⟨a, b⟩
    · have hy : y = h.pos i ∧ g.lt i = emb A k (h.lt i) := by
        rcases b with ⟨b, -⟩ | ⟨_, b, -⟩ | ⟨b, b'⟩ <;> rw [hi] at b <;> cases b
        exact ⟨rfl, b'⟩
      have e : Function.update g.pos i y = g.pos := by
        rw [hy.1, ← H.pos]; exact Function.update_eq_self i g.pos
      rw [e]
      refine ⟨h, .stay, ⟨H.pos, fun j => ?_, H.first⟩, fun _ a => a, fun _ j c => ?_⟩
      · by_cases hj : j = i
        · subst hj
          exact Or.inl ⟨a, Or.inl ⟨Function.update_self .., Or.inl hy.2⟩⟩
        · have := H.each j
          unfold Lag Same at this ⊢
          simpa only [Function.update_of_ne hj] using this
      · unfold Joined at c ⊢
        by_cases hj : j = i
        · subst hj; left; simp
        · simpa only [Function.update_of_ne hj] using c
    · have hh : h.ph i = .moving y := by
        rcases b with ⟨_, _, _, _, b, -⟩ | ⟨_, b, b'⟩ <;> rw [hi] at b <;> cases b
        exact b'
      refine ⟨_, .arrive i y hh,
        ⟨by show Function.update g.pos i y = Function.update h.pos i y; rw [H.pos],
          fun j => ?_, fun c => ?_⟩, fun _ a => a, fun _ j c => ?_⟩
      · by_cases hj : j = i
        · subst hj
          exact Or.inl ⟨Function.update_self .., Or.inl ⟨Function.update_self .., Or.inl a⟩⟩
        · have := H.each j
          unfold Lag Same at this ⊢
          simpa only [Function.update_of_ne hj] using this
      · have h0 := H.first c
        rw [h0] at hh; cases hh
      · unfold Joined at c ⊢
        by_cases hj : j = i
        · subst hj; left; simp
        · simpa only [Function.update_of_ne hj] using c

/-- **Each fair run of the switch has the motion of a fair run of the chosen program.** -/
theorem exists_run (hA : (A k).ReadsPairs) (hs : side (Finset.univ.image p) = k)
    {g : ℕ → GS n (size A)} (hg : Run (SR A side hside) g) (hf : Fair g)
    (h0 : g 0 = start p (raw A)) :
    ∃ h : ℕ → GS n (A k).c, Run (A k).R h ∧ Fair h ∧ h 0 = start p (A k).off ∧
      ∀ t, (g t).pos = (h t).pos := by
  have : Nonempty (GS n (A k).c) := ⟨start p (A k).off⟩
  choose! F hF using fun (t : ℕ) (h : GS n (A k).c) (H : Rel A k p (g t) h) =>
    H.step hA hs (hg t)
  let h : ℕ → GS n (A k).c := fun t => Nat.rec (start p (A k).off) (fun t x => F t x) t
  have hR : ∀ t, Rel A k p (g t) (h t) := by
    intro t
    induction t with
    | zero =>
      rw [h0]
      exact ⟨rfl, fun j => Or.inl ⟨rfl, Or.inl ⟨rfl, Or.inr rfl⟩⟩, fun _ => rfl⟩
    | succ t ih => exact (hF t _ ih).2.1
  have hstep := fun t => hF t _ (hR t)
  refine ⟨h, fun t => (hstep t).1, fun i T => ?_, rfl, fun t => (hR t).pos⟩
  -- after some time no robot shows `raw`
  have hkeep : ∀ j t d, (g t).lt j ≠ raw A → (g (t + d)).lt j ≠ raw A := by
    intro j t d hj
    induction d with
    | zero => exact hj
    | succ d ih => exact fun a => ih ((hstep (t + d)).2.2.1 j a)
  choose τ hτ using fun j => hf j 0
  have hN : ∀ t, Finset.univ.sup τ ≤ t → ∀ j, (g t).lt j ≠ raw A := by
    intro t ht j
    obtain ⟨y, hy⟩ := (hτ j).2.1
    have := hkeep j (τ j) (t - τ j) ((hR _).moving hy)
    rwa [Nat.add_sub_cancel' ((Finset.le_sup (Finset.mem_univ j)).trans ht)] at this
  obtain ⟨t₁, h1, hc1⟩ := hf i (max T (Finset.univ.sup τ))
  obtain ⟨t₂, h2, ⟨y, hy⟩, hc2⟩ := hf i (t₁ + 1)
  have hJ : ∀ d, Joined (g (t₁ + 1 + d)) (h (t₁ + 1 + d)) i := by
    intro d
    induction d with
    | zero => exact Or.inl hc1.2
    | succ d ih =>
      exact (hstep (t₁ + 1 + d)).2.2.2
        (hN _ (by have := le_max_right T (Finset.univ.sup τ); omega)) i ih
  have hj := hJ (t₂ - (t₁ + 1))
  rw [Nat.add_sub_cancel' h2] at hj
  refine ⟨t₂, by have := le_max_left T (Finset.univ.sup τ); omega, ?_, ?_⟩
  · rcases (hR t₂).each i with a | ⟨-, ⟨_, _, _, _, a, -⟩ | ⟨z, -, a⟩⟩
    · rcases hj with b | b
      · rw [hy] at b; cases b
      · exact absurd a.1 b
    · rw [hy] at a; cases a
    · exact ⟨z, a⟩
  · rcases (hR (t₂ + 1)).each i with a | ⟨-, ⟨_, _, _, _, a, -⟩ | ⟨_, a, -⟩⟩
    · exact a.1
    · rw [hc2] at a; cases a
    · rw [hc2] at a; cases a

/-- **The switch solves what the chosen program solves.** -/
theorem switch_solves (w : SeqWorld) (hA : (A k).ReadsPairs) (hs : side (startSet w) = k)
    (hsol : SolvesAbs (A k).R (A k).off w) :
    SolvesAbs (switch A side hside).R (switch A side hside).off w := by
  intro g hg hf h0
  obtain ⟨h, h1, h2, h3, h4⟩ := exists_run (side := side) (hside := hside) hA hs hg hf h0
  have e : (fun t => (g t).pos) = fun t => (h t).pos := funext h4
  rw [e]
  exact hsol h h1 h2 h3

end

end MobilityMatters.Survey.PatternSequences.Lights.Switch
