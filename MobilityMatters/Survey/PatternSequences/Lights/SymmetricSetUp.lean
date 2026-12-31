module

public import MobilityMatters.Survey.PatternSequences.Lights.SymmetricDesign

@[expose] public section

/-!
# `pattern-sequences/lights-async`, step S4, piece P0: the set-up of design B

Hub task #6883, for [Das2020Luminous] Theorem 17 (p. 90595) with `q(start) > 1`.  The rule is that of
`SymmetricDesign.lean` (#6867), a different algorithm from the one of the paper; this file proves its
set-up phase, in place of Lemma 3.  **No survey row is proved here.**

From the start, with all robots `off`, every robot takes the colour of the rank of its class and
nobody moves.  At the first time without an `off` robot the state is `Painted`.

**Stale looks.**  The colour of an `off` robot depends only on the set of the occupied points, and that
set does not change before the last robot is painted.  A painted robot that sees an `off` robot stays.
So at every time before the end a robot is either `off`, with no decision or with the decision to
take its own colour where it stands, or it has its colour and is `Quiet` (`Going`).

**The team.**  The centre is the centroid of the start, and `base` is the offset of one point of the
class of rank 0.  Every offset is `z * base * exp (2π a I / q)` for exactly one `a < q` with `z` in the
sector `Cone q` (`exists_sector`, `sector_unique`).

## Table: source → Lean name → status

| source | Lean name | status |
|---|---|---|
| P0, set-up, in place of Lemma 3: statement `SetUps` of `SymmetricDesign.lean` | `setUps` | PROVED (it assumes `Ranks`, which is proved in `ClassRank.lean`) |
| the colours and sectors after the set-up | `exists_team` | PROVED (assumes `Ranks`) |
| an `off` robot takes the colour of its class and stays | `paint_rule` | PROVED |
| a painted robot waits while it sees an `off` robot | `wait_rule` | PROVED |
| every nonzero number is in exactly one sector | `exists_sector`, `sector_unique` | PROVED (`2 ≤ q` for existence; `a, b < q` for uniqueness; proofs in `SymmetricPlan.lean`) |
| stale looks during the set-up | `Going`, `Going.step` | DEFINED, PROVED |
| the set-up ends, in every fair run | `painted_later` | PROVED |
| Lemma 3 for the algorithm of the paper | — | NOT FORMALISED |
| Theorem 17, p. 90595 | — | NOT STATED here (`LightsAsyncModel.Theorem17`) |

`Ranks` is a hypothesis, as in the statement of `SetUps`, so that this file need not import
`ClassRank.lean`.

## Simulation (no part of the proof)

Separate Look, Compute and Move, stops at any point after `δ`, schedules synchronous, random and with
one slow robot, `q = 2, 3, 4`, all robots `off` at the start: 135 runs, no failure; the colours and the
unmoved points were checked in every run.  With the rule changed so that painted robots do not wait for
`off` robots, 28 of 45 runs fail.

Import closure: 59 of 60.  Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace MobilityMatters.Survey.PatternSequences.Lights.SymmetricDesign

open MobilityMatters.Common MobilityMatters.Formalization MobilityMatters.Plane
open MobilityMatters.Assemble.Plane.Sequence
open MobilityMatters.Formalization.Symmetricity
open MobilityMatters.Survey.PatternSequences.LightsAsyncModel
open MobilityMatters.Survey.PatternSequences.Lights.EventSteps

noncomputable section

open Classical

/-! ### Sectors

The proofs are in `SymmetricPlan.lean` (#6892). -/

theorem exp_sector (q a : ℕ) : Complex.exp (2 * Real.pi * (a : ℕ) / q * Complex.I) =
    Complex.exp (((a * (2 * Real.pi / q) : ℝ) : ℂ) * Complex.I) := Cone.exp_sector q a

/-- Every nonzero number is in one of the `q` sectors. -/
theorem exists_sector {q : ℕ} (hq : 2 ≤ q) {w : ℂ} (hw : w ≠ 0) :
    ∃ a < q, ∃ z ∈ Cone q, w = z * Complex.exp (2 * Real.pi * (a : ℕ) / q * Complex.I) :=
  Cone.exists_sector hq hw

/-- The sector is unique. -/
theorem sector_unique {q a b : ℕ} (ha : a < q) (hb : b < q) {z z' : ℂ} (hz : z ∈ Cone q)
    (hz' : z' ∈ Cone q)
    (h : z * Complex.exp (2 * Real.pi * (a : ℕ) / q * Complex.I) =
      z' * Complex.exp (2 * Real.pi * (b : ℕ) / q * Complex.I)) : a = b :=
  Cone.sector_unique ha hb hz hz' h

theorem one_mem_cone {q : ℕ} (hq : 0 < q) : (1 : ℂ) ∈ Cone q := Cone.one_mem hq

theorem rel_rot (c x : P) (q j : ℕ) : rel c (rotAbout c (2 * Real.pi * j / q) x) =
    rel c x * Complex.exp (2 * Real.pi * (j : ℕ) / q * Complex.I) := Cone.rel_rot c x q j

/-! ### The team -/

theorem role_ok (r : ℕ) :
    role g μ r = .init ∨ role g μ r = .up ∨ ∃ j, role g μ r = .grp j := by
  unfold role
  split_ifs
  · exact .inl rfl
  · exact .inr (.inr ⟨_, rfl⟩)
  · exact .inr (.inl rfl)

theorem role_eq_init {r : ℕ} (h : role g μ r = .init) : r = 0 := by
  unfold role at h
  split_ifs at h with h1
  exact h1

/-- The colour of robot `i` after the set-up. -/
def jobOf (g μ : ℕ) (w : SeqWorld) (i : Fin w.1) : Col g μ :=
  role g μ (rank (startSet w) (w.2.2.start i))

theorem jobOf_ne_off (w : SeqWorld) (i : Fin w.1) : jobOf g μ w i ≠ .off := by
  intro h
  rcases role_ok (g := g) (μ := μ) (rank (startSet w) (w.2.2.start i)) with e | e | ⟨j, e⟩ <;>
    · rw [jobOf, e] at h; cases h

/-- **The team of the start**: the colours by rank, and for every robot its sector.  A robot of the
frame class is itself the frame point of its sector. -/
theorem exists_team (hR : Ranks) (g μ : ℕ) (w : SeqWorld) (hq : 1 < symQ (startSet w)) {u : ℕ}
    (ha : u + 2 ≤ alpha (startSet w)) :
    ∃ T : Team w.1 (symQ (startSet w)) g μ u, T.job = jobOf g μ w ∧
      ∀ i, (∃ z ∈ Cone (symQ (startSet w)), rel T.c (w.2.2.start i) = z * T.sec i) ∧
        (T.job i = .init → rel T.c (w.2.2.start i) = T.sec i) := by
  have hc : centroid (startSet w) ∉ startSet w := fun h => by
    rw [symQ_of_centroid_mem h] at hq; omega
  obtain ⟨r1, -, r3⟩ := hR _ hc
  have hmem : ∀ i, w.2.2.start i ∈ startSet w := fun i =>
    Finset.mem_image_of_mem _ (Finset.mem_univ i)
  have hsur : ∀ x ∈ startSet w, ∃ i, w.2.2.start i = x := fun x hx => by
    obtain ⟨i, -, h⟩ := Finset.mem_image.1 hx
    exact ⟨i, h⟩
  obtain ⟨x0, hx0, hr0⟩ := r3 0 (by omega)
  have hne : (startSet w).Nonempty := ⟨x0, hx0⟩
  have hrel : ∀ x ∈ startSet w, rel (centroid (startSet w)) x ≠ 0 := fun x hx h =>
    hc (by rwa [← pgC_injective (sub_eq_zero.1 h)])
  have hrot : ∀ x ∈ startSet w, ∀ y ∈ startSet w,
      rank (startSet w) x = rank (startSet w) y → ∃ j < symQ (startSet w),
        rel (centroid (startSet w)) y = rel (centroid (startSet w)) x *
          Complex.exp (2 * Real.pi * (j : ℕ) / symQ (startSet w) * Complex.I) := by
    intro x hx y hy h
    obtain ⟨j, hj, e⟩ := mem_orbit.1 ((r1 x hx y hy).1 h)
    exact ⟨j, hj, by rw [← e, rel_rot]⟩
  have hrank : ∀ x ∈ startSet w, ∀ j : ℕ, rank (startSet w)
      (rotAbout (centroid (startSet w)) (2 * Real.pi * j / symQ (startSet w)) x) =
        rank (startSet w) x := fun x hx j =>
    ((r1 x hx _ (rot_mem hne j hx)).2 (rot_mem_orbit hne j x)).symm
  have hrotm : ∀ x ∈ startSet w, ∀ j : ℕ,
      rotAbout (centroid (startSet w)) (2 * Real.pi * j / symQ (startSet w)) x ∈ startSet w :=
    fun x hx j => rot_mem hne j hx
  generalize hcc : centroid (startSet w) = c at *
  have hb0 := hrel x0 hx0
  generalize hbb : rel c x0 = b at *
  generalize hqq : symQ (startSet w) = q at *
  have key : ∀ i, ∃ a < q, ∃ z ∈ Cone q, rel c (w.2.2.start i) =
      z * (b * Complex.exp (2 * Real.pi * (a : ℕ) / q * Complex.I)) := by
    intro i
    obtain ⟨a, h1, z, h2, h3⟩ := exists_sector (q := q) (by omega)
      (div_ne_zero (hrel _ (hmem i)) hb0)
    refine ⟨a, h1, z, h2, ?_⟩
    rw [div_eq_iff hb0] at h3
    rw [h3]; ring
  choose a ha' z hz he using key
  have uniq : ∀ i a', a' < q → ∀ z' ∈ Cone q, rel c (w.2.2.start i) =
      z' * (b * Complex.exp (2 * Real.pi * (a' : ℕ) / q * Complex.I)) → a i = a' := by
    intro i a' h1 z' h2 h3
    refine sector_unique (ha' i) h1 (hz i) h2 (mul_left_cancel₀ hb0 ?_)
    rw [he i] at h3
    linear_combination h3
  have pick : ∀ l : Col g μ, (l = .init ∨ l = .up ∨ ∃ j : Fin g, j.1 < u ∧ l = .grp j) →
      ∃ r < alpha (startSet w), role g μ r = l := by
    rintro l (rfl | rfl | ⟨j, hj, rfl⟩)
    · exact ⟨0, by omega, by simp [role]⟩
    · exact ⟨1, by omega, by simp [role]⟩
    · refine ⟨j.1 + 2, by omega, ?_⟩
      have : 2 ≤ j.1 + 2 ∧ j.1 + 2 - 2 < g := ⟨by omega, by omega⟩
      simp [role]
  refine ⟨{ c := c
            sec := fun i => b * Complex.exp (2 * Real.pi * (a i : ℕ) / q * Complex.I)
            job := jobOf g μ w
            job_ok := fun i => role_ok _
            base := b
            base_ne := hb0
            sec_mem := fun i => ⟨a i, ha' i, rfl⟩
            cover := ?_ }, rfl, fun i => ⟨⟨z i, hz i, he i⟩, fun hi => ?_⟩⟩
  · intro l hl
    obtain ⟨r, hr, hrl⟩ := pick l hl
    obtain ⟨x, hx, hxr⟩ := r3 r hr
    obtain ⟨i0, hi0⟩ := hsur x hx
    ext s
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
    constructor
    · rintro ⟨i, -, rfl⟩
      exact ⟨a i, ha' i, rfl⟩
    · rintro ⟨k, hk, rfl⟩
      -- turn `x` by `k - a i0` sectors
      obtain ⟨i, hi⟩ := hsur _ (hrotm x hx (k + (q - a i0)))
      have hik : a i = k := by
        refine uniq i k hk (z i0) (hz i0) ?_
        have e1 : Complex.exp (2 * Real.pi * ((k + (q - a i0) : ℕ) : ℂ) / q * Complex.I) *
            Complex.exp (2 * Real.pi * (a i0 : ℕ) / q * Complex.I) =
            Complex.exp (2 * Real.pi * (k : ℕ) / q * Complex.I) := by
          have hq' : (q : ℂ) ≠ 0 := by
            have : q ≠ 0 := by omega
            exact_mod_cast this
          rw [← Complex.exp_add, ← Complex.exp_periodic (2 * Real.pi * (k : ℕ) / q * Complex.I)]
          congr 1
          rw [Nat.cast_add, Nat.cast_sub (ha' i0).le]
          field_simp
          ring
        rw [hi, rel_rot, ← hi0, he i0, ← e1]
        ring
      refine ⟨i, ?_, by rw [hik]⟩
      rw [jobOf, hi, hrank x hx, hxr, hrl]
  · have h0 : rank (startSet w) (w.2.2.start i) = 0 := role_eq_init hi
    obtain ⟨j, hj, e⟩ := hrot x0 hx0 _ (hmem i) (by rw [hr0, h0])
    rw [hbb] at e
    have : a i = j := uniq i j hj 1 (one_mem_cone (by omega)) (by rw [e, one_mul])
    show rel c _ = b * Complex.exp (2 * Real.pi * (a i : ℕ) / q * Complex.I)
    rw [this, e]

/-! ### The rule during the set-up -/

variable {k : ℕ} (p : ℕ → Plan m g μ)

theorem mem_seen_image {cf : Snap k (Fintype.card (Col g μ))} (j : Fin k) :
    ((cf j).1, (code g μ).symm (cf j).2) ∈ seen (Finset.univ.image cf) :=
  Finset.mem_image_of_mem (fun a : P × Fin _ => (a.1, (code g μ).symm a.2))
    (Finset.mem_image_of_mem cf (Finset.mem_univ j))

theorem fst_seen (cf : Snap k (Fintype.card (Col g μ))) :
    (seen (Finset.univ.image cf)).image Prod.fst = Finset.univ.image fun j => (cf j).1 := by
  ext x; simp [seen]

/-- An answer of the program is an answer of the rule, or "keep the colour, stay". -/
theorem prog_mem {cf : Snap k (Fintype.card (Col g μ))} {x D : P}
    {l l' : Fin (Fintype.card (Col g μ))} (h : (l', D) ∈ (prog p).R (obs cf) x l) :
    Ans (p (framePts (seen (Finset.univ.image cf))).card) (seen (Finset.univ.image cf)) x
      ((code g μ).symm l) ((code g μ).symm l') D ∨
    ((l' = l ∧ D = x) ∧ ¬ (rulePairs p (Finset.univ.image cf) x l).Nonempty) := by
  have h' : (l', D) ∈ orStay (fun C => rulePairs p (pairs C)) (obs cf) x l := h
  by_cases hne : (rulePairs p (pairs (obs cf)) x l).Nonempty
  · rw [orStay_of_nonempty (R := fun C => rulePairs p (pairs C)) hne] at h'
    have h2 : (l', D) ∈ rulePairs p (pairs (obs cf)) x l := h'
    rw [pairs_obs] at h2
    exact .inl h2
  · rw [orStay_of_empty (R := fun C => rulePairs p (pairs C)) hne] at h'
    rw [pairs_obs] at hne
    exact .inr ⟨Prod.mk.inj (Set.mem_singleton_iff.1 h'), hne⟩

/-- **An `off` robot** takes the colour of the rank of its class and stays, whatever the other
colours are. -/
theorem paint_rule {cf : Snap k (Fintype.card (Col g μ))} (j : Fin k) {x D : P}
    {l' : Fin (Fintype.card (Col g μ))} (h : (l', D) ∈ (prog p).R (obs cf) x (code g μ .off)) :
    l' = code g μ (role g μ (rank (Finset.univ.image fun j => (cf j).1) x)) ∧ D = x := by
  have hV : ((seen (Finset.univ.image cf)).image Prod.fst).Nonempty :=
    ⟨_, Finset.mem_image_of_mem _ (mem_seen_image j)⟩
  rcases prog_mem p h with h | ⟨-, h⟩
  · rw [Equiv.symm_apply_apply] at h
    generalize hl : (code g μ).symm l' = c at h
    rw [Equiv.symm_apply_eq] at hl
    cases h with
    | paint _ => rw [hl, fst_seen]; exact ⟨rfl, rfl⟩
    | cross h1 => exact h1.elim
  · refine absurd ⟨(code g μ (role g μ (rank ((seen (Finset.univ.image cf)).image Prod.fst) x)), x),
      ?_⟩ h
    show Ans _ _ _ _ _ _
    simp only [Equiv.symm_apply_apply]
    exact .paint hV

/-- **A painted robot waits** while it sees an `off` robot. -/
theorem wait_rule {cf : Snap k (Fintype.card (Col g μ))} {j : Fin k}
    (hj : (cf j).2 = code g μ .off) {x D : P} {l l' : Fin (Fintype.card (Col g μ))}
    (hl : l ≠ code g μ .off) (h : (l', D) ∈ (prog p).R (obs cf) x l) : l' = l ∧ D = x := by
  rcases prog_mem p h with h' | ⟨h', -⟩
  · clear h
    exfalso
    have hm := mem_seen_image (g := g) (μ := μ) (cf := cf) j
    rw [hj, Equiv.symm_apply_apply] at hm
    have no : ¬ ∀ a ∈ seen (Finset.univ.image cf), a.2 ≠ Col.off := fun h => h _ hm rfl
    have hl' : (code g μ).symm l ≠ .off := fun e => hl ((Equiv.symm_apply_eq _).1 e)
    generalize (code g μ).symm l = c at h' hl'
    generalize (code g μ).symm l' = c' at h'
    cases h' with
    | paint _ => exact hl' rfl
    | upInit h1 | cross _ h1 | group _ h1 | descend _ h1 | turn _ h1 | upNext _ h1 => exact no h1.1
    | initForm h1 | formDone _ h1 | doneForm _ h1 => exact no h1
  · exact h'

/-! ### The run -/

variable {w : SeqWorld}

/-- **During the set-up**: nobody has moved, and every robot is `off`, with no decision or with the
decision to take its colour, or it has its colour and is quiet. -/
def Going (g μ : ℕ) (w : SeqWorld) (s : St w.1 g μ) : Prop := ∀ i, s.pos i = w.2.2.start i ∧
  ((s.lt i = code g μ .off ∧ (s.ph i = .idle ∨
      ∃ cf, s.ph i = .looked cf (code g μ (jobOf g μ w i)) (w.2.2.start i))) ∨
    (s.lt i = code g μ (jobOf g μ w i) ∧ Quiet s i))

theorem job_code_ne (i : Fin w.1) : code g μ (jobOf g μ w i) ≠ code g μ .off := fun h =>
  jobOf_ne_off w i ((code g μ).injective h)

theorem nonRigid_stay {x y : P} (h : NonRigidMove 1 x x y) : y = x :=
  MobilityMatters.Survey.PatternSequences.Lights.EventSteps.move_self h

/-- One step of the set-up; a robot that has its colour keeps it. -/
theorem Going.step {a b : St w.1 g μ} (ha : Going g μ w a) (hs : Step (prog p).R a b)
    (ho : ∃ j, a.lt j = code g μ .off) :
    Going g μ w b ∧ ∀ i, a.lt i ≠ code g μ .off → b.lt i ≠ code g μ .off := by
  obtain ⟨j, hj⟩ := ho
  have hpts : (Finset.univ.image fun j => (cur a j).1) = startSet w := by
    ext x; simp [cur, startSet, fun i => (ha i).1]
  suffices H : ∀ i, (b.pos i = w.2.2.start i ∧
      ((b.lt i = code g μ .off ∧ (b.ph i = .idle ∨
        ∃ cf, b.ph i = .looked cf (code g μ (jobOf g μ w i)) (w.2.2.start i))) ∨
      (b.lt i = code g μ (jobOf g μ w i) ∧ Quiet b i))) ∧
      (a.lt i ≠ code g μ .off → b.lt i ≠ code g μ .off) from
    ⟨fun i => (H i).1, fun i => (H i).2⟩
  intro i
  obtain ⟨hp, ⟨hl, hi | ⟨cf, hi⟩⟩ | ⟨hl, hi | ⟨cf, hi⟩ | hi⟩⟩ := ha i
  · obtain ⟨h1, h2, h3⟩ := hs.of_idle hi
    refine ⟨⟨h1.trans hp, .inl ⟨h2.trans hl, h3.imp id ?_⟩⟩, fun h => absurd hl h⟩
    rintro ⟨l, y, h3, D, hD, hm⟩
    have hD' : (l, D) ∈ (prog p).R (obs (cur a)) (a.pos i) (code g μ .off) := by
      rw [← hl]; exact hD
    obtain ⟨e1, rfl⟩ := paint_rule p j hD'
    have e3 : rank (Finset.univ.image fun j => (cur a j).1) (a.pos i) =
        rank (startSet w) (w.2.2.start i) := by rw [hpts, hp]
    have e1 : l = code g μ (jobOf g μ w i) := e1.trans (congrArg (fun r => code g μ (role g μ r)) e3)
    have e2 : y = a.pos i := nonRigid_stay hm
    exact ⟨cur a, by rw [h3, e1, e2, hp]; rfl⟩
  · obtain ⟨h1, ⟨h2, h3⟩ | ⟨h2, h3⟩⟩ := hs.of_looked hi
    · exact ⟨⟨h1.trans hp, .inl ⟨h2.trans hl, .inr ⟨cf, h3⟩⟩⟩, fun h => absurd hl h⟩
    · exact ⟨⟨h1.trans hp, .inr ⟨h2, .inr (.inr (by rw [h3, h1, hp]; rfl))⟩⟩,
        fun h => absurd hl h⟩
  · obtain ⟨h1, h2, h3⟩ := hs.of_idle hi
    have hl' : b.lt i = code g μ (jobOf g μ w i) := h2.trans hl
    refine ⟨⟨h1.trans hp, .inr ⟨hl', h3.imp id fun h => .inl ?_⟩⟩, fun _ => hl' ▸ job_code_ne i⟩
    obtain ⟨l, y, h3, D, hD, hm⟩ := h
    have hD' : (l, D) ∈ (prog p).R (obs (cur a)) (a.pos i) (a.lt i) := hD
    obtain ⟨e1, rfl⟩ := wait_rule p (j := j) hj (hl ▸ job_code_ne i) hD'
    have e2 : y = a.pos i := nonRigid_stay hm
    exact ⟨cur a, by rw [h3, e1, e2, h1, h2]; rfl⟩
  · obtain ⟨h1, ⟨h2, h3⟩ | ⟨h2, h3⟩⟩ := hs.of_looked hi
    · have hl' : b.lt i = code g μ (jobOf g μ w i) := h2.trans hl
      exact ⟨⟨h1.trans hp, .inr ⟨hl', .inr (.inl ⟨cf, by rw [h3, h1, h2]; rfl⟩)⟩⟩,
        fun _ => hl' ▸ job_code_ne i⟩
    · have hl' : b.lt i = code g μ (jobOf g μ w i) := h2.trans hl
      exact ⟨⟨h1.trans hp, .inr ⟨hl', .inr (.inr (by rw [h3, h1]; rfl))⟩⟩,
        fun _ => hl' ▸ job_code_ne i⟩
  · obtain ⟨h1, ⟨h2, h3⟩ | ⟨h2, h3⟩⟩ := hs.of_moving hi
    · have hl' : b.lt i = code g μ (jobOf g μ w i) := h1.trans hl
      rw [segment_same] at h3
      have h3 : b.pos i = a.pos i := h3
      exact ⟨⟨h3.trans hp, .inr ⟨hl', .inr (.inr (by rw [h2, h3]; rfl))⟩⟩,
        fun _ => hl' ▸ job_code_ne i⟩
    · have hl' : b.lt i = code g μ (jobOf g μ w i) := h1.trans hl
      exact ⟨⟨h3.trans hp, .inr ⟨hl', .inl h2⟩⟩, fun _ => hl' ▸ job_code_ne i⟩

/-- **The set-up ends**: in every fair run from the start there is a later time at which nobody has
moved, every robot has the colour of its class, and every robot is quiet. -/
theorem painted_later (h0 : 0 < w.1) {h : ℕ → St w.1 g μ} (hR : Run (prog p).R h) (hF : Fair h)
    {t : ℕ} (ht : h t = start w.2.2.start (code g μ .off)) :
    ∃ t' > t, ∀ i, (h t').pos i = w.2.2.start i ∧ (h t').lt i = code g μ (jobOf g μ w i) ∧
      Quiet (h t') i := by
  have hg : Going g μ w (h t) := fun i => by rw [ht]; exact ⟨rfl, .inl ⟨rfl, .inl rfl⟩⟩
  suffices H : ∃ t' ≥ t, Going g μ w (h t') ∧ ∀ i, (h t').lt i ≠ code g μ .off by
    obtain ⟨t', h1, h2, h3⟩ := H
    refine ⟨t', lt_of_le_of_ne h1 ?_, fun i => ⟨(h2 i).1, (h2 i).2.resolve_left fun e => h3 i e.1⟩⟩
    rintro rfl
    exact h3 ⟨0, h0⟩ (by rw [ht]; rfl)
  by_contra H
  have H' : ∀ s ≥ t, Going g μ w (h s) → ∃ j, (h s).lt j = code g μ .off := by
    intro s hs hgs
    by_contra hn
    exact H ⟨s, hs, hgs, fun i e => hn ⟨i, e⟩⟩
  have hI : ∀ s ≥ t, Going g μ w (h s) := by
    intro s hs
    induction s, hs using Nat.le_induction with
    | base => exact hg
    | succ s hs ih => exact (ih.step p (hR s) (H' s hs ih)).1
  have keep : ∀ i s, t ≤ s → (h s).lt i ≠ code g μ .off → ∀ s' ≥ s,
      (h s').lt i ≠ code g μ .off := by
    intro i s hs hi s' hs'
    induction s', hs' using Nat.le_induction with
    | base => exact hi
    | succ s' hs' ih =>
      have hts := hs.trans hs'
      exact ((hI s' hts).step p (hR s') (H' s' hts (hI s' hts))).2 i ih
  have done : ∀ i, ∃ s ≥ t, (h s).lt i ≠ code g μ .off := by
    intro i
    obtain ⟨s, hs, ⟨y, hy⟩, -⟩ := hF i t
    refine ⟨s, hs, fun e => ?_⟩
    rcases (hI s hs i).2 with ⟨-, e' | ⟨cf, e'⟩⟩ | ⟨e', -⟩
    · rw [hy] at e'; cases e'
    · rw [hy] at e'; cases e'
    · exact job_code_ne i (e'.symm.trans e)
  choose f hf1 hf2 using done
  have hM : t ≤ Finset.univ.sup f := (hf1 ⟨0, h0⟩).le.trans (Finset.le_sup (Finset.mem_univ _))
  obtain ⟨j, hj⟩ := H' _ hM (hI _ hM)
  exact keep j _ (hf1 j) (hf2 j) _ (Finset.le_sup (Finset.mem_univ j)) hj

/-- **P0, the set-up** (in place of Lemma 3): in every fair run from the start with all robots `off`,
a later state is `Painted`. -/
theorem setUps : SetUps := by
  intro hR g μ w p hq u _ ha
  obtain ⟨T, hT, hs⟩ := exists_team hR g μ w hq ha
  refine ⟨T, fun h hr hF t ht => ?_⟩
  have h0 : 0 < w.1 := by
    by_contra h
    have : (startSet w).card ≤ w.1 :=
      (Finset.card_image_le (s := Finset.univ) (f := w.2.2.start)).trans (by simp)
    have := symQ_le_card (startSet w)
    omega
  obtain ⟨t', h1, h2⟩ := painted_later p h0 hr hF (t := t) ht
  refine ⟨t', h1, fun i => ?_⟩
  obtain ⟨e1, e2, e3⟩ := h2 i
  rw [← hT] at e2
  exact ⟨e3, fun e => ⟨by rw [e2, e], by rw [e1]; exact (hs i).2 e⟩,
    fun e => ⟨by rw [e2, e], by rw [e1]; exact (hs i).1⟩,
    fun j e => ⟨by rw [e2, e], by rw [e1]; exact (hs i).1⟩⟩

end

end MobilityMatters.Survey.PatternSequences.Lights.SymmetricDesign
