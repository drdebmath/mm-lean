module

public import MobilityMatters.Survey.BlackHoleSearchAmoebots.TwoColourRowSide

@[expose] public section
/-!
# Two colours and the exact goal: walkers with the walking row survive one whole area, and one side

Hub task #7491 (continues #7487). Model: `ParticleModel.lean`, unchanged, with its declared restrictions (three particles,
no Δ start, "exact" means that every survivor names the black hole), rotations fixed for the run. Source:
[DiLuna2026Proximity], arXiv 2611.12170v1, Theorem 4 (p. 6); the area and its sides: §II (p. 3); pages are PDF pages. Terms of
`TwoColourWalkingRow.lean` (`WalkingRow`, a list of single decisions) and `TwoColourRowSide.lean`. "Walker": `Walks P`.

| Source | Lean name | Status |
|---|---|---|
| Theorem 4 (p. 6): 3 particles, 2 colours, exact goal | `thm4` (`Lower.lean`) | STATED ONLY; neither proved nor refuted here |
| Theorem 4 for walkers | `twoColourExact_left_walk` (`TwoColourExact.lean`) | STATED ONLY; neither proved nor refuted here |
| not in the source: one walker with two colours has the walking row along `τ + 1`, `τ + 3`, `τ + 5` in all frames and solves EVERY admitted world of the triangle with six nodes (three on each side) | `twoColourSideTurn_triangle` | PROVED: all starts, holes, frames and admissible schedules; no hypothesis |
| so Theorem 4 for walkers is false if only the worlds of that triangle are allowed | `twoColourSideTurn_not_on_triangle` | PROVED. This is NOT the negation of Theorem 4 |
| not in the source: the same on the hexagon with 19 nodes, with the walking row along some direction in all frames | `twoColourSideTurn_hexagon` | STATED ONLY; found by search and confirmed by a second program, not proved |
| tool: if one particle at a time is not at rest, in every frame, and the end is right, then the start is solved for every fair schedule | `TwoColourSideTurn.solves_of_settles` | PROVED (CONDITIONAL: `Settles`). Every number of colours, every area |
| the turn of the walking row at one side | - | constructed and checked by program (below); NOT FORMALISED |
| the walking row excluded, or a rule for all areas | - | NOT PROVED and not refuted |

**No survey row is proved here**: `obligation_lb_DiLuna2026Proximity_exact_1` needs `thm4`. No target of `Leaves` is excluded.

## The proof

*The rule* (`triRule`). With the boundary in range: a table of five views up to rotation, and stay on every other view. Without it:
`rowSideRule` of #7487. The output is a table of nine views. In the triangle every node has the boundary in range, so **no
row walks there** and the two parts do not meet; the theorem says that they are compatible, not that a row turns.

*One particle at a time* (`Settles`). In every configuration of a chain at most one particle is not at rest. Another particle
may hold an old decision; it changes nothing (`Null`). Fairness gives two moves of the particle whose turn it is, and after the
second its present decision has been executed (`settles_run`).

*The check.* The decision does not depend on the frame if the view is in the table from one direction only (`turnOf_eq`), and the
names of the particles do not matter (`Settles.perm`). So nine starts and three holes each remain; the kernel follows
these chains (`chains_ok`).

## The construction by search (not a proof)

ownscratch/lane7/7491, about 30 CPU-minutes. New idea: search only rules that commute with rotations of the view, where a view
with a rotational symmetry leaves the choice among its images to the adversary (`eq.cpp`). The program explores all interleavings
of looks and moves in each world and looks for fair cycles, wrong or double names and the death of all. `chk.py` is a second
program, written separately, with explicit frames (drawn at random) and pending decisions.
- **Whole areas.** Rules exist for the triangles with 6, 10 and 15 nodes, one rule for those with 6 and 10 together, and
  **for the hexagon with 19 nodes** (`walk_hex.txt`: a walker with a `PushRow` in all frames). Only the centre of the hexagon does
  not see the boundary. So only few decisions of the row are used there; those on views that never occur are set freely.
- **One side** (`walk_side.txt`, 73 views in use): the half-plane `x ≤ 0`, the row along any of the three lines with its middle
  particle 2 to 5 nodes from the side, every hole up to 7 nodes from the side and 5 along it. This rule is a walker with a
  `PushRow` in all frames. In every run the hole is entered and the survivors name it, or all three leave this window. In
  the runs followed by hand the row turns at the side and walks on parallel to it.
- So neither one side nor a hole next to it gives a contradiction, with these rows. Not covered: rows that start with the middle
  particle 0 or 1 nodes from the side, bent starts at the side, and what happens after the row has left the window.
- Undecided after 40 to 60 s: the trapezoid with 12 nodes and the rhombi with 16 and 25 alone (for the rhombus with 9 a rule
  exists that uses the frame in symmetric views); the triangles with 6, 10, 15 and 21 nodes together, those with 10 and 15 together, and the
  rhombus with 9 nodes together with the triangle with 6. No case was refuted.

## What is left

A proof of Theorem 4 has to use several areas together, or areas larger than 19 nodes. A refutation needs one rule for all of
them: the side rule brings the row to a walk along the side, so the corner is the next event, and then the visit of every node.

Import closure: 63 files (budget 76): the closure of `TwoColourRowSide` and this file.
-/

namespace MobilityMatters.Survey.BlackHoleSearchAmoebots

open MobilityMatters MobilityMatters.Matter MobilityMatters.Formalization
open MobilityMatters.Assemble.Matter TwoColourExact TwoColourWalkers TwoColourPush TwoColourTurnHome TwoColourTurnPush
open TwoColourWalkingRow TwoColourRowSide

namespace TwoColourSideTurn

/-! ## One particle at a time: every fair run settles -/

section Settle
variable {P : Algo} {A : Area} {b : Node}

/-- Executing `a` changes nothing for a particle that cannot enter its target now. -/
def Null {c : ℕ} (C : Config c) (i : Fin 3) (a : Decided c) : Prop :=
  a.2 = .stay ∧ a.1.getD (C.colour i) = C.colour i

instance {c : ℕ} (C : Config c) (i : Fin 3) (a : Decided c) : Decidable (Null C i a) := by unfold Null; infer_instance

/-- The particle `i` is at rest in `C`, in every frame: it is off the hole, it is contracted or its target is occupied, and
its decision changes nothing. -/
def Rest (P : Algo) (A : Area) (b : Node) (C : Config (P.extra + 1)) (i : Fin 3) : Prop :=
  (C.shape i).head ≠ b ∧ mvS C i .stay = C.shape i ∧ ∀ f : ZMod 6, Null C i (decision P A C i ⟨f, false⟩)

instance (P : Algo) (A : Area) (b : Node) (C : Config (P.extra + 1)) (i : Fin 3) : Decidable (Rest P A b C i) := by
  unfold Rest; infer_instance

/-- Living particles stand on different nodes. -/
def Apart {c : ℕ} (C : Config c) : Prop :=
  ∀ i j, C.alive i = true → C.alive j = true → (C.shape i).head = (C.shape j).head → i = j

instance {c : ℕ} (C : Config c) : Decidable (Apart C) := by unfold Apart; infer_instance

/-- **Settles**: from `C` on, one living particle at a time is not at rest, its decision is the same in all frames, and after
finitely many of these turns everybody is at rest and every survivor names exactly the hole `b`, in every frame. -/
inductive Settles (P : Algo) (A : Area) (b : Node) : Config (P.extra + 1) → Prop
  | done {C : Config (P.extra + 1)} (ap : Apart C) (h0 : ∃ i, C.alive i = true)
      (h : ∀ i, C.alive i = true → Rest P A b C i ∧ ∀ f : ZMod 6, candidates P A C i ⟨f, false⟩ = {b}) : Settles P A b C
  | step {C : Config (P.extra + 1)} (ap : Apart C) (m : Fin 3) (hm : C.alive m = true) (hh : (C.shape m).head ≠ b)
      (hr : ∀ i, i ≠ m → C.alive i = true → Rest P A b C i)
      (hd : ∀ f : ZMod 6, decision P A C m ⟨f, false⟩ = decision P A C m ⟨0, false⟩)
      (next : Settles P A b (actS C b m (decision P A C m ⟨0, false⟩))) : Settles P A b C

theorem act_rest {C : Config (P.extra + 1)} {i : Fin 3} (hi : C.alive i = true) (hh : (C.shape i).head ≠ b)
    (hm : mvS C i .stay = C.shape i) {a : Decided (P.extra + 1)} (ha : Null C i a) : actS C b i a = C := by
  obtain ⟨h1, h2⟩ := ha
  have e : decide ((C.shape i).head ≠ b) = C.alive i := by rw [hi]; exact decide_eq_true hh
  unfold actS
  rw [h1, hm, h2, e, Function.update_eq_self, Function.update_eq_self, Function.update_eq_self]

/-- A stale decision to stay, executed by the particle whose turn it is: nothing happens, or its next step does. -/
theorem act_stale {C : Config (P.extra + 1)} {m : Fin 3} (hm : C.alive m = true) (hh : (C.shape m).head ≠ b)
    {a : Decided (P.extra + 1)} (ha : Null C m a) (f : LocalOrientation) :
    actS C b m a = C ∨ actS C b m a = actS C b m (decision P A C m f) := by
  cases ht : (C.shape m).tail with
  | none => exact Or.inl (act_rest hm hh (by unfold mvS; rw [ht]) ha)
  | some w =>
    refine Or.inr ?_
    have e : decision P A C m f = (none, .stay) := by
      unfold decision; rw [ite_eq_right (by rw [ht]; exact Option.some_ne_none _)]
    have em : mvS C m a.2 = mvS C m .stay := by unfold mvS; rw [ht]
    unfold actS
    rw [e, em, ha.2]
    rfl

/-- The state has the configuration `C`, and every pending decision is null or is what its particle decides in `C`. -/
def Fits (P : Algo) (A : Area) (o : Fin 3 → LocalOrientation) (C : Config (P.extra + 1)) (s : State (P.extra + 1)) : Prop :=
  s.cfg = C ∧ ∀ i, C.alive i = true → ∀ a, s.pending i = some a → Null C i a ∨ a = decision P A C i (o i)

/-- A pending decision of `m` is what it decides in `C`. -/
def Fresh1 (P : Algo) (A : Area) (o : Fin 3 → LocalOrientation) (C : Config (P.extra + 1)) (m : Fin 3)
    (s : State (P.extra + 1)) : Prop := ∀ a, s.pending m = some a → a = decision P A C m (o m)

variable {w : World} {o : Fin 3 → LocalOrientation} {C : Config (P.extra + 1)} {s : State (P.extra + 1)}

theorem fits_set (h : Fits P A o C s) (i : Fin 3) {x : Option (Decided (P.extra + 1))}
    (hx : ∀ a, x = some a → a = decision P A C i (o i)) : Fits P A o C ⟨s.cfg, Function.update s.pending i x⟩ := by
  refine ⟨h.1, fun j hj a ha => ?_⟩
  change Function.update s.pending i x j = some a at ha
  by_cases e : j = i
  · subst e; rw [Function.update_self] at ha; exact Or.inr (hx a ha)
  · rw [Function.update_of_ne e] at ha; exact h.2 j hj a ha

theorem fresh_set {m : Fin 3} (h : Fresh1 P A o C m s) (i : Fin 3) {x : Option (Decided (P.extra + 1))}
    {D : Config (P.extra + 1)} (hx : ∀ a, x = some a → a = decision P A C i (o i)) :
    Fresh1 P A o C m ⟨D, Function.update s.pending i x⟩ := by
  intro a ha
  change Function.update s.pending i x m = some a at ha
  by_cases e : m = i
  · subst e; rw [Function.update_self] at ha; exact hx a ha
  · rw [Function.update_of_ne e] at ha; exact h a ha

/-- An event other than a move of `m` keeps the state, if everybody but `m` is at rest. -/
theorem fits_keep (ho : CommonChirality o) (m : Fin 3) {Q : Prop}
    (hr : ∀ i, (i = m → Q) → C.alive i = true → Rest P w.area w.hole C i) (h : Fits P w.area o C s)
    (e : Silbot.Event (Fin 3)) (he : e = .move m → Q) :
    Fits P w.area o C (s.step P w o e) ∧ (Fresh1 P w.area o C m s → Fresh1 P w.area o C m (s.step P w o e)) := by
  have hc := h.1
  cases e with
  | idle => exact ⟨h, id⟩
  | look i =>
    by_cases hl : s.cfg.alive i = true ∧ s.pending i = none
    · rw [step_look P w o hl.1 hl.2, hc]
      have hx : ∀ a, some (decision P w.area C i (o i)) = some a → a = decision P w.area C i (o i) :=
        fun a ha => (Option.some.inj ha).symm
      exact ⟨hc ▸ fits_set h i hx, fun hf => fresh_set hf i hx⟩
    · rw [step_look_idle P w o hl]; exact ⟨h, id⟩
  | move i =>
    by_cases ha : s.cfg.alive i = true
    · cases hp : s.pending i with
      | none => rw [step_move_idle P w o (Or.inr hp)]; exact ⟨h, id⟩
      | some a =>
        rw [step_move P w o ha hp, actS_eq]
        have hi : C.alive i = true := hc ▸ ha
        obtain ⟨r1, r2, r3⟩ := hr i (fun e => he (by rw [e])) hi
        have hn : Null C i a := by
          rcases h.2 i hi a hp with h1 | h1
          · exact h1
          · rw [h1, oriented (ho i)]; exact r3 _
        have e1 : actS s.cfg w.hole i a = s.cfg := by rw [hc]; exact act_rest hi r1 r2 hn
        rw [e1]
        exact ⟨fits_set h i fun _ h => (nomatch h), fun hf => fresh_set hf i fun _ h => (nomatch h)⟩
    · rw [step_move_idle P w o (Or.inl (by simpa using ha))]; exact ⟨h, id⟩

/-- A move of `m`: nothing happened and its next decision will be fresh, or the next configuration is reached. -/
theorem fits_move (ho : CommonChirality o) {m : Fin 3} (hm : C.alive m = true) (hh : (C.shape m).head ≠ w.hole)
    (hr : ∀ i, i ≠ m → C.alive i = true → Rest P w.area w.hole C i)
    (hd : ∀ f : ZMod 6, decision P w.area C m ⟨f, false⟩ = decision P w.area C m ⟨0, false⟩) (h : Fits P w.area o C s) :
    (Fits P w.area o C (s.step P w o (.move m)) ∧ Fresh1 P w.area o C m (s.step P w o (.move m)) ∧
      (s.pending m = none ∨ ¬ Fresh1 P w.area o C m s)) ∨
    Fits P w.area o (actS C w.hole m (decision P w.area C m ⟨0, false⟩)) (s.step P w o (.move m)) := by
  have hc := h.1
  have hD : decision P w.area C m (o m) = decision P w.area C m ⟨0, false⟩ := by rw [oriented (ho m)]; exact hd _
  cases hp : s.pending m with
  | none =>
    rw [step_move_idle P w o (Or.inr hp)]
    exact Or.inl ⟨h, fun a ha => (nomatch hp.symm.trans ha), Or.inl rfl⟩
  | some a =>
    have ha : s.cfg.alive m = true := hc ▸ hm
    rw [step_move P w o ha hp, actS_eq]
    have go : ∀ D, actS C w.hole m (decision P w.area C m ⟨0, false⟩) = D →
        Fits P w.area o D ⟨D, Function.update s.pending m none⟩ := by
      rintro D rfl
      refine ⟨rfl, fun i hi x hx => ?_⟩
      change Function.update s.pending m none i = some x at hx
      by_cases e : i = m
      · subst e; rw [Function.update_self] at hx; exact nomatch hx
      · rw [Function.update_of_ne e] at hx
        have hi' : C.alive i = true := by simpa only [actS, Function.update_of_ne e] using hi
        have hn : Null C i x := by
          rcases h.2 i hi' x hx with h1 | h1
          · exact h1
          · rw [h1, oriented (ho i)]; exact (hr i e hi').2.2 _
        refine Or.inl ⟨hn.1, ?_⟩
        simpa only [actS, Function.update_of_ne e] using hn.2
    rw [hc]
    by_cases hf : a = decision P w.area C m (o m)
    · right
      rw [hf, hD]
      exact go _ rfl
    · have hn := (h.2 m hm a hp).resolve_right hf
      rcases act_stale (A := w.area) hm hh hn ⟨0, false⟩ with e | e
      · left
        rw [e]
        have := fits_set (x := none) h m fun _ h => nomatch h
        rw [hc] at this
        refine ⟨this, fun x hx => ?_, Or.inr fun hq => hf (hq a hp)⟩
        change Function.update s.pending m none m = some x at hx
        rw [Function.update_self] at hx; exact nomatch hx
      · right
        rw [e]
        exact go _ rfl

/-- What every other event keeps still holds when the awaited event comes. -/
theorem await {r : Silbot.Run (Fin 3)} {e : Silbot.Event (Fin 3)} {K : ℕ → Prop}
    (hK : ∀ t, K t → r.ev t ≠ e → K (t + 1)) : ∀ n t, K t → r.ev (t + n) = e → ∃ v ≥ t, r.ev v = e ∧ K v := by
  intro n
  induction n with
  | zero => exact fun t h he => ⟨t, le_rfl, he, h⟩
  | succ n ih =>
    intro t h he
    by_cases h' : r.ev t = e
    · exact ⟨t, le_rfl, h', h⟩
    · obtain ⟨v, hv, h2⟩ := ih (t + 1) (hK t h h') (by rw [← he]; congr 1; omega)
      exact ⟨v, by omega, h2⟩

theorem settles_run {r : Silbot.Run (Fin 3)} (hr : Admissible P w r) (h : Settles P w.area w.hole C) :
    ∀ t, Fits P w.area r.orient C (states P w r t) → ∃ u, SolvedFrom .exact P w r u := by
  obtain ⟨ho, hp, hf⟩ := hr
  induction h with
  | @done C _ h0 h =>
    intro t ht
    have all : ∀ n, Fits P w.area r.orient C (states P w r (t + n)) := by
      intro n
      induction n with
      | zero => exact ht
      | succ n ih => exact (fits_keep (Q := True) ho 0 (fun i _ hi => (h i hi).1) ih _ fun _ => trivial).1
    refine ⟨t, by rw [ht.1]; exact h0, fun u hu => ?_, fun i hi => ?_⟩
    · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hu
      rw [(all n).1, ht.1]
    · rw [ht.1] at hi ⊢
      change candidates P w.area C i (r.orient i) = {w.hole}
      rw [oriented (ho i)]
      exact (h i hi).2 _
  | @step C _ m hm hh hR hd _ ih =>
    intro t ht
    have keep := fun u (hu : Fits P w.area r.orient C (states P w r u)) (he : r.ev u ≠ .move m) =>
      fits_keep (Q := False) ho m (fun i hi => hR i fun e => hi e) hu (r.ev u) he
    have next : ∀ t, ∃ n, r.ev (t + n) = .move m := fun t => by
      obtain ⟨-, u, hu, he⟩ := hf m t
      obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hu
      exact ⟨n, he⟩
    obtain ⟨n, hn⟩ := next t
    obtain ⟨v, -, hv, hK⟩ := await (K := fun u => Fits P w.area r.orient C (states P w r u))
      (fun u hu he => (keep u hu he).1) n t ht hn
    have s1 := fits_move (w := w) ho hm hh hR hd hK
    rw [← hv] at s1
    rcases s1 with ⟨a1, a2, -⟩ | a1
    · obtain ⟨n', hn'⟩ := next (v + 1)
      obtain ⟨x, -, hx, hK1, hK2⟩ := await
        (K := fun u => Fits P w.area r.orient C (states P w r u) ∧ Fresh1 P w.area r.orient C m (states P w r u))
        (fun u hu he => ⟨(keep u hu.1 he).1, (keep u hu.1 he).2 hu.2⟩) n' (v + 1) ⟨a1, a2⟩ hn'
      have s2 := fits_move (w := w) ho hm hh hR hd hK1
      rw [← hx] at s2
      rcases s2 with ⟨-, -, h | h⟩ | a3
      · exact absurd h ((hp x m (by rw [hK1.1]; exact hm)).2 hx)
      · exact absurd hK2 h
      · exact ih (x + 1) a3
    · exact ih (v + 1) a1

/-! ### The names of the particles do not matter -/

/-- The configuration in which particle `i` is the particle `σ i` of `C`. -/
def permC {c : ℕ} (σ : Equiv.Perm (Fin 3)) (C : Config c) : Config c :=
  ⟨fun i => C.shape (σ i), fun i => C.colour (σ i), fun i => C.alive (σ i)⟩

theorem at_iff {c : ℕ} {C : Config c} (h : Apart C) (x : Node) (j : Fin 3) :
    C.at x = some j ↔ C.alive j = true ∧ (C.shape j).head = x := by
  have fwd : ∀ i, C.at x = some i → C.alive i = true ∧ (C.shape i).head = x := fun i hi => by
    have := List.find?_some hi
    rw [Bool.and_eq_true] at this
    exact ⟨this.1, of_decide_eq_true this.2⟩
  refine ⟨fwd j, fun ⟨h1, h2⟩ => ?_⟩
  have ex : (C.at x).isSome = true := by
    unfold Config.at
    rw [List.find?_isSome]
    exact ⟨j, (by decide : ∀ j : Fin 3, j ∈ ([0, 1, 2] : List (Fin 3))) j, by rw [h1, decide_eq_true h2]; rfl⟩
  obtain ⟨i, hi⟩ := Option.isSome_iff_exists.1 ex
  obtain ⟨h3, h4⟩ := fwd i hi
  rw [hi, h i j h3 h1 (h4.trans h2.symm)]

theorem Apart.perm {c : ℕ} {C : Config c} (h : Apart C) (σ : Equiv.Perm (Fin 3)) : Apart (permC σ C) :=
  fun _ _ hi hj e => σ.injective (h _ _ hi hj e)

theorem look_perm {c : ℕ} {C : Config c} (h : Apart C) (σ : Equiv.Perm (Fin 3)) (i : Fin 3) (f : LocalOrientation) :
    look A (permC σ C) i f = look A C (σ i) f := by
  have hc : ∀ u x, cell A (permC σ C) u f x = cell A C u f x := by
    intro u x
    unfold cell
    cases e : C.at x with
    | none =>
      have : (permC σ C).at x = none := by
        rw [Option.eq_none_iff_forall_ne_some]
        intro j hj
        have := (at_iff h x (σ j)).2 ((at_iff (h.perm σ) x j).1 hj)
        rw [e] at this; exact nomatch this
      rw [this]
    | some j =>
      have : (permC σ C).at x = some (σ.symm j) := by
        refine (at_iff (h.perm σ) x _).2 ?_
        simpa only [permC, Equiv.apply_symm_apply] using (at_iff h x j).1 e
      rw [this]
      simp only [permC, Equiv.apply_symm_apply]
  unfold look
  simp only [hc]
  rfl

theorem decision_perm {C : Config (P.extra + 1)} (h : Apart C) (σ : Equiv.Perm (Fin 3)) (i : Fin 3)
    (f : LocalOrientation) : decision P A (permC σ C) i f = decision P A C (σ i) f := by
  unfold decision
  rw [look_perm h]
  rfl

theorem mvS_perm {c : ℕ} (C : Config c) (σ : Equiv.Perm (Fin 3)) (i : Fin 3) (a : Silbot.Decision) :
    mvS (permC σ C) i a = mvS C (σ i) a := by
  have hF : ∀ x, Full (permC σ C) x ↔ Full C x := fun x =>
    ⟨fun ⟨j, h⟩ => ⟨σ j, h⟩, fun ⟨j, h⟩ => ⟨σ.symm j, by simpa only [permC, Equiv.apply_symm_apply] using h⟩⟩
  have hU : ∀ x y, Used (permC σ C) x y ↔ Used C x y := fun x y =>
    ⟨fun ⟨j, h⟩ => ⟨σ j, h⟩, fun ⟨j, h⟩ => ⟨σ.symm j, by simpa only [permC, Equiv.apply_symm_apply] using h⟩⟩
  unfold mvS
  simp only [hF, hU]
  rfl

theorem actS_perm {c : ℕ} (C : Config c) (σ : Equiv.Perm (Fin 3)) (i : Fin 3) (a : Decided c) :
    actS (permC σ C) b i a = permC σ (actS C b (σ i) a) := by
  have up : ∀ {α : Type} (g : Fin 3 → α) (x : α),
      Function.update (fun j => g (σ j)) i x = fun j => Function.update g (σ i) x (σ j) := by
    intro α g x
    funext j
    by_cases e : j = i
    · subst e; rw [Function.update_self, Function.update_self]
    · rw [Function.update_of_ne e, Function.update_of_ne fun h => e (σ.injective h)]
  unfold actS
  rw [mvS_perm]
  simp only [permC, up]

theorem Rest.perm {C : Config (P.extra + 1)} (h : Apart C) (σ : Equiv.Perm (Fin 3)) {i : Fin 3}
    (r : Rest P A b C (σ i)) : Rest P A b (permC σ C) i :=
  ⟨r.1, (mvS_perm C σ i _).trans r.2.1, fun f => by rw [decision_perm h]; exact r.2.2 f⟩

theorem Settles.perm {C : Config (P.extra + 1)} (h : Settles P A b C) (σ : Equiv.Perm (Fin 3)) :
    Settles P A b (permC σ C) := by
  induction h with
  | @done C ap h0 h =>
    obtain ⟨i, hi⟩ := h0
    refine .done (ap.perm σ) ⟨σ.symm i, by simpa only [permC, Equiv.apply_symm_apply] using hi⟩ fun j hj =>
      ⟨(h _ hj).1.perm ap σ, fun f => ?_⟩
    unfold candidates
    rw [look_perm ap]
    exact (h _ hj).2 f
  | @step C ap m hm hh hR hd _ ih =>
    have e : σ (σ.symm m) = m := Equiv.apply_symm_apply _ _
    refine .step (ap.perm σ) (σ.symm m) (by simpa only [permC, e] using hm) (by simpa only [permC, e] using hh)
      (fun i hi ha => (hR (σ i) (fun h => hi (by rw [← h, Equiv.symm_apply_apply])) ha).perm ap σ)
      (fun f => by rw [decision_perm ap, decision_perm ap, e]; exact hd f) ?_
    rw [decision_perm ap, actS_perm, e]
    exact ih

/-- **A start that settles is solved**, for every schedule and all frames. -/
theorem solves_of_settles {b : Node} {st : Fin 3 → Node}
    (h : Settles P A b ⟨fun i => ⟨st i, none⟩, fun _ => 0, fun _ => true⟩) : Solves .exact P ⟨A, b, st⟩ :=
  fun _ hr => settles_run (w := ⟨A, b, st⟩) hr h 0 ⟨rfl, fun _ _ _ h => nomatch h⟩

end Settle

/-! ## The rule -/

/-- What a particle reads at a node, as a number below 32; targets are given relative to the direction `r`. -/
def digit (r : ZMod 6) : Cell 2 → ℕ
  | .self => 0
  | .empty => 0
  | .boundary => 1
  | .contracted k => 2 + k.val
  | .expanded k none => 4 + k.val
  | .expanded k (some t) => 6 + 2 * (t - r).val + k.val

/-- The view read from the direction `r` on, as a number: 18 digits. -/
def codeAt (v : View 2) (r : ZMod 6) : ℕ :=
  dirs.foldl (fun n d => ((n * 32 + digit r (v.near (d + r))) * 32 + digit r (v.far (d + r) (d + r))) * 32 +
    digit r (v.far (d + r) (d + r + 1))) 0

/-- The first direction from which the view is in the table, and its entry. -/
def hit {α : Type} (l : List (ℕ × α)) (v : View 2) : Option (ZMod 6 × α) :=
  dirs.findSome? fun r => (l.lookup (codeAt v r)).map fun x => (r, x)

/-- Some node in range is outside the area. -/
def seesSide (v : View 2) : Bool :=
  dirs.any fun d => dirs.any fun e => decide (v.near d = .boundary) || decide (v.far d e = .boundary)

/-- The five views, up to rotation, in which a particle of the triangle acts: new colour (`none`: keep), target. -/
def acts : List (ℕ × Option (Fin 2) × Option (ZMod 6)) :=
  [(79828101701649868407209984, none, some 5), (38997607084342876604418, some 1, none),
   (1250284609940406840363040, none, some 0), (1246742835078254606452771, none, some 4),
   (77410250062420610057797634, some 1, none)]

/-- The nine views, up to rotation, of the survivors at rest, and the path to the hole. -/
def tells : List (ℕ × List (ZMod 6)) :=
  [(1249104018319689429057568, [0, 4]), (38997607084342876604416, [0, 5]), (1246742835078254606450723, [0, 4]),
   (38997607084342876602370, [0]), (1246742835078254707114016, [0, 2]), (77410250062420610057797632, [0, 0]),
   (78617995290414521787645986, [3, 5]), (1249104018319689429060640, [0, 5]), (38997607084342876604419, [0, 0])]

/-- **The rule.** With the boundary in range: the table `acts`, and stay on every other view. Else: `rowSideRule`, the rule
whose rows walk in three directions. -/
def triRule (v : View 2) : Option (Fin 2) × Silbot.Action :=
  if seesSide v then
    match hit acts v with
    | none => (none, .stay)
    | some (_, c, none) => (c, .stay)
    | some (r, c, some d) => (c, .expand (d + r))
  else rowSideRule v

/-- The output: the table `tells`. -/
def triOut (v : View 2) : Finset (List (ZMod 6)) :=
  match hit tells v with
  | none => ∅
  | some (r, l) => {l.map (· + r)}

/-- The rule as an algorithm with two colours. -/
abbrev triAlgo : Algo := ⟨1, triRule, triOut⟩

/-! ## The triangle with six nodes -/

/-- The triangle with three nodes on each side. -/
def tri : Area := ⟨0, 2, 0, 2, 0, 2⟩

theorem tri_proper : tri.Proper := by decide +kernel

/-- A node of the triangle as a number, and back. -/
def nodeOf (n : ℕ) : Node := (((n % 4 : ℕ) : ℤ), ((n / 4 : ℕ) : ℤ))
def numOf (v : Node) : ℕ := v.1.toNat + 4 * v.2.toNat

/-- A configuration as a number, and back. This lets the kernel evaluate a chain step by step. -/
def confOf (k : ℕ) : Config 2 where
  shape i := ⟨nodeOf (k / 2048 ^ i.val % 2048 / 128),
    if k / 2048 ^ i.val % 2048 / 4 % 32 = 0 then none else some (nodeOf (k / 2048 ^ i.val % 2048 / 4 % 32 - 1))⟩
  colour i := ⟨k / 2048 ^ i.val % 2048 / 2 % 2, Nat.mod_lt _ (by decide)⟩
  alive i := Nat.beq (k / 2048 ^ i.val % 2048 % 2) 1

def partNum (C : Config 2) (i : Fin 3) : ℕ :=
  (if C.alive i then 1 else 0) + 2 * (C.colour i).val +
    4 * (match (C.shape i).tail with | none => 0 | some y => numOf y + 1) + 128 * numOf (C.shape i).head

def confNum (C : Config 2) : ℕ := partNum C 0 + 2048 * partNum C 1 + 2048 * 2048 * partNum C 2

/-! ## The decisions do not depend on the frame -/

theorem mem_dirs : ∀ d : ZMod 6, d ∈ dirs := by decide

theorem dirTo_frame (f : ZMod 6) (x y : Node) : dirTo ⟨f, false⟩ x y = (dirTo ⟨0, false⟩ x y).map (· - f) := by
  have inj : ∀ a b : ZMod 6, dirVec a = dirVec b → a = b := by decide
  have key : ∀ g t : ZMod 6, y = x + dirVec t → dirTo ⟨g, false⟩ x y = some (t - g) := by
    rintro g t rfl
    have ex : (dirTo ⟨g, false⟩ x (x + dirVec t)).isSome = true := by
      unfold dirTo
      rw [List.find?_isSome]
      exact ⟨t - g, mem_dirs _, by simp [LocalOrientation.toGlobal]⟩
    obtain ⟨e, he⟩ := Option.isSome_iff_exists.1 ex
    have h := List.find?_some he
    have h2 := inj _ _ (add_left_cancel (of_decide_eq_true h))
    rw [he, h2]
    simp [LocalOrientation.toGlobal]
  by_cases h : ∃ t, y = x + dirVec t
  · obtain ⟨t, ht⟩ := h
    rw [key f t ht, key 0 t ht]; simp
  · have no : ∀ g : ZMod 6, dirTo ⟨g, false⟩ x y = none := fun g =>
      List.find?_eq_none.2 fun d _ hd => h ⟨_, of_decide_eq_true hd⟩
    rw [no, no]; rfl

theorem digit_frame (A : Area) (s : Config 2) (u x : Node) (r f : ZMod 6) :
    digit r (cell A s u ⟨f, false⟩ x) = digit (r + f) (cell A s u ⟨0, false⟩ x) := by
  unfold cell
  by_cases h1 : ¬ A.Has x
  · simp only [h1, not_false_eq_true, ite_true]; rfl
  · by_cases h2 : x = u
    · subst h2; simp only [h1, ite_true, ite_false]; rfl
    · simp only [h1, h2, ite_false]
      cases s.at x with
      | none => rfl
      | some j =>
        cases ht : (s.shape j).tail with
        | none => simp only [ht]; rfl
        | some y =>
          simp only [ht]
          by_cases h3 : y = u ∨ InN2 u y
          · simp only [h3, ite_true]
            rw [dirTo_frame f x y]
            cases dirTo ⟨0, false⟩ x y with
            | none => rfl
            | some t =>
              simp only [Option.map_some, digit]
              rw [show t - f - r = t - (r + f) by ring]
          · simp only [h3, ite_false]; rfl

theorem codeAt_frame (A : Area) (s : Config 2) (i : Fin 3) (r f : ZMod 6) :
    codeAt (look A s i ⟨f, false⟩) r = codeAt (look A s i ⟨0, false⟩) (r + f) := by
  have e1 : ∀ d : ZMod 6, f + (d + r) = 0 + (d + (r + f)) := fun d => by ring
  have e2 : ∀ d : ZMod 6, f + (d + r + 1) = 0 + (d + (r + f) + 1) := fun d => by ring
  unfold codeAt
  refine congrFun (congrFun (congrArg List.foldl (funext fun n => funext fun d => ?_)) _) _
  simp only [look, LocalOrientation.toGlobal, Bool.false_eq_true, ite_false, digit_frame A s _ _ r f, e1, e2]

/-- All directions from which the view of `i`, read in the frame `0`, is in the table, with their entries. -/
def scan {α : Type} (l : List (ℕ × α)) (A : Area) (s : Config 2) (i : Fin 3) : List (ZMod 6 × α) :=
  dirs.filterMap fun g => (l.lookup (codeAt (look A s i ⟨0, false⟩) g)).map fun x => (g, x)

theorem hit_nil {α : Type} {l : List (ℕ × α)} {A : Area} {s : Config 2} {i : Fin 3} (h : scan l A s i = []) (f : ZMod 6) :
    hit l (look A s i ⟨f, false⟩) = none := by
  unfold hit
  rw [List.findSome?_eq_none_iff]
  intro r _
  have := (List.filterMap_eq_nil_iff.1 h) (r + f) (mem_dirs _)
  rw [Option.map_eq_none_iff] at this ⊢
  rw [codeAt_frame]; exact this

theorem hit_one {α : Type} {l : List (ℕ × α)} {A : Area} {s : Config 2} {i : Fin 3} {g : ZMod 6} {x : α}
    (h : scan l A s i = [(g, x)]) (f : ZMod 6) : hit l (look A s i ⟨f, false⟩) = some (g - f, x) := by
  have mem : ∀ g' x', l.lookup (codeAt (look A s i ⟨0, false⟩) g') = some x' ↔ (g', x') = (g, x) := by
    intro g' x'
    rw [← List.mem_singleton (b := (g, x)), ← h, scan, List.mem_filterMap]
    refine ⟨fun e => ⟨g', mem_dirs _, by rw [e]; rfl⟩, ?_⟩
    rintro ⟨a, -, ha⟩
    obtain ⟨y, hy, he⟩ := Option.map_eq_some_iff.1 ha
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    exact hy
  have some' : (hit l (look A s i ⟨f, false⟩)).isSome = true := by
    unfold hit
    rw [List.findSome?_isSome_iff]
    refine ⟨g - f, mem_dirs _, ?_⟩
    rw [codeAt_frame, sub_add_cancel, (mem g x).2 rfl]; rfl
  obtain ⟨⟨r, y⟩, hy⟩ := Option.isSome_iff_exists.1 some'
  obtain ⟨r', -, hr⟩ := List.exists_of_findSome?_eq_some hy
  obtain ⟨z, hz, he⟩ := Option.map_eq_some_iff.1 hr
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
  rw [codeAt_frame, mem] at hz
  obtain ⟨e1, e2⟩ := Prod.mk.inj hz
  rw [hy, ← e1, e2, add_sub_cancel_right]

/-- Every node of the triangle has a node outside in range. -/
theorem tri_sees (s : Config 2) (i : Fin 3) (h : tri.Has (s.shape i).head) (f : ZMod 6) :
    seesSide (look tri s i ⟨f, false⟩) = true := by
  have key : ∀ v ∈ tri.nodes, ∀ f : ZMod 6, ∃ d e : ZMod 6, ¬ tri.Has (v + dirVec (f + d) + dirVec (f + e)) := by
    decide +kernel
  obtain ⟨d, e, hd⟩ := key _ (Area.mem_nodes.2 h) f
  unfold seesSide
  rw [List.any_eq_true]
  refine ⟨d, mem_dirs _, ?_⟩
  rw [List.any_eq_true]
  refine ⟨e, mem_dirs _, ?_⟩
  rw [Bool.or_eq_true]
  right
  refine decide_eq_true ?_
  show cell tri s _ _ _ = .boundary
  unfold cell
  exact ite_eq_left hd

/-- The decision of `i` in the triangle, computed once for all frames. -/
def turnOf (s : Config 2) (i : Fin 3) : Option (Decided 2) :=
  if (s.shape i).tail = none then
    match scan acts tri s i with
    | [] => some (none, .stay)
    | [(_, c, none)] => some (c, .stay)
    | [(g, c, some d)] => some (c, if tri.Has ((s.shape i).head + dirVec (d + g))
        then .toward ((s.shape i).head + dirVec (d + g)) else .stay)
    | _ => none
  else some (none, .stay)

theorem turnOf_eq {s : Config 2} {i : Fin 3} {a : Decided 2} (h : turnOf s i = some a) (hA : tri.Has (s.shape i).head)
    (f : ZMod 6) : decision triAlgo tri s i ⟨f, false⟩ = a := by
  unfold turnOf at h
  unfold decision
  split_ifs at h with ht
  · rw [ite_eq_left ht]
    have hr : triAlgo.rule (look tri s i ⟨f, false⟩) = triRule (look tri s i ⟨f, false⟩) := rfl
    rw [hr]
    unfold triRule
    rw [ite_eq_left (tri_sees s i hA f)]
    split at h
    · rename_i e; rw [hit_nil e]; exact Option.some.inj h
    · rename_i e; rw [hit_one e]; exact Option.some.inj h
    · rename_i g c d e
      rw [hit_one e]
      refine Eq.trans ?_ (Option.some.inj h)
      have e3 : f + (d + (g - f)) = d + g := by ring
      simp only [resolve, LocalOrientation.toGlobal, Bool.false_eq_true, ite_false, e3]
    · exact nomatch h
  · rw [ite_eq_right ht]; exact Option.some.inj h

/-- The one node that `i` names, computed once for all frames. -/
def tellOf (s : Config 2) (i : Fin 3) : Option Node :=
  match scan tells tri s i with
  | [(g, l)] => some (walk ⟨0, false⟩ (s.shape i).head (l.map (· + g)))
  | _ => none

theorem walk_frame (g f : ZMod 6) (l : List (ZMod 6)) : ∀ u,
    walk ⟨f, false⟩ u (l.map (· + (g - f))) = walk ⟨0, false⟩ u (l.map (· + g)) := by
  induction l with
  | nil => exact fun _ => rfl
  | cons d l ih =>
    intro u
    have e : f + (d + (g - f)) = 0 + (d + g) := by ring
    have := ih (u + dirVec (0 + (d + g)))
    simp only [walk, List.map_cons, List.foldl_cons, LocalOrientation.toGlobal, Bool.false_eq_true, ite_false, e] at this ⊢
    exact this

theorem tellOf_eq {s : Config 2} {i : Fin 3} {b : Node} (h : tellOf s i = some b) (f : ZMod 6) :
    candidates triAlgo tri s i ⟨f, false⟩ = {b} := by
  unfold tellOf at h
  split at h
  · rename_i g l e
    have hr : triAlgo.out (look tri s i ⟨f, false⟩) = triOut (look tri s i ⟨f, false⟩) := rfl
    unfold candidates
    rw [hr]
    unfold triOut
    rw [hit_one e]
    simp only [Finset.image_singleton, walk_frame]
    exact congrArg _ (Option.some.inj h)
  · exact nomatch h

/-! ## The chains, checked by the kernel -/

/-- The particle is dead, or in the area and at rest. -/
def restB (b : Node) (s : Config 2) (i : Fin 3) : Bool :=
  !(s.alive i) || (decide (tri.Has (s.shape i).head ∧ (s.shape i).head ≠ b ∧ mvS s i .stay = s.shape i) &&
    match turnOf s i with
    | some a => decide (Null s i a)
    | none => false)

/-- The chain from the configuration `k - 1`, at most `n` turns, checked. -/
def settleB (b : Node) : ℕ → ℕ → Bool
  | 0, _ => false
  | _ + 1, 0 => false
  | n + 1, k + 1 => decide (Apart (confOf k)) &&
    match ([0, 1, 2] : List (Fin 3)).filter fun i => !restB b (confOf k) i with
    | [] => decide (∃ i, (confOf k).alive i = true) &&
        ([0, 1, 2] : List (Fin 3)).all fun i => !(confOf k).alive i || decide (tellOf (confOf k) i = some b)
    | [m] => decide ((confOf k).alive m = true ∧ tri.Has ((confOf k).shape m).head ∧ ((confOf k).shape m).head ≠ b) &&
        match turnOf (confOf k) m with
        | none => false
        | some a => settleB b n (confNum (actS (confOf k) b m a) + 1) &&
            decide (SameC (confOf (confNum (actS (confOf k) b m a))) (actS (confOf k) b m a))
    | _ => false

theorem restB_sound {b : Node} {s : Config 2} {i : Fin 3} (h : restB b s i = true) (hi : s.alive i = true) :
    Rest triAlgo tri b s i := by
  unfold restB at h
  rw [hi, Bool.not_true, Bool.false_or, Bool.and_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  obtain ⟨hA, hb, hm⟩ := of_decide_eq_true h1
  cases ht : turnOf s i with
  | none => rw [ht] at h2; exact nomatch h2
  | some a =>
    rw [ht] at h2
    refine ⟨hb, hm, fun f => ?_⟩
    rw [turnOf_eq ht hA f]
    exact of_decide_eq_true h2

theorem settleB_sound {b : Node} : ∀ {n k : ℕ}, settleB b n (k + 1) = true → Settles triAlgo tri b (confOf k) := by
  intro n
  induction n with
  | zero => exact fun h => nomatch h
  | succ n ih =>
    intro k h
    have three : ∀ i : Fin 3, i ∈ ([0, 1, 2] : List (Fin 3)) := by decide
    unfold settleB at h
    obtain ⟨ap, h⟩ := Bool.and_eq_true_iff.1 h
    have ap := of_decide_eq_true ap
    split at h
    · rename_i e
      rw [Bool.and_eq_true, List.all_eq_true] at h
      refine .done ap (of_decide_eq_true h.1) fun i hi => ⟨restB_sound ?_ hi, fun f => tellOf_eq ?_ f⟩
      · have := (List.filter_eq_nil_iff.1 e) i (three i)
        simpa using this
      · have := h.2 i (three i)
        rw [hi, Bool.not_true, Bool.false_or] at this
        exact of_decide_eq_true this
    · rename_i m e
      rw [Bool.and_eq_true] at h
      obtain ⟨h1, h2⟩ := h
      obtain ⟨hm, hA, hb⟩ := of_decide_eq_true h1
      cases ht : turnOf (confOf k) m with
      | none => rw [ht] at h2; exact nomatch h2
      | some a =>
        rw [ht] at h2
        obtain ⟨h3, h4⟩ := Bool.and_eq_true_iff.1 h2
        have hD := turnOf_eq ht hA
        refine .step ap m hm hb (fun i hi ha => restB_sound ?_ ha) (fun f => (hD f).trans (hD 0).symm) ?_
        · by_contra hr
          have : i ∈ ([0, 1, 2] : List (Fin 3)).filter fun i => !restB b (confOf k) i :=
            List.mem_filter.2 ⟨three i, by simpa using hr⟩
          rw [e, List.mem_singleton] at this
          exact hi this
        · rw [hD 0, ← (of_decide_eq_true h4 : SameC _ _).eq]
          exact ih h3
    · exact nomatch h

/-! ## All worlds of the triangle -/

/-- The nine starts up to the names of the particles, by the numbers of their nodes; the middle one is in the middle. -/
def starts : List (ℕ × ℕ × ℕ) :=
  [(0, 1, 2), (0, 1, 5), (2, 1, 4), (0, 4, 8), (0, 4, 5), (8, 4, 1), (2, 5, 8), (2, 5, 4), (8, 5, 1)]

def triNodes : List ℕ := [0, 1, 2, 4, 5, 8]

/-- The three start nodes. -/
def startOf (t : ℕ × ℕ × ℕ) : Fin 3 → Node := ![nodeOf t.1, nodeOf t.2.1, nodeOf t.2.2]

/-- The configuration with the particles contracted on `st`, all of the start colour. -/
def startC (st : Fin 3 → Node) : Config 2 := ⟨fun i => ⟨st i, none⟩, fun _ => 0, fun _ => true⟩

/-- **The check**: every chain of the triangle ends well. -/
theorem chains_ok : (starts.all fun t => triNodes.all fun b => (b == t.1 || b == t.2.1 || b == t.2.2) ||
    settleB (nodeOf b) 12 (confNum (startC (startOf t)) + 1)) = true := by decide +kernel

theorem starts_num : ∀ t ∈ starts, SameC (confOf (confNum (startC (startOf t)))) (startC (startOf t)) := by decide +kernel

/-- The six permutations of the particles. -/
def perms : List (Equiv.Perm (Fin 3)) := [1, Equiv.swap 0 1, Equiv.swap 0 2, Equiv.swap 1 2,
  Equiv.swap 0 1 * Equiv.swap 1 2, Equiv.swap 1 2 * Equiv.swap 0 1]

/-- Three different nodes of the triangle, each next to another one, not all adjacent: one of the nine starts. -/
theorem starts_all : ∀ a ∈ triNodes, ∀ b ∈ triNodes, ∀ c ∈ triNodes, (∀ i j, startOf (a, b, c) i = startOf (a, b, c) j → i = j) →
    (∀ m, ∃ n d, startOf (a, b, c) n = startOf (a, b, c) m + dirVec d) →
    (¬ ∀ i j, i ≠ j → ∃ d, startOf (a, b, c) j = startOf (a, b, c) i + dirVec d) →
    ∃ σ ∈ perms, ∃ t ∈ starts, ∀ i, startOf (a, b, c) i = startOf t (σ i) := by decide +kernel

theorem tri_node {v : Node} (h : tri.Has v) : ∃ n ∈ triNodes, v = nodeOf n := by
  have key : ∀ v ∈ tri.nodes, ∃ n ∈ triNodes, v = nodeOf n := by decide +kernel
  exact key v (Area.mem_nodes.2 h)

/-- **The rule solves every admitted world of the triangle**: all starts, all holes, all frames, all fair schedules. -/
theorem triAlgo_solves {w : World} (hw : w.Admitted) (ha : w.area = tri) : Solves .exact triAlgo w := by
  obtain ⟨A, h, st⟩ := w
  obtain rfl : A = tri := ha
  obtain ⟨n0, m0, e0⟩ := tri_node (hw.start_mem 0)
  obtain ⟨n1, m1, e1⟩ := tri_node (hw.start_mem 1)
  obtain ⟨n2, m2, e2⟩ := tri_node (hw.start_mem 2)
  obtain ⟨nb, mb, eb⟩ := tri_node hw.hole_mem
  have es : st = startOf (n0, n1, n2) := by
    funext i
    obtain rfl | rfl | rfl := TwoColourTurn.three i
    · exact e0
    · exact e1
    · exact e2
  change h = nodeOf nb at eb
  subst eb
  have hs : Function.Injective st := hw.distinct
  have hc : ConnectedShape (Set.range st) := hw.connected
  have nxt : ∀ m, ∃ n d, st n = st m + dirVec d := by
    intro m
    have : Nontrivial (Set.range st) :=
      ⟨⟨st 0, 0, rfl⟩, ⟨st 1, 1, rfl⟩, fun h => absurd (hs (Subtype.ext_iff.1 h)) (by decide)⟩
    obtain ⟨⟨_, n, rfl⟩, d, h⟩ := hc.preconnected.exists_adj_of_nontrivial ⟨st m, m, rfl⟩
    exact ⟨n, d, h⟩
  have hsafe : ∀ i, st i ≠ nodeOf nb := hw.start_safe
  have hdl : ¬ ∀ i j, i ≠ j → ∃ d, st j = st i + dirVec d := hw.not_delta
  rw [es] at hs nxt hdl
  obtain ⟨σ, -, t, ht, hσ⟩ := starts_all n0 m0 n1 m1 n2 m2 (fun _ _ h => hs h) nxt hdl
  have hst : ∀ i, st i = startOf t (σ i) := fun i => by rw [es]; exact hσ i
  have hB := List.all_eq_true.1 (List.all_eq_true.1 chains_ok t ht) nb mb
  have hno : ∀ j, startOf t j ≠ nodeOf nb := fun j hj => hsafe (σ.symm j) (by rw [hst, Equiv.apply_symm_apply, hj])
  have b0 : (nb == t.1) = false := beq_false_of_ne fun e => hno 0 (by rw [e]; rfl)
  have b1 : (nb == t.2.1) = false := beq_false_of_ne fun e => hno 1 (by rw [e]; rfl)
  have b2 : (nb == t.2.2) = false := beq_false_of_ne fun e => hno 2 (by rw [e]; rfl)
  rw [b0, b1, b2, Bool.or_false, Bool.or_false, Bool.false_or] at hB
  have hS := settleB_sound hB
  rw [(starts_num t ht).eq] at hS
  refine solves_of_settles ?_
  have hp := hS.perm σ
  have e : permC σ (startC (startOf t)) = startC st := by
    unfold permC startC
    simp only [hst]
  rw [e] at hp
  exact hp

/-! ## The rule has the walking rows of `rowSideThree` -/

/-- Without the boundary in range the rule is `rowSideRule`. -/
theorem triAlgo_clear {A : Area} {C : Config 2} {i : Fin 3} (h : Clear A (C.shape i).head) (o : LocalOrientation) :
    decision triAlgo A C i o = decision rowSideThree A C i o := by
  have nb : ∀ x, A.Has x → cell A C (C.shape i).head o x ≠ .boundary := by
    intro x hx
    unfold cell
    rw [ite_eq_right (not_not.2 hx)]
    split_ifs
    · exact fun h => nomatch h
    · split
      · exact fun h => nomatch h
      · split <;> exact fun h => nomatch h
  have hs : seesSide (look A C i o) = false := by
    unfold seesSide
    rw [List.any_eq_false]
    intro d _
    rw [Bool.not_eq_true, List.any_eq_false]
    intro e _
    rw [Bool.or_eq_true, not_or]
    exact ⟨fun h1 => nb _ (h.one _) (of_decide_eq_true h1), fun h1 => nb _ (h.two _ _) (of_decide_eq_true h1)⟩
  have hr : triAlgo.rule (look A C i o) = rowSideThree.rule (look A C i o) := by
    change triRule (look A C i o) = rowSideRule (look A C i o)
    unfold triRule
    rw [hs]; rfl
  unfold decision
  rw [hr]
  rfl

theorem triAlgo_row (β τ φ e : ZMod 6) (he : e = 1 ∨ e = 3 ∨ e = 5) :
    WalkingRow triAlgo (τ + e) β τ φ (1 : Fin 2) := by
  have r := rowSideThree_row β τ φ e he
  have cl : ∀ d : ZMod 6, Clear Fresh.field (-dirVec d) ∧ Clear Fresh.field 0 ∧ Clear Fresh.field (dirVec d) := by
    intro d
    have b : ∀ d : ZMod 6, Fresh.Box 1 (dirVec d) ∧ Fresh.Box 1 (-dirVec d) := by
      simp only [Fresh.Box]; decide
    obtain ⟨b1, b2⟩ := b d
    simp only [Fresh.Box] at b1 b2
    refine ⟨fun v hv => ?_, fun v hv => ?_, fun v hv => ?_⟩ <;> simp only [Fresh.Box] at hv <;>
      simp only [Fresh.field, Area.Has, Prod.fst_add, Prod.snd_add, Prod.fst_zero, Prod.snd_zero] <;> omega
  have cw : Clear (wide 0) (0 : Node) := home_clear 0 1
  obtain ⟨c0, c1, c2⟩ := cl (τ + e)
  have m : midSees triAlgo (τ + e) τ 0 = midSees rowSideThree (τ + e) τ 0 := triAlgo_clear (by exact c1) _
  have m2 : rowSees triAlgo (τ + e) τ (1 : Fin 2) = rowSees rowSideThree (τ + e) τ (1 : Fin 2) := triAlgo_clear (by exact cw) _
  have k : ∀ c : Fin 2, backSees triAlgo (τ + e) β 0 c = backSees rowSideThree (τ + e) β 0 c :=
    fun c => triAlgo_clear (by exact c0) _
  have f : ∀ t, frontSees triAlgo (τ + e) φ t (1 : Fin 2) 0 = frontSees rowSideThree (τ + e) φ t (1 : Fin 2) 0 :=
    fun t => triAlgo_clear (by exact c2) _
  have a : (rowSees rowSideThree (τ + e) τ (1 : Fin 2)).2 = .toward (dirVec (τ + e)) ∧
      (rowSees rowSideThree (τ + e) τ (1 : Fin 2)).1.getD 0 = (0 : Fin 2) := by
    rw [(rowSideThree_mid τ e he).2]; exact ⟨rfl, rfl⟩
  exact Or.inl { start := by rw [m]; exact r.start
                 takes := by rw [k]; exact r.takes
                 again := Or.inl (by rw [m2]; exact a)
                 front := by rw [f]; exact r.front
                 push := by rw [k]; exact r.push
                 ahead := by rw [f]; exact r.ahead }

/-- The hexagon with 19 nodes, three on each side: its centre does not see the boundary. -/
def hex : Area := ⟨-2, 2, -2, 2, -2, 2⟩

end TwoColourSideTurn

open TwoColourSideTurn

/-- **A walker with the walking row solves every world of a whole area.** There is an algorithm with two colours that walks when
it sees nobody, has the walking row along the three directions `τ + 1`, `τ + 3`, `τ + 5` in ALL frames, and solves the exact goal
on EVERY admitted world of the triangle with three nodes on each side: all starts, all holes, all frames, all fair schedules. No
node of that area is out of sight of the boundary, so no row walks there. -/
theorem twoColourSideTurn_triangle : ∃ P : Algo, P.colours = 2 ∧ Walks P ∧ (∃ u : Fin (P.extra + 1), u ≠ 0 ∧
    ∀ β τ φ : ZMod 6, WalkingRow P (τ + 1) β τ φ u ∧ WalkingRow P (τ + 3) β τ φ u ∧ WalkingRow P (τ + 5) β τ φ u) ∧
    ∀ w : World, w.Admitted → w.area = tri → Solves .exact P w :=
  ⟨triAlgo, rfl, ⟨0, rfl⟩, ⟨(1 : Fin 2), (by decide : (1 : Fin 2) ≠ 0), fun β τ φ => ⟨triAlgo_row β τ φ 1 (by decide),
    triAlgo_row β τ φ 3 (by decide), triAlgo_row β τ φ 5 (by decide)⟩⟩, fun _ hw ha => triAlgo_solves hw ha⟩

/-- **Theorem 4 for walkers is false on this one area**: its worlds alone do not refute every walker with two colours. This
does not refute Theorem 4, which asks for a failure on some area. -/
theorem twoColourSideTurn_not_on_triangle : ¬ ∀ P : Algo, P.colours = 2 → Walks P →
    ∃ w : World, w.Admitted ∧ w.area = tri ∧ ¬ Solves .exact P w := by
  intro h
  obtain ⟨P, h2, hW, -, hP⟩ := twoColourSideTurn_triangle
  obtain ⟨w, hw, ha, hn⟩ := h P h2 hW
  exact hn (hP w hw ha)

/-- The same on the hexagon with 19 nodes, with the walking row along some direction in all frames. STATED ONLY: a search found
such a rule and a second program confirmed it; see the module docstring. -/
def twoColourSideTurn_hexagon : Prop := ∃ P : Algo, P.colours = 2 ∧ Walks P ∧ (∃ u : Fin (P.extra + 1), u ≠ 0 ∧
    ∀ β τ φ : ZMod 6, ∃ d : ZMod 6, WalkingRow P d β τ φ u) ∧
    ∀ w : World, w.Admitted → w.area = hex → Solves .exact P w

end MobilityMatters.Survey.BlackHoleSearchAmoebots
