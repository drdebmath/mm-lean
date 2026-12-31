module

public import MobilityMatters.Survey.Separation.Async.ThreeKeep

@[expose] public section

/-!
# Shared proof of `step_units` for the third and fourth revisions

Hub task 7031.  `Async/ThreeStart.lean` and `Async/FourStart.lean` proved the same lemma
`step_units`: the grid rules of a run in folded units, for a frame that is no level row and
no complete break.  The statements agree word for word, but the two files do not share the
proof directly: the fourth revision redefines `Step`, `GridStep` and `OnFrame` (with the
same text, but different constants, and `leaderStep_cell` behind `gridStep_cell`), and
`FourStart` carries its own `rule_cases`.  This file therefore proves the lemma once, for
abstract predicates `S` (the step) and `G` (the grid step), from two hypotheses:

* `rc`: the case analysis of `S` — from `rule_cases` of the revision, with `OnFrame`
  unfolded to the existential it is;
* `gc`: `gridStep_cell` of the revision.

`Facts`, `Broken`, `Framed`, `view`, `facts`, `shape`, `palette`, `lower`, `Sight`,
`mem_palette`, `frame_same` and `scene_of_world` are the same declarations in both files
(the fourth revision inherits them from the third), so they are used directly.

| source | Lean name | status |
|---|---|---|
| p. 187, the grid rules of a run in folded units (ours) | `step_units_of` | PROVED, from `rc` and `gc` |
-/

namespace MobilityMatters.Survey.Separation.Async.Revised.Three

open MobilityMatters.Common
open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Assemble.Plane.Separation
open MobilityMatters.Assemble.Plane.SeparationAsync
open MobilityMatters.Assemble.PlaneEvents
open MobilityMatters.Survey.Separation.AsyncModel

noncomputable section

open scoped Classical

/-- **The grid rules in folded units, heights from `0`.**  In a frame that is no level row
before rule C has ended and no complete break, the destination of robot `i` is the grid
step for the view of the others — for any step `S` and grid step `G` whose case analysis
is `rc` and whose cell property is `gc`. -/
theorem step_units_of {w : SepWorld}
    (S : ℝ → P → Seen w.1.m → P → Prop)
    (G : ℝ → ℕ → Finset (Fin w.1.m) → GridView w.1.m → ℝ → ℝ × ℝ → Prop)
    (rc : ∀ {p : Fin w.1.n → P} {col : Fin w.1.n → Fin w.1.m} {i : Fin w.1.n} {O : Seen w.1.m}
      (hv : Two.ViewOf p col i O) (h2 : ∃ i j, col i ≠ col j)
      (hx : Function.Injective fun i => p i 0) {σ : ℝ} {D : P} (h : S σ (p i) O D),
      (Two.Uneven w.1.n p ∧ Line (p i) O D) ∨
        (∃ α' c', InFrame (O.card + 1) α' c' (pos (p i) O) ∧ ∃ z,
          (G σ (O.card + 1) (pal O) (view (O.card + 1) α' c' (p i 1) O)
            (spot (O.card + 1) α' c' (p i 1) (p i)).1 z ∧
          unit α' c' (p i 1) D = (unfold (O.card + 1) z.1, z.2))) ∨
        ((¬ ∃ α c, InFrame w.1.n α c (Finset.univ.image p)) ∧ Rise (p i) O D))
    (gc : ∀ {σ : ℝ} {n : ℕ} {K : Finset (Fin w.1.m)} {Q : GridView w.1.m} {u : ℝ}
      (hσ : σ = 1 ∨ σ = -1) (h : Facts n K Q u) {i : ℕ} (hi : FCol n i u) {t : ℝ × ℝ}
      (ht : G σ n K Q u t), FCol n i t.1)
    (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j) {α c : ℝ} {p g : Fin w.1.n → P}
    (hFr : Framed α c p g) {e : Fin w.1.n ≃ Fin w.1.n}
    (he : ∀ i, FCol w.1.n (e i) (fold w.1.n ((p i 0 - c) / α)))
    {i : Fin w.1.n} {σ : ℝ} {D : P} {O : Seen w.1.m} (hv : Two.ViewOf p w.1.col i O)
    (hσ : σ = 1 ∨ σ = -1) (hun : ¬ Two.Uneven w.1.n p) (hB : ¬ Broken w.1.n α c (Finset.univ.image p))
    (hD : S σ (p i) O D) : ∃ Q s, Sight (lower (shape w.1.n α c p i).2 (shape w.1.n α c p)) w.1.col i Q ∧
      G σ w.1.n (palette w.1.col) Q (shape w.1.n α c p i).1 s ∧
      spot w.1.n α c (p i 1) D = s ∧ FCol w.1.n (e i) (fold w.1.n ((D 0 - c) / α)) := by
  have hF := hFr.isFrame
  have hin : InFrame w.1.n α c (Finset.univ.image p) := ⟨hF, hB⟩
  have hx := hFr.inj hn
  have hinj : Function.Injective p := fun a b e => hx (congrArg (fun q : P => q 0) e)
  have hO : O = othersOf (fun j => (p j, w.1.col j)) i := by
    ext q
    rw [hv.mem, (Two.viewOf hinj w.2.2.2 i).mem]
  have hsc : Scene (p i) (w.1.col i) O := by rw [hO]; exact scene_of_world w.2 hinj i
  obtain ⟨α', c', hin', s, hs, hu⟩ : ∃ α' c', InFrame (O.card + 1) α' c' (pos (p i) O) ∧ ∃ z,
      (G σ (O.card + 1) (pal O) (view (O.card + 1) α' c' (p i 1) O)
        (spot (O.card + 1) α' c' (p i 1) (p i)).1 z ∧
      unit α' c' (p i 1) D = (unfold (O.card + 1) z.1, z.2)) := by
    rcases rc hv h2 hx hD with ⟨hu, -⟩ | ⟨α', c', hin', z, hs, hu⟩ | ⟨hno, -⟩
    · exact absurd hu hun
    · exact ⟨α', c', hin', z, hs, hu⟩
    · exact absurd ⟨α, c, hin⟩ hno
  rw [hv.card, hv.pos_eq] at hin'
  obtain ⟨rfl, rfl⟩ := frame_same hn hF hin'.1
  rw [hv.card] at hs hu
  have hK : pal O = palette w.1.col := by
    ext k
    constructor
    · intro hk
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hk
      obtain ⟨j, -, rfl⟩ := (hv.mem q).1 hq
      exact mem_palette _ j
    · intro hk
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hk
      by_cases hj : j = i
      · obtain ⟨j', hj', hc⟩ := w.2.2.2 j
        exact Finset.mem_image.2 ⟨_, (hv.mem _).2 ⟨j', hj ▸ hj', rfl⟩, hc⟩
      · exact Finset.mem_image.2 ⟨_, (hv.mem _).2 ⟨j, hj, rfl⟩, rfl⟩
  rw [hK] at hs
  have low : ∀ j, lower (shape w.1.n α' c' p i).2 (shape w.1.n α' c' p) j = spot w.1.n α' c' (p i 1) (p j) := by
    intro j
    unfold lower shape spot
    refine Prod.ext rfl ?_
    simp only; ring
  have hcell : FCol w.1.n (e i) s.1 := by
    have hfa := facts hsc (by rw [hv.card]; exact hn) (α := α') (c := c')
      (by rw [hv.card, hv.pos_eq]; exact hF)
    rw [hv.card, hK] at hfa
    exact gc hσ hfa (he i) hs
  have eD : spot w.1.n α' c' (p i 1) D = s := by
    have h0 : (D 0 - c') / α' = unfold w.1.n s.1 := congrArg Prod.fst hu
    have h1 : (D 1 - p i 1) / α' = s.2 := congrArg Prod.snd hu
    unfold spot
    rw [h0, h1, fold_unfold hn (e i).isLt hcell]
  refine ⟨view w.1.n α' c' (p i 1) O, s, fun q => ?_, hs, eD, ?_⟩
  · unfold view
    rw [Finset.mem_image]
    constructor
    · rintro ⟨q', hq', rfl⟩
      obtain ⟨j, hj, rfl⟩ := (hv.mem q').1 hq'
      exact ⟨j, hj, Prod.ext (low j).symm rfl⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨_, (hv.mem _).2 ⟨j, hj, rfl⟩, Prod.ext (low j).symm rfl⟩
  · have : fold w.1.n ((D 0 - c') / α') = s.1 := congrArg Prod.fst eD
    rw [this]; exact hcell

end

end MobilityMatters.Survey.Separation.Async.Revised.Three
