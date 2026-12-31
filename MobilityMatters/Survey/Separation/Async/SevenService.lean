module

public import MobilityMatters.Survey.Separation.Async.SixService
public import MobilityMatters.Survey.Separation.Async.RevisedSeven
public import MobilityMatters.Survey.Separation.Async.ThreeReachFrame

@[expose] public section

/-!
# Seventh revision for `separation/async`: from a clean state to the goal, and the way to the first frame

Hub task 7113.  Source: [Flocchini2025Separation], "Asynchronous Separation of Unconscious Colored Robots", Theorem 2
with its algorithm and proof, pp. 186-189.  **The program is our own seventh revision** (`Async/RevisedSeven.lean`), never
the printed one: nothing here says that the paper is right or wrong.  No survey row is booked.

| source | Lean | status |
|---|---|---|
| ours: in a state in order the sixth and the seventh revision have the same grid step | `look_six` | PROVED |
| ours, S8: every event keeps a clean state clean | `clean_keeps : CleanKeeps` | PROVED, no hypothesis |
| p. 188, S9: from a clean state the goal holds after `96` times `epochs` epochs | `cleanServes : CleanServes` | PROVED, no hypothesis |
| ours, P5-a: from distinct columns to a frame that stays | `p5_frame : P5_frame` | PROVED, no hypothesis |
| Theorem 2, p. 189, for the seventh revision | `theorem2_of_start` | PROVED (CONDITIONAL: `PhiDrops`, `FewReturns`, `Span`, `StartLength`, `RowOver`, `OverClean`); `PhiDrops` and `FewReturns` are false (tasks 7160, 7173), so it gives nothing |

The potentials of the service and of the final phase, and all lemmas in folded units, are those of `Async/SixService.lean`
(task 7104); only the lemmas about a run are proved again for the new program.
-/

namespace MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven

open MobilityMatters.Common
open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Assemble.Plane.Separation
open MobilityMatters.Assemble.Plane.SeparationAsync
open MobilityMatters.Assemble.PlaneEvents
open MobilityMatters.Survey.Separation.AsyncModel
open Six.Service

noncomputable section

open scoped Classical

/-- **In a state in order the sixth and the seventh revision have the same grid step**: the rules H and W do not act. -/
theorem look_six {n m : ℕ} {x y : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {Ξ σ : ℝ} {i : Fin n}
    {Q : GridView m} {t : ℝ × ℝ} (h : Team x col e) (hC : InOrder col x y Ξ)
    (hQ : Sight x col i Q) (h0 : (x i).2 = 0) :
    GridStep σ n (palette col) Q (x i).1 t ↔ Six.GridStep σ n (palette col) Q (x i).1 t := by
  have e1 : insert ((((x i).1, 0) : ℝ × ℝ), col i) Q = Finset.univ.image fun j => (x j, col j) := by
    ext q
    rw [hQ.all h0, Finset.mem_image]
    constructor
    · rintro ⟨j, rfl⟩; exact ⟨j, Finset.mem_univ _, rfl⟩
    · rintro ⟨j, -, rfl⟩; exact ⟨j, rfl⟩
  have wide : ∀ {b j}, Base n b → Wide (x j).1 b → Leads x b j := fun hb hw => ⟨hb, hw⟩
  refine gridStep_six h.n5 (mem_palette col i) ?_ ?_ ?_ ?_ (by rw [e1]; exact inOrder_sound h hC)
  · rw [e1]
    intro q hq hf
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hq
    exact ⟨e j, (e j).isLt, ((h.cell j).foll hf).1⟩
  · rw [e1]
    intro q hq
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hq
    exact mem_palette col j
  · rw [e1]
    intro b hb l hl l' hl' hw hw'
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hl
    obtain ⟨j', -, rfl⟩ := Finset.mem_image.1 hl'
    rw [h.lead_one (wide hb hw) (wide hb hw')]
  · rw [e1]
    obtain ⟨b, hb⟩ := exists_base n
    obtain ⟨l, hl⟩ := h.lead_ex hb
    exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ l), b, hb, hl.2⟩

/-- **The grid rules in folded units, heights from `0`**, for the seventh revision. -/
theorem step_units {w : SepWorld}
    (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j) {α c : ℝ} {p g : Fin w.1.n → P}
    (hFr : Framed α c p g) {e : Fin w.1.n ≃ Fin w.1.n}
    (he : ∀ i, FCol w.1.n (e i) (fold w.1.n ((p i 0 - c) / α)))
    {i : Fin w.1.n} {σ : ℝ} {D : P} {O : Seen w.1.m} (hv : Two.ViewOf p w.1.col i O)
    (hσ : σ = 1 ∨ σ = -1)
    (hD : Step σ (p i) O D) : ∃ Q s, Sight (lower (shape w.1.n α c p i).2 (shape w.1.n α c p)) w.1.col i Q ∧
      GridStep σ w.1.n (palette w.1.col) Q (shape w.1.n α c p i).1 s ∧
      spot w.1.n α c (p i 1) D = s ∧ FCol w.1.n (e i) (fold w.1.n ((D 0 - c) / α)) := by
  have hG : OnFrame σ (p i) O D := frame_rule hn hv h2 (hFr.inj hn) hFr.isFrame hD
  have hF := hFr.isFrame
  have hinj : Function.Injective p := fun a b e => hFr.inj hn (congrArg (fun q : P => q 0) e)
  have hO : O = othersOf (fun j => (p j, w.1.col j)) i := by
    ext q
    rw [hv.mem, (Two.viewOf hinj w.2.2.2 i).mem]
  have hsc : Scene (p i) (w.1.col i) O := by rw [hO]; exact scene_of_world w.2 hinj i
  obtain ⟨α', c', hin', s, hs, hu⟩ := hG
  rw [hv.card, hv.pos_eq] at hin'
  obtain ⟨rfl, rfl⟩ := frame_same hn hF hin'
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
    exact gridStep_cell hσ hfa (he i) hs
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

section events

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk}

/-- What a clean state means for the points in folded units: the robots of a grid in cells `e`, and the order for `Ξ`. -/
structure Now (r : SepERun (axesAt δ) program w.1 w.junk) (α c Ξ : ℝ) (t : ℕ) : Prop where
  framed : Framed α c (r.posAt t) (aimAt r t)
  near : ∀ b l, Leads (shape w.1.n α c (r.posAt t)) b l → Near (shape w.1.n α c (r.posAt t) l).1 b
  order : InOrder w.1.col (shape w.1.n α c (r.posAt t)) (shape w.1.n α c (aimAt r t)) Ξ

/-- **One event from a clean state, in folded units**, and the state after it. -/
theorem now_event (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (hn : 5 ≤ w.1.n)
    (h2 : ∃ i j, w.1.col i ≠ w.1.col j) {α c Ξ : ℝ} {t : ℕ} (hC : Now r α c Ξ t) :
    Now r α c Ξ (t + 1) ∧
    ((shape w.1.n α c (r.posAt (t + 1)) = shape w.1.n α c (r.posAt t) ∧
        shape w.1.n α c (aimAt r (t + 1)) = shape w.1.n α c (aimAt r t)) ∨
      (∃ i β, 0 ≤ β ∧ β ≤ 1 ∧ shape w.1.n α c (r.posAt (t + 1)) i =
          partWay (shape w.1.n α c (r.posAt t) i) (shape w.1.n α c (aimAt r t) i) β ∧
        (∀ j, j ≠ i → shape w.1.n α c (r.posAt (t + 1)) j = shape w.1.n α c (r.posAt t) j) ∧
        shape w.1.n α c (aimAt r (t + 1)) = shape w.1.n α c (aimAt r t)) ∨
      ∃ i, shape w.1.n α c (r.posAt (t + 1)) = shape w.1.n α c (r.posAt t) ∧
        UnitLook w.1.col (δ / α) (shape w.1.n α c (r.posAt t)) (shape w.1.n α c (aimAt r t))
          (shape w.1.n α c (aimAt r (t + 1))) i) ∧
    ∀ i, r.Looks t i → shape w.1.n α c (r.posAt (t + 1)) = shape w.1.n α c (r.posAt t) ∧
        UnitLook w.1.col (δ / α) (shape w.1.n α c (r.posAt t)) (shape w.1.n α c (aimAt r t))
          (shape w.1.n α c (aimAt r (t + 1))) i := by
  obtain ⟨hFr, hN, hC⟩ := hC
  have hx := hFr.inj hn
  obtain ⟨hα, e, he⟩ := id hFr
  have hT := team_of (col := w.1.col) hn h2 w.2.2.2 (fun i => (he i).1) hN
  have hFr' := framed_succ hr hn h2 hFr
  -- a *Look*
  have look : ∀ i, (∃ z, LookAt r t i z) → Now r α c Ξ (t + 1) ∧
      shape w.1.n α c (r.posAt (t + 1)) = shape w.1.n α c (r.posAt t) ∧
        UnitLook w.1.col (δ / α) (shape w.1.n α c (r.posAt t)) (shape w.1.n α c (aimAt r t))
          (shape w.1.n α c (aimAt r (t + 1))) i := by
    rintro i ⟨z, σ, D, β, O, hi, hp, hg, hv, hsc, hσ, b0, b1, hz, hd, hD⟩
    obtain ⟨Q, s, hQ, hs, eD, hcD⟩ := step_units hn h2 hFr (fun i => (he i).1) hv hσ hD
    obtain ⟨v, hvdef⟩ : ∃ v, v = (shape w.1.n α c (r.posAt t) i).2 := ⟨_, rfl⟩
    have low : ∀ (p : Fin w.1.n → P) j, lower v (shape w.1.n α c p) j = spot w.1.n α c (r.posAt t i 1) (p j) := by
      intro p j
      rw [hvdef]
      unfold lower shape spot
      refine Prod.ext rfl ?_
      simp only; ring
    have hTl : Team (lower v (shape w.1.n α c (r.posAt t))) w.1.col e := ⟨hn, hT.cell, h2, w.2.2.2⟩
    have hyz : lower v (shape w.1.n α c (aimAt r (t + 1))) i =
        partWay (lower v (shape w.1.n α c (r.posAt t)) i) s β := by
      rw [low, low, hg, Function.update_self, ← eD]
      exact shape_mix hn (e i).isLt (he i).1 hcD b0 b1 hz
    have hne : ∀ j, j ≠ i → shape w.1.n α c (aimAt r (t + 1)) j = shape w.1.n α c (aimAt r t) j := fun j hj => by
      unfold shape; rw [hg, Function.update_of_ne hj]
    have hv0 : (lower v (shape w.1.n α c (r.posAt t)) i).2 = 0 := by
      show (shape w.1.n α c (r.posAt t) i).2 - v = 0; rw [hvdef]; ring
    rw [← hvdef] at hQ
    have hs := (look_six hTl (inOrder_shift v hC) hQ hv0).1 hs
    have hlook := inOrder_look (y' := lower v (shape w.1.n α c (aimAt r (t + 1)))) (σ := σ) (t := s) (β := β) hTl
      (inOrder_shift v hC) hQ hv0 hs (by rw [low, low, hi]) b0 b1 hyz
      (fun j hj => by unfold lower; rw [hne j hj])
    have hnow : InOrder w.1.col (shape w.1.n α c (r.posAt t)) (shape w.1.n α c (aimAt r (t + 1))) Ξ := by
      have := inOrder_shift (-v) hlook
      rwa [lower_lower, lower_lower, sub_neg_eq_add, sub_add_cancel] at this
    have hsp : shape w.1.n α c (r.posAt (t + 1)) = shape w.1.n α c (r.posAt t) := by rw [hp]
    refine ⟨⟨hFr', by rw [hp]; exact hN, by rw [hsp]; exact hnow⟩, hsp, Q, σ, β, s, ?_, hσ, b0, b1, ?_, ?_, ?_, hne, ?_⟩
    · unfold shape; rw [hi]
    · rw [← hvdef]; exact hQ
    · exact (Six.Service.look_same hTl (inOrder_shift v hC) hQ hv0).1 hs
    · have h1 := congrArg Prod.fst hyz
      have h2 := congrArg Prod.snd hyz
      unfold lower partWay at h1 h2
      simp only at h1 h2
      unfold partWay
      refine Prod.ext h1 ?_
      simp only
      rw [← hvdef] at h2 ⊢
      linear_combination h2
    · refine hd.imp id fun hd => ?_
      have hz' : aimAt r (t + 1) i = z := by rw [hg, Function.update_self]
      have := (hFr'.2.choose_spec i).2
      have cz : FCol w.1.n (e i) (fold w.1.n ((z 0 - c) / α)) := by
        rw [hz 0]; exact plane_between hn hα (he i).1 hcD (on_way b0 b1)
      have := sqDist_spot (h := 0) hn (e i).isLt hδ.le (he i).1 cz hd
      unfold shape; rw [hz']; exact this
  have hev := run_event hr (fun a b e => hx (congrArg (fun q : P => q 0) e))
  refine ⟨?_, ?_, fun i hi => (look i (hev.2 i hi)).2⟩
  · rcases hev.1 with ⟨hp, hg⟩ | ⟨i, q, hq, hp, hg⟩ | ⟨i, hl⟩
    · exact ⟨hFr', by rw [hp]; exact hN, by rw [hp, hg]; exact hC⟩
    · obtain ⟨β, b0, b1, eq⟩ := Two.Pre.seg hq
      have hmix : shape w.1.n α c (r.posAt (t + 1)) i =
          partWay (shape w.1.n α c (r.posAt t) i) (shape w.1.n α c (aimAt r t) i) β := by
        unfold shape
        rw [hp, Function.update_self]
        exact shape_mix hn (e i).isLt (he i).1 (he i).2 b0 b1 eq
      have hne : ∀ j, j ≠ i → shape w.1.n α c (r.posAt (t + 1)) j = shape w.1.n α c (r.posAt t) j := fun j hj => by
        unfold shape; rw [hp, Function.update_of_ne hj]
      obtain ⟨hT', hC'⟩ := inOrder_move hT hC b0 b1 hmix hne
      exact ⟨hFr', fun b l hl => hT'.lead_near hl, by rw [hg]; exact hC'⟩
    · exact (look i hl).1
  · rcases hev.1 with ⟨hp, hg⟩ | ⟨i, q, hq, hp, hg⟩ | ⟨i, hl⟩
    · exact .inl ⟨by rw [hp], by rw [hg]⟩
    · obtain ⟨β, b0, b1, eq⟩ := Two.Pre.seg hq
      refine .inr (.inl ⟨i, β, b0, b1, ?_, fun j hj => ?_, by rw [hg]⟩)
      · unfold shape
        rw [hp, Function.update_self]
        exact shape_mix hn (e i).isLt (he i).1 (he i).2 b0 b1 eq
      · unfold shape; rw [hp, Function.update_of_ne hj]
    · exact .inr (.inr ⟨i, (look i hl).2⟩)

end events

/-- **Every event keeps a clean state clean**, for the seventh revision. -/
theorem clean_keeps : CleanKeeps := by
  intro δ hδ w r hr hn h2 α c t hC
  obtain ⟨hFr, hN, Ξ, hC⟩ := (Six.Service.clean_iff hn h2 w.2.2.2).1 hC
  obtain ⟨⟨a, b, d⟩, -⟩ := now_event hδ hr hn h2 ⟨hFr, hN, hC⟩
  exact (Six.Service.clean_iff hn h2 w.2.2.2).2 ⟨a, b, Ξ, d⟩

/-! ## From a potential to epochs -/

section runs

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk}

/-- If the phase `A` goes on until `G`, and a natural number `M` is smaller after every epoch of it, then `G` comes within
`M + 1` epochs. -/
theorem reach_by_drop {A G : ℕ → Prop} {M : ℕ → ℕ} (step : ∀ t, A t → ¬ G t → A (t + 1) ∨ G (t + 1))
    (drop : ∀ s u, r.Epoch s u → (∀ t, s ≤ t → t ≤ u → A t ∧ ¬ G t) → M u < M s) :
    ∀ k s T, A s → M s ≤ k → r.EpochsBetween (k + 1) s T → ∃ t, s ≤ t ∧ t ≤ T ∧ G t := by
  intro k
  induction k with
  | zero =>
    rintro s T hA hM ⟨u, he, hT⟩
    by_contra hno
    push Not at hno
    have hT : u ≤ T := hT
    have all : ∀ t, s ≤ t → t ≤ u → A t ∧ ¬ G t := by
      intro t ht
      induction t, ht using Nat.le_induction with
      | base => intro _; exact ⟨hA, hno s le_rfl (he.1.trans hT)⟩
      | succ t ht ih =>
        intro hu
        obtain ⟨a, b⟩ := ih (by omega)
        have g := hno (t + 1) (by omega) (by omega)
        exact ⟨(step t a b).resolve_right g, g⟩
    have := drop s u he all
    omega
  | succ k ih =>
    rintro s T hA hM ⟨u, he, hT⟩
    by_contra hno
    push Not at hno
    have huT := epochs_le hT
    have all : ∀ t, s ≤ t → t ≤ u → A t ∧ ¬ G t := by
      intro t ht
      induction t, ht using Nat.le_induction with
      | base => intro _; exact ⟨hA, hno s le_rfl (he.1.trans huT)⟩
      | succ t ht ih =>
        intro hu
        obtain ⟨a, b⟩ := ih (by omega)
        have g := hno (t + 1) (by omega) (by omega)
        exact ⟨(step t a b).resolve_right g, g⟩
    have h1 := drop s u he all
    obtain ⟨t, a, b, g⟩ := ih u T (all u he.1 le_rfl).1 (by omega) hT
    exact hno t (he.1.trans a) b g

/-- The places at time `t` in folded units. -/
def placesAt (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (t : ℕ) : Fin w.1.n → ℝ × ℝ :=
  shape w.1.n α c (r.posAt t)

/-- The targets at time `t` in folded units. -/
def aimsAt (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (t : ℕ) : Fin w.1.n → ℝ × ℝ :=
  shape w.1.n α c (aimAt r t)

/-- An event that gives no new target: nothing changes, or a pending move goes on and is not at its end. -/
def Quiet (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (t : ℕ) : Prop :=
  (placesAt r α c (t + 1) = placesAt r α c t ∧ aimsAt r α c (t + 1) = aimsAt r α c t) ∨
    (aimsAt r α c (t + 1) = aimsAt r α c t ∧ ∃ i, placesAt r α c t i ≠ aimsAt r α c t i ∧
      placesAt r α c (t + 1) i ≠ aimsAt r α c t i ∧ ∀ j, j ≠ i → placesAt r α c (t + 1) j = placesAt r α c t j)

/-- **In an epoch of quiet events nothing changes at all**, and every robot looks at this one state and stays. -/
theorem quiet_epoch {α c q : ℝ} {s u : ℕ} (he : r.Epoch s u) (ev : ∀ t, s ≤ t → t < u → Quiet r α c t)
    (look : ∀ t, s ≤ t → t < u → ∀ i, r.Looks t i →
      UnitLook w.1.col q (placesAt r α c t) (aimsAt r α c t) (aimsAt r α c (t + 1)) i) (i : Fin w.1.n) :
    UnitLook w.1.col q (placesAt r α c s) (aimsAt r α c s) (aimsAt r α c s) i := by
  have inv : ∀ t, s ≤ t → t ≤ u → aimsAt r α c t = aimsAt r α c s ∧
      ∀ j, (placesAt r α c s j = aimsAt r α c s j → placesAt r α c t j = placesAt r α c s j) ∧
        (placesAt r α c s j ≠ aimsAt r α c s j → placesAt r α c t j ≠ aimsAt r α c s j) := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact fun _ => ⟨rfl, fun j => ⟨fun _ => rfl, id⟩⟩
    | succ t ht ih =>
      intro hu
      obtain ⟨a, b⟩ := ih (by omega)
      rcases ev t ht (by omega) with ⟨e1, e2⟩ | ⟨e2, k, k1, k2, k3⟩
      · rw [e1, e2]; exact ⟨a, b⟩
      · refine ⟨e2.trans a, fun j => ?_⟩
        by_cases hj : j = k
        · subst hj
          rw [a] at k1 k2
          exact ⟨fun hx => absurd (((b j).1 hx).trans hx) k1, fun _ => k2⟩
        · rw [k3 j hj]; exact b j
  have still : ∀ j, placesAt r α c s j = aimsAt r α c s j := by
    intro j
    by_contra hx
    obtain ⟨a, b, h1, h2, h3, h4, -⟩ := he.2 j
    obtain ⟨i1, i2⟩ := inv a h1 (by omega)
    obtain ⟨-, -, -, -, hr, -⟩ := look a h1 (by omega) j h4
    rw [i1] at hr
    exact (i2 j).2 hx hr.symm
  obtain ⟨a, b, h1, h2, h3, h4, -⟩ := he.2 i
  obtain ⟨i1, i2⟩ := inv a h1 (by omega)
  have hl := look a h1 (by omega) i h4
  have e1 : placesAt r α c a = placesAt r α c s := funext fun j => (i2 j).1 (still j)
  rwa [e1, i1, (inv (a + 1) (by omega) (by omega)).1] at hl

/-- **One phase of the service ends**: a potential that every event keeps or lowers, and that a quiet event keeps, is used
up within its value plus one epochs, if a state in which every robot looks and stays is no state of the phase. -/
theorem phase_ends {α c q : ℝ} {A G : ℕ → Prop} {M : ℕ → ℕ}
    (ev : ∀ t, A t → ¬ G t → (A (t + 1) ∨ G (t + 1)) ∧
      (¬ G (t + 1) → (Quiet r α c t ∧ M (t + 1) = M t) ∨ M (t + 1) < M t) ∧
      ∀ i, r.Looks t i → UnitLook w.1.col q (placesAt r α c t) (aimsAt r α c t) (aimsAt r α c (t + 1)) i)
    (moves : ∀ t, A t → ¬ G t →
      ¬ ∀ i, UnitLook w.1.col q (placesAt r α c t) (aimsAt r α c t) (aimsAt r α c t) i)
    {s T k : ℕ} (hA : A s) (hk : M s ≤ k) (hT : r.EpochsBetween (k + 1) s T) : ∃ t, s ≤ t ∧ t ≤ T ∧ G t := by
  refine reach_by_drop (fun t a b => (ev t a b).1) (fun s u he all => ?_) k s T hA hk hT
  have step : ∀ t, s ≤ t → t < u → (Quiet r α c t ∧ M (t + 1) = M t) ∨ M (t + 1) < M t := fun t h1 h2 =>
    (ev t (all t h1 h2.le).1 (all t h1 h2.le).2).2.1 (all (t + 1) (by omega) h2).2
  have mono : ∀ a b, s ≤ a → a ≤ b → b ≤ u → M b ≤ M a := by
    intro a b ha hab
    induction b, hab using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ b hb ih =>
      intro hu
      have := ih (by omega)
      rcases step b (by omega) (by omega) with ⟨-, h⟩ | h <;> omega
  by_contra hlt
  have quiet : ∀ t, s ≤ t → t < u → Quiet r α c t := by
    intro t h1 h2
    refine ((step t h1 h2).resolve_right fun h => hlt ?_).1
    have a := mono s t le_rfl h1 h2.le
    have b := mono (t + 1) u (by omega) h2 le_rfl
    omega
  exact moves s (all s le_rfl he.1).1 (all s le_rfl he.1).2 (quiet_epoch he quiet fun t h1 h2 =>
    (ev t (all t h1 h2.le).1 (all t h1 h2.le).2).2.2)

theorem Now.team {α c Ξ : ℝ} {t : ℕ} (hC : Now r α c Ξ t) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j) :
    ∃ e, Team (placesAt r α c t) w.1.col e := by
  obtain ⟨-, e, he⟩ := id hC.framed
  exact ⟨e, team_of hn h2 w.2.2.2 (fun i => (he i).1) hC.near⟩

/-- The cells of the robots do not change. -/
theorem same_cells {α c Ξ : ℝ} {t : ℕ} (hC : Now r α c Ξ t) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    {i : Fin w.1.n} {β : ℝ} (b0 : 0 ≤ β) (b1 : β ≤ 1)
    (hi : placesAt r α c (t + 1) i = partWay (placesAt r α c t i) (aimsAt r α c t i) β)
    (hne : ∀ j, j ≠ i → placesAt r α c (t + 1) j = placesAt r α c t j) :
    ∃ e, Team (placesAt r α c t) w.1.col e ∧ Team (placesAt r α c (t + 1)) w.1.col e := by
  obtain ⟨e, hT⟩ := hC.team hn h2
  exact ⟨e, hT, hT.moved (hC.order.1.imp And.left id) b0 b1 hi hne⟩

/-- **The service ends**: from a service to the final phase. -/
theorem service_ends (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (hn : 5 ≤ w.1.n)
    (h2 : ∃ i j, w.1.col i ≠ w.1.col j) {α c Ξ : ℝ} {s T k : ℕ} (hC : Now r α c Ξ s)
    (hS : Serve w.1.col (placesAt r α c s) (aimsAt r α c s) Ξ)
    (hk : servePot (δ / α) w.1.col (placesAt r α c s) (aimsAt r α c s) Ξ ≤ k) (hT : r.EpochsBetween (k + 1) s T) :
    ∃ t, s ≤ t ∧ t ≤ T ∧ Now r α c Ξ t ∧ Finish w.1.col (placesAt r α c t) (aimsAt r α c t) Ξ := by
  have hq : 0 < δ / α := div_pos hδ hC.framed.1
  have todo : ∀ t, Serve w.1.col (placesAt r α c t) (aimsAt r α c t) Ξ →
      ¬ Finish w.1.col (placesAt r α c t) (aimsAt r α c t) Ξ → ∃ f, OffRow w.1.col (placesAt r α c t) Ξ f := by
    intro t hS hF
    by_contra hno
    exact hF (serve_finish hS hno)
  refine phase_ends (α := α) (c := c) (q := δ / α) (r := r)
    (A := fun t => Now r α c Ξ t ∧ Serve w.1.col (placesAt r α c t) (aimsAt r α c t) Ξ)
    (G := fun t => Now r α c Ξ t ∧ Finish w.1.col (placesAt r α c t) (aimsAt r α c t) Ξ)
    (M := fun t => servePot (δ / α) w.1.col (placesAt r α c t) (aimsAt r α c t) Ξ)
    (fun t ⟨hC, hS⟩ hG => ?_) (fun t ⟨hC, hS⟩ hG hall => ?_) ⟨hC, hS⟩ hk hT
  · have hF : ¬ Finish w.1.col (placesAt r α c t) (aimsAt r α c t) Ξ := fun hF => hG ⟨hC, hF⟩
    obtain ⟨hC', hev, hl⟩ := now_event hδ hr hn h2 hC
    have next : Serve w.1.col (placesAt r α c (t + 1)) (aimsAt r α c (t + 1)) Ξ ∨
        Finish w.1.col (placesAt r α c (t + 1)) (aimsAt r α c (t + 1)) Ξ := hC'.order.1.imp And.left id
    refine ⟨next.imp (fun a => ⟨hC', a⟩) fun a => ⟨hC', a⟩, fun hG' => ?_, fun i hi => (hl i hi).2⟩
    have hS' := next.resolve_right fun a => hG' ⟨hC', a⟩
    rcases hev with ⟨e1, e2⟩ | ⟨i, β, b0, b1, hi, hne, e2⟩ | ⟨i, e1, hu⟩
    · have e1 : placesAt r α c (t + 1) = placesAt r α c t := e1
      have e2 : aimsAt r α c (t + 1) = aimsAt r α c t := e2
      exact .inl ⟨.inl ⟨e1, e2⟩, by simp only [e1, e2]⟩
    · have e2 : aimsAt r α c (t + 1) = aimsAt r α c t := e2
      obtain ⟨e, hT, hT'⟩ := same_cells hC hn h2 b0 b1 hi hne
      rw [e2] at hS'
      simp only [e2]
      rcases serve_event_move hq hT hT' hS hS' b1 hi hne with a | ⟨⟨a1, a2⟩, a3⟩ | a
      · exact .inl ⟨.inl ⟨a, e2⟩, by rw [a]⟩
      · exact .inl ⟨.inr ⟨e2, i, a1, a2, hne⟩, a3⟩
      · exact .inr a
    · have e1 : placesAt r α c (t + 1) = placesAt r α c t := e1
      obtain ⟨e, hT⟩ := hC.team hn h2
      simp only [e1]
      rcases serve_event_look hq hT hS (todo t hS hF) hu with a | a
      · have a : aimsAt r α c (t + 1) = aimsAt r α c t := a
        exact .inl ⟨.inl ⟨e1, a⟩, by rw [a]⟩
      · exact .inr a
  · obtain ⟨e, hT⟩ := hC.team hn h2
    exact serve_moves hq hT hS (todo t hS fun hF => hG ⟨hC, hF⟩) hall

/-- One event of the final phase. -/
theorem finish_event (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (hn : 5 ≤ w.1.n)
    (h2 : ∃ i j, w.1.col i ≠ w.1.col j) {α c Ξ : ℝ} {t : ℕ} (hC : Now r α c Ξ t)
    (hF : Finish w.1.col (placesAt r α c t) (aimsAt r α c t) Ξ) :
    (Now r α c Ξ (t + 1) ∧ Finish w.1.col (placesAt r α c (t + 1)) (aimsAt r α c (t + 1)) Ξ) ∧
      ((Quiet r α c t ∧ finishPot (δ / α) w.1.col (placesAt r α c (t + 1)) (aimsAt r α c (t + 1)) Ξ =
        finishPot (δ / α) w.1.col (placesAt r α c t) (aimsAt r α c t) Ξ) ∨
        finishPot (δ / α) w.1.col (placesAt r α c (t + 1)) (aimsAt r α c (t + 1)) Ξ <
          finishPot (δ / α) w.1.col (placesAt r α c t) (aimsAt r α c t) Ξ) := by
  have hq : 0 < δ / α := div_pos hδ hC.framed.1
  obtain ⟨hC', hev, -⟩ := now_event hδ hr hn h2 hC
  obtain ⟨e, hT⟩ := hC.team hn h2
  rcases hev with ⟨e1, e2⟩ | ⟨i, β, b0, b1, hi, hne, e2⟩ | ⟨i, e1, hu⟩
  · have e1 : placesAt r α c (t + 1) = placesAt r α c t := e1
    have e2 : aimsAt r α c (t + 1) = aimsAt r α c t := e2
    rw [e1, e2]
    exact ⟨⟨hC', hF⟩, .inl ⟨.inl ⟨e1, e2⟩, rfl⟩⟩
  · have e2 : aimsAt r α c (t + 1) = aimsAt r α c t := e2
    have hT' := hT.moved (x' := placesAt r α c (t + 1)) (.inr hF) b0 b1 hi hne
    have hF' := finish_move (x' := placesAt r α c (t + 1)) hT hT' hF b0 b1 hi hne
    rw [e2]
    refine ⟨⟨hC', hF'⟩, ?_⟩
    rcases finish_event_move hq hT hT' hF hF' hi hne with a | ⟨⟨a1, a2⟩, a3⟩ | a
    · exact .inl ⟨.inl ⟨a, e2⟩, by rw [a]⟩
    · exact .inl ⟨.inr ⟨e2, i, a1, a2, hne⟩, a3⟩
    · exact .inr a
  · have e1 : placesAt r α c (t + 1) = placesAt r α c t := e1
    have hF' : Finish w.1.col (placesAt r α c t) (aimsAt r α c (t + 1)) Ξ := by
      obtain ⟨Q, σ, β, s, h1, hσ, b0, b1, hQ, hs, hw, hne, -⟩ := hu
      have hFs := finish_shift (placesAt r α c t i).2 hF
      have hTs := team_shift hT (placesAt r α c t i).2
      have h0 : (lower (placesAt r α c t i).2 (placesAt r α c t) i).2 = 0 := sub_self _
      have hy : lower (placesAt r α c t i).2 (aimsAt r α c t) i =
          lower (placesAt r α c t i).2 (placesAt r α c t) i := by unfold lower; rw [show aimsAt r α c t i = _ from h1]; rfl
      have hz : lower (placesAt r α c t i).2 (aimsAt r α c (t + 1)) i =
          partWay (lower (placesAt r α c t i).2 (placesAt r α c t) i) s β := by
        unfold lower
        rw [show aimsAt r α c (t + 1) i = _ from hw]
        unfold partWay
        exact Prod.ext rfl (by simp only [placesAt]; ring)
      have hz' : ∀ j, j ≠ i → lower (placesAt r α c t i).2 (aimsAt r α c (t + 1)) j =
          lower (placesAt r α c t i).2 (aimsAt r α c t) j := fun j hj => by
        unfold lower; rw [show aimsAt r α c (t + 1) j = _ from hne j hj]; rfl
      have key : Finish w.1.col (lower (placesAt r α c t i).2 (placesAt r α c t))
          (lower (placesAt r α c t i).2 (aimsAt r α c (t + 1))) (Ξ - (placesAt r α c t i).2) := by
        rcases hs with ⟨hin, hs⟩ | ⟨-, b, hb, hw', hs⟩
        · exact finish_foll hTs hFs hQ h0 hin.foll hs hy b0 b1 hz hz'
        · exact finish_lead hTs hFs hQ h0 ⟨hb, hw'⟩ hs hy b0 b1 hz hz'
      have := finish_shift (-(placesAt r α c t i).2) key
      rwa [lower_lower, lower_lower, sub_neg_eq_add, sub_add_cancel] at this
    rw [e1]
    refine ⟨⟨hC', hF'⟩, ?_⟩
    rcases finish_event_look hq hT hF hu with a | a
    · have a : aimsAt r α c (t + 1) = aimsAt r α c t := a
      exact .inl ⟨.inl ⟨e1, a⟩, by rw [a]⟩
    · exact .inr a

/-- **The final phase ends.** -/
theorem final_ends (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (hn : 5 ≤ w.1.n)
    (h2 : ∃ i j, w.1.col i ≠ w.1.col j) {α c Ξ : ℝ} {s T k : ℕ} (hC : Now r α c Ξ s)
    (hF : Finish w.1.col (placesAt r α c s) (aimsAt r α c s) Ξ)
    (hk : finishPot (δ / α) w.1.col (placesAt r α c s) (aimsAt r α c s) Ξ ≤ k) (hT : r.EpochsBetween (k + 1) s T) :
    ∃ t, s ≤ t ∧ t ≤ T ∧ (Now r α c Ξ t ∧ Finish w.1.col (placesAt r α c t) (aimsAt r α c t) Ξ) ∧
      AtEnd w.1.col (placesAt r α c t) (aimsAt r α c t) Ξ := by
  have hq : 0 < δ / α := div_pos hδ hC.framed.1
  refine phase_ends (α := α) (c := c) (q := δ / α) (r := r)
    (A := fun t => Now r α c Ξ t ∧ Finish w.1.col (placesAt r α c t) (aimsAt r α c t) Ξ)
    (G := fun t => (Now r α c Ξ t ∧ Finish w.1.col (placesAt r α c t) (aimsAt r α c t) Ξ) ∧
      AtEnd w.1.col (placesAt r α c t) (aimsAt r α c t) Ξ)
    (M := fun t => finishPot (δ / α) w.1.col (placesAt r α c t) (aimsAt r α c t) Ξ)
    (fun t ⟨hC, hF⟩ _ => ?_) (fun t ⟨hC, hF⟩ hG hall => ?_) ⟨hC, hF⟩ hk hT
  · obtain ⟨a, a'⟩ := finish_event hδ hr hn h2 hC hF
    exact ⟨.inl a, fun _ => a', fun i hi => ((now_event hδ hr hn h2 hC).2.2 i hi).2⟩
  · obtain ⟨e, hT⟩ := hC.team hn h2
    exact hG ⟨⟨hC, hF⟩, finish_moves hq hT hF hall⟩

/-- **After the end nothing changes.** -/
theorem end_stays (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (hn : 5 ≤ w.1.n)
    (h2 : ∃ i j, w.1.col i ≠ w.1.col j) {α c Ξ : ℝ} {s : ℕ} (hC : Now r α c Ξ s)
    (hF : Finish w.1.col (placesAt r α c s) (aimsAt r α c s) Ξ)
    (hE : AtEnd w.1.col (placesAt r α c s) (aimsAt r α c s) Ξ) : ∀ t ≥ s, Now r α c Ξ t ∧
      placesAt r α c t = placesAt r α c s ∧ aimsAt r α c t = aimsAt r α c s := by
  have hq : 0 < δ / α := div_pos hδ hC.framed.1
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => exact ⟨hC, rfl, rfl⟩
  | succ t ht ih =>
    obtain ⟨hCt, e1, e2⟩ := ih
    obtain ⟨⟨a, -⟩, hev⟩ := finish_event hδ hr hn h2 hCt (by rw [e1, e2]; exact hF)
    obtain ⟨e, hT⟩ := hC.team hn h2
    refine ⟨a, ?_⟩
    rcases hev with ⟨⟨f1, f2⟩ | ⟨-, i, k1, -⟩, -⟩ | hlt
    · exact ⟨f1.trans e1, f2.trans e2⟩
    · rw [e1, e2, hE.rest] at k1; exact absurd rfl k1
    · rw [e1, e2, hE.pot hq hT] at hlt; exact absurd hlt (Nat.not_lt_zero _)

/-- Equal places in folded units are equal places. -/
theorem places_inj {α c Ξ : ℝ} {t s : ℕ} (hC : Now r α c Ξ t) (hn : 5 ≤ w.1.n)
    (h : placesAt r α c t = placesAt r α c s) : r.posAt t = r.posAt s := by
  obtain ⟨hα, e, he⟩ := hC.framed
  funext i
  have h1 : shape w.1.n α c (r.posAt t) i = shape w.1.n α c (r.posAt s) i := congrFun h i
  have a := congrArg Prod.fst h1
  have b := congrArg Prod.snd h1
  have a : fold w.1.n ((r.posAt t i 0 - c) / α) = fold w.1.n ((r.posAt s i 0 - c) / α) := a
  have b : (r.posAt t i 1 - 0) / α = (r.posAt s i 1 - 0) / α := b
  have hc := (he i).1
  have := fold_sub hn (e i).isLt hc (a ▸ hc)
  have x1 : (r.posAt t i 0 - c) / α = (r.posAt s i 0 - c) / α := by linarith
  have x1 := (div_left_inj' hα.ne').1 x1
  have x2 := (div_left_inj' hα.ne').1 b
  ext k
  fin_cases k
  · show r.posAt t i 0 = r.posAt s i 0; linarith
  · show r.posAt t i 1 = r.posAt s i 1; linarith

/-- **The service phase, from a clean state**: the colours are separated and nobody moves any more after `96` times
`epochs` epochs, if the spacing of the grid is one that the start allows. -/
theorem clean_serves (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (hn : 5 ≤ w.1.n)
    (h2 : ∃ i j, w.1.col i ≠ w.1.col j) {α c : ℝ} {s T : ℕ} (hC : Clean α c (r.posAt s) (aimAt r s) w.1.col)
    (hs : 2 * (α * half w.1.n) ≤ width w.1 + 2 * height w.1) (hT : r.EpochsBetween (96 * epochs δ w.1) s T) :
    asyncGoal.holdsFrom w.1.col r.posAt T := by
  obtain ⟨hFr, hN, Ξ, hO⟩ := (Six.Service.clean_iff hn h2 w.2.2.2).1 hC
  have hC : Now r α c Ξ s := ⟨hFr, hN, hO⟩
  have hα := hFr.1
  have hq : 0 < δ / α := div_pos hδ hα
  have hb := budget (κ := (palette w.1.col).card) hδ hα hn (two_colours_le w) hs
  obtain ⟨T₁, h1, h3⟩ := epochs_add _ (epochs_fewer hT hb)
  -- the service
  obtain ⟨t₁, a1, a2, hC₁, hF₁⟩ : ∃ t, s ≤ t ∧ t ≤ T₁ ∧ Now r α c Ξ t ∧
      Finish w.1.col (placesAt r α c t) (aimsAt r α c t) Ξ := by
    rcases hC.order.1 with ⟨hS, -⟩ | hF
    · obtain ⟨e, hTe⟩ := hC.team hn h2
      exact service_ends hδ hr hn h2 hC hS (servePot_le hq hTe hS) h1
    · exact ⟨s, le_rfl, epochs_le h1, hC, hF⟩
  -- the final phase
  obtain ⟨e, hTe⟩ := hC₁.team hn h2
  obtain ⟨t₂, b1, b2, ⟨hC₂, hF₂⟩, hE⟩ := final_ends hδ hr hn h2 hC₁ hF₁ (finishPot_le hq hTe hF₁ hC₁.order.2)
    (epochs_earlier a2 h3)
  have stay := end_stays hδ hr hn h2 hC₂ hF₂ hE
  have same : ∀ t ≥ t₂, r.posAt t = r.posAt t₂ := fun t ht => places_inj (stay t ht).1 hn (stay t ht).2.1
  obtain ⟨e₂, hTe₂⟩ := hC₂.team hn h2
  refine ⟨![0, 1], fun h => by simpa using congrFun h 1, fun t ht => (same t (b2.trans ht)).trans (same T b2).symm, ?_⟩
  rw [same T b2]
  exact end_separated hα hTe₂ hE

/-- **S9**: from a clean state to the goal, with `C = 96`. -/
theorem cleanServes : CleanServes :=
  ⟨96, fun _ hδ _ hn h2 _ hr _ _ _ hC hs _ hT => clean_serves hδ hr hn h2 hC hs hT⟩

/-! ## The first frame -/

/-- **P5-a**, with `C = 3`: from distinct columns to a frame that stays.  Up to the first frame the run is one of the third
revision. -/
theorem p5_frame : P5_frame := by
  obtain ⟨C, h3⟩ := Three.p5_frame
  refine ⟨C, fun δ hδ w hn h2 r hr s hx T hE => ?_⟩
  suffices hex : ∃ t ≤ T, ∃ α c, IsFrame w.1.n α c (Finset.univ.image (r.posAt t)) by
    obtain ⟨t, ht, α, c, hF⟩ := hex
    exact ⟨α, c, fun u hu => (p2_frame δ hδ w r hr hn h2 α c t (p2_enter δ hδ w r hr hn h2 α c t hF) u
      (ht.trans hu)).isFrame⟩
  by_contra hcon
  have h0 : ∀ t ≤ T, ∀ α c, ¬ IsFrame w.1.n α c (Finset.univ.image (r.posAt t)) := fun t ht α c h => hcon ⟨t, ht, α, c, h⟩
  have e : ∀ t ≤ T, (threeRun r).posAt t = r.posAt t := fun t ht =>
    (threeRun_same hr fun _ u hu => h0 u (by omega)).1
  have hsT := epochs_le hE
  have hx' : ∀ t ≥ s, Function.Injective (fun i => (threeRun r).posAt t i 0) := fun t ht =>
    Three.distinct_after (Three.order_of (Three.lanes_of Three.p2_early Three.p2_frame)) hδ (threeRun_admitted hr)
      (by rw [e s hsT]; exact hx s le_rfl) ht
  obtain ⟨α, c, hF⟩ := h3 δ hδ w hn h2 (threeRun r) (threeRun_admitted hr) s hx' T (threeRun_epochs hE)
  have := hF T le_rfl
  rw [e T le_rfl] at this
  exact h0 T le_rfl α c this

/-- **Theorem 2 for the seventh revision from six statements about the start.**  `PhiDrops` and `FewReturns` are false
(`Async/SevenPhi.lean`, `Async/SevenFewReturns.lean`), so this gives nothing; it stays as the assembly to repair. -/
theorem theorem2_of_start (hp : PhiDrops) (hf : FewReturns) (hs : Span) (hl : StartLength) (ho : RowOver)
    (hc : OverClean) : Theorem2 := (theorem2_of_parts p5_frame hp hf hs hl ho hc cleanServes).1

end runs

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
