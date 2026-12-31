module

public import MobilityMatters.Survey.UniformCircleFormation.Rows.OpaqueLightsConstant.Contract
public import MobilityMatters.Survey.UniformCircleFormation.Rows.OpaqueLightsConstant.Compose
public import Mathlib.Analysis.Convex.StrictConvexSpace
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.Analysis.Complex.Trigonometric

@[expose] public section

/-!
# UCF, opaque lights, ASYNC, phase 5: small teams on a circle (split of hub task #6287)

| Source | Lean name | Status |
|---|---|---|
| [Feletti2024Optimal] sect. 1.5 ("The case of n ≤ 5 can be solved using ad-hoc algorithms"; no algorithm given) | `small_phase` | PROVED (own algorithm: the source gives none) |

Teams of three to six robots on a circle, except the regular and biangular ones of at least five.

The source only says that small teams have ad-hoc algorithms, so the algorithm and its proof
below are our own. They serve this split of the row and claim nothing about the algorithm that
the authors had in mind.

**Algorithm.** Nobody stands between two others on a circle, so every robot sees the whole
start. While all robots are still, each one computes the same plan from its own view and shows
its part of it as a colour; the colour also carries the number of robots.

* *Landmarks.* Unless the start is a rectangle that is not a square, the plan is a pair of
  robots that stay (or the whole team, if it is regular already) and a regular polygon through
  that pair. The pair is invariant under every symmetry of the start. Each target is
  `u + w * (v - u)` for the landmarks `u`, `v` and a number `w` from one finite set, so the colour of a
  robot can hold its `w`. The other robots then go to their targets, in any order and at any
  time.
* *Rectangle.* Such a pair does not exist. The four robots slide along the long sides until the
  rectangle is a square. The colours tell who has arrived, and with them the target can be
  computed from every mixed position (`SP.Pat`).
* *End.* A robot that sees the whole team at rest and labelled takes the last colour.

**Invariants.** `SP.Inv`: each robot is at its start or its target, or on the way with the
colour `gone`. `SP.Track.sound`: a move computed from any view of such a state, also an old one,
is the move to the target. `SP.Track.live`: when nobody is on the way, a waiting robot can
compute its move; no target is inside the start disc, so no landmark is hidden. The sum of the
ranks of the colours grows in every epoch until all robots are done, which gives a constant
number of epochs.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.Rows.OpaqueLightsConstant

open MobilityMatters.Plane
open MobilityMatters.Assemble.PlaneEvents

/-! ## Part 1: label once, go once, and recognise the end -/

/-- The colours: start, a robot that stays, a waiting robot with its label, a moving robot, an
arrived robot, and the last colour. All but the first and the last carry the size of the team. -/
inductive SP.Col (L : Type) where
  | start : SP.Col L
  | still (k : Fin 7) : SP.Col L
  | wait (k : Fin 7) (a : L) : SP.Col L
  | gone (k : Fin 7) : SP.Col L
  | home (k : Fin 7) : SP.Col L
  | fin : SP.Col L

/-- The colour that a robot takes for its label: `none` is a robot that stays. -/
def SP.lc {L : Type} (k : Fin 7) : Option L → SP.Col L
  | none => .still k
  | some a => .wait k a

/-- The colours of a robot that has no move left. -/
def SP.Done {L : Type} : SP.Col L → Prop
  | .still _ => True
  | .home _ => True
  | .fin => True
  | _ => False

/-- The order in which a robot takes the colours. -/
def SP.rank {L : Type} : SP.Col L → ℕ
  | .start => 0
  | .still _ => 1
  | .wait _ _ => 1
  | .gone _ => 2
  | .home _ => 3
  | .fin => 4

open Classical in
/-- The rule: `lab` gives the label from the positions of the start, and `go` gives the move of a
waiting robot from its label and its view, or `none` if the robot has to wait. -/
noncomputable def SP.rule {L : Type} (lab : Finset P → Option L)
    (go : L → Finset (P × SP.Col L) → Option P) : Rule (SP.Col L)
  | .start, V => (SP.lc (Fin.ofNat 7 (V.image Prod.fst).card) (lab (V.image Prod.fst)), 0)
  | .still k, V => (if (V.image Prod.fst).card = k ∧ ∀ x ∈ V, SP.Done x.2 then .fin else .still k, 0)
  | .wait k a, V => if ∃ x ∈ V, x.2 = .start then (.wait k a, 0) else
      match go a V with
      | none => (.wait k a, 0)
      | some v => (.gone k, v)
  | .gone k, _ => (.home k, 0)
  | .home k, V => (if (V.image Prod.fst).card = k ∧ ∀ x ∈ V, SP.Done x.2 then .fin else .home k, 0)
  | .fin, _ => (.fin, 0)

/-- What the labels `l` and the targets `t` of a start `c` must satisfy for the rule to work. -/
structure SP.Track {L : Type} (lab : Finset P → Option L)
    (go : L → Finset (P × SP.Col L) → Option P) {n : ℕ} (c t : Config n) (f : Fin n → Frame)
    (l : Fin n → Option L) : Prop where
  inj : Function.Injective c
  tinj : Function.Injective t
  still : ∀ i, l i = none → t i = c i
  vis0 : ∀ i j, SeesOpaque c i j
  vis1 : ∀ i j, SeesOpaque t i j
  lab_eq : ∀ i, lab (Finset.univ.image fun j => loc (f i) (c j - c i)) = l i
  sound : ∀ (k : Fin 7) (pos : Config n) (col : Fin n → SP.Col L),
    (∀ j, (col j = SP.lc k (l j) ∧ pos j = c j) ∨ (l j ≠ none ∧ col j = .gone k) ∨
      (l j ≠ none ∧ col j = .home k ∧ pos j = t j)) →
    ∀ i a v, l i = some a → pos i = c i → go a (lview (f i) pos col i) = some v →
      c i + glo (f i) v = t i
  live : ∀ (k : Fin 7) (pos : Config n) (col : Fin n → SP.Col L),
    (∀ j, (col j = SP.lc k (l j) ∧ pos j = c j) ∨ (l j ≠ none ∧ col j = .home k ∧ pos j = t j)) →
    ∀ i a, l i = some a → pos i = c i → col i = .wait k a → go a (lview (f i) pos col i) ≠ none

/-- `loc` as a linear map. -/
noncomputable def SP.L (f : Frame) : P →ₗ[ℝ] P where
  toFun := loc f
  map_add' x y := by
    simp only [loc, WithLp.ofLp_add, Matrix.mulVec_add, smul_add, WithLp.toLp_add]
  map_smul' a x := by
    simp only [loc, WithLp.ofLp_smul, Matrix.mulVec_smul, RingHom.id_apply, ← WithLp.toLp_smul]
    rw [smul_comm]

/-- `glo` undoes `loc`. -/
theorem SP.glo_loc (f : Frame) (v : P) : glo f (loc f v) = v := by
  simp only [glo, loc]
  rw [Matrix.mulVec_smul, Frame.rot_rot_transpose, smul_smul, inv_mul_cancel₀ f.scale_pos.ne',
    one_smul]

/-- `loc` is injective. -/
theorem SP.loc_inj (f : Frame) : Function.Injective (loc f) :=
  Function.LeftInverse.injective (SP.glo_loc f)

/-- Membership in a view. -/
theorem SP.mem_lview {C : Type} {n : ℕ} {f : Frame} {pos : Config n} {col : Fin n → C} {i : Fin n}
    {x : P × C} : x ∈ lview f pos col i ↔
      ∃ j, (j = i ∨ SeesOpaque pos i j) ∧ (loc f (pos j - pos i), col j) = x := by
  classical
  simp [lview]

/-- A view with the positions of `n` robots shows every robot. -/
theorem SP.all_seen {C : Type} {n : ℕ} {f : Frame} {pos : Config n} {col : Fin n → C} {i : Fin n}
    (h : ((lview f pos col i).image Prod.fst).card = n) (j : Fin n) :
    (loc f (pos j - pos i), col j) ∈ lview f pos col i := by
  classical
  have h1 : (Finset.univ.filter fun j => j = i ∨ SeesOpaque pos i j).card = n := by
    refine le_antisymm ((Finset.card_filter_le _ _).trans (by simp)) ?_
    calc n = _ := h.symm
      _ ≤ (lview f pos col i).card := Finset.card_image_le
      _ ≤ _ := by unfold lview; convert Finset.card_image_le
  have h2 : (Finset.univ.filter fun j => j = i ∨ SeesOpaque pos i j) = Finset.univ :=
    Finset.eq_univ_of_card _ (by simpa using h1)
  have h3 : j ∈ Finset.univ.filter fun j => j = i ∨ SeesOpaque pos i j := (Finset.ext_iff.1 h2 j).2 (Finset.mem_univ j)
  exact SP.mem_lview.2 ⟨j, (Finset.mem_filter.1 h3).2, rfl⟩

/-- The positions in a view in which every robot is seen. -/
theorem SP.view_fst {C : Type} {n : ℕ} {f : Frame} {pos : Config n} {col : Fin n → C} {i : Fin n}
    (h : ∀ j, SeesOpaque pos i j) :
    (open Classical in (lview f pos col i).image Prod.fst) =
      (open Classical in Finset.univ.image fun j => loc f (pos j - pos i)) := by
  classical
  ext x
  simp only [Finset.mem_image, SP.mem_lview, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨_, ⟨j, _, rfl⟩, rfl⟩; exact ⟨j, rfl⟩
  · rintro ⟨j, rfl⟩; exact ⟨_, ⟨j, Or.inr (h j), rfl⟩, rfl⟩

/-- `n` distinct robots give `n` positions in the view. -/
theorem SP.card_view {n : ℕ} (f : Frame) {pos : Config n} (hp : Function.Injective pos) (i : Fin n) :
    (open Classical in Finset.univ.image fun j => loc f (pos j - pos i)).card = n := by
  classical
  rw [Finset.card_image_of_injective _ (fun a b h => hp (by simpa using SP.loc_inj f h))]
  simp

/-- The state of one robot: `N` says that no robot shows the first colour, `D` that no robot has a
move left. -/
def SP.RI {L : Type} (k : Fin 7) (N D : Prop) (c t : P) (l : Option L) (col : SP.Col L)
    (ph : APh (SP.Col L)) (pos : P) : Prop :=
  (col = .start ∧ pos = c ∧ (ph = .idle ∨ ph = .pend .start c ∨ ph = .pend (SP.lc k l) c ∨
    ph = .move c)) ∨
  (col = SP.lc k l ∧ pos = c ∧ (ph = .idle ∨ ph = .move c ∨ ph = .pend (SP.lc k l) c ∨
    (N ∧ l ≠ none ∧ ph = .pend (.gone k) t) ∨ (D ∧ l = none ∧ ph = .pend .fin c))) ∨
  (N ∧ l ≠ none ∧ col = .gone k ∧ (ph = .move t ∨ (pos = t ∧ (ph = .idle ∨ ph = .pend (.home k) t)))) ∨
  (N ∧ l ≠ none ∧ col = .home k ∧ pos = t ∧ (ph = .idle ∨ ph = .move t ∨ ph = .pend (.home k) t ∨
    (D ∧ ph = .pend .fin t))) ∨
  (D ∧ col = .fin ∧ pos = t ∧ (ph = .idle ∨ ph = .pend .fin t ∨ ph = .move t))

/-- No robot shows the first colour. -/
def SP.NoStart {L : Type} {n : ℕ} (s : ASt n (SP.Col L)) : Prop := ∀ j, s.col j ≠ .start

/-- No robot has a move left. -/
def SP.AllDone {L : Type} {n : ℕ} (s : ASt n (SP.Col L)) : Prop := ∀ j, SP.Done (s.col j)

/-- The invariant of a run. -/
def SP.Inv {L : Type} (k : Fin 7) {n : ℕ} (c t : Config n) (l : Fin n → Option L)
    (s : ASt n (SP.Col L)) : Prop :=
  ∀ i, SP.RI k (SP.NoStart s) (SP.AllDone s) (c i) (t i) (l i) (s.col i) (s.ph i) (s.pos i)

/-- The label colour `SP.lc k o` is never the first colour `.start`: it is `.still k` for
`o = none` and `.wait k a` for `o = some a`. -/
theorem SP.lc_ne_start {L : Type} {k : Fin 7}
    (o : Option L) : SP.lc k o ≠ .start := by cases o <;> simp [SP.lc]

/-- If `s` satisfies `SP.Inv k c t l` and some robot `j` still shows `.start`, then every robot
`i` is still at its start position `c i`; a `.start` colour rules out the `gone`, `home` and
`fin` clauses of `SP.RI`, which are the only ones that allow a position other than `c i`. -/
theorem SP.Inv.starts {L : Type} {n : ℕ} {c : Config n} {t : Config n} {l : Fin n → Option L}
    {k : Fin 7}
    {s : ASt n (SP.Col L)} (h : SP.Inv k c t l s) {j : Fin n}
    (hj : s.col j = .start) (i : Fin n) : s.pos i = c i := by
  have hN : ¬ SP.NoStart s := fun h => h j hj
  have hD : ¬ SP.AllDone s := fun h => by have := h j; rw [hj] at this; exact this
  rcases h i with h | h | h | h | h
  · exact h.2.1
  · exact h.2.1
  · exact absurd h.1 hN
  · exact absurd h.1 hN
  · exact absurd h.1 hD

/-- If `T : SP.Track lab go c t f l`, `s` satisfies `SP.Inv k c t l`, and every colour of `s`
is done (`SP.AllDone s`, i.e. each is `.still`, `.home` or `.fin`), then the positions of `s`
are exactly the targets `t`; robots labelled `none` use `T.still` to stay at `c i = t i`. -/
theorem SP.Inv.done {L : Type} {lab : Finset P → Option L}
    {go : L → Finset (P × SP.Col L) → Option P} {n : ℕ} {c : Config n} {t : Config n}
    {f : Fin n → Frame} {l : Fin n → Option L} {k : Fin 7}
    {s : ASt n (SP.Col L)} (T : SP.Track lab go c t f l) (h : SP.Inv k c t l s)
    (hD : SP.AllDone s) : s.pos = t := by
  funext i
  have hi := hD i
  rcases h i with h | h | h | h | h
  · rw [h.1] at hi; exact hi.elim
  · rw [h.1] at hi
    cases hl : l i with
    | none => rw [h.2.1, T.still i hl]
    | some a => rw [hl] at hi; exact hi.elim
  · rw [h.2.2.1] at hi; exact hi.elim
  · exact h.2.2.2.1
  · exact h.2.2.1

/-- The answer of the rule to a robot in the first colour. -/
theorem SP.out_start {L : Type} {lab : Finset P → Option L}
    {go : L → Finset (P × SP.Col L) → Option P} {n : ℕ} {c : Config n} {t : Config n}
    {f : Fin n → Frame} {l : Fin n → Option L}
    {k : Fin 7} (hn : n ≤ 6) (hk : (k : ℕ) = n) (T : SP.Track lab go c t f l)
    {s : ASt n (SP.Col L)} (h : SP.Inv k c t l s) {i : Fin n} (hi : s.col i = .start) :
    out (SP.rule lab go) (f i) s i = (SP.lc k (l i), 0) := by
  classical
  have hp : s.pos = c := funext (h.starts hi)
  have hv := SP.view_fst (f := f i) (col := s.col) (T.vis0 i)
  unfold out
  rw [hi, hp]
  simp only [SP.rule]
  rw [hv, T.lab_eq, SP.card_view _ T.inj]
  congr 2
  apply Fin.ext
  simp [Fin.ofNat, hk]; omega

/-- A robot `i` in frame `f` whose view contains exactly `k` distinct positions (`(k : ℕ) = n`)
and shows only done colours (`SP.Done`) sees every robot, so the whole state `s` is done:
`SP.AllDone s`. -/
theorem SP.done_of_view {L : Type} {n : ℕ}
    {k : Fin 7} (hk : (k : ℕ) = n) {s : ASt n (SP.Col L)} {f : Frame} {i : Fin n}
    (h : (open Classical in ((lview f s.pos s.col i).image Prod.fst).card = k) ∧
      ∀ x ∈ lview f s.pos s.col i, SP.Done x.2) : SP.AllDone s := by
  classical
  intro j
  exact h.2 _ (SP.all_seen (h.1.trans hk) j)

/-- The answer of the rule to a robot that waits. -/
theorem SP.out_wait {L : Type} {lab : Finset P → Option L}
    {go : L → Finset (P × SP.Col L) → Option P} {n : ℕ} {c : Config n} {t : Config n}
    {f : Fin n → Frame} {l : Fin n → Option L} {k : Fin 7}
    (T : SP.Track lab go c t f l) {s : ASt n (SP.Col L)} (h : SP.Inv k c t l s)
    {i : Fin n} {a : L} (hl : l i = some a) (hi : s.col i = .wait k a) :
    out (SP.rule lab go) (f i) s i = (.wait k a, 0) ∨
      ∃ v, out (SP.rule lab go) (f i) s i = (.gone k, v) ∧ SP.NoStart s ∧
        c i + glo (f i) v = t i := by
  classical
  unfold out
  rw [hi]
  simp only [SP.rule]
  split_ifs with hs
  · exact Or.inl rfl
  · have hN : SP.NoStart s := by
      intro j hj
      apply hs
      have hp : s.pos = c := funext (h.starts hj)
      exact ⟨_, SP.mem_lview.2 ⟨j, Or.inr (by rw [hp]; exact T.vis0 i j), rfl⟩, hj⟩
    have hD : ¬ SP.AllDone s := fun h => by have := h i; rw [hi] at this; exact this
    have hpi : s.pos i = c i := by
      rcases h i with h | h | h | h | h
      · exact h.2.1
      · exact h.2.1
      · rw [hi] at h; cases h.2.2.1
      · rw [hi] at h; cases h.2.2.1
      · exact absurd h.1 hD
    cases hg : go a (lview (f i) s.pos s.col i) with
    | none => exact Or.inl rfl
    | some v =>
      refine Or.inr ⟨v, rfl, hN, T.sound k s.pos s.col (fun j => ?_) i a v hl hpi hg⟩
      rcases h j with h | h | h | h | h
      · exact absurd h.1 (hN j)
      · exact Or.inl ⟨h.1, h.2.1⟩
      · exact Or.inr (Or.inl ⟨h.2.1, h.2.2.1⟩)
      · exact Or.inr (Or.inr ⟨h.2.1, h.2.2.1, h.2.2.2.1⟩)
      · exact absurd h.1 hD

/-- The answer of `SP.rule lab go` to a robot `i` showing `.still k` (with `(k : ℕ) = n`):
either it stays at `(.still k, 0)`, or its view shows `n` distinct positions and only done
colours, in which case it takes `(.fin, 0)` and `SP.AllDone s` holds. -/
theorem SP.out_still {L : Type} {lab : Finset P → Option L}
    {go : L → Finset (P × SP.Col L) → Option P} {n : ℕ}
    {k : Fin 7} (hk : (k : ℕ) = n) {s : ASt n (SP.Col L)} {f : Frame} {i : Fin n}
    (hi : s.col i = .still k) : out (SP.rule lab go) f s i = (.still k, 0) ∨
      (out (SP.rule lab go) f s i = (.fin, 0) ∧ SP.AllDone s) := by
  classical
  unfold out
  rw [hi]
  simp only [SP.rule]
  split_ifs with hs
  · exact Or.inr ⟨rfl, SP.done_of_view hk hs⟩
  · exact Or.inl rfl

/-- The answer of `SP.rule lab go` to a robot `i` showing `.home k` (with `(k : ℕ) = n`):
either it stays at `(.home k, 0)`, or its view shows `n` distinct positions and only done
colours, in which case it takes `(.fin, 0)` and `SP.AllDone s` holds. -/
theorem SP.out_home {L : Type} {lab : Finset P → Option L}
    {go : L → Finset (P × SP.Col L) → Option P} {n : ℕ}
    {k : Fin 7} (hk : (k : ℕ) = n) {s : ASt n (SP.Col L)} {f : Frame} {i : Fin n}
    (hi : s.col i = .home k) : out (SP.rule lab go) f s i = (.home k, 0) ∨
      (out (SP.rule lab go) f s i = (.fin, 0) ∧ SP.AllDone s) := by
  classical
  unfold out
  rw [hi]
  simp only [SP.rule]
  split_ifs with hs
  · exact Or.inr ⟨rfl, SP.done_of_view hk hs⟩
  · exact Or.inl rfl

/-- When no robot has a move left, a robot that looks takes the last colour. -/
theorem SP.out_done {L : Type} {lab : Finset P → Option L}
    {go : L → Finset (P × SP.Col L) → Option P} {n : ℕ} {c : Config n} {t : Config n}
    {f : Fin n → Frame} {l : Fin n → Option L}
    {k : Fin 7} (hk : (k : ℕ) = n) (T : SP.Track lab go c t f l) {s : ASt n (SP.Col L)}
    (h : SP.Inv k c t l s) (hD : SP.AllDone s) (i : Fin n) :
    (out (SP.rule lab go) (f i) s i).1 = .fin := by
  classical
  have hp := h.done T hD
  have hc : ((lview (f i) s.pos s.col i).image Prod.fst).card = k := by
    rw [hp, SP.view_fst (T.vis1 i), SP.card_view _ T.tinj, hk]
  have hc' : ((lview (f i) s.pos s.col i).image Prod.fst).card = k ∧
      ∀ x ∈ lview (f i) s.pos s.col i, SP.Done x.2 :=
    ⟨hc, fun x hx => by obtain ⟨j, _, rfl⟩ := SP.mem_lview.1 hx; exact hD j⟩
  have hi := hD i
  unfold out
  rcases h i with h | h | h | h | h
  · rw [h.1] at hi; exact hi.elim
  · rw [h.1] at hi ⊢
    cases hl : l i with
    | none => simp only [SP.lc, SP.rule]; rw [ite_eq_left hc']
    | some a => rw [hl] at hi; exact hi.elim
  · rw [h.2.2.1] at hi; exact hi.elim
  · rw [h.2.2.1]; simp only [SP.rule]; rw [ite_eq_left hc']
  · rw [h.2.1]; rfl

/-- One event keeps the state of a robot, once `N` and `D` are kept. -/
theorem SP.Inv.next {L : Type} {lab : Finset P → Option L}
    {go : L → Finset (P × SP.Col L) → Option P} {n : ℕ} {c : Config n} {t : Config n}
    {f : Fin n → Frame} {l : Fin n → Option L}
    {k : Fin 7} (hn : n ≤ 6) (hk : (k : ℕ) = n) (T : SP.Track lab go c t f l)
    {s : ASt n (SP.Col L)} (h : SP.Inv k c t l s) (e : Ev n P) :
    SP.Inv k c t l (s.next (SP.rule lab go) f e) ∧
      ∀ i, SP.rank (s.col i) ≤ SP.rank ((s.next (SP.rule lab go) f e).col i) := by
  classical
  set s' := s.next (SP.rule lab go) f e with hs'
  -- the state of robot `i` after the event, with the old `N` and `D`
  have key : ∀ i, SP.RI k (SP.NoStart s) (SP.AllDone s) (c i) (t i) (l i) (s'.col i) (s'.ph i)
      (s'.pos i) ∧ SP.rank (s.col i) ≤ SP.rank (s'.col i) ∧
      (SP.Done (s.col i) → SP.Done (s'.col i)) := by
    intro i
    have hi := h i
    rcases next_robot (SP.rule lab go) f s e i with ⟨h1, h2, h3⟩ | ⟨_, h0, h1, h3, h2⟩ |
      ⟨x, y, h0, h1, h3, h2⟩ | ⟨y, h0, h1, h3, h2⟩
    · rw [← hs'] at h1 h2 h3
      rw [h1, h2]
      refine ⟨?_, le_rfl, id⟩
      rcases h3 with h3 | ⟨y, hy, h3⟩
      · rw [h3]; exact hi
      · rw [hy] at hi ⊢
        rcases hi with ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩ | ⟨a1, a2, a3, a4⟩ | ⟨a1, a2, a3, a4, a5⟩ |
          ⟨a1, a2, a3, a4⟩
        · have : y = c i := by simpa using a3
          subst this
          rw [a2, segment_same] at h3
          exact Or.inl ⟨a1, h3, a3⟩
        · have : y = c i := by simpa using a3
          subst this
          rw [a2, segment_same] at h3
          exact Or.inr (Or.inl ⟨a1, h3, a3⟩)
        · have : y = t i := by simpa using a4
          subst this
          exact Or.inr (Or.inr (Or.inl ⟨a1, a2, a3, Or.inl rfl⟩))
        · have : y = t i := by simpa using a5
          subst this
          rw [a4, segment_same] at h3
          exact Or.inr (Or.inr (Or.inr (Or.inl ⟨a1, a2, a3, h3, a5⟩)))
        · have : y = t i := by simpa using a4
          subst this
          rw [a3, segment_same] at h3
          exact Or.inr (Or.inr (Or.inr (Or.inr ⟨a1, a2, h3, a4⟩)))
    · rw [← hs'] at h1 h2 h3
      rw [h1, h2, h3]
      refine ⟨?_, le_rfl, id⟩
      rw [h0] at hi
      rcases hi with ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩ | ⟨a1, a2, a3, a4⟩ | ⟨a1, a2, a3, a4, a5⟩ |
          ⟨a1, a2, a3, a4⟩
      · rw [SP.out_start hn hk T h a1]
        exact Or.inl ⟨a1, a2, Or.inr (Or.inr (Or.inl (by simp [glo_zero, a2])))⟩
      · refine Or.inr (Or.inl ⟨a1, a2, ?_⟩)
        cases hl : l i with
        | none =>
          rw [hl] at a1
          rcases SP.out_still (lab := lab) (go := go) (f := f i) hk a1 with h | ⟨h, hD⟩
          · rw [h]; exact Or.inr (Or.inr (Or.inl (by simp [glo_zero, a2, SP.lc])))
          · rw [h]; exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hD, rfl, by simp [glo_zero, a2]⟩)))
        | some a =>
          rw [hl] at a1
          rcases SP.out_wait T h hl a1 with h | ⟨v, h, hN, hv⟩
          · rw [h]; exact Or.inr (Or.inr (Or.inl (by simp [glo_zero, a2, SP.lc])))
          · rw [h]
            exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hN, by simp, by rw [a2]; simp [hv]⟩)))
      · have ho : out (SP.rule lab go) (f i) s i = (.home k, 0) := by
          unfold out; rw [a3]; rfl
        have hp : s.pos i = t i := by simpa using a4
        rw [ho]
        exact Or.inr (Or.inr (Or.inl ⟨a1, a2, a3, Or.inr ⟨hp, Or.inr (by simp [glo_zero, hp])⟩⟩))
      · refine Or.inr (Or.inr (Or.inr (Or.inl ⟨a1, a2, a3, a4, ?_⟩)))
        rcases SP.out_home (lab := lab) (go := go) (f := f i) hk a3 with h | ⟨h, hD⟩
        · rw [h]; exact Or.inr (Or.inr (Or.inl (by simp [glo_zero, a4])))
        · rw [h]; exact Or.inr (Or.inr (Or.inr ⟨hD, by simp [glo_zero, a4]⟩))
      · have ho : out (SP.rule lab go) (f i) s i = (.fin, 0) := by
          unfold out; rw [a2]; rfl
        rw [ho]
        exact Or.inr (Or.inr (Or.inr (Or.inr ⟨a1, a2, a3, Or.inr (Or.inl (by simp [glo_zero, a3]))⟩)))
    · rw [← hs'] at h1 h2 h3
      rw [h1, h2, h3]
      rw [h0] at hi
      rcases hi with ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩ | ⟨a1, a2, a3, a4⟩ | ⟨a1, a2, a3, a4, a5⟩ |
          ⟨a1, a2, a3, a4⟩
      · rw [a1]
        refine ⟨?_, Nat.zero_le _, fun h => h.elim⟩
        rcases a3 with a3 | a3 | a3 | a3 <;> cases a3
        · exact Or.inl ⟨rfl, a2, by simp⟩
        · exact Or.inr (Or.inl ⟨rfl, a2, by simp⟩)
      · rcases a3 with a3 | a3 | a3 | ⟨hN, hl, a3⟩ | ⟨hD, hl, a3⟩ <;> cases a3
        · rw [a1]
          exact ⟨Or.inr (Or.inl ⟨rfl, a2, by simp⟩), le_rfl, id⟩
        · refine ⟨Or.inr (Or.inr (Or.inl ⟨hN, hl, rfl, Or.inl rfl⟩)), ?_, ?_⟩
          · rw [a1]; cases l i <;> simp [SP.lc, SP.rank]
          · rw [a1]
            cases hl' : l i with
            | none => exact absurd hl' hl
            | some a => exact fun h => h.elim
        · refine ⟨Or.inr (Or.inr (Or.inr (Or.inr ⟨hD, rfl, ?_, ?_⟩))), ?_, fun _ => trivial⟩
          · rw [a2, T.still i hl]
          · rw [T.still i hl]; simp
          · rw [a1, hl]; simp [SP.lc, SP.rank]
      · rcases a4 with a4 | ⟨hp, a4 | a4⟩ <;> cases a4
        rw [a3]
        exact ⟨Or.inr (Or.inr (Or.inr (Or.inl ⟨a1, a2, rfl, hp, by simp⟩))), by simp [SP.rank],
          fun h => h.elim⟩
      · rw [a3]
        rcases a5 with a5 | a5 | a5 | ⟨hD, a5⟩ <;> cases a5
        · exact ⟨Or.inr (Or.inr (Or.inr (Or.inl ⟨a1, a2, rfl, a4, by simp⟩))), le_rfl, id⟩
        · exact ⟨Or.inr (Or.inr (Or.inr (Or.inr ⟨hD, rfl, a4, by simp⟩))), by simp [SP.rank],
            fun _ => trivial⟩
      · rw [a2]
        rcases a4 with a4 | a4 | a4 <;> cases a4
        exact ⟨Or.inr (Or.inr (Or.inr (Or.inr ⟨a1, rfl, a3, by simp⟩))), le_rfl, id⟩
    · rw [← hs'] at h1 h2 h3
      rw [h1, h2, h3]
      refine ⟨?_, le_rfl, id⟩
      rw [h0] at hi
      rcases hi with ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩ | ⟨a1, a2, a3, a4⟩ | ⟨a1, a2, a3, a4, a5⟩ |
          ⟨a1, a2, a3, a4⟩
      · exact Or.inl ⟨a1, by simpa using a3, Or.inl rfl⟩
      · exact Or.inr (Or.inl ⟨a1, by simpa using a3, Or.inl rfl⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨a1, a2, a3, Or.inr ⟨by simpa using a4, Or.inl rfl⟩⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨a1, a2, a3, by simpa using a5, Or.inl rfl⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨a1, a2, by simpa using a4, Or.inl rfl⟩)))
  have hN : SP.NoStart s → SP.NoStart s' := by
    intro hN j hj
    have h1 := (key j).2.1
    rw [hj] at h1
    have h2 := hN j
    cases hc : s.col j <;> rw [hc] at h1 h2 <;> simp [SP.rank] at h1 h2
  have hD : SP.AllDone s → SP.AllDone s' := fun hD j => (key j).2.2 (hD j)
  refine ⟨fun i => ?_, fun i => (key i).2.1⟩
  rcases (key i).1 with ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩ | ⟨a1, a2, a3, a4⟩ | ⟨a1, a2, a3, a4, a5⟩ |
      ⟨a1, a2, a3, a4⟩
  · exact Or.inl ⟨a1, a2, a3⟩
  · refine Or.inr (Or.inl ⟨a1, a2, ?_⟩)
    rcases a3 with a3 | a3 | a3 | ⟨b, a3⟩ | ⟨b, a3⟩
    · exact Or.inl a3
    · exact Or.inr (Or.inl a3)
    · exact Or.inr (Or.inr (Or.inl a3))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hN b, a3⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hD b, a3⟩)))
  · exact Or.inr (Or.inr (Or.inl ⟨hN a1, a2, a3, a4⟩))
  · refine Or.inr (Or.inr (Or.inr (Or.inl ⟨hN a1, a2, a3, a4, ?_⟩)))
    rcases a5 with a5 | a5 | a5 | ⟨b, a5⟩
    · exact Or.inl a5
    · exact Or.inr (Or.inl a5)
    · exact Or.inr (Or.inr (Or.inl a5))
    · exact Or.inr (Or.inr (Or.inr ⟨hD b, a5⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hD a1, a2, a3, a4⟩)))

/-- The invariant holds during the run. -/
theorem SP.inv_run {L : Type} {lab : Finset P → Option L}
    {go : L → Finset (P × SP.Col L) → Option P} {n : ℕ} {c : Config n} {t : Config n}
    {f : Fin n → Frame} {l : Fin n → Option L}
    {k : Fin 7} (hn : n ≤ 6) (hk : (k : ℕ) = n) (T : SP.Track lab go c t f l)
    {s₀ : ASt n (SP.Col L)} (hq : Quiet .start s₀) (hp : s₀.pos = c) (ev : ℕ → Ev n P) (m : ℕ) :
    SP.Inv k c t l (arun (SP.rule lab go) f s₀ ev m) := by
  induction m with
  | zero =>
    intro i
    have h := hq i
    rw [hp] at h
    refine Or.inl ⟨h.1, congrFun hp i, ?_⟩
    rcases h.2 with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inr h))
  | succ m ih => exact (ih.next hn hk T _).1

/-- Monotonicity of `SP.rank` along a run: for the run `arun (SP.rule lab go) f s₀ ev` from a
quiet `.start` state `s₀` at the start configuration `c`, with `n ≤ 6`, `(k : ℕ) = n` and
`T : SP.Track lab go c t f l`, the rank of robot `i`'s colour at step `m` does not exceed its
rank at any later step `m' ≥ m`. -/
theorem SP.rank_run {L : Type} {lab : Finset P → Option L}
    {go : L → Finset (P × SP.Col L) → Option P} {n : ℕ} {c : Config n} {t : Config n}
    {f : Fin n → Frame} {l : Fin n → Option L}
    {k : Fin 7} (hn : n ≤ 6) (hk : (k : ℕ) = n) (T : SP.Track lab go c t f l)
    {s₀ : ASt n (SP.Col L)} (hq : Quiet .start s₀) (hp : s₀.pos = c) (ev : ℕ → Ev n P) {m m' : ℕ}
    (h : m ≤ m') (i : Fin n) : SP.rank ((arun (SP.rule lab go) f s₀ ev m).col i) ≤
      SP.rank ((arun (SP.rule lab go) f s₀ ev m').col i) := by
  induction m', h using Nat.le_induction with
  | base => exact le_rfl
  | succ m' _ ih => exact ih.trans (((SP.inv_run hn hk T hq hp ev m').next hn hk T _).2 i)

/-- Between a *Look* and the end of the *Move* the robot shows the answer to the *Look*. -/
theorem SP.shows {n : ℕ}
    {C : Type} (R : Rule C) (f : Fin n → Frame) (s₀ : ASt n C) (ev : ℕ → Ev n P)
    {a b : ℕ} (hab : a ≤ b) {i : Fin n} (ha : ev a = .look i) (hi : (arun R f s₀ ev a).ph i = .idle)
    (hb : ∃ y, (arun R f s₀ ev b).ph i = .move y) :
    ∃ m, a ≤ m ∧ m ≤ b ∧ (arun R f s₀ ev m).col i = (out R (f i) (arun R f s₀ ev a) i).1 := by
  classical
  have key : ∀ m, a + 1 ≤ m → (∃ y, (arun R f s₀ ev m).ph i =
      .pend (out R (f i) (arun R f s₀ ev a) i).1 y) ∨
      ∃ m', a ≤ m' ∧ m' ≤ m ∧ (arun R f s₀ ev m').col i = (out R (f i) (arun R f s₀ ev a) i).1 := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base =>
      left
      refine ⟨(arun R f s₀ ev a).pos i + glo (f i) (out R (f i) (arun R f s₀ ev a) i).2, ?_⟩
      change ((arun R f s₀ ev a).next R f (ev a)).ph i = _
      rw [ha]
      simp only [ASt.next, hi, Function.update_self]
    | succ m hm ih =>
      rcases ih with ⟨y, hy⟩ | ⟨m', h1, h2, h3⟩
      · rcases next_robot R f (arun R f s₀ ev m) (ev m) i with ⟨_, h2, _⟩ | ⟨_, h0, _⟩ |
          ⟨x, z, h0, h1, _⟩ | ⟨z, h0, _⟩
        · exact Or.inl ⟨y, h2.trans hy⟩
        · rw [hy] at h0; cases h0
        · rw [hy] at h0; cases h0
          exact Or.inr ⟨m + 1, by omega, le_rfl, h1⟩
        · rw [hy] at h0; cases h0
      · exact Or.inr ⟨m', h1, h2.trans m.le_succ, h3⟩
  obtain ⟨y, hy⟩ := hb
  have hab' : a + 1 ≤ b := by
    rcases Nat.lt_or_ge a b with h | h
    · exact h
    · obtain rfl := le_antisymm hab h
      rw [hi] at hy; cases hy
  rcases key b hab' with ⟨z, hz⟩ | h
  · rw [hy] at hz; cases hz
  · exact h

/-- In an epoch some robot takes a later colour, unless every robot shows the last colour. -/
theorem SP.epoch {L : Type} {lab : Finset P → Option L}
    {go : L → Finset (P × SP.Col L) → Option P} {n : ℕ} {c : Config n} {t : Config n}
    {f : Fin n → Frame} {l : Fin n → Option L}
    {k : Fin 7} (hn : n ≤ 6) (hk : (k : ℕ) = n) (T : SP.Track lab go c t f l)
    {s₀ : ASt n (SP.Col L)} (hq : Quiet .start s₀) (hp : s₀.pos = c) (ev : ℕ → Ev n P) {s u : ℕ}
    (hE : AEpoch (arun (SP.rule lab go) f s₀ ev) ev s u)
    (hr : ∀ i, SP.rank ((arun (SP.rule lab go) f s₀ ev u).col i) =
      SP.rank ((arun (SP.rule lab go) f s₀ ev s).col i)) (i : Fin n) :
    (arun (SP.rule lab go) f s₀ ev u).col i = .fin := by
  classical
  set σ := arun (SP.rule lab go) f s₀ ev with hσ
  have I := SP.inv_run hn hk T hq hp ev
  have hc : ∀ m, s ≤ m → m ≤ u → ∀ i, SP.rank ((σ m).col i) = SP.rank ((σ s).col i) :=
    fun m h1 h2 i => le_antisymm ((SP.rank_run hn hk T hq hp ev h2 i).trans (hr i).le)
      (SP.rank_run hn hk T hq hp ev h1 i)
  -- every robot has a *Look* whose answer has the rank of its colour
  have hl : ∀ i, ∃ a, s ≤ a ∧ a ≤ u ∧
      SP.rank (out (SP.rule lab go) (f i) (σ a) i).1 = SP.rank ((σ s).col i) := by
    intro i
    obtain ⟨a, b, h1, h2, h3, ⟨h4, h5⟩, _, h6⟩ := hE.2 i
    obtain ⟨m, m1, m2, m3⟩ := SP.shows _ f s₀ ev h2 h4 h5 h6
    exact ⟨a, h1, by omega, by rw [← m3]; exact hc m (by omega) (by omega) i⟩
  have r0 : ∀ i, SP.rank ((σ s).col i) ≠ 0 := by
    intro i h0
    obtain ⟨a, h1, h2, h3⟩ := hl i
    have h4 : (σ a).col i = .start := by
      have := hc a h1 h2 i
      rw [h0] at this
      cases hx : (σ a).col i <;> rw [hx] at this <;> simp [SP.rank] at this ⊢
    rw [SP.out_start hn hk T (I a) h4, h0] at h3
    cases hx : l i <;> rw [hx] at h3 <;> simp [SP.rank, SP.lc] at h3
  have r2 : ∀ i, SP.rank ((σ s).col i) ≠ 2 := by
    intro i h0
    obtain ⟨a, h1, h2, h3⟩ := hl i
    have h4 : ∃ k, (σ a).col i = .gone k := by
      have := hc a h1 h2 i
      rw [h0] at this
      cases hx : (σ a).col i <;> rw [hx] at this <;> simp [SP.rank] at this ⊢
    obtain ⟨k', h4⟩ := h4
    unfold out at h3
    rw [h4, h0] at h3
    simp [SP.rule, SP.rank] at h3
  -- nobody waits
  have r1 : ∀ i a, l i = some a → SP.rank ((σ s).col i) ≠ 1 := by
    intro i x hx h0
    obtain ⟨a, h1, h2, h3⟩ := hl i
    have h4 : (σ a).col i = .wait k x ∧ (σ a).pos i = c i := by
      have h5 := hc a h1 h2 i
      rw [h0] at h5
      rcases I a i with h | h | h | h | h
      · rw [h.1] at h5; simp [SP.rank] at h5
      · rw [hx] at h; exact ⟨h.1, h.2.1⟩
      · rw [h.2.2.1] at h5; simp [SP.rank] at h5
      · rw [h.2.2.1] at h5; simp [SP.rank] at h5
      · rw [h.2.1] at h5; simp [SP.rank] at h5
    have hN : ¬ ∃ x ∈ lview (f i) (σ a).pos (σ a).col i, x.2 = .start := by
      rintro ⟨_, hy, h6⟩
      obtain ⟨j, _, rfl⟩ := SP.mem_lview.1 hy
      apply r0 j
      rw [← hc a h1 h2 j]
      simp only at h6
      rw [h6]; rfl
    have hg := T.live k (σ a).pos (σ a).col (fun j => by
      have h7 := hc a h1 h2 j
      rcases I a j with h | h | h | h | h
      · exact absurd (h7.symm.trans (by rw [h.1]; rfl)) (r0 j)
      · exact Or.inl ⟨h.1, h.2.1⟩
      · exact absurd (h7.symm.trans (by rw [h.2.2.1]; rfl)) (r2 j)
      · exact Or.inr ⟨h.2.1, h.2.2.1, h.2.2.2.1⟩
      · have := h.1 i
        rw [h4.1] at this
        exact this.elim) i x hx h4.2 h4.1
    unfold out at h3
    rw [h4.1, h0] at h3
    simp only [SP.rule] at h3
    rw [ite_eq_right hN] at h3
    cases h8 : go x (lview (f i) (σ a).pos (σ a).col i) with
    | none => exact hg h8
    | some v => rw [h8] at h3; simp [SP.rank] at h3
  have hD : ∀ m, s ≤ m → m ≤ u → SP.AllDone (σ m) := by
    intro m h1 h2 j
    have h7 := hc m h1 h2 j
    rcases I m j with h | h | h | h | h
    · exact absurd (h7.symm.trans (by rw [h.1]; rfl)) (r0 j)
    · cases hx : l j with
      | none => rw [h.1, hx]; trivial
      | some x => exact absurd (h7.symm.trans (by rw [h.1, hx]; rfl)) (r1 j x hx)
    · exact absurd (h7.symm.trans (by rw [h.2.2.1]; rfl)) (r2 j)
    · rw [h.2.2.1]; trivial
    · rw [h.2.1]; trivial
  obtain ⟨a, h1, h2, h3⟩ := hl i
  rw [SP.out_done hk T (I a) (hD a h1 h2) i, ← hr i] at h3
  cases hx : (σ u).col i <;> rw [hx] at h3 <;> simp [SP.rank] at h3 ⊢

/-- **A phase from labels and targets.** -/
theorem SP.solvable {L : Type} [Fintype L] (lab : Finset P → Option L)
    (go : L → Finset (P × SP.Col L) → Option P) {Pre : Cfg}
    (h : ∀ n, 3 ≤ n → ∀ c, Pre n c → n ≤ 6 ∧ ∀ f : Fin n → Frame, ∃ t l,
      SP.Track lab go c t f l ∧ IsRegularPolygon t) : Solvable Pre Regular := by
  classical
  let enc : SP.Col L → Fin 6 × Fin 7 × Option L := fun
    | .start => (0, 0, none)
    | .still k => (1, k, none)
    | .wait k a => (2, k, some a)
    | .gone k => (3, k, none)
    | .home k => (4, k, none)
    | .fin => (5, 0, none)
  have henc : Function.Injective enc := by
    intro x y hxy
    cases x <;> cases y <;> simp [enc] at hxy ⊢ <;> exact hxy
  refine ⟨SP.Col L, Fintype.ofInjective enc henc, SP.rule lab go, .start, .fin, 25,
    by simp, fun V => rfl, ?_, ?_⟩
  · intro n hn f s₀ ev hq hpre m i hi hv
    obtain ⟨hn6, H⟩ := h n hn _ hpre
    obtain ⟨t, l, T, hreg⟩ := H f
    let k : Fin 7 := ⟨n, by omega⟩
    have I := SP.inv_run (k := k) hn6 rfl T hq rfl ev m
    have hD : SP.AllDone (arun (SP.rule lab go) f s₀ ev m) := by
      rcases I i with h | h | h | h | h
      · rw [hi] at h; cases h.1
      · rw [hi] at h; cases hx : l i <;> rw [hx] at h <;> cases h.1
      · rw [hi] at h; cases h.2.2.1
      · rw [hi] at h; cases h.2.2.1
      · exact h.1
    have hp := I.done T hD
    refine ⟨fun j => ?_, by rw [hp]; exact hreg⟩
    have hj := hv j (by rw [hp]; exact T.vis1 i j)
    refine ⟨hj, ?_⟩
    rcases I j with h | h | h | h | h
    · rw [hj] at h; cases h.1
    · rw [hj] at h; cases hx : l j <;> rw [hx] at h <;> cases h.1
    · rw [hj] at h; cases h.2.2.1
    · rw [hj] at h; cases h.2.2.1
    · rw [h.2.2.1]; exact h.2.2.2
  · intro n hn f s₀ ev hq hpre s T' hE
    obtain ⟨hn6, H⟩ := h n hn _ hpre
    obtain ⟨t, l, T, _⟩ := H f
    let k : Fin 7 := ⟨n, by omega⟩
    set σ := arun (SP.rule lab go) f s₀ ev with hσ
    have mono := fun {m m' : ℕ} (h : m ≤ m') =>
      SP.rank_run (k := k) hn6 rfl T hq rfl ev h
    have key : ∀ (m s : ℕ), AEpochs σ ev m s T' → (∀ i, (σ T').col i = .fin) ∨
        m + ∑ i, SP.rank ((σ s).col i) ≤ ∑ i, SP.rank ((σ T').col i) := by
      intro m
      induction m with
      | zero =>
        intro s hs
        right
        rw [zero_add]
        exact Finset.sum_le_sum fun i _ => mono hs i
      | succ m ih =>
        rintro s ⟨u, hu, hr⟩
        rcases ih u hr with h1 | h1
        · exact Or.inl h1
        · by_cases he : ∀ i, SP.rank ((σ u).col i) = SP.rank ((σ s).col i)
          · left
            intro i
            have h2 := SP.epoch (k := k) hn6 rfl T hq rfl ev hu he i
            have h3 := mono hr.le i
            rw [h2] at h3
            cases hx : (σ T').col i <;> rw [← hσ, hx] at h3 <;> simp [SP.rank] at h3 ⊢
          · right
            push Not at he
            obtain ⟨i, hi⟩ := he
            have : ∑ i, SP.rank ((σ s).col i) < ∑ i, SP.rank ((σ u).col i) :=
              Finset.sum_lt_sum (fun i _ => mono hu.1 i)
                ⟨i, Finset.mem_univ _, lt_of_le_of_ne (mono hu.1 i) (Ne.symm hi)⟩
            omega
    rcases key 25 s hE with h1 | h1
    · exact h1
    · exfalso
      have : ∑ i, SP.rank ((σ T').col i) ≤ ∑ _i : Fin n, 4 :=
        Finset.sum_le_sum fun i _ => by cases (σ T').col i <;> simp [SP.rank]
      simp at this
      omega

/-! ## Part 2: similarities of the complex plane, and the choice of one plan per shape -/

/-- `g` is a **similarity** of ratio `ρ` of the complex plane. -/
def SP.Sim (ρ : ℝ) (g : ℂ → ℂ) : Prop :=
  ∃ a b : ℂ, ‖a‖ = ρ ∧ ((∀ z, g z = a * z + b) ∨ ∀ z, g z = a * starRingEnd ℂ z + b)

/-- A similarity `g` of ratio `ρ` scales distances: `‖g x - g y‖ = ρ * ‖x - y‖` for all
`x y : ℂ`, in both the orientation-preserving and the conjugating case of `SP.Sim`. -/
theorem SP.Sim.dist {ρ : ℝ} {g : ℂ → ℂ} (h : SP.Sim ρ g) (x y : ℂ) : ‖g x - g y‖ = ρ * ‖x - y‖ := by
  obtain ⟨a, b, ha, h | h⟩ := h
  · rw [h, h, ← ha, ← norm_mul]; congr 1; ring
  · rw [h, h, ← ha, ← Complex.norm_conj (x - y), ← norm_mul, map_sub]; congr 1; ring

/-- A similarity `g` of positive ratio `ρ` is injective: if `g x = g y`, then
`SP.Sim.dist` gives `ρ * ‖x - y‖ = 0`, and `0 < ρ` forces `x = y`. -/
theorem SP.Sim.inj {ρ : ℝ} (hρ : 0 < ρ) {g : ℂ → ℂ} (h : SP.Sim ρ g) : Function.Injective g := by
  intro x y hxy
  have := h.dist x y
  rw [hxy, sub_self, norm_zero] at this
  rcases mul_eq_zero.1 this.symm with h | h
  · exact absurd h hρ.ne'
  · exact sub_eq_zero.1 (norm_eq_zero.1 h)

/-- Composing a similarity `g` of ratio `ρ` after a similarity `h` of ratio `ρ'` gives a
similarity `g ∘ h` of ratio `ρ * ρ'`, whichever of the two forms each factor takes. -/
theorem SP.Sim.comp {ρ ρ' : ℝ} {g h : ℂ → ℂ} (hg : SP.Sim ρ g) (hh : SP.Sim ρ' h) :
    SP.Sim (ρ * ρ') (g ∘ h) := by
  obtain ⟨a, b, ha, hg | hg⟩ := hg <;> obtain ⟨a', b', ha', hh | hh⟩ := hh
  · exact ⟨a * a', a * b' + b, by rw [norm_mul, ha, ha'], Or.inl fun z => by
      simp only [Function.comp, hg, hh]; ring⟩
  · exact ⟨a * a', a * b' + b, by rw [norm_mul, ha, ha'], Or.inr fun z => by
      simp only [Function.comp, hg, hh]; ring⟩
  · exact ⟨a * starRingEnd ℂ a', a * starRingEnd ℂ b' + b,
      by rw [norm_mul, Complex.norm_conj, ha, ha'], Or.inr fun z => by
      simp only [Function.comp, hg, hh, map_add, map_mul]; ring⟩
  · exact ⟨a * starRingEnd ℂ a', a * starRingEnd ℂ b' + b,
      by rw [norm_mul, Complex.norm_conj, ha, ha'], Or.inl fun z => by
      simp only [Function.comp, hg, hh, map_add, map_mul, Complex.conj_conj]; ring⟩

/-- A similarity `g` of positive ratio `ρ` has a two-sided inverse `h` that is a similarity
of ratio `ρ⁻¹`: `h (g z) = z` and `g (h z) = z` for all `z : ℂ`. -/
theorem SP.Sim.inv {ρ : ℝ} (hρ : 0 < ρ) {g : ℂ → ℂ} (hg : SP.Sim ρ g) :
    ∃ h, SP.Sim ρ⁻¹ h ∧ (∀ z, h (g z) = z) ∧ ∀ z, g (h z) = z := by
  obtain ⟨a, b, ha, hg⟩ := hg
  have h0 : a ≠ 0 := by rintro rfl; rw [norm_zero] at ha; exact hρ.ne ha
  have h1 : starRingEnd ℂ a ≠ 0 := (map_ne_zero _).2 h0
  rcases hg with hg | hg
  · refine ⟨fun z => a⁻¹ * z + -(a⁻¹ * b), ⟨a⁻¹, _, by rw [norm_inv, ha], Or.inl fun _ => rfl⟩,
      fun z => ?_, fun z => ?_⟩
    · simp only [hg]; field_simp; ring
    · simp only [hg]; field_simp; ring
  · refine ⟨fun z => (starRingEnd ℂ a)⁻¹ * starRingEnd ℂ z + -((starRingEnd ℂ a)⁻¹ * starRingEnd ℂ b),
      ⟨(starRingEnd ℂ a)⁻¹, _, by rw [norm_inv, Complex.norm_conj, ha], Or.inr fun _ => rfl⟩,
      fun z => ?_, fun z => ?_⟩
    · simp only [hg, map_add, map_mul, Complex.conj_conj]; field_simp; ring
    · simp only [hg, map_add, map_mul, map_neg, map_inv₀, Complex.conj_conj]; field_simp; ring

/-- `S` is the set of vertices of a regular `n`-gon. -/
def SP.RegSet (n : ℕ) (S : Finset ℂ) : Prop :=
  ∃ o κ : ℂ, κ ≠ 0 ∧ ∀ z, z ∈ S ↔ (z - o) ^ n = κ

open Classical in
/-- The image of a regular `n`-gon under a similarity is a regular `n`-gon: if `S` is an
`SP.RegSet n` and `g` is an `SP.Sim ρ g` with `0 < ρ`, then `S.image g` is an `SP.RegSet n`,
with centre `g o` and constant `a ^ n * κ` (conjugated when `g` conjugates). -/
theorem SP.RegSet.image {n : ℕ} {S : Finset ℂ} (h : SP.RegSet n S) {ρ : ℝ} (hρ : 0 < ρ)
    {g : ℂ → ℂ} (hg : SP.Sim ρ g) : SP.RegSet n (S.image g) := by
  obtain ⟨o, κ, hκ, h⟩ := h
  obtain ⟨g', _, h1, h2⟩ := hg.inv hρ
  have hm : ∀ z, z ∈ S.image g ↔ (g' z - o) ^ n = κ := by
    intro z
    rw [← h, Finset.mem_image]
    exact ⟨by rintro ⟨x, hx, rfl⟩; rwa [h1], fun hz => ⟨_, hz, h2 z⟩⟩
  obtain ⟨a, b, ha, hg⟩ := hg
  have h0 : a ≠ 0 := by rintro rfl; rw [norm_zero] at ha; exact hρ.ne ha
  rcases hg with hg | hg
  · refine ⟨g o, a ^ n * κ, mul_ne_zero (pow_ne_zero _ h0) hκ, fun z => ?_⟩
    rw [hm]
    have : z - g o = a * (g' z - o) := by
      conv_lhs => rw [← h2 z]
      rw [hg, hg]; ring
    rw [this, mul_pow, mul_right_inj' (pow_ne_zero _ h0)]
  · refine ⟨g o, a ^ n * starRingEnd ℂ κ, mul_ne_zero (pow_ne_zero _ h0) ((map_ne_zero _).2 hκ),
      fun z => ?_⟩
    rw [hm]
    have : z - g o = a * starRingEnd ℂ (g' z - o) := by
      conv_lhs => rw [← h2 z]
      rw [hg, hg, map_sub]; ring
    rw [this, mul_pow, mul_right_inj' (pow_ne_zero _ h0), ← map_pow, (starRingEnd ℂ).injective.eq_iff]

open Classical in
/-- A **plan** for the start `S`: the landmarks `Λ` stay, `σ` gives the targets. Either everybody
stays, or there are two landmarks, every target is a combination of them with a coefficient of the
finite set `Ω`, and no target lies inside the disc of the start. -/
def SP.Q (Ω S Λ : Finset ℂ) (σ : ℂ → ℂ) : Prop :=
  SP.RegSet S.card (S.image σ) ∧ Set.InjOn σ S ∧ Λ ⊆ S ∧ (∀ x ∈ Λ, σ x = x) ∧
    (Λ = S ∨ (Λ.card = 2 ∧ (∀ u ∈ Λ, ∀ v ∈ Λ, u ≠ v → ∀ x ∈ S, ∃ w ∈ Ω, σ x = u + w * (v - u)) ∧
      ∃ (o : ℂ) (r : ℝ), (∀ x ∈ S, ‖x - o‖ = r) ∧ ∀ x ∈ S, r ≤ ‖σ x - o‖))

open Classical in
/-- The plan respects the symmetries of the start. -/
def SP.Inva (S Λ : Finset ℂ) (σ : ℂ → ℂ) : Prop :=
  ∀ ρ g, 0 < ρ → SP.Sim ρ g → S.image g = S → Λ.image g = Λ ∧ ∀ x ∈ S, σ (g x) = g (σ x)

/-- The start `S` has a plan that respects its symmetries. -/
def SP.Plan (Ω S : Finset ℂ) : Prop := ∃ Λ σ, SP.Q Ω S Λ σ ∧ SP.Inva S Λ σ

open Classical in
/-- Transporting a plan `SP.Q Ω S Λ σ` by a similarity `g` of positive ratio `ρ` gives a plan
for the image start `S.image g` with landmarks `Λ.image g` and target function `σ'`. The
coefficient set `Ω` is closed under conjugation (`hΩ`), so in the conjugating case of
`SP.Sim ρ g` the conjugated coefficients still lie in `Ω`; `hσ` says `σ'` is the image of `σ`
under `g` on points of `S`. -/
theorem SP.Q.image {Ω S Λ : Finset ℂ} {σ σ' : ℂ → ℂ} (hΩ : ∀ w ∈ Ω, starRingEnd ℂ w ∈ Ω)
    (h : SP.Q Ω S Λ σ) {ρ : ℝ} (hρ : 0 < ρ) {g : ℂ → ℂ} (hg : SP.Sim ρ g)
    (hσ : ∀ x ∈ S, σ' (g x) = g (σ x)) : SP.Q Ω (S.image g) (Λ.image g) σ' := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have hi := hg.inj hρ
  have him : (S.image g).image σ' = (S.image σ).image g := by
    rw [Finset.image_image, Finset.image_image]
    exact Finset.image_congr fun x hx => hσ x hx
  refine ⟨?_, ?_, Finset.image_subset_image h3, ?_, ?_⟩
  · rw [him, Finset.card_image_of_injective _ hi]; exact h1.image hρ hg
  · intro x hx y hy hxy
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hx hy
    obtain ⟨x, hx, rfl⟩ := hx
    obtain ⟨y, hy, rfl⟩ := hy
    rw [hσ x hx, hσ y hy] at hxy
    rw [h2 hx hy (hi hxy)]
  · intro x hx
    obtain ⟨x, hx', rfl⟩ := Finset.mem_image.1 hx; replace hx := hx'
    rw [hσ x (h3 hx), h4 x hx]
  · rcases h5 with h5 | ⟨h5, h6, o, r, h7, h8⟩
    · exact Or.inl (by rw [h5])
    · refine Or.inr ⟨by rw [Finset.card_image_of_injective _ hi, h5], ?_, g o, ρ * r, ?_, ?_⟩
      · intro u hu v hv huv x hx
        obtain ⟨u, hu', rfl⟩ := Finset.mem_image.1 hu; replace hu := hu'
        obtain ⟨v, hv', rfl⟩ := Finset.mem_image.1 hv; replace hv := hv'
        obtain ⟨x, hx', rfl⟩ := Finset.mem_image.1 hx; replace hx := hx'
        obtain ⟨w, hw, hx'⟩ := h6 u hu v hv (fun h => huv (by rw [h])) x hx
        rw [hσ x hx, hx']
        obtain ⟨a, b, _, hg | hg⟩ := hg
        · exact ⟨w, hw, by rw [hg, hg, hg]; ring⟩
        · exact ⟨_, hΩ w hw, by rw [hg, hg, hg]; simp only [map_add, map_mul, map_sub]; ring⟩
      · intro x hx
        obtain ⟨x, hx', rfl⟩ := Finset.mem_image.1 hx; replace hx := hx'
        rw [hg.dist, h7 x hx]
      · intro x hx
        obtain ⟨x, hx', rfl⟩ := Finset.mem_image.1 hx; replace hx := hx'
        rw [hσ x hx, hg.dist]
        exact mul_le_mul_of_nonneg_left (h8 x hx) hρ.le

open Classical in
/-- If `h` undoes `g` pointwise (`h (g z) = z` for all `z`), then applying `h` to the image
`S.image g` recovers `S`. -/
theorem SP.image_inv {g h : ℂ → ℂ} (hh : ∀ z, h (g z) = z) (S : Finset ℂ) :
    (S.image g).image h = S := by
  rw [Finset.image_image, show h ∘ g = id from funext hh, Finset.image_id]

open Classical in
/-- The plan of `S`, moved by a similarity. -/
theorem SP.Inva.move {S Λ : Finset ℂ} {σ : ℂ → ℂ} (hI : SP.Inva S Λ σ) {ρ ρ' : ℝ} (hρ : 0 < ρ)
    (hρ' : 0 < ρ') {g g' h' : ℂ → ℂ} (hg : SP.Sim ρ g) (hg' : SP.Sim ρ' g')
    (hh' : ∀ z, h' (g' z) = z) (hS : S.image g = S.image g') :
    Λ.image g = Λ.image g' ∧ ∀ x ∈ S, g' (σ (h' (g x))) = g (σ x) := by
  obtain ⟨k, hk, k1, k2⟩ := hg'.inv hρ'
  have hkh : ∀ x ∈ S, h' (g x) = k (g x) := by
    intro x hx
    have : g x ∈ S.image g' := hS ▸ Finset.mem_image_of_mem g hx
    obtain ⟨y, _, hy⟩ := Finset.mem_image.1 this
    rw [← hy, hh', k1]
  have h1 := hI (ρ'⁻¹ * ρ) (k ∘ g) (by positivity) (hk.comp hg)
    (by rw [← Finset.image_image, hS, SP.image_inv k1])
  constructor
  · conv_rhs => rw [← h1.1]
    rw [Finset.image_image]
    exact Finset.image_congr fun x _ => (k2 _).symm
  · intro x hx
    rw [hkh x hx]
    have := h1.2 x hx
    simp only [Function.comp] at this
    rw [this, k2]

open Classical in
/-- Transporting a symmetry-respecting plan `SP.Plan Ω S` by a similarity `g` of positive
ratio `ρ` gives a symmetry-respecting plan for `S.image g`, using the transported plan of
`SP.Q.image`. As there, `hΩ` closes the coefficient set `Ω` under conjugation. -/
theorem SP.Plan.image {Ω S : Finset ℂ} (hΩ : ∀ w ∈ Ω, starRingEnd ℂ w ∈ Ω) (h : SP.Plan Ω S)
    {ρ : ℝ} (hρ : 0 < ρ) {g : ℂ → ℂ} (hg : SP.Sim ρ g) : SP.Plan Ω (S.image g) := by
  obtain ⟨Λ, σ, hQ, hI⟩ := h
  obtain ⟨h, hh, h1, h2⟩ := hg.inv hρ
  refine ⟨Λ.image g, fun z => g (σ (h z)), hQ.image hΩ hρ hg fun x _ => by rw [h1], ?_⟩
  intro ρ' k hρ' hk hS
  have hm := hI.move (g := k ∘ g) (g' := g) (h' := h) (mul_pos hρ' hρ) hρ (hk.comp hg) hg h1
    (by rw [← Finset.image_image, hS])
  refine ⟨by rw [Finset.image_image]; exact hm.1, fun x hx => ?_⟩
  obtain ⟨x, hx', rfl⟩ := Finset.mem_image.1 hx; replace hx := hx'
  simp only [h1]
  exact hm.2 x hx

open Classical in
/-- **One plan per shape**: one function `F` gives every start that has a plan a plan, and it
commutes with the similarities. -/
theorem SP.choice (Ω : Finset ℂ) (hΩ : ∀ w ∈ Ω, starRingEnd ℂ w ∈ Ω) :
    ∃ F : Finset ℂ → Finset ℂ × (ℂ → ℂ), ∀ S, SP.Plan Ω S → ∃ Λ σ, SP.Q Ω S Λ σ ∧
      ∀ ρ g, 0 < ρ → SP.Sim ρ g → (F (S.image g)).1 = Λ.image g ∧
        ∀ x ∈ S, (F (S.image g)).2 (g x) = g (σ x) := by
  let E : Setoid (Finset ℂ) :=
    { r := fun S T => ∃ ρ g, 0 < ρ ∧ SP.Sim ρ g ∧ S.image g = T
      iseqv := by
        refine ⟨fun S => ⟨1, id, one_pos, ⟨1, 0, by simp, Or.inl fun z => by simp⟩, by simp⟩, ?_, ?_⟩
        · rintro S _ ⟨ρ, g, hρ, hg, rfl⟩
          obtain ⟨h, hh, h1, _⟩ := hg.inv hρ
          exact ⟨_, h, inv_pos.2 hρ, hh, SP.image_inv h1 S⟩
        · rintro S _ _ ⟨ρ, g, hρ, hg, rfl⟩ ⟨ρ', g', hρ', hg', rfl⟩
          exact ⟨_, _, mul_pos hρ' hρ, hg'.comp hg, by rw [Finset.image_image]⟩ }
  let rep : Finset ℂ → Finset ℂ := fun S => (Quotient.mk E S).out
  have hrep : ∀ S, ∃ (ρ : ℝ) (g h : ℂ → ℂ), 0 < ρ ∧ SP.Sim ρ g ∧ (∀ z, h (g z) = z) ∧ (rep S).image g = S := by
    intro S
    obtain ⟨ρ, g, hρ, hg, h⟩ : E.r (rep S) S := Quotient.exact (Quotient.out_eq (Quotient.mk E S))
    obtain ⟨k, _, h1, _⟩ := hg.inv hρ
    exact ⟨ρ, g, k, hρ, hg, h1, h⟩
  choose ρ₀ g₀ h₀ hρ₀ hg₀ hh₀ him₀ using hrep
  let pl : Finset ℂ → Finset ℂ × (ℂ → ℂ) := fun S₀ =>
    if h : SP.Plan Ω S₀ then (h.choose, h.choose_spec.choose) else (∅, id)
  refine ⟨fun S => ((pl (rep S)).1.image (g₀ S), fun z => g₀ S ((pl (rep S)).2 (h₀ S z))),
    fun S hS => ?_⟩
  have hS₀ : SP.Plan Ω (rep S) := by
    obtain ⟨k, hk, h1, _⟩ := (hg₀ S).inv (hρ₀ S)
    have := hS.image hΩ (inv_pos.2 (hρ₀ S)) hk
    rwa [← him₀ S, SP.image_inv h1] at this
  have hpl : pl (rep S) = (hS₀.choose, hS₀.choose_spec.choose) := dite_eq_left hS₀
  have hQ : SP.Q Ω (rep S) (pl (rep S)).1 (pl (rep S)).2 := by
    rw [hpl]; exact hS₀.choose_spec.choose_spec.1
  have hI : SP.Inva (rep S) (pl (rep S)).1 (pl (rep S)).2 := by
    rw [hpl]; exact hS₀.choose_spec.choose_spec.2
  refine ⟨(pl (rep S)).1.image (g₀ S), fun z => g₀ S ((pl (rep S)).2 (h₀ S z)), ?_, ?_⟩
  · have := hQ.image (σ' := fun z => g₀ S ((pl (rep S)).2 (h₀ S z))) hΩ (hρ₀ S) (hg₀ S)
      (fun x _ => by simp only [hh₀])
    rwa [him₀ S] at this
  · intro ρ g hρ hg
    have hr : rep (S.image g) = rep S := by
      have : Quotient.mk E (S.image g) = Quotient.mk E S :=
        (Quotient.sound (s := E) ⟨ρ, g, hρ, hg, rfl⟩ : Quotient.mk E S = Quotient.mk E (S.image g)).symm
      simp only [rep, this]
    have hm := hI.move (g := g ∘ g₀ S) (g' := g₀ (S.image g)) (h' := h₀ (S.image g))
      (mul_pos hρ (hρ₀ S)) (hρ₀ _) (hg.comp (hg₀ S)) (hg₀ _) (hh₀ _) (by
        rw [← Finset.image_image, him₀ S]
        have := him₀ (S.image g)
        rw [hr] at this
        exact this.symm)
    simp only [hr]
    refine ⟨by rw [Finset.image_image]; exact hm.1.symm, fun x hx => ?_⟩
    rw [← him₀ S] at hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
    rw [hh₀]
    exact hm.2 y hy

/-! ## Part 3: starts on the unit circle and their symmetries -/

/-- Membership in the translated `n`th roots of `κ`: `z` is one of the points `x + o` with
`x ^ n = κ` exactly when `(z - o) ^ n = κ`. Positivity `hn : 0 < n` is needed for the
characterisation of `Polynomial.nthRoots`. -/
theorem SP.nthRoots_mem {n : ℕ} (hn : 0 < n) {o κ z : ℂ} :
    z ∈ ((Polynomial.nthRoots n κ).toFinset.image fun x => x + o) ↔ (z - o) ^ n = κ := by
  simp only [Finset.mem_image, Multiset.mem_toFinset, Polynomial.mem_nthRoots hn]
  exact ⟨by rintro ⟨x, hx, rfl⟩; simpa using hx, fun h => ⟨_, h, by ring⟩⟩

/-- `n` points that solve `(z - o) ^ n = κ` are all the solutions. -/
theorem SP.regSet_of {n : ℕ} (hn : 0 < n) {T : Finset ℂ} {o κ : ℂ} (hκ : κ ≠ 0) (hT : T.card = n)
    (h : ∀ z ∈ T, (z - o) ^ n = κ) : SP.RegSet n T := by
  classical
  have h1 : T ⊆ (Polynomial.nthRoots n κ).toFinset.image fun x => x + o :=
    fun z hz => (SP.nthRoots_mem hn).2 (h z hz)
  have h2 : ((Polynomial.nthRoots n κ).toFinset.image fun x => x + o).card ≤ T.card := by
    rw [hT]
    exact Finset.card_image_le.trans
      ((Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots n κ))
  have h3 := Finset.eq_of_subset_of_card_le h1 h2
  exact ⟨o, κ, hκ, fun z => by rw [h3, SP.nthRoots_mem hn]⟩

/-- An injective map `g` sending every point of `S` back into `S` preserves `S` exactly:
`S.image g = S`. Injectivity prevents collisions that would shrink the image. -/
theorem SP.image_eq {S : Finset ℂ} {g : ℂ → ℂ} (hi : Function.Injective g) (h : ∀ x ∈ S, g x ∈ S) :
    (open Classical in S.image g) = S := by
  classical
  exact Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.2 h)
    (by rw [Finset.card_image_of_injective _ hi])

/-- A complex number of norm `1` is inverted by conjugation: `x * starRingEnd ℂ x = 1`. -/
theorem SP.conj_inv {x : ℂ} (h : ‖x‖ = 1) : x * starRingEnd ℂ x = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, h]; simp

/-- A complex number of norm `1` is nonzero, since `0` has norm `0`. -/
theorem SP.ne_zero {x : ℂ} (h : ‖x‖ = 1) : x ≠ 0 := by
  rintro rfl; simp at h

/-- A similarity that maps a start on the unit circle to itself fixes the centre. -/
theorem SP.unit_sim {S : Finset ℂ} (h3 : 3 ≤ S.card) (hS : ∀ x ∈ S, ‖x‖ = 1) {ρ : ℝ} (hρ : 0 < ρ)
    {g : ℂ → ℂ} (hg : SP.Sim ρ g) (him : ∀ x ∈ S, g x ∈ S) :
    ∃ ω : ℂ, ‖ω‖ = 1 ∧ ((∀ z, g z = ω * z) ∨ ∀ z, g z = ω * starRingEnd ℂ z) := by
  classical
  obtain ⟨x, hx, y, hy, z, hz, hxy, hxz, hyz⟩ := Finset.two_lt_card.1 h3
  obtain ⟨a, b, ha, hg⟩ := hg
  have h0 : a ≠ 0 := by rintro rfl; rw [norm_zero] at ha; exact hρ.ne ha
  -- three points of the unit circle on a line
  have line : ∀ q m : ℂ, (∀ x ∈ S, x * q + starRingEnd ℂ x * starRingEnd ℂ q = m) → q = 0 := by
    intro q m h
    have h1 : ∀ x ∈ S, q * x ^ 2 - m * x + starRingEnd ℂ q = 0 := by
      intro x hx
      linear_combination x * h x hx - starRingEnd ℂ q * SP.conj_inv (hS x hx)
    have h2 : q * (x + y) - m = 0 := by
      apply mul_left_cancel₀ (sub_ne_zero.2 hxy)
      linear_combination h1 x hx - h1 y hy
    have h3 : q * (x + z) - m = 0 := by
      apply mul_left_cancel₀ (sub_ne_zero.2 hxz)
      linear_combination h1 x hx - h1 z hz
    apply mul_right_cancel₀ (sub_ne_zero.2 hyz)
    linear_combination h2 - h3
  have hgn : ∀ x ∈ S, g x * starRingEnd ℂ (g x) = 1 := fun x hx => SP.conj_inv (hS _ (him x hx))
  have hb : b = 0 := by
    rcases hg with hg | hg
    · have := line (a * starRingEnd ℂ b) (1 - a * starRingEnd ℂ a - b * starRingEnd ℂ b) (by
        intro x hx
        have h1 := hgn x hx
        rw [hg] at h1
        simp only [map_add, map_mul, Complex.conj_conj] at h1 ⊢
        linear_combination h1 - a * starRingEnd ℂ a * SP.conj_inv (hS x hx))
      simpa [h0] using this
    · have := line (starRingEnd ℂ a * b) (1 - a * starRingEnd ℂ a - b * starRingEnd ℂ b) (by
        intro x hx
        have h1 := hgn x hx
        rw [hg] at h1
        simp only [map_add, map_mul, Complex.conj_conj] at h1 ⊢
        linear_combination h1 - a * starRingEnd ℂ a * SP.conj_inv (hS x hx))
      simpa [h0] using this
  subst hb
  have h1 := hS _ (him x hx)
  refine ⟨a, ?_, by simpa using hg⟩
  rcases hg with hg | hg
  · rwa [hg, add_zero, norm_mul, hS x hx, mul_one] at h1
  · rwa [hg, add_zero, norm_mul, Complex.norm_conj, hS x hx, mul_one] at h1

/-- Rotation by a unit complex number `ω` is a similarity of ratio `1`: `z ↦ ω * z`. -/
theorem SP.sim_rot {ω : ℂ} (h : ‖ω‖ = 1) : SP.Sim 1 fun z => ω * z :=
  ⟨ω, 0, h, Or.inl fun z => by simp⟩

/-- Reflection combined with rotation by a unit complex number `ω` is a similarity of
ratio `1`: `z ↦ ω * starRingEnd ℂ z`, the conjugating case of `SP.Sim`. -/
theorem SP.sim_refl {ω : ℂ} (h : ‖ω‖ = 1) : SP.Sim 1 fun z => ω * starRingEnd ℂ z :=
  ⟨ω, 0, h, Or.inr fun z => by simp⟩

/-- The order of a rotation that keeps `S` divides the number of points. -/
theorem SP.rot_pow {S : Finset ℂ} (hS : ∀ x ∈ S, ‖x‖ = 1) {ω : ℂ} (hω : ‖ω‖ = 1)
    (h : ∀ x ∈ S, ω * x ∈ S) : ω ^ S.card = 1 := by
  classical
  have hi := (SP.sim_rot hω).inj one_pos
  have h1 : ∏ x ∈ S, x = ∏ x ∈ S, ω * x := by
    conv_lhs => rw [← SP.image_eq hi h]
    rw [Finset.prod_image fun a _ b _ hab => hi hab]
  rw [Finset.prod_mul_distrib, Finset.prod_const] at h1
  have h2 : ∏ x ∈ S, x ≠ 0 := Finset.prod_ne_zero_iff.2 fun x hx => SP.ne_zero (hS x hx)
  exact mul_right_cancel₀ h2 (by rw [one_mul]; exact h1.symm)

/-- Iterating a rotation that preserves `S`: if `ω * x ∈ S` for every `x ∈ S`, then so does
`ω ^ k * x` for every iterate `k` and every `x ∈ S`. -/
theorem SP.rot_iter {S : Finset ℂ} {ω : ℂ} (h : ∀ x ∈ S, ω * x ∈ S) (k : ℕ) :
    ∀ x ∈ S, ω ^ k * x ∈ S := by
  induction k with
  | zero => simp
  | succ k ih => intro x hx; rw [pow_succ', mul_assoc]; exact h _ (ih x hx)

/-- The orbit of a point under a rotation of order `k`. -/
theorem SP.orbit_card {ω : ℂ} {k : ℕ} (h : IsPrimitiveRoot ω k) {p : ℂ} (hp : p ≠ 0) :
    (open Classical in (Finset.range k).image fun i => ω ^ i * p).card = k := by
  classical
  rw [Finset.card_image_of_injOn, Finset.card_range]
  intro i hi j hj hij
  simp only [Finset.coe_range, Set.mem_Iio] at hi hj
  exact h.pow_inj hi hj (mul_right_cancel₀ hp hij)

/-- A nonempty set `S` of unit-norm points preserved by a primitive `S.card`-th root of unity
`ω` is a regular `S.card`-gon (`SP.RegSet S.card S`): the orbit of any point of `S` under
`ω` already exhausts `S`. -/
theorem SP.prim_regular {S : Finset ℂ} (hS : ∀ x ∈ S, ‖x‖ = 1) (h0 : 0 < S.card) {ω : ℂ}
    (h : ∀ x ∈ S, ω * x ∈ S) (hp : IsPrimitiveRoot ω S.card) : SP.RegSet S.card S := by
  classical
  obtain ⟨p, hpS⟩ := Finset.card_pos.1 h0
  have hp0 := SP.ne_zero (hS p hpS)
  have h1 : (Finset.range S.card).image (fun i => ω ^ i * p) = S :=
    Finset.eq_of_subset_of_card_le
      (Finset.image_subset_iff.2 fun i _ => SP.rot_iter h i p hpS) (by rw [SP.orbit_card hp hp0])
  refine SP.regSet_of (o := 0) h0 (pow_ne_zero S.card hp0) rfl fun z hz => ?_
  rw [← h1] at hz
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hz
  rw [sub_zero, mul_pow, ← pow_mul, mul_comm i, pow_mul, hp.pow_eq_one, one_pow, one_mul]

open Classical in
/-- Every point of `S` goes to every other point by a symmetry of `S`. -/
def SP.Trans (S : Finset ℂ) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∃ g, SP.Sim 1 g ∧ S.image g = S ∧ g x = y

/-- Six points with a rotation of order three are all equivalent. -/
theorem SP.trans_three {S : Finset ℂ} (hS : ∀ x ∈ S, ‖x‖ = 1) (h6 : S.card = 6) {ω : ℂ}
    (hω : ‖ω‖ = 1) (h : ∀ x ∈ S, ω * x ∈ S) (hp : IsPrimitiveRoot ω 3) : SP.Trans S := by
  classical
  have hω3 := hp.pow_eq_one
  have hωc := SP.conj_inv hω
  intro x hx y hy
  by_cases hxy : ∃ i, ω ^ i * x = y
  · obtain ⟨i, hi⟩ := hxy
    have hs := SP.sim_rot (ω := ω ^ i) (by rw [norm_pow, hω, one_pow])
    exact ⟨_, hs, SP.image_eq (hs.inj one_pos) (SP.rot_iter h i), hi⟩
  · let O : ℂ → Finset ℂ := fun p => (Finset.range 3).image fun i => ω ^ i * p
    have hO : ∀ p ∈ S, (O p).card = 3 ∧ O p ⊆ S := fun p hp' =>
      ⟨SP.orbit_card hp (SP.ne_zero (hS p hp')),
        Finset.image_subset_iff.2 fun i _ => SP.rot_iter h i p hp'⟩
    have hd : Disjoint (O x) (O y) := by
      rw [Finset.disjoint_left]
      intro z h1 h2
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 h1
      obtain ⟨j, hj, hij⟩ := Finset.mem_image.1 h2
      have hj : j < 3 := Finset.mem_range.1 hj
      apply hxy
      refine ⟨3 - j + i, ?_⟩
      have h3 : ω ^ (3 - j) * ω ^ j = 1 := by rw [← pow_add, Nat.sub_add_cancel hj.le, hω3]
      rw [pow_add, mul_assoc, ← hij, ← mul_assoc, h3, one_mul]
    have hu : O x ∪ O y = S := Finset.eq_of_subset_of_card_le
      (Finset.union_subset (hO x hx).2 (hO y hy).2)
      (by rw [Finset.card_union_of_disjoint hd, (hO x hx).1, (hO y hy).1, h6])
    have hxc := SP.conj_inv (hS x hx)
    have hyc := SP.conj_inv (hS y hy)
    have hs := SP.sim_refl (ω := x * y) (by rw [norm_mul, hS x hx, hS y hy, one_mul])
    have hinv : ∀ i < 3, starRingEnd ℂ (ω ^ i) = ω ^ (3 - i) := by
      intro i hi
      have h3 : ω ^ (3 - i) * ω ^ i = 1 := by rw [← pow_add, Nat.sub_add_cancel hi.le, hω3]
      have h4 : ω ^ i * starRingEnd ℂ (ω ^ i) = 1 := by rw [map_pow, ← mul_pow, hωc, one_pow]
      calc starRingEnd ℂ (ω ^ i) = ω ^ (3 - i) * ω ^ i * starRingEnd ℂ (ω ^ i) := by rw [h3, one_mul]
        _ = ω ^ (3 - i) * (ω ^ i * starRingEnd ℂ (ω ^ i)) := by ring
        _ = _ := by rw [h4, mul_one]
    refine ⟨_, hs, SP.image_eq (hs.inj one_pos) fun z hz => ?_, ?_⟩
    · rw [← hu, Finset.mem_union] at hz
      rcases hz with hz | hz <;> obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hz <;>
        have hi := Finset.mem_range.1 hi
      · have := SP.rot_iter h (3 - i) y hy
        rw [map_mul, hinv i hi]
        convert this using 1
        linear_combination ω ^ (3 - i) * y * hxc
      · have := SP.rot_iter h (3 - i) x hx
        rw [map_mul, hinv i hi]
        convert this using 1
        linear_combination ω ^ (3 - i) * x * hyc
    · linear_combination y * hxc

open Classical in
/-- The starts of this phase that are not a rectangle. -/
def SP.Hyp (S : Finset ℂ) : Prop :=
  3 ≤ S.card ∧ S.card ≤ 6 ∧ (S.card = 4 → (∃ o, ∀ x ∈ S, 2 * o - x ∈ S) → SP.RegSet 4 S) ∧
    (5 ≤ S.card → ¬ SP.Trans S)

open Classical in
/-- The phase hypothesis `SP.Hyp` (cardinality `3 ≤ S.card ≤ 6`, four centrally symmetric
points forming a regular `4`-gon, and no transitive symmetry action for five or more points)
is preserved by a similarity `g` of positive ratio `ρ`. -/
theorem SP.Hyp.image {S : Finset ℂ} (h : SP.Hyp S) {ρ : ℝ} (hρ : 0 < ρ) {g : ℂ → ℂ}
    (hg : SP.Sim ρ g) : SP.Hyp (S.image g) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hc := Finset.card_image_of_injective S (hg.inj hρ)
  obtain ⟨k, hk, k1, k2⟩ := hg.inv hρ
  refine ⟨by rwa [hc], by rwa [hc], fun h => ?_, fun h => ?_⟩
  · rw [hc] at h
    rintro ⟨o, ho⟩
    refine (h3 h ⟨k o, fun x hx => ?_⟩).image hρ hg
    obtain ⟨y, hy, hy'⟩ := Finset.mem_image.1 (ho (g x) (Finset.mem_image_of_mem g hx))
    have : y = 2 * k o - x := by
      rw [← k1 y, hy', ← k1 x, k2]
      obtain ⟨a, b, _, hk | hk⟩ := hk
      · rw [hk, hk, hk]; ring
      · rw [hk, hk, hk, map_sub, map_mul, Complex.conj_ofNat]; ring
    rwa [← this]
  · rw [hc] at h
    intro hT
    apply h4 h
    intro x hx y hy
    obtain ⟨m, hm, hm1, hm2⟩ := hT (g x) (Finset.mem_image_of_mem g hx) (g y)
      (Finset.mem_image_of_mem g hy)
    refine ⟨k ∘ m ∘ g, ?_, ?_, ?_⟩
    · have := hk.comp (hm.comp hg)
      rwa [one_mul, inv_mul_cancel₀ hρ.ne'] at this
    · rw [← Finset.image_image, ← Finset.image_image, hm1, SP.image_inv k1]
    · simp only [Function.comp, hm2, k1]

/-- The rotations that keep a start: if it is not regular, there is at most the half-turn of six
points. -/
theorem SP.rotations {S : Finset ℂ} (hS : ∀ x ∈ S, ‖x‖ = 1) (H : SP.Hyp S)
    (hR : ¬ SP.RegSet S.card S) {ω : ℂ} (hω : ‖ω‖ = 1) (h : ∀ x ∈ S, ω * x ∈ S) (h1 : ω ≠ 1) :
    S.card = 6 ∧ ∀ x ∈ S, -x ∈ S := by
  obtain ⟨h3, h6, h4, h5⟩ := H
  have hd : orderOf ω ∣ S.card := orderOf_dvd_of_pow_eq_one (SP.rot_pow hS hω h)
  have hp := IsPrimitiveRoot.orderOf ω
  have hk1 : orderOf ω ≠ 1 := fun h => h1 (orderOf_eq_one_iff.1 h)
  have hkn : orderOf ω ≠ S.card := fun hk =>
    hR (SP.prim_regular hS (by omega) h (hk ▸ hp))
  have h2 : orderOf ω = 2 → ∀ x ∈ S, -x ∈ S := by
    intro hk x hx
    rw [hk] at hp
    have : ω = -1 := hp.eq_neg_one_of_two_right
    have := h x hx
    simp_all
  have hle := Nat.le_of_dvd (by omega) hd
  generalize hk : orderOf ω = k at *
  generalize hc : S.card = m at *
  have : (m = 4 ∧ k = 2) ∨ (m = 6 ∧ k = 2) ∨ (m = 6 ∧ k = 3) := by
    interval_cases m <;> interval_cases k <;> simp_all
  rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact absurd (h4 rfl ⟨0, fun x hx => by simpa using h2 rfl x hx⟩) hR
  · exact ⟨rfl, h2 rfl⟩
  · exact absurd (SP.trans_three hS hc hω h hp) (h5 (by norm_num))

/-! ## Part 4: the regular polygon on an edge -/

/-- The first root of unity. -/
noncomputable def SP.ze (n : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / n)

/-- Minus the centre of the regular `n`-gon with the edge from `0` to `1` on its left. -/
noncomputable def SP.ce (n : ℕ) : ℂ := 1 / (SP.ze n - 1)

/-- `SP.ze n = Complex.exp (2 * Real.pi * Complex.I / n)` is a primitive `n`th root of unity when `3 ≤ n`. The hypothesis `hn` gives `n ≠ 0`, so the exponent is the angle of a primitive root. -/
theorem SP.ze_prim {n : ℕ} (hn : 3 ≤ n) : IsPrimitiveRoot (SP.ze n) n :=
  Complex.isPrimitiveRoot_exp n (by omega)

/-- `SP.ze n ≠ 1` when `3 ≤ n`, since `SP.ze n` is a primitive `n`th root of unity for such `n` (via `SP.ze_prim`); hence `SP.ze n - 1 ≠ 0`. -/
theorem SP.ze_sub {n : ℕ} (hn : 3 ≤ n) : SP.ze n - 1 ≠ 0 :=
  sub_ne_zero.2 ((SP.ze_prim hn).ne_one (by omega))

/-- `SP.ce n = 1 / (SP.ze n - 1)` is nonzero when `3 ≤ n`, because the denominator is nonzero by `SP.ze_sub`. -/
theorem SP.ce_ne {n : ℕ} (hn : 3 ≤ n) : SP.ce n ≠ 0 := one_div_ne_zero (SP.ze_sub hn)

/-- With `SP.ce n = 1 / (SP.ze n - 1)`, one has `1 + SP.ce n = SP.ze n * SP.ce n` when `3 ≤ n`; this uses `SP.ze_sub hn` to clear the denominator. -/
theorem SP.ce_one {n : ℕ} (hn : 3 ≤ n) : 1 + SP.ce n = SP.ze n * SP.ce n := by
  have := SP.ze_sub hn
  unfold SP.ce; field_simp; ring

/-- `SP.ze n` has norm `1` when `3 ≤ n` (it is a primitive root of unity, via `SP.ze_prim`), so it is a unit whose inverse is its conjugate: `SP.ze n * starRingEnd ℂ (SP.ze n) = 1`. -/
theorem SP.ze_conj {n : ℕ} (hn : 3 ≤ n) : SP.ze n * starRingEnd ℂ (SP.ze n) = 1 :=
  SP.conj_inv ((SP.ze_prim hn).norm'_eq_one (by omega))

/-- The conjugate of `SP.ce n = 1 / (SP.ze n - 1)` is `-(1 + SP.ce n)` when `3 ≤ n`; this follows from `SP.ze_conj hn` and the fact that `starRingEnd ℂ (SP.ze n) - 1 ≠ 0` (from `SP.ze_sub hn`). -/
theorem SP.ce_conj {n : ℕ} (hn : 3 ≤ n) : starRingEnd ℂ (SP.ce n) = -(1 + SP.ce n) := by
  have h1 := SP.ze_sub hn
  have h2 : starRingEnd ℂ (SP.ze n) - 1 ≠ 0 := by
    have := (map_ne_zero (starRingEnd ℂ)).2 h1
    rwa [map_sub, map_one] at this
  have h3 := SP.ze_conj hn
  unfold SP.ce
  rw [map_div₀, map_sub, map_one]
  field_simp
  linear_combination h3

/-- The vertices of the regular `n`-gon with the edge from `0` to `1` on its left. -/
def SP.Vx (n : ℕ) (w : ℂ) : Prop := (w + SP.ce n) ^ n = SP.ce n ^ n

/-- A vertex `w` lies in the regular `n`-gon (`SP.Vx n w`, i.e. `(w + SP.ce n) ^ n = SP.ce n ^ n`) exactly when, for some `k < n`, it is the `k`th vertex from the centre: `w + SP.ce n = SP.ze n ^ k * SP.ce n`. The hypothesis `3 ≤ n` gives the primitivity of `SP.ze n` (`SP.ze_prim`) and the nonvanishing of `SP.ce n` (`SP.ce_ne`). -/
theorem SP.vx_iff {n : ℕ} (hn : 3 ≤ n) {w : ℂ} :
    SP.Vx n w ↔ ∃ k < n, w + SP.ce n = SP.ze n ^ k * SP.ce n := by
  have h0 := SP.ce_ne hn
  have : NeZero n := ⟨by omega⟩
  constructor
  · intro h
    obtain ⟨k, hk, h1⟩ := (SP.ze_prim hn).eq_pow_of_pow_eq_one (ξ := (w + SP.ce n) / SP.ce n)
      (by rw [div_pow, h, div_self (pow_ne_zero _ h0)])
    exact ⟨k, hk, by rw [h1, div_mul_cancel₀ _ h0]⟩
  · rintro ⟨k, _, h⟩
    rw [SP.Vx, h, mul_pow, ← pow_mul, mul_comm k, pow_mul, (SP.ze_prim hn).pow_eq_one, one_pow,
      one_mul]

/-- The vertex `0` is always in the regular `n`-gon (`SP.Vx n 0`), for every `n`: with `w = 0` the defining equation `(w + SP.ce n) ^ n = SP.ce n ^ n` is reflexivity. No hypothesis on `n` is needed. -/
theorem SP.vx_zero (n : ℕ) : SP.Vx n 0 := by simp [SP.Vx]

/-- The vertex `1` is in the regular `n`-gon (`SP.Vx n 1`) when `3 ≤ n`, taking `k = 1` in `SP.vx_iff` and using `SP.ce_one hn` to rewrite `SP.ze n * SP.ce n`. -/
theorem SP.vx_one {n : ℕ} (hn : 3 ≤ n) : SP.Vx n 1 :=
  (SP.vx_iff hn).2 ⟨1, by omega, by rw [pow_one, SP.ce_one hn]⟩

/-- The regular `n`-gon is symmetric under reflection in the axis through the edge `0`–`1`: if `SP.Vx n w` and `3 ≤ n`, then `SP.Vx n (1 - starRingEnd ℂ w)`. This uses `SP.ce_conj`, `SP.ce_one`, `SP.ze_conj` and `SP.ze_prim`. -/
theorem SP.vx_conj {n : ℕ} (hn : 3 ≤ n) {w : ℂ} (h : SP.Vx n w) : SP.Vx n (1 - starRingEnd ℂ w) := by
  have h1 : (1 - starRingEnd ℂ w) + SP.ce n = -1 * starRingEnd ℂ (w + SP.ce n) := by
    rw [map_add, SP.ce_conj hn]; ring
  have h2 : -1 * starRingEnd ℂ (SP.ce n) = SP.ze n * SP.ce n := by
    rw [SP.ce_conj hn, ← SP.ce_one hn]; ring
  rw [SP.Vx] at h ⊢
  rw [h1, mul_pow, ← map_pow, h, map_pow, ← mul_pow, h2, mul_pow, (SP.ze_prim hn).pow_eq_one, one_mul]

/-- At most one vertex is on the axis of the edge. -/
theorem SP.vx_axis {n : ℕ} (hn : 3 ≤ n) (h6 : n ≤ 6) {w w' : ℂ} (h : SP.Vx n w) (h' : SP.Vx n w')
    (hw : 1 - starRingEnd ℂ w = w) (hw' : 1 - starRingEnd ℂ w' = w') : w = w' := by
  have key : ∀ w, 1 - starRingEnd ℂ w = w → ∀ k, w + SP.ce n = SP.ze n ^ k * SP.ce n →
      SP.ze n ^ (2 * k) = SP.ze n ^ 1 := by
    intro w hw k hk
    have h1 : starRingEnd ℂ (w + SP.ce n) = -(w + SP.ce n) := by
      rw [map_add, SP.ce_conj hn]; linear_combination -hw
    rw [hk, map_mul, map_pow, SP.ce_conj hn, SP.ce_one hn] at h1
    have h3 : SP.ze n ^ k * starRingEnd ℂ (SP.ze n) ^ k = 1 := by
      rw [← mul_pow, SP.ze_conj hn, one_pow]
    apply mul_right_cancel₀ (SP.ce_ne hn)
    rw [pow_one, two_mul, pow_add]
    linear_combination SP.ze n ^ k * h1 + SP.ze n * SP.ce n * h3
  obtain ⟨k, hk, h1⟩ := (SP.vx_iff hn).1 h
  obtain ⟨k', hk', h1'⟩ := (SP.vx_iff hn).1 h'
  have h2 := key w hw k h1
  have h2' := key w' hw' k' h1'
  have hmod : ∀ m, SP.ze n ^ m = SP.ze n ^ (m % n) := by
    intro m
    conv_lhs => rw [← Nat.div_add_mod m n, pow_add, pow_mul, (SP.ze_prim hn).pow_eq_one, one_pow,
      one_mul]
  have hn0 : 0 < n := by omega
  rw [hmod (2 * _), hmod 1] at h2 h2'
  replace h2 := (SP.ze_prim hn).pow_inj (Nat.mod_lt _ hn0) (Nat.mod_lt _ hn0) h2
  replace h2' := (SP.ze_prim hn).pow_inj (Nat.mod_lt _ hn0) (Nat.mod_lt _ hn0) h2'
  have : k = k' := by
    interval_cases n <;> omega
  subst this
  exact add_right_cancel (h1.trans h1'.symm)

/-- Euler's formula at double angle: `Complex.exp (2 * x * Complex.I) - 1` factors as `2 * Complex.I * Real.sin x * (Real.cos x + Real.sin x * Complex.I)`, using `Complex.exp (2 * x * Complex.I) = (Real.cos x + Real.sin x * Complex.I) ^ 2` and `Real.cos_sq_add_sin_sq x`. -/
theorem SP.exp_two (x : ℝ) : Complex.exp (2 * x * Complex.I) - 1 =
    2 * Complex.I * Real.sin x * (Real.cos x + Real.sin x * Complex.I) := by
  have h1 : Complex.exp (2 * x * Complex.I) = (Real.cos x + Real.sin x * Complex.I) ^ 2 := by
    rw [Complex.ofReal_cos, Complex.ofReal_sin, ← Complex.exp_mul_I, ← Complex.exp_nat_mul]
    congr 1; push_cast; ring
  have h2 : ((Real.cos x : ℂ)) ^ 2 + (Real.sin x : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq x
  rw [h1]
  linear_combination h2 - (Real.sin x : ℂ) ^ 2 * Complex.I_sq

/-- The vertices are on the left of the edge and outside the disc over the edge. -/
theorem SP.vx_out {n : ℕ} (hn : 3 ≤ n) {w : ℂ} (h : SP.Vx n w) :
    0 ≤ w.im ∧ w.re ≤ w.re ^ 2 + w.im ^ 2 := by
  obtain ⟨k, hk, h⟩ := (SP.vx_iff hn).1 h
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · have : w = 0 := by simpa using h
    simp [this]
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk0
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  set φ : ℝ := Real.pi / n with hφ
  have hφ0 : 0 < φ := div_pos Real.pi_pos hn0
  have hφn : n * φ = Real.pi := by rw [hφ]; field_simp
  have hφ2 : φ ≤ Real.pi / 2 := by nlinarith
  have hz : SP.ze n = Complex.exp (2 * φ * Complex.I) := by
    unfold SP.ze; congr 1; rw [hφ]; push_cast; ring
  have hzk : SP.ze n ^ (j + 1) = Complex.exp (2 * ((j * φ + φ : ℝ) : ℂ) * Complex.I) := by
    rw [hz, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hj : (j : ℝ) + 1 ≤ n := by exact_mod_cast hk.le
  have hm0 : 0 ≤ j * φ := by positivity
  have hm1 : j * φ + φ ≤ Real.pi := by nlinarith
  have hw : w * (SP.ze n - 1) = SP.ze n ^ (j + 1) - 1 := by
    have h1 := SP.ze_sub hn
    have h2 : SP.ce n * (SP.ze n - 1) = 1 := by unfold SP.ce; field_simp
    linear_combination (SP.ze n - 1) * h + (SP.ze n ^ (j + 1) - 1) * h2
  have hB : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi hφ0 (by linarith [Real.pi_pos])
  have hA : 0 ≤ Real.sin (j * φ + φ) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) hm1
  have hS : 0 ≤ Real.sin (j * φ) := Real.sin_nonneg_of_nonneg_of_le_pi hm0 (by linarith)
  have hC : 0 ≤ Real.cos φ := Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) hφ2
  have hAe := Real.sin_add (j * φ) φ
  have hCe := Real.cos_add (j * φ) φ
  rw [hzk, hz, SP.exp_two, SP.exp_two] at hw
  set A := Real.sin (j * φ + φ)
  set B := Real.sin φ
  set S := Real.sin (j * φ)
  set C := Real.cos φ
  set D := Real.cos (j * φ)
  have hBC : C ^ 2 + B ^ 2 = 1 := Real.cos_sq_add_sin_sq φ
  have hSD : D ^ 2 + S ^ 2 = 1 := Real.cos_sq_add_sin_sq (j * φ)
  have hw2 : w * B = A * (D + S * Complex.I) := by
    have h1 : ((C : ℂ) + B * Complex.I) * (C - B * Complex.I) = 1 := by
      have : ((C : ℂ)) ^ 2 + (B : ℂ) ^ 2 = 1 := by exact_mod_cast hBC
      linear_combination this - (B : ℂ) ^ 2 * Complex.I_sq
    have hCe' : ((Real.cos (j * φ + φ) : ℝ) : ℂ) = D * C - S * B := by rw [hCe]; push_cast; ring
    have hAe' : (A : ℂ) = S * C + D * B := by rw [hAe]; push_cast; ring
    have h2 : ((Real.cos (j * φ + φ) : ℝ) : ℂ) + A * Complex.I =
        (D + S * Complex.I) * (C + B * Complex.I) := by
      rw [hCe', hAe']; linear_combination -(S : ℂ) * B * Complex.I_sq
    rw [h2] at hw
    have hI : (2 * Complex.I) ≠ 0 := by simp
    apply mul_left_cancel₀ hI
    linear_combination (C - B * Complex.I) * hw +
      (2 * Complex.I * A * (D + S * Complex.I) - 2 * Complex.I * w * B) * h1
  have hre : w.re * B = A * D := by simpa using congrArg Complex.re hw2
  have him : w.im * B = A * S := by simpa using congrArg Complex.im hw2
  constructor
  · by_contra hc
    push Not at hc
    nlinarith [mul_nonneg hA hS, mul_pos_of_neg_of_neg hc (neg_neg_of_pos hB)]
  · have h1 : (w.re ^ 2 + w.im ^ 2) * B ^ 2 = A ^ 2 := by
      calc _ = (w.re * B) ^ 2 + (w.im * B) ^ 2 := by ring
        _ = A ^ 2 * (D ^ 2 + S ^ 2) := by rw [hre, him]; ring
        _ = A ^ 2 := by rw [hSD, mul_one]
    have h2 : w.re * B ^ 2 ≤ A ^ 2 := by
      have : w.re * B ^ 2 = A * (D * B) := by rw [pow_two, ← mul_assoc, hre]; ring
      rw [this, pow_two]
      exact mul_le_mul_of_nonneg_left (by rw [hAe]; nlinarith [mul_nonneg hS hC]) hA
    exact le_of_mul_le_mul_right (by rw [h1]; exact h2) (pow_pos hB 2)

/-- The coefficients of all targets. -/
theorem SP.exists_Omega : ∃ Ω : Finset ℂ, (∀ w ∈ Ω, starRingEnd ℂ w ∈ Ω) ∧ (∀ w ∈ Ω, 1 - w ∈ Ω) ∧
    (∀ n, 3 ≤ n → n ≤ 6 → ∀ w, SP.Vx n w → w ∈ Ω) ∧
    ∀ n, 3 ≤ n → n ≤ 6 → Even n → ∀ w : ℂ, (1 - 2 * w) ^ n = 1 → w ∈ Ω := by
  classical
  let U : Set ℂ := {w | ∃ n ∈ Finset.Icc 3 6, SP.Vx n w ∨ SP.Vx n (starRingEnd ℂ w) ∨
    (Even n ∧ (1 - 2 * w) ^ n = 1)}
  have f1 : ∀ n, 3 ≤ n → {w | SP.Vx n w}.Finite := by
    intro n hn
    refine Set.Finite.subset ((Polynomial.nthRoots n (SP.ce n ^ n)).toFinset.image
      fun x => x + (-SP.ce n)).finite_toSet fun w hw => ?_
    rw [Finset.mem_coe, SP.nthRoots_mem (by omega), sub_neg_eq_add]
    exact hw
  have f3 : ∀ n, 3 ≤ n → {w : ℂ | (1 - 2 * w) ^ n = 1}.Finite := by
    intro n hn
    refine Set.Finite.subset (((Polynomial.nthRoots n (1 : ℂ)).toFinset.image
      fun x => x + 0).image fun x => (1 - x) / 2).finite_toSet fun w hw => ?_
    rw [Finset.mem_coe, Finset.mem_image]
    exact ⟨1 - 2 * w, (SP.nthRoots_mem (by omega)).2 (by rw [sub_zero]; exact hw), by ring⟩
  have hU : U.Finite := by
    have : U = ⋃ n ∈ Finset.Icc 3 6, {w | SP.Vx n w ∨ SP.Vx n (starRingEnd ℂ w) ∨
        (Even n ∧ (1 - 2 * w) ^ n = 1)} := by ext w; simp [U]
    rw [this]
    refine Set.Finite.biUnion (Finset.finite_toSet _) fun n hn => ?_
    have hn : 3 ≤ n := (Finset.mem_Icc.1 hn).1
    refine ((f1 n hn).union (((f1 n hn).preimage (f := starRingEnd ℂ)
      (starRingEnd ℂ).injective.injOn).union (f3 n hn))).subset ?_
    rintro w (h | h | h)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h.2)
  have hm : ∀ w, w ∈ hU.toFinset ↔ w ∈ U := fun w => hU.mem_toFinset
  refine ⟨hU.toFinset, fun w hw => ?_, fun w hw => ?_, fun n h3 h6 w hw => ?_,
    fun n h3 h6 he w hw => ?_⟩
  · rw [hm] at hw ⊢
    obtain ⟨n, hn, h | h | ⟨h, h'⟩⟩ := hw
    · exact ⟨n, hn, Or.inr (Or.inl (by rwa [Complex.conj_conj]))⟩
    · exact ⟨n, hn, Or.inl h⟩
    · refine ⟨n, hn, Or.inr (Or.inr ⟨h, ?_⟩)⟩
      have := congrArg (starRingEnd ℂ) h'
      simpa [Complex.conj_ofNat] using this
  · rw [hm] at hw ⊢
    obtain ⟨n, hn, h | h | ⟨h, h'⟩⟩ := hw
    · refine ⟨n, hn, Or.inr (Or.inl ?_)⟩
      rw [map_sub, map_one]
      exact SP.vx_conj (Finset.mem_Icc.1 hn).1 h
    · refine ⟨n, hn, Or.inl ?_⟩
      have := SP.vx_conj (Finset.mem_Icc.1 hn).1 h
      rwa [Complex.conj_conj] at this
    · refine ⟨n, hn, Or.inr (Or.inr ⟨h, ?_⟩)⟩
      rw [show 1 - 2 * (1 - w) = -(1 - 2 * w) by ring, h.neg_pow, h']
  · exact (hm w).2 ⟨n, Finset.mem_Icc.2 ⟨h3, h6⟩, Or.inl hw⟩
  · exact (hm w).2 ⟨n, Finset.mem_Icc.2 ⟨h3, h6⟩, Or.inr (Or.inr ⟨he, hw⟩)⟩

/-- **The regular polygon on an edge** of a start on the unit circle, on the side that does not
hold the centre. -/
theorem SP.edge {n : ℕ} (hn : 3 ≤ n) {u v : ℂ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (huv : u ≠ v) (hx : u.re * v.im - u.im * v.re ≤ 0) :
    ∃ T : Finset ℂ, T.card = n ∧ SP.RegSet n T ∧ u ∈ T ∧ v ∈ T ∧ (∀ z ∈ T, 1 ≤ ‖z‖) ∧
      ∀ z, z ∈ T ↔ ∃ w, SP.Vx n w ∧ z = u + w * (v - u) := by
  classical
  have hd : v - u ≠ 0 := sub_ne_zero.2 huv.symm
  have hc := SP.ce_ne hn
  let T : Finset ℂ := (Finset.range n).image fun k =>
    u + (SP.ze n ^ k * SP.ce n - SP.ce n) * (v - u)
  have hm : ∀ z, z ∈ T ↔ ∃ w, SP.Vx n w ∧ z = u + w * (v - u) := by
    intro z
    simp only [T, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨k, hk, rfl⟩
      exact ⟨_, (SP.vx_iff hn).2 ⟨k, hk, by ring⟩, rfl⟩
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨k, hk, h⟩ := (SP.vx_iff hn).1 hw
      exact ⟨k, hk, by rw [← h]; ring⟩
  have hT : T.card = n := by
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro i hi j hj hij
    simp only [Finset.coe_range, Set.mem_Iio] at hi hj
    have h1 := mul_right_cancel₀ hd (add_left_cancel hij)
    exact (SP.ze_prim hn).pow_inj hi hj (mul_right_cancel₀ hc (sub_left_inj.1 h1))
  refine ⟨T, hT, ?_, (hm _).2 ⟨0, SP.vx_zero n, by ring⟩, (hm _).2 ⟨1, SP.vx_one hn, by ring⟩,
    fun z hz => ?_, hm⟩
  · refine SP.regSet_of (o := u - SP.ce n * (v - u)) (κ := (SP.ce n * (v - u)) ^ n) (by omega)
      (pow_ne_zero _ (mul_ne_zero hc hd)) hT fun z hz => ?_
    obtain ⟨w, hw, rfl⟩ := (hm z).1 hz
    rw [SP.Vx] at hw
    rw [mul_pow, ← hw, ← mul_pow]; congr 1; ring
  · obtain ⟨w, hw, rfl⟩ := (hm z).1 hz
    obtain ⟨h1, h2⟩ := SP.vx_out hn hw
    have hu' : u.re ^ 2 + u.im ^ 2 = 1 := by
      have := Complex.sq_norm u; rw [hu, Complex.normSq_apply] at this; linarith
    have hv' : v.re ^ 2 + v.im ^ 2 = 1 := by
      have := Complex.sq_norm v; rw [hv, Complex.normSq_apply] at this; linarith
    have h3 : 1 ≤ ‖u + w * (v - u)‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.sub_re,
        Complex.sub_im]
      have h4 : 0 ≤ (w.re ^ 2 + w.im ^ 2 - w.re) * ((v.re - u.re) ^ 2 + (v.im - u.im) ^ 2) :=
        mul_nonneg (by linarith) (by positivity)
      have h5 : 0 ≤ w.im * -(u.re * v.im - u.im * v.re) := mul_nonneg h1 (by linarith)
      nlinarith [h4, h5, hu', hv']
    exact (one_le_sq_iff₀ (norm_nonneg _)).1 h3

/-! ## Part 5: every start that is not a rectangle has a plan -/

/-- An injection that fixes a given common part. -/
theorem SP.inject {A B M : Finset ℂ} (h : A.card ≤ B.card) (hA : M ⊆ A) (hB : M ⊆ B) :
    ∃ h : ℂ → ℂ, (∀ x ∈ A, h x ∈ B) ∧ Set.InjOn h A ∧ ∀ x ∈ M, h x = x := by
  classical
  have h1 : (A \ M).card ≤ (B \ M).card := by
    rw [Finset.card_sdiff_of_subset hA, Finset.card_sdiff_of_subset hB]; omega
  obtain ⟨e⟩ : Nonempty (↥(A \ M) ↪ ↥(B \ M)) :=
    Function.Embedding.nonempty_of_card_le (by simpa using h1)
  let f : ℂ → ℂ := fun x => if hx : x ∈ A \ M then e ⟨x, hx⟩ else x
  have f1 : ∀ x (hx : x ∈ A \ M), f x = e ⟨x, hx⟩ := fun x hx => dite_eq_left hx
  have f2 : ∀ x ∈ M, f x = x := fun x hx =>
    dite_eq_right (fun h => (Finset.mem_sdiff.1 h).2 hx)
  have f3 : ∀ x (hx : x ∈ A \ M), f x ∈ B \ M := fun x hx => by rw [f1 x hx]; exact (e _).2
  have hs : ∀ x ∈ A, x ∈ M ∨ x ∈ A \ M := fun x hx => by
    by_cases hM : x ∈ M
    · exact Or.inl hM
    · exact Or.inr (Finset.mem_sdiff.2 ⟨hx, hM⟩)
  refine ⟨f, fun x hx => ?_, fun x hx y hy hxy => ?_, f2⟩
  · rcases hs x hx with h | h
    · rw [f2 x h]; exact hB h
    · exact (Finset.mem_sdiff.1 (f3 x h)).1
  · rcases hs x hx with h | h <;> rcases hs y hy with h' | h'
    · rwa [f2 x h, f2 y h'] at hxy
    · rw [f2 x h] at hxy
      exact absurd (hxy ▸ h) (Finset.mem_sdiff.1 (f3 y h')).2
    · rw [f2 y h'] at hxy
      exact absurd (hxy ▸ h') (Finset.mem_sdiff.1 (f3 x h)).2
    · rw [f1 x h, f1 y h'] at hxy
      exact congrArg Subtype.val (e.injective (Subtype.ext hxy))

/-- A start `S` that is already regular (`SP.RegSet S.card S`) has a plan `SP.Plan Ω S` for every coefficient set `Ω`: take all of `S` as landmarks and the identity map `σ = id`, which satisfies `SP.Q Ω S S id` and `SP.Inva S S id` by reflexivity. The hypothesis `h` is the only requirement; no closure condition on `Ω` is needed. -/
theorem SP.plan_regular (Ω : Finset ℂ) {S : Finset ℂ} (h : SP.RegSet S.card S) : SP.Plan Ω S := by
  classical
  exact ⟨S, id, ⟨by rwa [Finset.image_id], Set.injOn_id _, subset_rfl, fun _ _ => rfl, Or.inl rfl⟩,
    fun _ _ _ _ h => ⟨h, fun _ _ => rfl⟩⟩

open Classical in
/-- A plan with two landmarks. -/
theorem SP.plan_pair {Ω S T : Finset ℂ} (hΩ : ∀ w ∈ Ω, 1 - w ∈ Ω) (hS : ∀ x ∈ S, ‖x‖ = 1) {u v : ℂ}
    (hu : u ∈ S) (hv : v ∈ S) (huv : u ≠ v) {σ : ℂ → ℂ} (hTc : T.card = S.card)
    (hT : SP.RegSet S.card T) (hm : ∀ x ∈ S, σ x ∈ T) (hi : Set.InjOn σ S) (hσu : σ u = u)
    (hσv : σ v = v) (h1 : ∀ z ∈ T, 1 ≤ ‖z‖) (hw : ∀ z ∈ T, ∃ w ∈ Ω, z = u + w * (v - u))
    (hI : SP.Inva S {u, v} σ) : SP.Plan Ω S := by
  have him : S.image σ = T := Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.2 hm)
    (by rw [Finset.card_image_of_injOn hi, hTc])
  refine ⟨{u, v}, σ, ⟨by rwa [him], hi, ?_, ?_, Or.inr ⟨Finset.card_pair huv, ?_, 0, 1, ?_, ?_⟩⟩, hI⟩
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  · intro a ha b hb hab x hx
    obtain ⟨w, hwΩ, h⟩ := hw _ (hm x hx)
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact absurd rfl hab
    · exact ⟨w, hwΩ, h⟩
    · exact ⟨1 - w, hΩ w hwΩ, by rw [h]; ring⟩
    · exact absurd rfl hab
  · intro x hx; rw [sub_zero]; exact hS x hx
  · intro x hx; rw [sub_zero]; exact h1 _ (hm x hx)

open Classical in
/-- No symmetry: any two robots are the landmarks. -/
theorem SP.plan_trivial {Ω S : Finset ℂ} (hΩ : ∀ w ∈ Ω, 1 - w ∈ Ω)
    (hΩ' : ∀ n, 3 ≤ n → n ≤ 6 → ∀ w, SP.Vx n w → w ∈ Ω) (hS : ∀ x ∈ S, ‖x‖ = 1)
    (h3 : 3 ≤ S.card) (h6 : S.card ≤ 6)
    (hg : ∀ ρ g, 0 < ρ → SP.Sim ρ g → S.image g = S → ∀ z, g z = z) : SP.Plan Ω S := by
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 (by omega : 1 < S.card)
  obtain ⟨u, hu, v, hv, huv, hx⟩ : ∃ u ∈ S, ∃ v ∈ S, u ≠ v ∧ u.re * v.im - u.im * v.re ≤ 0 := by
    rcases le_total (a.re * b.im - a.im * b.re) 0 with h | h
    · exact ⟨a, ha, b, hb, hab, h⟩
    · exact ⟨b, hb, a, ha, hab.symm, by linarith⟩
  obtain ⟨T, hTc, hT, huT, hvT, h1, hm⟩ := SP.edge h3 (hS u hu) (hS v hv) huv hx
  have hs : ∀ X : Finset ℂ, u ∈ X → v ∈ X → ({u, v} : Finset ℂ) ⊆ X := by
    intro X h1 h2 x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  obtain ⟨σ, s1, s2, s3⟩ := SP.inject hTc.ge (hs S hu hv) (hs T huT hvT)
  refine SP.plan_pair hΩ hS hu hv huv hTc hT s1 s2 (s3 u (by simp)) (s3 v (by simp)) h1
    (fun z hz => ?_) ?_
  · obtain ⟨w, hw, h⟩ := (hm z).1 hz
    exact ⟨w, hΩ' _ h3 h6 w hw, h⟩
  · intro ρ g hρ hsim him
    have := hg ρ g hρ hsim him
    have hid : g = id := funext this
    subst hid
    exact ⟨Finset.image_id, fun _ _ => rfl⟩

/-- The two halves of a set that is symmetric to the real axis. -/
theorem SP.halves {S : Finset ℂ} (hc : ∀ x ∈ S, starRingEnd ℂ x ∈ S) :
    S.card = 2 * (S.filter fun z => 0 < z.im).card + (S.filter fun z => z.im = 0).card ∧
      (S.filter fun z => z.im < 0).card = (S.filter fun z => 0 < z.im).card := by
  classical
  have h1 : (S.filter fun z => z.im < 0).card = (S.filter fun z => 0 < z.im).card := by
    apply Finset.card_bij (fun z _ => starRingEnd ℂ z)
    · intro z hz
      simp only [Finset.mem_filter] at hz ⊢
      exact ⟨hc z hz.1, by simpa using hz.2⟩
    · intro a _ b _ h; exact (starRingEnd ℂ).injective h
    · intro z hz
      simp only [Finset.mem_filter] at hz
      exact ⟨starRingEnd ℂ z, by simpa using ⟨hc z hz.1, hz.2⟩, Complex.conj_conj z⟩
  refine ⟨?_, h1⟩
  have h2 : S = (S.filter fun z => 0 < z.im) ∪ (S.filter fun z => z.im < 0) ∪
      (S.filter fun z => z.im = 0) := by
    ext z
    simp only [Finset.mem_union, Finset.mem_filter]
    rcases lt_trichotomy z.im 0 with h | h | h
    · simp [h, h.ne, not_lt.2 h.le]
    · simp [h]
    · simp [h, h.ne', not_lt.2 h.le]
  have d1 : Disjoint (S.filter fun z => 0 < z.im) (S.filter fun z => z.im < 0) := by
    rw [Finset.disjoint_left]; intro z h h'
    simp only [Finset.mem_filter] at h h'; linarith [h.2, h'.2]
  have d2 : Disjoint ((S.filter fun z => 0 < z.im) ∪ (S.filter fun z => z.im < 0))
      (S.filter fun z => z.im = 0) := by
    rw [Finset.disjoint_left]; intro z h h'
    simp only [Finset.mem_filter, Finset.mem_union] at h h'
    rcases h with h | h <;> linarith [h.2, h'.2]
  conv_lhs => rw [h2]
  rw [Finset.card_union_of_disjoint d2, Finset.card_union_of_disjoint d1, h1]; ring

open Classical in
/-- One reflection, with at most one robot on its axis: a mirror pair is the pair of landmarks. -/
theorem SP.plan_mirror {Ω S : Finset ℂ} (hΩ : ∀ w ∈ Ω, 1 - w ∈ Ω)
    (hΩ' : ∀ n, 3 ≤ n → n ≤ 6 → ∀ w, SP.Vx n w → w ∈ Ω) (hS : ∀ x ∈ S, ‖x‖ = 1)
    (h3 : 3 ≤ S.card) (h6 : S.card ≤ 6) (hc : ∀ x ∈ S, starRingEnd ℂ x ∈ S)
    (hr : (S.filter fun z => z.im = 0).card ≤ 1)
    (hg : ∀ ρ g, 0 < ρ → SP.Sim ρ g → S.image g = S →
      (∀ z, g z = z) ∨ ∀ z, g z = starRingEnd ℂ z) : SP.Plan Ω S := by
  have hSh := (SP.halves hc).1
  obtain ⟨p, hp⟩ := Finset.card_pos.1 (by omega : 0 < (S.filter fun z => 0 < z.im).card)
  obtain ⟨hpS, hp0⟩ := Finset.mem_filter.1 hp
  -- `u` is `p` or its mirror image
  obtain ⟨u, hu, hu0, hx, hup⟩ : ∃ u ∈ S, u.im ≠ 0 ∧
      u.re * (starRingEnd ℂ u).im - u.im * (starRingEnd ℂ u).re ≤ 0 ∧
      (u = p ∨ starRingEnd ℂ u = p) := by
    rcases le_total 0 p.re with h | h
    · refine ⟨p, hpS, hp0.ne', ?_, Or.inl rfl⟩
      simp only [Complex.conj_re, Complex.conj_im]; nlinarith
    · refine ⟨starRingEnd ℂ p, hc p hpS, by simpa using hp0.ne', ?_,
        Or.inr (Complex.conj_conj p)⟩
      simp only [Complex.conj_re, Complex.conj_im, Complex.conj_conj]; nlinarith
  have huv : u ≠ starRingEnd ℂ u := by
    intro h; have := congrArg Complex.im h
    simp only [Complex.conj_im] at this; apply hu0; linarith
  have hd : starRingEnd ℂ u - u ≠ 0 := sub_ne_zero.2 huv.symm
  obtain ⟨T, hTc, hT, huT, hvT, h1, hm⟩ := SP.edge h3 (hS u hu) (hS _ (hc u hu)) huv hx
  have hcj : ∀ w, starRingEnd ℂ (u + w * (starRingEnd ℂ u - u)) =
      u + (1 - starRingEnd ℂ w) * (starRingEnd ℂ u - u) := by
    intro w; simp only [map_add, map_mul, map_sub, Complex.conj_conj]; ring
  have hTcj : ∀ z ∈ T, starRingEnd ℂ z ∈ T := by
    intro z hz
    obtain ⟨w, hw, rfl⟩ := (hm z).1 hz
    exact (hm _).2 ⟨_, SP.vx_conj h3 hw, hcj w⟩
  have hreal : ∀ z : ℂ, z.im = 0 → starRingEnd ℂ z = z := fun z hz => Complex.conj_eq_iff_im.2 hz
  have hTr : (T.filter fun z => z.im = 0).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro a ha b hb
    obtain ⟨ha, ha0⟩ := Finset.mem_filter.1 ha
    obtain ⟨hb, hb0⟩ := Finset.mem_filter.1 hb
    obtain ⟨w, hw, rfl⟩ := (hm a).1 ha
    obtain ⟨w', hw', rfl⟩ := (hm b).1 hb
    have e1 := hreal _ ha0
    have e2 := hreal _ hb0
    rw [hcj] at e1 e2
    rw [SP.vx_axis h3 h6 hw hw' (mul_right_cancel₀ hd (add_left_cancel e1))
      (mul_right_cancel₀ hd (add_left_cancel e2))]
  have hTh := (SP.halves hTcj).1
  have hpT : p ∈ T.filter fun z => 0 < z.im :=
    Finset.mem_filter.2 ⟨by rcases hup with rfl | rfl <;> assumption, hp0⟩
  obtain ⟨h, s1, s2, s3⟩ := SP.inject (M := {p})
    (by omega : (S.filter fun z => 0 < z.im).card ≤ (T.filter fun z => 0 < z.im).card)
    (Finset.singleton_subset_iff.2 hp) (Finset.singleton_subset_iff.2 hpT)
  have s3 : h p = p := s3 p (by simp)
  have ht0 : ∃ t : ℂ, ∀ x ∈ S, x.im = 0 → t ∈ T ∧ t.im = 0 := by
    by_cases he : (S.filter fun z => z.im = 0).card = 0
    · refine ⟨0, fun x hx hx0 => ?_⟩
      rw [Finset.card_eq_zero] at he
      have : x ∈ S.filter fun z => z.im = 0 := Finset.mem_filter.2 ⟨hx, hx0⟩
      rw [he] at this; simp at this
    · obtain ⟨t, ht⟩ := Finset.card_pos.1 (by omega : 0 < (T.filter fun z => z.im = 0).card)
      exact ⟨t, fun _ _ _ => Finset.mem_filter.1 ht⟩
  obtain ⟨t, ht⟩ := ht0
  let σ : ℂ → ℂ := fun z => if 0 < z.im then h z else if z.im < 0 then
    starRingEnd ℂ (h (starRingEnd ℂ z)) else t
  have a1 : ∀ z, 0 < z.im → σ z = h z := fun z hz => ite_eq_left hz
  have a2 : ∀ z, z.im < 0 → σ z = starRingEnd ℂ (h (starRingEnd ℂ z)) := fun z hz => by
    simp only [σ]; rw [ite_eq_right (not_lt.2 hz.le), ite_eq_left hz]
  have a3 : ∀ z, z.im = 0 → σ z = t := fun z hz => by simp [σ, hz]
  have b1 : ∀ z ∈ S, 0 < z.im → σ z ∈ T ∧ 0 < (σ z).im := fun z hz h0 => by
    rw [a1 z h0]; exact Finset.mem_filter.1 (s1 z (Finset.mem_filter.2 ⟨hz, h0⟩))
  have a4 : ∀ z ∈ S, σ (starRingEnd ℂ z) = starRingEnd ℂ (σ z) := by
    intro z hz
    rcases lt_trichotomy z.im 0 with h0 | h0 | h0
    · rw [a2 z h0, a1 _ (by simpa using h0), Complex.conj_conj]
    · rw [hreal z h0, a3 z h0, hreal t (ht z hz h0).2]
    · rw [a1 z h0, a2 _ (by simpa using h0), Complex.conj_conj]
  have b2 : ∀ z ∈ S, z.im < 0 → σ z ∈ T ∧ (σ z).im < 0 := fun z hz h0 => by
    have := b1 _ (hc z hz) (by simpa using h0)
    rw [a4 z hz] at this
    refine ⟨?_, by simpa using this.2⟩
    have h' := hTcj _ this.1
    rwa [Complex.conj_conj] at h'
  have b3 : ∀ z ∈ S, z.im = 0 → σ z ∈ T ∧ (σ z).im = 0 := fun z hz h0 => by
    rw [a3 z h0]; exact ht z hz h0
  have i1 : ∀ x ∈ S, ∀ y ∈ S, 0 < x.im → 0 < y.im → σ x = σ y → x = y := by
    intro x hx y hy h0 h0' h
    rw [a1 x h0, a1 y h0'] at h
    exact s2 (Finset.mem_coe.2 (Finset.mem_filter.2 ⟨hx, h0⟩))
      (Finset.mem_coe.2 (Finset.mem_filter.2 ⟨hy, h0'⟩)) h
  have hup' : σ u = u ∧ σ (starRingEnd ℂ u) = starRingEnd ℂ u := by
    have hσp : σ p = p := by rw [a1 p hp0, s3]
    have hσp' : σ (starRingEnd ℂ p) = starRingEnd ℂ p := by rw [a4 p hpS, hσp]
    rcases hup with rfl | h
    · exact ⟨hσp, hσp'⟩
    · have : u = starRingEnd ℂ p := by rw [← h, Complex.conj_conj]
      rw [h, this]; exact ⟨hσp', hσp⟩
  refine SP.plan_pair hΩ hS hu (hc u hu) huv hTc hT (σ := σ) (fun x hx => ?_) ?_ hup'.1 hup'.2 h1
    (fun z hz => ?_) ?_
  · rcases lt_trichotomy x.im 0 with h0 | h0 | h0
    · exact (b2 x hx h0).1
    · exact (b3 x hx h0).1
    · exact (b1 x hx h0).1
  · intro x hx y hy hxy
    rw [Finset.mem_coe] at hx hy
    rcases lt_trichotomy x.im 0 with h0 | h0 | h0 <;> rcases lt_trichotomy y.im 0 with h0' | h0' | h0'
    · apply (starRingEnd ℂ).injective
      exact i1 _ (hc x hx) _ (hc y hy) (by simpa using h0) (by simpa using h0')
        (by rw [a4 x hx, a4 y hy, hxy])
    · have := (b2 x hx h0).2; have := (b3 y hy h0').2; rw [hxy] at *; linarith
    · have := (b2 x hx h0).2; have := (b1 y hy h0').2; rw [hxy] at *; linarith
    · have := (b3 x hx h0).2; have := (b2 y hy h0').2; rw [hxy] at *; linarith
    · exact Finset.card_le_one.1 hr x (Finset.mem_filter.2 ⟨hx, h0⟩) y
        (Finset.mem_filter.2 ⟨hy, h0'⟩)
    · have := (b3 x hx h0).2; have := (b1 y hy h0').2; rw [hxy] at *; linarith
    · have := (b1 x hx h0).2; have := (b2 y hy h0').2; rw [hxy] at *; linarith
    · have := (b1 x hx h0).2; have := (b3 y hy h0').2; rw [hxy] at *; linarith
    · exact i1 x hx y hy h0 h0' hxy
  · obtain ⟨w, hw, h⟩ := (hm z).1 hz
    exact ⟨w, hΩ' _ h3 h6 w hw, h⟩
  · intro ρ g hρ hsim him
    rcases hg ρ g hρ hsim him with h | h
    · have hid : g = id := funext h
      subst hid
      exact ⟨Finset.image_id, fun _ _ => rfl⟩
    · refine ⟨?_, fun x hx => by rw [h, h, a4 x hx]⟩
      rw [Finset.image_insert, Finset.image_singleton, h, h, Complex.conj_conj, Finset.pair_comm]

/-- On the unit circle a half and the real part give the point. -/
theorem SP.half_ext {x y : ℂ} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (h : 0 < x.im * y.im)
    (hr : x.re = y.re) : x = y := by
  have h1 : x.re ^ 2 + x.im ^ 2 = 1 := by
    have := Complex.sq_norm x; rw [hx, Complex.normSq_apply] at this; linarith
  have h2 : y.re ^ 2 + y.im ^ 2 = 1 := by
    have := Complex.sq_norm y; rw [hy, Complex.normSq_apply] at this; linarith
  refine Complex.ext hr ?_
  have h3 : (x.im - y.im) * (x.im + y.im) = 0 := by rw [hr] at h1; linarith
  rcases mul_eq_zero.1 h3 with h3 | h3
  · linarith
  · exfalso
    have : x.im = -y.im := by linarith
    rw [this] at h; nlinarith [sq_nonneg y.im]

open Classical in
/-- Two landmarks `1` and `-1` that the symmetries keep, and equally many robots on both sides:
the targets are on the circle of the start. -/
theorem SP.plan_diameter {Ω S : Finset ℂ} (hΩ : ∀ w ∈ Ω, 1 - w ∈ Ω)
    (hΩ' : ∀ n, 3 ≤ n → n ≤ 6 → Even n → ∀ w : ℂ, (1 - 2 * w) ^ n = 1 → w ∈ Ω)
    (hS : ∀ x ∈ S, ‖x‖ = 1) (h46 : S.card = 4 ∨ S.card = 6) (hp : (1 : ℂ) ∈ S) (hq : (-1 : ℂ) ∈ S)
    (hb : (S.filter fun z => z.im < 0).card = (S.filter fun z => 0 < z.im).card)
    (hg : ∀ ρ g, 0 < ρ → SP.Sim ρ g → S.image g = S → g 1 = 1 ∨ g 1 = -1) : SP.Plan Ω S := by
  have hsq : ∀ x ∈ S, x.re ^ 2 + x.im ^ 2 = 1 := fun x hx => by
    have := Complex.sq_norm x; rw [hS x hx, Complex.normSq_apply] at this; linarith
  have hreal : ∀ x ∈ S, x.im = 0 → x = 1 ∨ x = -1 := by
    intro x hx h0
    have h1 := hsq x hx
    rw [h0] at h1
    have h2 : (x.re - 1) * (x.re + 1) = 0 := by linarith
    rcases mul_eq_zero.1 h2 with h2 | h2
    · exact Or.inl (Complex.ext (by simp; linarith) (by simpa using h0))
    · exact Or.inr (Complex.ext (by simp; linarith) (by simpa using h0))
  have h11 : (1 : ℂ) ≠ -1 := by norm_num
  -- the number of robots on each side
  have hhalf : S.card = 2 * (S.filter fun z => 0 < z.im).card + 2 := by
    have h2 : S = (S.filter fun z => 0 < z.im) ∪ (S.filter fun z => z.im < 0) ∪ {1, -1} := by
      ext z
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hz
        rcases lt_trichotomy z.im 0 with h | h | h
        · exact Or.inl (Or.inr ⟨hz, h⟩)
        · exact Or.inr (hreal z hz h)
        · exact Or.inl (Or.inl ⟨hz, h⟩)
      · rintro ((h | h) | rfl | rfl)
        · exact h.1
        · exact h.1
        · exact hp
        · exact hq
    have d1 : Disjoint (S.filter fun z => 0 < z.im) (S.filter fun z => z.im < 0) := by
      rw [Finset.disjoint_left]; intro z h h'
      simp only [Finset.mem_filter] at h h'; linarith [h.2, h'.2]
    have d2 : Disjoint ((S.filter fun z => 0 < z.im) ∪ (S.filter fun z => z.im < 0))
        {(1 : ℂ), -1} := by
      rw [Finset.disjoint_left]; intro z h h'
      simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_insert,
        Finset.mem_singleton] at h h'
      rcases h' with rfl | rfl <;> simp at h
    conv_lhs => rw [h2]
    rw [Finset.card_union_of_disjoint d2, Finset.card_union_of_disjoint d1, hb,
      Finset.card_pair h11]; ring
  -- the robots on the side of `z`
  let H : ℂ → Finset ℂ := fun z => S.filter fun y => 0 < y.im * z.im
  have hH : ∀ z, z.im ≠ 0 → (H z).card = (S.filter fun z => 0 < z.im).card := by
    intro z hz
    rcases lt_or_gt_of_ne hz with h | h
    · rw [← hb]; congr 1; ext y
      simp only [H, Finset.mem_filter]
      refine and_congr_right fun _ => ⟨fun h' => ?_, fun h' => mul_pos_of_neg_of_neg h' h⟩
      by_contra hc; push Not at hc; nlinarith
    · congr 1; ext y
      simp only [H, Finset.mem_filter]
      exact and_congr_right fun _ => ⟨fun h' => (pos_iff_pos_of_mul_pos h').2 h,
        fun h' => mul_pos h' h⟩
  have hself : ∀ z ∈ S, z.im ≠ 0 → z ∈ H z := fun z hz h =>
    Finset.mem_filter.2 ⟨hz, mul_self_pos.2 h⟩
  let Rt : ℂ → Prop := fun z => ∃ y ∈ S, 0 < y.im * z.im ∧ y.re < z.re
  let Lt : ℂ → Prop := fun z => ∃ y ∈ S, 0 < y.im * z.im ∧ z.re < y.re
  -- of six robots, two are on each side
  have two : S.card = 6 → ∀ z ∈ S, z.im ≠ 0 → ∃ y ∈ S, 0 < y.im * z.im ∧ y ≠ z ∧
      ∀ x ∈ S, 0 < x.im * z.im → x = y ∨ x = z := by
    intro h6 z hz h0
    have hc : (H z).card = 2 := by rw [hH z h0]; omega
    have h1 : ((H z).erase z).card = 1 := by rw [Finset.card_erase_of_mem (hself z hz h0), hc]
    obtain ⟨y, hy⟩ := Finset.card_eq_one.1 h1
    have hy' : y ∈ (H z).erase z := by rw [hy]; simp
    obtain ⟨hyz, hy'⟩ := Finset.mem_erase.1 hy'
    obtain ⟨hyS, hy0⟩ := Finset.mem_filter.1 hy'
    refine ⟨y, hyS, hy0, hyz, fun x hx hx0 => ?_⟩
    by_cases hxz : x = z
    · exact Or.inr hxz
    · left
      have : x ∈ (H z).erase z := Finset.mem_erase.2 ⟨hxz, Finset.mem_filter.2 ⟨hx, hx0⟩⟩
      rw [hy] at this; simpa using this
  have LR : S.card = 6 → ∀ z ∈ S, z.im ≠ 0 → (Lt z ↔ ¬ Rt z) := by
    intro h6 z hz h0
    obtain ⟨y, hy, hy0, hyz, hall⟩ := two h6 z hz h0
    have hne : y.re ≠ z.re := fun h => hyz (SP.half_ext (hS y hy) (hS z hz) hy0 h)
    constructor
    · rintro ⟨x, hx, hx0, hlt⟩ ⟨x', hx', hx0', hlt'⟩
      rcases hall x hx hx0 with rfl | rfl <;> rcases hall x' hx' hx0' with rfl | rfl <;> linarith
    · intro hR
      refine ⟨y, hy, hy0, lt_of_le_of_ne (not_lt.1 fun h => hR ⟨y, hy, hy0, h⟩) hne.symm⟩
  -- the targets
  let c : ℝ := if S.card = 4 then 0 else 1 / 2
  let s : ℝ := if S.card = 4 then 1 else Real.sqrt 3 / 2
  have hs : 0 < s := by simp only [s]; split_ifs <;> positivity
  let σ : ℂ → ℂ := fun z => if z.im = 0 then z else
    ⟨if Rt z then c else -c, if 0 < z.im then s else -s⟩
  have a0 : ∀ z : ℂ, z.im = 0 → σ z = z := fun z hz => ite_eq_left hz
  have a1 : ∀ z : ℂ, z.im ≠ 0 → σ z = ⟨if Rt z then c else -c, if 0 < z.im then s else -s⟩ :=
    fun z hz => ite_eq_right hz
  have he : Even S.card := by rcases h46 with h | h <;> rw [h] <;> decide
  have hpow : ∀ z ∈ S, σ z ^ S.card = 1 := by
    intro z hz
    by_cases h0 : z.im = 0
    · rw [a0 z h0]
      rcases hreal z hz h0 with rfl | rfl
      · exact one_pow _
      · exact he.neg_one_pow
    · rw [a1 z h0]
      rcases h46 with h | h
      · have hc : c = 0 := ite_eq_left h
        have hs1 : s = 1 := ite_eq_left h
        rw [h, hc, hs1]
        have e : (⟨if Rt z then 0 else -0, if 0 < z.im then 1 else -1⟩ : ℂ) ^ 2 = -1 := by
          rw [pow_two]
          apply Complex.ext <;> simp only [Complex.mul_re, Complex.mul_im] <;> split_ifs <;> simp
        calc _ = ((⟨if Rt z then 0 else -0, if 0 < z.im then 1 else -1⟩ : ℂ) ^ 2) ^ 2 := by ring
          _ = 1 := by rw [e]; norm_num
      · have hc : c = 1 / 2 := ite_eq_right (by omega)
        have hs1 : s = Real.sqrt 3 / 2 := ite_eq_right (by omega)
        have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
        rw [h, hc, hs1]
        set w : ℂ := ⟨if Rt z then 1 / 2 else -(1 / 2),
          if 0 < z.im then Real.sqrt 3 / 2 else -(Real.sqrt 3 / 2)⟩ with hw
        have e : w ^ 3 = 1 ∨ w ^ 3 = -1 := by
          have e0 : w ^ 3 = w * w * w := by ring
          rw [e0, hw]
          split_ifs
          · right; apply Complex.ext <;> simp only [Complex.mul_re, Complex.mul_im] <;> simp <;> nlinarith
          · right; apply Complex.ext <;> simp only [Complex.mul_re, Complex.mul_im] <;> simp <;> nlinarith
          · left; apply Complex.ext <;> simp only [Complex.mul_re, Complex.mul_im] <;> simp <;> nlinarith
          · left; apply Complex.ext <;> simp only [Complex.mul_re, Complex.mul_im] <;> simp <;> nlinarith
        calc w ^ 6 = (w ^ 3) ^ 2 := by ring
          _ = 1 := by rcases e with e | e <;> rw [e] <;> norm_num
  have him : ∀ z, z.im ≠ 0 → (σ z).im ≠ 0 ∧ (0 < z.im ↔ 0 < (σ z).im) := by
    intro z hz
    rw [a1 z hz]
    by_cases h : 0 < z.im
    · simp [h, hs, hs.ne']
    · simp [h, hs.ne', hs.le]
  have hinj : Set.InjOn σ S := by
    intro x hx y hy hxy
    rw [Finset.mem_coe] at hx hy
    by_cases h0 : x.im = 0 <;> by_cases h0' : y.im = 0
    · rwa [a0 x h0, a0 y h0'] at hxy
    · exact absurd (by rw [← hxy, a0 x h0, h0]) (him y h0').1
    · exact absurd (by rw [hxy, a0 y h0', h0']) (him x h0).1
    · have hiff : 0 < x.im ↔ 0 < y.im := by rw [(him x h0).2, (him y h0').2, hxy]
      have hs0 : 0 < x.im * y.im := by
        by_cases h : 0 < x.im
        · exact mul_pos h (hiff.1 h)
        · exact mul_pos_of_neg_of_neg (lt_of_le_of_ne (not_lt.1 h) h0)
            (lt_of_le_of_ne (not_lt.1 fun h' => h (hiff.2 h')) h0')
      rcases h46 with h | h
      · have hc : (H y).card = 1 := by rw [hH y h0']; omega
        exact Finset.card_le_one.1 hc.le x (Finset.mem_filter.2 ⟨hx, hs0⟩) y (hself y hy h0')
      · by_contra hne
        have hR : Rt x ↔ Rt y := by
          have h1 := congrArg Complex.re hxy
          have hc : c = 1 / 2 := ite_eq_right (by omega)
          rw [a1 x h0, a1 y h0', hc] at h1
          by_cases r1 : Rt x <;> by_cases r2 : Rt y <;> simp [r1, r2] at h1 ⊢ <;> norm_num at h1
        have hre : x.re ≠ y.re := fun h => hne (SP.half_ext (hS x hx) (hS y hy) hs0 h)
        rcases lt_or_gt_of_ne hre with hlt | hlt
        · have r2 : Rt y := ⟨x, hx, hs0, hlt⟩
          exact (LR h x hx h0).1 ⟨y, hy, by linarith, hlt⟩ (hR.2 r2)
        · have r1 : Rt x := ⟨y, hy, by linarith, hlt⟩
          exact (LR h y hy h0').1 ⟨x, hx, hs0, hlt⟩ (hR.1 r1)
  have hcard : (S.image σ).card = S.card := Finset.card_image_of_injOn hinj
  have hpT : ∀ z ∈ S.image σ, z ^ S.card = 1 := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hz
    exact hpow x hx
  have h0 : S.card ≠ 0 := by omega
  -- the four maps that keep the two landmarks
  have flip : ∀ (m : ℂ → ℂ) (ε δ : ℝ), (ε = 1 ∨ ε = -1) → (δ = 1 ∨ δ = -1) →
      (∀ z, m z = ⟨ε * z.re, δ * z.im⟩) → (∀ x ∈ S, m x ∈ S) → ∀ x ∈ S, σ (m x) = m (σ x) := by
    intro m ε δ hε hδ hm hmS x hx
    have hε2 : ε * ε = 1 := by rcases hε with h | h <;> rw [h] <;> norm_num
    have hδ2 : δ * δ = 1 := by rcases hδ with h | h <;> rw [h] <;> norm_num
    have hδ0 : δ ≠ 0 := by rintro h; rw [h] at hδ2; simp at hδ2
    have mre : ∀ z, (m z).re = ε * z.re := fun z => by rw [hm]
    have mim : ∀ z, (m z).im = δ * z.im := fun z => by rw [hm]
    have hpr : ∀ y z : ℂ, (m y).im * (m z).im = y.im * z.im := fun y z => by
      rw [mim, mim]; linear_combination y.im * z.im * hδ2
    have hmm : ∀ z, m (m z) = z := fun z => by
      apply Complex.ext
      · rw [mre, mre]; linear_combination z.re * hε2
      · rw [mim, mim]; linear_combination z.im * hδ2
    by_cases hx0 : x.im = 0
    · rw [a0 x hx0, a0 _ (by rw [mim, hx0, mul_zero])]
    have hx0' : (m x).im ≠ 0 := by rw [mim]; exact mul_ne_zero hδ0 hx0
    have hRt : Rt (m x) ↔ ∃ y ∈ S, 0 < y.im * x.im ∧ ε * y.re < ε * x.re := by
      constructor
      · rintro ⟨y, hy, h1, h2⟩
        refine ⟨m y, hmS y hy, ?_, ?_⟩
        · rw [← hpr, hmm]; exact h1
        · rw [← mre, hmm, ← mre]; exact h2
      · rintro ⟨y, hy, h1, h2⟩
        exact ⟨m y, hmS y hy, by rw [hpr]; exact h1, by rw [mre, mre]; exact h2⟩
    have e2 : (if Rt (m x) then c else -c) = ε * (if Rt x then c else -c) := by
      rcases h46 with h | h
      · have hc : c = 0 := ite_eq_left h
        simp [hc]
      · rcases hε with h' | h'
        · have : Rt (m x) ↔ Rt x := by rw [hRt, h']; simp only [one_mul]; rfl
          by_cases r : Rt x <;> simp [this, r, h']
        · have : Rt (m x) ↔ Lt x := by
            rw [hRt, h']; simp only [neg_one_mul, neg_lt_neg_iff]; rfl
          rw [LR h x hx hx0] at this
          by_cases r : Rt x <;> simp [this, r, h']
    have e1 : (if 0 < (m x).im then s else -s) = δ * (if 0 < x.im then s else -s) := by
      rw [mim]
      rcases hδ with h' | h' <;> rcases lt_or_gt_of_ne hx0 with h | h <;>
        simp [h', h, not_lt.2 h.le]
    rw [a1 _ hx0', a1 x hx0, e1, e2, hm]
  have s1 : σ 1 = 1 := a0 1 (by simp)
  have s2 : σ (-1) = -1 := a0 (-1) (by simp)
  refine SP.plan_pair hΩ hS hp hq h11 hcard
    (SP.regSet_of (o := 0) (κ := 1) (by omega) one_ne_zero hcard
      fun z hz => by rw [sub_zero]; exact hpT z hz)
    (σ := σ) (fun x hx => Finset.mem_image_of_mem σ hx) hinj s1 s2
    (fun z hz => ((pow_eq_one_iff_of_nonneg (norm_nonneg z) h0).1
      (by rw [← norm_pow, hpT z hz, norm_one])).ge) (fun z hz => ?_) ?_
  · refine ⟨(1 - z) / 2, hΩ' S.card (by omega) (by omega) he _ ?_, by ring⟩
    rw [← hpT z hz]; congr 1; ring
  · intro ρ g hρ hsim him'
    have hgS : ∀ x ∈ S, g x ∈ S := fun x hx => him' ▸ Finset.mem_image_of_mem g hx
    obtain ⟨ω, _, hω⟩ := SP.unit_sim (by omega) hS hρ hsim hgS
    have hg1 := hg ρ g hρ hsim him'
    have hω1 : ω = 1 ∨ ω = -1 := by rcases hω with h | h <;> simpa [h] using hg1
    have hpair : ({1, -1} : Finset ℂ).image g = {1, -1} := by
      rw [Finset.image_insert, Finset.image_singleton]
      rcases hω with h | h <;> rcases hω1 with h' | h' <;> rw [h, h, h'] <;>
        simp [Finset.pair_comm]
    refine ⟨hpair, ?_⟩
    rcases hω with h | h <;> rcases hω1 with h' | h'
    · exact flip g 1 1 (Or.inl rfl) (Or.inl rfl)
        (fun z => by rw [h, h']; apply Complex.ext <;> simp) hgS
    · exact flip g (-1) (-1) (Or.inr rfl) (Or.inr rfl)
        (fun z => by rw [h, h']; apply Complex.ext <;> simp) hgS
    · exact flip g 1 (-1) (Or.inl rfl) (Or.inr rfl)
        (fun z => by rw [h, h']; apply Complex.ext <;> simp) hgS
    · exact flip g (-1) 1 (Or.inr rfl) (Or.inl rfl)
        (fun z => by rw [h, h']; apply Complex.ext <;> simp) hgS

open Classical in
/-- Six robots with a half-turn, not all equivalent: some antipodal pair is kept by the
symmetries. -/
theorem SP.fixed_pair {S : Finset ℂ} (hS : ∀ x ∈ S, ‖x‖ = 1) (h6 : S.card = 6)
    (hn : ∀ x ∈ S, -x ∈ S) (hT : ¬ SP.Trans S) :
    ∃ p ∈ S, ∀ g, SP.Sim 1 g → S.image g = S → g p = p ∨ g p = -p := by
  by_contra hc
  push Not at hc
  apply hT
  have hne : ∀ x ∈ S, x ≠ -x := fun x hx h =>
    SP.ne_zero (hS x hx) (by linear_combination h / 2)
  -- the orbit of `a`
  let O : ℂ → Finset ℂ := fun a => S.filter fun y => ∃ g, SP.Sim 1 g ∧ S.image g = S ∧ g a = y
  have hneg : ∀ a, ∀ y ∈ O a, -y ∈ O a := by
    intro a y hy
    obtain ⟨hy, g, h1, h2, h3⟩ := Finset.mem_filter.1 hy
    have hs := SP.sim_rot (ω := -1) (by simp)
    refine Finset.mem_filter.2 ⟨hn y hy, (fun z => -1 * z) ∘ g,
      by have := hs.comp h1; rwa [one_mul] at this, ?_, ?_⟩
    · rw [← Finset.image_image, h2]
      exact SP.image_eq (hs.inj one_pos) fun x hx => by simpa using hn x hx
    · simp [h3]
  have hO : ∀ a ∈ S, a ∈ O a := fun a ha => Finset.mem_filter.2 ⟨ha, id,
    ⟨1, 0, by simp, Or.inl fun z => by simp⟩, Finset.image_id, rfl⟩
  have hO4 : ∀ a ∈ S, 4 ≤ (O a).card := by
    intro a ha
    obtain ⟨g, g1, g2, g3, g4⟩ := hc a ha
    have hga : g a ∈ S := g2 ▸ Finset.mem_image_of_mem g ha
    have hga' : g a ∈ O a := Finset.mem_filter.2 ⟨hga, g, g1, g2, rfl⟩
    have h4 : ({a, -a, g a, -g a} : Finset ℂ).card = 4 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair (hne _ hga)]
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨fun h => g4 h.symm, fun h => g3 (neg_injective h).symm⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨hne a ha, fun h => g3 h.symm, fun h => g4 (by linear_combination h)⟩
    rw [← h4]
    apply Finset.card_le_card
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact hO _ ha
    · exact hneg _ _ (hO _ ha)
    · exact hga'
    · exact hneg _ _ hga'
  intro x hx y hy
  by_contra hxy
  have hd : Disjoint (O x) (O y) := by
    rw [Finset.disjoint_left]
    intro z h1 h2
    obtain ⟨_, g, a1, a2, a3⟩ := Finset.mem_filter.1 h1
    obtain ⟨_, k, b1, b2, b3⟩ := Finset.mem_filter.1 h2
    obtain ⟨k', c1, c2, _⟩ := b1.inv one_pos
    refine hxy ⟨k' ∘ g, by simpa using c1.comp a1, ?_, ?_⟩
    · rw [← Finset.image_image, a2]; conv_lhs => rw [← b2]
      exact SP.image_inv c2 S
    · simp only [Function.comp]; rw [a3, ← b3, c2]
  have h1 := Finset.card_le_card
    (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _) : O x ∪ O y ⊆ S)
  rw [Finset.card_union_of_disjoint hd, h6] at h1
  have := hO4 x hx
  have := hO4 y hy
  omega

open Classical in
/-- The plan of a start on the unit circle. -/
theorem SP.plan_unit {Ω S : Finset ℂ} (hc : ∀ w ∈ Ω, starRingEnd ℂ w ∈ Ω)
    (hΩ : ∀ w ∈ Ω, 1 - w ∈ Ω) (h1 : ∀ n, 3 ≤ n → n ≤ 6 → ∀ w, SP.Vx n w → w ∈ Ω)
    (h2 : ∀ n, 3 ≤ n → n ≤ 6 → Even n → ∀ w : ℂ, (1 - 2 * w) ^ n = 1 → w ∈ Ω)
    (hS : ∀ x ∈ S, ‖x‖ = 1) (H : SP.Hyp S) : SP.Plan Ω S := by
  -- turn a start back
  have back : ∀ (S : Finset ℂ) (η : ℂ), ‖η‖ = 1 → SP.Plan Ω (S.image fun z => η * z) → SP.Plan Ω S := by
    intro S η hη h
    obtain ⟨k, hk, k1, _⟩ := (SP.sim_rot hη).inv one_pos
    have := h.image hc (inv_pos.2 one_pos) hk
    rwa [SP.image_inv k1] at this
  have turn : ∀ (S : Finset ℂ) (η : ℂ), ‖η‖ = 1 → (∀ x ∈ S, ‖x‖ = 1) →
      ∀ x ∈ S.image fun z => η * z, ‖x‖ = 1 := by
    intro S η hη hS x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
    rw [norm_mul, hη, hS y hy, one_mul]
  have mem : ∀ {S : Finset ℂ} {g : ℂ → ℂ}, S.image g = S → ∀ x ∈ S, g x ∈ S :=
    fun h x hx => h ▸ Finset.mem_image_of_mem _ hx
  -- six robots with a half-turn
  have six : ∀ S : Finset ℂ, (∀ x ∈ S, ‖x‖ = 1) → SP.Hyp S → S.card = 6 → (∀ x ∈ S, -x ∈ S) →
      SP.Plan Ω S := by
    intro S hS H h6 hn
    obtain ⟨p, hp, hfix⟩ := SP.fixed_pair hS h6 hn (H.2.2.2 (by omega))
    have hpc := SP.conj_inv (hS p hp)
    have hη : ‖starRingEnd ℂ p‖ = 1 := by rw [Complex.norm_conj, hS p hp]
    apply back S _ hη
    have hs := SP.sim_rot hη
    have hc6 : (S.image fun z => starRingEnd ℂ p * z).card = 6 := by
      rw [Finset.card_image_of_injective _ (hs.inj one_pos), h6]
    have hn' : ∀ x ∈ S.image (fun z => starRingEnd ℂ p * z), -x ∈ S.image (fun z => starRingEnd ℂ p * z) := by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
      exact Finset.mem_image.2 ⟨-y, hn y hy, by ring⟩
    have h1' : (1 : ℂ) ∈ S.image fun z => starRingEnd ℂ p * z :=
      Finset.mem_image.2 ⟨p, hp, by rw [mul_comm]; exact hpc⟩
    refine SP.plan_diameter hΩ h2 (turn S _ hη hS) (Or.inr hc6) h1' (hn' 1 h1') ?_ ?_
    · apply Finset.card_bij (fun z _ => -z)
      · intro z hz
        simp only [Finset.mem_filter] at hz ⊢
        exact ⟨hn' z hz.1, by simpa using hz.2⟩
      · intro a _ b _ h; exact neg_injective h
      · intro z hz
        simp only [Finset.mem_filter] at hz
        exact ⟨-z, by simpa using ⟨by simpa using hn' z hz.1, hz.2⟩, neg_neg z⟩
    · intro ρ g hρ hg him
      obtain ⟨k, hk, k1, k2⟩ := hs.inv one_pos
      obtain ⟨ω, hω, hgω⟩ := SP.unit_sim (by omega) (turn S _ hη hS) hρ hg (mem him)
      have hg1 : SP.Sim 1 g := ⟨ω, 0, hω, by simpa using hgω⟩
      have h := hfix (k ∘ g ∘ fun z => starRingEnd ℂ p * z)
        (by simpa using hk.comp (hg1.comp hs))
        (by rw [← Finset.image_image, ← Finset.image_image, him, SP.image_inv k1])
      have e : starRingEnd ℂ p * p = 1 := by rw [mul_comm]; exact hpc
      simp only [Function.comp, e] at h
      rcases h with h | h
      · left; rw [← k2 (g 1), h, e]
      · right; rw [← k2 (g 1), h]; linear_combination -e
  by_cases hR : SP.RegSet S.card S
  · exact SP.plan_regular Ω hR
  by_cases hrot : ∃ ω : ℂ, ‖ω‖ = 1 ∧ ω ≠ 1 ∧ ∀ x ∈ S, ω * x ∈ S
  · obtain ⟨ω, a1, a2, a3⟩ := hrot
    obtain ⟨b1, b2⟩ := SP.rotations hS H hR a1 a3 a2
    exact six S hS H b1 b2
  push Not at hrot
  by_cases href : ∃ ω : ℂ, ‖ω‖ = 1 ∧ ∀ x ∈ S, ω * starRingEnd ℂ x ∈ S
  · obtain ⟨ω, hω, hωS⟩ := href
    -- turn the axis of the reflection to the real axis
    obtain ⟨ξ, hξ⟩ : ∃ ξ : ℂ, ξ ^ 2 = ω := by
      refine ⟨Complex.exp (Complex.arg ω / 2 * Complex.I), ?_⟩
      have h := Complex.norm_mul_exp_arg_mul_I ω
      rw [hω, Complex.ofReal_one, one_mul] at h
      rw [← Complex.exp_nat_mul]
      conv_rhs => rw [← h]
      congr 1; push_cast; ring
    have hξ1 : ‖ξ‖ = 1 := by
      have : ‖ξ‖ ^ 2 = 1 := by rw [← norm_pow, hξ, hω]
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 this
    have hξc := SP.conj_inv hξ1
    have hη : ‖starRingEnd ℂ ξ‖ = 1 := by rw [Complex.norm_conj, hξ1]
    apply back S _ hη
    have hs := SP.sim_rot hη
    set S' := S.image fun z => starRingEnd ℂ ξ * z with hS'
    have hcard : S'.card = S.card := Finset.card_image_of_injective _ (hs.inj one_pos)
    have hU := turn S _ hη hS
    have hcj : ∀ x ∈ S', starRingEnd ℂ x ∈ S' := by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
      refine Finset.mem_image.2 ⟨_, hωS y hy, ?_⟩
      simp only [map_mul, Complex.conj_conj]
      rw [← hξ]; linear_combination ξ * starRingEnd ℂ y * hξc
    have hrot' : ∀ ω : ℂ, ‖ω‖ = 1 → (∀ x ∈ S', ω * x ∈ S') → ω = 1 := by
      intro ω' h1 h2
      by_contra hne
      obtain ⟨x, hx, hx'⟩ := hrot ω' h1 hne
      apply hx'
      obtain ⟨y, hy, h⟩ := Finset.mem_image.1 (h2 _ (Finset.mem_image_of_mem _ hx))
      have : y = ω' * x := (hs.inj one_pos) (by simp only [h]; ring)
      rwa [← this]
    have hsym : ∀ ρ g, 0 < ρ → SP.Sim ρ g → S'.image g = S' →
        (∀ z, g z = z) ∨ ∀ z, g z = starRingEnd ℂ z := by
      intro ρ g hρ hg him
      obtain ⟨ω', w1, w2 | w2⟩ := SP.unit_sim (by rw [hcard]; exact H.1) hU hρ hg (mem him)
      · left
        have := hrot' ω' w1 fun x hx => w2 x ▸ mem him x hx
        intro z; rw [w2, this, one_mul]
      · right
        have := hrot' ω' w1 fun x hx => by
          have := mem him _ (hcj x hx)
          rwa [w2, Complex.conj_conj] at this
        intro z; rw [w2, this, one_mul]
    have h3 := H.1
    have h6 := H.2.1
    by_cases hr : (S'.filter fun z => z.im = 0).card ≤ 1
    · exact SP.plan_mirror hΩ h1 hU (by omega) (by omega) hcj hr hsym
    · -- two robots on the axis
      have hsub : (S'.filter fun z => z.im = 0) ⊆ {1, -1} := by
        intro x hx
        obtain ⟨hx, h0⟩ := Finset.mem_filter.1 hx
        have h1 : x.re ^ 2 + x.im ^ 2 = 1 := by
          have := Complex.sq_norm x; rw [hU x hx, Complex.normSq_apply] at this; linarith
        rw [h0] at h1
        have h2 : (x.re - 1) * (x.re + 1) = 0 := by linarith
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rcases mul_eq_zero.1 h2 with h2 | h2
        · exact Or.inl (Complex.ext (by simp; linarith) (by simpa using h0))
        · exact Or.inr (Complex.ext (by simp; linarith) (by simpa using h0))
      have h11 : (1 : ℂ) ≠ -1 := by norm_num
      have heq := Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair h11]; omega)
      have hh := SP.halves hcj
      have hp : (1 : ℂ) ∈ S' :=
        (Finset.mem_filter.1 (heq ▸ by simp : (1 : ℂ) ∈ S'.filter fun z => z.im = 0)).1
      have hq : (-1 : ℂ) ∈ S' :=
        (Finset.mem_filter.1 (heq ▸ by simp : (-1 : ℂ) ∈ S'.filter fun z => z.im = 0)).1
      have h2' : (S'.filter fun z => z.im = 0).card = 2 := by rw [heq, Finset.card_pair h11]
      refine SP.plan_diameter hΩ h2 hU (by omega) hp hq hh.2 fun ρ g hρ hg him => ?_
      rcases hsym ρ g hρ hg him with h | h
      · exact Or.inl (h 1)
      · exact Or.inl (by rw [h]; simp)
  · push Not at href
    refine SP.plan_trivial hΩ h1 hS H.1 H.2.1 fun ρ g hρ hg him => ?_
    obtain ⟨ω, w1, w2 | w2⟩ := SP.unit_sim H.1 hS hρ hg (mem him)
    · intro z
      by_contra hne
      obtain ⟨x, hx, hx'⟩ := hrot ω w1 (by rintro rfl; exact hne (by rw [w2, one_mul]))
      exact hx' (w2 x ▸ mem him x hx)
    · obtain ⟨x, hx, hx'⟩ := href ω w1
      exact absurd (w2 x ▸ mem him x hx) hx'

/-- **The coefficients and the plans**: every start on a circle that satisfies `SP.Hyp` has a plan. -/
theorem SP.exists_plan : ∃ Ω : Finset ℂ, (∀ w ∈ Ω, starRingEnd ℂ w ∈ Ω) ∧
    ∀ S, SP.Hyp S → (∃ (o : ℂ) (r : ℝ), 0 < r ∧ ∀ x ∈ S, ‖x - o‖ = r) → SP.Plan Ω S := by
  classical
  obtain ⟨Ω, hc, hΩ, h1, h2⟩ := SP.exists_Omega
  refine ⟨Ω, hc, fun S H ⟨o, r, hr, hS⟩ => ?_⟩
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hg : SP.Sim r⁻¹ fun z => (r : ℂ)⁻¹ * z + -((r : ℂ)⁻¹ * o) :=
    ⟨_, _, by rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg hr.le], Or.inl fun _ => rfl⟩
  have hr0 : 0 < r⁻¹ := inv_pos.2 hr
  obtain ⟨k, hk, k1, _⟩ := hg.inv hr0
  have := (SP.plan_unit hc hΩ h1 h2 (fun x hx => ?_) (H.image hr0 hg)).image hc (inv_pos.2 hr0) hk
  · rwa [SP.image_inv k1] at this
  · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
    rw [show (r : ℂ)⁻¹ * y + -((r : ℂ)⁻¹ * o) = (r : ℂ)⁻¹ * (y - o) by ring, norm_mul, hS y hy,
      norm_inv, Complex.norm_real, Real.norm_of_nonneg hr.le, inv_mul_cancel₀ hr.ne']

/-! ## Part 6: the plane and the complex numbers -/

/-- A point of the plane as a complex number. -/
def SP.toC (v : P) : ℂ := ⟨v 0, v 1⟩

/-- A complex number as a point of the plane. -/
noncomputable def SP.ofC (z : ℂ) : P := !₂[z.re, z.im]

theorem SP.toC_ofC (z : ℂ) : SP.toC (SP.ofC z) = z := by
  apply Complex.ext <;> simp [SP.toC, SP.ofC]

theorem SP.ofC_toC (v : P) : SP.ofC (SP.toC v) = v := by
  ext k; fin_cases k <;> simp [SP.toC, SP.ofC]

theorem SP.toC_inj : Function.Injective SP.toC := Function.LeftInverse.injective SP.ofC_toC

theorem SP.toC_sub (v w : P) : SP.toC (v - w) = SP.toC v - SP.toC w := by
  apply Complex.ext <;> simp [SP.toC]

theorem SP.norm_toC (v : P) : ‖SP.toC v‖ = ‖v‖ := by
  have h : ‖SP.toC v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp only [SP.toC]; ring
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h

theorem SP.dist_toC (v w : P) : ‖SP.toC v - SP.toC w‖ = dist v w := by
  rw [← SP.toC_sub, SP.norm_toC, dist_eq_norm]

/-- A frame acts on the complex plane as a similarity that fixes the origin. -/
theorem SP.loc_sim (f : Frame) : ∃ a : ℂ, ‖a‖ = f.scale ∧ ((∀ v, SP.toC (loc f v) = a * SP.toC v) ∨
    ∀ v, SP.toC (loc f v) = a * starRingEnd ℂ (SP.toC v)) := by
  have h := f.orthogonal
  have h00 := congrFun (congrFun h 0) 0
  have h01 := congrFun (congrFun h 0) 1
  have h11 := congrFun (congrFun h 1) 1
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, Matrix.one_apply_eq]
    at h00 h01 h11
  rw [Matrix.one_apply_ne (by decide)] at h01
  have hl : ∀ v : P, SP.toC (loc f v) = ⟨f.scale * (f.R 0 0 * v 0 + f.R 0 1 * v 1),
      f.scale * (f.R 1 0 * v 0 + f.R 1 1 * v 1)⟩ := by
    intro v
    simp [SP.toC, loc, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  generalize f.R 0 0 = p at *
  generalize f.R 0 1 = q at *
  generalize f.R 1 0 = r at *
  generalize f.R 1 1 = s at *
  have hs : s = p * (p * s - q * r) := by linear_combination -s * h00 + r * h01
  have hq : q = -r * (p * s - q * r) := by linear_combination -q * h00 + p * h01
  have hd : (p * s - q * r - 1) * (p * s - q * r + 1) = 0 := by
    linear_combination (q * q + s * s) * h00 + h11 - (p * q + r * s) * h01
  refine ⟨⟨f.scale * p, f.scale * r⟩, ?_, ?_⟩
  · have : ‖(⟨f.scale * p, f.scale * r⟩ : ℂ)‖ ^ 2 = f.scale ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; linear_combination f.scale ^ 2 * h00
    exact (pow_left_inj₀ (norm_nonneg _) f.scale_pos.le two_ne_zero).1 this
  · rcases mul_eq_zero.1 hd with hd | hd
    · left; intro v
      have hd : p * s - q * r = 1 := by linarith
      rw [hd] at hs hq
      rw [hl, hs, hq]
      apply Complex.ext <;> simp [SP.toC] <;> ring
    · right; intro v
      have hd : p * s - q * r = -1 := by linarith
      rw [hd] at hs hq
      rw [hl, hs, hq]
      apply Complex.ext <;> simp [SP.toC] <;> ring

/-- The view map of a robot at `p`, on the complex plane. -/
theorem SP.view_sim (f : Frame) (p : P) : ∃ g : ℂ → ℂ, SP.Sim f.scale g ∧
    (∀ v, SP.toC (loc f (v - p)) = g (SP.toC v)) ∧ g (SP.toC p) = 0 := by
  obtain ⟨a, ha, h | h⟩ := SP.loc_sim f
  · refine ⟨fun z => a * z + -(a * SP.toC p), ⟨a, _, ha, Or.inl fun _ => rfl⟩, fun v => ?_, by ring⟩
    rw [h, SP.toC_sub]; ring
  · refine ⟨fun z => a * starRingEnd ℂ z + -(a * starRingEnd ℂ (SP.toC p)),
      ⟨a, _, ha, Or.inr fun _ => rfl⟩, fun v => ?_, by ring⟩
    rw [h, SP.toC_sub, map_sub]; ring

/-- Two robots on a circle see each other if no robot is inside. -/
theorem SP.sees_circle {n : ℕ} {pos : Config n} {o : P} {r : ℝ} {i j : Fin n}
    (hi : dist (pos i) o = r) (hj : dist (pos j) o = r) (hij : pos i ≠ pos j)
    (h : ∀ l, l ≠ i → l ≠ j → r ≤ dist (pos l) o) : SeesOpaque pos i j := by
  intro l hli hlj hl
  have hr : r ≠ 0 := by
    rintro rfl
    exact hij ((dist_eq_zero.1 hi).trans (dist_eq_zero.1 hj).symm)
  have h3 := (strictConvex_closedBall ℝ o r).openSegment_subset
    (Metric.mem_closedBall.2 hi.le) (Metric.mem_closedBall.2 hj.le) hij hl
  rw [interior_closedBall _ hr, Metric.mem_ball] at h3
  exact absurd h3 (not_lt.2 (h l hli hlj))

/-- Distinct robots on one circle all see each other. -/
theorem SP.sees_all {n : ℕ} {pos : Config n} (hp : Function.Injective pos) {o : P} {r : ℝ}
    (h : ∀ i, dist (pos i) o = r) (i j : Fin n) : SeesOpaque pos i j := by
  by_cases hij : i = j
  · subst hij
    intro l hl _ hl'
    rw [openSegment_same] at hl'
    exact hl (hp hl')
  · exact SP.sees_circle (h i) (h j) (fun h => hij (hp h)) fun l _ _ => (h l).ge

/-- `n` distinct robots at solutions of `(z - o) ^ n = κ` are a regular polygon. -/
theorem SP.regular_of {n : ℕ} (hn : 3 ≤ n) {t : Config n} (ht : Function.Injective t) {o κ : ℂ}
    (hκ : κ ≠ 0) (h : ∀ i, (SP.toC (t i) - o) ^ n = κ) :
    IsRegularPolygon t ∧ ∃ r, ∀ i, dist (t i) (SP.ofC o) = r := by
  have hn0 : n ≠ 0 := by omega
  have : NeZero n := ⟨hn0⟩
  let i₀ : Fin n := ⟨0, by omega⟩
  set z₀ := SP.toC (t i₀) - o with hz₀
  have hz : z₀ ≠ 0 := by
    intro h0; have := h i₀; rw [← hz₀, h0, zero_pow hn0] at this; exact hκ this.symm
  have hk : ∀ i, ∃ k : Fin n, SP.toC (t i) = o + SP.ze n ^ (k : ℕ) * z₀ := by
    intro i
    obtain ⟨k, hk, h1⟩ := (SP.ze_prim hn).eq_pow_of_pow_eq_one (ξ := (SP.toC (t i) - o) / z₀)
      (by rw [div_pow, h i, h i₀, div_self hκ])
    exact ⟨⟨k, hk⟩, by rw [h1, div_mul_cancel₀ _ hz]; ring⟩
  choose k hk using hk
  have hki : Function.Injective k := fun i j hij => ht (SP.toC_inj (by rw [hk i, hk j, hij]))
  let e : Fin n ≃ Fin n := Equiv.ofBijective k (Finite.injective_iff_bijective.1 hki)
  constructor
  · refine ⟨SP.ofC o, ‖z₀‖, Complex.arg z₀, e.symm, norm_pos_iff.2 hz, fun i => ?_⟩
    apply SP.toC_inj
    have he : k (e.symm i) = i := e.apply_symm_apply i
    rw [hk, he]
    have h1 : SP.ze n ^ (i : ℕ) * z₀ = ‖z₀‖ *
        Complex.exp (((Complex.arg z₀ + 2 * Real.pi * i / n : ℝ) : ℂ) * Complex.I) := by
      conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I z₀]
      rw [SP.ze, ← Complex.exp_nat_mul, mul_left_comm, ← Complex.exp_add]
      congr 2; push_cast; ring
    rw [h1, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    apply Complex.ext <;>
      simp [SP.toC, SP.ofC, Specs.ngonVertex, -Complex.ofReal_cos, -Complex.ofReal_sin]
  · refine ⟨‖z₀‖, fun i => ?_⟩
    rw [← SP.dist_toC, SP.toC_ofC, hk]
    have : ‖SP.ze n‖ = 1 := (SP.ze_prim hn).norm'_eq_one hn0
    simp [this]

/-! ## Part 7: the rectangle -/

/-- The distance of a robot of the rectangle from the axis: `α` after its move, `β` before. -/
def SP.xc (α β : ℝ) (c : Bool) : ℝ := if c then α else β

/-- What a robot at `0` that has not moved sees: `q` on its long side, `p` on its short side and
`d` opposite. The flags say who has moved, and `τ` is its move. -/
def SP.Pt (q p d : ℂ) (cq cp cd : Bool) (τ : ℂ) : Prop :=
  ∃ (e ε : ℂ) (α β : ℝ), ‖e‖ = 1 ∧ (ε = Complex.I ∨ ε = -Complex.I) ∧ 0 < α ∧ α < β ∧
    q = ((β + SP.xc α β cq : ℝ) : ℂ) * e ∧
    p = ((β - SP.xc α β cp : ℝ) : ℂ) * e + ((2 * α : ℝ) : ℂ) * (ε * e) ∧
    d = ((β + SP.xc α β cd : ℝ) : ℂ) * e + ((2 * α : ℝ) : ℂ) * (ε * e) ∧
    τ = ((β - α : ℝ) : ℂ) * e

/-- The oriented area of `q` and `p`. -/
def SP.cr (q p : ℂ) : ℝ := q.re * p.im - q.im * p.re

/-- The inner product of `q` and `p`. -/
def SP.dt (q p : ℂ) : ℝ := q.re * p.re + q.im * p.im

/-- The numbers of a pattern. -/
theorem SP.Pt.nums {q p d τ : ℂ} {cq cp cd : Bool} (h : SP.Pt q p d cq cp cd τ) :
    ∃ α β : ℝ, 0 < α ∧ α < β ∧ SP.dt q q = (β + SP.xc α β cq) ^ 2 ∧
      SP.dt p p = (β - SP.xc α β cp) ^ 2 + (2 * α) ^ 2 ∧
      SP.dt q p = (β + SP.xc α β cq) * (β - SP.xc α β cp) ∧
      (SP.cr q p = (β + SP.xc α β cq) * (2 * α) ∨ SP.cr q p = -((β + SP.xc α β cq) * (2 * α))) ∧
      ((β + SP.xc α β cq : ℝ) : ℂ) * d = ((β + SP.xc α β cq : ℝ) : ℂ) * p +
        ((SP.xc α β cd + SP.xc α β cp : ℝ) : ℂ) * q ∧
      ((β + SP.xc α β cq : ℝ) : ℂ) * τ = ((β - α : ℝ) : ℂ) * q := by
  obtain ⟨e, ε, α, β, he, hε, h0, hab, hq, hp, hd, hτ⟩ := h
  have he2 : e.re * e.re + e.im * e.im = 1 := by
    have := Complex.sq_norm e; rw [he, Complex.normSq_apply] at this; linarith
  refine ⟨α, β, h0, hab, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hq]; simp only [SP.dt, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
    linear_combination (β + SP.xc α β cq) ^ 2 * he2
  · rw [hp]
    rcases hε with rfl | rfl <;> simp only [SP.dt, Complex.add_re, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.mul_im, Complex.neg_re,
      Complex.neg_im, Complex.I_re, Complex.I_im] <;>
      linear_combination ((β - SP.xc α β cp) ^ 2 + (2 * α) ^ 2) * he2
  · rw [hq, hp]
    rcases hε with rfl | rfl <;> simp only [SP.dt, Complex.add_re, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.mul_im, Complex.neg_re,
      Complex.neg_im, Complex.I_re, Complex.I_im] <;>
      linear_combination ((β + SP.xc α β cq) * (β - SP.xc α β cp)) * he2
  · rw [hq, hp]
    rcases hε with rfl | rfl
    · left; simp only [SP.cr, Complex.add_re, Complex.add_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.mul_im,
        Complex.I_re, Complex.I_im]
      linear_combination ((β + SP.xc α β cq) * (2 * α)) * he2
    · right; simp only [SP.cr, Complex.add_re, Complex.add_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.mul_im, Complex.neg_re,
        Complex.neg_im, Complex.I_re, Complex.I_im]
      linear_combination (-((β + SP.xc α β cq) * (2 * α))) * he2
  · rw [hq, hp, hd]; push_cast; ring
  · rw [hτ, hq]; ring

theorem SP.xc_pos {α β : ℝ} (h0 : 0 < α) (h : α < β) (c : Bool) : 0 < SP.xc α β c := by
  unfold SP.xc; split_ifs <;> linarith

/-- `d` is `p` plus a positive multiple of `q`, and `q`, `p` are independent. -/
theorem SP.Pt.facts {q p d τ : ℂ} {cq cp cd : Bool} (h : SP.Pt q p d cq cp cd τ) :
    SP.cr q p ≠ 0 ∧ ∃ m : ℝ, 0 < m ∧ d = p + (m : ℂ) * q := by
  obtain ⟨α, β, h0, hab, _, _, _, h4, h5, _⟩ := h.nums
  have hx := SP.xc_pos h0 hab
  have hQ : 0 < β + SP.xc α β cq := by have := hx cq; linarith
  have hp : 0 < (β + SP.xc α β cq) * (2 * α) := by positivity
  refine ⟨by rcases h4 with h | h <;> rw [h] <;> linarith,
    (SP.xc α β cd + SP.xc α β cp) / (β + SP.xc α β cq),
    div_pos (add_pos (hx _) (hx _)) hQ, ?_⟩
  have hQ' : ((β + SP.xc α β cq : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hQ.ne'
  apply mul_left_cancel₀ hQ'
  rw [h5, Complex.ofReal_div]; field_simp

/-- Independent vectors have no relation. -/
theorem SP.indep {q p : ℂ} (h : SP.cr q p ≠ 0) {a b : ℝ} (hab : (a : ℂ) * p = (b : ℂ) * q) :
    a = 0 ∧ b = 0 := by
  have h1 := congrArg Complex.re hab
  have h2 := congrArg Complex.im hab
  simp only [Complex.re_ofReal_mul, Complex.im_ofReal_mul] at h1 h2
  constructor
  · apply mul_right_cancel₀ h
    simp only [SP.cr]; linear_combination q.re * h2 - q.im * h1
  · apply mul_right_cancel₀ h
    simp only [SP.cr]; linear_combination p.re * h2 - p.im * h1

theorem SP.Pt.unique {q p d τ τ' : ℂ} {cq cp cd : Bool} (h : SP.Pt q p d cq cp cd τ)
    (h' : SP.Pt q p d cq cp cd τ') : τ = τ' := by
  obtain ⟨α, β, h0, hab, h1, _, _, h4, _, h6⟩ := h.nums
  obtain ⟨α', β', h0', hab', h1', _, _, h4', _, h6'⟩ := h'.nums
  have hQ : 0 < β + SP.xc α β cq := by have := SP.xc_pos h0 hab cq; linarith
  have hQ' : 0 < β' + SP.xc α' β' cq := by have := SP.xc_pos h0' hab' cq; linarith
  have e1 : β + SP.xc α β cq = β' + SP.xc α' β' cq :=
    (pow_left_inj₀ hQ.le hQ'.le two_ne_zero).1 (h1.symm.trans h1')
  have p1 : 0 < (β + SP.xc α β cq) * (2 * α) := by positivity
  have p2 : 0 < (β' + SP.xc α' β' cq) * (2 * α') := by positivity
  have e2 : (β + SP.xc α β cq) * (2 * α) = (β + SP.xc α β cq) * (2 * α') := by
    conv_rhs => rw [e1]
    rcases h4 with h | h <;> rcases h4' with h' | h' <;> linarith
  have e3 : α = α' := by have := mul_left_cancel₀ hQ.ne' e2; linarith
  subst e3
  have e4 : β = β' := by unfold SP.xc at e1; split_ifs at e1 <;> linarith
  subst e4
  exact mul_left_cancel₀ (by exact_mod_cast hQ.ne') (h6.trans h6'.symm)

/-- The two sides cannot be exchanged. -/
theorem SP.Pt.no_swap {q p d τ τ' : ℂ} {cq cp cd : Bool} (h : SP.Pt q p d cq cp cd τ)
    (h' : SP.Pt p q d cp cq cd τ') : False := by
  obtain ⟨hc, _⟩ := h.facts
  obtain ⟨α, β, h0, hab, h1, h2, h3, h4, h5, _⟩ := h.nums
  obtain ⟨α', β', h0', hab', h1', h2', h3', h4', h5', _⟩ := h'.nums
  have hQ : 0 < β + SP.xc α β cq := by have := SP.xc_pos h0 hab cq; linarith
  have hQ' : 0 < β' + SP.xc α' β' cp := by have := SP.xc_pos h0' hab' cp; linarith
  have hrel : (((β' + SP.xc α' β' cp) * (β + SP.xc α β cq) -
      (β + SP.xc α β cq) * (SP.xc α' β' cd + SP.xc α' β' cq) : ℝ) : ℂ) * p =
      (((β + SP.xc α β cq) * (β' + SP.xc α' β' cp) -
      (β' + SP.xc α' β' cp) * (SP.xc α β cd + SP.xc α β cp) : ℝ) : ℂ) * q := by
    push_cast at h5 h5' ⊢
    linear_combination ((β : ℂ) + (SP.xc α β cq : ℂ)) * h5' - ((β' : ℂ) + (SP.xc α' β' cp : ℂ)) * h5
  obtain ⟨r1, r2⟩ := SP.indep hc hrel
  have r1 : β' + SP.xc α' β' cp = SP.xc α' β' cd + SP.xc α' β' cq := by
    apply mul_left_cancel₀ hQ.ne'; linarith
  have r2 : β + SP.xc α β cq = SP.xc α β cd + SP.xc α β cp := by
    apply mul_left_cancel₀ hQ'.ne'; linarith
  have hcr : SP.cr p q = -SP.cr q p := by simp only [SP.cr]; ring
  have hdt : SP.dt p q = SP.dt q p := by simp only [SP.dt]; ring
  have p1 : 0 < (β + SP.xc α β cq) * (2 * α) := by positivity
  have p2 : 0 < (β' + SP.xc α' β' cp) * (2 * α') := by positivity
  have ha : (β + SP.xc α β cq) * (2 * α) = (β' + SP.xc α' β' cp) * (2 * α') := by
    rcases h4 with h | h <;> rcases h4' with h' | h' <;> linarith
  rw [hdt] at h3'
  cases cq <;> cases cp <;> cases cd <;>
    simp only [SP.xc, Bool.false_eq_true, ite_true, ite_false] at * <;> try linarith
  · -- nobody has moved
    have : (2 * β') ^ 2 = (2 * α) ^ 2 := by nlinarith
    have e1 : 2 * β' = 2 * α := (pow_left_inj₀ (by linarith) (by linarith) two_ne_zero).1 this
    have : (2 * β) ^ 2 = (2 * α') ^ 2 := by nlinarith
    have e2 : 2 * β = 2 * α' := (pow_left_inj₀ (by linarith) (by linarith) two_ne_zero).1 this
    linarith
  · -- both neighbours have moved
    have : (β + α) ^ 2 = (β' + α') ^ 2 := by nlinarith
    have e1 : β + α = β' + α' :=
      (pow_left_inj₀ (by linarith) (by linarith) two_ne_zero).1 this
    rw [← e1] at ha
    have e2 : 2 * α = 2 * α' := mul_left_cancel₀ hQ.ne' ha
    have e3 : α = α' := by linarith
    have e4 : β = β' := by linarith
    subst e3 e4
    nlinarith [mul_pos h0 (sub_pos.2 hab)]

/-- A pattern determines its move, however its three robots are named. -/
theorem SP.Pt.perm {q p d q' p' d' τ τ' : ℂ} {cq cp cd cq' cp' cd' : Bool}
    (h : SP.Pt q p d cq cp cd τ) (h' : SP.Pt q' p' d' cq' cp' cd' τ')
    (hq : (q' = q ∧ cq' = cq) ∨ (q' = p ∧ cq' = cp) ∨ (q' = d ∧ cq' = cd))
    (hp : (p' = q ∧ cp' = cq) ∨ (p' = p ∧ cp' = cp) ∨ (p' = d ∧ cp' = cd))
    (hd : (d' = q ∧ cd' = cq) ∨ (d' = p ∧ cd' = cp) ∨ (d' = d ∧ cd' = cd)) : τ = τ' := by
  obtain ⟨hc, m, hm, hdm⟩ := h.facts
  obtain ⟨hc', m', hm', hdm'⟩ := h'.facts
  have self : ∀ z, SP.cr z z = 0 := fun z => by simp only [SP.cr]; ring
  have hqp : q ≠ p := by rintro rfl; exact hc (self _)
  have hq0 : q ≠ 0 := by rintro rfl; simp [SP.cr] at hc
  have hq0' : q' ≠ 0 := by rintro rfl; simp [SP.cr] at hc'
  have hdp' : d' ≠ p' := by
    intro h; rw [hdm'] at h
    have : (m' : ℂ) * q' = 0 := by linear_combination h
    rcases mul_eq_zero.1 this with h | h
    · exact hm'.ne' (by exact_mod_cast h)
    · exact hq0' h
  have hdq' : d' ≠ q' := by
    intro h; rw [hdm'] at h
    have := SP.indep hc' (a := 1) (b := 1 - m') (by push_cast; linear_combination h)
    linarith [this.1]
  rcases hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases hd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    first
    | exact h.unique h'
    | exact (h.no_swap h').elim
    | exact absurd (self _) hc'
    | exact absurd rfl hdp'
    | exact absurd rfl hdq'
    | exfalso
  · -- `(q, d, p)`
    have := SP.indep hc (a := 0) (b := m + m') (by push_cast; linear_combination hdm' + hdm)
    linarith [this.2]
  · -- `(p, d, q)`
    have := SP.indep hc (a := 1 + m') (b := 1 - m) (by push_cast; linear_combination -hdm' - hdm)
    linarith [this.1]
  · -- `(d, q, p)`
    have := SP.indep hc (a := 1 - m') (b := 1 + m' * m)
      (by push_cast; linear_combination hdm' + (m' : ℂ) * hdm)
    nlinarith [this.2, mul_pos hm' hm]
  · -- `(d, p, q)`
    have := SP.indep hc (a := 1 + m') (b := 1 - m' * m)
      (by push_cast; linear_combination -hdm' - (m' : ℂ) * hdm)
    linarith [this.1]

/-- Three different robots, none of them at the robot that looks. -/
theorem SP.Pt.ne {q p d τ : ℂ} {cq cp cd : Bool} (h : SP.Pt q p d cq cp cd τ) :
    q ≠ 0 ∧ p ≠ 0 ∧ d ≠ 0 ∧ q ≠ p ∧ q ≠ d ∧ p ≠ d := by
  obtain ⟨hc, m, hm, hd⟩ := h.facts
  have hq0 : q ≠ 0 := by rintro rfl; simp [SP.cr] at hc
  refine ⟨hq0, ?_, ?_, ?_, ?_, ?_⟩
  · rintro rfl; simp [SP.cr] at hc
  · intro h; rw [hd] at h
    have := SP.indep hc (a := 1) (b := -m) (by push_cast; linear_combination h)
    linarith [this.1]
  · rintro rfl; apply hc; simp only [SP.cr]; ring
  · intro h; rw [hd] at h
    have := SP.indep hc (a := 1) (b := 1 - m) (by push_cast; linear_combination -h)
    linarith [this.1]
  · intro h; rw [hd] at h
    have : (m : ℂ) * q = 0 := by linear_combination -h
    rcases mul_eq_zero.1 this with h | h
    · exact hm.ne' (by exact_mod_cast h)
    · exact hq0 h

/-- The colour of a robot of the rectangle: it waits, or it has moved. -/
def SP.cl {L : Type} (k : Fin 7) (c : Bool) : SP.Col (Option L) := if c then .home k else .wait k none

theorem SP.cl_inj {L : Type} {k : Fin 7} {c c' : Bool} (h : SP.cl (L := L) k c = SP.cl k c') :
    c = c' := by cases c <;> cases c' <;> simp [SP.cl] at h ⊢

/-- The view `W` of a robot of the rectangle that waits, all others waiting or arrived. -/
def SP.Pat {L : Type} (W : Finset (ℂ × SP.Col (Option L))) (τ : ℂ) : Prop :=
  ∃ k q p d cq cp cd, SP.Pt q p d cq cp cd τ ∧ ∀ y, y ∈ W ↔
    y = (0, .wait k none) ∨ y = (q, SP.cl k cq) ∨ y = (p, SP.cl k cp) ∨ y = (d, SP.cl k cd)

theorem SP.Pat.unique {L : Type} {W : Finset (ℂ × SP.Col (Option L))} {τ τ' : ℂ}
    (h : SP.Pat W τ) (h' : SP.Pat W τ') : τ = τ' := by
  obtain ⟨k, q, p, d, cq, cp, cd, hP, hW⟩ := h
  obtain ⟨k', q', p', d', cq', cp', cd', hP', hW'⟩ := h'
  obtain ⟨n1, n2, n3, _⟩ := hP.ne
  obtain ⟨n1', n2', n3', _⟩ := hP'.ne
  have hk : k' = k := by
    rcases (hW _).1 ((hW' (0, .wait k' none)).2 (Or.inl rfl)) with h | h | h | h
    · simpa using h
    · exact absurd (congrArg Prod.fst h).symm n1
    · exact absurd (congrArg Prod.fst h).symm n2
    · exact absurd (congrArg Prod.fst h).symm n3
  subst hk
  have key : ∀ z c, z ≠ 0 → (z, SP.cl k' c) ∈ W →
      (z = q ∧ c = cq) ∨ (z = p ∧ c = cp) ∨ (z = d ∧ c = cd) := by
    intro z c hz h
    rcases (hW _).1 h with h | h | h | h
    · exact absurd (congrArg Prod.fst h) hz
    · exact Or.inl ⟨congrArg Prod.fst h, SP.cl_inj (congrArg Prod.snd h)⟩
    · exact Or.inr (Or.inl ⟨congrArg Prod.fst h, SP.cl_inj (congrArg Prod.snd h)⟩)
    · exact Or.inr (Or.inr ⟨congrArg Prod.fst h, SP.cl_inj (congrArg Prod.snd h)⟩)
  exact hP.perm hP' (key _ _ n1' ((hW' _).2 (Or.inr (Or.inl rfl))))
    (key _ _ n2' ((hW' _).2 (Or.inr (Or.inr (Or.inl rfl)))))
    (key _ _ n3' ((hW' _).2 (Or.inr (Or.inr (Or.inr rfl)))))

/-- The sign of a flag. -/
def SP.sg (b : Bool) : ℝ := if b then 1 else -1

/-- The point of the rectangle with the signs `b₁`, `b₂`; `X` is `β` before the move, `α` after it. -/
noncomputable def SP.pt (o e ε : ℂ) (α X : ℝ) (b₁ b₂ : Bool) : ℂ :=
  o + ((SP.sg b₁ * X : ℝ) : ℂ) * e + ((SP.sg b₂ * α : ℝ) : ℂ) * (ε * e)

/-- The pattern that a waiting robot of the rectangle sees. -/
theorem SP.rect_pt {o e ε : ℂ} {α β : ℝ} (he : ‖e‖ = 1) (hε : ε = Complex.I ∨ ε = -Complex.I)
    (h0 : 0 < α) (hab : α < β) {ρ : ℝ} (hρ : 0 < ρ) {g : ℂ → ℂ} (hg : SP.Sim ρ g) {b₁ b₂ : Bool}
    (hown : g (SP.pt o e ε α β b₁ b₂) = 0) (cq cp cd : Bool) :
    SP.Pt (g (SP.pt o e ε α (SP.xc α β cq) (!b₁) b₂)) (g (SP.pt o e ε α (SP.xc α β cp) b₁ (!b₂)))
      (g (SP.pt o e ε α (SP.xc α β cd) (!b₁) (!b₂))) cq cp cd (g (SP.pt o e ε α α b₁ b₂)) := by
  have hsc : ∀ c, SP.xc (ρ * α) (ρ * β) c = ρ * SP.xc α β c := by
    intro c; unfold SP.xc; split_ifs <;> rfl
  obtain ⟨a, b, ha, hg⟩ := hg
  have hρ' : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
  obtain ⟨a', rfl⟩ : ∃ a', a = ρ * a' := ⟨a / ρ, by field_simp⟩
  have ha' : ‖a'‖ = 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ.le] at ha
    exact mul_left_cancel₀ hρ.ne' (by rw [ha, mul_one])
  have hn : ∀ b, ‖((-SP.sg b : ℝ) : ℂ)‖ = 1 := by intro b; cases b <;> simp [SP.sg]
  rcases hg with hg | hg
  · refine ⟨((-SP.sg b₁ : ℝ) : ℂ) * a' * e, ((SP.sg b₁ * SP.sg b₂ : ℝ) : ℂ) * ε, ρ * α, ρ * β,
      by rw [norm_mul, norm_mul, hn, ha', he]; norm_num, ?_, by positivity,
      mul_lt_mul_of_pos_left hab hρ, ?_, ?_, ?_, ?_⟩
    · rcases hε with rfl | rfl <;> cases b₁ <;> cases b₂ <;> simp [SP.sg]
    all_goals
      rw [hg] at hown ⊢
      try simp only [hsc]
      rw [← sub_zero (_ + b), ← hown]
      simp only [SP.pt]
      cases b₁ <;> cases b₂ <;> simp only [SP.sg, Bool.not_true, Bool.not_false, ite_true,
        Bool.false_eq_true, ite_false] <;> push_cast <;> ring
  · refine ⟨((-SP.sg b₁ : ℝ) : ℂ) * a' * starRingEnd ℂ e,
      ((SP.sg b₁ * SP.sg b₂ : ℝ) : ℂ) * starRingEnd ℂ ε, ρ * α, ρ * β,
      by rw [norm_mul, norm_mul, hn, ha', Complex.norm_conj, he]; norm_num, ?_, by positivity,
      mul_lt_mul_of_pos_left hab hρ, ?_, ?_, ?_, ?_⟩
    · rcases hε with rfl | rfl <;> cases b₁ <;> cases b₂ <;> simp [SP.sg]
    all_goals
      rw [hg] at hown ⊢
      try simp only [hsc]
      rw [← sub_zero (_ + b), ← hown]
      simp only [SP.pt, map_add, map_mul, Complex.conj_ofReal]
      cases b₁ <;> cases b₂ <;> simp only [SP.sg, Bool.not_true, Bool.not_false, ite_true,
        Bool.false_eq_true, ite_false] <;> push_cast <;> ring

/-- The start is a rectangle that is not a square. -/
def SP.IsR (S : Finset ℂ) : Prop :=
  S.card = 4 ∧ (∃ o, ∀ x ∈ S, 2 * o - x ∈ S) ∧ ¬ SP.RegSet 4 S

open Classical in
theorem SP.IsR.image {S : Finset ℂ} (h : SP.IsR S) {ρ : ℝ} (hρ : 0 < ρ) {g : ℂ → ℂ}
    (hg : SP.Sim ρ g) : SP.IsR (S.image g) := by
  obtain ⟨h1, ⟨o, h2⟩, h3⟩ := h
  refine ⟨by rw [Finset.card_image_of_injective _ (hg.inj hρ), h1], ⟨g o, fun x hx => ?_⟩, fun h => ?_⟩
  · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
    refine Finset.mem_image.2 ⟨_, h2 y hy, ?_⟩
    obtain ⟨a, b, _, hg | hg⟩ := hg
    · rw [hg, hg, hg]; ring
    · rw [hg, hg, hg, map_sub, map_mul, Complex.conj_ofNat]; ring
  · obtain ⟨k, hk, k1, _⟩ := hg.inv hρ
    have := h.image (inv_pos.2 hρ) hk
    rw [SP.image_inv k1] at this
    exact h3 this

open Classical in
theorem SP.isR_image {S : Finset ℂ} {ρ : ℝ} (hρ : 0 < ρ) {g : ℂ → ℂ} (hg : SP.Sim ρ g) :
    SP.IsR (S.image g) ↔ SP.IsR S := by
  refine ⟨fun h => ?_, fun h => h.image hρ hg⟩
  obtain ⟨k, hk, k1, _⟩ := hg.inv hρ
  have := h.image (inv_pos.2 hρ) hk
  rwa [SP.image_inv k1] at this

/-- Coordinates of the rectangle. -/
theorem SP.rect_coords {S : Finset ℂ} (h : SP.IsR S) {o : ℂ} {r : ℝ} (hr : 0 < r)
    (hS : ∀ x ∈ S, ‖x - o‖ = r) : ∃ (e ε : ℂ) (α β : ℝ), ‖e‖ = 1 ∧
      (ε = Complex.I ∨ ε = -Complex.I) ∧ 0 < α ∧ α < β ∧
      ∀ z, z ∈ S ↔ ∃ b₁ b₂, z = SP.pt o e ε α β b₁ b₂ := by
  classical
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hr0 : 0 < r⁻¹ := inv_pos.2 hr
  have hg : SP.Sim r⁻¹ fun z => (r : ℂ)⁻¹ * z + -((r : ℂ)⁻¹ * o) :=
    ⟨_, _, by rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg hr.le], Or.inl fun _ => rfl⟩
  obtain ⟨h4, ⟨o', ho'⟩, hR⟩ := h.image hr0 hg
  set T := S.image fun z => (r : ℂ)⁻¹ * z + -((r : ℂ)⁻¹ * o) with hT
  have hU : ∀ x ∈ T, ‖x‖ = 1 := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
    rw [show (r : ℂ)⁻¹ * y + -((r : ℂ)⁻¹ * o) = (r : ℂ)⁻¹ * (y - o) by ring, norm_mul, hS y hy,
      norm_inv, Complex.norm_real, Real.norm_of_nonneg hr.le, inv_mul_cancel₀ hr.ne']
  -- the centre of the half-turn is the centre of the circle
  have hneg : ∀ x ∈ T, -x ∈ T := by
    obtain ⟨ω, _, hω⟩ := SP.unit_sim (by omega) hU one_pos
      (g := fun z => 2 * o' - z) ⟨-1, 2 * o', by simp, Or.inl fun z => by ring⟩ ho'
    have h0 : 2 * o' = 0 := by
      rcases hω with h | h <;> simpa using h 0
    intro x hx
    have := ho' x hx
    rwa [h0, zero_sub] at this
  have hsq : ∀ x ∈ T, x.re * x.re + x.im * x.im = 1 := fun x hx => by
    have := Complex.sq_norm x; rw [hU x hx, Complex.normSq_apply] at this; linarith
  -- the pairs `x`, `-x` and `y`, `-y`
  obtain ⟨x, hx⟩ := Finset.card_pos.1 (by omega : 0 < T.card)
  obtain ⟨y, hy, hyx⟩ : ∃ y ∈ T, y ∉ ({x, -x} : Finset ℂ) := by
    by_contra hc
    push Not at hc
    have := (Finset.card_le_card (fun z hz => hc z hz : T ⊆ {x, -x})).trans Finset.card_le_two
    omega
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hyx
  obtain ⟨y, hy, hyx, hd⟩ : ∃ y ∈ T, (y ≠ x ∧ y ≠ -x) ∧ x.re * y.re + x.im * y.im ≤ 0 := by
    rcases le_total (x.re * y.re + x.im * y.im) 0 with h | h
    · exact ⟨y, hy, hyx, h⟩
    · exact ⟨-y, hneg y hy, ⟨fun h => hyx.2 (by rw [← h, neg_neg]), fun h => hyx.1 (neg_injective h)⟩,
        by simp only [Complex.neg_re, Complex.neg_im]; linarith⟩
  have hne : ∀ x ∈ T, x ≠ -x := fun x hx h =>
    SP.ne_zero (hU x hx) (by linear_combination h / 2)
  have hT4 : ({x, -x, y, -y} : Finset ℂ) = T := by
    apply Finset.eq_of_subset_of_card_le
    · intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl
      · exact hx
      · exact hneg _ hx
      · exact hy
      · exact hneg _ hy
    · rw [h4, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair (hne y hy)]
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨fun h => hyx.2 h.symm, fun h => hyx.1 (neg_injective h).symm⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨hne x hx, fun h => hyx.1 h.symm, fun h => hyx.2 (by rw [h, neg_neg])⟩
  have hx2 := hsq x hx
  have hy2 := hsq y hy
  have hd : x.re * y.re + x.im * y.im < 0 := by
    refine lt_of_le_of_ne hd fun h0 => hR ?_
    -- perpendicular diagonals: a square
    have h1 : x ^ 2 + y ^ 2 = 0 := by
      have hxc := SP.conj_inv (hU x hx)
      have hyc := SP.conj_inv (hU y hy)
      have h2 : x * starRingEnd ℂ y + starRingEnd ℂ x * y = 0 := by
        apply Complex.ext
        · simp; linarith
        · simp; ring
      linear_combination x * y * h2 - x ^ 2 * hyc - y ^ 2 * hxc
    refine SP.regSet_of (o := 0) (κ := x ^ 4) (by norm_num) (pow_ne_zero _ (SP.ne_zero (hU x hx))) h4
      fun z hz => ?_
    rw [← hT4] at hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · ring
    · ring
    · linear_combination (z ^ 2 - x ^ 2) * h1
    · linear_combination (y ^ 2 - x ^ 2) * h1
  -- half the sides
  set A := (x + y) / 2 with hA
  set B := (y - x) / 2 with hB
  clear_value A B
  have hA0 : A ≠ 0 := by
    intro h; apply hyx.2; linear_combination 2 * h - 2 * hA
  have hB0 : B ≠ 0 := by
    intro h; apply hyx.1; linear_combination 2 * h - 2 * hB
  have hAp : 0 < ‖A‖ := norm_pos_iff.2 hA0
  have hBp : 0 < ‖B‖ := norm_pos_iff.2 hB0
  have hA' : (‖A‖ : ℂ) ≠ 0 := by exact_mod_cast hAp.ne'
  have hB' : (‖B‖ : ℂ) ≠ 0 := by exact_mod_cast hBp.ne'
  have hAre : A.re = (x.re + y.re) / 2 := by rw [hA]; simp
  have hAim : A.im = (x.im + y.im) / 2 := by rw [hA]; simp
  have hBre : B.re = (y.re - x.re) / 2 := by rw [hB]; simp
  have hBim : B.im = (y.im - x.im) / 2 := by rw [hB]; simp
  have hAB : ‖A‖ < ‖B‖ := by
    apply lt_of_pow_lt_pow_left₀ 2 hBp.le
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply, hAre, hAim,
      hBre, hBim]
    nlinarith
  have hperp : A.re * B.re + A.im * B.im = 0 := by
    rw [hAre, hAim, hBre, hBim]; linarith
  obtain ⟨ε, hε, hAε⟩ : ∃ ε : ℂ, (ε = Complex.I ∨ ε = -Complex.I) ∧
      A = (‖A‖ : ℂ) * (ε * (B / ‖B‖)) := by
    set ε : ℂ := A / B * (‖B‖ / ‖A‖) with hεd
    have hn : ‖ε‖ = 1 := by
      rw [hεd, norm_mul, norm_div, norm_div, Complex.norm_real, Complex.norm_real, norm_norm,
        norm_norm]; field_simp
    have hre : ε.re = 0 := by
      have : ε = ((‖B‖ / ‖A‖ : ℝ) : ℂ) * (A / B) := by rw [hεd]; push_cast; ring
      rw [this, Complex.re_ofReal_mul, Complex.div_re, ← add_div, hperp, zero_div, mul_zero]
    have him : ε.im * ε.im = 1 := by
      have := Complex.sq_norm ε; rw [hn, Complex.normSq_apply, hre] at this; linarith
    refine ⟨ε, ?_, by rw [hεd]; field_simp⟩
    rcases mul_self_eq_one_iff.1 him with h | h
    · exact Or.inl (Complex.ext (by simpa using hre) (by simpa using h))
    · exact Or.inr (Complex.ext (by simpa using hre) (by simpa using h))
  have hBe : B = (‖B‖ : ℂ) * (B / ‖B‖) := by field_simp
  refine ⟨B / ‖B‖, ε, r * ‖A‖, r * ‖B‖, by simp [hBp.ne'], hε, by positivity,
    mul_lt_mul_of_pos_left hAB hr, fun z => ?_⟩
  have hpt : ∀ b₁ b₂, SP.pt o (B / ‖B‖) ε (r * ‖A‖) (r * ‖B‖) b₁ b₂ =
      o + r * (SP.sg b₁ * B + SP.sg b₂ * A) := by
    intro b₁ b₂
    unfold SP.pt; push_cast
    linear_combination -(r : ℂ) * SP.sg b₁ * hBe - (r : ℂ) * SP.sg b₂ * hAε
  have hz : z ∈ S ↔ (r : ℂ)⁻¹ * z + -((r : ℂ)⁻¹ * o) ∈ T := by
    rw [hT, Finset.mem_image]
    exact ⟨fun h => ⟨z, h, rfl⟩, fun ⟨w, hw, h⟩ => hg.inj hr0 h ▸ hw⟩
  have hz' : ∀ w, (r : ℂ)⁻¹ * z + -((r : ℂ)⁻¹ * o) = w ↔ z = o + r * w := by
    intro w
    constructor
    · rintro rfl; field_simp; ring
    · rintro rfl; field_simp; ring
  rw [hz, ← hT4]
  simp only [Finset.mem_insert, Finset.mem_singleton, hz', hpt]
  have ex : x = -B + A := by rw [hA, hB]; ring
  have ey : y = B + A := by rw [hA, hB]; ring
  constructor
  · rintro (h | h | h | h)
    · exact ⟨false, true, by
        rw [h]; simp only [SP.sg, ite_true, Bool.false_eq_true, ite_false]
        push_cast; linear_combination (r : ℂ) * ex⟩
    · exact ⟨true, false, by
        rw [h]; simp only [SP.sg, ite_true, Bool.false_eq_true, ite_false]
        push_cast; linear_combination -(r : ℂ) * ex⟩
    · exact ⟨true, true, by
        rw [h]; simp only [SP.sg, ite_true]
        push_cast; linear_combination (r : ℂ) * ey⟩
    · exact ⟨false, false, by
        rw [h]; simp only [SP.sg, Bool.false_eq_true, ite_false]
        push_cast; linear_combination -(r : ℂ) * ey⟩
  · rintro ⟨b₁, b₂, h⟩
    cases b₁ <;> cases b₂ <;>
      simp only [SP.sg, ite_true, Bool.false_eq_true, ite_false] at h <;> push_cast at h
    · exact Or.inr (Or.inr (Or.inr (by rw [h]; linear_combination (r : ℂ) * ey)))
    · exact Or.inl (by rw [h]; linear_combination -(r : ℂ) * ex)
    · exact Or.inr (Or.inl (by rw [h]; linear_combination (r : ℂ) * ex))
    · exact Or.inr (Or.inr (Or.inl (by rw [h]; linear_combination -(r : ℂ) * ey)))

/-! ## Part 8: the labels, the moves, and the theorem -/

open Classical in
/-- The two points of a pair, in a fixed order. -/
noncomputable def SP.ord (D : Finset ℂ) : ℂ × ℂ :=
  if h : ∃ x : ℂ × ℂ, x.1 ≠ x.2 ∧ D = {x.1, x.2} then h.choose else 0

theorem SP.ord_spec {D : Finset ℂ} (h : D.card = 2) :
    (SP.ord D).1 ≠ (SP.ord D).2 ∧ D = {(SP.ord D).1, (SP.ord D).2} := by
  classical
  obtain ⟨a, b, hab, hD⟩ := Finset.card_eq_two.1 h
  have h' : ∃ x : ℂ × ℂ, x.1 ≠ x.2 ∧ D = {x.1, x.2} := ⟨(a, b), hab, hD⟩
  have e : SP.ord D = h'.choose := dite_eq_left h'
  rw [e]; exact h'.choose_spec

open Classical in
/-- The label of a robot from the start that it sees: `none` for a landmark, `some none` in a
rectangle, and otherwise the coefficient of the target. -/
noncomputable def SP.labF (Ω : Finset ℂ) (F : Finset ℂ → Finset ℂ × (ℂ → ℂ)) (V : Finset P) :
    Option (Option Ω) :=
  if SP.IsR (V.image SP.toC) then some none
  else if (0 : ℂ) ∈ (F (V.image SP.toC)).1 then none
  else if h : ∃ w : Ω, (F (V.image SP.toC)).2 0 = (SP.ord (F (V.image SP.toC)).1).1 +
    w * ((SP.ord (F (V.image SP.toC)).1).2 - (SP.ord (F (V.image SP.toC)).1).1) then
    some (some h.choose) else none

open Classical in
/-- The landmarks that a robot sees. -/
noncomputable def SP.marks {L : Type} (V : Finset (P × SP.Col L)) : Finset ℂ :=
  (V.filter fun x => ∃ k, x.2 = .still k).image fun x => SP.toC x.1

open Classical in
/-- The move of a waiting robot. -/
noncomputable def SP.goF (Ω : Finset ℂ) : Option Ω → Finset (P × SP.Col (Option Ω)) → Option P
  | some w, V => if (SP.marks V).card = 2 then
      some (SP.ofC ((SP.ord (SP.marks V)).1 +
        w * ((SP.ord (SP.marks V)).2 - (SP.ord (SP.marks V)).1))) else none
  | none, V => if h : ∃ τ, SP.Pat (V.image fun x => (SP.toC x.1, x.2)) τ then
      some (SP.ofC h.choose) else none

/-- A move that is right on the complex plane is right in the plane. -/
theorem SP.move_ok {f : Frame} {p : P} {g : ℂ → ℂ} (hg : ∀ v, SP.toC (loc f (v - p)) = g (SP.toC v))
    (z : ℂ) : p + glo f (SP.ofC (g z)) = SP.ofC z := by
  rw [← SP.toC_ofC z, ← hg, SP.ofC_toC, SP.glo_loc, SP.toC_ofC]; abel

open Classical in
/-- The view of the start on the complex plane. -/
theorem SP.view_im {n : ℕ} {c : Config n} {f : Frame} {p : P} {g : ℂ → ℂ} (hg : ∀ v, SP.toC (loc f (v - p)) = g (SP.toC v)) :
    (Finset.univ.image fun j => loc f (c j - p)).image SP.toC =
      (Finset.univ.image fun j => SP.toC (c j)).image g := by
  rw [Finset.image_image, Finset.image_image]
  exact Finset.image_congr fun j _ => hg (c j)

open Classical in
/-- **The track of a start with a plan.** -/
theorem SP.track_plan {Ω : Finset ℂ} {F : Finset ℂ → Finset ℂ × (ℂ → ℂ)} {n : ℕ} {c : Config n}
    {o : P} {r : ℝ} (hn : 3 ≤ n) (hinj : Function.Injective c)
    (hcirc : ∀ i, dist (c i) o = r)
    (hR : ¬ SP.IsR (Finset.univ.image fun j => SP.toC (c j))) {Λ : Finset ℂ} {σ : ℂ → ℂ}
    (hc : ∀ w ∈ Ω, starRingEnd ℂ w ∈ Ω)
    (hQ : SP.Q Ω (Finset.univ.image fun j => SP.toC (c j)) Λ σ)
    (hF : ∀ ρ g, 0 < ρ → SP.Sim ρ g →
      (F ((Finset.univ.image fun j => SP.toC (c j)).image g)).1 = Λ.image g ∧
      ∀ x ∈ Finset.univ.image fun j => SP.toC (c j),
        (F ((Finset.univ.image fun j => SP.toC (c j)).image g)).2 (g x) = g (σ x))
    (f : Fin n → Frame) : ∃ t l, SP.Track (SP.labF Ω F) (SP.goF Ω) c t f l ∧ IsRegularPolygon t := by
  set S := Finset.univ.image fun j => SP.toC (c j) with hS
  have hmem : ∀ j, SP.toC (c j) ∈ S := fun j => Finset.mem_image_of_mem _ (Finset.mem_univ j)
  have hcard : S.card = n := by
    rw [hS, Finset.card_image_of_injective _ fun i j h => hinj (SP.toC_inj h)]; simp
  obtain ⟨q1, q2, q3, q4, q5⟩ := hQ
  let t : Config n := fun i => SP.ofC (σ (SP.toC (c i)))
  have htC : ∀ i, SP.toC (t i) = σ (SP.toC (c i)) := fun i => SP.toC_ofC _
  have htinj : Function.Injective t := fun i j hij =>
    hinj (SP.toC_inj (q2 (Finset.mem_coe.2 (hmem i)) (Finset.mem_coe.2 (hmem j))
      (by rw [← htC, ← htC, hij])))
  obtain ⟨o₁, κ, hκ, hreg⟩ := q1
  rw [hcard] at hreg
  obtain ⟨hregt, r₁, hr₁⟩ := SP.regular_of hn htinj (o := o₁) hκ fun i =>
    (hreg _).1 (by rw [htC]; exact Finset.mem_image_of_mem σ (hmem i))
  let l : Fin n → Option (Option Ω) := fun i =>
    SP.labF Ω F (Finset.univ.image fun j => loc (f i) (c j - c i))
  -- the label of a robot
  have hl : ∀ i, (SP.toC (c i) ∈ Λ ∧ l i = none) ∨ (SP.toC (c i) ∉ Λ ∧ Λ.card = 2 ∧
      ∃ w, l i = some (some w) ∧ ∀ g, (∀ v, SP.toC (loc (f i) (v - c i)) = g (SP.toC v)) →
        SP.Sim (f i).scale g → g (σ (SP.toC (c i))) = (SP.ord (Λ.image g)).1 +
          w * ((SP.ord (Λ.image g)).2 - (SP.ord (Λ.image g)).1)) := by
    intro i
    obtain ⟨g, hg, g1, g2⟩ := SP.view_sim (f i) (c i)
    have hsc := (f i).scale_pos
    have hgi := hg.inj hsc
    have hV := SP.view_im (c := c) g1
    obtain ⟨F1, F2⟩ := hF _ g hsc hg
    have F2 := F2 _ (hmem i)
    rw [g2] at F2
    have hR' : ¬ SP.IsR ((Finset.univ.image fun j => loc (f i) (c j - c i)).image SP.toC) := by
      rw [hV, SP.isR_image hsc hg]; exact hR
    have h0 : (0 : ℂ) ∈ Λ.image g ↔ SP.toC (c i) ∈ Λ := by
      rw [← g2, Finset.mem_image]
      exact ⟨fun ⟨x, hx, h⟩ => hgi h ▸ hx, fun h => ⟨_, h, rfl⟩⟩
    by_cases hi : SP.toC (c i) ∈ Λ
    · left
      refine ⟨hi, ?_⟩
      simp only [l, SP.labF]
      rw [ite_eq_right hR', ite_eq_left (by rw [hV, F1]; exact h0.2 hi)]
    · right
      rcases q5 with h | ⟨h2, h3, _⟩
      · exact absurd (h ▸ hmem i) hi
      · have hD : (Λ.image g).card = 2 := by rw [Finset.card_image_of_injective _ hgi, h2]
        obtain ⟨o1, o2⟩ := SP.ord_spec hD
        have hm1 : (SP.ord (Λ.image g)).1 ∈ Λ.image g := by
          exact (Finset.ext_iff.1 o2 _).2 (by simp)
        have hm2 : (SP.ord (Λ.image g)).2 ∈ Λ.image g := by
          exact (Finset.ext_iff.1 o2 _).2 (by simp)
        obtain ⟨u, hu, hu'⟩ := Finset.mem_image.1 hm1
        obtain ⟨v, hv, hv'⟩ := Finset.mem_image.1 hm2
        obtain ⟨w, hw, hσ⟩ := h3 u hu v hv (by rintro rfl; exact o1 (hu'.symm.trans hv')) _ (hmem i)
        have hex : ∃ w : Ω, g (σ (SP.toC (c i))) = (SP.ord (Λ.image g)).1 +
            w * ((SP.ord (Λ.image g)).2 - (SP.ord (Λ.image g)).1) := by
          rw [← hu', ← hv', hσ]
          obtain ⟨a, b, _, h | h⟩ := hg
          · exact ⟨⟨w, hw⟩, by rw [h, h, h]; ring⟩
          · exact ⟨⟨_, hc w hw⟩, by rw [h, h, h]; simp only [map_add, map_mul, map_sub]; ring⟩
        have hex' : ∃ w : Ω, (F ((Finset.univ.image fun j => loc (f i) (c j - c i)).image SP.toC)).2 0 =
            (SP.ord (F ((Finset.univ.image fun j => loc (f i) (c j - c i)).image SP.toC)).1).1 +
            w * ((SP.ord (F ((Finset.univ.image fun j => loc (f i) (c j - c i)).image SP.toC)).1).2 -
            (SP.ord (F ((Finset.univ.image fun j => loc (f i) (c j - c i)).image SP.toC)).1).1) := by
          rw [hV, F1, F2]; exact hex
        refine ⟨hi, h2, hex'.choose, ?_, ?_⟩
        · simp only [l, SP.labF]
          rw [ite_eq_right hR', ite_eq_right (by rw [hV, F1]; exact fun h => hi (h0.1 h)),
            dite_eq_left hex']
        · intro g' hg' hs'
          have : g' = g := funext fun z => by
            rw [← SP.toC_ofC z, ← hg', ← g1]
          rw [this]
          have h := hex'.choose_spec
          generalize hex'.choose = w' at h
          rw [hV, F1, F2] at h
          exact h
  -- a robot that shows the label `none` is a landmark
  have hstill : ∀ (k k' : Fin 7) (pos : Config n) (col : Fin n → SP.Col (Option Ω)) (j : Fin n),
      ((col j = SP.lc k (l j) ∧ pos j = c j) ∨ (l j ≠ none ∧ col j = .gone k) ∨
        (l j ≠ none ∧ col j = .home k ∧ pos j = t j)) → col j = .still k' →
      SP.toC (c j) ∈ Λ ∧ pos j = c j := by
    intro k k' pos col j h hj
    rcases h with ⟨h1, h2⟩ | ⟨_, h1⟩ | ⟨_, h1, _⟩
    · refine ⟨?_, h2⟩
      rcases hl j with h | ⟨_, _, w, h, _⟩
      · exact h.1
      · rw [h1, h] at hj; cases hj
    · rw [h1] at hj; cases hj
    · rw [h1] at hj; cases hj
  refine ⟨t, l, ⟨hinj, htinj, ?_, SP.sees_all hinj hcirc, SP.sees_all htinj hr₁, fun i => rfl,
    ?_, ?_⟩, hregt⟩
  · intro i hi
    rcases hl i with h | ⟨_, _, w, h, _⟩
    · apply SP.toC_inj; rw [htC, q4 _ h.1]
    · rw [hi] at h; cases h
  · intro k pos col hst i a v ha hpi hv
    rcases hl i with h | ⟨_, h2, w, h, hw⟩
    · rw [h.2] at ha; cases ha
    · rw [h] at ha
      cases ha
      obtain ⟨g, hg, g1, _⟩ := SP.view_sim (f i) (c i)
      have hgi := hg.inj (f i).scale_pos
      simp only [SP.goF] at hv
      split_ifs at hv with hD
      have hsub : SP.marks (lview (f i) pos col i) ⊆ Λ.image g := by
        intro z hz
        simp only [SP.marks, Finset.mem_image, Finset.mem_filter] at hz
        obtain ⟨x, ⟨hx, k', hk'⟩, rfl⟩ := hz
        obtain ⟨j, _, rfl⟩ := SP.mem_lview.1 hx
        obtain ⟨m1, m2⟩ := hstill k k' pos col j (hst j) hk'
        exact Finset.mem_image.2 ⟨_, m1, by simp only [m2, hpi, g1]⟩
      have hE := Finset.eq_of_subset_of_card_le hsub
        (by rw [Finset.card_image_of_injective _ hgi, h2, hD])
      rw [hE, ← hw g g1 hg] at hv
      cases hv
      rw [SP.move_ok g1]
  · intro k pos col hst i a ha hpi _
    rcases hl i with h | ⟨hi, h2, w, h, _⟩
    · rw [h.2] at ha; cases ha
    · rw [h] at ha
      cases ha
      obtain ⟨g, hg, g1, _⟩ := SP.view_sim (f i) (c i)
      have hgi := hg.inj (f i).scale_pos
      rcases q5 with h | ⟨_, _, o', r', d1, d2⟩
      · exact absurd (h ▸ hmem i) hi
      have dc : ∀ j, dist (c j) (SP.ofC o') = r' := fun j => by
        rw [← SP.dist_toC, SP.toC_ofC]; exact d1 _ (hmem j)
      have dt : ∀ j, r' ≤ dist (t j) (SP.ofC o') := fun j => by
        rw [← SP.dist_toC, SP.toC_ofC, SP.toC_ofC]; exact d2 _ (hmem j)
      have hst' : ∀ j, (col j = SP.lc k (l j) ∧ pos j = c j) ∨ (l j ≠ none ∧ col j = .gone k) ∨
        (l j ≠ none ∧ col j = .home k ∧ pos j = t j) := fun j => (hst j).imp_right Or.inr
      have hE : SP.marks (lview (f i) pos col i) = Λ.image g := by
        apply Finset.Subset.antisymm
        · intro z hz
          simp only [SP.marks, Finset.mem_image, Finset.mem_filter] at hz
          obtain ⟨x, ⟨hx, k', hk'⟩, rfl⟩ := hz
          obtain ⟨j, _, rfl⟩ := SP.mem_lview.1 hx
          obtain ⟨m1, m2⟩ := hstill k k' pos col j (hst' j) hk'
          exact Finset.mem_image.2 ⟨_, m1, by simp only [m2, hpi, g1]⟩
        · intro z hz
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hz
          obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 (q3 hx)
          have hj : l j = none := by
            rcases hl j with h | h
            · exact h.2
            · exact absurd hx h.1
          have hcp : col j = .still k ∧ pos j = c j := by
            rcases hst j with h | h
            · rw [hj] at h; exact h
            · exact absurd hj h.1
          have hij : c i ≠ c j := fun h => hi (by rw [h]; exact hx)
          have hsee : SeesOpaque pos i j := by
            refine SP.sees_circle (show dist (pos i) (SP.ofC o') = r' by rw [hpi]; exact dc i) (by rw [hcp.2]; exact dc j)
              (by rw [hpi, hcp.2]; exact hij) fun m _ _ => ?_
            rcases hst m with h | h
            · rw [h.2]; exact (dc m).ge
            · rw [h.2.2]; exact dt m
          simp only [SP.marks, Finset.mem_image, Finset.mem_filter]
          exact ⟨_, ⟨SP.mem_lview.2 ⟨j, Or.inr hsee, rfl⟩, k, hcp.1⟩, by
            simp only [hcp.2, hpi, g1]⟩
      simp only [SP.goF]
      rw [ite_eq_left (by rw [hE, Finset.card_image_of_injective _ hgi, h2])]
      simp

theorem SP.sg_sq (b : Bool) : SP.sg b * SP.sg b = 1 := by cases b <;> simp [SP.sg]

theorem SP.sg_inj {b b' : Bool} (h : SP.sg b = SP.sg b') : b = b' := by
  cases b <;> cases b' <;> simp [SP.sg] at h ⊢ <;> norm_num at h

/-- The coordinates of a point of the rectangle. -/
theorem SP.pt_coords {o e ε : ℂ} {α X : ℝ} (he : ‖e‖ = 1) (hε : ε = Complex.I ∨ ε = -Complex.I)
    (b₁ b₂ : Bool) :
    SP.dt e (SP.pt o e ε α X b₁ b₂ - o) = SP.sg b₁ * X ∧
      SP.dt (ε * e) (SP.pt o e ε α X b₁ b₂ - o) = SP.sg b₂ * α := by
  have he2 : e.re * e.re + e.im * e.im = 1 := by
    have := Complex.sq_norm e; rw [he, Complex.normSq_apply] at this; linarith
  have e1 : SP.pt o e ε α X b₁ b₂ - o =
      ((SP.sg b₁ * X : ℝ) : ℂ) * e + ((SP.sg b₂ * α : ℝ) : ℂ) * (ε * e) := by unfold SP.pt; ring
  rw [e1]
  generalize SP.sg b₁ * X = A
  generalize SP.sg b₂ * α = B
  rcases hε with rfl | rfl <;> constructor <;>
    simp only [SP.dt, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.neg_re, Complex.neg_im, Complex.I_re,
      Complex.I_im]
  · linear_combination A * he2
  · linear_combination B * he2
  · linear_combination A * he2
  · linear_combination B * he2

open Classical in
/-- **The track of a rectangle.** -/
theorem SP.track_rect {Ω : Finset ℂ} {F : Finset ℂ → Finset ℂ × (ℂ → ℂ)} {n : ℕ} {c : Config n}
    {o : P} {r : ℝ} (hr : 0 < r) (hinj : Function.Injective c)
    (hcirc : ∀ i, dist (c i) o = r)
    (hR : SP.IsR (Finset.univ.image fun j => SP.toC (c j))) (f : Fin n → Frame) :
    ∃ t l, SP.Track (SP.labF Ω F) (SP.goF Ω) c t f l ∧ IsRegularPolygon t := by
  have hn : n = 4 := by
    have := hR.1
    rw [Finset.card_image_of_injective _ fun i j h => hinj (SP.toC_inj h)] at this
    simpa using this
  obtain ⟨e, ε, α, β, he, hε, h0, hab, hS⟩ := SP.rect_coords hR hr (o := SP.toC o) (fun x hx => by
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 hx
    rw [SP.dist_toC, hcirc])
  have hs : ∀ i, ∃ b : Bool × Bool, SP.toC (c i) = SP.pt (SP.toC o) e ε α β b.1 b.2 := fun i => by
    obtain ⟨b₁, b₂, h⟩ := (hS _).1 (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    exact ⟨(b₁, b₂), h⟩
  choose b hb using hs
  have hJ : ∀ b₁ b₂, ∃ j, b j = (b₁, b₂) := by
    intro b₁ b₂
    obtain ⟨j, _, hj⟩ := Finset.mem_image.1 ((hS _).2 ⟨b₁, b₂, rfl⟩)
    refine ⟨j, ?_⟩
    rw [hb j] at hj
    have h1 := SP.pt_coords (o := SP.toC o) (α := α) (X := β) he hε (b j).1 (b j).2
    rw [hj] at h1
    have h2 := SP.pt_coords (o := SP.toC o) (α := α) (X := β) he hε b₁ b₂
    have h3 := mul_right_cancel₀ (h0.trans hab).ne' (h1.1.symm.trans h2.1)
    have h4 := mul_right_cancel₀ h0.ne' (h1.2.symm.trans h2.2)
    exact Prod.ext (SP.sg_inj h3) (SP.sg_inj h4)
  have hbi : Function.Injective b := fun i j h =>
    hinj (SP.toC_inj (by rw [hb i, hb j, h]))
  let t : Config n := fun i => SP.ofC (SP.pt (SP.toC o) e ε α α (b i).1 (b i).2)
  have htC : ∀ i, SP.toC (t i) = SP.pt (SP.toC o) e ε α α (b i).1 (b i).2 := fun i => SP.toC_ofC _
  have htinj : Function.Injective t := by
    intro i j hij
    apply hbi
    have h1 := SP.pt_coords (o := SP.toC o) (α := α) (X := α) he hε (b i).1 (b i).2
    rw [← htC, hij, htC] at h1
    have h2 := SP.pt_coords (o := SP.toC o) (α := α) (X := α) he hε (b j).1 (b j).2
    exact Prod.ext (SP.sg_inj (mul_right_cancel₀ h0.ne' (h1.1.symm.trans h2.1)))
      (SP.sg_inj (mul_right_cancel₀ h0.ne' (h1.2.symm.trans h2.2)))
  have he0 : e ≠ 0 := SP.ne_zero he
  have hα0 : (α : ℂ) ≠ 0 := by exact_mod_cast h0.ne'
  obtain ⟨hregt, r₁, hr₁⟩ := SP.regular_of (o := SP.toC o) (κ := -4 * (α * e) ^ 4) (by omega) htinj
    (by simp [hα0, he0]) (fun i => by
      have hε2 : ε ^ 2 = -1 := by rcases hε with rfl | rfl <;> simp
      have hsq : ∀ b, ((SP.sg b : ℝ) : ℂ) ^ 2 = 1 := fun b => by
        have := SP.sg_sq b; rw [pow_two]; exact_mod_cast this
      rw [hn, htC]
      set s₁ : ℂ := ((SP.sg (b i).1 : ℝ) : ℂ) with hs1
      set s₂ : ℂ := ((SP.sg (b i).2 : ℝ) : ℂ) with hs2
      have e1 : SP.pt (SP.toC o) e ε α α (b i).1 (b i).2 - SP.toC o = (α * e) * (s₁ + s₂ * ε) := by
        unfold SP.pt; push_cast; ring
      have e2 : (s₁ + s₂ * ε) ^ 2 = 2 * (s₁ * s₂ * ε) := by
        linear_combination hsq (b i).1 + ε ^ 2 * hsq (b i).2 + hε2
      have e3 : (s₁ * s₂ * ε) ^ 2 = -1 := by
        rw [mul_pow, mul_pow, hε2, hsq, hsq]; ring
      rw [e1, show ((α * e) * (s₁ + s₂ * ε)) ^ 4 = (α * e) ^ 4 * ((s₁ + s₂ * ε) ^ 2) ^ 2 by ring, e2]
      linear_combination 4 * (α * e) ^ 4 * e3)
  -- the view of a waiting robot when nobody moves
  have hpat : ∀ (k : Fin 7) (pos : Config n) (col : Fin n → SP.Col (Option Ω)) (i : Fin n),
      pos i = c i → col i = .wait k none →
      (∀ j, (col j = .wait k none ∧ pos j = c j) ∨ (col j = .home k ∧ pos j = t j)) →
      (∀ j, (loc (f i) (pos j - pos i), col j) ∈ lview (f i) pos col i) →
      ∀ g, SP.Sim (f i).scale g → (∀ v, SP.toC (loc (f i) (v - c i)) = g (SP.toC v)) →
        g (SP.toC (c i)) = 0 →
        SP.Pat ((lview (f i) pos col i).image fun x => (SP.toC x.1, x.2)) (g (SP.toC (t i))) := by
    intro k pos col i hpi hci hst hall g hg g1 g2
    have hm : ∀ j, ∃ m : Bool, col j = SP.cl k m ∧
        SP.toC (pos j) = SP.pt (SP.toC o) e ε α (SP.xc α β m) (b j).1 (b j).2 := by
      intro j
      rcases hst j with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨false, by rw [h1]; rfl, by rw [h2, hb]; rfl⟩
      · exact ⟨true, by rw [h1]; rfl, by rw [h2, htC]; rfl⟩
    choose m m1 m2 using hm
    obtain ⟨jq, hq⟩ := hJ (!(b i).1) (b i).2
    obtain ⟨jp, hp⟩ := hJ (b i).1 (!(b i).2)
    obtain ⟨jd, hd⟩ := hJ (!(b i).1) (!(b i).2)
    have hown : g (SP.pt (SP.toC o) e ε α β (b i).1 (b i).2) = 0 := by rw [← hb, g2]
    have hP := SP.rect_pt he hε h0 hab (f i).scale_pos hg hown (m jq) (m jp) (m jd)
    rw [← htC] at hP
    have hv : ∀ j, (SP.toC (loc (f i) (pos j - pos i)), col j) =
        (g (SP.pt (SP.toC o) e ε α (SP.xc α β (m j)) (b j).1 (b j).2), SP.cl k (m j)) := by
      intro j; rw [hpi, g1, m2, ← m1]
    have hvi : (SP.toC (loc (f i) (pos i - pos i)), col i) = ((0 : ℂ), SP.Col.wait k none) := by
      rw [hpi, g1, g2, hci]
    refine ⟨k, _, _, _, _, _, _, hP, fun y => ?_⟩
    rw [Finset.mem_image]
    have eq := hv jq; rw [hq] at eq
    have ep := hv jp; rw [hp] at ep
    have ed := hv jd; rw [hd] at ed
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨j, _, rfl⟩ := SP.mem_lview.1 hx
      have hj4 : j = i ∨ j = jq ∨ j = jp ∨ j = jd := by
        have : b j = b i ∨ b j = b jq ∨ b j = b jp ∨ b j = b jd := by
          rw [hq, hp, hd]
          rcases b j with ⟨x, y⟩
          rcases b i with ⟨x', y'⟩
          cases x <;> cases y <;> cases x' <;> cases y' <;> simp
        exact this.imp (fun h => hbi h) (Or.imp (fun h => hbi h) (Or.imp (fun h => hbi h) fun h => hbi h))
      rcases hj4 with rfl | rfl | rfl | rfl
      · exact Or.inl hvi
      · exact Or.inr (Or.inl eq)
      · exact Or.inr (Or.inr (Or.inl ep))
      · exact Or.inr (Or.inr (Or.inr ed))
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨_, hall i, hvi⟩
      · exact ⟨_, hall jq, eq⟩
      · exact ⟨_, hall jp, ep⟩
      · exact ⟨_, hall jd, ed⟩
  let l : Fin n → Option (Option Ω) := fun _ => some none
  refine ⟨t, l, ⟨hinj, htinj, fun i hi => (by cases hi), SP.sees_all hinj hcirc,
    SP.sees_all htinj hr₁, fun i => ?_, ?_, ?_⟩, hregt⟩
  · obtain ⟨g, hg, g1, _⟩ := SP.view_sim (f i) (c i)
    simp only [l, SP.labF]
    rw [ite_eq_left]
    rw [SP.view_im (c := c) g1]
    exact hR.image (f i).scale_pos hg
  · intro k pos col hst i a v ha hpi hv
    cases ha
    obtain ⟨g, hg, g1, g2⟩ := SP.view_sim (f i) (c i)
    simp only [SP.goF] at hv
    split_ifs at hv with hD
    cases hv
    have hτ := hD.choose_spec
    generalize hD.choose = τ at hτ
    -- the pattern shows four robots
    have hc4 : ((lview (f i) pos col i).image Prod.fst).card = n := by
      apply le_antisymm
      · refine Finset.card_image_le.trans ?_
        unfold lview
        refine Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans (by simp))
      · obtain ⟨k', q, p, d, cq, cp, cd, hP, hW⟩ := hτ
        obtain ⟨n1, n2, n3, n4, n5, n6⟩ := hP.ne
        have h4 : ({0, q, p, d} : Finset ℂ).card = 4 := by
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair n6]
          · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨n4, n5⟩
          · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
            exact ⟨n1.symm, n2.symm, n3.symm⟩
        refine (hn.trans h4.symm).le.trans (le_trans (Finset.card_le_card ?_)
          (Finset.card_image_le (s := (lview (f i) pos col i).image Prod.fst) (f := SP.toC)))
        have hin : ∀ y ∈ (lview (f i) pos col i).image (fun x => (SP.toC x.1, x.2)),
            y.1 ∈ ((lview (f i) pos col i).image Prod.fst).image SP.toC := by
          intro y hy
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
          exact Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hx)
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl | rfl
        · exact hin _ ((hW _).2 (Or.inl rfl))
        · exact hin _ ((hW _).2 (Or.inr (Or.inl rfl)))
        · exact hin _ ((hW _).2 (Or.inr (Or.inr (Or.inl rfl))))
        · exact hin _ ((hW _).2 (Or.inr (Or.inr (Or.inr rfl))))
    have hall := fun j => SP.all_seen hc4 j
    have hng : ∀ j, col j ≠ .gone k := by
      intro j hj
      obtain ⟨k', q, p, d, cq, cp, cd, _, hW⟩ := hτ
      have hcl : ∀ c, (SP.cl k' c : SP.Col (Option Ω)) ≠ .gone k := by
        intro c; cases c <;> simp [SP.cl]
      have := (hW _).1 (Finset.mem_image_of_mem _ (hall j))
      simp only [hj, Prod.mk.injEq] at this
      rcases this with h | h | h | h
      · cases h.2
      · exact hcl _ h.2.symm
      · exact hcl _ h.2.symm
      · exact hcl _ h.2.symm
    have hst' : ∀ j, (col j = .wait k none ∧ pos j = c j) ∨ (col j = .home k ∧ pos j = t j) := by
      intro j
      rcases hst j with h | h | h
      · exact Or.inl h
      · exact absurd h.2 (hng j)
      · exact Or.inr h.2
    have hci : col i = .wait k none := by
      rcases hst' i with h | h
      · exact h.1
      · exfalso
        have h1 := congrArg SP.toC (hpi.symm.trans h.2)
        rw [hb, htC] at h1
        have h2 := (SP.pt_coords (o := SP.toC o) (α := α) (X := β) he hε (b i).1 (b i).2).1
        rw [h1, (SP.pt_coords (o := SP.toC o) (α := α) (X := α) he hε (b i).1 (b i).2).1] at h2
        have h3 := SP.sg_sq (b i).1
        have : α = β := by
          linear_combination SP.sg (b i).1 * h2 - (α - β) * h3
        exact hab.ne this
    have := hτ.unique (hpat k pos col i hpi hci hst' hall g hg g1 g2)
    rw [this, SP.move_ok g1, SP.ofC_toC]
  · intro k pos col hst i a ha hpi hci
    cases ha
    obtain ⟨g, hg, g1, g2⟩ := SP.view_sim (f i) (c i)
    have hst' : ∀ j, (col j = .wait k none ∧ pos j = c j) ∨ (col j = .home k ∧ pos j = t j) :=
      fun j => (hst j).imp_right And.right
    -- two robots on each long side: nobody is between two others
    have hco : ∀ j, SP.dt (ε * e) (SP.toC (pos j) - SP.toC o) = SP.sg (b j).2 * α := by
      intro j
      rcases hst' j with h | h
      · rw [h.2, hb]; exact (SP.pt_coords he hε _ _).2
      · rw [h.2, htC]; exact (SP.pt_coords he hε _ _).2
    have hsee : ∀ j, j ≠ i → SeesOpaque pos i j := by
      intro j hji m hmi hmj hmem
      obtain ⟨x, y, hx, hy, hxy, hm⟩ := hmem
      have h1 : SP.toC (pos m) - SP.toC o =
          (x : ℂ) * (SP.toC (pos i) - SP.toC o) + (y : ℂ) * (SP.toC (pos j) - SP.toC o) := by
        have hxy' : (x : ℂ) + y = 1 := by exact_mod_cast hxy
        have : SP.toC (pos m) = (x : ℂ) * SP.toC (pos i) + (y : ℂ) * SP.toC (pos j) := by
          rw [← hm]; apply Complex.ext <;> simp [SP.toC]
        rw [this]; linear_combination SP.toC o * hxy'
      have h2 : SP.sg (b m).2 * α = x * (SP.sg (b i).2 * α) + y * (SP.sg (b j).2 * α) := by
        rw [← hco, ← hco, ← hco, h1]
        simp only [SP.dt, Complex.add_re, Complex.add_im, Complex.re_ofReal_mul,
          Complex.im_ofReal_mul]; ring
      have h3 : SP.sg (b m).2 = x * SP.sg (b i).2 + y * SP.sg (b j).2 := by
        apply mul_right_cancel₀ h0.ne'; linarith
      have n1 : b m ≠ b i := fun h => hmi (hbi h)
      have n2 : b m ≠ b j := fun h => hmj (hbi h)
      have n3 : b j ≠ b i := fun h => hji (hbi h)
      generalize b m = bm at *
      generalize b i = bi at *
      generalize b j = bj at *
      obtain ⟨u1, u2⟩ := bm
      obtain ⟨v1, v2⟩ := bi
      obtain ⟨w1, w2⟩ := bj
      cases u2 <;> cases v2 <;> cases w2 <;>
        simp only [SP.sg, ite_true, Bool.false_eq_true, ite_false] at h3 <;>
        first
        | (exfalso; linarith)
        | (cases u1 <;> cases v1 <;> cases w1 <;> simp at n1 n2 n3)
    have hall : ∀ j, (loc (f i) (pos j - pos i), col j) ∈ lview (f i) pos col i := fun j =>
      SP.mem_lview.2 ⟨j, by
        by_cases h : j = i
        · exact Or.inl h
        · exact Or.inr (hsee j h), rfl⟩
    have h := hpat k pos col i hpi hci hst' hall g hg g1 g2
    simp only [SP.goF]
    rw [dite_eq_left ⟨_, h⟩]
    simp

/-- **From a circle to the regular polygon**, at most six robots. -/
theorem small_phase :
    Solvable (fun n c => OnCircle n c ∧ n ≤ 6 ∧ ¬ (5 ≤ n ∧ AllEquivalent (pts c))) Regular := by
  classical
  obtain ⟨Ω, hc, hplan⟩ := SP.exists_plan
  obtain ⟨F, hF⟩ := SP.choice Ω hc
  refine SP.solvable (SP.labF Ω F) (SP.goF Ω) fun n hn c hpre => ?_
  obtain ⟨⟨hinj, o, r, hr, hcirc⟩, hn6, hE⟩ := hpre
  refine ⟨hn6, fun f => ?_⟩
  by_cases hR : SP.IsR (Finset.univ.image fun j => SP.toC (c j))
  · exact SP.track_rect hr hinj hcirc hR f
  · have hcard : (Finset.univ.image fun j => SP.toC (c j)).card = n := by
      rw [Finset.card_image_of_injective _ fun i j h => hinj (SP.toC_inj h)]; simp
    have H : SP.Hyp (Finset.univ.image fun j => SP.toC (c j)) := by
      refine ⟨by rw [hcard]; exact hn, by rw [hcard]; exact hn6, fun h4 ho => ?_, fun h5 hT => ?_⟩
      · by_contra h; exact hR ⟨h4, ho, h⟩
      · rw [hcard] at h5
        refine hE ⟨h5, fun x hx y hy => ?_⟩
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hx
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 hy
        obtain ⟨g, g1, g2, g3⟩ := hT _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
          _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
        refine ⟨fun v => SP.ofC (g (SP.toC v)), fun a ha => ?_, ?_, fun a _ b _ => ?_⟩
        · obtain ⟨m, _, rfl⟩ := Finset.mem_image.1 ha
          have h1 : g (SP.toC (c m)) ∈ Finset.univ.image fun j => SP.toC (c j) := by
            rw [← g2]
            exact Finset.mem_image_of_mem g (Finset.mem_image_of_mem _ (Finset.mem_univ m))
          obtain ⟨m', _, h2⟩ := Finset.mem_image.1 h1
          simp only [← h2, SP.ofC_toC]
          exact Finset.mem_image_of_mem _ (Finset.mem_univ m')
        · simp only [g3, SP.ofC_toC]
        · rw [← SP.dist_toC, SP.toC_ofC, SP.toC_ofC, g1.dist, one_mul, SP.dist_toC]
    have hP := hplan _ H ⟨SP.toC o, r, hr, fun x hx => by
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 hx
      rw [SP.dist_toC, hcirc]⟩
    obtain ⟨Λ, σ, hQ, hF'⟩ := hF _ hP
    exact SP.track_plan hn hinj hcirc hR hc hQ hF' f

end MobilityMatters.Survey.UniformCircleFormation.Rows.OpaqueLightsConstant
