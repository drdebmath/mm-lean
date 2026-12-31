module

public import MobilityMatters.Assemble.LuminousTorusPhi1

@[expose] public section

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-!
# From `φ = 1` to `φ = 2` on the torus: every `φ = 1` algorithm is a `φ = 2` algorithm

**Linkage to the survey (artifact audit, hub task 331).**  Class: a supporting lemma file of row
proofs.  `Survey/ExplorationLuminous/GeneratedTorusPhi1.lean` uses it to carry the `φ = 2`
impossibilities (`TorusTwoRobotsFail`, `TorusThreeOneColourFail`) to `φ = 1`, for the rows
`obligation_lb_Darwich2023Torus_torus_fsync_perpetual_0`, `_1` and
`obligation_lb_Darwich2023Torus_torus_fsync_perpetual_chirality_0`, `_1`.  Reachable (root import).

An algorithm of the `φ = 1` torus model (`Assemble/LuminousTorusPhi1.lean`) is run in the
`φ = 2` torus model (`Assemble/LuminousTorus.lean`) by an algorithm that reads only the four
neighbours of its canonical `φ = 2` view (`lift`): from the four neighbours, in the frame `g` of
the `φ = 2` view, it rebuilds the canonical `φ = 1` view and a frame `h₀` that realises it
relative to `g`, applies the `φ = 1` rule and moves along the image under `h₀` of the rule's move.

**Every execution of the lifted algorithm is an execution of the original one** (`run_eq`): in
every round, the frame `g · h₀` is a frame the `φ = 1` scheduler may give (it is in `F₁` and
realises the canonical `φ = 1` view; `adm_lift`), and it produces the same move and colour
(`step_eq`).  The `φ = 1` adversary is therefore at least as strong as the `φ = 2` adversary,
and **if the original algorithm explores the `C × R` torus at `φ = 1`, the lifted algorithm
explores it at `φ = 2`** (`solves_lift`), for the three pairs of frame sets
`(F₁, F₂) = (eight, eight), (rotations, rotations), (eight, rotations)` (`Compat`).  The lifted
algorithm has the same team, colours and start.

So every impossibility of the `φ = 2` model for an algorithm with given team and colours holds
in the `φ = 1` model (`Survey/ExplorationLuminous/GeneratedTorusPhi1.lean`:
`two_robots_fail_phi1`, `three_one_colour_fail_phi1`).

The rebuilding needs the canonical view to depend only on the *set* of copies of the
neighbourhood (`canonF_eq_of_copies`): the order on views is a strict total order
(`cellsLt_trans`, `cellsLt_total`), and the canonical view is the least copy.
-/

namespace MobilityMatters.Theorems.TorusPhi1Reduction

open MobilityMatters.Assemble
open MobilityMatters.Assemble.LuminousTorus (act allFrames rotFrames slot Pos shift TCell TConfig
  wcell TMove cellsLt lexLt TBot)
open MobilityMatters.Assemble.LuminousTorusPhi1 (nb4)

/-! ## The order on views is a strict total order -/

lemma lexLt_irrefl : ∀ a : List ℕ, lexLt a a = false
  | [] => rfl
  | x :: xs => by simp [lexLt, lexLt_irrefl xs]

lemma lexLt_trans : ∀ a b c : List ℕ, lexLt a b = true → lexLt b c = true → lexLt a c = true
  | [], [], _, h, _ => by simp [lexLt] at h
  | [], _ :: _, [], _, h => by simp [lexLt] at h
  | [], _ :: _, _ :: _, _, _ => rfl
  | _ :: _, [], _, h, _ => by simp [lexLt] at h
  | _ :: _, _ :: _, [], _, h => by simp [lexLt] at h
  | x :: xs, y :: ys, z :: zs, h1, h2 => by
    simp only [lexLt, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h1 h2 ⊢
    rcases h1 with h1 | ⟨rfl, h1⟩ <;> rcases h2 with h2 | ⟨rfl, h2⟩
    · left; omega
    · left; exact h1
    · left; exact h2
    · right; exact ⟨rfl, lexLt_trans xs ys zs h1 h2⟩

lemma lexLt_total : ∀ a b : List ℕ, a ≠ b → lexLt a b = true ∨ lexLt b a = true
  | [], [], h => absurd rfl h
  | [], _ :: _, _ => Or.inl rfl
  | _ :: _, [], _ => Or.inr rfl
  | x :: xs, y :: ys, h => by
    simp only [lexLt, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    by_cases hxy : x = y
    · subst hxy
      have : xs ≠ ys := fun e => h (by rw [e])
      rcases lexLt_total xs ys this with h' | h'
      · exact Or.inl (Or.inr ⟨rfl, h'⟩)
      · exact Or.inr (Or.inr ⟨rfl, h'⟩)
    · rcases Nat.lt_or_gt_of_ne hxy with h' | h'
      · exact Or.inl (Or.inl h')
      · exact Or.inr (Or.inl h')

lemma tlt_irrefl : ∀ a : TCell, a.lt a = false
  | .hidden => rfl
  | .node l => lexLt_irrefl l

lemma tlt_trans : ∀ a b c : TCell, a.lt b = true → b.lt c = true → a.lt c = true
  | .hidden, _, _, h, _ => by simp [TCell.lt] at h
  | .node _, .hidden, _, _, h => by simp [TCell.lt] at h
  | .node _, .node _, .hidden, _, _ => rfl
  | .node a, .node b, .node c, h1, h2 => lexLt_trans a b c h1 h2

lemma tlt_total : ∀ a b : TCell, a ≠ b → a.lt b = true ∨ b.lt a = true
  | .hidden, .hidden, h => absurd rfl h
  | .hidden, .node _, _ => Or.inr rfl
  | .node _, .hidden, _ => Or.inl rfl
  | .node a, .node b, h => lexLt_total a b (fun e => h (by rw [e]))

lemma cellsLt_irrefl : ∀ a : List TCell, cellsLt a a = false
  | [] => rfl
  | x :: xs => by simp [cellsLt, cellsLt_irrefl xs]

lemma cellsLt_trans : ∀ a b c : List TCell, cellsLt a b = true → cellsLt b c = true →
    cellsLt a c = true
  | [], _, _, h, _ => by simp [cellsLt] at h
  | _ :: _, [], _, h, _ => by simp [cellsLt] at h
  | _ :: _, _ :: _, [], _, h => by simp [cellsLt] at h
  | x :: xs, y :: ys, z :: zs, h1, h2 => by
    simp only [cellsLt] at h1 h2 ⊢
    by_cases hxy : x = y <;> by_cases hyz : y = z
    · subst hxy; subst hyz; simp only [ite_true] at h1 h2 ⊢; exact cellsLt_trans xs ys zs h1 h2
    · subst hxy; simp only [ite_true, hyz, ite_false] at h1 h2 ⊢; exact h2
    · subst hyz; simp only [ite_true, hxy, ite_false] at h1 h2 ⊢; exact h1
    · simp only [hxy, hyz, ite_false] at h1 h2
      have hxz : x ≠ z := by
        rintro rfl
        have := tlt_trans x y x h1 h2
        rw [tlt_irrefl] at this; exact absurd this (by simp)
      simp only [hxz, ite_false]
      exact tlt_trans x y z h1 h2

lemma cellsLt_total : ∀ a b : List TCell, a.length = b.length → a ≠ b →
    cellsLt a b = true ∨ cellsLt b a = true
  | [], [], _, h => absurd rfl h
  | [], _ :: _, hl, _ => by simp at hl
  | _ :: _, [], hl, _ => by simp at hl
  | x :: xs, y :: ys, hl, h => by
    simp only [cellsLt]
    by_cases hxy : x = y
    · subst hxy
      simp only [ite_true]
      exact cellsLt_total xs ys (by simpa using hl) (fun e => h (by rw [e]))
    · have hyx : y ≠ x := fun e => hxy e.symm
      simp only [hxy, hyx, ite_false]
      exact tlt_total x y hxy

/-! ## The canonical `φ = 1` view is the least copy -/

section least

open MobilityMatters.Assemble.LuminousTorusPhi1

lemma viewLt_irrefl (a : Fin 4 → TCell) : viewLt a a = false := cellsLt_irrefl _

lemma viewLt_trans (a b c : Fin 4 → TCell) (h1 : viewLt a b = true) (h2 : viewLt b c = true) :
    viewLt a c = true := cellsLt_trans _ _ _ h1 h2

lemma viewLt_total (a b : Fin 4 → TCell) (h : a ≠ b) : viewLt a b = true ∨ viewLt b a = true :=
  cellsLt_total _ _ (by simp) (fun e => h (List.ofFn_injective e))

/-- `a ≤ b` for the order on views. -/
def VLe (a b : Fin 4 → TCell) : Prop := a = b ∨ viewLt a b = true

lemma not_lt_of_le {a b c : Fin 4 → TCell} (hab : VLe a b) (hcb : viewLt c b = false) :
    viewLt c a = false := by
  rcases hab with rfl | hab
  · exact hcb
  · cases h : viewLt c a
    · rfl
    · rw [viewLt_trans c a b h hab] at hcb; exact hcb

lemma foldl_least (N : ℤ × ℤ → TCell) : ∀ (l : List (Fin 8)) (p : (Fin 4 → TCell) × Fin 8),
    VLe (l.foldl (better N) p).1 p.1 ∧ ∀ g ∈ l, viewLt (viewIn g N) (l.foldl (better N) p).1 = false
  | [], p => ⟨Or.inl rfl, by simp⟩
  | g :: l, p => by
    obtain ⟨h1, h2⟩ := foldl_least N l (better N p g)
    have hb : VLe (better N p g).1 p.1 ∧ viewLt (viewIn g N) (better N p g).1 = false := by
      unfold better
      split
      · rename_i h; exact ⟨Or.inr h, viewLt_irrefl _⟩
      · rename_i h; exact ⟨Or.inl rfl, by simpa using h⟩
    refine ⟨?_, ?_⟩
    · show VLe ((g :: l).foldl (better N) p).1 p.1
      simp only [List.foldl_cons]
      rcases h1 with h1 | h1
      · rw [h1]; exact hb.1
      · rcases hb.1 with hb1 | hb1
        · rw [← hb1]; exact Or.inr h1
        · exact Or.inr (viewLt_trans _ _ _ h1 hb1)
    · intro g' hg'
      simp only [List.foldl_cons]
      rcases List.mem_cons.mp hg' with rfl | hg'
      · exact not_lt_of_le h1 hb.2
      · exact h2 g' hg'

/-- **No copy is below the canonical view.** -/
lemma canonF_least (F : List (Fin 8)) (N : ℤ × ℤ → TCell) :
    ∀ g ∈ F, viewLt (viewIn g N) (canonF F N) = false := by
  intro g hg
  unfold canonF
  cases F with
  | nil => simp at hg
  | cons g0 rest =>
    obtain ⟨h1, h2⟩ := foldl_least N rest (viewIn g0 N, g0)
    simp only [leastOf]
    rcases List.mem_cons.mp hg with rfl | hg
    · exact not_lt_of_le h1 (viewLt_irrefl _)
    · exact h2 g hg

/-- **The canonical view depends only on the set of copies.** -/
lemma canonF_eq_of_copies (F : List (Fin 8)) (hF : F ≠ []) (N N' : ℤ × ℤ → TCell)
    (h1 : ∀ g ∈ F, ∃ g' ∈ F, viewIn g N = viewIn g' N')
    (h2 : ∀ g' ∈ F, ∃ g ∈ F, viewIn g' N' = viewIn g N) :
    canonF F N = canonF F N' := by
  obtain ⟨ha, ha'⟩ := canonFrame_spec F hF N
  obtain ⟨hb, hb'⟩ := canonFrame_spec F hF N'
  obtain ⟨g', hg', e1⟩ := h1 _ ha
  obtain ⟨g, hg, e2⟩ := h2 _ hb
  have l1 : viewLt (canonF F N) (canonF F N') = false := by
    rw [← ha', e1]; exact canonF_least F N' g' hg'
  have l2 : viewLt (canonF F N') (canonF F N) = false := by
    rw [← hb', e2]; exact canonF_least F N g hg
  by_contra hne
  rcases viewLt_total _ _ hne with h | h
  · rw [h] at l1; exact absurd l1 (by simp)
  · rw [h] at l2; exact absurd l2 (by simp)

end least

/-! ## Frames -/

/-- The composition of frames: `act (mul g h) = act g ∘ act h` on the neighbours. -/
def mul (g h : Fin 8) : Fin 8 :=
  ((List.finRange 8).find? fun k => decide (∀ i : Fin 4, act k (nb4 i) = act g (act h (nb4 i)))).getD 0

/-- The permutation of the four neighbours by a frame. -/
def perm4 (h : Fin 8) (i : Fin 4) : Fin 4 :=
  ((List.finRange 4).find? fun j => decide (act h (nb4 i) = nb4 j)).getD 0

lemma act_mul4 : ∀ g h : Fin 8, ∀ i : Fin 4, act (mul g h) (nb4 i) = act g (act h (nb4 i)) := by
  decide

lemma act_perm4 : ∀ h : Fin 8, ∀ i : Fin 4, act h (nb4 i) = nb4 (perm4 h i) := by decide

lemma act_zero : ∀ g : Fin 8, act g (0, 0) = (0, 0) := by decide

/-- **The frame sets of the reduction**: the `φ = 2` frames `F₂` act on the `φ = 1` frames `F₁`
by composition, as permutations. -/
def Compat (F₁ F₂ : List (Fin 8)) : Prop :=
  F₁ ≠ [] ∧ (∀ g ∈ F₂, ∀ h ∈ F₁, mul g h ∈ F₁) ∧ (∀ g ∈ F₂, ∀ g' ∈ F₁, ∃ h ∈ F₁, mul g h = g')

lemma compat_all : Compat allFrames allFrames := by
  refine ⟨by decide, by decide, ?_⟩
  unfold allFrames; decide

lemma compat_rot : Compat rotFrames rotFrames := by
  refine ⟨by decide, by decide, ?_⟩
  unfold rotFrames; decide

lemma compat_all_rot : Compat allFrames rotFrames := by
  refine ⟨by decide, by decide, ?_⟩
  unfold allFrames rotFrames; decide

/-! ## The lifted algorithm -/

/-- The neighbourhood rebuilt from the four neighbours `r` (in the frame of the view). -/
def ext (r : Fin 4 → TCell) (o : ℤ × ℤ) : TCell :=
  match (List.finRange 4).find? (fun j => decide (nb4 j = o)) with
  | some j => r j
  | none => .hidden

lemma find_nb4 : ∀ i : Fin 4, (List.finRange 4).find? (fun j => decide (nb4 j = nb4 i)) = some i := by
  decide

lemma ext_nb4 (r : Fin 4 → TCell) (i : Fin 4) : ext r (nb4 i) = r i := by
  unfold ext; rw [find_nb4]

/-- The four neighbours of a `φ = 2` view. -/
def restr (v : Fin 12 → TCell) : Fin 4 → TCell := fun i => v ⟨i.val, by omega⟩

/-- The image of a move under a frame. -/
def moveMap (h : Fin 8) : TMove → TMove
  | .stay => .stay
  | .step d => .step (perm4 h d)

lemma moveMap_vec (h : Fin 8) (m : TMove) : (moveMap h m).vec = act h m.vec := by
  cases m with
  | stay => exact (act_zero h).symm
  | step d => exact (act_perm4 h d).symm

lemma act_mul_vec (g h : Fin 8) (m : TMove) : act (mul g h) m.vec = act g (act h m.vec) := by
  cases m with
  | stay => show act (mul g h) (0, 0) = act g (act h (0, 0)); rw [act_zero, act_zero, act_zero]
  | step d => exact act_mul4 g h d

/-- **The lifted algorithm** (`φ = 2`): same team, colours and start; the rule rebuilds the
canonical `φ = 1` view from the four neighbours of the `φ = 2` view, applies the `φ = 1` rule,
and moves along the image of its move under the frame that realises the `φ = 1` view. -/
def lift (F₁ : List (Fin 8)) (B : LuminousTorusPhi1.TorusAlgo) : LuminousTorus.TorusAlgo where
  robots := B.robots
  colours := B.colours
  robots_pos := B.robots_pos
  colours_pos := B.colours_pos
  rule v :=
    let N' := ext (restr v.nb)
    let a := B.rule ⟨v.own, v.self, LuminousTorusPhi1.canonF F₁ N'⟩
    (a.1, moveMap (LuminousTorusPhi1.canonFrame F₁ N') a.2)
  start := B.start

section step

variable {F₁ F₂ : List (Fin 8)} (hc : Compat F₁ F₂) (B : LuminousTorusPhi1.TorusAlgo) {C R : ℕ}

/-- The relative frame `h₀` of robot `i` in the configuration `c`. -/
def h0 (F₁ F₂ : List (Fin 8)) (c : TConfig C R B.colours B.robots) (i : Fin B.robots) : Fin 8 :=
  LuminousTorusPhi1.canonFrame F₁
    (ext (restr (LuminousTorus.canonF F₂ (wcell c (c i).pos))))

include hc in
/-- The key computation: the rebuilt neighbourhood, seen in the frame `h`, is the world
neighbourhood seen in the frame `g · h`; so its canonical view is the canonical `φ = 1` view. -/
lemma rebuilt (N : ℤ × ℤ → TCell) (g : Fin 8) (hg : g ∈ F₂)
    (hgv : LuminousTorus.viewIn g N = LuminousTorus.canonF F₂ N) :
    (∀ h, LuminousTorusPhi1.viewIn h (ext (restr (LuminousTorus.canonF F₂ N))) =
      LuminousTorusPhi1.viewIn (mul g h) N) ∧
    LuminousTorusPhi1.canonF F₁ (ext (restr (LuminousTorus.canonF F₂ N))) =
      LuminousTorusPhi1.canonF F₁ N := by
  have hv : ∀ h, LuminousTorusPhi1.viewIn h (ext (restr (LuminousTorus.canonF F₂ N))) =
      LuminousTorusPhi1.viewIn (mul g h) N := by
    intro h
    funext j
    unfold LuminousTorusPhi1.viewIn
    rw [act_perm4, ext_nb4, act_mul4, act_perm4]
    unfold restr
    rw [← hgv]
    rfl
  refine ⟨hv, ?_⟩
  obtain ⟨hne, hcl, hon⟩ := hc
  apply canonF_eq_of_copies F₁ hne
  · intro h hh
    exact ⟨mul g h, hcl g hg h hh, hv h⟩
  · intro g' hg'
    obtain ⟨h, hh, rfl⟩ := hon g hg g' hg'
    exact ⟨h, hh, (hv h).symm⟩

include hc in
/-- **The frame `g · h₀` is admissible at `φ = 1`.** -/
lemma adm_lift (c : TConfig C R B.colours B.robots) (σ : Fin B.robots → Fin 8)
    (hσ : ∀ i, σ i ∈ F₂ ∧ LuminousTorus.viewIn (σ i) (wcell c (c i).pos) =
      LuminousTorus.canonF F₂ (wcell c (c i).pos)) (i : Fin B.robots) :
    mul (σ i) (h0 B F₁ F₂ c i) ∈ F₁ ∧
      LuminousTorusPhi1.viewIn (mul (σ i) (h0 B F₁ F₂ c i)) (wcell c (c i).pos) =
        LuminousTorusPhi1.canonF F₁ (wcell c (c i).pos) := by
  obtain ⟨hv, hcan⟩ := rebuilt hc _ (σ i) (hσ i).1 (hσ i).2
  obtain ⟨hmem, hspec⟩ := LuminousTorusPhi1.canonFrame_spec F₁ hc.1
    (ext (restr (LuminousTorus.canonF F₂ (wcell c (c i).pos))))
  refine ⟨hc.2.1 _ (hσ i).1 _ hmem, ?_⟩
  unfold h0
  rw [← hv, hspec, hcan]

include hc in
/-- **The round of the lifted algorithm is a round of the original one.** -/
lemma step_eq (c : TConfig C R B.colours B.robots) (σ : Fin B.robots → Fin 8)
    (hσ : ∀ i, σ i ∈ F₂ ∧ LuminousTorus.viewIn (σ i) (wcell c (c i).pos) =
      LuminousTorus.canonF F₂ (wcell c (c i).pos)) :
    LuminousTorus.stepT F₂ (lift F₁ B) σ c =
      LuminousTorusPhi1.stepT F₁ B (fun i => mul (σ i) (h0 B F₁ F₂ c i)) c := by
  funext i
  obtain ⟨hv, hcan⟩ := rebuilt hc _ (σ i) (hσ i).1 (hσ i).2
  unfold LuminousTorus.stepT LuminousTorusPhi1.stepT
  simp only [lift, LuminousTorus.viewT, LuminousTorusPhi1.viewT]
  rw [hcan, moveMap_vec, act_mul_vec]
  rfl

end step

/-! ## Executions -/

section run

variable {F₁ F₂ : List (Fin 8)} (hc : Compat F₁ F₂) (B : LuminousTorusPhi1.TorusAlgo) (C R : ℕ)
  (σ : ℕ → Fin B.robots → Fin 8)

/-- The `φ = 1` scheduler of a `φ = 2` execution of the lifted algorithm. -/
def σ1 (F₁ F₂ : List (Fin 8)) : ℕ → Fin B.robots → Fin 8 := fun t i =>
  mul (σ t i) (h0 B F₁ F₂ (LuminousTorus.runT F₂ (lift F₁ B) C R σ t) i)

include hc in
/-- **The executions coincide.** -/
theorem run_eq (hσ : LuminousTorus.AdmissibleT F₂ (lift F₁ B) C R σ) :
    ∀ t, LuminousTorus.runT F₂ (lift F₁ B) C R σ t =
      LuminousTorusPhi1.runT F₁ B C R (σ1 B C R σ F₁ F₂) t := by
  intro t
  induction t with
  | zero => rfl
  | succ t ih =>
    show LuminousTorus.stepT F₂ (lift F₁ B) (σ t) (LuminousTorus.runT F₂ (lift F₁ B) C R σ t) =
      LuminousTorusPhi1.stepT F₁ B (σ1 B C R σ F₁ F₂ t)
        (LuminousTorusPhi1.runT F₁ B C R (σ1 B C R σ F₁ F₂) t)
    rw [step_eq hc B _ (σ t) (hσ t), ← ih]
    rfl

include hc in
/-- **The `φ = 1` scheduler is admissible.** -/
theorem adm_σ1 (hσ : LuminousTorus.AdmissibleT F₂ (lift F₁ B) C R σ) :
    LuminousTorusPhi1.AdmissibleT F₁ B C R (σ1 B C R σ F₁ F₂) := by
  intro t i
  rw [← run_eq hc B C R σ hσ t]
  exact adm_lift hc B _ (σ t) (hσ t) i

include hc in
/-- **A `φ = 1` solution lifts to a `φ = 2` solution** (same team, colours, start). -/
theorem solves_lift (h : LuminousTorusPhi1.SolvesTorus F₁ B C R) :
    LuminousTorus.SolvesTorus F₂ (lift F₁ B) C R := by
  refine ⟨h.1, fun σ hσ => ?_⟩
  obtain ⟨h1, h2, h3⟩ := h.2 _ (adm_σ1 hc B C R σ hσ)
  have e := run_eq hc B C R σ hσ
  refine ⟨fun t i j => ?_, fun t i j hij => ?_, fun v T => ?_⟩
  · rw [e t]; exact h1 t i j
  · rw [e t, e (t + 1)]; exact h2 t i j hij
  · obtain ⟨t, ht, i, hi⟩ := h3 v T
    exact ⟨t, ht, i, by rw [e t]; exact hi⟩

end run

end MobilityMatters.Theorems.TorusPhi1Reduction

#print axioms MobilityMatters.Theorems.TorusPhi1Reduction.solves_lift
