module

public import MobilityMatters.Survey.ExplorationLuminous.GridAsyncPhi2.Certificate

@[expose] public section

/-!
# A1 on wide grids: the rules and the abstract run

Bramas2026AsyncGrid §4.1 (PDF pp. 9–11, Figs. 2–10) describes A1 by figures and defers its
exact rules and its base case to the authors' simulator (footnote 4,
`https://robots.app.bramas.fr/?SSS2024/0`). The printed figures alone do not determine a working
algorithm (Fig. 5's last rule needs a node two rows below the last explored row). The table
`a1Table` is the rule file of that simulator, `async/2d/finite-grid/with-chirality/range-2/
4-robots-1-colors.web-algo`, the 30 rules before its "rules for the 4x4 case": `R` a robot,
`E` an empty node, `W` no node (a wall, or a cell beyond a drawn wall), `Q` an empty node or no
node (the simulator's `-`). Cells are listed in the order of `ball2`; a rule applies in any of
the four rotations (common chirality).

The abstract run works on the set of occupied nodes, in axial coordinates (`gAx`): `hits` lists
the global unit directions in which a robot's rule fires, `nxt` moves every robot with exactly
one such direction, and `Good` says that exactly one robot is enabled, with exactly one direction,
toward a free node of the grid.
-/

namespace MobilityMatters.Survey.ExplorationLuminous.GridAsyncPhi2

namespace A1W

open MobilityMatters.Common MobilityMatters.Graphs MobilityMatters.Assemble.GridEgo

/-- What a robot sees on one cell of its view. -/
inductive Cell3
  | rob
  | emp
  | wall
  deriving DecidableEq, Repr

/-- What a rule requires on one cell. -/
inductive Spec
  | R
  | E
  | W
  | Q
  deriving DecidableEq, Repr

/-- Whether a cell meets a requirement. -/
def Spec.ok : Spec → Cell3 → Bool
  | .R, .rob => true
  | .E, .emp => true
  | .W, .wall => true
  | .Q, .emp => true
  | .Q, .wall => true
  | _, _ => false

/-- The 13 offsets of the view (Manhattan distance at most two), in reading order. -/
def ball2 : List (ℤ × ℤ) :=
  [(0, 2), (-1, 1), (0, 1), (1, 1), (-2, 0), (-1, 0), (0, 0), (1, 0), (2, 0),
    (-1, -1), (0, -1), (1, -1), (0, -2)]

/-- The four unit directions. -/
def dirs4 : List (ℤ × ℤ) := [(1, 0), (0, 1), (-1, 0), (0, -1)]

open Spec in
/-- The simulator's rules of A1 for grids with both sides at least five: the 13 requirements in
the order of `ball2`, and the move as drawn. -/
def a1Table : List (List Spec × (ℤ × ℤ)) := [
    ([E, E, E, E, E, E, R, E, E, E, R, R, E], (-1, 0)),
    ([E, R, E, E, E, E, R, R, E, E, E, E, E], (-1, 0)),
    ([E, E, E, E, R, E, R, E, E, E, E, E, E], (-1, 0)),
    ([E, E, E, E, W, E, R, E, E, E, R, R, E], (-1, 0)),
    ([E, R, E, E, W, E, R, R, E, E, E, E, E], (-1, 0)),
    ([E, W, R, E, W, W, R, R, E, W, E, E, E], (0, -1)),
    ([E, W, E, E, W, W, R, E, E, W, E, R, R], (0, -1)),
    ([E, W, R, R, W, W, R, E, E, W, E, E, Q], (1, 0)),
    ([E, R, R, E, W, E, R, E, E, E, E, E, E], (1, 0)),
    ([E, E, E, E, W, R, R, E, E, E, E, R, E], (1, 0)),
    ([E, W, E, E, W, W, R, E, R, W, E, E, E], (1, 0)),
    ([E, E, E, E, W, E, R, E, R, E, E, E, E], (1, 0)),
    ([E, E, R, E, E, R, R, R, W, E, E, E, E], (0, -1)),
    ([E, E, E, E, E, E, R, E, W, R, E, R, R], (0, -1)),
    ([E, R, R, R, E, E, R, E, W, E, E, E, E], (-1, 0)),
    ([E, E, E, E, E, R, R, R, W, R, E, E, E], (0, -1)),
    ([E, E, E, E, E, E, R, E, R, E, R, R, E], (-1, 0)),
    ([E, E, E, R, R, E, R, E, W, E, E, E, E], (-1, 0)),
    ([E, R, R, E, W, E, R, E, E, E, E, E, W], (1, 0)),
    ([E, R, R, E, E, E, R, E, E, E, E, E, W], (1, 0)),
    ([E, R, R, E, E, E, R, E, W, E, E, E, W], (1, 0)),
    ([R, R, E, W, E, E, R, W, W, E, E, W, W], (0, 1)),
    ([E, R, R, R, E, E, R, E, W, E, E, E, W], (1, 0)),
    ([E, E, E, E, E, R, R, R, W, E, E, R, E], (0, -1)),
    ([E, E, E, W, R, E, R, W, W, R, R, W, E], (-1, 0)),
    ([E, R, E, W, E, R, R, W, W, E, E, W, W], (0, -1)),
    ([E, R, E, W, E, E, R, W, W, W, W, W, W], (-1, 0)),
    ([E, R, R, E, E, E, R, E, W, E, R, E, W], (-1, 0)),
    ([E, E, E, E, E, R, R, E, W, R, E, E, R], (0, 1)),
    ([E, R, E, E, R, E, R, E, W, R, E, E, W], (-1, 0))]


/-- The rule table fires in direction `u` on the window `w`: some rule, turned by some number of
quarter turns, has its move pointing to `u` and all its requirements met. -/
def ruleHit (w : ℤ × ℤ → Cell3) (u : ℤ × ℤ) : Bool :=
  a1Table.any fun R => (List.range 4).any fun r =>
    decide (qRot^[r] R.2 = u) && (R.1.zip ball2).all fun sc => sc.1.ok (w (qRot^[r] sc.2))

/-- Membership in the grid with `a` columns and `b` rows (axial coordinates). -/
abbrev inG (a b : ℕ) (q : ℤ × ℤ) : Prop :=
  0 ≤ q.1 ∧ q.1 < (a : ℤ) ∧ 0 ≤ q.2 ∧ q.2 < (b : ℤ)

/-- The window of the robot on `p` when the robots occupy `C`, in global directions. -/
def win (a b : ℕ) (C : Finset (ℤ × ℤ)) (p d : ℤ × ℤ) : Cell3 :=
  if p + d ∈ C then .rob else if inG a b (p + d) then .emp else .wall

/-- The global directions in which the robot on `p` is enabled. -/
def hits (a b : ℕ) (C : Finset (ℤ × ℤ)) (p : ℤ × ℤ) : List (ℤ × ℤ) :=
  dirs4.filter fun u => ruleHit (win a b C p) u

/-- Where the robot on `p` goes when it is activated. -/
def step1 (a b : ℕ) (C : Finset (ℤ × ℤ)) (p : ℤ × ℤ) : ℤ × ℤ :=
  match hits a b C p with
  | [u] => p + u
  | _ => p

/-- The occupied nodes after the enabled robot moves. -/
def nxt (a b : ℕ) (C : Finset (ℤ × ℤ)) : Finset (ℤ × ℤ) :=
  C.image (step1 a b C)

/-- The abstract run. -/
def run (a b : ℕ) (C : Finset (ℤ × ℤ)) (n : ℕ) : Finset (ℤ × ℤ) :=
  (nxt a b)^[n] C

/-- Exactly one robot is enabled, in exactly one direction, toward a free node of the grid. -/
def Good (a b : ℕ) (C : Finset (ℤ × ℤ)) : Prop :=
  C.card = 4 ∧ (∀ p ∈ C, inG a b p) ∧
    ∃ p ∈ C, ∃ u, hits a b C p = [u] ∧ inG a b (p + u) ∧ p + u ∉ C ∧
      ∀ q ∈ C, q ≠ p → hits a b C q = []

/-- `n` sequential moves lead from `C` to `C'`, each from a `Good` configuration. -/
def Reach (a b : ℕ) (C : Finset (ℤ × ℤ)) (n : ℕ) (C' : Finset (ℤ × ℤ)) : Prop :=
  (∀ m < n, Good a b (run a b C m)) ∧ run a b C n = C'

/-- The L of Fig. 2: the sentinel `(a-1, s)` against the right wall, two robots to its left on
row `s`, one below the leftmost. The designated start is `cfgL a (b - 2)`. -/
def cfgL (a s : ℤ) : Finset (ℤ × ℤ) :=
  {(a - 3, s), (a - 2, s), (a - 1, s), (a - 3, s - 1)}

/-- The exploration formation of Fig. 3 moving left on rows `s` and `s - 1`, with the sentinel. -/
def cfgEL (a s x : ℤ) : Finset (ℤ × ℤ) :=
  {(x, s), (x, s - 1), (x + 1, s - 1), (a - 1, s)}

/-- The formation moving right on rows `s - 1` and `s - 2` after the U-turn, with the sentinel. -/
def cfgER (a s x : ℤ) : Finset (ℤ × ℤ) :=
  {(x, s - 1), (x + 1, s - 1), (x + 1, s - 2), (a - 1, s)}

/-- The quarter turn taking the grid with `a` columns onto the grid with `a` rows:
`(x, y) ↦ (y, a - 1 - x)`. -/
def rho (a : ℕ) (p : ℤ × ℤ) : ℤ × ℤ := (p.2, (a : ℤ) - 1 - p.1)

open Classical in
/-- The window a robot reads from its view, in its local names. -/
noncomputable def viewWin (v : HopView (ℤ × ℤ) (Fin 1)) (δ : ℤ × ℤ) : Cell3 :=
  if v.colours δ ≠ 0 then .rob else if δ ∈ v.visible then .emp else .wall

/-- **A1**: the robot moves in the first local direction in which the table fires. -/
noncomputable def a1Rule : Rule 1 := fun v =>
  (0, match dirs4.find? (fun d => ruleHit (viewWin v) d) with
    | some d => .step d
    | none => .stay)

/-! ## The bridge: helper facts -/

theorem mNorm_qRot_iter (n : ℕ) (w : ℤ × ℤ) : mNorm (qRot^[n] w) = mNorm w := by
  induction n generalizing w with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, ih]
    obtain ⟨x, y⟩ := w
    simp only [qRot, mNorm, Int.natAbs_neg]; omega

theorem qRot_injective' : Function.Injective qRot := fun u v h => by
  rw [← GFrame.qRotInv_qRot u, h, GFrame.qRotInv_qRot]

theorem qRot_four (v : ℤ × ℤ) : qRot^[4] v = v := by
  obtain ⟨x, y⟩ := v
  simp [qRot, Function.iterate_succ_apply']

theorem ball2_mNorm : ∀ δ ∈ ball2, mNorm δ ≤ 2 := by
  simp [ball2, mNorm]

/-- `ruleHit` reads its window only at distance at most two. -/
theorem ruleHit_congr (w w' : ℤ × ℤ → Cell3) (h : ∀ d, mNorm d ≤ 2 → w d = w' d)
    (u : ℤ × ℤ) : ruleHit w u = ruleHit w' u := by
  have key : ∀ (l : List (Spec × (ℤ × ℤ))), (∀ sc ∈ l, mNorm sc.2 ≤ 2) → ∀ r : ℕ,
      (l.all fun sc => sc.1.ok (w (qRot^[r] sc.2))) =
        (l.all fun sc => sc.1.ok (w' (qRot^[r] sc.2))) := by
    intro l hl r
    induction l with
    | nil => rfl
    | cons x l ih =>
      simp only [List.all_cons]
      rw [h _ (by rw [mNorm_qRot_iter]; exact hl x (by simp)),
        ih (fun sc hs => hl sc (by simp [hs]))]
  simp only [ruleHit]
  congr 1; funext R; congr 1; funext r
  rw [key _ (fun sc hs => ball2_mNorm _ (List.of_mem_zip hs).2) r]

theorem any_shift (F : ℕ → Bool) (h : F 4 = F 0) :
    (List.range 4).any (fun r => F (r + 1)) = (List.range 4).any F := by
  rw [show List.range 4 = [0, 1, 2, 3] from rfl]
  simp only [List.any_cons, List.any_nil, Bool.or_false, Nat.reduceAdd, h]
  cases F 0 <;> cases F 1 <;> cases F 2 <;> cases F 3 <;> rfl

/-- The table is closed under the quarter turn. -/
theorem ruleHit_qRot (w : ℤ × ℤ → Cell3) (u : ℤ × ℤ) :
    ruleHit w (qRot u) = ruleHit (fun d => w (qRot d)) u := by
  simp only [ruleHit]
  congr 1; funext R
  have e : ∀ r : ℕ, (decide (qRot^[r] R.2 = u) &&
      (R.1.zip ball2).all fun sc => sc.1.ok (w (qRot (qRot^[r] sc.2)))) =
      (decide (qRot^[r + 1] R.2 = qRot u) &&
      (R.1.zip ball2).all fun sc => sc.1.ok (w (qRot^[r + 1] sc.2))) := by
    intro r
    simp only [Function.iterate_succ_apply', qRot_injective'.eq_iff]
  simp only [e]
  refine (any_shift (fun r => decide (qRot^[r] R.2 = qRot u) &&
    (R.1.zip ball2).all fun sc => sc.1.ok (w (qRot^[r] sc.2))) ?_).symm
  rw [show qRot^[4] = id from funext qRot_four]
  rfl

theorem ruleHit_iter (t : ℕ) (w : ℤ × ℤ → Cell3) (u : ℤ × ℤ) :
    ruleHit w (qRot^[t] u) = ruleHit (fun d => w (qRot^[t] d)) u := by
  induction t generalizing w with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply', ruleHit_qRot, ih]
    simp only [Function.iterate_succ_apply']

theorem mem_dirs4 {v : ℤ × ℤ} : v ∈ dirs4 ↔ mNorm v = 1 := by
  obtain ⟨x, y⟩ := v
  simp only [dirs4, mNorm, List.mem_cons, Prod.mk.injEq, List.mem_nil_iff, or_false]
  omega

theorem find_unique {α : Type*} (l : List α) (p : α → Bool) (d0 : α) (hd : d0 ∈ l)
    (hp : ∀ d ∈ l, p d = true ↔ d = d0) : l.find? p = some d0 := by
  induction l with
  | nil => simp at hd
  | cons x l ih =>
    by_cases hx : x = d0
    · subst hx; simp [(hp x (by simp)).2 rfl]
    · have hpx : p x = false := by
        cases h : p x
        · rfl
        · exact absurd ((hp x (by simp)).1 h) hx
      rw [List.find?_cons, hpx]
      exact ih (by simpa [Ne.symm hx] using hd) (fun d h => hp d (by simp [h]))

theorem exists_node {a b : ℕ} (q : ℤ × ℤ) (hq : inG a b q) :
    ∃ w : Fin a × Fin b, gAx w = q := by
  obtain ⟨x, y⟩ := q
  obtain ⟨h1, h2, h3, h4⟩ := hq
  refine ⟨(⟨x.toNat, by omega⟩, ⟨y.toNat, by omega⟩), ?_⟩
  simp only [gAx, Prod.mk.injEq]
  omega

/-- The view of a robot at distance at most two, read as a window. -/
theorem view_win {a b : ℕ} (adv : Fin 4 → GFrame) (c : Fin 4 → (Fin a × Fin b) × Fin 1)
    (i : Fin 4) (d : ℤ × ℤ) (hd : mNorm d ≤ 2) :
    viewWin (egoView a b 2 adv c i) ((adv i).fwd d) =
      win a b (Finset.univ.image fun j => gAx (c j).1) (gAx (c i).1) d := by
  classical
  have hcol : (egoView a b 2 adv c i).colours ((adv i).fwd d) ≠ 0 ↔
      gAx (c i).1 + d ∈ Finset.univ.image fun j => gAx (c j).1 := by
    simp only [egoView, (adv i).fwd_injective.eq_iff, ne_eq, Multiset.map_eq_zero,
      Finset.val_eq_zero, Finset.filter_eq_empty_iff, Finset.mem_univ, true_implies, not_forall,
      not_not, Finset.mem_image, true_and]
    constructor
    · rintro ⟨j, -, hj⟩; exact ⟨j, by rw [← hj]; abel⟩
    · rintro ⟨j, hj⟩; exact ⟨j, by rw [hj]; simpa using hd, by rw [hj]; abel⟩
  have hvis : (adv i).fwd d ∈ (egoView a b 2 adv c i).visible ↔ inG a b (gAx (c i).1 + d) := by
    simp only [egoView, Set.mem_ofPred_eq, (adv i).fwd_injective.eq_iff]
    constructor
    · rintro ⟨w, -, hw⟩
      have : gAx (c i).1 + d = gAx w := by rw [← hw]; abel
      rw [this]
      simp only [gAx, inG]
      exact ⟨by omega, by exact_mod_cast w.1.isLt, by omega, by exact_mod_cast w.2.isLt⟩
    · intro hq
      obtain ⟨w, hw⟩ := exists_node _ hq
      exact ⟨w, by rw [hw]; simpa using hd, by rw [hw]; abel⟩
  unfold viewWin win
  by_cases h1 : gAx (c i).1 + d ∈ Finset.univ.image fun j => gAx (c j).1
  · rw [ite_eq_left (hcol.2 h1), ite_eq_left h1]
  · rw [ite_eq_right (by simpa using mt hcol.1 h1), ite_eq_right h1]
    by_cases h2 : inG a b (gAx (c i).1 + d)
    · rw [ite_eq_left (hvis.2 h2), ite_eq_left h2]
    · rw [ite_eq_right (mt hvis.1 h2), ite_eq_right h2]

theorem ego_move_step' {a b φ k : ℕ} {C : Type*} (adv : Fin k → GFrame)
    (c : Fin k → (Fin a × Fin b) × C) (i : Fin k) (u : ℤ × ℤ) (w : Fin a × Fin b)
    (hw : gAx w - gAx (c i).1 = u) (hu : mNorm u = 1) :
    (egoSystem a b φ C k).move adv c i (.step ((adv i).fwd u)) = w := by
  show (if h : _ then _ else _) = w
  have hex : ∃ w' : Fin a × Fin b, mNorm (gAx w' - gAx (c i).1) = 1 ∧
      (adv i).fwd (gAx w' - gAx (c i).1) = (adv i).fwd u := ⟨w, by rw [hw, hu], by rw [hw]⟩
  rw [dite_eq_left hex]
  have hs := Classical.choose_spec hex
  apply gAx_injective
  have := (adv i).fwd_injective hs.2
  have h2 := this.trans hw.symm
  simpa using h2

open Classical in
/-- **Bridge to the model.** When exactly one robot is enabled in the abstract run, in one
direction toward a node of the grid, one round of the egocentric system under oriented frames
moves that robot one step in that direction if it is active, and leaves every other robot in
place. -/
theorem step_bridge {a b : ℕ}
    (c : Configuration (egoSystem a b 2 (Fin 1) 4) (Fin 1)) (A : Set (Fin 4))
    (adv : Fin 4 → GFrame) (hor : ∀ i, (adv i).Oriented)
    (hinj : Function.Injective fun j => gAx (c j).1.1)
    (k : Fin 4) (u : ℤ × ℤ)
    (hk : hits a b (Finset.univ.image fun j => gAx (c j).1.1) (gAx (c k).1.1) = [u])
    (hj : ∀ j, j ≠ k →
      hits a b (Finset.univ.image fun j => gAx (c j).1.1) (gAx (c j).1.1) = [])
    (hu : inG a b (gAx (c k).1.1 + u)) (j : Fin 4) :
    gAx (step (egoSystem a b 2 (Fin 1) 4)
        { init := (0 : Fin 1), initLight := (0 : Fin 1), compute := fun _ v => (0, a1Rule v) }
        A adv c j).1.1 =
      if j = k ∧ k ∈ A then gAx (c k).1.1 + u else gAx (c j).1.1 := by
  set C := Finset.univ.image fun j => gAx (c j).1.1 with hC
  -- the rule read through the frame of robot `i`
  have hrule : ∀ i (d : ℤ × ℤ),
      ruleHit (viewWin (egoView a b 2 adv (fun j => (c j).1) i)) ((adv i).fwd d) =
        ruleHit (win a b C (gAx (c i).1.1)) d := by
    intro i d
    have hf : ∀ v, (adv i).fwd v = qRot^[(adv i).turns.val] v := by
      intro v
      have h := hor i
      unfold GFrame.Oriented at h
      simp [GFrame.fwd, h]
    rw [hf, ruleHit_iter]
    apply ruleHit_congr
    intro e he
    rw [← hf]
    exact view_win adv (fun j => (c j).1) i e he
  -- the local directions in which the rule fires
  have hfind : ∀ i, (dirs4.find? fun d =>
      ruleHit (viewWin (egoView a b 2 adv (fun j => (c j).1) i)) d) =
      if i = k then some ((adv i).fwd u) else none := by
    intro i
    have hb : ∀ d ∈ dirs4, (adv i).bwd d ∈ dirs4 := by
      intro d hd
      rw [mem_dirs4] at hd ⊢
      rw [← GFrame.mNorm_fwd (adv i), GFrame.fwd_bwd, hd]
    by_cases hik : i = k
    · subst hik
      rw [ite_eq_left rfl]
      have hmem : ∀ v, v ∈ dirs4 → (ruleHit (win a b C (gAx (c i).1.1)) v = true ↔ v = u) := by
        intro v hv
        have := congrArg (v ∈ ·) hk
        simp only [hits, List.mem_filter, List.mem_singleton, eq_iff_iff] at this
        rw [← this]; simp [hv]
      have hu4 : u ∈ dirs4 := by
        have : u ∈ hits a b C (gAx (c i).1.1) := by rw [hk]; simp
        exact (List.mem_filter.1 this).1
      apply find_unique
      · rw [mem_dirs4, GFrame.mNorm_fwd, ← mem_dirs4]; exact hu4
      · intro d hd
        rw [← GFrame.fwd_bwd (adv i) d, hrule, hmem _ (hb d hd)]
        constructor
        · rintro rfl; rfl
        · intro h; rw [(adv i).fwd_injective h]
    · rw [ite_eq_right hik]
      have hnil := hj i hik
      simp only [hits, List.filter_eq_nil_iff] at hnil
      rw [List.find?_eq_none]
      intro d hd
      rw [← GFrame.fwd_bwd (adv i) d, hrule]
      simpa using hnil _ (hb d hd)
  by_cases hjA : j ∈ A
  · simp only [step, ite_eq_left hjA]
    show gAx ((egoSystem a b 2 (Fin 1) 4).move adv (fun j => (c j).1) j
      (a1Rule (egoView a b 2 adv (fun j => (c j).1) j)).2) = _
    simp only [a1Rule, hfind j]
    by_cases hjk : j = k
    · subst hjk
      rw [ite_eq_left rfl, ite_eq_left ⟨rfl, hjA⟩]
      have hu1 : mNorm u = 1 := by
        have : u ∈ hits a b C (gAx (c j).1.1) := by rw [hk]; simp
        exact mem_dirs4.1 (List.mem_filter.1 this).1
      obtain ⟨w, hw⟩ := exists_node _ hu
      show gAx ((egoSystem a b 2 (Fin 1) 4).move adv (fun j => (c j).1) j
        (.step ((adv j).fwd u))) = _
      exact (congrArg gAx (ego_move_step' (φ := 2) (C := Fin 1) adv (fun j => (c j).1) j u w
        (by rw [hw]; abel) hu1)).trans hw
    · rw [ite_eq_right hjk, ite_eq_right (fun h => hjk h.1)]
      rfl
  · have hn : ¬ (j = k ∧ k ∈ A) := fun h => hjA (h.1 ▸ h.2)
    simp only [step, hjA, ite_false, hn]


end A1W

end MobilityMatters.Survey.ExplorationLuminous.GridAsyncPhi2
