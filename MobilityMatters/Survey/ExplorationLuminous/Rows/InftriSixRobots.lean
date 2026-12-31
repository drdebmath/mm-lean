module

public import MobilityMatters.Formalization.Bound.ExplorationLuminous.InftriFsyncVisit
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FinCases

@[expose] public section

set_option linter.unusedSimpArgs false

/-!
# Six robots with two colours explore the infinite triangular grid

The algorithm `A₂^△` of [Babicky2026Infinite] (Theorem 3, p. 7; full proof: Theorem 9, Appendix B.2,
pp. 20-25) over the model `Assemble/LuminousInfGrid.lean`, for every visibility radius `Φ ≥ 1`.
A moving group of a leader `L` and two followers `F` walks along the sides of larger and larger
triangles; three beacons, also of colour `L`, mark the corners, and each is pushed outward when the
group turns at it.  The colours never change.

| Source | Lean name | Status |
|---|---|---|
| [Babicky2026Infinite] Figs. 16-19, pp. 21-23 (initial configuration, rules) | `start`, `rule`, `alg` | DEFINED |
| [Babicky2026Infinite] Thm 9, "well-defined" (no ambiguous rule) | `rule_equivariant`, `move_eq` | PROVED |
| [Babicky2026Infinite] Thm 9, "robots of fixed colors" | `run_eq` | PROVED |
| [Babicky2026Infinite] Thm 9, phases `C^i` to `C^(i+1)` | `inv_next`, `reached_phase` | PROVED |
| [Babicky2026Infinite] Thm 9, the triangles `S_i` and the node `(2, 1)` cover the grid | `covers` | PROVED |
| [Babicky2026Infinite] Thm 3 = Thm 9 (IGE), any `Φ ≥ 1` | `alg_solves` | PROVED |
| row `Babicky2026Infinite_inftri_fsync_visit_1` | `babicky_inftri_fsync_visit_1` | PROVED |

## Conventions and declared deviations

* `rule` is total.  On the views of the paper's figures it is the paper's rule; on some views that
  never occur in the run the paper has no rule (the robot stays) while `rule` may move.
* The phase `i` starts here one round before the paper's `C^i` (`cA' i`), so that phase `0` starts
  with the initial configuration.
* The paper proves the case `Φ = 1`.  For larger `Φ` the rule ignores the offsets at distance `≥ 2`,
  and no robot next to the observer is hidden (`not_between`), so the run is the one of `Φ = 1`.
* The model does not measure time or memory (both are `0`), so the parts `Bound.finite` of the row
  say nothing.
* The lemmas on isometries and on the view follow `Rows/InftriFiveRobots.lean` (three colours, five
  robots); they are repeated because a row file does not import another row file.
-/

namespace MobilityMatters.Survey.ExplorationLuminous.Rows.InftriSixRobots

open MobilityMatters.Formalization
open MobilityMatters.Assemble.LuminousInfGrid

/-! ## The rule -/

/-- The six neighbour offsets of the triangular grid, as a finite set. -/
def dirs : Finset Node := {(1, 0), (-1, 0), (0, 1), (0, -1), (1, 1), (-1, -1)}

theorem mem_dirs (d : Node) : d ∈ dirs ↔ triDir d := by
  obtain ⟨a, b⟩ := d
  simp [dirs, triDir]

open Classical in
/-- The sum of the neighbour offsets at which the view `V` shows the colour `c`. -/
noncomputable def nbr (V : Node → Option (Fin 2)) (c : Fin 2) : Node :=
  ∑ d ∈ dirs, if V d = some c then d else 0

/-- Half of an offset with two even coordinates, and `0` for the other offsets. -/
def half (v : Node) : Node := if v.1 % 2 = 0 ∧ v.2 % 2 = 0 then (v.1 / 2, v.2 / 2) else 0

open Classical in
/-- The move of a robot of colour `c` whose neighbours of colours `L`, `F` have the offset sums
`l`, `f`.

Colour `L` (`c = 0`), the leader and the beacons: without a follower in view, stay.  With one
follower: walk away from it if no `L` is in view (Figs. 17a, 19b); move to the common neighbour
`l + f` if the `L` and the follower are two steps apart around the robot (Fig. 18a); otherwise move
to the other side of the follower, `f - l` (Fig. 19a).  With two followers: walk away along the axis
of the diamond (Fig. 18b).

Colour `F` (`c = 1`): move to the leader if it is opposite to the other follower (Fig. 17b); with at
most one `L` in view, move to the other follower (Figs. 17c, 18d, 18e); with two, walk along the axis
of the diamond (Fig. 18c). -/
noncomputable def act2 (c : Fin 2) (l f : Node) : Node :=
  if c = 0 then
    if f = 0 then 0
    else if triDir f then (if l = 0 then -f else if triDir (l + f) then l + f else f - l)
    else -half (l + f)
  else if l = -f then l else if l = 0 ∨ triDir l then f else half (l + f)

/-- The rule of `A₂^△` (Figs. 17-19 of the paper), with the colours `L = 0`, `F = 1`; the colours
never change. -/
noncomputable def rule (V : Node → Option (Fin 2)) : Node × Fin 2 :=
  match V 0 with
  | some c => (act2 c (nbr V 0) (nbr V 1), c)
  | none => (0, 0)

theorem act_zero (f : IT) : act f 0 = 0 := by
  obtain ⟨k, b⟩ := f
  fin_cases k <;> cases b <;> simp [act, rotPow, rot, Assemble.LuminousInfGrid.refl]

theorem act_add (f : IT) (p q : Node) : act f (p + q) = act f p + act f q := by
  obtain ⟨k, b⟩ := f
  obtain ⟨x, y⟩ := p
  obtain ⟨z, w⟩ := q
  fin_cases k <;> cases b <;> simp [act, rotPow, rot, Assemble.LuminousInfGrid.refl] <;> omega

/-- The action of an isometry as an additive map. -/
def actHom (f : IT) : Node →+ Node where
  toFun := act f
  map_zero' := act_zero f
  map_add' := act_add f

theorem act_neg (f : IT) (p : Node) : act f (-p) = -act f p := map_neg (actHom f) p

theorem act_sub (f : IT) (p q : Node) : act f (p - q) = act f p - act f q :=
  map_sub (actHom f) p q

theorem triDir_act_iff (f : IT) (d : Node) : triDir (act f d) ↔ triDir d :=
  ⟨fun h => by simpa [act_inv_act] using triDir_act (inv f) _ h, triDir_act f d⟩

theorem act_eq_zero (f : IT) (d : Node) : act f d = 0 ↔ d = 0 :=
  ⟨fun h => by rw [← act_inv_act f d, h, act_zero], fun h => by rw [h, act_zero]⟩

theorem nbr_act (V : Node → Option (Fin 2)) (c : Fin 2) (f : IT) :
    nbr (fun u => V (act (inv f) u)) c = act f (nbr V c) := by
  classical
  change _ = actHom f _
  unfold nbr
  rw [map_sum]
  refine Finset.sum_bij' (fun d _ => act (inv f) d) (fun d _ => act f d) ?_ ?_ ?_ ?_ ?_
  · intro d hd
    rw [mem_dirs] at hd ⊢
    exact triDir_act _ _ hd
  · intro d hd
    rw [mem_dirs] at hd ⊢
    exact triDir_act _ _ hd
  · intro d _
    exact act_act_inv f d
  · intro d _
    exact act_inv_act f d
  · intro d _
    change _ = act f _
    split_ifs
    · rw [act_act_inv]
    · rw [act_zero]

theorem act_inj (f : IT) (p q : Node) : act f p = act f q ↔ p = q :=
  ⟨fun h => by rw [← act_inv_act f p, h, act_inv_act], fun h => by rw [h]⟩

theorem half_add_self (d : Node) : half (d + d) = d := by
  obtain ⟨a, b⟩ := d
  unfold half
  rw [ite_eq_left (by simp only [Prod.mk_add_mk]; omega)]
  ext <;> simp only [Prod.mk_add_mk] <;> omega

theorem half_eq_zero {v : Node} (h : ¬ ∃ d, v = d + d) : half v = 0 := by
  obtain ⟨a, b⟩ := v
  unfold half
  refine ite_eq_right fun h' => h ⟨(a / 2, b / 2), ?_⟩
  simp only [Prod.mk_add_mk, Prod.mk.injEq] at h' ⊢
  omega

theorem half_act (f : IT) (v : Node) : half (act f v) = act f (half v) := by
  by_cases h : ∃ d, v = d + d
  · obtain ⟨d, rfl⟩ := h
    rw [act_add, half_add_self, half_add_self]
  · rw [half_eq_zero h, act_zero, half_eq_zero]
    rintro ⟨d, hd⟩
    exact h ⟨act (inv f) d, by rw [← act_add, ← hd, act_inv_act]⟩

theorem act2_act (f : IT) (c : Fin 2) (l g : Node) :
    act2 c (act f l) (act f g) = act f (act2 c l g) := by
  classical
  unfold act2
  simp only [← act_sub, ← act_add, ← act_neg, half_act, triDir_act_iff, act_eq_zero, act_inj]
  split_ifs <;> first | rfl | exact (act_zero f).symm

/-- The rule commutes with every isometry: no view is ambiguous. -/
theorem rule_equivariant (V : Node → Option (Fin 2)) (f : IT) :
    rule (fun u => V (act (inv f) u)) = (act f (rule V).1, (rule V).2) := by
  unfold rule
  simp only [nbr_act, act_zero]
  cases V 0 with
  | none => simp [act_zero]
  | some c => simp [act2_act]

/-! ## The algorithm -/

/-- The colours of the six robots: leader, two followers, three beacons. -/
def col : Fin 6 → Fin 2 := ![0, 1, 1, 0, 0, 0]

/-- The positions of the leader, the front and the back follower, and the three beacons. -/
def cfg (l f g b₀ b₁ b₂ : Node) : Fin 6 → Node := ![l, f, g, b₀, b₁, b₂]

/-- The initial positions (Fig. 16 of the paper, with its origin). -/
def start : Fin 6 → Node := cfg (3, 1) (2, 1) (1, 1) (4, 2) (2, 3) (0, -1)

theorem start_injective : Function.Injective start := by
  unfold start cfg
  decide

/-- The algorithm `A₂^△`: six robots, two colours. -/
noncomputable def alg : InfGridAlgo .tri where
  robots := 6
  colours := 2
  robots_pos := by norm_num
  colours_pos := by norm_num
  start := fun j => (start j, col j)
  start_node := fun _ => trivial
  start_inj := start_injective
  rule := rule

/-! ## One round, without frames -/

open Classical in
/-- `d` if it is a neighbour offset, and `0` otherwise. -/
noncomputable def unit (d : Node) : Node := if triDir d then d else 0

/-- The sum of the offsets, from `v`, of the robots of colour `c` next to `v`. -/
noncomputable def near (p : Fin 6 → Node) (v : Node) (c : Fin 2) : Node :=
  ∑ j, if col j = c then unit (p j - v) else 0

/-- The positions after one round. -/
noncomputable def nxt (p : Fin 6 → Node) (j : Fin 6) : Node :=
  p j + unit (act2 (col j) (near p (p j) 0) (near p (p j) 1))

/-- Nothing hides the origin or a neighbour offset. -/
theorem not_between {d : Node} (h : d = 0 ∨ triDir d) (w : Node) : ¬ Between w d := by
  obtain ⟨a, b⟩ := w
  obtain ⟨x, y⟩ := d
  rintro ⟨h1, h2, h3, h4, h5, h6, h7⟩
  simp only [ne_eq, Prod.mk.injEq, Prod.mk_eq_zero, triDir] at h h1 h2 h3 h4 h5 h6 h7
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ <;> simp [abs_le] at h3 h4 h5 h6 h7 <;> omega

theorem reach_near {Φ : ℕ} (hΦ : 1 ≤ Φ) (v : Node) {d : Node} (h : d = 0 ∨ triDir d) :
    Reach .tri Φ v (v + d) := by
  obtain ⟨n, rfl⟩ : ∃ n, Φ = n + 1 := ⟨Φ - 1, by omega⟩
  rcases h with rfl | h
  · rw [add_zero]
    exact .here
  · refine .step (w := v + d) ?_ .here
    refine ⟨trivial, trivial, ?_⟩
    rwa [add_sub_cancel_left]

theorem view_near {Φ : ℕ} (hΦ : 1 ≤ Φ) {p : Fin 6 → Node} (hp : Function.Injective p) (v : Node)
    {d : Node} (h : d = 0 ∨ triDir d) (c : Fin 2) :
    view .tri Φ (fun j => (p j, col j)) v d = some c ↔ ∃ j, p j = v + d ∧ col j = c := by
  unfold view
  split_ifs with hex
  · have hs := (Classical.choose_spec hex).1
    constructor
    · intro hc
      exact ⟨_, hs, Option.some.inj hc⟩
    · rintro ⟨j, hj, rfl⟩
      have : Classical.choose hex = j := hp (hs.trans hj.symm)
      rw [this]
  · constructor
    · intro hc
      cases hc
    · rintro ⟨j, hj, -⟩
      exact absurd ⟨j, hj, reach_near hΦ v h, fun ⟨_, hb⟩ => not_between h _ hb⟩ hex

theorem nbr_view {Φ : ℕ} (hΦ : 1 ≤ Φ) {p : Fin 6 → Node} (hp : Function.Injective p) (v : Node)
    (c : Fin 2) : nbr (view .tri Φ (fun j => (p j, col j)) v) c = near p v c := by
  classical
  have key : ∀ d ∈ dirs, (if view .tri Φ (fun j => (p j, col j)) v d = some c then d else 0) =
      ∑ j, if p j = v + d ∧ col j = c then d else 0 := by
    intro d hd
    rw [mem_dirs] at hd
    by_cases hj : ∃ j, p j = v + d ∧ col j = c
    · rw [ite_eq_left ((view_near hΦ hp v (Or.inr hd) c).2 hj)]
      obtain ⟨j, hj⟩ := hj
      rw [Finset.sum_eq_single j]
      · rw [ite_eq_left hj]
      · intro j' _ hne
        exact ite_eq_right fun h' => hne (hp (h'.1.trans hj.1.symm))
      · intro h'
        exact absurd (Finset.mem_univ j) h'
    · rw [ite_eq_right (fun h' => hj ((view_near hΦ hp v (Or.inr hd) c).1 h'))]
      exact (Finset.sum_eq_zero fun j _ => ite_eq_right fun h' => hj ⟨j, h'⟩).symm
  unfold nbr near
  rw [Finset.sum_congr rfl key, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hc : col j = c
  · have : ∀ d ∈ dirs, (if p j = v + d ∧ col j = c then d else 0) =
        if p j - v = d then d else 0 := by
      intro d _
      have : (p j = v + d ∧ col j = c) ↔ p j - v = d := by
        rw [sub_eq_iff_eq_add', and_iff_left hc]
      simp only [this]
    rw [Finset.sum_congr rfl this, Finset.sum_ite_eq, ite_eq_left hc]
    unfold unit
    simp only [mem_dirs]
  · rw [ite_eq_right hc]
    exact Finset.sum_eq_zero fun d _ => ite_eq_right fun h' => hc h'.2

/-- Under every frame, robot `j` moves as `nxt` says and keeps its colour. -/
theorem move_eq {Φ : ℕ} (hΦ : 1 ≤ Φ) {p : Fin 6 → Node} (hp : Function.Injective p) (j : Fin 6)
    (f : IT) : move Φ alg (fun j => (p j, col j)) j f = (nxt p j, col j) := by
  classical
  have h0 : view .tri Φ (fun j => (p j, col j)) (p j) 0 = some (col j) :=
    (view_near hΦ hp (p j) (Or.inl rfl) _).2 ⟨j, (add_zero _).symm, rfl⟩
  have hr : rule (view .tri Φ (fun j => (p j, col j)) (p j)) =
      (act2 (col j) (near p (p j) 0) (near p (p j) 1), col j) := by
    unfold rule
    rw [h0]
    simp only [nbr_view hΦ hp]
  have ho : out Φ alg (fun j => (p j, col j)) j f =
      (act f (act2 (col j) (near p (p j) 0) (near p (p j) 1)), col j) := by
    change rule (fun u => view .tri Φ (fun j => (p j, col j)) (p j) (act (inv f) u)) = _
    rw [rule_equivariant (view .tri Φ (fun j => (p j, col j)) (p j)) f, hr]
  unfold move
  rw [ho]
  simp only [N0, triDir_act_iff, act_inv_act]
  rfl

/-! ## The configurations of phase `i` -/

/-- Start of phase `i`, one round before the paper's `C^i`: the leader sees the first beacon. -/
def cA (i : ℤ) :=
  cfg (3 + i, 1 - i) (2 + i, 1 - i) (1 + i, 1 - i)
    (4 + i, 2 - i) (2 + i, 3 + 2 * i) (-2 * i, -1 - i)
/-- The paper's `C^i`: the diamond at the first beacon. -/
def cA' (i : ℤ) :=
  cfg (3 + i, 2 - i) (3 + i, 1 - i) (2 + i, 1 - i)
    (4 + i, 2 - i) (2 + i, 3 + 2 * i) (-2 * i, -1 - i)
/-- The group leaves the first beacon. -/
def cA'' (i : ℤ) :=
  cfg (3 + i, 3 - i) (3 + i, 2 - i) (3 + i, 1 - i)
    (4 + i, 1 - i) (2 + i, 3 + 2 * i) (-2 * i, -1 - i)
/-- `s` rounds along the first side. -/
def cB (i s : ℤ) :=
  cfg (3 + i, 3 - i + s) (3 + i, 2 - i + s) (3 + i, 1 - i + s)
    (5 + i, 1 - i) (2 + i, 3 + 2 * i) (-2 * i, -1 - i)
/-- The diamond at the second beacon. -/
def cB' (i : ℤ) :=
  cfg (2 + i, 2 + 2 * i) (3 + i, 3 + 2 * i) (3 + i, 2 + 2 * i)
    (5 + i, 1 - i) (2 + i, 3 + 2 * i) (-2 * i, -1 - i)
/-- The group leaves the second beacon. -/
def cB'' (i : ℤ) :=
  cfg (1 + i, 1 + 2 * i) (2 + i, 2 + 2 * i) (3 + i, 3 + 2 * i)
    (5 + i, 1 - i) (3 + i, 4 + 2 * i) (-2 * i, -1 - i)
/-- `s` rounds along the second side. -/
def cC (i s : ℤ) :=
  cfg (1 + i - s, 1 + 2 * i - s) (2 + i - s, 2 + 2 * i - s) (3 + i - s, 3 + 2 * i - s)
    (5 + i, 1 - i) (3 + i, 5 + 2 * i) (-2 * i, -1 - i)
/-- The diamond at the third beacon. -/
def cC' (i : ℤ) :=
  cfg (1 - 2 * i, -i) (-2 * i, -i) (1 - 2 * i, 1 - i)
    (5 + i, 1 - i) (3 + i, 5 + 2 * i) (-2 * i, -1 - i)
/-- The group leaves the third beacon. -/
def cC'' (i : ℤ) :=
  cfg (2 - 2 * i, -i) (1 - 2 * i, -i) (-2 * i, -i)
    (5 + i, 1 - i) (3 + i, 5 + 2 * i) (-2 * i - 1, -1 - i)
/-- `s` rounds along the third side. -/
def cD (i s : ℤ) :=
  cfg (2 - 2 * i + s, -i) (1 - 2 * i + s, -i) (-2 * i + s, -i)
    (5 + i, 1 - i) (3 + i, 5 + 2 * i) (-2 * i - 2, -2 - i)

/-- The configurations of the run. -/
inductive Inv : (Fin 6 → Node) → Prop
  | A (i : ℤ) (h : 0 ≤ i) : Inv (cA i)
  | A' (i : ℤ) (h : 0 ≤ i) : Inv (cA' i)
  | A'' (i : ℤ) (h : 0 ≤ i) : Inv (cA'' i)
  | B (i s : ℤ) (h : 0 ≤ i) (h0 : 1 ≤ s) (h1 : s ≤ 3 * i) : Inv (cB i s)
  | B' (i : ℤ) (h : 0 ≤ i) : Inv (cB' i)
  | B'' (i : ℤ) (h : 0 ≤ i) : Inv (cB'' i)
  | C (i s : ℤ) (h : 0 ≤ i) (h0 : 1 ≤ s) (h1 : s ≤ 3 * i + 1) : Inv (cC i s)
  | C' (i : ℤ) (h : 0 ≤ i) : Inv (cC' i)
  | C'' (i : ℤ) (h : 0 ≤ i) : Inv (cC'' i)
  | D (i s : ℤ) (h : 0 ≤ i) (h0 : 1 ≤ s) (h1 : s ≤ 3 * i + 1) : Inv (cD i s)

theorem unit_far {a b : ℤ} (h : ¬ ((a = 1 ∧ b = 0) ∨ (a = -1 ∧ b = 0) ∨ (a = 0 ∧ b = 1) ∨
    (a = 0 ∧ b = -1) ∨ (a = 1 ∧ b = 1) ∨ (a = -1 ∧ b = -1))) : unit (a, b) = (0, 0) := ite_eq_right h

theorem unit_near {a b : ℤ} (h : (a = 1 ∧ b = 0) ∨ (a = -1 ∧ b = 0) ∨ (a = 0 ∧ b = 1) ∨
    (a = 0 ∧ b = -1) ∨ (a = 1 ∧ b = 1) ∨ (a = -1 ∧ b = -1)) : unit (a, b) = (a, b) := ite_eq_left h

theorem triDir_ne_zero {d : Node} (h : triDir d) : d ≠ 0 := by
  rintro rfl
  simp [triDir] at h

/-- Figs. 17a, 19b: only one follower in view. -/
theorem lead_on {l₁ l₂ f₁ f₂ : ℤ} (h : (l₁ = 0 ∧ l₂ = 0) ∧ triDir (f₁, f₂)) :
    act2 0 (l₁, l₂) (f₁, f₂) = (-f₁, -f₂) := by
  obtain ⟨⟨rfl, rfl⟩, h⟩ := h
  unfold act2
  rw [ite_eq_left rfl, ite_eq_right (triDir_ne_zero h), ite_eq_left h]
  exact ite_eq_left rfl

/-- Fig. 18a: the leader enters the corner between the beacon and the follower. -/
theorem lead_turn {l₁ l₂ f₁ f₂ : ℤ} (h : ¬ (l₁ = 0 ∧ l₂ = 0) ∧ triDir (f₁, f₂) ∧
    triDir (l₁ + f₁, l₂ + f₂)) : act2 0 (l₁, l₂) (f₁, f₂) = (l₁ + f₁, l₂ + f₂) := by
  obtain ⟨h0, h1, h2⟩ := h
  unfold act2
  rw [ite_eq_left rfl, ite_eq_right (triDir_ne_zero h1), ite_eq_left h1,
    ite_eq_right (fun e : (l₁, l₂) = (0 : Node) => h0 (Prod.mk.inj e))]
  exact ite_eq_left h2

/-- Fig. 19a: the beacon moves to the other side of the follower. -/
theorem lead_side {l₁ l₂ f₁ f₂ : ℤ} (h : ¬ (l₁ = 0 ∧ l₂ = 0) ∧ triDir (f₁, f₂) ∧
    ¬ triDir (l₁ + f₁, l₂ + f₂)) : act2 0 (l₁, l₂) (f₁, f₂) = (f₁ - l₁, f₂ - l₂) := by
  obtain ⟨h0, h1, h2⟩ := h
  unfold act2
  rw [ite_eq_left rfl, ite_eq_right (triDir_ne_zero h1), ite_eq_left h1,
    ite_eq_right (fun e : (l₁, l₂) = (0 : Node) => h0 (Prod.mk.inj e))]
  exact ite_eq_right h2

/-- Fig. 18b: the leader leaves the diamond. -/
theorem lead_diamond {l₁ l₂ f₁ f₂ : ℤ} (h : ¬ (f₁ = 0 ∧ f₂ = 0) ∧ ¬ triDir (f₁, f₂) ∧
    (l₁ + f₁) % 2 = 0 ∧ (l₂ + f₂) % 2 = 0) :
    act2 0 (l₁, l₂) (f₁, f₂) = (-((l₁ + f₁) / 2), -((l₂ + f₂) / 2)) := by
  obtain ⟨h0, h1, h2⟩ := h
  unfold act2
  rw [ite_eq_left rfl, ite_eq_right (fun e : (f₁, f₂) = (0 : Node) => h0 (Prod.mk.inj e)),
    ite_eq_right h1]
  exact congrArg Neg.neg (ite_eq_left h2)

/-- A beacon without a follower in view stays. -/
theorem lead_stay {l₁ l₂ f₁ f₂ : ℤ} (h : f₁ = 0 ∧ f₂ = 0) :
    act2 0 (l₁, l₂) (f₁, f₂) = (0, 0) := by
  obtain ⟨rfl, rfl⟩ := h
  unfold act2
  rw [ite_eq_left rfl]
  exact ite_eq_left rfl

/-- Fig. 17b: the front follower on a straight line. -/
theorem follow_on {l₁ l₂ f₁ f₂ : ℤ} (h : l₁ = -f₁ ∧ l₂ = -f₂) :
    act2 1 (l₁, l₂) (f₁, f₂) = (l₁, l₂) := by
  obtain ⟨rfl, rfl⟩ := h
  unfold act2
  rw [ite_eq_right (by decide)]
  exact ite_eq_left rfl

/-- Figs. 17c, 18d, 18e: the back follower moves to the front one. -/
theorem follow_back {l₁ l₂ f₁ f₂ : ℤ} (h : ¬ (l₁ = -f₁ ∧ l₂ = -f₂) ∧
    ((l₁ = 0 ∧ l₂ = 0) ∨ triDir (l₁, l₂))) : act2 1 (l₁, l₂) (f₁, f₂) = (f₁, f₂) := by
  obtain ⟨h0, h1⟩ := h
  unfold act2
  rw [ite_eq_right (by decide),
    ite_eq_right (fun e : (l₁, l₂) = -((f₁, f₂) : Node) => h0 (Prod.mk.inj e))]
  exact ite_eq_left (h1.imp (fun e => Prod.ext e.1 e.2) id)

/-- Fig. 18c: the front follower in the diamond. -/
theorem follow_diamond {l₁ l₂ f₁ f₂ : ℤ} (h : ¬ (l₁ = -f₁ ∧ l₂ = -f₂) ∧ ¬ (l₁ = 0 ∧ l₂ = 0) ∧
    ¬ triDir (l₁, l₂) ∧ (l₁ + f₁) % 2 = 0 ∧ (l₂ + f₂) % 2 = 0) :
    act2 1 (l₁, l₂) (f₁, f₂) = ((l₁ + f₁) / 2, (l₂ + f₂) / 2) := by
  obtain ⟨h0, h1, h2, h3⟩ := h
  unfold act2
  rw [ite_eq_right (by decide),
    ite_eq_right (fun e : (l₁, l₂) = -((f₁, f₂) : Node) => h0 (Prod.mk.inj e)),
    ite_eq_right (fun e : (l₁, l₂) = (0 : Node) ∨ triDir (l₁, l₂) =>
      e.elim (fun e => h1 (Prod.mk.inj e)) h2)]
  exact ite_eq_left h3

/-- The offset sums of the neighbours in a configuration given by its six positions. -/
theorem near_cfg (l f g b₀ b₁ b₂ v : Node) :
    near (cfg l f g b₀ b₁ b₂) v 0 =
        unit (l - v) + unit (b₀ - v) + unit (b₁ - v) + unit (b₂ - v) ∧
      near (cfg l f g b₀ b₁ b₂) v 1 = unit (f - v) + unit (g - v) := by
  refine ⟨?_, ?_⟩ <;> simp [near, Fin.sum_univ_six, col, cfg]

/-- One round of a configuration given by its six positions. -/
theorem nxt_cfg (l f g b₀ b₁ b₂ : Node) : nxt (cfg l f g b₀ b₁ b₂) =
    cfg
      (l + unit (act2 0 (unit (l - l) + unit (b₀ - l) + unit (b₁ - l) + unit (b₂ - l))
        (unit (f - l) + unit (g - l))))
      (f + unit (act2 1 (unit (l - f) + unit (b₀ - f) + unit (b₁ - f) + unit (b₂ - f))
        (unit (f - f) + unit (g - f))))
      (g + unit (act2 1 (unit (l - g) + unit (b₀ - g) + unit (b₁ - g) + unit (b₂ - g))
        (unit (f - g) + unit (g - g))))
      (b₀ + unit (act2 0 (unit (l - b₀) + unit (b₀ - b₀) + unit (b₁ - b₀) + unit (b₂ - b₀))
        (unit (f - b₀) + unit (g - b₀))))
      (b₁ + unit (act2 0 (unit (l - b₁) + unit (b₀ - b₁) + unit (b₁ - b₁) + unit (b₂ - b₁))
        (unit (f - b₁) + unit (g - b₁))))
      (b₂ + unit (act2 0 (unit (l - b₂) + unit (b₀ - b₂) + unit (b₁ - b₂) + unit (b₂ - b₂))
        (unit (f - b₂) + unit (g - b₂)))) := by
  funext j
  unfold nxt
  obtain ⟨h0, h1⟩ := near_cfg l f g b₀ b₁ b₂ (cfg l f g b₀ b₁ b₂ j)
  rw [h0, h1]
  fin_cases j <;> rfl

theorem cfg_congr {l f g a b c l' f' g' a' b' c' : Node} (h1 : l = l') (h2 : f = f') (h3 : g = g')
    (h4 : a = a') (h5 : b = b') (h6 : c = c') : cfg l f g a b c = cfg l' f' g' a' b' c' := by
  subst h1 h2 h3 h4 h5 h6; rfl

/-- First round of the turn at the first beacon. -/
theorem next_A (i : ℤ) (_h : 0 ≤ i) :
    nxt (cA i) = cA' i := by
  unfold cA cA'
  rw [nxt_cfg]
  apply cfg_congr <;>
    simp (disch := first | omega | (simp only [triDir] <;> omega) | fail) only
      [Prod.mk_sub_mk, Prod.mk_add_mk, unit_far, unit_near, lead_on, lead_turn, lead_side,
        lead_diamond, lead_stay, follow_on, follow_back, follow_diamond, Prod.mk.injEq] <;>
    omega

/-- Second round of the turn at the first beacon. -/
theorem next_A' (i : ℤ) (_h : 0 ≤ i) :
    nxt (cA' i) = cA'' i := by
  unfold cA' cA''
  rw [nxt_cfg]
  apply cfg_congr <;>
    simp (disch := first | omega | (simp only [triDir] <;> omega) | fail) only
      [Prod.mk_sub_mk, Prod.mk_add_mk, unit_far, unit_near, lead_on, lead_turn, lead_side,
        lead_diamond, lead_stay, follow_on, follow_back, follow_diamond, Prod.mk.injEq] <;>
    omega

/-- The first beacon takes its new place (`i > 0`). -/
theorem next_A'' (i : ℤ) (_h : 0 < i) :
    nxt (cA'' i) = cB i 1 := by
  unfold cA'' cB
  rw [nxt_cfg]
  apply cfg_congr <;>
    simp (disch := first | omega | (simp only [triDir] <;> omega) | fail) only
      [Prod.mk_sub_mk, Prod.mk_add_mk, unit_far, unit_near, lead_on, lead_turn, lead_side,
        lead_diamond, lead_stay, follow_on, follow_back, follow_diamond, Prod.mk.injEq] <;>
    omega

/-- In phase `0` the leader sees the second beacon at once. -/
theorem next_A''_zero (i : ℤ) (_h : i = 0) :
    nxt (cA'' i) = cB' i := by
  unfold cA'' cB'
  rw [nxt_cfg]
  apply cfg_congr <;>
    simp (disch := first | omega | (simp only [triDir] <;> omega) | fail) only
      [Prod.mk_sub_mk, Prod.mk_add_mk, unit_far, unit_near, lead_on, lead_turn, lead_side,
        lead_diamond, lead_stay, follow_on, follow_back, follow_diamond, Prod.mk.injEq] <;>
    omega

/-- A round along the first side. -/
theorem next_B (i s : ℤ) (_h : 0 ≤ i) (_h0 : 1 ≤ s) (h1 : s < 3 * i) :
    nxt (cB i s) = cB i (s + 1) := by
  unfold cB
  rw [nxt_cfg]
  apply cfg_congr <;>
    simp (disch := first | omega | (simp only [triDir] <;> omega) | fail) only
      [Prod.mk_sub_mk, Prod.mk_add_mk, unit_far, unit_near, lead_on, lead_turn, lead_side,
        lead_diamond, lead_stay, follow_on, follow_back, follow_diamond, Prod.mk.injEq] <;>
    omega

/-- First round of the turn at the second beacon (`i > 0`). -/
theorem next_B_end (i : ℤ) (_h : 0 < i) :
    nxt (cB i (3 * i)) = cB' i := by
  unfold cB cB'
  rw [nxt_cfg]
  apply cfg_congr <;>
    simp (disch := first | omega | (simp only [triDir] <;> omega) | fail) only
      [Prod.mk_sub_mk, Prod.mk_add_mk, unit_far, unit_near, lead_on, lead_turn, lead_side,
        lead_diamond, lead_stay, follow_on, follow_back, follow_diamond, Prod.mk.injEq] <;>
    omega

/-- Second round of the turn at the second beacon. -/
theorem next_B' (i : ℤ) (_h : 0 ≤ i) :
    nxt (cB' i) = cB'' i := by
  unfold cB' cB''
  rw [nxt_cfg]
  apply cfg_congr <;>
    simp (disch := first | omega | (simp only [triDir] <;> omega) | fail) only
      [Prod.mk_sub_mk, Prod.mk_add_mk, unit_far, unit_near, lead_on, lead_turn, lead_side,
        lead_diamond, lead_stay, follow_on, follow_back, follow_diamond, Prod.mk.injEq] <;>
    omega

/-- The second beacon takes its new place. -/
theorem next_B'' (i : ℤ) (_h : 0 ≤ i) :
    nxt (cB'' i) = cC i 1 := by
  unfold cB'' cC
  rw [nxt_cfg]
  apply cfg_congr <;>
    simp (disch := first | omega | (simp only [triDir] <;> omega) | fail) only
      [Prod.mk_sub_mk, Prod.mk_add_mk, unit_far, unit_near, lead_on, lead_turn, lead_side,
        lead_diamond, lead_stay, follow_on, follow_back, follow_diamond, Prod.mk.injEq] <;>
    omega

/-- A round along the second side. -/
theorem next_C (i s : ℤ) (_h : 0 ≤ i) (h0 : 1 ≤ s) (h1 : s < 3 * i + 1) :
    nxt (cC i s) = cC i (s + 1) := by
  unfold cC
  rw [nxt_cfg]
  apply cfg_congr <;>
    simp (disch := first | omega | (simp only [triDir] <;> omega) | fail) only
      [Prod.mk_sub_mk, Prod.mk_add_mk, unit_far, unit_near, lead_on, lead_turn, lead_side,
        lead_diamond, lead_stay, follow_on, follow_back, follow_diamond, Prod.mk.injEq] <;>
    omega

/-- First round of the turn at the third beacon. -/
theorem next_C_end (i : ℤ) (_h : 0 ≤ i) :
    nxt (cC i (3 * i + 1)) = cC' i := by
  unfold cC cC'
  rw [nxt_cfg]
  apply cfg_congr <;>
    simp (disch := first | omega | (simp only [triDir] <;> omega) | fail) only
      [Prod.mk_sub_mk, Prod.mk_add_mk, unit_far, unit_near, lead_on, lead_turn, lead_side,
        lead_diamond, lead_stay, follow_on, follow_back, follow_diamond, Prod.mk.injEq] <;>
    omega

/-- Second round of the turn at the third beacon. -/
theorem next_C' (i : ℤ) (_h : 0 ≤ i) :
    nxt (cC' i) = cC'' i := by
  unfold cC' cC''
  rw [nxt_cfg]
  apply cfg_congr <;>
    simp (disch := first | omega | (simp only [triDir] <;> omega) | fail) only
      [Prod.mk_sub_mk, Prod.mk_add_mk, unit_far, unit_near, lead_on, lead_turn, lead_side,
        lead_diamond, lead_stay, follow_on, follow_back, follow_diamond, Prod.mk.injEq] <;>
    omega

/-- The third beacon takes its new place. -/
theorem next_C'' (i : ℤ) (_h : 0 ≤ i) :
    nxt (cC'' i) = cD i 1 := by
  unfold cC'' cD
  rw [nxt_cfg]
  apply cfg_congr <;>
    simp (disch := first | omega | (simp only [triDir] <;> omega) | fail) only
      [Prod.mk_sub_mk, Prod.mk_add_mk, unit_far, unit_near, lead_on, lead_turn, lead_side,
        lead_diamond, lead_stay, follow_on, follow_back, follow_diamond, Prod.mk.injEq] <;>
    omega

/-- A round along the third side. -/
theorem next_D (i s : ℤ) (_h : 0 ≤ i) (h0 : 1 ≤ s) (h1 : s < 3 * i + 1) :
    nxt (cD i s) = cD i (s + 1) := by
  unfold cD
  rw [nxt_cfg]
  apply cfg_congr <;>
    simp (disch := first | omega | (simp only [triDir] <;> omega) | fail) only
      [Prod.mk_sub_mk, Prod.mk_add_mk, unit_far, unit_near, lead_on, lead_turn, lead_side,
        lead_diamond, lead_stay, follow_on, follow_back, follow_diamond, Prod.mk.injEq] <;>
    omega

/-- The last round of phase `i` leads to phase `i + 1`. -/
theorem next_D_end (i : ℤ) (_h : 0 ≤ i) :
    nxt (cD i (3 * i + 1)) = cA (i + 1) := by
  unfold cD cA
  rw [nxt_cfg]
  apply cfg_congr <;>
    simp (disch := first | omega | (simp only [triDir] <;> omega) | fail) only
      [Prod.mk_sub_mk, Prod.mk_add_mk, unit_far, unit_near, lead_on, lead_turn, lead_side,
        lead_diamond, lead_stay, follow_on, follow_back, follow_diamond, Prod.mk.injEq] <;>
    omega

/-- The configurations of the run are closed under a round. -/
theorem inv_next {p : Fin 6 → Node} (hp : Inv p) : Inv (nxt p) := by
  cases hp with
  | A i h => rw [next_A i h]; exact .A' i h
  | A' i h => rw [next_A' i h]; exact .A'' i h
  | A'' i h =>
    rcases h.lt_or_eq with h2 | h2
    · rw [next_A'' i h2]; exact .B i 1 h le_rfl (by omega)
    · rw [next_A''_zero i h2.symm]; exact .B' i h
  | B i s h h0 h1 =>
    rcases h1.lt_or_eq with h2 | rfl
    · rw [next_B i s h h0 h2]; exact .B i _ h (by omega) (by omega)
    · rw [next_B_end i (by omega)]; exact .B' i h
  | B' i h => rw [next_B' i h]; exact .B'' i h
  | B'' i h => rw [next_B'' i h]; exact .C i 1 h le_rfl (by omega)
  | C i s h h0 h1 =>
    rcases h1.lt_or_eq with h2 | rfl
    · rw [next_C i s h h0 h2]; exact .C i _ h (by omega) (by omega)
    · rw [next_C_end i h]; exact .C' i h
  | C' i h => rw [next_C' i h]; exact .C'' i h
  | C'' i h => rw [next_C'' i h]; exact .D i 1 h le_rfl (by omega)
  | D i s h h0 h1 =>
    rcases h1.lt_or_eq with h2 | rfl
    · rw [next_D i s h h0 h2]; exact .D i _ h (by omega) (by omega)
    · rw [next_D_end i h]; exact .A _ (by omega)

/-! ## No collision -/

theorem cfg_injective {l f g a b c : Node} (h :
      l ≠ f ∧ l ≠ g ∧ l ≠ a ∧ l ≠ b ∧ l ≠ c ∧ f ≠ g ∧ f ≠ a ∧ f ≠ b ∧ f ≠ c ∧ g ≠ a ∧ g ≠ b ∧
      g ≠ c ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c) :
    Function.Injective (cfg l f g a b c) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := h
  intro x y hxy
  fin_cases x <;> fin_cases y <;> first
    | rfl
    | (exfalso; revert hxy; first
        | exact h1 | exact h2 | exact h3 | exact h4 | exact h5 | exact h6 | exact h7
        | exact h8 | exact h9 | exact h10 | exact h11 | exact h12 | exact h13 | exact h14
        | exact h15
        | exact h1.symm | exact h2.symm | exact h3.symm | exact h4.symm | exact h5.symm
        | exact h6.symm | exact h7.symm | exact h8.symm | exact h9.symm | exact h10.symm
        | exact h11.symm | exact h12.symm | exact h13.symm | exact h14.symm | exact h15.symm)

/-- In every configuration of the run the robots are on six different nodes. -/
theorem inv_injective {p : Fin 6 → Node} (hp : Inv p) : Function.Injective p := by
  cases hp <;> apply cfg_injective <;>
    simp only [ne_eq, Prod.mk.injEq] <;> omega

/-- Two robots `x ≠ y` do not swap their nodes between `p` and `q`. -/
def NoSwap (p q : Fin 6 → Node) : Prop := ∀ x y, x ≠ y → ¬ (q x = p y ∧ q y = p x)

theorem cfg_noSwap {l f g a b c l' f' g' a' b' c' : Node} (h :
      ¬ (l' = f ∧ f' = l) ∧ ¬ (l' = g ∧ g' = l) ∧ ¬ (l' = a ∧ a' = l) ∧ ¬ (l' = b ∧ b' = l) ∧
      ¬ (l' = c ∧ c' = l) ∧ ¬ (f' = g ∧ g' = f) ∧ ¬ (f' = a ∧ a' = f) ∧ ¬ (f' = b ∧ b' = f) ∧
      ¬ (f' = c ∧ c' = f) ∧ ¬ (g' = a ∧ a' = g) ∧ ¬ (g' = b ∧ b' = g) ∧ ¬ (g' = c ∧ c' = g) ∧
      ¬ (a' = b ∧ b' = a) ∧ ¬ (a' = c ∧ c' = a) ∧ ¬ (b' = c ∧ c' = b)) :
    NoSwap (cfg l f g a b c) (cfg l' f' g' a' b' c') := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := h
  intro x y hxy hs
  fin_cases x <;> fin_cases y <;> first
    | exact hxy rfl
    | exact h1 hs | exact h2 hs | exact h3 hs | exact h4 hs | exact h5 hs | exact h6 hs
    | exact h7 hs | exact h8 hs | exact h9 hs | exact h10 hs | exact h11 hs | exact h12 hs
    | exact h13 hs | exact h14 hs | exact h15 hs
    | exact h1 hs.symm | exact h2 hs.symm | exact h3 hs.symm | exact h4 hs.symm
    | exact h5 hs.symm | exact h6 hs.symm | exact h7 hs.symm | exact h8 hs.symm
    | exact h9 hs.symm | exact h10 hs.symm | exact h11 hs.symm | exact h12 hs.symm
    | exact h13 hs.symm | exact h14 hs.symm | exact h15 hs.symm

/-- No two robots swap their nodes in a round of the run. -/
theorem inv_noSwap {p : Fin 6 → Node} (hp : Inv p) : NoSwap p (nxt p) := by
  cases hp with
  | A i h => rw [next_A i h]; apply cfg_noSwap; simp only [Prod.mk.injEq]; omega
  | A' i h => rw [next_A' i h]; apply cfg_noSwap; simp only [Prod.mk.injEq]; omega
  | A'' i h =>
    rcases h.lt_or_eq with h2 | h2
    · rw [next_A'' i h2]; apply cfg_noSwap; simp only [Prod.mk.injEq]; omega
    · rw [next_A''_zero i h2.symm]; apply cfg_noSwap; simp only [Prod.mk.injEq]; omega
  | B i s h h0 h1 =>
    rcases h1.lt_or_eq with h2 | rfl
    · rw [next_B i s h h0 h2]; apply cfg_noSwap; simp only [Prod.mk.injEq]; omega
    · rw [next_B_end i (by omega)]; apply cfg_noSwap; simp only [Prod.mk.injEq]; omega
  | B' i h => rw [next_B' i h]; apply cfg_noSwap; simp only [Prod.mk.injEq]; omega
  | B'' i h => rw [next_B'' i h]; apply cfg_noSwap; simp only [Prod.mk.injEq]; omega
  | C i s h h0 h1 =>
    rcases h1.lt_or_eq with h2 | rfl
    · rw [next_C i s h h0 h2]; apply cfg_noSwap; simp only [Prod.mk.injEq]; omega
    · rw [next_C_end i h]; apply cfg_noSwap; simp only [Prod.mk.injEq]; omega
  | C' i h => rw [next_C' i h]; apply cfg_noSwap; simp only [Prod.mk.injEq]; omega
  | C'' i h => rw [next_C'' i h]; apply cfg_noSwap; simp only [Prod.mk.injEq]; omega
  | D i s h h0 h1 =>
    rcases h1.lt_or_eq with h2 | rfl
    · rw [next_D i s h h0 h2]; apply cfg_noSwap; simp only [Prod.mk.injEq]; omega
    · rw [next_D_end i h]; apply cfg_noSwap; simp only [Prod.mk.injEq]; omega

/-! ## The run -/

/-- The positions at round `t`. -/
noncomputable def traj : ℕ → Fin 6 → Node
  | 0 => start
  | t + 1 => nxt (traj t)

theorem start_eq : start = cA 0 := by
  unfold start cA
  norm_num

theorem traj_inv (t : ℕ) : Inv (traj t) := by
  induction t with
  | zero =>
    change Inv start
    rw [start_eq]
    exact .A 0 le_rfl
  | succ t ih => exact inv_next ih

/-- The run is the same under every schedule of frames. -/
theorem run_eq {Φ : ℕ} (hΦ : 1 ≤ Φ) (σ : ℕ → Fin 6 → IT) (t : ℕ) :
    run Φ alg σ t = fun j => (traj t j, col j) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    funext j
    change move Φ alg (run Φ alg σ t) j (σ t j) = _
    rw [ih]
    exact move_eq hΦ (inv_injective (traj_inv t)) j _

/-- No configuration of the run is dangerous. -/
theorem not_dangerous {Φ : ℕ} (hΦ : 1 ≤ Φ) {p : Fin 6 → Node} (hp : Inv p) :
    ¬ Dangerous Φ alg (fun j => (p j, col j)) := by
  rintro ⟨x, y, hxy, f, f', -, -, h⟩
  have hx := move_eq hΦ (inv_injective hp) x f
  have hy := move_eq hΦ (inv_injective hp) y f'
  rw [hx, hy] at h
  rcases h with h | h
  · exact hxy (inv_injective (inv_next hp) h)
  · exact inv_noSwap hp x y hxy h

/-- The configuration `p` occurs in the run. -/
def Reached (p : Fin 6 → Node) : Prop := ∃ t, traj t = p

theorem Reached.next {p q : Fin 6 → Node} (h : Reached p) (hq : nxt p = q) : Reached q := by
  obtain ⟨t, rfl⟩ := h
  exact ⟨t + 1, hq⟩

theorem reached_A'' {i : ℤ} (h : 0 ≤ i) (hr : Reached (cA i)) : Reached (cA'' i) :=
  (hr.next (next_A i h)).next (next_A' i h)

theorem reached_B {i : ℤ} (h : 0 ≤ i) (hr : Reached (cA i)) (s : ℕ) (hs : (s : ℤ) + 1 ≤ 3 * i) :
    Reached (cB i (s + 1)) := by
  induction s with
  | zero =>
    have := (reached_A'' h hr).next (next_A'' i (by omega))
    simpa using this
  | succ s ih =>
    push_cast at hs ⊢
    exact (ih (by omega)).next (next_B i _ h (by omega) (by omega))

theorem reached_B' {i : ℤ} (h : 0 ≤ i) (hr : Reached (cA i)) : Reached (cB' i) := by
  rcases h.lt_or_eq with h2 | h2
  · have := reached_B h hr (3 * i - 1).toNat (by omega)
    rw [Int.toNat_of_nonneg (by omega), sub_add_cancel] at this
    exact this.next (next_B_end i h2)
  · exact (reached_A'' h hr).next (next_A''_zero i h2.symm)

theorem reached_C {i : ℤ} (h : 0 ≤ i) (hr : Reached (cA i)) (s : ℕ) (hs : (s : ℤ) ≤ 3 * i) :
    Reached (cC i (s + 1)) := by
  induction s with
  | zero =>
    have := ((reached_B' h hr).next (next_B' i h)).next (next_B'' i h)
    simpa using this
  | succ s ih =>
    push_cast at hs ⊢
    exact (ih (by omega)).next (next_C i _ h (by omega) (by omega))

theorem reached_C' {i : ℤ} (h : 0 ≤ i) (hr : Reached (cA i)) : Reached (cC' i) := by
  have := reached_C h hr (3 * i).toNat (by omega)
  rw [Int.toNat_of_nonneg (by omega)] at this
  exact this.next (next_C_end i h)

theorem reached_D {i : ℤ} (h : 0 ≤ i) (hr : Reached (cA i)) (s : ℕ) (hs : (s : ℤ) ≤ 3 * i) :
    Reached (cD i (s + 1)) := by
  induction s with
  | zero =>
    have := ((reached_C' h hr).next (next_C' i h)).next (next_C'' i h)
    simpa using this
  | succ s ih =>
    push_cast at hs ⊢
    exact (ih (by omega)).next (next_D i _ h (by omega) (by omega))

/-- Every phase begins, and one round later the paper's `C^i` occurs (`next_A`), for every `i`. -/
theorem reached_phase (i : ℕ) : Reached (cA i) := by
  induction i with
  | zero => exact ⟨0, start_eq⟩
  | succ i ih =>
    have := reached_D (by omega) ih (3 * (i : ℤ)).toNat (by omega)
    rw [Int.toNat_of_nonneg (by omega)] at this
    push_cast
    exact this.next (next_D_end i (by omega))

/-- A node occupied in a reached configuration is visited. -/
theorem Reached.visits {p : Fin 6 → Node} (h : Reached p) (j : Fin 6) {v : Node} (hv : p j = v) :
    ∃ t j, traj t j = v := by
  obtain ⟨t, rfl⟩ := h
  exact ⟨t, j, hv⟩

/-- Every node is visited: it is `(2, 1)` or lies on the triangle of the phase
`max (x - 3) (-y) (y - x)`. -/
theorem covers (v : Node) : ∃ t j, traj t j = v := by
  obtain ⟨x, y⟩ := v
  by_cases h0 : x ≤ 2 ∧ 1 ≤ y ∧ y < x
  · refine (reached_phase 0).visits 1 (?_ : ((2 + ((0 : ℕ) : ℤ), 1 - ((0 : ℕ) : ℤ)) : Node) = _)
    ext <;> simp <;> omega
  obtain ⟨m, hm⟩ : ∃ m : ℕ, ((m : ℤ) = x - 3 ∨ (m : ℤ) = -y ∨ (m : ℤ) = y - x) ∧
      x - 3 ≤ m ∧ -y ≤ m ∧ y - x ≤ m :=
    ⟨(max (x - 3) (max (-y) (y - x))).toNat, by omega⟩
  have hr := reached_phase m
  have hm0 : (0 : ℤ) ≤ m := by omega
  by_cases hy : y = -m
  · -- the third side
    by_cases h1 : x = -2 * m
    · refine (reached_C hm0 hr (3 * m) (by push_cast; omega)).visits 0 (?_ : ((_, _) : Node) = _)
      ext <;> push_cast <;> omega
    by_cases h2 : x = 1 - 2 * m
    · refine (reached_C' hm0 hr).visits 0 (?_ : ((_, _) : Node) = _)
      ext <;> simp only [] <;> omega
    by_cases h3 : x = 2 - 2 * m
    · refine ((reached_C' hm0 hr).next (next_C' m hm0)).visits 0 (?_ : ((_, _) : Node) = _)
      ext <;> simp only [] <;> omega
    · refine (reached_D hm0 hr (x - 3 + 2 * m).toNat (by omega)).visits 0 (?_ : ((_, _) : Node) = _)
      ext <;> simp only [] <;> omega
  by_cases hx : x = 3 + m
  · -- the first side
    by_cases h1 : y = 1 - m
    · refine (hr.next (next_A m hm0)).visits 1 (?_ : ((_, _) : Node) = _)
      ext <;> simp only [] <;> omega
    by_cases h2 : y = 2 - m
    · refine (hr.next (next_A m hm0)).visits 0 (?_ : ((_, _) : Node) = _)
      ext <;> simp only [] <;> omega
    by_cases h3 : y = 3 - m
    · refine (reached_A'' hm0 hr).visits 0 (?_ : ((_, _) : Node) = _)
      ext <;> simp only [] <;> omega
    · refine (reached_B hm0 hr (y - 4 + m).toNat (by omega)).visits 0 (?_ : ((_, _) : Node) = _)
      ext <;> simp only [] <;> omega
  · -- the second side
    by_cases h1 : x = 2 + m
    · refine (reached_B' hm0 hr).visits 0 (?_ : ((_, _) : Node) = _)
      ext <;> simp only [] <;> omega
    by_cases h2 : x = 1 + m
    · refine ((reached_B' hm0 hr).next (next_B' m hm0)).visits 0 (?_ : ((_, _) : Node) = _)
      ext <;> simp only [] <;> omega
    · refine (reached_C hm0 hr (m - x).toNat (by omega)).visits 0 (?_ : ((_, _) : Node) = _)
      ext <;> simp only [] <;> omega

/-- **Theorem 3 (Theorem 9) of [Babicky2026Infinite]**, for every visibility radius `Φ ≥ 1`:
`A₂^△` visits every node of the infinite triangular grid and never allows a collision. -/
theorem alg_solves {Φ : ℕ} (hΦ : 1 ≤ Φ) : Solves Φ alg := by
  refine ⟨fun σ _ v _ => ?_, fun σ _ t => ?_⟩
  · obtain ⟨t, j, h⟩ := covers v
    exact ⟨t, j, (congrArg Prod.fst (congrFun (run_eq hΦ σ t) j)).trans h⟩
  · rw [run_eq hΦ σ t]
    exact not_dangerous hΦ (traj_inv t)

/-! ## The row -/

/-- [Babicky2026Infinite], Theorem 3: six robots, two colours, visibility 1. -/
theorem babicky_inftri_fsync_visit_1 :
    Claims.exploration_luminous.obligation_Babicky2026Infinite_inftri_fsync_visit_1_at_model :=
  ⟨(alg : InfGridAlgo .tri), fun _ => le_refl 6, fun _ => le_refl 2, trivial, trivial,
    ⟨(), trivial⟩, fun _ _ => alg_solves le_rfl⟩

end MobilityMatters.Survey.ExplorationLuminous.Rows.InftriSixRobots
