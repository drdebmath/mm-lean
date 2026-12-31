module

public import MobilityMatters.Formalization.Bound.ExplorationLuminous.InftriFsyncVisit
public import MobilityMatters.Formalization.Bound.ExplorationLuminous.InftriFsyncVisitPhi2
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FinCases

@[expose] public section

set_option linter.unusedSimpArgs false

/-!
# Five robots with three colours explore the infinite triangular grid

The algorithm `A₃^△` of [Babicky2026Infinite] (Theorem 4, p. 9; full proof: Theorem 10, Appendix B.3, p. 28)
over the model `Assemble/LuminousInfGrid.lean`, for every visibility radius `Φ ≥ 1`.
A leader `L` and a follower `F` walk along the sides of larger and larger triangles; three
beacons `B` mark the corners, and each is pushed outward when the pair turns at it.

| Source | Lean name | Status |
|---|---|---|
| [Babicky2026Infinite] Figs. 21-24, pp. 26-28 (initial configuration, rules) | `start`, `rule`, `alg` | DEFINED |
| [Babicky2026Infinite] Thm 10, "well-defined" (no ambiguous rule) | `rule_equivariant`, `move_eq` | PROVED |
| [Babicky2026Infinite] Thm 10, phases `C^i` to `C^(i+1)` | `inv_next`, `reached_phase` | PROVED |
| [Babicky2026Infinite] Thm 10, the triangles `S_i` cover the grid | `covers` | PROVED |
| [Babicky2026Infinite] Thm 4 = Thm 10 (IGE), any `Φ ≥ 1` | `alg_solves` | PROVED |
| row `Babicky2026Infinite_inftri_fsync_visit_0` | `babicky_inftri_fsync_visit_0` | PROVED |
| row `Babicky2026Infinite_inftri_fsync_visit_phi2_1` | `babicky_inftri_fsync_visit_phi2_1` | PROVED |
| row `Das2025Infinite_inftri_fsync_visit_phi2_0` | `das_inftri_fsync_visit_phi2_0` | PROVED (by `A₃^△`, not by the source's algorithm) |

## Declared deviations

* `rule` is total.  On the views of the paper's figures it is the paper's rule; on some views that
  never occur in the run the paper has no rule (the robot stays) while `rule` may move.
* With `Φ = 2` the rule ignores every offset at distance 2; nothing at distance 1 is ever hidden
  (`not_between`), so the run is the one of `Φ = 1`.
* The algorithm `A^VRL_254` of [Das2025Infinite] (five robots, four colours) is NOT FORMALISED: its
  row asks for at most five robots and at most four colours, which `A₃^△` meets with three colours.
* The model does not measure time or memory (both are `0`), so the parts `Bound.finite` of the rows
  say nothing.
-/

namespace MobilityMatters.Survey.ExplorationLuminous.Rows.InftriFiveRobots

open MobilityMatters.Formalization
open MobilityMatters.Assemble.LuminousInfGrid

/-! ## The rule -/

/-- The six neighbour offsets of the triangular grid, as a finite set. -/
def dirs : Finset Node := {(1, 0), (-1, 0), (0, 1), (0, -1), (1, 1), (-1, -1)}

theorem mem_dirs (d : Node) : d ∈ dirs ↔ triDir d := by
  obtain ⟨a, b⟩ := d
  simp [dirs, triDir]

open Classical in
/-- The sum of the neighbour offsets at which the view `V` shows the colour `c`: the offset of the
neighbour of colour `c` if there is exactly one, and `0` if there is none. -/
noncomputable def nbr (V : Node → Option (Fin 3)) (c : Fin 3) : Node :=
  ∑ d ∈ dirs, if V d = some c then d else 0

open Classical in
/-- The move of a robot of colour `c` whose neighbours of colours `L`, `F`, `B` are at the offsets
`l`, `f`, `b` (`0`: none).  Leader (`c = 0`): turn away from a beacon next to the follower,
otherwise walk away from the follower.  Follower (`c = 1`): move to the leader.  Beacon (`c = 2`):
if it sees both, move to the other common side of the leader; if it sees only the follower, move
away from it. -/
noncomputable def act3 (c : Fin 3) (l f b : Node) : Node :=
  if c = 0 then (if triDir b ∧ triDir (f - b) then f - b else -f)
  else if c = 1 then l
  else if l = 0 then -f else if f = 0 then 0 else l - f

/-- The rule of `A₃^△` (Figs. 22-24 of the paper), with the colours `L = 0`, `F = 1`, `B = 2`;
the colours never change. -/
noncomputable def rule (V : Node → Option (Fin 3)) : Node × Fin 3 :=
  match V 0 with
  | some c => (act3 c (nbr V 0) (nbr V 1) (nbr V 2), c)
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

theorem nbr_act (V : Node → Option (Fin 3)) (c : Fin 3) (f : IT) :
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

theorem act3_act (f : IT) (c : Fin 3) (l g b : Node) :
    act3 c (act f l) (act f g) (act f b) = act f (act3 c l g b) := by
  classical
  unfold act3
  simp only [← act_sub, triDir_act_iff, act_eq_zero, ← act_neg]
  split_ifs <;> first | rfl | exact (act_zero f).symm

/-- The rule commutes with every isometry: no view is ambiguous. -/
theorem rule_equivariant (V : Node → Option (Fin 3)) (f : IT) :
    rule (fun u => V (act (inv f) u)) = (act f (rule V).1, (rule V).2) := by
  unfold rule
  simp only [nbr_act, act_zero]
  cases V 0 with
  | none => simp [act_zero]
  | some c => simp [act3_act]

/-! ## The algorithm -/

/-- The colours of the five robots: leader, follower, three beacons. -/
def col : Fin 5 → Fin 3 := ![0, 1, 2, 2, 2]

/-- The positions of the leader, the follower and the three beacons. -/
def cfg (l f b₀ b₁ b₂ : Node) : Fin 5 → Node := ![l, f, b₀, b₁, b₂]

/-- The initial positions (Fig. 21 of the paper, with its origin). -/
def start : Fin 5 → Node := cfg (3, 1) (2, 1) (2, 0) (4, 3) (0, 1)

theorem start_injective : Function.Injective start := by
  unfold start cfg
  decide

/-- The algorithm `A₃^△`: five robots, three colours. -/
noncomputable def alg : InfGridAlgo .tri where
  robots := 5
  colours := 3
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
noncomputable def near (p : Fin 5 → Node) (v : Node) (c : Fin 3) : Node :=
  ∑ j, if col j = c then unit (p j - v) else 0

/-- The positions after one round. -/
noncomputable def nxt (p : Fin 5 → Node) (j : Fin 5) : Node :=
  p j + unit (act3 (col j) (near p (p j) 0) (near p (p j) 1) (near p (p j) 2))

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

theorem view_near {Φ : ℕ} (hΦ : 1 ≤ Φ) {p : Fin 5 → Node} (hp : Function.Injective p) (v : Node)
    {d : Node} (h : d = 0 ∨ triDir d) (c : Fin 3) :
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

theorem nbr_view {Φ : ℕ} (hΦ : 1 ≤ Φ) {p : Fin 5 → Node} (hp : Function.Injective p) (v : Node)
    (c : Fin 3) : nbr (view .tri Φ (fun j => (p j, col j)) v) c = near p v c := by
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
theorem move_eq {Φ : ℕ} (hΦ : 1 ≤ Φ) {p : Fin 5 → Node} (hp : Function.Injective p) (j : Fin 5)
    (f : IT) : move Φ alg (fun j => (p j, col j)) j f = (nxt p j, col j) := by
  classical
  have h0 : view .tri Φ (fun j => (p j, col j)) (p j) 0 = some (col j) :=
    (view_near hΦ hp (p j) (Or.inl rfl) _).2 ⟨j, (add_zero _).symm, rfl⟩
  have hr : rule (view .tri Φ (fun j => (p j, col j)) (p j)) =
      (act3 (col j) (near p (p j) 0) (near p (p j) 1) (near p (p j) 2), col j) := by
    unfold rule
    rw [h0]
    simp only [nbr_view hΦ hp]
  have ho : out Φ alg (fun j => (p j, col j)) j f =
      (act f (act3 (col j) (near p (p j) 0) (near p (p j) 1) (near p (p j) 2)), col j) := by
    change rule (fun u => view .tri Φ (fun j => (p j, col j)) (p j) (act (inv f) u)) = _
    rw [rule_equivariant (view .tri Φ (fun j => (p j, col j)) (p j)) f, hr]
  unfold move
  rw [ho]
  simp only [N0, triDir_act_iff, act_inv_act]
  rfl

/-! ## The configurations of phase `i` -/

/-- Start of phase `i`: the paper's `C^i`. -/
def cA (i : ℤ) := cfg (3 + i, 1 - i) (2 + i, 1 - i) (2 + i, -i) (4 + i, 3 + 2 * i) (-2 * i, 1 - i)
/-- In the turn at the first beacon. -/
def cA' (i : ℤ) := cfg (3 + i, 2 - i) (3 + i, 1 - i) (3 + i, -i) (4 + i, 3 + 2 * i) (-2 * i, 1 - i)
/-- `s` rounds along the first side. -/
def cB (i s : ℤ) :=
  cfg (3 + i, 3 - i + s) (3 + i, 2 - i + s) (3 + i, -1 - i) (4 + i, 3 + 2 * i) (-2 * i, 1 - i)
/-- In the turn at the second beacon. -/
def cB' (i : ℤ) :=
  cfg (2 + i, 2 + 2 * i) (3 + i, 3 + 2 * i) (3 + i, -1 - i) (4 + i, 4 + 2 * i) (-2 * i, 1 - i)
/-- `s` rounds along the second side. -/
def cC (i s : ℤ) := cfg (1 + i - s, 1 + 2 * i - s) (2 + i - s, 2 + 2 * i - s) (3 + i, -1 - i)
  (5 + i, 5 + 2 * i) (-2 * i, 1 - i)
/-- In the turn at the third beacon. -/
def cC' (i : ℤ) :=
  cfg (1 - 2 * i, -i) (-2 * i, -i) (3 + i, -1 - i) (5 + i, 5 + 2 * i) (-2 * i - 1, -i)
/-- `s` rounds along the third side. -/
def cD (i s : ℤ) := cfg (2 - 2 * i + s, -i) (1 - 2 * i + s, -i) (3 + i, -1 - i)
  (5 + i, 5 + 2 * i) (-2 * i - 2, -i)

/-- The configurations of the run. -/
inductive Inv : (Fin 5 → Node) → Prop
  | A (i : ℤ) (h : 0 ≤ i) : Inv (cA i)
  | A' (i : ℤ) (h : 0 ≤ i) : Inv (cA' i)
  | B (i s : ℤ) (h : 0 ≤ i) (h0 : 0 ≤ s) (h1 : s ≤ 3 * i) : Inv (cB i s)
  | B' (i : ℤ) (h : 0 ≤ i) : Inv (cB' i)
  | C (i s : ℤ) (h : 0 ≤ i) (h0 : 0 ≤ s) (h1 : s ≤ 3 * i + 1) : Inv (cC i s)
  | C' (i : ℤ) (h : 0 ≤ i) : Inv (cC' i)
  | D (i s : ℤ) (h : 0 ≤ i) (h0 : 0 ≤ s) (h1 : s ≤ 3 * i + 1) : Inv (cD i s)

theorem unit_far {a b : ℤ} (h : ¬ ((a = 1 ∧ b = 0) ∨ (a = -1 ∧ b = 0) ∨ (a = 0 ∧ b = 1) ∨
    (a = 0 ∧ b = -1) ∨ (a = 1 ∧ b = 1) ∨ (a = -1 ∧ b = -1))) : unit (a, b) = (0, 0) := ite_eq_right h

theorem unit_near {a b : ℤ} (h : (a = 1 ∧ b = 0) ∨ (a = -1 ∧ b = 0) ∨ (a = 0 ∧ b = 1) ∨
    (a = 0 ∧ b = -1) ∨ (a = 1 ∧ b = 1) ∨ (a = -1 ∧ b = -1)) : unit (a, b) = (a, b) := ite_eq_left h

theorem lead_turn {f₁ f₂ b₁ b₂ : ℤ} {l : Node} (h : triDir (b₁, b₂) ∧ triDir (f₁ - b₁, f₂ - b₂)) :
    act3 0 l (f₁, f₂) (b₁, b₂) = (f₁ - b₁, f₂ - b₂) := by
  unfold act3
  rw [ite_eq_left rfl]
  exact ite_eq_left h

theorem lead_on {f₁ f₂ b₁ b₂ : ℤ} {l : Node}
    (h : ¬ (triDir (b₁, b₂) ∧ triDir (f₁ - b₁, f₂ - b₂))) :
    act3 0 l (f₁, f₂) (b₁, b₂) = (-f₁, -f₂) := by
  unfold act3
  rw [ite_eq_left rfl]
  exact ite_eq_right h

theorem follow {l f b : Node} : act3 1 l f b = l := rfl

theorem beacon_away {l₁ l₂ f₁ f₂ : ℤ} {b : Node} (h : l₁ = 0 ∧ l₂ = 0) :
    act3 2 (l₁, l₂) (f₁, f₂) b = (-f₁, -f₂) := by
  obtain ⟨rfl, rfl⟩ := h
  simp [act3]

theorem beacon_stay {l₁ l₂ f₁ f₂ : ℤ} {b : Node} (h : f₁ = 0 ∧ f₂ = 0) :
    act3 2 (l₁, l₂) (f₁, f₂) b = (0, 0) := by
  obtain ⟨rfl, rfl⟩ := h
  simp only [act3]
  split_ifs <;> first | rfl | simp_all

theorem beacon_side {l₁ l₂ f₁ f₂ : ℤ} {b : Node} (h : ¬ (l₁ = 0 ∧ l₂ = 0))
    (h' : ¬ (f₁ = 0 ∧ f₂ = 0)) : act3 2 (l₁, l₂) (f₁, f₂) b = (l₁ - f₁, l₂ - f₂) := by
  simp [act3, h, h']

/-- The offsets of the neighbours in a configuration given by its five positions. -/
theorem near_cfg (l f b₀ b₁ b₂ v : Node) :
    near (cfg l f b₀ b₁ b₂) v 0 = unit (l - v) ∧ near (cfg l f b₀ b₁ b₂) v 1 = unit (f - v) ∧
      near (cfg l f b₀ b₁ b₂) v 2 = unit (b₀ - v) + unit (b₁ - v) + unit (b₂ - v) := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [near, Fin.sum_univ_five, col, cfg]

/-- One round of a configuration given by its five positions. -/
theorem nxt_cfg (l f b₀ b₁ b₂ : Node) : nxt (cfg l f b₀ b₁ b₂) =
    cfg (l + unit (act3 0 (unit (l - l)) (unit (f - l))
          (unit (b₀ - l) + unit (b₁ - l) + unit (b₂ - l))))
      (f + unit (unit (l - f)))
      (b₀ + unit (act3 2 (unit (l - b₀)) (unit (f - b₀)) 0))
      (b₁ + unit (act3 2 (unit (l - b₁)) (unit (f - b₁)) 0))
      (b₂ + unit (act3 2 (unit (l - b₂)) (unit (f - b₂)) 0)) := by
  have hb : ∀ l f b : Node, act3 2 l f b = act3 2 l f 0 := fun _ _ _ => rfl
  funext j
  unfold nxt
  obtain ⟨h0, h1, h2⟩ := near_cfg l f b₀ b₁ b₂ (cfg l f b₀ b₁ b₂ j)
  rw [h0, h1, h2]
  fin_cases j
  · rfl
  · rfl
  · exact congrArg (fun x => b₀ + unit x) (hb _ _ _)
  · exact congrArg (fun x => b₁ + unit x) (hb _ _ _)
  · exact congrArg (fun x => b₂ + unit x) (hb _ _ _)

theorem cfg_congr {l f a b c l' f' a' b' c' : Node} (h1 : l = l') (h2 : f = f') (h3 : a = a')
    (h4 : b = b') (h5 : c = c') : cfg l f a b c = cfg l' f' a' b' c' := by
  subst h1 h2 h3 h4 h5; rfl

/-- First round of the turn at the first beacon. -/
theorem next_A (i : ℤ) (h : 0 ≤ i) : nxt (cA i) = cA' i := by
  unfold cA cA'
  rw [nxt_cfg]
  apply cfg_congr <;>
    simp (disch := first | omega | (simp only [triDir] <;> omega) | fail) only
      [Prod.mk_sub_mk, Prod.mk_add_mk, unit_far, unit_near, lead_turn, lead_on, follow, beacon_away, beacon_stay, beacon_side,
      Prod.mk.injEq] <;>
    omega

/-- Second round of the turn at the first beacon. -/
theorem next_A' (i : ℤ) (h : 0 ≤ i) : nxt (cA' i) = cB i 0 := by
  unfold cA' cB
  rw [nxt_cfg]
  rcases (by omega : i = 0 ∨ 0 < i) with h' | h' <;> apply cfg_congr <;>
    simp (disch := first | omega | (simp only [triDir] <;> omega) | fail) only
      [Prod.mk_sub_mk, Prod.mk_add_mk, unit_far, unit_near, lead_turn, lead_on, follow, beacon_away, beacon_stay, beacon_side,
      Prod.mk.injEq] <;>
    omega

/-- A round along the first side. -/
theorem next_B (i s : ℤ) (h : 0 ≤ i) (h0 : 0 ≤ s) (h1 : s < 3 * i) : nxt (cB i s) = cB i (s + 1) := by
  unfold cB
  rw [nxt_cfg]
  rcases (by omega : s = 3 * i - 1 ∨ s < 3 * i - 1) with h' | h' <;> apply cfg_congr <;>
    simp (disch := first | omega | (simp only [triDir] <;> omega) | fail) only
      [Prod.mk_sub_mk, Prod.mk_add_mk, unit_far, unit_near, lead_turn, lead_on, follow, beacon_away, beacon_stay, beacon_side,
      Prod.mk.injEq] <;>
    omega

/-- First round of the turn at the second beacon. -/
theorem next_B_end (i : ℤ) (h : 0 ≤ i) : nxt (cB i (3 * i)) = cB' i := by
  unfold cB cB'
  rw [nxt_cfg]
  apply cfg_congr <;>
    simp (disch := first | omega | (simp only [triDir] <;> omega) | fail) only
      [Prod.mk_sub_mk, Prod.mk_add_mk, unit_far, unit_near, lead_turn, lead_on, follow, beacon_away, beacon_stay, beacon_side,
      Prod.mk.injEq] <;>
    omega

/-- Second round of the turn at the second beacon. -/
theorem next_B' (i : ℤ) (h : 0 ≤ i) : nxt (cB' i) = cC i 0 := by
  unfold cB' cC
  rw [nxt_cfg]
  apply cfg_congr <;>
    simp (disch := first | omega | (simp only [triDir] <;> omega) | fail) only
      [Prod.mk_sub_mk, Prod.mk_add_mk, unit_far, unit_near, lead_turn, lead_on, follow, beacon_away, beacon_stay, beacon_side,
      Prod.mk.injEq] <;>
    omega

/-- A round along the second side. -/
theorem next_C (i s : ℤ) (_h : 0 ≤ i) (h0 : 0 ≤ s) (h1 : s < 3 * i + 1) : nxt (cC i s) = cC i (s + 1) := by
  unfold cC
  rw [nxt_cfg]
  rcases (by omega : s = 3 * i ∨ s < 3 * i) with h' | h' <;> apply cfg_congr <;>
    simp (disch := first | omega | (simp only [triDir] <;> omega) | fail) only
      [Prod.mk_sub_mk, Prod.mk_add_mk, unit_far, unit_near, lead_turn, lead_on, follow, beacon_away, beacon_stay, beacon_side,
      Prod.mk.injEq] <;>
    omega

/-- First round of the turn at the third beacon. -/
theorem next_C_end (i : ℤ) (h : 0 ≤ i) : nxt (cC i (3 * i + 1)) = cC' i := by
  unfold cC cC'
  rw [nxt_cfg]
  apply cfg_congr <;>
    simp (disch := first | omega | (simp only [triDir] <;> omega) | fail) only
      [Prod.mk_sub_mk, Prod.mk_add_mk, unit_far, unit_near, lead_turn, lead_on, follow, beacon_away, beacon_stay, beacon_side,
      Prod.mk.injEq] <;>
    omega

/-- Second round of the turn at the third beacon. -/
theorem next_C' (i : ℤ) (h : 0 ≤ i) : nxt (cC' i) = cD i 0 := by
  unfold cC' cD
  rw [nxt_cfg]
  apply cfg_congr <;>
    simp (disch := first | omega | (simp only [triDir] <;> omega) | fail) only
      [Prod.mk_sub_mk, Prod.mk_add_mk, unit_far, unit_near, lead_turn, lead_on, follow, beacon_away, beacon_stay, beacon_side,
      Prod.mk.injEq] <;>
    omega

/-- A round along the third side. -/
theorem next_D (i s : ℤ) (_h : 0 ≤ i) (h0 : 0 ≤ s) (h1 : s < 3 * i + 1) : nxt (cD i s) = cD i (s + 1) := by
  unfold cD
  rw [nxt_cfg]
  apply cfg_congr <;>
    simp (disch := first | omega | (simp only [triDir] <;> omega) | fail) only
      [Prod.mk_sub_mk, Prod.mk_add_mk, unit_far, unit_near, lead_turn, lead_on, follow, beacon_away, beacon_stay, beacon_side,
      Prod.mk.injEq] <;>
    omega

/-- The last round of phase `i` leads to phase `i + 1`. -/
theorem next_D_end (i : ℤ) (h : 0 ≤ i) : nxt (cD i (3 * i + 1)) = cA (i + 1) := by
  unfold cD cA
  rw [nxt_cfg]
  apply cfg_congr <;>
    simp (disch := first | omega | (simp only [triDir] <;> omega) | fail) only
      [Prod.mk_sub_mk, Prod.mk_add_mk, unit_far, unit_near, lead_turn, lead_on, follow, beacon_away, beacon_stay, beacon_side,
      Prod.mk.injEq] <;>
    omega

/-- The configurations of the run are closed under a round. -/
theorem inv_next {p : Fin 5 → Node} (hp : Inv p) : Inv (nxt p) := by
  cases hp with
  | A i h => rw [next_A i h]; exact .A' i h
  | A' i h => rw [next_A' i h]; exact .B i 0 h le_rfl (by omega)
  | B i s h h0 h1 =>
    rcases h1.lt_or_eq with h2 | rfl
    · rw [next_B i s h h0 h2]; exact .B i _ h (by omega) (by omega)
    · rw [next_B_end i h]; exact .B' i h
  | B' i h => rw [next_B' i h]; exact .C i 0 h le_rfl (by omega)
  | C i s h h0 h1 =>
    rcases h1.lt_or_eq with h2 | rfl
    · rw [next_C i s h h0 h2]; exact .C i _ h (by omega) (by omega)
    · rw [next_C_end i h]; exact .C' i h
  | C' i h => rw [next_C' i h]; exact .D i 0 h le_rfl (by omega)
  | D i s h h0 h1 =>
    rcases h1.lt_or_eq with h2 | rfl
    · rw [next_D i s h h0 h2]; exact .D i _ h (by omega) (by omega)
    · rw [next_D_end i h]; exact .A _ (by omega)

/-! ## No collision -/

theorem cfg_injective {l f a b c : Node} (h : l ≠ f ∧ l ≠ a ∧ l ≠ b ∧ l ≠ c ∧ f ≠ a ∧ f ≠ b ∧
    f ≠ c ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c) : Function.Injective (cfg l f a b c) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  intro x y hxy
  fin_cases x <;> fin_cases y <;> first
    | rfl
    | (exfalso; revert hxy; first
        | exact h1 | exact h2 | exact h3 | exact h4 | exact h5 | exact h6 | exact h7 | exact h8
        | exact h9 | exact h10 | exact h1.symm | exact h2.symm | exact h3.symm | exact h4.symm
        | exact h5.symm | exact h6.symm | exact h7.symm | exact h8.symm | exact h9.symm
        | exact h10.symm)

/-- In every configuration of the run the robots are on five different nodes. -/
theorem inv_injective {p : Fin 5 → Node} (hp : Inv p) : Function.Injective p := by
  cases hp <;> apply cfg_injective <;>
    simp only [ne_eq, Prod.mk.injEq] <;> omega

/-- Two robots `x ≠ y` do not swap their nodes between `p` and `q`. -/
def NoSwap (p q : Fin 5 → Node) : Prop := ∀ x y, x ≠ y → ¬ (q x = p y ∧ q y = p x)

theorem cfg_noSwap {l f a b c l' f' a' b' c' : Node}
    (h : ¬ (l' = f ∧ f' = l) ∧ ¬ (l' = a ∧ a' = l) ∧ ¬ (l' = b ∧ b' = l) ∧ ¬ (l' = c ∧ c' = l) ∧
      ¬ (f' = a ∧ a' = f) ∧ ¬ (f' = b ∧ b' = f) ∧ ¬ (f' = c ∧ c' = f) ∧ ¬ (a' = b ∧ b' = a) ∧
      ¬ (a' = c ∧ c' = a) ∧ ¬ (b' = c ∧ c' = b)) :
    NoSwap (cfg l f a b c) (cfg l' f' a' b' c') := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  intro x y hxy hs
  fin_cases x <;> fin_cases y <;> first
    | exact hxy rfl
    | exact h1 hs | exact h2 hs | exact h3 hs | exact h4 hs | exact h5 hs | exact h6 hs
    | exact h7 hs | exact h8 hs | exact h9 hs | exact h10 hs
    | exact h1 hs.symm | exact h2 hs.symm | exact h3 hs.symm | exact h4 hs.symm
    | exact h5 hs.symm | exact h6 hs.symm | exact h7 hs.symm | exact h8 hs.symm
    | exact h9 hs.symm | exact h10 hs.symm

/-- No two robots swap their nodes in a round of the run. -/
theorem inv_noSwap {p : Fin 5 → Node} (hp : Inv p) : NoSwap p (nxt p) := by
  cases hp with
  | A i h => rw [next_A i h]; apply cfg_noSwap; simp only [Prod.mk.injEq]; omega
  | A' i h => rw [next_A' i h]; apply cfg_noSwap; simp only [Prod.mk.injEq]; omega
  | B i s h h0 h1 =>
    rcases h1.lt_or_eq with h2 | rfl
    · rw [next_B i s h h0 h2]; apply cfg_noSwap; simp only [Prod.mk.injEq]; omega
    · rw [next_B_end i h]; apply cfg_noSwap; simp only [Prod.mk.injEq]; omega
  | B' i h => rw [next_B' i h]; apply cfg_noSwap; simp only [Prod.mk.injEq]; omega
  | C i s h h0 h1 =>
    rcases h1.lt_or_eq with h2 | rfl
    · rw [next_C i s h h0 h2]; apply cfg_noSwap; simp only [Prod.mk.injEq]; omega
    · rw [next_C_end i h]; apply cfg_noSwap; simp only [Prod.mk.injEq]; omega
  | C' i h => rw [next_C' i h]; apply cfg_noSwap; simp only [Prod.mk.injEq]; omega
  | D i s h h0 h1 =>
    rcases h1.lt_or_eq with h2 | rfl
    · rw [next_D i s h h0 h2]; apply cfg_noSwap; simp only [Prod.mk.injEq]; omega
    · rw [next_D_end i h]; apply cfg_noSwap; simp only [Prod.mk.injEq]; omega

/-! ## The run -/

/-- The positions at round `t`. -/
noncomputable def traj : ℕ → Fin 5 → Node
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
theorem run_eq {Φ : ℕ} (hΦ : 1 ≤ Φ) (σ : ℕ → Fin 5 → IT) (t : ℕ) :
    run Φ alg σ t = fun j => (traj t j, col j) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    funext j
    change move Φ alg (run Φ alg σ t) j (σ t j) = _
    rw [ih]
    exact move_eq hΦ (inv_injective (traj_inv t)) j _

/-- No configuration of the run is dangerous. -/
theorem not_dangerous {Φ : ℕ} (hΦ : 1 ≤ Φ) {p : Fin 5 → Node} (hp : Inv p) :
    ¬ Dangerous Φ alg (fun j => (p j, col j)) := by
  rintro ⟨x, y, hxy, f, f', -, -, h⟩
  have hx := move_eq hΦ (inv_injective hp) x f
  have hy := move_eq hΦ (inv_injective hp) y f'
  rw [hx, hy] at h
  rcases h with h | h
  · exact hxy (inv_injective (inv_next hp) h)
  · exact inv_noSwap hp x y hxy h

/-- The configuration `p` occurs in the run. -/
def Reached (p : Fin 5 → Node) : Prop := ∃ t, traj t = p

theorem Reached.next {p q : Fin 5 → Node} (h : Reached p) (hq : nxt p = q) : Reached q := by
  obtain ⟨t, rfl⟩ := h
  exact ⟨t + 1, hq⟩

theorem reached_B {i : ℤ} (h : 0 ≤ i) (hr : Reached (cA i)) (s : ℕ) (hs : (s : ℤ) ≤ 3 * i) :
    Reached (cB i s) := by
  induction s with
  | zero => exact (hr.next (next_A i h)).next (next_A' i h)
  | succ s ih =>
    push_cast at hs ⊢
    exact (ih (by omega)).next (next_B i s h (by omega) (by omega))

theorem reached_B' {i : ℤ} (h : 0 ≤ i) (hr : Reached (cA i)) : Reached (cB' i) := by
  have := reached_B h hr (3 * i).toNat (by omega)
  rw [Int.toNat_of_nonneg (by omega)] at this
  exact this.next (next_B_end i h)

theorem reached_C {i : ℤ} (h : 0 ≤ i) (hr : Reached (cA i)) (s : ℕ) (hs : (s : ℤ) ≤ 3 * i + 1) :
    Reached (cC i s) := by
  induction s with
  | zero => exact (reached_B' h hr).next (next_B' i h)
  | succ s ih =>
    push_cast at hs ⊢
    exact (ih (by omega)).next (next_C i s h (by omega) (by omega))

theorem reached_D {i : ℤ} (h : 0 ≤ i) (hr : Reached (cA i)) (s : ℕ) (hs : (s : ℤ) ≤ 3 * i + 1) :
    Reached (cD i s) := by
  induction s with
  | zero =>
    have := reached_C h hr (3 * i + 1).toNat (by omega)
    rw [Int.toNat_of_nonneg (by omega)] at this
    exact (this.next (next_C_end i h)).next (next_C' i h)
  | succ s ih =>
    push_cast at hs ⊢
    exact (ih (by omega)).next (next_D i s h (by omega) (by omega))

/-- Every phase begins: the paper's `C^i` occurs in the run, for every `i`. -/
theorem reached_phase (i : ℕ) : Reached (cA i) := by
  induction i with
  | zero => exact ⟨0, start_eq⟩
  | succ i ih =>
    have := reached_D (by omega) ih (3 * (i : ℤ) + 1).toNat (by omega)
    rw [Int.toNat_of_nonneg (by omega)] at this
    push_cast
    exact this.next (next_D_end i (by omega))

/-- A node occupied in a reached configuration is visited. -/
theorem Reached.visits {p : Fin 5 → Node} (h : Reached p) (j : Fin 5) {v : Node} (hv : p j = v) :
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
    by_cases hx : x = -2 * m
    · have := reached_C hm0 hr (3 * m + 1) (by push_cast; omega)
      refine this.visits 0 (?_ : ((_, _) : Node) = _)
      ext <;> push_cast <;> omega
    by_cases hx1 : x = 1 - 2 * m
    · refine (reached_D hm0 hr 0 (by push_cast; omega)).visits 1 (?_ : ((_, _) : Node) = _)
      ext <;> push_cast <;> omega
    · refine (reached_D hm0 hr (x - 2 + 2 * m).toNat (by omega)).visits 0
        (?_ : ((_, _) : Node) = _)
      ext <;> simp only [] <;> omega
  by_cases hx : x = 3 + m
  · -- the first side
    by_cases h1 : y = 1 - m
    · refine ((hr.next (next_A m hm0))).visits 1 (?_ : ((_, _) : Node) = _)
      ext <;> simp only [] <;> omega
    by_cases h2 : y = 2 - m
    · refine ((hr.next (next_A m hm0))).visits 0 (?_ : ((_, _) : Node) = _)
      ext <;> simp only [] <;> omega
    · refine (reached_B hm0 hr (y - 3 + m).toNat (by omega)).visits 0 (?_ : ((_, _) : Node) = _)
      ext <;> simp only [] <;> omega
  · -- the second side
    by_cases h1 : x = 2 + m
    · refine (reached_B' hm0 hr).visits 0 (?_ : ((_, _) : Node) = _)
      ext <;> simp only [] <;> omega
    · refine (reached_C hm0 hr (1 + m - x).toNat (by omega)).visits 0 (?_ : ((_, _) : Node) = _)
      ext <;> simp only [] <;> omega

/-- **Theorem 4 (Theorem 10) of [Babicky2026Infinite]**, for every visibility radius `Φ ≥ 1`:
`A₃^△` visits every node of the infinite triangular grid and never allows a collision. -/
theorem alg_solves {Φ : ℕ} (hΦ : 1 ≤ Φ) : Solves Φ alg := by
  refine ⟨fun σ _ v _ => ?_, fun σ _ t => ?_⟩
  · obtain ⟨t, j, h⟩ := covers v
    exact ⟨t, j, (congrArg Prod.fst (congrFun (run_eq hΦ σ t) j)).trans h⟩
  · rw [run_eq hΦ σ t]
    exact not_dangerous hΦ (traj_inv t)

/-! ## The rows -/

/-- [Babicky2026Infinite], Theorem 4: five robots, three colours, visibility 1. -/
theorem babicky_inftri_fsync_visit_0 :
    Claims.exploration_luminous.obligation_Babicky2026Infinite_inftri_fsync_visit_0_at_model :=
  ⟨(alg : InfGridAlgo .tri), fun _ => le_refl 5, fun _ => le_refl 3, trivial, trivial,
    ⟨(), trivial⟩, fun _ _ => alg_solves le_rfl⟩

/-- [Babicky2026Infinite], Theorem 4, with visibility 2: the same algorithm. -/
theorem babicky_inftri_fsync_visit_phi2_1 :
    Claims.exploration_luminous.obligation_Babicky2026Infinite_inftri_fsync_visit_phi2_1_at_model :=
  ⟨(alg : InfGridAlgo .tri), fun _ => le_refl 5, fun _ => le_refl 3, trivial, trivial,
    ⟨(), trivial⟩, fun _ _ => alg_solves one_le_two⟩

/-- The bound of [Das2025Infinite], Theorem 1 (five robots, four colours, visibility 2), met by
the three-colour algorithm of [Babicky2026Infinite]. -/
theorem das_inftri_fsync_visit_phi2_0 :
    Claims.exploration_luminous.obligation_Das2025Infinite_inftri_fsync_visit_phi2_0_at_model :=
  ⟨(alg : InfGridAlgo .tri), fun _ => le_refl 5, fun _ => (by decide : 3 ≤ 4), trivial, trivial,
    ⟨(), trivial⟩, fun _ _ => alg_solves one_le_two⟩

end MobilityMatters.Survey.ExplorationLuminous.Rows.InftriFiveRobots
