module

public import MobilityMatters.Formalization.Bound.ExplorationLuminous.InftriObliviousFsyncVisitPhi2
public import Mathlib.Tactic.FinCases
public import Mathlib.Logic.Equiv.Basic

@[expose] public section

/-!
# Eight oblivious robots explore the infinite triangular grid with visibility 2

The algorithm `A₁^△` of [Babicky2026Infinite] (Theorem 2; full proof: Theorem 8, Appendix B.1,
pp. 15-20) over the model `Assemble/LuminousInfGrid.lean`: eight robots of one colour, visibility 2,
opaque robots.  A moving group of five robots (front, two side robots, two back robots) walks along
the sides of larger and larger triangles; three beacons mark the corners, and each is pushed outward
when the group turns at it.

| Source | Lean name | Status |
|---|---|---|
| [Babicky2026Infinite] Figs. 10-13, pp. 16-18 (initial configuration, rules) | `init0`, `patterns`, `alg` | DEFINED |
| [Babicky2026Infinite] Thm 8, phases `C^i` to `C^(i+1)` | `next_spec`, `occurs_A` | PROVED |
| [Babicky2026Infinite] Thm 8, "well-defined": in the run every frame gives the same move | `run_eq` | PROVED |
| [Babicky2026Infinite] Thm 8, the triangles `S_i` and the node `(4, 2)` cover the grid | `cover` | PROVED |
| [Babicky2026Infinite] Thm 2 = Thm 8 (IGE, eight robots, one colour, `Φ = 2`) | `alg_solves` | PROVED |
| row `Babicky2026Infinite_inftri_oblivious_fsync_visit_phi2_0` | `eight_robots_one_colour` | PROVED |
| row `optimal_colours_inftri_oblivious_fsync_visit_phi2` | `optimal_colours` | PROVED |

## Conventions and declared deviations

* `patterns` lists the eight rules of Figs. 11-13 in the orientation of the figures.  A view that
  matches no rule up to a symmetry of the grid means "stay"; the paper says it only for the beacons
  that do not see the moving group.
* A robot at the offset `2d` is hidden by a robot at the offset `d` (`half`, `view_isSome`).
* The lower half of the optimality row (at least one colour) holds because every algorithm of the
  model has a colour; it is not an impossibility argument.
* The model does not measure time or memory (both are `0`), so the parts `Bound.finite` of the first
  row say nothing.
-/

namespace MobilityMatters.Survey.ExplorationLuminous.Rows.InftriEightOblivious

open MobilityMatters.Formalization
open MobilityMatters.Assemble.LuminousInfGrid
open MobilityMatters.Survey.ExplorationLuminous.InfiniteGridModels

/-! ## The algorithm -/

/-- The 19 offsets at distance at most 2. -/
def pts : List Node :=
  [(0, 0), (1, 0), (-1, 0), (0, 1), (0, -1), (1, 1), (-1, -1),
    (2, 0), (-2, 0), (0, 2), (0, -2), (2, 2), (-2, -2),
    (2, 1), (1, 2), (-1, 1), (-2, -1), (-1, -2), (1, -1)]

/-- The rules of the paper (visible robots, move): front, side and back robot on a straight line
(Fig. 11), front, side and back robot during an adjustment (Fig. 12), beacon (Fig. 13). -/
def patterns : List (List Node × Node) :=
  [([(0, 0), (0, 1), (-1, -1), (-1, 1), (-2, -1)], (1, 0)),
   ([(0, 0), (0, -1), (-1, -2), (-1, 0), (-2, -2)], (1, 0)),
   ([(0, 0), (1, -1), (1, 0), (0, -2), (-1, -2)], (1, 0)),
   ([(0, 0), (0, 1), (-1, -1), (-1, 1), (-2, -1), (0, -2)], (1, 0)),
   ([(0, 0), (1, 1), (1, 2), (0, 2), (-1, 0), (1, -1)], (0, 1)),
   ([(0, 0), (-1, 1), (-2, 0), (0, 1), (-2, -1), (0, -2)], (0, 1)),
   ([(0, 0), (0, 2), (-1, 1)], (1, 0)),
   ([(0, 0), (0, 2)], (0, -1))]

/-- The twelve isometries. -/
def syms : List IT :=
  [(0, false), (1, false), (2, false), (3, false), (4, false), (5, false),
    (0, true), (1, true), (2, true), (3, true), (4, true), (5, true)]

/-- The rule on a view given by its occupied offsets, listed along `pts`: the first rule that
matches up to a symmetry of the grid; a robot whose view matches no rule stays. -/
def ruleC (code : List Bool) : Node :=
  match (syms.product patterns).find?
      (fun q => decide (pts.map (fun u => decide (u ∈ q.2.1.map (act q.1))) = code)) with
  | some q => act q.1 q.2.2
  | none => (0, 0)

/-- The rule on a view given by its occupied offsets. -/
def ruleB (V : Node → Bool) : Node := ruleC (pts.map V)

/-- The transition function `T` of `A₁^△`. -/
def ruleT (V : Node → Option (Fin 1)) : Node × Fin 1 := (ruleB (fun u => (V u).isSome), 0)

/-- The moving group with its front at the origin, for the three directions of travel `(1, 0)`,
`(0, 1)`, `(-1, -1)`: front, the two side robots, the two back robots. -/
def sh : Fin 3 → Fin 5 → Node
  | 0 => ![(0, 0), (0, 1), (-1, -1), (-1, 1), (-2, -1)]
  | 1 => ![(0, 0), (-1, -1), (1, 0), (-1, -2), (1, -1)]
  | 2 => ![(0, 0), (1, 0), (0, 1), (2, 1), (1, 2)]

/-- The configuration with the group of direction `k` and front `q`, and the beacons `a`, `b`, `c`. -/
def cf (k : Fin 3) (q a b c : Node) : Fin 8 → Node :=
  ![q + sh k 0, q + sh k 1, q + sh k 2, q + sh k 3, q + sh k 4, a, b, c]

/-- The initial configuration (Fig. 10, with its origin). -/
def init0 : Fin 8 → Node :=
  ![(5, 2), (5, 3), (4, 1), (4, 3), (3, 1), (5, 0), (7, 6), (0, 1)]

/-- The algorithm `A₁^△`: eight robots, one colour. -/
@[reducible] def alg : InfGridAlgo .tri where
  robots := 8
  colours := 1
  robots_pos := by decide
  colours_pos := by decide
  start := fun i => (init0 i, 0)
  start_node := fun _ => trivial
  start_inj := by
    show Function.Injective (fun i => init0 i)
    decide
  rule := ruleT

/-- The rule depends only on the values of the view on `pts`. -/
theorem ruleB_congr {V V' : Node → Bool} (h : ∀ u ∈ pts, V u = V' u) : ruleB V = ruleB V' := by
  unfold ruleB
  rw [List.map_congr_left h]

/-! ## Views on the triangular grid -/

/-- The offset that hides `u`: the half of `u`, and `0` if there is none. -/
def half (u : Node) : Node := if u.1 % 2 = 0 ∧ u.2 % 2 = 0 then (u.1 / 2, u.2 / 2) else 0

/-- Isometries preserve `pts`. -/
theorem act_mem_pts : ∀ f : IT, ∀ w ∈ pts, act (inv f) w ∈ pts := by decide +kernel

/-- `pts` is closed under `half`. -/
theorem half_mem_pts : ∀ u ∈ pts, half u ∈ pts := by decide +kernel

theorem zero_mem_pts : (0 : Node) ∈ pts := by decide

/-- Every offset of `pts` is reached by a walk of length at most 2. -/
theorem reach_pts {v u : Node} (hu : u ∈ pts) : Reach .tri 2 v (v + u) := by
  have h1 : ∀ d : Node, triDir d → Reach .tri 2 v (v + d) := fun d hd =>
    .step (w := v + d) ⟨trivial, trivial, by rwa [add_sub_cancel_left]⟩ .here
  have h2 : ∀ d e : Node, triDir d → triDir e → Reach .tri 2 v (v + (d + e)) := fun d e hd he => by
    refine .step (w := v + d) ⟨trivial, trivial, by rwa [add_sub_cancel_left]⟩
      (.step (w := v + (d + e)) ⟨trivial, trivial, ?_⟩ .here)
    have : v + (d + e) - (v + d) = e := by abel
    rwa [this]
  simp only [pts, List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl
  · have : v + ((0, 0) : Node) = v := add_zero v
    rw [this]; exact .here
  · exact h1 _ (by simp [triDir])
  · exact h1 _ (by simp [triDir])
  · exact h1 _ (by simp [triDir])
  · exact h1 _ (by simp [triDir])
  · exact h1 _ (by simp [triDir])
  · exact h1 _ (by simp [triDir])
  · exact h2 (1, 0) (1, 0) (by simp [triDir]) (by simp [triDir])
  · exact h2 (-1, 0) (-1, 0) (by simp [triDir]) (by simp [triDir])
  · exact h2 (0, 1) (0, 1) (by simp [triDir]) (by simp [triDir])
  · exact h2 (0, -1) (0, -1) (by simp [triDir]) (by simp [triDir])
  · exact h2 (1, 1) (1, 1) (by simp [triDir]) (by simp [triDir])
  · exact h2 (-1, -1) (-1, -1) (by simp [triDir]) (by simp [triDir])
  · exact h2 (1, 0) (1, 1) (by simp [triDir]) (by simp [triDir])
  · exact h2 (0, 1) (1, 1) (by simp [triDir]) (by simp [triDir])
  · exact h2 (-1, 0) (0, 1) (by simp [triDir]) (by simp [triDir])
  · exact h2 (-1, 0) (-1, -1) (by simp [triDir]) (by simp [triDir])
  · exact h2 (0, -1) (-1, -1) (by simp [triDir]) (by simp [triDir])
  · exact h2 (1, 0) (0, -1) (by simp [triDir]) (by simp [triDir])

/-- The only offset that can hide `u` at distance at most 2 is the half of `u`. -/
theorem between_iff {w u : Node} (hu : u ∈ pts) : Between w u ↔ half u ≠ 0 ∧ w = half u := by
  obtain ⟨a, b⟩ := w
  simp only [pts, List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl <;>
    simp [Between, half, abs_le, Prod.ext_iff] <;> omega

/-- A robot is seen at `u` iff there is one and the half of `u` is free. -/
theorem view_isSome {C : Fin 8 → Node × Fin 1} {v u : Node} (hu : u ∈ pts) :
    (view .tri 2 C v u).isSome = true ↔
      (∃ j, (C j).1 = v + u) ∧ ¬ (half u ≠ 0 ∧ ∃ j, (C j).1 = v + half u) := by
  have hb : (∃ j', Between ((C j').1 - v) u) ↔ (half u ≠ 0 ∧ ∃ j, (C j).1 = v + half u) := by
    simp only [between_iff hu, sub_eq_iff_eq_add']
    exact exists_and_left
  unfold view
  split_ifs with h
  · obtain ⟨j, h1, -, h3⟩ := h
    simp only [Option.isSome_some, true_iff]
    exact ⟨⟨j, h1⟩, fun h => h3 (hb.2 h)⟩
  · simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
    rintro ⟨⟨j, h1⟩, h2⟩
    exact h ⟨j, h1, reach_pts hu, fun h' => h2 (hb.1 h')⟩

/-! ## One round -/

/-- One round leads from `G` to `G'` for every numbering of the robots and every choice of
frames, without a possible collision. -/
def StepTo (G G' : Fin 8 → Node) : Prop :=
  (∀ (π : Equiv.Perm (Fin 8)) (i : Fin 8) (f : IT),
    move 2 alg (fun i => (G (π i), 0)) i f = (G' (π i), 0)) ∧
  (∀ j k, j ≠ k → G' j ≠ G' k) ∧
  (∀ j k, j ≠ k → ¬ (G' j = G k ∧ G' k = G j))

/-- One of the first `m` robots of `K` is at `x`. -/
def occ (m : ℕ) (K : Fin 8 → Node) (x : Node) : Bool :=
  (List.finRange 8).any fun k => decide (k.val < m) && decide (K k = x)

theorem occ_iff {m : ℕ} {K : Fin 8 → Node} {x : Node} :
    occ m K x = true ↔ ∃ k : Fin 8, k.val < m ∧ K k = x := by
  simp [occ]

/-- What a robot at `v` sees at the offset `u` of the first `m` robots of `K`. -/
def seen (m : ℕ) (K : Fin 8 → Node) (v u : Node) : Bool :=
  occ m K (v + u) && !(decide (half u ≠ 0) && occ m K (v + half u))

theorem seen_iff {m : ℕ} {K : Fin 8 → Node} {v u : Node} : seen m K v u = true ↔
    (∃ k : Fin 8, k.val < m ∧ K k = v + u) ∧
      ¬ (half u ≠ 0 ∧ ∃ k : Fin 8, k.val < m ∧ K k = v + half u) := by
  simp only [seen, Bool.and_eq_true, Bool.not_eq_true', occ_iff,
    ← Bool.not_eq_true, decide_eq_true_eq]

/-- `triDir` as a decidable statement. -/
def IsDir (d : Node) : Prop := d ∈ pts.tail.take 6

instance (d : Node) : Decidable (IsDir d) := by unfold IsDir; infer_instance

theorem isDir_imp {d : Node} (h : IsDir d) : N0 .tri d := by
  simp only [IsDir, pts, List.tail_cons, List.take_succ_cons, List.take_zero, List.mem_cons,
    List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [N0, triDir]

/-- Robot `j` of the group `K` moves to its node in `K'` under the frame `f`. -/
def ChkMove (m : ℕ) (K K' : Fin 8 → Node) (j : Fin 8) (f : IT) : Prop :=
  ruleB (fun w => seen m K (K j) (act (inv f) w)) = act f (K' j - K j) ∧
    (IsDir (act f (K' j - K j)) ∨ K' j = K j)

instance (m : ℕ) (K K' : Fin 8 → Node) (j : Fin 8) (f : IT) : Decidable (ChkMove m K K' j f) := by
  unfold ChkMove; infer_instance

/-- Robots `j` and `k` do not share a node and do not collide in the round from `K` to `K'`. -/
def ChkPair (K K' : Fin 8 → Node) (j k : Fin 8) : Prop :=
  K j ≠ K k ∧ K' j ≠ K' k ∧ ¬ (K' j = K k ∧ K' k = K j)

instance (K K' : Fin 8 → Node) (j k : Fin 8) : Decidable (ChkPair K K' j k) := by
  unfold ChkPair; infer_instance

/-- The first `m` robots of `K`, alone on the grid, move to the first `m` nodes of `K'`. -/
def Chk (m : ℕ) (K K' : Fin 8 → Node) : Prop :=
  ∀ j : Fin 8, j.val < m →
    (∀ f : IT, ChkMove m K K' j f) ∧ K' j - K j ∈ pts ∧
    ∀ k : Fin 8, k.val < m → j ≠ k → ChkPair K K' j k

instance (m : ℕ) (K K' : Fin 8 → Node) : Decidable (Chk m K K') := by
  unfold Chk; infer_instance

/-- A beacon that sees no robot stays. -/
theorem alone_stays : ruleB (fun w => decide (w = 0)) = (0, 0) := by decide +kernel

/-- `b` is at distance more than 2 from `a`. -/
def Far (a b : Node) : Prop :=
  2 < b.1 - a.1 ∨ b.1 - a.1 < -2 ∨ 2 < b.2 - a.2 ∨ b.2 - a.2 < -2 ∨
    2 < (b.1 - a.1) - (b.2 - a.2) ∨ (b.1 - a.1) - (b.2 - a.2) < -2

theorem Far.symm {a b : Node} (h : Far a b) : Far b a := by
  unfold Far at *; omega

theorem Far.ne {a b : Node} (h : Far a b) {u : Node} (hu : u ∈ pts) : b ≠ a + u := by
  have key : ∀ u ∈ pts, u.1 ≤ 2 ∧ -2 ≤ u.1 ∧ u.2 ≤ 2 ∧ -2 ≤ u.2 ∧ u.1 - u.2 ≤ 2 ∧
      -2 ≤ u.1 - u.2 := by decide +kernel
  have := key u hu
  rintro rfl
  simp only [Far, Prod.fst_add, Prod.snd_add] at h
  omega

/-- Every isometry fixes the origin. -/
theorem act_zero : ∀ f : IT, act f 0 = 0 := by decide

theorem act_eq_zero {f : IT} {d : Node} : act f d = 0 ↔ d = 0 :=
  ⟨fun h => by rw [← act_inv_act f d, h, act_zero], fun h => by rw [h, act_zero]⟩

/-- The result of a move whose rule output is the image of the offset `d`. -/
theorem move_of_out {C : Fin 8 → Node × Fin 1} {i : Fin 8} {f : IT} {d : Node}
    (ho : ruleB (fun u => (view .tri 2 C (C i).1 (act (inv f) u)).isSome) = act f d)
    (hd : IsDir (act f d) ∨ d = 0) : move 2 alg C i f = ((C i).1 + d, 0) := by
  have ho' : out 2 alg C i f = (act f d, 0) := Prod.ext ho rfl
  unfold move
  rw [ho']
  rcases hd with hd | rfl
  · rw [ite_eq_left (isDir_imp hd), act_inv_act]
  · have h0 : ¬ N0 .tri (act f 0) := by rw [act_zero]; exact not_N0_zero .tri
    rw [ite_eq_right h0]

/-- **One round from a local check.**  The first `m` robots form a group whose round is checked at
concrete nodes; every other robot is a beacon that is far from all robots. -/
theorem stepTo_of_chk {m : ℕ} {p : Node} {K K' G G' : Fin 8 → Node} (hchk : Chk m K K')
    (hG : ∀ j : Fin 8, j.val < m → G j = p + K j)
    (hG' : ∀ j : Fin 8, j.val < m → G' j = p + K' j)
    (hR : ∀ j : Fin 8, m ≤ j.val → G' j = G j)
    (hF : ∀ j k : Fin 8, m ≤ k.val → j ≠ k → Far (G j) (G k)) : StepTo G G' := by
  have hinj : ∀ j k, j ≠ k → G j ≠ G k := by
    intro j k hjk h
    by_cases hk : k.val < m
    · by_cases hj : j.val < m
      · rw [hG j hj, hG k hk] at h
        exact ((hchk j hj).2.2 k hk hjk).1 (add_left_cancel h)
      · exact (hF k j (not_lt.1 hj) hjk.symm).ne zero_mem_pts (by rw [h, add_zero])
    · exact (hF j k (not_lt.1 hk) hjk).ne zero_mem_pts (by rw [h, add_zero])
  have hmv : ∀ j : Fin 8, ∃ u ∈ pts, G' j = G j + u := by
    intro j
    by_cases hj : j.val < m
    · refine ⟨_, (hchk j hj).2.1, ?_⟩
      rw [hG j hj, hG' j hj]
      abel
    · exact ⟨0, zero_mem_pts, by rw [hR j (not_lt.1 hj), add_zero]⟩
  refine ⟨?_, ?_, ?_⟩
  · intro π i f
    have hex : ∀ x : Node, (∃ l, G (π l) = x) ↔ ∃ k, G k = x := fun x =>
      ⟨fun ⟨l, h⟩ => ⟨π l, h⟩, fun ⟨k, h⟩ => ⟨π.symm k, by rwa [Equiv.apply_symm_apply]⟩⟩
    by_cases hj : (π i).val < m
    · obtain ⟨hr1, hr2⟩ := (hchk (π i) hj).1 f
      have hocc : ∀ u ∈ pts, (∃ k, G k = G (π i) + u) ↔
          ∃ k : Fin 8, k.val < m ∧ K k = K (π i) + u := by
        intro u hu
        constructor
        · rintro ⟨k, hk⟩
          by_cases hkm : k.val < m
          · refine ⟨k, hkm, ?_⟩
            rw [hG k hkm, hG _ hj, add_assoc] at hk
            exact add_left_cancel hk
          · exact absurd hk ((hF (π i) k (not_lt.1 hkm) (fun h => hkm (h ▸ hj))).ne hu)
        · rintro ⟨k, hkm, hk⟩
          exact ⟨k, by rw [hG k hkm, hG _ hj, hk, add_assoc]⟩
      have key := move_of_out (C := fun i => (G (π i), 0)) (i := i) (f := f)
        (d := K' (π i) - K (π i)) ?_ ?_
      · rw [key, hG' _ hj]
        refine Prod.ext ?_ rfl
        show G (π i) + (K' (π i) - K (π i)) = p + K' (π i)
        rw [hG _ hj, add_assoc, add_sub_cancel]
      · rw [← hr1]
        apply ruleB_congr
        intro w hw
        have hu := act_mem_pts f w hw
        rw [Bool.eq_iff_iff, view_isSome hu, seen_iff]
        simp only [hex]
        rw [hocc _ hu, hocc _ (half_mem_pts _ hu)]
      · rcases hr2 with h | h
        · exact Or.inl h
        · exact Or.inr (by rw [h, sub_self])
    · have hocc : ∀ u ∈ pts, (∃ k, G k = G (π i) + u) ↔ u = 0 := by
        intro u hu
        constructor
        · rintro ⟨k, hk⟩
          by_cases hki : k = π i
          · subst hki
            exact left_eq_add.1 hk
          · exact absurd hk ((hF k (π i) (not_lt.1 hj) hki).symm.ne hu)
        · rintro rfl
          exact ⟨π i, (add_zero _).symm⟩
      have key := move_of_out (C := fun i => (G (π i), 0)) (i := i) (f := f) (d := 0) ?_
        (Or.inr rfl)
      · rw [key, hR _ (not_lt.1 hj)]
        simp only [add_zero]
      · rw [act_zero]
        refine Eq.trans (ruleB_congr ?_) alone_stays
        intro w hw
        have hu := act_mem_pts f w hw
        rw [Bool.eq_iff_iff, view_isSome hu]
        simp only [hex]
        rw [hocc _ hu, hocc _ (half_mem_pts _ hu), act_eq_zero, decide_eq_true_eq]
        tauto
  · intro j k hjk h
    by_cases hk : k.val < m
    · by_cases hj : j.val < m
      · rw [hG' j hj, hG' k hk] at h
        exact ((hchk j hj).2.2 k hk hjk).2.1 (add_left_cancel h)
      · obtain ⟨u, hu, hu'⟩ := hmv k
        rw [hR j (not_lt.1 hj), hu'] at h
        exact (hF k j (not_lt.1 hj) hjk.symm).ne hu h
    · obtain ⟨u, hu, hu'⟩ := hmv j
      rw [hR k (not_lt.1 hk), hu'] at h
      exact (hF j k (not_lt.1 hk) hjk).ne hu h.symm
  · rintro j k hjk ⟨h, h'⟩
    by_cases hk : k.val < m
    · by_cases hj : j.val < m
      · rw [hG' j hj, hG k hk] at h
        rw [hG' k hk, hG j hj] at h'
        exact ((hchk j hj).2.2 k hk hjk).2.2 ⟨add_left_cancel h, add_left_cancel h'⟩
      · rw [hR j (not_lt.1 hj)] at h
        exact hinj j k hjk h
    · rw [hR k (not_lt.1 hk)] at h'
      exact hinj j k hjk h'.symm

/-! ## The three kinds of rounds -/

/-- One round leads from `G` to `G'` up to the numbering of the robots. -/
def Leads (G G' : Fin 8 → Node) : Prop :=
  ∃ ρ : Equiv.Perm (Fin 8), StepTo G (fun j => G' (ρ j))

/-- The change of roles in a turn: the front robot becomes a back robot, a back robot becomes the
front robot. -/
def turnPerm : Equiv.Perm (Fin 8) where
  toFun := ![4, 2, 1, 0, 3, 5, 6, 7]
  invFun := ![3, 2, 1, 4, 0, 5, 6, 7]
  left_inv := by decide
  right_inv := by decide

/-- The beacons are renamed cyclically: the next one comes first. -/
def beaconPerm : Equiv.Perm (Fin 8) where
  toFun := ![0, 1, 2, 3, 4, 7, 5, 6]
  invFun := ![0, 1, 2, 3, 4, 6, 7, 5]
  left_inv := by decide
  right_inv := by decide

/-- The direction of travel. -/
def dir : Fin 3 → Node := ![(1, 0), (0, 1), (-1, -1)]

/-- The offset from the front robot of the beacon at which the group turns. -/
def bea : Fin 3 → Node := ![(0, -2), (2, 2), (-2, 0)]

/-- `b` is far from the group of direction `k` with front `q`. -/
def FarG (k : Fin 3) (q b : Node) : Prop := ∀ j : Fin 5, Far (q + sh k j) b

/-- `FarG` from the five robots of the group. -/
theorem farG_of {k : Fin 3} {q b : Node} (h0 : Far (q + sh k 0) b) (h1 : Far (q + sh k 1) b)
    (h2 : Far (q + sh k 2) b) (h3 : Far (q + sh k 3) b) (h4 : Far (q + sh k 4) b) : FarG k q b := by
  intro j
  fin_cases j
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4

theorem chk_walk : ∀ k, Chk 5 (cf k 0 0 0 0) (cf k (dir k) 0 0 0) := by decide +kernel

theorem chk_turn : ∀ k, Chk 6 (cf k 0 (bea k) 0 0)
    (fun j => cf (k + 1) (dir (k + 1)) (bea k + dir k) 0 0 (turnPerm j)) := by decide +kernel

theorem chk_leave : ∀ k, Chk 6 (cf (k + 1) (dir (k + 1)) (bea k + dir k) 0 0)
    (fun j => cf (k + 1) (dir (k + 1) + dir (k + 1)) 0 0 (bea k + dir k - dir (k + 1))
      (beaconPerm j)) := by decide +kernel

/-- `cf` commutes with translations on the group. -/
theorem cf_group (k : Fin 3) (p q a b c a' b' c' : Node) (j : Fin 8) (hj : j.val < 5) :
    cf k (p + q) a b c j = p + cf k q a' b' c' j := by
  match j, hj with
  | 0, _ => exact add_assoc _ _ _
  | 1, _ => exact add_assoc _ _ _
  | 2, _ => exact add_assoc _ _ _
  | 3, _ => exact add_assoc _ _ _
  | 4, _ => exact add_assoc _ _ _

theorem cf_six (k : Fin 3) (p q a b c b' c' : Node) (j : Fin 8) (hj : j.val < 6) :
    cf k (p + q) (p + a) b c j = p + cf k q a b' c' j := by
  by_cases h : j.val < 5
  · exact cf_group k p q _ _ _ _ _ _ j h
  · obtain rfl : j = 5 := Fin.ext (by have : (5 : Fin 8).val = 5 := rfl; omega)
    rfl

/-- The far conditions of a configuration whose last two robots are isolated beacons. -/
theorem far_six {k : Fin 3} {q a b c : Node} (hb : FarG k q b) (hc : FarG k q c) (hab : Far a b)
    (hac : Far a c) (hbc : Far b c) (j l : Fin 8) (hl : 6 ≤ l.val) (hjl : j ≠ l) :
    Far (cf k q a b c j) (cf k q a b c l) := by
  match l, hl with
  | 6, _ =>
    match j, hjl with
    | 0, _ => exact hb 0
    | 1, _ => exact hb 1
    | 2, _ => exact hb 2
    | 3, _ => exact hb 3
    | 4, _ => exact hb 4
    | 5, _ => exact hab
    | 6, h => exact absurd rfl h
    | 7, _ => exact hbc.symm
  | 7, _ =>
    match j, hjl with
    | 0, _ => exact hc 0
    | 1, _ => exact hc 1
    | 2, _ => exact hc 2
    | 3, _ => exact hc 3
    | 4, _ => exact hc 4
    | 5, _ => exact hac
    | 6, _ => exact hbc
    | 7, h => exact absurd rfl h

/-- A round along a side, with no beacon in view. -/
theorem leads_walk {k : Fin 3} {q q' a b c : Node} (hq : q' = q + dir k) (ha : FarG k q a)
    (hb : FarG k q b) (hc : FarG k q c) (hab : Far a b) (hac : Far a c) (hbc : Far b c) :
    Leads (cf k q a b c) (cf k q' a b c) := by
  subst hq
  refine ⟨Equiv.refl _, stepTo_of_chk (p := q) (chk_walk k) ?_ ?_ ?_ ?_⟩
  · intro j hj
    conv_lhs => rw [← add_zero q]
    exact cf_group k q 0 _ _ _ _ _ _ j hj
  · intro j hj
    exact cf_group k q (dir k) _ _ _ _ _ _ j hj
  · intro j hj
    match j, hj with
    | 5, _ => rfl
    | 6, _ => rfl
    | 7, _ => rfl
  · intro j l hl hjl
    by_cases h6 : 6 ≤ l.val
    · exact far_six hb hc hab hac hbc j l h6 hjl
    · obtain rfl : l = 5 := Fin.ext (by have : (5 : Fin 8).val = 5 := rfl; omega)
      match j, hjl with
      | 0, _ => exact ha 0
      | 1, _ => exact ha 1
      | 2, _ => exact ha 2
      | 3, _ => exact ha 3
      | 4, _ => exact ha 4
      | 5, h => exact absurd rfl h
      | 6, _ => exact hab.symm
      | 7, _ => exact hac.symm

/-- First round of an adjustment: the group turns at the beacon `a`. -/
theorem leads_turn {k k' : Fin 3} {q q' a a' b c : Node} (hk : k' = k + 1)
    (hq : q' = q + dir (k + 1)) (ha : a = q + bea k) (ha' : a' = q + (bea k + dir k))
    (hb : FarG k q b) (hc : FarG k q c) (hab : Far a b) (hac : Far a c) (hbc : Far b c) :
    Leads (cf k q a b c) (cf k' q' a' b c) := by
  subst hk hq ha ha'
  refine ⟨turnPerm, stepTo_of_chk (p := q) (chk_turn k) ?_ ?_ ?_ (far_six hb hc hab hac hbc)⟩
  · intro j hj
    conv_lhs => rw [← add_zero q]
    rw [add_assoc, zero_add]
    exact cf_six k q 0 _ _ _ _ _ j hj
  · intro j hj
    refine cf_six (k + 1) q (dir (k + 1)) _ _ _ _ _ (turnPerm j) ?_
    revert j; decide
  · intro j hj
    match j, hj with
    | 6, _ => rfl
    | 7, _ => rfl

/-- Second round of an adjustment: the group leaves the beacon, which moves away. -/
theorem leads_leave {k k' : Fin 3} {q q₁ q₂ a a' b c : Node} (hk : k' = k + 1)
    (hq₁ : q₁ = q + dir (k + 1)) (hq₂ : q₂ = q + (dir (k + 1) + dir (k + 1)))
    (ha : a = q + (bea k + dir k)) (ha' : a' = q + (bea k + dir k - dir (k + 1)))
    (hb : FarG k' q₁ b) (hc : FarG k' q₁ c) (hab : Far a b) (hac : Far a c) (hbc : Far b c) :
    Leads (cf k' q₁ a b c) (cf k' q₂ b c a') := by
  subst hk hq₁ hq₂ ha ha'
  refine ⟨beaconPerm, stepTo_of_chk (p := q) (chk_leave k) ?_ ?_ ?_ (far_six hb hc hab hac hbc)⟩
  · intro j hj
    exact cf_six (k + 1) q (dir (k + 1)) _ _ _ _ _ j hj
  · intro j hj
    match j, hj with
    | 0, _ => exact add_assoc _ _ _
    | 1, _ => exact add_assoc _ _ _
    | 2, _ => exact add_assoc _ _ _
    | 3, _ => exact add_assoc _ _ _
    | 4, _ => exact add_assoc _ _ _
    | 5, _ => rfl
  · intro j hj
    match j, hj with
    | 6, _ => rfl
    | 7, _ => rfl

/-! ## The execution -/

/-- The states of the execution.  In phase `i`: `A i` is the paper's `C^i`, at the first beacon;
`A'`, `B'`, `C'` are the configurations between the two rounds of an adjustment; `B i s`, `C i s`,
`D i s` are the configurations after `s` rounds along the first, second and third side. -/
inductive St
  | A (i : ℕ)
  | A' (i : ℕ)
  | B (i s : ℕ)
  | B' (i : ℕ)
  | C (i s : ℕ)
  | C' (i : ℕ)
  | D (i s : ℕ)

/-- The configuration of a state. -/
def cfg : St → Fin 8 → Node
  | .A i => cf 0 (5 + i, 2 - i) (5 + i, -i) (7 + i, 6 + 2 * i) (-2 * i, 1 - i)
  | .A' i => cf 1 (5 + i, 3 - i) (6 + i, -i) (7 + i, 6 + 2 * i) (-2 * i, 1 - i)
  | .B i s => cf 1 (5 + i, 4 - i + s) (7 + i, 6 + 2 * i) (-2 * i, 1 - i) (6 + i, -1 - i)
  | .B' i => cf 2 (4 + i, 3 + 2 * i) (7 + i, 7 + 2 * i) (-2 * i, 1 - i) (6 + i, -1 - i)
  | .C i s => cf 2 (3 + i - s, 2 + 2 * i - s) (-2 * i, 1 - i) (6 + i, -1 - i) (8 + i, 8 + 2 * i)
  | .C' i => cf 0 (3 - 2 * i, 1 - i) (-2 * i - 1, -i) (6 + i, -1 - i) (8 + i, 8 + 2 * i)
  | .D i s => cf 0 (4 - 2 * i + s, 1 - i) (6 + i, -1 - i) (8 + i, 8 + 2 * i) (-2 * i - 2, -i)

/-- The next state. -/
def next : St → St
  | .A i => .A' i
  | .A' i => .B i 0
  | .B i s => if s = 3 * i then .B' i else .B i (s + 1)
  | .B' i => .C i 0
  | .C i s => if s = 3 * i + 1 then .C' i else .C i (s + 1)
  | .C' i => .D i 0
  | .D i s => if s = 3 * i + 1 then .A (i + 1) else .D i (s + 1)

/-- The states that occur: a side is not longer than the paper says. -/
def Valid : St → Prop
  | .B i s => s ≤ 3 * i
  | .C i s => s ≤ 3 * i + 1
  | .D i s => s ≤ 3 * i + 1
  | _ => True

theorem valid_next (s : St) (h : Valid s) : Valid (next s) := by
  cases s with
  | B i s =>
    have h : s ≤ 3 * i := h
    by_cases hs : s = 3 * i
    · simp only [next, hs, ite_true]; trivial
    · simp only [next, hs, ite_false]; exact show s + 1 ≤ _ by omega
  | C i s =>
    have h : s ≤ 3 * i + 1 := h
    by_cases hs : s = 3 * i + 1
    · simp only [next, hs, ite_true]; trivial
    · simp only [next, hs, ite_false]; exact show s + 1 ≤ _ by omega
  | D i s =>
    have h : s ≤ 3 * i + 1 := h
    by_cases hs : s = 3 * i + 1
    · simp only [next, hs, ite_true]; trivial
    · simp only [next, hs, ite_false]; exact show s + 1 ≤ _ by omega
  | _ => first | trivial | exact Nat.zero_le _

/-- The values of `sh`, for rewriting. -/
theorem sh_val : sh 0 0 = (0, 0) ∧ sh 0 1 = (0, 1) ∧ sh 0 2 = (-1, -1) ∧ sh 0 3 = (-1, 1) ∧
    sh 0 4 = (-2, -1) ∧ sh 1 0 = (0, 0) ∧ sh 1 1 = (-1, -1) ∧ sh 1 2 = (1, 0) ∧
    sh 1 3 = (-1, -2) ∧ sh 1 4 = (1, -1) ∧ sh 2 0 = (0, 0) ∧ sh 2 1 = (1, 0) ∧ sh 2 2 = (0, 1) ∧
    sh 2 3 = (2, 1) ∧ sh 2 4 = (1, 2) := by decide

/-- Every valid state leads to the next one. -/
theorem next_spec (s : St) (h : Valid s) : Leads (cfg s) (cfg (next s)) := by
  obtain ⟨a0, a1, a2, a3, a4, b0, b1, b2, b3, b4, c0, c1, c2, c3, c4⟩ := sh_val
  cases s with
  | A i =>
    refine leads_turn rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    case refine_4 | refine_5 =>
      apply farG_of <;> simp only [a0, a1, a2, a3, a4, Far, Prod.mk_add_mk] <;> omega
    case refine_6 | refine_7 | refine_8 => simp only [Far]; omega
    all_goals
      simp [dir, bea]
      try omega
  | A' i =>
    refine leads_leave (k := 0) (q := (5 + i, 2 - i)) rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    case refine_5 | refine_6 =>
      apply farG_of <;> simp only [b0, b1, b2, b3, b4, Far, Prod.mk_add_mk] <;> omega
    case refine_7 | refine_8 | refine_9 => simp only [Far]; omega
    all_goals
      simp [dir, bea]
      try omega
  | B i s =>
    have h : s ≤ 3 * i := h
    by_cases hs : s = 3 * i
    · simp only [next, hs, ite_true]
      refine leads_turn rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      case refine_4 | refine_5 =>
        apply farG_of <;> simp only [b0, b1, b2, b3, b4, Far, Prod.mk_add_mk] <;> omega
      case refine_6 | refine_7 | refine_8 => simp only [Far]; omega
      all_goals
        simp [dir, bea]
        try omega
    · simp only [next, hs, ite_false]
      refine leads_walk ?_ ?_ ?_ ?_ ?_ ?_ ?_
      case refine_2 | refine_3 | refine_4 =>
        apply farG_of <;> simp only [b0, b1, b2, b3, b4, Far, Prod.mk_add_mk] <;> omega
      case refine_5 | refine_6 | refine_7 => simp only [Far]; omega
      all_goals
        simp [dir]
        try omega
  | B' i =>
    refine leads_leave (k := 1) (q := (5 + i, 4 + 2 * i)) rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    case refine_5 | refine_6 =>
      apply farG_of <;> simp only [c0, c1, c2, c3, c4, Far, Prod.mk_add_mk] <;> omega
    case refine_7 | refine_8 | refine_9 => simp only [Far]; omega
    all_goals
      simp [dir, bea]
      try omega
  | C i s =>
    have h : s ≤ 3 * i + 1 := h
    by_cases hs : s = 3 * i + 1
    · simp only [next, hs, ite_true]
      refine leads_turn rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      case refine_4 | refine_5 =>
        apply farG_of <;> simp only [c0, c1, c2, c3, c4, Far, Prod.mk_add_mk] <;> omega
      case refine_6 | refine_7 | refine_8 => simp only [Far]; omega
      all_goals
        simp [dir, bea]
        try omega
    · simp only [next, hs, ite_false]
      refine leads_walk ?_ ?_ ?_ ?_ ?_ ?_ ?_
      case refine_2 | refine_3 | refine_4 =>
        apply farG_of <;> simp only [c0, c1, c2, c3, c4, Far, Prod.mk_add_mk] <;> omega
      case refine_5 | refine_6 | refine_7 => simp only [Far]; omega
      all_goals
        simp [dir]
        try omega
  | C' i =>
    refine leads_leave (k := 2) (q := (2 - 2 * i, 1 - i)) rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    case refine_5 | refine_6 =>
      apply farG_of <;> simp only [a0, a1, a2, a3, a4, Far, Prod.mk_add_mk] <;> omega
    case refine_7 | refine_8 | refine_9 => simp only [Far]; omega
    all_goals
      simp [dir, bea]
      try omega
  | D i s =>
    have h : s ≤ 3 * i + 1 := h
    have key : ∀ q' : Node, q' = (4 - 2 * (i : ℤ) + s + 1, 1 - (i : ℤ)) →
        Leads (cfg (.D i s))
          (cf 0 q' (6 + i, -1 - i) (8 + i, 8 + 2 * i) (-2 * i - 2, -i)) := by
      intro q' hq'
      refine leads_walk ?_ ?_ ?_ ?_ ?_ ?_ ?_
      case refine_2 | refine_3 | refine_4 =>
        apply farG_of <;> simp only [a0, a1, a2, a3, a4, Far, Prod.mk_add_mk] <;> omega
      case refine_5 | refine_6 | refine_7 => simp only [Far]; omega
      rw [hq']
      simp [dir]
    by_cases hs : s = 3 * i + 1
    · simp only [next, hs, ite_true]
      have h1 : cfg (.A (i + 1)) = cf 0 (5 + ((i + 1 : ℕ) : ℤ), 2 - ((i + 1 : ℕ) : ℤ))
          (6 + i, -1 - i) (8 + i, 8 + 2 * i) (-2 * i - 2, -i) := by
        have e1 : ((5 + ((i + 1 : ℕ) : ℤ), -((i + 1 : ℕ) : ℤ)) : Node) = (6 + (i : ℤ), -1 - (i : ℤ)) := by
          rw [Prod.mk.injEq]; omega
        have e2 : ((7 + ((i + 1 : ℕ) : ℤ), 6 + 2 * ((i + 1 : ℕ) : ℤ)) : Node) =
            (8 + (i : ℤ), 8 + 2 * (i : ℤ)) := by
          rw [Prod.mk.injEq]; omega
        have e3 : ((-2 * ((i + 1 : ℕ) : ℤ), 1 - ((i + 1 : ℕ) : ℤ)) : Node) =
            (-2 * (i : ℤ) - 2, -(i : ℤ)) := by
          rw [Prod.mk.injEq]; omega
        rw [← e1, ← e2, ← e3]
        rfl
      rw [h1]
      subst hs
      refine key (5 + ((i + 1 : ℕ) : ℤ), 2 - ((i + 1 : ℕ) : ℤ)) ?_
      rw [Prod.mk.injEq]; omega
    · simp only [next, hs, ite_false]
      refine key (4 - 2 * (i : ℤ) + ((s + 1 : ℕ) : ℤ), 1 - (i : ℤ)) ?_
      rw [Prod.mk.injEq]; omega

/-! ## Every phase is reached -/

/-- The state `s` occurs in the execution. -/
def Occurs (s : St) : Prop := ∃ t, next^[t] (.A 0) = s

theorem Occurs.next {s : St} (h : Occurs s) : Occurs (next s) := by
  obtain ⟨t, rfl⟩ := h
  exact ⟨t + 1, Function.iterate_succ_apply' _ _ _⟩

theorem occurs_B {i : ℕ} (h : Occurs (.A i)) : ∀ s ≤ 3 * i, Occurs (.B i s) := by
  intro s
  induction s with
  | zero => intro _; exact h.next.next
  | succ s ih =>
    intro hn
    have h1 := (ih (by omega)).next
    have h2 : s ≠ 3 * i := by omega
    simpa [InftriEightOblivious.next, h2] using h1

theorem occurs_B' {i : ℕ} (h : Occurs (.A i)) : Occurs (.B' i) := by
  simpa [InftriEightOblivious.next] using (occurs_B h (3 * i) le_rfl).next

theorem occurs_C {i : ℕ} (h : Occurs (.A i)) : ∀ s ≤ 3 * i + 1, Occurs (.C i s) := by
  intro s
  induction s with
  | zero => intro _; exact (occurs_B' h).next
  | succ s ih =>
    intro hn
    have h1 := (ih (by omega)).next
    have h2 : s ≠ 3 * i + 1 := by omega
    simpa [InftriEightOblivious.next, h2] using h1

theorem occurs_C' {i : ℕ} (h : Occurs (.A i)) : Occurs (.C' i) := by
  simpa [InftriEightOblivious.next] using (occurs_C h (3 * i + 1) le_rfl).next

theorem occurs_D {i : ℕ} (h : Occurs (.A i)) : ∀ s ≤ 3 * i + 1, Occurs (.D i s) := by
  intro s
  induction s with
  | zero => intro _; exact (occurs_C' h).next
  | succ s ih =>
    intro hn
    have h1 := (ih (by omega)).next
    have h2 : s ≠ 3 * i + 1 := by omega
    simpa [InftriEightOblivious.next, h2] using h1

/-- Every phase begins: the paper's `C^i` occurs for every `i`. -/
theorem occurs_A : ∀ i, Occurs (.A i)
  | 0 => ⟨0, rfl⟩
  | i + 1 => by
    simpa [InftriEightOblivious.next] using (occurs_D (occurs_A i) (3 * i + 1) le_rfl).next

/-- Every valid state occurs in the execution. -/
theorem occurs_of_valid (s : St) (h : Valid s) : Occurs s := by
  cases s with
  | A i => exact occurs_A i
  | A' i => exact (occurs_A i).next
  | B i s => exact occurs_B (occurs_A i) s h
  | B' i => exact occurs_B' (occurs_A i)
  | C i s => exact occurs_C (occurs_A i) s h
  | C' i => exact occurs_C' (occurs_A i)
  | D i s => exact occurs_D (occurs_A i) s h

/-! ## Every node is visited -/

/-- The front robot of a configuration is at `q`. -/
theorem front (k : Fin 3) (q a b c : Node) : cf k q a b c 0 = q := by
  have : sh k 0 = 0 := by revert k; decide
  show q + sh k 0 = q
  rw [this, add_zero]

/-- **Every node is occupied in some valid state**: `(4, 2)` in the first turn, and every other node
by the front robot, on the triangle of the phase `max (x - 5) (1 - y) (y - x + 1)`. -/
theorem cover (v : Node) : ∃ s, Valid s ∧ ∃ k, cfg s k = v := by
  obtain ⟨x, y⟩ := v
  by_cases h0 : x ≤ 4 ∧ 2 ≤ y ∧ y ≤ x - 2
  · refine ⟨.A' 0, trivial, 1, ?_⟩
    have h1 : cfg (.A' 0) 1 = (4, 2) := by decide
    rw [h1, Prod.mk.injEq]
    omega
  obtain ⟨i, hi⟩ : ∃ i : ℕ, ((i : ℤ) = x - 5 ∨ (i : ℤ) = 1 - y ∨ (i : ℤ) = y - x + 1) ∧
      x - 5 ≤ i ∧ 1 - y ≤ i ∧ y - x + 1 ≤ i :=
    ⟨(max (x - 5) (max (1 - y) (y - x + 1))).toNat, by omega⟩
  by_cases hy : y = 1 - i
  · -- the third side
    by_cases h1 : x = 2 - 2 * i
    · refine ⟨.C i (3 * i + 1), le_rfl, 0, (front _ _ _ _ _).trans ?_⟩
      rw [Prod.mk.injEq]; push_cast; omega
    by_cases h2 : x = 3 - 2 * i
    · refine ⟨.C' i, trivial, 0, (front _ _ _ _ _).trans ?_⟩
      rw [Prod.mk.injEq]; omega
    · refine ⟨.D i (x - 4 + 2 * i).toNat, show _ ≤ _ by omega, 0, (front _ _ _ _ _).trans ?_⟩
      rw [Prod.mk.injEq]; omega
  by_cases hx : x = 5 + i
  · -- the first side
    by_cases h1 : y = 2 - i
    · refine ⟨.A i, trivial, 0, (front _ _ _ _ _).trans ?_⟩
      rw [Prod.mk.injEq]; omega
    by_cases h2 : y = 3 - i
    · refine ⟨.A' i, trivial, 0, (front _ _ _ _ _).trans ?_⟩
      rw [Prod.mk.injEq]; omega
    · refine ⟨.B i (y - 4 + i).toNat, show _ ≤ _ by omega, 0, (front _ _ _ _ _).trans ?_⟩
      rw [Prod.mk.injEq]; omega
  · -- the second side
    by_cases h1 : x = 4 + i
    · refine ⟨.B' i, trivial, 0, (front _ _ _ _ _).trans ?_⟩
      rw [Prod.mk.injEq]; omega
    · refine ⟨.C i (3 + i - x).toNat, show _ ≤ _ by omega, 0, (front _ _ _ _ _).trans ?_⟩
      rw [Prod.mk.injEq]; omega

/-! ## The rows -/

/-- Every state of the execution is valid. -/
theorem valid_iterate (t : ℕ) : Valid (next^[t] (.A 0)) := by
  induction t with
  | zero => trivial
  | succ t ih => rw [Function.iterate_succ_apply']; exact valid_next _ ih

theorem init0_eq : init0 = cfg (.A 0) := by decide

/-- The run under every schedule of frames is the sequence of the states, up to the numbering of
the robots: no rule is ambiguous in the run. -/
theorem run_eq (σ : ℕ → Fin 8 → IT) (t : ℕ) :
    ∃ π : Equiv.Perm (Fin 8), run 2 alg σ t = fun i => (cfg (next^[t] (.A 0)) (π i), 0) := by
  induction t with
  | zero => exact ⟨Equiv.refl _, funext fun i => Prod.ext (congrFun init0_eq i) rfl⟩
  | succ t ih =>
    obtain ⟨π, hπ⟩ := ih
    obtain ⟨ρ, hρ, -, -⟩ := next_spec _ (valid_iterate t)
    refine ⟨π.trans ρ, ?_⟩
    funext i
    show move 2 alg (run 2 alg σ t) i (σ t i) = _
    rw [hπ, Function.iterate_succ_apply']
    exact hρ π i (σ t i)

/-- **[Babicky2026Infinite], Theorems 2 and 8**: `A₁^△` visits every node of the infinite triangular
grid with visibility 2 and never allows a collision. -/
theorem alg_solves : Solves 2 alg := by
  constructor
  · intro σ _ v _
    obtain ⟨s, hs, k, hk⟩ := cover v
    obtain ⟨t, rfl⟩ := occurs_of_valid s hs
    obtain ⟨π, hπ⟩ := run_eq σ t
    refine ⟨t, π.symm k, ?_⟩
    rw [hπ]
    simpa using hk
  · intro σ _ t
    obtain ⟨π, hπ⟩ := run_eq σ t
    obtain ⟨ρ, hρ, h1, h2⟩ := next_spec _ (valid_iterate t)
    rw [hπ]
    rintro ⟨i, j, hij, f, f', -, -, h⟩
    have hne : π i ≠ π j := fun h => hij (π.injective h)
    rw [hρ π i f, hρ π j f'] at h
    rcases h with h | h
    · exact h1 _ _ hne h
    · exact h2 _ _ hne h

/-- `A₁^△` as an algorithm of the oblivious variant. -/
def oblAlg : model_inftri_oblivious_fsync_visit_phi2.Algo :=
  (⟨alg, rfl⟩ : {a : InfGridAlgo .tri // a.colours = 1})

/-- **The survey row** ([Babicky2026Infinite], Theorems 2 and 8): eight oblivious robots of one colour
explore the infinite triangular grid under FSYNC with visibility 2. -/
theorem eight_robots_one_colour :
    Claims.exploration_luminous.obligation_Babicky2026Infinite_inftri_oblivious_fsync_visit_phi2_0_at_model :=
  ⟨oblAlg, fun _ => le_refl 8, fun _ => le_refl 1, trivial, trivial, ⟨(), trivial⟩,
    fun _ _ => alg_solves⟩

/-- **The optimality row**: one colour is enough, by `A₁^△`, and every algorithm has a colour. -/
theorem optimal_colours :
    Claims.exploration_luminous.obligation_optimal_colours_inftri_oblivious_fsync_visit_phi2_at_model :=
  ⟨⟨oblAlg, le_refl 1, ⟨(), trivial⟩, fun _ _ => alg_solves⟩,
    fun a _ => (toAlgo .tri true a).colours_pos⟩

end MobilityMatters.Survey.ExplorationLuminous.Rows.InftriEightOblivious
