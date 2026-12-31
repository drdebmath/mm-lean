module

public import MobilityMatters.Survey.HybridMaintenance.Models.Line
public import MobilityMatters.Survey.HybridMaintenance.Models.Assumptions.Line

@[expose] public section

/-!
# Hybrid Maintenance — `line` (Nokhanji et al. 2023, Theorem 3)

| Survey row | Theorem | Status | Source |
| --- | --- | --- | --- |
| `hybrid-maintenance/line` row 0 (`[Nokhanji2023Dynamic]`) | `obligation_Nokhanji2023Dynamic_line_0` | PROVED | `[Nokhanji2023Dynamic]` Thm 3 (p. 27) |

## Proof overview

We construct a 22-state deterministic finite-state automaton `dlrAlgo` that solves Dynamic Line
Maintenance (`model_line.Solves`) for every admitted world `w` (any `n ≥ 1` tiles initially on
`L_0` at `(0, 0), …, (n - 1, 0)`, robot starting on `(0, 0)`, and any dynamic fault schedule
`w.failAt` under every fair semi-synchronous activation schedule `act`).

- **Patrol (`scanRight` / `scanLeft`):** The robot patrols the contiguous segment `0 .. L - 1`
  on `L_0`. If it stands on a faulty tile at the right end (`x = L - 1`), it lifts it directly
  and disposes of it on `L_2` (`disposeUp1` → `disposeUp2` → `disposePlace`).
- **Fetch and bridge swap (`fetchRight` → `carryLeft` → `swap1`..`swap12`):** On an interior
  faulty tile (`x + 1 < L`), the robot walks right to `(L - 1, 0)`. If that rightmost tile is
  faulty, it disposes of it; otherwise it lifts it as a replacement tile `R`, carries `R` left to
  the first faulty tile `F` on `L_0` (disposing `R` directly if `R` itself fails in transit), and
  exchanges `R` and `F` via a 12-step bridge swap through `(x, 1)` and `(x - 1, 1)` that keeps
  all non-faulty tiles connected at every round.
- **Disposal and return (`disposeUp1`..`disposePlace` → `returnDown1`..`returnLeft`):** Faulty
  tiles are carried up to `L_2`, placed at the first free node moving right, and the robot
  descends back to `L_0` and walks left until it rejoins the line in `scanLeft`.

## Declared deviations from the paper

- **Disposal line `L_2` and bridge swap:** `[Nokhanji2023Dynamic]` (§3.1, Theorem 3, p. 27)
  exchanges tiles through `L_{-1}` (operation `Substitute`) and places faulty tiles in a line on
  `L_1` (operation `Return`). Because `model_line.Solves` requires only that faulty tiles stay
  off `L_0`, that non-faulty tiles eventually form a segment on `L_0`, and Basic Connectivity at
  every round, `dlrAlgo` uses `L_1` exclusively as the temporary swap bridge and `L_2` as the
  disposal line. The faulty tiles may leave gaps on `L_2`: that they form a line (Lemma 2) is NOT
  STATED.
- **No stopping:** the paper's robot stops when at most one non-faulty tile is left; `dlrAlgo`
  patrols forever. The model does not ask for termination.
- **Model boundary:** `model_line` and `model_line_assumptions` are taken verbatim from
  `MobilityMatters.Survey.HybridMaintenance.Models.Line` and `Models.Assumptions.Line`
  (audited in #865).
-/

namespace MobilityMatters.Survey.HybridMaintenance.RowsLine

open MobilityMatters.Formalization
open MobilityMatters.Survey.HybridMaintenance.Models
open MobilityMatters.Survey.HybridMaintenance.Models.Line

/-! ## Section 1: States and Algorithm -/

/-- The 22 states of `dlrAlgo`: patrol (`scanRight`, `scanLeft`), replacement fetch and carry
(`fetchRight`, `carryLeft`), the 12-step bridge swap (`swap1`..`swap12`), disposal on `L_2`
(`disposeUp1`, `disposeUp2`, `disposePlace`), and return to `L_0`
(`returnDown1`, `returnDown2`, `returnLeft`). -/
inductive Q
  | scanRight
  | scanLeft
  | fetchRight
  | carryLeft
  | swap1 | swap2 | swap3 | swap4 | swap5 | swap6
  | swap7 | swap8 | swap9 | swap10 | swap11 | swap12
  | disposeUp1 | disposeUp2 | disposePlace
  | returnDown1 | returnDown2 | returnLeft
  deriving DecidableEq, Repr

/-- Encoding of `Q` into `Fin 22`. -/
def Q.toFin : Q → Fin 22
  | .scanRight => ⟨0, by decide⟩
  | .scanLeft => ⟨1, by decide⟩
  | .fetchRight => ⟨2, by decide⟩
  | .carryLeft => ⟨3, by decide⟩
  | .swap1 => ⟨4, by decide⟩
  | .swap2 => ⟨5, by decide⟩
  | .swap3 => ⟨6, by decide⟩
  | .swap4 => ⟨7, by decide⟩
  | .swap5 => ⟨8, by decide⟩
  | .swap6 => ⟨9, by decide⟩
  | .swap7 => ⟨10, by decide⟩
  | .swap8 => ⟨11, by decide⟩
  | .swap9 => ⟨12, by decide⟩
  | .swap10 => ⟨13, by decide⟩
  | .swap11 => ⟨14, by decide⟩
  | .swap12 => ⟨15, by decide⟩
  | .disposeUp1 => ⟨16, by decide⟩
  | .disposeUp2 => ⟨17, by decide⟩
  | .disposePlace => ⟨18, by decide⟩
  | .returnDown1 => ⟨19, by decide⟩
  | .returnDown2 => ⟨20, by decide⟩
  | .returnLeft => ⟨21, by decide⟩

/-- Decoding of `Fin 22` into `Q`. -/
def Q.ofFin (i : Fin 22) : Q :=
  match i.1 with
  | 0 => .scanRight
  | 1 => .scanLeft
  | 2 => .fetchRight
  | 3 => .carryLeft
  | 4 => .swap1
  | 5 => .swap2
  | 6 => .swap3
  | 7 => .swap4
  | 8 => .swap5
  | 9 => .swap6
  | 10 => .swap7
  | 11 => .swap8
  | 12 => .swap9
  | 13 => .swap10
  | 14 => .swap11
  | 15 => .swap12
  | 16 => .disposeUp1
  | 17 => .disposeUp2
  | 18 => .disposePlace
  | 19 => .returnDown1
  | 20 => .returnDown2
  | _ => .returnLeft

/-- Decoding the `Fin 22` encoding of a state `q` returns `q` itself: `Q.ofFin` and `Q.toFin` are inverse on states. -/
@[simp] theorem Q.ofFin_toFin (q : Q) : Q.ofFin q.toFin = q := by
  cases q <;> rfl

/-- Encoding the `Q` state obtained by decoding `i : Fin 22` returns `i` itself: `Q.toFin` and `Q.ofFin` are inverse on indices. -/
@[simp] theorem Q.toFin_ofFin (i : Fin 22) : (Q.ofFin i).toFin = i := by
  fin_cases i <;> rfl

/-- One-step transition of `dlrAlgo`. -/
def trans (q : Q) (v : View) : Q × Action :=
  match q with
  | .scanRight =>
    if v.here == some true then
      if (v.nbr .right).isNone then (.disposeUp1, .lift)
      else (.fetchRight, .move .right)
    else if (v.nbr .right).isSome then
      (.scanRight, .move .right)
    else
      (.scanLeft, .stay)
  | .scanLeft =>
    if v.here == some true then
      if (v.nbr .right).isNone then (.disposeUp1, .lift)
      else (.fetchRight, .move .right)
    else if (v.nbr .left).isSome then
      (.scanLeft, .move .left)
    else
      (.scanRight, .stay)
  | .fetchRight =>
    if (v.nbr .right).isSome then
      (.fetchRight, .move .right)
    else if v.here == some true then
      (.disposeUp1, .lift)
    else
      (.carryLeft, .lift)
  | .carryLeft =>
    if v.carrying == some true then
      (.disposeUp1, .stay)
    else if v.here == some true then
      (.swap1, .stay)
    else if (v.nbr .left).isSome then
      (.carryLeft, .move .left)
    else
      (.carryLeft, .stay)
  | .swap1 => (.swap2, .move .rightUp)
  | .swap2 => (.swap3, .place)
  | .swap3 => (.swap4, .move .leftDown)
  | .swap4 => (.swap5, .lift)
  | .swap5 => (.swap6, .move .leftUp)
  | .swap6 => (.swap7, .place)
  | .swap7 => (.swap8, .move .right)
  | .swap8 => (.swap9, .lift)
  | .swap9 => (.swap10, .move .leftDown)
  | .swap10 => (.swap11, .place)
  | .swap11 => (.swap12, .move .leftUp)
  | .swap12 => (.disposeUp2, .lift)
  | .disposeUp1 => (.disposeUp2, .move .rightUp)
  | .disposeUp2 => (.disposePlace, .move .rightUp)
  | .disposePlace =>
    if v.here.isNone then (.returnDown1, .place)
    else (.disposePlace, .move .right)
  | .returnDown1 => (.returnDown2, .move .rightDown)
  | .returnDown2 => (.returnLeft, .move .leftDown)
  | .returnLeft =>
    if v.here.isSome then (.scanLeft, .stay)
    else (.returnLeft, .move .left)

/-- The 22-state single-robot algorithm solving `model_line`. -/
def dlrAlgo : Algo where
  k := 22
  q0 := Q.scanRight.toFin
  δ q v :=
    let r := trans (Q.ofFin q) v
    (r.1.toFin, r.2)

/-! ## Section 2: Basic Lattice, Fault, and Configuration Helpers -/

/-- Adjacency is symmetric: if `h : Adj u v`, witnessed by a direction `d` with `v = u + d.vec`, then `Adj v u`, witnessed by the opposite direction. -/
theorem adj_symm {u v : Node} (h : Adj u v) : Adj v u := by
  rcases h with ⟨d, rfl⟩
  cases d with
  | right => exact ⟨.left, by ext <;> simp [Dir.vec]⟩
  | rightUp => exact ⟨.leftDown, by ext <;> simp [Dir.vec]⟩
  | leftUp => exact ⟨.rightDown, by ext <;> simp [Dir.vec]⟩
  | left => exact ⟨.right, by ext <;> simp [Dir.vec]⟩
  | leftDown => exact ⟨.rightUp, by ext <;> simp [Dir.vec]⟩
  | rightDown => exact ⟨.leftUp, by ext <;> simp [Dir.vec]⟩

/-- The node `(x + 1, y)` is adjacent to `(x, y)`, via the direction `Dir.right`. -/
theorem adj_right (x y : ℤ) : Adj (x, y) (x + 1, y) :=
  ⟨.right, by ext <;> simp [Dir.vec]⟩

/-- The node `(x, y + 1)` is adjacent to `(x, y)`, via the direction `Dir.rightUp`. -/
theorem adj_rightUp (x y : ℤ) : Adj (x, y) (x, y + 1) :=
  ⟨.rightUp, by ext <;> simp [Dir.vec]⟩

/-- The node `(x + 1, y - 1)` is adjacent to `(x, y)`, via the direction `Dir.rightDown`. -/
theorem adj_rightDown (x y : ℤ) : Adj (x, y) (x + 1, y - 1) :=
  ⟨.rightDown, by ext <;> simp [Dir.vec]; omega⟩

/-- Faultiness is monotone in time: if `t₁ ≤ t₂` and tile `i` is faulty at `t₁` (`w.faultyAt t₁ i = true`), then it is still faulty at `t₂`. -/
theorem faultyAt_mono (w : World) {t₁ t₂ : ℕ} (h : t₁ ≤ t₂) (i : Fin w.n)
    (hf : w.faultyAt t₁ i = true) : w.faultyAt t₂ i = true := by
  unfold World.faultyAt at hf ⊢
  cases hfi : w.failAt i with
  | none => rw [hfi] at hf; cases hf
  | some s =>
    rw [hfi] at hf
    simp only [decide_eq_true_eq] at hf ⊢
    omega

/-- All posed tiles sit on distinct nodes. -/
def TilesInj {n : ℕ} (c : Config n) : Prop :=
  ∀ i₁ i₂, c.posed i₁ → c.posed i₂ → c.pos i₁ = c.pos i₂ → i₁ = i₂

instance {n : ℕ} (c : Config n) (i : Fin n) : Decidable (c.posed i) :=
  inferInstanceAs (Decidable (c.carry ≠ some i))

/-- Under injectivity `hinj : TilesInj c` of the posed tiles in `c`, `c.tileAt v = some i` holds exactly when tile `i` is posed (`c.posed i`) and its position is `v` (`c.pos i = v`). -/
theorem tileAt_eq_some_iff {n : ℕ} {c : Config n} (hinj : TilesInj c) (v : Node) (i : Fin n) :
    c.tileAt v = some i ↔ c.posed i ∧ c.pos i = v := by
  unfold Config.tileAt
  constructor
  · intro h
    have hp := List.find?_some h
    simpa [Config.posed] using hp
  · intro ⟨hp, hpos⟩
    cases hf : (List.finRange n).find? (fun i' => decide (c.carry ≠ some i' ∧ c.pos i' = v)) with
    | none =>
      have := List.find?_eq_none.mp hf i (List.mem_finRange i)
      simp [Config.posed] at hp
      simp [hp, hpos] at this
    | some i' =>
      have h' : c.posed i' ∧ c.pos i' = v := by simpa [Config.posed] using List.find?_some hf
      have : i' = i := hinj i' i h'.1 hp (h'.2.trans hpos.symm)
      subst this
      rfl

/-- Under injectivity `hinj : TilesInj c` of the posed tiles in `c`, `c.tileAt v = none` holds exactly when no posed tile is at `v`, i.e. every posed tile `i` satisfies `c.pos i ≠ v`. -/
theorem tileAt_eq_none_iff {n : ℕ} {c : Config n} (hinj : TilesInj c) (v : Node) :
    c.tileAt v = none ↔ ∀ i, c.posed i → c.pos i ≠ v := by
  constructor
  · intro h i hp hpos
    have := (tileAt_eq_some_iff hinj v i).2 ⟨hp, hpos⟩
    rw [h] at this
    cases this
  · intro h
    unfold Config.tileAt
    rw [List.find?_eq_none]
    intro i _
    simp only [decide_eq_true_eq, not_and]
    intro hp
    exact h i hp

/-! ## Section 3: TileLayout and Global Invariant -/

/-- Structural invariant on posed tiles:
- all posed tiles occupy distinct nodes (`TilesInj`),
- every posed tile is either in `{0, ..., L - 1} \ hole` on `L_0`, at an `extra` node on `L_1`,
  or faulty on `L_2`,
- every node in `{0, ..., L - 1} \ hole` on `L_0` holds a posed tile. -/
def TileLayout (w : World) (t : ℕ) (c : Config w.n)
    (L : ℕ) (hole : Option ℕ) (extra : Node → Prop) : Prop :=
  TilesInj c ∧
  (∀ i, c.posed i →
    ((∃ x : ℕ, x < L ∧ hole ≠ some x ∧ c.pos i = ((x : ℤ), 0)) ∨
     (extra (c.pos i) ∧ (c.pos i).2 = 1) ∨
     ((c.pos i).2 = 2 ∧ w.faultyAt t i = true))) ∧
  (∀ x : ℕ, x < L → hole ≠ some x → ∃ i, c.posed i ∧ c.pos i = ((x : ℤ), 0))

/-- A `TileLayout` for the configuration `c` at time `t₁` remains a `TileLayout` with the same `L`, `hole` and `extra` at any later time `t₂` with `t₁ ≤ t₂`; only the faultiness of tiles on `L₂` can grow, by `faultyAt_mono`. -/
theorem TileLayout.mono_time {w : World} {t₁ t₂ : ℕ} (ht : t₁ ≤ t₂)
    {c : Config w.n} {L : ℕ} {hole : Option ℕ} {extra : Node → Prop}
    (h : TileLayout w t₁ c L hole extra) : TileLayout w t₂ c L hole extra := by
  refine ⟨h.1, fun i hp => ?_, h.2.2⟩
  rcases h.2.1 i hp with h1 | h2 | ⟨hy, hf⟩
  · exact Or.inl h1
  · exact Or.inr (Or.inl h2)
  · exact Or.inr (Or.inr ⟨hy, faultyAt_mono w ht i hf⟩)

/-- Moving only the robot, from `c.robot` to `r`, does not affect a `TileLayout`: the layout depends only on tile positions and faultiness, so it holds for `{ c with robot := r }` as well. -/
theorem TileLayout.with_robot {w : World} {t : ℕ} {c : Config w.n}
    {L : ℕ} {hole : Option ℕ} {extra : Node → Prop}
    (h : TileLayout w t c L hole extra) (r : Node) :
    TileLayout w t { c with robot := r } L hole extra := h

/-- If `h : TileLayout w t c L hole extra` and `x < L` with `hole ≠ some x`, then the node `((x : ℤ), 0)` on `L₀` holds a tile: some `i` with `c.tileAt ((x : ℤ), 0) = some i`, `c.posed i` and `c.pos i = ((x : ℤ), 0)`. -/
theorem TileLayout.tileAt_L0_some {w : World} {t : ℕ} {c : Config w.n}
    {L : ℕ} {hole : Option ℕ} {extra : Node → Prop}
    (h : TileLayout w t c L hole extra) {x : ℕ} (hx : x < L) (hh : hole ≠ some x) :
    ∃ i, c.tileAt ((x : ℤ), 0) = some i ∧ c.posed i ∧ c.pos i = ((x : ℤ), 0) := by
  obtain ⟨i, hp, hpos⟩ := h.2.2 x hx hh
  exact ⟨i, (tileAt_eq_some_iff h.1 _ i).2 ⟨hp, hpos⟩, hp, hpos⟩

/-- Under `h : TileLayout w t c L hole extra`, no posed tile lies on `L₀` at `(x, 0)` when `hx : x < 0 ∨ (L : ℤ) ≤ x`, i.e. strictly left of `0` or at or beyond the right end `L` of the segment `{0, ..., L - 1}`. Hence `c.tileAt (x, 0) = none`. -/
theorem TileLayout.tileAt_L0_none_of_ge {w : World} {t : ℕ} {c : Config w.n}
    {L : ℕ} {hole : Option ℕ} {extra : Node → Prop}
    (h : TileLayout w t c L hole extra) {x : ℤ} (hx : x < 0 ∨ (L : ℤ) ≤ x) :
    c.tileAt (x, 0) = none := by
  rw [tileAt_eq_none_iff h.1]
  intro i hp hpos
  rcases h.2.1 i hp with ⟨x', hx', _, hpi⟩ | ⟨_, hy⟩ | ⟨hy, _⟩
  · rw [hpos] at hpi
    have := congrArg Prod.fst hpi
    simp at this
    omega
  · rw [hpos] at hy; simp at hy
  · rw [hpos] at hy; simp at hy

/-- Under `h : TileLayout w t c L (some x) extra`, the `L₀` node `((x : ℤ), 0)` is the hole excluded by `TileLayout`, so no posed tile is there. Hence `c.tileAt ((x : ℤ), 0) = none`. -/
theorem TileLayout.tileAt_L0_hole_none {w : World} {t : ℕ} {c : Config w.n}
    {L x : ℕ} {extra : Node → Prop}
    (h : TileLayout w t c L (some x) extra) :
    c.tileAt ((x : ℤ), 0) = none := by
  rw [tileAt_eq_none_iff h.1]
  intro i hp hpos
  rcases h.2.1 i hp with ⟨x', _, hne, hpi⟩ | ⟨_, hy⟩ | ⟨hy, _⟩
  · rw [hpos] at hpi
    have := congrArg Prod.fst hpi
    simp at this
    exact hne (congrArg some (by omega))
  · rw [hpos] at hy; simp at hy
  · rw [hpos] at hy; simp at hy

/-- Under `h : TileLayout w t c L hole extra`, an `L₁` node `(x, 1)` can hold a posed tile only when `extra (x, 1)`. So if `hne : ¬ extra (x, 1)`, then `c.tileAt (x, 1) = none`. -/
theorem TileLayout.tileAt_L1_none {w : World} {t : ℕ} {c : Config w.n}
    {L : ℕ} {hole : Option ℕ} {extra : Node → Prop}
    (h : TileLayout w t c L hole extra) {x : ℤ} (hne : ¬ extra (x, 1)) :
    c.tileAt (x, 1) = none := by
  rw [tileAt_eq_none_iff h.1]
  intro i hp hpos
  rcases h.2.1 i hp with ⟨_, _, _, hpi⟩ | ⟨he, _⟩ | ⟨hy, _⟩
  · rw [hpos] at hpi; have := congrArg Prod.snd hpi; simp at this
  · rw [hpos] at he; exact hne he
  · rw [hpos] at hy; simp at hy

/-! ### TileLayout mutation lemmas -/

/-- Lifting from `c` with `hc : c.carry = none` and `ht : c.tileAt c.robot = some i₀` changes only the carried tile: `c.apply .lift = { c with carry := some i₀ }`. Positions, robot and all other fields are unchanged. -/
theorem apply_lift_eq {n : ℕ} {c : Config n} {i₀ : Fin n}
    (hc : c.carry = none) (ht : c.tileAt c.robot = some i₀) :
    c.apply .lift = { c with carry := some i₀ } := by
  simp [Config.apply, hc, ht]

/-- Placing from `c` with `hc : c.carry = some i₀` and `ht : c.tileAt c.robot = none` empties the carry and puts `i₀` at the robot's node: `c.apply .place = { c with carry := none, pos := Function.update c.pos i₀ c.robot }`. Other positions are unchanged. -/
theorem apply_place_eq {n : ℕ} {c : Config n} {i₀ : Fin n}
    (hc : c.carry = some i₀) (ht : c.tileAt c.robot = none) :
    c.apply .place = { c with carry := none, pos := Function.update c.pos i₀ c.robot } := by
  simp [Config.apply, hc, ht]

/-- Under `hc : c.carry = none` and `ht : c.tileAt c.robot = some i₀`, after a lift tile `i` is posed in `c.apply .lift` exactly when it was posed in `c` and is not the lifted tile `i₀`. -/
theorem posed_lift_iff {n : ℕ} {c : Config n} {i₀ : Fin n}
    (hc : c.carry = none) (ht : c.tileAt c.robot = some i₀) (i : Fin n) :
    (c.apply .lift).posed i ↔ c.posed i ∧ i ≠ i₀ := by
  rw [apply_lift_eq hc ht]
  simp [Config.posed, hc, eq_comm]

/-- If `hc : c.carry = none`, `ht : c.tileAt c.robot = some i₀` and `hinj : TilesInj c`, then distinct posed tiles remain at distinct nodes after lifting `i₀`: `TilesInj (c.apply .lift)`. The lifted tile is no longer posed, and all other positions are unchanged. -/
theorem tilesInj_lift {n : ℕ} {c : Config n} {i₀ : Fin n}
    (hc : c.carry = none) (ht : c.tileAt c.robot = some i₀) (hinj : TilesInj c) :
    TilesInj (c.apply .lift) := by
  intro i₁ i₂ hp₁ hp₂ hpos
  rw [posed_lift_iff hc ht] at hp₁ hp₂
  rw [apply_lift_eq hc ht] at hpos
  exact hinj i₁ i₂ hp₁.1 hp₂.1 hpos

/-- If `hc : c.carry = some i₀`, `ht : c.tileAt c.robot = none` and `hinj : TilesInj c`, then distinct posed tiles remain at distinct nodes after placing `i₀` at `c.robot`: `TilesInj (c.apply .place)`. The target node was empty, so the placed tile collides with no other posed tile. -/
theorem tilesInj_place {n : ℕ} {c : Config n} {i₀ : Fin n}
    (hc : c.carry = some i₀) (ht : c.tileAt c.robot = none) (hinj : TilesInj c) :
    TilesInj (c.apply .place) := by
  have hnone := (tileAt_eq_none_iff hinj c.robot).1 ht
  intro i₁ i₂ _ _ hpos
  rw [apply_place_eq hc ht] at hpos
  dsimp at hpos
  by_cases h1 : i₁ = i₀ <;> by_cases h2 : i₂ = i₀
  · rw [h1, h2]
  · rw [h1, Function.update_self, Function.update_of_ne h2] at hpos
    exact absurd hpos.symm (hnone i₂ (by simp [Config.posed, hc, Ne.symm h2]))
  · rw [h2, Function.update_self, Function.update_of_ne h1] at hpos
    exact absurd hpos (hnone i₁ (by simp [Config.posed, hc, Ne.symm h1]))
  · rw [Function.update_of_ne h1, Function.update_of_ne h2] at hpos
    exact hinj i₁ i₂ (by simp [Config.posed, hc, Ne.symm h1])
      (by simp [Config.posed, hc, Ne.symm h2]) hpos

/-- Lifting the right-end tile: if `hL : 1 ≤ L`, `hlay : TileLayout w t c L none (fun _ => False)`, `hc : c.carry = none`, the robot is at `(((L - 1 : ℕ) : ℤ), 0)` and `ht : c.tileAt c.robot = some i₀`, then `c.apply .lift` is a `TileLayout` with shortened length `L - 1`, no hole and no `extra` nodes. The removed tile was the unique tile at the former right end. -/
theorem tileLayout_lift_rightEnd {w : World} {t : ℕ} {c : Config w.n} {L : ℕ} {i₀ : Fin w.n}
    (hL : 1 ≤ L) (hlay : TileLayout w t c L none (fun _ => False))
    (hc : c.carry = none) (hrob : c.robot = (((L - 1 : ℕ) : ℤ), 0))
    (ht : c.tileAt c.robot = some i₀) :
    TileLayout w t (c.apply .lift) (L - 1) none (fun _ => False) := by
  have hpos₀ : c.pos i₀ = (((L - 1 : ℕ) : ℤ), 0) := by
    have := ((tileAt_eq_some_iff hlay.1 _ i₀).1 ht).2
    rwa [hrob] at this
  refine ⟨tilesInj_lift hc ht hlay.1, fun i hp => ?_, fun x hx _ => ?_⟩
  · rw [posed_lift_iff hc ht] at hp
    rw [apply_lift_eq hc ht]; dsimp
    rcases hlay.2.1 i hp.1 with ⟨x, hx, _, hpi⟩ | ⟨hf, _⟩ | h2
    · have hne : x ≠ L - 1 := by
        intro heq; subst heq
        exact hp.2 (hlay.1 i i₀ hp.1 ((tileAt_eq_some_iff hlay.1 _ i₀).1 ht).1 (hpi.trans hpos₀.symm))
      exact Or.inl ⟨x, by omega, by simp, hpi⟩
    · exact False.elim hf
    · exact Or.inr (Or.inr h2)
  · obtain ⟨i, hpi, hposi⟩ := hlay.2.2 x (by omega) (by simp)
    have hne : i ≠ i₀ := by
      intro heq; subst heq
      rw [hpos₀] at hposi
      have := congrArg Prod.fst hposi; simp at this; omega
    exact ⟨i, (posed_lift_iff hc ht i).2 ⟨hpi, hne⟩, by rw [apply_lift_eq hc ht]; exact hposi⟩

/-- Lifting a tile from `L₀` creates a hole: if `hlay : TileLayout w t c L none extra`, `hc : c.carry = none`, the robot is at `((x : ℤ), 0)` and `ht : c.tileAt c.robot = some i₀`, then `c.apply .lift` is a `TileLayout` with the same `L` and `extra` but with hole `some x`. The lifted tile is the unique tile formerly at `((x : ℤ), 0)`. -/
theorem tileLayout_lift_hole {w : World} {t : ℕ} {c : Config w.n} {L x : ℕ} {i₀ : Fin w.n}
    {extra : Node → Prop}
    (hlay : TileLayout w t c L none extra) (hc : c.carry = none)
    (hrob : c.robot = ((x : ℤ), 0)) (ht : c.tileAt c.robot = some i₀) :
    TileLayout w t (c.apply .lift) L (some x) extra := by
  have hpos₀ : c.pos i₀ = ((x : ℤ), 0) := by
    have := ((tileAt_eq_some_iff hlay.1 _ i₀).1 ht).2
    rwa [hrob] at this
  refine ⟨tilesInj_lift hc ht hlay.1, fun i hp => ?_, fun y hy hne => ?_⟩
  · rw [posed_lift_iff hc ht] at hp
    rw [apply_lift_eq hc ht]; dsimp
    rcases hlay.2.1 i hp.1 with ⟨y, hy, _, hpi⟩ | h1 | h2
    · have hne : y ≠ x := by
        intro heq; subst heq
        exact hp.2 (hlay.1 i i₀ hp.1 ((tileAt_eq_some_iff hlay.1 _ i₀).1 ht).1 (hpi.trans hpos₀.symm))
      exact Or.inl ⟨y, hy, fun h => hne (Option.some.inj h).symm, hpi⟩
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr h2)
  · obtain ⟨i, hpi, hposi⟩ := hlay.2.2 y hy (by simp)
    have hne' : i ≠ i₀ := by
      intro heq; subst heq
      rw [hpos₀] at hposi
      have := congrArg Prod.fst hposi; simp at this
      exact hne (congrArg some (by omega))
    exact ⟨i, (posed_lift_iff hc ht i).2 ⟨hpi, hne'⟩, by rw [apply_lift_eq hc ht]; exact hposi⟩

/-- Lifting from `L₁`: if `hlay : TileLayout w t c L hole extra`, `hc : c.carry = none`, the robot's second coordinate is `1` (`hrob2 : c.robot.2 = 1`) and `ht : c.tileAt c.robot = some i₀`, and `hsub` says every `extra` node other than `c.robot` remains in `extra'`, then `c.apply .lift` is a `TileLayout` with the same `L` and `hole` and with `extra'` in place of `extra`. The lifted tile was the unique tile at `c.robot`. -/
theorem tileLayout_lift_L1 {w : World} {t : ℕ} {c : Config w.n} {L : ℕ} {hole : Option ℕ}
    {extra extra' : Node → Prop} {i₀ : Fin w.n}
    (hlay : TileLayout w t c L hole extra) (hc : c.carry = none)
    (hrob2 : c.robot.2 = 1) (ht : c.tileAt c.robot = some i₀)
    (hsub : ∀ p, extra p → p ≠ c.robot → extra' p) :
    TileLayout w t (c.apply .lift) L hole extra' := by
  have hpos₀ : c.pos i₀ = c.robot := ((tileAt_eq_some_iff hlay.1 _ i₀).1 ht).2
  refine ⟨tilesInj_lift hc ht hlay.1, fun i hp => ?_, fun y hy hne => ?_⟩
  · rw [posed_lift_iff hc ht] at hp
    rw [apply_lift_eq hc ht]; dsimp
    rcases hlay.2.1 i hp.1 with h0 | ⟨he, hy1⟩ | h2
    · exact Or.inl h0
    · have hne : c.pos i ≠ c.robot := by
        intro heq
        exact hp.2 (hlay.1 i i₀ hp.1 ((tileAt_eq_some_iff hlay.1 _ i₀).1 ht).1 (heq.trans hpos₀.symm))
      exact Or.inr (Or.inl ⟨hsub _ he hne, hy1⟩)
    · exact Or.inr (Or.inr h2)
  · obtain ⟨i, hpi, hposi⟩ := hlay.2.2 y hy hne
    have hne' : i ≠ i₀ := by
      intro heq; subst heq
      rw [hpos₀] at hposi
      have := congrArg Prod.snd hposi; simp at this; omega
    exact ⟨i, (posed_lift_iff hc ht i).2 ⟨hpi, hne'⟩, by rw [apply_lift_eq hc ht]; exact hposi⟩

/-- Placing onto `L₁`: if `hlay : TileLayout w t c L hole extra`, `hc : c.carry = some i₀`, the robot's second coordinate is `1` (`hrob2 : c.robot.2 = 1`) and `ht : c.tileAt c.robot = none`, then `c.apply .place` is a `TileLayout` with the same `L` and `hole`, whose `extra` predicate is `fun p => extra p ∨ p = c.robot`. The placed tile `i₀` now occupies `c.robot` on `L₁`, and all other tiles keep their classification. -/
theorem tileLayout_place_L1 {w : World} {t : ℕ} {c : Config w.n} {L : ℕ} {hole : Option ℕ}
    {extra : Node → Prop} {i₀ : Fin w.n}
    (hlay : TileLayout w t c L hole extra) (hc : c.carry = some i₀)
    (hrob2 : c.robot.2 = 1) (ht : c.tileAt c.robot = none) :
    TileLayout w t (c.apply .place) L hole (fun p => extra p ∨ p = c.robot) := by
  refine ⟨tilesInj_place hc ht hlay.1, fun i _ => ?_, fun y hy hne => ?_⟩
  · rw [apply_place_eq hc ht]; dsimp
    by_cases hi : i = i₀
    · subst hi; rw [Function.update_self]
      exact Or.inr (Or.inl ⟨Or.inr rfl, hrob2⟩)
    · rw [Function.update_of_ne hi]
      have hpi : c.posed i := by simp [Config.posed, hc, Ne.symm hi]
      rcases hlay.2.1 i hpi with h0 | ⟨he, hy1⟩ | h2
      · exact Or.inl h0
      · exact Or.inr (Or.inl ⟨Or.inl he, hy1⟩)
      · exact Or.inr (Or.inr h2)
  · obtain ⟨i, hpi, hposi⟩ := hlay.2.2 y hy hne
    have hne' : i ≠ i₀ := by intro heq; subst heq; exact hpi hc
    refine ⟨i, by rw [apply_place_eq hc ht]; simp [Config.posed], ?_⟩
    rw [apply_place_eq hc ht]; dsimp; rw [Function.update_of_ne hne']; exact hposi

theorem tileLayout_place_hole {w : World} {t : ℕ} {c : Config w.n} {L x : ℕ}
    {extra : Node → Prop} {i₀ : Fin w.n}
    (hx : x < L) (hlay : TileLayout w t c L (some x) extra) (hc : c.carry = some i₀)
    (hrob : c.robot = ((x : ℤ), 0)) (ht : c.tileAt c.robot = none) :
    TileLayout w t (c.apply .place) L none extra := by
  refine ⟨tilesInj_place hc ht hlay.1, fun i _ => ?_, fun y hy _ => ?_⟩
  · rw [apply_place_eq hc ht]; dsimp
    by_cases hi : i = i₀
    · subst hi; rw [Function.update_self, hrob]
      exact Or.inl ⟨x, hx, by simp, rfl⟩
    · rw [Function.update_of_ne hi]
      have hpi : c.posed i := by simp [Config.posed, hc, Ne.symm hi]
      rcases hlay.2.1 i hpi with ⟨y, hy, _, hpos⟩ | h1 | h2
      · exact Or.inl ⟨y, hy, by simp, hpos⟩
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr h2)
  · by_cases hyx : y = x
    · subst hyx
      refine ⟨i₀, by rw [apply_place_eq hc ht]; simp [Config.posed], ?_⟩
      rw [apply_place_eq hc ht]; dsimp; rw [Function.update_self, hrob]
    · obtain ⟨i, hpi, hposi⟩ := hlay.2.2 y hy (fun h => hyx (Option.some.inj h).symm)
      have hne' : i ≠ i₀ := by intro heq; subst heq; exact hpi hc
      refine ⟨i, by rw [apply_place_eq hc ht]; simp [Config.posed], ?_⟩
      rw [apply_place_eq hc ht]; dsimp; rw [Function.update_of_ne hne']; exact hposi

theorem tileLayout_place_L2 {w : World} {t : ℕ} {c : Config w.n} {L : ℕ} {i₀ : Fin w.n}
    (hlay : TileLayout w t c L none (fun _ => False)) (hc : c.carry = some i₀)
    (hf : w.faultyAt t i₀ = true) (hrob2 : c.robot.2 = 2) (ht : c.tileAt c.robot = none) :
    TileLayout w t (c.apply .place) L none (fun _ => False) := by
  refine ⟨tilesInj_place hc ht hlay.1, fun i _ => ?_, fun y hy _ => ?_⟩
  · rw [apply_place_eq hc ht]; dsimp
    by_cases hi : i = i₀
    · subst hi; rw [Function.update_self]
      exact Or.inr (Or.inr ⟨hrob2, hf⟩)
    · rw [Function.update_of_ne hi]
      exact hlay.2.1 i (by simp [Config.posed, hc, Ne.symm hi])
  · obtain ⟨i, hpi, hposi⟩ := hlay.2.2 y hy (by simp)
    have hne' : i ≠ i₀ := by intro heq; subst heq; exact hpi hc
    refine ⟨i, by rw [apply_place_eq hc ht]; simp [Config.posed], ?_⟩
    rw [apply_place_eq hc ht]; dsimp; rw [Function.update_of_ne hne']; exact hposi

/-- State-indexed invariant for `dlrAlgo`. -/
def InvAt (w : World) (t : ℕ) (c : Config w.n) (L : ℕ) : Q → Prop
  | .scanRight | .scanLeft =>
      1 ≤ L ∧ TileLayout w t c L none (fun _ => False) ∧ c.carry = none ∧
      ∃ x : ℕ, x < L ∧ c.robot = ((x : ℤ), 0)
  | .fetchRight =>
      2 ≤ L ∧ TileLayout w t c L none (fun _ => False) ∧ c.carry = none ∧
      (∃ x : ℕ, x < L ∧ c.robot = ((x : ℤ), 0)) ∧
      (∃ xf : ℕ, xf + 1 < L ∧ ∃ i, c.posed i ∧ c.pos i = ((xf : ℤ), 0) ∧ w.faultyAt t i = true)
  | .carryLeft =>
      1 ≤ L ∧ TileLayout w t c L none (fun _ => False) ∧ (∃ R, c.carry = some R) ∧
      (∃ x : ℕ, x ≤ L ∧ c.robot = ((x : ℤ), 0)) ∧
      (∃ xf : ℕ, xf < L ∧ (xf : ℤ) ≤ c.robot.1 ∧
        ∃ i, c.posed i ∧ c.pos i = ((xf : ℤ), 0) ∧ w.faultyAt t i = true)
  | .swap1 =>
      1 ≤ L ∧ TileLayout w t c L none (fun _ => False) ∧ (∃ R, c.carry = some R) ∧
      ∃ x : ℕ, x < L ∧ c.robot = ((x : ℤ), 0) ∧
      ∃ F, c.posed F ∧ c.pos F = ((x : ℤ), 0) ∧ w.faultyAt t F = true
  | .swap2 =>
      1 ≤ L ∧ TileLayout w t c L none (fun _ => False) ∧ (∃ R, c.carry = some R) ∧
      ∃ x : ℕ, x < L ∧ c.robot = ((x : ℤ), 1) ∧
      ∃ F, c.posed F ∧ c.pos F = ((x : ℤ), 0) ∧ w.faultyAt t F = true
  | .swap3 =>
      1 ≤ L ∧ c.carry = none ∧
      ∃ x : ℕ, x < L ∧ c.robot = ((x : ℤ), 1) ∧
      TileLayout w t c L none (fun p => p = ((x : ℤ), 1)) ∧
      (∃ R, c.posed R ∧ c.pos R = ((x : ℤ), 1)) ∧
      (∃ F, c.posed F ∧ c.pos F = ((x : ℤ), 0) ∧ w.faultyAt t F = true)
  | .swap4 =>
      1 ≤ L ∧ c.carry = none ∧
      ∃ x : ℕ, x < L ∧ c.robot = ((x : ℤ), 0) ∧
      TileLayout w t c L none (fun p => p = ((x : ℤ), 1)) ∧
      (∃ R, c.posed R ∧ c.pos R = ((x : ℤ), 1)) ∧
      (∃ F, c.posed F ∧ c.pos F = ((x : ℤ), 0) ∧ w.faultyAt t F = true)
  | .swap5 =>
      1 ≤ L ∧
      ∃ x : ℕ, x < L ∧ c.robot = ((x : ℤ), 0) ∧
      TileLayout w t c L (some x) (fun p => p = ((x : ℤ), 1)) ∧
      (∃ R, c.posed R ∧ c.pos R = ((x : ℤ), 1)) ∧
      (∃ F, c.carry = some F ∧ w.faultyAt t F = true)
  | .swap6 =>
      1 ≤ L ∧
      ∃ x : ℕ, x < L ∧ c.robot = ((x : ℤ) - 1, 1) ∧
      TileLayout w t c L (some x) (fun p => p = ((x : ℤ), 1)) ∧
      (∃ R, c.posed R ∧ c.pos R = ((x : ℤ), 1)) ∧
      (∃ F, c.carry = some F ∧ w.faultyAt t F = true)
  | .swap7 =>
      1 ≤ L ∧ c.carry = none ∧
      ∃ x : ℕ, x < L ∧ c.robot = ((x : ℤ) - 1, 1) ∧
      TileLayout w t c L (some x) (fun p => p = ((x : ℤ), 1) ∨ p = ((x : ℤ) - 1, 1)) ∧
      (∃ R, c.posed R ∧ c.pos R = ((x : ℤ), 1)) ∧
      (∃ F, c.posed F ∧ c.pos F = ((x : ℤ) - 1, 1) ∧ w.faultyAt t F = true)
  | .swap8 =>
      1 ≤ L ∧ c.carry = none ∧
      ∃ x : ℕ, x < L ∧ c.robot = ((x : ℤ), 1) ∧
      TileLayout w t c L (some x) (fun p => p = ((x : ℤ), 1) ∨ p = ((x : ℤ) - 1, 1)) ∧
      (∃ R, c.posed R ∧ c.pos R = ((x : ℤ), 1)) ∧
      (∃ F, c.posed F ∧ c.pos F = ((x : ℤ) - 1, 1) ∧ w.faultyAt t F = true)
  | .swap9 =>
      1 ≤ L ∧
      ∃ x : ℕ, x < L ∧ c.robot = ((x : ℤ), 1) ∧
      TileLayout w t c L (some x) (fun p => p = ((x : ℤ) - 1, 1)) ∧
      (∃ R, c.carry = some R) ∧
      (∃ F, c.posed F ∧ c.pos F = ((x : ℤ) - 1, 1) ∧ w.faultyAt t F = true)
  | .swap10 =>
      1 ≤ L ∧
      ∃ x : ℕ, x < L ∧ c.robot = ((x : ℤ), 0) ∧
      TileLayout w t c L (some x) (fun p => p = ((x : ℤ) - 1, 1)) ∧
      (∃ R, c.carry = some R) ∧
      (∃ F, c.posed F ∧ c.pos F = ((x : ℤ) - 1, 1) ∧ w.faultyAt t F = true)
  | .swap11 =>
      1 ≤ L ∧ c.carry = none ∧
      ∃ x : ℕ, x < L ∧ c.robot = ((x : ℤ), 0) ∧
      TileLayout w t c L none (fun p => p = ((x : ℤ) - 1, 1)) ∧
      (∃ F, c.posed F ∧ c.pos F = ((x : ℤ) - 1, 1) ∧ w.faultyAt t F = true)
  | .swap12 =>
      1 ≤ L ∧ c.carry = none ∧
      ∃ x : ℕ, x < L ∧ c.robot = ((x : ℤ) - 1, 1) ∧
      TileLayout w t c L none (fun p => p = ((x : ℤ) - 1, 1)) ∧
      (∃ F, c.posed F ∧ c.pos F = ((x : ℤ) - 1, 1) ∧ w.faultyAt t F = true)
  | .disposeUp1 =>
      TileLayout w t c L none (fun _ => False) ∧
      (∃ F, c.carry = some F ∧ w.faultyAt t F = true) ∧
      ∃ x : ℤ, 0 ≤ x ∧ c.robot = (x, 0)
  | .disposeUp2 =>
      TileLayout w t c L none (fun _ => False) ∧
      (∃ F, c.carry = some F ∧ w.faultyAt t F = true) ∧
      ∃ x : ℤ, -1 ≤ x ∧ c.robot = (x, 1)
  | .disposePlace =>
      TileLayout w t c L none (fun _ => False) ∧
      (∃ F, c.carry = some F ∧ w.faultyAt t F = true) ∧
      ∃ x : ℤ, -1 ≤ x ∧ c.robot = (x, 2)
  | .returnDown1 =>
      TileLayout w t c L none (fun _ => False) ∧ c.carry = none ∧
      ∃ x : ℤ, -1 ≤ x ∧ c.robot = (x, 2)
  | .returnDown2 =>
      TileLayout w t c L none (fun _ => False) ∧ c.carry = none ∧
      ∃ x : ℤ, 0 ≤ x ∧ c.robot = (x, 1)
  | .returnLeft =>
      TileLayout w t c L none (fun _ => False) ∧ c.carry = none ∧
      ∃ x : ℤ, (1 ≤ L → 0 ≤ x) ∧ c.robot = (x, 0)

def Inv (w : World) (t : ℕ) (st : Fin dlrAlgo.k × Config w.n) : Prop :=
  ∃ L : ℕ, InvAt w t st.2 L (Q.ofFin st.1)

theorem InvAt.mono_time {w : World} {t₁ t₂ : ℕ} (ht : t₁ ≤ t₂) {c : Config w.n} {L : ℕ} {q : Q}
    (h : InvAt w t₁ c L q) : InvAt w t₂ c L q := by
  cases q with
  | scanRight | scanLeft => exact ⟨h.1, h.2.1.mono_time ht, h.2.2⟩
  | fetchRight =>
    rcases h with ⟨hL, hlay, hcar, hrob, xf, hxf, i, hp, hpos, hf⟩
    exact ⟨hL, hlay.mono_time ht, hcar, hrob, xf, hxf, i, hp, hpos, faultyAt_mono w ht i hf⟩
  | carryLeft =>
    rcases h with ⟨hL, hlay, hcar, hrob, xf, hxf, hle, i, hp, hpos, hf⟩
    exact ⟨hL, hlay.mono_time ht, hcar, hrob, xf, hxf, hle, i, hp, hpos, faultyAt_mono w ht i hf⟩
  | swap1 | swap2 =>
    rcases h with ⟨hL, hlay, hcar, x, hx, hrob, F, hp, hpos, hf⟩
    exact ⟨hL, hlay.mono_time ht, hcar, x, hx, hrob, F, hp, hpos, faultyAt_mono w ht F hf⟩
  | swap3 | swap4 | swap7 | swap8 =>
    rcases h with ⟨hL, hcar, x, hx, hrob, hlay, hR, F, hp, hpos, hf⟩
    exact ⟨hL, hcar, x, hx, hrob, hlay.mono_time ht, hR, F, hp, hpos, faultyAt_mono w ht F hf⟩
  | swap5 | swap6 =>
    rcases h with ⟨hL, x, hx, hrob, hlay, hR, F, hcF, hf⟩
    exact ⟨hL, x, hx, hrob, hlay.mono_time ht, hR, F, hcF, faultyAt_mono w ht F hf⟩
  | swap9 | swap10 =>
    rcases h with ⟨hL, x, hx, hrob, hlay, hR, F, hp, hpos, hf⟩
    exact ⟨hL, x, hx, hrob, hlay.mono_time ht, hR, F, hp, hpos, faultyAt_mono w ht F hf⟩
  | swap11 | swap12 =>
    rcases h with ⟨hL, hcar, x, hx, hrob, hlay, F, hp, hpos, hf⟩
    exact ⟨hL, hcar, x, hx, hrob, hlay.mono_time ht, F, hp, hpos, faultyAt_mono w ht F hf⟩
  | disposeUp1 | disposeUp2 | disposePlace =>
    rcases h with ⟨hlay, ⟨F, hcF, hf⟩, hrob⟩
    exact ⟨hlay.mono_time ht, ⟨F, hcF, faultyAt_mono w ht F hf⟩, hrob⟩
  | returnDown1 | returnDown2 | returnLeft =>
    exact ⟨h.1.mono_time ht, h.2⟩

theorem inv_init (w : World) (hadm : w.start.val = 0) : Inv w 0 (dlrAlgo.q0, init w) := by
  have hn : 0 < w.n := Nat.lt_of_le_of_lt (Nat.zero_le _) w.start.isLt
  refine ⟨w.n, ?_⟩
  simp only [dlrAlgo, Q.ofFin_toFin, InvAt]
  refine ⟨hn, ⟨?_, ?_, ?_⟩, rfl, 0, hn, ?_⟩
  · intro i₁ i₂ _ _ hpos
    have := congrArg Prod.fst hpos
    simp [init] at this
    exact Fin.ext this
  · intro i _
    exact Or.inl ⟨i.val, i.isLt, by simp, rfl⟩
  · intro x hx _
    exact ⟨⟨x, hx⟩, by simp [Config.posed, init], rfl⟩
  · simp [init, hadm]

/-! ## Section 4: Preservation of `Inv` -/

theorem inv_step (w : World) (t : ℕ) (st : Fin dlrAlgo.k × Config w.n) (hinv : Inv w t st) :
    Inv w (t + 1) ((dlrAlgo.δ st.1 (view w t st.2)).1, st.2.apply (dlrAlgo.δ st.1 (view w t st.2)).2) := by
  obtain ⟨L, hL⟩ := hinv
  have hle : t ≤ t + 1 := Nat.le_succ t
  simp only [dlrAlgo]
  generalize hq : Q.ofFin st.1 = q
  rw [hq] at hL
  cases q with
  | scanRight =>
    rcases hL with ⟨hL1, hlay, hcar, x, hx, hrob⟩
    obtain ⟨ix, htx, hpx, hposx⟩ := hlay.tileAt_L0_some hx (by simp)
    have hhere : (view w t st.2).here = some (w.faultyAt t ix) := by
      simp [view, hrob, htx]
    dsimp [trans]
    by_cases hfx : w.faultyAt t ix = true
    · have hh : ((view w t st.2).here == some true) = true := by simp [hhere, hfx]
      rw [ite_eq_left hh]
      by_cases hx1 : x + 1 < L
      · obtain ⟨ir, htr, _, _⟩ := hlay.tileAt_L0_some hx1 (by simp)
        have hnbr : (view w t st.2).nbr .right = some (w.faultyAt t ir) := by
          simp only [view, hrob, Dir.vec]
          have : (((x : ℤ), (0 : ℤ)) + (1, 0)) = (((x + 1 : ℕ) : ℤ), 0) := by
            ext <;> simp
          rw [this, htr]; rfl
        rw [ite_eq_right (by simp [hnbr])]
        refine ⟨L, ?_⟩
        simp only [Q.ofFin_toFin, InvAt, Config.apply]
        refine ⟨by omega, (hlay.mono_time hle).with_robot _, hcar,
          ⟨x + 1, hx1, by rw [hrob]; ext <;> simp [Dir.vec]⟩,
          x, hx1, ix, hpx, hposx, faultyAt_mono w hle ix hfx⟩
      · have hxeq : x = L - 1 := by omega
        have hnbr : (view w t st.2).nbr .right = none := by
          simp only [view, hrob, Dir.vec]
          have : (((x : ℤ), (0 : ℤ)) + (1, 0)) = ((x : ℤ) + 1, 0) := by ext <;> simp
          rw [this, hlay.tileAt_L0_none_of_ge (Or.inr (by omega))]; rfl
        rw [ite_eq_left (by simp [hnbr])]
        refine ⟨L - 1, ?_⟩
        simp only [Q.ofFin_toFin, InvAt]
        have hrob' : st.2.robot = (((L - 1 : ℕ) : ℤ), 0) := by rw [hrob, hxeq]
        have htx' : st.2.tileAt st.2.robot = some ix := by rwa [hrob]
        refine ⟨(tileLayout_lift_rightEnd hL1 hlay hcar hrob' htx').mono_time hle,
          ⟨ix, by rw [apply_lift_eq hcar htx'], faultyAt_mono w hle ix hfx⟩,
          (x : ℤ), by omega, by rw [apply_lift_eq hcar htx']; exact hrob⟩
    · have hh : ((view w t st.2).here == some true) = false := by simp [hhere, hfx]
      rw [ite_eq_right (by simp [hh])]
      by_cases hx1 : x + 1 < L
      · obtain ⟨ir, htr, _, _⟩ := hlay.tileAt_L0_some hx1 (by simp)
        have hnbr : (view w t st.2).nbr .right = some (w.faultyAt t ir) := by
          simp only [view, hrob, Dir.vec]
          have : (((x : ℤ), (0 : ℤ)) + (1, 0)) = (((x + 1 : ℕ) : ℤ), 0) := by ext <;> simp
          rw [this, htr]; rfl
        rw [ite_eq_left (by simp [hnbr])]
        refine ⟨L, ?_⟩
        simp only [Q.ofFin_toFin, InvAt, Config.apply]
        exact ⟨hL1, (hlay.mono_time hle).with_robot _, hcar, x + 1, hx1,
          by rw [hrob]; ext <;> simp [Dir.vec]⟩
      · have hnbr : (view w t st.2).nbr .right = none := by
          simp only [view, hrob, Dir.vec]
          have : (((x : ℤ), (0 : ℤ)) + (1, 0)) = ((x : ℤ) + 1, 0) := by ext <;> simp
          rw [this, hlay.tileAt_L0_none_of_ge (Or.inr (by omega))]; rfl
        rw [ite_eq_right (by simp [hnbr])]
        refine ⟨L, ?_⟩
        simp only [Q.ofFin_toFin, InvAt, Config.apply]
        exact ⟨hL1, hlay.mono_time hle, hcar, x, hx, hrob⟩
  | scanLeft =>
    rcases hL with ⟨hL1, hlay, hcar, x, hx, hrob⟩
    obtain ⟨ix, htx, hpx, hposx⟩ := hlay.tileAt_L0_some hx (by simp)
    have hhere : (view w t st.2).here = some (w.faultyAt t ix) := by
      simp [view, hrob, htx]
    dsimp [trans]
    by_cases hfx : w.faultyAt t ix = true
    · have hh : ((view w t st.2).here == some true) = true := by simp [hhere, hfx]
      rw [ite_eq_left hh]
      by_cases hx1 : x + 1 < L
      · obtain ⟨ir, htr, _, _⟩ := hlay.tileAt_L0_some hx1 (by simp)
        have hnbr : (view w t st.2).nbr .right = some (w.faultyAt t ir) := by
          simp only [view, hrob, Dir.vec]
          have : (((x : ℤ), (0 : ℤ)) + (1, 0)) = (((x + 1 : ℕ) : ℤ), 0) := by ext <;> simp
          rw [this, htr]; rfl
        rw [ite_eq_right (by simp [hnbr])]
        refine ⟨L, ?_⟩
        simp only [Q.ofFin_toFin, InvAt, Config.apply]
        refine ⟨by omega, (hlay.mono_time hle).with_robot _, hcar,
          ⟨x + 1, hx1, by rw [hrob]; ext <;> simp [Dir.vec]⟩,
          x, hx1, ix, hpx, hposx, faultyAt_mono w hle ix hfx⟩
      · have hxeq : x = L - 1 := by omega
        have hnbr : (view w t st.2).nbr .right = none := by
          simp only [view, hrob, Dir.vec]
          have : (((x : ℤ), (0 : ℤ)) + (1, 0)) = ((x : ℤ) + 1, 0) := by ext <;> simp
          rw [this, hlay.tileAt_L0_none_of_ge (Or.inr (by omega))]; rfl
        rw [ite_eq_left (by simp [hnbr])]
        refine ⟨L - 1, ?_⟩
        simp only [Q.ofFin_toFin, InvAt]
        have hrob' : st.2.robot = (((L - 1 : ℕ) : ℤ), 0) := by rw [hrob, hxeq]
        have htx' : st.2.tileAt st.2.robot = some ix := by rwa [hrob]
        refine ⟨(tileLayout_lift_rightEnd hL1 hlay hcar hrob' htx').mono_time hle,
          ⟨ix, by rw [apply_lift_eq hcar htx'], faultyAt_mono w hle ix hfx⟩,
          (x : ℤ), by omega, by rw [apply_lift_eq hcar htx']; exact hrob⟩
    · have hh : ((view w t st.2).here == some true) = false := by simp [hhere, hfx]
      rw [ite_eq_right (by simp [hh])]
      by_cases hx0 : 0 < x
      · obtain ⟨il, htl, _, _⟩ := hlay.tileAt_L0_some (x := x - 1) (by omega) (by simp)
        have hnbr : (view w t st.2).nbr .left = some (w.faultyAt t il) := by
          simp only [view, hrob, Dir.vec]
          have : (((x : ℤ), (0 : ℤ)) + (-1, 0)) = (((x - 1 : ℕ) : ℤ), 0) := by
            ext <;> simp; omega
          rw [this, htl]; rfl
        rw [ite_eq_left (by simp [hnbr])]
        refine ⟨L, ?_⟩
        simp only [Q.ofFin_toFin, InvAt, Config.apply]
        exact ⟨hL1, (hlay.mono_time hle).with_robot _, hcar, x - 1, by omega,
          by rw [hrob]; ext <;> simp [Dir.vec]; omega⟩
      · have hnbr : (view w t st.2).nbr .left = none := by
          simp only [view, hrob, Dir.vec]
          have : (((x : ℤ), (0 : ℤ)) + (-1, 0)) = ((x : ℤ) - 1, 0) := by ext <;> simp; omega
          rw [this, hlay.tileAt_L0_none_of_ge (Or.inl (by omega))]; rfl
        rw [ite_eq_right (by simp [hnbr])]
        refine ⟨L, ?_⟩
        simp only [Q.ofFin_toFin, InvAt, Config.apply]
        exact ⟨hL1, hlay.mono_time hle, hcar, x, hx, hrob⟩
  | fetchRight =>
    rcases hL with ⟨hL2, hlay, hcar, ⟨x, hx, hrob⟩, xf, hxf, iflt, hpflt, hposflt, hfflt⟩
    dsimp [trans]
    by_cases hx1 : x + 1 < L
    · obtain ⟨ir, htr, _, _⟩ := hlay.tileAt_L0_some hx1 (by simp)
      have hnbr : (view w t st.2).nbr .right = some (w.faultyAt t ir) := by
        simp only [view, hrob, Dir.vec]
        have : (((x : ℤ), (0 : ℤ)) + (1, 0)) = (((x + 1 : ℕ) : ℤ), 0) := by ext <;> simp
        rw [this, htr]; rfl
      rw [ite_eq_left (by simp [hnbr])]
      refine ⟨L, ?_⟩
      simp only [Q.ofFin_toFin, InvAt, Config.apply]
      exact ⟨hL2, (hlay.mono_time hle).with_robot _, hcar,
        ⟨x + 1, hx1, by rw [hrob]; ext <;> simp [Dir.vec]⟩,
        xf, hxf, iflt, hpflt, hposflt, faultyAt_mono w hle iflt hfflt⟩
    · have hxeq : x = L - 1 := by omega
      have hnbr : (view w t st.2).nbr .right = none := by
        simp only [view, hrob, Dir.vec]
        have : (((x : ℤ), (0 : ℤ)) + (1, 0)) = ((x : ℤ) + 1, 0) := by ext <;> simp
        rw [this, hlay.tileAt_L0_none_of_ge (Or.inr (by omega))]; rfl
      rw [ite_eq_right (by simp [hnbr])]
      obtain ⟨ix, htx, _, _⟩ := hlay.tileAt_L0_some hx (by simp)
      have htx' : st.2.tileAt st.2.robot = some ix := by rwa [hrob]
      have hrob' : st.2.robot = (((L - 1 : ℕ) : ℤ), 0) := by rw [hrob, hxeq]
      have hhere : (view w t st.2).here = some (w.faultyAt t ix) := by simp [view, htx']
      by_cases hfx : w.faultyAt t ix = true
      · rw [ite_eq_left (by simp [hhere, hfx])]
        refine ⟨L - 1, ?_⟩
        simp only [Q.ofFin_toFin, InvAt]
        exact ⟨(tileLayout_lift_rightEnd (by omega) hlay hcar hrob' htx').mono_time hle,
          ⟨ix, by rw [apply_lift_eq hcar htx'], faultyAt_mono w hle ix hfx⟩,
          (x : ℤ), by omega, by rw [apply_lift_eq hcar htx']; exact hrob⟩
      · rw [ite_eq_right (by simp [hhere, hfx])]
        refine ⟨L - 1, ?_⟩
        simp only [Q.ofFin_toFin, InvAt]
        have hne : iflt ≠ ix := by
          intro heq; subst heq
          have := ((tileAt_eq_some_iff hlay.1 _ iflt).1 htx').2
          rw [hposflt, hrob'] at this
          have := congrArg Prod.fst this; simp at this; omega
        refine ⟨by omega, (tileLayout_lift_rightEnd (by omega) hlay hcar hrob' htx').mono_time hle,
          ⟨ix, by rw [apply_lift_eq hcar htx']⟩,
          ⟨L - 1, le_rfl, by rw [apply_lift_eq hcar htx']; exact hrob'⟩,
          xf, by omega, ?_, iflt, (posed_lift_iff hcar htx' iflt).2 ⟨hpflt, hne⟩,
          by rw [apply_lift_eq hcar htx']; exact hposflt, faultyAt_mono w hle iflt hfflt⟩
        rw [apply_lift_eq hcar htx']; dsimp; rw [hrob']; simp; omega
  | carryLeft =>
    rcases hL with ⟨hL1, hlay, ⟨R, hcar⟩, ⟨x, hx, hrob⟩, xf, hxf, hle_xf, iflt, hpflt, hposflt, hfflt⟩
    dsimp [trans]
    have hcv : (view w t st.2).carrying = some (w.faultyAt t R) := by simp [view, hcar]
    by_cases hfR : w.faultyAt t R = true
    · rw [ite_eq_left (by simp [hcv, hfR])]
      refine ⟨L, ?_⟩
      simp only [Q.ofFin_toFin, InvAt, Config.apply]
      exact ⟨hlay.mono_time hle, ⟨R, hcar, faultyAt_mono w hle R hfR⟩, (x : ℤ), by omega, hrob⟩
    · rw [ite_eq_right (by simp [hcv, hfR])]
      by_cases hhere_f : ((view w t st.2).here == some true) = true
      · rw [ite_eq_left hhere_f]
        have hhere_eq : (view w t st.2).here = some true := by simpa using hhere_f
        simp only [view] at hhere_eq
        cases ht : st.2.tileAt st.2.robot with
        | none => rw [ht] at hhere_eq; simp at hhere_eq
        | some F =>
          rw [ht] at hhere_eq
          have hfF : w.faultyAt t F = true := by simpa using hhere_eq
          have ⟨hpF, hposF⟩ := (tileAt_eq_some_iff hlay.1 _ F).1 ht
          have hxL : x < L := by
            by_contra hge
            have := hlay.tileAt_L0_none_of_ge (x := (x : ℤ)) (Or.inr (by omega))
            rw [← hrob] at this; rw [this] at ht; cases ht
          refine ⟨L, ?_⟩
          simp only [Q.ofFin_toFin, InvAt, Config.apply]
          exact ⟨hL1, hlay.mono_time hle, ⟨R, hcar⟩, x, hxL, hrob,
            F, hpF, by rwa [hrob] at hposF, faultyAt_mono w hle F hfF⟩
      · rw [ite_eq_right hhere_f]
        have hxgt : xf < x := by
          rw [hrob] at hle_xf; simp at hle_xf
          by_contra hnot
          have hxeq : x = xf := by omega
          have htf : st.2.tileAt st.2.robot = some iflt :=
            (tileAt_eq_some_iff hlay.1 _ iflt).2 ⟨hpflt, by rw [hposflt, hrob, hxeq]⟩
          have : ((view w t st.2).here == some true) = true := by simp [view, htf, hfflt]
          exact hhere_f this
        obtain ⟨il, htl, _, _⟩ := hlay.tileAt_L0_some (x := x - 1) (by omega) (by simp)
        have hnbr : (view w t st.2).nbr .left = some (w.faultyAt t il) := by
          simp only [view, hrob, Dir.vec]
          have : (((x : ℤ), (0 : ℤ)) + (-1, 0)) = (((x - 1 : ℕ) : ℤ), 0) := by
            ext <;> simp; omega
          rw [this, htl]; rfl
        rw [ite_eq_left (by simp [hnbr])]
        refine ⟨L, ?_⟩
        simp only [Q.ofFin_toFin, InvAt, Config.apply]
        refine ⟨hL1, (hlay.mono_time hle).with_robot _, ⟨R, hcar⟩,
          ⟨x - 1, by omega, by rw [hrob]; ext <;> simp [Dir.vec]; omega⟩,
          xf, hxf, ?_, iflt, hpflt, hposflt, faultyAt_mono w hle iflt hfflt⟩
        rw [hrob]; simp [Dir.vec]; omega
  | swap1 =>
    rcases hL with ⟨hL1, hlay, hR, x, hx, hrob, F, hpF, hposF, hfF⟩
    refine ⟨L, ?_⟩
    simp only [trans, Q.ofFin_toFin, InvAt, Config.apply]
    exact ⟨hL1, (hlay.mono_time hle).with_robot _, hR, x, hx,
      by rw [hrob]; ext <;> simp [Dir.vec], F, hpF, hposF, faultyAt_mono w hle F hfF⟩
  | swap2 =>
    rcases hL with ⟨hL1, hlay, ⟨R, hcar⟩, x, hx, hrob, F, hpF, hposF, hfF⟩
    have hnone : st.2.tileAt st.2.robot = none := by
      rw [hrob]; exact hlay.tileAt_L1_none (by simp)
    have hneFR : F ≠ R := by intro heq; subst heq; exact hpF hcar
    refine ⟨L, ?_⟩
    simp only [trans, Q.ofFin_toFin, InvAt]
    have hlay' := tileLayout_place_L1 hlay hcar (by rw [hrob]) hnone
    have hlay'' : TileLayout w (t + 1) (st.2.apply .place) L none (fun p => p = ((x : ℤ), 1)) := by
      refine ⟨hlay'.1, fun i hp => ?_, hlay'.2.2⟩
      rcases (hlay'.mono_time hle).2.1 i hp with h0 | ⟨he, hy1⟩ | h2
      · exact Or.inl h0
      · rcases he with hf | heq
        · exact False.elim hf
        · exact Or.inr (Or.inl ⟨by rwa [hrob] at heq, hy1⟩)
      · exact Or.inr (Or.inr h2)
    refine ⟨hL1, by rw [apply_place_eq hcar hnone], x, hx, by rw [apply_place_eq hcar hnone]; exact hrob,
      hlay'', ⟨R, by rw [apply_place_eq hcar hnone]; simp [Config.posed],
        by rw [apply_place_eq hcar hnone]; dsimp; rw [Function.update_self, hrob]⟩,
      F, by rw [apply_place_eq hcar hnone]; simp [Config.posed],
      by rw [apply_place_eq hcar hnone]; dsimp; rw [Function.update_of_ne hneFR]; exact hposF,
      faultyAt_mono w hle F hfF⟩
  | swap3 =>
    rcases hL with ⟨hL1, hcar, x, hx, hrob, hlay, hR, F, hpF, hposF, hfF⟩
    refine ⟨L, ?_⟩
    simp only [trans, Q.ofFin_toFin, InvAt, Config.apply]
    exact ⟨hL1, hcar, x, hx, by rw [hrob]; ext <;> simp [Dir.vec],
      (hlay.mono_time hle).with_robot _, hR, F, hpF, hposF, faultyAt_mono w hle F hfF⟩
  | swap4 =>
    rcases hL with ⟨hL1, hcar, x, hx, hrob, hlay, ⟨R, hpR, hposR⟩, F, hpF, hposF, hfF⟩
    have htF : st.2.tileAt st.2.robot = some F :=
      (tileAt_eq_some_iff hlay.1 _ F).2 ⟨hpF, by rw [hposF, hrob]⟩
    have hneRF : R ≠ F := by
      intro heq; subst heq; rw [hposF] at hposR; have := congrArg Prod.snd hposR; simp at this
    refine ⟨L, ?_⟩
    simp only [trans, Q.ofFin_toFin, InvAt]
    refine ⟨hL1, x, hx, by rw [apply_lift_eq hcar htF]; exact hrob,
      (tileLayout_lift_hole hlay hcar hrob htF).mono_time hle,
      ⟨R, (posed_lift_iff hcar htF R).2 ⟨hpR, hneRF⟩, by rw [apply_lift_eq hcar htF]; exact hposR⟩,
      F, by rw [apply_lift_eq hcar htF], faultyAt_mono w hle F hfF⟩
  | swap5 =>
    rcases hL with ⟨hL1, x, hx, hrob, hlay, hR, F, hcF, hfF⟩
    refine ⟨L, ?_⟩
    simp only [trans, Q.ofFin_toFin, InvAt, Config.apply]
    exact ⟨hL1, x, hx, by rw [hrob]; ext <;> simp [Dir.vec]; omega,
      (hlay.mono_time hle).with_robot _, hR, F, hcF, faultyAt_mono w hle F hfF⟩
  | swap6 =>
    rcases hL with ⟨hL1, x, hx, hrob, hlay, ⟨R, hpR, hposR⟩, F, hcF, hfF⟩
    have hnone : st.2.tileAt st.2.robot = none := by
      rw [hrob]; exact hlay.tileAt_L1_none (by intro h; have := congrArg Prod.fst h; simp at this)
    have hneRF : R ≠ F := by intro heq; subst heq; exact hpR hcF
    refine ⟨L, ?_⟩
    simp only [trans, Q.ofFin_toFin, InvAt]
    have hlay' := tileLayout_place_L1 hlay hcF (by rw [hrob]) hnone
    have hlay'' : TileLayout w (t + 1) (st.2.apply .place) L (some x)
        (fun p => p = ((x : ℤ), 1) ∨ p = ((x : ℤ) - 1, 1)) := by
      simpa [hrob] using hlay'.mono_time hle
    refine ⟨hL1, by rw [apply_place_eq hcF hnone], x, hx,
      by rw [apply_place_eq hcF hnone]; exact hrob, hlay'',
      ⟨R, by rw [apply_place_eq hcF hnone]; simp [Config.posed],
        by rw [apply_place_eq hcF hnone]; dsimp; rw [Function.update_of_ne hneRF]; exact hposR⟩,
      F, by rw [apply_place_eq hcF hnone]; simp [Config.posed],
      by rw [apply_place_eq hcF hnone]; dsimp; rw [Function.update_self, hrob],
      faultyAt_mono w hle F hfF⟩
  | swap7 =>
    rcases hL with ⟨hL1, hcar, x, hx, hrob, hlay, hR, F, hpF, hposF, hfF⟩
    refine ⟨L, ?_⟩
    simp only [trans, Q.ofFin_toFin, InvAt, Config.apply]
    exact ⟨hL1, hcar, x, hx, by rw [hrob]; ext <;> simp [Dir.vec],
      (hlay.mono_time hle).with_robot _, hR, F, hpF, hposF, faultyAt_mono w hle F hfF⟩
  | swap8 =>
    rcases hL with ⟨hL1, hcar, x, hx, hrob, hlay, ⟨R, hpR, hposR⟩, F, hpF, hposF, hfF⟩
    have htR : st.2.tileAt st.2.robot = some R :=
      (tileAt_eq_some_iff hlay.1 _ R).2 ⟨hpR, by rw [hposR, hrob]⟩
    have hneFR : F ≠ R := by
      intro heq; subst heq; rw [hposR] at hposF; have := congrArg Prod.fst hposF; simp at this; omega
    refine ⟨L, ?_⟩
    simp only [trans, Q.ofFin_toFin, InvAt]
    have hlay' := tileLayout_lift_L1 hlay hcar (by rw [hrob]) htR
      (extra' := fun p => p = ((x : ℤ) - 1, 1)) (fun p hp hne => by
        rcases hp with h1 | h2
        · exact absurd (h1.trans hrob.symm) hne
        · exact h2)
    refine ⟨hL1, x, hx, by rw [apply_lift_eq hcar htR]; exact hrob, hlay'.mono_time hle,
      ⟨R, by rw [apply_lift_eq hcar htR]⟩,
      F, (posed_lift_iff hcar htR F).2 ⟨hpF, hneFR⟩,
      by rw [apply_lift_eq hcar htR]; exact hposF, faultyAt_mono w hle F hfF⟩
  | swap9 =>
    rcases hL with ⟨hL1, x, hx, hrob, hlay, hR, F, hpF, hposF, hfF⟩
    refine ⟨L, ?_⟩
    simp only [trans, Q.ofFin_toFin, InvAt, Config.apply]
    exact ⟨hL1, x, hx, by rw [hrob]; ext <;> simp [Dir.vec],
      (hlay.mono_time hle).with_robot _, hR, F, hpF, hposF, faultyAt_mono w hle F hfF⟩
  | swap10 =>
    rcases hL with ⟨hL1, x, hx, hrob, hlay, ⟨R, hcR⟩, F, hpF, hposF, hfF⟩
    have hnone : st.2.tileAt st.2.robot = none := by rw [hrob]; exact hlay.tileAt_L0_hole_none
    have hneFR : F ≠ R := by intro heq; subst heq; exact hpF hcR
    refine ⟨L, ?_⟩
    simp only [trans, Q.ofFin_toFin, InvAt]
    refine ⟨hL1, by rw [apply_place_eq hcR hnone], x, hx,
      by rw [apply_place_eq hcR hnone]; exact hrob,
      (tileLayout_place_hole hx hlay hcR hrob hnone).mono_time hle,
      F, by rw [apply_place_eq hcR hnone]; simp [Config.posed],
      by rw [apply_place_eq hcR hnone]; dsimp; rw [Function.update_of_ne hneFR]; exact hposF,
      faultyAt_mono w hle F hfF⟩
  | swap11 =>
    rcases hL with ⟨hL1, hcar, x, hx, hrob, hlay, F, hpF, hposF, hfF⟩
    refine ⟨L, ?_⟩
    simp only [trans, Q.ofFin_toFin, InvAt, Config.apply]
    exact ⟨hL1, hcar, x, hx, by rw [hrob]; ext <;> simp [Dir.vec]; omega,
      (hlay.mono_time hle).with_robot _, F, hpF, hposF, faultyAt_mono w hle F hfF⟩
  | swap12 =>
    rcases hL with ⟨hL1, hcar, x, hx, hrob, hlay, F, hpF, hposF, hfF⟩
    have htF : st.2.tileAt st.2.robot = some F :=
      (tileAt_eq_some_iff hlay.1 _ F).2 ⟨hpF, by rw [hposF, hrob]⟩
    refine ⟨L, ?_⟩
    simp only [trans, Q.ofFin_toFin, InvAt]
    have hlay' := tileLayout_lift_L1 hlay hcar (by rw [hrob]) htF
      (extra' := fun _ => False) (fun p hp hne => hne (hp.trans hrob.symm))
    exact ⟨hlay'.mono_time hle, ⟨F, by rw [apply_lift_eq hcar htF], faultyAt_mono w hle F hfF⟩,
      (x : ℤ) - 1, by omega, by rw [apply_lift_eq hcar htF]; exact hrob⟩
  | disposeUp1 =>
    rcases hL with ⟨hlay, ⟨F, hcF, hfF⟩, x, hx, hrob⟩
    refine ⟨L, ?_⟩
    simp only [trans, Q.ofFin_toFin, InvAt, Config.apply]
    exact ⟨(hlay.mono_time hle).with_robot _, ⟨F, hcF, faultyAt_mono w hle F hfF⟩,
      x, by omega, by rw [hrob]; ext <;> simp [Dir.vec]⟩
  | disposeUp2 =>
    rcases hL with ⟨hlay, ⟨F, hcF, hfF⟩, x, hx, hrob⟩
    refine ⟨L, ?_⟩
    simp only [trans, Q.ofFin_toFin, InvAt, Config.apply]
    exact ⟨(hlay.mono_time hle).with_robot _, ⟨F, hcF, faultyAt_mono w hle F hfF⟩,
      x, hx, by rw [hrob]; ext <;> simp [Dir.vec]⟩
  | disposePlace =>
    rcases hL with ⟨hlay, ⟨F, hcF, hfF⟩, x, hx, hrob⟩
    dsimp [trans]
    by_cases hnone : (view w t st.2).here.isNone = true
    · rw [ite_eq_left hnone]
      have ht : st.2.tileAt st.2.robot = none := by
        simp only [view, Option.isNone_iff_eq_none, Option.map_eq_none_iff] at hnone
        exact hnone
      refine ⟨L, ?_⟩
      simp only [Q.ofFin_toFin, InvAt]
      exact ⟨(tileLayout_place_L2 hlay hcF hfF (by rw [hrob]) ht).mono_time hle,
        by rw [apply_place_eq hcF ht], x, hx, by rw [apply_place_eq hcF ht]; exact hrob⟩
    · rw [ite_eq_right hnone]
      refine ⟨L, ?_⟩
      simp only [Q.ofFin_toFin, InvAt, Config.apply]
      exact ⟨(hlay.mono_time hle).with_robot _, ⟨F, hcF, faultyAt_mono w hle F hfF⟩,
        x + 1, by omega, by rw [hrob]; ext <;> simp [Dir.vec]⟩
  | returnDown1 =>
    rcases hL with ⟨hlay, hcar, x, hx, hrob⟩
    refine ⟨L, ?_⟩
    simp only [trans, Q.ofFin_toFin, InvAt, Config.apply]
    exact ⟨(hlay.mono_time hle).with_robot _, hcar,
      x + 1, by omega, by rw [hrob]; ext <;> simp [Dir.vec]⟩
  | returnDown2 =>
    rcases hL with ⟨hlay, hcar, x, hx, hrob⟩
    refine ⟨L, ?_⟩
    simp only [trans, Q.ofFin_toFin, InvAt, Config.apply]
    exact ⟨(hlay.mono_time hle).with_robot _, hcar,
      x, fun _ => hx, by rw [hrob]; ext <;> simp [Dir.vec]⟩
  | returnLeft =>
    rcases hL with ⟨hlay, hcar, x, hx, hrob⟩
    dsimp [trans]
    by_cases hsome : (view w t st.2).here.isSome = true
    · rw [ite_eq_left hsome]
      simp only [view, Option.isSome_iff_exists] at hsome
      rcases hsome with ⟨b, hb⟩
      cases ht : st.2.tileAt st.2.robot with
      | none => rw [ht] at hb; simp at hb
      | some i =>
        have ⟨hpi, hposi⟩ := (tileAt_eq_some_iff hlay.1 _ i).1 ht
        rcases hlay.2.1 i hpi with ⟨x', hx', _, hpi'⟩ | ⟨hf, _⟩ | ⟨hy2, _⟩
        · rw [hrob] at hposi; rw [hposi] at hpi'
          have hxeq : x = (x' : ℤ) := congrArg Prod.fst hpi'
          refine ⟨L, ?_⟩
          simp only [Q.ofFin_toFin, InvAt, Config.apply]
          exact ⟨by omega, hlay.mono_time hle, hcar, x', hx', by rw [hrob, hxeq]⟩
        · exact False.elim hf
        · rw [hrob] at hposi; rw [hposi] at hy2; simp at hy2
    · rw [ite_eq_right hsome]
      have hnone : st.2.tileAt st.2.robot = none := by
        simp only [view, Option.isSome_map, Option.isSome_iff_ne_none] at hsome
        exact Classical.not_not.mp (by simpa using hsome)
      refine ⟨L, ?_⟩
      simp only [Q.ofFin_toFin, InvAt, Config.apply]
      refine ⟨(hlay.mono_time hle).with_robot _, hcar, x - 1, ?_,
        by rw [hrob]; ext <;> simp [Dir.vec]; omega⟩
      intro hL1
      have hx0 : 0 ≤ x := hx hL1
      by_contra hlt
      have hx_lt : x.toNat < L := by omega
      obtain ⟨i, hti, _, _⟩ := hlay.tileAt_L0_some hx_lt (by simp)
      have hxeq : ((x.toNat : ℤ), (0 : ℤ)) = (x, 0) := by ext <;> simp; omega
      rw [hxeq, ← hrob] at hti
      rw [hnone] at hti; cases hti

theorem inv_run (w : World) (hadm : w.start.val = 0) (act : ℕ → Bool) (t : ℕ) :
    Inv w t (run dlrAlgo w act t) := by
  induction t with
  | zero => exact inv_init w hadm
  | succ t ih =>
    simp only [run]
    by_cases ha : act t = true
    · rw [ite_eq_left ha]; exact inv_step w t _ ih
    · rw [ite_eq_right ha]
      obtain ⟨L, hL⟩ := ih
      exact ⟨L, hL.mono_time (Nat.le_succ t)⟩

/-! ## Section 5: Basic Connectivity from `Inv` -/

abbrev OccStep {n : ℕ} (c : Config n) (u v : Node) : Prop :=
  c.occupied u ∧ c.occupied v ∧ Adj u v

theorem occStep_symm {n : ℕ} {c : Config n} {u v : Node} (h : OccStep c u v) :
    OccStep c v u :=
  ⟨h.2.1, h.1, adj_symm h.2.2⟩

theorem reach_symm {n : ℕ} {c : Config n} {u v : Node}
    (h : Relation.ReflTransGen (OccStep c) u v) :
    Relation.ReflTransGen (OccStep c) v u := by
  induction h with
  | refl => exact .refl
  | tail _ hab ih => exact Relation.ReflTransGen.head (occStep_symm hab) ih

theorem reach_L0_seg {n : ℕ} {c : Config n} {a b : ℕ} (hab : a ≤ b)
    (hocc : ∀ k : ℕ, a ≤ k → k ≤ b → c.occupied ((k : ℤ), 0)) :
    Relation.ReflTransGen (OccStep c) ((a : ℤ), 0) ((b : ℤ), 0) := by
  induction b, hab using Nat.le_induction with
  | base => exact .refl
  | succ m hm ih =>
    refine Relation.ReflTransGen.tail
      (ih (fun k h1 h2 => hocc k h1 (Nat.le_succ_of_le h2)))
      ⟨hocc m hm (Nat.le_succ m), hocc (m + 1) (Nat.le_succ_of_le hm) le_rfl, ?_⟩
    simpa [Nat.cast_add, Nat.cast_one] using adj_right (m : ℤ) 0

theorem connected_of_hub {w : World} {t : ℕ} {c : Config w.n} (hub : Node)
    (hreach : ∀ i, w.faultyAt t i = false → Relation.ReflTransGen (OccStep c) (c.loc i) hub) :
    Connected w t c := fun i j hi hj =>
  Relation.ReflTransGen.trans (hreach i hi) (reach_symm (hreach j hj))

theorem connected_of_L0_full {w : World} {t : ℕ} {c : Config w.n} {L : ℕ}
    (hocc : ∀ k : ℕ, k < L → c.occupied ((k : ℤ), 0))
    (hloc : ∀ i, w.faultyAt t i = false →
      (∃ k : ℕ, k < L ∧ c.loc i = ((k : ℤ), 0)) ∨
      (∃ k : ℕ, k < L ∧ c.occupied (c.loc i) ∧ Adj (c.loc i) ((k : ℤ), 0))) :
    Connected w t c := by
  by_cases hL0 : L = 0
  · subst hL0
    intro i _ hi _
    rcases hloc i hi with ⟨k, hk, _⟩ | ⟨k, hk, _⟩ <;> omega
  · refine connected_of_hub ((0 : ℤ), 0) fun i hi => ?_
    rcases hloc i hi with ⟨k, hk, heq⟩ | ⟨k, hk, hocci, hadj⟩
    · rw [heq]
      exact reach_symm (reach_L0_seg (Nat.zero_le k) (fun m _ hm => hocc m (by omega)))
    · exact Relation.ReflTransGen.head ⟨hocci, hocc k hk, hadj⟩
        (reach_symm (reach_L0_seg (Nat.zero_le k) (fun m _ hm => hocc m (by omega))))

theorem connected_of_bridge {w : World} {t : ℕ} {c : Config w.n} {L x : ℕ} (hx : x < L)
    (hocc : ∀ k : ℕ, k < L → k ≠ x → c.occupied ((k : ℤ), 0))
    (hL1L : c.occupied ((x : ℤ) - 1, 1))
    (hL1R : c.occupied ((x : ℤ), 1))
    (hloc : ∀ i, w.faultyAt t i = false →
      (∃ k : ℕ, k < L ∧ k ≠ x ∧ c.loc i = ((k : ℤ), 0)) ∨ c.loc i = ((x : ℤ), 1)) :
    Connected w t c := by
  refine connected_of_hub ((x : ℤ), 1) fun i hi => ?_
  rcases hloc i hi with ⟨k, hk, hne, heq⟩ | heq
  · rw [heq]
    by_cases hkx : k < x
    · have h1 := reach_L0_seg (a := k) (b := x - 1) (by omega)
        (fun m h1 h2 => hocc m (by omega) (by omega))
      have h2 : OccStep c (((x - 1 : ℕ) : ℤ), 0) ((x : ℤ) - 1, 1) := by
        refine ⟨hocc (x - 1) (by omega) (by omega), hL1L, ?_⟩
        have : (((x - 1 : ℕ) : ℤ), (0 : ℤ)) = ((x : ℤ) - 1, 0) := by ext <;> simp; omega
        rw [this]
        simpa using adj_rightUp ((x : ℤ) - 1) 0
      have h3 : OccStep c ((x : ℤ) - 1, 1) ((x : ℤ), 1) := by
        refine ⟨hL1L, hL1R, ?_⟩
        simpa using adj_right ((x : ℤ) - 1) 1
      exact Relation.ReflTransGen.tail (Relation.ReflTransGen.tail h1 h2) h3
    · have h1 := reach_symm (reach_L0_seg (a := x + 1) (b := k) (by omega)
        (fun m h1 h2 => hocc m (by omega) (by omega)))
      have h2 : OccStep c (((x + 1 : ℕ) : ℤ), 0) ((x : ℤ), 1) := by
        refine ⟨hocc (x + 1) (by omega) (by omega), hL1R, adj_symm ?_⟩
        have : (((x + 1 : ℕ) : ℤ), (0 : ℤ)) = ((x : ℤ) + 1, 1 - 1) := by ext <;> simp
        rw [this]
        exact adj_rightDown (x : ℤ) 1
      exact Relation.ReflTransGen.tail h1 h2
  · rw [heq]

theorem TileLayout.occupied_L0 {w : World} {t : ℕ} {c : Config w.n} {L : ℕ} {hole : Option ℕ}
    {extra : Node → Prop} (hlay : TileLayout w t c L hole extra)
    {k : ℕ} (hk : k < L) (hh : hole ≠ some k) : c.occupied ((k : ℤ), 0) := by
  obtain ⟨i, hp, hpos⟩ := hlay.2.2 k hk hh
  exact Or.inr ⟨i, hp, hpos⟩

theorem inv_connected (w : World) (t : ℕ) (st : Fin dlrAlgo.k × Config w.n) (hinv : Inv w t st) :
    Connected w t st.2 := by
  obtain ⟨L, hL⟩ := hinv
  generalize hq : Q.ofFin st.1 = q
  rw [hq] at hL
  cases q with
  | scanRight | scanLeft | returnDown1 | returnDown2 | returnLeft =>
    have hlay : TileLayout w t st.2 L none (fun _ => False) := by
      first | exact hL.2.1 | exact hL.1
    have hcar : st.2.carry = none := by
      first | exact hL.2.2.1 | exact hL.2.1
    refine connected_of_L0_full (fun k hk => hlay.occupied_L0 hk (by simp)) fun i hi => ?_
    have hpi : st.2.posed i := by simp [Config.posed, hcar]
    have hloc : st.2.loc i = st.2.pos i := by simp [Config.loc, hcar]
    rcases hlay.2.1 i hpi with ⟨k, hk, _, hpos⟩ | ⟨hf, _⟩ | ⟨_, hft⟩
    · exact Or.inl ⟨k, hk, hloc.trans hpos⟩
    · exact False.elim hf
    · rw [hft] at hi; cases hi
  | fetchRight =>
    rcases hL with ⟨_, hlay, hcar, _, _⟩
    refine connected_of_L0_full (fun k hk => hlay.occupied_L0 hk (by simp)) fun i hi => ?_
    have hpi : st.2.posed i := by simp [Config.posed, hcar]
    have hloc : st.2.loc i = st.2.pos i := by simp [Config.loc, hcar]
    rcases hlay.2.1 i hpi with ⟨k, hk, _, hpos⟩ | ⟨hf, _⟩ | ⟨_, hft⟩
    · exact Or.inl ⟨k, hk, hloc.trans hpos⟩
    · exact False.elim hf
    · rw [hft] at hi; cases hi
  | disposeUp1 | disposeUp2 | disposePlace =>
    rcases hL with ⟨hlay, ⟨F, hcF, hfF⟩, _⟩
    refine connected_of_L0_full (fun k hk => hlay.occupied_L0 hk (by simp)) fun i hi => ?_
    have hne : i ≠ F := by intro heq; subst heq; rw [hfF] at hi; cases hi
    have hpi : st.2.posed i := by simp [Config.posed, hcF, Ne.symm hne]
    have hloc : st.2.loc i = st.2.pos i := by simp [Config.loc, hcF, Ne.symm hne]
    rcases hlay.2.1 i hpi with ⟨k, hk, _, hpos⟩ | ⟨hf, _⟩ | ⟨_, hft⟩
    · exact Or.inl ⟨k, hk, hloc.trans hpos⟩
    · exact False.elim hf
    · rw [hft] at hi; cases hi
  | carryLeft =>
    rcases hL with ⟨hL1, hlay, ⟨R, hcR⟩, ⟨x, hx, hrob⟩, _⟩
    refine connected_of_L0_full (fun k hk => hlay.occupied_L0 hk (by simp)) fun i hi => ?_
    by_cases hiR : i = R
    · subst hiR
      have hloc : st.2.loc i = ((x : ℤ), 0) := by simp only [Config.loc, hcR, ↓reduceIte, hrob]
      by_cases hxL : x < L
      · exact Or.inl ⟨x, hxL, hloc⟩
      · have hxeq : x = L := by omega
        refine Or.inr ⟨L - 1, by omega, Or.inl (hloc.trans hrob.symm), ?_⟩
        rw [hloc, hxeq]
        have : ((L : ℤ), (0 : ℤ)) = (((L - 1 : ℕ) : ℤ) + 1, 0) :=
          Prod.ext (by omega) rfl
        rw [this]; exact adj_symm (adj_right _ 0)
    · have hpi : st.2.posed i := by simp [Config.posed, hcR, Ne.symm hiR]
      have hloc : st.2.loc i = st.2.pos i := by simp [Config.loc, hcR, Ne.symm hiR]
      rcases hlay.2.1 i hpi with ⟨k, hk, _, hpos⟩ | ⟨hf, _⟩ | ⟨_, hft⟩
      · exact Or.inl ⟨k, hk, hloc.trans hpos⟩
      · exact False.elim hf
      · rw [hft] at hi; cases hi
  | swap1 =>
    rcases hL with ⟨_, hlay, ⟨R, hcR⟩, x, hx, hrob, _⟩
    refine connected_of_L0_full (fun k hk => hlay.occupied_L0 hk (by simp)) fun i hi => ?_
    by_cases hiR : i = R
    · subst hiR; exact Or.inl ⟨x, hx, by simp [Config.loc, hcR, hrob]⟩
    · have hpi : st.2.posed i := by simp [Config.posed, hcR, Ne.symm hiR]
      have hloc : st.2.loc i = st.2.pos i := by simp [Config.loc, hcR, Ne.symm hiR]
      rcases hlay.2.1 i hpi with ⟨k, hk, _, hpos⟩ | ⟨hf, _⟩ | ⟨_, hft⟩
      · exact Or.inl ⟨k, hk, hloc.trans hpos⟩
      · exact False.elim hf
      · rw [hft] at hi; cases hi
  | swap2 =>
    rcases hL with ⟨_, hlay, ⟨R, hcR⟩, x, hx, hrob, _⟩
    refine connected_of_L0_full (fun k hk => hlay.occupied_L0 hk (by simp)) fun i hi => ?_
    by_cases hiR : i = R
    · subst hiR
      refine Or.inr ⟨x, hx, by simp [Config.loc, hcR, Config.occupied], ?_⟩
      simp only [Config.loc, hcR, ↓reduceIte, hrob]
      exact adj_symm (adj_rightUp (x : ℤ) 0)
    · have hpi : st.2.posed i := by simp [Config.posed, hcR, Ne.symm hiR]
      have hloc : st.2.loc i = st.2.pos i := by simp [Config.loc, hcR, Ne.symm hiR]
      rcases hlay.2.1 i hpi with ⟨k, hk, _, hpos⟩ | ⟨hf, _⟩ | ⟨_, hft⟩
      · exact Or.inl ⟨k, hk, hloc.trans hpos⟩
      · exact False.elim hf
      · rw [hft] at hi; cases hi
  | swap3 | swap4 =>
    rcases hL with ⟨_, hcar, x, hx, _, hlay, _⟩
    refine connected_of_L0_full (fun k hk => hlay.occupied_L0 hk (by simp)) fun i hi => ?_
    have hpi : st.2.posed i := by simp [Config.posed, hcar]
    have hloc : st.2.loc i = st.2.pos i := by simp [Config.loc, hcar]
    rcases hlay.2.1 i hpi with ⟨k, hk, _, hpos⟩ | ⟨he, _⟩ | ⟨_, hft⟩
    · exact Or.inl ⟨k, hk, hloc.trans hpos⟩
    · refine Or.inr ⟨x, hx, Or.inr ⟨i, hpi, hloc.symm⟩, ?_⟩
      rw [hloc, he]; exact adj_symm (adj_rightUp (x : ℤ) 0)
    · rw [hft] at hi; cases hi
  | swap5 =>
    rcases hL with ⟨_, x, hx, hrob, hlay, _, F, hcF, hfF⟩
    have hocc : ∀ k : ℕ, k < L → st.2.occupied ((k : ℤ), 0) := fun k hk => by
      by_cases hkx : k = x
      · subst hkx; exact Or.inl hrob.symm
      · exact hlay.occupied_L0 hk (fun h => hkx (Option.some.inj h).symm)
    refine connected_of_L0_full hocc fun i hi => ?_
    have hne : i ≠ F := by intro heq; subst heq; rw [hfF] at hi; cases hi
    have hpi : st.2.posed i := by simp [Config.posed, hcF, Ne.symm hne]
    have hloc : st.2.loc i = st.2.pos i := by simp [Config.loc, hcF, Ne.symm hne]
    rcases hlay.2.1 i hpi with ⟨k, hk, _, hpos⟩ | ⟨he, _⟩ | ⟨_, hft⟩
    · exact Or.inl ⟨k, hk, hloc.trans hpos⟩
    · refine Or.inr ⟨x, hx, Or.inr ⟨i, hpi, hloc.symm⟩, ?_⟩
      rw [hloc, he]; exact adj_symm (adj_rightUp (x : ℤ) 0)
    · rw [hft] at hi; cases hi
  | swap6 =>
    rcases hL with ⟨_, x, hx, hrob, hlay, ⟨R, hpR, hposR⟩, F, hcF, hfF⟩
    refine connected_of_bridge hx
      (fun k hk hne => hlay.occupied_L0 hk (fun h => hne (Option.some.inj h).symm))
      (Or.inl hrob.symm) (Or.inr ⟨R, hpR, hposR⟩) fun i hi => ?_
    have hne : i ≠ F := by intro heq; subst heq; rw [hfF] at hi; cases hi
    have hpi : st.2.posed i := by simp [Config.posed, hcF, Ne.symm hne]
    have hloc : st.2.loc i = st.2.pos i := by simp [Config.loc, hcF, Ne.symm hne]
    rcases hlay.2.1 i hpi with ⟨k, hk, hnek, hpos⟩ | ⟨he, _⟩ | ⟨_, hft⟩
    · exact Or.inl ⟨k, hk, fun h => hnek (congrArg some h.symm), hloc.trans hpos⟩
    · exact Or.inr (hloc.trans he)
    · rw [hft] at hi; cases hi
  | swap7 | swap8 =>
    rcases hL with ⟨_, hcar, x, hx, _, hlay, ⟨R, hpR, hposR⟩, F, hpF, hposF, hfF⟩
    refine connected_of_bridge hx
      (fun k hk hne => hlay.occupied_L0 hk (fun h => hne (Option.some.inj h).symm))
      (Or.inr ⟨F, hpF, hposF⟩) (Or.inr ⟨R, hpR, hposR⟩) fun i hi => ?_
    have hpi : st.2.posed i := by simp [Config.posed, hcar]
    have hloc : st.2.loc i = st.2.pos i := by simp [Config.loc, hcar]
    rcases hlay.2.1 i hpi with ⟨k, hk, hnek, hpos⟩ | ⟨he, _⟩ | ⟨_, hft⟩
    · exact Or.inl ⟨k, hk, fun h => hnek (congrArg some h.symm), hloc.trans hpos⟩
    · rcases he with h1 | h2
      · exact Or.inr (hloc.trans h1)
      · have : i = F := hlay.1 i F hpi hpF (h2.trans hposF.symm)
        subst this; rw [hfF] at hi; cases hi
    · rw [hft] at hi; cases hi
  | swap9 =>
    rcases hL with ⟨_, x, hx, hrob, hlay, ⟨R, hcR⟩, F, hpF, hposF, hfF⟩
    refine connected_of_bridge hx
      (fun k hk hne => hlay.occupied_L0 hk (fun h => hne (Option.some.inj h).symm))
      (Or.inr ⟨F, hpF, hposF⟩) (Or.inl hrob.symm) fun i hi => ?_
    by_cases hiR : i = R
    · subst hiR; exact Or.inr (by simp [Config.loc, hcR, hrob])
    · have hpi : st.2.posed i := by simp [Config.posed, hcR, Ne.symm hiR]
      have hloc : st.2.loc i = st.2.pos i := by simp [Config.loc, hcR, Ne.symm hiR]
      rcases hlay.2.1 i hpi with ⟨k, hk, hnek, hpos⟩ | ⟨he, _⟩ | ⟨_, hft⟩
      · exact Or.inl ⟨k, hk, fun h => hnek (congrArg some h.symm), hloc.trans hpos⟩
      · have : i = F := hlay.1 i F hpi hpF (he.trans hposF.symm)
        subst this; rw [hfF] at hi; cases hi
      · rw [hft] at hi; cases hi
  | swap10 =>
    rcases hL with ⟨_, x, hx, hrob, hlay, ⟨R, hcR⟩, F, hpF, hposF, hfF⟩
    have hocc : ∀ k : ℕ, k < L → st.2.occupied ((k : ℤ), 0) := fun k hk => by
      by_cases hkx : k = x
      · subst hkx; exact Or.inl hrob.symm
      · exact hlay.occupied_L0 hk (fun h => hkx (Option.some.inj h).symm)
    refine connected_of_L0_full hocc fun i hi => ?_
    by_cases hiR : i = R
    · subst hiR; exact Or.inl ⟨x, hx, by simp [Config.loc, hcR, hrob]⟩
    · have hpi : st.2.posed i := by simp [Config.posed, hcR, Ne.symm hiR]
      have hloc : st.2.loc i = st.2.pos i := by simp [Config.loc, hcR, Ne.symm hiR]
      rcases hlay.2.1 i hpi with ⟨k, hk, _, hpos⟩ | ⟨he, _⟩ | ⟨_, hft⟩
      · exact Or.inl ⟨k, hk, hloc.trans hpos⟩
      · have : i = F := hlay.1 i F hpi hpF (he.trans hposF.symm)
        subst this; rw [hfF] at hi; cases hi
      · rw [hft] at hi; cases hi
  | swap11 | swap12 =>
    rcases hL with ⟨_, hcar, _, _, _, hlay, F, hpF, hposF, hfF⟩
    refine connected_of_L0_full (fun k hk => hlay.occupied_L0 hk (by simp)) fun i hi => ?_
    have hpi : st.2.posed i := by simp [Config.posed, hcar]
    have hloc : st.2.loc i = st.2.pos i := by simp [Config.loc, hcar]
    rcases hlay.2.1 i hpi with ⟨k, hk, _, hpos⟩ | ⟨he, _⟩ | ⟨_, hft⟩
    · exact Or.inl ⟨k, hk, hloc.trans hpos⟩
    · have : i = F := hlay.1 i F hpi hpF (he.trans hposF.symm)
      subst this; rw [hfF] at hi; cases hi
    · rw [hft] at hi; cases hi

/-! ## Section 6: Stabilization and Liveness -/

/-- The maximum failure round across all tiles of `w` (or `0` if none). -/
def maxFail (w : World) : ℕ :=
  (Finset.univ.image fun i : Fin w.n => (w.failAt i).getD 0).sup id

theorem faultyAt_eq_isSome_of_ge (w : World) {t : ℕ} (ht : maxFail w ≤ t) (i : Fin w.n) :
    w.faultyAt t i = (w.failAt i).isSome := by
  have hle : (w.failAt i).getD 0 ≤ maxFail w :=
    Finset.le_sup (f := id) (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  unfold World.faultyAt
  cases hfi : w.failAt i with
  | none => rfl
  | some s =>
    rw [hfi] at hle
    simp only [Option.getD_some, Option.isSome_some, decide_eq_true_eq] at hle ⊢
    omega

/-- The set of tiles posed on `L_2`. -/
def disposedSet {n : ℕ} (c : Config n) : Finset (Fin n) :=
  Finset.univ.filter fun i => decide (c.posed i ∧ (c.pos i).2 = 2)

/-- The number of tiles posed on `L_2`. -/
def disposedCount {n : ℕ} (c : Config n) : ℕ :=
  (disposedSet c).card

theorem disposedCount_le {n : ℕ} (c : Config n) : disposedCount c ≤ n := by
  simpa [disposedCount] using (Finset.card_le_univ (disposedSet c))

theorem disposedSet_step_subset (w : World) (t : ℕ) (st : Fin dlrAlgo.k × Config w.n)
    (hinv : Inv w t st) :
    disposedSet st.2 ⊆ disposedSet (st.2.apply (dlrAlgo.δ st.1 (view w t st.2)).2) := by
  obtain ⟨L, hL⟩ := hinv
  intro i hi
  simp only [disposedSet, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq] at hi ⊢
  have hnotL2 : ∀ act : Action,
      (act = .lift → st.2.robot.2 ≠ 2) →
      (st.2.apply act).posed i ∧ ((st.2.apply act).pos i).2 = 2 := by
    intro act hact
    cases act with
    | stay => exact hi
    | move d => exact hi
    | lift =>
      have hrob2 : st.2.robot.2 ≠ 2 := hact rfl
      simp only [Config.apply]
      cases hcar : st.2.carry with
      | some _ => exact hi
      | none =>
        cases ht : st.2.tileAt st.2.robot with
        | none => exact hi
        | some i₀ =>
          have hpos₀ : st.2.pos i₀ = st.2.robot := by
            have := List.find?_some ht; exact (by simpa [Config.posed] using this : _ ∧ _).2
          have hne : i ≠ i₀ := by
            intro heq; subst heq; rw [hpos₀] at hi; exact hrob2 hi.2
          exact ⟨by simp [Config.posed, Ne.symm hne], hi.2⟩
    | place =>
      simp only [Config.apply]
      cases hcar : st.2.carry with
      | none => exact hi
      | some i₀ =>
        cases ht : st.2.tileAt st.2.robot with
        | some _ => exact hi
        | none =>
          have hne : i ≠ i₀ := by intro heq; subst heq; exact hi.1 hcar
          exact ⟨by simp [Config.posed], by dsimp; rw [Function.update_of_ne hne]; exact hi.2⟩
  apply hnotL2
  intro hlift
  simp only [dlrAlgo] at hlift
  generalize hq : Q.ofFin st.1 = q at hL hlift
  cases q with
  | scanRight | scanLeft =>
    rcases hL with ⟨_, _, _, x, _, hrob⟩; rw [hrob]; dsimp; decide
  | fetchRight =>
    rcases hL with ⟨_, _, _, ⟨x, _, hrob⟩, _⟩; rw [hrob]; dsimp; decide
  | swap4 =>
    rcases hL with ⟨_, _, x, _, hrob, _⟩; rw [hrob]; dsimp; decide
  | swap8 =>
    rcases hL with ⟨_, _, x, _, hrob, _⟩; rw [hrob]; dsimp; decide
  | swap12 =>
    rcases hL with ⟨_, _, x, _, hrob, _⟩; rw [hrob]; dsimp; decide
  | carryLeft =>
    dsimp [trans] at hlift
    split_ifs at hlift
  | disposePlace | returnLeft =>
    dsimp [trans] at hlift
    split_ifs at hlift
  | swap1 | swap2 | swap3 | swap5 | swap6 | swap7 | swap9 | swap10 | swap11
  | disposeUp1 | disposeUp2 | returnDown1 | returnDown2 =>
    dsimp [trans] at hlift; cases hlift

theorem disposedCount_mono (w : World) (hadm : w.start.val = 0) (act : ℕ → Bool) {t₁ t₂ : ℕ}
    (h : t₁ ≤ t₂) :
    disposedCount (run dlrAlgo w act t₁).2 ≤ disposedCount (run dlrAlgo w act t₂).2 := by
  induction t₂, h using Nat.le_induction with
  | base => exact le_rfl
  | succ m hm ih =>
    refine le_trans ih ?_
    simp only [run]
    by_cases ha : act m = true
    · rw [ite_eq_left ha]
      exact Finset.card_le_card (disposedSet_step_subset w m _ (inv_run w hadm act m))
    · rw [ite_eq_right ha]

/-- Helper: every bounded monotone sequence in `ℕ` eventually stabilizes. -/
theorem nat_mono_bounded_stabilizes (f : ℕ → ℕ) (B : ℕ)
    (hmono : ∀ t₁ t₂, t₁ ≤ t₂ → f t₁ ≤ f t₂) (hbound : ∀ t, f t ≤ B) :
    ∃ T, ∀ t ≥ T, f t = f T := by
  have hne : (Set.range f).Nonempty := ⟨f 0, 0, rfl⟩
  have hfin : (Set.range f).Finite :=
    (Set.finite_Iic B).subset (by rintro _ ⟨t, rfl⟩; exact hbound t)
  obtain ⟨M, ⟨T, rfl⟩, hmax⟩ := hfin.exists_maximal hne
  refine ⟨T, fun t ht => le_antisymm ?_ (hmono T t ht)⟩
  by_contra hlt
  have hgt : f T < f t := Nat.lt_of_not_ge hlt
  exact absurd (hmax ⟨t, rfl⟩ (le_of_lt hgt)) (not_le_of_gt hgt)

/-- Waiting for the next activation under a fair schedule without changing state or config. -/
theorem next_act (w : World) (act : ℕ → Bool) (hfair : Fair act) (t : ℕ) :
    ∃ t' ≥ t, act t' = true ∧ run dlrAlgo w act t' = run dlrAlgo w act t := by
  obtain ⟨t₁, ht₁, ha₁⟩ := hfair t
  have hex : ∃ d, act (t + d) = true := ⟨t₁ - t, by rwa [Nat.add_sub_of_le ht₁]⟩
  classical
  let d := Nat.find hex
  have hd : act (t + d) = true := Nat.find_spec hex
  have hmin : ∀ k < d, act (t + k) = false := fun k hk =>
    Bool.eq_false_iff.mpr (Nat.find_min hex hk)
  have heq : ∀ k ≤ d, run dlrAlgo w act (t + k) = run dlrAlgo w act t := by
    intro k hk
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [show t + (k + 1) = (t + k) + 1 by omega, run, ite_eq_right (by simp [hmin k (by omega)])]
      exact ih (by omega)
  exact ⟨t + d, Nat.le_add_right t d, hd, heq d le_rfl⟩

/-- When `w.f < w.n`, `L ≥ 1` holds in `InvAt` for every state. -/
theorem invAt_L_pos {w : World} {t : ℕ} {c : Config w.n} {L : ℕ} {q : Q}
    (hf : w.f < w.n) (hL : InvAt w t c L q) : 1 ≤ L := by
  have hex_good : ∃ i : Fin w.n, w.faultyAt t i = false := by
    by_contra hall
    push Not at hall
    have hsub : (Finset.univ : Finset (Fin w.n)) ⊆ Finset.univ.filter fun i => (w.failAt i).isSome := by
      intro i _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hi := hall i
      unfold World.faultyAt at hi
      cases hfi : w.failAt i with
      | none => rw [hfi] at hi; exact absurd rfl hi
      | some s => simp
    have hcard := Finset.card_le_card hsub
    simp only [Finset.card_univ, Fintype.card_fin] at hcard
    change w.n ≤ w.f at hcard
    omega
  cases q with
  | scanRight | scanLeft | fetchRight | carryLeft
  | swap1 | swap2 | swap3 | swap4 | swap5 | swap6
  | swap7 | swap8 | swap9 | swap10 | swap11 | swap12 =>
    have := hL.1; omega
  | disposeUp1 | disposeUp2 | disposePlace =>
    rcases hL with ⟨hlay, ⟨F, hcF, hfF⟩, _⟩
    obtain ⟨i, hi⟩ := hex_good
    have hne : i ≠ F := by intro heq; subst heq; rw [hfF] at hi; cases hi
    have hpi : c.posed i := by simp [Config.posed, hcF, Ne.symm hne]
    rcases hlay.2.1 i hpi with ⟨x, hx, _, _⟩ | ⟨hf0, _⟩ | ⟨_, hft⟩
    · omega
    · exact False.elim hf0
    · rw [hft] at hi; cases hi
  | returnDown1 | returnDown2 | returnLeft =>
    rcases hL with ⟨hlay, hcar, _⟩
    obtain ⟨i, hi⟩ := hex_good
    have hpi : c.posed i := by simp [Config.posed, hcar]
    rcases hlay.2.1 i hpi with ⟨x, hx, _, _⟩ | ⟨hf0, _⟩ | ⟨_, hft⟩
    · omega
    · exact False.elim hf0
    · rw [hft] at hi; cases hi

/-- One activated step of `dlrAlgo`, without unfolding `dlrAlgo` inside `run`. -/
theorem run_step_act (w : World) (act : ℕ → Bool) {t : ℕ} (ha : act t = true) :
    run dlrAlgo w act (t + 1) =
      ((trans (Q.ofFin (run dlrAlgo w act t).1) (view w t (run dlrAlgo w act t).2)).1.toFin,
       (run dlrAlgo w act t).2.apply
         (trans (Q.ofFin (run dlrAlgo w act t).1) (view w t (run dlrAlgo w act t).2)).2) := by
  conv_lhs => rw [run]
  rw [ite_eq_left ha]
  rfl

/-- Stepping forward one activation from `t` under a fair schedule. -/
theorem step_next_act (w : World) (act : ℕ → Bool) (hfair : Fair act) (t : ℕ) :
    ∃ t' ≥ t, act t' = true ∧ run dlrAlgo w act t' = run dlrAlgo w act t ∧
      run dlrAlgo w act (t' + 1) =
        ((trans (Q.ofFin (run dlrAlgo w act t).1) (view w t' (run dlrAlgo w act t).2)).1.toFin,
         (run dlrAlgo w act t).2.apply
           (trans (Q.ofFin (run dlrAlgo w act t).1) (view w t' (run dlrAlgo w act t).2)).2) := by
  obtain ⟨t', ht', ha', heq'⟩ := next_act w act hfair t
  refine ⟨t', ht', ha', heq', ?_⟩
  rw [run_step_act w act ha', heq']

/-- Starting from `disposePlace` at round `t`, the robot eventually places a tile on `L_2`,
strictly increasing `disposedCount`. -/
theorem disposePlace_increases_disposed {w : World} (hadm : w.start.val = 0)
    {act : ℕ → Bool} (hfair : Fair act) {t : ℕ}
    (hq : Q.ofFin (run dlrAlgo w act t).1 = .disposePlace) :
    ∃ t' > t, disposedCount (run dlrAlgo w act t).2 < disposedCount (run dlrAlgo w act t').2 := by
  have hplace_inc : ∀ t₀ t₁ : ℕ, t₀ ≤ t₁ →
      Q.ofFin (run dlrAlgo w act t₀).1 = .disposePlace →
      run dlrAlgo w act (t₁ + 1) =
        ((trans (Q.ofFin (run dlrAlgo w act t₀).1) (view w t₁ (run dlrAlgo w act t₀).2)).1.toFin,
         (run dlrAlgo w act t₀).2.apply
           (trans (Q.ofFin (run dlrAlgo w act t₀).1) (view w t₁ (run dlrAlgo w act t₀).2)).2) →
      ∀ (F : Fin w.n) (x : ℤ),
        (run dlrAlgo w act t₀).2.carry = some F →
        (run dlrAlgo w act t₀).2.robot = (x, 2) →
        (run dlrAlgo w act t₀).2.tileAt (x, 2) = none →
        disposedCount (run dlrAlgo w act t₀).2 < disposedCount (run dlrAlgo w act (t₁ + 1)).2 := by
    intro t₀ t₁ _ hq₀ hnext F x hcF hrob hnone
    have hv : (view w t₁ (run dlrAlgo w act t₀).2).here.isNone = true := by
      simp [view, hrob, hnone]
    have hstep : (run dlrAlgo w act (t₁ + 1)).2 = (run dlrAlgo w act t₀).2.apply .place := by
      rw [hnext]; simp [hq₀, trans, hv]
    rw [hstep]
    have hsub : disposedSet (run dlrAlgo w act t₀).2 ⊆
        disposedSet ((run dlrAlgo w act t₀).2.apply .place) := by
      intro i hi
      simp only [disposedSet, Finset.mem_filter, Finset.mem_univ, true_and,
        decide_eq_true_eq] at hi ⊢
      have hne : i ≠ F := by intro heq; subst heq; exact hi.1 hcF
      rw [apply_place_eq hcF (by rwa [hrob])]
      exact ⟨by simp [Config.posed], by simp [Function.update_of_ne hne, hi.2]⟩
    refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset hsub).2 ⟨F, ?_, ?_⟩)
    · rw [apply_place_eq hcF (by rwa [hrob])]
      simp [disposedSet, Config.posed, Function.update_self, hrob]
    · simp [disposedSet, Config.posed, hcF]
  have haux : ∀ k : ℕ, ∀ t₀ ≥ t,
      Q.ofFin (run dlrAlgo w act t₀).1 = .disposePlace →
      (∃ x : ℤ, (run dlrAlgo w act t₀).2.robot = (x, 2) ∧
        (Finset.univ.filter fun i : Fin w.n =>
          decide ((run dlrAlgo w act t₀).2.posed i ∧
            ((run dlrAlgo w act t₀).2.pos i).2 = 2 ∧
            x ≤ ((run dlrAlgo w act t₀).2.pos i).1)).card ≤ k) →
      ∃ t' > t₀, disposedCount (run dlrAlgo w act t₀).2 < disposedCount (run dlrAlgo w act t').2 := by
    intro k
    induction k with
    | zero =>
      intro t₀ _ hq₀ ⟨x, hrob, hcard⟩
      obtain ⟨t₁, ht₁, _, heq₁, hnext⟩ := step_next_act w act hfair t₀
      obtain ⟨L, hL⟩ := inv_run w hadm act t₁
      rw [heq₁, hq₀] at hL
      rcases hL with ⟨hlay, ⟨F, hcF, _⟩, _, _, _⟩
      have hnone : (run dlrAlgo w act t₀).2.tileAt (x, 2) = none := by
        rw [tileAt_eq_none_iff hlay.1]
        intro i hpi hposi
        have hmem : i ∈ Finset.univ.filter (fun i : Fin w.n =>
            decide ((run dlrAlgo w act t₀).2.posed i ∧
              ((run dlrAlgo w act t₀).2.pos i).2 = 2 ∧
              x ≤ ((run dlrAlgo w act t₀).2.pos i).1)) := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq]
          exact ⟨hpi, by rw [hposi], by rw [hposi]⟩
        have := Finset.card_pos.mpr ⟨i, hmem⟩
        omega
      exact ⟨t₁ + 1, by omega, hplace_inc t₀ t₁ ht₁ hq₀ hnext F x hcF hrob hnone⟩
    | succ k ih =>
      intro t₀ ht₀ hq₀ ⟨x, hrob, hcard⟩
      obtain ⟨t₁, ht₁, _, heq₁, hnext⟩ := step_next_act w act hfair t₀
      obtain ⟨L, hL⟩ := inv_run w hadm act t₁
      rw [heq₁, hq₀] at hL
      rcases hL with ⟨hlay, ⟨F, hcF, _⟩, _, _, _⟩
      by_cases hnone : (run dlrAlgo w act t₀).2.tileAt (x, 2) = none
      · exact ⟨t₁ + 1, by omega, hplace_inc t₀ t₁ ht₁ hq₀ hnext F x hcF hrob hnone⟩
      · obtain ⟨i₀, hti₀⟩ := Option.ne_none_iff_exists'.mp hnone
        have ⟨hpi₀, hposi₀⟩ := (tileAt_eq_some_iff hlay.1 _ i₀).1 hti₀
        have hv : (view w t₁ (run dlrAlgo w act t₀).2).here.isNone = false := by
          simp [view, hrob, hti₀]
        have hstep : run dlrAlgo w act (t₁ + 1) =
            (Q.disposePlace.toFin, (run dlrAlgo w act t₀).2.apply (.move .right)) := by
          rw [hnext]; simp only [hq₀, trans, hv, Bool.false_eq_true, ↓reduceIte]
          rfl
        have hsub : (Finset.univ.filter fun i : Fin w.n =>
              decide ((run dlrAlgo w act (t₁ + 1)).2.posed i ∧
                ((run dlrAlgo w act (t₁ + 1)).2.pos i).2 = 2 ∧
                x + 1 ≤ ((run dlrAlgo w act (t₁ + 1)).2.pos i).1)) ⊆
            (Finset.univ.filter fun i : Fin w.n =>
              decide ((run dlrAlgo w act t₀).2.posed i ∧
                ((run dlrAlgo w act t₀).2.pos i).2 = 2 ∧
                x ≤ ((run dlrAlgo w act t₀).2.pos i).1)) := by
          intro i hi
          simp only [hstep, Config.apply, Finset.mem_filter, Finset.mem_univ, true_and,
            decide_eq_true_eq] at hi ⊢
          exact ⟨hi.1, hi.2.1, by omega⟩
        have hss := (Finset.ssubset_iff_of_subset hsub).2 ⟨i₀, by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq]
          exact ⟨hpi₀, by rw [hposi₀], by rw [hposi₀]⟩, by
          simp only [hstep, Config.apply, Finset.mem_filter, Finset.mem_univ, true_and,
            decide_eq_true_eq, hposi₀]; omega⟩
        have hcard' : (Finset.univ.filter fun i : Fin w.n =>
            decide ((run dlrAlgo w act (t₁ + 1)).2.posed i ∧
              ((run dlrAlgo w act (t₁ + 1)).2.pos i).2 = 2 ∧
              x + 1 ≤ ((run dlrAlgo w act (t₁ + 1)).2.pos i).1)).card ≤ k := by
          have := Finset.card_lt_card hss; omega
        obtain ⟨t', ht', hlt⟩ := ih (t₁ + 1) (by omega)
          (by simp [hstep])
          ⟨x + 1, by simp [hstep, Config.apply, hrob, Dir.vec], hcard'⟩
        have hdisp_eq : disposedCount (run dlrAlgo w act (t₁ + 1)).2 =
            disposedCount (run dlrAlgo w act t₀).2 := by
          unfold disposedCount; rw [hstep]; rfl
        exact ⟨t', by omega, by omega⟩
  obtain ⟨L, hL⟩ := inv_run w hadm act t
  rw [hq] at hL
  rcases hL with ⟨_, _, x, _, hrob⟩
  exact haux w.n t le_rfl hq ⟨x, hrob, by
    simpa using (Finset.card_le_univ (Finset.univ.filter fun i : Fin w.n =>
      decide ((run dlrAlgo w act t).2.posed i ∧
        ((run dlrAlgo w act t).2.pos i).2 = 2 ∧
        x ≤ ((run dlrAlgo w act t).2.pos i).1)))⟩

/-- Once `disposedCount` has stabilized at `T_disp`, the robot can never be in `disposePlace`,
`disposeUp2`, `disposeUp1`, `swap1..swap12`, `carryLeft`, or `fetchRight`. -/
theorem no_disposal_states {w : World} (hadm : w.start.val = 0)
    {act : ℕ → Bool} (hfair : Fair act) {T_disp : ℕ}
    (hstab : ∀ t ≥ T_disp, disposedCount (run dlrAlgo w act t).2 =
      disposedCount (run dlrAlgo w act T_disp).2) :
    ∀ t ≥ T_disp,
      Q.ofFin (run dlrAlgo w act t).1 = .scanRight ∨
      Q.ofFin (run dlrAlgo w act t).1 = .scanLeft ∨
      Q.ofFin (run dlrAlgo w act t).1 = .returnDown1 ∨
      Q.ofFin (run dlrAlgo w act t).1 = .returnDown2 ∨
      Q.ofFin (run dlrAlgo w act t).1 = .returnLeft := by
  have hno_dp : ∀ t ≥ T_disp, Q.ofFin (run dlrAlgo w act t).1 ≠ .disposePlace := by
    intro t ht hq
    obtain ⟨t', ht', hlt⟩ := disposePlace_increases_disposed hadm hfair hq
    have h1 := hstab t ht
    have h2 := hstab t' (by omega)
    omega
  have hstep_contra : ∀ (q₁ q₂ : Q),
      (∀ v, (trans q₁ v).1 = q₂) →
      (∀ t ≥ T_disp, Q.ofFin (run dlrAlgo w act t).1 ≠ q₂) →
      ∀ t ≥ T_disp, Q.ofFin (run dlrAlgo w act t).1 ≠ q₁ := by
    intro q₁ q₂ htr hno2 t ht hq1
    obtain ⟨t', ht', _, _, hnext⟩ := step_next_act w act hfair t
    apply hno2 (t' + 1) (by omega)
    rw [hnext]; simp [hq1, htr]
  have hno_du2 := hstep_contra .disposeUp2 .disposePlace (fun _ => rfl) hno_dp
  have hno_du1 := hstep_contra .disposeUp1 .disposeUp2 (fun _ => rfl) hno_du2
  have hno_s12 := hstep_contra .swap12 .disposeUp2 (fun _ => rfl) hno_du2
  have hno_s11 := hstep_contra .swap11 .swap12 (fun _ => rfl) hno_s12
  have hno_s10 := hstep_contra .swap10 .swap11 (fun _ => rfl) hno_s11
  have hno_s9 := hstep_contra .swap9 .swap10 (fun _ => rfl) hno_s10
  have hno_s8 := hstep_contra .swap8 .swap9 (fun _ => rfl) hno_s9
  have hno_s7 := hstep_contra .swap7 .swap8 (fun _ => rfl) hno_s8
  have hno_s6 := hstep_contra .swap6 .swap7 (fun _ => rfl) hno_s7
  have hno_s5 := hstep_contra .swap5 .swap6 (fun _ => rfl) hno_s6
  have hno_s4 := hstep_contra .swap4 .swap5 (fun _ => rfl) hno_s5
  have hno_s3 := hstep_contra .swap3 .swap4 (fun _ => rfl) hno_s4
  have hno_s2 := hstep_contra .swap2 .swap3 (fun _ => rfl) hno_s3
  have hno_s1 := hstep_contra .swap1 .swap2 (fun _ => rfl) hno_s2
  have hno_cl : ∀ t ≥ T_disp, Q.ofFin (run dlrAlgo w act t).1 ≠ .carryLeft := by
    have haux : ∀ x : ℕ, ∀ t ≥ T_disp,
        Q.ofFin (run dlrAlgo w act t).1 = .carryLeft →
        (run dlrAlgo w act t).2.robot = ((x : ℤ), 0) → False := by
      intro x
      induction x with
      | zero =>
        intro t ht hq hrob
        obtain ⟨t', ht', _, heq', hnext⟩ := step_next_act w act hfair t
        have hinv' := inv_run w hadm act t'
        obtain ⟨L, hL⟩ := hinv'
        rw [heq', hq] at hL
        rcases hL with ⟨hL1, hlay, ⟨R, hcar⟩, _, xf, hxf, hle_xf, iflt, hpflt, hposflt, hfflt⟩
        rw [hrob] at hle_xf; simp at hle_xf
        have hxf0 : xf = 0 := by omega
        have htf : (run dlrAlgo w act t).2.tileAt (run dlrAlgo w act t).2.robot = some iflt :=
          (tileAt_eq_some_iff hlay.1 _ iflt).2 ⟨hpflt, by rw [hposflt, hrob, hxf0]⟩
        have hhere : ((view w t' (run dlrAlgo w act t).2).here == some true) = true := by
          simp [view, htf, hfflt]
        by_cases hcv : ((view w t' (run dlrAlgo w act t).2).carrying == some true) = true
        · exact hno_du1 (t' + 1) (by omega) (by rw [hnext]; simp [hq, trans, hcv])
        · exact hno_s1 (t' + 1) (by omega) (by rw [hnext]; simp [hq, trans, hcv, hhere])
      | succ x ih =>
        intro t ht hq hrob
        obtain ⟨t', ht', _, heq', hnext⟩ := step_next_act w act hfair t
        have hinv' := inv_run w hadm act t'
        obtain ⟨L, hL⟩ := hinv'
        rw [heq', hq] at hL
        rcases hL with ⟨hL1, hlay, ⟨R, hcar⟩, ⟨x', hx', hrob'⟩, xf, hxf, hle_xf, iflt, hpflt, hposflt, hfflt⟩
        have hxeq : x' = x + 1 := by
          rw [hrob] at hrob'; have := congrArg Prod.fst hrob'; simp at this; omega
        by_cases hcv : ((view w t' (run dlrAlgo w act t).2).carrying == some true) = true
        · exact hno_du1 (t' + 1) (by omega) (by rw [hnext]; simp [hq, trans, hcv])
        · by_cases hhere : ((view w t' (run dlrAlgo w act t).2).here == some true) = true
          · exact hno_s1 (t' + 1) (by omega) (by rw [hnext]; simp [hq, trans, hcv, hhere])
          · obtain ⟨il, htl, _, _⟩ := hlay.tileAt_L0_some (x := x) (by omega) (by simp)
            have hnbr : (view w t' (run dlrAlgo w act t).2).nbr .left = some (w.faultyAt t' il) := by
              simp only [view, hrob, Dir.vec]
              have : (((x + 1 : ℕ) : ℤ), (0 : ℤ)) + (-1, 0) = ((x : ℤ), 0) := by
                ext <;> simp
              rw [this, htl]; rfl
            apply ih (t' + 1) (by omega)
            · rw [hnext]; simp [hq, trans, hcv, hhere, hnbr]
            · rw [hnext]; simp [hq, trans, hcv, hhere, hnbr, Config.apply, hrob, Dir.vec]
    intro t ht hq
    obtain ⟨L, hL⟩ := inv_run w hadm act t
    rw [hq] at hL
    rcases hL with ⟨_, _, _, ⟨x, _, hrob⟩, _⟩
    exact haux x t ht hq hrob
  have hno_fr : ∀ t ≥ T_disp, Q.ofFin (run dlrAlgo w act t).1 ≠ .fetchRight := by
    have haux : ∀ d : ℕ, ∀ t ≥ T_disp,
        Q.ofFin (run dlrAlgo w act t).1 = .fetchRight →
        (∃ L x : ℕ, InvAt w t (run dlrAlgo w act t).2 L .fetchRight ∧
          (run dlrAlgo w act t).2.robot = ((x : ℤ), 0) ∧ L - 1 - x ≤ d) → False := by
      intro d
      induction d with
      | zero =>
        intro t ht hq ⟨L, x, hL, hrob, hd⟩
        obtain ⟨t', ht', _, heq', hnext⟩ := step_next_act w act hfair t
        rcases hL with ⟨hL2, hlay, _, ⟨x', hx', hrob'⟩, _⟩
        have hxeq : x' = x := by
          rw [hrob] at hrob'; have := congrArg Prod.fst hrob'; simp at this; omega
        have hnbr : (view w t' (run dlrAlgo w act t).2).nbr .right = none := by
          simp only [view, hrob, Dir.vec]
          have : (((x : ℤ), (0 : ℤ)) + (1, 0)) = ((x : ℤ) + 1, 0) := by ext <;> simp
          rw [this, hlay.tileAt_L0_none_of_ge (Or.inr (by omega))]; rfl
        by_cases hhere : ((view w t' (run dlrAlgo w act t).2).here == some true) = true
        · exact hno_du1 (t' + 1) (by omega)
            (by rw [hnext]; simp only [hq, trans, hnbr, Option.isSome_none, Bool.false_eq_true,
              ↓reduceIte, hhere, Q.ofFin_toFin])
        · exact hno_cl (t' + 1) (by omega)
            (by rw [hnext]; simp only [hq, trans, hnbr, Option.isSome_none, Bool.false_eq_true,
              ↓reduceIte, hhere, Q.ofFin_toFin])
      | succ d ih =>
        intro t ht hq ⟨L, x, hL, hrob, hd⟩
        obtain ⟨t', ht', _, heq', hnext⟩ := step_next_act w act hfair t
        rcases hL with ⟨hL2, hlay, hcar, ⟨x', hx', hrob'⟩, xf, hxf, iflt, hpflt, hposflt, hfflt⟩
        have hxeq : x' = x := by
          rw [hrob] at hrob'; have := congrArg Prod.fst hrob'; simp at this; omega
        by_cases hx1 : x + 1 < L
        · obtain ⟨ir, htr, _, _⟩ := hlay.tileAt_L0_some hx1 (by simp)
          have hnbr : (view w t' (run dlrAlgo w act t).2).nbr .right = some (w.faultyAt t' ir) := by
            simp only [view, hrob, Dir.vec]
            have : (((x : ℤ), (0 : ℤ)) + (1, 0)) = (((x + 1 : ℕ) : ℤ), 0) := by ext <;> simp
            rw [this, htr]; rfl
          have hnext_q : Q.ofFin (run dlrAlgo w act (t' + 1)).1 = .fetchRight := by
            rw [hnext]; simp [hq, trans, hnbr]
          have hnext_rob : (run dlrAlgo w act (t' + 1)).2.robot = (((x + 1 : ℕ) : ℤ), 0) := by
            rw [hnext]; simp [hq, trans, hnbr, Config.apply, hrob, Dir.vec]
          have hnext_inv : InvAt w (t' + 1) (run dlrAlgo w act (t' + 1)).2 L .fetchRight := by
            rw [hnext]; simp only [hq, trans, hnbr, Option.isSome_some, ↓reduceIte,
              Config.apply, InvAt]
            exact ⟨hL2, (hlay.mono_time (by omega)).with_robot _, hcar,
              ⟨x + 1, hx1, by rw [hrob]; ext <;> simp [Dir.vec]⟩,
              xf, hxf, iflt, hpflt, hposflt, faultyAt_mono w (by omega) iflt hfflt⟩
          exact ih (t' + 1) (by omega) hnext_q ⟨L, x + 1, hnext_inv, hnext_rob, by omega⟩
        · have hnbr : (view w t' (run dlrAlgo w act t).2).nbr .right = none := by
            simp only [view, hrob, Dir.vec]
            have : (((x : ℤ), (0 : ℤ)) + (1, 0)) = ((x : ℤ) + 1, 0) := by ext <;> simp
            rw [this, hlay.tileAt_L0_none_of_ge (Or.inr (by omega))]; rfl
          by_cases hhere : ((view w t' (run dlrAlgo w act t).2).here == some true) = true
          · exact hno_du1 (t' + 1) (by omega)
              (by rw [hnext]; simp only [hq, trans, hnbr, Option.isSome_none, Bool.false_eq_true,
                ↓reduceIte, hhere, Q.ofFin_toFin])
          · exact hno_cl (t' + 1) (by omega)
              (by rw [hnext]; simp only [hq, trans, hnbr, Option.isSome_none, Bool.false_eq_true,
                ↓reduceIte, hhere, Q.ofFin_toFin])
    intro t ht hq
    obtain ⟨L, hL⟩ := inv_run w hadm act t
    rw [hq] at hL
    rcases hL with ⟨hL2, hlay, hcar, ⟨x, hx, hrob⟩, hf⟩
    exact haux (L - 1 - x) t ht hq ⟨L, x, ⟨hL2, hlay, hcar, ⟨x, hx, hrob⟩, hf⟩, hrob, le_rfl⟩
  intro t ht
  cases hq : Q.ofFin (run dlrAlgo w act t).1 with
  | scanRight => exact Or.inl rfl
  | scanLeft => exact Or.inr (Or.inl rfl)
  | returnDown1 => exact Or.inr (Or.inr (Or.inl rfl))
  | returnDown2 => exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  | returnLeft => exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
  | fetchRight => exact False.elim (hno_fr t ht hq)
  | carryLeft => exact False.elim (hno_cl t ht hq)
  | swap1 => exact False.elim (hno_s1 t ht hq)
  | swap2 => exact False.elim (hno_s2 t ht hq)
  | swap3 => exact False.elim (hno_s3 t ht hq)
  | swap4 => exact False.elim (hno_s4 t ht hq)
  | swap5 => exact False.elim (hno_s5 t ht hq)
  | swap6 => exact False.elim (hno_s6 t ht hq)
  | swap7 => exact False.elim (hno_s7 t ht hq)
  | swap8 => exact False.elim (hno_s8 t ht hq)
  | swap9 => exact False.elim (hno_s9 t ht hq)
  | swap10 => exact False.elim (hno_s10 t ht hq)
  | swap11 => exact False.elim (hno_s11 t ht hq)
  | swap12 => exact False.elim (hno_s12 t ht hq)
  | disposeUp1 => exact False.elim (hno_du1 t ht hq)
  | disposeUp2 => exact False.elim (hno_du2 t ht hq)
  | disposePlace => exact False.elim (hno_dp t ht hq)

/-- From `returnLeft` (when `w.f < w.n`), the robot reaches `scanLeft`. -/
theorem returnLeft_reaches_scan {w : World} (hadm : w.start.val = 0) (hf : w.f < w.n)
    {act : ℕ → Bool} (hfair : Fair act) {t : ℕ}
    (hq : Q.ofFin (run dlrAlgo w act t).1 = .returnLeft) :
    ∃ t' ≥ t, Q.ofFin (run dlrAlgo w act t').1 = .scanLeft := by
  have haux : ∀ x : ℕ, ∀ t₀ ≥ t,
      Q.ofFin (run dlrAlgo w act t₀).1 = .returnLeft →
      (run dlrAlgo w act t₀).2.robot = ((x : ℤ), 0) →
      ∃ t' ≥ t₀, Q.ofFin (run dlrAlgo w act t').1 = .scanLeft := by
    intro x
    induction x with
    | zero =>
      intro t₀ _ hq₀ hrob
      obtain ⟨t₁, ht₁, _, heq₁, hnext⟩ := step_next_act w act hfair t₀
      have hinv₁ := inv_run w hadm act t₁
      obtain ⟨L, hL⟩ := hinv₁
      have hL1 := invAt_L_pos hf hL
      rw [heq₁, hq₀] at hL
      rcases hL with ⟨hlay, _, _⟩
      obtain ⟨i₀, ht₀, _, _⟩ := hlay.tileAt_L0_some (x := 0) (by omega) (by simp)
      have hv : (view w t₁ (run dlrAlgo w act t₀).2).here.isSome = true := by
        simp only [view, hrob, ht₀]; rfl
      exact ⟨t₁ + 1, by omega, by rw [hnext]; simp only [hq₀, trans, hv, ↓reduceIte, Q.ofFin_toFin]⟩
    | succ x ih =>
      intro t₀ ht₀ hq₀ hrob
      obtain ⟨t₁, ht₁, _, heq₁, hnext⟩ := step_next_act w act hfair t₀
      by_cases hv : (view w t₁ (run dlrAlgo w act t₀).2).here.isSome = true
      · exact ⟨t₁ + 1, by omega, by rw [hnext]; simp [hq₀, trans, hv]⟩
      · obtain ⟨t', ht', hqs⟩ := ih (t₁ + 1) (by omega)
          (by rw [hnext]; simp [hq₀, trans, hv])
          (by rw [hnext]; simp [hq₀, trans, hv, Config.apply, hrob, Dir.vec])
        exact ⟨t', by omega, hqs⟩
  obtain ⟨L, hL⟩ := inv_run w hadm act t
  have hL1 := invAt_L_pos hf hL
  rw [hq] at hL
  rcases hL with ⟨_, _, x, hx, hrob⟩
  have hx0 : 0 ≤ x := hx hL1
  exact haux x.toNat t le_rfl hq (by rw [hrob]; ext <;> simp; omega)

/-- After `T_disp` (when `w.f < w.n`), the robot eventually enters `scanRight` or `scanLeft`. -/
theorem eventually_scan {w : World} (hadm : w.start.val = 0) (hf : w.f < w.n)
    {act : ℕ → Bool} (hfair : Fair act) {T_disp : ℕ}
    (hstab : ∀ t ≥ T_disp, disposedCount (run dlrAlgo w act t).2 =
      disposedCount (run dlrAlgo w act T_disp).2) :
    ∃ T_scan ≥ T_disp,
      Q.ofFin (run dlrAlgo w act T_scan).1 = .scanRight ∨
      Q.ofFin (run dlrAlgo w act T_scan).1 = .scanLeft := by
  have hcases := no_disposal_states hadm hfair hstab T_disp le_rfl
  rcases hcases with h | h | h | h | h
  · exact ⟨T_disp, le_rfl, Or.inl h⟩
  · exact ⟨T_disp, le_rfl, Or.inr h⟩
  · obtain ⟨t₁, ht₁, _, _, hnext1⟩ := step_next_act w act hfair T_disp
    have hq1 : Q.ofFin (run dlrAlgo w act (t₁ + 1)).1 = .returnDown2 := by
      rw [hnext1]; simp [h, trans]
    obtain ⟨t₂, ht₂, _, _, hnext2⟩ := step_next_act w act hfair (t₁ + 1)
    have hq2 : Q.ofFin (run dlrAlgo w act (t₂ + 1)).1 = .returnLeft := by
      rw [hnext2]; simp [hq1, trans]
    obtain ⟨t₃, ht₃, hqs⟩ := returnLeft_reaches_scan hadm hf hfair hq2
    exact ⟨t₃, by omega, Or.inr hqs⟩
  · obtain ⟨t₂, ht₂, _, _, hnext2⟩ := step_next_act w act hfair T_disp
    have hq2 : Q.ofFin (run dlrAlgo w act (t₂ + 1)).1 = .returnLeft := by
      rw [hnext2]; simp [h, trans]
    obtain ⟨t₃, ht₃, hqs⟩ := returnLeft_reaches_scan hadm hf hfair hq2
    exact ⟨t₃, by omega, Or.inr hqs⟩
  · obtain ⟨t₃, ht₃, hqs⟩ := returnLeft_reaches_scan hadm hf hfair h
    exact ⟨t₃, by omega, Or.inr hqs⟩

/-- Once in `scanRight` or `scanLeft` at `T_scan ≥ T_disp`, the robot stays in
`{scanRight, scanLeft}` forever, and `pos` and `carry` never change. -/
theorem scan_forever {w : World} (hadm : w.start.val = 0)
    {act : ℕ → Bool} (hfair : Fair act) {T_disp T_scan : ℕ}
    (hT : T_disp ≤ T_scan)
    (hstab : ∀ t ≥ T_disp, disposedCount (run dlrAlgo w act t).2 =
      disposedCount (run dlrAlgo w act T_disp).2)
    (hscan0 : Q.ofFin (run dlrAlgo w act T_scan).1 = .scanRight ∨
      Q.ofFin (run dlrAlgo w act T_scan).1 = .scanLeft) :
    ∀ t ≥ T_scan,
      (Q.ofFin (run dlrAlgo w act t).1 = .scanRight ∨
       Q.ofFin (run dlrAlgo w act t).1 = .scanLeft) ∧
      (run dlrAlgo w act t).2.pos = (run dlrAlgo w act T_scan).2.pos ∧
      (run dlrAlgo w act t).2.carry = (run dlrAlgo w act T_scan).2.carry := by
  have hno := no_disposal_states hadm hfair hstab
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => exact ⟨hscan0, rfl, rfl⟩
  | succ k hk ih =>
    rcases ih with ⟨hqk, hposk, hcark⟩
    by_cases ha : act k = true
    · have hstep := run_step_act w act ha
      have hnext := hno (k + 1) (by omega)
      rw [hstep] at hnext ⊢
      rcases hqk with hsr | hsl
      · simp only [hsr, trans] at hnext ⊢
        by_cases h1 : ((view w k (run dlrAlgo w act k).2).here == some true) = true
        · simp only [h1, ↓reduceIte] at hnext
          split_ifs at hnext <;> simp at hnext
        · simp only [h1, Bool.false_eq_true, ↓reduceIte]
          split_ifs <;> simp [Config.apply, hposk, hcark]
      · simp only [hsl, trans] at hnext ⊢
        by_cases h1 : ((view w k (run dlrAlgo w act k).2).here == some true) = true
        · simp only [h1, ↓reduceIte] at hnext
          split_ifs at hnext <;> simp at hnext
        · simp only [h1, Bool.false_eq_true, ↓reduceIte]
          split_ifs <;> simp [Config.apply, hposk, hcark]
    · have hstep : run dlrAlgo w act (k + 1) = run dlrAlgo w act k := by
        conv_lhs => rw [run]
        simp [ha]
      rw [hstep]
      exact ⟨hqk, hposk, hcark⟩

/-- If the robot stays in `{scanRight, scanLeft}` forever from `T_scan` onwards (with `pos` and
`carry = none` constant), then no tile on `L_0` is faulty at `T_scan`. -/
theorem scan_forever_no_faulty_L0 {w : World} (hadm : w.start.val = 0)
    {act : ℕ → Bool} (hfair : Fair act) {T_scan L : ℕ}
    (hlay0 : TileLayout w T_scan (run dlrAlgo w act T_scan).2 L none (fun _ => False))
    (_hcar0 : (run dlrAlgo w act T_scan).2.carry = none)
    (hforever : ∀ t ≥ T_scan,
      (Q.ofFin (run dlrAlgo w act t).1 = .scanRight ∨
       Q.ofFin (run dlrAlgo w act t).1 = .scanLeft) ∧
      (run dlrAlgo w act t).2.pos = (run dlrAlgo w act T_scan).2.pos ∧
      (run dlrAlgo w act t).2.carry = (run dlrAlgo w act T_scan).2.carry) :
    ∀ i : Fin w.n, (run dlrAlgo w act T_scan).2.posed i →
      ((run dlrAlgo w act T_scan).2.pos i).2 = 0 →
      w.faultyAt T_scan i = false := by
  have hlay_at : ∀ t ≥ T_scan, TileLayout w t (run dlrAlgo w act t).2 L none (fun _ => False) := by
    intro t ht
    obtain ⟨_, hpost, hcart⟩ := hforever t ht
    have h0 := hlay0.mono_time ht
    refine ⟨?_, ?_, ?_⟩
    · intro i₁ i₂ hp₁ hp₂ hpos
      exact h0.1 i₁ i₂ (by simpa [Config.posed, hcart] using hp₁)
        (by simpa [Config.posed, hcart] using hp₂) (by simpa [hpost] using hpos)
    · intro i hp
      simpa [hpost] using h0.2.1 i (by simpa [Config.posed, hcart] using hp)
    · intro x hx hh
      obtain ⟨i, hp, hpos⟩ := h0.2.2 x hx hh
      exact ⟨i, by simpa [Config.posed, hcart] using hp, by simpa [hpost] using hpos⟩
  have hnot_here : ∀ t ≥ T_scan,
      ∀ x : ℕ, x < L → (run dlrAlgo w act t).2.robot = ((x : ℤ), 0) →
      ∀ i, (run dlrAlgo w act T_scan).2.posed i →
        (run dlrAlgo w act T_scan).2.pos i = ((x : ℤ), 0) →
        w.faultyAt T_scan i = false := by
    intro t ht x hx hrob i hpi hposi
    obtain ⟨t', ht', _, heq', hnext⟩ := step_next_act w act hfair t
    have hq_next := (hforever (t' + 1) (by omega)).1
    have hq_t := (hforever t ht).1
    have hlay' := hlay_at t ht
    obtain ⟨_, hpost, hcart⟩ := hforever t ht
    have hti : (run dlrAlgo w act t).2.tileAt (run dlrAlgo w act t).2.robot = some i :=
      (tileAt_eq_some_iff hlay'.1 _ i).2
        ⟨by simpa [Config.posed, hcart] using hpi, by rw [hpost, hposi, hrob]⟩
    by_contra hnf
    have hft : w.faultyAt t' i = true :=
      faultyAt_mono w (by omega) i (Bool.eq_true_of_not_eq_false hnf)
    have hhere : ((view w t' (run dlrAlgo w act t).2).here == some true) = true := by
      simp [view, hti, hft]
    rw [hnext] at hq_next
    rcases hq_t with hsr | hsl
    · simp only [hsr, trans, hhere, ↓reduceIte] at hq_next
      split_ifs at hq_next <;> simp at hq_next
    · simp only [hsl, trans, hhere, ↓reduceIte] at hq_next
      split_ifs at hq_next <;> simp at hq_next
  -- From `scanRight` at `x < L`, we visit every `y` with `x ≤ y < L`, and reach `scanLeft` at `L - 1`.
  have hright_sweep : ∀ d : ℕ, ∀ t ≥ T_scan, ∀ x : ℕ, x < L → L - 1 - x ≤ d →
      Q.ofFin (run dlrAlgo w act t).1 = .scanRight →
      (run dlrAlgo w act t).2.robot = ((x : ℤ), 0) →
      (∀ y : ℕ, x ≤ y → y < L → ∃ ty ≥ t, (run dlrAlgo w act ty).2.robot = ((y : ℤ), 0)) ∧
      (∃ tL ≥ t, Q.ofFin (run dlrAlgo w act tL).1 = .scanLeft ∧
        (run dlrAlgo w act tL).2.robot = (((L - 1 : ℕ) : ℤ), 0)) := by
    intro d
    induction d with
    | zero =>
      intro t ht x hx hd hq hrob
      have hxeq : x = L - 1 := by omega
      obtain ⟨t', ht', _, heq', hnext⟩ := step_next_act w act hfair t
      have hlay' := hlay_at t ht
      have hq_next := (hforever (t' + 1) (by omega)).1
      have hhere : ((view w t' (run dlrAlgo w act t).2).here == some true) = false := by
        by_contra h
        have h1 : ((view w t' (run dlrAlgo w act t).2).here == some true) = true :=
          Bool.eq_true_of_not_eq_false h
        rw [hnext] at hq_next
        simp only [hq, trans, h1, ↓reduceIte] at hq_next
        split_ifs at hq_next <;> simp at hq_next
      have hnbr : (view w t' (run dlrAlgo w act t).2).nbr .right = none := by
        simp only [view, hrob, Dir.vec]
        have : (((x : ℤ), (0 : ℤ)) + (1, 0)) = ((x : ℤ) + 1, 0) := by ext <;> simp
        rw [this, hlay'.tileAt_L0_none_of_ge (Or.inr (by omega))]; rfl
      refine ⟨fun y hxy hyL => ⟨t, le_rfl, by rw [hrob, show y = x by omega]⟩,
        t' + 1, by omega, ?_, ?_⟩
      · rw [hnext]; simp only [hq, trans, hhere, Bool.false_eq_true, ↓reduceIte, hnbr,
          Option.isSome_none, Q.ofFin_toFin]
      · rw [hnext]; simp only [hq, trans, hhere, Bool.false_eq_true, ↓reduceIte, hnbr,
          Option.isSome_none, Config.apply, hrob, hxeq]
    | succ d ih =>
      intro t ht x hx hd hq hrob
      by_cases hx1 : x + 1 < L
      · obtain ⟨t', ht', _, heq', hnext⟩ := step_next_act w act hfair t
        have hlay' := hlay_at t ht
        have hq_next := (hforever (t' + 1) (by omega)).1
        have hhere : ((view w t' (run dlrAlgo w act t).2).here == some true) = false := by
          by_contra h
          have h1 : ((view w t' (run dlrAlgo w act t).2).here == some true) = true :=
            Bool.eq_true_of_not_eq_false h
          rw [hnext] at hq_next
          simp only [hq, trans, h1, ↓reduceIte] at hq_next
          split_ifs at hq_next <;> simp at hq_next
        obtain ⟨ir, htr, _, _⟩ := hlay'.tileAt_L0_some hx1 (by simp)
        have hnbr : (view w t' (run dlrAlgo w act t).2).nbr .right = some (w.faultyAt t' ir) := by
          simp only [view, hrob, Dir.vec]
          have : (((x : ℤ), (0 : ℤ)) + (1, 0)) = (((x + 1 : ℕ) : ℤ), 0) := by ext <;> simp
          rw [this, htr]; rfl
        have hq1 : Q.ofFin (run dlrAlgo w act (t' + 1)).1 = .scanRight := by
          rw [hnext]; simp [hq, trans, hhere, hnbr]
        have hrob1 : (run dlrAlgo w act (t' + 1)).2.robot = (((x + 1 : ℕ) : ℤ), 0) := by
          rw [hnext]; simp [hq, trans, hhere, hnbr, Config.apply, hrob, Dir.vec]
        obtain ⟨hvis, tL, htL, hqL, hrobL⟩ := ih (t' + 1) (by omega) (x + 1) hx1 (by omega) hq1 hrob1
        refine ⟨fun y hxy hyL => ?_, tL, by omega, hqL, hrobL⟩
        by_cases hyx : y = x
        · subst hyx; exact ⟨t, le_rfl, hrob⟩
        · obtain ⟨ty, hty, hroby⟩ := hvis y (by omega) hyL
          exact ⟨ty, by omega, hroby⟩
      · have hxeq : x = L - 1 := by omega
        obtain ⟨t', ht', _, heq', hnext⟩ := step_next_act w act hfair t
        have hlay' := hlay_at t ht
        have hq_next := (hforever (t' + 1) (by omega)).1
        have hhere : ((view w t' (run dlrAlgo w act t).2).here == some true) = false := by
          by_contra h
          have h1 : ((view w t' (run dlrAlgo w act t).2).here == some true) = true :=
            Bool.eq_true_of_not_eq_false h
          rw [hnext] at hq_next
          simp only [hq, trans, h1, ↓reduceIte] at hq_next
          split_ifs at hq_next <;> simp at hq_next
        have hnbr : (view w t' (run dlrAlgo w act t).2).nbr .right = none := by
          simp only [view, hrob, Dir.vec]
          have : (((x : ℤ), (0 : ℤ)) + (1, 0)) = ((x : ℤ) + 1, 0) := by ext <;> simp
          rw [this, hlay'.tileAt_L0_none_of_ge (Or.inr (by omega))]; rfl
        refine ⟨fun y hxy hyL => ⟨t, le_rfl, by rw [hrob, show y = x by omega]⟩,
          t' + 1, by omega, ?_, ?_⟩
        · rw [hnext]; simp only [hq, trans, hhere, Bool.false_eq_true, ↓reduceIte, hnbr,
            Option.isSome_none, Q.ofFin_toFin]
        · rw [hnext]; simp only [hq, trans, hhere, Bool.false_eq_true, ↓reduceIte, hnbr,
            Option.isSome_none, Config.apply, hrob, hxeq]
  -- From `scanLeft` at `x < L`, we visit every `y ≤ x`, and reach `scanRight` at `0`.
  have hleft_sweep : ∀ x : ℕ, ∀ t ≥ T_scan, x < L →
      Q.ofFin (run dlrAlgo w act t).1 = .scanLeft →
      (run dlrAlgo w act t).2.robot = ((x : ℤ), 0) →
      (∀ y : ℕ, y ≤ x → ∃ ty ≥ t, (run dlrAlgo w act ty).2.robot = ((y : ℤ), 0)) ∧
      (∃ t0 ≥ t, Q.ofFin (run dlrAlgo w act t0).1 = .scanRight ∧
        (run dlrAlgo w act t0).2.robot = ((0 : ℤ), 0)) := by
    intro x
    induction x with
    | zero =>
      intro t ht hx hq hrob
      obtain ⟨t', ht', _, heq', hnext⟩ := step_next_act w act hfair t
      have hlay' := hlay_at t ht
      have hq_next := (hforever (t' + 1) (by omega)).1
      have hhere : ((view w t' (run dlrAlgo w act t).2).here == some true) = false := by
        by_contra h
        have h1 : ((view w t' (run dlrAlgo w act t).2).here == some true) = true :=
          Bool.eq_true_of_not_eq_false h
        rw [hnext] at hq_next
        simp only [hq, trans, h1, ↓reduceIte] at hq_next
        split_ifs at hq_next <;> simp at hq_next
      have hnbr : (view w t' (run dlrAlgo w act t).2).nbr .left = none := by
        simp only [view, hrob, Dir.vec]
        have : ((((0 : ℕ) : ℤ), (0 : ℤ)) + (-1, 0)) = (-1, 0) := by ext <;> simp
        rw [this, hlay'.tileAt_L0_none_of_ge (Or.inl (by omega))]; rfl
      refine ⟨fun y hy => ⟨t, le_rfl, by rw [hrob, show y = 0 by omega]⟩,
        t' + 1, by omega, ?_, ?_⟩
      · rw [hnext]; simp [hq, trans, hhere, hnbr]
      · rw [hnext]; simp [hq, trans, hhere, hnbr, Config.apply, hrob]
    | succ x ih =>
      intro t ht hx hq hrob
      obtain ⟨t', ht', _, heq', hnext⟩ := step_next_act w act hfair t
      have hlay' := hlay_at t ht
      have hq_next := (hforever (t' + 1) (by omega)).1
      have hhere : ((view w t' (run dlrAlgo w act t).2).here == some true) = false := by
        by_contra h
        have h1 : ((view w t' (run dlrAlgo w act t).2).here == some true) = true :=
          Bool.eq_true_of_not_eq_false h
        rw [hnext] at hq_next
        simp only [hq, trans, h1, ↓reduceIte] at hq_next
        split_ifs at hq_next <;> simp at hq_next
      obtain ⟨il, htl, _, _⟩ := hlay'.tileAt_L0_some (x := x) (by omega) (by simp)
      have hnbr : (view w t' (run dlrAlgo w act t).2).nbr .left = some (w.faultyAt t' il) := by
        simp only [view, hrob, Dir.vec]
        have : (((x + 1 : ℕ) : ℤ), (0 : ℤ)) + (-1, 0) = ((x : ℤ), 0) := by ext <;> simp
        rw [this, htl]; rfl
      have hq1 : Q.ofFin (run dlrAlgo w act (t' + 1)).1 = .scanLeft := by
        rw [hnext]; simp [hq, trans, hhere, hnbr]
      have hrob1 : (run dlrAlgo w act (t' + 1)).2.robot = ((x : ℤ), 0) := by
        rw [hnext]; simp [hq, trans, hhere, hnbr, Config.apply, hrob, Dir.vec]
      obtain ⟨hvis, t0, ht0, hq0, hrob0⟩ := ih (t' + 1) (by omega) (by omega) hq1 hrob1
      refine ⟨fun y hy => ?_, t0, by omega, hq0, hrob0⟩
      by_cases hyx : y = x + 1
      · subst hyx; exact ⟨t, le_rfl, hrob⟩
      · obtain ⟨ty, hty, hroby⟩ := hvis y (by omega)
        exact ⟨ty, by omega, hroby⟩
  -- Combine: every `y < L` is visited at some `ty ≥ T_scan`.
  have hvis_all : ∀ y : ℕ, y < L → ∃ ty ≥ T_scan, (run dlrAlgo w act ty).2.robot = ((y : ℤ), 0) := by
    obtain ⟨L', hL'⟩ := inv_run w hadm act T_scan
    have hq0 := (hforever T_scan le_rfl).1
    have hLL' : L' = L := by
      have hlay' : TileLayout w T_scan (run dlrAlgo w act T_scan).2 L' none (fun _ => False) := by
        rcases hq0 with h | h <;> rw [h] at hL' <;> exact hL'.2.1
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · obtain ⟨i, hti, _, _⟩ := hlay0.tileAt_L0_some hlt (by simp)
        have := hlay'.tileAt_L0_none_of_ge (x := (L' : ℤ)) (Or.inr le_rfl)
        rw [this] at hti; cases hti
      · obtain ⟨i, hti, _, _⟩ := hlay'.tileAt_L0_some hgt (by simp)
        have := hlay0.tileAt_L0_none_of_ge (x := (L : ℤ)) (Or.inr le_rfl)
        rw [this] at hti; cases hti
    rw [hLL'] at hL'
    rcases hq0 with hsr | hsl
    · rw [hsr] at hL'
      rcases hL' with ⟨hL1, _, _, x, hx, hrob⟩
      obtain ⟨_, tL, htL, hqL, hrobL⟩ := hright_sweep (L - 1 - x) T_scan le_rfl x hx le_rfl hsr hrob
      obtain ⟨hvisL, _⟩ := hleft_sweep (L - 1) tL htL (by omega) hqL hrobL
      intro y hy
      obtain ⟨ty, hty, hroby⟩ := hvisL y (by omega)
      exact ⟨ty, by omega, hroby⟩
    · rw [hsl] at hL'
      rcases hL' with ⟨hL1, _, _, x, hx, hrob⟩
      obtain ⟨_, t0, ht0, hq0', hrob0⟩ := hleft_sweep x T_scan le_rfl hx hsl hrob
      obtain ⟨hvisR, _⟩ := hright_sweep (L - 1) t0 ht0 0 (by omega) (by omega) hq0' hrob0
      intro y hy
      obtain ⟨ty, hty, hroby⟩ := hvisR y (Nat.zero_le y) hy
      exact ⟨ty, by omega, hroby⟩
  intro i hpi hy0
  rcases hlay0.2.1 i hpi with ⟨y, hy, _, hposi⟩ | ⟨hf, _⟩ | ⟨hy2, _⟩
  · obtain ⟨ty, hty, hroby⟩ := hvis_all y hy
    exact hnot_here ty hty y hy hroby i hpi hposi
  · exact False.elim hf
  · omega

/-! ## Section 7: Main Correctness Theorem and Survey Row -/

/-- `dlrAlgo` solves Dynamic Line Maintenance for every admitted world `w`. -/
theorem dlrAlgo_solves (w : World) (hadm : w.start.val = 0) :
    model_line.Solves dlrAlgo w := by
  intro act hfair
  have hinv : ∀ t, Inv w t (run dlrAlgo w act t) := inv_run w hadm act
  refine ⟨fun t => inv_connected w t _ (hinv t), fun hf => ?_⟩
  obtain ⟨T_d, hTd⟩ := nat_mono_bounded_stabilizes
    (fun t => disposedCount (run dlrAlgo w act t).2) w.n
    (fun t₁ t₂ h => disposedCount_mono w hadm act h)
    (fun t => disposedCount_le _)
  let T_disp := max T_d (maxFail w)
  have hstab : ∀ t ≥ T_disp, disposedCount (run dlrAlgo w act t).2 =
      disposedCount (run dlrAlgo w act T_disp).2 := fun t ht => by
    rw [hTd t (le_trans (le_max_left _ _) ht), hTd T_disp (le_max_left _ _)]
  obtain ⟨T_scan, hTscan_ge, hscan0⟩ := eventually_scan hadm hf hfair hstab
  have hforever := scan_forever hadm hfair hTscan_ge hstab hscan0
  have ⟨L, hL1, hlay0, hcar0⟩ : ∃ L, 1 ≤ L ∧
      TileLayout w T_scan (run dlrAlgo w act T_scan).2 L none (fun _ => False) ∧
      (run dlrAlgo w act T_scan).2.carry = none := by
    obtain ⟨L, hL⟩ := hinv T_scan
    rcases hscan0 with h | h <;> rw [h] at hL <;> exact ⟨L, hL.1, hL.2.1, hL.2.2.1⟩
  have hno_faulty_L0 := scan_forever_no_faulty_L0 hadm hfair hlay0 hcar0 hforever
  have hmax : maxFail w ≤ T_scan := le_trans (le_max_right _ _) hTscan_ge
  refine ⟨⟨T_scan, fun t ht => ?_⟩, fun i s hfis => ⟨max T_scan s, le_max_right _ _, fun t ht => ?_⟩⟩
  · obtain ⟨_, hpost, hcart⟩ := hforever t ht
    have hall_posed : ∀ k : Fin w.n, (run dlrAlgo w act t).2.posed k := fun k => by
      simp [Config.posed, hcart, hcar0]
    have hpos_L0 : ∀ k : Fin w.n, w.faultyAt t k = false →
        ∃ x : ℕ, x < L ∧ (run dlrAlgo w act t).2.pos k = ((x : ℤ), 0) := by
      intro k hfk
      have hp0 : (run dlrAlgo w act T_scan).2.posed k := by simp [Config.posed, hcar0]
      rcases hlay0.2.1 k hp0 with ⟨x, hx, _, hpos⟩ | ⟨hf0, _⟩ | ⟨_, hft⟩
      · exact ⟨x, hx, by rw [hpost]; exact hpos⟩
      · exact False.elim hf0
      · have := faultyAt_mono w ht k hft; rw [this] at hfk; cases hfk
    refine ⟨fun k hfk => ?_, fun k₁ k₂ hfk₁ hfk₂ x hle₁ hle₂ => ?_⟩
    · obtain ⟨_, _, hpos⟩ := hpos_L0 k hfk
      exact ⟨hall_posed k, by rw [hpos]⟩
    · obtain ⟨x₁, hx₁, hpos₁⟩ := hpos_L0 k₁ hfk₁
      obtain ⟨x₂, hx₂, hpos₂⟩ := hpos_L0 k₂ hfk₂
      rw [hpos₁] at hle₁; rw [hpos₂] at hle₂; simp at hle₁ hle₂
      obtain ⟨k, hpk, hposk⟩ := hlay0.2.2 x.toNat (by omega) (by simp)
      have hfk0 : w.faultyAt T_scan k = false := hno_faulty_L0 k hpk (by rw [hposk])
      have hfk : w.faultyAt t k = false := by
        rw [faultyAt_eq_isSome_of_ge w (hmax.trans ht), ← faultyAt_eq_isSome_of_ge w hmax]
        exact hfk0
      exact ⟨k, hfk, hall_posed k, by rw [hpost, hposk]; ext <;> simp; omega⟩
  · have ht1 : T_scan ≤ t := le_trans (le_max_left _ _) ht
    obtain ⟨_, hpost, hcart⟩ := hforever t ht1
    intro ⟨hpt, hy0⟩
    have hp0 : (run dlrAlgo w act T_scan).2.posed i := by simpa [Config.posed, hcart] using hpt
    have hy0' : ((run dlrAlgo w act T_scan).2.pos i).2 = 0 := by rw [← hpost]; exact hy0
    have hfk0 := hno_faulty_L0 i hp0 hy0'
    rw [faultyAt_eq_isSome_of_ge w hmax, hfis] at hfk0
    simp at hfk0

/-- **Survey result [Nokhanji2023Dynamic]** (Theorem 3, p. 27), on the variant
"Line, one agent" (`line`), over `model_line`. -/
theorem obligation_Nokhanji2023Dynamic_line_0 :
    Claims.hybrid_maintenance.obligation_Nokhanji2023Dynamic_line_0
      Models.model_line Models.model_line_assumptions := by
  refine ⟨dlrAlgo, trivial, trivial, trivial, trivial, ⟨w0, rfl⟩, ?_⟩
  intro w hadm
  exact dlrAlgo_solves w hadm

end MobilityMatters.Survey.HybridMaintenance.RowsLine
