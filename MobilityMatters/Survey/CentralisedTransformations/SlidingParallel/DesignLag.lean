module

public import MobilityMatters.Survey.CentralisedTransformations.SlidingParallel.DesignCharge

@[expose] public section

/-!
# Centralised transformations, variant `sliding`, parallel time: waiting for the recent walks is not enough

Hub task #7016, obligation O7 (`LagLocal`) of the design for `compact_skyline` in CompactDesign.lean
(hub task #7004). **O7 is false**: `not_lagLocal`. This refutes *our own* timetable (`start`, which waits
for the last walk and for the last walk that reached the line), not `compact_skyline` (hub task #1765),
and it says nothing about the printed schedule of [Michail2019Transformation] Theorem 19 (p. 32), which
the rule replaces.

| Source | Lean name | Status |
|---|---|---|
| O7 of hub task #7004 (own; cf. [Michail2019Transformation] Thm 19 p. 32) | `not_lagLocal` : `¬ LagLocal` | PROVED (the negation; no hypothesis) |
| three rounds of the rule on the corridor with a gate (own) | `LagGate.isRun` | PROVED (hypothesis: `3 ≤ n`) |
| their charges are `1`, `1` and at most `7` (own) | `LagGate.charge_zero`, `LagGate.charge_one`, `LagGate.charge_two` | PROVED |
| move `n` of the first walk conflicts with move `0` of the third (own) | `LagGate.conflict` | PROVED (hypothesis: `3 ≤ n`) |
| the timetable with constant `C` fails on the corridor of length `n` (own) | `LagGate.not_separated` | PROVED (hypotheses: `3 ≤ n`, `10 C ≤ n`) |
| repaired statement: the greedy timetable, which respects **every** earlier walk, starts at 0, increases and separates all conflicting moves (own) | `greedyStart_zero`, `greedyStart_lt`, `separated_greedyStart` | PROVED (no hypothesis; for every sequence of actions) |
| the greedy timetable has linear length for some rule | none | NOT STATED here |
| [Michail2019Transformation] Theorem 19 itself; `compact_skyline` (#1765) | none | NOT STATED here |

## The run

A corridor of height 1, closed on the left: floor `y = 0` and ceiling `y = 2` for `-n - 1 ≤ x ≤ 0`, wall
`x = -n - 1`. At its mouth lies a pit, `(0, -1)`, `(1, -1)`, `(1, -2)`, `(2, -2)`, `(3, -2)`, whose right
side goes up over `(3, 1)`, `(2, 1)`, `(2, 2)`, `(2, 3)` to the anchor `(4, 3)`. The floor end `(0, 0)` and
the module `(2, 1)` form a diagonal gate over the pit. Two more modules stand on the end of the ceiling,
`(0, 2)` and `(0, 3)`, and one module, `(-n, 1)`, lies in the closed end.

* Round 0 (`round0`): `(-n, 1)` walks through the whole corridor and is parked in the gate at `(1, 0)`
  after `n + 1` moves: its route would cross itself behind the pit.
* Round 1 (`round1`): `(0, 3)` walks over the column to the line in 6 moves; the tour of the corridor is a
  loop of its contour and is erased. It touches no cell of the first walk, so its charge is 1.
* Round 2 (`round2`): `(0, 2)` turns into the mouth of the corridor. Its first move sweeps `(0, 1)`, which
  the first walk leaves only with its move `n`. The recent walks of round 2 are both round 1: the first
  walk was parked, so it is neither the last walk nor the last one that reached the line.

So round 2 starts at most `10 C` steps after round 0 but would have to wait `n + 1` steps. No plug, no
release and no tie occurs. The proof uses none of O1-O8.

**Consequence.** `compactSkyline_of_design` (CompactDesign.lean) has `LagLocal` as a hypothesis, so it
holds vacuously. The smallest repair of the statement that we know changes the
timetable: `greedyStart` starts each round as early as **all** earlier walks allow, relative to their own
starts, and it satisfies the hypotheses of `ScheduleSound` on the start times and on `Separated`. What it
moves elsewhere is the length: `ChargeLinear` must then be replaced by a linear bound on `greedyStart`,
and O8 must be stated for it; neither is proved here, and the rule itself must change anyway
(`not_chargeLinear`, DesignCharge.lean).

Two cheaper repairs fail in the exact simulations (notes of hub task #7016; measurements, not theorems).
Adding only the last parked walk to `Recent`: three short parked walks after a long one give the same
failure. Adding the lags of all earlier walks to `localLag`: all conflicts are separated, but on the
corridor above the charges grow faster than linearly.

Axioms: propext, Classical.choice, Quot.sound.
-/

namespace MobilityMatters.Survey.CentralisedTransformations.SlidingParallel.CompactDesign.LagGate

open MobilityMatters.Problems (unit4 rot90)
open LComb (Scan st_ext adj_iff conn_of_descent not_conn route_mk fwd_up1 fwd_up2 fwd_up3 fwd_right1
  fwd_right2 fwd_left1 fwd_left2 fwd_left3 fwd_down2 fwd_down3 bwd_left1 bwd_left2 bwd_left3
  bwd_down1 bwd_down2 bwd_up1 bwd_up2 bwd_up3 bwd_right2 bwd_right3)

/-! ## The remaining contour steps -/

section Steps
variable {S : Set Cell} {x y : ℤ}

theorem fwd_down1 (h : (x + 1, y) ∈ S) : fwd S ((x, y), (0, -1)) = ((x, y), (1, 0)) := by
  simp [fwd, rot90, h]

theorem fwd_right3 (h : (x, y + 1) ∉ S) (h' : (x + 1, y + 1) ∉ S) :
    fwd S ((x, y), (1, 0)) = ((x + 1, y + 1), (0, -1)) := by
  simp [fwd, rot90, h, h']

theorem bwd_right1 (h : (x, y - 1) ∈ S) : bwd S ((x, y), (1, 0)) = ((x, y), (0, -1)) := by
  simp [bwd, rot90, h]

theorem bwd_down3 (h : (x - 1, y) ∉ S) (h' : (x - 1, y - 1) ∉ S) :
    bwd S ((x, y), (0, -1)) = ((x - 1, y - 1), (1, 0)) := by
  simp [bwd, rot90, ← sub_eq_add_neg, h, h']

theorem mk4 {a b u v a' b' u' v' : ℤ} (h1 : a = a') (h2 : b = b') (h3 : u = u') (h4 : v = v') :
    (((a, b), (u, v)) : Cell × Cell) = ((a', b'), (u', v')) := by rw [h1, h2, h3, h4]

end Steps

/-! ## The shape -/

/-- The corridor of height 1 with a diagonal gate over a pit at its mouth. Flags: `a = 1`, the
    module
`(-n, 1)` at the closed end is there; `h`, the number of modules at the end of the ceiling, `(0,
    2)` and
`(0, 3)`; `z = 1`, the module `(1, 0)` in the gate is there; `L`, the length of the line. -/
def Sh (n a h z L : ℤ) : Set Cell :=
  {p | (p.2 = 0 ∧ -n - 1 ≤ p.1 ∧ p.1 ≤ 0) ∨ (p.1 = -n - 1 ∧ 0 ≤ p.2 ∧ p.2 ≤ 2) ∨
    (p.2 = 2 ∧ -n - 1 ≤ p.1 ∧ p.1 ≤ -1) ∨ (p.1 = 0 ∧ 2 ≤ p.2 ∧ p.2 < 2 + h) ∨
    (p.1 = -n ∧ p.2 = 1 ∧ a = 1) ∨ (p.1 = 1 ∧ p.2 = 0 ∧ z = 1) ∨
    (p.1 = 1 ∧ -2 ≤ p.2 ∧ p.2 ≤ -1) ∨ (p.1 = 0 ∧ p.2 = -1) ∨ (p.2 = -2 ∧ 2 ≤ p.1 ∧ p.1 ≤ 3) ∨
    (p.1 = 3 ∧ -1 ≤ p.2 ∧ p.2 ≤ 1) ∨ (p.1 = 2 ∧ 1 ≤ p.2 ∧ p.2 ≤ 2) ∨
    (p.2 = 3 ∧ 2 ≤ p.1 ∧ p.1 ≤ 4 + L)}

variable {n a h z L : ℤ}

theorem mem_Sh {x y : ℤ} : (x, y) ∈ Sh n a h z L ↔
    (y = 0 ∧ -n - 1 ≤ x ∧ x ≤ 0) ∨ (x = -n - 1 ∧ 0 ≤ y ∧ y ≤ 2) ∨
    (y = 2 ∧ -n - 1 ≤ x ∧ x ≤ -1) ∨ (x = 0 ∧ 2 ≤ y ∧ y < 2 + h) ∨
    (x = -n ∧ y = 1 ∧ a = 1) ∨ (x = 1 ∧ y = 0 ∧ z = 1) ∨
    (x = 1 ∧ -2 ≤ y ∧ y ≤ -1) ∨ (x = 0 ∧ y = -1) ∨ (y = -2 ∧ 2 ≤ x ∧ x ≤ 3) ∨
    (x = 3 ∧ -1 ≤ y ∧ y ≤ 1) ∨ (x = 2 ∧ 1 ≤ y ∧ y ≤ 2) ∨
    (y = 3 ∧ 2 ≤ x ∧ x ≤ 4 + L) := Iff.rfl

/-! One introduction rule for each segment of the shape. -/

section Mem
variable {x y : ℤ}

theorem mem_floor (hp : y = 0 ∧ -n - 1 ≤ x ∧ x ≤ 0) :
    (x, y) ∈ Sh n a h z L := Or.inl hp

theorem mem_wall (hp : x = -n - 1 ∧ 0 ≤ y ∧ y ≤ 2) :
    (x, y) ∈ Sh n a h z L := Or.inr (Or.inl hp)

theorem mem_ceil (hp : y = 2 ∧ -n - 1 ≤ x ∧ x ≤ -1) :
    (x, y) ∈ Sh n a h z L := Or.inr (Or.inr (Or.inl hp))

theorem mem_end (hp : x = 0 ∧ 2 ≤ y ∧ y < 2 + h) :
    (x, y) ∈ Sh n a h z L := Or.inr (Or.inr (Or.inr (Or.inl hp)))

theorem mem_tooth (hp : x = -n ∧ y = 1 ∧ a = 1) :
    (x, y) ∈ Sh n a h z L := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp))))

theorem mem_gate (hp : x = 1 ∧ y = 0 ∧ z = 1) :
    (x, y) ∈ Sh n a h z L := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp)))))

theorem mem_pitL (hp : x = 1 ∧ -2 ≤ y ∧ y ≤ -1) :
    (x, y) ∈ Sh n a h z L := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp))))))

theorem mem_low (hp : x = 0 ∧ y = -1) :
    (x, y) ∈ Sh n a h z L := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        hp)))))))

theorem mem_pitB (hp : y = -2 ∧ 2 ≤ x ∧ x ≤ 3) :
    (x, y) ∈ Sh n a h z L := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        hp))))))))

theorem mem_right (hp : x = 3 ∧ -1 ≤ y ∧ y ≤ 1) :
    (x, y) ∈ Sh n a h z L := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inl hp)))))))))

theorem mem_col (hp : x = 2 ∧ 1 ≤ y ∧ y ≤ 2) :
    (x, y) ∈ Sh n a h z L := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inl hp))))))))))

theorem mem_line (hp : y = 3 ∧ 2 ≤ x ∧ x ≤ 4 + L) :
    (x, y) ∈ Sh n a h z L := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inr (hp)))))))))))

end Mem

/-- The position of a module on the path from the anchor to the end of the ceiling. -/
def rho (n : ℤ) (p : Cell) : ℤ :=
  if p.2 = 3 ∧ 2 ≤ p.1 then 4 - p.1 else if p.1 = 2 ∧ 1 ≤ p.2 then 5 - p.2
  else if p.1 = 3 then 6 - p.2 else if p.2 = -2 then 11 - p.1 else if p.2 = -1 then 12 - p.1
  else if p.2 = 0 then (if p.1 = 1 then 12 else 13 - p.1)
  else if p.2 = 1 then (if p.1 = -n - 1 then 15 + n else 14 + n)
  else if p.1 = 0 then 15 + 2 * n + p.2 else 17 + 2 * n + p.1

set_option maxHeartbeats 1000000 in
/-- The position of a module, segment by segment. -/
theorem rho_mem {x y : ℤ} (hn : 3 ≤ n) (hp : (x, y) ∈ Sh n a h z L) :
    (y = 0 ∧ -n - 1 ≤ x ∧ x ≤ 0 ∧ rho n (x, y) = 13 - x) ∨
    (x = -n - 1 ∧ y = 1 ∧ rho n (x, y) = 15 + n) ∨
    (y = 2 ∧ -n - 1 ≤ x ∧ x ≤ -1 ∧ rho n (x, y) = 17 + 2 * n + x) ∨
    (x = 0 ∧ 2 ≤ y ∧ y < 2 + h ∧ rho n (x, y) = 15 + 2 * n + y) ∨
    (x = -n ∧ y = 1 ∧ a = 1 ∧ rho n (x, y) = 14 + n) ∨
    (x = 1 ∧ y = 0 ∧ z = 1 ∧ rho n (x, y) = 12) ∨
    (x = 1 ∧ -2 ≤ y ∧ y ≤ -1 ∧ rho n (x, y) = 12 + y) ∨
    (x = 0 ∧ y = -1 ∧ rho n (x, y) = 12) ∨
    (y = -2 ∧ 2 ≤ x ∧ x ≤ 3 ∧ rho n (x, y) = 11 - x) ∨
    (x = 3 ∧ -1 ≤ y ∧ y ≤ 1 ∧ rho n (x, y) = 6 - y) ∨
    (x = 2 ∧ 1 ≤ y ∧ y ≤ 2 ∧ rho n (x, y) = 5 - y) ∨
    (y = 3 ∧ 2 ≤ x ∧ x ≤ 4 + L ∧ rho n (x, y) = 4 - x) := by
  rw [mem_Sh] at hp
  rcases hp with hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp
  · have e : rho n (x, y) = 13 - x := by
      unfold rho; dsimp only; split_ifs <;> omega
    exact Or.inl (by omega)
  · obtain h0 | h0 | h0 : y = 0 ∨ y = 1 ∨ y = 2 := by omega
    · have e : rho n (x, y) = 13 - x := by
        unfold rho; dsimp only; split_ifs <;> omega
      exact Or.inl (by omega)
    · have e : rho n (x, y) = 15 + n := by
        unfold rho; dsimp only; split_ifs <;> omega
      exact Or.inr (Or.inl (by omega))
    · have e : rho n (x, y) = 17 + 2 * n + x := by
        unfold rho; dsimp only; split_ifs <;> omega
      exact Or.inr (Or.inr (Or.inl (by omega)))
  · have e : rho n (x, y) = 17 + 2 * n + x := by
      unfold rho; dsimp only; split_ifs <;> omega
    exact Or.inr (Or.inr (Or.inl (by omega)))
  · have e : rho n (x, y) = 15 + 2 * n + y := by
      unfold rho; dsimp only; split_ifs <;> omega
    exact Or.inr (Or.inr (Or.inr (Or.inl (by omega))))
  · have e : rho n (x, y) = 14 + n := by
      unfold rho; dsimp only; split_ifs <;> omega
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))
  · have e : rho n (x, y) = 12 := by
      unfold rho; dsimp only; split_ifs <;> omega
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))
  · have e : rho n (x, y) = 12 + y := by
      unfold rho; dsimp only; split_ifs <;> omega
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))
  · have e : rho n (x, y) = 12 := by
      unfold rho; dsimp only; split_ifs <;> omega
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))
  · have e : rho n (x, y) = 11 - x := by
      unfold rho; dsimp only; split_ifs <;> omega
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))
  · have e : rho n (x, y) = 6 - y := by
      unfold rho; dsimp only; split_ifs <;> omega
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by
        omega))))))))))
  · have e : rho n (x, y) = 5 - y := by
      unfold rho; dsimp only; split_ifs <;> omega
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        (by omega)))))))))))
  · have e : rho n (x, y) = 4 - x := by
      unfold rho; dsimp only; split_ifs <;> omega
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        ((by omega))))))))))))

/-- Along an edge the position changes by at most one, except at the module `(-n, 1)`. -/
theorem rho_adj {x y x' y' : ℤ} (hn : 3 ≤ n) (hp : (x, y) ∈ Sh n a h z L)
    (hq : (x', y') ∈ Sh n a h z L) (had : grid.Adj (x, y) (x', y')) :
    rho n (x, y) ≤ rho n (x', y') + 1 ∨
      (a = 1 ∧ 14 + n ≤ rho n (x, y) ∧ 14 + n ≤ rho n (x', y')) := by
  have h1 := rho_mem hn hp
  have h2 := rho_mem hn hq
  rw [adj_iff] at had
  rcases h1 with h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 <;>
  rcases h2 with h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 <;> omega

/-- The position determines the module, except for `(1, 0)` and `(-n, 1)`. -/
theorem rho_inj {x y x' y' : ℤ} (hn : 3 ≤ n) (hp : (x, y) ∈ Sh n a h z L)
    (hq : (x', y') ∈ Sh n a h z L) (he : rho n (x, y) = rho n (x', y')) :
    (x = x' ∧ y = y') ∨ (z = 1 ∧ rho n (x, y) = 12) ∨ (a = 1 ∧ rho n (x, y) = 14 + n) := by
  have h1 := rho_mem hn hp
  have h2 := rho_mem hn hq
  rcases h1 with h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 <;>
  rcases h2 with h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 <;> omega

/-- Every shape of the family is connected. -/
theorem Sh_conn (hn : 3 ≤ n) (hL : 0 ≤ L) : ConnectedShape (Sh n a h z L) := by
  have key : ∀ x y x' y' : ℤ, (x', y') ∈ Sh n a h z L → grid.Adj (x, y) (x', y') →
      (rho n (x', y') < rho n (x, y)) → -L < rho n (x, y) →
      ∃ q ∈ Sh n a h z L, grid.Adj (x, y) q ∧ (rho n q + L).toNat < (rho n (x, y) + L).toNat :=
    fun x y x' y' h1 h2 h3 h4 => ⟨(x', y'), h1, h2, by omega⟩
  refine conn_of_descent (o := (4 + L, 3)) (mem_line (by omega)) (fun p => (rho n p + L).toNat) ?_
  rintro ⟨x, y⟩ hp hne
  have hne' : ¬ (x = 4 + L ∧ y = 3) := fun h => hne (by rw [h.1, h.2])
  have go : ∀ x' y' : ℤ, (x', y') ∈ Sh n a h z L → grid.Adj (x, y) (x', y') →
      (rho n (x', y') < rho n (x, y)) →
      ∃ q ∈ Sh n a h z L, grid.Adj (x, y) q ∧ (rho n q + L).toNat < (rho n (x, y) + L).toNat := by
    intro x' y' h1 h2 h3
    refine key x y x' y' h1 h2 h3 ?_
    have := rho_mem hn hp
    omega
  have fin : ∀ x' y' : ℤ, (x', y') ∈ Sh n a h z L → grid.Adj (x, y) (x', y') →
      ((x', y') ∈ Sh n a h z L → rho n (x', y') < rho n (x, y)) →
      ∃ q ∈ Sh n a h z L, grid.Adj (x, y) q ∧ (rho n q + L).toNat < (rho n (x, y) + L).toNat :=
    fun x' y' h1 h2 h3 => go x' y' h1 h2 (h3 h1)
  have hr := rho_mem hn hp
  rcases hr with h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1
  · by_cases hx : x = 0
    · exact fin 0 (-1) (mem_low (by omega)) (by rw [adj_iff]; omega)
        (fun hq => by have := rho_mem hn hq; omega)
    · exact fin (x + 1) 0 (mem_floor (by omega)) (by rw [adj_iff]; omega)
        (fun hq => by have := rho_mem hn hq; omega)
  · exact fin (-n - 1) 0 (mem_floor (by omega)) (by rw [adj_iff]; omega)
        (fun hq => by have := rho_mem hn hq; omega)
  · by_cases hx : x = -n - 1
    · exact fin (-n - 1) 1 (mem_wall (by omega)) (by rw [adj_iff]; omega)
        (fun hq => by have := rho_mem hn hq; omega)
    · exact fin (x - 1) 2 (mem_ceil (by omega)) (by rw [adj_iff]; omega)
        (fun hq => by have := rho_mem hn hq; omega)
  · by_cases hx : y = 2
    · exact fin (-1) 2 (mem_ceil (by omega)) (by rw [adj_iff]; omega)
        (fun hq => by have := rho_mem hn hq; omega)
    · exact fin 0 (y - 1) (mem_end (by omega)) (by rw [adj_iff]; omega)
        (fun hq => by have := rho_mem hn hq; omega)
  · exact fin (-n) 0 (mem_floor (by omega)) (by rw [adj_iff]; omega)
        (fun hq => by have := rho_mem hn hq; omega)
  · exact fin 1 (-1) (mem_pitL (by omega)) (by rw [adj_iff]; omega)
        (fun hq => by have := rho_mem hn hq; omega)
  · by_cases hx : y = -1
    · exact fin 1 (-2) (mem_pitL (by omega)) (by rw [adj_iff]; omega)
        (fun hq => by have := rho_mem hn hq; omega)
    · exact fin 2 (-2) (mem_pitB (by omega)) (by rw [adj_iff]; omega)
        (fun hq => by have := rho_mem hn hq; omega)
  · exact fin 1 (-1) (mem_pitL (by omega)) (by rw [adj_iff]; omega)
        (fun hq => by have := rho_mem hn hq; omega)
  · by_cases hx : x = 3
    · exact fin 3 (-1) (mem_right (by omega)) (by rw [adj_iff]; omega)
        (fun hq => by have := rho_mem hn hq; omega)
    · exact fin 3 (-2) (mem_pitB (by omega)) (by rw [adj_iff]; omega)
        (fun hq => by have := rho_mem hn hq; omega)
  · by_cases hx : y = 1
    · exact fin 2 1 (mem_col (by omega)) (by rw [adj_iff]; omega)
        (fun hq => by have := rho_mem hn hq; omega)
    · exact fin 3 (y + 1) (mem_right (by omega)) (by rw [adj_iff]; omega)
        (fun hq => by have := rho_mem hn hq; omega)
  · by_cases hx : y = 2
    · exact fin 2 3 (mem_line (by omega)) (by rw [adj_iff]; omega)
        (fun hq => by have := rho_mem hn hq; omega)
    · exact fin 2 2 (mem_col (by omega)) (by rw [adj_iff]; omega)
        (fun hq => by have := rho_mem hn hq; omega)
  · exact fin (x + 1) 3 (mem_line (by omega)) (by rw [adj_iff]; omega)
        (fun hq => by have := rho_mem hn hq; omega)

/-- The modules after a module `v` of the path are separated from the anchor by `v`. -/
theorem sep {A : Set Cell} {v w : ℤ} {p q : Cell} (hn : 3 ≤ n)
    (hv : (v, w) ∈ Sh n a h z L) (hz : z = 0 ∨ rho n (v, w) ≠ 12)
    (ha : a = 0 ∨ rho n (v, w) ≤ 13 + n) (hA : A ⊆ Sh n a h z L \ {(v, w)}) (hc : ConnectedShape A)
    (hp : p ∈ A) (hq : q ∈ A) (h1 : rho n (v, w) < rho n p) : rho n (v, w) < rho n q := by
  by_contra h2
  refine not_conn (fun p => rho n (v, w) < rho n p) hp hq h1 h2 ?_ hc
  rintro ⟨_, _⟩ hx ⟨x', y'⟩ hx' had h3
  by_contra h4
  have h5 := rho_adj hn (hA hx).1 (hA hx').1 had
  have h6 : rho n (x', y') = rho n (v, w) := by omega
  rcases rho_inj hn (hA hx').1 hv h6 with h7 | h7 | h7
  · exact (hA hx').2 (by rw [h7.1, h7.2]; rfl)
  · omega
  · omega

/-! ## Removing and adding the modules of the run -/

theorem del_a (hn : 3 ≤ n) :
    Sh n 1 h z L \ {(-n, 1)} = Sh n 0 h z L := by
  ext ⟨x, y⟩
  rw [Set.mem_sdiff, Set.mem_singleton_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨hp, hne⟩
    rcases mem_Sh.1 hp with hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp
    exacts [mem_floor (by omega), mem_wall (by omega), mem_ceil (by omega),
        mem_end (by omega), mem_tooth (by omega), mem_gate (by omega),
        mem_pitL (by omega), mem_low (by omega), mem_pitB (by omega),
        mem_right (by omega), mem_col (by omega), mem_line (by omega)]
  · intro hp
    rcases mem_Sh.1 hp with hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp
    exacts [⟨mem_floor (by omega), by omega⟩, ⟨mem_wall (by omega), by omega⟩, ⟨mem_ceil (by
        omega), by omega⟩,
        ⟨mem_end (by omega), by omega⟩, ⟨mem_tooth (by omega), by omega⟩, ⟨mem_gate (by omega), by
            omega⟩,
        ⟨mem_pitL (by omega), by omega⟩, ⟨mem_low (by omega), by omega⟩, ⟨mem_pitB (by omega), by
            omega⟩,
        ⟨mem_right (by omega), by omega⟩, ⟨mem_col (by omega), by omega⟩, ⟨mem_line (by omega), by
            omega⟩]

theorem ins_z : insert (1, 0) (Sh n a h 0 L) = Sh n a h 1 L := by
  ext ⟨x, y⟩
  rw [Set.mem_insert_iff, Prod.mk.injEq]
  constructor
  · rintro (hp | hp)
    · exact mem_gate (by omega)
    rcases mem_Sh.1 hp with hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp
    exacts [mem_floor (by omega), mem_wall (by omega), mem_ceil (by omega),
        mem_end (by omega), mem_tooth (by omega), mem_gate (by omega),
        mem_pitL (by omega), mem_low (by omega), mem_pitB (by omega),
        mem_right (by omega), mem_col (by omega), mem_line (by omega)]
  · intro hp
    rcases mem_Sh.1 hp with hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp
    exacts [Or.inr (mem_floor (by omega)), Or.inr (mem_wall (by omega)), Or.inr (mem_ceil (by
        omega)),
        Or.inr (mem_end (by omega)), Or.inr (mem_tooth (by omega)), Or.inl (by omega),
        Or.inr (mem_pitL (by omega)), Or.inr (mem_low (by omega)), Or.inr (mem_pitB (by omega)),
        Or.inr (mem_right (by omega)), Or.inr (mem_col (by omega)), Or.inr (mem_line (by omega))]

theorem del_top (hn : 3 ≤ n) (hh : 0 ≤ h) :
    Sh n a (h + 1) z L \ {(0, 2 + h)} = Sh n a h z L := by
  ext ⟨x, y⟩
  rw [Set.mem_sdiff, Set.mem_singleton_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨hp, hne⟩
    rcases mem_Sh.1 hp with hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp
    exacts [mem_floor (by omega), mem_wall (by omega), mem_ceil (by omega),
        mem_end (by omega), mem_tooth (by omega), mem_gate (by omega),
        mem_pitL (by omega), mem_low (by omega), mem_pitB (by omega),
        mem_right (by omega), mem_col (by omega), mem_line (by omega)]
  · intro hp
    rcases mem_Sh.1 hp with hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp
    exacts [⟨mem_floor (by omega), by omega⟩, ⟨mem_wall (by omega), by omega⟩, ⟨mem_ceil (by
        omega), by omega⟩,
        ⟨mem_end (by omega), by omega⟩, ⟨mem_tooth (by omega), by omega⟩, ⟨mem_gate (by omega), by
            omega⟩,
        ⟨mem_pitL (by omega), by omega⟩, ⟨mem_low (by omega), by omega⟩, ⟨mem_pitB (by omega), by
            omega⟩,
        ⟨mem_right (by omega), by omega⟩, ⟨mem_col (by omega), by omega⟩, ⟨mem_line (by omega), by
            omega⟩]

theorem ins_goal (hL : 0 ≤ L) :
    insert (5 + L, 3) (Sh n a h z L) = Sh n a h z (L + 1) := by
  ext ⟨x, y⟩
  rw [Set.mem_insert_iff, Prod.mk.injEq]
  constructor
  · rintro (hp | hp)
    · exact mem_line (by omega)
    rcases mem_Sh.1 hp with hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp
    exacts [mem_floor (by omega), mem_wall (by omega), mem_ceil (by omega),
        mem_end (by omega), mem_tooth (by omega), mem_gate (by omega),
        mem_pitL (by omega), mem_low (by omega), mem_pitB (by omega),
        mem_right (by omega), mem_col (by omega), mem_line (by omega)]
  · intro hp
    rcases mem_Sh.1 hp with hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp
    exacts [Or.inr (mem_floor (by omega)), Or.inr (mem_wall (by omega)), Or.inr (mem_ceil (by
        omega)),
        Or.inr (mem_end (by omega)), Or.inr (mem_tooth (by omega)), Or.inr (mem_gate (by omega)),
        Or.inr (mem_pitL (by omega)), Or.inr (mem_low (by omega)), Or.inr (mem_pitB (by omega)),
        Or.inr (mem_right (by omega)), Or.inr (mem_col (by omega)), (if hx : x = 5 + L then Or.inl
            (by omega) else Or.inr (mem_line (by omega)))]

/-! ## The scan with a parked module in the gate -/

/-- The configuration of the run: the module in the gate is parked. -/
def K (n : ℕ) (a h z : ℤ) (L : ℕ) : Cfg := ⟨Sh n a h z L, {p | p = (1, 0) ∧ z = 1}, L⟩

section General
variable {r : Cell} {X : Cfg}

/-- A movable module releases nothing. -/
theorem movable_not_releases {x : Cell} (hm : Movable r X x) (ht : tipCell r X.L ∈ X.S)
    (hl : tipCell r X.L ∈ lineC r X.L) : ¬ Releases r X x := by
  rintro ⟨-, ⟨y, hy, hne, hno⟩, -⟩
  exact hno ⟨X.S \ {x}, subset_rfl, hm.2.2.2, ⟨hy, hne⟩, ht, fun h => hm.2.1 (h ▸ hl)⟩

/-- One quiet step of the scan. -/
theorem scan_succ {s s' : Cell × Cell} (h : Scan r X s) (hb : bwd X.S s = s')
    (hr : ¬ Releases r X (sup s)) (hm : ¬ Movable r X (sup s))
    (hp : ∀ k a, up r X k = s → ¬ PlugAt r X k a) : Scan r X s' := by
  obtain ⟨k, hk, hq⟩ := h
  refine ⟨k + 1, ?_, fun i hi => ?_⟩
  · rw [← hb, ← hk]; exact Function.iterate_succ_apply' _ _ _
  rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hlt | rfl
  · exact hq i hlt
  · exact ⟨by rw [hk]; exact hr, by rw [hk]; exact hm, fun a => hp i a hk⟩

/-- No plug is made where the scan crosses no diagonal contact. -/
theorem no_plug_of_mem {s s' : Cell × Cell} (hb : bwd X.S s = s')
    (hc : s'.1 = s.1 → sup s + sup s' - s.1 ∈ X.S) :
    ∀ k a, up r X k = s → ¬ PlugAt r X k a := by
  rintro k a hk ⟨e, -, p, x, x', w, _, _, _, _, hp, hx, hx', ⟨-, -, -, hw, d, -, n, -, e1, e2, e3⟩,
      -⟩
  have hk' : up r X (k + 1) = s' := by
    rw [← hb, ← hk]; exact Function.iterate_succ_apply' _ _ _
  rw [hk, hk'] at e
  rw [hk] at hp hx
  rw [hk'] at hx'
  refine hw ?_
  have : w = sup s + sup s' - s.1 := by
    rw [← hx, ← hx', ← hp, e1, e2, e3]; abel
  rw [this]
  exact hc e

/-- A `park` round from a scan, a route and the first stop. -/
theorem park_round {Y : Cfg} {s : Cell × Cell} {x : Cell} {len i : ℕ} {c d : ℕ → Cell}
    (hs : Scan r X s) (hx : sup s = x) (hrel : ¬ Releases r X x) (hm : Movable r X x)
    (hr : Route r X s x len c d) (hst : Stops r X x len c d i)
    (hno : ∀ j < i, ¬ Stops r X x len c d j)
    (hY : (⟨insert (c (i + 1)) (X.S \ {c 0}), insert (c (i + 1)) X.Q, X.L⟩ : Cfg) = Y) :
    Round r X ⟨.park, i + 1, c, d⟩ Y := by
  obtain ⟨k, hk, hq⟩ := hs
  subst hk hx hY
  exact Round.park k len i c d hq hrel hm hr hst hno

/-- A `go` round from a scan, a route and the absence of stops. -/
theorem go_round' {Y : Cfg} {s : Cell × Cell} {x : Cell} {len : ℕ} {c d : ℕ → Cell}
    (hs : Scan r X s) (hx : sup s = x) (hrel : ¬ Releases r X x) (hm : Movable r X x)
    (hl : 0 < len) (hr : Route r X s x len c d) (hno : ∀ j, ¬ Stops r X x len c d j)
    (hY : (⟨insert (c len) (X.S \ {c 0}), X.Q, X.L + 1⟩ : Cfg) = Y) :
    Round r X ⟨.go, len, c, d⟩ Y := by
  obtain ⟨k, hk, hq⟩ := hs
  subst hk hx hY
  exact Round.go k len c d hq hrel hm hl hr hno

end General

section Scans
variable {n L : ℕ} {a h z : ℤ}

theorem tip_mem : tipCell (4, 3) L ∈ Sh n a h z L := mem_line (by omega)

theorem tip_line : tipCell (4, 3) L ∈ lineC (4, 3) L :=
  ⟨rfl, by change (4 : ℤ) ≤ 4 + L; omega, le_rfl⟩

/-- Before the end of the ceiling, a module of the path separates that end from the line. -/
theorem no_way (hn : 3 ≤ n) (hh : 1 ≤ h) {x y : ℤ} (hv : (x, y) ∈ Sh n a h z L)
    (h1 : rho n (x, y) < 16 + 2 * n + h)
    (hz : z = 0 ∨ rho n (x, y) ≠ 12) (ha : a = 0 ∨ rho n (x, y) ≤ 13 + n) {A : Set Cell}
    (hA : A ⊆ Sh n a h z L \ {(x, y)}) (hc : ConnectedShape A) (ht : (0, 1 + h) ∈ A) :
    tipCell (4, 3) L ∉ A := by
  intro hq
  have h2 := rho_mem (by omega) (mem_end (n := n) (a := a) (h := h) (z := z) (L := L) (x := 0)
    (y := 1 + h) (by omega))
  have h3 := sep (by omega) hv hz ha hA hc ht hq (by omega)
  have h4 := rho_mem (by omega) hv
  have h5 : tipCell (4, 3) L = ((4 : ℤ) + L, (3 : ℤ)) := rfl
  rw [h5] at h3
  have h6 := rho_mem (by omega) (mem_line (n := n) (a := a) (h := h) (z := z) (L := L)
    (x := 4 + L) (y := 3) (by omega))
  omega

/-- A quiet step of the scan at a module of the path. -/
theorem step (hn : 3 ≤ n) (hh : 1 ≤ h) {s s' : Cell × Cell} (x y : ℤ)
    (hs : Scan (4, 3) (K n a h z L) s) (hb : bwd (Sh n a h z L) s = s') (hx : sup s = (x, y))
    (hv : (x, y) ∈ Sh n a h z L) (h1 : rho n (x, y) < 16 + 2 * n + h)
    (hz : z = 0 ∨ rho n (x, y) ≠ 12) (ha : a = 0 ∨ rho n (x, y) ≤ 13 + n)
    (hp : ∀ k b, up (4, 3) (K n a h z L) k = s → ¬ PlugAt (4, 3) (K n a h z L) k b) :
    Scan (4, 3) (K n a h z L) s' := by
  have ht : ((0 : ℤ), 1 + h) ∈ Sh n a h z L \ {(x, y)} := by
    refine ⟨mem_end (by omega), fun he => ?_⟩
    have he' := Prod.mk.inj (Set.mem_singleton_iff.1 he)
    have := rho_mem (by omega) hv
    omega
  refine scan_succ hs hb ?_ ?_ hp
  · rw [hx]
    rintro ⟨-, -, hsub⟩
    have h2 : ((0 : ℤ), 1 + h) ∈ Beyond (4, 3) (K n a h z L) (x, y) :=
      ⟨ht.1, ht.2, fun ⟨A, hA, hc, h3, h4⟩ => no_way hn hh hv h1 hz ha hA hc h3 h4⟩
    have h3 := (hsub h2).1
    have := (Prod.mk.inj h3).1
    omega
  · rw [hx]
    rintro ⟨-, hl, -, hc⟩
    refine no_way hn hh hv h1 hz ha subset_rfl hc ht ⟨tip_mem, fun he => hl ?_⟩
    rw [← Set.mem_singleton_iff.1 he]
    exact tip_line

/-- A quiet step where the scan crosses no diagonal contact. -/
theorem step' (hn : 3 ≤ n) (hh : 1 ≤ h) {s s' : Cell × Cell} (x y : ℤ)
    (hs : Scan (4, 3) (K n a h z L) s) (hb : bwd (Sh n a h z L) s = s') (hx : sup s = (x, y))
    (hv : (x, y) ∈ Sh n a h z L) (h1 : rho n (x, y) < 16 + 2 * n + h)
    (hz : z = 0 ∨ rho n (x, y) ≠ 12) (ha : a = 0 ∨ rho n (x, y) ≤ 13 + n)
    (hc : s'.1 = s.1 → sup s + sup s' - s.1 ∈ Sh n a h z L) :
    Scan (4, 3) (K n a h z L) s' :=
  step hn hh x y hs hb hx hv h1 hz ha (no_plug_of_mem hb hc)

/-- The scan from the end of the line to the gate. -/
theorem scan_right (hn : 3 ≤ n) (hh : 1 ≤ h) (hL : L ≤ 1) :
    Scan (4, 3) (K n a h z L) ((1, 1), (1, 0)) := by
  have hrow : ∀ x y : ℤ, y = 3 → 2 ≤ x → x ≤ 4 + L → rho n (x, y) = 4 - x := by
    intro x y h1 h2 h3
    have := rho_mem (n := n) (a := a) (h := h) (z := z) (L := L) (by omega) (mem_line ⟨h1, h2, h3⟩)
    omega
  have h0 : Scan (4, 3) (K n a h z L) ((4 + L + 1, 3), (-1, 0)) :=
    ⟨0, rfl, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  have h1 : Scan (4, 3) (K n a h z L) ((4 + L, 4), (0, -1)) := by
    refine step' hn hh (4 + L) 3 h0 ((bwd_left3 (fun hc => ?_) (fun hc => ?_)).trans
      (mk4 (by omega) (by omega) rfl rfl)) (Prod.ext (by simp [sup]) (by simp [sup]))
      (mem_line (by omega)) ?_ ?_ ?_ ?_
    · rw [mem_Sh] at hc; omega
    · rw [mem_Sh] at hc; omega
    · rw [hrow _ _ rfl (by omega) (by omega)]; omega
    · rw [hrow _ _ rfl (by omega) (by omega)]; omega
    · rw [hrow _ _ rfl (by omega) (by omega)]; omega
    · intro h; have := congrArg Prod.snd h; norm_num at this
  have hgo : ∀ x : ℤ, 3 ≤ x → x ≤ 4 + L → Scan (4, 3) (K n a h z L) ((x, 4), (0, -1)) →
      Scan (4, 3) (K n a h z L) ((x - 1, 4), (0, -1)) := by
    intro x hx hx' hs
    refine step' hn hh x 3 hs (bwd_down2 (fun hc => ?_) (mem_line (by omega)))
      (Prod.ext (by simp [sup]) (by simp [sup])) (mem_line (by omega)) ?_ ?_ ?_ ?_
    · rw [mem_Sh] at hc; omega
    · rw [hrow _ _ rfl (by omega) (by omega)]; omega
    · rw [hrow _ _ rfl (by omega) (by omega)]; omega
    · rw [hrow _ _ rfl (by omega) (by omega)]; omega
    · intro h; have := congrArg Prod.fst h; dsimp only at this; omega
  have h2 : Scan (4, 3) (K n a h z L) ((4, 4), (0, -1)) := by
    obtain rfl | rfl : L = 0 ∨ L = 1 := by omega
    · simpa using h1
    · have := hgo (4 + (1 : ℕ)) (by omega) (by omega) h1
      norm_num at this
      exact this
  have h3 : Scan (4, 3) (K n a h z L) ((2, 4), (0, -1)) := by
    have h4 := hgo 4 (by omega) (by omega) h2
    norm_num at h4
    have h5 := hgo 3 (by omega) (by omega) h4
    norm_num at h5
    exact h5
  have h4 : Scan (4, 3) (K n a h z L) ((1, 3), (1, 0)) := by
    refine step' hn hh 2 3 h3 ((bwd_down3 (fun hc => ?_) (fun hc => ?_)).trans
      (mk4 (by omega) (by omega) rfl rfl)) (Prod.ext (by simp [sup]) (by simp [sup]))
      (mem_line (by omega)) ?_ ?_ ?_ ?_
    · rw [mem_Sh] at hc; omega
    · rw [mem_Sh] at hc; omega
    · rw [hrow _ _ rfl (by omega) (by omega)]; omega
    · rw [hrow _ _ rfl (by omega) (by omega)]; omega
    · rw [hrow _ _ rfl (by omega) (by omega)]; omega
    · intro h; have := congrArg Prod.fst h; norm_num at this
  have h5 : Scan (4, 3) (K n a h z L) ((1, 2), (1, 0)) := by
    refine step' hn hh 2 3 h4 ((bwd_right2 (fun hc => ?_) (mem_col (by omega))).trans
      (mk4 rfl (by omega) rfl rfl)) (Prod.ext (by simp [sup]) (by simp [sup]))
      (mem_line (by omega)) ?_ ?_ ?_ ?_
    · rw [mem_Sh] at hc; omega
    · rw [hrow _ _ rfl (by omega) (by omega)]; omega
    · rw [hrow _ _ rfl (by omega) (by omega)]; omega
    · rw [hrow _ _ rfl (by omega) (by omega)]; omega
    · intro h; have := congrArg Prod.snd h; norm_num at this
  have hv : ((2 : ℤ), (2 : ℤ)) ∈ Sh n a h z L := mem_col (by omega)
  have hr := rho_mem (by omega) hv
  refine step' hn hh 2 2 h5 ((bwd_right2 (fun hc => ?_) (mem_col (by omega))).trans
    (mk4 rfl (by omega) rfl rfl)) (Prod.ext (by simp [sup]) (by simp [sup])) hv
    (by omega) (by omega) (by omega) ?_
  · rw [mem_Sh] at hc; omega
  · intro h; have := congrArg Prod.snd h; norm_num at this

/-- Without the module in the gate the scan goes through the pit. -/
theorem scan_pit (hn : 3 ≤ n) (hh : 1 ≤ h) (hL : L ≤ 1) :
    Scan (4, 3) (K n a h 0 L) ((0, 1), (0, -1)) := by
  have o1 : ((1 : ℤ), (0 : ℤ)) ∉ Sh n a h 0 L := fun hc => by rw [mem_Sh] at hc; omega
  have o2 : ((2 : ℤ), (0 : ℤ)) ∉ Sh n a h 0 L := fun hc => by rw [mem_Sh] at hc; omega
  have o3 : ((1 : ℤ), (1 : ℤ)) ∉ Sh n a h 0 L := fun hc => by rw [mem_Sh] at hc; omega
  have o4 : ((0 : ℤ), (1 : ℤ)) ∉ Sh n a h 0 L := fun hc => by rw [mem_Sh] at hc; omega
  have o5 : ((2 : ℤ), (-1 : ℤ)) ∉ Sh n a h 0 L := fun hc => by rw [mem_Sh] at hc; omega
  have go : ∀ (x y p q u v p' q' u' v' : ℤ),
      Scan (4, 3) (K n a h 0 L) ((p, q), (u, v)) →
      bwd (Sh n a h 0 L) ((p, q), (u, v)) = ((p', q'), (u', v')) → x = p + u → y = q + v →
      (x, y) ∈ Sh n a h 0 L → rho n (x, y) ≤ 13 →
      ((p' = p ∧ q' = q → (p + u + u', q + v + v') ∈ Sh n a h 0 L)) →
      Scan (4, 3) (K n a h 0 L) ((p', q'), (u', v')) := by
    rintro x y p q u v p' q' u' v' hs hb rfl rfl hv hr hc
    refine step' hn hh (p + u) (q + v) hs hb rfl hv (by omega) (Or.inl rfl) (Or.inr (by omega)) fun
        he => ?_
    obtain ⟨h1, h2⟩ := Prod.mk.inj he
    have := hc ⟨h1, h2⟩
    have e : sup ((p, q), (u, v)) + sup ((p', q'), (u', v')) - (p, q) =
        (p + u + u', q + v + v') := by
      simp only [sup, Prod.mk_add_mk, Prod.mk_sub_mk, Prod.mk.injEq]; omega
    change _ + _ - (p, q) ∈ _
    rw [e]; exact this
  have R : ∀ x y : ℤ, (x, y) ∈ Sh n a h 0 L → 0 ≤ x → y ≤ 1 → rho n (x, y) ≤ 13 := by
    intro x y hv h1 h2
    have := rho_mem (by omega) hv
    omega
  have m1 : ((2 : ℤ), (1 : ℤ)) ∈ Sh n a h 0 L := mem_col (by omega)
  have m2 : ((3 : ℤ), (0 : ℤ)) ∈ Sh n a h 0 L := mem_right (by omega)
  have m3 : ((3 : ℤ), (-1 : ℤ)) ∈ Sh n a h 0 L := mem_right (by omega)
  have m4 : ((2 : ℤ), (-2 : ℤ)) ∈ Sh n a h 0 L := mem_pitB (by omega)
  have m5 : ((1 : ℤ), (-1 : ℤ)) ∈ Sh n a h 0 L := mem_pitL (by omega)
  have m6 : ((0 : ℤ), (0 : ℤ)) ∈ Sh n a h 0 L := mem_floor (by omega)
  have s0 := scan_right (a := a) (z := 0) hn hh hL
  have s1 := go 2 1 _ _ _ _ 2 0 0 1 s0 (bwd_right3 o1 o2) rfl rfl m1 (R _ _ m1 (by omega) (by
      omega))
    (by omega)
  have s2 := go 2 1 _ _ _ _ 2 0 1 0 s1 (bwd_up1 m2) rfl rfl m1 (R _ _ m1 (by omega) (by omega))
    (fun _ => mem_right (by omega))
  have s3 := go 3 0 _ _ _ _ 2 (-1) 1 0 s2 (bwd_right2 o5 m3) rfl rfl m2
    (R _ _ m2 (by omega) (by omega)) (by omega)
  have s4 := go 3 (-1) _ _ _ _ 2 (-1) 0 (-1) s3 (bwd_right1 m4) rfl rfl m3
    (R _ _ m3 (by omega) (by omega)) (fun _ => mem_pitB (by omega))
  have s5 := go 2 (-2) _ _ _ _ 2 (-1) (-1) 0 s4 (bwd_down1 m5) rfl rfl m4
    (R _ _ m4 (by omega) (by omega)) (fun _ => mem_pitL (by omega))
  have s6 := go 1 (-1) _ _ _ _ 1 0 0 (-1) s5 (bwd_left3 o2 o1) rfl rfl m5
    (R _ _ m5 (by omega) (by omega)) (by omega)
  have s7 := go 1 (-1) _ _ _ _ 1 0 (-1) 0 s6 (bwd_down1 m6) rfl rfl m5
    (R _ _ m5 (by omega) (by omega)) (fun _ => mem_low (by omega))
  exact go 0 0 _ _ _ _ 0 1 0 (-1) s7 (bwd_left3 o3 o4) rfl rfl m6 (R _ _ m6 (by omega) (by omega))
    (by omega)

/-- The pit below the parked module is a pocket of two cells. -/
theorem region_pit {w : Cell} (hw : w ∈ region (Sh n a h 1 L) (2, 0)) :
    w = (2, 0) ∨ w = (2, -1) := by
  obtain ⟨A, hc, hd, h1, h2⟩ := hw
  by_contra hne
  refine not_conn (fun p => p = (2, 0) ∨ p = (2, -1)) h1 h2 (Or.inl rfl) hne ?_ hc
  rintro p - ⟨x, y⟩ hq had hp
  have hq' : (x, y) ∉ Sh n a h 1 L := fun h => Set.disjoint_left.1 hd hq h
  rcases hp with rfl | rfl
  · rw [adj_iff] at had
    rcases had with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact absurd (mem_right (by omega)) hq'
    · exact absurd (mem_col (by omega)) hq'
    · exact absurd (mem_gate (by omega)) hq'
    · exact Or.inr rfl
  · rw [adj_iff] at had
    rcases had with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact absurd (mem_right (by omega)) hq'
    · exact Or.inl rfl
    · exact absurd (mem_pitL (by omega)) hq'
    · exact absurd (mem_pitB (by omega)) hq'

/-- No module can plug the contact of the parked module with the module `(2, 1)`. -/
theorem no_choice (hn : 3 ≤ n) (hh : 1 ≤ h) (b : Act) :
    ¬ PlugChoice (4, 3) (K n 0 h 1 L) (2, 1) (1, 0) (2, 0) b := by
  rintro ⟨⟨-, ⟨hS, hl, -, hc⟩, hx, hx', ⟨w, hw, had⟩, -⟩, -⟩
  generalize b.c 0 = u at *
  obtain ⟨x, y⟩ := u
  change (x, y) ∈ Sh n 0 h 1 L at hS
  change ConnectedShape (Sh n 0 h 1 L \ {(x, y)}) at hc
  have hx : ¬ (x = 2 ∧ y = 1) := fun h => hx (by rw [h.1, h.2])
  have hx' : ¬ (x = 1 ∧ y = 0) := fun h => hx' (by rw [h.1, h.2])
  have hr := rho_mem (by omega) hS
  have h1 : rho n (x, y) < 16 + 2 * n + h ∧ rho n (x, y) ≠ 12 := by
    rcases region_pit hw with rfl | rfl <;> rw [adj_iff] at had <;> omega
  refine no_way hn hh hS h1.1 (Or.inr h1.2) (Or.inl rfl) subset_rfl hc
    ⟨mem_end (by omega), fun he => ?_⟩ ⟨tip_mem, fun he => hl ?_⟩
  · have he' := Prod.mk.inj (Set.mem_singleton_iff.1 he)
    rcases region_pit hw with rfl | rfl <;> rw [adj_iff] at had <;> omega
  · rw [← Set.mem_singleton_iff.1 he]
    exact tip_line

/-- The scan crosses the contact at the parked module without a plug. -/
theorem no_plug (hn : 3 ≤ n) (hh : 1 ≤ h) (k : ℕ) (b : Act)
    (hk : up (4, 3) (K n 0 h 1 L) k = ((1, 1), (1, 0))) :
    ¬ PlugAt (4, 3) (K n 0 h 1 L) k b := by
  have hk' : up (4, 3) (K n 0 h 1 L) (k + 1) = ((1, 1), (0, -1)) := by
    have : up (4, 3) (K n 0 h 1 L) (k + 1) = bwd (Sh n 0 h 1 L) (up (4, 3) (K n 0 h 1 L) k) :=
      Function.iterate_succ_apply' _ _ _
    rw [this, hk]
    exact bwd_right1 (mem_gate (by omega))
  rintro ⟨-, -, p, x, x', w, p₁, x₁, x₁', w₁, hp, hx, hx', ⟨-, -, -, -, d, -, m, -, e1, e2, e3⟩,
    hN, hC⟩
  rw [hk] at hp hx
  rw [hk'] at hx'
  have hx : x = (2, 1) := hx.trans (by simp [sup])
  have hx' : x' = (1, 0) := hx'.trans (by simp [sup])
  have hw : w = (2, 0) := by
    have : w = x + x' - p := by rw [e1, e2, e3]; abel
    rw [this, hx, hx', hp]; rfl
  subst hp hx hx' hw
  have key : ∀ p₁ x₁ x₁' w₁, Nested (4, 3) (K n 0 h 1 L) (1, 1) (2, 1) (1, 0) (2, 0) p₁ x₁ x₁' w₁ →
      p₁ = (1, 1) ∧ x₁ = (2, 1) ∧ x₁' = (1, 0) ∧ w₁ = (2, 0) := by
    intro p₁ x₁ x₁' w₁ hN
    induction hN with
    | base => exact ⟨rfl, rfl, rfl, rfl⟩
    | @step p x x' w p₂ x₂ x₂' w₂ _ _ hct h1 h2 h3 ih =>
      obtain ⟨rfl, rfl, rfl, rfl⟩ := ih
      exfalso
      obtain ⟨-, i1, i2, i3, d, hd, m, hm, rfl, rfl, rfl⟩ := hct
      have hself : ((1 : ℤ), (1 : ℤ)) ∈ region (K n 0 h 1 L).S (1, 1) := by
        have hs : ConnectedShape ({(1, 1)} : Set Cell) :=
          conn_of_descent (o := (1, 1)) rfl (fun _ => 0) (fun p hp hne => absurd hp hne)
        refine ⟨{(1, 1)}, hs, ?_, rfl, rfl⟩
        rw [Set.disjoint_singleton_left]
        intro hc
        have := mem_Sh.1 hc
        omega
      have o5 : ((2 : ℤ), (-1 : ℤ)) ∉ (K n 0 h 1 L).S := fun hc => by
        have := mem_Sh.1 hc; omega
      have o6 : ((2 : ℤ), (0 : ℤ)) ∉ (K n 0 h 1 L).S := fun hc => by
        have := mem_Sh.1 hc; omega
      have g1 : ((3 : ℤ), (1 : ℤ)) ∈ (K n 0 h 1 L).S := mem_right (by omega)
      have g2 : ((3 : ℤ), (-2 : ℤ)) ∈ (K n 0 h 1 L).S := mem_pitB (by omega)
      have g3 : ((1 : ℤ), (-2 : ℤ)) ∈ (K n 0 h 1 L).S := mem_pitL (by omega)
      rcases region_pit h1 with rfl | rfl <;>
      simp only [unit4, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hd hm <;>
      rcases hd with rfl | rfl | rfl | rfl <;> rcases hm with rfl | rfl <;>
      norm_num [rot90] at i1 i2 i3 h3 <;>
      first
      | exact o5 i1
      | exact o5 i2
      | exact o6 i1
      | exact o6 i2
      | exact i3 g1
      | exact i3 g2
      | exact i3 g3
      | exact h3 hself
  obtain ⟨rfl, rfl, rfl, rfl⟩ := key _ _ _ _ hN
  exact no_choice hn hh b hC

/-- The scan reaches the floor of the corridor. -/
theorem scan_mouth (hn : 3 ≤ n) (hh : 1 ≤ h) (hL : L ≤ 1) (hz : z = 0 ∨ (z = 1 ∧ a = 0)) :
    Scan (4, 3) (K n a h z L) ((0, 1), (0, -1)) := by
  rcases hz with rfl | ⟨rfl, rfl⟩
  · exact scan_pit hn hh hL
  have hv : ((2 : ℤ), (1 : ℤ)) ∈ Sh n 0 h 1 L := mem_col (by omega)
  have hr := rho_mem (by omega) hv
  have h1 : Scan (4, 3) (K n 0 h 1 L) ((1, 1), (0, -1)) :=
    step hn hh 2 1 (scan_right hn hh hL) (bwd_right1 (mem_gate (by omega)))
      (Prod.ext (by simp [sup]) (by simp [sup])) hv (by omega) (by omega) (by omega) (no_plug hn hh)
  have hb : bwd (Sh n 0 h 1 L) ((1, 1), (0, -1)) = ((0, 1), (0, -1)) := by
    refine (bwd_down2 (x := 1) (y := 1) (fun hc => ?_) (mem_floor (by omega))).trans
      (mk4 (by omega) rfl rfl rfl)
    rw [mem_Sh] at hc; omega
  have hs : sup (((1 : ℤ), (1 : ℤ)), ((0 : ℤ), (-1 : ℤ))) = (1, 0) := by simp [sup]
  refine scan_succ h1 hb ?_ ?_ (no_plug_of_mem hb fun h => ?_)
  · rw [hs]; exact fun h => h.1 ⟨rfl, rfl⟩
  · rw [hs]; exact fun h => h.2.2.1 ⟨rfl, rfl⟩
  · have := congrArg Prod.fst h; norm_num at this

/-- The scan along the floor of the corridor. -/
theorem scan_floor (hn : 3 ≤ n) (hh : 1 ≤ h) (hL : L ≤ 1) (hz : z = 0 ∨ (z = 1 ∧ a = 0)) :
    ∀ i : ℕ, i ≤ n → (a = 0 ∨ i + 1 ≤ n) →
      Scan (4, 3) (K n a h z L) ((-(i : ℤ), 1), (0, -1)) := by
  intro i
  induction i with
  | zero => intro _ _; exact scan_mouth hn hh hL hz
  | succ i ih =>
    intro h1 h2
    have hv : ((-(i : ℤ), 0) : Cell) ∈ Sh n a h z L := mem_floor (by omega)
    have hr := rho_mem (by omega) hv
    refine step' hn hh (-(i : ℤ)) 0 (ih (by omega) (by omega))
      ((bwd_down2 (x := -(i : ℤ)) (y := 1) (fun hc => ?_) (mem_floor (by omega))).trans
        (mk4 (by push_cast; ring) rfl rfl rfl))
      (Prod.ext (by simp [sup]) (by simp [sup])) hv (by omega) (by omega) (by omega) ?_
    · rw [mem_Sh] at hc; omega
    · intro h; have := congrArg Prod.fst h; push_cast at this; omega

/-- The first event of the start shape: the module at the closed end. -/
theorem scan_start (hn : 3 ≤ n) :
    Scan (4, 3) (K n 1 2 0 0) ((1 - (n : ℤ), 1), (-1, 0)) := by
  have h1 := scan_floor (a := 1) (z := 0) (L := 0) (h := 2) hn (by omega) (by omega) (Or.inl rfl)
    (n - 1) (by omega) (by omega)
  have e : (-((n - 1 : ℕ) : ℤ)) = 1 - n := by omega
  rw [e] at h1
  have hv : ((1 - (n : ℤ), 0) : Cell) ∈ Sh n 1 2 0 (0 : ℕ) := mem_floor (by omega)
  have hr := rho_mem (by omega) hv
  refine step' hn (by omega) (1 - (n : ℤ)) 0 h1 (bwd_down1 (mem_tooth (by omega)))
    (Prod.ext (by simp [sup]) (by simp [sup])) hv (by omega) (by omega) (by omega) fun _ => ?_
  have e : sup ((1 - (n : ℤ), (1 : ℤ)), ((0 : ℤ), (-1 : ℤ))) +
      sup ((1 - (n : ℤ), (1 : ℤ)), ((-1 : ℤ), (0 : ℤ))) - (1 - (n : ℤ), (1 : ℤ)) = (-(n : ℤ), 0) :=
          by
    simp only [sup, Prod.mk_add_mk, Prod.mk_sub_mk, Prod.mk.injEq]; omega
  change _ + _ - (1 - (n : ℤ), (1 : ℤ)) ∈ _
  rw [e]
  exact mem_floor (by omega)

/-- The scan along the ceiling of the corridor. -/
theorem scan_ceil (hn : 3 ≤ n) (hh : 1 ≤ h) (hL : L ≤ 1) (hz : z = 0 ∨ z = 1) :
    ∀ i : ℕ, i ≤ n → Scan (4, 3) (K n 0 h z L) ((-(n : ℤ) + i, 1), (0, 1)) := by
  intro i
  induction i with
  | zero =>
    intro _
    have h1 := scan_floor (a := 0) (z := z) hn hh hL (by omega) n le_rfl (Or.inl rfl)
    have hv : ((-(n : ℤ), 0) : Cell) ∈ Sh n 0 h z L := mem_floor (by omega)
    have hr := rho_mem (by omega) hv
    have h2 : Scan (4, 3) (K n 0 h z L) ((-(n : ℤ), 1), (-1, 0)) := by
      refine step' hn hh (-(n : ℤ)) 0 h1 (bwd_down1 (mem_wall (by omega)))
        (Prod.ext (by simp [sup]) (by simp [sup])) hv (by omega) (by omega) (by omega) fun _ => ?_
      have e : sup ((-(n : ℤ), (1 : ℤ)), ((0 : ℤ), (-1 : ℤ))) +
          sup ((-(n : ℤ), (1 : ℤ)), ((-1 : ℤ), (0 : ℤ))) - (-(n : ℤ), (1 : ℤ)) =
            (-(n : ℤ) - 1, 0) := by
        simp only [sup, Prod.mk_add_mk, Prod.mk_sub_mk, Prod.mk.injEq]; omega
      change _ + _ - (-(n : ℤ), (1 : ℤ)) ∈ _
      rw [e]
      exact mem_floor (by omega)
    have hv : ((-(n : ℤ) - 1, 1) : Cell) ∈ Sh n 0 h z L := mem_wall (by omega)
    have hr := rho_mem (by omega) hv
    have h3 : Scan (4, 3) (K n 0 h z L) ((-(n : ℤ), 1), (0, 1)) := by
      refine step' hn hh (-(n : ℤ) - 1) 1 h2 (bwd_left1 (mem_ceil (by omega)))
        (Prod.ext (by simp [sup]; ring) (by simp [sup])) hv (by omega) (by omega) (by omega)
        fun _ => ?_
      have e : sup ((-(n : ℤ), (1 : ℤ)), ((-1 : ℤ), (0 : ℤ))) +
          sup ((-(n : ℤ), (1 : ℤ)), ((0 : ℤ), (1 : ℤ))) - (-(n : ℤ), (1 : ℤ)) =
            (-(n : ℤ) - 1, 2) := by
        simp only [sup, Prod.mk_add_mk, Prod.mk_sub_mk, Prod.mk.injEq]; omega
      change _ + _ - (-(n : ℤ), (1 : ℤ)) ∈ _
      rw [e]
      exact mem_ceil (by omega)
    simpa using h3
  | succ i ih =>
    intro h1
    have hv : ((-(n : ℤ) + i, 2) : Cell) ∈ Sh n 0 h z L := mem_ceil (by omega)
    have hr := rho_mem (by omega) hv
    have hm : ((-(n : ℤ) + i + 1, 1 + 1) : Cell) ∈ Sh n 0 h z L := by
      rcases Nat.lt_or_ge (i + 1) n with h2 | h2
      · exact mem_ceil (by omega)
      · exact mem_end (by omega)
    refine step' hn hh (-(n : ℤ) + i) 2 (ih (by omega))
      ((bwd_up2 (fun hc => ?_) hm).trans (mk4 (by push_cast; ring) rfl rfl rfl))
      (Prod.ext (by simp [sup]) (by simp [sup])) hv (by omega) (by omega) (by omega) ?_
    · rw [mem_Sh] at hc; omega
    · intro h; have := congrArg Prod.fst h; push_cast at this; omega

/-- The scan reaches the end of the ceiling from below. -/
theorem scan_end (hn : 3 ≤ n) (hh : 1 ≤ h) (hL : L ≤ 1) (hz : z = 0 ∨ z = 1) :
    Scan (4, 3) (K n 0 h z L) ((0, 1), (0, 1)) := by
  have := scan_ceil hn hh hL hz n le_rfl
  simpa using this

/-- While `(0, 3)` is there, the scan passes the end of the ceiling and reaches it. -/
theorem scan_top (hn : 3 ≤ n) (hz : z = 0 ∨ z = 1) :
    Scan (4, 3) (K n 0 2 z 0) ((1, 3), (-1, 0)) := by
  have hv : ((0 : ℤ), (2 : ℤ)) ∈ Sh n 0 2 z (0 : ℕ) := mem_end (by omega)
  have hr := rho_mem (by omega) hv
  have h1 : Scan (4, 3) (K n 0 2 z 0) ((1, 2), (-1, 0)) := by
    refine step' hn (by omega) 0 2 (scan_end hn (by omega) (by omega) hz)
      ((bwd_up3 (fun hc => ?_) (fun hc => ?_)).trans (mk4 (by omega) (by omega) rfl rfl))
      (Prod.ext (by simp [sup]) (by simp [sup])) hv (by omega) (by omega) (by omega) ?_
    · rw [mem_Sh] at hc; omega
    · rw [mem_Sh] at hc; omega
    · intro h; have := congrArg Prod.fst h; norm_num at this
  refine step' hn (by omega) 0 2 h1
    ((bwd_left2 (fun hc => ?_) (mem_end (by omega))).trans (mk4 (by omega) (by omega) rfl rfl))
    (Prod.ext (by simp [sup]) (by simp [sup])) hv (by omega) (by omega) (by omega) ?_
  · rw [mem_Sh] at hc; omega
  · intro h; have := congrArg Prod.snd h; norm_num at this

end Scans

/-! ## The contours of the three walks -/

/-- The contour of the module `(-n, 1)`: the floor, the pit, the column, the line. -/
def st0 (n i : ℕ) : Cell × Cell :=
  if i ≤ n then (((i : ℤ) - n, 1), (0, -1)) else if i = n + 1 then ((1, 0), (-1, 0))
  else if i = n + 2 then ((1, 0), (0, -1)) else if i = n + 3 then ((2, -1), (-1, 0))
  else if i = n + 4 then ((2, -1), (0, -1)) else if i = n + 5 then ((2, -1), (1, 0))
  else if i = n + 6 then ((2, 0), (1, 0)) else if i = n + 7 then ((2, 0), (0, 1))
  else if i ≤ n + 10 then ((1, (i : ℤ) - n - 7), (1, 0))
  else if i ≤ n + 13 then (((i : ℤ) - n - 9, 4), (0, -1)) else ((5, 3), (-1, 0))

/-- The last visits of the contour `st0`. -/
def e0 (n j : ℕ) : ℕ :=
  if j ≤ n then j else if j = n + 1 then n + 2 else if j = n + 2 then n + 5
  else if j = n + 3 then n + 7 else j + 4

/-- The common part of the two other contours: ceiling, closed end, floor, the parked module, the
column, the line of length `L`. -/
def tl (n L i : ℕ) : Cell × Cell :=
  if i ≤ n then ((-(i : ℤ), 1), (0, 1)) else if i = n + 1 then ((-(n : ℤ), 1), (-1, 0))
  else if i ≤ 2 * n + 2 then (((i : ℤ) - 2 * n - 2, 1), (0, -1))
  else if i = 2 * n + 3 then ((1, 1), (0, -1))
  else if i ≤ 2 * n + 6 then ((1, (i : ℤ) - 2 * n - 3), (1, 0))
  else if i ≤ 2 * n + 9 + L then (((i : ℤ) - 2 * n - 5, 4), (0, -1)) else ((5 + (L : ℤ), 3), (-1,
      0))

/-- The contour of the module `(0, 3)`. -/
def st1 (n i : ℕ) : Cell × Cell :=
  if i = 0 then ((0, 3), (0, -1)) else if i = 1 then ((1, 2), (-1, 0)) else tl n 0 (i - 2)

/-- The last visits of the contour `st1`: the tour of the corridor is a loop. -/
def e1 (n j : ℕ) : ℕ := if j = 0 then 0 else 2 * n + 6 + j

/-- The contour of the module `(0, 2)`. -/
def st2 (n i : ℕ) : Cell × Cell := if i = 0 then ((0, 2), (-1, 0)) else tl n 1 i

/-- The last visits of the contour `st2`. -/
def e2 (n j : ℕ) : ℕ :=
  if j = 0 then 0 else if j = 1 then 2 * n + 1 else if j = 2 then 2 * n + 2 else 2 * n + 1 + j

section Contours
variable {n L i j : ℕ}

theorem st0_spec (n i : ℕ) : ∃ a b u v : ℤ, st0 n i = ((a, b), (u, v)) ∧
    ((i ≤ n ∧ a = i - n ∧ b = 1 ∧ u = 0 ∧ v = -1) ∨
    (i = n + 1 ∧ a = 1 ∧ b = 0 ∧ u = -1 ∧ v = 0) ∨ (i = n + 2 ∧ a = 1 ∧ b = 0 ∧ u = 0 ∧ v = -1) ∨
    (i = n + 3 ∧ a = 2 ∧ b = -1 ∧ u = -1 ∧ v = 0) ∨ (i = n + 4 ∧ a = 2 ∧ b = -1 ∧ u = 0 ∧ v = -1) ∨
    (i = n + 5 ∧ a = 2 ∧ b = -1 ∧ u = 1 ∧ v = 0) ∨ (i = n + 6 ∧ a = 2 ∧ b = 0 ∧ u = 1 ∧ v = 0) ∨
    (i = n + 7 ∧ a = 2 ∧ b = 0 ∧ u = 0 ∧ v = 1) ∨
    (n + 8 ≤ i ∧ i ≤ n + 10 ∧ a = 1 ∧ b = i - n - 7 ∧ u = 1 ∧ v = 0) ∨
    (n + 11 ≤ i ∧ i ≤ n + 13 ∧ a = i - n - 9 ∧ b = 4 ∧ u = 0 ∧ v = -1) ∨
    (n + 14 ≤ i ∧ a = 5 ∧ b = 3 ∧ u = -1 ∧ v = 0)) := by
  by_cases h0 : i ≤ n
  · exact ⟨_, _, _, _, (ite_eq_left h0), Or.inl (by omega)⟩
  by_cases h1 : i = n + 1
  · exact ⟨_, _, _, _, (ite_eq_right h0).trans (ite_eq_left h1), Or.inr (Or.inl (by omega))⟩
  by_cases h2 : i = n + 2
  · exact ⟨_, _, _, _, (ite_eq_right h0).trans ((ite_eq_right h1).trans (ite_eq_left h2)), Or.inr
      (Or.inr (Or.inl (by omega)))⟩
  by_cases h3 : i = n + 3
  · exact ⟨_, _, _, _, (ite_eq_right h0).trans ((ite_eq_right h1).trans ((ite_eq_right h2).trans
      (ite_eq_left h3))), Or.inr (Or.inr (Or.inr (Or.inl (by omega))))⟩
  by_cases h4 : i = n + 4
  · exact ⟨_, _, _, _, (ite_eq_right h0).trans ((ite_eq_right h1).trans ((ite_eq_right h2).trans
      ((ite_eq_right h3).trans (ite_eq_left h4)))), Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by
      omega)))))⟩
  by_cases h5 : i = n + 5
  · exact ⟨_, _, _, _, (ite_eq_right h0).trans ((ite_eq_right h1).trans ((ite_eq_right h2).trans
      ((ite_eq_right h3).trans ((ite_eq_right h4).trans (ite_eq_left h5))))), Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))⟩
  by_cases h6 : i = n + 6
  · exact ⟨_, _, _, _, (ite_eq_right h0).trans ((ite_eq_right h1).trans ((ite_eq_right h2).trans
      ((ite_eq_right h3).trans ((ite_eq_right h4).trans ((ite_eq_right h5).trans (ite_eq_left
      h6)))))), Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))⟩
  by_cases h7 : i = n + 7
  · exact ⟨_, _, _, _, (ite_eq_right h0).trans ((ite_eq_right h1).trans ((ite_eq_right h2).trans
      ((ite_eq_right h3).trans ((ite_eq_right h4).trans ((ite_eq_right h5).trans ((ite_eq_right
      h6).trans (ite_eq_left h7))))))), Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inl (by omega))))))))⟩
  by_cases h8 : i ≤ n + 10
  · exact ⟨_, _, _, _, (ite_eq_right h0).trans ((ite_eq_right h1).trans ((ite_eq_right h2).trans
      ((ite_eq_right h3).trans ((ite_eq_right h4).trans ((ite_eq_right h5).trans ((ite_eq_right
      h6).trans ((ite_eq_right h7).trans (ite_eq_left h8)))))))), Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))⟩
  by_cases h9 : i ≤ n + 13
  · exact ⟨_, _, _, _, (ite_eq_right h0).trans ((ite_eq_right h1).trans ((ite_eq_right h2).trans
      ((ite_eq_right h3).trans ((ite_eq_right h4).trans ((ite_eq_right h5).trans ((ite_eq_right
      h6).trans ((ite_eq_right h7).trans ((ite_eq_right h8).trans (ite_eq_left h9))))))))), Or.inr
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))⟩
  exact ⟨_, _, _, _, (ite_eq_right h0).trans ((ite_eq_right h1).trans ((ite_eq_right h2).trans
      ((ite_eq_right h3).trans ((ite_eq_right h4).trans ((ite_eq_right h5).trans ((ite_eq_right
      h6).trans ((ite_eq_right h7).trans ((ite_eq_right h8).trans (ite_eq_right h9))))))))), Or.inr
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ((by omega)))))))))))⟩

theorem e0_spec (n j : ℕ) : (j ≤ n ∧ e0 n j = j) ∨ (j = n + 1 ∧ e0 n j = n + 2) ∨
    (j = n + 2 ∧ e0 n j = n + 5) ∨ (j = n + 3 ∧ e0 n j = n + 7) ∨
    (n + 4 ≤ j ∧ e0 n j = j + 4) := by
  unfold e0; split_ifs <;> omega

theorem tl_spec (n L i : ℕ) : ∃ a b u v : ℤ, tl n L i = ((a, b), (u, v)) ∧
    ((i ≤ n ∧ a = -i ∧ b = 1 ∧ u = 0 ∧ v = 1) ∨ (i = n + 1 ∧ a = -n ∧ b = 1 ∧ u = -1 ∧ v = 0) ∨
    (n + 2 ≤ i ∧ i ≤ 2 * n + 2 ∧ a = i - 2 * n - 2 ∧ b = 1 ∧ u = 0 ∧ v = -1) ∨
    (i = 2 * n + 3 ∧ a = 1 ∧ b = 1 ∧ u = 0 ∧ v = -1) ∨
    (2 * n + 4 ≤ i ∧ i ≤ 2 * n + 6 ∧ a = 1 ∧ b = i - 2 * n - 3 ∧ u = 1 ∧ v = 0) ∨
    (2 * n + 7 ≤ i ∧ i ≤ 2 * n + 9 + L ∧ a = i - 2 * n - 5 ∧ b = 4 ∧ u = 0 ∧ v = -1) ∨
    (2 * n + 10 + L ≤ i ∧ a = 5 + L ∧ b = 3 ∧ u = -1 ∧ v = 0)) := by
  by_cases h0 : i ≤ n
  · exact ⟨_, _, _, _, (ite_eq_left h0), Or.inl (by omega)⟩
  by_cases h1 : i = n + 1
  · exact ⟨_, _, _, _, (ite_eq_right h0).trans (ite_eq_left h1), Or.inr (Or.inl (by omega))⟩
  by_cases h2 : i ≤ 2 * n + 2
  · exact ⟨_, _, _, _, (ite_eq_right h0).trans ((ite_eq_right h1).trans (ite_eq_left h2)), Or.inr
      (Or.inr (Or.inl (by omega)))⟩
  by_cases h3 : i = 2 * n + 3
  · exact ⟨_, _, _, _, (ite_eq_right h0).trans ((ite_eq_right h1).trans ((ite_eq_right h2).trans
      (ite_eq_left h3))), Or.inr (Or.inr (Or.inr (Or.inl (by omega))))⟩
  by_cases h4 : i ≤ 2 * n + 6
  · exact ⟨_, _, _, _, (ite_eq_right h0).trans ((ite_eq_right h1).trans ((ite_eq_right h2).trans
      ((ite_eq_right h3).trans (ite_eq_left h4)))), Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by
      omega)))))⟩
  by_cases h5 : i ≤ 2 * n + 9 + L
  · exact ⟨_, _, _, _, (ite_eq_right h0).trans ((ite_eq_right h1).trans ((ite_eq_right h2).trans
      ((ite_eq_right h3).trans ((ite_eq_right h4).trans (ite_eq_left h5))))), Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))⟩
  exact ⟨_, _, _, _, (ite_eq_right h0).trans ((ite_eq_right h1).trans ((ite_eq_right h2).trans
      ((ite_eq_right h3).trans ((ite_eq_right h4).trans (ite_eq_right h5))))), Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inr (Or.inr ((by omega)))))))⟩

theorem st1_spec (n i : ℕ) : ∃ a b u v : ℤ, st1 n i = ((a, b), (u, v)) ∧
    ((i = 0 ∧ a = 0 ∧ b = 3 ∧ u = 0 ∧ v = -1) ∨ (i = 1 ∧ a = 1 ∧ b = 2 ∧ u = -1 ∧ v = 0) ∨
    (2 ≤ i ∧ i ≤ 2 * n + 4 ∧ a ≤ 0 ∧ b = 1) ∨ (i = 2 * n + 5 ∧ a = 1 ∧ b = 1 ∧ u = 0 ∧ v = -1) ∨
    (2 * n + 6 ≤ i ∧ i ≤ 2 * n + 8 ∧ a = 1 ∧ b = i - 2 * n - 5 ∧ u = 1 ∧ v = 0) ∨
    (2 * n + 9 ≤ i ∧ i ≤ 2 * n + 11 ∧ a = i - 2 * n - 7 ∧ b = 4 ∧ u = 0 ∧ v = -1) ∨
    (2 * n + 12 ≤ i ∧ a = 5 ∧ b = 3 ∧ u = -1 ∧ v = 0)) := by
  by_cases h0 : i = 0
  · exact ⟨_, _, _, _, ite_eq_left h0, Or.inl (by omega)⟩
  by_cases h1 : i = 1
  · exact ⟨_, _, _, _, (ite_eq_right h0).trans (ite_eq_left h1), Or.inr (Or.inl (by omega))⟩
  obtain ⟨a, b, u, v, h, h'⟩ := tl_spec n 0 (i - 2)
  refine ⟨a, b, u, v, ((ite_eq_right h0).trans (ite_eq_right h1)).trans h, ?_⟩
  rcases h' with h' | h' | h' | h' | h' | h' | h'
  · exact Or.inr (Or.inr (Or.inl (by omega)))
  · exact Or.inr (Or.inr (Or.inl (by omega)))
  · exact Or.inr (Or.inr (Or.inl (by omega)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (by omega))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ((by omega)))))))

theorem st2_spec (n i : ℕ) : ∃ a b u v : ℤ, st2 n i = ((a, b), (u, v)) ∧
    ((i = 0 ∧ a = 0 ∧ b = 2 ∧ u = -1 ∧ v = 0) ∨ (1 ≤ i ∧ i ≤ n ∧ a = -i ∧ b = 1 ∧ u = 0 ∧ v = 1) ∨
    (i = n + 1 ∧ a = -n ∧ b = 1 ∧ u = -1 ∧ v = 0) ∨
    (n + 2 ≤ i ∧ i ≤ 2 * n + 2 ∧ a = i - 2 * n - 2 ∧ b = 1 ∧ u = 0 ∧ v = -1) ∨
    (i = 2 * n + 3 ∧ a = 1 ∧ b = 1 ∧ u = 0 ∧ v = -1) ∨
    (2 * n + 4 ≤ i ∧ i ≤ 2 * n + 6 ∧ a = 1 ∧ b = i - 2 * n - 3 ∧ u = 1 ∧ v = 0) ∨
    (2 * n + 7 ≤ i ∧ i ≤ 2 * n + 10 ∧ a = i - 2 * n - 5 ∧ b = 4 ∧ u = 0 ∧ v = -1) ∨
    (2 * n + 11 ≤ i ∧ a = 6 ∧ b = 3 ∧ u = -1 ∧ v = 0)) := by
  by_cases h0 : i = 0
  · exact ⟨_, _, _, _, ite_eq_left h0, Or.inl (by omega)⟩
  obtain ⟨a, b, u, v, h, h'⟩ := tl_spec n 1 i
  refine ⟨a, b, u, v, (ite_eq_right h0).trans h, ?_⟩
  rcases h' with h' | h' | h' | h' | h' | h' | h'
  · exact Or.inr (Or.inl (by omega))
  · exact Or.inr (Or.inr (Or.inl (by omega)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (by omega))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ((by omega))))))))

theorem e2_spec (n j : ℕ) : (j = 0 ∧ e2 n j = 0) ∨ (j = 1 ∧ e2 n j = 2 * n + 1) ∨
    (j = 2 ∧ e2 n j = 2 * n + 2) ∨ (3 ≤ j ∧ e2 n j = 2 * n + 1 + j) := by
  unfold e2; split_ifs <;> omega

theorem e1_spec (n j : ℕ) : (j = 0 ∧ e1 n j = 0) ∨ (1 ≤ j ∧ e1 n j = 2 * n + 6 + j) := by
  unfold e1; split_ifs <;> omega

/-- `st0` is the contour of the start shape without `(-n, 1)`. -/
theorem st0_step (hn : 3 ≤ n) (hi : i < n + 14) :
    fwd (Sh n 0 2 0 0) (st0 n i) = st0 n (i + 1) := by
  obtain ⟨a, b, u, v, h, hc⟩ := st0_spec n i
  obtain ⟨a', b', u', v', h', hc'⟩ := st0_spec n (i + 1)
  have no : ∀ x y : ℤ, ((y = 1 ∧ -n < x ∧ x ≤ 1) ∨ (x = 1 ∧ 0 ≤ y) ∨ y = 4 ∨ 5 ≤ x ∨
      (x = 2 ∧ -1 ≤ y ∧ y ≤ 0)) → (x, y) ∉ Sh n 0 2 0 0 := by
    intro x y h1 h2; rw [mem_Sh] at h2; omega
  rw [h, h']
  rcases hc with ⟨h1, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨h1, h2, rfl, rfl, rfl, rfl⟩ |
    ⟨h1, h2, rfl, rfl, rfl, rfl⟩ | ⟨h1, rfl, rfl, rfl, rfl⟩
  · rcases Nat.lt_or_ge i n with h2 | h2
    · exact (fwd_down2 (no _ _ (by omega)) (mem_floor (by omega))).trans
        (mk4 (by omega) (by omega) (by omega) (by omega))
    · exact (fwd_down3 (no _ _ (by omega)) (no _ _ (by omega))).trans
        (mk4 (by omega) (by omega) (by omega) (by omega))
  · exact (fwd_left1 (mem_pitL (by omega))).trans
      (mk4 (by omega) (by omega) (by omega) (by omega))
  · exact (fwd_down3 (no _ _ (by omega)) (no _ _ (by omega))).trans
      (mk4 (by omega) (by omega) (by omega) (by omega))
  · exact (fwd_left1 (mem_pitB (by omega))).trans
      (mk4 (by omega) (by omega) (by omega) (by omega))
  · exact (fwd_down1 (mem_right (by omega))).trans
      (mk4 (by omega) (by omega) (by omega) (by omega))
  · exact (fwd_right2 (no _ _ (by omega)) (mem_right (by omega))).trans
      (mk4 (by omega) (by omega) (by omega) (by omega))
  · exact (fwd_right1 (mem_col (by omega))).trans
      (mk4 (by omega) (by omega) (by omega) (by omega))
  · exact (fwd_up3 (no _ _ (by omega)) (no _ _ (by omega))).trans
      (mk4 (by omega) (by omega) (by omega) (by omega))
  · rcases Nat.lt_or_ge i (n + 9) with h3 | h3
    · exact (fwd_right2 (no _ _ (by omega)) (mem_col (by omega))).trans
        (mk4 (by omega) (by omega) (by omega) (by omega))
    rcases Nat.lt_or_ge i (n + 10) with h4 | h4
    · exact (fwd_right2 (no _ _ (by omega)) (mem_line (by omega))).trans
        (mk4 (by omega) (by omega) (by omega) (by omega))
    · exact (fwd_right3 (no _ _ (by omega)) (no _ _ (by omega))).trans
        (mk4 (by omega) (by omega) (by omega) (by omega))
  · rcases Nat.lt_or_ge i (n + 13) with h3 | h3
    · exact (fwd_down2 (no _ _ (by omega)) (mem_line (by omega))).trans
        (mk4 (by omega) (by omega) (by omega) (by omega))
    · exact (fwd_down3 (no _ _ (by omega)) (no _ _ (by omega))).trans
        (mk4 (by omega) (by omega) (by omega) (by omega))
  · omega

/-- `tl` follows the contour of the shape with the parked module. -/
theorem tl_step {h : ℤ} (hn : 3 ≤ n) (hL : L ≤ 1) (hh : h = 0 ∨ h = 1) (h0 : 1 ≤ h + i)
    (hi : i < 2 * n + 10 + L) :
    fwd (Sh n 0 h 1 L) (tl n L i) = tl n L (i + 1) := by
  obtain ⟨a, b, u, v, e, hc⟩ := tl_spec n L i
  obtain ⟨a', b', u', v', e', hc'⟩ := tl_spec n L (i + 1)
  have no : ∀ x y : ℤ, ((y = 1 ∧ -n ≤ x ∧ x ≤ 1) ∨ (x = 1 ∧ 1 ≤ y) ∨ y = 4 ∨ 5 + (L : ℤ) ≤ x) →
      (x, y) ∉ Sh n 0 h 1 L := by
    intro x y h1 h2; rw [mem_Sh] at h2; omega
  rw [e, e']
  rcases hc with ⟨h1, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨h1, h2, rfl, rfl, rfl,
      rfl⟩ |
    ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨h1, h2, rfl, rfl, rfl, rfl⟩ | ⟨h1, h2, rfl, rfl, rfl, rfl⟩ |
    ⟨h1, rfl, rfl, rfl, rfl⟩
  · rcases Nat.lt_or_ge i n with h2 | h2
    · exact (fwd_up2 (no _ _ (by omega)) (mem_ceil (by omega))).trans
        (mk4 (by omega) (by omega) (by omega) (by omega))
    · exact (fwd_up1 (mem_wall (by omega))).trans
        (mk4 (by omega) (by omega) (by omega) (by omega))
  · exact (fwd_left1 (mem_floor (by omega))).trans
      (mk4 (by omega) (by omega) (by omega) (by omega))
  · rcases Nat.lt_or_ge i (2 * n + 2) with h3 | h3
    · exact (fwd_down2 (no _ _ (by omega)) (mem_floor (by omega))).trans
        (mk4 (by omega) (by omega) (by omega) (by omega))
    · exact (fwd_down2 (no _ _ (by omega)) (mem_gate (by omega))).trans
        (mk4 (by omega) (by omega) (by omega) (by omega))
  · exact (fwd_down1 (mem_col (by omega))).trans
      (mk4 (by omega) (by omega) (by omega) (by omega))
  · rcases Nat.lt_or_ge i (2 * n + 5) with h3 | h3
    · exact (fwd_right2 (no _ _ (by omega)) (mem_col (by omega))).trans
        (mk4 (by omega) (by omega) (by omega) (by omega))
    rcases Nat.lt_or_ge i (2 * n + 6) with h4 | h4
    · exact (fwd_right2 (no _ _ (by omega)) (mem_line (by omega))).trans
        (mk4 (by omega) (by omega) (by omega) (by omega))
    · exact (fwd_right3 (no _ _ (by omega)) (no _ _ (by omega))).trans
        (mk4 (by omega) (by omega) (by omega) (by omega))
  · rcases Nat.lt_or_ge i (2 * n + 9 + L) with h3 | h3
    · exact (fwd_down2 (no _ _ (by omega)) (mem_line (by omega))).trans
        (mk4 (by omega) (by omega) (by omega) (by omega))
    · exact (fwd_down3 (no _ _ (by omega)) (no _ _ (by omega))).trans
        (mk4 (by omega) (by omega) (by omega) (by omega))
  · omega

end Contours

/-! ## The three walks -/

theorem mem_swept {x y a b a' b' u v : ℤ} : (x, y) ∈ mvSwept (a, b) (a', b') (u, v) ↔
    (x = a ∧ y = b) ∨ (x = a' ∧ y = b') ∨
      (¬ ((a' = a + 1 ∧ b' = b) ∨ (a' = a ∧ b' = b + 1) ∨ (a' = a - 1 ∧ b' = b) ∨
        (a' = a ∧ b' = b - 1)) ∧ x = a' - u ∧ y = b' - v) := by
  change _ ∨ _ ∨ (_ ∧ _) ↔ _
  rw [adj_iff]
  simp only [Prod.mk.injEq, Prod.mk_sub_mk]

theorem mem_supp {x y a b a' b' u v : ℤ} : (x, y) ∈ mvSupp (a, b) (a', b') (u, v) ↔
    (x = a + u ∧ y = b + v) ∨
      (((a' = a + 1 ∧ b' = b) ∨ (a' = a ∧ b' = b + 1) ∨ (a' = a - 1 ∧ b' = b) ∨
        (a' = a ∧ b' = b - 1)) ∧ x = a' + u ∧ y = b' + v) := by
  change _ ∨ (_ ∧ _) ↔ _
  rw [adj_iff]
  simp only [Prod.mk.injEq, Prod.mk_add_mk]

/-- The walk of the module `(-n, 1)`: through the corridor into the gate, where it is parked. -/
def act0 (n : ℕ) : Act := ⟨.park, n + 1, fun j => (st0 n (e0 n j)).1, fun j => (st0 n (e0 n j)).2⟩

/-- The walk of the module `(0, 3)`, straight to the line. -/
def act1 (n : ℕ) : Act := ⟨.go, 6, fun j => (st1 n (e1 n j)).1, fun j => (st1 n (e1 n j)).2⟩

/-- The walk of the module `(0, 2)`, which is parked on the first parked module. -/
def act2 (n : ℕ) : Act := ⟨.park, 3, fun j => (st2 n (e2 n j)).1, fun j => (st2 n (e2 n j)).2⟩

section Walks
variable {n : ℕ}

/-- The first walk, cell by cell. -/
theorem w0_spec (n j : ℕ) : ∃ a b u v : ℤ, st0 n (e0 n j) = ((a, b), (u, v)) ∧
    ((j ≤ n ∧ a = j - n ∧ b = 1 ∧ u = 0 ∧ v = -1) ∨ (j = n + 1 ∧ a = 1 ∧ b = 0 ∧ u = 0 ∧ v = -1) ∨
    (j = n + 2 ∧ a = 2 ∧ b = -1 ∧ u = 1 ∧ v = 0) ∨ (j = n + 3 ∧ a = 2 ∧ b = 0 ∧ u = 0 ∧ v = 1) ∨
    (n + 4 ≤ j ∧ j ≤ n + 6 ∧ a = 1 ∧ b = j - n - 3 ∧ u = 1 ∧ v = 0) ∨
    (n + 7 ≤ j ∧ j ≤ n + 9 ∧ a = j - n - 5 ∧ b = 4 ∧ u = 0 ∧ v = -1) ∨
    (n + 10 ≤ j ∧ a = 5 ∧ b = 3 ∧ u = -1 ∧ v = 0)) := by
  obtain ⟨a, b, u, v, h, h'⟩ := st0_spec n (e0 n j)
  refine ⟨a, b, u, v, h, ?_⟩
  rcases e0_spec n j with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h2] at h'
  · exact Or.inl (by omega)
  · exact Or.inr (Or.inl (by omega))
  · exact Or.inr (Or.inr (Or.inl (by omega)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (by omega))))
  · refine Or.inr (Or.inr (Or.inr (Or.inr ?_)))
    rcases Nat.lt_or_ge (n + 6) j with h3 | h3
    · rcases Nat.lt_or_ge (n + 9) j with h4 | h4
      · exact Or.inr (Or.inr (by omega))
      · exact Or.inr (Or.inl (by omega))
    · exact Or.inl (by omega)

/-- The second walk, cell by cell. -/
theorem w1_spec (n j : ℕ) : ∃ a b u v : ℤ, st1 n (e1 n j) = ((a, b), (u, v)) ∧
    ((j = 0 ∧ a = 0 ∧ b = 3 ∧ u = 0 ∧ v = -1) ∨
    (1 ≤ j ∧ j ≤ 2 ∧ a = 1 ∧ b = j + 1 ∧ u = 1 ∧ v = 0) ∨
    (3 ≤ j ∧ j ≤ 5 ∧ a = j - 1 ∧ b = 4 ∧ u = 0 ∧ v = -1) ∨
    (6 ≤ j ∧ a = 5 ∧ b = 3 ∧ u = -1 ∧ v = 0)) := by
  obtain ⟨a, b, u, v, h, h'⟩ := st1_spec n (e1 n j)
  refine ⟨a, b, u, v, h, ?_⟩
  rcases e1_spec n j with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h2] at h'
  · exact Or.inl (by omega)
  · rcases Nat.lt_or_ge 2 j with h3 | h3
    · rcases Nat.lt_or_ge 5 j with h4 | h4
      · exact Or.inr (Or.inr (Or.inr (by omega)))
      · exact Or.inr (Or.inr (Or.inl (by omega)))
    · exact Or.inr (Or.inl (by omega))

/-- The third walk, cell by cell. -/
theorem w2_spec (hn : 3 ≤ n) (j : ℕ) : ∃ a b u v : ℤ, st2 n (e2 n j) = ((a, b), (u, v)) ∧
    ((j = 0 ∧ a = 0 ∧ b = 2 ∧ u = -1 ∧ v = 0) ∨
    (1 ≤ j ∧ j ≤ 2 ∧ a = j - 2 ∧ b = 1 ∧ u = 0 ∧ v = -1) ∨
    (3 ≤ j ∧ j ≤ 5 ∧ a = 1 ∧ b = j - 2 ∧ u = 1 ∧ v = 0) ∨
    (6 ≤ j ∧ j ≤ 9 ∧ a = j - 4 ∧ b = 4 ∧ u = 0 ∧ v = -1) ∨
    (10 ≤ j ∧ a = 6 ∧ b = 3 ∧ u = -1 ∧ v = 0)) := by
  obtain ⟨a, b, u, v, h, h'⟩ := st2_spec n (e2 n j)
  refine ⟨a, b, u, v, h, ?_⟩
  rcases e2_spec n j with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h2] at h'
  · exact Or.inl (by omega)
  · exact Or.inr (Or.inl (by omega))
  · exact Or.inr (Or.inl (by omega))
  · rcases Nat.lt_or_ge 5 j with h3 | h3
    · rcases Nat.lt_or_ge 9 j with h4 | h4
      · exact Or.inr (Or.inr (Or.inr (Or.inr (by omega))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (by omega))))
    · exact Or.inr (Or.inr (Or.inl (by omega)))

/-- The first `n + 1` moves sweep and use cells of height at most 1, move `j` right of `j - n`. -/
theorem w0_low {j : ℕ} (hj : j ≤ n) {x y : ℤ} :
    ((x, y) ∈ (act0 n).swept j → y ≤ 1) ∧ ((x, y) ∈ (act0 n).supp j → y ≤ 1) := by
  obtain ⟨a, b, u, v, h, h'⟩ := w0_spec n j
  obtain ⟨a', b', u', v', k, k'⟩ := w0_spec n (j + 1)
  change ((x, y) ∈ mvSwept (st0 n (e0 n j)).1 (st0 n (e0 n (j + 1))).1 (st0 n (e0 n j)).2 → _) ∧
    ((x, y) ∈ mvSupp (st0 n (e0 n j)).1 (st0 n (e0 n (j + 1))).1 (st0 n (e0 n j)).2 → _)
  rw [h, k, mem_swept, mem_supp]
  constructor <;> intro hp <;> omega

/-- All moves of `act1` sweep and use cells of height at least 2. -/
theorem w1_high {j : ℕ} (hj : j < 6) {x y : ℤ} :
    ((x, y) ∈ (act1 n).swept j → 2 ≤ y) ∧ ((x, y) ∈ (act1 n).supp j → 2 ≤ y) := by
  obtain ⟨a, b, u, v, h, h'⟩ := w1_spec n j
  obtain ⟨a', b', u', v', k, k'⟩ := w1_spec n (j + 1)
  change ((x, y) ∈ mvSwept (st1 n (e1 n j)).1 (st1 n (e1 n (j + 1))).1 (st1 n (e1 n j)).2 → _) ∧
    ((x, y) ∈ mvSupp (st1 n (e1 n j)).1 (st1 n (e1 n (j + 1))).1 (st1 n (e1 n j)).2 → _)
  rw [h, k, mem_swept, mem_supp]
  constructor <;> intro hp <;> omega

/-- The part of the walk in the corridor: move `j` stays left of the later moves. -/
theorem w0_sweep_lo {j : ℕ} (hj : j < n) {x y : ℤ}
    (hp : (x, y) ∈ mvSwept (st0 n (e0 n j)).1 (st0 n (e0 n (j + 1))).1 (st0 n (e0 n j)).2) :
    x ≤ j + 1 - n ∧ x ≤ 0 := by
  obtain ⟨a, b, u, v, h, h'⟩ := w0_spec n j
  obtain ⟨a', b', u', v', k, k'⟩ := w0_spec n (j + 1)
  rw [h, k, mem_swept] at hp
  have h1 : a = j - n ∧ b = 1 ∧ u = 0 ∧ v = -1 := by omega
  have h2 : a' = j + 1 - n ∧ b' = 1 := by omega
  clear h' k' h k
  omega

theorem w0_sweep_hi {i : ℕ} {x y : ℤ}
    (hp : (x, y) ∈ mvSwept (st0 n (e0 n i)).1 (st0 n (e0 n (i + 1))).1 (st0 n (e0 n i)).2) :
    (i : ℤ) - n ≤ x ∨ 1 ≤ x := by
  obtain ⟨a, b, u, v, h, h'⟩ := w0_spec n i
  obtain ⟨a', b', u', v', k, k'⟩ := w0_spec n (i + 1)
  rw [h, k, mem_swept] at hp
  clear h k
  rcases h' with h' | h' | h' | h' | h' | h' | h' <;>
    rcases k' with k' | k' | k' | k' | k' | k' | k' <;> omega

theorem w1_sweep {j : ℕ} {x y : ℤ}
    (hp : (x, y) ∈ mvSwept (st1 n (e1 n j)).1 (st1 n (e1 n (j + 1))).1 (st1 n (e1 n j)).2) :
    (j ≤ 1 → x ≤ 1) ∧ (4 ≤ j → 3 ≤ x) := by
  obtain ⟨a, b, u, v, h, h'⟩ := w1_spec n j
  obtain ⟨a', b', u', v', k, k'⟩ := w1_spec n (j + 1)
  rw [h, k, mem_swept] at hp
  clear h k
  rcases h' with h' | h' | h' | h' <;> rcases k' with k' | k' | k' | k' <;>
    constructor <;> intro hj <;> omega

theorem w2_sweep (hn : 3 ≤ n) {j : ℕ} {x y : ℤ}
    (hp : (x, y) ∈ mvSwept (st2 n (e2 n j)).1 (st2 n (e2 n (j + 1))).1 (st2 n (e2 n j)).2) :
    (j ≤ 1 → x ≤ 0) ∧ (4 ≤ j → 1 ≤ x) := by
  obtain ⟨a, b, u, v, h, h'⟩ := w2_spec hn j
  obtain ⟨a', b', u', v', k, k'⟩ := w2_spec hn (j + 1)
  rw [h, k, mem_swept] at hp
  clear h k
  rcases h' with h' | h' | h' | h' | h' <;> rcases k' with k' | k' | k' | k' | k' <;>
    constructor <;> intro hj <;> omega

/-- The support on which a rotation arrives. -/
theorem arrival_rot {c d : ℕ → Cell} {i : ℕ} (h : ¬ grid.Adj (c i) (c (i + 1))) :
    arrival c d i = c i + d i := by
  unfold arrival; exact ite_eq_right h

/-- A cell that touches the parked module `(1, 0)`. -/
theorem near_gate {a b : ℤ} {v : Cell} {z : ℤ} (hv : v ∈ unit4)
    (h : ((a, b) : Cell) + v ∈ {p : Cell | p = (1, 0) ∧ z = 1} ∨
      ((a, b) : Cell) + rot90 v ∈ {p : Cell | p = (1, 0) ∧ z = 1}) :
    z = 1 ∧ ((a = 0 ∧ b = 0) ∨ (a = 2 ∧ b = 0) ∨ (a = 1 ∧ b = 1) ∨ (a = 1 ∧ b = -1)) := by
  simp only [unit4, Set.mem_insert_iff, Set.mem_singleton_iff] at hv
  simp only [Set.mem_ofPred_eq] at h
  rcases hv with rfl | rfl | rfl | rfl <;>
    simp only [rot90, Prod.mk_add_mk, Prod.mk.injEq] at h <;> omega

theorem route0 (hn : 3 ≤ n) : Route (4, 3) (K n 1 2 0 0) ((1 - (n : ℤ), 1), (-1, 0)) (-(n : ℤ), 1)
    (n + 10) (act0 n).c (act0 n).d := by
  refine route_mk (T := Sh n 0 2 0 0) (M := n + 14) (st := st0 n) (e := e0 n)
    (s₁ := ((1 - (n : ℤ), 1), (0, -1))) (del_a (by omega)) ?_ (fwd_left1 (mem_floor (by omega))) ?_
        ?_
    ?_ ?_ (fun i hi => st0_step hn hi) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simp only [sup, Prod.mk_add_mk, Prod.mk.injEq]; omega
  · intro h; have := congrArg Prod.snd h; norm_num [sup] at this
  · intro h; have := congrArg Prod.fst h; dsimp only at this; omega
  · obtain ⟨a, b, u, v, h, h'⟩ := st0_spec n 0
    rw [h]
    refine (bwd_down2 (fun hc => ?_) (mem_floor (by omega))).trans
      (mk4 (by omega) (by omega) (by omega) (by omega))
    rw [mem_Sh] at hc; omega
  · obtain ⟨a, b, u, v, h, h'⟩ := st0_spec n 0
    rw [h]; exact Prod.ext (by dsimp only; omega) (by dsimp only; omega)
  · obtain ⟨a, b, u, v, h, h'⟩ := st0_spec n (n + 14)
    rw [h]; exact Prod.ext (by change a = 4 + ((0 : ℕ) : ℤ) + 1; omega) (by change b = 3; omega)
  · intro i hi hg
    obtain ⟨a, b, u, v, h, h'⟩ := st0_spec n i
    rw [h] at hg
    have h1 : a = 4 + ((0 : ℕ) : ℤ) + 1 := congrArg Prod.fst hg
    have h2 : b = 3 := congrArg Prod.snd hg
    omega
  · rcases e0_spec n 0 with h | h | h | h | h <;> omega
  · rcases e0_spec n (n + 10) with h | h | h | h | h <;> omega
  · intro j hj; rcases e0_spec n j with h | h | h | h | h <;> omega
  · intro j hj; rcases e0_spec n j with h | h | h | h | h <;> omega
  · intro j hj i h1 h2 hg
    obtain ⟨a, b, u, v, h, h'⟩ := st0_spec n i
    obtain ⟨a', b', u', v', k, k'⟩ := w0_spec n j
    rw [h, k] at hg
    obtain ⟨h3, h4⟩ := Prod.mk.inj hg
    rcases e0_spec n j with ⟨h5, h6⟩ | ⟨h5, h6⟩ | ⟨h5, h6⟩ | ⟨h5, h6⟩ | ⟨h5, h6⟩ <;>
    rcases h' with h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' <;> omega
  · intro j hj
    obtain ⟨a, b, u, v, h, h'⟩ := st0_spec n (e0 n j + 1)
    obtain ⟨a', b', u', v', k, k'⟩ := w0_spec n (j + 1)
    rw [h, k]
    refine Prod.ext ?_ ?_ <;> dsimp only <;>
    rcases e0_spec n j with ⟨h5, h6⟩ | ⟨h5, h6⟩ | ⟨h5, h6⟩ | ⟨h5, h6⟩ | ⟨h5, h6⟩ <;> omega

theorem route1 (hn : 3 ≤ n) : Route (4, 3) (K n 0 2 1 0) ((1, 3), (-1, 0)) (0, 3)
    6 (act1 n).c (act1 n).d := by
  have hT : (K n 0 2 1 0).S \ {(0, 3)} = Sh n 0 1 1 (0 : ℕ) := by
    have := del_top (n := n) (a := 0) (z := 1) (L := (0 : ℕ)) (h := 1) (by omega) (by omega)
    norm_num at this ⊢; exact this
  refine route_mk (M := 2 * n + 12) (st := st1 n) (e := e1 n)
    (s₁ := ((1, 2), (-1, 0))) hT (by simp [sup])
    ((fwd_left2 (fun hc => ?_) (mem_end (by omega))).trans (mk4 rfl (by omega) rfl rfl)) ?_ ?_
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [mem_Sh] at hc; omega
  · intro h; have := congrArg Prod.snd h; norm_num [sup] at this
  · intro h; have := congrArg Prod.fst h; norm_num at this
  · refine (bwd_left3 (fun hc => ?_) (fun hc => ?_)).trans
      (mk4 (by omega) (by omega) (by omega) (by omega)) <;> rw [mem_Sh] at hc <;> omega
  · rfl
  · rintro (_ | _ | i) hi
    · refine (fwd_down3 (fun hc => ?_) (fun hc => ?_)).trans
        (mk4 (by omega) (by omega) (by omega) (by omega)) <;> rw [mem_Sh] at hc <;> omega
    · refine (fwd_left3 (fun hc => ?_) (fun hc => ?_)).trans
        (mk4 (by omega) (by omega) (by omega) (by omega)) <;> rw [mem_Sh] at hc <;> omega
    · exact tl_step (L := 0) hn (by omega) (Or.inr rfl) (by omega) (by omega)
  · obtain ⟨a, b, u, v, h, h'⟩ := st1_spec n (2 * n + 12)
    rw [h]; exact Prod.ext (by change a = 4 + ((0 : ℕ) : ℤ) + 1; omega) (by change b = 3; omega)
  · intro i hi hg
    obtain ⟨a, b, u, v, h, h'⟩ := st1_spec n i
    rw [h] at hg
    have h1 : a = 4 + ((0 : ℕ) : ℤ) + 1 := congrArg Prod.fst hg
    have h2 : b = 3 := congrArg Prod.snd hg
    omega
  · rfl
  · rcases e1_spec n 6 with h | h <;> omega
  · intro j hj; rcases e1_spec n j with h | h <;> omega
  · intro j hj; rcases e1_spec n j with h | h <;> omega
  · intro j hj i h1 h2 hg
    obtain ⟨a, b, u, v, h, h'⟩ := st1_spec n i
    obtain ⟨a', b', u', v', k, k'⟩ := w1_spec n j
    rw [h, k] at hg
    obtain ⟨h3, h4⟩ := Prod.mk.inj hg
    rcases e1_spec n j with ⟨h5, h6⟩ | ⟨h5, h6⟩ <;>
    rcases h' with h' | h' | h' | h' | h' | h' | h' <;> omega
  · intro j hj
    obtain ⟨a, b, u, v, h, h'⟩ := st1_spec n (e1 n j + 1)
    obtain ⟨a', b', u', v', k, k'⟩ := w1_spec n (j + 1)
    rw [h, k]
    refine Prod.ext ?_ ?_ <;> dsimp only <;>
    rcases e1_spec n j with ⟨h5, h6⟩ | ⟨h5, h6⟩ <;> omega

theorem route2 (hn : 3 ≤ n) : Route (4, 3) (K n 0 1 1 1) ((0, 1), (0, 1)) (0, 2)
    10 (act2 n).c (act2 n).d := by
  have hT : (K n 0 1 1 1).S \ {(0, 2)} = Sh n 0 0 1 (1 : ℕ) := by
    have := del_top (n := n) (a := 0) (z := 1) (L := (1 : ℕ)) (h := 0) (by omega) (by omega)
    norm_num at this ⊢; exact this
  refine route_mk (M := 2 * n + 11) (st := st2 n) (e := e2 n)
    (s₁ := ((-1, 1), (0, 1))) hT (by simp [sup])
    ((fwd_up2 (fun hc => ?_) (mem_ceil (by omega))).trans (mk4 (by omega) rfl rfl rfl)) ?_ ?_
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [mem_Sh] at hc; omega
  · intro h; have := congrArg Prod.fst h; norm_num [sup] at this
  · intro h; have := congrArg Prod.fst h; norm_num at this
  · refine (bwd_up3 (fun hc => ?_) (fun hc => ?_)).trans
      (mk4 (by omega) (by omega) (by omega) (by omega)) <;> rw [mem_Sh] at hc <;> omega
  · rfl
  · rintro (_ | i) hi
    · obtain ⟨a, b, u, v, h, h'⟩ := st2_spec n 1
      rw [h]
      refine (fwd_left3 (fun hc => ?_) (fun hc => ?_)).trans
        (mk4 (by omega) (by omega) (by omega) (by omega)) <;> rw [mem_Sh] at hc <;> omega
    · exact tl_step (L := 1) hn (by omega) (Or.inl rfl) (by omega) (by omega)
  · obtain ⟨a, b, u, v, h, h'⟩ := st2_spec n (2 * n + 11)
    rw [h]; exact Prod.ext (by change a = 4 + ((1 : ℕ) : ℤ) + 1; omega) (by change b = 3; omega)
  · intro i hi hg
    obtain ⟨a, b, u, v, h, h'⟩ := st2_spec n i
    rw [h] at hg
    have h1 : a = 4 + ((1 : ℕ) : ℤ) + 1 := congrArg Prod.fst hg
    have h2 : b = 3 := congrArg Prod.snd hg
    omega
  · rfl
  · rcases e2_spec n 10 with h | h | h | h <;> omega
  · intro j hj; rcases e2_spec n j with h | h | h | h <;> omega
  · intro j hj; rcases e2_spec n j with h | h | h | h <;> omega
  · intro j hj i h1 h2 hg
    obtain ⟨a, b, u, v, h, h'⟩ := st2_spec n i
    obtain ⟨a', b', u', v', k, k'⟩ := w2_spec hn j
    rw [h, k] at hg
    obtain ⟨h3, h4⟩ := Prod.mk.inj hg
    rcases e2_spec n j with ⟨h5, h6⟩ | ⟨h5, h6⟩ | ⟨h5, h6⟩ | ⟨h5, h6⟩ <;>
    rcases h' with h' | h' | h' | h' | h' | h' | h' | h' <;> omega
  · intro j hj
    obtain ⟨a, b, u, v, h, h'⟩ := st2_spec n (e2 n j + 1)
    obtain ⟨a', b', u', v', k, k'⟩ := w2_spec hn (j + 1)
    rw [h, k]
    refine Prod.ext ?_ ?_ <;> dsimp only <;>
    rcases e2_spec n j with ⟨h5, h6⟩ | ⟨h5, h6⟩ | ⟨h5, h6⟩ | ⟨h5, h6⟩ <;> omega

/-! ## The three rounds -/

theorem not_line {L : ℕ} {x y : ℤ} (h : x < 4) : ((x, y) : Cell) ∉ lineC (4, 3) L :=
  fun hc => absurd hc.2.1 (not_le.2 h)

/-- The first round: the long walk, parked in the gate. -/
theorem round0 (hn : 3 ≤ n) : Round (4, 3) (K n 1 2 0 0) (act0 n) (K n 0 2 1 0) := by
  have hT : (K n 1 2 0 0).S \ {(-(n : ℤ), 1)} = Sh n 0 2 0 (0 : ℕ) := del_a (by omega)
  have hm : Movable (4, 3) (K n 1 2 0 0) (-(n : ℤ), 1) :=
    ⟨mem_tooth (by omega), not_line (by omega), fun h => absurd h.2 (by norm_num),
      by rw [hT]; exact Sh_conn (by omega) (by omega)⟩
  obtain ⟨a, b, u, v, h, h'⟩ := w0_spec n n
  obtain ⟨a₁, b₁, u₁, v₁, k, k'⟩ := w0_spec n (n + 1)
  refine park_round (scan_start hn) ?_ (movable_not_releases hm tip_mem tip_line) hm (route0 hn) ?_
      ?_ ?_
  · simp only [sup, Prod.mk_add_mk, Prod.mk.injEq]; omega
  · refine ⟨by omega, Or.inl ⟨n + 4, by omega, by omega, ⟨(1, 1), ?_, ?_⟩, (0, 3), ?_, ?_⟩⟩
    · change _ ∈ mvSwept (st0 n (e0 n n)).1 (st0 n (e0 n (n + 1))).1 (st0 n (e0 n n)).2
      rw [h, k, mem_swept]; omega
    · obtain ⟨a₂, b₂, u₂, v₂, l, l'⟩ := w0_spec n (n + 4)
      refine Or.inl ?_
      change _ = (st0 n (e0 n (n + 4))).1
      rw [l]; exact Prod.ext (by dsimp only; omega) (by dsimp only; omega)
    · have hc : (⟨(K n 1 2 0 0).S \ {(-(n : ℤ), 1)}, (K n 1 2 0 0).Q, (K n 1 2 0 0).L⟩ : Cfg) =
          K n 0 2 0 0 := by rw [hT]; rfl
      unfold Partner
      rw [hc]
      obtain ⟨q, hq, hq'⟩ := scan_top (z := 0) hn (Or.inl rfl)
      have hd : (K n 0 2 0 0).S \ {(0, 3)} = Sh n 0 1 0 (0 : ℕ) := by
        have := del_top (n := n) (a := 0) (z := 0) (L := (0 : ℕ)) (h := 1) (by omega) (by omega)
        norm_num at this ⊢; exact this
      refine ⟨q, by rw [hq]; simp [sup], ⟨mem_end (by omega), not_line (by omega),
        fun h => absurd h.2 (by norm_num), ?_⟩, fun i hi => (hq' i hi).2.1⟩
      rw [hd]; exact Sh_conn (by omega) (by omega)
    · rw [arrival_rot (by
        rw [h, k, adj_iff]; omega)]
      intro he
      have he' : (st0 n (e0 n n)).1.2 + (st0 n (e0 n n)).2.2 = 3 := congrArg Prod.snd he
      rw [h] at he'
      dsimp only at he'
      omega
  · rintro j hj ⟨-, ⟨i, h1, h2, ⟨⟨x, y⟩, hp, hp'⟩, -⟩ | ⟨v, -, -, -, -, h3 | h3⟩⟩
    · have h4 := w0_sweep_lo hj hp
      have h5 := w0_sweep_hi hp'
      omega
    · exact absurd h3.2 (by norm_num)
    · exact absurd h3.2 (by norm_num)
  · change (⟨insert (st0 n (e0 n (n + 1))).1 ((K n 1 2 0 0).S \ {(st0 n (e0 n 0)).1}),
      insert (st0 n (e0 n (n + 1))).1 (K n 1 2 0 0).Q, 0⟩ : Cfg) = _
    obtain ⟨a₂, b₂, u₂, v₂, l, l'⟩ := w0_spec n 0
    have g1 : (st0 n (e0 n (n + 1))).1 = (1, 0) := by
      rw [k]; exact Prod.ext (by dsimp only; omega) (by dsimp only; omega)
    have g2 : (st0 n (e0 n 0)).1 = (-(n : ℤ), 1) := by
      rw [l]; exact Prod.ext (by dsimp only; omega) (by dsimp only; omega)
    have g3 : insert ((1 : ℤ), (0 : ℤ)) (K n 1 2 0 0).Q = (K n 0 2 1 0).Q := by
      ext p; simp [K]
    rw [g1, g2, hT, ins_z, g3]
    rfl

/-- The second round: the straight walk to the line. -/
theorem round1 (hn : 3 ≤ n) : Round (4, 3) (K n 0 2 1 0) (act1 n) (K n 0 1 1 1) := by
  have hT : (K n 0 2 1 0).S \ {(0, 3)} = Sh n 0 1 1 (0 : ℕ) := by
    have := del_top (n := n) (a := 0) (z := 1) (L := (0 : ℕ)) (h := 1) (by omega) (by omega)
    norm_num at this ⊢; exact this
  have hm : Movable (4, 3) (K n 0 2 1 0) (0, 3) :=
    ⟨mem_end (by omega), not_line (by omega), fun h => absurd (congrArg Prod.fst h.1) (by norm_num),
      by rw [hT]; exact Sh_conn (by omega) (by omega)⟩
  refine go_round' (scan_top hn (Or.inr rfl)) (by simp [sup]) (movable_not_releases hm tip_mem
      tip_line) hm
    (by omega) (route1 hn) ?_ ?_
  · rintro j ⟨h0, ⟨i, h1, h2, ⟨⟨x, y⟩, hp, hp'⟩, -⟩ | ⟨v, hv, -, -, -, h3⟩⟩
    · have h4 := (w1_sweep hp).1 (by omega)
      have h5 := (w1_sweep hp').2 (by omega)
      omega
    · obtain ⟨a₃, b₃, u₃, v₃, m, m'⟩ := w1_spec n (j + 1)
      change (st1 n (e1 n (j + 1))).1 + v ∈ _ ∨ (st1 n (e1 n (j + 1))).1 + rot90 v ∈ _ at h3
      rw [m] at h3
      have := near_gate hv h3
      omega
  · change (⟨insert (st1 n (e1 n 6)).1 ((K n 0 2 1 0).S \ {(st1 n (e1 n 0)).1}),
      (K n 0 2 1 0).Q, 0 + 1⟩ : Cfg) = _
    obtain ⟨a₂, b₂, u₂, v₂, l, l'⟩ := w1_spec n 0
    obtain ⟨a₃, b₃, u₃, v₃, m, m'⟩ := w1_spec n 6
    have g1 : (st1 n (e1 n 6)).1 = (5 + ((0 : ℕ) : ℤ), 3) := by
      rw [m]; exact Prod.ext (by dsimp only; omega) (by dsimp only; omega)
    have g2 : (st1 n (e1 n 0)).1 = (0, 3) := by
      rw [l]; exact Prod.ext (by dsimp only; omega) (by dsimp only; omega)
    rw [g1, g2, hT, ins_goal (by omega)]
    rfl

/-- The configuration after the third round. -/
def last (n : ℕ) : Cfg :=
  ⟨insert ((act2 n).c 3) ((K n 0 1 1 1).S \ {(act2 n).c 0}), insert ((act2 n).c 3) (K n 0 1 1 1).Q,
      1⟩

/-- The third round: a short walk into the mouth of the corridor. -/
theorem round2 (hn : 3 ≤ n) : Round (4, 3) (K n 0 1 1 1) (act2 n) (last n) := by
  have hT : (K n 0 1 1 1).S \ {(0, 2)} = Sh n 0 0 1 (1 : ℕ) := by
    have := del_top (n := n) (a := 0) (z := 1) (L := (1 : ℕ)) (h := 0) (by omega) (by omega)
    norm_num at this ⊢; exact this
  have hm : Movable (4, 3) (K n 0 1 1 1) (0, 2) :=
    ⟨mem_end (by omega), not_line (by omega), fun h => absurd (congrArg Prod.fst h.1) (by norm_num),
      by rw [hT]; exact Sh_conn (by omega) (by omega)⟩
  refine park_round (i := 2) (scan_end hn (by omega) (by omega) (Or.inr rfl)) (by simp [sup])
    (movable_not_releases hm tip_mem tip_line) hm (route2 hn) ?_ ?_ rfl
  · obtain ⟨a₃, b₃, u₃, v₃, m, m'⟩ := w2_spec hn 3
    have e : (st2 n (e2 n 3)).1 = (1, 1) := by
      rw [m]; exact Prod.ext (by dsimp only; omega) (by dsimp only; omega)
    have a1 : ((1 : ℤ), (1 : ℤ)) + (0, -1) = (1, 0) := by norm_num
    have a2 : ((1 : ℤ), (1 : ℤ)) + rot90 (0, -1) = (2, 1) := by norm_num [rot90]
    have a3 : ((1 : ℤ), (1 : ℤ)) + (0, -1) + rot90 (0, -1) = (2, 0) := by norm_num [rot90]
    refine ⟨by omega, Or.inr ⟨(0, -1), by simp [unit4], ?_, ?_, ?_, Or.inl ?_⟩⟩
    · change (st2 n (e2 n 3)).1 + (0, -1) ∈ _
      rw [e, hT, a1]; exact mem_gate (by omega)
    · change (st2 n (e2 n 3)).1 + rot90 (0, -1) ∈ _
      rw [e, hT, a2]; exact mem_col (by omega)
    · change (st2 n (e2 n 3)).1 + (0, -1) + rot90 (0, -1) ∉ _
      rw [e, hT, a3]
      intro hc
      have := mem_Sh.1 hc
      omega
    · change (st2 n (e2 n 3)).1 + (0, -1) ∈ _
      rw [e, a1]; exact ⟨rfl, rfl⟩
  · rintro j hj ⟨h0, ⟨i, h1, h2, ⟨⟨x, y⟩, hp, hp'⟩, -⟩ | ⟨v, hv, -, -, -, h3⟩⟩
    · have h4 := (w2_sweep hn hp).1 (by omega)
      have h5 := (w2_sweep hn hp').2 (by omega)
      omega
    · obtain ⟨a₃, b₃, u₃, v₃, m, m'⟩ := w2_spec hn (j + 1)
      change (st2 n (e2 n (j + 1))).1 + v ∈ _ ∨ (st2 n (e2 n (j + 1))).1 + rot90 v ∈ _ at h3
      rw [m] at h3
      have := near_gate hv h3
      omega

/-! ## The run, its charges and the conflict -/

/-- The configurations of the run. -/
def cfg (n : ℕ) : ℕ → Cfg
  | 0 => K n 1 2 0 0
  | 1 => K n 0 2 1 0
  | 2 => K n 0 1 1 1
  | _ + 3 => last n

/-- The actions of the run. -/
def act (n : ℕ) : ℕ → Act
  | 0 => act0 n
  | 1 => act1 n
  | _ + 2 => act2 n

theorem Sh_finite (n a h z L : ℤ) (hn : 3 ≤ n) (hL : 0 ≤ L) (hh : h ≤ 2) : (Sh n a h z L).Finite :=
    by
  refine (Finset.finite_toSet (Finset.Icc (-n - 1) (4 + L) ×ˢ Finset.Icc (-2 : ℤ) 3)).subset ?_
  rintro ⟨x, y⟩ hp
  rw [mem_Sh] at hp
  simp only [Finset.coe_product, Set.mem_prod, Finset.coe_Icc, Set.mem_Icc]
  omega

/-- Three rounds of the rule on the corridor with a gate. -/
theorem isRun (hn : 3 ≤ n) : IsRun (Sh n 1 2 0 0) (4, 3) 3 (cfg n) (act n) where
  conn := Sh_conn (by omega) le_rfl
  fin := Sh_finite _ _ _ _ _ (by omega) le_rfl le_rfl
  anchor := by
    refine ⟨mem_line (by omega), ?_⟩
    rintro ⟨x, y⟩ hp
    rw [mem_Sh] at hp
    dsimp only
    omega
  init := by
    have : {p : Cell | p = (1, 0) ∧ (0 : ℤ) = 1} = ∅ := by ext p; simp
    change (⟨_, {p : Cell | p = (1, 0) ∧ (0 : ℤ) = 1}, 0⟩ : Cfg) = _
    rw [this]; rfl
  round := by
    intro m hm
    obtain rfl | rfl | rfl : m = 0 ∨ m = 1 ∨ m = 2 := by omega
    · exact round0 hn
    · exact round1 hn
    · exact round2 hn

theorem charge_zero : charge (act n) 0 = 1 := by
  have h : localLag (act n) 0 = 0 := by
    refine Nat.le_zero.1 (csSup_le' ?_)
    rintro e ⟨i, j, j', hr, -⟩
    exact absurd hr.1 (Nat.not_lt_zero i)
  unfold charge
  rw [h, ite_eq_right (by change ¬ (Kind.park = Kind.plug); exact Kind.noConfusion)]

/-- The straight walk does not wait for the parked module. -/
theorem charge_one : charge (act n) 1 = 1 := by
  have h : localLag (act n) 1 = 0 := by
    refine Nat.le_zero.1 (csSup_le' ?_)
    rintro e ⟨i, j, j', hr, hj, hj', hc, -⟩
    obtain rfl : i = 0 := by have := hr.1; omega
    exfalso
    have hj : j ≤ n := Nat.lt_succ_iff.1 hj
    rcases hc with ⟨⟨x, y⟩, h1, h2 | h2⟩ | ⟨⟨x, y⟩, h1, h2⟩
    · have := (w0_low hj).1 h1; have := (w1_high hj').1 h2; omega
    · have := (w0_low hj).1 h1; have := (w1_high hj').2 h2; omega
    · have := (w0_low hj).2 h1; have := (w1_high hj').1 h2; omega
  unfold charge
  rw [h, ite_eq_right (by change ¬ (Kind.go = Kind.plug); exact Kind.noConfusion)]

/-- The third walk waits only for the straight walk, which has 6 moves. -/
theorem charge_two : charge (act n) 2 ≤ 7 := by
  have h : localLag (act n) 2 ≤ 6 := by
    refine csSup_le' ?_
    rintro e ⟨i, j, j', hr, hj, -, -, rfl⟩
    obtain rfl | rfl : i = 0 ∨ i = 1 := by have := hr.1; omega
    · exfalso
      rcases hr.2 with ⟨-, h⟩ | ⟨h, -⟩
      · exact absurd (h 1 (by omega) (by omega)) (by change ¬ (6 = 0); omega)
      · exact Kind.noConfusion h
    · change j < 6 at hj; omega
  unfold charge
  rw [ite_eq_right (by change ¬ (Kind.park = Kind.plug); exact Kind.noConfusion)]
  omega

/-- The first move of the third walk sweeps the cell `(0, 1)` at the mouth of the corridor, which
    the
first walk sweeps in its last move, move `n`. -/
theorem conflict (hn : 3 ≤ n) : Conflict (act n 0) (act n 2) n 0 := by
  obtain ⟨a, b, u, v, h, h'⟩ := w0_spec n n
  obtain ⟨a₁, b₁, u₁, v₁, k, k'⟩ := w0_spec n (n + 1)
  obtain ⟨a₂, b₂, u₂, v₂, l, l'⟩ := w2_spec hn 0
  obtain ⟨a₃, b₃, u₃, v₃, m, m'⟩ := w2_spec hn 1
  refine Or.inl ⟨(0, 1), ?_, Or.inl ?_⟩
  · change _ ∈ mvSwept (st0 n (e0 n n)).1 (st0 n (e0 n (n + 1))).1 (st0 n (e0 n n)).2
    rw [h, k, mem_swept]; omega
  · change _ ∈ mvSwept (st2 n (e2 n 0)).1 (st2 n (e2 n (0 + 1))).1 (st2 n (e2 n 0)).2
    rw [l, m, mem_swept]; omega

/-- The third round starts at most `10 C` steps after the first, for every length of the corridor.
    -/
theorem start_two (C : ℕ) : start C (act n) 0 = 0 ∧ start C (act n) 2 ≤ C * 10 := by
  refine ⟨by simp [start], ?_⟩
  have e : start C (act n) 2 = C * (charge (act n) 0 + charge (act n) 1 +
      (charge (act n) 1 + charge (act n) 2)) := by
    unfold start; rw [Finset.sum_range_succ, Finset.sum_range_one]
  rw [e, charge_zero, charge_one]
  exact Nat.mul_le_mul_left C (by have := charge_two (n := n); omega)

/-- With a corridor of length `n ≥ 10 C` the timetable does not separate the first and the third
    walk. -/
theorem not_separated {C : ℕ} (hn : 3 ≤ n) (hC : C * 10 ≤ n) :
    ¬ Separated 3 (act n) (start C (act n)) := by
  intro h
  have h1 := h 2 (by omega) 0 (by omega) n (Nat.lt_succ_self n) 0 (Nat.succ_pos 2) (conflict hn)
  have h2 := start_two (n := n) C
  omega

end Walks

end MobilityMatters.Survey.CentralisedTransformations.SlidingParallel.CompactDesign.LagGate

namespace MobilityMatters.Survey.CentralisedTransformations.SlidingParallel.CompactDesign

/-- **O7 is false**: waiting for the recent walks does not separate all conflicting moves. For every
constant `C` the corridor of length `10 C + 3` with a gate has a run of three rounds in which the
    third
walk conflicts with the first, long, parked walk and starts too early; the second walk goes
    straight to
the line, so the first one is not recent for the third. -/
theorem not_lagLocal : ¬ LagLocal := by
  rintro ⟨C, hC⟩
  exact LagGate.not_separated (n := C * 10 + 3) (by omega) (by omega)
    (hC C le_rfl _ _ _ _ _ (LagGate.isRun (by omega)))

/-! ## A repair: start every round as early as the conflicts with all earlier walks allow -/

/-- The start times that round `m` must respect, when the earlier rounds start at the times `s`:
    one step
after each earlier round, and after each conflicting move of an earlier walk. -/
def waits (a : ℕ → Act) (m : ℕ) (s : ∀ i, i < m → ℕ) : Set ℕ :=
  {e | ∃ i, ∃ h : i < m, e = s i h + 1 ∨ ∃ j j', j < (a i).len ∧ j' < (a m).len ∧
    Conflict (a i) (a m) j j' ∧ e = s i h + j + 1 - j'}

/-- The **greedy timetable**: every round starts at the earliest time in the order of the plan at
    which
its walk respects all conflicts with all earlier walks. -/
noncomputable def greedyStart (a : ℕ → Act) (m : ℕ) : ℕ :=
  sSup (waits a m fun i _ => greedyStart a i)
termination_by m

theorem le_greedyStart {a : ℕ → Act} {m e : ℕ} (he : e ∈ waits a m fun i _ => greedyStart a i) :
    e ≤ greedyStart a m := by
  rw [greedyStart]
  refine le_csSup ⟨∑ i ∈ Finset.range m, (greedyStart a i + (a i).len + 1), ?_⟩ he
  rintro e ⟨i, hi, h⟩
  have h1 := Finset.single_le_sum (f := fun i => greedyStart a i + (a i).len + 1)
    (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 hi)
  rcases h with rfl | ⟨j, j', hj, -, -, rfl⟩ <;> beta_reduce <;> omega

/-- The greedy timetable starts at time 0. -/
theorem greedyStart_zero (a : ℕ → Act) : greedyStart a 0 = 0 := by
  rw [greedyStart]
  refine Nat.le_zero.1 (csSup_le' ?_)
  rintro e ⟨i, hi, -⟩
  exact absurd hi (Nat.not_lt_zero i)

/-- The rounds of the greedy timetable start one after the other. -/
theorem greedyStart_lt (a : ℕ → Act) (m : ℕ) : greedyStart a m < greedyStart a (m + 1) :=
  le_greedyStart ⟨m, Nat.lt_succ_self m, Or.inl rfl⟩

/-- **O7 repaired**: the greedy timetable separates all conflicting moves, for every sequence of
actions. -/
theorem separated_greedyStart (N : ℕ) (a : ℕ → Act) : Separated N a (greedyStart a) := by
  intro m _ i hi j hj j' hj' hc
  have : greedyStart a i + j + 1 - j' ≤ greedyStart a m :=
    le_greedyStart ⟨i, hi, Or.inr ⟨j, j', hj, hj', hc, rfl⟩⟩
  omega

end MobilityMatters.Survey.CentralisedTransformations.SlidingParallel.CompactDesign
