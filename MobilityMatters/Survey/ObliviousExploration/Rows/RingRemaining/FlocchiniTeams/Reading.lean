module

public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.Rules
public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.ReadingSetupRot
public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.ReadingSetupRefl
public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.ReadingTCRot
public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.ReadingTCRefl
public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.ReadingEXRot
public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.ReadingEXRefl
public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.ReadingNbr

@[expose] public section

/-!
# where a robot of `program k` goes, in global coordinates

Subtask of hub task 2384 (FlocchiniTeams/Program.lean). See the brief.

The view of robot `i` with orientation `b` is the configuration `cfgOf c` read through the
isometry `z ↦ stepFrom n (c i).val z b` of the ring (`cfgOfView_view`); `PlaysAt` commutes with
rotations (`fw`) and reflections (`bw`) (subtasks 2511-2516: Set-Up, Tower-Creation, Exploration),
so `Plays` in the view is `PlaysAt` at the robot's node in global coordinates (`playsAt_iso`); every
destination is a neighbour (subtask 2517, `playsAt_neighbour`), so a robot that plays somewhere
plays forward or backward in its view and moves (`moveOf_spec`).

| Item | Lean | Status |
|---|---|---|
| the view is the configuration read from the robot's node | `cfgOfView_view` | PROVED |
| `cfgOf c` counts `k` robots | `sum_cfgOf` | PROVED |
| `PlaysAt` commutes with ring isometries, for at most 2 robots on a node | `playsAt_iso` | PROVED from subtasks 2511-2516 |
| the move of robot `i` read through `PlaysAt`, for at most 2 robots on a node | `moveOf_spec` | PROVED from `playsAt_iso` and subtask 2517 (`playsAt_neighbour`) |

`#print axioms moveOf_spec` and `#print axioms playsAt_iso`: `propext`, `Classical.choice`,
`Quot.sound` (subtasks 2510-2517 and hub task 2898 are proved).
-/

namespace MobilityMatters.Survey.ObliviousExploration.RingRemaining.FlocchiniTeams

open MobilityMatters.Assemble.GraphRobots


/-- The step `stepFrom n x t b` as a ring element, for `0 < n`: it is `x + ringSign n b * t`, i.e. `t` nodes in the orientation `b` (`+t` forward, `-t` backward). This is the bridge between the `Nat` node of `cfgOf` and `PlaysAt` and the `ZMod n` coordinates of `view` and `moveOf`; `cfgOfView_view` and `moveOf_spec` rewrite with it. -/
theorem cast_stepFrom (n x t : ℕ) (b : Bool) (hn : 0 < n) :
    ((stepFrom n x t b : ℕ) : ZMod n) = x + ringSign n b * t := by
  cases b <;> simp [stepFrom, ringSign, cast_fw, cast_bw _ _ _ hn, sub_eq_add_neg]

theorem stepFrom_surj (n x : ℕ) (b : Bool) [NeZero n] (z : ℕ) (hz : z < n) :
    ∃ w < n, stepFrom n x w b = z := by
  refine ⟨(ringSign n b * ((z : ZMod n) - x)).val, ZMod.val_lt _, ?_⟩
  apply eq_of_cast_eq (stepFrom_lt n x _ b (NeZero.pos n)) hz
  rw [cast_stepFrom _ _ _ _ (NeZero.pos n), ZMod.natCast_zmod_val]
  cases b <;> simp [ringSign]

theorem playsAt_iso (n k : ℕ) (hk : 17 ≤ k) (hkn : k < n) (hc : Nat.Coprime n k)
    (g : ℕ → ℕ) (hsum : ∑ z ∈ Finset.range n, g z = k) (hcap : ∀ z < n, g z ≤ 2)
    (x0 : ℕ) (b : Bool) (x y : ℕ)
    (hx : x < n) (hy : y < n) :
    PlaysAt n (fun z => g (stepFrom n x0 z b)) x y ↔
      PlaysAt n g (stepFrom n x0 x b) (stepFrom n x0 y b) := by
  have : NeZero n := ⟨by omega⟩
  have htf : (∀ z < n, g (stepFrom n x0 z b) ≤ 1) ↔ ∀ z < n, g z ≤ 1 := by
    constructor
    · intro h z hz
      obtain ⟨w, hw, rfl⟩ := stepFrom_surj n x0 b z hz
      exact h w hw
    · intro h z _
      exact h _ (stepFrom_lt n x0 z b (by omega))
  unfold PlaysAt
  by_cases h : ∀ z < n, g z ≤ 1
  · rw [ite_eq_left (htf.2 h), ite_eq_left h]
    cases b
    · exact setupPlayers_refl n k hk hkn hc g hsum h x0 x y hx hy
    · exact setupPlayers_rot n k hk hkn hc g hsum h x0 x y hx hy
  · rw [ite_eq_right (mt htf.1 h), ite_eq_right h]
    cases b
    · exact or_congr (tc_refl n k hk hkn hc g hsum x0 x y hx hy)
        (ex_refl n k hk hkn hc g hsum hcap x0 x y hx hy)
    · exact or_congr (tc_rot n k hk hkn hc g hsum x0 x y hx hy)
        (ex_rot n k hk hkn hc g hsum hcap x0 x y hx hy)

theorem cfgOfView_view (n k : ℕ) [NeZero n] (c : Fin k → ZMod n) (i : Fin k) (b : Bool) :
    cfgOfView n (view n c i b) = fun z => cfgOf c (stepFrom n (c i).val z b) := by
  funext z
  simp only [cfgOfView, view, cfgOf, cast_stepFrom _ _ _ _ (NeZero.pos n), ZMod.natCast_zmod_val]

theorem moveOf_spec (n k : ℕ) (hk : 17 ≤ k) (hkn : k < n) (hc : Nat.Coprime n k)
    (c : Fin k → ZMod n) (hcap : ∀ x < n, cfgOf c x ≤ 2) (i : Fin k) (b : Bool) :
    (moveOf (program k) n c i b = c i ↔ ∀ y < n, ¬ PlaysAt n (cfgOf c) (c i).val y) ∧
      (moveOf (program k) n c i b ≠ c i →
        PlaysAt n (cfgOf c) (c i).val (moveOf (program k) n c i b).val) := by
  have : NeZero n := ⟨by omega⟩
  have : Fact (1 < n) := ⟨by omega⟩
  set x0 := (c i).val with hx0
  have hx0n : x0 < n := ZMod.val_lt _
  have hsum := sum_cfgOf n k (NeZero.pos n) c
  -- the robot's own node
  have hσ0 : stepFrom n x0 0 b = x0 := by
    apply eq_of_cast_eq (stepFrom_lt n x0 0 b (by omega)) hx0n
    simp [cast_stepFrom _ _ _ _ (NeZero.pos n)]
  have hP : ∀ y < n, Plays n (cfgOfView n (view n c i b)) y ↔
      PlaysAt n (cfgOf c) x0 (stepFrom n x0 y b) := by
    intro y hy
    rw [Plays, cfgOfView_view, playsAt_iso n k hk hkn hc _ hsum hcap x0 b 0 y (by omega) hy, hσ0]
  have h1 : (1 % n) = 1 := Nat.mod_eq_of_lt (by omega)
  have h2 : ((n - 1) % n) = n - 1 := Nat.mod_eq_of_lt (by omega)
  have hs0 : ringSign n b ≠ 0 := by
    cases b <;> simp [ringSign]
  -- the two destinations as values
  have hf : stepFrom n x0 1 b = (c i + ringSign n b).val := by
    apply eq_of_cast_eq (stepFrom_lt n x0 1 b (by omega)) (ZMod.val_lt _)
    rw [cast_stepFrom _ _ _ _ (NeZero.pos n), ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]; simp
  have hb : stepFrom n x0 (n - 1) b = (c i - ringSign n b).val := by
    apply eq_of_cast_eq (stepFrom_lt n x0 (n - 1) b (by omega)) (ZMod.val_lt _)
    rw [cast_stepFrom _ _ _ _ (NeZero.pos n), ZMod.natCast_zmod_val, ZMod.natCast_zmod_val,
      Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one, ZMod.natCast_self]
    ring
  have hne1 : c i + ringSign n b ≠ c i := by
    intro h; exact hs0 (by simpa using h)
  have hne2 : c i - ringSign n b ≠ c i := by
    intro h; exact hs0 (by simpa using h)
  unfold moveOf
  simp only [program, rule]
  by_cases hF : Plays n (cfgOfView n (view n c i b)) (1 % n)
  · rw [ite_eq_left hF]
    rw [h1, hP 1 (by omega), hf] at hF
    refine ⟨⟨fun h => absurd h hne1, fun h => absurd hF (h _ (ZMod.val_lt _))⟩, fun _ => hF⟩
  · rw [ite_eq_right hF]
    by_cases hB : Plays n (cfgOfView n (view n c i b)) ((n - 1) % n)
    · rw [ite_eq_left hB]
      rw [h2, hP (n - 1) (by omega), hb] at hB
      refine ⟨⟨fun h => absurd h hne2, fun h => absurd hB (h _ (ZMod.val_lt _))⟩, fun _ => hB⟩
    · rw [ite_eq_right hB]
      refine ⟨⟨fun _ => ?_, fun _ => rfl⟩, fun h => absurd rfl h⟩
      intro y _ hy
      rw [h1, hP 1 (by omega)] at hF
      rw [h2, hP (n - 1) (by omega)] at hB
      rcases playsAt_neighbour n k hk hkn hc _ hsum x0 y hx0n hy with rfl | rfl
      · apply hF
        have : stepFrom n x0 1 b = fw n x0 1 ∨ stepFrom n x0 (n - 1) b = fw n x0 1 := by
          cases b
          · right
            apply eq_of_cast_eq (stepFrom_lt _ _ _ _ (by omega)) (stepFrom_lt n x0 1 true (by omega))
            rw [cast_stepFrom _ _ _ _ (NeZero.pos n), cast_stepFrom _ _ _ _ (NeZero.pos n),
              Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one, ZMod.natCast_self]
            simp [ringSign]
          · left; rfl
        rcases this with h | h
        · rwa [h]
        · exact absurd (h ▸ hy) hB
      · apply hF
        have : stepFrom n x0 1 b = bw n x0 1 ∨ stepFrom n x0 (n - 1) b = bw n x0 1 := by
          cases b
          · left; rfl
          · right
            apply eq_of_cast_eq (stepFrom_lt _ _ _ _ (by omega)) (stepFrom_lt n x0 1 false (by omega))
            rw [cast_stepFrom _ _ _ _ (NeZero.pos n), cast_stepFrom _ _ _ _ (NeZero.pos n),
              Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one, ZMod.natCast_self]
            simp [ringSign]
        rcases this with h | h
        · rwa [h]
        · exact absurd (h ▸ hy) hB

end MobilityMatters.Survey.ObliviousExploration.RingRemaining.FlocchiniTeams
