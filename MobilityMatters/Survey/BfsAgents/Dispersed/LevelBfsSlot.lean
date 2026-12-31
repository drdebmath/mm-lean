module

public import MobilityMatters.Survey.BfsAgents.Dispersed.LevelBfsDefs
public import MobilityMatters.Survey.BfsAgents.Shared.LhBestPos
public import MobilityMatters.Survey.BfsAgents.Shared.LhArith
public import MobilityMatters.Survey.BfsAgents.Shared.DupLhReadPtr
public import MobilityMatters.Survey.BfsAgents.Dispersed.Shared.Helpers21

@[expose] public section

/-!
# bfs-agents / dispersed: pointer from slot to slot (subtask of hub task 3008)

Proves `LvSlot` (LevelBfsDefs.lean) from `LvShape` and `LvSound`: across a slot an agent whose level did not change moves its pointer one port on (capped at `deg`); an agent whose level changed restarts at port `0`.

Proof: within a slot the pointer is constant and the restart flag says whether the level differs
from the level at the slot start (`lvs_inv`, by induction on the round). A reading that adopts a
visitor's offer strictly improves the level, and levels never get worse (`LvSound`, last clause),
so a level that changed inside a slot cannot come back (`lvs_mono`, `lvs_adopt_ne`). The last
round `P - 1` of a slot is a home round (`LvShape`: visits happen only in rounds `< 4L`), where the
pointer moves to `0` after a restart and one port on otherwise.

| source | Lean name | status |
|---|---|---|
| Alg. 7: records of the rule are read back | `lvView_lvCode` | PROVED |
| Alg. 7: a reading keeps the state or strictly improves the level and sets the flag | `lvs_read`, `lvs_best_pos` | PROVED |
| Alg. 7: returning and home rounds (level, pointer, flag) | `lvs_away`, `lvs_home` | PROVED |
| levels never get worse | `lvs_mono` | PROVED |
| pointer constant and flag = "level changed" inside a slot | `lvs_inv` | PROVED |
| pointer from slot to slot | `lvSlot_of` | PROVED |
-/

namespace MobilityMatters.Survey.BfsAgents.DispersedAbs

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents

/-- Reading the visitors keeps the pointer. -/
theorem lvs_read_ptr (s : LvState) (obs : Multiset (ℕ × ℕ)) : (lvRead s obs).ptr = s.ptr := lv_read_ptr s obs
/-- Every offered level is at least `1`. -/
theorem lvs_best_pos (obs : Multiset (ℕ × ℕ)) (k : ℕ) (h : lvBest obs = some k) : k ≠ 0 :=
  lvBest_ne_zero obs k h

/-- A reading keeps the state, or sets a strictly better nonzero level and the restart flag. -/
theorem lvs_read (s : LvState) (obs : Multiset (ℕ × ℕ)) :
    lvRead s obs = s ∨ ((lvRead s obs).lev ≠ 0 ∧ (s.lev = 0 ∨ (lvRead s obs).lev < s.lev) ∧
      (lvRead s obs).rst = true) := lv_read s obs
/-- A returning round keeps the level, the pointer and the flag. -/
theorem lvs_away (d : ℕ) (arr : ℕ → ℕ) (l r : ℕ) (obs : Multiset (ℕ × ℕ))
    (h1 : ¬ lvEnd (lvView r).info ≤ (lvView r).clk) (h2 : (lvView r).away ≠ 0) :
    (lvView (lvStep d arr l r obs).1).lev = (lvView r).lev ∧
    (lvView (lvStep d arr l r obs).1).ptr = (lvView r).ptr ∧
    (lvView (lvStep d arr l r obs).1).rst = (lvView r).rst := lv_away d arr l r obs h1 h2
/-- A home round: the level is read, and only the last round of a slot moves the pointer and
clears the flag. -/
theorem lvs_home (d : ℕ) (arr : ℕ → ℕ) (l r : ℕ) (obs : Multiset (ℕ × ℕ))
    (h1 : ¬ lvEnd (lvView r).info ≤ (lvView r).clk) (h2 : (lvView r).away = 0) :
    (lvView (lvStep d arr l r obs).1).lev = (lvRead (lvView r) obs).lev ∧
    (lvView (lvStep d arr l r obs).1).ptr =
      (if (lvView r).clk % lvPer (lvView r).info = lvPer (lvView r).info - 1 then
        (if (lvRead (lvView r) obs).rst then 0 else
          min ((lvRead (lvView r) obs).ptr + 1) (infoDeg (lvView r).info))
      else (lvRead (lvView r) obs).ptr) ∧
    (lvView (lvStep d arr l r obs).1).rst =
      (if (lvView r).clk % lvPer (lvView r).info = lvPer (lvView r).info - 1 then false
      else (lvRead (lvView r) obs).rst) := lv_home d arr l r obs h1 h2
/-- "`y` is at least as good a level as `x`" (`0` = no level is the worst). -/
def lvsBetter (x y : ℕ) : Prop := x = 0 ∨ (y ≠ 0 ∧ y ≤ x)

/-- `lvsBetter` is transitive: if `y` is at least as good a level as `x` and `z` is at least
as good as `y`, then `z` is at least as good as `x`. Used in the induction step of `lvs_mono`. -/
theorem lvsBetter_trans {x y z : ℕ} (h1 : lvsBetter x y) (h2 : lvsBetter y z) :
    lvsBetter x z := lvBetter_trans h1 h2
/-- A strict improvement of a level that is at least as good as `b` differs from `b`. -/
theorem lvs_adopt_ne {b x y : ℕ} (hR : lvsBetter b x) (hy : y ≠ 0) (hlt : x = 0 ∨ y < x) :
    y ≠ b := lv_adopt_ne hR hy hlt
/-- One round of the run is one `lvStep`: the state at `t + 1` is obtained from the state at `t`
by some `lvStep d arr l obs` and reading back its view. Bridges the concrete run `lvSt` and the
abstract step used in `lvs_inv` and `lvSlot_of`. -/
theorem lvs_next (w : GraphAgentInstance) (info : Fin w.team → LeaderInfo) (t : ℕ)
    (i : Fin w.team) : ∃ d arr l obs,
      lvSt w info (t + 1) i = lvView (lvStep d arr l (lvRun w info t i).2 obs).1 := lv_next w info t i
/-- Levels never get worse. -/
theorem lvs_mono (hD : LvSound) {w : GraphAgentInstance} (hw : Admitted w)
    {info : Fin w.team → LeaderInfo} (hpost : LeaderPost w info) (i : Fin w.team) (a b : ℕ)
    (hab : a ≤ b) : lvsBetter (lvSt w info a i).lev (lvSt w info b i).lev := lv_mono hD hw hpost i a b hab
/-- Arithmetic case split for a slot of period `P > 0`: either `t` is the last round of a slot
(`t % P = P - 1`, so `t + 1` starts the next slot with `(t + 1) % P = 0`), or it is not
(`(t + 1) % P ≠ 0`, `t % P ≠ P - 1`) and `t + 1` lies in the same slot as `t`. Used only in
`lvs_inv`, to separate the last-round pointer update from the other rounds of a slot. -/
theorem lvs_arith (t P : ℕ) (hP : 0 < P) :
    ((t + 1) % P = 0 ∧ t % P = P - 1 ∧ P * ((t + 1) / P) = t + 1) ∨
      ((t + 1) % P ≠ 0 ∧ t % P ≠ P - 1 ∧ (t + 1) / P = t / P) :=
  slotBoundary_cases t P hP

/-- Inside a slot the pointer is the pointer at the slot start, and the restart flag says
whether the level differs from the level at the slot start. -/
theorem lvs_inv (hS : LvShape) (hD : LvSound) {w : GraphAgentInstance} (hw : Admitted w)
    {info : Fin w.team → LeaderInfo} (hpost : LeaderPost w info) (i : Fin w.team) :
    ∀ t, t ≤ lvEnd (encInfo (info i)) →
      (lvSt w info t i).rst = decide ((lvSt w info t i).lev ≠
          (lvSt w info (lvPer (encInfo (info i)) * (t / lvPer (encInfo (info i)))) i).lev) ∧
      (lvSt w info t i).ptr =
        (lvSt w info (lvPer (encInfo (info i)) * (t / lvPer (encInfo (info i)))) i).ptr := lv_inv hS hD hw hpost i
/-- The scan pointer of Alg. 7 across one slot. -/
theorem lvSlot_of (hS : LvShape) (hD : LvSound) : LvSlot := by
  intro w hw info hpost k i hk
  have hPpos : 0 < lvPer (encInfo (info i)) := by unfold lvPer; omega
  have hPl : lvPer (encInfo (info i)) = 4 * (info i).len + 4 := by
    rw [lvPer, infoLen_encInfo]
  obtain ⟨t, ht⟩ : ∃ t, t = (lvPer (encInfo (info i)) - 1) + lvPer (encInfo (info i)) * k :=
    ⟨_, rfl⟩
  have ht1 : lvPer (encInfo (info i)) * (k + 1) = t + 1 := by
    rw [ht, Nat.mul_succ]; omega
  have htdiv : t / lvPer (encInfo (info i)) = k := by
    rw [ht, Nat.add_mul_div_left _ _ hPpos, Nat.div_eq_of_lt (by omega), Nat.zero_add]
  have htmod : t % lvPer (encInfo (info i)) = lvPer (encInfo (info i)) - 1 := by
    rw [ht, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  have hkt : lvPer (encInfo (info i)) * k ≤ t := by omega
  rw [ht1] at hk ⊢
  have hte : t < lvEnd (encInfo (info i)) := by omega
  obtain ⟨Ir, Ip⟩ := lvs_inv hS hD hw hpost i t hte.le
  rw [htdiv] at Ir Ip
  obtain ⟨hinfo, hclk, -, hpos⟩ := hS w hw info hpost t i
  rw [min_eq_left hte.le] at hclk
  obtain ⟨d, arr, l, obs, hst⟩ := lvs_next w info t i
  have hv : lvView (lvRun w info t i).2 = lvSt w info t i := rfl
  have h1 : ¬ lvEnd (lvView (lvRun w info t i).2).info ≤ (lvView (lvRun w info t i).2).clk := by
    rw [hv, hinfo, hclk]; omega
  have haway : (lvView (lvRun w info t i).2).away = 0 := by
    rcases hpos with ⟨ha, -⟩ | ⟨-, -, hlt, -⟩
    · exact ha
    · exfalso; rw [htmod, hPl] at hlt; omega
  obtain ⟨hl, hp, -⟩ := lvs_home d arr l _ obs h1 haway
  rw [hv, hinfo, hclk, infoDeg_encInfo] at hp
  simp only [htmod, ↓reduceIte] at hp
  rw [lvs_read_ptr] at hp
  rw [hv] at hl
  rw [hst, hl, hp]
  rcases lvs_read (lvSt w info t i) obs with heq | ⟨hne, hlt, hrs⟩
  · rw [heq]
    refine ⟨fun hsame => ?_, fun hdiff => ?_⟩
    · have hr : (lvSt w info t i).rst = false := by rw [Ir]; simp [hsame]
      rw [hr, Ip]
      simp only [Bool.false_eq_true, ↓reduceIte]
    · have hr : (lvSt w info t i).rst = true := by rw [Ir]; simpa using hdiff
      rw [hr]
      simp only [↓reduceIte]
  · have hm := lvs_mono hD hw hpost i _ t hkt
    have hneq := lvs_adopt_ne hm hne hlt
    rw [hrs]
    exact ⟨fun h => absurd h hneq, fun _ => by simp only [↓reduceIte]⟩

end MobilityMatters.Survey.BfsAgents.DispersedAbs

