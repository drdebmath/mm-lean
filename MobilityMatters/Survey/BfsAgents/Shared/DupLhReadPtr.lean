module

public import MobilityMatters.Survey.BfsAgents.Dispersed.LevelBfsDefs
public import MobilityMatters.Survey.BfsAgents.Shared.LhBestPos
public import MobilityMatters.Survey.BfsAgents.Shared.LhArith
public import MobilityMatters.Survey.BfsAgents.Dispersed.Shared.Helpers21

@[expose] public section

/-!
# bfs-agents: reading, level order and the in-slot invariant (shared helper, dedup of `lh_*`/`lvs_*`)

One proof each of the lemmas that used to be copied in `LevelBfsHop.lean` (`lh_read_ptr`,
`lh_read`, `lh_away`, `lh_home`, `lhBetter`, `lhBetter_trans`, `lh_adopt_ne`, `lh_next`,
`lh_mono`, `lh_inv`) and `LevelBfsSlot.lean` (`lvs_*`); both files keep their old names as thin
applications of the shared ones (task #6664). Imports `LevelBfsDefs`, `LhBestPos`,
`LhArith` and `Shared/Helpers21`. No survey claim.

| statement | Lean name | status |
|---|---|---|
| reading keeps the pointer, or strictly improves the level | `lv_read_ptr`, `lv_read` | PROVED |
| returning and home rounds | `lv_away`, `lv_home` | PROVED |
| level order and levels never get worse | `lvBetter`, `lvBetter_trans`, `lv_adopt_ne`, `lv_mono` | PROVED |
| one round is one `lvStep`; pointer and flag inside a slot | `lv_next`, `lv_inv` | PROVED |
-/

namespace MobilityMatters.Survey.BfsAgents.DispersedAbs

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents

/-- Reading the visitors keeps the pointer. -/
theorem lv_read_ptr (s : LvState) (obs : Multiset (ℕ × ℕ)) : (lvRead s obs).ptr = s.ptr := by
  unfold lvRead
  split
  · split_ifs <;> rfl
  · rfl

/-- A reading keeps the state, or sets a strictly better nonzero level and the restart flag. -/
theorem lv_read (s : LvState) (obs : Multiset (ℕ × ℕ)) :
    lvRead s obs = s ∨ ((lvRead s obs).lev ≠ 0 ∧ (s.lev = 0 ∨ (lvRead s obs).lev < s.lev) ∧
      (lvRead s obs).rst = true) := by
  unfold lvRead
  split
  · rename_i k hk
    split_ifs with h
    · exact Or.inr ⟨lvBest_ne_zero obs k hk, h, rfl⟩
    · exact Or.inl rfl
  · exact Or.inl rfl

/-- A returning round keeps the level, the pointer and the flag. -/
theorem lv_away (d : ℕ) (arr : ℕ → ℕ) (l r : ℕ) (obs : Multiset (ℕ × ℕ))
    (h1 : ¬ lvEnd (lvView r).info ≤ (lvView r).clk) (h2 : (lvView r).away ≠ 0) :
    (lvView (lvStep d arr l r obs).1).lev = (lvView r).lev ∧
    (lvView (lvStep d arr l r obs).1).ptr = (lvView r).ptr ∧
    (lvView (lvStep d arr l r obs).1).rst = (lvView r).rst := by
  simp only [lvStep, h1, h2, ne_eq, not_false_eq_true, ↓reduceIte]
  rw [lvView_lvCode]
  exact ⟨rfl, rfl, rfl⟩

/-- A home round: the level is read, and only the last round of a slot moves the pointer and
clears the flag. -/
theorem lv_home (d : ℕ) (arr : ℕ → ℕ) (l r : ℕ) (obs : Multiset (ℕ × ℕ))
    (h1 : ¬ lvEnd (lvView r).info ≤ (lvView r).clk) (h2 : (lvView r).away = 0) :
    (lvView (lvStep d arr l r obs).1).lev = (lvRead (lvView r) obs).lev ∧
    (lvView (lvStep d arr l r obs).1).ptr =
      (if (lvView r).clk % lvPer (lvView r).info = lvPer (lvView r).info - 1 then
        (if (lvRead (lvView r) obs).rst then 0 else
          min ((lvRead (lvView r) obs).ptr + 1) (infoDeg (lvView r).info))
      else (lvRead (lvView r) obs).ptr) ∧
    (lvView (lvStep d arr l r obs).1).rst =
      (if (lvView r).clk % lvPer (lvView r).info = lvPer (lvView r).info - 1 then false
      else (lvRead (lvView r) obs).rst) := by
  simp only [lvStep, h1, h2, ne_eq, not_true_eq_false, ↓reduceIte]
  split_ifs <;> simp [lvView_lvCode]

/-- "`y` is at least as good a level as `x`" (`0` = no level is the worst). -/
def lvBetter (x y : ℕ) : Prop := x = 0 ∨ (y ≠ 0 ∧ y ≤ x)

/-- `lvBetter` is transitive: if `y` is at least as good a level as `x` and `z` at least as good as `y`, then `z` is at least as good as `x`. -/
theorem lvBetter_trans {x y z : ℕ} (h1 : lvBetter x y) (h2 : lvBetter y z) :
    lvBetter x z := by
  unfold lvBetter at *
  omega

/-- A strict improvement of a level that is at least as good as `b` differs from `b`. -/
theorem lv_adopt_ne {b x y : ℕ} (hR : lvBetter b x) (hy : y ≠ 0) (hlt : x = 0 ∨ y < x) :
    y ≠ b := by
  unfold lvBetter at hR
  omega

/-- The state of agent `i` after round `t` is the view of the state returned by one `lvStep` on the round-`t` record, for some degree, return-port table, label and observation multiset (true by definition). -/
theorem lv_next (w : GraphAgentInstance) (info : Fin w.team → LeaderInfo) (t : ℕ)
    (i : Fin w.team) : ∃ d arr l obs,
      lvSt w info (t + 1) i = lvView (lvStep d arr l (lvRun w info t i).2 obs).1 :=
  ⟨_, _, _, _, rfl⟩

/-- Levels never get worse. -/
theorem lv_mono (hD : LvSound) {w : GraphAgentInstance} (hw : Admitted w)
    {info : Fin w.team → LeaderInfo} (hpost : LeaderPost w info) (i : Fin w.team) (a b : ℕ)
    (hab : a ≤ b) : lvBetter (lvSt w info a i).lev (lvSt w info b i).lev := by
  obtain ⟨i₀, hi₀, -⟩ := hpost.1
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction d with
  | zero => simp only [Nat.add_zero]; unfold lvBetter; omega
  | succ d ih =>
    refine lvBetter_trans (ih (Nat.le_add_right _ _)) ?_
    have h := (hD w hw info hpost i₀ hi₀ (a + d) i).2.2.2.2.2
    rw [← Nat.add_assoc]
    unfold lvBetter
    by_cases h0 : (lvSt w info (a + d) i).lev = 0
    · exact Or.inl h0
    · exact Or.inr (h h0)

/-- Inside a slot the pointer is the pointer at the slot start, and the restart flag says
whether the level differs from the level at the slot start. -/
theorem lv_inv (hS : LvShape) (hD : LvSound) {w : GraphAgentInstance} (hw : Admitted w)
    {info : Fin w.team → LeaderInfo} (hpost : LeaderPost w info) (i : Fin w.team) :
    ∀ t, t ≤ lvEnd (encInfo (info i)) →
      (lvSt w info t i).rst = decide ((lvSt w info t i).lev ≠
          (lvSt w info (lvPer (encInfo (info i)) * (t / lvPer (encInfo (info i)))) i).lev) ∧
      (lvSt w info t i).ptr =
        (lvSt w info (lvPer (encInfo (info i)) * (t / lvPer (encInfo (info i)))) i).ptr := by
  have hPpos : 0 < lvPer (encInfo (info i)) := by unfold lvPer; omega
  have hPl : lvPer (encInfo (info i)) = 4 * (info i).len + 4 := by
    rw [lvPer, infoLen_encInfo]
  intro t
  induction t with
  | zero =>
    intro _
    have h0 : lvSt w info 0 i = lvInit (encInfo (info i)) := lvView_encInfo _
    simp [h0, lvInit]
  | succ t ih =>
    intro ht1
    have ht : t < lvEnd (encInfo (info i)) := by omega
    obtain ⟨IHr, IHp⟩ := ih ht.le
    obtain ⟨hinfo, hclk, -, hpos⟩ := hS w hw info hpost t i
    rw [min_eq_left ht.le] at hclk
    obtain ⟨d, arr, l, obs, hst⟩ := lv_next w info t i
    have hv : lvView (lvRun w info t i).2 = lvSt w info t i := rfl
    have h1 : ¬ lvEnd (lvView (lvRun w info t i).2).info ≤ (lvView (lvRun w info t i).2).clk := by
      rw [hv, hinfo, hclk]; omega
    rcases slotBoundary_cases t _ hPpos with ⟨-, hlast, hbase⟩ | ⟨-, hlast, hbase⟩
    · rw [hbase]
      have haway : (lvView (lvRun w info t i).2).away = 0 := by
        rcases hpos with ⟨ha, -⟩ | ⟨-, -, hlt, -⟩
        · exact ha
        · exfalso; rw [hlast, hPl] at hlt; omega
      obtain ⟨-, -, hr⟩ := lv_home d arr l _ obs h1 haway
      rw [hv, hinfo, hclk] at hr
      simp only [hlast, ↓reduceIte] at hr
      refine ⟨?_, rfl⟩
      rw [hst, hr]
      simp
    · rw [hbase]
      rcases hpos with ⟨ha, -⟩ | ⟨-, -, -, q, -, ha, -⟩
      · obtain ⟨hl, hp, hr⟩ := lv_home d arr l _ obs h1 ha
        rw [hv, hinfo, hclk] at hp hr
        simp only [hlast, ↓reduceIte] at hp hr
        rw [hv] at hl
        rw [lv_read_ptr] at hp
        rcases lv_read (lvSt w info t i) obs with heq | ⟨hne, hlt, hrs⟩
        · rw [heq] at hl hr
          rw [hst, hl, hp, hr]
          exact ⟨IHr, IHp⟩
        · rw [hst, hp, hr, hrs, hl]
          refine ⟨?_, IHp⟩
          have hm := lv_mono hD hw hpost i _ t (Nat.mul_div_le t (lvPer (encInfo (info i))))
          exact (decide_eq_true (lv_adopt_ne hm hne hlt)).symm
      · have ha' : (lvView (lvRun w info t i).2).away ≠ 0 := by
          rw [hv, ha]; omega
        obtain ⟨hl, hp, hr⟩ := lv_away d arr l _ obs h1 ha'
        rw [hst, hl, hp, hr]
        exact ⟨IHr, IHp⟩

end MobilityMatters.Survey.BfsAgents.DispersedAbs
