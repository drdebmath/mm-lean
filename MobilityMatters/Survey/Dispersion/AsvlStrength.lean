module

public import MobilityMatters.Survey.Dispersion.AsvlLevel

@[expose] public section

/-!
# Asvl: strength of settled agents (layer 4, first piece) — 11 Nov 2026

A settled agent never becomes weaker (`ARun.set_strength_mono`): it keeps its record, moves its
rotor, or is captured by the strongest leader of its node, which is at least as strong.  This is
the monotonicity used by the core invariant C1 (`proof/dispersion-next-rows.md` §9.6).
-/

namespace MobilityMatters.Survey.Dispersion.Asvl

open Classical

/-- `b` is at least as strong as `a`. -/
def StrLe (a b : Rec) : Prop := ¬ Stronger a b

/-- Unfolded form of `StrLe`: `b` is at least as strong as `a` iff `b` has a higher level, or the
same level and a leader ID at least as large (lexicographic order on `(lv, leader)`). The
standard rewrite for reducing strength comparisons to `omega`, used throughout `AsvlCore` and
`AsvlRoute`. -/
theorem strLe_iff (a b : Rec) : StrLe a b ↔ a.lv < b.lv ∨ (a.lv = b.lv ∧ a.leader ≤ b.leader) := by
  unfold StrLe Stronger; omega

/-- Transitivity of `StrLe`: the "at least as strong" relation chains, so strength bounds through
an intermediate record compose (used repeatedly in `AsvlCore` and `AsvlRoute`). -/
theorem strLe_trans {a b c : Rec} (h1 : StrLe a b) (h2 : StrLe b c) : StrLe a c := by
  rw [strLe_iff] at *; omega

/-- **One step of `ruleCore` does not weaken a settled agent.** If `me` is settled, its new record
is at least as strong as its old one, in every case of the rule: it keeps its record (or only
ticks its rotor), or it is captured by the strongest leader of the node, which is at least as
strong. The rule-level core of `ARun.set_strength_mono`. -/
theorem ruleCore_settled_mono (deg : ℕ) (arr : ℕ → ℕ) (me : ℕ × Rec) (O : Multiset (ℕ × Rec))
    (h : me.2.mode = .S) : StrLe me.2 (ruleCore deg arr me O).1 := by
  unfold ruleCore
  dsimp only
  rcases hl : amaxL (me ::ₘ O) with _ | l <;> rcases hs : settledOf (me ::ₘ O) with _ | s <;>
    simp only [hl, hs, h, ↓reduceIte]
  · rw [strLe_iff]; simp [tick]
  · rw [strLe_iff]; simp [tick]
  all_goals
    have hmax := (amaxL_spec hl).2.2 me (Multiset.mem_cons_self _ _)
    have hnl := le_newLv l (me ::ₘ O)
    unfold Stronger at hmax
    split_ifs <;> rw [strLe_iff] <;>
      first
      | exact Or.inr ⟨rfl, le_rfl⟩
      | (dsimp only [tick]; omega)

/-- `eff` leaves a settled agent unchanged: only a leader's record is rewritten (its `leader`
field set to its own label). Used to replace `eff x` by `x` for settled agents, here in
`ARun.set_strength_mono` and in `AsvlCore` and `AsvlRoute`. -/
theorem eff_settled {x : ℕ × Rec} (h : x.2.mode = .S) : eff x = x := by
  unfold eff; rw [if_neg (by rw [h]; decide)]

namespace ARun

variable {n D k : ℕ} (R : ARun n D k)

/-- **A settled agent never becomes weaker.** -/
theorem set_strength_mono {t : ℕ} {a : Fin k} (h : R.IsSet t a) :
    StrLe (R.rc t a) (R.rc (t + 1) a) := by
  rw [R.rc_succ]
  have he := eff_settled (x := (R.lab a, R.rc t a)) h
  have := ruleCore_settled_mono (R.G.degree (R.pos t a)) (IDDFS.rv R.G (R.pos t a))
    (eff (R.lab a, R.rc t a)) ((obsA R.lab (R.pos t) (R.rc t) a).map eff)
    (by rw [he]; exact h)
  rwa [he] at this ⊢

end ARun

end MobilityMatters.Survey.Dispersion.Asvl
