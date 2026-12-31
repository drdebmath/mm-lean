module

public import MobilityMatters.Survey.CollisionFreeExploration.Lemmas.TwoRadius2Run

@[expose] public section

/-!
# Shared one-round facts of the radius-2 algorithm `TwoRadius2Algo.r2Algo`

One copy of the facts on a single transition `tr` that the observation, excursion, settling and
joint-phase files of the variant `two_radius_2` all use. They are helpers on the program, not
survey rows. They live in the family namespace, so every `TwoRadius2*` file sees them without
an `open`.

| Source | Lean name | Status |
|---|---|---|
| `r2Algo`: an agent that has not moved keeps its memory | `upd_not_moved` | PROVED (helper) |
| `r2Algo`: the view of the other agent depends only on positions | `otherAt_congr` | PROVED (helper) |
| `r2Algo`: one observation round, its last round, one signal round | `tr_obs`, `tr_end`, `tr_sig` | PROVED (helper) |
| `r2Algo`: one round of the five-round excursion | `sig_cyc` | PROVED (helper) |
| `r2Algo`: an agent stops only into mode 6 | `js_stop'`, `settle_stop`, `sigact_ne`, `sig_stop` | PROVED (helper) |
-/

namespace MobilityMatters.Survey.CollisionFreeExploration

open MobilityMatters.Assemble.CollisionFree
open MobilityMatters.Survey.CollisionFreeExploration.Models
open MobilityMatters.Survey.CollisionFreeExploration.TwoRadius2Algo
open MobilityMatters.Survey.CollisionFreeExploration.TwoRadius2Run

/-- An agent that did not move in the last round keeps its memory unchanged by `upd`. -/
theorem upd_not_moved (m : Mem) (v : View) (h : m.moved = false) : upd m v = m := by
  simp [upd, h]

/-- `otherAt` of the view depends only on the agents' positions, not on the entry port. -/
theorem otherAt_congr (w : CFInstance) (t t' : ℕ) (i : Fin w.k)
    (h : ∀ j, (st w t j).pos = (st w t' j).pos) :
    otherAt (viewOf w t i) = otherAt (viewOf w t' i) := by
  have hf : (fun j => (st w t j).pos) = (fun j => (st w t' j).pos) := funext h
  unfold viewOf
  rw [hf]
  generalize (st w t i).entry = e1
  generalize (st w t' i).entry = e2
  rfl

/-- An observation round (mode 2, counter below 5): the agent stays and records what it sees. -/
theorem tr_obs (N : ℕ) (m : Mem) (v : View) (h2 : m.mode = 2) (hc : m.cnt < 5)
    (hmv : m.moved = false) :
    tr N m v = ({ m with cnt := m.cnt + 1, seen := m.seen ++ [otherAt v], last := otherAt v },
      .stay) := by
  simp only [tr, upd_not_moved m v hmv, h2]
  rw [ite_eq_right (by omega)]

/-- The round after the fifth observation (mode 2, counter 5) runs `endObs`. -/
theorem tr_end (N : ℕ) (m : Mem) (v : View) (h2 : m.mode = 2) (hc : m.cnt = 5)
    (hmv : m.moved = false) : tr N m v = endObs N m v := by
  simp only [tr, upd_not_moved m v hmv, h2]
  rw [ite_eq_left (by omega)]

/-- In mode 3 the agent runs `signalStep`. -/
theorem tr_sig (N : ℕ) (m : Mem) (v : View) (h3 : m.mode = 3) (hmv : m.moved = false) :
    tr N m v = signalStep N m v := by
  simp only [tr, upd_not_moved m v hmv, h3]

/-- One round of the five-round excursion of an agent with the safe port `p`, while not both
agents have been seen off their bases: it leaves at counter `2 mod 5`, returns at `4 mod 5` and
stays otherwise. -/
theorem sig_cyc (N : ℕ) (m : Mem) (v : View) (p : ℕ) (hsx : m.sx = some p) (off : Bool)
    (hoff : (if m.away then !(occAt v m.wvx) else !(occAt v m.wv)) = off)
    (hns : ((m.fSelf || m.away) && (m.fOther || off)) = false) :
    signalStep N m v = ({ m with
        fOther := (m.fOther || off), fSelf := (m.fSelf || m.away),
        cnt := m.cnt + 1, last := otherAt v,
        away := (if m.cnt % 5 = 2 then true else if m.cnt % 5 = 4 then false else m.away) },
      if m.cnt % 5 = 2 then .move p else if m.cnt % 5 = 4 then .move (v.entry.getD 0)
      else .stay) := by
  subst hoff
  unfold signalStep
  cases ha : m.away
  · simp only [ha] at hns ⊢
    simp only [Bool.not_false, ite_true, Bool.false_eq_true, ite_false, hsx, Option.isNone_some,
      Bool.false_and, Bool.or_false] at hns ⊢
    rw [ite_eq_right (by simp [hns])]
    unfold signalAct
    simp only
    split_ifs <;> rfl
  · simp only [ha] at hns ⊢
    simp only [Bool.not_true, ite_true, Bool.false_eq_true, ite_false, hsx, Option.isNone_some,
      Option.isSome_some, Bool.false_and, Bool.or_true, Bool.true_and] at hns ⊢
    rw [ite_eq_right (by simp [hns])]
    unfold signalAct
    simp only
    split_ifs <;> rfl

/-- `jointStep` stops only into mode 6. -/
theorem js_stop' (N : ℕ) (m : Mem) (v : View) (h : (jointStep N m v).2 = .stop) :
    (jointStep N m v).1.mode = 6 := by
  unfold jointStep at h ⊢
  split_ifs at h ⊢
  all_goals (try rfl)
  all_goals (try (simp only at h ⊢; split at h <;> (try split_ifs at h) <;> simp_all))

/-- `settleStep` stops only into mode 6. -/
theorem settle_stop (N : ℕ) (m : Mem) (v : View) (h : (settleStep N m v).2 = .stop) :
    (settleStep N m v).1.mode = 6 := by
  unfold settleStep at h ⊢
  split_ifs at h ⊢
  all_goals exact js_stop' N _ v h

/-- `signalAct` never stops. -/
theorem sigact_ne (m : Mem) (v : View) : (signalAct m v).2 ≠ .stop := by
  cases hk : m.kind <;> cases hs : m.sx <;> cases ha : m.away <;>
    simp [signalAct, hk, hs, ha] <;> split_ifs <;> simp

/-- `signalStep` stops only into mode 6. -/
theorem sig_stop (N : ℕ) (m : Mem) (v : View) (h : (signalStep N m v).2 = .stop) :
    (signalStep N m v).1.mode = 6 := by
  unfold signalStep at h ⊢
  simp only at h ⊢
  split_ifs at h ⊢
  all_goals first | exact settle_stop N _ v h | exact absurd h (sigact_ne _ v)

end MobilityMatters.Survey.CollisionFreeExploration
