module

public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.Barrier

@[expose] public section

/-!
# Runs of `rootedRule`: roles after the start phase (hub task 3507 split)

After the start phase every agent is settled (role `1`), unsettled (role `2`) or a helper
(role `3`): `stepSettled` returns role `1` or `3`, `stepMember` and `walk` keep the role or settle
(role `1`), and `roleFin` keeps roles below `rootedDs = 4`.

| source | Lean name | status |
|---|---|---|
| (helper for [Pattanayak2025OptimalAsync] Thm 2 p. 19, group size) roles `1`, `2`, `3` after the start phase | `rootedRule_role_cases` | PROVED |
| (helper) one step/activation keeps roles in `{1, 2, 3}` | `walk_role`, `execute_role`, `stepSettled_role`, `stepMember_role`, `step_role`, `rootedRule_role`, `role_succ` | PROVED |

Model: fair SSYNC atomic LCM (finding A1), co-located lights only.
-/

namespace MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run

open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.Dispersion.AsyncLinearTimeSpec
open MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Rule

/-- `walk` never changes the role of the agent: the returned view has the same role as `me`, for every degree, reverse-port map and list of co-located views. -/
private theorem walk_role (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View) :
    (walk deg revN me os).role = me.role := by
  unfold walk
  dsimp only
  split <;> (try split) <;> (try split) <;> (try split) <;> (try split) <;> (try split) <;> simp

/-- `execute` either keeps the role of `me` or settles the agent (role `1`). -/
private theorem execute_role (me : View) : (execute me).role = me.role ∨ (execute me).role = 1 := by
  unfold execute
  dsimp only
  split_ifs <;> simp

/-- The step of a settled agent returns role `1` (stays settled) or role `3` (becomes a helper). -/
private theorem stepSettled_role (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View) :
    (stepSettled deg revN me os).role = 1 ∨ (stepSettled deg revN me os).role = 3 := by
  unfold stepSettled
  dsimp only
  split
  · simp
  · split_ifs <;> simp

/-- The step of a group member (unsettled or helper) keeps its role or settles it (role `1`); it combines `walk_role` and `execute_role` over the branches of `stepMember`. -/
private theorem stepMember_role (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View) :
    (stepMember deg revN me os).role = me.role ∨ (stepMember deg revN me os).role = 1 := by
  unfold stepMember
  dsimp only
  repeat' split
  all_goals first
    | exact Or.inl (walk_role _ _ _ _)
    | exact execute_role me
    | simp

/-- One `step` of any agent whose role is in `{1, 2, 3}` returns a view whose role is again in `{1, 2, 3}`; it dispatches to `stepSettled_role` or `stepMember_role` according to the current role. -/
private theorem step_role (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View)
    (h : me.role = 1 ∨ me.role = 2 ∨ me.role = 3) :
    (step deg revN me os).role = 1 ∨ (step deg revN me os).role = 2 ∨
      (step deg revN me os).role = 3 := by
  rcases h with h | h | h
  · unfold step; rw [h]
    rcases stepSettled_role deg revN me os with h1 | h1 <;> simp [h1]
  · unfold step; rw [h]
    rcases stepMember_role deg revN me os with h1 | h1 <;> simp [h1, h]
  · unfold step; rw [h]
    rcases stepMember_role deg revN me os with h1 | h1 <;> simp [h1, h]

/-- The rule `rootedRule` maps an own memory with role in `{1, 2, 3}` to one with role in `{1, 2, 3}`: `step_role` on the view, then `roleFin` is the identity on values below `rootedDs = 4`. Used by `role_succ`. -/
theorem rootedRule_role {D deg : ℕ} (rv : Fin D → Fin D) (own : AMem rootedDs D)
    (others : Multiset (AMem rootedDs D))
    (h : own.mem.data.val = 1 ∨ own.mem.data.val = 2 ∨ own.mem.data.val = 3) :
    (rootedRule D deg rv own others).1.mem.data.val = 1 ∨
      (rootedRule D deg rv own others).1.mem.data.val = 2 ∨
      (rootedRule D deg rv own others).1.mem.data.val = 3 := by
  have hs := step_role deg (fun q => if h : q < D then (rv ⟨q, h⟩).val else 0) (viewOf own)
    (((others.map toKey).sort (· ≤ ·)).map fromKey) h
  have hfin : ∀ x : ℕ, (x = 1 ∨ x = 2 ∨ x = 3) → (roleFin x).val = x := by
    intro x hx
    unfold roleFin
    rw [dite_eq_left (by unfold rootedDs; omega)]
  show (roleFin _).val = 1 ∨ (roleFin _).val = 2 ∨ (roleFin _).val = 3
  rw [hfin _ hs]
  exact hs

/-- One round keeps every role in `{1, 2, 3}`. -/
theorem role_succ {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ) (i : Fin k)
    (h : (R.lt t i).mem.data.val = 1 ∨ (R.lt t i).mem.data.val = 2 ∨
      (R.lt t i).mem.data.val = 3) :
    (R.lt (t + 1) i).mem.data.val = 1 ∨ (R.lt (t + 1) i).mem.data.val = 2 ∨
      (R.lt (t + 1) i).mem.data.val = 3 := by
  by_cases ha : i ∈ R.act t
  · have e := congrArg (fun m => m.mem) (R.hact t i ha).2
    simp only at e
    rw [e]
    exact rootedRule_role _ _ _ h
  · rw [(R.hidle t i ha).2]
    exact h

/-- **Roles after the start phase**: every agent is settled or a group member. -/
theorem rootedRule_role_cases {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (hroot : ∀ i j, R.pos 0 i = R.pos 0 j) {t0 : ℕ} (hinit : InitState R t0) :
    ∀ t, t0 ≤ t → ∀ i, (R.lt t i).mem.data.val = 1 ∨ IsMember R t i := by
  have key : ∀ t, t0 ≤ t → ∀ i, (R.lt t i).mem.data.val = 1 ∨ (R.lt t i).mem.data.val = 2 ∨
      (R.lt t i).mem.data.val = 3 := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base =>
      intro i
      have e := congrArg View.role (hinit.2 i)
      change (viewOf (R.lt t0 i)).role = 1 ∨ (viewOf (R.lt t0 i)).role = 2 ∨
        (viewOf (R.lt t0 i)).role = 3
      rw [e]
      by_cases h0 : R.lab i = 0
      · rw [ite_eq_left h0]; exact Or.inl rfl
      · rw [ite_eq_right h0]; exact Or.inr (Or.inl rfl)
    | succ t _ ih => exact fun i => role_succ R t i (ih i)
  intro t ht i
  rcases key t ht i with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

end MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run
