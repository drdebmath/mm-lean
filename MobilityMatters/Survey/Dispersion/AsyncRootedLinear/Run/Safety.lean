module

public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.Stable
public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.SafetyCore
public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.Fresh

@[expose] public section

/-!
# Runs of `rootedRule`: settled agents sit on distinct nodes (hub task 3406 split)

| source | Lean name | status |
|---|---|---|
| (helper) role transitions of one activation: settled out of fresh/settled (stay) or designated (execute) | `rootedRule_role_one`, `settled_cases` | PROVED |
| (helper) settled agents are on distinct nodes at every round | `settled_distinct` | PROVED (from `targetsFree` #3437 and `freshPhase`/`fresh_settles_zero` #3438, both sorry-free) |
| [Pattanayak2025OptimalAsync] Alg. 5/6 (each node has at most one owner), for `rootedRule` | `allSettled_injective` | PROVED (model: fair SSYNC atomic LCM, finding A1) |

Model: fair SSYNC atomic LCM (finding A1), co-located lights only. Proof: by induction on the
round, an agent settled at `t + 1` was settled and stayed, was fresh (then it has label `0` and
`FreshPhase` holds), or was a designated member that went to its target (`TargetsFree`).
-/

namespace MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run

open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.Dispersion.AsyncLinearTimeSpec
open MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Rule

theorem execute_role_one (me : View) (hme : me.role ≠ 1) (h : (execute me).role = 1) :
    me.r.dkind ≠ 1 ∧ me.r.dkind ≠ 6 ∧ me.lab + 1 = me.r.dnew ∧
      (execute me).move = some me.r.dport := by
  dsimp only [execute] at h ⊢
  split_ifs at h ⊢ <;> simp_all

theorem safety_walk_role (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View) :
    (walk deg revN me os).role = me.role := by
  unfold walk
  dsimp only
  repeat' split
  all_goals rfl

theorem stepMember_cases (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View) :
    (stepMember deg revN me os).role = me.role ∨
      (me.r.stage = 4 ∧ stepMember deg revN me os = execute me) := by
  unfold stepMember
  dsimp only
  repeat' split
  all_goals first
    | exact Or.inl rfl
    | exact Or.inl (safety_walk_role _ _ _ _)
    | exact Or.inr ⟨by assumption, rfl⟩

theorem step_role_one (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View)
    (hlt : me.role < 4) (h : (step deg revN me os).role = 1) :
    ((me.role = 0 ∨ me.role = 1) ∧ (step deg revN me os).move = none) ∨
      ((me.role = 2 ∨ me.role = 3) ∧ me.r.stage = 4 ∧ me.r.dkind ≠ 1 ∧ me.r.dkind ≠ 6 ∧
        me.lab + 1 = me.r.dnew ∧ (step deg revN me os).move = some me.r.dport) := by
  obtain h0 | h0 | h0 | h0 : me.role = 0 ∨ me.role = 1 ∨ me.role = 2 ∨ me.role = 3 := by omega
  · have e : step deg revN me os = stepInit me os := by simp only [step, h0]
    rw [e] at h ⊢
    refine Or.inl ⟨Or.inl h0, ?_⟩
    dsimp only [stepInit]
    split_ifs
    all_goals rfl
  · have e : step deg revN me os = stepSettled deg revN me os := by simp only [step, h0]
    rw [e] at h ⊢
    refine Or.inl ⟨Or.inr h0, ?_⟩
    dsimp only [stepSettled]
    repeat' split
    all_goals rfl
  all_goals
    have e : step deg revN me os = stepMember deg revN me os := by simp only [step, h0]
    rw [e] at h ⊢
    rcases stepMember_cases deg revN me os with h2 | ⟨hs, he⟩
    · omega
    · rw [he] at h ⊢
      obtain ⟨a, b, c, d⟩ := execute_role_one me (by omega) h
      exact Or.inr ⟨by omega, hs, a, b, c, d⟩

theorem roleFin_val_one (x : ℕ) (h : (roleFin x).val = 1) : x = 1 := by
  unfold roleFin at h
  split_ifs at h
  simp_all

/-- **Role transitions of one activation**: an agent that comes out settled was fresh or settled
and stays, or was a designated member and leaves by its recorded port. -/
theorem rootedRule_role_one {D deg : ℕ} {rv : Fin D → Fin D} {own : AMem rootedDs D}
    {others : Multiset (AMem rootedDs D)}
    (h : (rootedRule D deg rv own others).1.mem.data.val = 1) :
    ((own.mem.data.val = 0 ∨ own.mem.data.val = 1) ∧
        (rootedRule D deg rv own others).2 = .stay) ∨
      ((own.mem.data.val = 2 ∨ own.mem.data.val = 3) ∧ (decode own.reg).stage = 4 ∧
        (decode own.reg).dkind ≠ 1 ∧ (decode own.reg).dkind ≠ 6 ∧
        own.label.getD 0 + 1 = (decode own.reg).dnew ∧
        (rootedRule D deg rv own others).2 = toAct D (some (decode own.reg).dport)) := by
  have hlt : (viewOf own).role < 4 := own.mem.data.isLt
  dsimp only [rootedRule] at h ⊢
  rcases step_role_one _ _ _ _ hlt (roleFin_val_one _ h) with ⟨hr, hm⟩ | ⟨hr, hs, a, b, c, hm⟩
  · exact Or.inl ⟨hr, by rw [hm]; rfl⟩
  · exact Or.inr ⟨hr, hs, a, b, c, by rw [hm]; rfl⟩

/-- An agent settled at round `t + 1` was settled at `t` and did not move, or was fresh, active
and did not move, or was designated and went to its target. -/
theorem settled_cases {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ)
    (i : Fin k) (h : (R.lt (t + 1) i).mem.data.val = 1) :
    ((R.lt t i).mem.data.val = 1 ∧ R.pos (t + 1) i = R.pos t i) ∨
      ((R.lt t i).mem.data.val = 0 ∧ i ∈ R.act t ∧ R.pos (t + 1) i = R.pos t i) ∨
      (Designated R t i ∧ R.pos (t + 1) i = target R t i) := by
  by_cases hi : i ∈ R.act t
  · obtain ⟨hp, hl⟩ := R.hact t i hi
    rw [hl] at h
    have h' : (rootedRule D (R.G.degree (R.pos t i)) (R.G.rev (R.pos t i)) (R.lt t i)
        (coLights (R.pos t) (R.lt t) i)).1.mem.data.val = 1 := h
    rcases rootedRule_role_one h' with ⟨h01 | h01, hm⟩ | ⟨h23, hs, a, b, c, hm⟩
    · refine Or.inr (Or.inl ⟨h01, hi, ?_⟩)
      rw [hp, hm]
      rfl
    · refine Or.inl ⟨h01, ?_⟩
      rw [hp, hm]
      rfl
    · have hlab : (R.lt t i).label.getD 0 = R.lab i := by rw [R.label_eq]; rfl
      refine Or.inr (Or.inr ⟨⟨h23, hs, a, b, by rw [← hlab]; exact c⟩, ?_⟩)
      rw [hp, hm]
      rfl
  · obtain ⟨hp, hl⟩ := R.hidle t i hi
    rw [hl] at h
    exact Or.inl ⟨h, hp⟩

/-- **The invariant**: at every round, settled agents are on pairwise distinct nodes. -/
theorem settled_distinct {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (hroot : ∀ i j, R.pos 0 i = R.pos 0 j) :
    ∀ t i j, i ≠ j → (R.lt t i).mem.data.val = 1 → (R.lt t j).mem.data.val = 1 →
      R.pos t i ≠ R.pos t j := by
  intro t
  induction t with
  | zero =>
    intro i j _ hi _
    have h0 : (R.lt 0 i).mem.data.val = 0 := by rw [R.hlt0 i]; rfl
    omega
  | succ t ih =>
    intro i j hij hi hj
    have hTF := targetsFree R hroot t
    rcases settled_cases R t i hi with ⟨ai, pi⟩ | ⟨bi, acti, pi⟩ | ⟨ci, pi⟩ <;>
      rcases settled_cases R t j hj with ⟨aj, pj⟩ | ⟨bj, actj, pj⟩ | ⟨cj, pj⟩ <;>
      rw [pi, pj]
    · exact ih i j hij ai aj
    · have li : R.lab i = 0 := by
        rcases (freshPhase R hroot t ⟨j, bj⟩).2 i with h | h | h
        · omega
        · exact h.2
        · omega
      exact absurd (R.hlab (li.trans (fresh_settles_zero R hroot actj bj hj).symm)) hij
    · exact (hTF j cj).1 i ai
    · have lj : R.lab j = 0 := by
        rcases (freshPhase R hroot t ⟨i, bi⟩).2 j with h | h | h
        · omega
        · exact h.2
        · omega
      exact absurd (R.hlab ((fresh_settles_zero R hroot acti bi hi).trans lj.symm)) hij
    · exact absurd (R.hlab ((fresh_settles_zero R hroot acti bi hi).trans
        (fresh_settles_zero R hroot actj bj hj).symm)) hij
    · obtain ⟨h23, hs, -⟩ := cj
      rcases (freshPhase R hroot t ⟨i, bi⟩).2 j with h | h | h <;> omega
    · exact Ne.symm ((hTF i ci).1 j aj)
    · obtain ⟨h23, hs, -⟩ := ci
      rcases (freshPhase R hroot t ⟨j, bj⟩).2 i with h | h | h <;> omega
    · exact Ne.symm ((hTF i ci).2 j (Ne.symm hij) cj)

/-- **Safety**: on a run from a rooted start, whenever every agent is settled, no two agents
share a node. -/
theorem allSettled_injective {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (hroot : ∀ i j, R.pos 0 i = R.pos 0 j) {t : ℕ} (h : AllSettled R t) :
    ∀ i j, i ≠ j → R.pos t i ≠ R.pos t j := by
  exact fun i j hij => settled_distinct R hroot t i j hij (h i) (h j)

end MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run
