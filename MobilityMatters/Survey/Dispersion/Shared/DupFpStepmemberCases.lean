module

public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.SafetyHist

@[expose] public section

/-!
# Shared role lemmas of `stepMember`/`step`/`rootedRule` for the persistence pieces

Proved once; `Run/SafetyHistFwdPersist.lean` and `Run/SafetyHistRetPersist.lean` keep their old
names as thin applications.

| source | Lean name | status |
|---|---|---|
| (helper) role transitions of one activation | `dfp_execute_role_one`, `dfp_walk_role`, `dfp_stepMember_cases`, `dfp_step_role_one`, `dfp_roleFin_val_one`, `dfp_rule_role_one` | PROVED |
| (helper) a designated stage-`DEC` member that stays a member does not move | `dfp_stepMember_dec`, `dfp_execute_des`, `dfp_rule_move`, `dfp_rule_member_dec` | PROVED |
| (moved dependencies) | `dfp_execute_role_one` (`execute_role_one`), `dfp_walk_role` (`walk_role`), `dfp_roleFin_val_one` (`roleFin_val_one`), `dfp_execute_des` (`execute_des`), `dfp_rule_move` (`rule_move`) | PROVED |
-/

namespace MobilityMatters.Survey.Dispersion.Shared

open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.Dispersion.AsyncLinearTimeSpec
open MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Rule
open MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run

/-- If `execute` turns a non-settled view into role `1`, the record is a designated one of kind not `1`, `6` (`lab + 1 = dnew`) and the move is its `dport`. -/
theorem dfp_execute_role_one (me : View) (hme : me.role ≠ 1) (h : (execute me).role = 1) :
    me.r.dkind ≠ 1 ∧ me.r.dkind ≠ 6 ∧ me.lab + 1 = me.r.dnew ∧
      (execute me).move = some me.r.dport := by
  dsimp only [execute] at h ⊢
  split_ifs at h ⊢ <;> simp_all

/-- `walk` never changes the role of the view. -/
theorem dfp_walk_role (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View) :
    (walk deg revN me os).role = me.role := by
  unfold walk
  dsimp only
  repeat' split
  all_goals rfl

/-- `stepMember` keeps the role, or the member is in stage `4` and `stepMember` is `execute`. -/
theorem dfp_stepMember_cases (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View) :
    (stepMember deg revN me os).role = me.role ∨
      (me.r.stage = 4 ∧ stepMember deg revN me os = execute me) := by
  unfold stepMember
  dsimp only
  repeat' split
  all_goals first
    | exact Or.inl rfl
    | exact Or.inl (dfp_walk_role _ _ _ _)
    | exact Or.inr ⟨by assumption, rfl⟩

/-- Role transitions of `step` into role `1` for roles below `4`: an idle or settled view stays without a move, or a designated member in stage `4` (kind not `1`, `6`) settles and moves along `dport`. -/
theorem dfp_step_role_one (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View)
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
    rcases dfp_stepMember_cases deg revN me os with h2 | ⟨hs, he⟩
    · omega
    · rw [he] at h ⊢
      obtain ⟨a, b, c, d⟩ := dfp_execute_role_one me (by omega) h
      exact Or.inr ⟨by omega, hs, a, b, c, d⟩

/-- If `roleFin x` has value `1`, then `x = 1`. -/
theorem dfp_roleFin_val_one (x : ℕ) (h : (roleFin x).val = 1) : x = 1 := by
  unfold roleFin at h
  split_ifs at h
  simp_all

/-- Role transitions of one activation. -/
theorem dfp_rule_role_one {D deg : ℕ} {rv : Fin D → Fin D} {own : AMem rootedDs D}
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
  rcases dfp_step_role_one _ _ _ _ hlt (dfp_roleFin_val_one _ h) with ⟨hr, hm⟩ | ⟨hr, hs, a, b, c, hm⟩
  · exact Or.inl ⟨hr, by rw [hm]; rfl⟩
  · exact Or.inr ⟨hr, hs, a, b, c, by rw [hm]; rfl⟩

/-- A member in stage `DEC` executes its record or writes no move. -/
theorem dfp_stepMember_dec (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View)
    (hst : me.r.stage = 4) :
    stepMember deg revN me os = execute me ∨ (stepMember deg revN me os).move = none := by
  unfold stepMember
  dsimp only
  simp only [hst]
  repeat' split
  all_goals first
    | exact Or.inl rfl
    | exact Or.inr rfl
    | simp_all

/-- `execute` settles a designated member of kind not `1`, `6`. -/
theorem dfp_execute_des (me : View) (h1 : me.r.dkind ≠ 1) (h6 : me.r.dkind ≠ 6)
    (hd : me.lab + 1 = me.r.dnew) : (execute me).role = 1 := by
  simp [execute, h1, h6, hd]

/-- The move of `rootedRule` is `toAct` of the move written by `step` on the view of `own` and the others; it is the bridge from the rule to `step`. -/
theorem dfp_rule_move {D deg : ℕ} (rv : Fin D → Fin D) (own : AMem rootedDs D)
    (others : Multiset (AMem rootedDs D)) :
    (rootedRule D deg rv own others).2 =
      toAct D (step deg (sh_revOf rv) (viewOf own) (sh_osOf others)).move := by
  unfold rootedRule; with_reducible rfl

/-- A designated member in stage `DEC` (kind not `1`, `6`) that stays a member does not move. -/
theorem dfp_rule_member_dec {D deg : ℕ} {rv : Fin D → Fin D} {own : AMem rootedDs D}
    {others : Multiset (AMem rootedDs D)}
    (hrole : own.mem.data.val = 2 ∨ own.mem.data.val = 3) (hst : (decode own.reg).stage = 4)
    (h1 : (decode own.reg).dkind ≠ 1) (h6 : (decode own.reg).dkind ≠ 6)
    (hd : own.label.getD 0 + 1 = (decode own.reg).dnew)
    (hcur : (rootedRule D deg rv own others).1.mem.data.val = 2 ∨
      (rootedRule D deg rv own others).1.mem.data.val = 3) :
    (rootedRule D deg rv own others).2 = .stay := by
  have hv : (viewOf own).role = own.mem.data.val := rfl
  have hs : step deg (sh_revOf rv) (viewOf own) (sh_osOf others) =
      stepMember deg (sh_revOf rv) (viewOf own) (sh_osOf others) := by
    rcases hrole with h | h <;> simp only [step, hv, h]
  rw [sh_rule_role, hs] at hcur
  rw [dfp_rule_move, hs]
  rcases dfp_stepMember_dec deg (sh_revOf rv) (viewOf own) (sh_osOf others) hst with he | hm
  · exfalso
    rw [he, dfp_execute_des (viewOf own) h1 h6 hd] at hcur
    simp [roleFin, rootedDs] at hcur
  · rw [hm]; rfl

end MobilityMatters.Survey.Dispersion.Shared
