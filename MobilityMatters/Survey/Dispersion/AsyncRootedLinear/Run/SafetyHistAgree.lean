module

public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.SafetyHist
public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.SafetyHistAgreeDfs
public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.SafetyHistAgreeRet
public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.SafetyHistAgreeVac
public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.TraversalCertificate

@[expose] public section

/-!
# Runs of `rootedRule`: a fresh decision record agrees with every stage-DEC member (hub task 3453 split)

Piece of the joint induction over rounds of hub task 3453 (`Run/SafetyUnique.lean`): the facts
`Agree` (all stage-`4` members carry one decision record), `FwdNever` (a designated forward
target never held a settled agent) and `RetFree` (a designated retrace target holds no settled
agent) at round `t + 1`, from `Good` at every round `≤ t`.  `Run/SafetyUnique.lean` assembles the
pieces by strong induction, so this piece may use `Good` at all earlier rounds freely.

| source | Lean name | status |
|---|---|---|
| [Pattanayak2025OptimalAsync] Alg. 2/4/5/6, Lemma 8, for `rootedRule`: the barrier (`inSt [3, 4]`, `inSt [0, 4]`, the owner's `decs.length == G`) makes every decision of one batch read the same input | `agree_fresh` | PROVED (from the subtasks #3652 `agree_fresh_dfs`, #3653 `agree_fresh_ret`, #3654 `agree_fresh_vac`) |
| (helper) a member entering stage `DEC` was settled, or a member in stage `3` or `0` | `ha_fresh_cases`, `ha_rule_fresh` | PROVED |
| (helper) `walk`, `stepInit`, `stepMember` from other stages never write stage `4` | `ha_walk_stage`, `ha_stepInit_stage`, `ha_stepMember_stage` | PROVED |

Proof: `ha_fresh_cases` classifies the entry (an idle agent keeps its light; a fresh agent's
`stepInit` writes stage `0`; `walk` writes the old stage or `3`; `stepMember` from stage `1`
writes `1`, `2` or `3`, from stages `≥ 5` keeps the stage; `finish` clamps at `kk + D + 8 ≥ 8`, so
stage `4` is written only as `4`); the three kinds are the subtasks.

Checked before the split by a scratch simulator of `rootedRule` (1200 runs, graphs up to 12
nodes with self-loops, synchronous / random-subset / one-at-a-time schedules, rooted starts):
`Agree`, `FwdNever`, `RetFree` never violated.  Model: fair SSYNC atomic LCM (finding A1).
-/

namespace MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run

open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.Dispersion.AsyncLinearTimeSpec
open MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Rule

/-- Writing one of the saved arrival ports `s1`–`s5` of a register (`setS`, which leaves the
register alone for an index outside `1`–`5`) does not change its stage. -/
theorem ha_setS_stage (r : Reg) (i q : ℕ) : (setS r i q).stage = r.stage := by
  unfold setS; split <;> rfl

/-- Pushing an arrival port on the way back (`push`, which writes `s (slen + 1)` and advances
`slen`) does not change the stage: it only records the return path. -/
theorem ha_push_stage (r : Reg) (q : ℕ) : (push r q).stage = r.stage := by
  simp only [push]; exact ha_setS_stage _ _ _

/-- One activation of a scout on its walk (`walk`) keeps the agent's stage, or writes stage `3`
when the probe's move has just been made.  So the walk never reaches stage `4`. -/
theorem ha_walk_stage (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View) :
    (walk deg revN me os).reg.stage = me.r.stage ∨ (walk deg revN me os).reg.stage = 3 := by
  unfold walk
  dsimp only
  repeat' (first | split_ifs | split)
  all_goals simp [ha_push_stage]

/-- A fresh agent's initialisation (`stepInit`) starts it in stage `0`, whatever its role. -/
theorem ha_stepInit_stage (me : View) (os : List View) : (stepInit me os).reg.stage = 0 := by
  unfold stepInit; dsimp only; split <;> rfl

/-- A member step (`stepMember`) never writes stage `4` from a stage other than `0`, `3` or `4`:
from stage `2` it continues the walk (stage `2` or `3`), from stage `1` it writes `1`, `2` or `3`,
and from stages `≥ 5` it keeps its stage.  This is what keeps a settled stage-`4` record from
being re-entered by an agent that was not in a decision stage. -/
theorem ha_stepMember_stage (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View)
    (h0 : me.r.stage ≠ 0) (h3 : me.r.stage ≠ 3) (h4 : me.r.stage ≠ 4) :
    (stepMember deg revN me os).reg.stage ≠ 4 := by
  unfold stepMember
  dsimp only
  by_cases h2 : me.r.stage = 2
  · rw [ite_eq_left_of_eq_true _ _ (eq_true (by simp [h2]))]
    rcases ha_walk_stage deg revN me os with h | h <;> omega
  · rw [ite_eq_right_of_eq_false _ _ (eq_false (by simp [h2]))]
    by_cases hm : (me.r.mode == 0) = true
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hm)]
      split
      all_goals first | omega | exact h4 | (split_ifs <;> simp [h4])
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hm)]
      split
      · exact h4
      · split
        all_goals omega

/-- Rule-level classification of an entry into stage `4`: if one application of `rootedRule` to a
register that was not already a settled stage-`4` record produces a settled stage-`4` record, then
the agent was a fresh joiner (role `1`), or it held a settled role (`2` or `3`) already and was in
stage `0` (initialisation) or stage `3` (the probe's move).  It reduces the claim to the three
per-kind stage facts `ha_stepInit_stage`, `ha_walk_stage` and `ha_stepMember_stage`. -/
theorem ha_rule_fresh {D deg : ℕ} {rv : Fin D → Fin D} (own : AMem rootedDs D)
    (others : Multiset (AMem rootedDs D))
    (hnew : ¬ ((own.mem.data.val = 2 ∨ own.mem.data.val = 3) ∧ (decode own.reg).stage = 4))
    (hcur : ((rootedRule D deg rv own others).1.mem.data.val = 2 ∨
        (rootedRule D deg rv own others).1.mem.data.val = 3) ∧
      (decode (rootedRule D deg rv own others).1.reg).stage = 4) :
    own.mem.data.val = 1 ∨ ((own.mem.data.val = 2 ∨ own.mem.data.val = 3) ∧
      ((decode own.reg).stage = 0 ∨ (decode own.reg).stage = 3)) := by
  rw [sh_rule_reg, decode_encode] at hcur
  have hs2 := hcur.2
  simp only [finish, sh_stage_clamp] at hs2
  have hs : (step deg (sh_revOf rv) (viewOf own) (sh_osOf others)).reg.stage = 4 := by omega
  have hrole : (viewOf own).role = own.mem.data.val := rfl
  have hst : (viewOf own).r.stage = (decode own.reg).stage := rfl
  have hlt : own.mem.data.val < 4 := own.mem.data.isLt
  obtain h | h | h | h : own.mem.data.val = 0 ∨ own.mem.data.val = 1 ∨
      own.mem.data.val = 2 ∨ own.mem.data.val = 3 := by omega
  · rw [show step deg (sh_revOf rv) (viewOf own) (sh_osOf others) =
        stepInit (viewOf own) (sh_osOf others) by simp [step, hrole, h], ha_stepInit_stage] at hs
    omega
  · exact Or.inl h
  · right
    refine ⟨Or.inl h, ?_⟩
    by_contra hc
    push Not at hc
    have h4 : (decode own.reg).stage ≠ 4 := fun h4 => hnew ⟨Or.inl h, h4⟩
    rw [show step deg (sh_revOf rv) (viewOf own) (sh_osOf others) =
        stepMember deg (sh_revOf rv) (viewOf own) (sh_osOf others) by simp [step, hrole, h]] at hs
    exact ha_stepMember_stage _ _ _ _ (hst ▸ hc.1) (hst ▸ hc.2) (hst ▸ h4) hs
  · right
    refine ⟨Or.inr h, ?_⟩
    by_contra hc
    push Not at hc
    have h4 : (decode own.reg).stage ≠ 4 := fun h4 => hnew ⟨Or.inr h, h4⟩
    rw [show step deg (sh_revOf rv) (viewOf own) (sh_osOf others) =
        stepMember deg (sh_revOf rv) (viewOf own) (sh_osOf others) by simp [step, hrole, h]] at hs
    exact ha_stepMember_stage _ _ _ _ (hst ▸ hc.1) (hst ▸ hc.2) (hst ▸ h4) hs

/-- Run-level classification of an entry into stage `4`: a member that at round `t + 1` is
settled (role `2` or `3`) in stage `4`, and was not already such a record at round `t`, either
was a fresh joiner (role `1`) or was settled and in stage `0` or `3` at round `t`.  An idle
agent keeps its light, and an active agent is handled by `ha_rule_fresh`.  The three cases are
the subtasks `agree_fresh_vac`, `agree_fresh_ret` and `agree_fresh_dfs`. -/
theorem ha_fresh_cases {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ)
    (i : Fin k)
    (hnew : ¬ (((R.lt t i).mem.data.val = 2 ∨ (R.lt t i).mem.data.val = 3) ∧
      (decode (R.lt t i).reg).stage = 4))
    (hi : ((R.lt (t + 1) i).mem.data.val = 2 ∨ (R.lt (t + 1) i).mem.data.val = 3) ∧
      (decode (R.lt (t + 1) i).reg).stage = 4) :
    (R.lt t i).mem.data.val = 1 ∨ (((R.lt t i).mem.data.val = 2 ∨ (R.lt t i).mem.data.val = 3) ∧
      ((decode (R.lt t i).reg).stage = 0 ∨ (decode (R.lt t i).reg).stage = 3)) := by
  by_cases ha : i ∈ R.act t
  · have hreg : (R.lt (t + 1) i).reg = (rootedRule D (R.G.degree (R.pos t i))
        (R.G.rev (R.pos t i)) (R.lt t i) (coLights (R.pos t) (R.lt t) i)).1.reg :=
      (congrArg (fun m : AMem rootedDs D => m.reg) (R.hact t i ha).2).trans (sh_relabel_reg _ _)
    have hmem : (R.lt (t + 1) i).mem = (rootedRule D (R.G.degree (R.pos t i))
        (R.G.rev (R.pos t i)) (R.lt t i) (coLights (R.pos t) (R.lt t) i)).1.mem :=
      (congrArg (fun m : AMem rootedDs D => m.mem) (R.hact t i ha).2).trans (sh_relabel_mem _ _)
    rw [hreg, hmem] at hi
    exact ha_rule_fresh _ _ hnew hi
  · exfalso
    rw [(R.hidle t i ha).2] at hi
    exact hnew hi

/-- **A fresh record agrees**: a member that enters stage `DEC` in round `t` (a DFS decision at
stage `RET`, a vacating owner, a Retrace decision at stage `ARR`) records the same decision as
every member in stage `DEC` at round `t + 1`. -/
theorem agree_fresh {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (hroot : ∀ i j, R.pos 0 i = R.pos 0 j) (t : ℕ)
    (hgood : ∀ s ≤ t, Good R s) (i j : Fin k)
    (hnew : ¬ (((R.lt t i).mem.data.val = 2 ∨ (R.lt t i).mem.data.val = 3) ∧
      (decode (R.lt t i).reg).stage = 4))
    (hi : ((R.lt (t + 1) i).mem.data.val = 2 ∨ (R.lt (t + 1) i).mem.data.val = 3) ∧
      (decode (R.lt (t + 1) i).reg).stage = 4)
    (hj : ((R.lt (t + 1) j).mem.data.val = 2 ∨ (R.lt (t + 1) j).mem.data.val = 3) ∧
      (decode (R.lt (t + 1) j).reg).stage = 4) :
    decRec (decode (R.lt (t + 1) i).reg) = decRec (decode (R.lt (t + 1) j).reg) := by
  rcases ha_fresh_cases R t i hnew hi with h | ⟨hm, h | h⟩
  · exact agree_fresh_vac R hroot t hgood i j h hi hj
  · exact agree_fresh_ret R hroot t hgood i j ⟨hm, h⟩ hi hj
  · exact agree_fresh_dfs R hroot t hgood i j ⟨hm, h⟩ hi hj

end MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run
