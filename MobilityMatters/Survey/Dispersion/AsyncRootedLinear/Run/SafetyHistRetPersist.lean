module

public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.SafetyHist
public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.Fresh
public import MobilityMatters.Survey.Dispersion.Shared.DupFpStepmemberCases

@[expose] public section

/-!
# Runs of `rootedRule`: a designated retrace member waits in place and nobody settles meanwhile (hub task 3453 split)

Piece of the joint induction over rounds of hub task 3453 (`Run/SafetyUnique.lean`): the facts
`Agree` (all stage-`4` members carry one decision record), `FwdNever` (a designated forward
target never held a settled agent) and `RetFree` (a designated retrace target holds no settled
agent) at round `t + 1`, from `Good` at every round `≤ t`.  `Run/SafetyUnique.lean` assembles the
pieces by strong induction, so this piece may use `Good` at all earlier rounds freely.

| source | Lean name | status |
|---|---|---|
| [Pattanayak2025OptimalAsync] Alg. 2/4/5/6, Lemma 8, for `rootedRule`: only the designated helper settles | `ret_persist` | PROVED |
| (helper, thin applications of `Shared/DupFpStepmemberCases.lean`) role transitions of one activation | `rp_execute_role_one`, `rp_walk_role`, `rp_stepMember_cases`, `rp_step_role_one`, `rp_roleFin_val_one`, `rp_rule_role_one` | PROVED |
| (helper) a designated stage-`DEC` member that stays a member does not move | `rp_stepMember_dec`, `rp_execute_des`, `rp_rule_move`, `rp_rule_member_dec` | PROVED |

Proof of `ret_persist` (as `fwd_persist`).  The position: an idle member stays; an activated
member in stage `4` either executes (`execute`, which for a designated member of kind `4`/`5`
writes role `1`, excluded by the hypothesis at `t + 1`) or writes no move.  The port:
`agree_persist` keeps the whole decision record.  The settled agents: an agent of role `1` at
`t + 1` was idle (unchanged), was settled and stayed, was fresh (impossible by `freshPhase`: `i`
is in stage `4`), or was a designated member `j` in stage `4` at `t`; `Agree R t` gives
`dnew j = dnew i`, so `j = i` (injective labels), and `i` would be settled at `t + 1`.

Checked before the split by a scratch simulator of `rootedRule` (1200 runs, graphs up to 12
nodes with self-loops, synchronous / random-subset / one-at-a-time schedules, rooted starts):
`Agree`, `FwdNever`, `RetFree` never violated.  Model: fair SSYNC atomic LCM (finding A1).
-/

namespace MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run

open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.Dispersion.AsyncLinearTimeSpec
open MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Rule

/-- If `execute` turns a view whose role is not `1` into role `1` (a robot settles), then its decision record has kind neither `1` nor `6`, the robot is the designated one (`lab + 1 = dnew`), and the move written is `dport`. -/
theorem rp_execute_role_one (me : View) (hme : me.role ≠ 1) (h : (execute me).role = 1) :
    me.r.dkind ≠ 1 ∧ me.r.dkind ≠ 6 ∧ me.lab + 1 = me.r.dnew ∧
      (execute me).move = some me.r.dport := by
  apply MobilityMatters.Survey.Dispersion.Shared.dfp_execute_role_one <;> assumption

/-- `walk` never changes the role of a view. -/
theorem rp_walk_role (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View) :
    (walk deg revN me os).role = me.role := by
  apply MobilityMatters.Survey.Dispersion.Shared.dfp_walk_role <;> assumption

/-- One activation of a member either keeps its role, or the member is in stage `4` and the result is exactly `execute me`. -/
theorem rp_stepMember_cases (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View) :
    (stepMember deg revN me os).role = me.role ∨
      (me.r.stage = 4 ∧ stepMember deg revN me os = execute me) := by
  apply MobilityMatters.Survey.Dispersion.Shared.dfp_stepMember_cases <;> assumption

/-- Role dichotomy of `step` for roles below `4`: a result of role `1` comes either from an initial or settled robot that makes no move, or from a member (role `2` or `3`) in stage `4` that is designated (kind neither `1` nor `6`, `lab + 1 = dnew`) and moves along `dport`. -/
theorem rp_step_role_one (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View)
    (hlt : me.role < 4) (h : (step deg revN me os).role = 1) :
    ((me.role = 0 ∨ me.role = 1) ∧ (step deg revN me os).move = none) ∨
      ((me.role = 2 ∨ me.role = 3) ∧ me.r.stage = 4 ∧ me.r.dkind ≠ 1 ∧ me.r.dkind ≠ 6 ∧
        me.lab + 1 = me.r.dnew ∧ (step deg revN me os).move = some me.r.dport) := by
  apply MobilityMatters.Survey.Dispersion.Shared.dfp_step_role_one <;> assumption

/-- If `roleFin x` has value `1`, then `x = 1`; it lets role statements about `step` transfer to the `Fin`-valued memory of `rootedRule`. -/
theorem rp_roleFin_val_one (x : ℕ) (h : (roleFin x).val = 1) : x = 1 := by
  apply MobilityMatters.Survey.Dispersion.Shared.dfp_roleFin_val_one <;> assumption

/-- Role transitions of one activation. -/
theorem rp_rule_role_one {D deg : ℕ} {rv : Fin D → Fin D} {own : AMem rootedDs D}
    {others : Multiset (AMem rootedDs D)}
    (h : (rootedRule D deg rv own others).1.mem.data.val = 1) :
    ((own.mem.data.val = 0 ∨ own.mem.data.val = 1) ∧
        (rootedRule D deg rv own others).2 = .stay) ∨
      ((own.mem.data.val = 2 ∨ own.mem.data.val = 3) ∧ (decode own.reg).stage = 4 ∧
        (decode own.reg).dkind ≠ 1 ∧ (decode own.reg).dkind ≠ 6 ∧
        own.label.getD 0 + 1 = (decode own.reg).dnew ∧
        (rootedRule D deg rv own others).2 = toAct D (some (decode own.reg).dport)) := by
  apply MobilityMatters.Survey.Dispersion.Shared.dfp_rule_role_one <;> assumption

/-- A member in stage `DEC` executes its record or writes no move. -/
theorem rp_stepMember_dec (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View)
    (hst : me.r.stage = 4) :
    stepMember deg revN me os = execute me ∨ (stepMember deg revN me os).move = none := by
  apply MobilityMatters.Survey.Dispersion.Shared.dfp_stepMember_dec <;> assumption

/-- `execute` settles a designated member of kind not `1`, `6`. -/
theorem rp_execute_des (me : View) (h1 : me.r.dkind ≠ 1) (h6 : me.r.dkind ≠ 6)
    (hd : me.lab + 1 = me.r.dnew) : (execute me).role = 1 := by
  apply MobilityMatters.Survey.Dispersion.Shared.dfp_execute_des <;> assumption

/-- The action of `rootedRule` is `toAct` of the move computed by `step` on the viewed own memory and the other robots; it connects rule-level moves to `step`-level ones. -/
theorem rp_rule_move {D deg : ℕ} (rv : Fin D → Fin D) (own : AMem rootedDs D)
    (others : Multiset (AMem rootedDs D)) :
    (rootedRule D deg rv own others).2 =
      toAct D (step deg (sh_revOf rv) (viewOf own) (sh_osOf others)).move := by
  apply MobilityMatters.Survey.Dispersion.Shared.dfp_rule_move <;> assumption

/-- A designated member in stage `DEC` (kind not `1`, `6`) that stays a member does not move. -/
theorem rp_rule_member_dec {D deg : ℕ} {rv : Fin D → Fin D} {own : AMem rootedDs D}
    {others : Multiset (AMem rootedDs D)}
    (hrole : own.mem.data.val = 2 ∨ own.mem.data.val = 3) (hst : (decode own.reg).stage = 4)
    (h1 : (decode own.reg).dkind ≠ 1) (h6 : (decode own.reg).dkind ≠ 6)
    (hd : own.label.getD 0 + 1 = (decode own.reg).dnew)
    (hcur : (rootedRule D deg rv own others).1.mem.data.val = 2 ∨
      (rootedRule D deg rv own others).1.mem.data.val = 3) :
    (rootedRule D deg rv own others).2 = .stay := by
  exact MobilityMatters.Survey.Dispersion.Shared.dfp_rule_member_dec hrole hst h1 h6 hd hcur

/-- **A waiting retrace member**: a member designated for a retrace move at rounds `t` and
`t + 1` did not move, kept `dport`, and every agent settled at `t + 1` was settled at `t` on the
same node. -/
theorem ret_persist {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (hroot : ∀ i j, R.pos 0 i = R.pos 0 j) (t : ℕ) (i : Fin k)
    (hgood : ∀ s ≤ t, Good R s) (hagree : Agree R (t + 1))
    (hprev : ((R.lt t i).mem.data.val = 2 ∨ (R.lt t i).mem.data.val = 3) ∧
      (decode (R.lt t i).reg).stage = 4 ∧
      ((decode (R.lt t i).reg).dkind = 4 ∨ (decode (R.lt t i).reg).dkind = 5) ∧
      R.lab i + 1 = (decode (R.lt t i).reg).dnew)
    (hcur : ((R.lt (t + 1) i).mem.data.val = 2 ∨ (R.lt (t + 1) i).mem.data.val = 3) ∧
      (decode (R.lt (t + 1) i).reg).stage = 4 ∧
      ((decode (R.lt (t + 1) i).reg).dkind = 4 ∨ (decode (R.lt (t + 1) i).reg).dkind = 5) ∧
      R.lab i + 1 = (decode (R.lt (t + 1) i).reg).dnew) :
    R.pos (t + 1) i = R.pos t i ∧
      (decode (R.lt (t + 1) i).reg).dport = (decode (R.lt t i).reg).dport ∧
      ∀ j, (R.lt (t + 1) j).mem.data.val = 1 →
        (R.lt t j).mem.data.val = 1 ∧ R.pos (t + 1) j = R.pos t j := by
  obtain ⟨hr, hs4, hk45, hd⟩ := hprev
  have hk1 : (decode (R.lt t i).reg).dkind ≠ 1 := by omega
  have hk6 : (decode (R.lt t i).reg).dkind ≠ 6 := by omega
  have hlabi : (R.lt t i).label.getD 0 = R.lab i := by rw [R.label_eq]; rfl
  have hc : (R.lt (t + 1) i).mem.data.val ≠ 1 := by rcases hcur.1 with h | h <;> omega
  refine ⟨?_, ?_, ?_⟩
  · by_cases hi : i ∈ R.act t
    · obtain ⟨hp, hl⟩ := R.hact t i hi
      have hm := (congrArg (fun m : AMem rootedDs D => m.mem) hl).trans (sh_relabel_mem _ _)
      have h1 := hcur.1
      rw [hm] at h1
      rw [hp, rp_rule_member_dec hr hs4 hk1 hk6 (by rw [hlabi]; exact hd) h1]
      rfl
    · exact (R.hidle t i hi).1
  · have h := agree_persist R hroot t i ⟨hr, hs4⟩ ⟨hcur.1, hcur.2.1⟩
    have h2 := congrArg (fun l => l.getD 1 0) h
    simpa [decRec] using h2
  · intro j hj
    by_cases hja : j ∈ R.act t
    · obtain ⟨hp, hl⟩ := R.hact t j hja
      have hm := (congrArg (fun m : AMem rootedDs D => m.mem) hl).trans (sh_relabel_mem _ _)
      have hj' := hj
      rw [hm] at hj'
      rcases rp_rule_role_one hj' with ⟨h01 | h01, hmv⟩ | ⟨h23, hs, -, -, c, -⟩
      · exfalso
        have hf := freshPhase R hroot t ⟨j, h01⟩
        rcases hf.2 i with h | ⟨h, -⟩ | ⟨-, h⟩ <;> omega
      · exact ⟨h01, by rw [hp, hmv]; rfl⟩
      · exfalso
        have hag := (hgood t le_rfl).1 i j hr hs4 h23 hs
        have h2 := congrArg (fun l => l.getD 2 0) hag
        simp only [decRec] at h2
        have hlabj : (R.lt t j).label.getD 0 = R.lab j := by rw [R.label_eq]; rfl
        rw [hlabj] at c
        have hji : j = i := R.hlab (by simp at h2; omega)
        subst hji
        exact hc hj
    · obtain ⟨hp, hl⟩ := R.hidle t j hja
      rw [hl] at hj
      exact ⟨hj, hp⟩

end MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run
