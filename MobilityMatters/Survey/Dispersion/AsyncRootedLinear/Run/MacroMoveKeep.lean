module

public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.Barrier
public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.SafetyHist

@[expose] public section

/-!
# Preserve a decision record across an activation

| source | Lean name | status |
|---|---|---|
| [Pattanayak2025OptimalAsync Thm 2 p. 19, Lemma 8, Alg. 4-6] (rule verification) | `macroMove_kept_decision` | PROVED |
| (helper) `execute` settles, clears the stage, or does not move | `mk_execute_cases` | PROVED |
| (helper) one step of a stage-`DEC` member settles, clears the stage, or does not move | `mk_step_dec` | PROVED |

Proof: an idle member keeps its light and node.  An activated member that is again a member in
stage `DEC` keeps its decision record by `sh_rule_keep` (Run/SafetyHist.lean: idle, wait and the
helper-owner's self-acknowledgement `decideDfs.oreg` keep `dkind`, `dport`; `finish` does not clamp
them).  Its move is `none` by `mk_step_dec`: every branch with a move (`execute` of a recorded
move) either settles (role `1`) or writes stage `0`, and `finish` keeps stage `0`.
The hypotheses `hinit`, `hbasic`, `ht` are not needed: the register bound used is per light
(`sh_run_selfOk`).
Model: fair SSYNC atomic LCM, co-located lights only.
-/

namespace MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run

open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.Dispersion.AsyncLinearTimeSpec
open MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Rule

/-- Helper: for any view `me`, the result of `execute me` either settles (role `1`), clears the stage (stage `0`), or makes no move. Used by `mk_step_dec` for every branch that records a move. -/
theorem mk_execute_cases (me : View) :
    (execute me).role = 1 ∨ (execute me).reg.stage = 0 ∨ (execute me).move = none := by
  unfold execute
  dsimp only
  split_ifs <;> simp [homeOnly, clearDec, clearScout]

/-- Helper: one `step` of a member (role `2` or `3`) in stage `DEC` (stage `4`) either settles (role `1`), writes stage `0`, or does not move. Used in `macroMove_kept_decision` to show the activation produces no move. -/
theorem mk_step_dec (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View)
    (hrole : me.role = 2 ∨ me.role = 3) (hst : me.r.stage = 4) :
    (step deg revN me os).role = 1 ∨ (step deg revN me os).reg.stage = 0 ∨
      (step deg revN me os).move = none := by
  have hs : step deg revN me os = stepMember deg revN me os := by
    rcases hrole with h | h <;> simp [step, h]
  rw [hs]
  unfold stepMember
  dsimp only
  simp only [hst]
  repeat' split
  all_goals first
    | exact mk_execute_cases me
    | simp_all

/-- A member in stage `DEC` at time `t` that is still a member in stage `DEC` at `t + 1` keeps its decision record (`dkind`, `dport`) and its node. Idle robots keep everything; activated ones keep the record by `sh_rule_keep` and do not move by `mk_step_dec`. Proof-rule verification step for Pattanayak2025OptimalAsync Thm 2. -/
theorem macroMove_kept_decision {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    {t0 : ℕ} (hinit : InitState R t0)
    (hbasic : ∀ u, t0 ≤ u → ∀ i, (decode (R.lt u i).reg).kk = k ∧
      1 ≤ (R.lt u i).mem.data.val ∧ (R.lt u i).mem.data.val ≤ 3)
    {t : ℕ} (ht : t0 ≤ t) (i : Fin k)
    (hold : IsMember R t i) (holdStage : (decode (R.lt t i).reg).stage = 4)
    (hnew : IsMember R (t + 1) i) (hnewStage : (decode (R.lt (t + 1) i).reg).stage = 4) :
    (decode (R.lt (t + 1) i).reg).dkind = (decode (R.lt t i).reg).dkind ∧
    (decode (R.lt (t + 1) i).reg).dport = (decode (R.lt t i).reg).dport ∧ R.pos (t + 1) i = R.pos t i := by
  have hunused : _ ∧ _ ∧ _ := ⟨hinit, hbasic, ht⟩
  clear hunused hinit hbasic ht
  by_cases hi : i ∈ R.act t
  · have hreg : (R.lt (t + 1) i).reg = (rootedRule D (R.G.degree (R.pos t i))
        (R.G.rev (R.pos t i)) (R.lt t i) (coLights (R.pos t) (R.lt t) i)).1.reg :=
      (congrArg (fun m : AMem rootedDs D => m.reg) (R.hact t i hi).2).trans (sh_relabel_reg _ _)
    have hmem : (R.lt (t + 1) i).mem = (rootedRule D (R.G.degree (R.pos t i))
        (R.G.rev (R.pos t i)) (R.lt t i) (coLights (R.pos t) (R.lt t) i)).1.mem :=
      (congrArg (fun m : AMem rootedDs D => m.mem) (R.hact t i hi).2).trans (sh_relabel_mem _ _)
    have hcur : ((R.lt (t + 1) i).mem.data.val = 2 ∨ (R.lt (t + 1) i).mem.data.val = 3) ∧
        (decode (R.lt (t + 1) i).reg).stage = 4 := ⟨hnew, hnewStage⟩
    rw [hreg, hmem] at hcur
    have hrec := sh_rule_keep _ _ hold holdStage (sh_run_selfOk R t i) hcur
    rw [← hreg] at hrec
    simp only [decRec, List.cons.injEq] at hrec
    refine ⟨hrec.1, hrec.2.1, ?_⟩
    rw [(R.hact t i hi).1]
    -- the move of the activation is `none`
    have hrole : (viewOf (R.lt t i)).role = 2 ∨ (viewOf (R.lt t i)).role = 3 := hold
    obtain ⟨hc1, hc2⟩ := hcur
    rw [sh_rule_role] at hc1
    rw [sh_rule_reg, decode_encode] at hc2
    rcases mk_step_dec (R.G.degree (R.pos t i)) (sh_revOf (R.G.rev (R.pos t i))) (viewOf (R.lt t i))
        (sh_osOf (coLights (R.pos t) (R.lt t) i)) hrole holdStage with h | h | h
    · rw [h] at hc1
      simp [roleFin, rootedDs] at hc1
    · simp only [finish, sh_stage_clamp, h] at hc2
      omega
    · have hmv : (rootedRule D (R.G.degree (R.pos t i)) (R.G.rev (R.pos t i)) (R.lt t i)
          (coLights (R.pos t) (R.lt t) i)).2 = .stay := by
        unfold rootedRule
        dsimp only
        rw [h]
        rfl
      rw [hmv]
      rfl
  · obtain ⟨hp, hl⟩ := R.hidle t i hi
    rw [hl, hp]
    exact ⟨rfl, rfl, rfl⟩

end MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run
