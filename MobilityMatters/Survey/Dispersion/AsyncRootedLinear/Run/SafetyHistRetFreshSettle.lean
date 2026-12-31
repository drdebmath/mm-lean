module

public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.SafetyHistFwdFreshDefs
public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.TraversalCertificate

@[expose] public section

/-!
# Runs of `rootedRule`: nobody settles on a helper's home during a retrace barrier (hub task 3551 split)

Piece of `ret_fresh` (hub task 3551, `Run/SafetyHistRetFresh.lean`): a fresh retrace decision targets
a node with no settled agent.  `ret_fresh` is assembled (compiled) from `RF.ret_fresh_source`,
`RF.parent_exact`, `RF.no_settle_home` and `FF.locFacts` (#3655): the target of `i` is its home `x`
(`FF.HomeAt`), and nobody is settled on `x` at round `t + 1`.  Model: fair SSYNC atomic LCM (finding A1).

| source | Lean name | status |
|---|---|---|
| [Pattanayak2025OptimalAsync] Alg. 5/6, Lemma 8, for `rootedRule`: at a retrace barrier of the helper `i`, no settled agent is on its home at round `t + 1` | `RF.no_settle_home` | PROVED (the helper keeps role `3` through round `t` (`RF.ns_step_role`: stage `0`, mode `≠ 0` decides or waits), so `x` is still its home at `t + 1`; a settled agent on `x` would be a second owner, against the uniqueness of `FF.lf_main` (#3655, traversal certificate #3722)) |

Proof idea: a settled agent at `t + 1` was settled at `t` and did not move (then it owns `x` at `t`,
against `FF.locFacts` uniqueness with the home of `i`), or was a designated member executing in round
`t`: a forward kind lands on a node never visited (`FwdNever R t`, while `i` was settled on `x`); a
retrace kind (mode `≠ 0`) sees `i` in stage `ARR` at its node (every member is there at the barrier) and
waits; the start phase is over since `i` has role `3`.
-/

namespace MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run

open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.Dispersion.AsyncLinearTimeSpec
open MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Rule

/-- A member in stage `0` with mode `≠ 0` keeps its role for one step (it decides or waits). -/
theorem RF.ns_step_role (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View)
    (hst : me.r.stage = 0) (hm : me.r.mode ≠ 0) : (stepMember deg revN me os).role = me.role := by
  have _hm := hm
  unfold stepMember
  simp only []
  repeat' (first | split_ifs | split)
  all_goals first | rfl | simp_all

/-- **No settling on the home of a helper at a retrace barrier**. -/
theorem RF.no_settle_home {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (hroot : ∀ i j, R.pos 0 i = R.pos 0 j) (t : ℕ) (i : Fin k)
    (hgood : ∀ s ≤ t, Good R s)
    (hi : ((R.lt t i).mem.data.val = 3 ∧ (decode (R.lt t i).reg).stage = 0 ∧
      (decode (R.lt t i).reg).mode ≠ 0 ∧
      (Finset.univ.filter (fun j => R.pos t j = R.pos t i ∧
        ((R.lt t j).mem.data.val = 2 ∨ (R.lt t j).mem.data.val = 3) ∧
        ((decode (R.lt t j).reg).stage = 0 ∨ (decode (R.lt t j).reg).stage = 4))).card =
        (decode (R.lt t i).reg).gsz))
    (x : Fin n) (hx : FF.HomeAt R t i x) :
    ∀ j, (R.lt (t + 1) j).mem.data.val = 1 → R.pos (t + 1) j ≠ x := by
  have _hg := hgood
  intro j hj hpos
  have hrole : (R.lt (t + 1) i).mem.data.val = 3 := by
    by_cases ha : i ∈ R.act t
    · have e := (R.hact t i ha).2
      have hmem := sh_rule_role (deg := R.G.degree (R.pos t i)) (R.G.rev (R.pos t i)) (R.lt t i)
        (coLights (R.pos t) (R.lt t) i)
      have h3v : (viewOf (R.lt t i)).role = 3 := hi.1
      have hs : step (R.G.degree (R.pos t i)) (sh_revOf (R.G.rev (R.pos t i))) (viewOf (R.lt t i))
          (sh_osOf (coLights (R.pos t) (R.lt t) i)) =
          stepMember (R.G.degree (R.pos t i)) (sh_revOf (R.G.rev (R.pos t i))) (viewOf (R.lt t i))
            (sh_osOf (coLights (R.pos t) (R.lt t) i)) := by
        simp only [step, h3v]
      have hst0 : (viewOf (R.lt t i)).r.stage = 0 := hi.2.1
      have hmo : (viewOf (R.lt t i)).r.mode ≠ 0 := hi.2.2.1
      have hr := RF.ns_step_role (R.G.degree (R.pos t i)) (sh_revOf (R.G.rev (R.pos t i)))
        (viewOf (R.lt t i)) (sh_osOf (coLights (R.pos t) (R.lt t) i)) hst0 hmo
      rw [e, sh_relabel_mem, hmem, hs, hr, h3v]
      exact TC.bs_roleFin (by show 3 < 4; omega)
    · rw [(R.hidle t i ha).2]
      exact hi.1
  obtain ⟨-, s, hs0, hsx, hno⟩ := hx
  have hH : FF.HomeAt R (t + 1) i x := by
    refine ⟨hrole, s, by omega, hsx, fun u hu hu' => ?_⟩
    rcases Nat.lt_or_ge u (t + 1) with h' | h'
    · exact hno u hu (by omega)
    · rw [show u = t + 1 by omega, hrole]; omega
  have heq := (FF.lf_main R hroot (t + 1)).2.1 j i x (Or.inl ⟨hj, hpos⟩) (Or.inr hH)
  subst heq
  omega

end MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run
