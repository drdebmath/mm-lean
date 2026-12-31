module

public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.SafetyHist
public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.TraversalCertificate

@[expose] public section

/-!
# Runs of `rootedRule`: a fresh decision record agrees, a vacating owner (hub task 3547 split)

Piece of `agree_fresh` (`Run/SafetyHistAgree.lean`, hub task 3547), restricted to one kind of entry
into stage `DEC`: a vacating owner: a settled agent (role `1`) at round `t`.  `agree_fresh` reduces to the three kinds (`ha_fresh_cases`, proved in
`Run/SafetyHistAgree.lean`), so this statement is `agree_fresh` with the extra hypothesis `hprev`.

Entry: stepSettled: `decs.length == G`, `me.r.tick != g0.r.dtgt`, `g0.r.stage == 4`, `d.vac` then role 3 with `withDec {clearScout d.oreg with gsz := G, head := me.lab, mode := 0} d`, `d = decideDfs deg revN me grp G` (`grp` = members with mode 0 and head = own label).

| source | Lean name | status |
|---|---|---|
| [Pattanayak2025OptimalAsync] Alg. 2/4/5/6, Lemma 8, for `rootedRule`: the barrier makes every decision of one batch read the same input | `agree_fresh_vac` | PROVED (from the #3722 certificate: `TC.cert_init`/`TC.cert_succ` give `TC.Cert` at `t + 1` after the start phase, `TC.good_of_cert` gives `Agree`; before it `Inv` (fresh or `tgtView`, stage `0`) excludes stage `4`) |

Model: fair SSYNC atomic LCM (finding A1).
-/

namespace MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run

open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.Dispersion.AsyncLinearTimeSpec
open MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Rule

/-- **A fresh record agrees** (a vacating owner): a member that enters stage `DEC` in round `t`
from a settled agent (role `1`) at round `t` records the same decision as every member in stage `DEC` at round
`t + 1`. -/
theorem agree_fresh_vac {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (hroot : ∀ i j, R.pos 0 i = R.pos 0 j) (t : ℕ)
    (hgood : ∀ s ≤ t, Good R s) (i j : Fin k)
    (hprev : (R.lt t i).mem.data.val = 1)
    (hi : ((R.lt (t + 1) i).mem.data.val = 2 ∨ (R.lt (t + 1) i).mem.data.val = 3) ∧
      (decode (R.lt (t + 1) i).reg).stage = 4)
    (hj : ((R.lt (t + 1) j).mem.data.val = 2 ∨ (R.lt (t + 1) j).mem.data.val = 3) ∧
      (decode (R.lt (t + 1) j).reg).stage = 4) :
    decRec (decode (R.lt (t + 1) i).reg) = decRec (decode (R.lt (t + 1) j).reg) := by
  classical
  clear hgood hprev
  have hex : ∃ s, ∀ l, (R.lt s l).mem.data.val ≠ 0 := by
    obtain ⟨t0, hinit, -⟩ := TC.cert_all R hroot
    refine ⟨t0, fun l h0 => ?_⟩
    have hr := congrArg View.role (hinit.2 l)
    have hv : (viewOf (R.lt t0 l)).role = (R.lt t0 l).mem.data.val := rfl
    rw [hv, h0] at hr
    split_ifs at hr
  have hbefore : ∀ s < Nat.find hex, ∃ l, (R.lt s l).mem.data.val = 0 := by
    intro s hs
    have := Nat.find_min hex hs
    push Not at this
    exact this
  have hpre : ∀ s ≤ Nat.find hex, Inv R s := fun s hs =>
    (inv_run R hroot s (fun u hu => hbefore u (by omega))).1
  by_cases hm : Nat.find hex ≤ t + 1
  · have hinit1 : InitState R (Nat.find hex) := by
      refine ⟨(hpre _ le_rfl).1, fun l => ?_⟩
      rcases (hpre _ le_rfl).2 l with h | h
      · exact absurd (congrArg View.role h) (Nat.find_spec hex l)
      · rw [h]; rfl
    have hall : ∀ u, Nat.find hex ≤ u → ∃ home disc, TC.Cert R u home disc := by
      intro u hu
      induction u, hu using Nat.le_induction with
      | base => exact ⟨_, _, TC.cert_init R hroot hpre hinit1⟩
      | succ u hu ih =>
        obtain ⟨home, disc, h⟩ := ih
        exact ⟨_, _, TC.cert_succ R hroot hinit1 hu h⟩
    obtain ⟨home, disc, hc⟩ := hall (t + 1) hm
    exact (TC.good_of_cert hc).1 i j hi.1 hi.2 hj.1 hj.2
  · exfalso
    have hinv := hpre (t + 1) (by omega)
    have hst : (viewOf (R.lt (t + 1) i)).r.stage = 4 := hi.2
    rcases hinv.2 i with h | h
    · rw [h] at hst; exact absurd hst (by simp)
    · rw [h, tgtView_stage] at hst; exact absurd hst (by decide)

end MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run
