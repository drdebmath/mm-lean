module

public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.MacroInv

@[expose] public section

/-!
# Runs of `rootedRule`: helper anchor records are unique, given anchor soundness (hub task 3458 split)

| source | Lean name | status |
|---|---|---|
| [Pattanayak2025OptimalAsync] Thm 2 p. 19, Lemma 8, Alg. 2/4/5, for `rootedRule` | `returned_anchor_unique` | PROVED (CONDITIONAL: `AnchorSound` and distinct homes of helpers, owed by the joint `Good` on #3453) |

Model: fair SSYNC atomic LCM (finding A1), co-located lights only.

Restubbed 12 Dec 2026 per the coordinator ruling on #3530 (12 Dec 12:3x): the unconditional form at an
arbitrary `Returned` round needs historical and pending homes and probe-result soundness, which live in the
joint safety induction (#3453); importing this file there would cycle. The statement is therefore
conditional: `AnchorSound` (every recorded anchor `(fLab, aPort)` of a helper denotes the port at the home of
the owner labelled `fLab - 2` leading to the helper's home) and injectivity of homes on helpers are
hypotheses, owed by the joint `Good` on #3453 as a clause beside `AckAgree`, `ExecAfterDecide` and
`DecideAll`. Route: the lane's `anchor_unique_of_sound` (ownscratch/lane2/3530/Anchor.lean).
-/

namespace MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run

open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.Dispersion.AsyncLinearTimeSpec
open MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Rule

/-- **Anchor soundness** at round `t` for a home assignment `home`: a helper's valid record `(fLab, aPort)`
(`fLab ≥ 2`) names an agent `a` with label `fLab - 2` and a port `p = aPort` at `home a` leading to the
helper's home. -/
def AnchorSound {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (t : ℕ) (home : Fin k → Fin n) : Prop :=
  ∀ i, (R.lt t i).mem.data.val = 3 → 2 ≤ (decode (R.lt t i).reg).fLab →
    ∃ (a : Fin k) (p : Fin D), R.lab a + 2 = (decode (R.lt t i).reg).fLab ∧
      p.val = (decode (R.lt t i).reg).aPort ∧ p.val < R.G.degree (home a) ∧
      R.G.nbr (home a) p = home i

/-- **Anchor records are unique** (conditional on `AnchorSound` and distinct homes of helpers): two helpers
(role 3) with the same record `(fLab, aPort)`, `fLab ≥ 2`, are the same agent. -/
theorem returned_anchor_unique {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    {t : ℕ} (home : Fin k → Fin n) (hsound : AnchorSound R t home)
    (hhome : ∀ i j, (R.lt t i).mem.data.val = 3 → (R.lt t j).mem.data.val = 3 →
      home i = home j → i = j) :
    ∀ i j, IsMember R t i → IsMember R t j → (R.lt t i).mem.data.val = 3 →
      (R.lt t j).mem.data.val = 3 → 2 ≤ (decode (R.lt t i).reg).fLab →
      (decode (R.lt t i).reg).fLab = (decode (R.lt t j).reg).fLab →
      (decode (R.lt t i).reg).aPort = (decode (R.lt t j).reg).aPort → i = j := by
  intro i j _ _ hi hj hfound hlab hport
  obtain ⟨a, p, hap, hp, _, hea⟩ := hsound i hi hfound
  obtain ⟨b, q, hbq, hq, _, heb⟩ := hsound j hj (hlab ▸ hfound)
  have hab : a = b := R.hlab (by omega)
  have hpq : p = q := Fin.ext (hp.trans (hport.trans hq.symm))
  subst hab hpq
  exact hhome i j hi hj (hea.symm.trans heb)

end MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run
