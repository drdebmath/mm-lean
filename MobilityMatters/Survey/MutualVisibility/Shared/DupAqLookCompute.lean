module

public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.Program
public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.PivotsS1UpVmove

@[expose] public section

/-!
# Shared helpers (mutual visibility, fat robots): *Look*-to-*Compute*, `flipX 1`, betweenness

Status: PROVED.  Replaces the identical copies in `PivotsS1AlignQuiet` (`aq_*`) and `PivotsS1UpQuiet`
(`uq_*`).  New helper file, no survey claim.

| source | Lean name | status |
|---|---|---|
| helper | `look_compute`, `flip1`, `betw` | PROVED |
-/

namespace MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.DupAqLookCompute

open MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Common
  MobilityMatters.Formalization MobilityMatters.Plane
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Program

/-- Helper: the *Look* of an idle robot is followed, before the end of its cycle, by a *Compute*
holding the snapshot of that *Look*. -/
theorem look_compute {n : ℕ} {sys : MobilityMatters.Common.System (Fin n)} {S : Type*}
    {alg : MobilityMatters.Common.Algorithm sys S} {paths : Assemble.PlaneEvents.Paths sys}
    (r : Assemble.PlaneEvents.ERun sys alg paths) {a b : ℕ} {l : Fin n}
    (hev : r.ev a = .look l) (hidle : (r.state a).phase l = .idle) (hab : a ≤ b) {y : sys.Pos}
    (hy : (r.state b).phase l = .moving y) :
    ∃ c, a < c ∧ c < b ∧ r.ev c = .compute l ∧
      (r.state c).phase l = .looked (r.adv a) (r.state a).seen := by
  have h1 : (r.state (a + 1)).phase l = .looked (r.adv a) (r.state a).seen := by
    show ((r.state a).run alg paths (r.adv a) (r.ev a)).phase l = _
    rw [hev]
    simp only [Assemble.PlaneEvents.EState.run, hidle, Function.update_self]
  have key : ∀ t, a + 1 ≤ t → (∃ c, a < c ∧ c < t ∧ r.ev c = .compute l ∧
      (r.state c).phase l = .looked (r.adv a) (r.state a).seen) ∨
      (r.state t).phase l = .looked (r.adv a) (r.state a).seen := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact Or.inr h1
    | succ t ht ih =>
      rcases ih with ⟨c, h2, h3, h4, h5⟩ | h
      · exact Or.inl ⟨c, h2, by omega, h4, h5⟩
      · by_cases hc : r.ev t = .compute l
        · exact Or.inl ⟨t, by omega, by omega, hc, h⟩
        · exact Or.inr (PivotsS1UpVmove.uv_looked_succ r h hc)
  rcases Nat.lt_or_ge a b with hlt | hge
  · rcases key b hlt with h | h
    · exact h
    · rw [hy] at h; cases h
  · have : a = b := le_antisymm hab hge
    subst this
    rw [hidle] at hy; cases hy

/-- Helper: `flipX 1` is the identity. -/
theorem flip1 (x : P) : flipX 1 x = x := by
  ext i; fin_cases i
  · show 1 * x 0 = x 0
    ring
  · rfl

/-- Helper: a point strictly between two others is nearer to each of them. -/
theorem betw {x y z : ℝ} (h1 : min x y < z) (h2 : z < max x y) :
    |z - y| < |x - y| ∧ |x - z| < |x - y| := by
  rcases le_total x y with h | h
  · rw [min_eq_left h] at h1
    rw [max_eq_right h] at h2
    rw [abs_of_neg (by linarith : z - y < 0), abs_of_nonpos (by linarith : x - y ≤ 0),
      abs_of_neg (by linarith : x - z < 0)]
    constructor <;> linarith
  · rw [min_eq_right h] at h1
    rw [max_eq_left h] at h2
    rw [abs_of_pos (by linarith : 0 < z - y), abs_of_nonneg (by linarith : 0 ≤ x - y),
      abs_of_pos (by linarith : 0 < x - z)]
    constructor <;> linarith

end MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.DupAqLookCompute
