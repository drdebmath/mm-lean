module

public import MobilityMatters.Survey.MutualVisibility.Rows.LightsAsyncTime.Sharma2015Optimal.Program
public import MobilityMatters.Survey.MutualVisibility.Rows.LightsSsyncNonrigid.Hull.Step
public import MobilityMatters.Survey.MutualVisibility.Rows.LightsSsyncNonrigid.Hull.Invariant
public import MobilityMatters.Survey.MutualVisibility.Rows.LightsSsyncNonrigid.Hull.Corners

@[expose] public section

/-!
# hullProg (hub task #1844, stage 2, piece of #1931): the extreme set stabilises; then no boundary robot moves

Status: PROVED (hub task #1932) from the proved pieces `Step.step_stmt`, `Invariant.round_inv`
and `Corners.ext_count`. New program (#1844), no paper attribution and no row credit (coordinator
ruling 28 Nov 2026).

Proof: the invariant holds at every round (`inv_of_stmts`); corners never move and stay corners
(`ext_stays`), so the extreme sets grow along the run and their cards are bounded by `k`. Take
`T0` where the card reaches its largest value (`Nat.findGreatest`); a subset of equal card is
equal. A boundary robot that moved after `T0` would raise the card (`Corners.ext_count`).
-/

namespace MobilityMatters.Survey.MutualVisibility.LightsSsyncNonrigid.Hull.ExtStable

open MobilityMatters MobilityMatters.Plane MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.MutualVisibility.LightsAsyncTime.Sharma2015Optimal.Program

/-- **R2-finiteness**: from some round `T0` on the set of extreme robots is constant, and no robot
whose view has a boundary witness moves. -/
theorem ext_stable {k : ℕ} {inst : PlaneInstance k} (hk : 2 ≤ k)
    (hinj : Function.Injective inst.start) (e : MobilityMatters.Survey.MutualVisibility.LightsAsyncTime.Sharma2015Optimal.Program.Run k inst) (he : RunAdmitted inst e) :
    ∃ T0 : ℕ, ∀ t, T0 ≤ t → extSet (pos e t) = extSet (pos e T0) ∧
      ∀ i, (∃ a b n, Bdry (pos e t i) (pts (gview (pos e t) (col e t) i)) a b n) →
        pos e (t + 1) i = pos e t i := by
  classical
  have hR := Invariant.round_inv
  have hS := Step.step_stmt
  have hinv := inv_of_stmts hR hS hk hinj e he
  -- the extreme sets grow
  have hmono : ∀ t m, extSet (pos e t) ⊆ extSet (pos e (t + m)) := by
    intro t m i hi
    have hi' : ExtIn (pos e t) i := (Finset.mem_filter.1 hi).2
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _,
      (ext_stays hR hS hk hinj e he hi' m).2⟩
  have hbound : ∀ t, (extSet (pos e t)).card ≤ k := fun t =>
    (Finset.card_le_univ _).trans (Fintype.card_fin k).le
  let Q : ℕ → Prop := fun n => ∃ T, n ≤ (extSet (pos e T)).card
  let N := Nat.findGreatest Q k
  have hQN : Q N := Nat.findGreatest_spec (P := Q) (Nat.zero_le k) ⟨0, Nat.zero_le _⟩
  obtain ⟨T0, hT0⟩ := hQN
  have hle : ∀ t, (extSet (pos e t)).card ≤ N := fun t =>
    Nat.le_findGreatest (P := Q) (hbound t) ⟨t, le_rfl⟩
  have heq : ∀ t, T0 ≤ t → extSet (pos e t) = extSet (pos e T0) := by
    intro t ht
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le ht
    exact (Finset.eq_of_subset_of_card_le (hmono T0 m) ((hle _).trans hT0)).symm
  refine ⟨T0, fun t ht => ⟨heq t ht, fun i hb => ?_⟩⟩
  by_contra hmv
  have hlt := Corners.ext_count k (pos e t) (pos e (t + 1)) (col e t) (col e (t + 1))
    (round_of_step hS hk e he t (hinv t).1) (hinv t) i hb hmv
  have h1 := hle (t + 1)
  rw [heq t ht] at hlt
  omega

end MobilityMatters.Survey.MutualVisibility.LightsSsyncNonrigid.Hull.ExtStable
