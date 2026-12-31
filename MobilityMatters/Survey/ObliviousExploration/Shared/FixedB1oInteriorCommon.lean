module

public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.SetUpFixedData
public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.SetUpStep
public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.SetUpSafeB1

@[expose] public section

/-!
# A robot linked backward does not step backward (shared proof)

Shared proof of `fixed_b1_one_interior` (`SetUpFixedB1OneInterior`) and `fixed_b1o_interior`
(`SetUpFixedB1One`), [Flocchini2013Ring] Lemmas 3.1–3.5, pp. 10–13, in atomic rounds. The two files
differ only in which copy of "two robots at distance `d` bound the interdistance by `d`" they have
(the import closure of `SetUpFixedB1One` must stay small), so that lemma is a hypothesis here.

| Source item | Lean | Status |
|---|---|---|
| A robot linked backward does not step backward | `fixed_b1o_interior_common` | PROVED |
-/

namespace MobilityMatters.Survey.ObliviousExploration.RingRemaining.FlocchiniTeams

open MobilityMatters.Assemble.GraphRobots

/-- A robot linked backward does not step backward in a fixed setup round ([Flocchini2013Ring],
Lemmas 3.1–3.5, pp. 10–13), given that two robots of a tower-free `c'` at forward distance `d`
(`0 < d < n`) bound the interdistance of `c'` by `d` (`hpairLe`). -/
theorem fixed_b1o_interior_common (n k : ℕ) (hk : 17 ≤ k) (hkn : k < n)
    (hpairLe : ∀ (c' : Fin k → ZMod n), (∀ x < n, cfgOf c' x ≤ 1) → ∀ (i₁ i₂ : Fin k) (d : ℕ),
      0 < d → d < n → c' i₂ = c' i₁ + (d : ZMod n) → dmin n (cfgOf c') ≤ d)
    (c c' : Fin k → ZMod n) (hr : FixedSetupRound n k c c')
    (j0 : ℕ) (hj0 : j0 < kk n (cfgOf c)) (i0 : Fin k)
    (hi0 : (c i0).val = pj n (cfgOf c) j0)
    (hmv : (c' i0).val = bw n (pj n (cfgOf c) j0) 1)
    (hstay : ∀ i, i ≠ i0 → c' i = c i)
    (hb : link n (cfgOf c) (j0 + kk n (cfgOf c) - 1) = true) : False := by
  have hn : 0 < n := by omega
  have : NeZero n := ⟨by omega⟩
  set g := cfgOf c with hg
  have hkk : kk n g = k := kk_cfgOf n k hn c hr.free
  have hK0 : 0 < kk n g := by omega
  set jp := j0 + kk n g - 1 with hjp
  set d := gap n g jp with hd
  set p := pj n g jp with hp
  set x := pj n g j0 with hx
  have hdm : d = dmin n g := by
    simpa [link] using hb
  have hd0 : 0 < d := gap_pos n g (by omega) jp
  have hdn : d < n := by
    rw [hd]; unfold gap; exact Nat.mod_lt _ hn
  have hpo := pj_occupied n g hK0 jp
  have hxp : fw n p d = x := by
    rw [hp, hd, b1_fw_gap n g hK0 jp, hjp,
      show j0 + kk n g - 1 + 1 = j0 + kk n g by omega, b1_pj_add_kk]
  -- the positions as elements of `ZMod n`
  have hci0 : c i0 = ((p : ℕ) : ZMod n) + (d : ZMod n) := by
    rw [← ZMod.natCast_zmod_val (c i0), hi0, ← hxp, fw, ZMod.natCast_mod]
    push_cast; rfl
  have hc'i0 : c' i0 = ((p : ℕ) : ZMod n) + (d : ZMod n) - 1 := by
    rw [← ZMod.natCast_zmod_val (c' i0), hmv, bw, ZMod.natCast_mod,
      Nat.mod_eq_of_lt (show 1 < n by omega), Nat.cast_sub (by omega), Nat.cast_add,
      ZMod.natCast_self, ← hxp, fw, ZMod.natCast_mod]
    push_cast; ring
  -- the robot at the predecessor node
  have hpos : 0 < ringCount c ((p : ℕ) : ZMod n) := hpo.2
  unfold ringCount at hpos
  obtain ⟨ip, hip⟩ := Finset.card_pos.mp hpos
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hip
  have hne : ip ≠ i0 := by
    intro h
    rw [h, hci0] at hip
    have h0 : ((d : ℕ) : ZMod n) = 0 := by
      have := congrArg (fun z => z - ((p : ℕ) : ZMod n)) hip
      simpa using this
    have := congrArg ZMod.val h0
    rw [ZMod.val_natCast, ZMod.val_zero, Nat.mod_eq_of_lt hdn] at this
    omega
  have hc'ip : c' ip = ((p : ℕ) : ZMod n) := by rw [hstay ip hne, hip]
  rcases Nat.lt_or_ge d 2 with h1 | h2
  · have hd1 : d = 1 := by omega
    have heq : c' i0 = c' ip := by
      rw [hc'i0, hc'ip, hd1]; push_cast; ring
    exact hne (injective_of_free c' hr.freeNext heq).symm
  · have hpair : c' i0 = c' ip + ((d - 1 : ℕ) : ZMod n) := by
      rw [hc'i0, hc'ip, Nat.cast_sub (by omega)]; push_cast; ring
    have hle := hpairLe c' hr.freeNext ip i0 (d - 1) (by omega) (by omega) hpair
    have hsd := hr.sameDistance
    rw [← hg] at hsd
    omega

end MobilityMatters.Survey.ObliviousExploration.RingRemaining.FlocchiniTeams
