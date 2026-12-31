module

public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Rule
public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.SafetyHist
public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.SafetyHistAgree
public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.SafetyHistFwdPersist
public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.SafetyHistFwdFresh
public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.SafetyHistRetPersist
public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.SafetyHistRetFresh

@[expose] public section

/-!
# Runs of `rootedRule`: at most one designated member (hub task 3437 split)

A member is *designated* when its light says: role `2`/`3`, stage `DEC` (`4`), a decision kind
other than `1` and `6`, and `dnew = label + 1` (`Run/SafetyCore.lean`, `Designated`; spelled out
here so that this file does not import it).  The group is one: the members of a decision compute
it from the same multiset at the head (barrier stages `ARR → RDY → OUT → RET → DEC`), so they all
record the same `dnew`; the designated member of a forward move becomes the owner of the next
head, and the remaining members wait there (stage `0`, owner absent) until it arrives settled, so
no later decision exists while it is designated; a retrace decision is executed by every member
before the next one is taken (`inSt [0]` empty).

**Joint induction** (finding of #3453, ruling 12 Dec 01:5x).  Uniqueness, forward targets free and
retrace targets free close only together.  `Good R t` (`Run/SafetyHist.lean`) is the conjunction
of `Agree` (all stage-`DEC` members carry one decision record), `FwdNever` (a designated forward
target never held a settled agent at any round `≤ t`) and `RetFree` (a designated retrace target
holds no settled agent).  `good_succ` derives `Good R (t + 1)` from `Good` at all rounds `≤ t` and
the six pieces (a kept record / a fresh decision, for each fact); `good_all` is the strong
induction; `designated_unique` follows from `Agree` (equal `dnew`, injective labels).

| source | Lean name | status |
|---|---|---|
| (helper) round `0`: nobody in stage `DEC` | `stage_zero`, `good_zero` | PROVED |
| (helper) one round of the joint induction | `good_succ` | PROVED (from subtasks #3546 `agree_persist`, #3547 `agree_fresh`, #3548 `fwd_persist`, #3549 `fwd_fresh`, #3550 `ret_persist`, #3551 `ret_fresh`, all done) |
| (helper) the joint induction | `good_all` | PROVED |
| [Pattanayak2025OptimalAsync] Alg. 5/6 (one group, one decision at a time) | `designated_unique` | PROVED (model: fair SSYNC atomic LCM, finding A1) |

Checked by simulation before the split (scratch simulator of `rootedRule`, 3000 runs, graphs up
to 12 nodes with self-loops, synchronous / random-subset / one-at-a-time schedules): never two
designated members; and 1200 further runs: `Agree`, `FwdNever`, `RetFree` never violated.
-/

namespace MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run

open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.Dispersion.AsyncLinearTimeSpec
open MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Rule

/-- At round `0` every agent is in stage `ARR` (`0`). -/
theorem stage_zero {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (i : Fin k) :
    (decode (R.lt 0 i).reg).stage = 0 := by
  rw [R.hlt0 i]; simp [rootedInit, decode_encode]

/-- The three facts hold at round `0` (nobody is in stage `DEC`). -/
theorem good_zero {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) : Good R 0 :=
  ⟨fun i _ _ hs _ _ => absurd hs (by rw [stage_zero R i]; decide),
    fun i _ hs => absurd hs (by rw [stage_zero R i]; decide),
    fun i _ hs => absurd hs (by rw [stage_zero R i]; decide)⟩

/-- **One round of the joint induction**: `Good` at every round `≤ t` gives `Good` at `t + 1`. -/
theorem good_succ {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (hroot : ∀ i j, R.pos 0 i = R.pos 0 j) (t : ℕ) (hgood : ∀ s ≤ t, Good R s) :
    Good R (t + 1) := by
  have hA : Agree R (t + 1) := by
    intro i j hi hsi hj hsj
    by_cases hpi : ((R.lt t i).mem.data.val = 2 ∨ (R.lt t i).mem.data.val = 3) ∧
        (decode (R.lt t i).reg).stage = 4
    · by_cases hpj : ((R.lt t j).mem.data.val = 2 ∨ (R.lt t j).mem.data.val = 3) ∧
          (decode (R.lt t j).reg).stage = 4
      · rw [agree_persist R hroot t i hpi ⟨hi, hsi⟩, agree_persist R hroot t j hpj ⟨hj, hsj⟩]
        exact (hgood t le_rfl).1 i j hpi.1 hpi.2 hpj.1 hpj.2
      · exact (agree_fresh R hroot t hgood j i hpj ⟨hj, hsj⟩ ⟨hi, hsi⟩).symm
    · exact agree_fresh R hroot t hgood i j hpi ⟨hi, hsi⟩ ⟨hj, hsj⟩
  refine ⟨hA, ?_, ?_⟩
  · intro i hrole hst h1 h6 h4 h5 hnew
    by_cases hprev : ((R.lt t i).mem.data.val = 2 ∨ (R.lt t i).mem.data.val = 3) ∧
        (decode (R.lt t i).reg).stage = 4 ∧ (decode (R.lt t i).reg).dkind ≠ 1 ∧
        (decode (R.lt t i).reg).dkind ≠ 6 ∧ (decode (R.lt t i).reg).dkind ≠ 4 ∧
        (decode (R.lt t i).reg).dkind ≠ 5 ∧ R.lab i + 1 = (decode (R.lt t i).reg).dnew
    · obtain ⟨hp, hd, hs⟩ :=
        fwd_persist R hroot t i hgood hA hprev ⟨hrole, hst, h1, h6, h4, h5, hnew⟩
      obtain ⟨a, b, c, d, e, f, g⟩ := hprev
      have hF := (hgood t le_rfl).2.1 i a b c d e f g
      intro s hsle j hj
      rcases Nat.lt_or_ge s (t + 1) with hlt | hge
      · rw [hp, hd]; exact hF s (by omega) j hj
      · obtain rfl : s = t + 1 := by omega
        obtain ⟨hj0, hpj⟩ := hs j hj
        rw [hp, hd, hpj]; exact hF t le_rfl j hj0
    · exact fwd_fresh R hroot t i hgood hA hprev ⟨hrole, hst, h1, h6, h4, h5, hnew⟩
  · intro i hrole hst hk hnew
    by_cases hprev : ((R.lt t i).mem.data.val = 2 ∨ (R.lt t i).mem.data.val = 3) ∧
        (decode (R.lt t i).reg).stage = 4 ∧
        ((decode (R.lt t i).reg).dkind = 4 ∨ (decode (R.lt t i).reg).dkind = 5) ∧
        R.lab i + 1 = (decode (R.lt t i).reg).dnew
    · obtain ⟨hp, hd, hs⟩ := ret_persist R hroot t i hgood hA hprev ⟨hrole, hst, hk, hnew⟩
      obtain ⟨a, b, c, d⟩ := hprev
      intro j hj
      obtain ⟨hj0, hpj⟩ := hs j hj
      rw [hp, hd, hpj]; exact (hgood t le_rfl).2.2 i a b c d j hj0
    · exact ret_fresh R hroot t i hgood hA hprev ⟨hrole, hst, hk, hnew⟩

/-- **The joint induction**: `Good` holds at every round of a run from a rooted start. -/
theorem good_all {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (hroot : ∀ i j, R.pos 0 i = R.pos 0 j) : ∀ t, ∀ s ≤ t, Good R s
  | 0 => fun s hs => by
    obtain rfl : s = 0 := by omega
    exact good_zero R
  | t + 1 => fun s hs => by
    rcases Nat.lt_or_ge s (t + 1) with h | h
    · exact good_all R hroot t s (by omega)
    · obtain rfl : s = t + 1 := by omega
      exact good_succ R hroot t (good_all R hroot t)

/-- **At most one designated member** at every round of a run from a rooted start. -/
theorem designated_unique {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (hroot : ∀ i j, R.pos 0 i = R.pos 0 j) (t : ℕ) (i j : Fin k)
    (hi : ((R.lt t i).mem.data.val = 2 ∨ (R.lt t i).mem.data.val = 3) ∧
      (decode (R.lt t i).reg).stage = 4 ∧ (decode (R.lt t i).reg).dkind ≠ 1 ∧
      (decode (R.lt t i).reg).dkind ≠ 6 ∧ R.lab i + 1 = (decode (R.lt t i).reg).dnew)
    (hj : ((R.lt t j).mem.data.val = 2 ∨ (R.lt t j).mem.data.val = 3) ∧
      (decode (R.lt t j).reg).stage = 4 ∧ (decode (R.lt t j).reg).dkind ≠ 1 ∧
      (decode (R.lt t j).reg).dkind ≠ 6 ∧ R.lab j + 1 = (decode (R.lt t j).reg).dnew) :
    i = j := by
  have h := (good_all R hroot t t le_rfl).1 i j hi.1 hi.2.1 hj.1 hj.2.1
  have h2 : (decode (R.lt t i).reg).dnew = (decode (R.lt t j).reg).dnew := by
    have := congrArg (fun l => l.getD 2 0) h
    simpa [decRec] using this
  have h3 := hi.2.2.2.2
  have h4 := hj.2.2.2.2
  exact R.hlab (by omega)

end MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run
