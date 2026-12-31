module

public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.Bridge
public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.EntrantsS2Look

@[expose] public section

/-!
# Mutual visibility, fat robots ([Bhagat2024Fat]): a `vertical move` robot turns `horizontal move` within one epoch (up_vmove)

Piece of hub task #3501 (`PivotsS1Up.corners_up`, case S1 of `ready_s1`, #3405), [Bhagat2024Fat]
§3.2 case S1 and §3.3 (pp. 87-89).  Common hypotheses (where present): the S1 start of `ready_s1`
(`i ≠ j` on the topmost line `Y = start i 1`) and its two ends `a ≠ b` (least and largest `x` on the
topmost start line).  "No ready time up to `u`": no time `≤ u` has two robots `pivot` on one
horizontal line with every other robot `off`/`mid` and more than 8 below.
**To prove** `up_vmove`: if robot `c` shows `vertical move` at time `s` and `[s, u)` is an epoch
of the correct robots, then `c` shows `horizontal move` at some time of `[s, u]`.  Route: no robot
crashes in an admitted run of the variant; in the epoch `c` looks at `a ≥ s` and completes a cycle at
`b ≥ a`, so it computes in `[s, b)`; the first *Compute* of `c` from `s` on uses its own colour
`vertical move` (a colour changes only at the robot's own *Compute*), and `bRule` sends it to
`horizontal move` (`Bridge.compute_gRule`).

| source | Lean name | status |
|---|---|---|
| [Bhagat2024Fat] §3.2-3.3, case S1 (piece of #3501) | `up_vmove` | PROVED (hub task #3611) |

Status (hub task #3611): PROVED.  The admission gives a crash budget `0` (faults none), so `c`
is a correct robot, and `axes_fat` routes no termination, so the epoch gives a *Look* of `c` at
`a ≥ s` and a completed cycle at `b < u`; between them lies a *Compute* (`uv_compute_between`,
copied from `PlaceMv.pm_compute_between`).  If no time of `[s, u]` shows `horizontal move`, the
colour stays `vertical move` on `[s, u]` (a colour change is a *Compute* of a *Look* taken with
the same colour, `EntryLook.entry_look`, and `bRule` sends `vertical move` to `horizontal move`),
and the *Compute* in `[a, b)` turns it `horizontal move` (`Bridge.compute_gRule`,
`EntryLook.el_inv`): a contradiction.  Axioms: propext, Classical.choice, Quot.sound.
-/

namespace MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PivotsS1UpVmove

open MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Common
  MobilityMatters.Formalization MobilityMatters.Plane
open MobilityMatters.Survey.MutualVisibility.Models
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Stmts
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Program

/-! Helpers (hub task #3611); `uv_looked_succ`, `uv_to_moving`, `uv_compute_between` are
copied from `PlaceMv` (`pm_*`), which is not imported. -/

/-- Helper: a looked robot keeps its snapshot until its *Compute*. -/
theorem uv_looked_succ {n : ℕ} {sys : MobilityMatters.Common.System (Fin n)} {S : Type*}
    {alg : MobilityMatters.Common.Algorithm sys S} {paths : Assemble.PlaneEvents.Paths sys}
    (r : Assemble.PlaneEvents.ERun sys alg paths) {t : ℕ} {i : Fin n} {a : sys.Adv}
    {cf : Fin n → sys.Pos × sys.Light}
    (hi : (r.state t).phase i = .looked a cf) (hev : r.ev t ≠ .compute i) :
    (r.state (t + 1)).phase i = .looked a cf := by
  show ((r.state t).run alg paths (r.adv t) (r.ev t)).phase i = .looked a cf
  generalize r.state t = s at hi
  generalize r.ev t = e at hev
  cases e with
  | idle => exact hi
  | look j =>
    simp only [Assemble.PlaneEvents.EState.run]
    split
    · by_cases hji : j = i
      · subst hji; simp_all
      · simp [Function.update_of_ne (Ne.symm hji), hi]
    · exact hi
  | compute j =>
    have hji : j ≠ i := fun h => hev (h ▸ rfl)
    simp only [Assemble.PlaneEvents.EState.run]
    split
    · simp [Function.update_of_ne (Ne.symm hji), hi]
    · exact hi
  | progress j q =>
    simp only [Assemble.PlaneEvents.EState.run]
    split
    · split
      · exact hi
      · exact hi
    · exact hi
  | arrive j =>
    simp only [Assemble.PlaneEvents.EState.run]
    split
    · by_cases hji : j = i
      · subst hji; simp_all
      · simp [Function.update_of_ne (Ne.symm hji), hi]
    · exact hi

/-- Helper: a robot starts moving only at the *Compute* of a snapshot. -/
theorem uv_to_moving {n : ℕ} {sys : MobilityMatters.Common.System (Fin n)} {S : Type*}
    {alg : MobilityMatters.Common.Algorithm sys S} {paths : Assemble.PlaneEvents.Paths sys}
    (r : Assemble.PlaneEvents.ERun sys alg paths) {t : ℕ} {i : Fin n}
    (hn : ∀ y, (r.state t).phase i ≠ .moving y) {y : sys.Pos}
    (h : (r.state (t + 1)).phase i = .moving y) :
    r.ev t = .compute i ∧ ∃ a cf, (r.state t).phase i = .looked a cf := by
  rcases hph : (r.state t).phase i with _ | ⟨a, cf⟩ | z
  · exfalso
    by_cases hev : r.ev t = .look i
    · have h' : ((r.state t).run alg paths (r.adv t) (r.ev t)).phase i = .moving y := h
      rw [hev] at h'
      simp only [Assemble.PlaneEvents.EState.run, hph, Function.update_self] at h'
      cases h'
    · rw [Stmts.ep_phase_idle_succ r hph hev] at h; cases h
  · by_cases hev : r.ev t = .compute i
    · exact ⟨hev, a, cf, rfl⟩
    · rw [uv_looked_succ r hph hev] at h; cases h
  · exact absurd hph (hn z)

/-- Helper: between a *Look* (idle) and a later moving phase lies a *Compute* of a snapshot. -/
theorem uv_compute_between {n : ℕ} {sys : MobilityMatters.Common.System (Fin n)} {S : Type*}
    {alg : MobilityMatters.Common.Algorithm sys S} {paths : Assemble.PlaneEvents.Paths sys}
    (r : Assemble.PlaneEvents.ERun sys alg paths) {a : ℕ} {i : Fin n}
    (ha : (r.state a).phase i = .idle) :
    ∀ b, a ≤ b → ∀ y, (r.state b).phase i = .moving y →
      ∃ c, a ≤ c ∧ c < b ∧ r.ev c = .compute i ∧ ∃ a' cf, (r.state c).phase i = .looked a' cf := by
  intro b hab
  induction b, hab using Nat.le_induction with
  | base => intro y hy; rw [ha] at hy; cases hy
  | succ b hab ih =>
    intro y hy
    by_cases hm : ∃ z, (r.state b).phase i = .moving z
    · obtain ⟨z, hz⟩ := hm
      obtain ⟨c, h1, h2, h3⟩ := ih z hz
      exact ⟨c, h1, by omega, h3⟩
    · simp only [not_exists] at hm
      exact ⟨b, hab, by omega, uv_to_moving r hm hy⟩

/-- Helper: the rule sends `vertical move` to `horizontal move`, in every frame sign. -/
theorem uv_g_vmove (σ : ℝ) (p : P) (O : Finset (P × Col)) : (gRule σ p cVmove O).1 = cHmove := by
  simp [gRule, bRule, cVmove, cOff, cMid, cCand]

/-- **A `vertical move` robot turns `horizontal move` within one epoch.** -/
theorem up_vmove (k : ℕ) (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmitted bhagatProg inst r d) :
    ∀ s u (c : Fin k), r.EpochOn d.crashedᶜ s u → colAt r s c = cVmove →
      ∃ τ, s ≤ τ ∧ τ ≤ u ∧ colAt r τ c = cHmove := by
  intro s u c hep hs
  by_contra hno
  simp only [not_exists, not_and] at hno
  have hcr : d.crashed = ∅ := by
    obtain ⟨-, -, ⟨hfin, hcard⟩, -, -⟩ := hadm
    have hc : d.crashed.ncard ≤ 0 := hcard
    exact (Set.ncard_eq_zero hfin).1 (Nat.le_zero.1 hc)
  have hc : c ∈ d.crashedᶜ := by simp [hcr]
  obtain ⟨a, b, hsa, hab, hbu, hLk, hC⟩ : ∃ a b, s ≤ a ∧ a ≤ b ∧ b < u ∧
      r.Looks a c ∧ r.Completes b c := by
    rcases hep.2 c hc with ⟨t, -, hH⟩ | h
    · exact absurd hH.1 (by rw [show axes_fat.terminate = false from rfl]; decide)
    · exact h
  -- the colour stays `vertical move` on `[s, u]`
  have hinv : ∀ t, s ≤ t → t ≤ u → colAt r t c = cVmove := by
    intro t hst
    induction t, hst using Nat.le_induction with
    | base => intro _; exact hs
    | succ t hst ih =>
      intro htu
      have ht : colAt r t c = cVmove := ih (by omega)
      by_contra hne
      have hne' : colAt r (t + 1) c ≠ colAt r t c := by rw [ht]; exact hne
      obtain ⟨s', -, -, -, hcs, σ, -, hcol⟩ := EntryLook.entry_look inst r d hadm t c hne'
      rw [hcs, ht, uv_g_vmove] at hcol
      exact hno (t + 1) (by omega) htu hcol
  obtain ⟨y, hy⟩ := hC.2
  obtain ⟨t, hat, htb, hev, a', cf, hph⟩ := uv_compute_between r hLk.2 b hab y hy
  obtain ⟨-, σ, -, hcol, -⟩ := Bridge.compute_gRule inst r d hadm t c a' cf hev hph
  obtain ⟨s', -, -, -, -, rfl, hcs⟩ := EntryLook.el_inv r t c a' cf hph
  have e1 : colAt r (t + 1) c = cHmove := by
    have e : colAt r (t + 1) c = _ := hcol
    rw [e]
    have hcf : ((r.state s').seen c).2 = cVmove := by
      have h2 : colAt r t c = cVmove := hinv t (by omega) (by omega)
      show ((r.state s').conf c).1.2 = cVmove
      rw [← hcs]; exact h2
    rw [hcf, uv_g_vmove]
  exact hno (t + 1) (by omega) (by omega) e1

end MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PivotsS1UpVmove
