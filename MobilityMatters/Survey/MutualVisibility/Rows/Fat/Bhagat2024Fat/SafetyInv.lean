module

public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.Bridge
public import Mathlib.Analysis.Normed.Affine.Convex

@[expose] public section

/-!
# Mutual visibility, fat robots ([Bhagat2024Fat]): the reservation invariant of `bhagatProg` (S5 core)

Piece of hub task #3398 (`Safety.safety`).  The **reservation** of robot `i` at time `t` is the
segment from its position to its target `tgt r t i`: its position when idle, the target its held
snapshot gives (the engine's *Compute* on that snapshot) when it has looked, its target when
moving.  `Inv r t`: every two reservations are separated under `.touchAtRest` (`SepAt`): every two
of their points are at least `2` apart, and more than `2` apart unless they are the two current
positions.  Since a robot only moves along its reservation, `Inv r t` gives the swept check of
step `t` (`swept_of_inv`).  The *Compute*, *progress*, *arrive* and idle events keep `Inv`
(`inv_step_other`); a *Look* keeps it as soon as the new reservation of the looking robot is
separated from the others (`inv_look_of_sep`), which is what the move-class pieces prove
(`LookSafe`, [Bhagat2024Fat] Lemmas 3.5, 3.8, 3.11).

| source | Lean name | status |
|---|---|---|
| engine reading of `.touchAtRest` | `swept_of_inv`, `inv_zero`, `inv_step_other`, `inv_look_busy`, `inv_look_of_sep` | PROVED (hub task #3421) |
| engine bridge at a *Look* (as `Bridge.compute_gRule`) | `tgt_looked` | PROVED (hub task #3421) |
| assembly | `safety_of_looks` | PROVED (hub task #3421) |

Status (hub task #3421): all seven PROVED, engine reading only.  `si_cases` classifies the effect
of one event on one robot (unchanged, *Look* while idle, *Compute*, *progress* along the segment,
*arrive*); `si_res_step` gives that, except at a *Look* while idle, the new reservation lies in
the old one and contains the old position only if the robot did not move (`si_seg_back`, by
`dist_add_dist_of_mem_segment`); `si_looked` (a variant of `Bridge.fb_inv` tracking the colour
too) gives the held snapshot's own entry.  `safety_of_looks` is conditional only on its
hypothesis `LookSafe` (the move-class pieces).  Axioms: propext, Classical.choice, Quot.sound.
-/

namespace MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.SafetyInv

open MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Common
  MobilityMatters.Formalization MobilityMatters.Plane
open MobilityMatters.Survey.MutualVisibility.Models
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Stmts
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Program

noncomputable section

/-- The **target** of robot `i` at time `t`: its position when idle; the destination the engine's
*Compute* gives on the held snapshot when it has looked; its target when moving. -/
def tgt {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) (t : ℕ) (i : Fin k) : P :=
  match (r.state t).phase i with
  | .idle => r.posAt t i
  | .looked a cf =>
      (PlaneAlgo.system axes_fat ((bhagatProg.run k).at inst.pattern)).move a cf i
        ((PlaneAlgo.algorithm axes_fat ((bhagatProg.run k).at inst.pattern)).compute
          ((r.state t).conf i).2
          ((PlaneAlgo.system axes_fat ((bhagatProg.run k).at inst.pattern)).look a cf i)).2.2
  | .moving y => y

/-- The **reservation** of robot `i` at time `t`: the segment from its position to its target. -/
def res {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) (t : ℕ) (i : Fin k) :
    Set P :=
  segment ℝ (r.posAt t i) (tgt r t i)

/-- The reservations of `i` and `j` are **separated** under `.touchAtRest`: every two of their
points are at least `2` apart, and more than `2` apart unless they are the two positions. -/
def SepAt {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) (t : ℕ) (i j : Fin k) :
    Prop :=
  ∀ p ∈ res r t i, ∀ q ∈ res r t j,
    2 ≤ dist p q ∧ ((p = r.posAt t i ∧ q = r.posAt t j) ∨ 2 < dist p q)

/-- **The invariant**: every two reservations are separated. -/
def Inv {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) (t : ℕ) : Prop :=
  ∀ i j, i ≠ j → SepAt r t i j

/-- **A *Look* of a robot of a colour in `C` is safe**: on every admitted run from a legal start,
if the invariant held up to time `t` and robot `i`, idle and of a colour in `C`, looks at `t`,
then its new reservation is separated from every other robot's. -/
def LookSafe (C : Col → Prop) : Prop :=
  ∀ (k : ℕ) (inst : PlaneInstance k), 3 ≤ k → Function.Injective inst.start →
    FatConfig inst.start →
    ∀ (r : Stmts.Run bhagatProg k inst) (d : PlaneEventCrash r), RunAdmitted bhagatProg inst r d →
      ∀ t i, (∀ s ≤ t, Inv r s) → r.ev t = .look i → (r.state t).phase i = .idle →
        C (colAt r t i) → ∀ j, j ≠ i → SepAt r (t + 1) i j

/-! Helpers (hub task #3421): the effect of one event on one robot (`si_cases`), the snapshot
held after a *Look* (`si_looked`), and the reservation after a step (`si_res_step`). -/

/-- **One event, one robot**: robot `j` is unchanged, or it looks while idle, or it computes on
its snapshot, or it progresses along its path, or it arrives. -/
theorem si_cases {n : ℕ} {sys : MobilityMatters.Common.System (Fin n)} {S : Type*}
    {alg : MobilityMatters.Common.Algorithm sys S} {paths : Assemble.PlaneEvents.Paths sys}
    (s : Assemble.PlaneEvents.EState sys S) (adv : sys.Adv)
    (e : Assemble.PlaneEvents.Ev n sys.Pos) (j : Fin n)
    (s' : Assemble.PlaneEvents.EState sys S) (hs : s' = s.run alg paths adv e) :
    (s'.conf j = s.conf j ∧ s'.phase j = s.phase j) ∨
    (e = .look j ∧ s.phase j = .idle ∧ s'.conf j = s.conf j ∧
      s'.phase j = .looked adv s.seen) ∨
    (e = .compute j ∧ ∃ a cf, s.phase j = .looked a cf ∧ (s'.conf j).1.1 = (s.conf j).1.1 ∧
      s'.phase j = .moving (sys.move a cf j (alg.compute (s.conf j).2 (sys.look a cf j)).2.2)) ∨
    (∃ y q, e = .progress j q ∧ s.phase j = .moving y ∧ paths.on (s.conf j).1.1 y q ∧
      (s'.conf j).1.1 = q ∧ s'.phase j = .moving y) ∨
    (∃ y, e = .arrive j ∧ s.phase j = .moving y ∧ (s'.conf j).1.1 = y ∧
      s'.phase j = .idle) := by
  subst hs
  cases e with
  | idle => exact Or.inl ⟨rfl, rfl⟩
  | look i =>
    rcases hi : s.phase i with _ | ⟨a0, cf0⟩ | y
    · by_cases hij : j = i
      · subst hij
        right; left
        refine ⟨rfl, hi, ?_, ?_⟩
        · simp only [Assemble.PlaneEvents.EState.run, hi]
        · simp only [Assemble.PlaneEvents.EState.run, hi, Function.update_self]
      · left
        simp only [Assemble.PlaneEvents.EState.run, hi]
        exact ⟨trivial, Function.update_of_ne hij _ _⟩
    · left; simp only [Assemble.PlaneEvents.EState.run, hi]; exact ⟨trivial, trivial⟩
    · left; simp only [Assemble.PlaneEvents.EState.run, hi]; exact ⟨trivial, trivial⟩
  | compute i =>
    rcases hi : s.phase i with _ | ⟨a0, cf0⟩ | y
    · left; simp only [Assemble.PlaneEvents.EState.run, hi]; exact ⟨trivial, trivial⟩
    · by_cases hij : j = i
      · subst hij
        right; right; left
        refine ⟨rfl, a0, cf0, hi, ?_, ?_⟩
        · simp only [Assemble.PlaneEvents.EState.run, hi]
          refine (congrArg (fun x : (sys.Pos × sys.Light) × S => x.1.1)
            (Function.update_self (f := (s.conf : Fin _ → (sys.Pos × sys.Light) × S)) _ _)).trans ?_
          rfl
        · simp only [Assemble.PlaneEvents.EState.run, hi, Function.update_self]
      · left
        simp only [Assemble.PlaneEvents.EState.run, hi]
        exact ⟨Function.update_of_ne hij _ _, Function.update_of_ne hij _ _⟩
    · left; simp only [Assemble.PlaneEvents.EState.run, hi]; exact ⟨trivial, trivial⟩
  | progress i q =>
    rcases hi : s.phase i with _ | ⟨a0, cf0⟩ | y
    · left; simp only [Assemble.PlaneEvents.EState.run, hi]; exact ⟨trivial, trivial⟩
    · left; simp only [Assemble.PlaneEvents.EState.run, hi]; exact ⟨trivial, trivial⟩
    · by_cases hon : paths.on (s.conf i).1.1 y q
      · by_cases hij : j = i
        · subst hij
          right; right; right; left
          refine ⟨y, q, rfl, hi, hon, ?_, ?_⟩
          · simp only [Assemble.PlaneEvents.EState.run, hi, hon, ite_true]
            exact congrArg (fun x : (sys.Pos × sys.Light) × S => x.1.1)
              (Function.update_self (f := (s.conf : Fin _ → (sys.Pos × sys.Light) × S)) _ _)
          · simp only [Assemble.PlaneEvents.EState.run, hi, hon, ite_true]
        · left
          simp only [Assemble.PlaneEvents.EState.run, hi, hon, ite_true]
          exact ⟨Function.update_of_ne hij _ _, trivial⟩
      · left
        simp only [Assemble.PlaneEvents.EState.run, hi, hon, ite_false]
        exact ⟨trivial, trivial⟩
  | arrive i =>
    rcases hi : s.phase i with _ | ⟨a0, cf0⟩ | y
    · left; simp only [Assemble.PlaneEvents.EState.run, hi]; exact ⟨trivial, trivial⟩
    · left; simp only [Assemble.PlaneEvents.EState.run, hi]; exact ⟨trivial, trivial⟩
    · by_cases hij : j = i
      · subst hij
        right; right; right; right
        refine ⟨y, rfl, hi, ?_, ?_⟩
        · simp only [Assemble.PlaneEvents.EState.run, hi]
          exact congrArg (fun x : (sys.Pos × sys.Light) × S => x.1.1)
            (Function.update_self (f := (s.conf : Fin _ → (sys.Pos × sys.Light) × S)) _ _)
        · simp only [Assemble.PlaneEvents.EState.run, hi, Function.update_self]
      · left
        simp only [Assemble.PlaneEvents.EState.run, hi]
        exact ⟨Function.update_of_ne hij _ _, Function.update_of_ne hij _ _⟩

/-- **The snapshot held after a *Look***: the adversary's choice of some time, and the robot's
own entry is its current position and colour (it does not change before its *Compute*). -/
theorem si_looked {n : ℕ} {sys : MobilityMatters.Common.System (Fin n)} {S : Type*}
    {alg : MobilityMatters.Common.Algorithm sys S} {paths : Assemble.PlaneEvents.Paths sys}
    (r : Assemble.PlaneEvents.ERun sys alg paths) :
    ∀ t i a cf, (r.state t).phase i = .looked a cf →
      (∃ m, a = r.adv m) ∧ cf i = ((r.state t).conf i).1 := by
  intro t
  induction t with
  | zero =>
    intro i a cf h
    simp [Assemble.PlaneEvents.ERun.state] at h
  | succ t ih =>
    intro i a cf h
    rcases si_cases (r.state t) (r.adv t) (r.ev t) i (r.state (t + 1)) rfl with
      ⟨hc, hp⟩ | ⟨-, -, hc, hp⟩ | ⟨-, a', cf', -, -, hp⟩ | ⟨y, q, -, -, -, -, hp⟩ |
        ⟨y, -, -, -, hp⟩
    · rw [hp] at h
      obtain ⟨hm, he⟩ := ih i a cf h
      exact ⟨hm, he.trans (congrArg Prod.fst hc).symm⟩
    · rw [hp] at h
      cases h
      exact ⟨⟨t, rfl⟩, by rw [hc]; rfl⟩
    · rw [hp] at h; cases h
    · rw [hp] at h; cases h
    · rw [hp] at h; cases h

/-- A robot whose configuration and phase do not change keeps its position and target. -/
theorem si_tgt_congr {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) (t : ℕ)
    (j : Fin k) (h1 : (r.state (t + 1)).conf j = (r.state t).conf j)
    (h2 : (r.state (t + 1)).phase j = (r.state t).phase j) :
    r.posAt (t + 1) j = r.posAt t j ∧ tgt r (t + 1) j = tgt r t j := by
  have hp : r.posAt (t + 1) j = r.posAt t j := by
    show ((r.state (t + 1)).conf j).1.1 = ((r.state t).conf j).1.1
    rw [h1]
  refine ⟨hp, ?_⟩
  unfold tgt
  rw [h2, hp, h1]

/-- Two points each on the segment from the other to `y` coincide. -/
theorem si_seg_back {x q y : P} (hq : q ∈ segment ℝ x y) (hx : x ∈ segment ℝ q y) : x = q := by
  have h1 := dist_add_dist_of_mem_segment hq
  have h2 := dist_add_dist_of_mem_segment hx
  have h3 : dist x q = 0 := by
    have := dist_comm q x
    linarith [dist_nonneg (x := x) (y := q)]
  exact dist_eq_zero.1 h3

/-- **The reservation after a step**: unless robot `j` looks while idle, its new reservation
lies in its old one, and contains its old position only if it did not move. -/
theorem si_res_step {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) (t : ℕ)
    (j : Fin k) (hnl : ¬ (r.ev t = .look j ∧ (r.state t).phase j = .idle)) :
    res r (t + 1) j ⊆ res r t j ∧
      (r.posAt t j ∈ res r (t + 1) j → r.posAt (t + 1) j = r.posAt t j) := by
  rcases si_cases (r.state t) (r.adv t) (r.ev t) j (r.state (t + 1)) rfl with
    ⟨hc, hp⟩ | ⟨he, hi, -, -⟩ | ⟨-, a, cf, hph, hc, hp⟩ | ⟨y, q, -, hph, hon, hc, hp⟩ |
      ⟨y, -, hph, hc, hp⟩
  · obtain ⟨h1, h2⟩ := si_tgt_congr r t j hc hp
    unfold res
    rw [h1, h2]
    exact ⟨subset_rfl, fun _ => rfl⟩
  · exact absurd ⟨he, hi⟩ hnl
  · have h1 : r.posAt (t + 1) j = r.posAt t j := hc
    have h2 : tgt r (t + 1) j = tgt r t j := by
      unfold tgt
      rw [hp, hph]
    unfold res
    rw [h1, h2]
    exact ⟨subset_rfl, fun _ => rfl⟩
  · have h1 : r.posAt (t + 1) j = q := hc
    have ht : tgt r t j = y := by unfold tgt; rw [hph]
    have ht' : tgt r (t + 1) j = y := by unfold tgt; rw [hp]
    have hq : q ∈ segment ℝ (r.posAt t j) y := hon
    unfold res
    rw [h1, ht, ht']
    refine ⟨(convex_segment _ _).segment_subset hq (right_mem_segment ℝ _ _), fun hx => ?_⟩
    exact (si_seg_back hq hx).symm
  · have h1 : r.posAt (t + 1) j = y := hc
    have ht : tgt r t j = y := by unfold tgt; rw [hph]
    have ht' : tgt r (t + 1) j = r.posAt (t + 1) j := by unfold tgt; rw [hp]
    unfold res
    rw [ht', h1, ht]
    refine ⟨(convex_segment _ _).segment_subset (right_mem_segment ℝ _ _)
      (right_mem_segment ℝ _ _), fun hx => ?_⟩
    exact (si_seg_back (right_mem_segment ℝ _ _) hx).symm

/-- A robot's new position lies in its old reservation. -/
theorem si_pos_mem {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) (t : ℕ)
    (j : Fin k) : r.posAt (t + 1) j ∈ res r t j := by
  rcases si_cases (r.state t) (r.adv t) (r.ev t) j (r.state (t + 1)) rfl with
    ⟨hc, -⟩ | ⟨-, -, hc, -⟩ | ⟨-, a, cf, -, hc, -⟩ | ⟨y, q, -, hph, hon, hc, -⟩ |
      ⟨y, -, hph, hc, -⟩
  · have h1 : r.posAt (t + 1) j = r.posAt t j := by
      show ((r.state (t + 1)).conf j).1.1 = ((r.state t).conf j).1.1
      rw [hc]
    rw [h1]; exact left_mem_segment ℝ _ _
  · have h1 : r.posAt (t + 1) j = r.posAt t j := by
      show ((r.state (t + 1)).conf j).1.1 = ((r.state t).conf j).1.1
      rw [hc]
    rw [h1]; exact left_mem_segment ℝ _ _
  · have h1 : r.posAt (t + 1) j = r.posAt t j := hc
    rw [h1]; exact left_mem_segment ℝ _ _
  · have h1 : r.posAt (t + 1) j = q := hc
    have ht : tgt r t j = y := by unfold tgt; rw [hph]
    unfold res
    rw [h1, ht]
    exact hon
  · have h1 : r.posAt (t + 1) j = y := hc
    have ht : tgt r t j = y := by unfold tgt; rw [hph]
    unfold res
    rw [h1, ht]
    exact right_mem_segment ℝ _ _

/-- A separated pair stays separated over a step in which neither robot looks while idle. -/
theorem si_sep_succ {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) (t : ℕ)
    (i j : Fin k) (hi : ¬ (r.ev t = .look i ∧ (r.state t).phase i = .idle))
    (hj : ¬ (r.ev t = .look j ∧ (r.state t).phase j = .idle)) (h : SepAt r t i j) :
    SepAt r (t + 1) i j := by
  obtain ⟨hsi, hbi⟩ := si_res_step r t i hi
  obtain ⟨hsj, hbj⟩ := si_res_step r t j hj
  intro p hp q hq
  obtain ⟨h1, h2⟩ := h p (hsi hp) q (hsj hq)
  refine ⟨h1, ?_⟩
  rcases h2 with ⟨hp1, hq1⟩ | h2
  · subst hp1 hq1
    exact Or.inl ⟨(hbi hp).symm, (hbj hq).symm⟩
  · exact Or.inr h2

/-- The invariant is kept by a step in which no robot looks while idle. -/
theorem si_inv_succ {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) (t : ℕ)
    (hnl : ∀ j, ¬ (r.ev t = .look j ∧ (r.state t).phase j = .idle)) (h : Inv r t) :
    Inv r (t + 1) :=
  fun i j hij => si_sep_succ r t i j (hnl i) (hnl j) (h i j hij)

/-- `SepAt` is symmetric. -/
theorem si_sep_symm {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) (t : ℕ)
    (i j : Fin k) (h : SepAt r t i j) : SepAt r t j i := by
  intro p hp q hq
  obtain ⟨h1, h2⟩ := h q hq p hp
  rw [dist_comm] at h1 h2
  refine ⟨h1, ?_⟩
  rcases h2 with ⟨hq1, hp1⟩ | h2
  · exact Or.inl ⟨hp1, hq1⟩
  · exact Or.inr h2

/-- The invariant gives the swept check of the step. -/
theorem swept_of_inv {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) (t : ℕ)
    (h : Inv r t) : SweptFree .touchAtRest (r.posAt t) (r.posAt (t + 1)) := by
  intro i j hij p hp q hq
  have hsub : segment ℝ (r.posAt t i) (r.posAt (t + 1) i) ⊆ res r t i :=
    (convex_segment _ _).segment_subset (left_mem_segment ℝ _ _) (si_pos_mem r t i)
  have hsub' : segment ℝ (r.posAt t j) (r.posAt (t + 1) j) ⊆ res r t j :=
    (convex_segment _ _).segment_subset (left_mem_segment ℝ _ _) (si_pos_mem r t j)
  obtain ⟨h1, h2⟩ := h i j hij p (hsub hp) q (hsub' hq)
  exact ⟨h1, fun _ => h2⟩

/-- The start: every robot idle at its start point, discs not overlapping. -/
theorem inv_zero {k : ℕ} (inst : PlaneInstance k) (hinj : Function.Injective inst.start)
    (hfat : FatConfig inst.start) (r : Stmts.Run bhagatProg k inst) (d : PlaneEventCrash r)
    (hadm : RunAdmitted bhagatProg inst r d) : Inv r 0 := by
  obtain ⟨h0, -, -, -, -⟩ := hadm
  have hpos : ∀ l, r.posAt 0 l = inst.start l := by
    intro l
    show ((r.c₀ l).1.1 : P) = inst.start l
    rw [h0]
    rfl
  have htg : ∀ l, tgt r 0 l = r.posAt 0 l := fun _ => rfl
  intro i j hij p hp q hq
  simp only [res, htg, segment_same, Set.mem_singleton_iff] at hp hq
  subst hp hq
  refine ⟨?_, Or.inl ⟨rfl, rfl⟩⟩
  rw [hpos, hpos]
  exact hfat i j hij

/-- An event other than a *Look* (idle, *Compute*, *progress*, *arrive*) keeps the invariant. -/
theorem inv_step_other {k : ℕ} (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmitted bhagatProg inst r d) (t : ℕ)
    (hev : ∀ i, r.ev t ≠ .look i) (h : Inv r t) : Inv r (t + 1) := by
  refine si_inv_succ r t (fun j hj => hev j hj.1) h

/-- A *Look* of a robot that is not idle changes nothing. -/
theorem inv_look_busy {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) (t : ℕ)
    (i : Fin k) (hev : r.ev t = .look i) (hb : (r.state t).phase i ≠ .idle) (h : Inv r t) :
    Inv r (t + 1) := by
  refine si_inv_succ r t (fun j hj => ?_) h
  by_cases hji : j = i
  · subst hji
    exact hb hj.2
  · have h1 := hj.1
    rw [hev] at h1
    cases h1
    exact hji rfl

/-- A *Look* of an idle robot keeps the invariant once its new reservation is separated from
the others. -/
theorem inv_look_of_sep {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) (t : ℕ)
    (i : Fin k) (hev : r.ev t = .look i) (h : Inv r t)
    (hs : ∀ j, j ≠ i → SepAt r (t + 1) i j) : Inv r (t + 1) := by
  have hnl : ∀ j, j ≠ i → ¬ (r.ev t = .look j ∧ (r.state t).phase j = .idle) := by
    intro j hji hj
    have h1 := hj.1
    rw [hev] at h1
    cases h1
    exact hji rfl
  intro a b hab
  by_cases ha : a = i
  · subst ha
    exact hs b (Ne.symm hab)
  · by_cases hb : b = i
    · subst hb
      exact si_sep_symm r (t + 1) _ _ (hs a ha)
    · exact si_sep_succ r t a b (hnl a ha) (hnl b hb) (h a b hab)

/-- **The target held after a *Look*, in global coordinates** (as `Bridge.compute_gRule`): the
snapshot's own entry is the robot's position and colour, and the target is that of `gRule σ`
for the sign `σ = ±1` of the robot's frame. -/
theorem tgt_looked {k : ℕ} (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmitted bhagatProg inst r d) (t : ℕ) (i : Fin k)
    (a : PlaneAdv k) (cf : Fin k → P × Col) (h : (r.state t).phase i = .looked a cf) :
    (cf i).1 = r.posAt t i ∧ (cf i).2 = colAt r t i ∧
      ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ tgt r t i = (gRule σ (cf i).1 (cf i).2 (gviewF cf i)).2 := by
  obtain ⟨-, hfr, -, -, -⟩ := hadm
  obtain ⟨⟨m, hm⟩, hcf⟩ := si_looked r t i a cf h
  have hR : (a.frames i).R 0 1 = 0 ∧ (a.frames i).R 1 1 = 1 := by
    have h' := hfr.1 m i
    rw [← hm] at h'
    exact mem_oneAxisFrames_similarity.1 h'
  have hsc : (a.frames i).scale = 1 := by
    have h' := hfr.2 m i
    dsimp only at h'
    rw [← hm] at h'
    exact h'
  obtain ⟨σ, hσ, -, hdest⟩ :=
    Bridge.rule_frameF (a.frames i) hR.1 hR.2 hsc (cf i).1 (cf i).2 (gviewF cf i)
  refine ⟨congrArg Prod.fst hcf, congrArg Prod.snd hcf, σ, hσ, ?_⟩
  unfold tgt
  rw [h]
  show (a.frames i).toGlobal (bRule ((a.frames i).toLocal (cf i).1)
      (cf i).2 (Common.Multiplicity.observe .none
        (((a.frames i).toLocal (cf i).1, (cf i).2) ::ₘ
          sightColoredRobots MobilityMatters.Plane.Visibility.unlimited
            (fun c i j => SeesFatBoundary c i j) (a.frames i) (fun j => (cf j).1)
            (fun j => (cf j).2) i))).2 = _
  rw [Bridge.fb_others, hdest]

/-- **Assembly**: safe *Look*s of every colour give `SafetyStmt bhagatProg`. -/
theorem safety_of_looks (H : LookSafe (fun _ => True)) : SafetyStmt bhagatProg := by
  intro k inst hk hinj hfat r d hadm
  have hall : ∀ t, ∀ s ≤ t, Inv r s := by
    intro t
    induction t with
    | zero =>
      intro s hs
      obtain rfl : s = 0 := Nat.le_zero.1 hs
      exact inv_zero inst hinj hfat r d hadm
    | succ t ih =>
      intro s hs
      rcases Nat.lt_or_ge s (t + 1) with hlt | hge
      · exact ih s (Nat.lt_succ_iff.1 hlt)
      · obtain rfl : s = t + 1 := le_antisymm hs hge
        by_cases hl : ∃ i, r.ev t = .look i
        · obtain ⟨i, hev⟩ := hl
          by_cases hb : (r.state t).phase i = .idle
          · exact inv_look_of_sep r t i hev (ih t le_rfl)
              (H k inst hk hinj hfat r d hadm t i ih hev hb trivial)
          · exact inv_look_busy r t i hev hb (ih t le_rfl)
        · exact inv_step_other inst r d hadm t (fun i hi => hl ⟨i, hi⟩) (ih t le_rfl)
  intro t
  exact swept_of_inv r t (hall t t le_rfl)

end

end MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.SafetyInv
