module

public import MobilityMatters.Survey.Gathering.TwoRobotMirror
public import MobilityMatters.Survey.Gathering.FcomAlg5Solves

@[expose] public section

/-!
# Two FCOM colours do not suffice, even with termination (row 41)

`proof/gathering-fcom-row41.md`.  The generated model of `two-fcom` lets a program terminate
(`axes_two_fcom.terminate`): a terminating *Compute* does not move and the robot has no event
afterwards.  This file builds the **event runs of a round policy with termination**: round `t`
occupies the times `6t, …, 6t + 5` (the active robots look, then compute, then arrive — a robot
whose view terminates does not arrive), and the policy chooses the active set and a turn bit
from the state at the beginning of the round.

The adversary (mirror frames of `TwoRobotMirror`): a **certificate with termination** `d`
(every colour at `d` terminates, stays or goes to the other robot) gives the FSYNC run from `0`,
`(d, 0)` (`polC`, `invCH_all`); otherwise the adaptive policy `polA`: both robots when neither
view terminates and they would not meet, else one robot in turn; when exactly one view
terminates (a **commit**), the mover alone, unless every solo move of the mover leads to a commit
again (`ChainInf`), in which case both: the terminating robot stops, and the survivor either
follows the chain for ever or terminates apart (`commit_inf_step`).  Fairness: `fair_rounds`;
the event run is admitted (`admitted_theRun`: a terminated robot has no event afterwards, every
robot that never terminates completes a cycle infinitely often).  Rows 41 and 42 at the end.
-/

namespace MobilityMatters.Survey.Gathering.TwoFcomTerminate

open Classical MobilityMatters MobilityMatters.Common MobilityMatters.Plane
  MobilityMatters.Assemble.Plane MobilityMatters.Assemble.PlaneEvents MobilityMatters.Formalization
  MobilityMatters.Survey.Gathering.Models MobilityMatters.Survey.Gathering.TwoRobotNormalised
  MobilityMatters.Survey.Gathering.TwoRobotMirror
open MobilityMatters.Assemble.Plane.Compose (compose composeT_questionOnT_colours_of_questionOn)
open MobilityMatters.Assemble.Plane.SplitCheck (partsOf goalOf goalOf_gathering)

set_option linter.unusedSectionVars false

/-- The axes of `two-fcom` (`axes_two_fcom_eqU`). -/
abbrev AX : PlaneAxes := axesU .fcom (.nonRigid 1) .async .known false true

section Ev

variable (alg : PlaneAlgo AX 2)

/-- The system. -/
noncomputable abbrev SysT := PlaneAlgo.system AX alg
/-- The engine's algorithm. -/
noncomputable abbrev AlgT := PlaneAlgo.algorithm AX alg
/-- The paths. -/
noncomputable abbrev PthT := planePaths AX alg
/-- A state of an event run. -/
abbrev StT := EState (SysT alg) (planeState AX.memory)

/-- Robot `i` terminates when it computes on the configuration `c` with the adversary `adv`. -/
def hl (adv : PlaneAdv 2) (c : CfU alg) (i : Fin 2) : Prop :=
  alg.halt (planeSnapshot.view AX.memory.access ((SysT alg).look adv (fun j => (c j).1) i)) = true

/-- The events of a round, slot by slot. -/
noncomputable def slotT (A : Set (Fin 2)) (h : Fin 2 → Prop) : ℕ → Ev 2 P
  | 0 => if (0 : Fin 2) ∈ A then .look 0 else .idle
  | 1 => if (1 : Fin 2) ∈ A then .look 1 else .idle
  | 2 => if (0 : Fin 2) ∈ A then .compute 0 else .idle
  | 3 => if (1 : Fin 2) ∈ A then .compute 1 else .idle
  | 4 => if (0 : Fin 2) ∈ A ∧ ¬ h 0 then .arrive 0 else .idle
  | 5 => if (1 : Fin 2) ∈ A ∧ ¬ h 1 then .arrive 1 else .idle
  | _ => .idle

/-- The six events of a round applied to a state. -/
noncomputable def runSlots (adv : PlaneAdv 2) (A : Set (Fin 2)) (h : Fin 2 → Prop) (s : StT alg) :
    StT alg :=
  let f := fun (s : StT alg) (k : ℕ) => s.run (AlgT alg) (PthT alg) adv (slotT A h k)
  f (f (f (f (f (f s 0) 1) 2) 3) 4) 5

/-- A round policy: from the state at the beginning of a round and a turn bit, the active set
and the next turn bit. -/
abbrev Policy := StT alg × Fin 2 → Set (Fin 2) × Fin 2

variable {alg}

/-- The states at the beginning of the rounds. -/
noncomputable def rounds (pol : Policy alg) (c₀ : CfU alg) (t₀ : Fin 2) : ℕ → StT alg × Fin 2
  | 0 => (⟨c₀, fun _ => .idle⟩, t₀)
  | t + 1 =>
    let p := rounds pol c₀ t₀ t
    let adv := advM alg p.1.conf
    (runSlots alg adv (pol p).1 (hl alg adv p.1.conf) p.1, (pol p).2)

/-- **The event run of a round policy.** -/
noncomputable def theRun (pol : Policy alg) (c₀ : CfU alg) (t₀ : Fin 2) :
    ERun (SysT alg) (AlgT alg) (PthT alg) where
  c₀ := c₀
  ev := fun m =>
    let p := rounds pol c₀ t₀ (m / 6)
    slotT (pol p).1 (hl alg (advM alg p.1.conf) p.1.conf) (m % 6)
  adv := fun m => advM alg (rounds pol c₀ t₀ (m / 6)).1.conf

theorem div6 (t k : ℕ) (hk : k < 6) : (6 * t + k) / 6 = t := by omega
theorem mod6 (t k : ℕ) (hk : k < 6) : (6 * t + k) % 6 = k := by omega

theorem theRun_ev (pol : Policy alg) (c₀ : CfU alg) (t₀ : Fin 2) (t k : ℕ) (hk : k < 6) :
    (theRun pol c₀ t₀).ev (6 * t + k) =
      slotT (pol (rounds pol c₀ t₀ t)).1
        (hl alg (advM alg (rounds pol c₀ t₀ t).1.conf) (rounds pol c₀ t₀ t).1.conf) k := by
  simp only [theRun, div6 t k hk, mod6 t k hk]
  rfl

theorem theRun_adv (pol : Policy alg) (c₀ : CfU alg) (t₀ : Fin 2) (t k : ℕ) (hk : k < 6) :
    (theRun pol c₀ t₀).adv (6 * t + k) = advM alg (rounds pol c₀ t₀ t).1.conf := by
  simp only [theRun, div6 t k hk]
  rfl

/-- **The event run at the beginning of round `t` is the round state.** -/
theorem theRun_state (pol : Policy alg) (c₀ : CfU alg) (t₀ : Fin 2) (t : ℕ) :
    (theRun pol c₀ t₀).state (6 * t) = (rounds pol c₀ t₀ t).1 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have e : ∀ k, k < 6 → (theRun pol c₀ t₀).state (6 * t + k + 1) =
        ((theRun pol c₀ t₀).state (6 * t + k)).run (AlgT alg) (PthT alg)
          (advM alg (rounds pol c₀ t₀ t).1.conf)
          (slotT (pol (rounds pol c₀ t₀ t)).1
            (hl alg (advM alg (rounds pol c₀ t₀ t).1.conf) (rounds pol c₀ t₀ t).1.conf) k) := by
      intro k hk
      show ((theRun pol c₀ t₀).state (6 * t + k)).run _ _ ((theRun pol c₀ t₀).adv (6 * t + k))
        ((theRun pol c₀ t₀).ev (6 * t + k)) = _
      rw [theRun_ev pol c₀ t₀ t k hk, theRun_adv pol c₀ t₀ t k hk]
    rw [show 6 * (t + 1) = 6 * t + 5 + 1 by ring, e 5 (by norm_num),
      show 6 * t + 5 = 6 * t + 4 + 1 by ring, e 4 (by norm_num),
      show 6 * t + 4 = 6 * t + 3 + 1 by ring, e 3 (by norm_num),
      show 6 * t + 3 = 6 * t + 2 + 1 by ring, e 2 (by norm_num),
      show 6 * t + 2 = 6 * t + 1 + 1 by ring, e 1 (by norm_num),
      show 6 * t + 1 = 6 * t + 0 + 1 by ring, e 0 (by norm_num), Nat.add_zero, ih]
    rfl

/-- The configuration after a round: the active robots compute; those that terminate keep
their place. -/
noncomputable def roundC (alg : PlaneAlgo AX 2) (A : Set (Fin 2)) (adv : PlaneAdv 2)
    (c : CfU alg) (h : Fin 2 → Prop) : CfU alg :=
  fun i => if i ∈ A ∧ h i then (((c i).1.1, (stepU alg A adv c i).1.2), (stepU alg A adv c i).2)
    else stepU alg A adv c i

/-- The phases after a round. -/
noncomputable def roundPh (alg : PlaneAlgo AX 2) (A : Set (Fin 2)) (adv : PlaneAdv 2)
    (s : StT alg) (h : Fin 2 → Prop) : Fin 2 → Phase (SysT alg) :=
  fun i => if i ∈ A then (if h i then .moving (stepU alg A adv s.conf i).1.1 else .idle)
    else s.phase i

theorem funext_fin2 {α : Fin 2 → Type*} {f g : (i : Fin 2) → α i} (h0 : f 0 = g 0)
    (h1 : f 1 = g 1) : f = g := by
  funext i; fin_cases i
  · exact h0
  · exact h1

/-- The state after the *Looks* of a round. -/
noncomputable def lookSt (adv : (SysT alg).Adv) (A : Set (Fin 2)) (s : StT alg) : StT alg :=
  ⟨s.conf, fun i => if i ∈ A then .looked adv s.seen else s.phase i⟩

/-- The output of the *Compute* of robot `i` on the configuration `c`. -/
noncomputable def outT (adv : (SysT alg).Adv) (c : CfU alg) (i : Fin 2) :=
  (AlgT alg).compute (c i).2 ((SysT alg).look adv (fun j => (c j).1) i)

/-- The state after the *Computes* of a round. -/
noncomputable def compSt (adv : (SysT alg).Adv) (A : Set (Fin 2)) (s : StT alg) : StT alg :=
  ⟨fun i => if i ∈ A then (((s.conf i).1.1,
      (PthT alg).write ((SysT alg).look adv (fun j => (s.conf j).1) i) (s.conf i).1.2
        (outT adv s.conf i).2.1), (outT adv s.conf i).1) else s.conf i,
   fun i => if i ∈ A then
      .moving ((SysT alg).move adv (fun j => (s.conf j).1) i (outT adv s.conf i).2.2)
    else s.phase i⟩

theorem run_idle' (s : StT alg) (adv : (SysT alg).Adv) :
    s.run (AlgT alg) (PthT alg) adv .idle = s := rfl

theorem slots_look (adv : (SysT alg).Adv) (A : Set (Fin 2)) (h : Fin 2 → Prop) (s : StT alg)
    (hid : ∀ i ∈ A, s.phase i = .idle) :
    ((s.run (AlgT alg) (PthT alg) adv (slotT A h 0)).run (AlgT alg) (PthT alg) adv (slotT A h 1)) =
      lookSt adv A s := by
  obtain ⟨c, ph⟩ := s
  by_cases h0 : (0 : Fin 2) ∈ A <;> by_cases h1 : (1 : Fin 2) ∈ A
  · have e0 := hid 0 h0; have e1 := hid 1 h1
    simp only at e0 e1
    simp only [slotT, if_pos h0, if_pos h1, EState.run, e0]
    simp only [Function.update_of_ne (show (1 : Fin 2) ≠ 0 by decide), e1]
    refine EState.ext' rfl (funext_fin2 ?_ ?_) <;> simp [lookSt, h0, h1] <;> rfl
  · have e0 := hid 0 h0
    simp only at e0
    simp only [slotT, if_pos h0, if_neg h1, EState.run, e0]
    refine EState.ext' rfl (funext_fin2 ?_ ?_) <;> simp [lookSt, h0, h1] <;> rfl
  · have e1 := hid 1 h1
    simp only at e1
    simp only [slotT, if_neg h0, if_pos h1, EState.run, e1]
    refine EState.ext' rfl (funext_fin2 ?_ ?_) <;> simp [lookSt, h0, h1] <;> rfl
  · simp only [slotT, if_neg h0, if_neg h1, EState.run]
    refine EState.ext' rfl (funext_fin2 ?_ ?_) <;> simp [lookSt, h0, h1]

theorem slots_compute (adv : (SysT alg).Adv) (A : Set (Fin 2)) (h : Fin 2 → Prop) (s : StT alg) :
    (((lookSt adv A s).run (AlgT alg) (PthT alg) adv (slotT A h 2)).run (AlgT alg) (PthT alg) adv
      (slotT A h 3)) = compSt adv A s := by
  obtain ⟨c, ph⟩ := s
  have hp : ∀ i, i ∈ A → (lookSt adv A ⟨c, ph⟩).phase i = .looked adv (fun j => (c j).1) := by
    intro i hi; simp only [lookSt, if_pos hi]; rfl
  by_cases h0 : (0 : Fin 2) ∈ A <;> by_cases h1 : (1 : Fin 2) ∈ A
  · simp only [slotT, if_pos h0, if_pos h1, EState.run, hp 0 h0]
    simp only [Function.update_of_ne (show (1 : Fin 2) ≠ 0 by decide), hp 1 h1]
    refine EState.ext' (funext_fin2 ?_ ?_) (funext_fin2 ?_ ?_) <;>
      simp [compSt, lookSt, h0, h1, outT] <;>
      first | rfl | exact ⟨⟨rfl, rfl⟩, rfl⟩ | (erw [Function.update_self]) |
        (erw [Function.update_of_ne (show (0 : Fin 2) ≠ 1 by decide), Function.update_self]) |
        (erw [Function.update_of_ne (show (1 : Fin 2) ≠ 0 by decide)])
  · simp only [slotT, if_pos h0, if_neg h1, EState.run, hp 0 h0]
    refine EState.ext' (funext_fin2 ?_ ?_) (funext_fin2 ?_ ?_) <;>
      simp [compSt, lookSt, h0, h1, outT] <;>
      first | rfl | exact ⟨⟨rfl, rfl⟩, rfl⟩ | (erw [Function.update_self]) |
        (erw [Function.update_of_ne (show (0 : Fin 2) ≠ 1 by decide), Function.update_self]) |
        (erw [Function.update_of_ne (show (1 : Fin 2) ≠ 0 by decide)])
  · simp only [slotT, if_neg h0, if_pos h1, EState.run, hp 1 h1]
    refine EState.ext' (funext_fin2 ?_ ?_) (funext_fin2 ?_ ?_) <;>
      simp [compSt, lookSt, h0, h1, outT] <;>
      first | rfl | exact ⟨⟨rfl, rfl⟩, rfl⟩ | (erw [Function.update_self]) |
        (erw [Function.update_of_ne (show (0 : Fin 2) ≠ 1 by decide), Function.update_self]) |
        (erw [Function.update_of_ne (show (1 : Fin 2) ≠ 0 by decide)])
  · simp only [slotT, if_neg h0, if_neg h1, EState.run]
    refine EState.ext' (funext_fin2 ?_ ?_) (funext_fin2 ?_ ?_) <;>
      simp [compSt, lookSt, h0, h1, outT] <;>
      first | rfl | exact ⟨⟨rfl, rfl⟩, rfl⟩ | (erw [Function.update_self]) |
        (erw [Function.update_of_ne (show (0 : Fin 2) ≠ 1 by decide), Function.update_self]) |
        (erw [Function.update_of_ne (show (1 : Fin 2) ≠ 0 by decide)])

theorem slots_arrive (adv : (SysT alg).Adv) (A : Set (Fin 2)) (h : Fin 2 → Prop) (s : StT alg) :
    (((compSt adv A s).run (AlgT alg) (PthT alg) adv (slotT A h 4)).run (AlgT alg) (PthT alg) adv
      (slotT A h 5)) = ⟨roundC alg A adv s.conf h, roundPh alg A adv s h⟩ := by
  obtain ⟨c, ph⟩ := s
  by_cases h0 : (0 : Fin 2) ∈ A <;> by_cases h1 : (1 : Fin 2) ∈ A <;>
    by_cases g0 : h 0 <;> by_cases g1 : h 1 <;>
    simp [slotT, h0, h1, g0, g1, EState.run, compSt] <;>
    refine EState.ext' (funext_fin2 ?_ ?_) (funext_fin2 ?_ ?_) <;>
    simp [roundC, roundPh, compSt, h0, h1, g0, g1, stepW, outAt, lightAt, outT] <;>
    first | rfl | exact ⟨⟨rfl, rfl⟩, rfl⟩ | exact ⟨rfl, rfl⟩ | (erw [Function.update_self]) |
      (erw [Function.update_of_ne (show (0 : Fin 2) ≠ 1 by decide), Function.update_self]) |
      (erw [Function.update_of_ne (show (1 : Fin 2) ≠ 0 by decide)])

/-- **The round lemma**: the six slot events of a round from a state in which the active
robots wait. -/
theorem runSlots_eq (adv : (SysT alg).Adv) (A : Set (Fin 2)) (h : Fin 2 → Prop) (s : StT alg)
    (hid : ∀ i ∈ A, s.phase i = .idle) :
    runSlots alg adv A h s = ⟨roundC alg A adv s.conf h, roundPh alg A adv s h⟩ := by
  unfold runSlots
  simp only
  rw [slots_look adv A h s hid, slots_compute adv A h s, slots_arrive]

end Ev

/-! ## Views under the mirror frames, and the positions after a round -/

section Views

variable {alg : PlaneAlgo AX 2}

/-- The view `(r, b)` terminates. -/
def HV (alg : PlaneAlgo AX 2) (r : ℝ) (b : LtU alg) : Prop :=
  alg.halt (cvFcomM alg r b b) = true

/-- The local destination of the view `(r, b)`. -/
noncomputable def DDt (alg : PlaneAlgo AX 2) (r : ℝ) (b : LtU alg) : P := Dst alg (cvFcomM alg) r b b

/-- **A certificate with termination**: every colour at `r` terminates, stays or goes to the
other robot. -/
def CertH (alg : PlaneAlgo AX 2) (r : ℝ) : Prop :=
  ∀ b : LtU alg, HV alg r b ∨ DDt alg r b = 0 ∨ DDt alg r b = rE r

theorem certAt_certH {r : ℝ} (h : CertAt alg (cvFcomM alg) r) : CertH alg r := fun b =>
  (h b).elim (fun h0 => Or.inr (Or.inl h0)) (fun h1 => Or.inr (Or.inr h1))

theorem hl_iff (c : CfU alg) (hne : (c 0).1.1 ≠ (c 1).1.1) (i : Fin 2) :
    hl alg (advM alg c) c i ↔ HV alg (dist2 alg c) (c (oth i)).1.2 := by
  unfold hl HV
  rw [view_fcomM alg c hne i]
  rfl

theorem dst_eq (c : CfU alg) (i : Fin 2) :
    Dst alg (cvFcomM alg) (dist2 alg c) (c i).1.2 (c (oth i)).1.2 =
      DDt alg (dist2 alg c) (c (oth i)).1.2 := rfl

/-- **The mover's move is genuine**: without a certificate at `r`, if the view of one colour
terminates and the other's does not, the other colour's view is a genuine move. -/
theorem mover_genuine (hcard : TwoColours alg) {r : ℝ} (hnc : ¬ CertH alg r) {x y : LtU alg}
    (hy : HV alg r y) (hx : ¬ HV alg r x) : DDt alg r x ≠ rE r ∧ DDt alg r x ≠ 0 := by
  have hxy : x ≠ y := by rintro rfl; exact hx hy
  by_contra hcon
  apply hnc
  intro b
  rcases hcard x y b hxy with rfl | rfl
  · right
    by_cases h0 : DDt alg r b = 0
    · exact Or.inl h0
    · right; by_contra h1; exact hcon ⟨h1, h0⟩
  · exact Or.inl hy

theorem roundC_inactive {A : Set (Fin 2)} {adv : PlaneAdv 2} {c : CfU alg} {h : Fin 2 → Prop}
    {i : Fin 2} (hi : i ∉ A) : roundC alg A adv c h i = c i := by
  simp only [roundC]
  rw [if_neg (fun h' => hi h'.1)]
  simp only [stepU, stepW, if_neg hi]

theorem roundC_active {A : Set (Fin 2)} {adv : PlaneAdv 2} {c : CfU alg} {h : Fin 2 → Prop}
    {i : Fin 2} (hh : ¬ h i) : roundC alg A adv c h i = stepU alg A adv c i := by
  simp [roundC, hh]

theorem roundC_halt_pos {A : Set (Fin 2)} {adv : PlaneAdv 2} {c : CfU alg} {h : Fin 2 → Prop}
    {i : Fin 2} (hi : i ∈ A) (hh : h i) : (roundC alg A adv c h i).1.1 = (c i).1.1 := by
  simp [roundC, hi, hh]

theorem roundC_halt_col {A : Set (Fin 2)} {adv : PlaneAdv 2} {c : CfU alg} {h : Fin 2 → Prop}
    {i : Fin 2} (hi : i ∈ A) (hh : h i) :
    (roundC alg A adv c h i).1.2 = (stepU alg A adv c i).1.2 := by
  simp [roundC, hi, hh]

/-- A round in which nobody moves (every active robot terminates) keeps the positions. -/
theorem roundC_pos_still {A : Set (Fin 2)} {adv : PlaneAdv 2} {c : CfU alg} {h : Fin 2 → Prop}
    (hall : ∀ i ∈ A, h i) (i : Fin 2) : (roundC alg A adv c h i).1.1 = (c i).1.1 := by
  by_cases hi : i ∈ A
  · exact roundC_halt_pos hi (hall i hi)
  · rw [roundC_inactive hi]

/-- One robot alone, not terminating, not going to the other: apart. -/
theorem apart_single (c : CfU alg) (hne : (c 0).1.1 ≠ (c 1).1.1) (i : Fin 2)
    (hn : ¬ hl alg (advM alg c) c i) (hD : DDt alg (dist2 alg c) (c (oth i)).1.2 ≠ rE (dist2 alg c)) :
    (roundC alg {i} (advM alg c) c (hl alg (advM alg c) c) 0).1.1 ≠
      (roundC alg {i} (advM alg c) c (hl alg (advM alg c) c) 1).1.1 := by
  have e : ∀ j, roundC alg {i} (advM alg c) c (hl alg (advM alg c) c) j =
      stepU alg {i} (advM alg c) c j := by
    intro j
    by_cases hj : j = i
    · subst hj; exact roundC_active hn
    · rw [roundC_inactive (by simpa using hj)]
      exact (stepM_inactive alg c {i} j (by simpa using hj)).symm
  rw [e 0, e 1]
  exact stepM_single_apart alg (cvFcomM alg) (view_fcomM alg) c hne i (by rw [dst_eq]; exact hD)

/-- Both robots, neither terminating, not meeting: apart. -/
theorem apart_both (c : CfU alg) (hne : (c 0).1.1 ≠ (c 1).1.1)
    (hn : ∀ i, ¬ hl alg (advM alg c) c i)
    (hs : DDt alg (dist2 alg c) (c 1).1.2 + DDt alg (dist2 alg c) (c 0).1.2 ≠ rE (dist2 alg c)) :
    (roundC alg Set.univ (advM alg c) c (hl alg (advM alg c) c) 0).1.1 ≠
      (roundC alg Set.univ (advM alg c) c (hl alg (advM alg c) c) 1).1.1 := by
  rw [roundC_active (hn 0), roundC_active (hn 1)]
  exact stepM_both_apart alg (cvFcomM alg) (view_fcomM alg) c hne hs

theorem oth_oth' (i : Fin 2) : oth (oth i) = i := by fin_cases i <;> rfl

/-- An active robot whose view is not "go to the other" does not land on the other's point. -/
theorem target_ne_other (c : CfU alg) (hne : (c 0).1.1 ≠ (c 1).1.1) (A : Set (Fin 2)) (i : Fin 2)
    (hi : i ∈ A) (hD : DDt alg (dist2 alg c) (c (oth i)).1.2 ≠ rE (dist2 alg c)) :
    (stepU alg A (advM alg c) c i).1.1 ≠ (c (oth i)).1.1 := by
  rw [stepM_pos alg (cvFcomM alg) (view_fcomM alg) c hne _ i hi]
  intro h
  have h' := (mf_toGlobal_eq_other _ _ _ _).1 h
  rw [rr_oth, dst_eq] at h'
  exact hD h'

/-- Both robots, `u` terminating, `v` not going to `u`: apart. -/
theorem apart_halt_move (c : CfU alg) (hne : (c 0).1.1 ≠ (c 1).1.1) (u : Fin 2)
    (hu : hl alg (advM alg c) c u) (hv : ¬ hl alg (advM alg c) c (oth u))
    (hD : DDt alg (dist2 alg c) (c u).1.2 ≠ rE (dist2 alg c)) :
    (roundC alg Set.univ (advM alg c) c (hl alg (advM alg c) c) 0).1.1 ≠
      (roundC alg Set.univ (advM alg c) c (hl alg (advM alg c) c) 1).1.1 := by
  have hpu := roundC_halt_pos (A := Set.univ) (adv := advM alg c) (c := c)
    (h := hl alg (advM alg c) c) (Set.mem_univ u) hu
  have hpv : (roundC alg Set.univ (advM alg c) c (hl alg (advM alg c) c) (oth u)).1.1 ≠
      (c u).1.1 := by
    rw [roundC_active hv]
    have := target_ne_other c hne Set.univ (oth u) (Set.mem_univ _) (by rw [oth_oth']; exact hD)
    rwa [oth_oth'] at this
  have hu2 : u = 0 ∨ u = 1 := by fin_cases u <;> simp
  rcases hu2 with rfl | rfl
  · intro h; exact hpv (by rw [← hpu]; exact h.symm)
  · intro h; exact hpv (by rw [← hpu]; exact h)

end Views

/-! ## The adaptive policy -/

theorem fin2c (i : Fin 2) : i = 0 ∨ i = 1 := by fin_cases i <;> simp


section Adaptive

variable (alg : PlaneAlgo AX 2)

/-- The view of robot `i` terminates (mirror frames). -/
def Hc (c : CfU alg) (i : Fin 2) : Prop := hl alg (advM alg c) c i

/-- A **commit**: robot `u`'s view terminates, the other's does not. -/
def CommitU (c : CfU alg) (u : Fin 2) : Prop := Hc alg c u ∧ ¬ Hc alg c (oth u)

/-- The robot `v` alone. -/
noncomputable def soloStep (v : Fin 2) (c : CfU alg) : CfU alg :=
  roundC alg {v} (advM alg c) c (hl alg (advM alg c) c)

/-- The chain of solo moves of the other robot is a chain of commits for ever. -/
def ChainInf (u : Fin 2) (c : CfU alg) : Prop := ∀ k, CommitU alg ((soloStep alg (oth u))^[k] c) u

/-- The sum of the two destinations (both robots meet iff it is `(r, 0)`). -/
noncomputable def sumD (c : CfU alg) : P :=
  DDt alg (dist2 alg c) (c 1).1.2 + DDt alg (dist2 alg c) (c 0).1.2

/-- **The adaptive policy.** -/
noncomputable def polA : Policy alg := fun p =>
  if p.1.phase 0 = .idle ∧ p.1.phase 1 = .idle then
    if Hc alg p.1.conf 0 ∧ Hc alg p.1.conf 1 then (Set.univ, p.2)
    else if CommitU alg p.1.conf 0 then
      ((if ChainInf alg 0 p.1.conf then Set.univ else {oth 0}), p.2)
    else if CommitU alg p.1.conf 1 then
      ((if ChainInf alg 1 p.1.conf then Set.univ else {oth 1}), p.2)
    else if sumD alg p.1.conf ≠ rE (dist2 alg p.1.conf) then (Set.univ, p.2)
    else ({p.2}, oth p.2)
  else ({i | p.1.phase i = .idle}, p.2)

/-- **The certificate policy**: every robot that runs. -/
def polC : Policy alg := fun p => ({i | p.1.phase i = .idle}, p.2)

variable {alg}

theorem polA_sub (p : StT alg × Fin 2) (i : Fin 2) (hi : i ∈ (polA alg p).1) :
    p.1.phase i = .idle := by
  by_cases h1 : p.1.phase 0 = .idle ∧ p.1.phase 1 = .idle
  · rcases fin2c i with rfl | rfl
    · exact h1.1
    · exact h1.2
  · unfold polA at hi; rw [if_neg h1] at hi; exact hi

theorem polC_sub (p : StT alg × Fin 2) (i : Fin 2) (hi : i ∈ (polC alg p).1) :
    p.1.phase i = .idle := hi

/-- The configurations agree on positions and colours. -/
def Eqv (c c' : CfU alg) : Prop := ∀ i, (c i).1 = (c' i).1

theorem eqv_advM {c c' : CfU alg} (h : Eqv c c') : advM alg c = advM alg c' := by
  unfold advM; congr 1; funext i; rw [h i, h (oth i)]

theorem eqv_seen {c c' : CfU alg} (h : Eqv c c') : (fun j => (c j).1) = (fun j => (c' j).1) :=
  funext h

theorem eqv_Hc {c c' : CfU alg} (h : Eqv c c') (i : Fin 2) : Hc alg c i ↔ Hc alg c' i := by
  unfold Hc hl; rw [eqv_advM h, eqv_seen h]

theorem eqv_stepU {c c' : CfU alg} (h : Eqv c c') (A : Set (Fin 2)) (i : Fin 2) (hi : i ∈ A) :
    stepU alg A (advM alg c) c i = stepU alg A (advM alg c') c' i := by
  simp only [stepU, stepW, if_pos hi, outAt, lightAt]
  rw [eqv_advM h, eqv_seen h, show (c i).1.2 = (c' i).1.2 by rw [h i]]
  rfl

theorem eqv_pos {c c' : CfU alg} (h : Eqv c c') (i : Fin 2) : (c i).1.1 = (c' i).1.1 := by
  rw [h i]

theorem eqv_soloStep {c c' : CfU alg} (h : Eqv c c') (v : Fin 2) :
    Eqv (soloStep alg v c) (soloStep alg v c') := by
  intro i
  unfold soloStep
  by_cases hi : i = v
  · subst hi
    have hH := eqv_Hc h i
    simp only [roundC]
    by_cases hh : hl alg (advM alg c) c i
    · have hh' : hl alg (advM alg c') c' i := (hH).1 hh
      rw [if_pos ⟨rfl, hh⟩, if_pos ⟨rfl, hh'⟩, eqv_stepU h {i} i rfl]
      exact Prod.ext (eqv_pos h i) rfl
    · have hh' : ¬ hl alg (advM alg c') c' i := fun h' => hh ((hH).2 h')
      rw [if_neg (fun h' => hh h'.2), if_neg (fun h' => hh' h'.2), eqv_stepU h {i} i rfl]
  · rw [roundC_inactive (by simpa using hi), roundC_inactive (by simpa using hi)]
    exact h i

theorem eqv_refl (c : CfU alg) : Eqv c c := fun _ => rfl

theorem eqv_dist {c c' : CfU alg} (h : Eqv c c') : dist2 alg c = dist2 alg c' := by
  unfold dist2; rw [eqv_pos h 0, eqv_pos h 1]

theorem chain_succ (u : Fin 2) (c : CfU alg) (k : ℕ) :
    (soloStep alg (oth u))^[k + 1] c = soloStep alg (oth u) ((soloStep alg (oth u))^[k] c) :=
  Function.iterate_succ_apply' _ _ _

/-- The modes of the adaptive run. -/
def R1 (s : StT alg) : Prop :=
  s.phase 0 = .idle ∧ s.phase 1 = .idle ∧ (s.conf 0).1.1 ≠ (s.conf 1).1.1

def R3 (s : StT alg) : Prop :=
  s.phase 0 ≠ .idle ∧ s.phase 1 ≠ .idle ∧ (s.conf 0).1.1 ≠ (s.conf 1).1.1

def SE (u : Fin 2) (s : StT alg) : Prop :=
  s.phase u ≠ .idle ∧ s.phase (oth u) = .idle ∧ (s.conf 0).1.1 ≠ (s.conf 1).1.1 ∧
    ∃ (c : CfU alg) (k : ℕ), 1 ≤ k ∧ ChainInf alg u c ∧ Eqv s.conf ((soloStep alg (oth u))^[k] c)

def SH (u : Fin 2) (s : StT alg) : Prop :=
  s.phase u ≠ .idle ∧ s.phase (oth u) = .idle ∧ (s.conf 0).1.1 ≠ (s.conf 1).1.1 ∧
    Hc alg s.conf (oth u)

def Inv (s : StT alg) : Prop := R1 s ∨ R3 s ∨ (∃ u, SE u s) ∨ (∃ u, SH u s)

end Adaptive


/-! ## One round of the adaptive run keeps the modes -/

section AdaptStep

variable {alg : PlaneAlgo AX 2}

theorem stepU_indep {A B : Set (Fin 2)} {adv : PlaneAdv 2} {c : CfU alg} {i : Fin 2}
    (hA : i ∈ A) (hB : i ∈ B) : stepU alg A adv c i = stepU alg B adv c i := by
  simp only [stepU, stepW, if_pos hA, if_pos hB]

theorem roundPh_inactive {A : Set (Fin 2)} {adv : PlaneAdv 2} {s : StT alg} {h : Fin 2 → Prop}
    {i : Fin 2} (hi : i ∉ A) : roundPh alg A adv s h i = s.phase i := by
  simp [roundPh, hi]

theorem roundPh_go {A : Set (Fin 2)} {adv : PlaneAdv 2} {s : StT alg} {h : Fin 2 → Prop}
    {i : Fin 2} (hi : i ∈ A) (hh : ¬ h i) : roundPh alg A adv s h i = .idle := by
  simp [roundPh, hi, hh]

theorem roundPh_stop {A : Set (Fin 2)} {adv : PlaneAdv 2} {s : StT alg} {h : Fin 2 → Prop}
    {i : Fin 2} (hi : i ∈ A) (hh : h i) : roundPh alg A adv s h i ≠ .idle := by
  simp [roundPh, hi, hh]

theorem hc_iff (c : CfU alg) (hne : (c 0).1.1 ≠ (c 1).1.1) (i : Fin 2) :
    Hc alg c i ↔ HV alg (dist2 alg c) (c (oth i)).1.2 := hl_iff c hne i

/-- At a commit (no certificate), the mover's view is a genuine move. -/
theorem commit_genuine (hcard : TwoColours alg) (hnc : ∀ r, 0 < r → ¬ CertH alg r) (c : CfU alg)
    (hne : (c 0).1.1 ≠ (c 1).1.1) {u : Fin 2} (hc : CommitU alg c u) :
    DDt alg (dist2 alg c) (c u).1.2 ≠ rE (dist2 alg c) := by
  have hy := (hc_iff c hne u).1 hc.1
  have hx : ¬ HV alg (dist2 alg c) (c u).1.2 := by
    intro h; apply hc.2; rw [hc_iff c hne, oth_oth']; exact h
  exact (mover_genuine hcard (hnc _ (rr_pos hne)) hy hx).1

theorem soloStep_eq_roundC (v : Fin 2) (c : CfU alg) :
    soloStep alg v c = roundC alg {v} (advM alg c) c (hl alg (advM alg c) c) := rfl

/-- The alive set of a state where `u` has stopped and the other runs. -/
theorem alive_set_eq {s : StT alg} {u : Fin 2} (hu : s.phase u ≠ .idle)
    (hv : s.phase (oth u) = .idle) : {i | s.phase i = .idle} = {oth u} := by
  ext i
  simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
  constructor
  · intro hi
    rcases fin2c u with rfl | rfl <;> rcases fin2c i with rfl | rfl <;> simp_all [oth]
  · rintro rfl; exact hv

/-- **The commit with an infinite chain**: activating both robots enters SE or SH. -/
theorem commit_inf_step (hcard : TwoColours alg) (hnc : ∀ r, 0 < r → ¬ CertH alg r) (s : StT alg)
    (hs : R1 s) {u : Fin 2} (hc : CommitU alg s.conf u) (hch : ChainInf alg u s.conf) :
    SE u ⟨roundC alg Set.univ (advM alg s.conf) s.conf (hl alg (advM alg s.conf) s.conf),
      roundPh alg Set.univ (advM alg s.conf) s (hl alg (advM alg s.conf) s.conf)⟩ ∨
    SH u ⟨roundC alg Set.univ (advM alg s.conf) s.conf (hl alg (advM alg s.conf) s.conf),
      roundPh alg Set.univ (advM alg s.conf) s (hl alg (advM alg s.conf) s.conf)⟩ := by
  obtain ⟨-, -, hne⟩ := hs
  generalize hcdef : s.conf = c at hc hch hne ⊢
  obtain ⟨c', hc'def⟩ : ∃ c', c' = roundC alg Set.univ (advM alg c) c (hl alg (advM alg c) c) :=
    ⟨_, rfl⟩
  obtain ⟨c1, hc1def⟩ : ∃ c1, c1 = soloStep alg (oth u) c := ⟨_, rfl⟩
  rw [← hc'def]
  have hD := commit_genuine hcard hnc c hne hc
  have hne' : (c' 0).1.1 ≠ (c' 1).1.1 := by rw [hc'def]; exact apart_halt_move c hne u hc.1 hc.2 hD
  have hvu : oth u ≠ u := oth_ne u
  have hcu' : c' u = (((c u).1.1, (stepU alg Set.univ (advM alg c) c u).1.2),
      (stepU alg Set.univ (advM alg c) c u).2) := by
    rw [hc'def]; simp only [roundC]; rw [if_pos ⟨Set.mem_univ _, hc.1⟩]
  have hcv' : c' (oth u) = stepU alg {oth u} (advM alg c) c (oth u) := by
    rw [hc'def, roundC_active (h := hl alg (advM alg c) c) hc.2,
      stepU_indep (Set.mem_univ _) (Set.mem_singleton _)]
  have hc1u : c1 u = c u := by
    rw [hc1def, soloStep_eq_roundC, roundC_inactive (by simpa using hvu.symm)]
  have hc1v : c1 (oth u) = stepU alg {oth u} (advM alg c) c (oth u) := by
    rw [hc1def, soloStep_eq_roundC, roundC_active (h := hl alg (advM alg c) c) hc.2]
  have hpos : ∀ i, (c' i).1.1 = (c1 i).1.1 := by
    intro i
    by_cases hi : i = u
    · subst hi; rw [hcu', hc1u]
    · obtain rfl : i = oth u := by
        rcases fin2c u with rfl | rfl <;> rcases fin2c i with rfl | rfl <;> simp_all [oth]
      rw [hcv', hc1v]
  have hcolv : (c' (oth u)).1.2 = (c1 (oth u)).1.2 := by rw [hcv', hc1v]
  have hcolu1 : (c1 u).1.2 = (c u).1.2 := by rw [hc1u]
  have hne1 : (c1 0).1.1 ≠ (c1 1).1.1 := by rw [← hpos 0, ← hpos 1]; exact hne'
  set h := hl alg (advM alg c) c with hhdef
  have hphu : roundPh alg Set.univ (advM alg c) s h u ≠ .idle := roundPh_stop (Set.mem_univ _) hc.1
  have hphv : roundPh alg Set.univ (advM alg c) s h (oth u) = .idle :=
    roundPh_go (Set.mem_univ _) hc.2
  by_cases hcol : (c' u).1.2 = (c u).1.2
  · left
    refine ⟨hphu, hphv, hne', c, 1, le_rfl, hch, ?_⟩
    intro i
    show (c' i).1 = ((soloStep alg (oth u))^[1] c i).1
    rw [Function.iterate_one, ← hc1def]
    by_cases hi : i = u
    · subst hi; exact Prod.ext (hpos i) (hcol.trans hcolu1.symm)
    · obtain rfl : i = oth u := by rcases fin2c u with rfl | rfl <;> rcases fin2c i with rfl | rfl <;> simp_all [oth]
      exact Prod.ext (hpos _) hcolv
  · right
    refine ⟨hphu, hphv, hne', ?_⟩
    have h1 := hch 1
    simp only [Function.iterate_one] at h1
    rw [← hc1def] at h1
    have hy1 := (hc_iff c1 hne1 u).1 h1.1
    have hx1 : ¬ HV alg (dist2 alg c1) (c1 u).1.2 := by
      intro hh; apply h1.2; rw [hc_iff c1 hne1, oth_oth']; exact hh
    have hxy : (c1 u).1.2 ≠ (c1 (oth u)).1.2 := by intro he; rw [he] at hx1; exact hx1 hy1
    have hh0 : (c' u).1.2 = (c1 (oth u)).1.2 := by
      rcases hcard (c1 u).1.2 (c1 (oth u)).1.2 (c' u).1.2 hxy with h' | h'
      · exact absurd (h'.trans hcolu1) hcol
      · exact h'
    show Hc alg c' (oth u)
    rw [hc_iff c' hne', oth_oth', hh0]
    have hd : dist2 alg c' = dist2 alg c1 := by unfold dist2; rw [hpos 0, hpos 1]
    rw [hd]; exact hy1

end AdaptStep


section AdaptStep2

variable {alg : PlaneAlgo AX 2}

/-- The state after a round. -/
noncomputable def nextS (alg : PlaneAlgo AX 2) (A : Set (Fin 2)) (s : StT alg) : StT alg :=
  ⟨roundC alg A (advM alg s.conf) s.conf (hl alg (advM alg s.conf) s.conf),
   roundPh alg A (advM alg s.conf) s (hl alg (advM alg s.conf) s.conf)⟩

/-- Nobody active: nothing changes. -/
theorem nextS_none (s : StT alg) (A : Set (Fin 2)) (hA : ∀ i, i ∉ A) : nextS alg A s = s := by
  obtain ⟨c, ph⟩ := s
  refine EState.ext' (funext fun i => roundC_inactive (hA i)) (funext fun i => roundPh_inactive (hA i))

/-- **The normal and finite-commit rounds keep R1.** -/
theorem r1_single (hcard : TwoColours alg) (hnc : ∀ r, 0 < r → ¬ CertH alg r) (s : StT alg)
    (hs : R1 s) (i : Fin 2) (hn : ¬ Hc alg s.conf i)
    (hD : DDt alg (dist2 alg s.conf) (s.conf (oth i)).1.2 ≠ rE (dist2 alg s.conf)) :
    R1 (nextS alg {i} s) := by
  obtain ⟨h0, h1, hne⟩ := hs
  refine ⟨?_, ?_, apart_single s.conf hne i hn hD⟩
  · by_cases hi : (0 : Fin 2) = i
    · subst hi; exact roundPh_go rfl hn
    · show roundPh alg {i} _ s _ 0 = .idle; rw [roundPh_inactive (by simpa using hi)]; exact h0
  · by_cases hi : (1 : Fin 2) = i
    · subst hi; exact roundPh_go rfl hn
    · show roundPh alg {i} _ s _ 1 = .idle; rw [roundPh_inactive (by simpa using hi)]; exact h1

theorem r1_both (s : StT alg) (hs : R1 s) (hn : ∀ i, ¬ Hc alg s.conf i)
    (hsum : sumD alg s.conf ≠ rE (dist2 alg s.conf)) : R1 (nextS alg Set.univ s) :=
  ⟨roundPh_go (Set.mem_univ _) (hn 0), roundPh_go (Set.mem_univ _) (hn 1),
    apart_both s.conf hs.2.2 hn hsum⟩

theorem r1_bothH (s : StT alg) (hs : R1 s) (hh : ∀ i, Hc alg s.conf i) :
    R3 (nextS alg Set.univ s) := by
  refine ⟨roundPh_stop (Set.mem_univ _) (hh 0), roundPh_stop (Set.mem_univ _) (hh 1), ?_⟩
  show (roundC alg _ _ _ _ 0).1.1 ≠ (roundC alg _ _ _ _ 1).1.1
  rw [roundC_pos_still (h := hl alg (advM alg s.conf) s.conf) (fun i _ => hh i),
    roundC_pos_still (h := hl alg (advM alg s.conf) s.conf) (fun i _ => hh i)]
  exact hs.2.2

/-- **The adaptive policy keeps the modes.** -/
theorem inv_step (hcard : TwoColours alg) (hnc : ∀ r, 0 < r → ¬ CertH alg r)
    (p : StT alg × Fin 2) (hI : Inv p.1) : Inv (nextS alg (polA alg p).1 p.1) := by
  obtain ⟨s, tn⟩ := p
  simp only at hI ⊢
  rcases hI with hs | ⟨h0, h1, hne⟩ | ⟨u, hu, hv, hne, c, k, hk, hch, heq⟩ | ⟨u, hu, hv, hne, hh⟩
  · -- R1
    have hboth : s.phase 0 = .idle ∧ s.phase 1 = .idle := ⟨hs.1, hs.2.1⟩
    have hne := hs.2.2
    unfold polA
    rw [if_pos hboth]
    simp only
    split_ifs with hHH hC0 hI0 hC1 hI1 hsum
    · exact Or.inr (Or.inl (r1_bothH s hs (fun i => by rcases fin2c i with rfl | rfl; exact hHH.1; exact hHH.2)))
    · rcases commit_inf_step hcard hnc s hs hC0 hI0 with h | h
      · exact Or.inr (Or.inr (Or.inl ⟨0, h⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨0, h⟩))
    · exact Or.inl (r1_single hcard hnc s hs (oth 0) hC0.2
        (by rw [oth_oth']; exact commit_genuine hcard hnc s.conf hne hC0))
    · rcases commit_inf_step hcard hnc s hs hC1 hI1 with h | h
      · exact Or.inr (Or.inr (Or.inl ⟨1, h⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨1, h⟩))
    · exact Or.inl (r1_single hcard hnc s hs (oth 1) hC1.2
        (by rw [oth_oth']; exact commit_genuine hcard hnc s.conf hne hC1))
    · have hn : ∀ i, ¬ Hc alg s.conf i := by
        intro i hi
        rcases fin2c i with rfl | rfl
        · by_cases h1 : Hc alg s.conf 1
          · exact hHH ⟨hi, h1⟩
          · exact hC0 ⟨hi, h1⟩
        · by_cases h0 : Hc alg s.conf 0
          · exact hHH ⟨h0, hi⟩
          · exact hC1 ⟨hi, h0⟩
      exact Or.inl (r1_both s hs hn hsum)
    · have hn : ∀ i, ¬ Hc alg s.conf i := by
        intro i hi
        rcases fin2c i with rfl | rfl
        · by_cases h1 : Hc alg s.conf 1
          · exact hHH ⟨hi, h1⟩
          · exact hC0 ⟨hi, h1⟩
        · by_cases h0 : Hc alg s.conf 0
          · exact hHH ⟨h0, hi⟩
          · exact hC1 ⟨hi, h0⟩
      push Not at hsum
      have hsafe := singles_safe alg (cvFcomM alg) (Or.inl fun _ _ _ _ => rfl) hcard s.conf hne
        (fun hc => hnc _ (rr_pos hne) (certAt_certH hc)) hsum tn
      exact Or.inl (r1_single hcard hnc s hs tn (hn tn) (by rw [← dst_eq]; exact hsafe))
  · -- R3: nobody runs
    have hA : ∀ i, i ∉ (polA alg (s, tn)).1 := by
      intro i hi
      have := polA_sub (s, tn) i hi
      rcases fin2c i with rfl | rfl
      · exact h0 this
      · exact h1 this
    rw [nextS_none s _ hA]
    exact Or.inr (Or.inl ⟨h0, h1, hne⟩)
  · -- SE: the survivor follows the chain
    have hnb : ¬ (s.phase 0 = .idle ∧ s.phase 1 = .idle) := by
      rintro ⟨a, b⟩; rcases fin2c u with rfl | rfl
      · exact hu a
      · exact hu b
    have hpol : (polA alg (s, tn)).1 = {oth u} := by
      unfold polA; rw [if_neg hnb]; exact alive_set_eq hu hv
    rw [hpol]
    have hk' := hch k
    have hcu : CommitU alg s.conf u :=
      ⟨(eqv_Hc heq u).2 hk'.1, fun h => hk'.2 ((eqv_Hc heq (oth u)).1 h)⟩
    have hD := commit_genuine hcard hnc s.conf hne hcu
    refine Or.inr (Or.inr (Or.inl ⟨u, ?_, ?_, ?_, c, k + 1, by omega, hch, ?_⟩))
    · show roundPh alg {oth u} _ s _ u ≠ .idle
      rw [roundPh_inactive (by simpa using (oth_ne u).symm)]; exact hu
    · exact roundPh_go rfl hcu.2
    · exact apart_single s.conf hne (oth u) hcu.2 (by rw [oth_oth']; exact hD)
    · show Eqv (soloStep alg (oth u) s.conf) _
      rw [chain_succ]
      exact eqv_soloStep heq (oth u)
  · -- SH: the survivor terminates
    have hnb : ¬ (s.phase 0 = .idle ∧ s.phase 1 = .idle) := by
      rintro ⟨a, b⟩; rcases fin2c u with rfl | rfl
      · exact hu a
      · exact hu b
    have hpol : (polA alg (s, tn)).1 = {oth u} := by
      unfold polA; rw [if_neg hnb]; exact alive_set_eq hu hv
    rw [hpol]
    have hall : ∀ i ∈ ({oth u} : Set (Fin 2)), hl alg (advM alg s.conf) s.conf i := by
      intro i hi; rw [Set.mem_singleton_iff.1 hi]; exact hh
    refine Or.inr (Or.inl ⟨?_, ?_, ?_⟩)
    · rcases fin2c u with rfl | rfl
      · show roundPh alg {oth 0} _ s _ 0 ≠ .idle
        rw [roundPh_inactive (by simpa using (oth_ne 0).symm)]; exact hu
      · exact roundPh_stop rfl hh
    · rcases fin2c u with rfl | rfl
      · exact roundPh_stop rfl hh
      · show roundPh alg {oth 1} _ s _ 1 ≠ .idle
        rw [roundPh_inactive (by simpa using (oth_ne 1).symm)]; exact hu
    · show (roundC alg _ _ _ _ 0).1.1 ≠ (roundC alg _ _ _ _ 1).1.1
      rw [roundC_pos_still hall, roundC_pos_still hall]; exact hne

end AdaptStep2


/-! ## The rounds of a policy -/

section RoundsSec

variable {alg : PlaneAlgo AX 2}

/-- The policy activates waiting robots only. -/
def PolOk (pol : Policy alg) : Prop := ∀ p i, i ∈ (pol p).1 → p.1.phase i = .idle

theorem polA_ok : PolOk (polA alg) := polA_sub
theorem polC_ok : PolOk (polC alg) := polC_sub

theorem rounds_succ {pol : Policy alg} (hp : PolOk pol) (c₀ : CfU alg) (t₀ : Fin 2) (t : ℕ) :
    rounds pol c₀ t₀ (t + 1) =
      (nextS alg (pol (rounds pol c₀ t₀ t)).1 (rounds pol c₀ t₀ t).1, (pol (rounds pol c₀ t₀ t)).2) := by
  show (runSlots alg (advM alg (rounds pol c₀ t₀ t).1.conf) _ _ _, _) = _
  rw [runSlots_eq (alg := alg) (advM alg (rounds pol c₀ t₀ t).1.conf) _ _ _ (hp _)]
  rfl

/-- A robot that does not wait at the beginning of a round terminated in an earlier round. -/
theorem halted_before {pol : Policy alg} (hp : PolOk pol) (c₀ : CfU alg) (t₀ : Fin 2) :
    ∀ t i, (rounds pol c₀ t₀ t).1.phase i ≠ .idle →
      ∃ t' < t, i ∈ (pol (rounds pol c₀ t₀ t')).1 ∧
        hl alg (advM alg (rounds pol c₀ t₀ t').1.conf) (rounds pol c₀ t₀ t').1.conf i := by
  intro t
  induction t with
  | zero => intro i h; exact absurd rfl h
  | succ t ih =>
    intro i h
    rw [rounds_succ hp] at h
    by_cases hA : i ∈ (pol (rounds pol c₀ t₀ t)).1
    · by_cases hh : hl alg (advM alg (rounds pol c₀ t₀ t).1.conf) (rounds pol c₀ t₀ t).1.conf i
      · exact ⟨t, by omega, hA, hh⟩
      · exact absurd (roundPh_go hA hh) h
    · obtain ⟨t', ht', h'⟩ := ih i (by rw [← roundPh_inactive hA]; exact h)
      exact ⟨t', by omega, h'⟩

/-- A robot that does not wait stays so. -/
theorem stopped_forever {pol : Policy alg} (hp : PolOk pol) (c₀ : CfU alg) (t₀ : Fin 2) (i : Fin 2)
    {t : ℕ} (h : (rounds pol c₀ t₀ t).1.phase i ≠ .idle) :
    ∀ t' ≥ t, (rounds pol c₀ t₀ t').1.phase i ≠ .idle ∧ i ∉ (pol (rounds pol c₀ t₀ t')).1 := by
  intro t' ht'
  induction t', ht' using Nat.le_induction with
  | base => exact ⟨h, fun hi => h (hp _ i hi)⟩
  | succ t' _ ih =>
    have hph : (rounds pol c₀ t₀ (t' + 1)).1.phase i ≠ .idle := by
      rw [rounds_succ hp]; show roundPh alg _ _ _ _ i ≠ _; rw [roundPh_inactive ih.2]; exact ih.1
    exact ⟨hph, fun hi => hph (hp _ i hi)⟩

/-- After a terminating *Compute* the robot waits no more. -/
theorem stop_after {pol : Policy alg} (hp : PolOk pol) (c₀ : CfU alg) (t₀ : Fin 2) (i : Fin 2) (t : ℕ)
    (hA : i ∈ (pol (rounds pol c₀ t₀ t)).1)
    (hh : hl alg (advM alg (rounds pol c₀ t₀ t).1.conf) (rounds pol c₀ t₀ t).1.conf i) :
    (rounds pol c₀ t₀ (t + 1)).1.phase i ≠ .idle := by
  rw [rounds_succ hp]; exact roundPh_stop hA hh

end RoundsSec

/-! ## The adaptive run: modes for ever, fairness -/

section AdaptRun

variable {alg : PlaneAlgo AX 2} (hcard : TwoColours alg) (hnc : ∀ r, 0 < r → ¬ CertH alg r)
  (c₀ : CfU alg) (t₀ : Fin 2)
include hcard hnc

theorem inv_all (h0 : Inv (rounds (polA alg) c₀ t₀ 0).1) : ∀ t, Inv (rounds (polA alg) c₀ t₀ t).1 := by
  intro t
  induction t with
  | zero => exact h0
  | succ t ih => rw [rounds_succ polA_ok]; exact inv_step hcard hnc _ ih

theorem inv_apart {s : StT alg} (h : Inv s) : (s.conf 0).1.1 ≠ (s.conf 1).1.1 := by
  rcases h with h | h | ⟨u, h⟩ | ⟨u, h⟩
  · exact h.2.2
  · exact h.2.2
  · exact h.2.2.1
  · exact h.2.2.1

/-- The policy in a state where both robots wait. -/
theorem polA_R1_cases (s : StT alg) (tn : Fin 2) (hs : R1 s) :
    (polA alg (s, tn)).1 = Set.univ ∨
    (∃ u, CommitU alg s.conf u ∧ ¬ ChainInf alg u s.conf ∧ polA alg (s, tn) = ({oth u}, tn)) ∨
    polA alg (s, tn) = ({tn}, oth tn) := by
  unfold polA
  rw [if_pos ⟨hs.1, hs.2.1⟩]
  simp only
  split_ifs with hHH hC0 hI0 hC1 hI1 hsum
  · exact Or.inl rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl ⟨0, hC0, hI0, rfl⟩)
  · exact Or.inl rfl
  · exact Or.inr (Or.inl ⟨1, hC1, hI1, rfl⟩)
  · exact Or.inl rfl
  · exact Or.inr (Or.inr rfl)

/-- **Fairness of the adaptive run**: every robot is active again, or has stopped. -/
theorem fair_rounds (h0 : Inv (rounds (polA alg) c₀ t₀ 0).1) (i : Fin 2) (T : ℕ) :
    ∃ t ≥ T, i ∈ (polA alg (rounds (polA alg) c₀ t₀ t)).1 ∨
      (rounds (polA alg) c₀ t₀ t).1.phase i ≠ .idle := by
  set S := rounds (polA alg) c₀ t₀ with hS
  by_contra hno
  push Not at hno
  have hR1 : ∀ t ≥ T, R1 (S t).1 := by
    intro t ht
    obtain ⟨hA, hid⟩ := hno t ht
    rcases inv_all hcard hnc c₀ t₀ h0 t with h | ⟨h0', h1', -⟩ | ⟨u, hu, hv, -⟩ | ⟨u, hu, hv, -⟩
    · exact h
    · exfalso; rcases fin2c i with rfl | rfl
      · exact h0' hid
      · exact h1' hid
    · exfalso
      by_cases hiu : i = u
      · subst hiu; exact hu hid
      · apply hA
        have hb : ¬ ((S t).1.phase 0 = .idle ∧ (S t).1.phase 1 = .idle) := by
          rintro ⟨a, b⟩; rcases fin2c u with rfl | rfl
          · exact hu a
          · exact hu b
        show i ∈ (polA alg (S t)).1
        unfold polA; rw [if_neg hb]; exact hid
    · exfalso
      by_cases hiu : i = u
      · subst hiu; exact hu hid
      · apply hA
        have hb : ¬ ((S t).1.phase 0 = .idle ∧ (S t).1.phase 1 = .idle) := by
          rintro ⟨a, b⟩; rcases fin2c u with rfl | rfl
          · exact hu a
          · exact hu b
        show i ∈ (polA alg (S t)).1
        unfold polA; rw [if_neg hb]; exact hid
  -- every round from `T` on is a commit round of `i` or a single round of the other robot
  have hcase : ∀ t ≥ T, (∃ u, CommitU alg (S t).1.conf u ∧ ¬ ChainInf alg u (S t).1.conf ∧
      polA alg (S t) = ({oth u}, (S t).2) ∧ u = i) ∨
      (polA alg (S t) = ({(S t).2}, oth (S t).2) ∧ (S t).2 ≠ i) := by
    intro t ht
    obtain ⟨hA, -⟩ := hno t ht
    rcases polA_R1_cases hcard hnc (S t).1 (S t).2 (hR1 t ht) with h | ⟨u, hc, hci, h⟩ | h
    · exact absurd (by rw [h]; trivial) hA
    · refine Or.inl ⟨u, hc, hci, h, ?_⟩
      by_contra hne
      apply hA
      rw [h]
      show i = oth u
      rcases fin2c u with rfl | rfl <;> rcases fin2c i with rfl | rfl <;> simp_all [oth]
    · refine Or.inr ⟨h, fun he => hA ?_⟩
      rw [h, he]; rfl
  have hturn : ∀ t, S (t + 1) = (nextS alg (polA alg (S t)).1 (S t).1, (polA alg (S t)).2) :=
    fun t => rounds_succ polA_ok c₀ t₀ t
  -- from some time on, only commit rounds of `i`
  obtain ⟨T1, hT1, hcom⟩ : ∃ T1 ≥ T, ∀ t ≥ T1, ∃ u, CommitU alg (S t).1.conf u ∧
      ¬ ChainInf alg u (S t).1.conf ∧ polA alg (S t) = ({oth u}, (S t).2) ∧ u = i := by
    by_cases hex : ∃ t1 ≥ T, polA alg (S t1) = ({(S t1).2}, oth (S t1).2) ∧ (S t1).2 ≠ i
    · obtain ⟨t1, ht1, hpol, hne⟩ := hex
      have hti : ∀ t ≥ t1 + 1, (S t).2 = i ∧ ∃ u, CommitU alg (S t).1.conf u ∧
          ¬ ChainInf alg u (S t).1.conf ∧ polA alg (S t) = ({oth u}, (S t).2) ∧ u = i := by
        intro t ht
        induction t, ht using Nat.le_induction with
        | base =>
          have htn : (S (t1 + 1)).2 = i := by
            rw [hturn, hpol]; simp only
            rcases fin2c i with rfl | rfl <;> rcases fin2c (S t1).2 with h | h <;>
              simp_all [oth]
          refine ⟨htn, ?_⟩
          rcases hcase (t1 + 1) (by omega) with h | ⟨_, h⟩
          · exact h
          · exact absurd htn h
        | succ t ht ih =>
          obtain ⟨htn, u, hc, hci, hpol', hu⟩ := ih
          have htn' : (S (t + 1)).2 = i := by rw [hturn, hpol']; exact htn
          refine ⟨htn', ?_⟩
          rcases hcase (t + 1) (by omega) with h | ⟨_, h⟩
          · exact h
          · exact absurd htn' h
      exact ⟨t1 + 1, by omega, fun t ht => (hti t ht).2⟩
    · push Not at hex
      refine ⟨T, le_rfl, fun t ht => ?_⟩
      rcases hcase t ht with h | ⟨h, hne⟩
      · exact h
      · exact absurd (hex t ht h) hne
  -- then the chain from `T1` is infinite
  obtain ⟨u, hc, hci, hpol, rfl⟩ := hcom T1 le_rfl
  apply hci
  have hiter : ∀ j, (S (T1 + j)).1.conf = (soloStep alg (oth u))^[j] (S T1).1.conf := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih =>
      obtain ⟨u', hc', hci', hpol', hu'⟩ := hcom (T1 + j) (by omega)
      subst hu'
      rw [show T1 + (j + 1) = T1 + j + 1 by ring, hturn, hpol', chain_succ, ← ih]
      rfl
  intro j
  obtain ⟨u', hc', -, -, hu'⟩ := hcom (T1 + j) (by omega)
  subst hu'
  rw [← hiter j]; exact hc'

end AdaptRun


/-! ## The certificate run -/

section CertRun

variable {alg : PlaneAlgo AX 2}

/-- The invariant of the certificate run: the two points `0` and `(d, 0)`, equal colours, both
waiting or both stopped. -/
def InvCH (d : ℝ) (s : StT alg) : Prop :=
  (((s.conf 0).1.1 = (0 : P) ∧ (s.conf 1).1.1 = rE d) ∨
    ((s.conf 0).1.1 = rE d ∧ (s.conf 1).1.1 = (0 : P))) ∧
  (s.conf 0).1.2 = (s.conf 1).1.2 ∧
  ((s.phase 0 = .idle ∧ s.phase 1 = .idle) ∨ (s.phase 0 ≠ .idle ∧ s.phase 1 ≠ .idle))

theorem invCH_apart {d : ℝ} (hd : 0 < d) {s : StT alg} (h : InvCH d s) :
    (s.conf 0).1.1 ≠ (s.conf 1).1.1 := by
  have hE := rE_ne_zero hd.ne'
  rcases h.1 with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · rw [h0, h1]; exact hE.symm
  · rw [h0, h1]; exact hE

theorem invCH_dist {d : ℝ} (hd : 0 < d) {s : StT alg} (h : InvCH d s) : dist2 alg s.conf = d := by
  unfold dist2
  rcases h.1 with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · rw [h0, h1]; exact rr_zero_rE hd
  · rw [h0, h1]; exact rr_rE_zero hd

theorem invCH_step {d : ℝ} (hd : 0 < d) (hcert : CertH alg d) (p : StT alg × Fin 2)
    (h : InvCH d p.1) : InvCH d (nextS alg (polC alg p).1 p.1) := by
  obtain ⟨s, tn⟩ := p
  simp only at h ⊢
  have hne := invCH_apart hd h
  have hdist := invCH_dist hd h
  rcases h.2.2 with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · have hA : (polC alg (s, tn)).1 = Set.univ := by
      ext i; simp only [polC, Set.mem_setOf_eq, Set.mem_univ, iff_true]
      rcases fin2c i with rfl | rfl
      · exact h0
      · exact h1
    rw [hA]
    have hcol : ∀ i, (s.conf (oth i)).1.2 = (s.conf 0).1.2 := by
      intro i; rcases fin2c i with rfl | rfl
      · exact h.2.1.symm
      · rfl
    have hcoli : ∀ i, (s.conf i).1.2 = (s.conf 0).1.2 := by
      intro i; rcases fin2c i with rfl | rfl
      · rfl
      · exact h.2.1.symm
    have hHi : ∀ i, hl alg (advM alg s.conf) s.conf i ↔ HV alg d (s.conf 0).1.2 := by
      intro i; rw [hl_iff s.conf hne i, hcol i, hdist]
    have hcolS : ∀ i, (stepU alg Set.univ (advM alg s.conf) s.conf i).1.2 =
        ColU alg (cvFcomM alg) d (s.conf 0).1.2 (s.conf 0).1.2 := by
      intro i
      rw [stepM_col alg (cvFcomM alg) (view_fcomM alg) s.conf hne _ i (Set.mem_univ _), hdist,
        hcoli i, hcol i]
    by_cases hH : HV alg d (s.conf 0).1.2
    · -- both terminate together
      have hall : ∀ i ∈ (Set.univ : Set (Fin 2)), hl alg (advM alg s.conf) s.conf i :=
        fun i _ => (hHi i).2 hH
      refine ⟨?_, ?_, Or.inr ⟨roundPh_stop (Set.mem_univ _) (hall 0 trivial),
        roundPh_stop (Set.mem_univ _) (hall 1 trivial)⟩⟩
      · show ((roundC alg _ _ _ _ 0).1.1 = _ ∧ (roundC alg _ _ _ _ 1).1.1 = _) ∨
          ((roundC alg _ _ _ _ 0).1.1 = _ ∧ (roundC alg _ _ _ _ 1).1.1 = _)
        rw [roundC_pos_still hall, roundC_pos_still hall]; exact h.1
      · show (roundC alg _ _ _ _ 0).1.2 = (roundC alg _ _ _ _ 1).1.2
        rw [roundC_halt_col (Set.mem_univ _) (hall 0 trivial),
          roundC_halt_col (Set.mem_univ _) (hall 1 trivial), hcolS 0, hcolS 1]
    · -- both stay or both swap
      have hn : ∀ i, ¬ hl alg (advM alg s.conf) s.conf i := fun i h' => hH ((hHi i).1 h')
      have hpos : ∀ i, (roundC alg Set.univ (advM alg s.conf) s.conf
          (hl alg (advM alg s.conf) s.conf) i).1.1 =
          (mf (s.conf i).1.1 (s.conf (oth i)).1.1 (pos_ne_oth alg s.conf hne i)).toGlobal
            (DDt alg d (s.conf 0).1.2) := by
        intro i
        rw [roundC_active (hn i), stepM_pos alg (cvFcomM alg) (view_fcomM alg) s.conf hne _ i
          (Set.mem_univ _), dst_eq, hdist, hcol i]
      refine ⟨?_, ?_, Or.inl ⟨roundPh_go (Set.mem_univ _) (hn 0), roundPh_go (Set.mem_univ _) (hn 1)⟩⟩
      · rcases hcert (s.conf 0).1.2 with hH' | h0' | h1'
        · exact absurd hH' hH
        · have hs : ∀ i, (roundC alg Set.univ (advM alg s.conf) s.conf
              (hl alg (advM alg s.conf) s.conf) i).1.1 = (s.conf i).1.1 := fun i => by
            rw [hpos i, h0']; exact (mf_toGlobal_eq_self _ _ _ _).2 rfl
          show ((roundC alg _ _ _ _ 0).1.1 = _ ∧ (roundC alg _ _ _ _ 1).1.1 = _) ∨
          ((roundC alg _ _ _ _ 0).1.1 = _ ∧ (roundC alg _ _ _ _ 1).1.1 = _)
          rw [hs 0, hs 1]; exact h.1
        · have hs : ∀ i, (roundC alg Set.univ (advM alg s.conf) s.conf
              (hl alg (advM alg s.conf) s.conf) i).1.1 = (s.conf (oth i)).1.1 := fun i => by
            rw [hpos i, h1']
            refine (mf_toGlobal_eq_other _ _ _ _).2 ?_
            rw [rr_oth, hdist]
          show ((roundC alg _ _ _ _ 0).1.1 = _ ∧ (roundC alg _ _ _ _ 1).1.1 = _) ∨
          ((roundC alg _ _ _ _ 0).1.1 = _ ∧ (roundC alg _ _ _ _ 1).1.1 = _)
          rw [hs 0, hs 1]
          rcases h.1 with ⟨a, b⟩ | ⟨a, b⟩
          · exact Or.inr ⟨b, a⟩
          · exact Or.inl ⟨b, a⟩
      · show (roundC alg _ _ _ _ 0).1.2 = (roundC alg _ _ _ _ 1).1.2
        rw [roundC_active (hn 0), roundC_active (hn 1), hcolS 0, hcolS 1]
  · have hA : ∀ i, i ∉ (polC alg (s, tn)).1 := by
      intro i hi
      rcases fin2c i with rfl | rfl
      · exact h0 hi
      · exact h1 hi
    rw [nextS_none s _ hA]
    exact h

theorem invCH_all {d : ℝ} (hd : 0 < d) (hcert : CertH alg d) (c₀ : CfU alg) (t₀ : Fin 2)
    (h0 : InvCH d (rounds (polC alg) c₀ t₀ 0).1) : ∀ t, InvCH d (rounds (polC alg) c₀ t₀ t).1 := by
  intro t
  induction t with
  | zero => exact h0
  | succ t ih => rw [rounds_succ polC_ok]; exact invCH_step hd hcert _ ih

end CertRun



/-! ## The event run of a policy: terminations, completions, admission -/

section EvRun

variable {alg : PlaneAlgo AX 2}

theorem theRun_step (pol : Policy alg) (c₀ : CfU alg) (t₀ : Fin 2) (t k : ℕ) (hk : k < 6) :
    (theRun pol c₀ t₀).state (6 * t + k + 1) =
      ((theRun pol c₀ t₀).state (6 * t + k)).run (AlgT alg) (PthT alg)
        (advM alg (rounds pol c₀ t₀ t).1.conf)
        (slotT (pol (rounds pol c₀ t₀ t)).1
          (hl alg (advM alg (rounds pol c₀ t₀ t).1.conf) (rounds pol c₀ t₀ t).1.conf) k) := by
  show ((theRun pol c₀ t₀).state (6 * t + k)).run _ _ ((theRun pol c₀ t₀).adv (6 * t + k))
    ((theRun pol c₀ t₀).ev (6 * t + k)) = _
  rw [theRun_ev pol c₀ t₀ t k hk, theRun_adv pol c₀ t₀ t k hk]

/-- After the *Looks* of round `t`. -/
theorem theRun_state2 {pol : Policy alg} (hp : PolOk pol) (c₀ : CfU alg) (t₀ : Fin 2) (t : ℕ) :
    (theRun pol c₀ t₀).state (6 * t + 2) =
      lookSt (advM alg (rounds pol c₀ t₀ t).1.conf) (pol (rounds pol c₀ t₀ t)).1
        (rounds pol c₀ t₀ t).1 := by
  rw [show 6 * t + 2 = 6 * t + 1 + 1 by ring, theRun_step pol c₀ t₀ t 1 (by norm_num),
    show 6 * t + 1 = 6 * t + 0 + 1 by ring, theRun_step pol c₀ t₀ t 0 (by norm_num),
    Nat.add_zero, theRun_state]
  exact slots_look _ _ _ _ (hp _)

/-- After the *Computes* of round `t`. -/
theorem theRun_state4 {pol : Policy alg} (hp : PolOk pol) (c₀ : CfU alg) (t₀ : Fin 2) (t : ℕ) :
    (theRun pol c₀ t₀).state (6 * t + 4) =
      compSt (advM alg (rounds pol c₀ t₀ t).1.conf) (pol (rounds pol c₀ t₀ t)).1
        (rounds pol c₀ t₀ t).1 := by
  rw [show 6 * t + 4 = 6 * t + 3 + 1 by ring, theRun_step pol c₀ t₀ t 3 (by norm_num),
    show 6 * t + 3 = 6 * t + 2 + 1 by ring, theRun_step pol c₀ t₀ t 2 (by norm_num),
    theRun_state2 hp]
  exact slots_compute _ _ _ _

/-- An event of another robot does not change a robot's phase. -/
theorem run_phase_ne (s : StT alg) (adv : PlaneAdv 2) (ev : Ev 2 P) (j : Fin 2)
    (h : ev.robot ≠ some j) : (s.run (AlgT alg) (PthT alg) adv ev).phase j = s.phase j := by
  rcases ev with _ | i | i | ⟨i, q⟩ | i
  · rfl
  · have hji : j ≠ i := fun e => h (by rw [e]; rfl)
    simp only [EState.run]
    split
    · exact Function.update_of_ne hji _ _
    · rfl
  · have hji : j ≠ i := fun e => h (by rw [e]; rfl)
    simp only [EState.run]
    split
    · exact Function.update_of_ne hji _ _
    · rfl
  · simp only [EState.run]
    split
    · split <;> rfl
    · rfl
  · have hji : j ≠ i := fun e => h (by rw [e]; rfl)
    simp only [EState.run]
    split
    · exact Function.update_of_ne hji _ _
    · rfl

/-- The robot of a slot event. -/
theorem slot_robot {A : Set (Fin 2)} {h : Fin 2 → Prop} {k : ℕ} (hk : k < 6) {i : Fin 2}
    (hr : (slotT A h k).robot = some i) : i ∈ A ∧ k % 2 = i.val ∧ (4 ≤ k → ¬ h i) := by
  interval_cases k <;> simp only [slotT] at hr <;> split_ifs at hr with h1 <;>
    (try simp only [Ev.robot, Option.some.injEq, reduceCtorEq] at hr) <;> subst hr
  · exact ⟨h1, rfl, by omega⟩
  · exact ⟨h1, rfl, by omega⟩
  · exact ⟨h1, rfl, by omega⟩
  · exact ⟨h1, rfl, by omega⟩
  · exact ⟨h1.1, rfl, fun _ => h1.2⟩
  · exact ⟨h1.1, rfl, fun _ => h1.2⟩

theorem slot_robot_ne {A : Set (Fin 2)} {h : Fin 2 → Prop} (k : ℕ) (hk : k < 6) (hk2 : k % 2 = 0) :
    (slotT A h k).robot ≠ some 1 := by
  intro hr
  have := (slot_robot hk hr).2.1
  rw [hk2] at this
  exact absurd this (by decide)

/-- **A terminating *Compute* is a *Compute* of an active robot whose view terminates.** -/
theorem haltsAt_round {pol : Policy alg} (hp : PolOk pol) (c₀ : CfU alg) (t₀ : Fin 2) {m : ℕ}
    {i : Fin 2} (h : PlaneEventRun.HaltsAt (theRun pol c₀ t₀) m i) :
    ∃ t, m = 6 * t + 2 + i.val ∧ i ∈ (pol (rounds pol c₀ t₀ t)).1 ∧
      hl alg (advM alg (rounds pol c₀ t₀ t).1.conf) (rounds pol c₀ t₀ t).1.conf i := by
  obtain ⟨-, hev, a, cf, hph, hh⟩ := h
  obtain ⟨t, k, hk, rfl⟩ : ∃ t k, k < 6 ∧ m = 6 * t + k :=
    ⟨m / 6, m % 6, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod m 6).symm⟩
  rw [theRun_ev pol c₀ t₀ t k hk] at hev
  interval_cases k <;> simp only [slotT] at hev <;> split_ifs at hev with h1 <;> cases hev
  · rw [theRun_state2 hp] at hph
    simp only [lookSt, if_pos h1] at hph
    obtain ⟨rfl, rfl⟩ := Phase.looked.inj hph
    exact ⟨t, rfl, h1, hh⟩
  · rw [show 6 * t + 3 = 6 * t + 2 + 1 by ring, theRun_step pol c₀ t₀ t 2 (by norm_num),
      run_phase_ne _ _ _ _ (slot_robot_ne 2 (by norm_num) (by norm_num)), theRun_state2 hp] at hph
    simp only [lookSt, if_pos h1] at hph
    obtain ⟨rfl, rfl⟩ := Phase.looked.inj hph
    exact ⟨t, rfl, h1, hh⟩

/-- An active robot whose view terminates terminates in the event run. -/
theorem halts_of_active {pol : Policy alg} (hp : PolOk pol) (c₀ : CfU alg) (t₀ : Fin 2) (t : ℕ)
    (i : Fin 2) (hA : i ∈ (pol (rounds pol c₀ t₀ t)).1)
    (hH : hl alg (advM alg (rounds pol c₀ t₀ t).1.conf) (rounds pol c₀ t₀ t).1.conf i) :
    PlaneEventRun.Halts (theRun pol c₀ t₀) i := by
  rcases fin2c i with rfl | rfl
  · refine ⟨6 * t + 2, rfl, ?_, advM alg (rounds pol c₀ t₀ t).1.conf,
      (rounds pol c₀ t₀ t).1.seen, ?_, hH⟩
    · rw [theRun_ev pol c₀ t₀ t 2 (by norm_num)]; simp only [slotT, if_pos hA]; try rfl
    · rw [theRun_state2 hp]; simp only [lookSt, if_pos hA]
  · refine ⟨6 * t + 3, rfl, ?_, advM alg (rounds pol c₀ t₀ t).1.conf,
      (rounds pol c₀ t₀ t).1.seen, ?_, hH⟩
    · rw [theRun_ev pol c₀ t₀ t 3 (by norm_num)]; simp only [slotT, if_pos hA]; try rfl
    · rw [show 6 * t + 3 = 6 * t + 2 + 1 by ring, theRun_step pol c₀ t₀ t 2 (by norm_num),
        run_phase_ne _ _ _ _ (slot_robot_ne 2 (by norm_num) (by norm_num)), theRun_state2 hp]
      simp only [lookSt, if_pos hA]

/-- An active robot whose view does not terminate completes its cycle in the round. -/
theorem completes_of_active {pol : Policy alg} (hp : PolOk pol) (c₀ : CfU alg) (t₀ : Fin 2)
    (t : ℕ) (i : Fin 2) (hA : i ∈ (pol (rounds pol c₀ t₀ t)).1)
    (hH : ¬ hl alg (advM alg (rounds pol c₀ t₀ t).1.conf) (rounds pol c₀ t₀ t).1.conf i) :
    ∃ m ≥ 6 * t, (theRun pol c₀ t₀).Completes m i := by
  rcases fin2c i with rfl | rfl
  · refine ⟨6 * t + 4, by omega, ?_, ?_⟩
    · rw [theRun_ev pol c₀ t₀ t 4 (by norm_num)]
      simp only [slotT, if_pos (And.intro hA hH)]; try rfl
    · rw [theRun_state4 hp]; simp only [compSt, if_pos hA]; exact ⟨_, rfl⟩
  · refine ⟨6 * t + 5, by omega, ?_, ?_⟩
    · rw [theRun_ev pol c₀ t₀ t 5 (by norm_num)]
      simp only [slotT, if_pos (And.intro hA hH)]; try rfl
    · rw [show 6 * t + 5 = 6 * t + 4 + 1 by ring, theRun_step pol c₀ t₀ t 4 (by norm_num),
        run_phase_ne _ _ _ _ (slot_robot_ne 4 (by norm_num) (by norm_num)), theRun_state4 hp]
      simp only [compSt, if_pos hA]; exact ⟨_, rfl⟩

/-- **A terminated robot has no event afterwards.** -/
theorem no_event_after {pol : Policy alg} (hp : PolOk pol) (c₀ : CfU alg) (t₀ : Fin 2) (i : Fin 2)
    (m : ℕ) (h : PlaneEventRun.HaltsAt (theRun pol c₀ t₀) m i) :
    ∀ m' > m, ((theRun pol c₀ t₀).ev m').robot ≠ some i := by
  obtain ⟨t, rfl, hA, hH⟩ := haltsAt_round hp c₀ t₀ h
  intro m' hm' hr
  obtain ⟨t', k', hk', rfl⟩ : ∃ t' k', k' < 6 ∧ m' = 6 * t' + k' :=
    ⟨m' / 6, m' % 6, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod m' 6).symm⟩
  rw [theRun_ev pol c₀ t₀ t' k' hk'] at hr
  obtain ⟨hA', hpar, h4⟩ := slot_robot hk' hr
  have hi := i.isLt
  rcases Nat.lt_or_ge t t' with htt | htt
  · exact (stopped_forever hp c₀ t₀ i (stop_after hp c₀ t₀ i t hA hH) t' (by omega)).2 hA'
  · obtain rfl : t' = t := by omega
    exact h4 (by omega) hH

/-- **Fairness of the event run**: a robot that never terminates completes infinitely many
cycles, as soon as every robot is active again or has stopped, round after round. -/
theorem fair_event {pol : Policy alg} (hp : PolOk pol) (c₀ : CfU alg) (t₀ : Fin 2)
    (hf : ∀ i T, ∃ t ≥ T, i ∈ (pol (rounds pol c₀ t₀ t)).1 ∨
      (rounds pol c₀ t₀ t).1.phase i ≠ .idle) (i : Fin 2)
    (hni : ¬ PlaneEventRun.Halts (theRun pol c₀ t₀) i) (T : ℕ) :
    ∃ m ≥ T, (theRun pol c₀ t₀).Completes m i := by
  obtain ⟨t, ht, h⟩ := hf i T
  rcases h with hA | hph
  · by_cases hH : hl alg (advM alg (rounds pol c₀ t₀ t).1.conf) (rounds pol c₀ t₀ t).1.conf i
    · exact absurd (halts_of_active hp c₀ t₀ t i hA hH) hni
    · obtain ⟨m, hm, hc⟩ := completes_of_active hp c₀ t₀ t i hA hH
      exact ⟨m, by omega, hc⟩
  · obtain ⟨t', -, hA, hH⟩ := halted_before hp c₀ t₀ t i hph
    exact absurd (halts_of_active hp c₀ t₀ t' i hA hH) hni

/-- **The event run of a policy is admitted** in the model of `two-fcom`. -/
theorem admitted_theRun {pol : Policy alg} (hp : PolOk pol) (c₀ : CfU alg) (t₀ : Fin 2)
    (hf : ∀ i T, ∃ t ≥ T, i ∈ (pol (rounds pol c₀ t₀ t)).1 ∨
      (rounds pol c₀ t₀ t).1.phase i ≠ .idle) :
    (partsOf AX goal_two_fcom).eventAdmitted AX c₀ (theRun pol c₀ t₀)
      ⟨∅, fun _ => 0, fun i hi => absurd hi (Set.notMem_empty i)⟩ := by
  refine ⟨rfl, ?_, AtMostFaulty.empty _, fun i _ hni T => fair_event hp c₀ t₀ hf i hni T,
    fun i m h => no_event_after hp c₀ t₀ i m h⟩
  exact PlaneUnit.withUnit_intro (fun m i => Subgroup.mem_top _)
    (PlaneUnit.holds_of_one _ (fun m i => advM_scale (rounds pol c₀ t₀ (m / 6)).1.conf i))

/-- Apart at the beginning of every round: never gathered. -/
theorem not_holds_of_apart (goal : PlaneGoal) (hg : goal.family = .gathering) {pol : Policy alg}
    (c₀ : CfU alg) (t₀ : Fin 2) (pattern : Multiset P)
    (happ : ∀ t, ((rounds pol c₀ t₀ t).1.conf 0).1.1 ≠ ((rounds pol c₀ t₀ t).1.conf 1).1.1) :
    ¬ (partsOf AX goal).goal.holdsEv (partsOf AX goal).faults
      (PlaneEventRun.posAt (axes := AX) (theRun pol c₀ t₀)) ∅ (fun _ => 0) pattern := by
  intro h
  rw [show (partsOf AX goal).goal = _ from goalOf_gathering hg] at h
  change gatheringHolds (PlaneEventRun.posAt (axes := AX) (theRun pol c₀ t₀)) at h
  obtain ⟨T, p, hT⟩ := h
  have e : ∀ i, PlaneEventRun.posAt (axes := AX) (theRun pol c₀ t₀) (6 * T) i = ((rounds pol c₀ t₀ T).1.conf i).1.1 := by
    intro i
    show (((theRun pol c₀ t₀).state (6 * T)).conf i).1.1 = _
    rw [theRun_state]
  apply happ T
  rw [← e 0, ← e 1, hT (6 * T) (by omega) 0, hT (6 * T) (by omega) 1]

end EvRun

/-! ## The adversary's start and the defeat of every two-colour program -/

section Defeat

/-- The start: `0` and `(d, 0)`, `d` a certificate with termination if there is one, `d = 1`
otherwise. -/
noncomputable def startT (alg : PlaneAlgo AX 2) : Config 2 :=
  if h : ∃ d, 0 < d ∧ CertH alg d then ![0, rE h.choose] else ![0, rE 1]

/-- The instance of the adversary. -/
noncomputable def instT (alg : PlaneAlgo AX 2) : PlaneInstance 2 := ⟨startT alg, 0⟩

theorem wf_instT (goal : PlaneGoal) (hg : goal.family = .gathering) (ht : goal.team = .two)
    (alg : PlaneAlgo AX 2) : (partsOf AX goal).WellFormed AX goal ⟨2, instT alg⟩ :=
  ⟨by rw [ht]; rfl, trivial, by
    show (goalOf goal).start _ _ _
    rw [goalOf_gathering hg]
    simp [Assumptions.Family.Gathering.Goal.meaning, axesU]⟩

/-- A policy run that is fair round by round and apart at every round defeats the program. -/
theorem not_solves_of_pol (goal : PlaneGoal) (hg : goal.family = .gathering)
    (prog : PlaneProgram AX 2) (hadm : (partsOf AX goal).Admissible AX goal prog) (inst :
        PlaneInstance 2)
    (hwf : (partsOf AX goal).WellFormed AX goal ⟨2, inst⟩) (pol : Policy (prog.at inst.pattern))
    (hp : PolOk pol) (t₀ : Fin 2) (c₀ : CfU (prog.at inst.pattern))
    (h0 : c₀ = PlaneInstance.initialConf AX (prog.at inst.pattern) rfl inst)
    (hf : ∀ i T, ∃ t ≥ T, i ∈ (pol (rounds pol c₀ t₀ t)).1 ∨
      (rounds pol c₀ t₀ t).1.phase i ≠ .idle)
    (happ : ∀ t, ((rounds pol c₀ t₀ t).1.conf 0).1.1 ≠ ((rounds pol c₀ t₀ t).1.conf 1).1.1) :
    ¬ (compose AX goal (partsOf AX goal)).Solves ⟨2, prog, hadm⟩ ⟨⟨2, inst⟩, hwf⟩ := by
  rintro ⟨-, hS⟩
  rw [if_pos (show ((partsOf AX goal).readings AX goal).events from ⟨rfl, rfl⟩)] at hS
  subst h0
  exact not_holds_of_apart goal hg _ t₀ inst.pattern happ
    (hS rfl (theRun pol _ t₀) _ (admitted_theRun hp _ t₀ hf))

/-- **No two-colour FCOM program gathers two robots from the adversary's start, even with
termination** (ASYNC event runs, non-rigid `δ = 1`, unit known). -/
theorem term_not_solves (goal : PlaneGoal) (hg : goal.family = .gathering)
    (ht : goal.team = .two) (prog : PlaneProgram AX 2) (hadm : (partsOf AX
        goal).Admissible AX goal prog)
    (hcard : TwoColours (prog.at 0)) :
    ¬ (compose AX goal (partsOf AX goal)).Solves ⟨2, prog, hadm⟩
      ⟨⟨2, instT (prog.at 0)⟩, wf_instT goal hg ht (prog.at 0)⟩ := by
  let c0 : CfU (prog.at 0) := PlaneInstance.initialConf AX (prog.at 0) rfl (instT (prog.at 0))
  by_cases hc : ∃ d, 0 < d ∧ CertH (prog.at 0) d
  · have hd := hc.choose_spec.1
    have hcert := hc.choose_spec.2
    have hst : startT (prog.at 0) = ![0, rE hc.choose] := dif_pos hc
    have hinv : InvCH hc.choose (rounds (polC (prog.at 0)) c0 0 0).1 := by
      refine ⟨Or.inl ⟨?_, ?_⟩, rfl, Or.inl ⟨rfl, rfl⟩⟩
      · show startT (prog.at 0) 0 = 0
        rw [hst]; rfl
      · show startT (prog.at 0) 1 = rE hc.choose
        rw [hst]; rfl
    refine not_solves_of_pol goal hg prog hadm (instT (prog.at 0)) _ (polC (prog.at 0)) polC_ok 0
      c0 rfl ?_ (fun t => invCH_apart hd (invCH_all hd hcert c0 0 hinv t))
    intro i T
    refine ⟨T, le_rfl, ?_⟩
    by_cases h : (rounds (polC (prog.at 0)) c0 0 T).1.phase i = .idle
    · exact Or.inl h
    · exact Or.inr h
  · have hnc : ∀ r, 0 < r → ¬ CertH (prog.at 0) r := fun r hr h => hc ⟨r, hr, h⟩
    have hst : startT (prog.at 0) = ![0, rE 1] := dif_neg hc
    have h0 : Inv (rounds (polA (prog.at 0)) c0 0 0).1 := by
      refine Or.inl ⟨rfl, rfl, ?_⟩
      show startT (prog.at 0) 0 ≠ startT (prog.at 0) 1
      rw [hst]
      exact (rE_ne_zero one_ne_zero).symm
    exact not_solves_of_pol goal hg prog hadm (instT (prog.at 0)) _ (polA (prog.at 0)) polA_ok 0
      c0 rfl (fun i T => fair_rounds hcard hnc c0 0 h0 i T)
      (fun t => inv_apart hcard hnc (inv_all hcard hnc c0 0 h0 t))

/-- **Two FCOM colours do not suffice with termination**: the uniform `QuestionOn`. -/
theorem fcom_questionT (goal : PlaneGoal) (hg : goal.family = .gathering)
    (ht : goal.team = .two) :
    QuestionOn (compose AX goal (partsOf AX goal)) (fun _ => True) Bound.finite
      (Bound.atMost fun _ => 2) Bound.finite Bound.finite := by
  rintro ⟨⟨k, prog, hadm⟩, -, hc, -, -, ⟨w, -, -⟩, hall⟩
  have hk : k = 2 := by have := hadm.2.2; rw [ht] at this; exact this
  subst hk
  have hcle : prog.c ≤ 2 := hc w
  exact term_not_solves goal hg ht prog hadm (two_colours_fin hcle)
    (hall ⟨⟨2, instT (prog.at 0)⟩, wf_instT goal hg ht _⟩ rfl trivial)

end Defeat

/-! ## The rows -/

/-- **Row 41, `obligation_lb_Otaka2026TwoState_two_fcom_0`**, in the generated model (ASYNC
event runs, non-rigid `δ = 1`, unit known, **termination routed**): no program with at most two
colours of external light gathers every instance of team two. -/
theorem obligation_lb_Otaka2026TwoState_two_fcom_0_discharged :
    Claims.gathering.obligation_lb_Otaka2026TwoState_two_fcom_0 model_two_fcom
      model_two_fcom_assumptions :=
  TeamClass.questionOnT_finite_of_exact (TeamClass.assembleT_teamAt_two _ _ rfl)
    (composeT_questionOnT_colours_of_questionOn _ _ _ 2 2
      (fcom_questionT goal_two_fcom rfl rfl))

/-- **Row 42, `obligation_optimal_colours_two_fcom`**: exactly three colours (row 40, Algorithm 5
of [Flocchini2016Constant], and row 41). -/
theorem obligation_optimal_colours_two_fcom_discharged :
    Claims.gathering.obligation_optimal_colours_two_fcom model_two_fcom
      model_two_fcom_assumptions :=
  FcomAlg5.obligation_optimal_colours_two_fcom_of_lb
    obligation_lb_Otaka2026TwoState_two_fcom_0_discharged

end MobilityMatters.Survey.Gathering.TwoFcomTerminate
