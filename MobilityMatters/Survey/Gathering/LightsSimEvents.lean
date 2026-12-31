module

public import MobilityMatters.Survey.Gathering.LightsSimRule
public import MobilityMatters.Assemble.PlaneEventModel

@[expose] public section

/-!
# SIM-for-Unfair simulates unfair SSYNC in the event runs (global abstraction)

`proof/gathering-lights-async.md`, §4.  The light of a robot is a pair (SIM phase S/M/E, colour
of the rule `LightsSimRule.rule`).  SIM-for-Unfair ([Nakai2021Asynchronous], Algorithm 1):
all S → run the rule (phase M if the rule changes something); {S, M} → M; no S and some M → E;
no M (and some E) → S; all three → keep.

This file works on the **global abstraction** of the event runs (as `HeribanTwoLightsAsync`):
positions, lights, and per robot idle / a snapshot (in global coordinates, with the travel the
adversary chose) / a target.  The mode is a function of the lights (`modeOf`); the **round
record** `Rd` (base configuration, executors, their cut targets) changes only at a *Compute*
that runs the rule on the all-S snapshot of the base, and at the re-entry into all S.
-/

namespace MobilityMatters.Survey.Gathering.LightsSim

open Classical MobilityMatters.Plane MobilityMatters.Assemble.PlaneEvents
open MobilityMatters.Variants.Gathering.ThreeColourWitness

set_option linter.unusedSectionVars false

variable {n : ℕ}

/-- A light: (SIM phase, colour of the rule). -/
abbrev Lt := Fin 3 × Fin 3

def pS : Fin 3 := 0
def pM : Fin 3 := 1
def pE : Fin 3 := 2

theorem pS_ne_pM : pS ≠ pM := by decide
theorem pS_ne_pE : pS ≠ pE := by decide
theorem pM_ne_pE : pM ≠ pE := by decide

theorem ph_cases (k : Fin 3) : k = pS ∨ k = pM ∨ k = pE := by
  fin_cases k <;> simp [pS, pM, pE]

/-- A snapshot in global coordinates. -/
abbrev Snap (n : ℕ) := Fin n → P × Lt

/-- The rule's configuration of a snapshot. -/
def strip (cf : Snap n) : Cfg n := fun j => ((cf j).1, (cf j).2.2)

/-- Some robot shows the phase `k`. -/
def HasPh (cf : Snap n) (k : Fin 3) : Prop := ∃ j, (cf j).2.1 = k

/-- **SIM-for-Unfair wrapped around the rule**: the new light and the destination. -/
noncomputable def simOut (cf : Snap n) (i : Fin n) : Lt × P :=
  if ¬ HasPh cf pM ∧ ¬ HasPh cf pE then
    (if En (strip cf) i then ((pM, (rule (strip cf) i).1), (rule (strip cf) i).2)
      else ((cf i).2, (cf i).1))
  else if HasPh cf pS ∧ ¬ HasPh cf pE then ((pM, (cf i).2.2), (cf i).1)
  else if ¬ HasPh cf pS ∧ HasPh cf pM then ((pE, (cf i).2.2), (cf i).1)
  else if ¬ HasPh cf pM then ((pS, (cf i).2.2), (cf i).1)
  else ((cf i).2, (cf i).1)

/-! ## The global transition system -/

/-- The global phase of a robot. -/
inductive GPh (n : ℕ) where
  | idle : GPh n
  | looked (τ : ℝ) (cf : Snap n) : GPh n
  | moving (y : P) : GPh n

/-- The global state. -/
structure GS (n : ℕ) where
  pos : Fin n → P
  lt : Fin n → Lt
  ph : Fin n → GPh n

/-- The current snapshot. -/
def cur (g : GS n) : Snap n := fun j => (g.pos j, g.lt j)

/-- The global effect of an event (`tr`: the travel the adversary chooses at a *Look*). -/
noncomputable def gstep (g : GS n) (tr : Fin n → ℝ) : Ev n P → GS n
  | .idle => g
  | .look i =>
    match g.ph i with
    | .idle => { g with ph := Function.update g.ph i (.looked (tr i) (cur g)) }
    | _ => g
  | .compute i =>
    match g.ph i with
    | .looked τ cf =>
      { g with lt := Function.update g.lt i (simOut cf i).1
               ph := Function.update g.ph i (.moving (stopPoint (cf i).1 (simOut cf i).2 τ 1)) }
    | _ => g
  | .progress i q =>
    match g.ph i with
    | .moving y => if q ∈ segment ℝ (g.pos i) y then
        { g with pos := Function.update g.pos i q } else g
    | _ => g
  | .arrive i =>
    match g.ph i with
    | .moving y => { g with pos := Function.update g.pos i y
                            ph := Function.update g.ph i .idle }
    | _ => g

/-! ## Modes and the round record -/

inductive Md where
  | S | MS | ME | ES
  deriving DecidableEq

/-- The mode of the lights. -/
noncomputable def modeOf (lt : Fin n → Lt) : Md :=
  if ∀ i, (lt i).1 = pS then .S
  else if (∃ i, (lt i).1 = pM) ∧ (∃ i, (lt i).1 = pS) then .MS
  else if ∃ i, (lt i).1 = pM then .ME else .ES

/-- The phases present in a mode. -/
def phOk : Md → (Fin n → Lt) → Prop
  | .S, lt => ∀ i, (lt i).1 = pS
  | .MS, lt => (∃ i, (lt i).1 = pM) ∧ (∃ i, (lt i).1 = pS) ∧ ∀ i, (lt i).1 ≠ pE
  | .ME, lt => (∃ i, (lt i).1 = pM) ∧ ∀ i, (lt i).1 ≠ pS
  | .ES, lt => (∃ i, (lt i).1 = pE) ∧ ∀ i, (lt i).1 ≠ pM

/-- The phase `w` a pending *Compute* may write, in a mode, for a robot of phase `c`. -/
def wOk : Md → Fin 3 → Fin 3 → Prop
  | .S, c, w => c = pS ∧ w = pS
  | .MS, c, w => (c = pS ∧ (w = pS ∨ w = pM)) ∨ (c = pM ∧ w = pM)
  | .ME, c, w => (c = pM ∧ (w = pM ∨ w = pE)) ∨ (c = pE ∧ w = pE)
  | .ES, c, w => (c = pE ∧ (w = pE ∨ w = pS)) ∨ (c = pS ∧ w = pS)

/-- **The round record**: the base configuration, the executors and their cut targets. -/
structure Rd (n : ℕ) where
  p : Fin n → P
  a : Fin n → Fin 3
  X : Set (Fin n)
  y : Fin n → P

/-- The base configuration of the rule. -/
def baseC (R : Rd n) : Cfg n := fun i => (R.p i, R.a i)

/-- The all-S snapshot of the base. -/
def baseS (R : Rd n) : Snap n := fun i => (R.p i, (pS, R.a i))

/-- A snapshot that runs the rule (a fresh all-S snapshot of the base). -/
def Fresh (g : GS n) (R : Rd n) (i : Fin n) (cf : Snap n) : Prop :=
  cf = baseS R ∧ (g.lt i).1 = pS ∧ i ∉ R.X ∧ (modeOf g.lt = .S ∨ modeOf g.lt = .MS)

/-- A snapshot whose *Compute* does not move and writes an allowed phase. -/
def Harmless (g : GS n) (i : Fin n) (cf : Snap n) : Prop :=
  (simOut cf i).2 = (cf i).1 ∧ (simOut cf i).1.2 = (g.lt i).2 ∧
    wOk (modeOf g.lt) (g.lt i).1 (simOut cf i).1.1

/-- **The invariant.** -/
structure Inv (g : GS n) (R : Rd n) : Prop where
  ph_ok : phOk (modeOf g.lt) g.lt
  x_S : modeOf g.lt = .S → R.X = ∅
  x_ne : modeOf g.lt ≠ .S → R.X.Nonempty
  ex : ∀ i ∈ R.X, En (baseC R) i ∧ ∃ τ, R.y i = stopPoint (R.p i) (rule (baseC R) i).2 τ 1
  col : ∀ i, (g.lt i).2 = if i ∈ R.X then (rule (baseC R) i).1 else R.a i
  pos_out : ∀ i, i ∉ R.X → g.pos i = R.p i
  pos_seg : ∀ i ∈ R.X, g.pos i ∈ segment ℝ (R.p i) (R.y i)
  pos_y : ∀ i ∈ R.X, g.pos i = R.y i ∨ (g.ph i = .moving (R.y i) ∧ (g.lt i).1 = pM)
  mov : ∀ i z, g.ph i = .moving z → z = g.pos i ∨ (i ∈ R.X ∧ z = R.y i ∧ (g.lt i).1 = pM)
  snap : ∀ i τ cf, g.ph i = .looked τ cf → cf i = (g.pos i, g.lt i) ∧
    (Fresh g R i cf ∨ Harmless g i cf)

/-! ## The SIM output, case by case -/

theorem simOut_allS {cf : Snap n} (h : ∀ j, (cf j).2.1 = pS) (i : Fin n) :
    simOut cf i = if En (strip cf) i then ((pM, (rule (strip cf) i).1), (rule (strip cf) i).2)
      else ((cf i).2, (cf i).1) := by
  have hM : ¬ HasPh cf pM := by rintro ⟨j, hj⟩; rw [h j] at hj; exact pS_ne_pM hj
  have hE : ¬ HasPh cf pE := by rintro ⟨j, hj⟩; rw [h j] at hj; exact pS_ne_pE hj
  rw [simOut, if_pos ⟨hM, hE⟩]

theorem simOut_SM {cf : Snap n} (hS : HasPh cf pS) (hM : HasPh cf pM) (hE : ¬ HasPh cf pE)
    (i : Fin n) : simOut cf i = ((pM, (cf i).2.2), (cf i).1) := by
  rw [simOut, if_neg (fun h => h.1 hM), if_pos ⟨hS, hE⟩]

theorem simOut_ME {cf : Snap n} (hS : ¬ HasPh cf pS) (hM : HasPh cf pM) (i : Fin n) :
    simOut cf i = ((pE, (cf i).2.2), (cf i).1) := by
  rw [simOut, if_neg (fun h => h.1 hM), if_neg (fun h => hS h.1), if_pos ⟨hS, hM⟩]

theorem simOut_ES {cf : Snap n} (hM : ¬ HasPh cf pM) (hE : HasPh cf pE) (i : Fin n) :
    simOut cf i = ((pS, (cf i).2.2), (cf i).1) := by
  rw [simOut, if_neg (fun h => h.2 hE), if_neg (fun h => hE.elim fun j hj => h.2 ⟨j, hj⟩),
    if_neg (fun h => hM h.2), if_pos hM]

/-! ## Modes from the phases -/

theorem modeOf_S {lt : Fin n → Lt} (h : ∀ i, (lt i).1 = pS) : modeOf lt = .S := by
  rw [modeOf, if_pos h]

theorem modeOf_MS {lt : Fin n → Lt} (hM : ∃ i, (lt i).1 = pM) (hS : ∃ i, (lt i).1 = pS) :
    modeOf lt = .MS := by
  have : ¬ ∀ i, (lt i).1 = pS := by
    intro h; obtain ⟨i, hi⟩ := hM; rw [h i] at hi; exact pS_ne_pM hi
  rw [modeOf, if_neg this, if_pos ⟨hM, hS⟩]

theorem modeOf_ME {lt : Fin n → Lt} (hM : ∃ i, (lt i).1 = pM) (hS : ∀ i, (lt i).1 ≠ pS) :
    modeOf lt = .ME := by
  have h1 : ¬ ∀ i, (lt i).1 = pS := by
    intro h; obtain ⟨i, hi⟩ := hM; rw [h i] at hi; exact pS_ne_pM hi
  have h2 : ¬ ((∃ i, (lt i).1 = pM) ∧ (∃ i, (lt i).1 = pS)) := by
    rintro ⟨-, ⟨i, hi⟩⟩; exact hS i hi
  rw [modeOf, if_neg h1, if_neg h2, if_pos hM]

theorem modeOf_ES {lt : Fin n → Lt} (hE : ∃ i, (lt i).1 = pE) (hM : ∀ i, (lt i).1 ≠ pM) :
    modeOf lt = .ES := by
  have h1 : ¬ ∀ i, (lt i).1 = pS := by
    intro h; obtain ⟨i, hi⟩ := hE; rw [h i] at hi; exact pS_ne_pE hi
  have h2 : ¬ ((∃ i, (lt i).1 = pM) ∧ (∃ i, (lt i).1 = pS)) := by
    rintro ⟨⟨i, hi⟩, -⟩; exact hM i hi
  have h3 : ¬ ∃ i, (lt i).1 = pM := by rintro ⟨i, hi⟩; exact hM i hi
  rw [modeOf, if_neg h1, if_neg h2, if_neg h3]

/-- Under `phOk`, the mode is the given one. -/
theorem modeOf_of_phOk {m : Md} {lt : Fin n → Lt} (h : phOk m lt) : modeOf lt = m := by
  cases m with
  | S => exact modeOf_S h
  | MS => exact modeOf_MS h.1 h.2.1
  | ME => exact modeOf_ME h.1 h.2
  | ES => exact modeOf_ES h.1 h.2

/-! ## The evolution of the round record -/

/-- The record of a new round: the current positions and colours, no executor. -/
def rebase (g : GS n) (R : Rd n) : Rd n := ⟨g.pos, fun j => (g.lt j).2, ∅, R.y⟩

/-- The record after an event. -/
noncomputable def nextR (g : GS n) (R : Rd n) : Ev n P → Rd n
  | .compute i =>
    match g.ph i with
    | .looked τ cf =>
      if Fresh g R i cf ∧ En (baseC R) i then
        { R with X := insert i R.X,
                 y := Function.update R.y i (stopPoint (R.p i) (rule (baseC R) i).2 τ 1) }
      else if modeOf g.lt = .ES ∧ modeOf (Function.update g.lt i (simOut cf i).1) = .S then
        rebase g R
      else R
    | _ => R
  | _ => R

/-! ## The events, one by one -/

theorem gstep_look_idle {g : GS n} {tr : Fin n → ℝ} {i : Fin n} (h : g.ph i = .idle) :
    gstep g tr (.look i) = { g with ph := Function.update g.ph i (.looked (tr i) (cur g)) } := by
  simp [gstep, h]

theorem gstep_look_not {g : GS n} {tr : Fin n → ℝ} {i : Fin n} (h : g.ph i ≠ .idle) :
    gstep g tr (.look i) = g := by
  cases hp : g.ph i <;> simp_all [gstep]

theorem gstep_compute {g : GS n} {tr : Fin n → ℝ} {i : Fin n} {τ : ℝ} {cf : Snap n}
    (h : g.ph i = .looked τ cf) :
    gstep g tr (.compute i) =
      { g with lt := Function.update g.lt i (simOut cf i).1
               ph := Function.update g.ph i
                 (.moving (stopPoint (cf i).1 (simOut cf i).2 τ 1)) } := by
  simp [gstep, h]

theorem gstep_compute_not {g : GS n} {tr : Fin n → ℝ} {i : Fin n}
    (h : ∀ τ cf, g.ph i ≠ .looked τ cf) : gstep g tr (.compute i) = g := by
  cases hp : g.ph i <;> simp_all [gstep]

theorem nextR_compute {g : GS n} {R : Rd n} {i : Fin n} {τ : ℝ} {cf : Snap n}
    (h : g.ph i = .looked τ cf) :
    nextR g R (.compute i) =
      if Fresh g R i cf ∧ En (baseC R) i then
        { R with X := insert i R.X,
                 y := Function.update R.y i (stopPoint (R.p i) (rule (baseC R) i).2 τ 1) }
      else if modeOf g.lt = .ES ∧ modeOf (Function.update g.lt i (simOut cf i).1) = .S then
        rebase g R
      else R := by
  simp [nextR, h]

theorem nextR_compute_not {g : GS n} {R : Rd n} {i : Fin n}
    (h : ∀ τ cf, g.ph i ≠ .looked τ cf) : nextR g R (.compute i) = R := by
  cases hp : g.ph i <;> simp_all [nextR]

theorem nextR_other {g : GS n} {R : Rd n} {e : Ev n P} (h : ∀ i, e ≠ .compute i) :
    nextR g R e = R := by
  cases e with
  | compute i => exact absurd rfl (h i)
  | _ => rfl

/-! ## Facts from the invariant -/

theorem cur_eq_baseS {g : GS n} {R : Rd n} (hI : Inv g R) (hS : modeOf g.lt = .S) :
    cur g = baseS R := by
  have hph : ∀ i, (g.lt i).1 = pS := by have := hI.ph_ok; rw [hS] at this; exact this
  have hX := hI.x_S hS
  funext j
  have hj : j ∉ R.X := by rw [hX]; exact Set.notMem_empty j
  have hc := hI.col j
  rw [if_neg hj] at hc
  simp only [cur, baseS, hI.pos_out j hj]
  ext <;> simp [hph j, hc]

theorem strip_baseS (R : Rd n) : strip (baseS R) = baseC R := rfl

/-- A looked executor is at its target. -/
theorem looked_X_at_y {g : GS n} {R : Rd n} (hI : Inv g R) {i : Fin n} {τ : ℝ} {cf : Snap n}
    (h : g.ph i = .looked τ cf) (hi : i ∈ R.X) : g.pos i = R.y i := by
  rcases hI.pos_y i hi with h' | ⟨h', -⟩
  · exact h'
  · rw [h] at h'; cases h'

/-- A fresh snapshot that does not run the rule is harmless. -/
theorem fresh_not_en_harmless {g : GS n} {R : Rd n} {i : Fin n} {cf : Snap n}
    (hF : Fresh g R i cf) (hcf : cf i = (g.pos i, g.lt i)) (hE : ¬ En (baseC R) i) :
    Harmless g i cf := by
  obtain ⟨rfl, hS, -, hm⟩ := hF
  have hall : ∀ j, (baseS R j).2.1 = pS := fun j => rfl
  have hout : simOut (baseS R) i = ((baseS R i).2, (baseS R i).1) := by
    rw [simOut_allS hall, strip_baseS, if_neg hE]
  refine ⟨by rw [hout], by rw [hout, hcf], ?_⟩
  rw [hout, hcf]
  simp only
  rcases hm with hm | hm <;> rw [hm] <;> simp [wOk, hS]

/-! ## Preservation: *Look*, *Progress*, *Arrive* -/

/-- The snapshot of a *Look* is fresh (in mS) or harmless. -/
theorem look_ok {g : GS n} {R : Rd n} (hI : Inv g R) (i : Fin n) :
    Fresh g R i (cur g) ∨ Harmless g i (cur g) := by
  have hp := hI.ph_ok
  rcases hm : modeOf g.lt with _ | _ | _ | _
  · left
    rw [hm] at hp
    exact ⟨cur_eq_baseS hI hm, hp i, by rw [hI.x_S hm]; exact Set.notMem_empty i, Or.inl hm⟩
  · right
    rw [hm] at hp
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩, hE⟩ := hp
    have hout := simOut_SM (cf := cur g) ⟨b, hb⟩ ⟨a, ha⟩ (by rintro ⟨j, hj⟩; exact hE j hj) i
    refine ⟨by rw [hout], by rw [hout]; rfl, ?_⟩
    rw [hout, hm]
    rcases ph_cases (g.lt i).1 with h | h | h
    · exact Or.inl ⟨h, Or.inr rfl⟩
    · exact Or.inr ⟨h, rfl⟩
    · exact absurd h (hE i)
  · right
    rw [hm] at hp
    obtain ⟨⟨a, ha⟩, hS⟩ := hp
    have hout := simOut_ME (cf := cur g) (by rintro ⟨j, hj⟩; exact hS j hj) ⟨a, ha⟩ i
    refine ⟨by rw [hout], by rw [hout]; rfl, ?_⟩
    rw [hout, hm]
    rcases ph_cases (g.lt i).1 with h | h | h
    · exact absurd h (hS i)
    · exact Or.inl ⟨h, Or.inr rfl⟩
    · exact Or.inr ⟨h, rfl⟩
  · right
    rw [hm] at hp
    obtain ⟨⟨a, ha⟩, hM⟩ := hp
    have hout := simOut_ES (cf := cur g) (by rintro ⟨j, hj⟩; exact hM j hj) ⟨a, ha⟩ i
    refine ⟨by rw [hout], by rw [hout]; rfl, ?_⟩
    rw [hout, hm]
    rcases ph_cases (g.lt i).1 with h | h | h
    · exact Or.inr ⟨h, rfl⟩
    · exact absurd h (hM i)
    · exact Or.inl ⟨h, Or.inr rfl⟩

theorem inv_look {g : GS n} {R : Rd n} (hI : Inv g R) (tr : Fin n → ℝ) (i : Fin n) :
    Inv (gstep g tr (.look i)) (nextR g R (.look i)) := by
  rw [nextR_other (by intro j h; cases h)]
  by_cases hid : g.ph i = .idle
  · rw [gstep_look_idle hid]
    refine ⟨hI.ph_ok, hI.x_S, hI.x_ne, hI.ex, hI.col, hI.pos_out, hI.pos_seg, ?_, ?_, ?_⟩
    · intro j hj
      rcases hI.pos_y j hj with h | ⟨h, hM⟩
      · exact Or.inl h
      · by_cases hji : j = i
        · subst hji; rw [hid] at h; cases h
        · exact Or.inr ⟨by simp only [Function.update_of_ne hji]; exact h, hM⟩
    · intro j z h
      by_cases hji : j = i
      · subst hji; simp at h
      · simp only [Function.update_of_ne hji] at h; exact hI.mov j z h
    · intro j τ cf h
      by_cases hji : j = i
      · subst hji
        simp only [Function.update_self, GPh.looked.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨rfl, look_ok hI j⟩
      · simp only [Function.update_of_ne hji] at h
        exact hI.snap j τ cf h
  · rw [gstep_look_not hid]; exact hI

theorem inv_progress {g : GS n} {R : Rd n} (hI : Inv g R) (tr : Fin n → ℝ) (i : Fin n) (q : P) :
    Inv (gstep g tr (.progress i q)) (nextR g R (.progress i q)) := by
  rw [nextR_other (by intro j h; cases h)]
  cases hph : g.ph i with
  | idle => simpa [gstep, hph] using hI
  | looked τ cf => simpa [gstep, hph] using hI
  | moving y =>
    simp only [gstep, hph]
    split_ifs with hq
    · rcases hI.mov i y hph with hy | ⟨hiX, hy, hM⟩
      · -- a move to its own place: nothing changes
        rw [hy, segment_same] at hq
        have hq' : q = g.pos i := hq
        subst hq'
        have : Function.update g.pos i (g.pos i) = g.pos := Function.update_eq_self _ _
        simp only [this]
        exact hI
      · subst hy
        have hseg : q ∈ segment ℝ (R.p i) (R.y i) :=
          (convex_segment _ _).segment_subset (hI.pos_seg i hiX) (right_mem_segment ℝ _ _) hq
        refine ⟨hI.ph_ok, hI.x_S, hI.x_ne, hI.ex, hI.col, ?_, ?_, ?_, ?_, ?_⟩
        · intro j hj
          have hji : j ≠ i := fun h => hj (h ▸ hiX)
          simp only [Function.update_of_ne hji]; exact hI.pos_out j hj
        · intro j hj
          by_cases hji : j = i
          · subst hji; simpa using hseg
          · simp only [Function.update_of_ne hji]; exact hI.pos_seg j hj
        · intro j hj
          by_cases hji : j = i
          · subst hji; exact Or.inr ⟨hph, hM⟩
          · simp only [Function.update_of_ne hji]; exact hI.pos_y j hj
        · intro j z h
          by_cases hji : j = i
          · subst hji; rw [hph] at h; cases h; exact Or.inr ⟨hiX, rfl, hM⟩
          · simp only [Function.update_of_ne hji]; exact hI.mov j z h
        · intro j τ cf h
          have hji : j ≠ i := by rintro rfl; rw [hph] at h; cases h
          have := hI.snap j τ cf h
          simp only [Function.update_of_ne hji]; exact this
    · exact hI

theorem inv_arrive {g : GS n} {R : Rd n} (hI : Inv g R) (tr : Fin n → ℝ) (i : Fin n) :
    Inv (gstep g tr (.arrive i)) (nextR g R (.arrive i)) := by
  rw [nextR_other (by intro j h; cases h)]
  cases hph : g.ph i with
  | idle => simpa [gstep, hph] using hI
  | looked τ cf => simpa [gstep, hph] using hI
  | moving z =>
    simp only [gstep, hph]
    -- the new position of `i`: its own (no-op move) or its target
    have hz : z = g.pos i ∨ (i ∈ R.X ∧ z = R.y i) := by
      rcases hI.mov i z hph with h | ⟨h1, h2, -⟩
      · exact Or.inl h
      · exact Or.inr ⟨h1, h2⟩
    have hzy : i ∈ R.X → z = R.y i := by
      intro hiX
      rcases hz with h | ⟨-, h⟩
      · rcases hI.pos_y i hiX with h' | ⟨h', -⟩
        · rw [h, h']
        · rw [hph] at h'; cases h'; rfl
      · exact h
    refine ⟨hI.ph_ok, hI.x_S, hI.x_ne, hI.ex, hI.col, ?_, ?_, ?_, ?_, ?_⟩
    · intro j hj
      by_cases hji : j = i
      · subst hji
        rcases hz with h | ⟨h, -⟩
        · simp only [Function.update_self]; rw [h]; exact hI.pos_out j hj
        · exact absurd h hj
      · simp only [Function.update_of_ne hji]; exact hI.pos_out j hj
    · intro j hj
      by_cases hji : j = i
      · subst hji; simp only [Function.update_self]; rw [hzy hj]; exact right_mem_segment ℝ _ _
      · simp only [Function.update_of_ne hji]; exact hI.pos_seg j hj
    · intro j hj
      by_cases hji : j = i
      · subst hji; simp only [Function.update_self]; exact Or.inl (hzy hj)
      · simp only [Function.update_of_ne hji]; exact hI.pos_y j hj
    · intro j z' h
      by_cases hji : j = i
      · subst hji; simp at h
      · simp only [Function.update_of_ne hji] at h ⊢; exact hI.mov j z' h
    · intro j τ cf h
      have hji : j ≠ i := by rintro rfl; simp at h
      simp only [Function.update_of_ne hji] at h ⊢
      exact hI.snap j τ cf h

/-! ## Preservation: *Compute* -/

theorem modeOf_S_iff {lt : Fin n → Lt} : modeOf lt = .S ↔ ∀ j, (lt j).1 = pS := by
  constructor
  · intro h; unfold modeOf at h; split_ifs at h with h1 <;> first | exact h1 | cases h
  · exact modeOf_S

theorem phOk_noE {m : Md} {lt : Fin n → Lt} (h : phOk m lt) (hm : m = .S ∨ m = .MS) (j : Fin n) :
    (lt j).1 ≠ pE := by
  rcases hm with rfl | rfl
  · rw [h j]; exact pS_ne_pE
  · exact h.2.2 j

/-- A *Compute* that does nothing: the robot moves to its own place. -/
theorem inv_noop {g : GS n} {R : Rd n} (hI : Inv g R) {i : Fin n} {τ : ℝ} {cf : Snap n}
    (hph : g.ph i = .looked τ cf) :
    Inv { g with ph := Function.update g.ph i (.moving (g.pos i)) } R := by
  refine ⟨hI.ph_ok, hI.x_S, hI.x_ne, hI.ex, hI.col, hI.pos_out, hI.pos_seg, ?_, ?_, ?_⟩
  · intro j hj
    by_cases hji : j = i
    · subst hji; exact Or.inl (looked_X_at_y hI hph hj)
    · simp only [Function.update_of_ne hji]; exact hI.pos_y j hj
  · intro j z h
    by_cases hji : j = i
    · subst hji; simp only [Function.update_self, GPh.moving.injEq] at h; exact Or.inl h.symm
    · simp only [Function.update_of_ne hji] at h; exact hI.mov j z h
  · intro j τ' cf' h
    have hji : j ≠ i := by rintro rfl; simp at h
    simp only [Function.update_of_ne hji] at h
    exact hI.snap j τ' cf' h

/-- **A *Compute* that only changes the phase of the robot**, the mode staying away from S. -/
theorem inv_recolor {g : GS n} {R : Rd n} (hI : Inv g R) {i : Fin n} {τ : ℝ} {cf : Snap n}
    (hph : g.ph i = .looked τ cf) (L : Lt) (hLc : L.2 = (g.lt i).2)
    (hok : phOk (modeOf (Function.update g.lt i L)) (Function.update g.lt i L))
    (hnS : modeOf (Function.update g.lt i L) ≠ .S) (hold : modeOf g.lt ≠ .S)
    (hwt : ∀ j, j ≠ i → ∀ w, wOk (modeOf g.lt) (g.lt j).1 w →
      wOk (modeOf (Function.update g.lt i L)) (g.lt j).1 w)
    (hfr : ∀ j, j ≠ i → (g.lt j).1 = pS → (modeOf g.lt = .S ∨ modeOf g.lt = .MS) →
      modeOf (Function.update g.lt i L) = .S ∨ modeOf (Function.update g.lt i L) = .MS) :
    Inv { g with lt := Function.update g.lt i L,
                 ph := Function.update g.ph i (.moving (g.pos i)) } R := by
  have hX := hI.x_ne hold
  refine ⟨hok, fun h => absurd h hnS, fun _ => hX, hI.ex, ?_, hI.pos_out, hI.pos_seg, ?_, ?_, ?_⟩
  · intro j
    by_cases hji : j = i
    · subst hji; simp only [Function.update_self]; rw [hLc]; exact hI.col j
    · simp only [Function.update_of_ne hji]; exact hI.col j
  · intro j hj
    by_cases hji : j = i
    · subst hji; exact Or.inl (looked_X_at_y hI hph hj)
    · simp only [Function.update_of_ne hji]; exact hI.pos_y j hj
  · intro j z h
    by_cases hji : j = i
    · subst hji; simp only [Function.update_self, GPh.moving.injEq] at h; exact Or.inl h.symm
    · simp only [Function.update_of_ne hji] at h ⊢; exact hI.mov j z h
  · intro j τ' cf' h
    have hji : j ≠ i := by rintro rfl; simp at h
    simp only [Function.update_of_ne hji] at h ⊢
    obtain ⟨hcf, hFH⟩ := hI.snap j τ' cf' h
    refine ⟨hcf, ?_⟩
    rcases hFH with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3⟩
    · refine Or.inl ⟨h1, ?_, h3, hfr j hji h2 h4⟩
      simp only [Function.update_of_ne hji]; exact h2
    · refine Or.inr ⟨h1, ?_, ?_⟩
      · simp only [Function.update_of_ne hji]; exact h2
      · have := hwt j hji _ h3
        simp only [Function.update_of_ne hji]; exact this

/-- **The rule runs** (a fresh snapshot of an enabled robot): the robot joins the executors. -/
theorem inv_exec {g : GS n} {R : Rd n} (hI : Inv g R) {i : Fin n} {τ : ℝ} {cf : Snap n}
    (hph : g.ph i = .looked τ cf) (hF : Fresh g R i cf) (hEn : En (baseC R) i) :
    Inv { g with lt := Function.update g.lt i (simOut cf i).1,
                 ph := Function.update g.ph i
                   (.moving (stopPoint (cf i).1 (simOut cf i).2 τ 1)) }
      { R with X := insert i R.X,
               y := Function.update R.y i (stopPoint (R.p i) (rule (baseC R) i).2 τ 1) } := by
  obtain ⟨rfl, hS, hiX, hm⟩ := hF
  have hout : simOut (baseS R) i = ((pM, (rule (baseC R) i).1), (rule (baseC R) i).2) := by
    rw [simOut_allS (fun j => rfl), strip_baseS, if_pos hEn]
  rw [hout]
  have hpi : (baseS R i).1 = R.p i := rfl
  rw [hpi]
  have hnoE : ∀ j, (g.lt j).1 ≠ pE := by
    have := hI.ph_ok; rcases hm with h | h <;> rw [h] at this
    · exact phOk_noE this (Or.inl rfl)
    · exact phOk_noE this (Or.inr rfl)
  have hl'i : (Function.update g.lt i (pM, (rule (baseC R) i).1) i).1 = pM := by simp
  have hl'j : ∀ j, j ≠ i → Function.update g.lt i (pM, (rule (baseC R) i).1) j = g.lt j :=
    fun j h => Function.update_of_ne h _ _
  have hmode : (modeOf (Function.update g.lt i (pM, (rule (baseC R) i).1)) = .MS ∧
        phOk .MS (Function.update g.lt i (pM, (rule (baseC R) i).1))) ∨
      (modeOf (Function.update g.lt i (pM, (rule (baseC R) i).1)) = .ME ∧
        phOk .ME (Function.update g.lt i (pM, (rule (baseC R) i).1))) := by
    by_cases hS' : ∃ j, (Function.update g.lt i (pM, (rule (baseC R) i).1) j).1 = pS
    · left
      refine ⟨modeOf_MS ⟨i, hl'i⟩ hS', ⟨i, hl'i⟩, hS', fun j => ?_⟩
      by_cases hji : j = i
      · rw [hji, hl'i]; exact pM_ne_pE
      · rw [hl'j j hji]; exact hnoE j
    · push_neg at hS'
      exact Or.inr ⟨modeOf_ME ⟨i, hl'i⟩ hS', ⟨i, hl'i⟩, hS'⟩
  have hnS : modeOf (Function.update g.lt i (pM, (rule (baseC R) i).1)) ≠ .S := by
    intro h; have := (modeOf_S_iff.1 h) i; rw [hl'i] at this; exact pS_ne_pM this.symm
  refine ⟨?_, fun h => absurd h hnS, fun _ => ⟨i, Set.mem_insert _ _⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rcases hmode with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · show phOk (modeOf (Function.update g.lt i (pM, (rule (baseC R) i).1))) _
      rw [h1]; exact h2
    · show phOk (modeOf (Function.update g.lt i (pM, (rule (baseC R) i).1))) _
      rw [h1]; exact h2
  · intro j hj
    rcases Set.mem_insert_iff.1 hj with rfl | hj'
    · exact ⟨hEn, τ, by simp; rfl⟩
    · have hji : j ≠ i := fun h => hiX (h ▸ hj')
      obtain ⟨he, τ', hy⟩ := hI.ex j hj'
      exact ⟨he, τ', by simp [Function.update_of_ne hji, hy]; rfl⟩
  · intro j
    by_cases hji : j = i
    · subst hji; simp; rfl
    · have := hI.col j
      simp only [Function.update_of_ne hji, Set.mem_insert_iff, hji, false_or]; exact this
  · intro j hj
    simp only [Set.mem_insert_iff, not_or] at hj
    exact hI.pos_out j hj.2
  · intro j hj
    by_cases hji : j = i
    · subst hji; simp only [Function.update_self]; rw [hI.pos_out j hiX]
      exact left_mem_segment ℝ _ _
    · simp only [Function.update_of_ne hji]
      exact hI.pos_seg j ((Set.mem_insert_iff.1 hj).resolve_left hji)
  · intro j hj
    by_cases hji : j = i
    · subst hji; exact Or.inr ⟨by simp, hl'i⟩
    · simp only [Function.update_of_ne hji]
      exact hI.pos_y j ((Set.mem_insert_iff.1 hj).resolve_left hji)
  · intro j z h
    by_cases hji : j = i
    · subst hji
      simp only [Function.update_self, GPh.moving.injEq] at h
      exact Or.inr ⟨Set.mem_insert _ _, by simp [h], hl'i⟩
    · simp only [Function.update_of_ne hji] at h ⊢
      rcases hI.mov j z h with h1 | ⟨h1, h2, h3⟩
      · exact Or.inl h1
      · exact Or.inr ⟨Set.mem_insert_of_mem _ h1, h2, h3⟩
  · intro j τ' cf' h
    have hji : j ≠ i := by rintro rfl; simp at h
    simp only [Function.update_of_ne hji] at h ⊢
    obtain ⟨hcf, hFH⟩ := hI.snap j τ' cf' h
    refine ⟨hcf, ?_⟩
    rcases hFH with ⟨h1, h2, h3, -⟩ | ⟨h1, h2, h3⟩
    · refine Or.inl ⟨h1, ?_, ?_, Or.inr (modeOf_MS ⟨i, hl'i⟩ ⟨j, by
        simp only [Function.update_of_ne hji]; exact h2⟩)⟩
      · simp only [Function.update_of_ne hji]; exact h2
      · simp [hji, h3]
    · refine Or.inr ⟨h1, by simp only [Function.update_of_ne hji]; exact h2, ?_⟩
      simp only [Function.update_of_ne hji]
      have hc := h3
      rcases hm with hm | hm <;> rw [hm] at hc
      · obtain ⟨hc1, hc2⟩ := hc
        rw [modeOf_MS ⟨i, hl'i⟩ ⟨j, by rw [hl'j j hji]; exact hc1⟩]
        exact Or.inl ⟨hc1, Or.inl hc2⟩
      · rcases hmode with ⟨h1', -⟩ | ⟨h1', h2'⟩
        · rw [h1']; exact hc
        · rw [h1']
          rcases hc with ⟨hc1, -⟩ | ⟨hc1, hc2⟩
          · exact absurd (by rw [hl'j j hji]; exact hc1) (h2'.2 j)
          · exact Or.inl ⟨hc1, Or.inl hc2⟩

/-- **The re-entry into all S**: the new record is the current configuration. -/
theorem inv_rebase {g : GS n} {R : Rd n} (hI : Inv g R) {i : Fin n} {τ : ℝ} {cf : Snap n}
    (hph : g.ph i = .looked τ cf) (L : Lt) (hLc : L.2 = (g.lt i).2)
    (hES : modeOf g.lt = .ES) (hS : modeOf (Function.update g.lt i L) = .S) :
    Inv { g with lt := Function.update g.lt i L,
                 ph := Function.update g.ph i (.moving (g.pos i)) } (rebase g R) := by
  have hall := modeOf_S_iff.1 hS
  have hnoM : ∀ j, (g.lt j).1 ≠ pM := by have := hI.ph_ok; rw [hES] at this; exact this.2
  refine ⟨by rw [hS]; exact hall, fun _ => rfl, fun h => absurd hS h, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j hj; exact absurd hj (Set.notMem_empty j)
  · intro j
    simp only [rebase, Set.mem_empty_iff_false, if_false]
    by_cases hji : j = i
    · subst hji; simp [hLc]
    · simp [Function.update_of_ne hji]
  · intro j _; rfl
  · intro j hj; exact absurd hj (Set.notMem_empty j)
  · intro j hj; exact absurd hj (Set.notMem_empty j)
  · intro j z h
    by_cases hji : j = i
    · subst hji; simp only [Function.update_self, GPh.moving.injEq] at h; exact Or.inl h.symm
    · simp only [Function.update_of_ne hji] at h
      rcases hI.mov j z h with h1 | ⟨-, -, h3⟩
      · exact Or.inl h1
      · exact absurd h3 (hnoM j)
  · intro j τ' cf' h
    have hji : j ≠ i := by rintro rfl; simp at h
    simp only [Function.update_of_ne hji] at h ⊢
    obtain ⟨hcf, hFH⟩ := hI.snap j τ' cf' h
    refine ⟨hcf, ?_⟩
    rcases hFH with ⟨-, -, -, h4⟩ | ⟨h1, h2, h3⟩
    · rw [hES] at h4; rcases h4 with h4 | h4 <;> cases h4
    · refine Or.inr ⟨h1, by simp only [Function.update_of_ne hji]; exact h2, ?_⟩
      have hj : (g.lt j).1 = pS := by have := hall j; rwa [Function.update_of_ne hji] at this
      show wOk (modeOf (Function.update g.lt i L)) (Function.update g.lt i L j).1 _
      rw [hS, Function.update_of_ne hji]
      rw [hES] at h3
      rcases h3 with ⟨hc, -⟩ | ⟨hc, hw⟩
      · rw [hj] at hc; exact absurd hc pS_ne_pE
      · exact ⟨hc, hw⟩

theorem upd_ph_i {lt : Fin n → Lt} {i : Fin n} {L : Lt} : (Function.update lt i L i).1 = L.1 := by
  simp

theorem upd_ph_j {lt : Fin n → Lt} {i j : Fin n} {L : Lt} (h : j ≠ i) :
    (Function.update lt i L j).1 = (lt j).1 := by
  simp [Function.update_of_ne h]

/-- **The invariant is kept by a *Compute*.** -/
theorem inv_compute {g : GS n} {R : Rd n} (hI : Inv g R) (tr : Fin n → ℝ) (i : Fin n) :
    Inv (gstep g tr (.compute i)) (nextR g R (.compute i)) := by
  by_cases hl : ∃ τ cf, g.ph i = .looked τ cf
  · obtain ⟨τ, cf, hph⟩ := hl
    rw [gstep_compute hph, nextR_compute hph]
    obtain ⟨hcf, hFH⟩ := hI.snap i τ cf hph
    by_cases hex : Fresh g R i cf ∧ En (baseC R) i
    · rw [if_pos hex]; exact inv_exec hI hph hex.1 hex.2
    · rw [if_neg hex]
      have hH : Harmless g i cf :=
        hFH.elim (fun hF => fresh_not_en_harmless hF hcf (fun he => hex ⟨hF, he⟩)) id
      obtain ⟨hdest, hcol, hw⟩ := hH
      have htgt : stopPoint (cf i).1 (simOut cf i).2 τ 1 = g.pos i := by
        rw [hdest, hcf]; exact stopPoint_self' _ _
      rw [htgt]
      generalize hLdef : (simOut cf i).1 = L at hcol hw ⊢
      have hLc : L.2 = (g.lt i).2 := hcol
      have hp := hI.ph_ok
      by_cases hwc : L.1 = (g.lt i).1
      · have hLeq : L = g.lt i := Prod.ext hwc hLc
        have hupd : Function.update g.lt i L = g.lt := by
          rw [hLeq]; exact Function.update_eq_self _ _
        rw [if_neg (by rw [hupd]; rintro ⟨h1, h2⟩; rw [h1] at h2; cases h2), hupd]
        exact inv_noop hI hph
      · rcases hm : modeOf g.lt with _ | _ | _ | _ <;> rw [hm] at hw hp
        · exact absurd (hw.2.trans hw.1.symm) hwc
        · -- MS: an S robot turns M
          have hLM : L.1 = pM := by
            rcases hw with ⟨hc, h | h⟩ | ⟨hc, h⟩
            · exact absurd (h.trans hc.symm) hwc
            · exact h
            · exact absurd (h.trans hc.symm) hwc
          rw [if_neg (by rintro ⟨h, -⟩; cases h)]
          have hnoE : ∀ j, (g.lt j).1 ≠ pE := hp.2.2
          have hmode : (modeOf (Function.update g.lt i L) = .MS ∧
                phOk .MS (Function.update g.lt i L)) ∨
              (modeOf (Function.update g.lt i L) = .ME ∧ phOk .ME (Function.update g.lt i L)) := by
            by_cases hS' : ∃ j, (Function.update g.lt i L j).1 = pS
            · left
              refine ⟨modeOf_MS ⟨i, by rw [upd_ph_i, hLM]⟩ hS', ⟨i, by rw [upd_ph_i, hLM]⟩, hS',
                fun j => ?_⟩
              by_cases hji : j = i
              · rw [hji, upd_ph_i, hLM]; exact pM_ne_pE
              · rw [upd_ph_j hji]; exact hnoE j
            · push_neg at hS'
              exact Or.inr ⟨modeOf_ME ⟨i, by rw [upd_ph_i, hLM]⟩ hS', ⟨i, by rw [upd_ph_i, hLM]⟩, hS'⟩
          apply inv_recolor hI hph L hLc
          · rcases hmode with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1] <;> exact h2
          · intro h; have := (modeOf_S_iff.1 h) i; rw [upd_ph_i, hLM] at this
            exact pS_ne_pM this.symm
          · rw [hm]; intro h; cases h
          · intro j hji w hwj
            rw [hm] at hwj
            rcases hmode with ⟨h1, -⟩ | ⟨h1, h2⟩
            · rw [h1]; exact hwj
            · rw [h1]
              rcases hwj with ⟨hc, -⟩ | ⟨hc, hw'⟩
              · exact absurd (by rw [upd_ph_j hji]; exact hc) (h2.2 j)
              · exact Or.inl ⟨hc, Or.inl hw'⟩
          · intro j hji hj _
            exact Or.inr (modeOf_MS ⟨i, by rw [upd_ph_i, hLM]⟩ ⟨j, by rw [upd_ph_j hji]; exact hj⟩)
        · -- ME: an M robot turns E
          have hLE : L.1 = pE := by
            rcases hw with ⟨hc, h | h⟩ | ⟨hc, h⟩
            · exact absurd (h.trans hc.symm) hwc
            · exact h
            · exact absurd (h.trans hc.symm) hwc
          rw [if_neg (by rintro ⟨h, -⟩; cases h)]
          have hnoS : ∀ j, (g.lt j).1 ≠ pS := hp.2
          have hnoS' : ∀ j, (Function.update g.lt i L j).1 ≠ pS := by
            intro j
            by_cases hji : j = i
            · rw [hji, upd_ph_i, hLE]; exact pS_ne_pE.symm
            · rw [upd_ph_j hji]; exact hnoS j
          have hmode : (modeOf (Function.update g.lt i L) = .ME ∧
                phOk .ME (Function.update g.lt i L)) ∨
              (modeOf (Function.update g.lt i L) = .ES ∧ phOk .ES (Function.update g.lt i L)) := by
            by_cases hM' : ∃ j, (Function.update g.lt i L j).1 = pM
            · exact Or.inl ⟨modeOf_ME hM' hnoS', hM', hnoS'⟩
            · push_neg at hM'
              exact Or.inr ⟨modeOf_ES ⟨i, by rw [upd_ph_i, hLE]⟩ hM', ⟨i, by rw [upd_ph_i, hLE]⟩, hM'⟩
          apply inv_recolor hI hph L hLc
          · rcases hmode with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1] <;> exact h2
          · intro h; exact hnoS' i ((modeOf_S_iff.1 h) i)
          · rw [hm]; intro h; cases h
          · intro j hji w hwj
            rw [hm] at hwj
            rcases hmode with ⟨h1, -⟩ | ⟨h1, h2⟩
            · rw [h1]; exact hwj
            · rw [h1]
              rcases hwj with ⟨hc, -⟩ | ⟨hc, hw'⟩
              · exact absurd (by rw [upd_ph_j hji]; exact hc) (h2.2 j)
              · exact Or.inl ⟨hc, Or.inl hw'⟩
          · intro j _ _ h; rw [hm] at h; rcases h with h | h <;> cases h
        · -- ES: an E robot turns S
          have hLS : L.1 = pS := by
            rcases hw with ⟨hc, h | h⟩ | ⟨hc, h⟩
            · exact absurd (h.trans hc.symm) hwc
            · exact h
            · exact absurd (h.trans hc.symm) hwc
          have hnoM : ∀ j, (g.lt j).1 ≠ pM := hp.2
          by_cases hS' : modeOf (Function.update g.lt i L) = .S
          · rw [if_pos ⟨rfl, hS'⟩]; exact inv_rebase hI hph L hLc hm hS'
          · rw [if_neg (fun h => hS' h.2)]
            have hnoM' : ∀ j, (Function.update g.lt i L j).1 ≠ pM := by
              intro j
              by_cases hji : j = i
              · rw [hji, upd_ph_i, hLS]; exact pS_ne_pM
              · rw [upd_ph_j hji]; exact hnoM j
            have hE' : ∃ j, (Function.update g.lt i L j).1 = pE := by
              by_contra hno
              push_neg at hno
              apply hS'
              apply modeOf_S
              intro j
              rcases ph_cases (Function.update g.lt i L j).1 with h | h | h
              · exact h
              · exact absurd h (hnoM' j)
              · exact absurd h (hno j)
            have hES' := modeOf_ES hE' hnoM'
            apply inv_recolor hI hph L hLc
            · rw [hES']; exact ⟨hE', hnoM'⟩
            · exact hS'
            · rw [hm]; intro h; cases h
            · intro j _ w hwj; rw [hES']; rw [hm] at hwj; exact hwj
            · intro j _ _ h; rw [hm] at h; rcases h with h | h <;> cases h
  · push_neg at hl
    rw [gstep_compute_not hl, nextR_compute_not hl]; exact hI

/-- **The invariant is kept by every event.** -/
theorem inv_step {g : GS n} {R : Rd n} (hI : Inv g R) (tr : Fin n → ℝ) (e : Ev n P) :
    Inv (gstep g tr e) (nextR g R e) := by
  cases e with
  | idle => exact hI
  | look i => exact inv_look hI tr i
  | compute i => exact inv_compute hI tr i
  | progress i q => exact inv_progress hI tr i q
  | arrive i => exact inv_arrive hI tr i

/-! ## One robot's phase and light across an event -/

theorem gstep_ph_idle {g : GS n} {tr : Fin n → ℝ} {e : Ev n P} {j : Fin n}
    (h : g.ph j = .idle) :
    (gstep g tr e).ph j = .idle ∨ (e = .look j ∧ (gstep g tr e).ph j = .looked (tr j) (cur g)) := by
  cases e with
  | idle => exact Or.inl h
  | look i =>
    by_cases hij : i = j
    · subst hij; right; refine ⟨rfl, ?_⟩; simp [gstep, h]
    · left; cases hp : g.ph i <;> simp [gstep, hp, Function.update_of_ne (Ne.symm hij), h]
  | compute i =>
    by_cases hij : i = j
    · subst hij; left; simp [gstep, h]
    · left; cases hp : g.ph i <;> simp [gstep, hp, Function.update_of_ne (Ne.symm hij), h]
  | progress i q =>
    left; cases hp : g.ph i <;> simp [gstep, hp, h] <;> split_ifs <;> simp [h]
  | arrive i =>
    by_cases hij : i = j
    · subst hij; left; simp [gstep, h]
    · left; cases hp : g.ph i <;> simp [gstep, hp, Function.update_of_ne (Ne.symm hij), h]

theorem gstep_ph_looked {g : GS n} {tr : Fin n → ℝ} {e : Ev n P} {j : Fin n} {τ : ℝ}
    {cf : Snap n} (h : g.ph j = .looked τ cf) :
    (gstep g tr e).ph j = .looked τ cf ∨ e = .compute j := by
  cases e with
  | idle => exact Or.inl h
  | look i =>
    left
    by_cases hij : i = j
    · subst hij; simp [gstep, h]
    · cases hp : g.ph i <;> simp [gstep, hp, Function.update_of_ne (Ne.symm hij), h]
  | compute i =>
    by_cases hij : i = j
    · subst hij; right; rfl
    · left; cases hp : g.ph i <;> simp [gstep, hp, Function.update_of_ne (Ne.symm hij), h]
  | progress i q =>
    left; cases hp : g.ph i <;> simp [gstep, hp, h] <;> split_ifs <;> simp [h]
  | arrive i =>
    left
    by_cases hij : i = j
    · subst hij; simp [gstep, h]
    · cases hp : g.ph i <;> simp [gstep, hp, Function.update_of_ne (Ne.symm hij), h]

theorem gstep_lt {g : GS n} {tr : Fin n → ℝ} {e : Ev n P} (j : Fin n) :
    (gstep g tr e).lt j = g.lt j ∨ ∃ τ cf, e = .compute j ∧ g.ph j = .looked τ cf ∧
      (gstep g tr e).lt j = (simOut cf j).1 := by
  cases e with
  | idle => exact Or.inl rfl
  | look i => left; cases hp : g.ph i <;> simp [gstep, hp]
  | compute i =>
    by_cases hij : i = j
    · subst hij
      cases hp : g.ph i with
      | looked τ cf => right; exact ⟨τ, cf, rfl, rfl, by simp [gstep, hp]⟩
      | idle => left; simp [gstep, hp]
      | moving y => left; simp [gstep, hp]
    · left; cases hp : g.ph i <;> simp [gstep, hp, Function.update_of_ne (Ne.symm hij)]
  | progress i q => left; cases hp : g.ph i <;> simp [gstep, hp] <;> split_ifs <;> rfl
  | arrive i => left; cases hp : g.ph i <;> simp [gstep, hp]

theorem gstep_arrive_idle {g : GS n} {tr : Fin n → ℝ} {j : Fin n} {y : P}
    (h : g.ph j = .moving y) : (gstep g tr (.arrive j)).ph j = .idle := by
  simp [gstep, h]

theorem gstep_compute_lt {g : GS n} {tr : Fin n → ℝ} {j : Fin n} {τ : ℝ} {cf : Snap n}
    (h : g.ph j = .looked τ cf) : (gstep g tr (.compute j)).lt j = (simOut cf j).1 := by
  simp [gstep, h]

/-- The phase a fresh snapshot writes: S or M. -/
theorem fresh_phase {g : GS n} {R : Rd n} {j : Fin n} {cf : Snap n} (hF : Fresh g R j cf) :
    (simOut cf j).1.1 = pS ∨ (simOut cf j).1.1 = pM := by
  obtain ⟨rfl, -, -, -⟩ := hF
  rw [simOut_allS (fun _ => rfl)]
  split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl

/-! ## Runs -/

section Run

variable (g : ℕ → GS n) (tr : ℕ → Fin n → ℝ) (ev : ℕ → Ev n P)

/-- The round records along a run. -/
noncomputable def recR (R₀ : Rd n) : ℕ → Rd n
  | 0 => R₀
  | t + 1 => nextR (g t) (recR R₀ t) (ev t)

variable {g tr ev}

/-- The hypotheses on a run of the global abstraction. -/
structure IsRun (g : ℕ → GS n) (tr : ℕ → Fin n → ℝ) (ev : ℕ → Ev n P) (R₀ : Rd n) : Prop where
  step : ∀ t, g (t + 1) = gstep (g t) (tr t) (ev t)
  fair : ∀ i T, ∃ t ≥ T, ev t = .arrive i ∧ ∃ y, (g t).ph i = .moving y
  inv0 : Inv (g 0) R₀

variable {R₀ : Rd n} (hR : IsRun g tr ev R₀)
include hR

theorem inv_all : ∀ t, Inv (g t) (recR g ev R₀ t) := by
  intro t
  induction t with
  | zero => exact hR.inv0
  | succ t ih => rw [hR.step]; exact inv_step ih (tr t) (ev t)

/-- Between a waiting and a moving time, the robot looked and then computed on that snapshot. -/
theorem compute_after {i : Fin n} {τ : ℝ} {cf : Snap n} {y : P} :
    ∀ k s, (g s).ph i = .looked τ cf → (g (s + k)).ph i = .moving y →
      ∃ c, s ≤ c ∧ c < s + k ∧ (g c).ph i = .looked τ cf ∧ ev c = .compute i := by
  intro k
  induction k with
  | zero => intro s hs hb; rw [Nat.add_zero, hs] at hb; cases hb
  | succ k ih =>
    intro s hs hb
    rcases gstep_ph_looked (tr := tr s) (e := ev s) hs with h | h
    · rw [← hR.step] at h
      obtain ⟨c, h1, h2, h3, h4⟩ := ih (s + 1) h (by rw [show s + 1 + k = s + (k + 1) by ring]; exact hb)
      exact ⟨c, by omega, by omega, h3, h4⟩
    · exact ⟨s, le_rfl, by omega, hs, h⟩

theorem look_then_compute {i : Fin n} {y : P} :
    ∀ k a, (g a).ph i = .idle → (g (a + k)).ph i = .moving y →
      ∃ l c, a ≤ l ∧ l < c ∧ (g c).ph i = .looked (tr l i) (cur (g l)) ∧ ev c = .compute i := by
  intro k
  induction k with
  | zero => intro a ha hb; rw [Nat.add_zero, ha] at hb; cases hb
  | succ k ih =>
    intro a ha hb
    rcases gstep_ph_idle (tr := tr a) (e := ev a) ha with h | ⟨-, h⟩
    · rw [← hR.step] at h
      obtain ⟨l, c, h1, h2, h3, h4⟩ :=
        ih (a + 1) h (by rw [show a + 1 + k = a + (k + 1) by ring]; exact hb)
      exact ⟨l, c, by omega, h2, h3, h4⟩
    · rw [← hR.step] at h
      obtain ⟨c, h1, h2, h3, h4⟩ := compute_after hR k (a + 1) h
        (by rw [show a + 1 + k = a + (k + 1) by ring]; exact hb)
      exact ⟨a, c, le_rfl, by omega, h3, h4⟩

/-- **Every robot keeps looking and computing**: after any time, it looks and then computes on
that snapshot. -/
theorem activity (i : Fin n) (T : ℕ) :
    ∃ l c, T ≤ l ∧ l < c ∧ (g c).ph i = .looked (tr l i) (cur (g l)) ∧ ev c = .compute i := by
  obtain ⟨t₁, ht₁, he₁, y₁, hy₁⟩ := hR.fair i T
  have hidle : (g (t₁ + 1)).ph i = .idle := by rw [hR.step, he₁]; exact gstep_arrive_idle hy₁
  obtain ⟨t₂, ht₂, -, y₂, hy₂⟩ := hR.fair i (t₁ + 1)
  obtain ⟨l, c, h1, h2, h3, h4⟩ := look_then_compute hR (t₂ - (t₁ + 1)) (t₁ + 1) hidle
    (by rw [show t₁ + 1 + (t₂ - (t₁ + 1)) = t₂ by omega]; exact hy₂)
  exact ⟨l, c, by omega, h2, h3, h4⟩

/-- The light after a *Compute*. -/
theorem light_after {i : Fin n} {c : ℕ} {τ : ℝ} {cf : Snap n} (h1 : (g c).ph i = .looked τ cf)
    (h2 : ev c = .compute i) : (g (c + 1)).lt i = (simOut cf i).1 := by
  rw [hR.step, h2]; exact gstep_compute_lt h1

/-- The phase written at time `t` by the robot `j` (if it computes), with its justification. -/
theorem phase_step (t : ℕ) (j : Fin n) :
    ((g (t + 1)).lt j).1 = ((g t).lt j).1 ∨
      ∃ τ cf, (g t).ph j = .looked τ cf ∧ ((g (t + 1)).lt j).1 = (simOut cf j).1.1 ∧
        (Fresh (g t) (recR g ev R₀ t) j cf ∨ Harmless (g t) j cf) := by
  rcases gstep_lt (g := g t) (tr := tr t) (e := ev t) j with h | ⟨τ, cf, -, hph, h⟩
  · left; rw [hR.step, h]
  · right
    refine ⟨τ, cf, hph, by rw [hR.step, h], ((inv_all hR t).snap j τ cf hph).2⟩

/-! ## Mode transitions -/

theorem mode_MS (t : ℕ) (hm : modeOf (g t).lt = .MS) :
    modeOf (g (t + 1)).lt = .MS ∨ modeOf (g (t + 1)).lt = .ME := by
  have hp := (inv_all hR t).ph_ok
  rw [hm] at hp
  obtain ⟨⟨k, hk⟩, -, hE⟩ := hp
  have hw : ∀ j, ((g (t + 1)).lt j).1 ≠ pE ∧ (((g t).lt j).1 = pM → ((g (t + 1)).lt j).1 = pM) := by
    intro j
    rcases phase_step hR t j with h | ⟨τ, cf, -, h, hFH⟩
    · rw [h]; exact ⟨hE j, id⟩
    · rw [h]
      rcases hFH with hF | ⟨-, -, hwk⟩
      · refine ⟨?_, fun hc => absurd (hF.2.1.symm.trans hc) pS_ne_pM⟩
        rcases fresh_phase hF with h' | h' <;> rw [h']
        · exact pS_ne_pE
        · exact pM_ne_pE
      · rw [hm] at hwk
        rcases hwk with ⟨hc, h' | h'⟩ | ⟨hc, h'⟩
        · exact ⟨by rw [h']; exact pS_ne_pE, fun hc' => absurd (hc.symm.trans hc') pS_ne_pM⟩
        · exact ⟨by rw [h']; exact pM_ne_pE, fun _ => h'⟩
        · exact ⟨by rw [h']; exact pM_ne_pE, fun _ => h'⟩
  have hM : ∃ j, ((g (t + 1)).lt j).1 = pM := ⟨k, (hw k).2 hk⟩
  by_cases hS : ∃ j, ((g (t + 1)).lt j).1 = pS
  · exact Or.inl (modeOf_MS hM hS)
  · push_neg at hS; exact Or.inr (modeOf_ME hM hS)

theorem mode_ME (t : ℕ) (hm : modeOf (g t).lt = .ME) :
    modeOf (g (t + 1)).lt = .ME ∨ modeOf (g (t + 1)).lt = .ES := by
  have hp := (inv_all hR t).ph_ok
  rw [hm] at hp
  obtain ⟨⟨k, hk⟩, hS⟩ := hp
  have hw : ∀ j, ((g (t + 1)).lt j).1 ≠ pS := by
    intro j
    rcases phase_step hR t j with h | ⟨τ, cf, -, h, hFH⟩
    · rw [h]; exact hS j
    · rw [h]
      rcases hFH with hF | ⟨-, -, hwk⟩
      · have h4 := hF.2.2.2; rw [hm] at h4; rcases h4 with h' | h' <;> cases h'
      · rw [hm] at hwk
        rcases hwk with ⟨-, h' | h'⟩ | ⟨-, h'⟩ <;> rw [h']
        · exact pS_ne_pM.symm
        · exact pS_ne_pE.symm
        · exact pS_ne_pE.symm
  by_cases hM : ∃ j, ((g (t + 1)).lt j).1 = pM
  · exact Or.inl (modeOf_ME hM hw)
  · push_neg at hM
    right
    have hE : ∃ j, ((g (t + 1)).lt j).1 = pE := by
      refine ⟨k, ?_⟩
      rcases ph_cases ((g (t + 1)).lt k).1 with h | h | h
      · exact absurd h (hw k)
      · exact absurd h (hM k)
      · exact h
    exact modeOf_ES hE hM

theorem mode_ES (t : ℕ) (hm : modeOf (g t).lt = .ES) :
    modeOf (g (t + 1)).lt = .ES ∨ modeOf (g (t + 1)).lt = .S := by
  have hp := (inv_all hR t).ph_ok
  rw [hm] at hp
  obtain ⟨-, hM⟩ := hp
  have hw : ∀ j, ((g (t + 1)).lt j).1 ≠ pM := by
    intro j
    rcases phase_step hR t j with h | ⟨τ, cf, -, h, hFH⟩
    · rw [h]; exact hM j
    · rw [h]
      rcases hFH with hF | ⟨-, -, hwk⟩
      · have h4 := hF.2.2.2; rw [hm] at h4; rcases h4 with h' | h' <;> cases h'
      · rw [hm] at hwk
        rcases hwk with ⟨-, h' | h'⟩ | ⟨-, h'⟩ <;> rw [h']
        · exact pM_ne_pE.symm
        · exact pS_ne_pM
        · exact pS_ne_pM
  by_cases hE : ∃ j, ((g (t + 1)).lt j).1 = pE
  · exact Or.inl (modeOf_ES hE hw)
  · push_neg at hE
    right
    apply modeOf_S
    intro j
    rcases ph_cases ((g (t + 1)).lt j).1 with h | h | h
    · exact h
    · exact absurd h (hw j)
    · exact absurd h (hE j)

theorem mode_S (t : ℕ) (hm : modeOf (g t).lt = .S) : modeOf (g (t + 1)).lt ≠ .ES := by
  have hp := (inv_all hR t).ph_ok
  rw [hm] at hp
  have hw : ∀ j, ((g (t + 1)).lt j).1 ≠ pE := by
    intro j
    rcases phase_step hR t j with h | ⟨τ, cf, -, h, hFH⟩
    · rw [h, hp j]; exact pS_ne_pE
    · rw [h]
      rcases hFH with hF | ⟨-, -, hwk⟩
      · rcases fresh_phase hF with h' | h' <;> rw [h']
        · exact pS_ne_pE
        · exact pM_ne_pE
      · rw [hm] at hwk; rw [hwk.2]; exact pS_ne_pE
  intro hES
  have := (inv_all hR (t + 1)).ph_ok
  rw [hES] at this
  obtain ⟨⟨j, hj⟩, -⟩ := this
  exact hw j hj

/-! ## Every mode ends -/

theorem persist_MS (t : ℕ) (j : Fin n) (hm : modeOf (g t).lt = .MS) (hc : ((g t).lt j).1 ≠ pS) :
    ((g (t + 1)).lt j).1 ≠ pS := by
  rcases phase_step hR t j with h | ⟨τ, cf, -, h, hFH⟩
  · rw [h]; exact hc
  · rw [h]
    rcases hFH with hF | ⟨-, -, hwk⟩
    · exact absurd hF.2.1 hc
    · rw [hm] at hwk
      rcases hwk with ⟨hc', -⟩ | ⟨-, h'⟩
      · exact absurd hc' hc
      · rw [h']; exact pS_ne_pM.symm

theorem persist_ME (t : ℕ) (j : Fin n) (hm : modeOf (g t).lt = .ME) (hc : ((g t).lt j).1 ≠ pM) :
    ((g (t + 1)).lt j).1 ≠ pM := by
  rcases phase_step hR t j with h | ⟨τ, cf, -, h, hFH⟩
  · rw [h]; exact hc
  · rw [h]
    rcases hFH with hF | ⟨-, -, hwk⟩
    · have h4 := hF.2.2.2; rw [hm] at h4; rcases h4 with h' | h' <;> cases h'
    · rw [hm] at hwk
      rcases hwk with ⟨hc', -⟩ | ⟨-, h'⟩
      · exact absurd hc' hc
      · rw [h']; exact pM_ne_pE.symm

theorem persist_ES (t : ℕ) (j : Fin n) (hm : modeOf (g t).lt = .ES) (hc : ((g t).lt j).1 ≠ pE) :
    ((g (t + 1)).lt j).1 ≠ pE := by
  rcases phase_step hR t j with h | ⟨τ, cf, -, h, hFH⟩
  · rw [h]; exact hc
  · rw [h]
    rcases hFH with hF | ⟨-, -, hwk⟩
    · have h4 := hF.2.2.2; rw [hm] at h4; rcases h4 with h' | h' <;> cases h'
    · rw [hm] at hwk
      rcases hwk with ⟨hc', -⟩ | ⟨-, h'⟩
      · exact absurd hc' hc
      · rw [h']; exact pS_ne_pE

/-- A property of one robot that, once it holds in a mode, keeps holding while the mode lasts,
and that every robot reaches: then the mode cannot last for ever if the mode requires a robot
without it. -/
theorem mode_ends_aux (m : Md) (Q : Fin 3 → Prop) (t : ℕ)
    (hforever : ∀ s ≥ t, modeOf (g s).lt = m)
    (hpersist : ∀ s j, modeOf (g s).lt = m → Q ((g s).lt j).1 → Q ((g (s + 1)).lt j).1)
    (hreach : ∀ j, ∃ s ≥ t, Q ((g s).lt j).1)
    (hneed : ∀ s, modeOf (g s).lt = m → ∃ j, ¬ Q ((g s).lt j).1) : False := by
  choose T hT hQ using hreach
  have hkeep : ∀ j, ∀ s ≥ T j, Q ((g s).lt j).1 := by
    intro j s hs
    induction s, hs using Nat.le_induction with
    | base => exact hQ j
    | succ s hs ih => exact hpersist s j (hforever s (by have := hT j; omega)) ih
  let U := t + Finset.univ.sup T
  obtain ⟨j, hj⟩ := hneed U (hforever U (by omega))
  exact hj (hkeep j U (by have := Finset.le_sup (f := T) (Finset.mem_univ j); omega))

theorem MS_ends (t : ℕ) : ¬ ∀ s ≥ t, modeOf (g s).lt = .MS := by
  intro hf
  refine mode_ends_aux hR .MS (fun k => k ≠ pS) t hf (fun s j hm h => persist_MS hR s j hm h)
    (fun j => ?_) (fun s hm => ?_)
  · obtain ⟨l, c, hl, hlc, hph, hev⟩ := activity hR j t
    refine ⟨c + 1, by omega, ?_⟩
    rw [light_after hR hph hev]
    have hp := (inv_all hR l).ph_ok
    rw [hf l hl] at hp
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩, hE⟩ := hp
    rw [simOut_SM (cf := cur (g l)) ⟨b, hb⟩ ⟨a, ha⟩ (by rintro ⟨k, hk⟩; exact hE k hk)]
    exact pS_ne_pM.symm
  · have hp := (inv_all hR s).ph_ok
    rw [hm] at hp
    obtain ⟨-, ⟨b, hb⟩, -⟩ := hp
    exact ⟨b, fun h => h hb⟩

theorem ME_ends (t : ℕ) : ¬ ∀ s ≥ t, modeOf (g s).lt = .ME := by
  intro hf
  refine mode_ends_aux hR .ME (fun k => k ≠ pM) t hf (fun s j hm h => persist_ME hR s j hm h)
    (fun j => ?_) (fun s hm => ?_)
  · obtain ⟨l, c, hl, hlc, hph, hev⟩ := activity hR j t
    refine ⟨c + 1, by omega, ?_⟩
    rw [light_after hR hph hev]
    have hp := (inv_all hR l).ph_ok
    rw [hf l hl] at hp
    obtain ⟨⟨a, ha⟩, hS⟩ := hp
    rw [simOut_ME (cf := cur (g l)) (by rintro ⟨k, hk⟩; exact hS k hk) ⟨a, ha⟩]
    exact pM_ne_pE.symm
  · have hp := (inv_all hR s).ph_ok
    rw [hm] at hp
    obtain ⟨⟨a, ha⟩, -⟩ := hp
    exact ⟨a, fun h => h ha⟩

theorem ES_ends (t : ℕ) : ¬ ∀ s ≥ t, modeOf (g s).lt = .ES := by
  intro hf
  refine mode_ends_aux hR .ES (fun k => k ≠ pE) t hf (fun s j hm h => persist_ES hR s j hm h)
    (fun j => ?_) (fun s hm => ?_)
  · obtain ⟨l, c, hl, hlc, hph, hev⟩ := activity hR j t
    refine ⟨c + 1, by omega, ?_⟩
    rw [light_after hR hph hev]
    have hp := (inv_all hR l).ph_ok
    rw [hf l hl] at hp
    obtain ⟨⟨a, ha⟩, hM⟩ := hp
    rw [simOut_ES (cf := cur (g l)) (by rintro ⟨k, hk⟩; exact hM k hk) ⟨a, ha⟩]
    exact pS_ne_pE
  · have hp := (inv_all hR s).ph_ok
    rw [hm] at hp
    obtain ⟨⟨a, ha⟩, -⟩ := hp
    exact ⟨a, fun h => h ha⟩

/-! ## The round record along the run -/

theorem recR_step (t : ℕ) :
    baseC (recR g ev R₀ (t + 1)) = baseC (recR g ev R₀ t) ∨
      (modeOf (g t).lt = .ES ∧ modeOf (g (t + 1)).lt = .S ∧
        recR g ev R₀ (t + 1) = rebase (g t) (recR g ev R₀ t)) := by
  show baseC (nextR (g t) (recR g ev R₀ t) (ev t)) = _ ∨ (_ ∧ _ ∧ nextR (g t) _ (ev t) = _)
  cases he : ev t with
  | compute i =>
    by_cases hl : ∃ τ cf, (g t).ph i = .looked τ cf
    · obtain ⟨τ, cf, hph⟩ := hl
      rw [nextR_compute hph]
      split_ifs with h1 h2
      · exact Or.inl rfl
      · right
        refine ⟨h2.1, ?_, rfl⟩
        rw [hR.step, he, gstep_compute hph]; exact h2.2
      · exact Or.inl rfl
    · push_neg at hl; rw [nextR_compute_not hl]; exact Or.inl rfl
  | _ => exact Or.inl rfl

/-- In all S the record does not change. -/
theorem recR_S (t : ℕ) (h1 : modeOf (g t).lt = .S) (h2 : modeOf (g (t + 1)).lt = .S) :
    recR g ev R₀ (t + 1) = recR g ev R₀ t := by
  show nextR (g t) (recR g ev R₀ t) (ev t) = _
  cases he : ev t with
  | compute i =>
    by_cases hl : ∃ τ cf, (g t).ph i = .looked τ cf
    · obtain ⟨τ, cf, hph⟩ := hl
      rw [nextR_compute hph]
      split_ifs with hx hy
      · exfalso
        have hlt : (g (t + 1)).lt i = (simOut cf i).1 := by rw [hR.step, he]; exact gstep_compute_lt hph
        obtain ⟨rfl, -, -, -⟩ := hx.1
        rw [simOut_allS (fun _ => rfl), strip_baseS, if_pos hx.2] at hlt
        have := (modeOf_S_iff.1 h2) i
        rw [hlt] at this
        exact pS_ne_pM this.symm
      · rw [h1] at hy; cases hy.1
      · rfl
    · push_neg at hl; rw [nextR_compute_not hl]
  | _ => rfl

theorem lt_unchanged (t : ℕ) (h : ∀ j, ev t ≠ .compute j) : (g (t + 1)).lt = (g t).lt := by
  funext j
  rcases gstep_lt (g := g t) (tr := tr t) (e := ev t) j with h' | ⟨τ, cf, he, -, -⟩
  · rw [hR.step, h']
  · exact absurd he (h j)

/-- A re-entry into all S is a rebase. -/
theorem recR_rebase (t : ℕ) (h1 : modeOf (g t).lt = .ES) (h2 : modeOf (g (t + 1)).lt = .S) :
    recR g ev R₀ (t + 1) = rebase (g t) (recR g ev R₀ t) := by
  show nextR (g t) (recR g ev R₀ t) (ev t) = _
  by_cases hc : ∃ i, ev t = .compute i
  · obtain ⟨i, he⟩ := hc
    rw [he]
    by_cases hl : ∃ τ cf, (g t).ph i = .looked τ cf
    · obtain ⟨τ, cf, hph⟩ := hl
      rw [nextR_compute hph]
      have hlt' : (g (t + 1)).lt = Function.update (g t).lt i (simOut cf i).1 := by
        rw [hR.step, he, gstep_compute hph]
      split_ifs with hx1 hx2
      · exfalso; have h4 := hx1.1.2.2.2; rw [h1] at h4; rcases h4 with h | h <;> cases h
      · rfl
      · exact absurd ⟨h1, by rw [← hlt']; exact h2⟩ hx2
    · push_neg at hl
      exfalso
      have : (g (t + 1)).lt = (g t).lt := by rw [hR.step, he, gstep_compute_not hl]
      rw [this, h1] at h2; cases h2
  · push_neg at hc
    exfalso
    rw [lt_unchanged hR t hc, h1] at h2; cases h2

theorem S_ends (t : ℕ) (hen : ∃ i, En (baseC (recR g ev R₀ t)) i) :
    ¬ ∀ s ≥ t, modeOf (g s).lt = .S := by
  intro hf
  have hconst : ∀ s ≥ t, recR g ev R₀ s = recR g ev R₀ t := by
    intro s hs
    induction s, hs using Nat.le_induction with
    | base => rfl
    | succ s hs ih => rw [recR_S hR s (hf s hs) (hf (s + 1) (by omega)), ih]
  obtain ⟨i, hi⟩ := hen
  obtain ⟨l, c, hl, hlc, hph, hev⟩ := activity hR i t
  have hcur : cur (g l) = baseS (recR g ev R₀ t) := by
    rw [cur_eq_baseS (inv_all hR l) (hf l hl), hconst l hl]
  have hlt := light_after hR hph hev
  rw [hcur, simOut_allS (fun _ => rfl), strip_baseS, if_pos hi] at hlt
  have := (modeOf_S_iff.1 (hf (c + 1) (by omega))) i
  rw [hlt] at this
  exact pS_ne_pM this.symm

omit hR in
/-- The new base of a round is a round of the rule from the old one. -/
theorem rebase_step {g' : GS n} {R : Rd n} (hI : Inv g' R) (hm : modeOf g'.lt = .ES) :
    ∃ τ : Fin n → ℝ, baseC (rebase g' R) = step (baseC R) R.X τ := by
  have hnoM : ∀ j, (g'.lt j).1 ≠ pM := by have := hI.ph_ok; rw [hm] at this; exact this.2
  have hτ : ∀ i, ∃ τ : ℝ, i ∈ R.X → R.y i = stopPoint (R.p i) (rule (baseC R) i).2 τ 1 := by
    intro i
    by_cases hi : i ∈ R.X
    · obtain ⟨-, τ, h⟩ := hI.ex i hi; exact ⟨τ, fun _ => h⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose τ hτ using hτ
  refine ⟨τ, funext fun i => ?_⟩
  simp only [baseC, rebase, step]
  by_cases hi : i ∈ R.X
  · rw [if_pos hi]
    have hpos : g'.pos i = R.y i := by
      rcases hI.pos_y i hi with h | ⟨-, h⟩
      · exact h
      · exact absurd h (hnoM i)
    have hc := hI.col i
    rw [if_pos hi] at hc
    rw [hpos, hτ i hi, hc]
  · rw [if_neg hi]
    have hc := hI.col i
    rw [if_neg hi] at hc
    rw [hI.pos_out i hi, hc]

omit hR in
theorem rebase_unfair {g' : GS n} {R : Rd n} (hI : Inv g' R) (hm : modeOf g'.lt = .ES) :
    R.X.Nonempty ∧ ∀ i ∈ R.X, En (baseC R) i :=
  ⟨hI.x_ne (by rw [hm]; intro h; cases h), fun i hi => (hI.ex i hi).1⟩

theorem good_all (h0 : Good (baseC R₀)) : ∀ t, Good (baseC (recR g ev R₀ t)) := by
  intro t
  induction t with
  | zero => exact h0
  | succ t ih =>
    rcases recR_step hR t with h | ⟨hm, -, h⟩
    · rw [h]; exact ih
    · obtain ⟨τ, hτ⟩ := rebase_step (inv_all hR t) hm
      rw [h, hτ]; exact good_step ih _ τ

/-- **A round always ends** while the base is not gathered. -/
theorem rebase_eventually (hn : 0 < n) (h0 : Good (baseC R₀)) (t : ℕ)
    (hng : ¬ Gathered (baseC (recR g ev R₀ t))) :
    ∃ s ≥ t, modeOf (g s).lt = .ES ∧ modeOf (g (s + 1)).lt = .S := by
  by_contra hno
  push_neg at hno
  -- the base does not change
  have hbase : ∀ s ≥ t, baseC (recR g ev R₀ s) = baseC (recR g ev R₀ t) := by
    intro s hs
    induction s, hs using Nat.le_induction with
    | base => rfl
    | succ s hs ih =>
      rcases recR_step hR s with h | ⟨h1, h2, -⟩
      · rw [h, ih]
      · exact absurd h2 (hno s hs h1)
  -- 1. leave S
  obtain ⟨t₁, ht₁, hm₁⟩ : ∃ t₁ ≥ t, modeOf (g t₁).lt ≠ .S := by
    by_contra hS
    push_neg at hS
    exact S_ends hR t (enabled_of_not_gathered hn (good_all hR h0 t) hng) hS
  -- 2. never S again
  have hnS : ∀ s ≥ t₁, modeOf (g s).lt ≠ .S := by
    intro s hs
    induction s, hs using Nat.le_induction with
    | base => exact hm₁
    | succ s hs ih =>
      intro hS'
      rcases hm : modeOf (g s).lt with _ | _ | _ | _
      · exact ih hm
      · rcases mode_MS hR s hm with h | h <;> rw [hS'] at h <;> cases h
      · rcases mode_ME hR s hm with h | h <;> rw [hS'] at h <;> cases h
      · exact hno s (by omega) hm hS'
  -- 3. reach ME or ES, then stay there
  obtain ⟨t₂, ht₂, hm₂⟩ : ∃ t₂ ≥ t₁, modeOf (g t₂).lt = .ME ∨ modeOf (g t₂).lt = .ES := by
    by_contra hx
    push_neg at hx
    apply MS_ends hR t₁
    intro s hs
    rcases hm : modeOf (g s).lt with _ | _ | _ | _
    · exact absurd hm (hnS s hs)
    · rfl
    · exact absurd hm (hx s hs).1
    · exact absurd hm (hx s hs).2
  have hMEES : ∀ s ≥ t₂, modeOf (g s).lt = .ME ∨ modeOf (g s).lt = .ES := by
    intro s hs
    induction s, hs using Nat.le_induction with
    | base => exact hm₂
    | succ s hs ih =>
      rcases ih with h | h
      · exact mode_ME hR s h
      · rcases mode_ES hR s h with h' | h'
        · exact Or.inr h'
        · exact absurd h' (hnS (s + 1) (by omega))
  -- 4. reach ES, then stay there; it ends: contradiction
  obtain ⟨t₃, ht₃, hm₃⟩ : ∃ t₃ ≥ t₂, modeOf (g t₃).lt = .ES := by
    by_contra hx
    push_neg at hx
    exact ME_ends hR t₂ fun s hs => (hMEES s hs).resolve_right (hx s hs)
  apply ES_ends hR t₃
  intro s hs
  induction s, hs using Nat.le_induction with
  | base => exact hm₃
  | succ s hs ih =>
    rcases mode_ES hR s ih with h | h
    · exact h
    · exact absurd h (hnS (s + 1) (by omega))

/-! ## Gathering -/

omit hR in
/-- The positions follow a gathered base. -/
theorem pos_of_base_gathered {g' : GS n} {R : Rd n} (hI : Inv g' R) {q : P}
    (hq : ∀ i, (baseC R i).1 = q) (i : Fin n) : g'.pos i = q := by
  have hg : Gathered (baseC R) := fun a b => by rw [hq a, hq b]
  have hG : Good (baseC R) := fun a b _ _ => by rw [hq a, hq b]
  by_cases hi : i ∈ R.X
  · have hy : R.y i = q := by
      obtain ⟨-, τ, h⟩ := hI.ex i hi
      rw [h]
      have hd := rule_dest_gathered hg hG i
      have hp : R.p i = q := hq i
      simp only [baseC] at hd
      rw [hd, hp]; exact stopPoint_self' _ _
    have := hI.pos_seg i hi
    rw [hy, show R.p i = q from hq i, segment_same] at this
    exact this
  · rw [hI.pos_out i hi]; exact hq i

/-- **SIM-for-Unfair wrapped around the rule gathers** in every fair run of the global
abstraction that starts from a gathered-free-of-C base. -/
theorem event_gathers (hn : 0 < n) (h0 : Good (baseC R₀)) :
    ∃ T q, ∀ t ≥ T, ∀ i, (g t).pos i = q := by
  let pf : ℕ → ℕ ×ₗ ℕ := fun t => pot (baseC (recR g ev R₀ t))
  -- some base is gathered
  have hex : ∃ t₀, Gathered (baseC (recR g ev R₀ t₀)) := by
    by_contra hno
    push_neg at hno
    have hmono : ∀ t, pf (t + 1) ≤ pf t ∧
        (modeOf (g t).lt = .ES → modeOf (g (t + 1)).lt = .S → pf (t + 1) < pf t) := by
      intro t
      by_cases hc : modeOf (g t).lt = .ES ∧ modeOf (g (t + 1)).lt = .S
      · have h := recR_rebase hR t hc.1 hc.2
        obtain ⟨τ, hτ⟩ := rebase_step (inv_all hR t) hc.1
        obtain ⟨hX, hXe⟩ := rebase_unfair (inv_all hR t) hc.1
        have hd : pf (t + 1) < pf t := by
          simp only [pf]
          rw [h, hτ]; exact pot_drop hn (good_all hR h0 t) (hno t) hX hXe τ
        exact ⟨hd.le, fun _ _ => hd⟩
      · rcases recR_step hR t with h | ⟨h1, h2, -⟩
        · exact ⟨by simp only [pf, h]; exact le_rfl, fun h1 h2 => absurd ⟨h1, h2⟩ hc⟩
        · exact absurd ⟨h1, h2⟩ hc
    have hle : ∀ t s, t ≤ s → pf s ≤ pf t := by
      intro t s hts
      induction s, hts using Nat.le_induction with
      | base => exact le_rfl
      | succ s _ ih => exact (hmono s).1.trans ih
    have hnext : ∀ t, ∃ s, t < s ∧ pf s < pf t := by
      intro t
      obtain ⟨s, hs, h1, h2⟩ := rebase_eventually hR hn h0 t (hno t)
      exact ⟨s + 1, by omega, lt_of_lt_of_le ((hmono s).2 h1 h2) (hle t s hs)⟩
    choose nx hnx1 hnx2 using hnext
    let u : ℕ → ℕ := fun k => Nat.rec 0 (fun _ s => nx s) k
    have hu : ∀ k, pf (u (k + 1)) < pf (u k) := fun k => hnx2 (u k)
    obtain ⟨k, hk⟩ := @WellFounded.not_rel_apply_succ _ (· < ·) (wellFounded_lt (α := ℕ ×ₗ ℕ))
      (fun k => pf (u k))
    exact hk (hu k)
  obtain ⟨t₀, ht₀⟩ := hex
  -- from then on the base keeps its positions
  have hcases : n ≠ 0 := by omega
  let i₀ : Fin n := ⟨0, hn⟩
  let q := (baseC (recR g ev R₀ t₀) i₀).1
  have hbase : ∀ t ≥ t₀, ∀ i, (baseC (recR g ev R₀ t) i).1 = q := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => intro i; exact ht₀ i i₀
    | succ t ht ih =>
      intro i
      rcases recR_step hR t with h | ⟨hm, -, h⟩
      · rw [h]; exact ih i
      · obtain ⟨τ, hτ⟩ := rebase_step (inv_all hR t) hm
        rw [h, hτ, step_pos_of_gathered (fun a b => by rw [ih a, ih b]) (good_all hR h0 t)]
        exact ih i
  exact ⟨t₀, q, fun t ht i => pos_of_base_gathered (inv_all hR t) (hbase t ht) i⟩

end Run

end MobilityMatters.Survey.Gathering.LightsSim
