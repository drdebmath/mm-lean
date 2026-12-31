module

public import MobilityMatters.Survey.Gathering.NakaiTriangle
public import MobilityMatters.Assemble.Plane.EventAbs

@[expose] public section

/-!
# Nakai et al., three robots: the triangle phase in the event runs

`proof/gathering-lights-async.md` §8, step 1.  While the three robots are not on one line, every
snapshot they take is a triangle and their *Compute* is SIM-for-Unfair around ElectOneLDS
(`out4 = simTri`).  This file carries the colour-cycle invariant of `LightsSimEvents` (modes
S → MS → ME → ES, fresh / harmless snapshots, the round record: base triangle, executors, cut
targets) over to the global abstraction `EventAbs` with the rule `out4`; the lights are the cycle
phase only (S, M, E), and the simulated algorithm is `electDest` on the base triangle.
-/

namespace MobilityMatters.Survey.Gathering.Nakai

open Classical MobilityMatters.Plane MobilityMatters.Assemble.PlaneEvents
open MobilityMatters.Survey.Gathering.EventAbs

set_option linter.unusedSectionVars false

abbrev G3 := EventAbs.GS 3 (Fin 3)

/-- The global step of the program. -/
noncomputable abbrev gs (g : G3) (tr : Fin 3 → ℝ) (bit : Fin 3 → Bool) (e : Ev 3 P) : G3 :=
  EventAbs.gstep out4 g tr bit e

theorem cS_ne_cM : cS ≠ cM := by decide
theorem cS_ne_cE : cS ≠ cE := by decide
theorem cM_ne_cE : cM ≠ cE := by decide

theorem col_cases (k : Fin 3) : k = cS ∨ k = cM ∨ k = cE := by
  fin_cases k <;> simp [cS, cM, cE]

/-! ## SIM around ElectOneLDS, case by case -/

theorem out4_tri {cf : Cf} (h : ¬ OnLine cf) (i : Fin 3) (b : Bool) : out4 cf i b = simTri cf i := by
  simp [out4, h]

theorem simTri_allS {cf : Cf} (h : ∀ j, (cf j).2 = cS) (i : Fin 3) :
    simTri cf i = if electDest cf i ≠ (cf i).1 then (cM, electDest cf i)
      else ((cf i).2, (cf i).1) := by
  have hM : ¬ Has cf cM := by rintro ⟨j, hj⟩; rw [h j] at hj; exact cS_ne_cM hj
  have hE : ¬ Has cf cE := by rintro ⟨j, hj⟩; rw [h j] at hj; exact cS_ne_cE hj
  rw [simTri, if_pos ⟨hM, hE⟩]

theorem simTri_SM {cf : Cf} (hS : Has cf cS) (hM : Has cf cM) (hE : ¬ Has cf cE) (i : Fin 3) :
    simTri cf i = (cM, (cf i).1) := by
  rw [simTri, if_neg (fun h => h.1 hM), if_pos ⟨hS, hE⟩]

theorem simTri_ME {cf : Cf} (hS : ¬ Has cf cS) (hM : Has cf cM) (i : Fin 3) :
    simTri cf i = (cE, (cf i).1) := by
  rw [simTri, if_neg (fun h => h.1 hM), if_neg (fun h => hS h.1), if_pos ⟨hS, hM⟩]

theorem simTri_ES {cf : Cf} (hM : ¬ Has cf cM) (hE : Has cf cE) (i : Fin 3) :
    simTri cf i = (cS, (cf i).1) := by
  rw [simTri, if_neg (fun h => h.2 hE), if_neg (fun h => hE.elim fun j hj => h.2 ⟨j, hj⟩),
    if_neg (fun h => hM h.2), if_pos hM]

/-! ## Modes -/

inductive Md where
  | S | MS | ME | ES
  deriving DecidableEq

/-- The mode of the lights. -/
noncomputable def modeOf (lt : Fin 3 → Fin 3) : Md :=
  if ∀ i, lt i = cS then .S
  else if (∃ i, lt i = cM) ∧ (∃ i, lt i = cS) then .MS
  else if ∃ i, lt i = cM then .ME else .ES

def phOk : Md → (Fin 3 → Fin 3) → Prop
  | .S, lt => ∀ i, lt i = cS
  | .MS, lt => (∃ i, lt i = cM) ∧ (∃ i, lt i = cS) ∧ ∀ i, lt i ≠ cE
  | .ME, lt => (∃ i, lt i = cM) ∧ ∀ i, lt i ≠ cS
  | .ES, lt => (∃ i, lt i = cE) ∧ ∀ i, lt i ≠ cM

def wOk : Md → Fin 3 → Fin 3 → Prop
  | .S, c, w => c = cS ∧ w = cS
  | .MS, c, w => (c = cS ∧ (w = cS ∨ w = cM)) ∨ (c = cM ∧ w = cM)
  | .ME, c, w => (c = cM ∧ (w = cM ∨ w = cE)) ∨ (c = cE ∧ w = cE)
  | .ES, c, w => (c = cE ∧ (w = cE ∨ w = cS)) ∨ (c = cS ∧ w = cS)

theorem modeOf_S {lt : Fin 3 → Fin 3} (h : ∀ i, lt i = cS) : modeOf lt = .S := by
  rw [modeOf, if_pos h]

theorem modeOf_MS {lt : Fin 3 → Fin 3} (hM : ∃ i, lt i = cM) (hS : ∃ i, lt i = cS) :
    modeOf lt = .MS := by
  have : ¬ ∀ i, lt i = cS := by
    intro h; obtain ⟨i, hi⟩ := hM; rw [h i] at hi; exact cS_ne_cM hi
  rw [modeOf, if_neg this, if_pos ⟨hM, hS⟩]

theorem modeOf_ME {lt : Fin 3 → Fin 3} (hM : ∃ i, lt i = cM) (hS : ∀ i, lt i ≠ cS) :
    modeOf lt = .ME := by
  have h1 : ¬ ∀ i, lt i = cS := by
    intro h; obtain ⟨i, hi⟩ := hM; rw [h i] at hi; exact cS_ne_cM hi
  have h2 : ¬ ((∃ i, lt i = cM) ∧ (∃ i, lt i = cS)) := by rintro ⟨-, ⟨i, hi⟩⟩; exact hS i hi
  rw [modeOf, if_neg h1, if_neg h2, if_pos hM]

theorem modeOf_ES {lt : Fin 3 → Fin 3} (hE : ∃ i, lt i = cE) (hM : ∀ i, lt i ≠ cM) :
    modeOf lt = .ES := by
  have h1 : ¬ ∀ i, lt i = cS := by
    intro h; obtain ⟨i, hi⟩ := hE; rw [h i] at hi; exact cS_ne_cE hi
  have h2 : ¬ ((∃ i, lt i = cM) ∧ (∃ i, lt i = cS)) := by rintro ⟨⟨i, hi⟩, -⟩; exact hM i hi
  have h3 : ¬ ∃ i, lt i = cM := by rintro ⟨i, hi⟩; exact hM i hi
  rw [modeOf, if_neg h1, if_neg h2, if_neg h3]

theorem modeOf_S_iff {lt : Fin 3 → Fin 3} : modeOf lt = .S ↔ ∀ j, lt j = cS := by
  constructor
  · intro h; unfold modeOf at h; split_ifs at h with h1 <;> first | exact h1 | cases h
  · exact modeOf_S

/-! ## The round record and the invariant -/

/-- The round record: the base triangle, the executors and their cut targets. -/
structure Rd where
  p : Fin 3 → P
  X : Set (Fin 3)
  y : Fin 3 → P

/-- The all-S snapshot of the base. -/
def baseS (R : Rd) : Cf := fun i => (R.p i, cS)

/-- Robot `i` is enabled in the base (ElectOneLDS moves it). -/
def En (R : Rd) (i : Fin 3) : Prop := electDest (baseS R) i ≠ R.p i

/-- A snapshot that runs ElectOneLDS. -/
def Fresh (g : G3) (R : Rd) (i : Fin 3) (cf : Cf) : Prop :=
  cf = baseS R ∧ g.lt i = cS ∧ i ∉ R.X ∧ (modeOf g.lt = .S ∨ modeOf g.lt = .MS)

/-- A snapshot whose *Compute* does not move and writes an allowed phase. -/
def Harmless (g : G3) (i : Fin 3) (cf : Cf) (b : Bool) : Prop :=
  (out4 cf i b).2 = (cf i).1 ∧ wOk (modeOf g.lt) (g.lt i) (out4 cf i b).1

/-- **The invariant of the triangle phase.** -/
structure TInv (g : G3) (R : Rd) : Prop where
  ph_ok : phOk (modeOf g.lt) g.lt
  x_S : modeOf g.lt = .S → R.X = ∅
  x_ne : modeOf g.lt ≠ .S → R.X.Nonempty
  base : ¬ OnLine (baseS R)
  ex : ∀ i ∈ R.X, En R i ∧ ∃ τ, R.y i = stopPoint (R.p i) (electDest (baseS R) i) τ 1
  pos_out : ∀ i, i ∉ R.X → g.pos i = R.p i
  pos_seg : ∀ i ∈ R.X, g.pos i ∈ segment ℝ (R.p i) (R.y i)
  pos_y : ∀ i ∈ R.X, g.pos i = R.y i ∨ (g.ph i = .moving (R.y i) ∧ g.lt i = cM)
  mov : ∀ i z, g.ph i = .moving z → z = g.pos i ∨ (i ∈ R.X ∧ z = R.y i ∧ g.lt i = cM)
  snap : ∀ i τ b cf, g.ph i = .looked τ b cf → cf i = (g.pos i, g.lt i) ∧ ¬ OnLine cf ∧
    (Fresh g R i cf ∨ Harmless g i cf b)

/-- The record of a new round: the current positions, no executor. -/
def rebase (g : G3) (R : Rd) : Rd := ⟨g.pos, ∅, R.y⟩

/-- The record after an event. -/
noncomputable def nextR (g : G3) (R : Rd) : Ev 3 P → Rd
  | .compute i =>
    match g.ph i with
    | .looked τ b cf =>
      if Fresh g R i cf ∧ En R i then
        { R with X := insert i R.X,
                 y := Function.update R.y i (stopPoint (R.p i) (electDest (baseS R) i) τ 1) }
      else if modeOf g.lt = .ES ∧ modeOf (Function.update g.lt i (out4 cf i b).1) = .S then
        rebase g R
      else R
    | _ => R
  | _ => R

/-! ## The events -/

theorem gs_look_idle {g : G3} {tr : Fin 3 → ℝ} {bit : Fin 3 → Bool} {i : Fin 3}
    (h : g.ph i = .idle) :
    gs g tr bit (.look i) = { g with ph := Function.update g.ph i (.looked (tr i) (bit i) (cur g)) } := by
  simp [gs, EventAbs.gstep, h]

theorem gs_look_not {g : G3} {tr : Fin 3 → ℝ} {bit : Fin 3 → Bool} {i : Fin 3}
    (h : g.ph i ≠ .idle) : gs g tr bit (.look i) = g := by
  cases hp : g.ph i <;> simp_all [gs, EventAbs.gstep]

theorem gs_compute {g : G3} {tr : Fin 3 → ℝ} {bit : Fin 3 → Bool} {i : Fin 3} {τ : ℝ} {b : Bool}
    {cf : Cf} (h : g.ph i = .looked τ b cf) :
    gs g tr bit (.compute i) =
      { g with lt := Function.update g.lt i (out4 cf i b).1
               ph := Function.update g.ph i (.moving (stopPoint (cf i).1 (out4 cf i b).2 τ 1)) } := by
  simp [gs, EventAbs.gstep, h]

theorem gs_compute_not {g : G3} {tr : Fin 3 → ℝ} {bit : Fin 3 → Bool} {i : Fin 3}
    (h : ∀ τ b cf, g.ph i ≠ .looked τ b cf) : gs g tr bit (.compute i) = g := by
  cases hp : g.ph i <;> simp_all [gs, EventAbs.gstep]

theorem nextR_compute {g : G3} {R : Rd} {i : Fin 3} {τ : ℝ} {b : Bool} {cf : Cf}
    (h : g.ph i = .looked τ b cf) :
    nextR g R (.compute i) =
      if Fresh g R i cf ∧ En R i then
        { R with X := insert i R.X,
                 y := Function.update R.y i (stopPoint (R.p i) (electDest (baseS R) i) τ 1) }
      else if modeOf g.lt = .ES ∧ modeOf (Function.update g.lt i (out4 cf i b).1) = .S then
        rebase g R
      else R := by
  simp [nextR, h]

theorem nextR_compute_not {g : G3} {R : Rd} {i : Fin 3}
    (h : ∀ τ b cf, g.ph i ≠ .looked τ b cf) : nextR g R (.compute i) = R := by
  cases hp : g.ph i <;> simp_all [nextR]

theorem nextR_other {g : G3} {R : Rd} {e : Ev 3 P} (h : ∀ i, e ≠ .compute i) : nextR g R e = R := by
  cases e with
  | compute i => exact absurd rfl (h i)
  | _ => rfl

/-! ## Facts from the invariant -/

theorem cur_eq_baseS {g : G3} {R : Rd} (hI : TInv g R) (hS : modeOf g.lt = .S) :
    cur g = baseS R := by
  have hph : ∀ i, g.lt i = cS := by have := hI.ph_ok; rw [hS] at this; exact this
  have hX := hI.x_S hS
  funext j
  have hj : j ∉ R.X := by rw [hX]; exact Set.notMem_empty j
  simp only [cur, baseS, hI.pos_out j hj, hph j]

theorem looked_X_at_y {g : G3} {R : Rd} (hI : TInv g R) {i : Fin 3} {τ : ℝ} {b : Bool} {cf : Cf}
    (h : g.ph i = .looked τ b cf) (hi : i ∈ R.X) : g.pos i = R.y i := by
  rcases hI.pos_y i hi with h' | ⟨h', -⟩
  · exact h'
  · rw [h] at h'; cases h'

theorem fresh_not_en_harmless {g : G3} {R : Rd} {i : Fin 3} {cf : Cf} {b : Bool}
    (hF : Fresh g R i cf) (hcf : cf i = (g.pos i, g.lt i)) (hT : ¬ OnLine cf) (hE : ¬ En R i) :
    Harmless g i cf b := by
  obtain ⟨rfl, hS, -, hm⟩ := hF
  have hout : out4 (baseS R) i b = ((baseS R i).2, (baseS R i).1) := by
    rw [out4_tri hT, simTri_allS (fun j => rfl), if_neg (show ¬ (electDest (baseS R) i ≠ (baseS R i).1) from hE)]
  refine ⟨by rw [hout], ?_⟩
  rw [hout]
  show wOk _ _ cS
  rcases hm with hm | hm <;> rw [hm]
  · exact ⟨hS, rfl⟩
  · exact Or.inl ⟨hS, Or.inl rfl⟩

/-- The snapshot of a *Look* on a triangle is fresh (in all-S) or harmless. -/
theorem look_ok {g : G3} {R : Rd} (hI : TInv g R) (hT : ¬ OnLine (cur g)) (i : Fin 3) (b : Bool) :
    Fresh g R i (cur g) ∨ Harmless g i (cur g) b := by
  have hp := hI.ph_ok
  rcases hm : modeOf g.lt with _ | _ | _ | _
  · left
    rw [hm] at hp
    exact ⟨cur_eq_baseS hI hm, hp i, by rw [hI.x_S hm]; exact Set.notMem_empty i, Or.inl hm⟩
  · right
    rw [hm] at hp
    obtain ⟨⟨a, ha⟩, ⟨c, hc⟩, hE⟩ := hp
    have hout := simTri_SM (cf := cur g) ⟨c, hc⟩ ⟨a, ha⟩ (by rintro ⟨k, hk⟩; exact hE k hk) i
    rw [← out4_tri hT i b] at hout
    refine ⟨by rw [hout], ?_⟩
    rw [hout, hm]
    rcases col_cases (g.lt i) with h | h | h
    · exact Or.inl ⟨h, Or.inr rfl⟩
    · exact Or.inr ⟨h, rfl⟩
    · exact absurd h (hE i)
  · right
    rw [hm] at hp
    obtain ⟨⟨a, ha⟩, hS⟩ := hp
    have hout := simTri_ME (cf := cur g) (by rintro ⟨k, hk⟩; exact hS k hk) ⟨a, ha⟩ i
    rw [← out4_tri hT i b] at hout
    refine ⟨by rw [hout], ?_⟩
    rw [hout, hm]
    rcases col_cases (g.lt i) with h | h | h
    · exact absurd h (hS i)
    · exact Or.inl ⟨h, Or.inr rfl⟩
    · exact Or.inr ⟨h, rfl⟩
  · right
    rw [hm] at hp
    obtain ⟨⟨a, ha⟩, hM⟩ := hp
    have hout := simTri_ES (cf := cur g) (by rintro ⟨k, hk⟩; exact hM k hk) ⟨a, ha⟩ i
    rw [← out4_tri hT i b] at hout
    refine ⟨by rw [hout], ?_⟩
    rw [hout, hm]
    rcases col_cases (g.lt i) with h | h | h
    · exact Or.inr ⟨h, rfl⟩
    · exact absurd h (hM i)
    · exact Or.inl ⟨h, Or.inr rfl⟩

theorem inv_look {g : G3} {R : Rd} (hI : TInv g R) (hT : ¬ OnLine (cur g)) (tr : Fin 3 → ℝ)
    (bit : Fin 3 → Bool) (i : Fin 3) : TInv (gs g tr bit (.look i)) (nextR g R (.look i)) := by
  rw [nextR_other (by intro j h; cases h)]
  by_cases hid : g.ph i = .idle
  · rw [gs_look_idle hid]
    refine ⟨hI.ph_ok, hI.x_S, hI.x_ne, hI.base, hI.ex, hI.pos_out, hI.pos_seg, ?_, ?_, ?_⟩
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
    · intro j τ b cf h
      by_cases hji : j = i
      · subst hji
        simp only [Function.update_self, GPh.looked.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact ⟨rfl, hT, look_ok hI hT j _⟩
      · simp only [Function.update_of_ne hji] at h
        exact hI.snap j τ b cf h
  · rw [gs_look_not hid]; exact hI

theorem inv_progress {g : G3} {R : Rd} (hI : TInv g R) (tr : Fin 3 → ℝ) (bit : Fin 3 → Bool)
    (i : Fin 3) (q : P) : TInv (gs g tr bit (.progress i q)) (nextR g R (.progress i q)) := by
  rw [nextR_other (by intro j h; cases h)]
  cases hph : g.ph i with
  | idle => simpa [gs, EventAbs.gstep, hph] using hI
  | looked τ b cf => simpa [gs, EventAbs.gstep, hph] using hI
  | moving y =>
    simp only [gs, EventAbs.gstep, hph]
    split_ifs with hq
    · rcases hI.mov i y hph with hy | ⟨hiX, hy, hM⟩
      · rw [hy, segment_same] at hq
        have hq' : q = g.pos i := hq
        subst hq'
        have : Function.update g.pos i (g.pos i) = g.pos := Function.update_eq_self _ _
        simp only [this]
        exact hI
      · subst hy
        have hseg : q ∈ segment ℝ (R.p i) (R.y i) :=
          (convex_segment _ _).segment_subset (hI.pos_seg i hiX) (right_mem_segment ℝ _ _) hq
        refine ⟨hI.ph_ok, hI.x_S, hI.x_ne, hI.base, hI.ex, ?_, ?_, ?_, ?_, ?_⟩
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
        · intro j τ b cf h
          have hji : j ≠ i := by rintro rfl; rw [hph] at h; cases h
          have := hI.snap j τ b cf h
          simp only [Function.update_of_ne hji]; exact this
    · exact hI

theorem inv_arrive {g : G3} {R : Rd} (hI : TInv g R) (tr : Fin 3 → ℝ) (bit : Fin 3 → Bool)
    (i : Fin 3) : TInv (gs g tr bit (.arrive i)) (nextR g R (.arrive i)) := by
  rw [nextR_other (by intro j h; cases h)]
  cases hph : g.ph i with
  | idle => simpa [gs, EventAbs.gstep, hph] using hI
  | looked τ b cf => simpa [gs, EventAbs.gstep, hph] using hI
  | moving z =>
    simp only [gs, EventAbs.gstep, hph]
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
    refine ⟨hI.ph_ok, hI.x_S, hI.x_ne, hI.base, hI.ex, ?_, ?_, ?_, ?_, ?_⟩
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
    · intro j τ b cf h
      have hji : j ≠ i := by rintro rfl; simp at h
      simp only [Function.update_of_ne hji] at h ⊢
      exact hI.snap j τ b cf h

/-! ## Preservation: *Compute* -/

theorem stopPoint_self₁ (p : P) (τ : ℝ) : stopPoint p p τ 1 = p :=
  stopPoint_eq_target_of_dist_le one_pos (by simp)

theorem phOk_noE {m : Md} {lt : Fin 3 → Fin 3} (h : phOk m lt) (hm : m = .S ∨ m = .MS) (j : Fin 3) :
    lt j ≠ cE := by
  rcases hm with rfl | rfl
  · rw [h j]; exact cS_ne_cE
  · exact h.2.2 j

theorem inv_noop {g : G3} {R : Rd} (hI : TInv g R) {i : Fin 3} {τ : ℝ} {b : Bool} {cf : Cf}
    (hph : g.ph i = .looked τ b cf) :
    TInv { g with ph := Function.update g.ph i (.moving (g.pos i)) } R := by
  refine ⟨hI.ph_ok, hI.x_S, hI.x_ne, hI.base, hI.ex, hI.pos_out, hI.pos_seg, ?_, ?_, ?_⟩
  · intro j hj
    by_cases hji : j = i
    · subst hji; exact Or.inl (looked_X_at_y hI hph hj)
    · simp only [Function.update_of_ne hji]; exact hI.pos_y j hj
  · intro j z h
    by_cases hji : j = i
    · subst hji; simp only [Function.update_self, GPh.moving.injEq] at h; exact Or.inl h.symm
    · simp only [Function.update_of_ne hji] at h; exact hI.mov j z h
  · intro j τ' b' cf' h
    have hji : j ≠ i := by rintro rfl; simp at h
    simp only [Function.update_of_ne hji] at h
    exact hI.snap j τ' b' cf' h

/-- A *Compute* that only changes the phase of the robot, the mode staying away from S. -/
theorem inv_recolor {g : G3} {R : Rd} (hI : TInv g R) {i : Fin 3} {τ : ℝ} {b : Bool} {cf : Cf}
    (hph : g.ph i = .looked τ b cf) (w : Fin 3)
    (hok : phOk (modeOf (Function.update g.lt i w)) (Function.update g.lt i w))
    (hnS : modeOf (Function.update g.lt i w) ≠ .S) (hold : modeOf g.lt ≠ .S)
    (hwt : ∀ j, j ≠ i → ∀ w', wOk (modeOf g.lt) (g.lt j) w' →
      wOk (modeOf (Function.update g.lt i w)) (g.lt j) w')
    (hfr : ∀ j, j ≠ i → g.lt j = cS → (modeOf g.lt = .S ∨ modeOf g.lt = .MS) →
      modeOf (Function.update g.lt i w) = .S ∨ modeOf (Function.update g.lt i w) = .MS) :
    TInv { g with lt := Function.update g.lt i w,
                  ph := Function.update g.ph i (.moving (g.pos i)) } R := by
  have hX := hI.x_ne hold
  refine ⟨hok, fun h => absurd h hnS, fun _ => hX, hI.base, hI.ex, hI.pos_out, hI.pos_seg, ?_, ?_, ?_⟩
  · intro j hj
    by_cases hji : j = i
    · subst hji; exact Or.inl (looked_X_at_y hI hph hj)
    · simp only [Function.update_of_ne hji]; exact hI.pos_y j hj
  · intro j z h
    by_cases hji : j = i
    · subst hji; simp only [Function.update_self, GPh.moving.injEq] at h; exact Or.inl h.symm
    · simp only [Function.update_of_ne hji] at h ⊢; exact hI.mov j z h
  · intro j τ' b' cf' h
    have hji : j ≠ i := by rintro rfl; simp at h
    simp only [Function.update_of_ne hji] at h ⊢
    obtain ⟨hcf, hT, hFH⟩ := hI.snap j τ' b' cf' h
    refine ⟨hcf, hT, ?_⟩
    rcases hFH with ⟨h1, h2, h3, h4⟩ | ⟨h1, h3⟩
    · refine Or.inl ⟨h1, ?_, h3, hfr j hji h2 h4⟩
      simp only [Function.update_of_ne hji]; exact h2
    · refine Or.inr ⟨h1, ?_⟩
      have := hwt j hji _ h3
      show wOk _ (Function.update g.lt i w j) _
      simp only [Function.update_of_ne hji]; exact this

/-- **ElectOneLDS runs** (a fresh snapshot of an enabled robot): the robot joins the executors. -/
theorem inv_exec {g : G3} {R : Rd} (hI : TInv g R) {i : Fin 3} {τ : ℝ} {b : Bool} {cf : Cf}
    (hph : g.ph i = .looked τ b cf) (hF : Fresh g R i cf) (hEn : En R i) :
    TInv { g with lt := Function.update g.lt i (out4 cf i b).1,
                  ph := Function.update g.ph i (.moving (stopPoint (cf i).1 (out4 cf i b).2 τ 1)) }
      { R with X := insert i R.X,
               y := Function.update R.y i (stopPoint (R.p i) (electDest (baseS R) i) τ 1) } := by
  obtain ⟨rfl, hS, hiX, hm⟩ := hF
  have hout : out4 (baseS R) i b = (cM, electDest (baseS R) i) := by
    rw [out4_tri hI.base, simTri_allS (fun j => rfl),
      if_pos (show electDest (baseS R) i ≠ (baseS R i).1 from hEn)]
  rw [hout]
  have hpi : (baseS R i).1 = R.p i := rfl
  rw [hpi]
  have hnoE : ∀ j, g.lt j ≠ cE := by
    have := hI.ph_ok; rcases hm with h | h <;> rw [h] at this
    · exact phOk_noE this (Or.inl rfl)
    · exact phOk_noE this (Or.inr rfl)
  have hl'i : Function.update g.lt i cM i = cM := by simp
  have hl'j : ∀ j, j ≠ i → Function.update g.lt i cM j = g.lt j :=
    fun j h => Function.update_of_ne h _ _
  have hmode : (modeOf (Function.update g.lt i cM) = .MS ∧ phOk .MS (Function.update g.lt i cM)) ∨
      (modeOf (Function.update g.lt i cM) = .ME ∧ phOk .ME (Function.update g.lt i cM)) := by
    by_cases hS' : ∃ j, Function.update g.lt i cM j = cS
    · left
      refine ⟨modeOf_MS ⟨i, hl'i⟩ hS', ⟨i, hl'i⟩, hS', fun j => ?_⟩
      by_cases hji : j = i
      · rw [hji, hl'i]; exact cM_ne_cE
      · rw [hl'j j hji]; exact hnoE j
    · push_neg at hS'
      exact Or.inr ⟨modeOf_ME ⟨i, hl'i⟩ hS', ⟨i, hl'i⟩, hS'⟩
  have hnS : modeOf (Function.update g.lt i cM) ≠ .S := by
    intro h; have := (modeOf_S_iff.1 h) i; rw [hl'i] at this; exact cS_ne_cM this.symm
  refine ⟨?_, fun h => absurd h hnS, fun _ => ⟨i, Set.mem_insert _ _⟩, hI.base, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rcases hmode with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · show phOk (modeOf (Function.update g.lt i cM)) _; rw [h1]; exact h2
    · show phOk (modeOf (Function.update g.lt i cM)) _; rw [h1]; exact h2
  · intro j hj
    rcases Set.mem_insert_iff.1 hj with rfl | hj'
    · exact ⟨hEn, τ, by simp; rfl⟩
    · have hji : j ≠ i := fun h => hiX (h ▸ hj')
      obtain ⟨he, τ', hy⟩ := hI.ex j hj'
      exact ⟨he, τ', by simp [Function.update_of_ne hji, hy]; rfl⟩
  · intro j hj
    simp only [Set.mem_insert_iff, not_or] at hj
    exact hI.pos_out j hj.2
  · intro j hj
    by_cases hji : j = i
    · subst hji; simp only; rw [hI.pos_out j hiX]; simp only [Function.update_self]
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
  · intro j τ' b' cf' h
    have hji : j ≠ i := by rintro rfl; simp at h
    simp only [Function.update_of_ne hji] at h ⊢
    obtain ⟨hcf, hT, hFH⟩ := hI.snap j τ' b' cf' h
    refine ⟨hcf, hT, ?_⟩
    rcases hFH with ⟨h1, h2, h3, -⟩ | ⟨h1, h3⟩
    · refine Or.inl ⟨h1, ?_, ?_, Or.inr (modeOf_MS ⟨i, hl'i⟩ ⟨j, by
        show Function.update g.lt i cM j = cS; rw [hl'j j hji]; exact h2⟩)⟩
      · simp only [Function.update_of_ne hji]; exact h2
      · simp [hji, h3]
    · refine Or.inr ⟨h1, ?_⟩
      show wOk _ (Function.update g.lt i cM j) _
      rw [hl'j j hji]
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

/-- The re-entry into all S: the new record is the current configuration. -/
theorem inv_rebase {g : G3} {R : Rd} (hI : TInv g R) {i : Fin 3} {τ : ℝ} {b : Bool} {cf : Cf}
    (hph : g.ph i = .looked τ b cf) (w : Fin 3) (hT : ¬ OnLine (cur g))
    (hES : modeOf g.lt = .ES) (hS : modeOf (Function.update g.lt i w) = .S) :
    TInv { g with lt := Function.update g.lt i w,
                  ph := Function.update g.ph i (.moving (g.pos i)) } (rebase g R) := by
  have hall := modeOf_S_iff.1 hS
  have hnoM : ∀ j, g.lt j ≠ cM := by have := hI.ph_ok; rw [hES] at this; exact this.2
  refine ⟨by rw [hS]; exact hall, fun _ => rfl, fun h => absurd hS h, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hT
  · intro j hj; exact absurd hj (Set.notMem_empty j)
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
  · intro j τ' b' cf' h
    have hji : j ≠ i := by rintro rfl; simp at h
    simp only [Function.update_of_ne hji] at h ⊢
    obtain ⟨hcf, hT', hFH⟩ := hI.snap j τ' b' cf' h
    refine ⟨hcf, hT', ?_⟩
    rcases hFH with ⟨-, -, -, h4⟩ | ⟨h1, h3⟩
    · rw [hES] at h4; rcases h4 with h4 | h4 <;> cases h4
    · refine Or.inr ⟨h1, ?_⟩
      have hj : g.lt j = cS := by have := hall j; rwa [Function.update_of_ne hji] at this
      show wOk (modeOf (Function.update g.lt i w)) (Function.update g.lt i w j) _
      rw [hS, Function.update_of_ne hji]
      rw [hES] at h3
      rcases h3 with ⟨hc, -⟩ | ⟨hc, hw⟩
      · rw [hj] at hc; exact absurd hc cS_ne_cE
      · exact ⟨hc, hw⟩

theorem upd_j {lt : Fin 3 → Fin 3} {i j : Fin 3} {w : Fin 3} (h : j ≠ i) :
    Function.update lt i w j = lt j := Function.update_of_ne h _ _

/-- **The invariant is kept by a *Compute*.** -/
theorem inv_compute {g : G3} {R : Rd} (hI : TInv g R) (hT : ¬ OnLine (cur g)) (tr : Fin 3 → ℝ)
    (bit : Fin 3 → Bool) (i : Fin 3) :
    TInv (gs g tr bit (.compute i)) (nextR g R (.compute i)) := by
  by_cases hl : ∃ τ b cf, g.ph i = .looked τ b cf
  · obtain ⟨τ, b, cf, hph⟩ := hl
    rw [gs_compute hph, nextR_compute hph]
    obtain ⟨hcf, hTc, hFH⟩ := hI.snap i τ b cf hph
    by_cases hex : Fresh g R i cf ∧ En R i
    · rw [if_pos hex]; exact inv_exec hI hph hex.1 hex.2
    · rw [if_neg hex]
      have hH : Harmless g i cf b :=
        hFH.elim (fun hF => fresh_not_en_harmless hF hcf hTc (fun he => hex ⟨hF, he⟩)) id
      obtain ⟨hdest, hw⟩ := hH
      have htgt : stopPoint (cf i).1 (out4 cf i b).2 τ 1 = g.pos i := by
        rw [hdest, hcf]; exact stopPoint_self₁ _ _
      rw [htgt]
      generalize hLdef : (out4 cf i b).1 = w at hw ⊢
      have hp := hI.ph_ok
      by_cases hwc : w = g.lt i
      · have hupd : Function.update g.lt i w = g.lt := by rw [hwc]; exact Function.update_eq_self _ _
        rw [if_neg (by rw [hupd]; rintro ⟨h1, h2⟩; rw [h1] at h2; cases h2), hupd]
        exact inv_noop hI hph
      · rcases hm : modeOf g.lt with _ | _ | _ | _ <;> rw [hm] at hw hp
        · exact absurd (hw.2.trans hw.1.symm) hwc
        · -- MS: an S robot turns M
          have hLM : w = cM := by
            rcases hw with ⟨hc, h | h⟩ | ⟨hc, h⟩
            · exact absurd (h.trans hc.symm) hwc
            · exact h
            · exact absurd (h.trans hc.symm) hwc
          subst hLM
          rw [if_neg (by rintro ⟨h, -⟩; cases h)]
          have hnoE : ∀ j, g.lt j ≠ cE := hp.2.2
          have hmode : (modeOf (Function.update g.lt i cM) = .MS ∧
                phOk .MS (Function.update g.lt i cM)) ∨
              (modeOf (Function.update g.lt i cM) = .ME ∧ phOk .ME (Function.update g.lt i cM)) := by
            by_cases hS' : ∃ j, Function.update g.lt i cM j = cS
            · left
              refine ⟨modeOf_MS ⟨i, by simp⟩ hS', ⟨i, by simp⟩, hS', fun j => ?_⟩
              by_cases hji : j = i
              · rw [hji]; simp only [Function.update_self]; exact cM_ne_cE
              · rw [upd_j hji]; exact hnoE j
            · push_neg at hS'
              exact Or.inr ⟨modeOf_ME ⟨i, by simp⟩ hS', ⟨i, by simp⟩, hS'⟩
          apply inv_recolor hI hph cM
          · rcases hmode with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1] <;> exact h2
          · intro h; have := (modeOf_S_iff.1 h) i; simp only [Function.update_self] at this
            exact cS_ne_cM this.symm
          · rw [hm]; intro h; cases h
          · intro j hji w' hwj
            rw [hm] at hwj
            rcases hmode with ⟨h1, -⟩ | ⟨h1, h2⟩
            · rw [h1]; exact hwj
            · rw [h1]
              rcases hwj with ⟨hc, -⟩ | ⟨hc, hw'⟩
              · exact absurd (by rw [upd_j hji]; exact hc) (h2.2 j)
              · exact Or.inl ⟨hc, Or.inl hw'⟩
          · intro j hji hj _
            exact Or.inr (modeOf_MS ⟨i, by simp⟩ ⟨j, by rw [upd_j hji]; exact hj⟩)
        · -- ME: an M robot turns E
          have hLE : w = cE := by
            rcases hw with ⟨hc, h | h⟩ | ⟨hc, h⟩
            · exact absurd (h.trans hc.symm) hwc
            · exact h
            · exact absurd (h.trans hc.symm) hwc
          subst hLE
          rw [if_neg (by rintro ⟨h, -⟩; cases h)]
          have hnoS : ∀ j, g.lt j ≠ cS := hp.2
          have hnoS' : ∀ j, Function.update g.lt i cE j ≠ cS := by
            intro j
            by_cases hji : j = i
            · rw [hji]; simp only [Function.update_self]; exact cS_ne_cE.symm
            · rw [upd_j hji]; exact hnoS j
          have hmode : (modeOf (Function.update g.lt i cE) = .ME ∧
                phOk .ME (Function.update g.lt i cE)) ∨
              (modeOf (Function.update g.lt i cE) = .ES ∧ phOk .ES (Function.update g.lt i cE)) := by
            by_cases hM' : ∃ j, Function.update g.lt i cE j = cM
            · exact Or.inl ⟨modeOf_ME hM' hnoS', hM', hnoS'⟩
            · push_neg at hM'
              exact Or.inr ⟨modeOf_ES ⟨i, by simp⟩ hM', ⟨i, by simp⟩, hM'⟩
          apply inv_recolor hI hph cE
          · rcases hmode with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1] <;> exact h2
          · intro h; exact hnoS' i ((modeOf_S_iff.1 h) i)
          · rw [hm]; intro h; cases h
          · intro j hji w' hwj
            rw [hm] at hwj
            rcases hmode with ⟨h1, -⟩ | ⟨h1, h2⟩
            · rw [h1]; exact hwj
            · rw [h1]
              rcases hwj with ⟨hc, -⟩ | ⟨hc, hw'⟩
              · exact absurd (by rw [upd_j hji]; exact hc) (h2.2 j)
              · exact Or.inl ⟨hc, Or.inl hw'⟩
          · intro j _ _ h; rw [hm] at h; rcases h with h | h <;> cases h
        · -- ES: an E robot turns S
          have hLS : w = cS := by
            rcases hw with ⟨hc, h | h⟩ | ⟨hc, h⟩
            · exact absurd (h.trans hc.symm) hwc
            · exact h
            · exact absurd (h.trans hc.symm) hwc
          subst hLS
          have hnoM : ∀ j, g.lt j ≠ cM := hp.2
          by_cases hS' : modeOf (Function.update g.lt i cS) = .S
          · rw [if_pos ⟨rfl, hS'⟩]; exact inv_rebase hI hph cS hT hm hS'
          · rw [if_neg (fun h => hS' h.2)]
            have hnoM' : ∀ j, Function.update g.lt i cS j ≠ cM := by
              intro j
              by_cases hji : j = i
              · rw [hji]; simp only [Function.update_self]; exact cS_ne_cM
              · rw [upd_j hji]; exact hnoM j
            have hE' : ∃ j, Function.update g.lt i cS j = cE := by
              by_contra hno
              push_neg at hno
              apply hS'
              apply modeOf_S
              intro j
              rcases col_cases (Function.update g.lt i cS j) with h | h | h
              · exact h
              · exact absurd h (hnoM' j)
              · exact absurd h (hno j)
            have hES' := modeOf_ES hE' hnoM'
            apply inv_recolor hI hph cS
            · rw [hES']; exact ⟨hE', hnoM'⟩
            · exact hS'
            · rw [hm]; intro h; cases h
            · intro j _ w' hwj; rw [hES']; rw [hm] at hwj; exact hwj
            · intro j _ _ h; rw [hm] at h; rcases h with h | h <;> cases h
  · push_neg at hl
    rw [gs_compute_not hl, nextR_compute_not hl]; exact hI

/-- **The triangle-phase invariant is kept by every event taken on a triangle.** -/
theorem inv_step {g : G3} {R : Rd} (hI : TInv g R) (hT : ¬ OnLine (cur g)) (tr : Fin 3 → ℝ)
    (bit : Fin 3 → Bool) (e : Ev 3 P) : TInv (gs g tr bit e) (nextR g R e) := by
  cases e with
  | idle => exact hI
  | look i => exact inv_look hI hT tr bit i
  | compute i => exact inv_compute hI hT tr bit i
  | progress i q => exact inv_progress hI tr bit i q
  | arrive i => exact inv_arrive hI tr bit i

/-! ## A triangle always has an enabled robot; a move leaves its start -/

theorem stopPoint_ne {p d : P} (h : d ≠ p) (τ : ℝ) : stopPoint p d τ 1 ≠ p := by
  intro he
  rcases stopPoint_reaches_or_far p d τ 1 with h1 | h1
  · exact h (h1.symm.trans he)
  · rw [he, dist_self] at h1; linarith

theorem onLine_iff_pos (cf cf' : Cf) (h : ∀ i, (cf i).1 = (cf' i).1) : OnLine cf ↔ OnLine cf' := by
  unfold OnLine; rw [h 0, h 1, h 2]

theorem cyc3m (e k : Fin 3) : k = e ∨ k = e - 1 ∨ k = e - 1 - 1 := by
  fin_cases e <;> fin_cases k <;> decide

theorem cyc3p (e k : Fin 3) : k = e ∨ k = e + 1 ∨ k = e + 1 + 1 := by
  fin_cases e <;> fin_cases k <;> decide

theorem chosen_exists (cf : Cf) (hE : ¬ Equi cf) : ∃ i, Chosen cf i := by
  obtain ⟨e, he⟩ := exists_len_minD cf
  have hm : ∀ k, IsMinE cf k ↔ len cf k = minD cf := isMinE_iff cf
  by_cases h1 : IsMinE cf (pv cf e)
  · by_cases h2 : IsMinE cf (pv cf (pv cf e))
    · exfalso; apply hE
      -- the three edges are all minimum edges
      have hall : ∀ k, len cf k = minD cf := by
        intro k
        have hk : k = e ∨ k = pv cf e ∨ k = pv cf (pv cf e) := by
          unfold pv; split_ifs
          · exact cyc3m e k
          · exact cyc3p e k
        rcases hk with rfl | rfl | rfl
        · exact he
        · exact (hm _).1 h1
        · exact (hm _).1 h2
      exact ⟨(hall 0).trans (hall 1).symm, (hall 1).trans (hall 2).symm⟩
    · exact ⟨pv cf e, h1, h2⟩
  · exact ⟨e, (hm e).2 he, h1⟩

theorem not_onLine_ne (cf : Cf) (hT : ¬ OnLine cf) {a b : Fin 3} (hab : a ≠ b) :
    (cf a).1 ≠ (cf b).1 := fun h => hT (onLine_of_eq cf hab h)

/-- **A triangle has an enabled robot.** -/
theorem enabled_exists (R : Rd) (hT : ¬ OnLine (baseS R)) : ∃ i, En R i := by
  by_cases hE : Equi (baseS R)
  · refine ⟨0, ?_⟩
    unfold En electDest; rw [if_pos hE]
    intro h
    -- the centre would be a vertex: then two vertices coincide
    have h0 := equi_alg (baseS R) hE 0 0
    have h1 := equi_alg (baseS R) hE 0 1
    rw [if_pos rfl] at h0; rw [if_neg (by decide)] at h1
    have hc : (baseS R 0).1 - centroid (baseS R) = 0 := by
      show R.p 0 - centroid (baseS R) = 0; rw [← h, sub_self]
    rw [hc, inner_zero_left] at h0 h1
    have hD : minD (baseS R) = 0 := by nlinarith
    have := minD_le_pair (baseS R) (show (0 : Fin 3) ≠ 1 by decide)
    have hpos : 0 < dist (baseS R 0).1 (baseS R 1).1 :=
      dist_pos.2 (not_onLine_ne _ hT (show (0 : Fin 3) ≠ 1 by decide))
    obtain ⟨k, hk⟩ := minD_eq (baseS R)
    have hk' : dd (baseS R) k = 0 := by rw [hk, hD]
    unfold dd at hk'
    exact not_onLine_ne _ hT (show k ≠ k + 1 by fin_cases k <;> decide) (dist_eq_zero.1 hk')
  · obtain ⟨c, hc⟩ := chosen_exists (baseS R) hE
    refine ⟨nx (baseS R) c, ?_⟩
    have hpv : pv (baseS R) (nx (baseS R) c) = c := by unfold pv nx; split_ifs <;> simp
    unfold En electDest
    rw [if_neg hE, hpv, if_pos hc]
    have hne : c ≠ nx (baseS R) c := fun h => pv_ne (baseS R) (nx (baseS R) c) (by rw [hpv]; exact h)
    exact not_onLine_ne _ hT hne

/-! ## Runs -/

section Run

variable (g : ℕ → G3) (tr : ℕ → Fin 3 → ℝ) (bit : ℕ → Fin 3 → Bool) (ev : ℕ → Ev 3 P)

/-- The round records along a run. -/
noncomputable def recR (R₀ : Rd) : ℕ → Rd
  | 0 => R₀
  | t + 1 => nextR (g t) (recR R₀ t) (ev t)

variable {g tr bit ev} {R₀ : Rd} (hR : EventAbs.IsRun out4 g tr bit ev)
  (hI0 : TInv (g 0) R₀) (hTri : ∀ t, ¬ OnLine (cur (g t)))
include hR hI0 hTri

theorem inv_all : ∀ t, TInv (g t) (recR g ev R₀ t) := by
  intro t
  induction t with
  | zero => exact hI0
  | succ t ih => rw [hR.step]; exact inv_step ih (hTri t) (tr t) (bit t) (ev t)

theorem phase_step (t : ℕ) (j : Fin 3) :
    (g (t + 1)).lt j = (g t).lt j ∨
      ∃ τ b cf, (g t).ph j = .looked τ b cf ∧ (g (t + 1)).lt j = (out4 cf j b).1 ∧
        (Fresh (g t) (recR g ev R₀ t) j cf ∨ Harmless (g t) j cf b) := by
  rcases EventAbs.light_step hR t j with h | ⟨τ, b, cf, hph, h⟩
  · exact Or.inl h
  · exact Or.inr ⟨τ, b, cf, hph, h, ((inv_all hR hI0 hTri t).snap j τ b cf hph).2.2⟩

omit hR hI0 hTri in
theorem fresh_phase {g' : G3} {R : Rd} {j : Fin 3} {cf : Cf} {b : Bool} (hT : ¬ OnLine cf)
    (hF : Fresh g' R j cf) : (out4 cf j b).1 = cS ∨ (out4 cf j b).1 = cM := by
  obtain ⟨rfl, -, -, -⟩ := hF
  rw [out4_tri hT, simTri_allS (fun _ => rfl)]
  split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl

theorem snapT (t : ℕ) {j : Fin 3} {τ : ℝ} {b : Bool} {cf : Cf} (h : (g t).ph j = .looked τ b cf) :
    ¬ OnLine cf := ((inv_all hR hI0 hTri t).snap j τ b cf h).2.1

theorem mode_MS (t : ℕ) (hm : modeOf (g t).lt = .MS) :
    modeOf (g (t + 1)).lt = .MS ∨ modeOf (g (t + 1)).lt = .ME := by
  have hp := (inv_all hR hI0 hTri t).ph_ok
  rw [hm] at hp
  obtain ⟨⟨k, hk⟩, -, hE⟩ := hp
  have hw : ∀ j, (g (t + 1)).lt j ≠ cE ∧ ((g t).lt j = cM → (g (t + 1)).lt j = cM) := by
    intro j
    rcases phase_step hR hI0 hTri t j with h | ⟨τ, b, cf, hph, h, hFH⟩
    · rw [h]; exact ⟨hE j, id⟩
    · rw [h]
      rcases hFH with hF | ⟨-, hwk⟩
      · refine ⟨?_, fun hc => absurd (hF.2.1.symm.trans hc) cS_ne_cM⟩
        rcases fresh_phase (snapT hR hI0 hTri t hph) hF (b := b) with h' | h' <;> rw [h']
        · exact cS_ne_cE
        · exact cM_ne_cE
      · rw [hm] at hwk
        rcases hwk with ⟨hc, h' | h'⟩ | ⟨hc, h'⟩
        · exact ⟨by rw [h']; exact cS_ne_cE, fun hc' => absurd (hc.symm.trans hc') cS_ne_cM⟩
        · exact ⟨by rw [h']; exact cM_ne_cE, fun _ => h'⟩
        · exact ⟨by rw [h']; exact cM_ne_cE, fun _ => h'⟩
  have hM : ∃ j, (g (t + 1)).lt j = cM := ⟨k, (hw k).2 hk⟩
  by_cases hS : ∃ j, (g (t + 1)).lt j = cS
  · exact Or.inl (modeOf_MS hM hS)
  · push_neg at hS; exact Or.inr (modeOf_ME hM hS)

theorem mode_ME (t : ℕ) (hm : modeOf (g t).lt = .ME) :
    modeOf (g (t + 1)).lt = .ME ∨ modeOf (g (t + 1)).lt = .ES := by
  have hp := (inv_all hR hI0 hTri t).ph_ok
  rw [hm] at hp
  obtain ⟨⟨k, hk⟩, hS⟩ := hp
  have hw : ∀ j, (g (t + 1)).lt j ≠ cS := by
    intro j
    rcases phase_step hR hI0 hTri t j with h | ⟨τ, b, cf, -, h, hFH⟩
    · rw [h]; exact hS j
    · rw [h]
      rcases hFH with hF | ⟨-, hwk⟩
      · have h4 := hF.2.2.2; rw [hm] at h4; rcases h4 with h' | h' <;> cases h'
      · rw [hm] at hwk
        rcases hwk with ⟨-, h' | h'⟩ | ⟨-, h'⟩ <;> rw [h']
        · exact cS_ne_cM.symm
        · exact cS_ne_cE.symm
        · exact cS_ne_cE.symm
  by_cases hM : ∃ j, (g (t + 1)).lt j = cM
  · exact Or.inl (modeOf_ME hM hw)
  · push_neg at hM
    right
    have hE : ∃ j, (g (t + 1)).lt j = cE := by
      refine ⟨k, ?_⟩
      rcases col_cases ((g (t + 1)).lt k) with h | h | h
      · exact absurd h (hw k)
      · exact absurd h (hM k)
      · exact h
    exact modeOf_ES hE hM

theorem mode_ES (t : ℕ) (hm : modeOf (g t).lt = .ES) :
    modeOf (g (t + 1)).lt = .ES ∨ modeOf (g (t + 1)).lt = .S := by
  have hp := (inv_all hR hI0 hTri t).ph_ok
  rw [hm] at hp
  obtain ⟨-, hM⟩ := hp
  have hw : ∀ j, (g (t + 1)).lt j ≠ cM := by
    intro j
    rcases phase_step hR hI0 hTri t j with h | ⟨τ, b, cf, -, h, hFH⟩
    · rw [h]; exact hM j
    · rw [h]
      rcases hFH with hF | ⟨-, hwk⟩
      · have h4 := hF.2.2.2; rw [hm] at h4; rcases h4 with h' | h' <;> cases h'
      · rw [hm] at hwk
        rcases hwk with ⟨-, h' | h'⟩ | ⟨-, h'⟩ <;> rw [h']
        · exact cM_ne_cE.symm
        · exact cS_ne_cM
        · exact cS_ne_cM
  by_cases hE : ∃ j, (g (t + 1)).lt j = cE
  · exact Or.inl (modeOf_ES hE hw)
  · push_neg at hE
    right
    apply modeOf_S
    intro j
    rcases col_cases ((g (t + 1)).lt j) with h | h | h
    · exact h
    · exact absurd h (hw j)
    · exact absurd h (hE j)

theorem persist_MS (t : ℕ) (j : Fin 3) (hm : modeOf (g t).lt = .MS) (hc : (g t).lt j ≠ cS) :
    (g (t + 1)).lt j ≠ cS := by
  rcases phase_step hR hI0 hTri t j with h | ⟨τ, b, cf, -, h, hFH⟩
  · rw [h]; exact hc
  · rw [h]
    rcases hFH with hF | ⟨-, hwk⟩
    · exact absurd hF.2.1 hc
    · rw [hm] at hwk
      rcases hwk with ⟨hc', -⟩ | ⟨-, h'⟩
      · exact absurd hc' hc
      · rw [h']; exact cS_ne_cM.symm

theorem persist_ME (t : ℕ) (j : Fin 3) (hm : modeOf (g t).lt = .ME) (hc : (g t).lt j ≠ cM) :
    (g (t + 1)).lt j ≠ cM := by
  rcases phase_step hR hI0 hTri t j with h | ⟨τ, b, cf, -, h, hFH⟩
  · rw [h]; exact hc
  · rw [h]
    rcases hFH with hF | ⟨-, hwk⟩
    · have h4 := hF.2.2.2; rw [hm] at h4; rcases h4 with h' | h' <;> cases h'
    · rw [hm] at hwk
      rcases hwk with ⟨hc', -⟩ | ⟨-, h'⟩
      · exact absurd hc' hc
      · rw [h']; exact cM_ne_cE.symm

theorem persist_ES (t : ℕ) (j : Fin 3) (hm : modeOf (g t).lt = .ES) (hc : (g t).lt j ≠ cE) :
    (g (t + 1)).lt j ≠ cE := by
  rcases phase_step hR hI0 hTri t j with h | ⟨τ, b, cf, -, h, hFH⟩
  · rw [h]; exact hc
  · rw [h]
    rcases hFH with hF | ⟨-, hwk⟩
    · have h4 := hF.2.2.2; rw [hm] at h4; rcases h4 with h' | h' <;> cases h'
    · rw [hm] at hwk
      rcases hwk with ⟨hc', -⟩ | ⟨-, h'⟩
      · exact absurd hc' hc
      · rw [h']; exact cS_ne_cE

omit hI0 hTri in
theorem mode_ends_aux (m : Md) (Q : Fin 3 → Prop) (t : ℕ)
    (hforever : ∀ s ≥ t, modeOf (g s).lt = m)
    (hpersist : ∀ s j, s ≥ t → Q ((g s).lt j) → Q ((g (s + 1)).lt j))
    (hreach : ∀ j, ∃ s ≥ t, Q ((g s).lt j))
    (hneed : ∀ s, modeOf (g s).lt = m → ∃ j, ¬ Q ((g s).lt j)) : False := by
  choose T hT hQ using hreach
  have hkeep : ∀ j, ∀ s ≥ T j, Q ((g s).lt j) := by
    intro j s hs
    induction s, hs using Nat.le_induction with
    | base => exact hQ j
    | succ s hs ih => exact hpersist s j (by have := hT j; omega) ih
  let U := t + Finset.univ.sup T
  obtain ⟨j, hj⟩ := hneed U (hforever U (by omega))
  exact hj (hkeep j U (by have := Finset.le_sup (f := T) (Finset.mem_univ j); omega))

theorem MS_ends (t : ℕ) : ¬ ∀ s ≥ t, modeOf (g s).lt = .MS := by
  intro hf
  refine mode_ends_aux hR .MS (fun k => k ≠ cS) t hf
    (fun s j hs h => persist_MS hR hI0 hTri s j (hf s hs) h) (fun j => ?_) (fun s hm => ?_)
  · obtain ⟨l, c, hl, hlc, hph, hev⟩ := EventAbs.activity hR j t
    refine ⟨c + 1, by omega, ?_⟩
    show (g (c + 1)).lt j ≠ cS
    rw [EventAbs.light_after hR hph hev, out4_tri (hTri l)]
    have hp := (inv_all hR hI0 hTri l).ph_ok
    rw [hf l hl] at hp
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩, hE⟩ := hp
    rw [simTri_SM (cf := cur (g l)) ⟨b, hb⟩ ⟨a, ha⟩ (by rintro ⟨k, hk⟩; exact hE k hk)]
    exact cS_ne_cM.symm
  · have hp := (inv_all hR hI0 hTri s).ph_ok
    rw [hm] at hp
    obtain ⟨-, ⟨b, hb⟩, -⟩ := hp
    exact ⟨b, fun h => h hb⟩

theorem ME_ends (t : ℕ) : ¬ ∀ s ≥ t, modeOf (g s).lt = .ME := by
  intro hf
  refine mode_ends_aux hR .ME (fun k => k ≠ cM) t hf
    (fun s j hs h => persist_ME hR hI0 hTri s j (hf s hs) h) (fun j => ?_) (fun s hm => ?_)
  · obtain ⟨l, c, hl, hlc, hph, hev⟩ := EventAbs.activity hR j t
    refine ⟨c + 1, by omega, ?_⟩
    show (g (c + 1)).lt j ≠ cM
    rw [EventAbs.light_after hR hph hev, out4_tri (hTri l)]
    have hp := (inv_all hR hI0 hTri l).ph_ok
    rw [hf l hl] at hp
    obtain ⟨⟨a, ha⟩, hS⟩ := hp
    rw [simTri_ME (cf := cur (g l)) (by rintro ⟨k, hk⟩; exact hS k hk) ⟨a, ha⟩]
    exact cM_ne_cE.symm
  · have hp := (inv_all hR hI0 hTri s).ph_ok
    rw [hm] at hp
    obtain ⟨⟨a, ha⟩, -⟩ := hp
    exact ⟨a, fun h => h ha⟩

theorem ES_ends (t : ℕ) : ¬ ∀ s ≥ t, modeOf (g s).lt = .ES := by
  intro hf
  refine mode_ends_aux hR .ES (fun k => k ≠ cE) t hf
    (fun s j hs h => persist_ES hR hI0 hTri s j (hf s hs) h) (fun j => ?_) (fun s hm => ?_)
  · obtain ⟨l, c, hl, hlc, hph, hev⟩ := EventAbs.activity hR j t
    refine ⟨c + 1, by omega, ?_⟩
    show (g (c + 1)).lt j ≠ cE
    rw [EventAbs.light_after hR hph hev, out4_tri (hTri l)]
    have hp := (inv_all hR hI0 hTri l).ph_ok
    rw [hf l hl] at hp
    obtain ⟨⟨a, ha⟩, hM⟩ := hp
    rw [simTri_ES (cf := cur (g l)) (by rintro ⟨k, hk⟩; exact hM k hk) ⟨a, ha⟩]
    exact cS_ne_cE
  · have hp := (inv_all hR hI0 hTri s).ph_ok
    rw [hm] at hp
    obtain ⟨⟨a, ha⟩, -⟩ := hp
    exact ⟨a, fun h => h ha⟩

theorem lt_unchanged (t : ℕ) (h : ∀ j, ev t ≠ .compute j) : (g (t + 1)).lt = (g t).lt := by
  funext j
  rcases EventAbs.gstep_lt (out := out4) (g := g t) (tr := tr t) (bit := bit t) (e := ev t) j with
    h' | ⟨τ, b, cf, he, -, -⟩
  · rw [hR.step, h']
  · exact absurd he (h j)

/-- The round record changes its base only at a re-entry into all S. -/
theorem recR_step (t : ℕ) :
    (recR g ev R₀ (t + 1)).p = (recR g ev R₀ t).p ∨
      (modeOf (g t).lt = .ES ∧ modeOf (g (t + 1)).lt = .S ∧
        recR g ev R₀ (t + 1) = rebase (g t) (recR g ev R₀ t)) := by
  show (nextR (g t) (recR g ev R₀ t) (ev t)).p = _ ∨ (_ ∧ _ ∧ nextR (g t) _ (ev t) = _)
  cases he : ev t with
  | compute i =>
    by_cases hl : ∃ τ b cf, (g t).ph i = .looked τ b cf
    · obtain ⟨τ, b, cf, hph⟩ := hl
      rw [nextR_compute hph]
      split_ifs with h1 h2
      · exact Or.inl rfl
      · right
        refine ⟨h2.1, ?_, rfl⟩
        rw [hR.step, he]; show modeOf (gs (g t) (tr t) (bit t) (.compute i)).lt = _
        rw [gs_compute hph]; exact h2.2
      · exact Or.inl rfl
    · push_neg at hl; rw [nextR_compute_not hl]; exact Or.inl rfl
  | _ => exact Or.inl rfl

/-- A re-entry into all S is a rebase. -/
theorem recR_rebase (t : ℕ) (h1 : modeOf (g t).lt = .ES) (h2 : modeOf (g (t + 1)).lt = .S) :
    recR g ev R₀ (t + 1) = rebase (g t) (recR g ev R₀ t) := by
  show nextR (g t) (recR g ev R₀ t) (ev t) = _
  by_cases hc : ∃ i, ev t = .compute i
  · obtain ⟨i, he⟩ := hc
    rw [he]
    by_cases hl : ∃ τ b cf, (g t).ph i = .looked τ b cf
    · obtain ⟨τ, b, cf, hph⟩ := hl
      rw [nextR_compute hph]
      have hlt' : (g (t + 1)).lt = Function.update (g t).lt i (out4 cf i b).1 := by
        rw [hR.step, he]; show (gs (g t) (tr t) (bit t) (.compute i)).lt = _; rw [gs_compute hph]
      split_ifs with hx1 hx2
      · exfalso; have h4 := hx1.1.2.2.2; rw [h1] at h4; rcases h4 with h | h <;> cases h
      · rfl
      · exact absurd ⟨h1, by rw [← hlt']; exact h2⟩ hx2
    · push_neg at hl
      exfalso
      have : (g (t + 1)).lt = (g t).lt := by
        rw [hR.step, he]; show (gs (g t) (tr t) (bit t) (.compute i)).lt = _; rw [gs_compute_not hl]
      rw [this, h1] at h2; cases h2
  · push_neg at hc
    exfalso
    rw [lt_unchanged hR hI0 hTri t hc, h1] at h2; cases h2

/-- In all S the record does not change. -/
theorem recR_S (t : ℕ) (h1 : modeOf (g t).lt = .S) (h2 : modeOf (g (t + 1)).lt = .S) :
    recR g ev R₀ (t + 1) = recR g ev R₀ t := by
  show nextR (g t) (recR g ev R₀ t) (ev t) = _
  cases he : ev t with
  | compute i =>
    by_cases hl : ∃ τ b cf, (g t).ph i = .looked τ b cf
    · obtain ⟨τ, b, cf, hph⟩ := hl
      rw [nextR_compute hph]
      split_ifs with hx hy
      · exfalso
        have hlt : (g (t + 1)).lt i = (out4 cf i b).1 := by
          rw [hR.step, he]; exact EventAbs.gstep_compute_lt hph
        obtain ⟨hcf, -, -, -⟩ := hx.1
        have hTc := snapT hR hI0 hTri t hph
        rw [hcf] at hlt hTc
        rw [out4_tri hTc, simTri_allS (fun _ => rfl),
          if_pos (show electDest _ i ≠ (baseS _ i).1 from hx.2)] at hlt
        have := (modeOf_S_iff.1 h2) i
        rw [hlt] at this
        exact cS_ne_cM this.symm
      · rw [h1] at hy; cases hy.1
      · rfl
    · push_neg at hl; rw [nextR_compute_not hl]
  | _ => rfl

theorem S_ends (t : ℕ) : ¬ ∀ s ≥ t, modeOf (g s).lt = .S := by
  intro hf
  have hconst : ∀ s ≥ t, recR g ev R₀ s = recR g ev R₀ t := by
    intro s hs
    induction s, hs using Nat.le_induction with
    | base => rfl
    | succ s hs ih => rw [recR_S hR hI0 hTri s (hf s hs) (hf (s + 1) (by omega)), ih]
  obtain ⟨i, hi⟩ := enabled_exists _ (inv_all hR hI0 hTri t).base
  obtain ⟨l, c, hl, hlc, hph, hev⟩ := EventAbs.activity hR i t
  have hcur : cur (g l) = baseS (recR g ev R₀ t) := by
    rw [cur_eq_baseS (inv_all hR hI0 hTri l) (hf l hl), hconst l hl]
  have hlt := EventAbs.light_after hR hph hev
  rw [hcur, out4_tri (inv_all hR hI0 hTri t).base, simTri_allS (fun _ => rfl),
    if_pos (show electDest _ i ≠ (baseS _ i).1 from hi)] at hlt
  have := (modeOf_S_iff.1 (hf (c + 1) (by omega))) i
  rw [hlt] at this
  exact cS_ne_cM this.symm

/-- A re-entry into all S is a round of ElectOneLDS: the potential of the base drops. -/
theorem phi_drop (t : ℕ) (h1 : modeOf (g t).lt = .ES) (h2 : modeOf (g (t + 1)).lt = .S) :
    phi (baseS (recR g ev R₀ (t + 1))) < phi (baseS (recR g ev R₀ t)) := by
  rw [recR_rebase hR hI0 hTri t h1 h2]
  set R := recR g ev R₀ t
  have hI := inv_all hR hI0 hTri t
  have hnoM : ∀ j, (g t).lt j ≠ cM := by have := hI.ph_ok; rw [h1] at this; exact this.2
  have hy : ∀ i, (g t).pos i = (baseS R i).1 ∨ (electDest (baseS R) i ≠ (baseS R i).1 ∧
      ∃ τ, (g t).pos i = stopPoint (baseS R i).1 (electDest (baseS R) i) τ 1) := by
    intro i
    by_cases hi : i ∈ R.X
    · right
      obtain ⟨hen, τ, hyi⟩ := hI.ex i hi
      have hp : (g t).pos i = R.y i := by
        rcases hI.pos_y i hi with h | ⟨-, h⟩
        · exact h
        · exact absurd h (hnoM i)
      exact ⟨hen, τ, by rw [hp, hyi]; rfl⟩
    · left; exact hI.pos_out i hi
  have hmove : ∃ i, (g t).pos i ≠ (baseS R i).1 := by
    obtain ⟨i, hi⟩ := hI.x_ne (by rw [h1]; intro h; cases h)
    obtain ⟨hen, τ, hyi⟩ := hI.ex i hi
    have hp : (g t).pos i = R.y i := by
      rcases hI.pos_y i hi with h' | ⟨-, h'⟩
      · exact h'
      · exact absurd h' (hnoM i)
    exact ⟨i, by rw [hp, hyi]; exact stopPoint_ne hen τ⟩
  rcases tri_round (baseS R) (g t).pos hy hmove with h | h
  · exfalso; apply hTri t
    exact (onLine_iff_pos _ _ (fun i => rfl)).1 h
  · exact h

/-- **The triangle phase ends**: the robots are on one line at some time. -/
theorem tri_false : False := by
  let pf : ℕ → ℕ := fun t => phi (baseS (recR g ev R₀ t))
  have hmono : ∀ t, pf (t + 1) ≤ pf t := by
    intro t
    by_cases hc : modeOf (g t).lt = .ES ∧ modeOf (g (t + 1)).lt = .S
    · exact (phi_drop hR hI0 hTri t hc.1 hc.2).le
    · rcases recR_step hR hI0 hTri t with h | ⟨h1, h2, -⟩
      · show phi (baseS _) ≤ phi (baseS _)
        have : baseS (recR g ev R₀ (t + 1)) = baseS (recR g ev R₀ t) := by
          funext i; simp [baseS, h]
        rw [this]
      · exact absurd ⟨h1, h2⟩ hc
  have hle : ∀ t s, t ≤ s → pf s ≤ pf t := by
    intro t s hts
    induction s, hts using Nat.le_induction with
    | base => exact le_rfl
    | succ s _ ih => exact (hmono s).trans ih
  -- every round ends with a re-entry into all S
  have hnext : ∀ t, ∃ s, t < s ∧ pf s < pf t := by
    intro t
    have hev : ∃ s ≥ t, modeOf (g s).lt = .ES ∧ modeOf (g (s + 1)).lt = .S := by
      by_contra hno
      push_neg at hno
      obtain ⟨t₁, ht₁, hm₁⟩ : ∃ t₁ ≥ t, modeOf (g t₁).lt ≠ .S := by
        by_contra hS; push_neg at hS; exact S_ends hR hI0 hTri t hS
      have hnS : ∀ s ≥ t₁, modeOf (g s).lt ≠ .S := by
        intro s hs
        induction s, hs using Nat.le_induction with
        | base => exact hm₁
        | succ s hs ih =>
          intro hS'
          rcases hm : modeOf (g s).lt with _ | _ | _ | _
          · exact ih hm
          · rcases mode_MS hR hI0 hTri s hm with h | h <;> rw [hS'] at h <;> cases h
          · rcases mode_ME hR hI0 hTri s hm with h | h <;> rw [hS'] at h <;> cases h
          · exact hno s (by omega) hm hS'
      obtain ⟨t₂, ht₂, hm₂⟩ : ∃ t₂ ≥ t₁, modeOf (g t₂).lt = .ME ∨ modeOf (g t₂).lt = .ES := by
        by_contra hx
        push_neg at hx
        apply MS_ends hR hI0 hTri t₁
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
          · exact mode_ME hR hI0 hTri s h
          · rcases mode_ES hR hI0 hTri s h with h' | h'
            · exact Or.inr h'
            · exact absurd h' (hnS (s + 1) (by omega))
      obtain ⟨t₃, ht₃, hm₃⟩ : ∃ t₃ ≥ t₂, modeOf (g t₃).lt = .ES := by
        by_contra hx
        push_neg at hx
        exact ME_ends hR hI0 hTri t₂ fun s hs => (hMEES s hs).resolve_right (hx s hs)
      apply ES_ends hR hI0 hTri t₃
      intro s hs
      induction s, hs using Nat.le_induction with
      | base => exact hm₃
      | succ s hs ih =>
        rcases mode_ES hR hI0 hTri s ih with h | h
        · exact h
        · exact absurd h (hnS (s + 1) (by omega))
    obtain ⟨s, hs, h1, h2⟩ := hev
    exact ⟨s + 1, by omega, lt_of_lt_of_le (phi_drop hR hI0 hTri s h1 h2) (hle t s hs)⟩
  choose nx hnx1 hnx2 using hnext
  let u : ℕ → ℕ := fun k => Nat.rec 0 (fun _ s => nx s) k
  obtain ⟨k, hk⟩ := @WellFounded.not_rel_apply_succ _ (· < ·) wellFounded_lt (fun k => pf (u k))
  exact hk (hnx2 (u k))

end Run


/-- **The triangle phase ends** in every fair run that starts with the invariant: at some time
the three robots are on one line. -/
theorem tri_phase_ends {g : ℕ → G3} {tr : ℕ → Fin 3 → ℝ} {bit : ℕ → Fin 3 → Bool}
    {ev : ℕ → Ev 3 P} {R₀ : Rd} (hR : EventAbs.IsRun out4 g tr bit ev) (hI0 : TInv (g 0) R₀) :
    ∃ t, OnLine (cur (g t)) := by
  by_contra h
  push_neg at h
  exact tri_false hR hI0 h

end MobilityMatters.Survey.Gathering.Nakai
