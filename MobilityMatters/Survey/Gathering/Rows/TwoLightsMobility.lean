module

public import MobilityMatters.Survey.Gathering.TwoLightsMobilityModel
public import MobilityMatters.Assemble.Plane.ComposeAdmissible
public import MobilityMatters.Survey.Gathering.TeamClass
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Order.WellFounded
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Rendezvous with a mobility fault: exactly three colours (hub task 7286)

The rows of the variant `two_lights_mobility` (two robots, full lights, at most one mobility fault,
ASYNC, rigid moves, no common compass or chirality) over `model_two_lights_mobility`
(`Survey/Gathering/TwoLightsMobilityModel.lean`).  Page numbers are those of arXiv v2 of
[Pramanick2025Mobility].

| source | Lean name | status |
|---|---|---|
| [Pramanick2025Mobility] Theorem 3, p. 14 (row `obligation_Pramanick2025Mobility_two_lights_mobility_0`) | `obligation_Pramanick2025Mobility_two_lights_mobility_0` | PROVED |
| [Pramanick2025Mobility] Theorem 2, p. 7 (row `obligation_lb_Pramanick2025Mobility_two_lights_mobility_0`) | `obligation_lb_Pramanick2025Mobility_two_lights_mobility_0` | PROVED |
| exactly 3 colours (row `obligation_optimal_colours_two_lights_mobility`) | `obligation_optimal_colours_two_lights_mobility` | PROVED |
| §3.1, p. 14, the algorithm | `threeColours` | DEFINITION (the paper's algorithm) |
| Theorem 3 on the runs, from every start, co-located starts included | `threeColours_gathers` | PROVED |
| Theorem 2 on the runs, from any two distinct points | `two_colours_fail` | PROVED |
| the class of the lower bound is met | `lower_bound_met` | PROVED |
| p. 14, `O(1)` epochs without a fault | none | NOT STATED (the survey's row says "finite") |
| p. 14, the robots terminate | none | NOT STATED (the model reads standing still for ever) |

**Theorem 3.**  Colours only go forward, OFF, MOVE, END, so both robots are END from some time on,
whatever the faults (`Traj.both_end`).  Without a fault every destination is the midpoint of the
start (`Traj.gathers_faultFree`).  With one, the non-faulty robot next looks at the faulty one,
which no longer moves, and joins it (`Traj.gathers_faulty`).

**Theorem 2.**  The adversary gives each robot, when it looks, the frame in which it is at the
origin and the other robot at `(1, 0)`.  A program is then a table from the two colours to a new
colour and a local destination (`Tab`).  The adversary uses single cycles, cycles of both robots
together, and overlapping cycles (`K.one`, `K.sync`, `K.over`, `K.over2`), always between
configurations with two distinct points.  The case analysis (`beats`) gives a loop without a fault,
or a configuration in which one fault stops all movement (`Stat`).  `stream` makes a fair infinite
schedule of the finite pieces.

**Differences from the proof in the paper.**
* The two frames are a half-turn apart, not mirror images.  Both are allowed, and destinations of
  equal colours again coincide only at the midpoint.
* The paper lists the pairs of moves that gather when both robots move together as (meet, stay) and
  (midpoint, midpoint).  Two other destinations can also coincide, for example a third and two
  thirds of the way.  `beats_mix` covers this case with single cycles.
* The table reads all destinations of the plane, and programs with one colour are included.

**Limits.**  Frames are chosen again at every activation (engine finding PE-frames-per-activation).
Theorem 3 does not use the clause that co-located robots act as one, and in the runs of Theorem 2
no robot looks while the two robots share a point, so neither depends on how that clause is read.
-/

namespace MobilityMatters.Survey.Gathering.RowsTwoLightsMobility

open Classical MobilityMatters MobilityMatters.Common MobilityMatters.Plane
open MobilityMatters.Formalization
open MobilityMatters.Assemble.Plane MobilityMatters.Assemble.PlaneEvents
open MobilityMatters.Survey.Gathering.Models

noncomputable section

/-! ## Two robots in global coordinates -/

/-- The other robot. -/
def oth (i : Fin 2) : Fin 2 := if i = 0 then 1 else 0

theorem oth_oth (i : Fin 2) : oth (oth i) = i := by fin_cases i <;> rfl

theorem oth_ne (i : Fin 2) : oth i ≠ i := by fin_cases i <;> decide

theorem ne_iff_oth {i k : Fin 2} : k ≠ i ↔ k = oth i := by
  fin_cases i <;> fin_cases k <;> decide

theorem eq_or_oth (i k : Fin 2) : k = i ∨ k = oth i := by
  by_cases h : k = i
  · exact Or.inl h
  · exact Or.inr (ne_iff_oth.1 h)

/-- The phase of a robot in global coordinates: a robot that has looked holds the colour and the
destination that its *Compute* will give. -/
inductive GPh (L : Type) where
  | idle : GPh L
  | looked (c : L) (y : P) : GPh L
  | moving (y : P) : GPh L

/-- The global state of the two robots: positions, colours, phases. -/
structure GS (L : Type) where
  /-- the positions -/
  pos : Fin 2 → P
  /-- the colours -/
  col : Fin 2 → L
  /-- the phases -/
  ph : Fin 2 → GPh L

variable {L : Type}

theorem GS.ext' {g h : GS L} (h1 : g.pos = h.pos) (h2 : g.col = h.col) (h3 : g.ph = h.ph) :
    g = h := by
  cases g; cases h; simp_all

/-- The effect of an event on a global state, when the robots of `imm` are immobile and a *Look* of
robot `i` leads to the colour and the destination `o i`. -/
def gstep (imm : Fin 2 → Prop) (o : Fin 2 → L × P) (g : GS L) : Ev 2 P → GS L
  | .idle => g
  | .look i =>
    match g.ph i with
    | .idle => ⟨g.pos, g.col, Function.update g.ph i (.looked (o i).1 (o i).2)⟩
    | _ => g
  | .compute i =>
    match g.ph i with
    | .looked c y => ⟨g.pos, Function.update g.col i c, Function.update g.ph i (.moving y)⟩
    | _ => g
  | .progress i q =>
    match g.ph i with
    | .moving y =>
      if imm i then g
      else if q ∈ segment ℝ (g.pos i) y then ⟨Function.update g.pos i q, g.col, g.ph⟩ else g
    | _ => g
  | .arrive i =>
    match g.ph i with
    | .moving y => ⟨Function.update g.pos i (if imm i then g.pos i else y), g.col,
        Function.update g.ph i .idle⟩
    | _ => g

section GStep

variable {imm : Fin 2 → Prop} {o : Fin 2 → L × P} {g : GS L} {i : Fin 2}

theorem gstep_look (h : g.ph i = .idle) : gstep imm o g (.look i) =
    ⟨g.pos, g.col, Function.update g.ph i (.looked (o i).1 (o i).2)⟩ := by
  simp only [gstep, h]

theorem gstep_look' (h : g.ph i ≠ .idle) : gstep imm o g (.look i) = g := by
  cases hp : g.ph i <;> simp_all [gstep]

theorem gstep_compute {c : L} {y : P} (h : g.ph i = .looked c y) :
    gstep imm o g (.compute i) =
      ⟨g.pos, Function.update g.col i c, Function.update g.ph i (.moving y)⟩ := by
  simp only [gstep, h]

theorem gstep_compute' (h : ∀ c y, g.ph i ≠ .looked c y) :
    gstep imm o g (.compute i) = g := by
  cases hp : g.ph i <;> simp_all [gstep]

theorem gstep_progress {q y : P} (h : g.ph i = .moving y) (hi : ¬ imm i)
    (hq : q ∈ segment ℝ (g.pos i) y) :
    gstep imm o g (.progress i q) = ⟨Function.update g.pos i q, g.col, g.ph⟩ := by
  simp only [gstep, h, hi, ite_false]
  exact ite_eq_left hq

theorem gstep_progress' {q : P}
    (h : ∀ y, g.ph i = .moving y → imm i ∨ q ∉ segment ℝ (g.pos i) y) :
    gstep imm o g (.progress i q) = g := by
  cases hp : g.ph i with
  | moving y =>
    rcases h y hp with h1 | h1
    · simp only [gstep, hp, h1, ite_true]
    · by_cases hi : imm i
      · simp only [gstep, hp, hi, ite_true]
      · simp only [gstep, hp, hi, ite_false]
        exact ite_eq_right h1
  | idle => simp only [gstep, hp]
  | looked c y => simp only [gstep, hp]

theorem gstep_arrive {y : P} (h : g.ph i = .moving y) : gstep imm o g (.arrive i) =
    ⟨Function.update g.pos i (if imm i then g.pos i else y), g.col,
      Function.update g.ph i .idle⟩ := by
  simp only [gstep, h]

theorem gstep_arrive' (h : ∀ y, g.ph i ≠ .moving y) : gstep imm o g (.arrive i) = g := by
  cases hp : g.ph i <;> simp_all [gstep]

/-- Robot `i` completes a cycle by the event `e`. -/
def Cmp (g : GS L) (e : Ev 2 P) (i : Fin 2) : Prop := e = .arrive i ∧ ∃ y, g.ph i = .moving y

/-- What an event does to robot `i`. -/
inductive Tr (imm : Fin 2 → Prop) (o : Fin 2 → L × P) (g g' : GS L) (e : Ev 2 P) (i : Fin 2) :
    Prop
  | same (h : ¬ Cmp g e i) (hp : g'.pos i = g.pos i) (hc : g'.col i = g.col i)
      (hh : g'.ph i = g.ph i) : Tr imm o g g' e i
  | look (h : g.ph i = .idle) (hp : g'.pos i = g.pos i) (hc : g'.col i = g.col i)
      (hh : g'.ph i = .looked (o i).1 (o i).2) : Tr imm o g g' e i
  | comp (c : L) (y : P) (h : g.ph i = .looked c y) (hp : g'.pos i = g.pos i)
      (hc : g'.col i = c) (hh : g'.ph i = .moving y) : Tr imm o g g' e i
  | prog (q y : P) (h : g.ph i = .moving y) (hi : ¬ imm i) (hq : q ∈ segment ℝ (g.pos i) y)
      (hp : g'.pos i = q) (hc : g'.col i = g.col i) (hh : g'.ph i = .moving y) :
      Tr imm o g g' e i
  | arr (y : P) (h : g.ph i = .moving y) (he : e = .arrive i)
      (hp : g'.pos i = if imm i then g.pos i else y)
      (hc : g'.col i = g.col i) (hh : g'.ph i = .idle) : Tr imm o g g' e i

theorem tr (imm : Fin 2 → Prop) (o : Fin 2 → L × P) (g : GS L) (e : Ev 2 P) (i : Fin 2) :
    Tr imm o g (gstep imm o g e) e i := by
  have stay : ∀ g', g' = g → ¬ Cmp g e i → Tr imm o g g' e i := by
    rintro _ rfl h; exact .same h rfl rfl rfl
  rcases e with _ | j | j | ⟨j, q⟩ | j
  · exact stay _ rfl (by rintro ⟨h, -⟩; cases h)
  · by_cases h : g.ph j = .idle
    · rw [gstep_look h]
      by_cases hj : j = i
      · subst hj; exact .look h rfl rfl (Function.update_self _ _ _)
      · exact .same (by rintro ⟨h, -⟩; cases h) rfl rfl (Function.update_of_ne (Ne.symm hj) _ _)
    · exact stay _ (gstep_look' h) (by rintro ⟨h, -⟩; cases h)
  · by_cases h : ∃ c y, g.ph j = .looked c y
    · obtain ⟨c, y, h⟩ := h
      rw [gstep_compute h]
      by_cases hj : j = i
      · subst hj
        exact .comp c y h rfl (Function.update_self _ _ _) (Function.update_self _ _ _)
      · exact .same (by rintro ⟨h, -⟩; cases h) rfl (Function.update_of_ne (Ne.symm hj) _ _)
          (Function.update_of_ne (Ne.symm hj) _ _)
    · exact stay _ (gstep_compute' fun c y hh => h ⟨c, y, hh⟩) (by rintro ⟨h, -⟩; cases h)
  · by_cases h : ∃ y, g.ph j = .moving y ∧ ¬ imm j ∧ q ∈ segment ℝ (g.pos j) y
    · obtain ⟨y, h, hi, hq⟩ := h
      rw [gstep_progress h hi hq]
      by_cases hj : j = i
      · subst hj; exact .prog q y h hi hq (Function.update_self _ _ _) rfl h
      · exact .same (by rintro ⟨h, -⟩; cases h) (Function.update_of_ne (Ne.symm hj) _ _) rfl rfl
    · refine stay _ (gstep_progress' fun y hy => ?_) (by rintro ⟨h, -⟩; cases h)
      by_contra hc
      push Not at hc
      exact h ⟨y, hy, hc.1, hc.2⟩
  · by_cases h : ∃ y, g.ph j = .moving y
    · obtain ⟨y, h⟩ := h
      rw [gstep_arrive h]
      by_cases hj : j = i
      · subst hj
        exact .arr y h rfl (Function.update_self _ _ _) rfl (Function.update_self _ _ _)
      · refine .same ?_ (Function.update_of_ne (Ne.symm hj) _ _) rfl
          (Function.update_of_ne (Ne.symm hj) _ _)
        rintro ⟨h, -⟩
        exact hj (by injection h)
    · refine stay _ (gstep_arrive' fun y hy => h ⟨y, hy⟩) ?_
      rintro ⟨he, y, hy⟩
      have : j = i := by injection he
      subst this
      exact h ⟨y, hy⟩

end GStep

/-! ## The engine in global coordinates -/

section Engine

variable (alg : PlaneAlgo axes_two_lights_mobility 2)

/-- The system of a two-robot program of the variant. -/
abbrev SysM := PlaneAlgo.system axes_two_lights_mobility alg
/-- The engine's algorithm of the program. -/
abbrev AlgM := PlaneAlgo.algorithm axes_two_lights_mobility alg
/-- The segments of the plane. -/
abbrev PthM := planePaths axes_two_lights_mobility alg
/-- A state of a run. -/
abbrev StM := EState (SysM alg) (planeState axes_two_lights_mobility.memory)

/-- The view of robot `i` in the configuration `cf`, with the frames of `a`. -/
def lview {c : ℕ} (a : PlaneAdv 2) (cf : Fin 2 → P × Fin c) (i : Fin 2) (n : ℕ) :
    LightView .none (Fin c) n :=
  ⟨(a.frames i).toLocal (cf i).1,
    Multiplicity.observe .none (visiblePositions .unlimited (a.frames i) (fun j => (cf j).1) i),
    some (cf i).2,
    Multiplicity.observe .none (((a.frames i).toLocal (cf i).1, (cf i).2) ::ₘ
      visibleColoredRobots .unlimited (a.frames i) (fun j => (cf j).1) (fun j => (cf j).2) i)⟩

/-- The colour and the global destination that robot `i` computes from the snapshot `cf` taken
with the frames of `a`. -/
def outG (a : PlaneAdv 2) (cf : Fin 2 → P × Fin alg.c) (i : Fin 2) : Fin alg.c × P :=
  ((alg.compute (lview a cf i 2)).2.1,
    (a.frames i).toGlobal (alg.compute (lview a cf i 2)).2.2)

/-- The global phase of a phase of the engine. -/
def absPh (i : Fin 2) : Phase (SysM alg) → GPh (Fin alg.c)
  | .idle => .idle
  | .looked a cf => .looked (outG alg a cf i).1 (outG alg a cf i).2
  | .moving y => .moving y

/-- The global state of a state of the engine. -/
def absS (s : StM alg) : GS (Fin alg.c) :=
  ⟨fun i => (s.conf i).1.1, fun i => (s.conf i).1.2, fun i => absPh alg i (s.phase i)⟩

variable {alg}

theorem absPh_idle {s : StM alg} {i : Fin 2} :
    (absS alg s).ph i = .idle ↔ s.phase i = .idle := by
  show absPh alg i (s.phase i) = _ ↔ _
  cases h : s.phase i <;> simp [absPh]

theorem absPh_looked {s : StM alg} {i : Fin 2} :
    (∃ c y, (absS alg s).ph i = .looked c y) ↔ ∃ a cf, s.phase i = .looked a cf := by
  show (∃ c y, absPh alg i (s.phase i) = _) ↔ _
  cases h : s.phase i <;> simp [absPh]

theorem absPh_moving {s : StM alg} {i : Fin 2} {y : P} :
    (absS alg s).ph i = .moving y ↔ s.phase i = .moving y := by
  show absPh alg i (s.phase i) = _ ↔ _
  cases h : s.phase i with
  | idle => simp [absPh]
  | looked a cf => simp [absPh]
  | moving z =>
    exact ⟨fun e => congrArg Phase.moving (GPh.moving.inj e),
      fun e => congrArg GPh.moving (Phase.moving.inj e)⟩

theorem absS_upd_ph (s : StM alg) (i : Fin 2) (x : Phase (SysM alg)) :
    (fun j => absPh alg j (Function.update s.phase i x j)) =
      Function.update (absS alg s).ph i (absPh alg i x) :=
  funext fun j => Function.apply_update (fun j => absPh alg j) s.phase i x j

theorem absS_upd_pos (s : StM alg) (i : Fin 2)
    (v : ((SysM alg).Pos × (SysM alg).Light) × planeState axes_two_lights_mobility.memory) :
    (fun j => ((Function.update s.conf i v j).1.1 : P)) =
      Function.update (absS alg s).pos i v.1.1 :=
  funext fun j => Function.apply_update
    (fun (_ : Fin 2) (w : ((SysM alg).Pos × (SysM alg).Light) ×
      planeState axes_two_lights_mobility.memory) => (w.1.1 : P)) s.conf i v j

theorem absS_upd_col (s : StM alg) (i : Fin 2)
    (v : ((SysM alg).Pos × (SysM alg).Light) × planeState axes_two_lights_mobility.memory) :
    (fun j => ((Function.update s.conf i v j).1.2 : Fin alg.c)) =
      Function.update (absS alg s).col i v.1.2 :=
  funext fun j => Function.apply_update
    (fun (_ : Fin 2) (w : ((SysM alg).Pos × (SysM alg).Light) ×
      planeState axes_two_lights_mobility.memory) => (w.1.2 : Fin alg.c)) s.conf i v j

/-- **The mobility runs of a program in global coordinates.** -/
theorem abs_mrun (s : StM alg) (d : MobilityData 2) (adv : (SysM alg).Adv) (t : ℕ)
    (ev : Ev 2 (SysM alg).Pos) :
    absS alg (s.mrun (AlgM alg) (PthM alg) d adv t ev) =
      gstep (d.Immobile t) (fun i => outG alg adv s.seen i) (absS alg s) ev := by
  rcases ev with _ | i | i | ⟨i, q⟩ | i
  · rfl
  · cases h : s.phase i with
    | idle =>
      have h1 : s.mrun (AlgM alg) (PthM alg) d adv t (.look i) =
          ⟨s.conf, Function.update s.phase i (.looked adv s.seen)⟩ := by
        rw [EState.mrun_look]; simp only [EState.run, h]
      rw [h1]
      refine Eq.trans ?_ (gstep_look (absPh_idle.2 h)).symm
      exact GS.ext' rfl rfl (absS_upd_ph s i _)
    | looked a cf =>
      have h1 : s.mrun (AlgM alg) (PthM alg) d adv t (.look i) = s := by
        rw [EState.mrun_look]; simp only [EState.run, h]
      rw [h1]
      exact (gstep_look' (fun hc => by rw [absPh_idle.1 hc] at h; cases h)).symm
    | moving y =>
      have h1 : s.mrun (AlgM alg) (PthM alg) d adv t (.look i) = s := by
        rw [EState.mrun_look]; simp only [EState.run, h]
      rw [h1]
      exact (gstep_look' (fun hc => by rw [absPh_idle.1 hc] at h; cases h)).symm
  · cases h : s.phase i with
    | looked a cf =>
      have h1 : s.mrun (AlgM alg) (PthM alg) d adv t (.compute i) =
          ⟨Function.update s.conf i (((s.conf i).1.1, (outG alg a cf i).1),
              (alg.compute (lview a cf i 2)).1),
            Function.update s.phase i (.moving (outG alg a cf i).2)⟩ := by
        rw [EState.mrun_compute]; simp only [EState.run, h]; rfl
      rw [h1]
      refine Eq.trans ?_ (gstep_compute (c := (outG alg a cf i).1) (y := (outG alg a cf i).2)
        (show absPh alg i (s.phase i) = _ by rw [h]; rfl)).symm
      refine GS.ext' ?_ (absS_upd_col s i _) (absS_upd_ph s i _)
      exact (absS_upd_pos s i _).trans (Function.update_eq_self i _)
    | idle =>
      have h1 : s.mrun (AlgM alg) (PthM alg) d adv t (.compute i) = s := by
        rw [EState.mrun_compute]; simp only [EState.run, h]
      rw [h1]
      refine (gstep_compute' (fun c y hc => ?_)).symm
      obtain ⟨a, cf, h'⟩ := absPh_looked.1 ⟨c, y, hc⟩
      rw [h'] at h; cases h
    | moving y =>
      have h1 : s.mrun (AlgM alg) (PthM alg) d adv t (.compute i) = s := by
        rw [EState.mrun_compute]; simp only [EState.run, h]
      rw [h1]
      refine (gstep_compute' (fun c y hc => ?_)).symm
      obtain ⟨a, cf, h'⟩ := absPh_looked.1 ⟨c, y, hc⟩
      rw [h'] at h; cases h
  · by_cases hm : ∃ y : P, s.phase i = .moving y ∧ ¬ d.Immobile t i ∧
        q ∈ segment (E := P) ℝ (s.conf i).1.1 y
    · obtain ⟨y, h, hi, hq⟩ := hm
      have h1 : s.mrun (AlgM alg) (PthM alg) d adv t (.progress i q) =
          ⟨Function.update s.conf i ((q, (s.conf i).1.2), (s.conf i).2), s.phase⟩ := by
        simp only [EState.mrun, hi, ite_false, EState.run, h]
        exact ite_eq_left hq
      rw [h1]
      refine Eq.trans ?_ (gstep_progress (absPh_moving.2 h) hi hq).symm
      refine GS.ext' (absS_upd_pos s i _) ?_ rfl
      exact (absS_upd_col s i _).trans (Function.update_eq_self i _)
    · have h1 : s.mrun (AlgM alg) (PthM alg) d adv t (.progress i q) = s := by
        by_cases hi : d.Immobile t i
        · simp only [EState.mrun, hi, ite_true]
        · simp only [EState.mrun, hi, ite_false, EState.run]
          cases h : s.phase i with
          | moving y => exact ite_eq_right (fun hq => hm ⟨y, h, hi, hq⟩)
          | idle => rfl
          | looked a cf => rfl
      rw [h1]
      refine (gstep_progress' (fun y hy => ?_)).symm
      by_contra hc
      push Not at hc
      exact hm ⟨y, absPh_moving.1 hy, hc.1, hc.2⟩
  · by_cases hm : ∃ y : P, s.phase i = .moving y
    · obtain ⟨y, h⟩ := hm
      have h1 : s.mrun (AlgM alg) (PthM alg) d adv t (.arrive i) =
          ⟨Function.update s.conf i (((if d.Immobile t i then (s.conf i).1.1 else y),
            (s.conf i).1.2), (s.conf i).2), Function.update s.phase i .idle⟩ := by
        by_cases hi : d.Immobile t i
        · simp only [EState.mrun, hi, ite_true, h]
          exact EState.ext' (Function.update_eq_self i s.conf).symm rfl
        · have h2 : s.mrun (AlgM alg) (PthM alg) d adv t (.arrive i) =
              ⟨Function.update s.conf i ((y, (s.conf i).1.2), (s.conf i).2),
                Function.update s.phase i .idle⟩ := by
            simp only [EState.mrun, hi, ite_false, EState.run, h]
          exact h2.trans (congrArg (fun z : P =>
            (⟨Function.update s.conf i ((z, (s.conf i).1.2), (s.conf i).2),
              Function.update s.phase i .idle⟩ : StM alg)) (ite_eq_right hi).symm)
      rw [h1]
      refine Eq.trans ?_ (gstep_arrive (absPh_moving.2 h)).symm
      refine GS.ext' (absS_upd_pos s i _) ?_ (absS_upd_ph s i _)
      exact (absS_upd_col s i _).trans (Function.update_eq_self i _)
    · have h1 : s.mrun (AlgM alg) (PthM alg) d adv t (.arrive i) = s := by
        by_cases hi : d.Immobile t i
        · simp only [EState.mrun, hi, ite_true]
          cases h : s.phase i with
          | moving y => exact absurd ⟨y, h⟩ hm
          | idle => rfl
          | looked a cf => rfl
        · simp only [EState.mrun, hi, ite_false, EState.run]
          cases h : s.phase i with
          | moving y => exact absurd ⟨y, h⟩ hm
          | idle => rfl
          | looked a cf => rfl
      rw [h1]
      exact (gstep_arrive' (fun y hy => hm ⟨y, absPh_moving.1 hy⟩)).symm

variable (r : PlaneMobilityRun axes_two_lights_mobility alg)

/-- The global state of a run at time `t`. -/
def gst (t : ℕ) : GS (Fin alg.c) := absS alg (MRun.state r t)

theorem gst_succ (t : ℕ) : gst r (t + 1) =
    gstep (r.data.Immobile t) (fun i => outG alg (r.adv t) (MRun.state r t).seen i) (gst r t)
      (r.ev t) := abs_mrun _ _ _ _ _

theorem gst_completes {t : ℕ} {i : Fin 2} : MRun.Completes r t i ↔ Cmp (gst r t) (r.ev t) i :=
  and_congr_right fun _ => exists_congr fun _ => absPh_moving.symm

end Engine

/-! ## Theorem 3: the three-colour algorithm -/

section Upper

/-- The new colour of the algorithm of [Pramanick2025Mobility] §3.1 (p. 14) from the own colour and
the other robot's colour; `0` is OFF, `1` is MOVE, `2` is END. -/
def ruleCol (c c' : Fin 3) : Fin 3 := if c = 0 then (if c' = 1 then 0 else 1) else 2

/-- The destination of the algorithm of §3.1 (p. 14), for a robot at `p` that sees the other robot
at `q`: OFF/OFF goes to the midpoint, OFF/END and END/END go to the other robot, the others stay. -/
def ruleDst (p q : P) (c c' : Fin 3) : P :=
  if c = 0 ∧ c' = 0 then Plane.midpoint p q else if c ≠ 1 ∧ c' = 2 then q else p

/-- The robot seen by the other robot in a view with full lights: the pair that is not the
observer's own, or the observer's own pair when there is no other one. -/
def seenOther (v : LightView .none (Fin 3) 0) : P × Fin 3 :=
  let own := (v.own, v.ownLight.getD 0)
  let S : Finset (P × Fin 3) := v.othersLights
  if h : (S.erase own).Nonempty then Classical.choose h else own

/-- The **program** of [Pramanick2025Mobility] §3.1 (p. 14): the paper's algorithm.  Two cases the
text leaves out are fixed as "stay": an OFF robot that shares its point with an END robot turns
MOVE there, and a terminated robot (both END at one point) keeps its colour and its place. -/
def threeColours : PlaneUniformProgram axes_two_lights_mobility where
  c := 3
  init := fun _ => false
  initLight := (0 : Fin 3)
  compute := fun _ (v : LightView .none (Fin 3) 0) =>
    (fun _ => false, ruleCol (v.ownLight.getD 0) (seenOther v).2,
      ruleDst v.own (seenOther v).1 (v.ownLight.getD 0) (seenOther v).2)

/-- The program of two robots. -/
abbrev alg3 (F : Multiset P) : PlaneAlgo axes_two_lights_mobility 2 :=
  (PlaneUniformProgram.run threeColours 2).at F

theorem lview_others (a : PlaneAdv 2) (cf : Fin 2 → P × Fin 3) (i : Fin 2) :
    ((lview a cf i 0).othersLights : Finset (P × Fin 3)) =
      {((a.frames i).toLocal (cf i).1, (cf i).2),
        ((a.frames i).toLocal (cf (oth i)).1, (cf (oth i)).2)} := by
  ext x
  change x ∈ Multiplicity.observe .none _ ↔ _
  rw [Multiplicity.observe_none_mem]
  simp only [Multiset.mem_cons, visibleColoredRobots, Multiset.mem_map, Finset.mem_val,
    visibleRobots, Finset.mem_filter, Finset.mem_univ, Visibility.Sees, SeesUnlimited,
    and_true, true_and, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (h | ⟨j, hj, h⟩)
    · exact Or.inl h
    · rw [ne_iff_oth.1 hj] at h
      exact Or.inr h.symm
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr ⟨oth i, oth_ne i, h.symm⟩

theorem seenOther_lview (a : PlaneAdv 2) (cf : Fin 2 → P × Fin 3) (i : Fin 2) :
    seenOther (lview a cf i 0) =
      ((a.frames i).toLocal (cf (oth i)).1, (cf (oth i)).2) := by
  let x : P × Fin 3 := ((a.frames i).toLocal (cf i).1, (cf i).2)
  let y : P × Fin 3 := ((a.frames i).toLocal (cf (oth i)).1, (cf (oth i)).2)
  show (if h : (Finset.erase ((lview a cf i 0).othersLights : Finset (P × Fin 3)) x).Nonempty
    then Classical.choose h else x) = y
  have hset : ((lview a cf i 0).othersLights : Finset (P × Fin 3)) = {x, y} := lview_others a cf i
  have key : ∀ T : Finset (P × Fin 3), T = {x, y} →
      (if h : (T.erase x).Nonempty then Classical.choose h else x) = y := by
    rintro _ rfl
    by_cases hxy : y = x
    · rw [hxy]; simp
    · have hs : ({x, y} : Finset (P × Fin 3)).erase x = {y} := by
        ext z
        simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨h1, h2 | h2⟩
          · exact absurd h2 h1
          · exact h2
        · rintro rfl; exact ⟨hxy, Or.inr rfl⟩
      have hn : (({x, y} : Finset (P × Fin 3)).erase x).Nonempty := by rw [hs]; simp
      rw [dite_eq_left hn]
      have h1 := Classical.choose_spec hn
      generalize Classical.choose hn = z at h1 ⊢
      rw [hs] at h1
      exact Finset.mem_singleton.1 h1
  exact key _ hset

/-- The rule commutes with the frames. -/
theorem ruleDst_frame (F : Frame) (p q : P) (c c' : Fin 3) :
    F.toGlobal (ruleDst (F.toLocal p) (F.toLocal q) c c') = ruleDst p q c c' := by
  unfold ruleDst
  split_ifs <;> simp only [Frame.toGlobal_toLocal, Frame.toLocal_toGlobal_midpoint]

/-- **The program in global coordinates.** -/
theorem out_alg3 (F : Multiset P) (a : PlaneAdv 2) (cf : Fin 2 → P × Fin 3) (i : Fin 2) :
    outG (alg3 F) a cf i = (ruleCol (cf i).2 (cf (oth i)).2,
      ruleDst (cf i).1 (cf (oth i)).1 (cf i).2 (cf (oth i)).2) := by
  show (ruleCol (cf i).2 (seenOther (lview a cf i 0)).2,
    (a.frames i).toGlobal (ruleDst ((a.frames i).toLocal (cf i).1)
      (seenOther (lview a cf i 0)).1 (cf i).2 (seenOther (lview a cf i 0)).2)) = _
  rw [seenOther_lview]
  exact congrArg _ (ruleDst_frame _ _ _ _ _)

/-- What robot `i` computes when it looks at the state `g`. -/
def ruleOut (g : GS (Fin 3)) (i : Fin 2) : Fin 3 × P :=
  (ruleCol (g.col i) (g.col (oth i)), ruleDst (g.pos i) (g.pos (oth i)) (g.col i) (g.col (oth i)))

/-- A fair trajectory of the algorithm of §3.1 with the fault data `d`, both robots OFF at the
start. -/
structure Traj (g : ℕ → GS (Fin 3)) (ev : ℕ → Ev 2 P) (d : MobilityData 2) : Prop where
  step : ∀ t, g (t + 1) = gstep (d.Immobile t) (ruleOut (g t)) (g t) (ev t)
  fair : ∀ i T, ∃ t ≥ T, Cmp (g t) (ev t) i
  ph0 : ∀ i, (g 0).ph i = .idle
  col0 : ∀ i, (g 0).col i = 0

theorem ruleCol_ge : ∀ c c' : Fin 3, c ≤ ruleCol c c' := by unfold ruleCol; decide

theorem ruleCol_fixed : ∀ a b : Fin 3, a = ruleCol a b → b = ruleCol b a → a = 2 ∧ b = 2 := by
  unfold ruleCol; decide

theorem midpoint_comm' (p q : P) : Plane.midpoint p q = Plane.midpoint q p := by
  unfold Plane.midpoint; rw [add_comm]

theorem mem_segment_self {q p : P} (h : q ∈ segment ℝ p p) : q = p := by
  rw [segment_same] at h; exact h

namespace Traj

variable {g : ℕ → GS (Fin 3)} {ev : ℕ → Ev 2 P} {d : MobilityData 2} (h : Traj g ev d)
include h

theorem tr' (t : ℕ) (i : Fin 2) :
    Tr (d.Immobile t) (ruleOut (g t)) (g t) (g (t + 1)) (ev t) i := by
  rw [h.step t]; exact tr _ _ _ _ _

theorem own (i : Fin 2) : ∀ t c y, (g t).ph i = .looked c y → (g t).col i ≤ c := by
  intro t
  induction t with
  | zero => intro c y hc; rw [h.ph0 i] at hc; cases hc
  | succ t ih =>
    intro c y hc
    rcases h.tr' t i with ⟨-, -, h2, h3⟩ | ⟨-, -, h2, h3⟩ | ⟨c', y', -, -, -, h3⟩ |
      ⟨q, y', -, -, -, -, -, h3⟩ | ⟨y', -, -, -, -, h3⟩
    · rw [h3] at hc; rw [h2]; exact ih c y hc
    · rw [h3] at hc
      injection hc with hc1 _
      rw [h2, ← hc1]
      exact ruleCol_ge _ _
    · rw [h3] at hc; cases hc
    · rw [h3] at hc; cases hc
    · rw [h3] at hc; cases hc

/-- Colours never go back: OFF, MOVE, END. -/
theorem col_mono (i : Fin 2) : Monotone fun t => (g t).col i := by
  refine monotone_nat_of_le_succ fun t => ?_
  show (g t).col i ≤ (g (t + 1)).col i
  rcases h.tr' t i with ⟨-, -, h2, -⟩ | ⟨-, -, h2, -⟩ | ⟨c, y, h0, -, h2, -⟩ |
    ⟨q, y, -, -, -, -, h2, -⟩ | ⟨y, -, -, -, h2, -⟩
  · exact h2.ge
  · exact h2.ge
  · rw [h2]; exact h.own i t c y h0
  · exact h2.ge
  · exact h2.ge

theorem col_const (i : Fin 2) : ∃ T, ∀ t ≥ T, (g t).col i = (g T).col i := by
  obtain ⟨m, ⟨T, rfl⟩, hm⟩ := (wellFounded_gt (α := Fin 3)).has_min
    (Set.range fun t => (g t).col i) ⟨_, 0, rfl⟩
  refine ⟨T, fun t ht => le_antisymm (not_lt.1 (hm _ ⟨t, rfl⟩)) (h.col_mono i ht)⟩

/-- **A full cycle after time `s`**: a *Look* at `t₁ ≥ s`, its *Compute* at `t₂`, and the end of its
*Move* at `t`. -/
theorem cycle (i : Fin 2) (s : ℕ) : ∃ t₁ t₂ t, s ≤ t₁ ∧ t₁ < t₂ ∧ t₂ < t ∧
    (g (t₂ + 1)).col i = (ruleOut (g t₁) i).1 ∧ ev t = .arrive i ∧
    (g t).ph i = .moving (ruleOut (g t₁) i).2 := by
  obtain ⟨s₀, hs₀, he₀, y₀, hy₀⟩ := h.fair i s
  have base : (g (s₀ + 1)).ph i = .idle := by
    rcases h.tr' s₀ i with ⟨h1, -, -, -⟩ | ⟨h1, -, -, -⟩ | ⟨c, y, h1, -, -, -⟩ |
      ⟨q, y, h1, -, -, -, -, -⟩ | ⟨y, -, -, -, -, h3⟩
    · exact absurd ⟨he₀, y₀, hy₀⟩ h1
    · rw [hy₀] at h1; cases h1
    · rw [hy₀] at h1; cases h1
    · have hst := h.step s₀
      rw [he₀, gstep_arrive hy₀] at hst
      rw [hst]; exact Function.update_self _ _ _
    · exact h3
  have key : ∀ n, (g (s₀ + 1 + n)).ph i = .idle ∨
      (∃ t₁, s ≤ t₁ ∧ t₁ < s₀ + 1 + n ∧
        (g (s₀ + 1 + n)).ph i = .looked (ruleOut (g t₁) i).1 (ruleOut (g t₁) i).2) ∨
      (∃ t₁ t₂, s ≤ t₁ ∧ t₁ < t₂ ∧ t₂ < s₀ + 1 + n ∧
        (g (t₂ + 1)).col i = (ruleOut (g t₁) i).1 ∧
        (g (s₀ + 1 + n)).ph i = .moving (ruleOut (g t₁) i).2) := by
    intro n
    induction n with
    | zero => exact Or.inl base
    | succ n ih =>
      show (g (s₀ + 1 + n + 1)).ph i = .idle ∨ _
      rcases h.tr' (s₀ + 1 + n) i with ⟨-, -, -, h3⟩ | ⟨-, -, -, h3⟩ | ⟨c, y, h0, -, h2, h3⟩ |
        ⟨q, y, h0, -, -, -, -, h3⟩ | ⟨y, -, -, -, -, h3⟩
      · rcases ih with h' | ⟨t₁, a1, a2, a3⟩ | ⟨t₁, t₂, a1, a2, a3, a4, a5⟩
        · exact Or.inl (h3.trans h')
        · exact Or.inr (Or.inl ⟨t₁, a1, by omega, h3.trans a3⟩)
        · exact Or.inr (Or.inr ⟨t₁, t₂, a1, a2, by omega, a4, h3.trans a5⟩)
      · exact Or.inr (Or.inl ⟨s₀ + 1 + n, by omega, by omega, h3⟩)
      · rcases ih with h' | ⟨t₁, a1, a2, a3⟩ | ⟨t₁, t₂, a1, a2, a3, a4, a5⟩
        · rw [h'] at h0; cases h0
        · rw [a3] at h0
          injection h0 with e1 e2
          exact Or.inr (Or.inr ⟨t₁, s₀ + 1 + n, a1, a2, by omega, h2.trans e1.symm,
            by rw [e2]; exact h3⟩)
        · rw [a5] at h0; cases h0
      · rcases ih with h' | ⟨t₁, a1, a2, a3⟩ | ⟨t₁, t₂, a1, a2, a3, a4, a5⟩
        · rw [h'] at h0; cases h0
        · rw [a3] at h0; cases h0
        · exact Or.inr (Or.inr ⟨t₁, t₂, a1, a2, by omega, a4, by rw [← a5, h0]; exact h3⟩)
      · exact Or.inl h3
  obtain ⟨t, ht, he, y, hy⟩ := h.fair i (s₀ + 1)
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le ht
  rcases key n with h' | ⟨t₁, a1, a2, a3⟩ | ⟨t₁, t₂, a1, a2, a3, a4, a5⟩
  · rw [h'] at hy; cases hy
  · rw [a3] at hy; cases hy
  · exact ⟨t₁, t₂, _, a1, a2, a3, a4, he, a5⟩

/-- **Both robots are END from some time on**, whatever the faults. -/
theorem both_end : ∃ T, ∀ t ≥ T, ∀ i, (g t).col i = 2 := by
  obtain ⟨T0, h0⟩ := h.col_const 0
  obtain ⟨T1, h1⟩ := h.col_const 1
  have hc : ∀ i, ∀ t ≥ max T0 T1, (g t).col i = (g (max T0 T1)).col i := by
    intro i t ht
    fin_cases i
    · exact (h0 t (le_trans (le_max_left _ _) ht)).trans (h0 _ (le_max_left _ _)).symm
    · exact (h1 t (le_trans (le_max_right _ _) ht)).trans (h1 _ (le_max_right _ _)).symm
  set T := max T0 T1 with hT
  have hfix : ∀ i, (g T).col i = ruleCol ((g T).col i) ((g T).col (oth i)) := by
    intro i
    obtain ⟨t₁, t₂, t, a1, a2, a3, a4, -, -⟩ := h.cycle i T
    rw [hc i (t₂ + 1) (by omega)] at a4
    refine a4.trans ?_
    show ruleCol ((g t₁).col i) ((g t₁).col (oth i)) = _
    rw [hc i t₁ a1, hc (oth i) t₁ a1]
  have h2 := ruleCol_fixed _ _ (hfix 0) (hfix 1)
  refine ⟨T, fun t ht i => ?_⟩
  rw [hc i t ht]
  fin_cases i
  · exact h2.1
  · exact h2.2

/-- **A fault**: the non-faulty robot joins the faulty one. -/
theorem gathers_faulty (j : Fin 2) (hd : d.faulty = {j}) :
    ∃ T, ∀ t ≥ T, ∀ i, (g t).pos i = (g (d.faultAt j)).pos j := by
  obtain ⟨T0, hE⟩ := h.both_end
  have hj : ∀ t, d.faultAt j ≤ t → (g t).pos j = (g (d.faultAt j)).pos j := by
    intro t ht
    induction ht with
    | refl => rfl
    | @step t ht ih =>
      have him : d.Immobile t j := ⟨by rw [hd]; rfl, ht⟩
      rcases h.tr' t j with ⟨-, h1, -, -⟩ | ⟨-, h1, -, -⟩ | ⟨c, y, -, h1, -, -⟩ |
        ⟨q, y, -, hi, -, -, -, -⟩ | ⟨y, -, -, h1, -, -⟩
      · exact h1.trans ih
      · exact h1.trans ih
      · exact h1.trans ih
      · exact absurd him hi
      · rw [ite_eq_left him] at h1; exact h1.trans ih
  set q := (g (d.faultAt j)).pos j with hq
  have hni : ∀ t, ¬ d.Immobile t (oth j) := by
    rintro t ⟨h1, -⟩
    rw [hd] at h1
    exact oth_ne j h1
  set T := max T0 (d.faultAt j) with hT
  have hout : ∀ t ≥ T, ruleOut (g t) (oth j) = (2, q) := by
    intro t ht
    have e1 := hE t (le_trans (le_max_left _ _) ht) (oth j)
    have e2 := hE t (le_trans (le_max_left _ _) ht) j
    have e3 := hj t (le_trans (le_max_right _ _) ht)
    simp only [ruleOut, oth_oth, e1, e2, e3]
    simp [ruleCol, ruleDst]
  obtain ⟨t₁, t₂, t, a1, a2, a3, -, a5, a6⟩ := h.cycle (oth j) T
  rw [hout t₁ a1] at a6
  have key : ∀ n, (g (t + 1 + n)).pos (oth j) = q ∧ ((g (t + 1 + n)).ph (oth j) = .idle ∨
      (g (t + 1 + n)).ph (oth j) = .looked 2 q ∨ (g (t + 1 + n)).ph (oth j) = .moving q) := by
    intro n
    induction n with
    | zero =>
      have hst := h.step t
      rw [a5, gstep_arrive a6, ite_eq_right (hni t)] at hst
      rw [add_zero, hst]
      exact ⟨Function.update_self _ _ _, Or.inl (Function.update_self _ _ _)⟩
    | succ n ih =>
      obtain ⟨ih1, ih2⟩ := ih
      show (g (t + 1 + n + 1)).pos (oth j) = q ∧ _
      rcases h.tr' (t + 1 + n) (oth j) with ⟨-, h1, -, h3⟩ | ⟨-, h1, -, h3⟩ |
        ⟨c, y, h0, h1, -, h3⟩ | ⟨x, y, h0, -, hx, h1, -, h3⟩ | ⟨y, h0, -, h1, -, h3⟩
      · refine ⟨h1.trans ih1, ?_⟩
        rw [show (g (t + 1 + (n + 1))).ph (oth j) = _ from h3]; exact ih2
      · refine ⟨h1.trans ih1, Or.inr (Or.inl ?_)⟩
        rw [hout (t + 1 + n) (by omega)] at h3; exact h3
      · refine ⟨h1.trans ih1, Or.inr (Or.inr ?_)⟩
        rcases ih2 with h' | h' | h' <;> rw [h'] at h0
        · cases h0
        · injection h0 with _ e2
          rw [e2]; exact h3
        · cases h0
      · rcases ih2 with h' | h' | h' <;> rw [h'] at h0
        · cases h0
        · cases h0
        · injection h0 with e1
          rw [← e1, ih1] at hx
          exact ⟨h1.trans (mem_segment_self hx), Or.inr (Or.inr (by rw [e1]; exact h3))⟩
      · rw [ite_eq_right (hni _)] at h1
        rcases ih2 with h' | h' | h' <;> rw [h'] at h0
        · cases h0
        · cases h0
        · injection h0 with e1
          exact ⟨by rw [e1]; exact h1, Or.inl h3⟩
  refine ⟨t + 1, fun u hu i => ?_⟩
  rcases eq_or_oth j i with rfl | rfl
  · exact hj u (by omega)
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hu
    exact (key n).1

/-- What holds for a robot of a fault-free run: OFF at its start `p`, or MOVE on its way to the
midpoint `m` or there, or END at `m`. -/
def Fine (m p : P) (g : GS (Fin 3)) (i : Fin 2) : Prop :=
  (g.col i = 0 ∧ g.pos i = p ∧
    (g.ph i = .idle ∨ g.ph i = .looked 0 p ∨ g.ph i = .looked 1 m ∨ g.ph i = .moving p)) ∨
  (g.col i = 1 ∧ (g.ph i = .moving m ∨
    (g.pos i = m ∧ (g.ph i = .idle ∨ g.ph i = .looked 2 m)))) ∨
  (g.col i = 2 ∧ g.pos i = m ∧ (g.ph i = .idle ∨ g.ph i = .looked 2 m ∨ g.ph i = .moving m))

/-- **No fault**: both robots go to the midpoint of the start and stay there. -/
theorem gathers_faultFree (hd : d.faulty = ∅) :
    ∃ T, ∀ t ≥ T, ∀ i, (g t).pos i = Plane.midpoint ((g 0).pos 0) ((g 0).pos 1) := by
  set m := Plane.midpoint ((g 0).pos 0) ((g 0).pos 1) with hm
  have hmid : ∀ i, Plane.midpoint ((g 0).pos i) ((g 0).pos (oth i)) = m := by
    intro i
    fin_cases i
    · rfl
    · exact midpoint_comm' _ _
  have hni : ∀ t i, ¬ d.Immobile t i := by
    rintro t i ⟨h1, -⟩
    rw [hd] at h1; exact h1
  have inv : ∀ t i, Fine m ((g 0).pos i) (g t) i := by
    intro t
    induction t with
    | zero => intro i; exact Or.inl ⟨h.col0 i, rfl, Or.inl (h.ph0 i)⟩
    | succ t ih =>
      intro i
      have hi := ih i
      have ho := ih (oth i)
      rcases h.tr' t i with ⟨-, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ | ⟨c, y, h0, h1, h2, h3⟩ |
        ⟨x, y, h0, -, hx, h1, h2, h3⟩ | ⟨y, h0, -, h1, h2, h3⟩
      · unfold Fine at hi ⊢
        rw [h1, h2, h3]; exact hi
      · -- a Look
        have hO : (ruleOut (g t) i).1 = ruleCol ((g t).col i) ((g t).col (oth i)) := rfl
        have hD : (ruleOut (g t) i).2 = ruleDst ((g t).pos i) ((g t).pos (oth i)) ((g t).col i)
          ((g t).col (oth i)) := rfl
        rcases hi with ⟨c1, c2, -⟩ | ⟨c1, c2⟩ | ⟨c1, c2, -⟩
        · refine Or.inl ⟨h2.trans c1, h1.trans c2, ?_⟩
          rcases ho with ⟨d1, d2, -⟩ | ⟨d1, -⟩ | ⟨d1, d2, -⟩
          · refine Or.inr (Or.inr (Or.inl ?_))
            rw [h3, hO, hD, c1, d1, c2, d2]
            simp [ruleCol, ruleDst, hmid i]
          · refine Or.inr (Or.inl ?_)
            rw [h3, hO, hD, c1, d1, c2]
            simp [ruleCol, ruleDst]
          · refine Or.inr (Or.inr (Or.inl ?_))
            rw [h3, hO, hD, c1, d1, c2, d2]
            simp [ruleCol, ruleDst]
        · refine Or.inr (Or.inl ⟨h2.trans c1, Or.inr ?_⟩)
          rcases c2 with c2 | ⟨c2, -⟩
          · rw [h0] at c2; cases c2
          · refine ⟨h1.trans c2, Or.inr ?_⟩
            rw [h3, hO, hD, c1, c2]
            simp [ruleCol, ruleDst]
        · refine Or.inr (Or.inr ⟨h2.trans c1, h1.trans c2, Or.inr (Or.inl ?_)⟩)
          rcases ho with ⟨d1, d2, -⟩ | ⟨d1, -⟩ | ⟨d1, d2, -⟩
          · rw [h3, hO, hD, c1, d1, c2]; simp [ruleCol, ruleDst]
          · rw [h3, hO, hD, c1, d1, c2]; simp [ruleCol, ruleDst]
          · rw [h3, hO, hD, c1, d1, c2, d2]; simp [ruleCol, ruleDst]
      · -- a Compute
        rcases hi with ⟨c1, c2, c3 | c3 | c3 | c3⟩ | ⟨c1, c3 | ⟨c2, c3 | c3⟩⟩ |
          ⟨c1, c2, c3 | c3 | c3⟩ <;> rw [c3] at h0 <;>
          first
          | (cases h0; done)
          | skip
        · injection h0 with e1 e2
          exact Or.inl ⟨h2.trans e1.symm, h1.trans c2, Or.inr (Or.inr (Or.inr (by rw [e2, h3])))⟩
        · injection h0 with e1 e2
          exact Or.inr (Or.inl ⟨h2.trans e1.symm, Or.inl (by rw [e2, h3])⟩)
        · injection h0 with e1 e2
          exact Or.inr (Or.inr ⟨h2.trans e1.symm, h1.trans c2, Or.inr (Or.inr (by rw [e2, h3]))⟩)
        · injection h0 with e1 e2
          exact Or.inr (Or.inr ⟨h2.trans e1.symm, h1.trans c2, Or.inr (Or.inr (by rw [e2, h3]))⟩)
      · -- progress
        rcases hi with ⟨c1, c2, c3 | c3 | c3 | c3⟩ | ⟨c1, c3 | ⟨c2, c3 | c3⟩⟩ |
          ⟨c1, c2, c3 | c3 | c3⟩ <;> rw [c3] at h0 <;>
          first
          | (cases h0; done)
          | skip
        · injection h0 with e1
          rw [← e1, c2] at hx
          exact Or.inl ⟨h2.trans c1, h1.trans (mem_segment_self hx),
            Or.inr (Or.inr (Or.inr (by rw [e1, h3])))⟩
        · injection h0 with e1
          exact Or.inr (Or.inl ⟨h2.trans c1, Or.inl (by rw [e1, h3])⟩)
        · injection h0 with e1
          rw [← e1, c2] at hx
          exact Or.inr (Or.inr ⟨h2.trans c1, h1.trans (mem_segment_self hx),
            Or.inr (Or.inr (by rw [e1, h3]))⟩)
      · -- the end of a Move
        rw [ite_eq_right (hni t i)] at h1
        rcases hi with ⟨c1, c2, c3 | c3 | c3 | c3⟩ | ⟨c1, c3 | ⟨c2, c3 | c3⟩⟩ |
          ⟨c1, c2, c3 | c3 | c3⟩ <;> rw [c3] at h0 <;>
          first
          | (cases h0; done)
          | skip
        · injection h0 with e1
          exact Or.inl ⟨h2.trans c1, h1.trans e1.symm, Or.inl h3⟩
        · injection h0 with e1
          exact Or.inr (Or.inl ⟨h2.trans c1, Or.inr ⟨h1.trans e1.symm, Or.inl h3⟩⟩)
        · injection h0 with e1
          exact Or.inr (Or.inr ⟨h2.trans c1, h1.trans e1.symm, Or.inl h3⟩)
  obtain ⟨T, hE⟩ := h.both_end
  refine ⟨T, fun t ht i => ?_⟩
  have hc := hE t ht i
  rcases inv t i with ⟨c1, -⟩ | ⟨c1, -⟩ | ⟨-, c2, -⟩
  · rw [hc] at c1; exact absurd c1 (by decide)
  · rw [hc] at c1; exact absurd c1 (by decide)
  · exact c2

end Traj

/-- **Theorem 3 on the runs** ([Pramanick2025Mobility] p. 14): every fair mobility run of the
algorithm of §3.1 with at most one faulty robot gathers in the sense of Definition 1, from every
start.  Neither the frames nor `ColocatedAsOne` are used. -/
theorem threeColours_gathers (F : Multiset P)
    (r : PlaneMobilityRun axes_two_lights_mobility (alg3 F))
    (h0 : ∀ i, (r.c₀ i).1.2 = (0 : Fin 3)) (hf : r.data.faulty.ncard ≤ 1)
    (hfair : MRun.Fair r) : MRun.IndulgentGathering r := by
  have hT : Traj (gst r) r.ev r.data :=
    { step := fun t => by
        rw [gst_succ r t]
        congr 1
        funext i
        exact out_alg3 F _ _ i
      fair := fun i T => by
        obtain ⟨t, ht, hc⟩ := hfair i T
        exact ⟨t, ht, (gst_completes r).1 hc⟩
      ph0 := fun _ => rfl
      col0 := h0 }
  rcases Set.eq_empty_or_nonempty r.data.faulty with hd | ⟨j, hj⟩
  · obtain ⟨T, hall⟩ := hT.gathers_faultFree hd
    exact ⟨T, _, hall, fun hne => absurd hne (by rw [hd]; exact Set.not_nonempty_empty)⟩
  · have hd : r.data.faulty = {j} :=
      Set.eq_singleton_iff_unique_mem.2
        ⟨hj, fun i hi => (Set.ncard_le_one (Set.toFinite _)).1 hf i hi j hj⟩
    obtain ⟨T, hall⟩ := hT.gathers_faulty j hd
    exact ⟨T, _, hall, fun _ => ⟨j, hj, hall T le_rfl j⟩⟩

end Upper

/-! ## The normalised frames of the adversary of Theorem 2

`nfr` and its use follow `TwoRobotNormalised.nf` (that file's import closure is over the budget). -/

section Frames

/-- The point `(1, 0)`. -/
def e1 : P := !₂[1, 0]

theorem e1_0 : e1 0 = 1 := by simp [e1]
theorem e1_1 : e1 1 = 0 := by simp [e1]

theorem pext {x y : P} (h0 : x 0 = y 0) (h1 : x 1 = y 1) : x = y := by
  ext k
  fin_cases k
  · exact h0
  · exact h1

/-- The distance between `p` and `q`, written with coordinates. -/
def rr (p q : P) : ℝ := Real.sqrt ((q 0 - p 0) ^ 2 + (q 1 - p 1) ^ 2)

theorem sum_sq_pos {p q : P} (h : p ≠ q) : 0 < (q 0 - p 0) ^ 2 + (q 1 - p 1) ^ 2 := by
  by_contra hle
  push Not at hle
  have h0 : q 0 - p 0 = 0 := by nlinarith [sq_nonneg (q 0 - p 0), sq_nonneg (q 1 - p 1)]
  have h1 : q 1 - p 1 = 0 := by nlinarith [sq_nonneg (q 0 - p 0), sq_nonneg (q 1 - p 1)]
  exact h (pext (by linarith) (by linarith))

theorem rr_pos {p q : P} (h : p ≠ q) : 0 < rr p q := Real.sqrt_pos.2 (sum_sq_pos h)

theorem rr_sq (p q : P) : rr p q * rr p q = (q 0 - p 0) ^ 2 + (q 1 - p 1) ^ 2 :=
  Real.mul_self_sqrt (by positivity)

/-- The frame of a robot at `p` that sees a robot at `q ≠ p`: the robot is at the origin and the
other robot at `(1, 0)`. -/
def nfr (p q : P) (h : p ≠ q) : Frame where
  origin := p
  scale := (rr p q)⁻¹
  scale_pos := inv_pos.2 (rr_pos h)
  R := !![(q 0 - p 0) / rr p q, (q 1 - p 1) / rr p q;
          -((q 1 - p 1) / rr p q), (q 0 - p 0) / rr p q]
  orthogonal := by
    have hr := rr_pos h
    have hs := rr_sq p q
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp <;> nlinarith [hs]

theorem nfr_coord (p q : P) (h : p ≠ q) (D : P) :
    ((nfr p q h).toGlobal D) 0 = p 0 + ((q 0 - p 0) * D 0 - (q 1 - p 1) * D 1) ∧
    ((nfr p q h).toGlobal D) 1 = p 1 + ((q 1 - p 1) * D 0 + (q 0 - p 0) * D 1) := by
  have hr := (rr_pos h).ne'
  constructor
  · simp [Frame.toGlobal, nfr]
    field_simp
    ring
  · simp [Frame.toGlobal, nfr]
    field_simp

/-- The frame that the adversary gives to a robot at `p` when the other one is at `q`. -/
def frameOf (p q : P) : Frame := if h : p = q then compassFrame else nfr p q h

/-- The global point of the local destination `D` of a robot at `p` that sees a robot at `q`. -/
def tgt (p q D : P) : P := (frameOf p q).toGlobal D

theorem tgt_coord {p q : P} (h : p ≠ q) (D : P) :
    (tgt p q D) 0 = p 0 + ((q 0 - p 0) * D 0 - (q 1 - p 1) * D 1) ∧
    (tgt p q D) 1 = p 1 + ((q 1 - p 1) * D 0 + (q 0 - p 0) * D 1) := by
  unfold tgt frameOf
  rw [dite_eq_right h]
  exact nfr_coord p q h D

/-- A linear system with a non-zero determinant. -/
theorem solve2 {p q : P} (h : p ≠ q) {X Y : ℝ}
    (h0 : (q 0 - p 0) * X - (q 1 - p 1) * Y = 0) (h1 : (q 1 - p 1) * X + (q 0 - p 0) * Y = 0) :
    X = 0 ∧ Y = 0 := by
  have hs := (sum_sq_pos h).ne'
  constructor
  · have : ((q 0 - p 0) ^ 2 + (q 1 - p 1) ^ 2) * X = 0 := by
      linear_combination (q 0 - p 0) * h0 + (q 1 - p 1) * h1
    exact (mul_eq_zero.1 this).resolve_left hs
  · have : ((q 0 - p 0) ^ 2 + (q 1 - p 1) ^ 2) * Y = 0 := by
      linear_combination (q 0 - p 0) * h1 - (q 1 - p 1) * h0
    exact (mul_eq_zero.1 this).resolve_left hs

theorem tgt_e1 {p q : P} (h : p ≠ q) : tgt p q e1 = q := by
  obtain ⟨h0, h1⟩ := tgt_coord h e1
  rw [e1_0, e1_1] at h0 h1
  exact pext (by rw [h0]; ring) (by rw [h1]; ring)

theorem tgt_zero {p q : P} (h : p ≠ q) : tgt p q 0 = p := by
  obtain ⟨h0, h1⟩ := tgt_coord h 0
  exact pext (by rw [h0]; simp) (by rw [h1]; simp)

theorem tgt_ne_other {p q D : P} (h : p ≠ q) (hD : D ≠ e1) : tgt p q D ≠ q := by
  intro he
  obtain ⟨h0, h1⟩ := tgt_coord h D
  rw [he] at h0 h1
  obtain ⟨hx, hy⟩ := solve2 h (X := D 0 - 1) (Y := D 1) (by linarith) (by linarith)
  exact hD (pext (by rw [e1_0]; linarith) (by rw [e1_1]; exact hy))

theorem tgt_ne_self {p q D : P} (h : p ≠ q) (hD : D ≠ 0) : tgt p q D ≠ p := by
  intro he
  obtain ⟨h0, h1⟩ := tgt_coord h D
  rw [he] at h0 h1
  obtain ⟨hx, hy⟩ := solve2 h (X := D 0) (Y := D 1) (by linarith) (by linarith)
  exact hD (pext (by simpa using hx) (by simpa using hy))

theorem tgt_sync {p q D D' : P} (h : p ≠ q) (hD : D + D' ≠ e1) : tgt p q D ≠ tgt q p D' := by
  intro he
  obtain ⟨h0, h1⟩ := tgt_coord h D
  obtain ⟨h0', h1'⟩ := tgt_coord h.symm D'
  rw [he] at h0 h1
  obtain ⟨hx, hy⟩ := solve2 h (X := D 0 + D' 0 - 1) (Y := D 1 + D' 1)
    (by linarith) (by linarith)
  refine hD (pext ?_ ?_)
  · rw [e1_0]; show D 0 + D' 0 = 1; linarith
  · rw [e1_1]; exact hy

theorem e1_ne_zero : e1 ≠ 0 := by
  intro h
  have := congrArg (fun x : P => x 0) h
  simp [e1] at this

theorem half_ne {D : P} (h : D + D = e1) : D ≠ e1 ∧ D ≠ 0 := by
  constructor
  · intro hD
    rw [hD] at h
    exact e1_ne_zero (by simpa using h)
  · intro hD
    rw [hD] at h
    exact e1_ne_zero (by simpa using h.symm)

/-- The view of a robot with the colour `a` in its normalised frame, the other robot having the
colour `b`. -/
def normView {c : ℕ} (a b : Fin c) : LightView .none (Fin c) 2 :=
  ⟨0, Multiplicity.observe .none ((0 : P) ::ₘ {e1}), some a,
    Multiplicity.observe .none (((0 : P), a) ::ₘ {(e1, b)})⟩

/-- The normalised frames for the configuration `cf`. -/
def normAdv {X : Type} (cf : Fin 2 → P × X) : PlaneAdv 2 :=
  ⟨fun i => frameOf (cf i).1 (cf (oth i)).1, fun _ => 1⟩

theorem frameOf_local {p q : P} (h : p ≠ q) :
    (frameOf p q).toLocal p = 0 ∧ (frameOf p q).toLocal q = e1 := by
  constructor
  · have := Frame.toLocal_toGlobal (frameOf p q) 0
    rwa [show (frameOf p q).toGlobal 0 = p from tgt_zero h] at this
  · have := Frame.toLocal_toGlobal (frameOf p q) e1
    rwa [show (frameOf p q).toGlobal e1 = q from tgt_e1 h] at this

theorem visibleRobots_two' (pos : Fin 2 → P) (i : Fin 2) :
    visibleRobots .unlimited pos i = {oth i} := by
  ext j
  fin_cases i <;> fin_cases j <;> simp [visibleRobots, Visibility.Sees, SeesUnlimited, oth]

theorem pair_ne {f : Fin 2 → P} (h : f 0 ≠ f 1) (i : Fin 2) : f i ≠ f (oth i) := by
  fin_cases i
  · exact h
  · exact h.symm

theorem lview_norm {c : ℕ} (cf : Fin 2 → P × Fin c) (h : (cf 0).1 ≠ (cf 1).1) (i : Fin 2) :
    lview (normAdv cf) cf i 2 = normView (cf i).2 (cf (oth i)).2 := by
  obtain ⟨h1, h2⟩ := frameOf_local (pair_ne (f := fun j => (cf j).1) h i)
  simp only [lview, visiblePositions, visibleColoredRobots, normAdv, h1, visibleRobots_two',
    Finset.singleton_val, Multiset.map_singleton, h2, normView]

end Frames

/-! ## Schedules built from finite pieces -/

section Stream

variable {σ ε : Type} (step : σ → ε → σ) (Q : σ → ε → Prop) (C : σ → ε → Fin 2 → Prop)

/-- Every event of the list, played from the state, satisfies `Q`. -/
def AllQ : σ → List ε → Prop
  | _, [] => True
  | s, e :: l => Q s e ∧ AllQ (step s e) l

/-- Some event of the list, played from the state, satisfies `C` for robot `i`. -/
def Does (i : Fin 2) : σ → List ε → Prop
  | _, [] => False
  | s, e :: l => C s e i ∨ Does i (step s e) l

theorem allQ_append (l l' : List ε) : ∀ s, AllQ step Q s l →
    AllQ step Q (l.foldl step s) l' → AllQ step Q s (l ++ l') := by
  induction l with
  | nil => intro s _ h; exact h
  | cons e l ih => intro s h h'; exact ⟨h.1, ih _ h.2 h'⟩

theorem does_append (i : Fin 2) (l l' : List ε) : ∀ s, (Does step C i s l ∨
    Does step C i (l.foldl step s) l') → Does step C i s (l ++ l') := by
  induction l with
  | nil => rintro s (h | h); exacts [h.elim, h]
  | cons e l ih =>
    rintro s ((h | h) | h)
    · exact Or.inl h
    · exact Or.inr (ih _ (Or.inl h))
    · exact Or.inr (ih _ (Or.inr h))

/-- **An infinite schedule from finite pieces**: if from every state of `Inv` a finite list of
events leads back to `Inv` and serves both robots, then after any first list that reaches `Inv`
there is an infinite schedule that serves both robots infinitely often and is infinitely often in
`Inv`. -/
theorem stream [Inhabited ε] (Inv : σ → Prop)
    (hB : ∀ s, Inv s → ∃ l : List ε, Inv (l.foldl step s) ∧ AllQ step Q s l ∧
      ∀ i, Does step C i s l)
    (s₀ : σ) (l₀ : List ε) (h₀ : Inv (l₀.foldl step s₀)) (hQ₀ : AllQ step Q s₀ l₀) :
    ∃ (ev : ℕ → ε) (tr : ℕ → σ), tr 0 = s₀ ∧ (∀ n, tr (n + 1) = step (tr n) (ev n)) ∧
      (∀ n, Q (tr n) (ev n)) ∧ (∀ i n, ∃ m ≥ n, C (tr m) (ev m) i) ∧
      ∀ n, ∃ m ≥ n, Inv (tr m) := by
  choose! B hB1 hB2 hB3 using hB
  let cur : σ × List ε → List ε := fun x => if x.2 = [] then B x.1 else x.2
  let nxt : σ × List ε → σ × List ε := fun x =>
    (step x.1 ((cur x).headD default), (cur x).tail)
  let X : ℕ → σ × List ε := fun n => nxt^[n] (s₀, l₀)
  have hX : ∀ n, X (n + 1) = nxt (X n) := fun n => Function.iterate_succ_apply' _ _ _
  let J : σ × List ε → Prop := fun x => Inv (x.2.foldl step x.1) ∧ AllQ step Q x.1 x.2
  have cur0 : ∀ x, x.2 = [] → cur x = B x.1 := fun x hx => ite_eq_left hx
  have cur1 : ∀ x, x.2 ≠ [] → cur x = x.2 := fun x hx => ite_eq_right hx
  have hcur : ∀ x, J x → ∃ e l, cur x = e :: l ∧ Inv (l.foldl step (step x.1 e)) ∧ Q x.1 e ∧
      AllQ step Q (step x.1 e) l := by
    rintro ⟨s, l⟩ ⟨hj1, hj2⟩
    cases l with
    | nil =>
      have hs : Inv s := hj1
      have b1 := hB1 s hs
      have b2 := hB2 s hs
      have b3 := hB3 s hs 0
      rw [cur0 _ rfl]
      show ∃ e l, B s = e :: l ∧ _
      cases hb : B s with
      | nil => rw [hb] at b3; exact b3.elim
      | cons e l =>
        rw [hb] at b1 b2
        exact ⟨e, l, rfl, b1, b2.1, b2.2⟩
    | cons e l => exact ⟨e, l, cur1 _ (by simp), hj1, hj2.1, hj2.2⟩
  have hnxt : ∀ x e l, cur x = e :: l → nxt x = (step x.1 e, l) := by
    intro x e l h
    show (step x.1 ((cur x).headD default), (cur x).tail) = _
    rw [h]; rfl
  have hJ : ∀ n, J (X n) := by
    intro n
    induction n with
    | zero => exact ⟨h₀, hQ₀⟩
    | succ n ih =>
      obtain ⟨e, l, h1, h2, -, h4⟩ := hcur _ ih
      rw [hX, hnxt _ e l h1]
      exact ⟨h2, h4⟩
  have hempty : ∀ (l : List ε) n, (X n).2 = l → ∃ m ≥ n, (X m).2 = [] := by
    intro l
    induction l with
    | nil => intro n h; exact ⟨n, le_rfl, h⟩
    | cons e l ih =>
      intro n h
      have h1 : cur (X n) = e :: l := by rw [cur1 _ (by rw [h]; simp), h]
      obtain ⟨m, hm, h2⟩ := ih (n + 1) (by rw [hX, hnxt _ e l h1])
      exact ⟨m, by omega, h2⟩
  have hdoes : ∀ (i : Fin 2) (l : List ε) n, cur (X n) = l → Does step C i (X n).1 l →
      ∃ m ≥ n, C (X m).1 ((cur (X m)).headD default) i := by
    intro i l
    induction l with
    | nil => intro n _ h; exact h.elim
    | cons e l ih =>
      intro n h hd
      rcases hd with hd | hd
      · exact ⟨n, le_rfl, by rw [h]; exact hd⟩
      · have h1 : X (n + 1) = (step (X n).1 e, l) := by rw [hX, hnxt _ e l h]
        have hl : l ≠ [] := by rintro rfl; exact hd
        obtain ⟨m, hm, h2⟩ := ih (n + 1) (by rw [cur1 _ (by rw [h1]; exact hl), h1])
          (by rw [h1]; exact hd)
        exact ⟨m, by omega, h2⟩
  have hInv : ∀ n, (X n).2 = [] → Inv (X n).1 := by
    intro n h
    have := (hJ n).1
    rw [h] at this
    exact this
  refine ⟨fun n => (cur (X n)).headD default, fun n => (X n).1, rfl, fun n => ?_, fun n => ?_,
    fun i n => ?_, fun n => ?_⟩
  · show (X (n + 1)).1 = _
    rw [hX]
  · obtain ⟨e, l, h1, -, h3, -⟩ := hcur _ (hJ n)
    show Q (X n).1 ((cur (X n)).headD default)
    rw [h1]; exact h3
  · obtain ⟨m, hm, h⟩ := hempty _ n rfl
    obtain ⟨m', hm', h'⟩ := hdoes i _ m rfl (by rw [cur0 _ h]; exact hB3 _ (hInv m h) i)
    exact ⟨m', by omega, h'⟩
  · obtain ⟨m, hm, h⟩ := hempty _ n rfl
    exact ⟨m, hm, hInv m h⟩

end Stream

/-! ## The moves of the adversary -/

section Moves

/-- A program under the normalised frames: a table from the pair of colours (own, other) to the
new colour `N` and the local destination `D` (`0` is the robot's own point, `e1` the other robot,
`e1 / 2` the midpoint). -/
structure Tab (L : Type) where
  /-- the new colour -/
  N : L → L → L
  /-- the local destination -/
  D : L → L → P
  /-- what a robot computes when it looks at a global state -/
  O : GS L → Fin 2 → L × P
  /-- it is given by the table when the robots are at distinct points -/
  hO : ∀ g i, g.pos 0 ≠ g.pos 1 → O g i =
    (N (g.col i) (g.col (oth i)), tgt (g.pos i) (g.pos (oth i)) (D (g.col i) (g.col (oth i))))

variable (T : Tab L) {imm : Fin 2 → Prop}

/-- One event of a run of the table. -/
def nst (imm : Fin 2 → Prop) (g : GS L) (e : Ev 2 P) : GS L := gstep imm (T.O g) g e

/-- The robots are at distinct points, or the event ends a *Move*. -/
def Qe (g : GS L) (e : Ev 2 P) : Prop :=
  g.pos 0 ≠ g.pos 1 ∨ ∃ i y, e = .arrive i ∧ g.ph i = .moving y

/-- A finite schedule leads from `s` to `s'`; every robot of `A` completes a cycle in it. -/
def Go (imm : Fin 2 → Prop) (A : Fin 2 → Prop) (s s' : GS L) : Prop :=
  ∃ l : List (Ev 2 P), l.foldl (nst T imm) s = s' ∧ AllQ (nst T imm) Qe s l ∧
    ∀ i, A i → Does (nst T imm) Cmp i s l

variable {T}

theorem Go.trans {A B : Fin 2 → Prop} {s s' s'' : GS L} (h : Go T imm A s s')
    (h' : Go T imm B s' s'') : Go T imm (fun i => A i ∨ B i) s s'' := by
  obtain ⟨l, rfl, h2, h3⟩ := h
  obtain ⟨l', rfl, h2', h3'⟩ := h'
  refine ⟨l ++ l', List.foldl_append .., allQ_append _ _ _ _ _ h2 h2', fun i hi => ?_⟩
  exact does_append _ _ _ _ _ _ (hi.imp (h3 i) (h3' i))

theorem Go.mono {A B : Fin 2 → Prop} {s s' : GS L} (h : Go T imm A s s') (hB : ∀ i, B i → A i) :
    Go T imm B s s' := by
  obtain ⟨l, h1, h2, h3⟩ := h
  exact ⟨l, h1, h2, fun i hi => h3 i (hB i hi)⟩

theorem Go.refl (s : GS L) : Go T imm (fun _ => False) s s :=
  ⟨[], rfl, trivial, fun _ h => h.elim⟩

theorem go_ev {A : Fin 2 → Prop} {s s' : GS L} (e : Ev 2 P) (hs : nst T imm s e = s')
    (hQ : Qe s e) (hA : ∀ i, A i → Cmp s e i) : Go T imm A s s' :=
  ⟨[e], hs, ⟨hQ, trivial⟩, fun i hi => Or.inl (hA i hi)⟩

/-- The state with robot `i` at `p`, colour `u`, phase `α`, and the other robot at `q`, colour `v`,
phase `β`. -/
def Cfg (i : Fin 2) (p q : P) (u v : L) (α β : GPh L) : GS L :=
  ⟨fun k => if k = i then p else q, fun k => if k = i then u else v,
    fun k => if k = i then α else β⟩

theorem cfg_swap (i : Fin 2) (p q : P) (u v : L) (α β : GPh L) :
    Cfg (oth i) q p v u β α = Cfg i p q u v α β := by
  refine GS.ext' ?_ ?_ ?_ <;> funext k <;> rcases eq_or_oth i k with rfl | rfl <;>
    simp [Cfg, oth_ne, (oth_ne _).symm]

theorem cfg_ne {i : Fin 2} {p q : P} (h : p ≠ q) (u v : L) (α β : GPh L) :
    (Cfg i p q u v α β).pos 0 ≠ (Cfg i p q u v α β).pos 1 := by
  fin_cases i
  · simpa [Cfg] using h
  · simpa [Cfg] using h.symm

section Steps

variable {i : Fin 2} {p q : P} {u v : L} {α β : GPh L}

theorem cfg_look (h : p ≠ q) : nst T imm (Cfg i p q u v .idle β) (.look i) =
    Cfg i p q u v (.looked (T.N u v) (tgt p q (T.D u v))) β := by
  have h1 : (Cfg i p q u v .idle β).ph i = .idle := by simp [Cfg]
  rw [nst, gstep_look h1, T.hO _ _ (cfg_ne h u v _ _)]
  refine GS.ext' rfl rfl ?_
  funext k
  rcases eq_or_oth i k with rfl | rfl <;> simp [Cfg, oth_ne]

theorem cfg_comp {c : L} {y : P} : nst T imm (Cfg i p q u v (.looked c y) β) (.compute i) =
    Cfg i p q c v (.moving y) β := by
  have h1 : (Cfg i p q u v (.looked c y) β).ph i = .looked c y := by simp [Cfg]
  rw [nst, gstep_compute h1]
  refine GS.ext' rfl ?_ ?_ <;> funext k <;>
    rcases eq_or_oth i k with rfl | rfl <;> simp [Cfg, oth_ne]

theorem cfg_arr {y : P} : nst T imm (Cfg i p q u v (.moving y) β) (.arrive i) =
    Cfg i (if imm i then p else y) q u v .idle β := by
  have h1 : (Cfg i p q u v (.moving y) β).ph i = .moving y := by simp [Cfg]
  rw [nst, gstep_arrive h1]
  refine GS.ext' ?_ rfl ?_ <;> funext k <;>
    rcases eq_or_oth i k with rfl | rfl <;> simp [Cfg, oth_ne]

theorem go_look (h : p ≠ q) : Go T imm (fun _ => False) (Cfg i p q u v .idle β)
    (Cfg i p q u v (.looked (T.N u v) (tgt p q (T.D u v))) β) :=
  go_ev _ (cfg_look h) (Or.inl (cfg_ne h _ _ _ _)) (fun _ h => h.elim)

theorem go_comp (h : p ≠ q) {c : L} {y : P} : Go T imm (fun _ => False)
    (Cfg i p q u v (.looked c y) β) (Cfg i p q c v (.moving y) β) :=
  go_ev _ cfg_comp (Or.inl (cfg_ne h _ _ _ _)) (fun _ h => h.elim)

theorem go_arr {y : P} : Go T imm (fun k => k = i) (Cfg i p q u v (.moving y) β)
    (Cfg i (if imm i then p else y) q u v .idle β) := by
  have h1 : (Cfg i p q u v (.moving y) β).ph i = .moving y := by simp [Cfg]
  refine go_ev _ cfg_arr (Or.inr ⟨i, y, rfl, h1⟩) ?_
  rintro _ rfl
  exact ⟨rfl, y, h1⟩

theorem go_look2 (h : p ≠ q) : Go T imm (fun _ => False) (Cfg i p q u v α .idle)
    (Cfg i p q u v α (.looked (T.N v u) (tgt q p (T.D v u)))) := by
  have := go_look (T := T) (imm := imm) (i := oth i) (u := v) (v := u) (β := α) h.symm
  rwa [cfg_swap, cfg_swap] at this

theorem go_comp2 (h : p ≠ q) {c : L} {y : P} : Go T imm (fun _ => False)
    (Cfg i p q u v α (.looked c y)) (Cfg i p q u c α (.moving y)) := by
  have := go_comp (T := T) (imm := imm) (i := oth i) (u := v) (v := u) (β := α) h.symm
    (c := c) (y := y)
  rwa [cfg_swap, cfg_swap] at this

theorem go_arr2 {y : P} : Go T imm (fun k => k = oth i) (Cfg i p q u v α (.moving y))
    (Cfg i p (if imm (oth i) then q else y) u v α .idle) := by
  have := go_arr (T := T) (imm := imm) (i := oth i) (p := q) (q := p) (u := v) (v := u) (β := α)
    (y := y)
  rwa [cfg_swap, cfg_swap] at this

/-- Both robots wait. -/
abbrev St (i : Fin 2) (p q : P) (u v : L) : GS L := Cfg i p q u v .idle .idle

/-- Robot `i` runs one cycle alone. -/
theorem go_single (h : p ≠ q) : Go T imm (fun k => k = i) (St i p q u v)
    (St i (if imm i then p else tgt p q (T.D u v)) q (T.N u v) v) :=
  (((go_look h).trans (go_comp h)).trans go_arr).mono fun _ hk => Or.inr hk

/-- The other robot runs one cycle alone. -/
theorem go_single2 (h : p ≠ q) : Go T imm (fun k => k = oth i) (St i p q u v)
    (St i p (if imm (oth i) then q else tgt q p (T.D v u)) u (T.N v u)) :=
  (((go_look2 h).trans (go_comp2 h)).trans go_arr2).mono fun _ hk => Or.inr hk

end Steps

variable (T)

/-- **From the colours `(u, v)` to the colours `(u', v')` without a fault**: from any two distinct
points a finite schedule leads to two distinct points with the new colours; the first robot
completes a cycle if `x`, the second one if `y`. -/
def K (x y : Prop) (u v u' v' : L) : Prop :=
  ∀ (i : Fin 2) (p q : P), p ≠ q → ∃ p' q', p' ≠ q' ∧
    Go T (fun _ => False) (fun k => (k = i ∧ x) ∨ (k = oth i ∧ y)) (St i p q u v)
      (St i p' q' u' v')

variable {T}

section KRules

variable {x y x' y' : Prop} {u v u₁ v₁ u₂ v₂ : L}

theorem K.refl (u v : L) : K T False False u v u v := fun i p q h =>
  ⟨p, q, h, (Go.refl _).mono (by rintro k (⟨-, h⟩ | ⟨-, h⟩) <;> exact h)⟩

theorem K.mono (h : K T x y u v u₁ v₁) (hx : x' → x) (hy : y' → y) : K T x' y' u v u₁ v₁ :=
  fun i p q hpq => by
    obtain ⟨p', q', h1, h2⟩ := h i p q hpq
    exact ⟨p', q', h1, h2.mono fun k hk => hk.imp (And.imp_right hx) (And.imp_right hy)⟩

theorem K.any (h : K T x y u v u₁ v₁) : K T False False u v u₁ v₁ := h.mono False.elim False.elim

theorem K.trans (h : K T x y u v u₁ v₁) (h' : K T x' y' u₁ v₁ u₂ v₂) :
    K T (x ∨ x') (y ∨ y') u v u₂ v₂ := fun i p q hpq => by
  obtain ⟨p₁, q₁, h1, h2⟩ := h i p q hpq
  obtain ⟨p₂, q₂, h3, h4⟩ := h' i p₁ q₁ h1
  refine ⟨p₂, q₂, h3, (h2.trans h4).mono ?_⟩
  rintro k (⟨hk, hx | hx⟩ | ⟨hk, hx | hx⟩)
  · exact Or.inl (Or.inl ⟨hk, hx⟩)
  · exact Or.inr (Or.inl ⟨hk, hx⟩)
  · exact Or.inl (Or.inr ⟨hk, hx⟩)
  · exact Or.inr (Or.inr ⟨hk, hx⟩)

theorem K.symm (h : K T x y u v u₁ v₁) : K T y x v u v₁ u₁ := fun i p q hpq => by
  obtain ⟨p', q', h1, h2⟩ := h (oth i) q p hpq.symm
  unfold St at h2
  rw [cfg_swap, cfg_swap] at h2
  refine ⟨q', p', h1.symm, h2.mono ?_⟩
  rintro k (⟨hk, hx⟩ | ⟨hk, hx⟩)
  · exact Or.inr ⟨by rw [oth_oth]; exact hk, hx⟩
  · exact Or.inl ⟨hk, hx⟩

/-- **One robot alone**: safe unless it goes to the other robot. -/
theorem K.one (h : T.D u v ≠ e1) : K T True False u v (T.N u v) v := fun i p q hpq => by
  have h1 := go_single (T := T) (imm := fun _ => False) (i := i) (u := u) (v := v) hpq
  simp only [ite_false] at h1
  exact ⟨_, q, tgt_ne_other hpq h, h1.mono (by rintro k (⟨hk, -⟩ | ⟨-, hk⟩); exacts [hk, hk.elim])⟩

theorem K.two (h : T.D v u ≠ e1) : K T False True u v u (T.N v u) := (K.one h).symm

/-- **Both robots together**: safe unless the two destinations coincide. -/
theorem K.sync (h : T.D u v + T.D v u ≠ e1) : K T True True u v (T.N u v) (T.N v u) :=
  fun i p q hpq => by
    have h1 := ((((go_look (T := T) (imm := fun _ => False) (i := i) (u := u) (v := v)
      (β := .idle) hpq).trans (go_look2 hpq)).trans (go_comp hpq)).trans (go_comp2 hpq)).trans
        (go_arr.trans go_arr2)
    simp only [ite_false] at h1
    refine ⟨_, _, tgt_sync hpq h, h1.mono ?_⟩
    rintro k (⟨hk, -⟩ | ⟨hk, -⟩)
    · exact Or.inr (Or.inl hk)
    · exact Or.inr (Or.inr hk)

/-- **Overlap**: the second robot starts a move onto the first one; the first robot sees the new
colour of the second one, still at its old place, and leaves. -/
theorem K.over (h : T.D v u = e1) (h' : T.D u (T.N v u) ≠ 0) :
    K T True True u v (T.N u (T.N v u)) (T.N v u) := fun i p q hpq => by
  have h1 := ((((go_look2 (T := T) (imm := fun _ => False) (i := i) (u := u) (v := v)
    (α := .idle) hpq).trans (go_comp2 hpq)).trans (go_look hpq)).trans (go_comp hpq)).trans
      (go_arr.trans go_arr2)
  simp only [ite_false] at h1
  rw [h, tgt_e1 hpq.symm] at h1
  refine ⟨_, _, tgt_ne_self hpq h', h1.mono ?_⟩
  rintro k (⟨hk, -⟩ | ⟨hk, -⟩)
  · exact Or.inr (Or.inl hk)
  · exact Or.inr (Or.inr hk)

/-- **Double overlap** ([Pramanick2025Mobility] Case 4, pp. 11-12): the second robot starts a move
onto the first one, the first one runs a cycle in place and then starts a move onto the place of the
second one: the robots change places. -/
theorem K.over2 (h : T.D v u = e1) (h' : T.D u (T.N v u) = 0)
    (h'' : T.D (T.N u (T.N v u)) (T.N v u) = e1) :
    K T True True u v (T.N (T.N u (T.N v u)) (T.N v u)) (T.N v u) := fun i p q hpq => by
  have h1 := (((go_look2 (T := T) (imm := fun _ => False) (i := i) (u := u) (v := v)
    (α := .idle) hpq).trans (go_comp2 hpq)).trans (go_look hpq)).trans ((go_comp hpq).trans go_arr)
  simp only [ite_false] at h1
  rw [h, h', tgt_e1 hpq.symm, tgt_zero hpq] at h1
  have h2 := ((go_look (T := T) (imm := fun _ => False) (i := i) (u := T.N u (T.N v u))
    (v := T.N v u) (β := .moving p) hpq).trans (go_comp hpq)).trans (go_arr2.trans go_arr)
  simp only [ite_false] at h2
  rw [h'', tgt_e1 hpq] at h2
  refine ⟨_, _, hpq.symm, (h1.trans h2).mono ?_⟩
  rintro k (⟨hk, -⟩ | ⟨hk, -⟩)
  · exact Or.inr (Or.inr (Or.inr hk))
  · exact Or.inr (Or.inr (Or.inl hk))

/-- Two robots of one colour that the program keeps never meet (Case 1, p. 9). -/
theorem K.keep {c : L} (h : T.N c c = c) : K T True True c c c c := by
  by_cases hd : T.D c c + T.D c c = e1
  · have h1 := K.one (T := T) (half_ne hd).1
    have h2 := K.two (T := T) (half_ne hd).1
    rw [h] at h1 h2
    exact (h1.trans h2).mono (fun _ => Or.inl trivial) (fun _ => Or.inr trivial)
  · have h1 := K.sync (T := T) hd
    rwa [h] at h1

end KRules

variable (T)

/-- With the second robot immobile, the colours go from `(u, v)` to `(u', v')` without a move, and
then neither a colour nor a position changes. -/
def Stat (u v u' v' : L) : Prop :=
  T.D u' v' = 0 ∧ T.N u' v' = u' ∧ T.N v' u' = v' ∧ u' = u ∧ (v' = v ∨ v' = T.N v u)

/-- **What the adversary achieves** from two robots of colour `a`: a fault-free loop, or a state
that one fault makes stationary. -/
def Beats (a : L) : Prop :=
  (∃ u v, K T False False a a u v ∧ K T True True u v u v) ∨
  ∃ u v u' v', K T False False a a u v ∧ Stat T u v u' v'

variable {T}

/-- The cases of the proof in which two robots of colour `W` both go to the midpoint and change
their colour to `B` (Cases 2 to 5, pp. 10-13). -/
theorem beats_mix {a W B : L} (hL : ∀ x, x = W ∨ x = B) (hd : T.D W W + T.D W W = e1)
    (hn : T.N W W = B) (hr : K T False False a a B W) : Beats T a := by
  obtain ⟨hd1, hd0⟩ := half_ne hd
  have m1 : K T True False W W B W := by
    have := K.one (T := T) hd1
    rwa [hn] at this
  have loopB : ∀ {x y : Prop}, K T x y B W B B → Beats T a := by
    intro x y h
    refine Or.inl ⟨B, B, (hr.trans h).any, ?_⟩
    rcases hL (T.N B B) with h1 | h1
    · by_cases hs : T.D B B + T.D B B = e1
      · have a1 := K.one (T := T) (half_ne hs).1
        have a2 := K.two (T := T) (half_ne hs).1
        rw [h1] at a1 a2
        exact (((a1.trans h.symm).trans a2).trans h).mono (fun _ => by simp) (fun _ => by simp)
      · have a1 := K.sync (T := T) hs
        rw [h1] at a1
        exact (a1.trans (m1.trans h)).mono (fun _ => by simp) (fun _ => by simp)
    · exact K.keep h1
  have loopW : ∀ {x y : Prop}, K T x y B W W W → Beats T a := by
    intro x y h
    refine Or.inl ⟨W, W, (hr.trans h).any, ?_⟩
    exact (((m1.trans h).trans m1.symm).trans h.symm).mono (fun _ => by simp) (fun _ => by simp)
  have swap : K T True True B W W B → Beats T a := fun h =>
    Or.inl ⟨B, W, hr, (h.trans h.symm).mono (fun _ => by simp) (fun _ => by simp)⟩
  rcases hL (T.N B W) with hx | hx <;> rcases hL (T.N W B) with hy | hy
  · -- B changes, W keeps
    by_cases h1 : T.D B W = e1
    · by_cases h0 : T.D W B = 0
      · have h2 := K.over (T := T) (u := W) (v := B) h1 (by rw [hx]; exact hd0)
        rw [hx, hn] at h2
        exact swap h2.symm
      · have h2 := K.sync (T := T) (u := B) (v := W) (by rw [h1]; simpa using h0)
        rw [hx, hy] at h2
        exact loopW h2
    · have h2 := K.one (T := T) h1
      rw [hx] at h2
      exact loopW h2
  · -- both change
    by_cases hs : T.D B W + T.D W B = e1
    · by_cases h1 : T.D B W = e1
      · have h0 : T.D W B = 0 := by rw [h1] at hs; simpa using hs
        have h2 := K.two (T := T) (u := B) (v := W) (by rw [h0]; exact e1_ne_zero.symm)
        rw [hy] at h2
        exact loopB h2
      · have h2 := K.one (T := T) h1
        rw [hx] at h2
        exact loopW h2
    · have h2 := K.sync (T := T) hs
      rw [hx, hy] at h2
      exact swap h2
  · -- both keep
    by_cases hs : T.D B W + T.D W B = e1
    · by_cases h1 : T.D B W = e1
      · have h0 : T.D W B = 0 := by rw [h1] at hs; simpa using hs
        exact Or.inr ⟨W, B, W, B, hr.symm, h0, hy, hx, rfl, Or.inl rfl⟩
      · by_cases h2 : T.D W B = e1
        · have h0 : T.D B W = 0 := by rw [h2] at hs; simpa using hs
          exact Or.inr ⟨B, W, B, W, hr, h0, hx, hy, rfl, Or.inl rfl⟩
        · have a1 := K.one (T := T) h1
          have a2 := K.two (T := T) (u := B) (v := W) h2
          rw [hx] at a1
          rw [hy] at a2
          exact Or.inl ⟨B, W, hr, (a1.trans a2).mono (fun _ => by simp) (fun _ => by simp)⟩
    · have h2 := K.sync (T := T) hs
      rw [hx, hy] at h2
      exact Or.inl ⟨B, W, hr, h2⟩
  · -- B keeps, W changes
    by_cases h1 : T.D W B = e1
    · by_cases h0 : T.D B W = 0
      · by_cases hb : T.D B B = 0
        · rcases hL (T.N B B) with hz | hz
          · have h2 := K.over2 (T := T) (u := B) (v := W) h1 (by rw [hy]; exact hb)
              (by rw [hy, hz]; exact h1)
            rw [hy, hz, hy] at h2
            exact loopB h2
          · exact Or.inr ⟨B, W, B, B, hr, hb, hz, hz, rfl, Or.inr hy.symm⟩
        · have h2 := K.over (T := T) (u := B) (v := W) h1 (by rw [hy]; exact hb)
          rw [hy] at h2
          rcases hL (T.N B B) with hz | hz
          · rw [hz] at h2; exact swap h2
          · rw [hz] at h2; exact loopB h2
      · have h2 := K.sync (T := T) (u := B) (v := W) (by rw [h1]; simpa using h0)
        rw [hx, hy] at h2
        exact loopB h2
    · have h2 := K.two (T := T) (u := B) (v := W) h1
      rw [hy] at h2
      exact loopB h2

/-- **The adversary beats every two-colour table** (the case analysis of [Pramanick2025Mobility]
Theorem 2, pp. 9-13). -/
theorem beats {a b : L} (hL : ∀ x, x = a ∨ x = b) : Beats T a := by
  rcases hL (T.N a a) with ha | ha
  · exact Or.inl ⟨a, a, K.refl a a, K.keep ha⟩
  by_cases hda : T.D a a + T.D a a = e1
  · refine beats_mix hL hda ha ?_
    have := K.one (T := T) (half_ne hda).1
    rw [ha] at this
    exact this.any
  have s1 := K.sync (T := T) hda
  rw [ha] at s1
  rcases hL (T.N b b) with hb | hb
  · by_cases hdb : T.D b b + T.D b b = e1
    · refine beats_mix (fun x => (hL x).symm) hdb hb ?_
      have := K.one (T := T) (half_ne hdb).1
      rw [hb] at this
      exact (s1.trans this).any
    · have s2 := K.sync (T := T) hdb
      rw [hb] at s2
      exact Or.inl ⟨a, a, K.refl a a, (s1.trans s2).mono (fun _ => by simp) (fun _ => by simp)⟩
  · exact Or.inl ⟨b, b, s1.any, K.keep hb⟩

/-- The state of `Stat` with an immobile second robot. -/
theorem Stat.go {u v u' v' : L} (h : Stat T u v u' v') {p q : P} (hpq : p ≠ q) :
    Go T (fun k => k = 1) (fun _ => False) (St 0 p q u v) (St 0 p q u' v') ∧
    Go T (fun k => k = 1) (fun _ => True) (St 0 p q u' v') (St 0 p q u' v') := by
  obtain ⟨h1, h2, h3, rfl, h5⟩ := h
  have hs : ∀ w : L, Go T (fun k => k = 1) (fun k => k = 1) (St 0 p q u' w)
      (St 0 p q u' (T.N w u')) := by
    intro w
    have := go_single2 (T := T) (imm := fun k => k = 1) (i := 0) (u := u') (v := w) hpq
    rwa [ite_eq_left (show oth 0 = 1 from rfl)] at this
  constructor
  · rcases h5 with rfl | rfl
    · exact Go.refl _
    · exact (hs v).mono (fun _ h => h.elim)
  · have a1 := go_single (T := T) (imm := fun k => k = 1) (i := 0) (u := u') (v := v') hpq
    rw [ite_eq_right (show ¬ ((0 : Fin 2) = 1) by decide), h1, tgt_zero hpq, h2] at a1
    have a2 := hs v'
    rw [h3] at a2
    refine (a1.trans a2).mono fun k _ => ?_
    fin_cases k
    · exact Or.inl rfl
    · exact Or.inr rfl

/-! ### The infinite schedule -/

variable (T)

/-- One event of a run with the fault data `d`; the state carries the time. -/
def stepT (d : MobilityData 2) (x : ℕ × GS L) (e : Ev 2 P) : ℕ × GS L :=
  (x.1 + 1, nst T (d.Immobile x.1) x.2 e)

variable {T}

/-- While the set of immobile robots is `imm`, the timed run is the run of `nst T imm`. -/
theorem lift_run {d : MobilityData 2} : ∀ (l : List (Ev 2 P)) (t : ℕ) (g : GS L),
    (∀ u, t ≤ u → u < t + l.length → d.Immobile u = imm) →
    l.foldl (stepT T d) (t, g) = (t + l.length, l.foldl (nst T imm) g) ∧
    (AllQ (nst T imm) Qe g l → AllQ (stepT T d) (fun x e => Qe x.2 e) (t, g) l) ∧
    ∀ i, Does (nst T imm) Cmp i g l →
      Does (stepT T d) (fun x e i => Cmp x.2 e i) i (t, g) l := by
  intro l
  induction l with
  | nil => intro t g _; exact ⟨rfl, fun h => h, fun i h => h⟩
  | cons e l ih =>
    intro t g h
    have h1 : stepT T d (t, g) e = (t + 1, nst T imm g e) := by
      show (t + 1, nst T (d.Immobile t) g e) = _
      rw [h t le_rfl (by simp)]
    obtain ⟨i1, i2, i3⟩ := ih (t + 1) (nst T imm g e)
      (fun u hu hu' => h u (by omega) (by simp only [List.length_cons]; omega))
    refine ⟨?_, fun hq => ⟨hq.1, by rw [h1]; exact i2 hq.2⟩, fun i hi => ?_⟩
    · rw [List.foldl_cons, h1, i1]
      simp only [List.length_cons, List.foldl_cons]
      congr 1
      omega
    · rcases hi with hi | hi
      · exact Or.inl hi
      · exact Or.inr (by rw [h1]; exact i3 i hi)

/-- **The run of the adversary against a two-colour table**: fair, with at most one faulty robot,
never gathered for good, and every event other than the end of a *Move* finds the robots at
distinct points. -/
theorem adversary {a b : L} (hL : ∀ x, x = a ∨ x = b) {p q : P} (hpq : p ≠ q) :
    ∃ (d : MobilityData 2) (ev : ℕ → Ev 2 P) (g : ℕ → GS L), d.faulty.ncard ≤ 1 ∧
      g 0 = St 0 p q a a ∧ (∀ t, g (t + 1) = nst T (d.Immobile t) (g t) (ev t)) ∧
      (∀ t, Qe (g t) (ev t)) ∧ (∀ i n, ∃ m ≥ n, Cmp (g m) (ev m) i) ∧
      ∀ n, ∃ m ≥ n, (g m).pos 0 ≠ (g m).pos 1 := by
  have : Inhabited (Ev 2 P) := ⟨.idle⟩
  -- from a timed schedule to the statement
  have fin : ∀ (d : MobilityData 2) (Inv : ℕ × GS L → Prop) (l₀ : List (Ev 2 P)),
      d.faulty.ncard ≤ 1 → (∀ x, Inv x → x.2.pos 0 ≠ x.2.pos 1) →
      (∀ x, Inv x → ∃ l : List (Ev 2 P), Inv (l.foldl (stepT T d) x) ∧
        AllQ (stepT T d) (fun x e => Qe x.2 e) x l ∧
        ∀ i, Does (stepT T d) (fun x e i => Cmp x.2 e i) i x l) →
      Inv (l₀.foldl (stepT T d) (0, St 0 p q a a)) →
      AllQ (stepT T d) (fun x e => Qe x.2 e) (0, St 0 p q a a) l₀ →
      ∃ (d : MobilityData 2) (ev : ℕ → Ev 2 P) (g : ℕ → GS L), d.faulty.ncard ≤ 1 ∧
        g 0 = St 0 p q a a ∧ (∀ t, g (t + 1) = nst T (d.Immobile t) (g t) (ev t)) ∧
        (∀ t, Qe (g t) (ev t)) ∧ (∀ i n, ∃ m ≥ n, Cmp (g m) (ev m) i) ∧
        ∀ n, ∃ m ≥ n, (g m).pos 0 ≠ (g m).pos 1 := by
    intro d Inv l₀ hd hInv hB h0 hQ
    obtain ⟨ev, tr, t0, t1, t2, t3, t4⟩ := stream (stepT T d) (fun x e => Qe x.2 e)
      (fun x e i => Cmp x.2 e i) Inv hB _ l₀ h0 hQ
    have ht : ∀ n, (tr n).1 = n := by
      intro n
      induction n with
      | zero => rw [t0]
      | succ n ih => rw [t1]; show (tr n).1 + 1 = _; rw [ih]
    refine ⟨d, ev, fun n => (tr n).2, hd, congrArg Prod.snd t0, fun n => ?_, t2, t3, fun n => ?_⟩
    · show (tr (n + 1)).2 = _
      rw [t1]
      show nst T (d.Immobile (tr n).1) (tr n).2 (ev n) = _
      rw [ht]
    · obtain ⟨m, hm, h⟩ := t4 n
      exact ⟨m, hm, hInv _ h⟩
  rcases beats (T := T) hL with ⟨u, v, h1, h2⟩ | ⟨u, v, u', v', h1, h2⟩
  · -- a loop without a fault
    let d : MobilityData 2 := ⟨∅, fun _ => 0⟩
    have hd : ∀ t, d.Immobile t = fun _ => False := by
      intro t; funext i
      exact propext ⟨fun h => h.1, False.elim⟩
    obtain ⟨p', q', hne, l₀, e1', e2, -⟩ := h1 0 p q hpq
    obtain ⟨f1, f2, -⟩ := lift_run (T := T) l₀ 0 (St 0 p q a a) (fun t _ _ => hd t)
    refine fin d (fun x => ∃ p q, p ≠ q ∧ x.2 = St 0 p q u v) l₀ (by simp [d]) ?_ ?_ ?_ (f2 e2)
    · rintro x ⟨p, q, h, hx⟩
      rw [hx]; exact cfg_ne h _ _ _ _
    · rintro ⟨t, g⟩ ⟨p, q, h, hx⟩
      obtain rfl : g = St 0 p q u v := hx
      obtain ⟨p₁, q₁, hne₁, l, l1, l2, l3⟩ := h2 0 p q h
      obtain ⟨m1, m2, m3⟩ := lift_run (T := T) l t (St 0 p q u v) (fun t _ _ => hd t)
      refine ⟨l, ⟨p₁, q₁, hne₁, by rw [m1]; exact l1⟩, m2 l2, fun i => m3 i (l3 i ?_)⟩
      rcases eq_or_oth 0 i with hi | hi
      · exact Or.inl ⟨hi, trivial⟩
      · exact Or.inr ⟨hi, trivial⟩
    · exact ⟨p', q', hne, by rw [f1]; exact e1'⟩
  · -- robot 1 loses its mobility after the first schedule
    obtain ⟨p', q', hne, l₀, e1', e2, -⟩ := h1 0 p q hpq
    obtain ⟨⟨l₁, g1, g2, -⟩, -⟩ := h2.go hne
    let d : MobilityData 2 := ⟨{1}, fun _ => l₀.length⟩
    have hd0 : ∀ t, t < l₀.length → d.Immobile t = fun _ => False := by
      intro t ht; funext i
      exact propext ⟨fun h => absurd h.2 (not_le.2 ht), False.elim⟩
    have hd1 : ∀ t, l₀.length ≤ t → d.Immobile t = fun k => k = 1 := by
      intro t ht; funext i
      exact propext ⟨fun h => h.1, fun h => ⟨h, ht⟩⟩
    obtain ⟨f1, f2, -⟩ := lift_run (T := T) l₀ 0 (St 0 p q a a)
      (fun t _ ht => hd0 t (by simpa using ht))
    rw [e1', zero_add] at f1
    obtain ⟨k1, k2, -⟩ := lift_run (T := T) l₁ l₀.length (St 0 p' q' u v)
      (fun t ht _ => hd1 t ht)
    refine fin d (fun x => l₀.length ≤ x.1 ∧ ∃ p q, p ≠ q ∧ x.2 = St 0 p q u' v') (l₀ ++ l₁)
      (by simp [d]) ?_ ?_ ?_ ?_
    · rintro x ⟨-, p, q, h, hx⟩
      rw [hx]; exact cfg_ne h _ _ _ _
    · rintro ⟨t, g⟩ ⟨ht, p, q, h, hx⟩
      obtain rfl : g = St 0 p q u' v' := hx
      obtain ⟨-, l, l1, l2, l3⟩ := h2.go h
      obtain ⟨m1, m2, m3⟩ := lift_run (T := T) l t (St 0 p q u' v')
        (fun s hs _ => hd1 s (le_trans ht hs))
      refine ⟨l, ⟨?_, p, q, h, by rw [m1]; exact l1⟩, m2 l2, fun i => m3 i (l3 i trivial)⟩
      rw [m1]; exact le_trans ht (Nat.le_add_right _ _)
    · rw [List.foldl_append, f1, k1]
      exact ⟨Nat.le_add_right _ _, p', q', hne, g1⟩
    · refine allQ_append _ _ _ _ _ (f2 e2) ?_
      rw [f1]; exact k2 g2

end Moves

/-! ## Theorem 2: two colours do not suffice -/

section Lower

variable (alg : PlaneAlgo axes_two_lights_mobility 2)

/-- The table of a program under the normalised frames. -/
def tab : Tab (Fin alg.c) where
  N := fun a b => (alg.compute (normView a b)).2.1
  D := fun a b => (alg.compute (normView a b)).2.2
  O := fun g i => outG alg (normAdv fun j => (g.pos j, g.col j)) (fun j => (g.pos j, g.col j)) i
  hO := by
    intro g i h
    have h1 := lview_norm (fun j => (g.pos j, g.col j)) h i
    unfold outG
    rw [h1]
    rfl

/-- The states of the run with the normalised frames. -/
def cst (c₀ : Configuration (SysM alg) (planeState axes_two_lights_mobility.memory))
    (d : MobilityData 2) (ev : ℕ → Ev 2 P) : ℕ → StM alg
  | 0 => ⟨c₀, fun _ => .idle⟩
  | t + 1 => (cst c₀ d ev t).mrun (AlgM alg) (PthM alg) d
      (normAdv (X := Fin alg.c) (cst c₀ d ev t).seen) t (ev t)

/-- The run with the normalised frames. -/
def crun (c₀ : Configuration (SysM alg) (planeState axes_two_lights_mobility.memory))
    (d : MobilityData 2) (ev : ℕ → Ev 2 P) : PlaneMobilityRun axes_two_lights_mobility alg where
  c₀ := c₀
  ev := ev
  adv := fun t => normAdv (X := Fin alg.c) (cst alg c₀ d ev t).seen
  data := d

theorem crun_state (c₀ : Configuration (SysM alg) (planeState axes_two_lights_mobility.memory))
    (d : MobilityData 2) (ev : ℕ → Ev 2 P) (t : ℕ) :
    MRun.state (crun alg c₀ d ev) t = cst alg c₀ d ev t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    show (MRun.state (crun alg c₀ d ev) t).mrun _ _ _ _ _ _ = _
    rw [ih]; rfl

theorem fin_two_colours {c : ℕ} (hc : c ≤ 2) (a : Fin c) : ∃ b, ∀ x, x = a ∨ x = b := by
  by_cases h : ∃ b, b ≠ a
  · obtain ⟨b, hb⟩ := h
    refine ⟨b, fun x => ?_⟩
    by_contra hx
    push Not at hx
    have h1 := Fin.val_ne_of_ne hb
    have h2 := Fin.val_ne_of_ne hx.1
    have h3 := Fin.val_ne_of_ne hx.2
    omega
  · push Not at h
    exact ⟨a, fun x => Or.inl (h x)⟩

/-- **Theorem 2 on the runs** ([Pramanick2025Mobility] p. 7): against every program with at most two
colours, from any two distinct points, there is an admitted run that does not gather in the sense
of Definition 1.  In this run no robot looks while the two robots share a point. -/
theorem two_colours_fail (hc : alg.c ≤ 2) (w : PlaneInstance 2) (hw : w.start 0 ≠ w.start 1) :
    ∃ r : PlaneMobilityRun axes_two_lights_mobility alg,
      IndulgentAdmitted parts_two_lights_mobility axes_two_lights_mobility
        (PlaneInstance.initialConf axes_two_lights_mobility alg rfl w) r ∧
      ¬ MRun.IndulgentGathering r ∧
      ∀ t i, MRun.Looks r t i → r.pos t 0 ≠ r.pos t 1 := by
  obtain ⟨b, hL⟩ := fin_two_colours hc (alg.initLight : Fin alg.c)
  obtain ⟨d, ev, g, h1, h2, h3, h4, h5, h6⟩ := adversary (T := tab alg) hL hw
  let r := crun alg (PlaneInstance.initialConf axes_two_lights_mobility alg rfl w) d ev
  have hg : ∀ t, gst r t = g t := by
    intro t
    induction t with
    | zero =>
      rw [h2]
      refine GS.ext' ?_ ?_ ?_ <;> funext k <;> fin_cases k <;> rfl
    | succ t ih =>
      rw [h3, ← ih, gst_succ]
      show gstep _ (fun i => outG alg (normAdv (X := Fin alg.c) (cst alg _ d ev t).seen)
        (MRun.state r t).seen i) _ _ = _
      rw [← crun_state alg _ d ev t]
      rfl
  have hpos : ∀ t i, (r.pos t i : P) = (g t).pos i := by
    intro t i; rw [← hg t]; rfl
  have hsep : ∀ t, (g t).pos 0 ≠ (g t).pos 1 ∨
      ∃ i y, ev t = .arrive i ∧ (MRun.state r t).phase i = .moving y := by
    intro t
    rcases h4 t with h | ⟨i, y, he, hy⟩
    · exact Or.inl h
    · rw [← hg t] at hy
      exact Or.inr ⟨i, y, he, absPh_moving.1 hy⟩
  refine ⟨r, ⟨⟨rfl, fun _ _ => Subgroup.mem_top _, ⟨Set.toFinite _, h1⟩, fun i _ n => ?_, ?_⟩, ?_⟩,
    ?_, ?_⟩
  · obtain ⟨m, hm, h⟩ := h5 i n
    rw [← hg m] at h
    exact ⟨m, hm, (gst_completes r).2 h⟩
  · rintro i t ⟨h, -⟩
    exact absurd h (by decide)
  · intro t i j a cf a' cf' hp hi hj
    by_cases hij : i = j
    · subst hij
      rw [hi] at hj
      injection hj with e1' e2
      subst e1' e2
      exact ⟨rfl, rfl, rfl⟩
    · exfalso
      rcases hsep t with h | ⟨k, y, -, hk⟩
      · have hp' : (g t).pos i = (g t).pos j := by
          rw [← hpos, ← hpos]; exact hp
        have hj' := ne_iff_oth.1 (Ne.symm hij)
        rw [hj'] at hp'
        exact pair_ne h i hp'
      · rcases eq_or_oth i k with rfl | hk'
        · rw [hi] at hk; cases hk
        · rw [← ne_iff_oth.1 (Ne.symm hij)] at hk'
          subst hk'
          rw [hj] at hk; cases hk
  · rintro ⟨n, x, hall, -⟩
    obtain ⟨m, hm, h⟩ := h6 n
    exact h (by rw [← hpos, ← hpos]; exact (hall m hm 0).trans (hall m hm 1).symm)
  · intro t i hl
    rcases hsep t with h | ⟨k, y, he, -⟩
    · intro hp
      exact h (by rw [← hpos, ← hpos]; exact hp)
    · have h' : (ev t : Ev 2 P) = .look i := hl.1
      rw [he] at h'
      cases h'

end Lower

/-! ## The rows -/

section Rows

/-- The program of a uniform program on the team of an instance. -/
theorem uniformRun_eq (u : model_two_lights_mobility.Algo) (w : model_two_lights_mobility.World) :
    Compose.uniformRun axes_two_lights_mobility goal_two_lights_mobility
      readings_two_lights_mobility
      (parts_two_lights_mobility.admitsIdle axes_two_lights_mobility goal_two_lights_mobility rfl)
      u () w.1.1 = ⟨w.1.1, PlaneUniformProgram.run u.1 w.1.1, u.2 w.1.1 w.2.1⟩ := by
  unfold Compose.uniformRun
  exact dite_eq_left w.2.1

/-- A program solves an instance when every admitted run gathers. -/
theorem solves_iff (u : model_two_lights_mobility.Algo) (w : model_two_lights_mobility.World) :
    model_two_lights_mobility.Solves u w ↔
      (indulgentEvents parts_two_lights_mobility axes_two_lights_mobility).solves w.1.1
        (PlaneUniformProgram.run u.1 w.1.1) w.1 := by
  show (Compose.modelOf axes_two_lights_mobility goal_two_lights_mobility
    readings_two_lights_mobility).Solves (Compose.uniformRun axes_two_lights_mobility
      goal_two_lights_mobility readings_two_lights_mobility
      (parts_two_lights_mobility.admitsIdle axes_two_lights_mobility goal_two_lights_mobility rfl)
      u () w.1.1) w ↔ _
  rw [uniformRun_eq]
  constructor
  · rintro ⟨-, h⟩
    rwa [ite_eq_left readings_two_lights_mobility_events] at h
  · intro h
    refine ⟨rfl, ?_⟩
    rw [ite_eq_left readings_two_lights_mobility_events]
    exact h

theorem admits_all (u : model_two_lights_mobility.Algo) (w : model_two_lights_mobility.World) :
    model_two_lights_mobility.admits u w := by
  show (Compose.modelOf axes_two_lights_mobility goal_two_lights_mobility
    readings_two_lights_mobility).admits (Compose.uniformRun axes_two_lights_mobility
      goal_two_lights_mobility readings_two_lights_mobility
      (parts_two_lights_mobility.admitsIdle axes_two_lights_mobility goal_two_lights_mobility rfl)
      u () w.1.1) w
  rw [uniformRun_eq]
  rfl

theorem coloursAt_eq (u : model_two_lights_mobility.Algo) (w : model_two_lights_mobility.World) :
    model_two_lights_mobility.coloursAt u w = u.1.c := by
  show (Compose.modelOf axes_two_lights_mobility goal_two_lights_mobility
    readings_two_lights_mobility).colours (Compose.uniformRun axes_two_lights_mobility
      goal_two_lights_mobility readings_two_lights_mobility
      (parts_two_lights_mobility.admitsIdle axes_two_lights_mobility goal_two_lights_mobility rfl)
      u () w.1.1) = _
  rw [uniformRun_eq]
  rfl

/-- The world of two robots at the distinct points `(0, 0)` and `(1, 0)`. -/
def pairWorld : model_two_lights_mobility.World :=
  ⟨⟨2, ⟨![0, e1], 0⟩⟩, ⟨rfl, trivial, trivial⟩⟩

/-- The algorithm of §3.1 as an algorithm of the model. -/
def algo3 : model_two_lights_mobility.Algo :=
  ⟨threeColours, Compose.Parts.uniform_admissible parts_two_lights_mobility
    axes_two_lights_mobility goal_two_lights_mobility rfl threeColours⟩

/-- **Theorem 3 in the model**: the algorithm of §3.1 solves every instance. -/
theorem algo3_solves (w : model_two_lights_mobility.World) :
    model_two_lights_mobility.Solves algo3 w := by
  rw [solves_iff]
  obtain ⟨⟨k, inst⟩, hwf⟩ := w
  obtain rfl : k = 2 := hwf.1
  intro h r hadm
  obtain ⟨⟨h0, -, hf, hfair, -⟩, -⟩ := hadm
  refine threeColours_gathers inst.pattern r (fun i => ?_) hf.2 (fun i => hfair i ?_)
  · rw [h0]; rfl
  · rintro ⟨t, ht, -⟩
    exact absurd ht (by decide)

/-- **[Pramanick2025Mobility] Theorem 3** (p. 14): three colours suffice for two robots with a
mobility fault under ASYNC. -/
theorem obligation_Pramanick2025Mobility_two_lights_mobility_0 :
    Claims.gathering.obligation_Pramanick2025Mobility_two_lights_mobility_0
      model_two_lights_mobility model_two_lights_mobility_assumptions :=
  ⟨algo3, 0, ⟨pairWorld, admits_all _ _, trivial⟩, fun w _ => (coloursAt_eq algo3 w).le,
    trivial, trivial, fun w _ => algo3_solves w⟩

/-- No program with at most two colours solves the instance `pairWorld`. -/
theorem two_colours_not_solves (u : model_two_lights_mobility.Algo) (hc : u.1.c ≤ 2) :
    ¬ model_two_lights_mobility.Solves u pairWorld := by
  rw [solves_iff]
  intro hs
  obtain ⟨r, h1, h2, -⟩ := two_colours_fail
    ((PlaneUniformProgram.run u.1 2).at pairWorld.1.2.pattern) hc pairWorld.1.2
    (show (0 : P) ≠ e1 from e1_ne_zero.symm)
  exact h2 (hs rfl r h1)

/-- **[Pramanick2025Mobility] Theorem 2** (p. 7): two colours do not suffice for two robots with a
mobility fault under ASYNC. -/
theorem obligation_lb_Pramanick2025Mobility_two_lights_mobility_0 :
    Claims.gathering.obligation_lb_Pramanick2025Mobility_two_lights_mobility_0
      model_two_lights_mobility model_two_lights_mobility_assumptions := by
  rintro ⟨u, C, -, hc, -, -, hs⟩
  have hcov : Covers model_two_lights_mobility Bound.finite C u pairWorld ∧ True :=
    ⟨⟨admits_all _ _, trivial⟩, trivial⟩
  refine two_colours_not_solves u ?_ (hs pairWorld hcov)
  rw [← coloursAt_eq u pairWorld]
  exact hc pairWorld hcov

/-- **Exactly three colours** ([Pramanick2025Mobility] Theorems 2 and 3). -/
theorem obligation_optimal_colours_two_lights_mobility :
    Claims.gathering.obligation_optimal_colours_two_lights_mobility
      model_two_lights_mobility model_two_lights_mobility_assumptions :=
  TeamClass.colourComplexityIsT_of_claim_question (q := 2)
    obligation_Pramanick2025Mobility_two_lights_mobility_0
    obligation_lb_Pramanick2025Mobility_two_lights_mobility_0

/-- **The class of the lower bound is not empty and its goal can be met**: a program (three colours)
solves a covered instance with two distinct start points. -/
theorem lower_bound_met : QuestionOnT.Met model_two_lights_mobility (fun _ => True)
    Bound.finite :=
  ⟨algo3, 0, pairWorld, ⟨admits_all _ _, trivial⟩, trivial, algo3_solves _⟩

end Rows

end

end MobilityMatters.Survey.Gathering.RowsTwoLightsMobility
