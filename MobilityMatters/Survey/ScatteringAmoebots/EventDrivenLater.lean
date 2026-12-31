module

public import MobilityMatters.Survey.ScatteringAmoebots.AlgorithmAEventDrivenDeadlock

@[expose] public section

/-!
# Scattering under delayed event-driven activation ("later" reading): no program works

[Navarra2025Scattering] proves scattering for the ED-Async schedule "where a contracted particle is
activated as soon as it is (or becomes) neighboring to at least another particle" (§4.1, PDF p. 6).
This file shows that the words "as soon as" are essential: under the reading `Silbot.EventDriven`
("later": an owed activation may be served after the neighbour has left) **no** program scatters
every contracted start. All statements are over `AlgADeadlock.laterModel`, that is
`Silbot.eventDrivenLaterReading`. No survey row is bound to it, and nothing here speaks about
`model_event_driven`, whose scheduler is `Silbot.EDAtOnce` (coordinator rulings of 29 and 30 Dec
2026, hub tasks 6100 and 7790); for that model see `Rows/EventDriven.lean`.

| Source | Lean name | Start | Status |
|---|---|---|---|
| no statement of the source; the "later" variant of Theorem 6 / Corollary 2 (PDF p. 7) | `every_program_fails` | 2 to 4 contracted particles; some starts are NOT connected | PROVED: every program fails on some admitted start |
| the same as a claim over the model | `not_claimT_later` | as above | PROVED |
| a finite certificate gives an admitted periodic run | `Loop.defeats` | | PROVED |

**Proof.** The adversary uses only these views: nothing, one contracted neighbour, and, for
one kind of program, one neighbour expanded toward the particle. Let `g e` be the answer to one
contracted neighbour in direction `e`.
1. `g e` is "stay" for some `e`: two adjacent particles stay for ever.
2. `g e = e ± 1` for some `e`: two mirrored particles remain together.
3. `g e = e` and `g f = f + 3` for some `e, f`: one particle follows the other for ever.
4. `g e = e` for all `e`: the answer to an expanded neighbour gives a deadlock or a loop.
5. Otherwise some `g e` is `e ± 2` or `e + 3`. If an isolated particle moves, it follows the
   neighbour that left. If it stays, a finite check over the remaining tables (`coverB_02`,
   `coverB_23`) finds one of eight patterns, and each pattern has a loop of 2, 3 or 4 particles.
Every loop is a finite certificate checked by `decide`; `Loop.defeats` turns it into a run.

**What the runs use.** Seven of the 18 certificates (`c_drift2`, `c_drift3`, `c_bA`, `c_bB`, `c_bC`,
`c_bD`, `c_tri`) contain a Look of an isolated particle, which only the "later" reading admits.

**Limits.** Some of the starts are not connected (`c_bA` to `c_bD`, `c_tri`, `c_patE`). §4.1 (PDF
p. 6) admits "any placement of n contracted particles", but Definition 2 asks for connected starts:
the statement for connected starts only is NOT FORMALISED.
-/

namespace MobilityMatters.Survey.ScatteringAmoebots.EventDrivenLater

open MobilityMatters
open MobilityMatters.Matter (Node dirVec lattice Amp LocalOrientation)
open MobilityMatters.Assemble.Matter (MatterInstance lineInstance)
open MobilityMatters.Assemble.Matter.Silbot
open MobilityMatters.Formalization (ClaimT Bound)
open MobilityMatters.Survey.ScatteringAmoebots.AlgADeadlock (laterModel)

/-! ## Finite certificates of periodic runs -/

/-- What a contracted particle sees: nothing, or one neighbour in a direction; the flag says that
the neighbour is expanded toward the particle. -/
abbrev Obs := Option (ZMod 6 × Bool)

/-- The decision a particle holds in a certificate. `junk` is the decision of an expanded
particle, which has no effect and is not recorded. -/
inductive Hold where
  | none | junk | stay | goto (w : Node)
  deriving DecidableEq

/-- An event of a certificate: the look of an expanded particle, the look of a contracted
particle with what it sees and the direction it chooses (`none`: stay), or a move. -/
inductive CEv (n : ℕ) where
  | junk (i : Fin n) | lk (i : Fin n) (o : Obs) (r : Option (ZMod 6)) | mv (i : Fin n)
  deriving DecidableEq

/-- A state of a certificate: heads, tails, held decisions, and the particles that are known to
be owed an activation. -/
structure CSt (n : ℕ) where
  pos : Fin n → Node
  tl : Fin n → Option Node
  pd : Fin n → Hold
  ow : Fin n → Bool

variable {n : ℕ}

/-- The event of a run that a certificate event stands for. -/
def CEv.toEvent : CEv n → Event (Fin n)
  | .junk i => .look i
  | .lk i _ _ => .look i
  | .mv i => .move i

/-- A certificate state translated by `v`. -/
def CSt.shift (v : Node) (s : CSt n) : CSt n :=
  ⟨fun i => v + s.pos i, fun i => (s.tl i).map (v + ·),
    fun i => match s.pd i with | .goto w => .goto (v + w) | h => h, s.ow⟩

/-- The cell a certificate state shows at a node. -/
def CSt.cell (s : CSt n) (x : Node) : Cell :=
  if ∃ j, s.pos j = x ∧ s.tl j = none then .contracted
  else if ∃ j, s.pos j = x then .expanded else .empty

/-- The edge between two nodes is occupied. -/
def CSt.Edge (s : CSt n) (x y : Node) : Prop :=
  ∃ j, (s.pos j = x ∧ s.tl j = some y) ∨ (s.pos j = y ∧ s.tl j = some x)

instance (s : CSt n) (x y : Node) : Decidable (s.Edge x y) := by
  unfold CSt.Edge; infer_instance

/-- A contracted particle with a neighbour. -/
def CSt.Trig (s : CSt n) (i : Fin n) : Prop :=
  s.tl i = none ∧ ∃ j, i ≠ j ∧ ∃ d, s.pos j = s.pos i + dirVec d

instance (s : CSt n) (i : Fin n) : Decidable (s.Trig i) := by
  unfold CSt.Trig; infer_instance

/-- The cell seen in direction `d` under the observation `o`. -/
def obsCell (o : Obs) (d : ZMod 6) : Cell :=
  match o with
  | none => .empty
  | some (e, w) => if d = e then (if w then .expanded else .contracted) else .empty

/-- The edge in direction `d` is occupied under the observation `o`. -/
def obsEdge (o : Obs) (d : ZMod 6) : Bool :=
  match o with
  | none => false
  | some (e, w) => w && decide (d = e)

/-- The one-hop view with the content `o`. -/
def mkView (o : Obs) : View :=
  ⟨obsCell o, fun _ _ => .hidden, obsEdge o, fun _ _ => false⟩

/-- An answer as an action: `none` is stay, `some d` expands in direction `d`. -/
def act : Option (ZMod 6) → Action
  | none => .stay
  | some d => .expand d

/-- The effect of a move in a certificate state. -/
def CSt.mvd (s : CSt n) (i : Fin n) : Node × Option Node :=
  match s.tl i with
  | some w => if ∃ j, s.pos j = w then (s.pos i, some w) else (w, none)
  | none =>
    match s.pd i with
    | .goto w => if (∃ d, w = s.pos i + dirVec d) ∧ ¬ s.Edge (s.pos i) w
        then (s.pos i, some w) else (s.pos i, none)
    | _ => (s.pos i, none)

/-- The event is a look of particle `i`. -/
def CEv.Looks (i : Fin n) : CEv n → Prop
  | .junk j => j = i
  | .lk j _ _ => j = i
  | .mv _ => False

instance (i : Fin n) (e : CEv n) : Decidable (e.Looks i) := by
  cases e <;> unfold CEv.Looks <;> infer_instance

/-- The local correctness of one step `s → t` of a certificate. -/
def CSt.StepCore (s : CSt n) (e : CEv n) (t : CSt n) : Prop :=
  match e with
  | .junk i => s.pd i = .none ∧ s.tl i ≠ none ∧
      ∀ j, t.pos j = s.pos j ∧ t.tl j = s.tl j ∧ t.pd j = if j = i then .junk else s.pd j
  | .lk i o r => s.pd i = .none ∧ s.tl i = none ∧ s.ow i = true ∧
      (∀ d, s.cell (s.pos i + dirVec d) = obsCell o d ∧
        decide (s.Edge (s.pos i) (s.pos i + dirVec d)) = obsEdge o d) ∧
      ∀ j, t.pos j = s.pos j ∧ t.tl j = s.tl j ∧ t.pd j = if j = i then
        (match r with | none => .stay | some d => .goto (s.pos i + dirVec d)) else s.pd j
  | .mv i => s.pd i ≠ .none ∧ (s.pd i = .junk → s.tl i ≠ none) ∧
      ∀ j, (t.pos j, t.tl j) = (if j = i then s.mvd i else (s.pos j, s.tl j)) ∧
        t.pd j = if j = i then .none else s.pd j

instance (s : CSt n) (e : CEv n) (t : CSt n) : Decidable (s.StepCore e t) := by
  cases e <;> unfold CSt.StepCore <;> infer_instance

/-- One checked step: the local correctness, and a particle stays marked as owed only if it
is triggered now, or was owed and has not looked. -/
def CSt.Step (s : CSt n) (e : CEv n) (t : CSt n) : Prop :=
  s.StepCore e t ∧ ∀ i, t.ow i = true → t.Trig i ∨ (s.ow i = true ∧ ¬ e.Looks i)

instance (s : CSt n) (e : CEv n) (t : CSt n) : Decidable (s.Step e t) := by
  unfold CSt.Step; infer_instance

/-- A **certificate**: the states and events of `N` steps; after the last one the state is the state
of step `K`, translated by `v`, and the run continues from there. `ent` lists the responses it
uses, in global directions. -/
structure Loop (n : ℕ) where
  st : ℕ → CSt n
  ev : ℕ → CEv n
  N : ℕ
  K : ℕ
  v : Node
  ent : List (Fin n × Obs × Option (ZMod 6))

/-- The state after step `k`. -/
def Loop.nxt (C : Loop n) (k : ℕ) : CSt n :=
  if k + 1 = C.N then (C.st C.K).shift C.v else C.st (k + 1)

/-- The response used by the event is in the list. -/
def CEv.Listed (l : List (Fin n × Obs × Option (ZMod 6))) : CEv n → Prop
  | .lk i o r => (i, o, r) ∈ l
  | _ => True

instance (l : List (Fin n × Obs × Option (ZMod 6))) (e : CEv n) : Decidable (e.Listed l) := by
  cases e <;> unfold CEv.Listed <;> infer_instance

/-- The finite check of a certificate. -/
def Loop.Ok (C : Loop n) : Prop :=
  (0 < n ∧ C.K < C.N) ∧
  (∀ i, (C.st 0).tl i = none ∧ (C.st 0).pd i = .none ∧ ((C.st 0).ow i = true → (C.st 0).Trig i)) ∧
  (∀ i j, i ≠ j → (C.st 0).pos i ≠ (C.st 0).pos j) ∧
  (∀ k : Fin C.N, (C.st k).Step (C.ev k) (C.nxt k) ∧ (C.ev k).Listed C.ent) ∧
  (∀ i, (∃ k : Fin C.N, C.K ≤ k ∧ (C.ev k).toEvent = .look i) ∧
    ∃ k : Fin C.N, C.K ≤ k ∧ (C.ev k).toEvent = .move i) ∧
  ∃ k : Fin C.N, C.K ≤ k ∧ ∃ i j d, (C.st k).pos j = (C.st k).pos i + dirVec d

instance (C : Loop n) : Decidable C.Ok := by unfold Loop.Ok; infer_instance

/-! ## Frames -/

/-- The inverse of a frame. -/
def inv (o : LocalOrientation) : LocalOrientation := if o.flip then o else ⟨-o.rot, false⟩

/-- The composition of two frames. -/
def comp (s p : LocalOrientation) : LocalOrientation :=
  if s.flip then ⟨s.rot - p.rot, !p.flip⟩ else ⟨s.rot + p.rot, p.flip⟩

theorem inv_left (o : LocalOrientation) (d : ZMod 6) : (inv o).toGlobal (o.toGlobal d) = d := by
  obtain ⟨r, f⟩ := o
  cases f <;> simp [inv, LocalOrientation.toGlobal]

theorem inv_right (o : LocalOrientation) (d : ZMod 6) : o.toGlobal ((inv o).toGlobal d) = d := by
  obtain ⟨r, f⟩ := o
  cases f <;> simp [inv, LocalOrientation.toGlobal]

theorem comp_apply (s p : LocalOrientation) (d : ZMod 6) :
    (comp s p).toGlobal d = s.toGlobal (p.toGlobal d) := by
  obtain ⟨r, f⟩ := s
  obtain ⟨q, g⟩ := p
  cases f <;> cases g <;> simp [comp, LocalOrientation.toGlobal] <;> ring

/-- An observation read in another frame. -/
def Obs.map (o : LocalOrientation) (x : Obs) : Obs :=
  Option.map (fun p => (o.toGlobal p.1, p.2)) x

/-! ## Soundness of one step -/

/-- The decision held in the run is the one of the certificate, translated by `u`. -/
def HRel (u : Node) : Hold → Option Decision → Prop
  | .none, p => p = none
  | .junk, p => ∃ a, p = some a
  | .stay, p => p = some .stay
  | .goto w, p => p = some (.toward (u + w))

/-- The state `c` of a run is the certificate state `s`, translated by `u`. -/
def Rel (u : Node) (s : CSt n) (c : State (Fin n)) : Prop :=
  ∀ i, c.shape i = ⟨u + s.pos i, (s.tl i).map (u + ·)⟩ ∧ HRel u (s.pd i) (c.pending i)

theorem Rel.of_shift {u v : Node} {s : CSt n} {c : State (Fin n)} (h : Rel u (s.shift v) c) :
    Rel (u + v) s c := by
  intro i
  obtain ⟨h1, h2⟩ := h i
  refine ⟨?_, ?_⟩
  · rw [h1]
    cases ht : s.tl i <;> simp [CSt.shift, ht, add_assoc]
  · cases hp : s.pd i <;> simp_all [CSt.shift, HRel, add_assoc]

section
variable {u : Node} {s : CSt n} {c : State (Fin n)}

theorem map_eq_iff (u y : Node) (t : Option Node) :
    t.map (u + ·) = some (u + y) ↔ t = some y := by
  cases t <;> simp

theorem Rel.occ (h : Rel u s c) (x : Node) :
    occupiedAt c.shape (u + x) ↔ ∃ j, s.pos j = x := by
  unfold occupiedAt
  refine exists_congr fun j => ?_
  rw [(h j).1]; simp

theorem Rel.edge (h : Rel u s c) (x y : Node) :
    edgeOccupied c.shape (u + x) (u + y) ↔ s.Edge x y := by
  unfold edgeOccupied CSt.Edge Uses
  refine exists_congr fun j => ?_
  rw [(h j).1]
  simp only [map_eq_iff, add_right_inj]

theorem Rel.contracted (h : Rel u s c) (i : Fin n) :
    (c.shape i).contracted ↔ s.tl i = none := by
  change (c.shape i).tail = none ↔ _
  rw [(h i).1]; simp

theorem Rel.cell (h : Rel u s c) (x : Node) :
    Assemble.Matter.Silbot.cell ⟨false, false⟩ c.shape (u + x) = s.cell x := by
  have h1 : (∃ i, (c.shape i).head = u + x ∧ (c.shape i).contracted) ↔
      ∃ j, s.pos j = x ∧ s.tl j = none := by
    refine exists_congr fun j => ?_
    rw [h.contracted j, (h j).1]; simp
  unfold Assemble.Matter.Silbot.cell CSt.cell
  simp only [h1, h.occ]
  by_cases a : ∃ j, s.pos j = x ∧ s.tl j = none
  · rw [ite_eq_left a, ite_eq_left a]
  · rw [ite_eq_right a, ite_eq_right a]
    by_cases b : ∃ j, s.pos j = x
    · rw [ite_eq_left b, ite_eq_left b]
    · rw [ite_eq_right b, ite_eq_right b]; simp

theorem Rel.trig (h : Rel u s c) {i : Fin n} (ht : s.Trig i) : Triggered c.shape i := by
  obtain ⟨h1, j, hj, d, hd⟩ := ht
  refine ⟨(h.contracted i).2 h1, j, hj, d, ?_⟩
  rw [(h i).1, (h j).1, hd, add_assoc]

theorem Rel.view (h : Rel u s c) (i : Fin n) (τ : LocalOrientation) (o : Obs)
    (ho : ∀ d, s.cell (s.pos i + dirVec d) = obsCell o d ∧
        decide (s.Edge (s.pos i) (s.pos i + dirVec d)) = obsEdge o d) :
    look ⟨false, false⟩ c.shape i (inv τ) = mkView (Obs.map τ o) := by
  have hn : ∀ d, (c.shape i).neighbour (inv τ) d =
      u + (s.pos i + dirVec ((inv τ).toGlobal d)) := by
    intro d
    rw [(h i).1, ← add_assoc]; rfl
  have hiff : ∀ d e, (inv τ).toGlobal d = e ↔ d = τ.toGlobal e := by
    intro d e
    constructor
    · rintro rfl; exact (inv_right τ d).symm
    · rintro rfl; exact inv_left τ e
  have hh : (c.shape i).head = u + s.pos i := by rw [(h i).1]
  unfold look mkView
  simp only [hn, hh, h.cell, h.edge, Bool.false_eq_true, ite_false, Bool.false_and]
  congr 1
  · funext d
    rw [(ho _).1]
    rcases o with _ | ⟨e, w⟩
    · rfl
    · simp only [obsCell, Obs.map, Option.map_some, hiff]
  · funext d
    have := (ho ((inv τ).toGlobal d)).2
    have h2 : obsEdge o ((inv τ).toGlobal d) = obsEdge (Obs.map τ o) d := by
      rcases o with _ | ⟨e, w⟩
      · rfl
      · simp only [obsEdge, Obs.map, Option.map_some, hiff]
    rw [← h2, ← this]

end

/-- The program answers as the certificate says, when particle `i` reads the global directions in
the frame `τ i`. -/
def Answers (P : Program) (τ : Fin n → LocalOrientation)
    (x : Fin n × Obs × Option (ZMod 6)) : Prop :=
  P (mkView (Obs.map (τ x.1) x.2.1)) = act (x.2.2.map (τ x.1).toGlobal)

theorem step_sound {P : Program} {τ : Fin n → LocalOrientation} {u : Node} {s t : CSt n}
    {e : CEv n} {c : State (Fin n)} (h : Rel u s c) (hs : s.StepCore e t)
    (ha : ∀ i o r, e = .lk i o r → Answers P τ (i, o, r)) :
    Rel u t (c.step P ⟨false, false⟩ (fun i => inv (τ i)) e.toEvent) := by
  cases e with
  | junk i =>
    obtain ⟨h1, h2, h3⟩ := hs
    have hp : c.pending i = none := by have := (h i).2; rwa [h1] at this
    intro j
    obtain ⟨a1, a2, a3⟩ := h3 j
    simp only [CEv.toEvent, State.step, hp, ite_true]
    rw [a1, a2, a3]
    refine ⟨(h j).1, ?_⟩
    by_cases hj : j = i
    · subst hj; simp [HRel]
    · simpa [hj, Function.update_of_ne hj] using (h j).2
  | lk i o r =>
    obtain ⟨h1, h2, _, h4, h3⟩ := hs
    have hp : c.pending i = none := by have := (h i).2; rwa [h1] at this
    have hv := h.view i (τ i) o h4
    have hA := ha i o r rfl
    unfold Answers at hA
    intro j
    obtain ⟨a1, a2, a3⟩ := h3 j
    simp only [CEv.toEvent, State.step, hp, ite_true]
    rw [a1, a2, a3]
    refine ⟨(h j).1, ?_⟩
    by_cases hj : j = i
    · subst hj
      simp only [ite_true, Function.update_self]
      rw [hv, hA]
      cases r with
      | none => simp [HRel, act, resolve]
      | some d =>
        simp only [HRel, act, resolve, Option.map_some, Amp.neighbour, inv_left]
        rw [(h j).1, add_assoc]
    · simpa [hj, Function.update_of_ne hj] using (h j).2
  | mv i =>
    obtain ⟨h1, h2, h3⟩ := hs
    obtain ⟨a, hp⟩ : ∃ a, c.pending i = some a := by
      have := (h i).2
      cases hq : s.pd i <;> rw [hq] at this h1
      · exact absurd rfl h1
      · exact this
      · exact ⟨_, this⟩
      · exact ⟨_, this⟩
    intro j
    obtain ⟨a1, a3⟩ := h3 j
    simp only [CEv.toEvent, State.step, hp]
    rw [a3]
    by_cases hj : j = i
    · subst hj
      simp only [ite_true, Function.update_self] at a1 ⊢
      refine ⟨?_, rfl⟩
      have b1 : t.pos j = (s.mvd j).1 := congrArg Prod.fst a1
      have b2 : t.tl j = (s.mvd j).2 := congrArg Prod.snd a1
      rw [b1, b2]
      have hsh := (h j).1
      cases ht : s.tl j with
      | some w =>
        have htl : (c.shape j).tail = some (u + w) := by rw [hsh, ht]; rfl
        by_cases hw : ∃ k, s.pos k = w
        · rw [contract_blocked _ _ _ _ htl ((h.occ w).2 hw), hsh]
          simp [CSt.mvd, ht, hw]
        · rw [contract_forced _ _ _ _ htl (fun hx => hw ((h.occ w).1 hx))]
          simp [CSt.mvd, ht, hw]
      | none =>
        have htl : (c.shape j).tail = none := by rw [hsh, ht]; rfl
        have hhd : (c.shape j).head = u + s.pos j := by rw [hsh]
        have hr := (h j).2
        cases hq : s.pd j with
        | none => exact absurd hq h1
        | junk => exact absurd ht (h2 hq)
        | stay =>
          rw [hq, hp] at hr
          cases Option.some.inj hr
          simp only [moveShape, htl]
          rw [hsh]; simp [CSt.mvd, ht, hq]
        | goto w =>
          rw [hq, hp] at hr
          cases Option.some.inj hr
          have hadj : lattice.Adj (c.shape j).head (u + w) ↔ ∃ d, w = s.pos j + dirVec d := by
            rw [hhd]
            refine exists_congr fun d => ?_
            rw [add_assoc, add_right_inj]
          have hed : edgeOccupied c.shape (c.shape j).head (u + w) ↔ s.Edge (s.pos j) w := by
            rw [hhd]; exact h.edge _ _
          by_cases hc : (∃ d, w = s.pos j + dirVec d) ∧ ¬ s.Edge (s.pos j) w
          · rw [expand_on_free_edge _ _ _ htl (hadj.2 hc.1) (fun hx => hc.2 (hed.1 hx)), hhd]
            simp only [CSt.mvd, ht, hq, ite_eq_left hc, Option.map_some]
          · have : ¬ (lattice.Adj (c.shape j).head (u + w) ∧
                ¬ edgeOccupied c.shape (c.shape j).head (u + w)) := by
              rw [hadj, hed]; exact hc
            simp only [moveShape, htl, ite_eq_right this]
            rw [hsh]; simp only [CSt.mvd, ht, hq, ite_eq_right hc]
    · simp only [hj, ite_false, Function.update_of_ne hj] at a1 ⊢
      have b1 : t.pos j = s.pos j := congrArg Prod.fst a1
      have b2 : t.tl j = s.tl j := congrArg Prod.snd a1
      rw [b1, b2]
      exact h j

/-! ## The periodic run of a certificate -/

namespace Loop

variable (C : Loop n)

/-- The step of the certificate executed at time `t`. -/
def idx : ℕ → ℕ
  | 0 => 0
  | t + 1 => if idx t + 1 = C.N then C.K else idx t + 1

/-- The translation accumulated at time `t`. -/
def sh : ℕ → Node
  | 0 => 0
  | t + 1 => if C.idx t + 1 = C.N then sh t + C.v else sh t

/-- The run of a certificate, with the frames inverse to `τ`. -/
def run (τ : Fin n → LocalOrientation) : Run (Fin n) :=
  ⟨fun t => (C.ev (C.idx t)).toEvent, fun i => inv (τ i)⟩

/-- The start of a certificate. -/
def init : Fin n → Shape := fun i => ⟨(C.st 0).pos i, none⟩

variable {C}

theorem idx_lt (h : C.K < C.N) (t : ℕ) : C.idx t < C.N := by
  induction t with
  | zero => simp only [idx]; omega
  | succ t ih => simp only [idx]; split <;> omega

theorem idx_add (t : ℕ) : ∀ m, C.idx t + m < C.N → C.idx (t + m) = C.idx t + m
  | 0, _ => rfl
  | m + 1, h => by
    have ih := idx_add t m (by omega)
    rw [← add_assoc]
    simp only [idx, ih]
    rw [ite_eq_right (by omega)]; omega

/-- Every step of the loop part recurs. -/
theorem recurs (h : C.K < C.N) {k : ℕ} (h1 : C.K ≤ k) (h2 : k < C.N) (T : ℕ) :
    ∃ t ≥ T, C.idx t = k := by
  have a := idx_lt h T
  have b := idx_add (C := C) T (C.N - 1 - C.idx T) (by omega)
  have c : C.idx (T + (C.N - 1 - C.idx T) + 1) = C.K := by
    simp only [idx, b]; rw [ite_eq_left (by omega)]
  have d := idx_add (C := C) (T + (C.N - 1 - C.idx T) + 1) (k - C.K) (by omega)
  exact ⟨_, by omega, d.trans (by omega)⟩

variable {P : Program} {τ : Fin n → LocalOrientation}

theorem rel (hC : C.Ok) (ha : ∀ x ∈ C.ent, Answers P τ x) (t : ℕ) :
    Rel (C.sh t) (C.st (C.idx t)) ((C.run τ).state P ⟨false, false⟩ C.init t) := by
  obtain ⟨⟨_, hK⟩, h0, _, hst, _⟩ := hC
  induction t with
  | zero =>
    intro i
    obtain ⟨a, b, _⟩ := h0 i
    refine ⟨?_, ?_⟩
    · simp [Run.state, init, sh, idx, a]
    · simp only [idx, b]; rfl
  | succ t ih =>
    obtain ⟨⟨hs, _⟩, hl⟩ := hst ⟨C.idx t, idx_lt hK t⟩
    have key := step_sound (P := P) (τ := τ) ih hs (by
      intro i o r he
      simp only at hl
      rw [he] at hl
      exact ha _ hl)
    change Rel _ _ (((C.run τ).state P ⟨false, false⟩ C.init t).step P ⟨false, false⟩ _ _)
    by_cases hN : C.idx t + 1 = C.N
    · simp only [idx, sh, ite_eq_left hN]
      simp only [nxt, ite_eq_left hN] at key
      exact key.of_shift
    · simp only [idx, sh, ite_eq_right hN]
      simp only [nxt, ite_eq_right hN] at key
      exact key

theorem owed (hC : C.Ok) (ha : ∀ x ∈ C.ent, Answers P τ x) (t : ℕ) (i : Fin n)
    (ho : (C.st (C.idx t)).ow i = true) :
    Owed (C.run τ) ((C.run τ).state P ⟨false, false⟩ C.init) t i := by
  have hrel := rel hC ha
  induction t with
  | zero => exact TriggerAt.owed ((hrel 0).trig ((hC.2.1 i).2.2 ho))
  | succ t ih =>
    have hK := hC.1.2
    obtain ⟨⟨_, hs⟩, _⟩ := hC.2.2.2.1 ⟨C.idx t, idx_lt hK t⟩
    have ho' : (C.nxt (C.idx t)).ow i = true := by
      by_cases hN : C.idx t + 1 = C.N
      · simp only [idx, ite_eq_left hN] at ho
        simp only [nxt, ite_eq_left hN]; exact ho
      · simp only [idx, ite_eq_right hN] at ho
        simp only [nxt, ite_eq_right hN]; exact ho
    rcases hs i ho' with h | ⟨h, hl⟩
    · apply TriggerAt.owed
      have hr := hrel (t + 1)
      by_cases hN : C.idx t + 1 = C.N
      · simp only [nxt, ite_eq_left hN] at h
        simp only [idx, ite_eq_left hN] at hr
        refine hr.trig ?_
        obtain ⟨h1, j, hj, d, hd⟩ := h
        refine ⟨by simpa [CSt.shift] using h1, j, hj, d, ?_⟩
        simpa [CSt.shift, add_assoc] using hd
      · simp only [nxt, ite_eq_right hN] at h
        simp only [idx, ite_eq_right hN] at hr
        exact hr.trig h
    · obtain ⟨v, hv, htr, hno⟩ := ih h
      refine ⟨v, by omega, htr, fun x h1 h2 => ?_⟩
      rcases Nat.lt_or_ge x t with hx | hx
      · exact hno x h1 hx
      · obtain rfl : x = t := by omega
        intro he
        apply hl
        change (C.ev (C.idx x)).toEvent = .look i at he
        simp only
        cases hq : C.ev (C.idx x) <;> rw [hq] at he <;> simp_all [CEv.toEvent, CEv.Looks]

/-- The instance of a certificate: its first state. -/
def world (C : Loop n) : MatterInstance :=
  { (lineInstance n) with n := n, init := C.init, sources := ∅, colour := fun _ => false }

/-- **Soundness**: a program that answers as a valid certificate says does not scatter the start of
the certificate: some admitted event-driven run has two adjacent particles again and again. -/
theorem defeats (C : Loop n) (hC : C.Ok) (P : Program) (τ : Fin n → LocalOrientation)
    (ha : ∀ x ∈ C.ent, Answers P τ x) :
    ∃ w, laterModel.admits P w ∧ ¬ laterModel.Solves P w := by
  have hrel := rel hC ha
  have how := owed hC ha
  obtain ⟨⟨hn, hK⟩, h0, hinj, hst, hlive, k, hk1, i₀, j₀, d₀, hbad⟩ := hC
  have hL : ∀ i t, ∃ x ≥ t, (C.run τ).ev x = .look i := by
    intro i t
    obtain ⟨⟨q, hq, he⟩, _⟩ := hlive i
    obtain ⟨x, hx, hxq⟩ := recurs hK hq q.2 t
    exact ⟨x, hx, by change (C.ev (C.idx x)).toEvent = _; rw [hxq]; exact he⟩
  have hM : ∀ i t, ∃ x ≥ t, (C.run τ).ev x = .move i := by
    intro i t
    obtain ⟨_, ⟨q, hq, he⟩⟩ := hlive i
    obtain ⟨x, hx, hxq⟩ := recurs hK hq q.2 t
    exact ⟨x, hx, by change (C.ev (C.idx x)).toEvent = _; rw [hxq]; exact he⟩
  have hadm : Admissible eventDrivenLaterReading P C.world (C.run τ) := by
    refine ⟨trivial, ?_, ?_, fun t i _ => hL i t, fun t i _ _ => hL i t, fun t i _ => hM i t⟩
    · intro t i
      have hr := (hrel t i).2
      obtain ⟨⟨hs, _⟩, _⟩ := hst ⟨C.idx t, idx_lt hK t⟩
      simp only at hs
      constructor
      · intro he
        change (C.ev (C.idx t)).toEvent = .look i at he
        cases hq : C.ev (C.idx t) with
        | junk j =>
          rw [hq] at he hs; cases he
          rw [hs.1] at hr; exact hr
        | lk j o r =>
          rw [hq] at he hs; cases he
          rw [hs.1] at hr; exact hr
        | mv j => rw [hq] at he; cases he
      · intro he
        change (C.ev (C.idx t)).toEvent = .move i at he
        cases hq : C.ev (C.idx t) with
        | junk j => rw [hq] at he; cases he
        | lk j o r => rw [hq] at he; cases he
        | mv j =>
          rw [hq] at he hs; cases he
          intro hnone
          change ((C.run τ).state P ⟨false, false⟩ C.init t).pending i = none at hnone
          rw [hnone] at hr
          have h1 := hs.1
          cases hz : (C.st (C.idx t)).pd i <;> rw [hz] at hr h1 <;> simp [HRel] at hr h1
    · intro t i he hc
      obtain ⟨⟨hs, _⟩, _⟩ := hst ⟨C.idx t, idx_lt hK t⟩
      simp only at hs
      change (C.ev (C.idx t)).toEvent = .look i at he
      have hc' := ((hrel t).contracted i).1 hc
      cases hq : C.ev (C.idx t) with
      | junk j => rw [hq] at he hs; cases he; exact absurd hc' hs.2.1
      | lk j o r => rw [hq] at he hs; cases he; exact how t i hs.2.2.1
      | mv j => rw [hq] at he; cases he
  refine ⟨C.world, ⟨hn, trivial, ⟨fun _ => trivial, fun i j hij => ⟨hinj i j hij, ?_⟩⟩,
    fun _ => rfl⟩, ?_⟩
  · intro x y h
    simp [world, init, Uses] at h
  · rintro ⟨_, hall⟩
    obtain ⟨T, ⟨hscat, hstab⟩, _⟩ := hall _ hadm
    obtain ⟨x, hx, hxk⟩ := recurs hK hk1 k.2 T
    have hr := hrel x
    rw [hxk] at hr
    have hs := hstab x hx
    have mem : ∀ i, C.sh x + (C.st k).pos i ∈
        support ((C.run τ).state P ⟨false, false⟩ C.init x).shape :=
      fun i => Or.inl ((hr.occ _).2 ⟨i, rfl⟩)
    have m1 := mem i₀
    have m2 := mem j₀
    change support ((C.run τ).state P ⟨false, false⟩ C.init x).shape =
      support ((C.run τ).state P ⟨false, false⟩ C.init T).shape at hs
    rw [hs] at m1 m2
    exact hscat _ m1 _ m2 ⟨d₀, by rw [hbad, add_assoc]⟩

end Loop

/-- The loop of a list of steps. -/
def mkLoop (a : CSt n × CEv n) (l : List (CSt n × CEv n)) (K : ℕ) (v : Node)
    (ent : List (Fin n × Obs × Option (ZMod 6))) : Loop n :=
  ⟨fun k => ((a :: l).getD k a).1, fun k => ((a :: l).getD k a).2, l.length + 1, K, v, ent⟩

/-! ## The certificates -/

/-- Certificate: two adjacent particles that both stay. -/
def c_stay : Loop 2 := mkLoop
    (⟨![(0, 0), (1, 0)], ![none, none], ![.none, .none],
      ![true, true]⟩, .lk 0 (some (0, false)) (none))
    [(⟨![(0, 0), (1, 0)], ![none, none], ![.stay, .none],
      ![true, true]⟩, .mv 0),
     (⟨![(0, 0), (1, 0)], ![none, none], ![.none, .none],
      ![true, true]⟩, .lk 1 (some (3, false)) (none)),
     (⟨![(0, 0), (1, 0)], ![none, none], ![.none, .stay],
      ![true, true]⟩, .mv 1)]
    0 (0, 0)
    [(0, some (0, false), none), (1, some (3, false), none)]

theorem c_stay_ok : c_stay.Ok := by decide +kernel

/-- Certificate: one particle follows the other, which flees straight ahead. -/
def c_chase : Loop 2 := mkLoop
    (⟨![(0, 0), (1, 0)], ![none, none], ![.none, .none],
      ![true, true]⟩, .lk 0 (some (0, false)) (some 0))
    [(⟨![(0, 0), (1, 0)], ![none, none], ![.goto (1, 0), .none],
      ![true, true]⟩, .lk 1 (some (3, false)) (some 0)),
     (⟨![(0, 0), (1, 0)], ![none, none], ![.goto (1, 0), .goto (2, 0)],
      ![true, true]⟩, .mv 0),
     (⟨![(0, 0), (1, 0)], ![some (1, 0), none], ![.none, .goto (2, 0)],
      ![true, true]⟩, .junk 0),
     (⟨![(0, 0), (1, 0)], ![some (1, 0), none], ![.junk, .goto (2, 0)],
      ![false, true]⟩, .mv 1),
     (⟨![(0, 0), (1, 0)], ![some (1, 0), some (2, 0)], ![.junk, .none],
      ![false, true]⟩, .junk 1),
     (⟨![(0, 0), (1, 0)], ![some (1, 0), some (2, 0)], ![.junk, .junk],
      ![false, false]⟩, .mv 1),
     (⟨![(0, 0), (2, 0)], ![some (1, 0), none], ![.junk, .none],
      ![false, false]⟩, .mv 0)]
    0 (1, 0)
    [(0, some (0, false), some 0), (1, some (3, false), some 0)]

theorem c_chase_ok : c_chase.Ok := by decide +kernel

/-- Certificate: two mirrored particles that step sideways. -/
def c_side : Loop 2 := mkLoop
    (⟨![(0, 0), (1, -1)], ![none, none], ![.none, .none],
      ![true, true]⟩, .lk 1 (some (2, false)) (some 1))
    [(⟨![(0, 0), (1, -1)], ![none, none], ![.none, .goto (1, 0)],
      ![true, true]⟩, .mv 1),
     (⟨![(0, 0), (1, -1)], ![none, some (1, 0)], ![.none, .none],
      ![true, true]⟩, .junk 1),
     (⟨![(0, 0), (1, -1)], ![none, some (1, 0)], ![.none, .junk],
      ![true, false]⟩, .mv 1),
     (⟨![(0, 0), (1, 0)], ![none, none], ![.none, .none],
      ![true, true]⟩, .lk 0 (some (0, false)) (some 1)),
     (⟨![(0, 0), (1, 0)], ![none, none], ![.goto (0, 1), .none],
      ![true, true]⟩, .mv 0),
     (⟨![(0, 0), (1, 0)], ![some (0, 1), none], ![.none, .none],
      ![true, true]⟩, .junk 0),
     (⟨![(0, 0), (1, 0)], ![some (0, 1), none], ![.junk, .none],
      ![false, true]⟩, .mv 0)]
    0 (0, 1)
    [(1, some (2, false), some 1), (0, some (0, false), some 1)]

theorem c_side_ok : c_side.Ok := by decide +kernel

/-- Certificate: a pair loop. -/
def c_patA : Loop 2 := mkLoop
    (⟨![(0, 0), (0, 1)], ![none, none], ![.none, .none],
      ![true, true]⟩, .lk 0 (some (1, false)) (some 3))
    [(⟨![(0, 0), (0, 1)], ![none, none], ![.goto (-1, 0), .none],
      ![true, true]⟩, .lk 1 (some (4, false)) (some 4)),
     (⟨![(0, 0), (0, 1)], ![none, none], ![.goto (-1, 0), .goto (0, 0)],
      ![true, true]⟩, .mv 0),
     (⟨![(0, 0), (0, 1)], ![some (-1, 0), none], ![.none, .goto (0, 0)],
      ![true, true]⟩, .junk 0),
     (⟨![(0, 0), (0, 1)], ![some (-1, 0), none], ![.junk, .goto (0, 0)],
      ![false, true]⟩, .mv 0),
     (⟨![(-1, 0), (0, 1)], ![none, none], ![.none, .goto (0, 0)],
      ![false, true]⟩, .mv 1),
     (⟨![(-1, 0), (0, 1)], ![none, some (0, 0)], ![.none, .none],
      ![false, true]⟩, .junk 1),
     (⟨![(-1, 0), (0, 1)], ![none, some (0, 0)], ![.none, .junk],
      ![false, false]⟩, .mv 1),
     (⟨![(-1, 0), (0, 0)], ![none, none], ![.none, .none],
      ![true, true]⟩, .lk 0 (some (0, false)) (some 0)),
     (⟨![(-1, 0), (0, 0)], ![none, none], ![.goto (0, 0), .none],
      ![true, true]⟩, .lk 1 (some (3, false)) (some 1)),
     (⟨![(-1, 0), (0, 0)], ![none, none], ![.goto (0, 0), .goto (0, 1)],
      ![true, true]⟩, .mv 0),
     (⟨![(-1, 0), (0, 0)], ![some (0, 0), none], ![.none, .goto (0, 1)],
      ![true, true]⟩, .junk 0),
     (⟨![(-1, 0), (0, 0)], ![some (0, 0), none], ![.junk, .goto (0, 1)],
      ![false, true]⟩, .mv 1),
     (⟨![(-1, 0), (0, 0)], ![some (0, 0), some (0, 1)], ![.junk, .none],
      ![false, true]⟩, .junk 1),
     (⟨![(-1, 0), (0, 0)], ![some (0, 0), some (0, 1)], ![.junk, .junk],
      ![false, false]⟩, .mv 1),
     (⟨![(-1, 0), (0, 1)], ![some (0, 0), none], ![.junk, .none],
      ![false, false]⟩, .mv 0)]
    0 (0, 0)
    [(0, some (1, false), some 3), (1, some (4, false), some 4), (0, some (0, false), some 0), (1, some (3, false), some 1)]

theorem c_patA_ok : c_patA.Ok := by decide +kernel

/-- Certificate: a pair loop. -/
def c_patP5 : Loop 2 := mkLoop
    (⟨![(0, 0), (-1, 0)], ![none, none], ![.none, .none],
      ![true, true]⟩, .lk 0 (some (3, false)) (some 1))
    [(⟨![(0, 0), (-1, 0)], ![none, none], ![.goto (0, 1), .none],
      ![true, true]⟩, .lk 1 (some (0, false)) (some 0)),
     (⟨![(0, 0), (-1, 0)], ![none, none], ![.goto (0, 1), .goto (0, 0)],
      ![true, true]⟩, .mv 0),
     (⟨![(0, 0), (-1, 0)], ![some (0, 1), none], ![.none, .goto (0, 0)],
      ![true, true]⟩, .junk 0),
     (⟨![(0, 0), (-1, 0)], ![some (0, 1), none], ![.junk, .goto (0, 0)],
      ![false, true]⟩, .mv 0),
     (⟨![(0, 1), (-1, 0)], ![none, none], ![.none, .goto (0, 0)],
      ![false, true]⟩, .mv 1),
     (⟨![(0, 1), (-1, 0)], ![none, some (0, 0)], ![.none, .none],
      ![false, true]⟩, .junk 1),
     (⟨![(0, 1), (-1, 0)], ![none, some (0, 0)], ![.none, .junk],
      ![false, false]⟩, .mv 1),
     (⟨![(0, 1), (0, 0)], ![none, none], ![.none, .none],
      ![true, true]⟩, .lk 0 (some (4, false)) (some 0)),
     (⟨![(0, 1), (0, 0)], ![none, none], ![.goto (1, 1), .none],
      ![true, true]⟩, .lk 1 (some (1, false)) (some 1)),
     (⟨![(0, 1), (0, 0)], ![none, none], ![.goto (1, 1), .goto (0, 1)],
      ![true, true]⟩, .mv 0),
     (⟨![(0, 1), (0, 0)], ![some (1, 1), none], ![.none, .goto (0, 1)],
      ![true, true]⟩, .junk 0),
     (⟨![(0, 1), (0, 0)], ![some (1, 1), none], ![.junk, .goto (0, 1)],
      ![false, true]⟩, .mv 0),
     (⟨![(1, 1), (0, 0)], ![none, none], ![.none, .goto (0, 1)],
      ![false, true]⟩, .mv 1),
     (⟨![(1, 1), (0, 0)], ![none, some (0, 1)], ![.none, .none],
      ![false, true]⟩, .junk 1),
     (⟨![(1, 1), (0, 0)], ![none, some (0, 1)], ![.none, .junk],
      ![false, false]⟩, .mv 1)]
    0 (1, 1)
    [(0, some (3, false), some 1), (1, some (0, false), some 0), (0, some (4, false), some 0), (1, some (1, false), some 1)]

theorem c_patP5_ok : c_patP5.Ok := by decide +kernel

/-- Certificate: a particle steps away and the isolated one follows. -/
def c_drift2 : Loop 2 := mkLoop
    (⟨![(0, 0), (1, 0)], ![none, none], ![.none, .none],
      ![true, true]⟩, .lk 0 (some (0, false)) (some 2))
    [(⟨![(0, 0), (1, 0)], ![none, none], ![.goto (-1, 1), .none],
      ![true, true]⟩, .mv 0),
     (⟨![(0, 0), (1, 0)], ![some (-1, 1), none], ![.none, .none],
      ![true, true]⟩, .junk 0),
     (⟨![(0, 0), (1, 0)], ![some (-1, 1), none], ![.junk, .none],
      ![false, true]⟩, .mv 0),
     (⟨![(-1, 1), (1, 0)], ![none, none], ![.none, .none],
      ![false, true]⟩, .lk 1 (none) (some 2)),
     (⟨![(-1, 1), (1, 0)], ![none, none], ![.none, .goto (0, 1)],
      ![false, false]⟩, .mv 1),
     (⟨![(-1, 1), (1, 0)], ![none, some (0, 1)], ![.none, .none],
      ![false, false]⟩, .junk 1),
     (⟨![(-1, 1), (1, 0)], ![none, some (0, 1)], ![.none, .junk],
      ![false, false]⟩, .mv 1)]
    0 (-1, 1)
    [(0, some (0, false), some 2), (1, none, some 2)]

theorem c_drift2_ok : c_drift2.Ok := by decide +kernel

/-- Certificate: a particle steps straight away and the isolated one follows. -/
def c_drift3 : Loop 2 := mkLoop
    (⟨![(0, 0), (1, 0)], ![none, none], ![.none, .none],
      ![true, true]⟩, .lk 0 (some (0, false)) (some 3))
    [(⟨![(0, 0), (1, 0)], ![none, none], ![.goto (-1, 0), .none],
      ![true, true]⟩, .mv 0),
     (⟨![(0, 0), (1, 0)], ![some (-1, 0), none], ![.none, .none],
      ![true, true]⟩, .junk 0),
     (⟨![(0, 0), (1, 0)], ![some (-1, 0), none], ![.junk, .none],
      ![false, true]⟩, .mv 0),
     (⟨![(-1, 0), (1, 0)], ![none, none], ![.none, .none],
      ![false, true]⟩, .lk 1 (none) (some 3)),
     (⟨![(-1, 0), (1, 0)], ![none, none], ![.none, .goto (0, 0)],
      ![false, false]⟩, .mv 1),
     (⟨![(-1, 0), (1, 0)], ![none, some (0, 0)], ![.none, .none],
      ![false, false]⟩, .junk 1),
     (⟨![(-1, 0), (1, 0)], ![none, some (0, 0)], ![.none, .junk],
      ![false, false]⟩, .mv 1)]
    0 (-1, 0)
    [(0, some (0, false), some 3), (1, none, some 3)]

theorem c_drift3_ok : c_drift3.Ok := by decide +kernel

/-- Certificate: a walker between two particles. -/
def c_bA : Loop 3 := mkLoop
    (⟨![(0, 0), (0, 1), (0, -2)], ![none, none, none], ![.none, .none, .none],
      ![true, true, false]⟩, .lk 0 (some (1, false)) (some 4))
    [(⟨![(0, 0), (0, 1), (0, -2)], ![none, none, none], ![.goto (0, -1), .none, .none],
      ![true, true, false]⟩, .mv 0),
     (⟨![(0, 0), (0, 1), (0, -2)], ![some (0, -1), none, none], ![.none, .none, .none],
      ![true, true, false]⟩, .junk 0),
     (⟨![(0, 0), (0, 1), (0, -2)], ![some (0, -1), none, none], ![.junk, .none, .none],
      ![false, true, false]⟩, .mv 0),
     (⟨![(0, -1), (0, 1), (0, -2)], ![none, none, none], ![.none, .none, .none],
      ![true, true, true]⟩, .lk 0 (some (4, false)) (some 1)),
     (⟨![(0, -1), (0, 1), (0, -2)], ![none, none, none], ![.goto (0, 0), .none, .none],
      ![true, true, true]⟩, .mv 0),
     (⟨![(0, -1), (0, 1), (0, -2)], ![some (0, 0), none, none], ![.none, .none, .none],
      ![true, true, true]⟩, .junk 0),
     (⟨![(0, -1), (0, 1), (0, -2)], ![some (0, 0), none, none], ![.junk, .none, .none],
      ![false, true, true]⟩, .lk 1 (none) (none)),
     (⟨![(0, -1), (0, 1), (0, -2)], ![some (0, 0), none, none], ![.junk, .stay, .none],
      ![false, false, true]⟩, .mv 0),
     (⟨![(0, 0), (0, 1), (0, -2)], ![none, none, none], ![.none, .stay, .none],
      ![true, true, true]⟩, .mv 1),
     (⟨![(0, 0), (0, 1), (0, -2)], ![none, none, none], ![.none, .none, .none],
      ![true, true, true]⟩, .lk 2 (none) (none)),
     (⟨![(0, 0), (0, 1), (0, -2)], ![none, none, none], ![.none, .none, .stay],
      ![true, true, false]⟩, .mv 2)]
    0 (0, 0)
    [(0, some (1, false), some 4), (0, some (4, false), some 1), (1, none, none), (2, none, none)]

theorem c_bA_ok : c_bA.Ok := by decide +kernel

/-- Certificate: a walker between two particles. -/
def c_bB : Loop 3 := mkLoop
    (⟨![(0, 0), (1, 0), (-1, 2)], ![none, none, none], ![.none, .none, .none],
      ![true, true, false]⟩, .lk 0 (some (0, false)) (some 2))
    [(⟨![(0, 0), (1, 0), (-1, 2)], ![none, none, none], ![.goto (-1, 1), .none, .none],
      ![true, true, false]⟩, .mv 0),
     (⟨![(0, 0), (1, 0), (-1, 2)], ![some (-1, 1), none, none], ![.none, .none, .none],
      ![true, true, false]⟩, .junk 0),
     (⟨![(0, 0), (1, 0), (-1, 2)], ![some (-1, 1), none, none], ![.junk, .none, .none],
      ![false, true, false]⟩, .mv 0),
     (⟨![(-1, 1), (1, 0), (-1, 2)], ![none, none, none], ![.none, .none, .none],
      ![true, true, true]⟩, .lk 0 (some (1, false)) (some 5)),
     (⟨![(-1, 1), (1, 0), (-1, 2)], ![none, none, none], ![.goto (0, 0), .none, .none],
      ![true, true, true]⟩, .mv 0),
     (⟨![(-1, 1), (1, 0), (-1, 2)], ![some (0, 0), none, none], ![.none, .none, .none],
      ![true, true, true]⟩, .junk 0),
     (⟨![(-1, 1), (1, 0), (-1, 2)], ![some (0, 0), none, none], ![.junk, .none, .none],
      ![false, true, true]⟩, .lk 1 (none) (none)),
     (⟨![(-1, 1), (1, 0), (-1, 2)], ![some (0, 0), none, none], ![.junk, .stay, .none],
      ![false, false, true]⟩, .mv 0),
     (⟨![(0, 0), (1, 0), (-1, 2)], ![none, none, none], ![.none, .stay, .none],
      ![true, true, true]⟩, .mv 1),
     (⟨![(0, 0), (1, 0), (-1, 2)], ![none, none, none], ![.none, .none, .none],
      ![true, true, true]⟩, .lk 2 (none) (none)),
     (⟨![(0, 0), (1, 0), (-1, 2)], ![none, none, none], ![.none, .none, .stay],
      ![true, true, false]⟩, .mv 2)]
    0 (0, 0)
    [(0, some (0, false), some 2), (0, some (1, false), some 5), (1, none, none), (2, none, none)]

theorem c_bB_ok : c_bB.Ok := by decide +kernel

/-- Certificate: a walker between two particles. -/
def c_bC : Loop 3 := mkLoop
    (⟨![(0, 0), (1, 0), (-2, 1)], ![none, none, none], ![.none, .none, .none],
      ![true, true, false]⟩, .lk 0 (some (0, false)) (some 2))
    [(⟨![(0, 0), (1, 0), (-2, 1)], ![none, none, none], ![.goto (-1, 1), .none, .none],
      ![true, true, false]⟩, .mv 0),
     (⟨![(0, 0), (1, 0), (-2, 1)], ![some (-1, 1), none, none], ![.none, .none, .none],
      ![true, true, false]⟩, .junk 0),
     (⟨![(0, 0), (1, 0), (-2, 1)], ![some (-1, 1), none, none], ![.junk, .none, .none],
      ![false, true, false]⟩, .mv 0),
     (⟨![(-1, 1), (1, 0), (-2, 1)], ![none, none, none], ![.none, .none, .none],
      ![true, true, true]⟩, .lk 0 (some (3, false)) (some 5)),
     (⟨![(-1, 1), (1, 0), (-2, 1)], ![none, none, none], ![.goto (0, 0), .none, .none],
      ![true, true, true]⟩, .mv 0),
     (⟨![(-1, 1), (1, 0), (-2, 1)], ![some (0, 0), none, none], ![.none, .none, .none],
      ![true, true, true]⟩, .junk 0),
     (⟨![(-1, 1), (1, 0), (-2, 1)], ![some (0, 0), none, none], ![.junk, .none, .none],
      ![false, true, true]⟩, .lk 1 (none) (none)),
     (⟨![(-1, 1), (1, 0), (-2, 1)], ![some (0, 0), none, none], ![.junk, .stay, .none],
      ![false, false, true]⟩, .mv 0),
     (⟨![(0, 0), (1, 0), (-2, 1)], ![none, none, none], ![.none, .stay, .none],
      ![true, true, true]⟩, .mv 1),
     (⟨![(0, 0), (1, 0), (-2, 1)], ![none, none, none], ![.none, .none, .none],
      ![true, true, true]⟩, .lk 2 (none) (none)),
     (⟨![(0, 0), (1, 0), (-2, 1)], ![none, none, none], ![.none, .none, .stay],
      ![true, true, false]⟩, .mv 2)]
    0 (0, 0)
    [(0, some (0, false), some 2), (0, some (3, false), some 5), (1, none, none), (2, none, none)]

theorem c_bC_ok : c_bC.Ok := by decide +kernel

/-- Certificate: a walker between two particles. -/
def c_bD : Loop 3 := mkLoop
    (⟨![(0, 0), (1, 0), (-2, 1)], ![none, none, none], ![.none, .none, .none],
      ![true, true, false]⟩, .lk 0 (some (0, false)) (some 3))
    [(⟨![(0, 0), (1, 0), (-2, 1)], ![none, none, none], ![.goto (-1, 0), .none, .none],
      ![true, true, false]⟩, .mv 0),
     (⟨![(0, 0), (1, 0), (-2, 1)], ![some (-1, 0), none, none], ![.none, .none, .none],
      ![true, true, false]⟩, .junk 0),
     (⟨![(0, 0), (1, 0), (-2, 1)], ![some (-1, 0), none, none], ![.junk, .none, .none],
      ![false, true, false]⟩, .mv 0),
     (⟨![(-1, 0), (1, 0), (-2, 1)], ![none, none, none], ![.none, .none, .none],
      ![true, true, true]⟩, .lk 0 (some (2, false)) (some 0)),
     (⟨![(-1, 0), (1, 0), (-2, 1)], ![none, none, none], ![.goto (0, 0), .none, .none],
      ![true, true, true]⟩, .mv 0),
     (⟨![(-1, 0), (1, 0), (-2, 1)], ![some (0, 0), none, none], ![.none, .none, .none],
      ![true, true, true]⟩, .junk 0),
     (⟨![(-1, 0), (1, 0), (-2, 1)], ![some (0, 0), none, none], ![.junk, .none, .none],
      ![false, true, true]⟩, .lk 1 (none) (none)),
     (⟨![(-1, 0), (1, 0), (-2, 1)], ![some (0, 0), none, none], ![.junk, .stay, .none],
      ![false, false, true]⟩, .mv 0),
     (⟨![(0, 0), (1, 0), (-2, 1)], ![none, none, none], ![.none, .stay, .none],
      ![true, true, true]⟩, .mv 1),
     (⟨![(0, 0), (1, 0), (-2, 1)], ![none, none, none], ![.none, .none, .none],
      ![true, true, true]⟩, .lk 2 (none) (none)),
     (⟨![(0, 0), (1, 0), (-2, 1)], ![none, none, none], ![.none, .none, .stay],
      ![true, true, false]⟩, .mv 2)]
    0 (0, 0)
    [(0, some (0, false), some 3), (0, some (2, false), some 0), (1, none, none), (2, none, none)]

theorem c_bD_ok : c_bD.Ok := by decide +kernel

/-- Certificate: a walker on a triangle between three particles. -/
def c_tri : Loop 4 := mkLoop
    (⟨![(0, 0), (-1, 0), (2, -1), (0, 2)], ![none, none, none, none], ![.none, .none, .none, .none],
      ![true, true, false, false]⟩, .lk 0 (some (3, false)) (some 0))
    [(⟨![(0, 0), (-1, 0), (2, -1), (0, 2)], ![none, none, none, none], ![.goto (1, 0), .none, .none, .none],
      ![true, true, false, false]⟩, .mv 0),
     (⟨![(0, 0), (-1, 0), (2, -1), (0, 2)], ![some (1, 0), none, none, none], ![.none, .none, .none, .none],
      ![true, true, false, false]⟩, .junk 0),
     (⟨![(0, 0), (-1, 0), (2, -1), (0, 2)], ![some (1, 0), none, none, none], ![.junk, .none, .none, .none],
      ![false, true, false, false]⟩, .mv 0),
     (⟨![(1, 0), (-1, 0), (2, -1), (0, 2)], ![none, none, none, none], ![.none, .none, .none, .none],
      ![true, true, true, false]⟩, .lk 0 (some (5, false)) (some 2)),
     (⟨![(1, 0), (-1, 0), (2, -1), (0, 2)], ![none, none, none, none], ![.goto (0, 1), .none, .none, .none],
      ![true, true, true, false]⟩, .mv 0),
     (⟨![(1, 0), (-1, 0), (2, -1), (0, 2)], ![some (0, 1), none, none, none], ![.none, .none, .none, .none],
      ![true, true, true, false]⟩, .junk 0),
     (⟨![(1, 0), (-1, 0), (2, -1), (0, 2)], ![some (0, 1), none, none, none], ![.junk, .none, .none, .none],
      ![false, true, true, false]⟩, .mv 0),
     (⟨![(0, 1), (-1, 0), (2, -1), (0, 2)], ![none, none, none, none], ![.none, .none, .none, .none],
      ![true, true, true, true]⟩, .lk 0 (some (1, false)) (some 4)),
     (⟨![(0, 1), (-1, 0), (2, -1), (0, 2)], ![none, none, none, none], ![.goto (0, 0), .none, .none, .none],
      ![true, true, true, true]⟩, .mv 0),
     (⟨![(0, 1), (-1, 0), (2, -1), (0, 2)], ![some (0, 0), none, none, none], ![.none, .none, .none, .none],
      ![true, true, true, true]⟩, .junk 0),
     (⟨![(0, 1), (-1, 0), (2, -1), (0, 2)], ![some (0, 0), none, none, none], ![.junk, .none, .none, .none],
      ![false, true, true, true]⟩, .lk 1 (none) (none)),
     (⟨![(0, 1), (-1, 0), (2, -1), (0, 2)], ![some (0, 0), none, none, none], ![.junk, .stay, .none, .none],
      ![false, false, true, true]⟩, .mv 0),
     (⟨![(0, 0), (-1, 0), (2, -1), (0, 2)], ![none, none, none, none], ![.none, .stay, .none, .none],
      ![true, true, true, true]⟩, .mv 1),
     (⟨![(0, 0), (-1, 0), (2, -1), (0, 2)], ![none, none, none, none], ![.none, .none, .none, .none],
      ![true, true, true, true]⟩, .lk 2 (none) (none)),
     (⟨![(0, 0), (-1, 0), (2, -1), (0, 2)], ![none, none, none, none], ![.none, .none, .stay, .none],
      ![true, true, false, true]⟩, .mv 2),
     (⟨![(0, 0), (-1, 0), (2, -1), (0, 2)], ![none, none, none, none], ![.none, .none, .none, .none],
      ![true, true, false, true]⟩, .lk 3 (none) (none)),
     (⟨![(0, 0), (-1, 0), (2, -1), (0, 2)], ![none, none, none, none], ![.none, .none, .none, .stay],
      ![true, true, false, false]⟩, .mv 3)]
    0 (0, 0)
    [(0, some (3, false), some 0), (0, some (5, false), some 2), (0, some (1, false), some 4), (1, none, none), (2, none, none), (3, none, none)]

theorem c_tri_ok : c_tri.Ok := by decide +kernel

/-- Certificate: a loop of three particles. -/
def c_patE : Loop 3 := mkLoop
    (⟨![(0, 0), (3, -2), (1, 0)], ![none, none, none], ![.none, .none, .none],
      ![true, false, true]⟩, .lk 0 (some (0, false)) (some 0))
    [(⟨![(0, 0), (3, -2), (1, 0)], ![none, none, none], ![.goto (1, 0), .none, .none],
      ![true, false, true]⟩, .lk 2 (some (3, false)) (some 5)),
     (⟨![(0, 0), (3, -2), (1, 0)], ![none, none, none], ![.goto (1, 0), .none, .goto (2, -1)],
      ![true, false, true]⟩, .mv 0),
     (⟨![(0, 0), (3, -2), (1, 0)], ![some (1, 0), none, none], ![.none, .none, .goto (2, -1)],
      ![true, false, true]⟩, .junk 0),
     (⟨![(0, 0), (3, -2), (1, 0)], ![some (1, 0), none, none], ![.junk, .none, .goto (2, -1)],
      ![false, false, true]⟩, .mv 2),
     (⟨![(0, 0), (3, -2), (1, 0)], ![some (1, 0), none, some (2, -1)], ![.junk, .none, .none],
      ![false, false, true]⟩, .junk 2),
     (⟨![(0, 0), (3, -2), (1, 0)], ![some (1, 0), none, some (2, -1)], ![.junk, .none, .junk],
      ![false, false, false]⟩, .mv 2),
     (⟨![(0, 0), (3, -2), (2, -1)], ![some (1, 0), none, none], ![.junk, .none, .none],
      ![false, true, true]⟩, .lk 1 (some (2, false)) (some 0)),
     (⟨![(0, 0), (3, -2), (2, -1)], ![some (1, 0), none, none], ![.junk, .goto (4, -2), .none],
      ![false, true, true]⟩, .lk 2 (some (5, false)) (some 1)),
     (⟨![(0, 0), (3, -2), (2, -1)], ![some (1, 0), none, none], ![.junk, .goto (4, -2), .goto (2, 0)],
      ![false, true, true]⟩, .mv 0),
     (⟨![(1, 0), (3, -2), (2, -1)], ![none, none, none], ![.none, .goto (4, -2), .goto (2, 0)],
      ![true, true, true]⟩, .mv 1),
     (⟨![(1, 0), (3, -2), (2, -1)], ![none, some (4, -2), none], ![.none, .none, .goto (2, 0)],
      ![true, true, true]⟩, .junk 1),
     (⟨![(1, 0), (3, -2), (2, -1)], ![none, some (4, -2), none], ![.none, .junk, .goto (2, 0)],
      ![true, false, true]⟩, .mv 1),
     (⟨![(1, 0), (4, -2), (2, -1)], ![none, none, none], ![.none, .none, .goto (2, 0)],
      ![true, false, true]⟩, .mv 2),
     (⟨![(1, 0), (4, -2), (2, -1)], ![none, none, some (2, 0)], ![.none, .none, .none],
      ![true, false, true]⟩, .junk 2),
     (⟨![(1, 0), (4, -2), (2, -1)], ![none, none, some (2, 0)], ![.none, .none, .junk],
      ![true, false, false]⟩, .mv 2)]
    0 (1, 0)
    [(0, some (0, false), some 0), (2, some (3, false), some 5), (1, some (2, false), some 0), (2, some (5, false), some 1)]

theorem c_patE_ok : c_patE.Ok := by decide +kernel

/-- Certificate: two particles that expand toward each other in turn. -/
def c_ptr1 : Loop 2 := mkLoop
    (⟨![(0, 0), (0, -1)], ![none, none], ![.none, .none],
      ![true, true]⟩, .lk 1 (some (1, false)) (some 1))
    [(⟨![(0, 0), (0, -1)], ![none, none], ![.none, .goto (0, 0)],
      ![true, true]⟩, .mv 1),
     (⟨![(0, 0), (0, -1)], ![none, some (0, 0)], ![.none, .none],
      ![true, true]⟩, .lk 0 (some (4, true)) (some 3)),
     (⟨![(0, 0), (0, -1)], ![none, some (0, 0)], ![.goto (-1, 0), .none],
      ![true, true]⟩, .mv 0),
     (⟨![(0, 0), (0, -1)], ![some (-1, 0), some (0, 0)], ![.none, .none],
      ![true, true]⟩, .junk 0),
     (⟨![(0, 0), (0, -1)], ![some (-1, 0), some (0, 0)], ![.junk, .none],
      ![false, true]⟩, .mv 0),
     (⟨![(-1, 0), (0, -1)], ![none, some (0, 0)], ![.none, .none],
      ![true, true]⟩, .junk 1),
     (⟨![(-1, 0), (0, -1)], ![none, some (0, 0)], ![.none, .junk],
      ![true, false]⟩, .mv 1),
     (⟨![(-1, 0), (0, 0)], ![none, none], ![.none, .none],
      ![true, true]⟩, .lk 0 (some (0, false)) (some 0)),
     (⟨![(-1, 0), (0, 0)], ![none, none], ![.goto (0, 0), .none],
      ![true, true]⟩, .mv 0),
     (⟨![(-1, 0), (0, 0)], ![some (0, 0), none], ![.none, .none],
      ![true, true]⟩, .junk 0),
     (⟨![(-1, 0), (0, 0)], ![some (0, 0), none], ![.junk, .none],
      ![false, true]⟩, .lk 1 (some (3, true)) (some 4)),
     (⟨![(-1, 0), (0, 0)], ![some (0, 0), none], ![.junk, .goto (0, -1)],
      ![false, true]⟩, .mv 1),
     (⟨![(-1, 0), (0, 0)], ![some (0, 0), some (0, -1)], ![.junk, .none],
      ![false, true]⟩, .junk 1),
     (⟨![(-1, 0), (0, 0)], ![some (0, 0), some (0, -1)], ![.junk, .junk],
      ![false, false]⟩, .mv 1),
     (⟨![(-1, 0), (0, -1)], ![some (0, 0), none], ![.junk, .none],
      ![false, true]⟩, .mv 0)]
    0 (0, 0)
    [(1, some (1, false), some 1), (0, some (4, true), some 3), (0, some (0, false), some 0), (1, some (3, true), some 4)]

theorem c_ptr1_ok : c_ptr1.Ok := by decide +kernel

/-- Certificate: two particles that expand toward each other in turn. -/
def c_ptr2 : Loop 2 := mkLoop
    (⟨![(0, 0), (1, -1)], ![none, none], ![.none, .none],
      ![true, true]⟩, .lk 1 (some (2, false)) (some 2))
    [(⟨![(0, 0), (1, -1)], ![none, none], ![.none, .goto (0, 0)],
      ![true, true]⟩, .mv 1),
     (⟨![(0, 0), (1, -1)], ![none, some (0, 0)], ![.none, .none],
      ![true, true]⟩, .lk 0 (some (5, true)) (some 3)),
     (⟨![(0, 0), (1, -1)], ![none, some (0, 0)], ![.goto (-1, 0), .none],
      ![true, true]⟩, .mv 0),
     (⟨![(0, 0), (1, -1)], ![some (-1, 0), some (0, 0)], ![.none, .none],
      ![true, true]⟩, .junk 0),
     (⟨![(0, 0), (1, -1)], ![some (-1, 0), some (0, 0)], ![.junk, .none],
      ![false, true]⟩, .mv 0),
     (⟨![(-1, 0), (1, -1)], ![none, some (0, 0)], ![.none, .none],
      ![false, true]⟩, .junk 1),
     (⟨![(-1, 0), (1, -1)], ![none, some (0, 0)], ![.none, .junk],
      ![false, false]⟩, .mv 1),
     (⟨![(-1, 0), (0, 0)], ![none, none], ![.none, .none],
      ![true, true]⟩, .lk 0 (some (0, false)) (some 0)),
     (⟨![(-1, 0), (0, 0)], ![none, none], ![.goto (0, 0), .none],
      ![true, true]⟩, .mv 0),
     (⟨![(-1, 0), (0, 0)], ![some (0, 0), none], ![.none, .none],
      ![true, true]⟩, .junk 0),
     (⟨![(-1, 0), (0, 0)], ![some (0, 0), none], ![.junk, .none],
      ![false, true]⟩, .lk 1 (some (3, true)) (some 5)),
     (⟨![(-1, 0), (0, 0)], ![some (0, 0), none], ![.junk, .goto (1, -1)],
      ![false, true]⟩, .mv 1),
     (⟨![(-1, 0), (0, 0)], ![some (0, 0), some (1, -1)], ![.junk, .none],
      ![false, true]⟩, .junk 1),
     (⟨![(-1, 0), (0, 0)], ![some (0, 0), some (1, -1)], ![.junk, .junk],
      ![false, false]⟩, .mv 1),
     (⟨![(-1, 0), (1, -1)], ![some (0, 0), none], ![.junk, .none],
      ![false, false]⟩, .mv 0)]
    0 (0, 0)
    [(1, some (2, false), some 2), (0, some (5, true), some 3), (0, some (0, false), some 0), (1, some (3, true), some 5)]

theorem c_ptr2_ok : c_ptr2.Ok := by decide +kernel

/-- Certificate: two particles that expand toward each other in turn. -/
def c_ptr3 : Loop 2 := mkLoop
    (⟨![(0, 0), (1, 0)], ![none, none], ![.none, .none],
      ![true, true]⟩, .lk 0 (some (0, false)) (some 0))
    [(⟨![(0, 0), (1, 0)], ![none, none], ![.goto (1, 0), .none],
      ![true, true]⟩, .mv 0),
     (⟨![(0, 0), (1, 0)], ![some (1, 0), none], ![.none, .none],
      ![true, true]⟩, .junk 0),
     (⟨![(0, 0), (1, 0)], ![some (1, 0), none], ![.junk, .none],
      ![false, true]⟩, .lk 1 (some (3, true)) (some 0)),
     (⟨![(0, 0), (1, 0)], ![some (1, 0), none], ![.junk, .goto (2, 0)],
      ![false, true]⟩, .mv 1),
     (⟨![(0, 0), (1, 0)], ![some (1, 0), some (2, 0)], ![.junk, .none],
      ![false, true]⟩, .junk 1),
     (⟨![(0, 0), (1, 0)], ![some (1, 0), some (2, 0)], ![.junk, .junk],
      ![false, false]⟩, .mv 1),
     (⟨![(0, 0), (2, 0)], ![some (1, 0), none], ![.junk, .none],
      ![false, false]⟩, .mv 0)]
    0 (1, 0)
    [(0, some (0, false), some 0), (1, some (3, true), some 0)]

theorem c_ptr3_ok : c_ptr3.Ok := by decide +kernel

/-- Certificate: a particle expanded toward a particle that stays. -/
def c_stuckS : Loop 2 := mkLoop
    (⟨![(0, 0), (1, 0)], ![none, none], ![.none, .none],
      ![true, true]⟩, .lk 0 (some (0, false)) (some 0))
    [(⟨![(0, 0), (1, 0)], ![none, none], ![.goto (1, 0), .none],
      ![true, true]⟩, .mv 0),
     (⟨![(0, 0), (1, 0)], ![some (1, 0), none], ![.none, .none],
      ![false, true]⟩, .junk 0),
     (⟨![(0, 0), (1, 0)], ![some (1, 0), none], ![.junk, .none],
      ![false, true]⟩, .mv 0),
     (⟨![(0, 0), (1, 0)], ![some (1, 0), none], ![.none, .none],
      ![false, true]⟩, .lk 1 (some (3, true)) (none)),
     (⟨![(0, 0), (1, 0)], ![some (1, 0), none], ![.none, .stay],
      ![false, true]⟩, .mv 1)]
    2 (0, 0)
    [(0, some (0, false), some 0), (1, some (3, true), none)]

theorem c_stuckS_ok : c_stuckS.Ok := by decide +kernel

/-- Certificate: a particle expanded toward a particle that wants to swap. -/
def c_stuckT : Loop 2 := mkLoop
    (⟨![(0, 0), (1, 0)], ![none, none], ![.none, .none],
      ![true, true]⟩, .lk 0 (some (0, false)) (some 0))
    [(⟨![(0, 0), (1, 0)], ![none, none], ![.goto (1, 0), .none],
      ![true, true]⟩, .mv 0),
     (⟨![(0, 0), (1, 0)], ![some (1, 0), none], ![.none, .none],
      ![false, true]⟩, .junk 0),
     (⟨![(0, 0), (1, 0)], ![some (1, 0), none], ![.junk, .none],
      ![false, true]⟩, .mv 0),
     (⟨![(0, 0), (1, 0)], ![some (1, 0), none], ![.none, .none],
      ![false, true]⟩, .lk 1 (some (3, true)) (some 3)),
     (⟨![(0, 0), (1, 0)], ![some (1, 0), none], ![.none, .goto (0, 0)],
      ![false, true]⟩, .mv 1)]
    2 (0, 0)
    [(0, some (0, false), some 0), (1, some (3, true), some 3)]

theorem c_stuckT_ok : c_stuckT.Ok := by decide +kernel


/-! ## Every table of answers contains a losing pattern -/

/-- Some frame `σ` turns the pattern `l` into answers of `g`. -/
def Fits (g : ZMod 6 → ZMod 6) (l : List (ZMod 6 × ZMod 6)) : Prop :=
  ∃ σ : LocalOrientation, ∀ x ∈ l, g (σ.toGlobal x.1) = σ.toGlobal x.2

/-- `LocalOrientation.toGlobal` on `Fin 6`, which the kernel evaluates quickly. -/
def glob (r : Fin 6) (f : Bool) (x : Fin 6) : Fin 6 := bif f then Fin.sub r x else Fin.add r x

def fitsB (g : Fin 6 → Fin 6) (l : List (Fin 6 × Fin 6)) : Bool :=
  [0, 1, 2, 3, 4, 5].any fun r => [false, true].any fun f =>
    l.all fun x => Nat.beq (g (glob r f x.1)).val (glob r f x.2).val

theorem fits_of_fitsB {g : Fin 6 → Fin 6} {l : List (Fin 6 × Fin 6)} (h : fitsB g l = true) :
    Fits g l := by
  unfold fitsB at h
  obtain ⟨r, _, h⟩ := List.any_eq_true.1 h
  obtain ⟨f, _, h⟩ := List.any_eq_true.1 h
  have hg : ∀ x : Fin 6, (⟨r, f⟩ : LocalOrientation).toGlobal x = glob r f x := by
    intro x; cases f <;> rfl
  refine ⟨⟨r, f⟩, fun x hx => ?_⟩
  have := Nat.eq_of_beq_eq_true (List.all_eq_true.1 h x hx)
  exact (congrArg g (hg x.1)).trans ((Fin.ext this).trans (hg x.2).symm)

/-- The eight losing patterns of the cover, as pairs (direction of the neighbour, answer). -/
def pats : List (List (Fin 6 × Fin 6)) :=
  [[(0, 2), (1, 5)], [(0, 2), (3, 5)], [(0, 3), (2, 0)], [(1, 4), (4, 1)],
   [(0, 0), (1, 3)], [(0, 0), (1, 5), (3, 1)], [(0, 0), (1, 1), (3, 1), (4, 0)],
   [(3, 0), (5, 2), (1, 4)]]

/-- The table with the answers `a, …, f` in the directions `0, …, 5`. -/
def tab (a b c d e f : Fin 6) (x : Fin 6) : Fin 6 :=
  match x with | 0 => a | 1 => b | 2 => c | 3 => d | 4 => e | 5 => f

/-- The search over the tables whose answer in direction `e` is `e + δ` with `δ ∈ ds`. -/
def coverB (ds : List (Fin 6)) (ok : (Fin 6 → Fin 6) → Bool) : Bool :=
  ds.all fun a => ds.all fun b => ds.all fun c => ds.all fun d => ds.all fun e => ds.all fun f =>
    let g := tab (Fin.add 0 a) (Fin.add 1 b) (Fin.add 2 c) (Fin.add 3 d) (Fin.add 4 e) (Fin.add 5 f)
    ok g || pats.any (fitsB g)

def isId (g : Fin 6 → Fin 6) : Bool :=
  [0, 1, 2, 3, 4, 5].all fun x : Fin 6 => Nat.beq (g x).val x.val

theorem coverB_02 : coverB [2, 4, 0] isId = true := by decide +kernel
theorem coverB_23 : coverB [2, 3, 4] (fun _ => false) = true := by decide +kernel

/-- The turn of the answer in direction `e`. -/
def turn (g : ZMod 6 → ZMod 6) (e : ZMod 6) : Fin 6 := (g e - e : ZMod 6)

theorem cover_of {ds : List (Fin 6)} {ok : (Fin 6 → Fin 6) → Bool} (h : coverB ds ok = true)
    (g : ZMod 6 → ZMod 6) (hg : ∀ e, turn g e ∈ ds) : ok g = true ∨ ∃ l ∈ pats, Fits g l := by
  have key : ∀ e : ZMod 6, Fin.add e (turn g e) = g e := fun e => by
    change e + (g e - e) = g e
    exact add_sub_cancel _ _
  have h1 := List.all_eq_true.1 h _ (hg 0)
  have h2 := List.all_eq_true.1 h1 _ (hg 1)
  have h3 := List.all_eq_true.1 h2 _ (hg 2)
  have h4 := List.all_eq_true.1 h3 _ (hg 3)
  have h5 := List.all_eq_true.1 h4 _ (hg 4)
  have h6 := List.all_eq_true.1 h5 _ (hg 5)
  have ht : tab (Fin.add 0 (turn g 0)) (Fin.add 1 (turn g 1)) (Fin.add 2 (turn g 2))
      (Fin.add 3 (turn g 3)) (Fin.add 4 (turn g 4)) (Fin.add 5 (turn g 5)) = g := by
    funext x
    fin_cases x
    · exact key 0
    · exact key 1
    · exact key 2
    · exact key 3
    · exact key 4
    · exact key 5
  simp only [ht, Bool.or_eq_true] at h6
  rcases h6 with h6 | h6
  · exact Or.inl h6
  · obtain ⟨l, hl, h7⟩ := List.any_eq_true.1 h6
    exact Or.inr ⟨l, hl, fits_of_fitsB h7⟩

/-! ## Every program is defeated -/

section
variable {P : Program}

theorem act_surj (a : Action) : ∃ x, a = act x := by
  cases a with
  | stay => exact ⟨none, rfl⟩
  | expand d => exact ⟨some d, rfl⟩

/-- A frame that sends `a, b` to `x, y`, when the turns agree up to a reflection. -/
theorem frame (a b x y : ZMod 6) (h : y - x = b - a ∨ y - x = a - b) :
    ∃ σ : LocalOrientation, σ.toGlobal a = x ∧ σ.toGlobal b = y := by
  rcases h with h | h
  · refine ⟨⟨x - a, false⟩, ?_, ?_⟩ <;> simp only [LocalOrientation.toGlobal, Bool.false_eq_true,
      ite_false]
    · ring
    · linear_combination -h
  · refine ⟨⟨x + a, true⟩, ?_, ?_⟩ <;> simp only [LocalOrientation.toGlobal, ite_true]
    · ring
    · linear_combination -h

theorem answers_some {τ : Fin n → LocalOrientation} {i : Fin n} {a b x y : ZMod 6} {w : Bool}
    (hp : P (mkView (some (x, w))) = act (some y)) (h1 : (τ i).toGlobal a = x)
    (h2 : (τ i).toGlobal b = y) : Answers P τ (i, some (a, w), some b) := by
  subst h1 h2; exact hp

theorem answers_stay {τ : Fin n → LocalOrientation} {i : Fin n} {a x : ZMod 6} {w : Bool}
    (hp : P (mkView (some (x, w))) = act none) (h1 : (τ i).toGlobal a = x) :
    Answers P τ (i, some (a, w), none) := by
  subst h1; exact hp

/-- A certificate whose responses are those of the pattern `l`, read by particle `i` in the frame
`φ i`, defeats every program that fits `l` and stays when it sees nothing. -/
theorem lose_pat (C : Loop n) (hC : C.Ok) (φ : Fin n → LocalOrientation)
    (l : List (ZMod 6 × ZMod 6))
    (hc : (C.ent.all fun x => decide (x.2.1 = none ∧ x.2.2 = none) || l.any fun y =>
      decide (x.2.1 = some ((φ x.1).toGlobal y.1, false) ∧
        x.2.2 = some ((φ x.1).toGlobal y.2))) = true)
    {g : ZMod 6 → ZMod 6} (hg : ∀ e, P (mkView (some (e, false))) = act (some (g e)))
    (h0 : P (mkView none) = act none) (hf : Fits g l) :
    ∃ w, laterModel.admits P w ∧ ¬ laterModel.Solves P w := by
  obtain ⟨σ, hσ⟩ := hf
  refine C.defeats hC P (fun i => comp σ (inv (φ i))) ?_
  rintro ⟨i, o, r⟩ hx
  have hx' := List.all_eq_true.1 hc _ hx
  simp only [Bool.or_eq_true, List.any_eq_true, decide_eq_true_eq] at hx'
  rcases hx' with ⟨h1, h2⟩ | ⟨y, hy, h1, h2⟩
  · subst h1 h2; exact h0
  · subst h1 h2
    refine answers_some (hg _) rfl ?_
    simp only [comp_apply, inv_left]
    exact (hσ y hy).symm

/-- The global frame. -/
abbrev fr0 : LocalOrientation := ⟨0, false⟩

/-- **No program scatters every contracted start under the "later" reading.** Some of the starts
used are not connected. -/
theorem every_program_fails (P : Program) :
    ∃ w, laterModel.admits P w ∧ ¬ laterModel.Solves P w := by
  choose g₀ hg₀ using fun e : ZMod 6 => act_surj (P (mkView (some (e, false))))
  -- a program that stays next to one neighbour
  by_cases hstay : ∃ e, g₀ e = none
  · obtain ⟨e, he⟩ := hstay
    have hp := hg₀ e
    rw [he] at hp
    refine c_stay.defeats c_stay_ok P ![⟨e, false⟩, ⟨e - 3, false⟩] ?_
    intro x hx
    simp only [c_stay, mkLoop, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact answers_stay hp (by simp [LocalOrientation.toGlobal])
    · exact answers_stay hp (by simp [LocalOrientation.toGlobal])
  have hsome : ∀ e, ∃ m, g₀ e = some m := fun e => by
    cases h : g₀ e with
    | none => exact absurd ⟨e, h⟩ hstay
    | some m => exact ⟨m, rfl⟩
  choose g hgg using hsome
  have hg : ∀ e, P (mkView (some (e, false))) = act (some (g e)) := fun e => by rw [hg₀ e, hgg e]
  -- a program that steps sideways
  by_cases hside : ∃ e, g e - e = 1 ∨ g e - e = -1
  · obtain ⟨e, he⟩ := hside
    obtain ⟨σ, s1, s2⟩ := frame 0 1 e (g e) (by simpa using he)
    obtain ⟨ρ, r1, r2⟩ := frame 2 1 e (g e) (by
      rcases he with he | he
      · right; rw [he]; decide
      · left; rw [he]; decide)
    refine c_side.defeats c_side_ok P ![σ, ρ] ?_
    intro x hx
    simp only [c_side, mkLoop, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact answers_some (hg e) r1 r2
    · exact answers_some (hg e) s1 s2
  -- one direction toward the neighbour, one straight away from it
  by_cases hchase : (∃ e, g e - e = 0) ∧ ∃ f, g f - f = 3
  · obtain ⟨⟨e, he⟩, f, hf⟩ := hchase
    obtain ⟨ρ, r1, r2⟩ := frame 3 0 f (g f) (by left; rw [hf]; decide)
    refine c_chase.defeats c_chase_ok P ![⟨e, false⟩, ρ] ?_
    intro x hx
    simp only [c_chase, mkLoop, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · refine answers_some (hg e) ?_ ?_
      · simp [LocalOrientation.toGlobal]
      · simp [LocalOrientation.toGlobal, sub_eq_zero.1 he]
    · exact answers_some (hg f) r1 r2
  -- always toward the neighbour: the view of an expanded neighbour decides
  by_cases hid : ∀ e, g e = e
  · have hs : ∀ σ : LocalOrientation, ∀ a, P (mkView (some (σ.toGlobal a, false))) =
        act (some (σ.toGlobal a)) := fun σ a => by rw [hg, hid]
    obtain ⟨r, hr⟩ := act_surj (P (mkView (some (0, true))))
    cases r with
    | none =>
      refine c_stuckS.defeats c_stuckS_ok P ![fr0, ⟨-3, false⟩] ?_
      intro x hx
      simp only [c_stuckS, mkLoop, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact hs _ _
      · exact answers_stay hr (by decide)
    | some r =>
      have hcases : ∀ r : ZMod 6, r = 0 ∨ (r = 1 ∨ r = -1) ∨ (r = 2 ∨ r = -2) ∨ r = 3 := by decide
      rcases hcases r with h | h | h | h
      · subst h
        refine c_stuckT.defeats c_stuckT_ok P ![fr0, ⟨-3, false⟩] ?_
        intro x hx
        simp only [c_stuckT, mkLoop, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · exact hs _ _
        · exact answers_some hr (by decide) (by decide)
      · obtain ⟨σ, s1, s2⟩ := frame 4 3 0 r (by rcases h with rfl | rfl <;> decide)
        obtain ⟨ρ, r1, r2⟩ := frame 3 4 0 r (by rcases h with rfl | rfl <;> decide)
        refine c_ptr1.defeats c_ptr1_ok P ![σ, ρ] ?_
        intro x hx
        simp only [c_ptr1, mkLoop, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;>
          first
          | exact answers_some hr s1 s2
          | exact answers_some hr r1 r2
          | exact hs _ _
      · obtain ⟨σ, s1, s2⟩ := frame 5 3 0 r (by rcases h with rfl | rfl <;> decide)
        obtain ⟨ρ, r1, r2⟩ := frame 3 5 0 r (by rcases h with rfl | rfl <;> decide)
        refine c_ptr2.defeats c_ptr2_ok P ![σ, ρ] ?_
        intro x hx
        simp only [c_ptr2, mkLoop, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;>
          first
          | exact answers_some hr s1 s2
          | exact answers_some hr r1 r2
          | exact hs _ _
      · obtain ⟨σ, s1, s2⟩ := frame 0 3 0 r (by subst h; decide)
        obtain ⟨ρ, r1, r2⟩ := frame 3 0 0 r (by subst h; decide)
        refine c_ptr3.defeats c_ptr3_ok P ![σ, ρ] ?_
        intro x hx
        simp only [c_ptr3, mkLoop, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;>
          first
          | exact answers_some hr s1 s2
          | exact answers_some hr r1 r2
          | exact hs _ _
  have hturn : ∀ m : ZMod 6, m = 0 ∨ m = 1 ∨ m = -1 ∨ m = 2 ∨ m = -2 ∨ m = 3 := by decide
  obtain ⟨c, hc⟩ := act_surj (P (mkView none))
  cases c with
  | some c =>
    -- an isolated particle moves: it follows a neighbour that left
    obtain ⟨e, he⟩ := not_forall.1 hid
    have hdr : (g e - e = 2 ∨ g e - e = -2) ∨ g e - e = 3 := by
      rcases hturn (g e - e) with h | h | h | h | h | h
      · exact absurd (sub_eq_zero.1 h) he
      · exact absurd ⟨e, Or.inl h⟩ hside
      · exact absurd ⟨e, Or.inr h⟩ hside
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
    rcases hdr with h | h
    · obtain ⟨σ, s1, s2⟩ := frame 0 2 e (g e) (by simpa using h)
      refine c_drift2.defeats c_drift2_ok P ![σ, ⟨c - 2, false⟩] ?_
      intro x hx
      simp only [c_drift2, mkLoop, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact answers_some (hg e) s1 s2
      · change P (mkView none) = act (some (c - 2 + 2))
        rw [hc, sub_add_cancel]
    · obtain ⟨σ, s1, s2⟩ := frame 0 3 e (g e) (by left; simpa using h)
      refine c_drift3.defeats c_drift3_ok P ![σ, ⟨c - 3, false⟩] ?_
      intro x hx
      simp only [c_drift3, mkLoop, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact answers_some (hg e) s1 s2
      · change P (mkView none) = act (some (c - 3 + 3))
        rw [hc, sub_add_cancel]
  | none =>
    -- an isolated particle stays: the finite cover
    have hfit : ∃ l ∈ pats, Fits g l := by
      by_cases h0 : ∃ e, g e - e = 0
      · rcases cover_of coverB_02 g (fun e => by
          have : g e - e = 2 ∨ g e - e = 4 ∨ g e - e = 0 := by
            rcases hturn (g e - e) with h | h | h | h | h | h
            · exact Or.inr (Or.inr h)
            · exact absurd ⟨e, Or.inl h⟩ hside
            · exact absurd ⟨e, Or.inr h⟩ hside
            · exact Or.inl h
            · exact Or.inr (Or.inl h)
            · exact absurd ⟨h0, e, h⟩ hchase
          simp only [List.mem_cons, List.not_mem_nil, or_false]
          exact this) with h | h
        · refine absurd (fun e => ?_) hid
          have h1 := List.all_eq_true.1 h e (by
            have : ∀ x : Fin 6, x ∈ [(0 : Fin 6), 1, 2, 3, 4, 5] := by decide
            exact this e)
          exact Fin.ext (Nat.eq_of_beq_eq_true h1)
        · exact h
      · rcases cover_of coverB_23 g (fun e => by
          have : g e - e = 2 ∨ g e - e = 3 ∨ g e - e = 4 := by
            rcases hturn (g e - e) with h | h | h | h | h | h
            · exact absurd ⟨e, h⟩ h0
            · exact absurd ⟨e, Or.inl h⟩ hside
            · exact absurd ⟨e, Or.inr h⟩ hside
            · exact Or.inl h
            · exact Or.inr (Or.inr h)
            · exact Or.inr (Or.inl h)
          simp only [List.mem_cons, List.not_mem_nil, or_false]
          exact this) with h | h
        · exact absurd h (by simp)
        · exact h
    obtain ⟨l, hl, hf⟩ := hfit
    simp only [pats, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact lose_pat c_bB c_bB_ok (fun _ => fr0) _ (by decide) hg hc hf
    · exact lose_pat c_bC c_bC_ok (fun _ => fr0) _ (by decide) hg hc hf
    · exact lose_pat c_bD c_bD_ok (fun _ => fr0) _ (by decide) hg hc hf
    · exact lose_pat c_bA c_bA_ok (fun _ => fr0) _ (by decide) hg hc hf
    · exact lose_pat c_patA c_patA_ok ![fr0, ⟨4, true⟩] _ (by decide) hg hc hf
    · exact lose_pat c_patE c_patE_ok ![fr0, ⟨1, false⟩, ⟨0, true⟩] _ (by decide) hg hc hf
    · exact lose_pat c_patP5 c_patP5_ok (fun _ => fr0) _ (by decide) hg hc hf
    · exact lose_pat c_tri c_tri_ok (fun _ => fr0) _ (by decide) hg hc hf

end

/-- **The "later" variant of Theorem 6 / Corollary 2 is false**: no program meets the claim over
`laterModel`. This is not the survey row, whose model has the "as soon as" scheduler. -/
theorem not_claimT_later :
    ¬ ClaimT laterModel Bound.finite Bound.finite Bound.finite Bound.finite := by
  rintro ⟨P, C, _, _, _, _, h⟩
  obtain ⟨w, hw, hn⟩ := every_program_fails P
  exact hn (h w ⟨hw, trivial⟩)

end MobilityMatters.Survey.ScatteringAmoebots.EventDrivenLater
