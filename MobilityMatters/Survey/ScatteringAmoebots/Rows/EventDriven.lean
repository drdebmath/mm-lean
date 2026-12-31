module

public import MobilityMatters.Formalization.Bound.ScatteringAmoebots.EventDriven
public import MobilityMatters.Survey.ScatteringAmoebots.EventDrivenLater

@[expose] public section

/-!
# Scattering under event-driven activation: what is known over the model of the row

The row `obligation_Navarra2025Scattering_event_driven_0` asks for one program that scatters every
contracted start over `model_event_driven`: SILBOT moves, one-hop views, no common orientation and the
scheduler `Silbot.EDAtOnce` ("activated as soon as it is (or becomes) neighboring", §4.1, PDF p. 6;
coordinator rulings of 29 and 30 Dec 2026). **The row is refuted, in `EventDrivenAlternating` (by name only; not imported here): `ea_row_false` shows `obligation_Navarra2025Scattering_event_driven_0` is false over `model_event_driven`, and `ea_no_solver` shows every program fails on a contracted start of at most 18 particles.** This file
refutes the algorithm of the source over that model and narrows the programs that can work.

| Source | Lean name | Start | Status |
|---|---|---|---|
| Theorem 6 / Corollary 2 (PDF p. 7), as an existence statement: the row | `Claims.scattering_amoebots.obligation_Navarra2025Scattering_event_driven_0_at_model` | | REFUTED (in `EventDrivenAlternating`, by name only; not proved in this file) |
| Theorem 6 for Algorithm A (§4.1, PDF pp. 6-7), both tie-breakings | `algorithmA_fails`, `line_fails` | five contracted particles in a line, connected | REFUTED for Algorithm A (counterexample PROVED) |
| no statement of the source: a program that scatters all admitted starts of at most 3 particles expands in direction `e + 2`, `e + 3` or `e + 4` when it sees one contracted neighbour, in direction `e` | `turns_away` | at most 3 contracted particles, not always connected | PROVED |
| a finite certificate gives a run of `EDAtOnce` | `Cert.defeats` | | PROVED |
| no statement of the source: a program that scatters all admitted starts of at most 3 particles cannot expand `e + 2` on `oneView e` and `e + 5` on `oneView (e + 1)` | `no_mixed_oneView` | 3 contracted particles | PROVED |
| no statement of the source: a program that scatters all admitted starts of at most 6 particles cannot expand away in direction `m` on `threeView d` when `m + 3` is in the image of `oneView` | `no_away_threeView_when_opp` | 6 contracted particles | PROVED |
| no statement of the source: no program that is rotation-equivariant on the three 1-neighbour views (`oneView`, `twoView`, `threeView`; no reflection symmetry, 2+-neighbour views unconstrained) scatters all admitted starts under `EDAtOnce` | `no_rot_equivariant_solver` | at most 10 contracted particles | PROVED |
| no statement of the source: a program that scatters all admitted starts of at most 4 particles neither stays nor expands in direction `d` on `threeView d` | `no_threeView_stay_or_toward` | at most 4 contracted particles, not always connected | PROVED |
| no statement of the source: such a program does not answer `d + 5` on `threeView d` and `d + 2` on `twoView (d + 1)`, nor the mirror image | `no_side_return` | at most 4 contracted particles, not always connected | PROVED |
| no statement of the source: a program that scatters all admitted starts of at most 6 particles has no two opposite away answers on `threeView` | `no_opposite_threeView` | at most 6 contracted particles, not always connected | PROVED |
| no statement of the source: a program that scatters all admitted starts of at most 3 particles does not answer `e + 2` on `oneView e` and `e` on `oneView (e + 2)` | `no_mixed_oneView_two` | 3 contracted particles, not connected | PROVED |
| no statement of the source: 17 longer sets of answers on `twoView` and `threeView` that no program scattering all admitted starts of at most 8 particles gives, in any frame | `no_pinned_walk` | at most 8 contracted particles, not always connected | PROVED |

**Why Algorithm A fails.** Five particles stand on the nodes `0, …, 4` of a line and all look. The
three inner ones see two opposite neighbours and stay; the outer ones expand outward. The adversary
delays Moves, so that particles act on obsolete looks (§2, PDF p. 2) and expand toward nodes that are
occupied by then (also §2). The run `line5` repeats a part in which particles are adjacent again and
again. No tie occurs. The induction of Lemma 3 and Theorem 6 (PDF p. 7) does not cover
particles that hold an obsolete decision.

**Scheduler.** `Cert.Ok` checks the clauses of `EDAtOnce`: a contracted particle looks only next to
a neighbour, a batch of moves starts only when no inactive contracted particle has a neighbour,
and in the repeated part each particle looks and moves or rests. So no isolated particle looks. The
loops of `EventDrivenLater.lean` are not used; seven of them need such a look.

**Limits.** `no_rot_equivariant_solver` rules out every program that is rotation-equivariant on the
three 1-neighbour views (`oneView`, `twoView`, `threeView`), using only 1-neighbour views and starts
of at most 10 particles (not always connected). For general programs, `turns_away`,
`no_mixed_oneView`, `no_mixed_oneView_two`, `no_away_threeView_when_opp`,
`no_threeView_stay_or_toward`, `no_side_return`, `no_opposite_threeView` and `no_pinned_walk` narrow
the 1-neighbour rules. They do not by themselves exclude every table of answers; the refutation in
`EventDrivenAlternating` (by name only) closes the row for general programs. The starts used here
are not connected, and connected starts only stay open for general programs. None of these results
for general programs speaks about views with two or more neighbours; only `line_fails` has a
hypothesis on such views (`h2`). `_at_model_inhabited` and `_at_model_programs_met` are not stated
in this file, since the refutation is in `EventDrivenAlternating`.
-/

namespace MobilityMatters.Survey.ScatteringAmoebots.RowsEventDriven

open MobilityMatters
open MobilityMatters.Matter (Node dirVec lattice Amp LocalOrientation ConnectedShape)
open MobilityMatters.Assemble.Matter (MatterInstance lineInstance)
open MobilityMatters.Assemble.Matter.Silbot
open MobilityMatters.Survey.ScatteringAmoebots.Models
open MobilityMatters.Survey.ScatteringAmoebots.EventDrivenLater
  (Hold CSt act act_surj inv comp inv_left inv_right comp_apply HRel Rel frame)
open MobilityMatters.Survey.ScatteringAmoebots.AlgADeadlock
  (algorithmA algorithmA_one algorithmA_opposite)

/-! ## Views -/

/-- What a contracted particle sees in each direction: `0` nothing, `1` a contracted neighbour,
`2` a neighbour expanded away from it, `3` a neighbour expanded toward it. -/
abbrev Look := ZMod 6 → Fin 4

/-- The cell of a symbol. -/
def symCell (s : Fin 4) : Cell := if s = 0 then .empty else if s = 1 then .contracted else .expanded

/-- The one-hop view with the content `o`. -/
def mkLook (o : Look) : View :=
  ⟨fun d => symCell (o d), fun _ _ => .hidden, fun d => decide (o d = 3), fun _ _ => false⟩

/-- A content read in another frame. -/
def Look.map (τ : LocalOrientation) (o : Look) : Look := fun d => o ((inv τ).toGlobal d)

theorem map_id (o : Look) : Look.map ⟨0, false⟩ o = o := by
  funext d
  simp [Look.map, inv, LocalOrientation.toGlobal]

theorem symCell_ne {s : Fin 4} (h : s ≠ 0) : symCell s ≠ .empty := by
  unfold symCell
  rw [ite_eq_right h]
  split <;> decide

/-- The content with the base-4 code `c`: digit `d` is the symbol in direction `d`. -/
def code (c : ℕ) : Look := fun d => Fin.ofNat 4 (c / 4 ^ (ZMod.val d))

/-! ## Certificates -/

/-- An event of a certificate: the look of an expanded particle, the look of a contracted
particle with the code of what it sees and the direction it chooses (`none`: stay), or a move. -/
inductive CEv (n : ℕ) where
  | junk (i : Fin n) | lk (i : Fin n) (c : ℕ) (r : Option (ZMod 6)) | mv (i : Fin n)
  deriving DecidableEq

variable {n : ℕ}

/-- The event as an event of the "later" file, without the content of a look. -/
def CEv.base : CEv n → EventDrivenLater.CEv n
  | .junk i => .junk i
  | .lk i _ r => .lk i none r
  | .mv i => .mv i

/-- The event is a move. -/
def CEv.isMv : CEv n → Bool
  | .mv _ => true
  | _ => false

/-- The local correctness of one step `s → t`. A contracted particle looks only while it has a
neighbour. -/
def StepOk (s : CSt n) (e : CEv n) (t : CSt n) : Prop :=
  match e with
  | .junk i => s.StepCore (.junk i) t
  | .mv i => s.StepCore (.mv i) t
  | .lk i c r => s.pd i = .none ∧ s.tl i = none ∧ s.Trig i ∧
      (∀ d, s.cell (s.pos i + dirVec d) = symCell (code c d) ∧
        decide (s.Edge (s.pos i) (s.pos i + dirVec d)) = decide (code c d = 3)) ∧
      ∀ j, t.pos j = s.pos j ∧ t.tl j = s.tl j ∧ t.pd j = if j = i then
        (match r with | none => .stay | some d => .goto (s.pos i + dirVec d)) else s.pd j

instance (s : CSt n) (e : CEv n) (t : CSt n) : Decidable (StepOk s e t) := by
  cases e <;> unfold StepOk <;> infer_instance

/-- A **certificate**: the states and events of `N` steps; after the last one the state is the state
of step `K`, translated by `v`, and the run continues from there. `ent` lists the responses it
uses, in global directions. -/
structure Cert (n : ℕ) where
  st : ℕ → CSt n
  ev : ℕ → CEv n
  N : ℕ
  K : ℕ
  v : Node
  ent : List (Fin n × ℕ × Option (ZMod 6))

/-- The certificate as a loop of the "later" file; only its time structure and events are used. -/
def Cert.base (C : Cert n) : EventDrivenLater.Loop n :=
  ⟨C.st, fun k => (C.ev k).base, C.N, C.K, C.v, []⟩

/-- The response used by the event is in the list. -/
def CEv.Listed (l : List (Fin n × ℕ × Option (ZMod 6))) : CEv n → Prop
  | .lk i c r => (i, c, r) ∈ l
  | _ => True

instance (l : List (Fin n × ℕ × Option (ZMod 6))) (e : CEv n) : Decidable (e.Listed l) := by
  cases e <;> unfold CEv.Listed <;> infer_instance

/-- The batch rule at step `k`: a move continues a batch, or no inactive contracted particle has a
neighbour. Step `K` is also reached from the last step. -/
def Cert.Batch (C : Cert n) (k : ℕ) : Prop :=
  (C.ev k).isMv = true →
    (0 < k ∧ (C.ev (k-1)).isMv = true ∧ (k = C.K → (C.ev (C.N-1)).isMv = true)) ∨
    ∀ i, (C.st k).pd i = .none → ¬ (C.st k).Trig i

instance (C : Cert n) (k : ℕ) : Decidable (C.Batch k) := by unfold Cert.Batch; infer_instance

/-- In the repeated part the particle looks and moves. -/
def Cert.Active (C : Cert n) (i : Fin n) : Prop :=
  (∃ k : Fin C.N, C.K ≤ k ∧ (C.ev k).base.toEvent = .look i) ∧
    ∃ k : Fin C.N, C.K ≤ k ∧ (C.ev k).base.toEvent = .move i

/-- In the repeated part the particle is contracted and inactive, at some step without a
neighbour. -/
def Cert.Rests (C : Cert n) (i : Fin n) : Prop :=
  (∀ k : Fin C.N, C.K ≤ k → (C.st k).pd i = .none ∧ (C.st k).tl i = none) ∧
    ∃ k : Fin C.N, C.K ≤ k ∧ ¬ (C.st k).Trig i

instance (C : Cert n) (i : Fin n) : Decidable (C.Active i) := by
  unfold Cert.Active; infer_instance

instance (C : Cert n) (i : Fin n) : Decidable (C.Rests i) := by
  unfold Cert.Rests; infer_instance

/-- The finite check of a certificate for the scheduler `EDAtOnce`. -/
def Cert.Ok (C : Cert n) : Prop :=
  (0 < n ∧ C.K < C.N) ∧
  (∀ i, (C.st 0).tl i = none ∧ (C.st 0).pd i = .none) ∧
  (∀ i j, i ≠ j → (C.st 0).pos i ≠ (C.st 0).pos j) ∧
  (∀ k : Fin C.N, StepOk (C.st k) (C.ev k) (C.base.nxt k) ∧ (C.ev k).Listed C.ent ∧ C.Batch k) ∧
  (∀ i, C.Active i ∨ C.Rests i) ∧
  ∃ k : Fin C.N, C.K ≤ k ∧ ∃ i j d, (C.st k).pos j = (C.st k).pos i + dirVec d

instance (C : Cert n) : Decidable C.Ok := by unfold Cert.Ok; infer_instance

/-- The certificate of a list of steps. -/
def mkCert (a : CSt n × CEv n) (l : List (CSt n × CEv n)) (K : ℕ) (v : Node)
    (ent : List (Fin n × ℕ × Option (ZMod 6))) : Cert n :=
  ⟨fun k => ((a :: l).getD k a).1, fun k => ((a :: l).getD k a).2, l.length + 1, K, v, ent⟩

/-! ## Soundness of one step -/

section
variable {u : Node} {s : CSt n} {c : State (Fin n)}

theorem trig_iff (h : Rel u s c) (i : Fin n) : Triggered c.shape i ↔ s.Trig i := by
  refine ⟨?_, h.trig⟩
  rintro ⟨h1, j, hj, d, hd⟩
  refine ⟨(h.contracted i).1 h1, j, hj, d, ?_⟩
  rw [(h i).1, (h j).1] at hd
  simpa [add_assoc] using hd

theorem pending_none_iff (h : Rel u s c) (i : Fin n) : c.pending i = none ↔ s.pd i = .none := by
  have := (h i).2
  cases hp : s.pd i <;> rw [hp] at this <;> simp_all [HRel]
  obtain ⟨a, ha⟩ := this
  simp [ha]

theorem look_eq (h : Rel u s c) (i : Fin n) (τ : LocalOrientation) (o : Look)
    (ho : ∀ d, s.cell (s.pos i + dirVec d) = symCell (o d) ∧
        decide (s.Edge (s.pos i) (s.pos i + dirVec d)) = decide (o d = 3)) :
    look ⟨false, false⟩ c.shape i (inv τ) = mkLook (Look.map τ o) := by
  have hn : ∀ d, (c.shape i).neighbour (inv τ) d =
      u + (s.pos i + dirVec ((inv τ).toGlobal d)) := by
    intro d
    rw [(h i).1, ← add_assoc]; rfl
  have hh : (c.shape i).head = u + s.pos i := by rw [(h i).1]
  unfold look mkLook
  simp only [hn, hh, h.cell, h.edge, Bool.false_eq_true, ite_false, Bool.false_and]
  congr 1
  · funext d
    exact (ho _).1
  · funext d
    have := (ho ((inv τ).toGlobal d)).2
    simp only [decide_eq_decide] at this ⊢
    exact this

end

/-- The program answers as the certificate says, when particle `i` reads the global directions in
the frame `τ i`. -/
def Answers (P : Program) (τ : Fin n → LocalOrientation)
    (x : Fin n × ℕ × Option (ZMod 6)) : Prop :=
  P (mkLook (Look.map (τ x.1) (code x.2.1))) = act (x.2.2.map (τ x.1).toGlobal)

theorem step_sound {P : Program} {τ : Fin n → LocalOrientation} {u : Node} {s t : CSt n}
    {e : CEv n} {c : State (Fin n)} (h : Rel u s c) (hs : StepOk s e t)
    (ha : ∀ i o r, e = .lk i o r → Answers P τ (i, o, r)) :
    Rel u t (c.step P ⟨false, false⟩ (fun i => inv (τ i)) e.base.toEvent) := by
  cases e with
  | junk i => exact EventDrivenLater.step_sound (e := .junk i) h hs (fun _ _ _ he => nomatch he)
  | mv i => exact EventDrivenLater.step_sound (e := .mv i) h hs (fun _ _ _ he => nomatch he)
  | lk i o r =>
    obtain ⟨h1, h2, _, h4, h3⟩ := hs
    have hp : c.pending i = none := (pending_none_iff h i).2 h1
    have hv := look_eq h i (τ i) (code o) h4
    have hA := ha i o r rfl
    unfold Answers at hA
    intro j
    obtain ⟨a1, a2, a3⟩ := h3 j
    simp only [CEv.base, EventDrivenLater.CEv.toEvent, State.step, hp, ite_true]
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

/-! ## The periodic run of a certificate -/

namespace Cert

variable {C : Cert n} {P : Program} {τ : Fin n → LocalOrientation}

theorem rel (hC : C.Ok) (ha : ∀ x ∈ C.ent, Answers P τ x) (t : ℕ) :
    Rel (C.base.sh t) (C.st (C.base.idx t))
      ((C.base.run τ).state P ⟨false, false⟩ C.base.init t) := by
  obtain ⟨⟨_, hK⟩, h0, _, hst, _⟩ := hC
  induction t with
  | zero =>
    intro i
    obtain ⟨a, b⟩ := h0 i
    refine ⟨?_, ?_⟩
    · simp [Run.state, EventDrivenLater.Loop.init, EventDrivenLater.Loop.sh,
        EventDrivenLater.Loop.idx, a, Cert.base]
    · simp only [EventDrivenLater.Loop.idx, b]; rfl
  | succ t ih =>
    obtain ⟨hs, hl, _⟩ := hst ⟨C.base.idx t, EventDrivenLater.Loop.idx_lt (C := C.base) hK t⟩
    have key := step_sound (P := P) (τ := τ) ih hs (by
      intro i o r he
      simp only at hl
      rw [he] at hl
      exact ha _ hl)
    change Rel _ _ (((C.base.run τ).state P ⟨false, false⟩ C.base.init t).step P ⟨false, false⟩ _ _)
    by_cases hN : C.base.idx t + 1 = C.base.N
    · simp only [EventDrivenLater.Loop.idx, EventDrivenLater.Loop.sh, ite_eq_left hN]
      simp only [EventDrivenLater.Loop.nxt, ite_eq_left hN] at key
      exact key.of_shift
    · simp only [EventDrivenLater.Loop.idx, EventDrivenLater.Loop.sh, ite_eq_right hN]
      simp only [EventDrivenLater.Loop.nxt, ite_eq_right hN] at key
      exact key

/-- The instance of a certificate: its first state, all particles contracted. -/
def world (C : Cert n) : MatterInstance :=
  { (lineInstance n) with
    n := n, init := fun i => ⟨(C.st 0).pos i, none⟩, sources := ∅, colour := fun _ => false }

theorem look_of_toEvent {e : CEv n} {i : Fin n} (h : e.base.toEvent = .look i) :
    e = .junk i ∨ ∃ c r, e = .lk i c r := by
  cases e with
  | junk j => cases h; exact Or.inl rfl
  | lk j c r => cases h; exact Or.inr ⟨c, r, rfl⟩
  | mv j => cases h

theorem move_of_toEvent {e : CEv n} {i : Fin n} (h : e.base.toEvent = .move i) : e = .mv i := by
  cases e with
  | junk j => cases h
  | lk j c r => cases h
  | mv j => cases h; rfl

/-- **Soundness**: the start of a valid certificate is admitted, and a program that answers as the
certificate says does not scatter it: some run of the scheduler `EDAtOnce` has two adjacent
particles again and again. -/
theorem defeats (C : Cert n) (hC : C.Ok) (P : Program) (τ : Fin n → LocalOrientation)
    (ha : ∀ x ∈ C.ent, Answers P τ x) :
    model_event_driven.admits P C.world ∧ ¬ model_event_driven.Solves P C.world := by
  have hrel := rel hC ha
  obtain ⟨⟨hn, hK⟩, h0, hinj, hst, hlive, k, hk1, i₀, j₀, d₀, hbad⟩ := hC
  have hlt := EventDrivenLater.Loop.idx_lt (C := C.base) hK
  have hrec := fun {k : ℕ} (h1 : C.K ≤ k) (h2 : k < C.N) (T : ℕ) =>
    EventDrivenLater.Loop.recurs (C := C.base) hK h1 h2 T
  have hev : ∀ t, (C.base.run τ).ev t = (C.ev (C.base.idx t)).base.toEvent := fun _ => rfl
  have hact : ∀ i, C.Active i → ∀ t, (∃ x ≥ t, (C.base.run τ).ev x = .look i) ∧
      ∃ x ≥ t, (C.base.run τ).ev x = .move i := by
    rintro i ⟨⟨q, hq, he⟩, ⟨q', hq', he'⟩⟩ t
    obtain ⟨x, hx, hxq⟩ := hrec hq q.2 t
    obtain ⟨y, hy, hyq⟩ := hrec hq' q'.2 t
    exact ⟨⟨x, hx, by rw [hev, hxq]; exact he⟩, ⟨y, hy, by rw [hev, hyq]; exact he'⟩⟩
  -- a resting particle is contracted and inactive at some later time
  have hrest : ∀ i, C.Rests i → ∀ t, ∃ x ≥ t,
      ((C.base.run τ).state P ⟨false, false⟩ C.base.init x).pending i = none ∧
      (((C.base.run τ).state P ⟨false, false⟩ C.base.init x).shape i).contracted ∧
      ¬ Triggered ((C.base.run τ).state P ⟨false, false⟩ C.base.init x).shape i := by
    rintro i ⟨hall, q, hq, hnt⟩ t
    obtain ⟨x, hx, hxq⟩ := hrec hq q.2 t
    have hr := hrel x
    rw [hxq] at hr
    exact ⟨x, hx, (pending_none_iff hr i).2 (hall q hq).1, (hr.contracted i).2 (hall q hq).2,
      fun h => hnt ((trig_iff hr i).1 h)⟩
  have hadm : Admissible eventDrivenReading P C.world (C.base.run τ) := by
    refine ⟨trivial, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro t i
      have hp := pending_none_iff (hrel t) i
      obtain ⟨hs, _⟩ := hst ⟨C.base.idx t, hlt t⟩
      simp only at hs
      constructor
      · intro he
        rcases look_of_toEvent ((hev t).symm.trans he) with hq | ⟨c, r, hq⟩
        · rw [hq] at hs; exact hp.2 hs.1
        · rw [hq] at hs; exact hp.2 hs.1
      · intro he hnone
        rw [move_of_toEvent ((hev t).symm.trans he)] at hs
        exact hs.1 (hp.1 hnone)
    · intro t i he hc
      obtain ⟨hs, _⟩ := hst ⟨C.base.idx t, hlt t⟩
      simp only at hs
      rcases look_of_toEvent ((hev t).symm.trans he) with hq | ⟨c, r, hq⟩
      · rw [hq] at hs; exact absurd (((hrel t).contracted i).1 hc) hs.2.1
      · rw [hq] at hs; exact (hrel t).trig hs.2.2.1
    · intro t j he hb i hi htr
      obtain ⟨_, _, hbat⟩ := hst ⟨C.base.idx t, hlt t⟩
      have hmv := move_of_toEvent ((hev t).symm.trans he)
      rcases hbat (by simp only [hmv]; rfl) with ⟨h1, h2, h3⟩ | h
      · simp only at h1 h2 h3
        cases t with
        | zero => exact absurd h1 (by simp [EventDrivenLater.Loop.idx])
        | succ t =>
          rcases hb with hb | hb
          · exact absurd hb (by omega)
          have hm : (C.ev (C.base.idx t)).isMv = true := by
            by_cases hN : C.base.idx t + 1 = C.base.N
            · have hx : C.base.idx (t+1) = C.K := by
                simp only [EventDrivenLater.Loop.idx, ite_eq_left hN]; rfl
              have hy : C.base.idx t = C.N - 1 := by
                have : C.base.N = C.N := rfl
                omega
              rw [hy]; exact h3 hx
            · have hx : C.base.idx (t+1) = C.base.idx t + 1 := by
                simp only [EventDrivenLater.Loop.idx, ite_eq_right hN]
              rwa [hx, Nat.add_sub_cancel] at h2
          rw [Nat.add_sub_cancel] at hb
          cases hq : C.ev (C.base.idx t) with
          | junk a => rw [hq] at hm; cases hm
          | lk a c r => rw [hq] at hm; cases hm
          | mv a => exact hb a (by rw [hev, hq]; rfl)
      · exact h i ((pending_none_iff (hrel t) i).1 hi) ((trig_iff (hrel t) i).1 htr)
    · intro t i _ _
      rcases hlive i with h | h
      · obtain ⟨x, hx, hl⟩ := (hact i h t).1
        exact ⟨x, hx, Or.inl hl⟩
      · obtain ⟨x, hx, _, _, hl⟩ := hrest i h t
        exact ⟨x, hx, Or.inr hl⟩
    · intro t i hi hx
      rcases hlive i with h | h
      · exact (hact i h t).1
      · obtain ⟨x, hxt, _, hc, _⟩ := hrest i h t
        by_contra hno
        have := (Run.inactive_between (P := P) (sig := ⟨false, false⟩) (init := C.base.init)
          hxt hi fun v h1 _ h3 => hno ⟨v, h1, h3⟩).2
        obtain ⟨w, hw⟩ := hx
        exact absurd (hw.symm.trans ((congrArg Amp.tail this).symm.trans hc)) (by simp)
    · intro t i hi
      rcases hlive i with h | h
      · exact (hact i h t).2
      · obtain ⟨x, hxt, hp, _, _⟩ := hrest i h t
        by_contra hno
        exact Run.held_between (P := P) (sig := ⟨false, false⟩) (init := C.base.init)
          hxt hi (fun v h1 _ h3 => hno ⟨v, h1, h3⟩) hp
  refine ⟨⟨hn, trivial, ⟨fun _ => trivial, fun i j hij => ⟨hinj i j hij, ?_⟩⟩, fun _ => rfl⟩, ?_⟩
  · intro x y h
    simp [world, Uses] at h
  · rintro ⟨_, hall⟩
    obtain ⟨T, ⟨hscat, hstab⟩, _⟩ := hall _ hadm
    obtain ⟨x, hx, hxk⟩ := hrec hk1 k.2 T
    have hr := hrel x
    rw [hxk] at hr
    have hs := hstab x hx
    have mem : ∀ i, C.base.sh x + (C.st k).pos i ∈
        support ((C.base.run τ).state P ⟨false, false⟩ C.base.init x).shape :=
      fun i => Or.inl ((hr.occ _).2 ⟨i, rfl⟩)
    have m1 := mem i₀
    have m2 := mem j₀
    change support ((C.base.run τ).state P ⟨false, false⟩ C.base.init x).shape =
      support ((C.base.run τ).state P ⟨false, false⟩ C.base.init T).shape at hs
    rw [hs] at m1 m2
    exact hscat _ m1 _ m2 ⟨d₀, by rw [hbad, add_assoc]⟩

/-- Every particle but the first starts next to one with a smaller index. -/
def Linked (C : Cert n) : Prop :=
  ∀ i : Fin n, i.val ≠ 0 → ∃ j : Fin n, j < i ∧ ∃ d, (C.st 0).pos i = (C.st 0).pos j + dirVec d

instance (C : Cert n) : Decidable C.Linked := by unfold Linked; infer_instance

/-- A linked start is connected (Definition 1, PDF p. 2). -/
theorem connected (C : Cert n) (hn : 0 < n) (h : C.Linked) : ConnectedShape C.world.occupied := by
  have mem : ∀ x, x ∈ C.world.occupied ↔ ∃ i, (C.st 0).pos i = x := by
    intro x
    constructor
    · rintro ⟨i, hi⟩
      exact ⟨i, (Finset.mem_singleton.1 hi).symm⟩
    · rintro ⟨i, rfl⟩
      exact ⟨i, Finset.mem_singleton.2 rfl⟩
  have h0 : ∀ m : ℕ, ∀ i : Fin n, (i : ℕ) = m →
      (MobilityMatters.Matter.induced C.world.occupied).Reachable
        ⟨(C.st 0).pos i, (mem _).2 ⟨i, rfl⟩⟩ ⟨(C.st 0).pos ⟨0, hn⟩, (mem _).2 ⟨_, rfl⟩⟩ := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro i hi
      by_cases hz : i.val = 0
      · obtain rfl : i = ⟨0, hn⟩ := Fin.ext hz
        exact SimpleGraph.Reachable.refl _
      · obtain ⟨j, hj, d, hd⟩ := h i hz
        have hj' : j.val < i.val := hj
        have hadj : lattice.Adj ((C.st 0).pos j) ((C.st 0).pos i) := ⟨d, hd⟩
        refine SimpleGraph.Reachable.trans (SimpleGraph.Adj.reachable ?_)
          (ih j (by omega) j rfl)
        exact hadj.symm
  have : Nonempty C.world.occupied := ⟨⟨_, (mem _).2 ⟨⟨0, hn⟩, rfl⟩⟩⟩
  refine SimpleGraph.Connected.mk ?_
  rintro ⟨x, hx⟩ ⟨y, hy⟩
  obtain ⟨i, rfl⟩ := (mem x).1 hx
  obtain ⟨j, rfl⟩ := (mem y).1 hy
  exact (h0 i i rfl).trans (h0 j j rfl).symm

end Cert

/-! ## Algorithm A of the source fails on five particles in a line -/

/-- Algorithm A on five particles in a line: a run whose last part repeats. -/
def line5 : Cert 5 := mkCert
    (⟨![(0, 0), (1, 0), (2, 0), (3, 0), (4, 0)], ![none, none, none, none, none], ![.none, .none, .none, .none, .none], fun _ => false⟩, .lk 0 1 (some 3))
    [(⟨![(0, 0), (1, 0), (2, 0), (3, 0), (4, 0)], ![none, none, none, none, none], ![.goto (-1, 0), .none, .none, .none, .none], fun _ => false⟩, .lk 1 65 none),
     (⟨![(0, 0), (1, 0), (2, 0), (3, 0), (4, 0)], ![none, none, none, none, none], ![.goto (-1, 0), .stay, .none, .none, .none], fun _ => false⟩, .lk 2 65 none),
     (⟨![(0, 0), (1, 0), (2, 0), (3, 0), (4, 0)], ![none, none, none, none, none], ![.goto (-1, 0), .stay, .stay, .none, .none], fun _ => false⟩, .lk 3 65 none),
     (⟨![(0, 0), (1, 0), (2, 0), (3, 0), (4, 0)], ![none, none, none, none, none], ![.goto (-1, 0), .stay, .stay, .stay, .none], fun _ => false⟩, .lk 4 64 (some 0)),
     (⟨![(0, 0), (1, 0), (2, 0), (3, 0), (4, 0)], ![none, none, none, none, none], ![.goto (-1, 0), .stay, .stay, .stay, .goto (5, 0)], fun _ => false⟩, .mv 0),
     (⟨![(0, 0), (1, 0), (2, 0), (3, 0), (4, 0)], ![some (-1, 0), none, none, none, none], ![.none, .stay, .stay, .stay, .goto (5, 0)], fun _ => false⟩, .junk 0),
     (⟨![(0, 0), (1, 0), (2, 0), (3, 0), (4, 0)], ![some (-1, 0), none, none, none, none], ![.junk, .stay, .stay, .stay, .goto (5, 0)], fun _ => false⟩, .mv 0),
     (⟨![(-1, 0), (1, 0), (2, 0), (3, 0), (4, 0)], ![none, none, none, none, none], ![.none, .stay, .stay, .stay, .goto (5, 0)], fun _ => false⟩, .mv 1),
     (⟨![(-1, 0), (1, 0), (2, 0), (3, 0), (4, 0)], ![none, none, none, none, none], ![.none, .none, .stay, .stay, .goto (5, 0)], fun _ => false⟩, .lk 1 1 (some 3)),
     (⟨![(-1, 0), (1, 0), (2, 0), (3, 0), (4, 0)], ![none, none, none, none, none], ![.none, .goto (0, 0), .stay, .stay, .goto (5, 0)], fun _ => false⟩, .mv 1),
     (⟨![(-1, 0), (1, 0), (2, 0), (3, 0), (4, 0)], ![none, some (0, 0), none, none, none], ![.none, .none, .stay, .stay, .goto (5, 0)], fun _ => false⟩, .junk 1),
     (⟨![(-1, 0), (1, 0), (2, 0), (3, 0), (4, 0)], ![none, some (0, 0), none, none, none], ![.none, .junk, .stay, .stay, .goto (5, 0)], fun _ => false⟩, .mv 1),
     (⟨![(-1, 0), (0, 0), (2, 0), (3, 0), (4, 0)], ![none, none, none, none, none], ![.none, .none, .stay, .stay, .goto (5, 0)], fun _ => false⟩, .mv 2),
     (⟨![(-1, 0), (0, 0), (2, 0), (3, 0), (4, 0)], ![none, none, none, none, none], ![.none, .none, .none, .stay, .goto (5, 0)], fun _ => false⟩, .lk 0 1 (some 3)),
     (⟨![(-1, 0), (0, 0), (2, 0), (3, 0), (4, 0)], ![none, none, none, none, none], ![.goto (-2, 0), .none, .none, .stay, .goto (5, 0)], fun _ => false⟩, .lk 1 64 (some 0)),
     (⟨![(-1, 0), (0, 0), (2, 0), (3, 0), (4, 0)], ![none, none, none, none, none], ![.goto (-2, 0), .goto (1, 0), .none, .stay, .goto (5, 0)], fun _ => false⟩, .lk 2 1 (some 3)),
     (⟨![(-1, 0), (0, 0), (2, 0), (3, 0), (4, 0)], ![none, none, none, none, none], ![.goto (-2, 0), .goto (1, 0), .goto (1, 0), .stay, .goto (5, 0)], fun _ => false⟩, .mv 0),
     (⟨![(-1, 0), (0, 0), (2, 0), (3, 0), (4, 0)], ![some (-2, 0), none, none, none, none], ![.none, .goto (1, 0), .goto (1, 0), .stay, .goto (5, 0)], fun _ => false⟩, .mv 1),
     (⟨![(-1, 0), (0, 0), (2, 0), (3, 0), (4, 0)], ![some (-2, 0), some (1, 0), none, none, none], ![.none, .none, .goto (1, 0), .stay, .goto (5, 0)], fun _ => false⟩, .mv 2),
     (⟨![(-1, 0), (0, 0), (2, 0), (3, 0), (4, 0)], ![some (-2, 0), some (1, 0), some (1, 0), none, none], ![.none, .none, .none, .stay, .goto (5, 0)], fun _ => false⟩, .junk 0),
     (⟨![(-1, 0), (0, 0), (2, 0), (3, 0), (4, 0)], ![some (-2, 0), some (1, 0), some (1, 0), none, none], ![.junk, .none, .none, .stay, .goto (5, 0)], fun _ => false⟩, .junk 1),
     (⟨![(-1, 0), (0, 0), (2, 0), (3, 0), (4, 0)], ![some (-2, 0), some (1, 0), some (1, 0), none, none], ![.junk, .junk, .none, .stay, .goto (5, 0)], fun _ => false⟩, .junk 2),
     (⟨![(-1, 0), (0, 0), (2, 0), (3, 0), (4, 0)], ![some (-2, 0), some (1, 0), some (1, 0), none, none], ![.junk, .junk, .junk, .stay, .goto (5, 0)], fun _ => false⟩, .mv 0),
     (⟨![(-2, 0), (0, 0), (2, 0), (3, 0), (4, 0)], ![none, some (1, 0), some (1, 0), none, none], ![.none, .junk, .junk, .stay, .goto (5, 0)], fun _ => false⟩, .mv 2),
     (⟨![(-2, 0), (0, 0), (1, 0), (3, 0), (4, 0)], ![none, some (1, 0), none, none, none], ![.none, .junk, .none, .stay, .goto (5, 0)], fun _ => false⟩, .mv 3),
     (⟨![(-2, 0), (0, 0), (1, 0), (3, 0), (4, 0)], ![none, some (1, 0), none, none, none], ![.none, .junk, .none, .none, .goto (5, 0)], fun _ => false⟩, .mv 4),
     (⟨![(-2, 0), (0, 0), (1, 0), (3, 0), (4, 0)], ![none, some (1, 0), none, none, some (5, 0)], ![.none, .junk, .none, .none, .none], fun _ => false⟩, .lk 2 192 (some 0)),
     (⟨![(-2, 0), (0, 0), (1, 0), (3, 0), (4, 0)], ![none, some (1, 0), none, none, some (5, 0)], ![.none, .junk, .goto (2, 0), .none, .none], fun _ => false⟩, .lk 3 2 (some 3)),
     (⟨![(-2, 0), (0, 0), (1, 0), (3, 0), (4, 0)], ![none, some (1, 0), none, none, some (5, 0)], ![.none, .junk, .goto (2, 0), .goto (2, 0), .none], fun _ => false⟩, .junk 4),
     (⟨![(-2, 0), (0, 0), (1, 0), (3, 0), (4, 0)], ![none, some (1, 0), none, none, some (5, 0)], ![.none, .junk, .goto (2, 0), .goto (2, 0), .junk], fun _ => false⟩, .mv 3),
     (⟨![(-2, 0), (0, 0), (1, 0), (3, 0), (4, 0)], ![none, some (1, 0), none, some (2, 0), some (5, 0)], ![.none, .junk, .goto (2, 0), .none, .junk], fun _ => false⟩, .mv 4),
     (⟨![(-2, 0), (0, 0), (1, 0), (3, 0), (5, 0)], ![none, some (1, 0), none, some (2, 0), none], ![.none, .junk, .goto (2, 0), .none, .none], fun _ => false⟩, .junk 3),
     (⟨![(-2, 0), (0, 0), (1, 0), (3, 0), (5, 0)], ![none, some (1, 0), none, some (2, 0), none], ![.none, .junk, .goto (2, 0), .junk, .none], fun _ => false⟩, .mv 1),
     (⟨![(-2, 0), (0, 0), (1, 0), (3, 0), (5, 0)], ![none, some (1, 0), none, some (2, 0), none], ![.none, .none, .goto (2, 0), .junk, .none], fun _ => false⟩, .mv 2),
     (⟨![(-2, 0), (0, 0), (1, 0), (3, 0), (5, 0)], ![none, some (1, 0), some (2, 0), some (2, 0), none], ![.none, .none, .none, .junk, .none], fun _ => false⟩, .junk 1),
     (⟨![(-2, 0), (0, 0), (1, 0), (3, 0), (5, 0)], ![none, some (1, 0), some (2, 0), some (2, 0), none], ![.none, .junk, .none, .junk, .none], fun _ => false⟩, .junk 2),
     (⟨![(-2, 0), (0, 0), (1, 0), (3, 0), (5, 0)], ![none, some (1, 0), some (2, 0), some (2, 0), none], ![.none, .junk, .junk, .junk, .none], fun _ => false⟩, .mv 2),
     (⟨![(-2, 0), (0, 0), (2, 0), (3, 0), (5, 0)], ![none, some (1, 0), none, some (2, 0), none], ![.none, .junk, .none, .junk, .none], fun _ => false⟩, .mv 3),
     (⟨![(-2, 0), (0, 0), (2, 0), (3, 0), (5, 0)], ![none, some (1, 0), none, some (2, 0), none], ![.none, .junk, .none, .none, .none], fun _ => false⟩, .lk 2 3 (some 3)),
     (⟨![(-2, 0), (0, 0), (2, 0), (3, 0), (5, 0)], ![none, some (1, 0), none, some (2, 0), none], ![.none, .junk, .goto (1, 0), .none, .none], fun _ => false⟩, .junk 3),
     (⟨![(-2, 0), (0, 0), (2, 0), (3, 0), (5, 0)], ![none, some (1, 0), none, some (2, 0), none], ![.none, .junk, .goto (1, 0), .junk, .none], fun _ => false⟩, .mv 2),
     (⟨![(-2, 0), (0, 0), (2, 0), (3, 0), (5, 0)], ![none, some (1, 0), some (1, 0), some (2, 0), none], ![.none, .junk, .none, .junk, .none], fun _ => false⟩, .junk 2),
     (⟨![(-2, 0), (0, 0), (2, 0), (3, 0), (5, 0)], ![none, some (1, 0), some (1, 0), some (2, 0), none], ![.none, .junk, .junk, .junk, .none], fun _ => false⟩, .mv 2),
     (⟨![(-2, 0), (0, 0), (1, 0), (3, 0), (5, 0)], ![none, some (1, 0), none, some (2, 0), none], ![.none, .junk, .none, .junk, .none], fun _ => false⟩, .lk 2 192 (some 0))]
    33 (0, 0)
    [(0, 1, some 3), (1, 1, some 3), (1, 64, some 0), (1, 65, none), (2, 1, some 3), (2, 3, some 3), (2, 65, none), (2, 192, some 0), (3, 2, some 3), (3, 65, none), (4, 64, some 0)]

theorem line5_ok : line5.Ok := by decide +kernel

theorem line5_linked : line5.Linked := by decide

/-- The start: five contracted particles on consecutive nodes of a line. -/
theorem line5_start : line5.world.n = 5 ∧
    ∀ i : Fin 5, line5.world.init i = ⟨((i.val : ℤ), 0), none⟩ :=
  ⟨rfl, fun i => by fin_cases i <;> rfl⟩

/-- **Five particles in a line are not scattered** by a program that expands away from a single
neighbour (`|I| = 5`) and stays when it has two opposite neighbours (`|I| ≤ 2`), under the
scheduler of the row. The start is contracted and connected. -/
theorem line_fails (P : Program)
    (h1 : ∀ v : View, ∀ d : ZMod 6,
      v.near d ≠ .empty → (∀ e, e ≠ d → v.near e = .empty) → P v = .expand (d + 3))
    (h2 : ∀ v : View, v.near 0 ≠ .empty → v.near 3 ≠ .empty → P v = .stay) :
    model_event_driven.admits P line5.world ∧ ConnectedShape line5.world.occupied ∧
      ¬ model_event_driven.Solves P line5.world := by
  have key := line5.defeats line5_ok P (fun _ => ⟨0, false⟩) ?_
  · exact ⟨key.1, line5.connected (by decide) line5_linked, key.2⟩
  have e0 : ∀ c, code c 0 ≠ 0 → (∀ d : ZMod 6, d ≠ 0 → code c d = 0) →
      ∀ i : Fin 5, Answers P (fun _ => ⟨0, false⟩) (i, c, some 3) := by
    intro c a b i
    unfold Answers
    simp only [map_id]
    refine (h1 _ 0 (symCell_ne a) fun e he => ?_).trans rfl
    change symCell (code c e) = .empty
    rw [b e he]; rfl
  have e3 : ∀ c, code c 3 ≠ 0 → (∀ d : ZMod 6, d ≠ 3 → code c d = 0) →
      ∀ i : Fin 5, Answers P (fun _ => ⟨0, false⟩) (i, c, some 0) := by
    intro c a b i
    unfold Answers
    simp only [map_id]
    refine (h1 _ 3 (symCell_ne a) fun e he => ?_).trans rfl
    change symCell (code c e) = .empty
    rw [b e he]; rfl
  have e65 : ∀ i : Fin 5, Answers P (fun _ => ⟨0, false⟩) (i, 65, none) := by
    intro i
    unfold Answers
    simp only [map_id]
    exact h2 _ (symCell_ne (s := code 65 0) (by decide)) (symCell_ne (s := code 65 3) (by decide))
  intro x hx
  simp only [line5, mkCert, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first
    | exact e65 _
    | exact e0 _ (by decide) (by decide) _
    | exact e3 _ (by decide) (by decide) _

/-- **Algorithm A of [Navarra2025Scattering] fails over the model of the row**, on five contracted
particles in a line, a connected start, with either tie-breaking. This contradicts Theorem 6 for
the algorithm of its proof (§4.1, PDF pp. 6-7); it does not decide whether another program works. -/
theorem algorithmA_fails (right : Bool) :
    model_event_driven.admits (algorithmA right) line5.world ∧
      ConnectedShape line5.world.occupied ∧
      ¬ model_event_driven.Solves (algorithmA right) line5.world :=
  line_fails _ (algorithmA_one right) (algorithmA_opposite right)

/-! ## Case trees -/

/-- A certificate with its check. -/
structure Ref where
  n : ℕ
  cert : Cert n
  ok : cert.Ok

/-- A frame from its code: `f < 6` a rotation, `6 ≤ f` a reflection. -/
def fr (f : ℕ) : LocalOrientation := ⟨(f : ZMod 6), decide (6 ≤ f)⟩

/-- A case tree. `ask c` branches on the answer to the view with code `c`: directions `0` to `5`,
then stay. `leaf k fs` is defeated by loop `k` with the frames `fs`. -/
inductive Tree where
  | leaf (k : ℕ) (fs : List ℕ)
  | ask (c : ℕ) (t0 t1 t2 t3 t4 t5 t6 : Tree)

/-- The answers known on a branch: view code and answer. -/
abbrev Known := List (ℕ × Option (ZMod 6))

/-- The answers used by the loop, read in the frames, are known. -/
def leafOk (r : Ref) (fs : List ℕ) (l : Known) : Bool :=
  r.cert.ent.all fun x => l.any fun y =>
    decide (∀ d, code y.1 d = code x.2.1 ((fr (fs.getD x.1 0)).toGlobal d)) &&
    decide (x.2.2 = y.2.map (fr (fs.getD x.1 0)).toGlobal)

/-- The check of a tree over the loops `b`. -/
def Tree.ok (b : List Ref) : Tree → Known → Bool
  | .leaf k fs, l => match b[k]? with
    | none => false
    | some r => leafOk r fs l
  | .ask c t0 t1 t2 t3 t4 t5 t6, l =>
    t0.ok b ((c, some 0) :: l) && t1.ok b ((c, some 1) :: l) && t2.ok b ((c, some 2) :: l) &&
    t3.ok b ((c, some 3) :: l) && t4.ok b ((c, some 4) :: l) && t5.ok b ((c, some 5) :: l) &&
    t6.ok b ((c, none) :: l)

/-- In the frame `σ` the program gives the known answer. -/
def Fact (P : Program) (σ : LocalOrientation) (y : ℕ × Option (ZMod 6)) : Prop :=
  P (mkLook (Look.map σ (code y.1))) = act (y.2.map σ.toGlobal)

/-- `P` is defeated by a loop of `b`. -/
def Defeated (b : List Ref) (P : Program) : Prop :=
  ∃ r ∈ b, model_event_driven.admits P r.cert.world ∧ ¬ model_event_driven.Solves P r.cert.world

theorem leaf_sound {b : List Ref} {r : Ref} (hr : r ∈ b) {fs : List ℕ} {l : Known}
    (h : leafOk r fs l = true) {P : Program} {σ : LocalOrientation} (hl : ∀ y ∈ l, Fact P σ y) :
    Defeated b P := by
  refine ⟨r, hr, r.cert.defeats r.ok P (fun i => comp σ (inv (fr (fs.getD i 0)))) ?_⟩
  rintro ⟨i, c, a⟩ hx
  obtain ⟨y, hy, h2⟩ := List.any_eq_true.1 (List.all_eq_true.1 h _ hx)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
  obtain ⟨h3, h4⟩ := h2
  have hf := hl y hy
  unfold Fact at hf
  unfold Answers
  simp only
  generalize fr (fs.getD i 0) = f at h3 h4 ⊢
  have e1 : Look.map (comp σ (inv f)) (code c) = Look.map σ (code y.1) := by
    funext d
    unfold Look.map
    rw [h3]
    congr 1
    have a1 := inv_right (comp σ (inv f)) d
    rw [comp_apply] at a1
    have a2 := congrArg (inv σ).toGlobal a1
    rw [inv_left] at a2
    rw [← a2, inv_right]
  have e2 : a.map (comp σ (inv f)).toGlobal = y.2.map σ.toGlobal := by
    rw [h4, Option.map_map]
    congr 1
    funext d
    simp only [Function.comp, comp_apply, inv_left]
  rw [e1, e2]; exact hf

theorem Tree.sound {b : List Ref} {P : Program} {σ : LocalOrientation} (t : Tree) :
    ∀ l : Known, t.ok b l = true → (∀ y ∈ l, Fact P σ y) → Defeated b P := by
  induction t with
  | leaf k fs =>
    intro l h hl
    unfold Tree.ok at h
    split at h
    · cases h
    · rename_i r hr
      exact leaf_sound (List.mem_of_getElem? hr) h hl
  | ask c t0 t1 t2 t3 t4 t5 t6 i0 i1 i2 i3 i4 i5 i6 =>
    intro l h hl
    simp only [Tree.ok, Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
    obtain ⟨x, hx⟩ := act_surj (P (mkLook (Look.map σ (code c))))
    have hy : Fact P σ (c, x.map (inv σ).toGlobal) := by
      unfold Fact
      simp only [Option.map_map]
      rw [hx]
      congr 1
      cases x <;> simp [inv_right]
    generalize x.map (inv σ).toGlobal = a at hy
    have ext : ∀ y ∈ (c, a) :: l, Fact P σ y := by
      intro z hz
      rcases List.mem_cons.1 hz with rfl | hz
      · exact hy
      · exact hl z hz
    cases a with
    | none => exact i6 _ h6 ext
    | some d =>
      have hd : ∀ d : ZMod 6, d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 := by decide
      rcases hd d with rfl | rfl | rfl | rfl | rfl | rfl
      · exact i0 _ h0 ext
      · exact i1 _ h1 ext
      · exact i2 _ h2 ext
      · exact i3 _ h3 ext
      · exact i4 _ h4 ext
      · exact i5 _ h5 ext

/-! ## The loops and the trees -/

/-- A loop of two particles that start side by side. -/
def p0 : Cert 2 := mkCert
    (⟨![(-1, 0), (0, -1)], ![none, none], ![.none, .none], fun _ => false⟩, .lk 0 1024 none)
    [(⟨![(-1, 0), (0, -1)], ![none, none], ![.stay, .none], fun _ => false⟩, .lk 1 16 none),
     (⟨![(-1, 0), (0, -1)], ![none, none], ![.stay, .stay], fun _ => false⟩, .mv 0),
     (⟨![(-1, 0), (0, -1)], ![none, none], ![.none, .stay], fun _ => false⟩, .mv 1),
     (⟨![(-1, 0), (0, -1)], ![none, none], ![.none, .none], fun _ => false⟩, .lk 0 1024 none),
     (⟨![(-1, 0), (0, -1)], ![none, none], ![.stay, .none], fun _ => false⟩, .lk 1 16 none)]
    2 (0, 0)
    [(0, 1024, none), (1, 16, none)]

theorem p0_ok : p0.Ok := by decide +kernel

/-- A loop of two particles that start side by side. -/
def p1 : Cert 2 := mkCert
    (⟨![(-1, 0), (-1, 1)], ![none, none], ![.none, .none], fun _ => false⟩, .lk 0 4 (some 2))
    [(⟨![(-1, 0), (-1, 1)], ![none, none], ![.goto (-2, 1), .none], fun _ => false⟩, .lk 1 256 (some 2)),
     (⟨![(-1, 0), (-1, 1)], ![none, none], ![.goto (-2, 1), .goto (-2, 2)], fun _ => false⟩, .mv 0),
     (⟨![(-1, 0), (-1, 1)], ![some (-2, 1), none], ![.none, .goto (-2, 2)], fun _ => false⟩, .mv 1),
     (⟨![(-1, 0), (-1, 1)], ![some (-2, 1), some (-2, 2)], ![.none, .none], fun _ => false⟩, .junk 0),
     (⟨![(-1, 0), (-1, 1)], ![some (-2, 1), some (-2, 2)], ![.junk, .none], fun _ => false⟩, .junk 1),
     (⟨![(-1, 0), (-1, 1)], ![some (-2, 1), some (-2, 2)], ![.junk, .junk], fun _ => false⟩, .mv 0),
     (⟨![(-2, 1), (-1, 1)], ![none, some (-2, 2)], ![.none, .junk], fun _ => false⟩, .mv 1),
     (⟨![(-2, 1), (-2, 2)], ![none, none], ![.none, .none], fun _ => false⟩, .lk 0 4 (some 2)),
     (⟨![(-2, 1), (-2, 2)], ![none, none], ![.goto (-3, 2), .none], fun _ => false⟩, .lk 1 256 (some 2))]
    2 (-1, 1)
    [(0, 4, some 2), (1, 256, some 2)]

theorem p1_ok : p1.Ok := by decide +kernel

/-- A loop of two particles that start side by side. -/
def p2 : Cert 2 := mkCert
    (⟨![(0, 0), (1, 0)], ![none, none], ![.none, .none], fun _ => false⟩, .lk 0 1 (some 0))
    [(⟨![(0, 0), (1, 0)], ![none, none], ![.goto (1, 0), .none], fun _ => false⟩, .lk 1 64 (some 0)),
     (⟨![(0, 0), (1, 0)], ![none, none], ![.goto (1, 0), .goto (2, 0)], fun _ => false⟩, .mv 0),
     (⟨![(0, 0), (1, 0)], ![some (1, 0), none], ![.none, .goto (2, 0)], fun _ => false⟩, .mv 1),
     (⟨![(0, 0), (1, 0)], ![some (1, 0), some (2, 0)], ![.none, .none], fun _ => false⟩, .junk 0),
     (⟨![(0, 0), (1, 0)], ![some (1, 0), some (2, 0)], ![.junk, .none], fun _ => false⟩, .junk 1),
     (⟨![(0, 0), (1, 0)], ![some (1, 0), some (2, 0)], ![.junk, .junk], fun _ => false⟩, .mv 1),
     (⟨![(0, 0), (2, 0)], ![some (1, 0), none], ![.junk, .none], fun _ => false⟩, .mv 0),
     (⟨![(1, 0), (2, 0)], ![none, none], ![.none, .none], fun _ => false⟩, .lk 0 1 (some 0)),
     (⟨![(1, 0), (2, 0)], ![none, none], ![.goto (2, 0), .none], fun _ => false⟩, .lk 1 64 (some 0))]
    2 (1, 0)
    [(0, 1, some 0), (1, 64, some 0)]

theorem p2_ok : p2.Ok := by decide +kernel

/-- A loop of two particles that start side by side. -/
def p3 : Cert 2 := mkCert
    (⟨![(0, 0), (0, 1)], ![none, none], ![.none, .none], fun _ => false⟩, .lk 0 4 (some 1))
    [(⟨![(0, 0), (0, 1)], ![none, none], ![.goto (0, 1), .none], fun _ => false⟩, .lk 1 256 (some 4)),
     (⟨![(0, 0), (0, 1)], ![none, none], ![.goto (0, 1), .goto (0, 0)], fun _ => false⟩, .mv 0),
     (⟨![(0, 0), (0, 1)], ![some (0, 1), none], ![.none, .goto (0, 0)], fun _ => false⟩, .mv 1),
     (⟨![(0, 0), (0, 1)], ![some (0, 1), none], ![.none, .none], fun _ => false⟩, .junk 0),
     (⟨![(0, 0), (0, 1)], ![some (0, 1), none], ![.junk, .none], fun _ => false⟩, .lk 1 768 (some 4)),
     (⟨![(0, 0), (0, 1)], ![some (0, 1), none], ![.junk, .goto (0, 0)], fun _ => false⟩, .mv 0)]
    3 (0, 0)
    [(0, 4, some 1), (1, 256, some 4), (1, 768, some 4)]

theorem p3_ok : p3.Ok := by decide +kernel

/-- A loop of two particles that start side by side. -/
def p4 : Cert 2 := mkCert
    (⟨![(0, 0), (1, 0)], ![none, none], ![.none, .none], fun _ => false⟩, .lk 0 1 (some 0))
    [(⟨![(0, 0), (1, 0)], ![none, none], ![.goto (1, 0), .none], fun _ => false⟩, .lk 1 64 (some 3)),
     (⟨![(0, 0), (1, 0)], ![none, none], ![.goto (1, 0), .goto (0, 0)], fun _ => false⟩, .mv 0),
     (⟨![(0, 0), (1, 0)], ![some (1, 0), none], ![.none, .goto (0, 0)], fun _ => false⟩, .mv 1),
     (⟨![(0, 0), (1, 0)], ![some (1, 0), none], ![.none, .none], fun _ => false⟩, .junk 0),
     (⟨![(0, 0), (1, 0)], ![some (1, 0), none], ![.junk, .none], fun _ => false⟩, .lk 1 192 none),
     (⟨![(0, 0), (1, 0)], ![some (1, 0), none], ![.junk, .stay], fun _ => false⟩, .mv 0),
     (⟨![(0, 0), (1, 0)], ![some (1, 0), none], ![.none, .stay], fun _ => false⟩, .mv 1)]
    4 (0, 0)
    [(0, 1, some 0), (1, 64, some 3), (1, 192, none)]

theorem p4_ok : p4.Ok := by decide +kernel

/-- A loop of two particles that start side by side. -/
def p5 : Cert 2 := mkCert
    (⟨![(0, 0), (0, -1)], ![none, none], ![.none, .none], fun _ => false⟩, .lk 0 256 (some 4))
    [(⟨![(0, 0), (0, -1)], ![none, none], ![.goto (0, -1), .none], fun _ => false⟩, .lk 1 4 (some 1)),
     (⟨![(0, 0), (0, -1)], ![none, none], ![.goto (0, -1), .goto (0, 0)], fun _ => false⟩, .mv 0),
     (⟨![(0, 0), (0, -1)], ![some (0, -1), none], ![.none, .goto (0, 0)], fun _ => false⟩, .mv 1),
     (⟨![(0, 0), (0, -1)], ![some (0, -1), none], ![.none, .none], fun _ => false⟩, .junk 0),
     (⟨![(0, 0), (0, -1)], ![some (0, -1), none], ![.junk, .none], fun _ => false⟩, .lk 1 12 (some 4)),
     (⟨![(0, 0), (0, -1)], ![some (0, -1), none], ![.junk, .goto (0, -2)], fun _ => false⟩, .mv 1),
     (⟨![(0, 0), (0, -1)], ![some (0, -1), some (0, -2)], ![.junk, .none], fun _ => false⟩, .junk 1),
     (⟨![(0, 0), (0, -1)], ![some (0, -1), some (0, -2)], ![.junk, .junk], fun _ => false⟩, .mv 1),
     (⟨![(0, 0), (0, -2)], ![some (0, -1), none], ![.junk, .none], fun _ => false⟩, .mv 0),
     (⟨![(0, -1), (0, -2)], ![none, none], ![.none, .none], fun _ => false⟩, .lk 0 256 (some 4)),
     (⟨![(0, -1), (0, -2)], ![none, none], ![.goto (0, -2), .none], fun _ => false⟩, .lk 1 4 (some 1))]
    2 (0, -1)
    [(0, 256, some 4), (1, 4, some 1), (1, 12, some 4)]

theorem p5_ok : p5.Ok := by decide +kernel

/-- A loop of two particles that start side by side. -/
def p6 : Cert 2 := mkCert
    (⟨![(-1, 0), (0, 0)], ![none, none], ![.none, .none], fun _ => false⟩, .lk 0 1 (some 5))
    [(⟨![(-1, 0), (0, 0)], ![none, none], ![.goto (0, -1), .none], fun _ => false⟩, .lk 1 64 (some 3)),
     (⟨![(-1, 0), (0, 0)], ![none, none], ![.goto (0, -1), .goto (-1, 0)], fun _ => false⟩, .mv 0),
     (⟨![(-1, 0), (0, 0)], ![some (0, -1), none], ![.none, .goto (-1, 0)], fun _ => false⟩, .mv 1),
     (⟨![(-1, 0), (0, 0)], ![some (0, -1), some (-1, 0)], ![.none, .none], fun _ => false⟩, .junk 0),
     (⟨![(-1, 0), (0, 0)], ![some (0, -1), some (-1, 0)], ![.junk, .none], fun _ => false⟩, .junk 1),
     (⟨![(-1, 0), (0, 0)], ![some (0, -1), some (-1, 0)], ![.junk, .junk], fun _ => false⟩, .mv 0),
     (⟨![(0, -1), (0, 0)], ![none, some (-1, 0)], ![.none, .junk], fun _ => false⟩, .mv 1),
     (⟨![(0, -1), (-1, 0)], ![none, none], ![.none, .none], fun _ => false⟩, .lk 0 16 (some 2)),
     (⟨![(0, -1), (-1, 0)], ![none, none], ![.goto (-1, 0), .none], fun _ => false⟩, .lk 1 1024 (some 0)),
     (⟨![(0, -1), (-1, 0)], ![none, none], ![.goto (-1, 0), .goto (0, 0)], fun _ => false⟩, .mv 0),
     (⟨![(0, -1), (-1, 0)], ![some (-1, 0), none], ![.none, .goto (0, 0)], fun _ => false⟩, .mv 1),
     (⟨![(0, -1), (-1, 0)], ![some (-1, 0), some (0, 0)], ![.none, .none], fun _ => false⟩, .junk 0),
     (⟨![(0, -1), (-1, 0)], ![some (-1, 0), some (0, 0)], ![.junk, .none], fun _ => false⟩, .junk 1),
     (⟨![(0, -1), (-1, 0)], ![some (-1, 0), some (0, 0)], ![.junk, .junk], fun _ => false⟩, .mv 1),
     (⟨![(0, -1), (0, 0)], ![some (-1, 0), none], ![.junk, .none], fun _ => false⟩, .mv 0),
     (⟨![(-1, 0), (0, 0)], ![none, none], ![.none, .none], fun _ => false⟩, .lk 0 1 (some 5)),
     (⟨![(-1, 0), (0, 0)], ![none, none], ![.goto (0, -1), .none], fun _ => false⟩, .lk 1 64 (some 3))]
    2 (0, 0)
    [(0, 1, some 5), (0, 16, some 2), (1, 64, some 3), (1, 1024, some 0)]

theorem p6_ok : p6.Ok := by decide +kernel

/-- A loop of two particles that start side by side. -/
def p7 : Cert 2 := mkCert
    (⟨![(-1, 1), (0, 1)], ![none, none], ![.none, .none], fun _ => false⟩, .lk 0 1 (some 0))
    [(⟨![(-1, 1), (0, 1)], ![none, none], ![.goto (0, 1), .none], fun _ => false⟩, .lk 1 64 (some 5)),
     (⟨![(-1, 1), (0, 1)], ![none, none], ![.goto (0, 1), .goto (1, 0)], fun _ => false⟩, .mv 0),
     (⟨![(-1, 1), (0, 1)], ![some (0, 1), none], ![.none, .goto (1, 0)], fun _ => false⟩, .mv 1),
     (⟨![(-1, 1), (0, 1)], ![some (0, 1), some (1, 0)], ![.none, .none], fun _ => false⟩, .junk 0),
     (⟨![(-1, 1), (0, 1)], ![some (0, 1), some (1, 0)], ![.junk, .none], fun _ => false⟩, .junk 1),
     (⟨![(-1, 1), (0, 1)], ![some (0, 1), some (1, 0)], ![.junk, .junk], fun _ => false⟩, .mv 1),
     (⟨![(-1, 1), (1, 0)], ![some (0, 1), none], ![.junk, .none], fun _ => false⟩, .mv 0),
     (⟨![(0, 1), (1, 0)], ![none, none], ![.none, .none], fun _ => false⟩, .lk 0 1024 (some 3)),
     (⟨![(0, 1), (1, 0)], ![none, none], ![.goto (-1, 1), .none], fun _ => false⟩, .lk 1 16 (some 2)),
     (⟨![(0, 1), (1, 0)], ![none, none], ![.goto (-1, 1), .goto (0, 1)], fun _ => false⟩, .mv 0),
     (⟨![(0, 1), (1, 0)], ![some (-1, 1), none], ![.none, .goto (0, 1)], fun _ => false⟩, .mv 1),
     (⟨![(0, 1), (1, 0)], ![some (-1, 1), some (0, 1)], ![.none, .none], fun _ => false⟩, .junk 0),
     (⟨![(0, 1), (1, 0)], ![some (-1, 1), some (0, 1)], ![.junk, .none], fun _ => false⟩, .junk 1),
     (⟨![(0, 1), (1, 0)], ![some (-1, 1), some (0, 1)], ![.junk, .junk], fun _ => false⟩, .mv 0),
     (⟨![(-1, 1), (1, 0)], ![none, some (0, 1)], ![.none, .junk], fun _ => false⟩, .mv 1),
     (⟨![(-1, 1), (0, 1)], ![none, none], ![.none, .none], fun _ => false⟩, .lk 0 1 (some 0)),
     (⟨![(-1, 1), (0, 1)], ![none, none], ![.goto (0, 1), .none], fun _ => false⟩, .lk 1 64 (some 5))]
    2 (0, 0)
    [(0, 1, some 0), (0, 1024, some 3), (1, 16, some 2), (1, 64, some 5)]

theorem p7_ok : p7.Ok := by decide +kernel

/-- A loop of two particles that start side by side. -/
def p8 : Cert 2 := mkCert
    (⟨![(0, -1), (1, -1)], ![none, none], ![.none, .none], fun _ => false⟩, .lk 0 1 (some 5))
    [(⟨![(0, -1), (1, -1)], ![none, none], ![.goto (1, -2), .none], fun _ => false⟩, .lk 1 64 (some 4)),
     (⟨![(0, -1), (1, -1)], ![none, none], ![.goto (1, -2), .goto (1, -2)], fun _ => false⟩, .mv 0),
     (⟨![(0, -1), (1, -1)], ![some (1, -2), none], ![.none, .goto (1, -2)], fun _ => false⟩, .junk 0),
     (⟨![(0, -1), (1, -1)], ![some (1, -2), none], ![.junk, .goto (1, -2)], fun _ => false⟩, .mv 0),
     (⟨![(1, -2), (1, -1)], ![none, none], ![.none, .goto (1, -2)], fun _ => false⟩, .lk 0 4 (some 2)),
     (⟨![(1, -2), (1, -1)], ![none, none], ![.goto (0, -1), .goto (1, -2)], fun _ => false⟩, .mv 0),
     (⟨![(1, -2), (1, -1)], ![some (0, -1), none], ![.none, .goto (1, -2)], fun _ => false⟩, .junk 0),
     (⟨![(1, -2), (1, -1)], ![some (0, -1), none], ![.junk, .goto (1, -2)], fun _ => false⟩, .mv 0),
     (⟨![(0, -1), (1, -1)], ![none, none], ![.none, .goto (1, -2)], fun _ => false⟩, .lk 0 1 (some 5)),
     (⟨![(0, -1), (1, -1)], ![none, none], ![.goto (1, -2), .goto (1, -2)], fun _ => false⟩, .mv 1),
     (⟨![(0, -1), (1, -1)], ![none, some (1, -2)], ![.goto (1, -2), .none], fun _ => false⟩, .junk 1),
     (⟨![(0, -1), (1, -1)], ![none, some (1, -2)], ![.goto (1, -2), .junk], fun _ => false⟩, .mv 1),
     (⟨![(0, -1), (1, -2)], ![none, none], ![.goto (1, -2), .none], fun _ => false⟩, .lk 1 16 (some 1)),
     (⟨![(0, -1), (1, -2)], ![none, none], ![.goto (1, -2), .goto (1, -1)], fun _ => false⟩, .mv 1),
     (⟨![(0, -1), (1, -2)], ![none, some (1, -1)], ![.goto (1, -2), .none], fun _ => false⟩, .junk 1),
     (⟨![(0, -1), (1, -2)], ![none, some (1, -1)], ![.goto (1, -2), .junk], fun _ => false⟩, .mv 1),
     (⟨![(0, -1), (1, -1)], ![none, none], ![.goto (1, -2), .none], fun _ => false⟩, .lk 1 64 (some 4))]
    2 (0, 0)
    [(0, 1, some 5), (0, 4, some 2), (1, 16, some 1), (1, 64, some 4)]

theorem p8_ok : p8.Ok := by decide +kernel

/-- A loop of two particles that start side by side. -/
def p9 : Cert 2 := mkCert
    (⟨![(0, 0), (0, 1)], ![none, none], ![.none, .none], fun _ => false⟩, .lk 0 4 (some 1))
    [(⟨![(0, 0), (0, 1)], ![none, none], ![.goto (0, 1), .none], fun _ => false⟩, .lk 1 256 (some 2)),
     (⟨![(0, 0), (0, 1)], ![none, none], ![.goto (0, 1), .goto (-1, 2)], fun _ => false⟩, .mv 0),
     (⟨![(0, 0), (0, 1)], ![some (0, 1), none], ![.none, .goto (-1, 2)], fun _ => false⟩, .mv 1),
     (⟨![(0, 0), (0, 1)], ![some (0, 1), some (-1, 2)], ![.none, .none], fun _ => false⟩, .junk 0),
     (⟨![(0, 0), (0, 1)], ![some (0, 1), some (-1, 2)], ![.junk, .none], fun _ => false⟩, .junk 1),
     (⟨![(0, 0), (0, 1)], ![some (0, 1), some (-1, 2)], ![.junk, .junk], fun _ => false⟩, .mv 1),
     (⟨![(0, 0), (-1, 2)], ![some (0, 1), none], ![.junk, .none], fun _ => false⟩, .mv 0),
     (⟨![(0, 1), (-1, 2)], ![none, none], ![.none, .none], fun _ => false⟩, .lk 0 16 (some 2)),
     (⟨![(0, 1), (-1, 2)], ![none, none], ![.goto (-1, 2), .none], fun _ => false⟩, .lk 1 1024 (some 1)),
     (⟨![(0, 1), (-1, 2)], ![none, none], ![.goto (-1, 2), .goto (-1, 3)], fun _ => false⟩, .mv 0),
     (⟨![(0, 1), (-1, 2)], ![some (-1, 2), none], ![.none, .goto (-1, 3)], fun _ => false⟩, .mv 1),
     (⟨![(0, 1), (-1, 2)], ![some (-1, 2), some (-1, 3)], ![.none, .none], fun _ => false⟩, .junk 0),
     (⟨![(0, 1), (-1, 2)], ![some (-1, 2), some (-1, 3)], ![.junk, .none], fun _ => false⟩, .junk 1),
     (⟨![(0, 1), (-1, 2)], ![some (-1, 2), some (-1, 3)], ![.junk, .junk], fun _ => false⟩, .mv 1),
     (⟨![(0, 1), (-1, 3)], ![some (-1, 2), none], ![.junk, .none], fun _ => false⟩, .mv 0),
     (⟨![(-1, 2), (-1, 3)], ![none, none], ![.none, .none], fun _ => false⟩, .lk 0 4 (some 1)),
     (⟨![(-1, 2), (-1, 3)], ![none, none], ![.goto (-1, 3), .none], fun _ => false⟩, .lk 1 256 (some 2))]
    2 (-1, 2)
    [(0, 4, some 1), (0, 16, some 2), (1, 256, some 2), (1, 1024, some 1)]

theorem p9_ok : p9.Ok := by decide +kernel

/-- A loop of three particles; the start is not connected. -/
def p10 : Cert 3 := mkCert
    (⟨![(0, 0), (2, 0), (3, -1)], ![none, none, none], ![.none, .none, .none], fun _ => false⟩, .lk 1 1024 (some 3))
    [(⟨![(0, 0), (2, 0), (3, -1)], ![none, none, none], ![.none, .goto (1, 0), .none], fun _ => false⟩, .lk 2 16 (some 4)),
     (⟨![(0, 0), (2, 0), (3, -1)], ![none, none, none], ![.none, .goto (1, 0), .goto (3, -2)], fun _ => false⟩, .mv 1),
     (⟨![(0, 0), (2, 0), (3, -1)], ![none, some (1, 0), none], ![.none, .none, .goto (3, -2)], fun _ => false⟩, .mv 2),
     (⟨![(0, 0), (2, 0), (3, -1)], ![none, some (1, 0), some (3, -2)], ![.none, .none, .none], fun _ => false⟩, .junk 1),
     (⟨![(0, 0), (2, 0), (3, -1)], ![none, some (1, 0), some (3, -2)], ![.none, .junk, .none], fun _ => false⟩, .junk 2),
     (⟨![(0, 0), (2, 0), (3, -1)], ![none, some (1, 0), some (3, -2)], ![.none, .junk, .junk], fun _ => false⟩, .mv 1),
     (⟨![(0, 0), (1, 0), (3, -1)], ![none, none, some (3, -2)], ![.none, .none, .junk], fun _ => false⟩, .lk 0 1 (some 4)),
     (⟨![(0, 0), (1, 0), (3, -1)], ![none, none, some (3, -2)], ![.goto (0, -1), .none, .junk], fun _ => false⟩, .lk 1 64 (some 5)),
     (⟨![(0, 0), (1, 0), (3, -1)], ![none, none, some (3, -2)], ![.goto (0, -1), .goto (2, -1), .junk], fun _ => false⟩, .mv 0),
     (⟨![(0, 0), (1, 0), (3, -1)], ![some (0, -1), none, some (3, -2)], ![.none, .goto (2, -1), .junk], fun _ => false⟩, .mv 1),
     (⟨![(0, 0), (1, 0), (3, -1)], ![some (0, -1), some (2, -1), some (3, -2)], ![.none, .none, .junk], fun _ => false⟩, .junk 0),
     (⟨![(0, 0), (1, 0), (3, -1)], ![some (0, -1), some (2, -1), some (3, -2)], ![.junk, .none, .junk], fun _ => false⟩, .junk 1),
     (⟨![(0, 0), (1, 0), (3, -1)], ![some (0, -1), some (2, -1), some (3, -2)], ![.junk, .junk, .junk], fun _ => false⟩, .mv 0),
     (⟨![(0, -1), (1, 0), (3, -1)], ![none, some (2, -1), some (3, -2)], ![.none, .junk, .junk], fun _ => false⟩, .mv 1),
     (⟨![(0, -1), (2, -1), (3, -1)], ![none, none, some (3, -2)], ![.none, .none, .junk], fun _ => false⟩, .mv 2),
     (⟨![(0, -1), (2, -1), (3, -2)], ![none, none, none], ![.none, .none, .none], fun _ => false⟩, .lk 1 1024 (some 3)),
     (⟨![(0, -1), (2, -1), (3, -2)], ![none, none, none], ![.none, .goto (1, -1), .none], fun _ => false⟩, .lk 2 16 (some 4))]
    2 (0, -1)
    [(0, 1, some 4), (1, 64, some 5), (1, 1024, some 3), (2, 16, some 4)]

theorem p10_ok : p10.Ok := by decide +kernel

/-- A loop of two particles that start side by side. -/
def p11 : Cert 2 := mkCert
    (⟨![(0, 0), (-1, 1)], ![none, none], ![.none, .none], fun _ => false⟩, .lk 0 16 (some 3))
    [(⟨![(0, 0), (-1, 1)], ![none, none], ![.goto (-1, 0), .none], fun _ => false⟩, .lk 1 1024 (some 2)),
     (⟨![(0, 0), (-1, 1)], ![none, none], ![.goto (-1, 0), .goto (-2, 2)], fun _ => false⟩, .mv 0),
     (⟨![(0, 0), (-1, 1)], ![some (-1, 0), none], ![.none, .goto (-2, 2)], fun _ => false⟩, .junk 0),
     (⟨![(0, 0), (-1, 1)], ![some (-1, 0), none], ![.junk, .goto (-2, 2)], fun _ => false⟩, .mv 0),
     (⟨![(-1, 0), (-1, 1)], ![none, none], ![.none, .goto (-2, 2)], fun _ => false⟩, .lk 0 4 (some 2)),
     (⟨![(-1, 0), (-1, 1)], ![none, none], ![.goto (-2, 1), .goto (-2, 2)], fun _ => false⟩, .mv 1),
     (⟨![(-1, 0), (-1, 1)], ![none, some (-2, 2)], ![.goto (-2, 1), .none], fun _ => false⟩, .mv 0),
     (⟨![(-1, 0), (-1, 1)], ![some (-2, 1), some (-2, 2)], ![.none, .none], fun _ => false⟩, .junk 0),
     (⟨![(-1, 0), (-1, 1)], ![some (-2, 1), some (-2, 2)], ![.junk, .none], fun _ => false⟩, .junk 1),
     (⟨![(-1, 0), (-1, 1)], ![some (-2, 1), some (-2, 2)], ![.junk, .junk], fun _ => false⟩, .mv 0),
     (⟨![(-2, 1), (-1, 1)], ![none, some (-2, 2)], ![.none, .junk], fun _ => false⟩, .mv 1),
     (⟨![(-2, 1), (-2, 2)], ![none, none], ![.none, .none], fun _ => false⟩, .lk 0 4 (some 2)),
     (⟨![(-2, 1), (-2, 2)], ![none, none], ![.goto (-3, 2), .none], fun _ => false⟩, .lk 1 256 (some 3)),
     (⟨![(-2, 1), (-2, 2)], ![none, none], ![.goto (-3, 2), .goto (-3, 2)], fun _ => false⟩, .mv 1),
     (⟨![(-2, 1), (-2, 2)], ![none, some (-3, 2)], ![.goto (-3, 2), .none], fun _ => false⟩, .junk 1),
     (⟨![(-2, 1), (-2, 2)], ![none, some (-3, 2)], ![.goto (-3, 2), .junk], fun _ => false⟩, .mv 1),
     (⟨![(-2, 1), (-3, 2)], ![none, none], ![.goto (-3, 2), .none], fun _ => false⟩, .lk 1 1024 (some 2)),
     (⟨![(-2, 1), (-3, 2)], ![none, none], ![.goto (-3, 2), .goto (-4, 3)], fun _ => false⟩, .mv 0),
     (⟨![(-2, 1), (-3, 2)], ![some (-3, 2), none], ![.none, .goto (-4, 3)], fun _ => false⟩, .mv 1),
     (⟨![(-2, 1), (-3, 2)], ![some (-3, 2), some (-4, 3)], ![.none, .none], fun _ => false⟩, .junk 0),
     (⟨![(-2, 1), (-3, 2)], ![some (-3, 2), some (-4, 3)], ![.junk, .none], fun _ => false⟩, .junk 1),
     (⟨![(-2, 1), (-3, 2)], ![some (-3, 2), some (-4, 3)], ![.junk, .junk], fun _ => false⟩, .mv 1),
     (⟨![(-2, 1), (-4, 3)], ![some (-3, 2), none], ![.junk, .none], fun _ => false⟩, .mv 0),
     (⟨![(-3, 2), (-4, 3)], ![none, none], ![.none, .none], fun _ => false⟩, .lk 0 16 (some 3)),
     (⟨![(-3, 2), (-4, 3)], ![none, none], ![.goto (-4, 2), .none], fun _ => false⟩, .lk 1 1024 (some 2))]
    2 (-3, 2)
    [(0, 4, some 2), (0, 16, some 3), (1, 256, some 3), (1, 1024, some 2)]

theorem p11_ok : p11.Ok := by decide +kernel

/-- A loop of two particles that start side by side. -/
def p12 : Cert 2 := mkCert
    (⟨![(-1, 2), (-1, 1)], ![none, none], ![.none, .none], fun _ => false⟩, .lk 0 256 (some 4))
    [(⟨![(-1, 2), (-1, 1)], ![none, none], ![.goto (-1, 1), .none], fun _ => false⟩, .lk 1 4 (some 1)),
     (⟨![(-1, 2), (-1, 1)], ![none, none], ![.goto (-1, 1), .goto (-1, 2)], fun _ => false⟩, .mv 1),
     (⟨![(-1, 2), (-1, 1)], ![none, some (-1, 2)], ![.goto (-1, 1), .none], fun _ => false⟩, .mv 0),
     (⟨![(-1, 2), (-1, 1)], ![none, some (-1, 2)], ![.none, .none], fun _ => false⟩, .lk 0 768 (some 3)),
     (⟨![(-1, 2), (-1, 1)], ![none, some (-1, 2)], ![.goto (-2, 2), .none], fun _ => false⟩, .junk 1),
     (⟨![(-1, 2), (-1, 1)], ![none, some (-1, 2)], ![.goto (-2, 2), .junk], fun _ => false⟩, .mv 0),
     (⟨![(-1, 2), (-1, 1)], ![some (-2, 2), some (-1, 2)], ![.none, .junk], fun _ => false⟩, .junk 0),
     (⟨![(-1, 2), (-1, 1)], ![some (-2, 2), some (-1, 2)], ![.junk, .junk], fun _ => false⟩, .mv 0),
     (⟨![(-2, 2), (-1, 1)], ![none, some (-1, 2)], ![.none, .junk], fun _ => false⟩, .mv 1),
     (⟨![(-2, 2), (-1, 2)], ![none, none], ![.none, .none], fun _ => false⟩, .lk 0 1 (some 0)),
     (⟨![(-2, 2), (-1, 2)], ![none, none], ![.goto (-1, 2), .none], fun _ => false⟩, .lk 1 64 (some 3)),
     (⟨![(-2, 2), (-1, 2)], ![none, none], ![.goto (-1, 2), .goto (-2, 2)], fun _ => false⟩, .mv 0),
     (⟨![(-2, 2), (-1, 2)], ![some (-1, 2), none], ![.none, .goto (-2, 2)], fun _ => false⟩, .mv 1),
     (⟨![(-2, 2), (-1, 2)], ![some (-1, 2), none], ![.none, .none], fun _ => false⟩, .junk 0),
     (⟨![(-2, 2), (-1, 2)], ![some (-1, 2), none], ![.junk, .none], fun _ => false⟩, .lk 1 192 (some 4)),
     (⟨![(-2, 2), (-1, 2)], ![some (-1, 2), none], ![.junk, .goto (-1, 1)], fun _ => false⟩, .mv 1),
     (⟨![(-2, 2), (-1, 2)], ![some (-1, 2), some (-1, 1)], ![.junk, .none], fun _ => false⟩, .junk 1),
     (⟨![(-2, 2), (-1, 2)], ![some (-1, 2), some (-1, 1)], ![.junk, .junk], fun _ => false⟩, .mv 1),
     (⟨![(-2, 2), (-1, 1)], ![some (-1, 2), none], ![.junk, .none], fun _ => false⟩, .mv 0),
     (⟨![(-1, 2), (-1, 1)], ![none, none], ![.none, .none], fun _ => false⟩, .lk 0 256 (some 4)),
     (⟨![(-1, 2), (-1, 1)], ![none, none], ![.goto (-1, 1), .none], fun _ => false⟩, .lk 1 4 (some 1))]
    2 (0, 0)
    [(0, 1, some 0), (0, 256, some 4), (0, 768, some 3), (1, 4, some 1), (1, 64, some 3), (1, 192, some 4)]

theorem p12_ok : p12.Ok := by decide +kernel

/-- A loop of two particles that start side by side. -/
def p13 : Cert 2 := mkCert
    (⟨![(0, 0), (-1, 1)], ![none, none], ![.none, .none], fun _ => false⟩, .lk 0 16 (some 2))
    [(⟨![(0, 0), (-1, 1)], ![none, none], ![.goto (-1, 1), .none], fun _ => false⟩, .lk 1 1024 (some 5)),
     (⟨![(0, 0), (-1, 1)], ![none, none], ![.goto (-1, 1), .goto (0, 0)], fun _ => false⟩, .mv 1),
     (⟨![(0, 0), (-1, 1)], ![none, some (0, 0)], ![.goto (-1, 1), .none], fun _ => false⟩, .mv 0),
     (⟨![(0, 0), (-1, 1)], ![none, some (0, 0)], ![.none, .none], fun _ => false⟩, .lk 0 48 (some 0)),
     (⟨![(0, 0), (-1, 1)], ![none, some (0, 0)], ![.goto (1, 0), .none], fun _ => false⟩, .junk 1),
     (⟨![(0, 0), (-1, 1)], ![none, some (0, 0)], ![.goto (1, 0), .junk], fun _ => false⟩, .mv 0),
     (⟨![(0, 0), (-1, 1)], ![some (1, 0), some (0, 0)], ![.none, .junk], fun _ => false⟩, .junk 0),
     (⟨![(0, 0), (-1, 1)], ![some (1, 0), some (0, 0)], ![.junk, .junk], fun _ => false⟩, .mv 0),
     (⟨![(1, 0), (-1, 1)], ![none, some (0, 0)], ![.none, .junk], fun _ => false⟩, .mv 1),
     (⟨![(1, 0), (0, 0)], ![none, none], ![.none, .none], fun _ => false⟩, .lk 0 64 (some 3)),
     (⟨![(1, 0), (0, 0)], ![none, none], ![.goto (0, 0), .none], fun _ => false⟩, .lk 1 1 (some 0)),
     (⟨![(1, 0), (0, 0)], ![none, none], ![.goto (0, 0), .goto (1, 0)], fun _ => false⟩, .mv 0),
     (⟨![(1, 0), (0, 0)], ![some (0, 0), none], ![.none, .goto (1, 0)], fun _ => false⟩, .mv 1),
     (⟨![(1, 0), (0, 0)], ![some (0, 0), none], ![.none, .none], fun _ => false⟩, .junk 0),
     (⟨![(1, 0), (0, 0)], ![some (0, 0), none], ![.junk, .none], fun _ => false⟩, .lk 1 3 (some 2)),
     (⟨![(1, 0), (0, 0)], ![some (0, 0), none], ![.junk, .goto (-1, 1)], fun _ => false⟩, .mv 1),
     (⟨![(1, 0), (0, 0)], ![some (0, 0), some (-1, 1)], ![.junk, .none], fun _ => false⟩, .junk 1),
     (⟨![(1, 0), (0, 0)], ![some (0, 0), some (-1, 1)], ![.junk, .junk], fun _ => false⟩, .mv 1),
     (⟨![(1, 0), (-1, 1)], ![some (0, 0), none], ![.junk, .none], fun _ => false⟩, .mv 0),
     (⟨![(0, 0), (-1, 1)], ![none, none], ![.none, .none], fun _ => false⟩, .lk 0 16 (some 2)),
     (⟨![(0, 0), (-1, 1)], ![none, none], ![.goto (-1, 1), .none], fun _ => false⟩, .lk 1 1024 (some 5))]
    2 (0, 0)
    [(0, 16, some 2), (0, 48, some 0), (0, 64, some 3), (1, 1, some 0), (1, 3, some 2), (1, 1024, some 5)]

theorem p13_ok : p13.Ok := by decide +kernel

/-- A loop of two particles that start side by side. -/
def p14 : Cert 2 := mkCert
    (⟨![(0, -1), (1, -1)], ![none, none], ![.none, .none], fun _ => false⟩, .lk 0 1 (some 0))
    [(⟨![(0, -1), (1, -1)], ![none, none], ![.goto (1, -1), .none], fun _ => false⟩, .lk 1 64 (some 2)),
     (⟨![(0, -1), (1, -1)], ![none, none], ![.goto (1, -1), .goto (0, 0)], fun _ => false⟩, .mv 1),
     (⟨![(0, -1), (1, -1)], ![none, some (0, 0)], ![.goto (1, -1), .none], fun _ => false⟩, .junk 1),
     (⟨![(0, -1), (1, -1)], ![none, some (0, 0)], ![.goto (1, -1), .junk], fun _ => false⟩, .mv 1),
     (⟨![(0, -1), (0, 0)], ![none, none], ![.goto (1, -1), .none], fun _ => false⟩, .lk 1 256 (some 4)),
     (⟨![(0, -1), (0, 0)], ![none, none], ![.goto (1, -1), .goto (0, -1)], fun _ => false⟩, .mv 0),
     (⟨![(0, -1), (0, 0)], ![some (1, -1), none], ![.none, .goto (0, -1)], fun _ => false⟩, .mv 1),
     (⟨![(0, -1), (0, 0)], ![some (1, -1), some (0, -1)], ![.none, .none], fun _ => false⟩, .junk 0),
     (⟨![(0, -1), (0, 0)], ![some (1, -1), some (0, -1)], ![.junk, .none], fun _ => false⟩, .junk 1),
     (⟨![(0, -1), (0, 0)], ![some (1, -1), some (0, -1)], ![.junk, .junk], fun _ => false⟩, .mv 0),
     (⟨![(1, -1), (0, 0)], ![none, some (0, -1)], ![.none, .junk], fun _ => false⟩, .mv 1),
     (⟨![(1, -1), (0, -1)], ![none, none], ![.none, .none], fun _ => false⟩, .lk 0 64 (some 2)),
     (⟨![(1, -1), (0, -1)], ![none, none], ![.goto (0, 0), .none], fun _ => false⟩, .lk 1 1 (some 0)),
     (⟨![(1, -1), (0, -1)], ![none, none], ![.goto (0, 0), .goto (1, -1)], fun _ => false⟩, .mv 0),
     (⟨![(1, -1), (0, -1)], ![some (0, 0), none], ![.none, .goto (1, -1)], fun _ => false⟩, .junk 0),
     (⟨![(1, -1), (0, -1)], ![some (0, 0), none], ![.junk, .goto (1, -1)], fun _ => false⟩, .mv 0),
     (⟨![(0, 0), (0, -1)], ![none, none], ![.none, .goto (1, -1)], fun _ => false⟩, .lk 0 256 (some 4)),
     (⟨![(0, 0), (0, -1)], ![none, none], ![.goto (0, -1), .goto (1, -1)], fun _ => false⟩, .mv 0),
     (⟨![(0, 0), (0, -1)], ![some (0, -1), none], ![.none, .goto (1, -1)], fun _ => false⟩, .mv 1),
     (⟨![(0, 0), (0, -1)], ![some (0, -1), some (1, -1)], ![.none, .none], fun _ => false⟩, .junk 0),
     (⟨![(0, 0), (0, -1)], ![some (0, -1), some (1, -1)], ![.junk, .none], fun _ => false⟩, .junk 1),
     (⟨![(0, 0), (0, -1)], ![some (0, -1), some (1, -1)], ![.junk, .junk], fun _ => false⟩, .mv 1),
     (⟨![(0, 0), (1, -1)], ![some (0, -1), none], ![.junk, .none], fun _ => false⟩, .mv 0),
     (⟨![(0, -1), (1, -1)], ![none, none], ![.none, .none], fun _ => false⟩, .lk 0 1 (some 0)),
     (⟨![(0, -1), (1, -1)], ![none, none], ![.goto (1, -1), .none], fun _ => false⟩, .lk 1 64 (some 2))]
    2 (0, 0)
    [(0, 1, some 0), (0, 64, some 2), (0, 256, some 4), (1, 1, some 0), (1, 64, some 2), (1, 256, some 4)]

theorem p14_ok : p14.Ok := by decide +kernel

/-- A loop of two particles that start side by side. -/
def p15 : Cert 2 := mkCert
    (⟨![(0, -1), (-1, 0)], ![none, none], ![.none, .none], fun _ => false⟩, .lk 0 16 (some 1))
    [(⟨![(0, -1), (-1, 0)], ![none, none], ![.goto (0, 0), .none], fun _ => false⟩, .lk 1 1024 (some 0)),
     (⟨![(0, -1), (-1, 0)], ![none, none], ![.goto (0, 0), .goto (0, 0)], fun _ => false⟩, .mv 0),
     (⟨![(0, -1), (-1, 0)], ![some (0, 0), none], ![.none, .goto (0, 0)], fun _ => false⟩, .junk 0),
     (⟨![(0, -1), (-1, 0)], ![some (0, 0), none], ![.junk, .goto (0, 0)], fun _ => false⟩, .mv 0),
     (⟨![(0, 0), (-1, 0)], ![none, none], ![.none, .goto (0, 0)], fun _ => false⟩, .lk 0 64 (some 2)),
     (⟨![(0, 0), (-1, 0)], ![none, none], ![.goto (-1, 1), .goto (0, 0)], fun _ => false⟩, .mv 1),
     (⟨![(0, 0), (-1, 0)], ![none, some (0, 0)], ![.goto (-1, 1), .none], fun _ => false⟩, .mv 0),
     (⟨![(0, 0), (-1, 0)], ![some (-1, 1), some (0, 0)], ![.none, .none], fun _ => false⟩, .junk 0),
     (⟨![(0, 0), (-1, 0)], ![some (-1, 1), some (0, 0)], ![.junk, .none], fun _ => false⟩, .junk 1),
     (⟨![(0, 0), (-1, 0)], ![some (-1, 1), some (0, 0)], ![.junk, .junk], fun _ => false⟩, .mv 0),
     (⟨![(-1, 1), (-1, 0)], ![none, some (0, 0)], ![.none, .junk], fun _ => false⟩, .mv 1),
     (⟨![(-1, 1), (0, 0)], ![none, none], ![.none, .none], fun _ => false⟩, .lk 0 1024 (some 4)),
     (⟨![(-1, 1), (0, 0)], ![none, none], ![.goto (-1, 0), .none], fun _ => false⟩, .lk 1 16 (some 3)),
     (⟨![(-1, 1), (0, 0)], ![none, none], ![.goto (-1, 0), .goto (-1, 0)], fun _ => false⟩, .mv 0),
     (⟨![(-1, 1), (0, 0)], ![some (-1, 0), none], ![.none, .goto (-1, 0)], fun _ => false⟩, .junk 0),
     (⟨![(-1, 1), (0, 0)], ![some (-1, 0), none], ![.junk, .goto (-1, 0)], fun _ => false⟩, .mv 0),
     (⟨![(-1, 0), (0, 0)], ![none, none], ![.none, .goto (-1, 0)], fun _ => false⟩, .lk 0 1 (some 5)),
     (⟨![(-1, 0), (0, 0)], ![none, none], ![.goto (0, -1), .goto (-1, 0)], fun _ => false⟩, .mv 0),
     (⟨![(-1, 0), (0, 0)], ![some (0, -1), none], ![.none, .goto (-1, 0)], fun _ => false⟩, .mv 1),
     (⟨![(-1, 0), (0, 0)], ![some (0, -1), some (-1, 0)], ![.none, .none], fun _ => false⟩, .junk 0),
     (⟨![(-1, 0), (0, 0)], ![some (0, -1), some (-1, 0)], ![.junk, .none], fun _ => false⟩, .junk 1),
     (⟨![(-1, 0), (0, 0)], ![some (0, -1), some (-1, 0)], ![.junk, .junk], fun _ => false⟩, .mv 0),
     (⟨![(0, -1), (0, 0)], ![none, some (-1, 0)], ![.none, .junk], fun _ => false⟩, .mv 1),
     (⟨![(0, -1), (-1, 0)], ![none, none], ![.none, .none], fun _ => false⟩, .lk 0 16 (some 1)),
     (⟨![(0, -1), (-1, 0)], ![none, none], ![.goto (0, 0), .none], fun _ => false⟩, .lk 1 1024 (some 0))]
    2 (0, 0)
    [(0, 1, some 5), (0, 16, some 1), (0, 64, some 2), (0, 1024, some 4), (1, 16, some 3), (1, 1024, some 0)]

theorem p15_ok : p15.Ok := by decide +kernel

/-- A loop of two particles that start side by side. -/
def p16 : Cert 2 := mkCert
    (⟨![(0, 0), (1, 0)], ![none, none], ![.none, .none], fun _ => false⟩, .lk 0 1 (some 0))
    [(⟨![(0, 0), (1, 0)], ![none, none], ![.goto (1, 0), .none], fun _ => false⟩, .lk 1 64 (some 4)),
     (⟨![(0, 0), (1, 0)], ![none, none], ![.goto (1, 0), .goto (1, -1)], fun _ => false⟩, .mv 1),
     (⟨![(0, 0), (1, 0)], ![none, some (1, -1)], ![.goto (1, 0), .none], fun _ => false⟩, .junk 1),
     (⟨![(0, 0), (1, 0)], ![none, some (1, -1)], ![.goto (1, 0), .junk], fun _ => false⟩, .mv 1),
     (⟨![(0, 0), (1, -1)], ![none, none], ![.goto (1, 0), .none], fun _ => false⟩, .lk 1 16 (some 2)),
     (⟨![(0, 0), (1, -1)], ![none, none], ![.goto (1, 0), .goto (0, 0)], fun _ => false⟩, .mv 0),
     (⟨![(0, 0), (1, -1)], ![some (1, 0), none], ![.none, .goto (0, 0)], fun _ => false⟩, .mv 1),
     (⟨![(0, 0), (1, -1)], ![some (1, 0), some (0, 0)], ![.none, .none], fun _ => false⟩, .junk 0),
     (⟨![(0, 0), (1, -1)], ![some (1, 0), some (0, 0)], ![.junk, .none], fun _ => false⟩, .junk 1),
     (⟨![(0, 0), (1, -1)], ![some (1, 0), some (0, 0)], ![.junk, .junk], fun _ => false⟩, .mv 0),
     (⟨![(1, 0), (1, -1)], ![none, some (0, 0)], ![.none, .junk], fun _ => false⟩, .mv 1),
     (⟨![(1, 0), (0, 0)], ![none, none], ![.none, .none], fun _ => false⟩, .lk 0 64 (some 3)),
     (⟨![(1, 0), (0, 0)], ![none, none], ![.goto (0, 0), .none], fun _ => false⟩, .lk 1 1 (some 1)),
     (⟨![(1, 0), (0, 0)], ![none, none], ![.goto (0, 0), .goto (0, 1)], fun _ => false⟩, .mv 1),
     (⟨![(1, 0), (0, 0)], ![none, some (0, 1)], ![.goto (0, 0), .none], fun _ => false⟩, .junk 1),
     (⟨![(1, 0), (0, 0)], ![none, some (0, 1)], ![.goto (0, 0), .junk], fun _ => false⟩, .mv 1),
     (⟨![(1, 0), (0, 1)], ![none, none], ![.goto (0, 0), .none], fun _ => false⟩, .lk 1 1024 (some 5)),
     (⟨![(1, 0), (0, 1)], ![none, none], ![.goto (0, 0), .goto (1, 0)], fun _ => false⟩, .mv 0),
     (⟨![(1, 0), (0, 1)], ![some (0, 0), none], ![.none, .goto (1, 0)], fun _ => false⟩, .mv 1),
     (⟨![(1, 0), (0, 1)], ![some (0, 0), some (1, 0)], ![.none, .none], fun _ => false⟩, .junk 0),
     (⟨![(1, 0), (0, 1)], ![some (0, 0), some (1, 0)], ![.junk, .none], fun _ => false⟩, .junk 1),
     (⟨![(1, 0), (0, 1)], ![some (0, 0), some (1, 0)], ![.junk, .junk], fun _ => false⟩, .mv 0),
     (⟨![(0, 0), (0, 1)], ![none, some (1, 0)], ![.none, .junk], fun _ => false⟩, .mv 1),
     (⟨![(0, 0), (1, 0)], ![none, none], ![.none, .none], fun _ => false⟩, .lk 0 1 (some 0)),
     (⟨![(0, 0), (1, 0)], ![none, none], ![.goto (1, 0), .none], fun _ => false⟩, .lk 1 64 (some 4))]
    2 (0, 0)
    [(0, 1, some 0), (0, 64, some 3), (1, 1, some 1), (1, 16, some 2), (1, 64, some 4), (1, 1024, some 5)]

theorem p16_ok : p16.Ok := by decide +kernel

/-- A loop of three particles; the start is not connected. -/
def p17 : Cert 3 := mkCert
    (⟨![(-1, 0), (-1, 1), (1, -1)], ![none, none, none], ![.none, .none, .none], fun _ => false⟩, .lk 0 4 (some 0))
    [(⟨![(-1, 0), (-1, 1), (1, -1)], ![none, none, none], ![.goto (0, 0), .none, .none], fun _ => false⟩, .lk 1 256 (some 1)),
     (⟨![(-1, 0), (-1, 1), (1, -1)], ![none, none, none], ![.goto (0, 0), .goto (-1, 2), .none], fun _ => false⟩, .mv 0),
     (⟨![(-1, 0), (-1, 1), (1, -1)], ![some (0, 0), none, none], ![.none, .goto (-1, 2), .none], fun _ => false⟩, .mv 1),
     (⟨![(-1, 0), (-1, 1), (1, -1)], ![some (0, 0), some (-1, 2), none], ![.none, .none, .none], fun _ => false⟩, .junk 0),
     (⟨![(-1, 0), (-1, 1), (1, -1)], ![some (0, 0), some (-1, 2), none], ![.junk, .none, .none], fun _ => false⟩, .junk 1),
     (⟨![(-1, 0), (-1, 1), (1, -1)], ![some (0, 0), some (-1, 2), none], ![.junk, .junk, .none], fun _ => false⟩, .mv 0),
     (⟨![(0, 0), (-1, 1), (1, -1)], ![none, some (-1, 2), none], ![.none, .junk, .none], fun _ => false⟩, .mv 1),
     (⟨![(0, 0), (-1, 2), (1, -1)], ![none, none, none], ![.none, .none, .none], fun _ => false⟩, .lk 0 1024 (some 2)),
     (⟨![(0, 0), (-1, 2), (1, -1)], ![none, none, none], ![.goto (-1, 1), .none, .none], fun _ => false⟩, .lk 2 16 (some 1)),
     (⟨![(0, 0), (-1, 2), (1, -1)], ![none, none, none], ![.goto (-1, 1), .none, .goto (1, 0)], fun _ => false⟩, .mv 0),
     (⟨![(0, 0), (-1, 2), (1, -1)], ![some (-1, 1), none, none], ![.none, .none, .goto (1, 0)], fun _ => false⟩, .mv 2),
     (⟨![(0, 0), (-1, 2), (1, -1)], ![some (-1, 1), none, some (1, 0)], ![.none, .none, .none], fun _ => false⟩, .junk 0),
     (⟨![(0, 0), (-1, 2), (1, -1)], ![some (-1, 1), none, some (1, 0)], ![.junk, .none, .none], fun _ => false⟩, .junk 2),
     (⟨![(0, 0), (-1, 2), (1, -1)], ![some (-1, 1), none, some (1, 0)], ![.junk, .none, .junk], fun _ => false⟩, .mv 0),
     (⟨![(-1, 1), (-1, 2), (1, -1)], ![none, none, some (1, 0)], ![.none, .none, .junk], fun _ => false⟩, .mv 2),
     (⟨![(-1, 1), (-1, 2), (1, 0)], ![none, none, none], ![.none, .none, .none], fun _ => false⟩, .lk 0 4 (some 0)),
     (⟨![(-1, 1), (-1, 2), (1, 0)], ![none, none, none], ![.goto (0, 1), .none, .none], fun _ => false⟩, .lk 1 256 (some 1))]
    2 (0, 1)
    [(0, 4, some 0), (0, 1024, some 2), (1, 256, some 1), (2, 16, some 1)]

theorem p17_ok : p17.Ok := by decide +kernel

/-- A loop of three particles; the start is not connected. -/
def p18 : Cert 3 := mkCert
    (⟨![(0, 0), (0, -1), (1, -3)], ![none, none, none], ![.none, .none, .none], fun _ => false⟩, .lk 0 256 (some 3))
    [(⟨![(0, 0), (0, -1), (1, -3)], ![none, none, none], ![.goto (-1, 0), .none, .none], fun _ => false⟩, .lk 1 4 (some 4)),
     (⟨![(0, 0), (0, -1), (1, -3)], ![none, none, none], ![.goto (-1, 0), .goto (0, -2), .none], fun _ => false⟩, .mv 0),
     (⟨![(0, 0), (0, -1), (1, -3)], ![some (-1, 0), none, none], ![.none, .goto (0, -2), .none], fun _ => false⟩, .mv 1),
     (⟨![(0, 0), (0, -1), (1, -3)], ![some (-1, 0), some (0, -2), none], ![.none, .none, .none], fun _ => false⟩, .junk 0),
     (⟨![(0, 0), (0, -1), (1, -3)], ![some (-1, 0), some (0, -2), none], ![.junk, .none, .none], fun _ => false⟩, .junk 1),
     (⟨![(0, 0), (0, -1), (1, -3)], ![some (-1, 0), some (0, -2), none], ![.junk, .junk, .none], fun _ => false⟩, .mv 0),
     (⟨![(-1, 0), (0, -1), (1, -3)], ![none, some (0, -2), none], ![.none, .junk, .none], fun _ => false⟩, .mv 1),
     (⟨![(-1, 0), (0, -2), (1, -3)], ![none, none, none], ![.none, .none, .none], fun _ => false⟩, .lk 1 1024 (some 2)),
     (⟨![(-1, 0), (0, -2), (1, -3)], ![none, none, none], ![.none, .goto (-1, -1), .none], fun _ => false⟩, .lk 2 16 (some 3)),
     (⟨![(-1, 0), (0, -2), (1, -3)], ![none, none, none], ![.none, .goto (-1, -1), .goto (0, -3)], fun _ => false⟩, .mv 1),
     (⟨![(-1, 0), (0, -2), (1, -3)], ![none, some (-1, -1), none], ![.none, .none, .goto (0, -3)], fun _ => false⟩, .mv 2),
     (⟨![(-1, 0), (0, -2), (1, -3)], ![none, some (-1, -1), some (0, -3)], ![.none, .none, .none], fun _ => false⟩, .junk 1),
     (⟨![(-1, 0), (0, -2), (1, -3)], ![none, some (-1, -1), some (0, -3)], ![.none, .junk, .none], fun _ => false⟩, .junk 2),
     (⟨![(-1, 0), (0, -2), (1, -3)], ![none, some (-1, -1), some (0, -3)], ![.none, .junk, .junk], fun _ => false⟩, .mv 1),
     (⟨![(-1, 0), (-1, -1), (1, -3)], ![none, none, some (0, -3)], ![.none, .none, .junk], fun _ => false⟩, .mv 2),
     (⟨![(-1, 0), (-1, -1), (0, -3)], ![none, none, none], ![.none, .none, .none], fun _ => false⟩, .lk 0 256 (some 3)),
     (⟨![(-1, 0), (-1, -1), (0, -3)], ![none, none, none], ![.goto (-2, 0), .none, .none], fun _ => false⟩, .lk 1 4 (some 4))]
    2 (-1, 0)
    [(0, 256, some 3), (1, 4, some 4), (1, 1024, some 2), (2, 16, some 3)]

theorem p18_ok : p18.Ok := by decide +kernel

/-- All loops of the case trees. -/
def bankAll : List Ref :=
  [⟨_, p0, p0_ok⟩, ⟨_, p1, p1_ok⟩, ⟨_, p2, p2_ok⟩, ⟨_, p3, p3_ok⟩, ⟨_, p4, p4_ok⟩, ⟨_, p5, p5_ok⟩, ⟨_, p6, p6_ok⟩, ⟨_, p7, p7_ok⟩, ⟨_, p8, p8_ok⟩, ⟨_, p9, p9_ok⟩, ⟨_, p10, p10_ok⟩, ⟨_, p11, p11_ok⟩, ⟨_, p12, p12_ok⟩, ⟨_, p13, p13_ok⟩, ⟨_, p14, p14_ok⟩, ⟨_, p15, p15_ok⟩, ⟨_, p16, p16_ok⟩, ⟨_, p17, p17_ok⟩, ⟨_, p18, p18_ok⟩]

/-- The cases of a program that moves toward its only neighbour. -/
def treeToward : Tree :=
  (.ask 64
    (.leaf 2 [0, 0])
    (.ask 1024
      (.leaf 1 [2, 1])
      (.ask 4
        (.leaf 1 [8, 1])
        (.ask 256
          (.leaf 9 [1, 1])
          (.leaf 2 [0, 5])
          (.leaf 9 [1, 0])
          (.leaf 1 [11, 1])
          (.leaf 7 [2, 4])
          (.leaf 1 [3, 1])
          (.leaf 0 [1, 4]))
        (.leaf 1 [0, 1])
        (.leaf 7 [6, 2])
        (.leaf 2 [0, 2])
        (.leaf 10 [3, 4, 3])
        (.leaf 0 [4, 1]))
      (.leaf 2 [0, 4])
      (.leaf 7 [0, 8])
      (.leaf 1 [6, 1])
      (.ask 256
        (.leaf 9 [2, 1])
        (.leaf 2 [0, 5])
        (.leaf 7 [1, 7])
        (.leaf 1 [11, 1])
        (.leaf 7 [2, 6])
        (.leaf 1 [3, 1])
        (.leaf 0 [1, 4]))
      (.leaf 0 [0, 3]))
    (.ask 256
      (.leaf 1 [10, 8])
      (.leaf 2 [0, 5])
      (.leaf 1 [10, 0])
      (.leaf 6 [2, 9])
      (.leaf 14 [0, 0])
      (.leaf 8 [3, 5])
      (.leaf 0 [1, 4]))
    (.ask 16
      (.leaf 7 [3, 11])
      (.ask 1024
        (.leaf 6 [11, 0])
        (.leaf 1 [9, 9])
        (.leaf 2 [0, 4])
        (.leaf 1 [9, 5])
        (.leaf 16 [0, 8])
        (.leaf 14 [1, 1])
        (.leaf 0 [0, 3]))
      (.ask 4
        (.leaf 6 [5, 6])
        (.ask 12
          (.leaf 12 [3, 10])
          (.leaf 3 [0, 3])
          (.ask 1024
            (.leaf 6 [11, 0])
            (.ask 256
              (.leaf 7 [9, 5])
              (.leaf 2 [0, 5])
              (.leaf 9 [0, 0])
              (.leaf 1 [11, 9])
              (.leaf 7 [10, 4])
              (.leaf 1 [3, 9])
              (.leaf 0 [1, 4]))
            (.leaf 2 [0, 4])
            (.leaf 7 [0, 8])
            (.leaf 6 [1, 10])
            (.leaf 12 [11, 2])
            (.leaf 0 [0, 3]))
          (.leaf 13 [9, 5])
          (.leaf 5 [1, 0])
          (.leaf 13 [1, 7])
          (.leaf 4 [0, 2]))
        (.ask 256
          (.leaf 1 [0, 8])
          (.leaf 2 [0, 5])
          (.leaf 1 [0, 0])
          (.leaf 6 [2, 9])
          (.leaf 14 [10, 10])
          (.leaf 6 [10, 1])
          (.leaf 0 [1, 4]))
        (.leaf 7 [6, 2])
        (.leaf 2 [0, 2])
        (.leaf 7 [4, 10])
        (.leaf 0 [4, 1]))
      (.leaf 6 [8, 3])
      (.ask 256
        (.leaf 7 [9, 5])
        (.leaf 2 [0, 5])
        (.leaf 10 [2, 1, 0])
        (.leaf 1 [11, 6])
        (.ask 4
          (.leaf 1 [8, 6])
          (.leaf 7 [7, 1])
          (.leaf 1 [0, 6])
          (.leaf 7 [6, 2])
          (.leaf 2 [0, 2])
          (.leaf 9 [4, 3])
          (.leaf 0 [4, 1]))
        (.leaf 1 [3, 6])
        (.leaf 0 [1, 4]))
      (.leaf 2 [0, 1])
      (.leaf 0 [3, 0]))
    (.ask 16
      (.leaf 1 [4, 2])
      (.leaf 8 [4, 0])
      (.leaf 14 [6, 6])
      (.leaf 6 [8, 3])
      (.leaf 1 [4, 6])
      (.leaf 2 [0, 1])
      (.leaf 0 [3, 0]))
    (.ask 4
      (.leaf 1 [8, 7])
      (.ask 16
        (.leaf 9 [1, 2])
        (.leaf 1 [9, 7])
        (.leaf 7 [8, 0])
        (.leaf 1 [5, 7])
        (.leaf 7 [7, 1])
        (.leaf 2 [0, 1])
        (.leaf 0 [3, 0]))
      (.leaf 1 [0, 7])
      (.leaf 7 [6, 2])
      (.leaf 2 [0, 2])
      (.ask 1024
        (.leaf 1 [2, 3])
        (.leaf 10 [5, 4, 3])
        (.leaf 2 [0, 4])
        (.leaf 7 [0, 8])
        (.leaf 1 [6, 3])
        (.ask 16
          (.leaf 9 [2, 2])
          (.leaf 1 [9, 3])
          (.leaf 7 [4, 0])
          (.leaf 1 [5, 3])
          (.leaf 9 [2, 3])
          (.leaf 2 [0, 1])
          (.leaf 0 [3, 0]))
        (.leaf 0 [0, 3]))
      (.leaf 0 [4, 1]))
    (.leaf 0 [2, 5]))

/-- The cases of a program that steps sideways next to its only neighbour. -/
def treeSide : Tree :=
  (.ask 1024
    (.ask 256
      (.leaf 1 [1, 8])
      (.leaf 11 [2, 9])
      (.leaf 1 [1, 0])
      (.leaf 8 [2, 4])
      (.leaf 6 [6, 5])
      (.ask 64
        (.leaf 11 [2, 8])
        (.leaf 1 [1, 1])
        (.leaf 8 [3, 5])
        (.leaf 6 [11, 0])
        (.ask 16
          (.leaf 1 [1, 2])
          (.leaf 8 [4, 0])
          (.leaf 6 [10, 1])
          (.leaf 15 [8, 0])
          (.leaf 1 [1, 6])
          (.leaf 11 [2, 7])
          (.leaf 0 [3, 0]))
        (.leaf 1 [1, 7])
        (.leaf 0 [2, 5]))
      (.leaf 0 [1, 4]))
    (.leaf 1 [1, 9])
    (.ask 4
      (.leaf 17 [0, 5, 1])
      (.leaf 2 [5, 4])
      (.leaf 11 [1, 10])
      (.leaf 1 [1, 11])
      (.leaf 18 [10, 0, 2])
      (.leaf 1 [1, 3])
      (.leaf 0 [4, 1]))
    (.leaf 1 [1, 5])
    (.leaf 8 [1, 3])
    (.ask 64
      (.leaf 2 [1, 0])
      (.leaf 1 [1, 1])
      (.leaf 6 [3, 8])
      (.leaf 14 [9, 9])
      (.ask 16
        (.leaf 1 [1, 2])
        (.leaf 8 [4, 0])
        (.leaf 16 [1, 0])
        (.ask 4
          (.leaf 8 [5, 1])
          (.leaf 6 [9, 2])
          (.leaf 6 [7, 4])
          (.leaf 1 [1, 11])
          (.leaf 2 [1, 2])
          (.leaf 1 [1, 3])
          (.leaf 0 [4, 1]))
        (.leaf 1 [1, 6])
        (.leaf 2 [1, 1])
        (.leaf 0 [3, 0]))
      (.leaf 1 [1, 7])
      (.leaf 0 [2, 5]))
    (.leaf 0 [0, 3]))

/-- A program that stays next to its only neighbour. -/
def treeStay : Tree := .leaf 0 [5, 2]

theorem treeToward_ok : treeToward.ok bankAll [(1, some 0)] = true := by decide +kernel

theorem treeSide_ok : treeSide.ok bankAll [(1, some 1)] = true := by decide +kernel

theorem treeStay_ok : treeStay.ok bankAll [(1, none)] = true := by decide +kernel

theorem bankAll_small : ∀ r ∈ bankAll, r.n ≤ 3 := by decide

/-! ## What every solving program does next to one neighbour -/

/-- The view with one contracted neighbour, in direction `e`. -/
def oneView (e : ZMod 6) : View := mkLook fun d => if d = e then 1 else 0

/-- **Next to one contracted neighbour a solving program turns away**: if `P` scatters every
admitted start with at most three particles, then with one contracted neighbour in direction `e` it
expands in direction `e + 2`, `e + 3` or `e + 4`. The starts used are contracted; those with three
particles need not be connected. -/
theorem turns_away (P : Program)
    (h : ∀ w, model_event_driven.admits P w → w.n ≤ 3 → model_event_driven.Solves P w)
    (e : ZMod 6) :
    P (oneView e) = .expand (e + 2) ∨ P (oneView e) = .expand (e + 3) ∨
      P (oneView e) = .expand (e + 4) := by
  have no : ¬ Defeated bankAll P := by
    rintro ⟨r, hr, h1, h2⟩
    exact h2 (h _ h1 (bankAll_small r hr))
  have hv : ∀ σ : LocalOrientation, σ.toGlobal 0 = e →
      mkLook (Look.map σ (code 1)) = oneView e := by
    intro σ hσ
    have h1 : ∀ d : ZMod 6, code 1 d = if d = 0 then 1 else 0 := by decide
    unfold oneView
    congr 1
    funext d
    unfold Look.map
    rw [h1]
    refine ite_congr (propext ⟨fun hd => ?_, fun hd => ?_⟩) (fun _ => rfl) (fun _ => rfl)
    · rw [← hσ, ← hd, inv_right]
    · rw [hd, ← hσ, inv_left]
  have one : ∀ (t : Tree) (σ : LocalOrientation) (a : Option (ZMod 6)), σ.toGlobal 0 = e →
      t.ok bankAll [(1, a)] = true → P (oneView e) ≠ act (a.map σ.toGlobal) := by
    intro t σ a hσ ht hP
    refine no (t.sound (σ := σ) _ ht ?_)
    intro y hy
    obtain rfl := List.mem_singleton.1 hy
    unfold Fact
    rw [hv σ hσ]; exact hP
  obtain ⟨x, hx⟩ := act_surj (P (oneView e))
  cases x with
  | none => exact absurd hx (one treeStay ⟨e, false⟩ none (by simp [LocalOrientation.toGlobal])
      treeStay_ok)
  | some m =>
    have hm : ∀ m : ZMod 6, m = 0 ∨ m = 1 ∨ m = -1 ∨ m = 2 ∨ m = 3 ∨ m = 4 := by decide
    rcases hm (m - e) with h0 | h0 | h0 | h0 | h0 | h0
    · obtain ⟨σ, s1, s2⟩ := frame 0 0 e m (by left; rw [h0]; decide)
      exact absurd (hx.trans (by rw [Option.map_some, s2]))
        (one treeToward σ (some 0) s1 treeToward_ok)
    · obtain ⟨σ, s1, s2⟩ := frame 0 1 e m (by left; rw [h0]; decide)
      exact absurd (hx.trans (by rw [Option.map_some, s2]))
        (one treeSide σ (some 1) s1 treeSide_ok)
    · obtain ⟨σ, s1, s2⟩ := frame 0 1 e m (by right; rw [h0]; decide)
      exact absurd (hx.trans (by rw [Option.map_some, s2]))
        (one treeSide σ (some 1) s1 treeSide_ok)
    · exact Or.inl (by rw [hx, ← sub_add_cancel m e, h0, add_comm]; rfl)
    · exact Or.inr (Or.inl (by rw [hx, ← sub_add_cancel m e, h0, add_comm]; rfl))
    · exact Or.inr (Or.inr (by rw [hx, ← sub_add_cancel m e, h0, add_comm]; rfl))

/-! ## Pinned-cannon and rotation-equivariant impossibility -/

/-- Computable one-step transition for `simCert`. -/
def simStep {n : ℕ} (s : CSt n) (e : CEv n) : CSt n :=
  match e with
  | .junk i =>
      ⟨s.pos, s.tl, fun j => if j = i then .junk else s.pd j, s.ow⟩
  | .lk i _ r =>
      let h : Hold := match r with
        | none => .stay
        | some d => .goto (s.pos i + dirVec d)
      ⟨s.pos, s.tl, fun j => if j = i then h else s.pd j, s.ow⟩
  | .mv i =>
      let pos' : Fin n → Node := fun j =>
        if j = i then
          match s.tl i with
          | some y => if ∃ k : Fin n, s.pos k = y then s.pos i else y
          | none => s.pos i
        else s.pos j
      let tl' : Fin n → Option Node := fun j =>
        if j = i then
          match s.tl i with
          | some y => if ∃ k : Fin n, s.pos k = y then some y else none
          | none =>
            match s.pd i with
            | .goto y => if s.Edge (s.pos i) y then none else some y
            | _ => none
        else s.tl j
      ⟨pos', tl', fun j => if j = i then .none else s.pd j, s.ow⟩

/-- Build the list of `(state, event)` pairs by simulating `evs` from `init`. -/
def simTrace {n : ℕ} (s : CSt n) : List (CEv n) → List (CSt n × CEv n)
  | [] => []
  | e :: es => (s, e) :: simTrace (simStep s e) es

/-- Build a `Cert n` from initial positions and an event list. -/
def simCert {n : ℕ} [NeZero n] (init : Fin n → Node) (evs : List (CEv n)) (K : ℕ) (v : Node)
    (ent : List (Fin n × ℕ × Option (ZMod 6))) : Cert n :=
  let s0 : CSt n := ⟨init, fun _ => none, fun _ => .none, fun _ => false⟩
  match simTrace s0 evs with
  | [] => ⟨fun _ => s0, fun _ => .mv ⟨0, NeZero.pos n⟩, 0, K, v, ent⟩
  | a :: l => mkCert a l K v ent

/-- A single-neighbour view with symbol `s` in direction `e`. -/
def singleView (s : Fin 4) (e : ZMod 6) : View :=
  mkLook fun d => if d = e then s else 0

/-- The view with one neighbour expanded away from the particle, in direction `e`. -/
def twoView (e : ZMod 6) : View := singleView 2 e

/-- The view with one neighbour expanded toward the particle, in direction `e`. -/
def threeView (e : ZMod 6) : View := singleView 3 e

theorem oneView_eq_singleView (e : ZMod 6) : oneView e = singleView 1 e := rfl

/-- Decode a single-neighbour view code `c = s * 4 ^ d` (`s ∈ {1,2,3}`, `d : ZMod 6`). -/
def singleDecode.go (c : ℕ) : List (Fin 4 × ZMod 6) → Option (Fin 4 × ZMod 6)
  | [] => none
  | (s, d) :: rest => if c = s.val * 4 ^ (ZMod.val d) then some (s, d) else go c rest

def singleDecodeList : List (Fin 4 × ZMod 6) :=
  [(1,0),(1,1),(1,2),(1,3),(1,4),(1,5),
   (2,0),(2,1),(2,2),(2,3),(2,4),(2,5),
   (3,0),(3,1),(3,2),(3,3),(3,4),(3,5)]

def singleDecode (c : ℕ) : Option (Fin 4 × ZMod 6) :=
  singleDecode.go c singleDecodeList

theorem singleDecode_go_spec {c : ℕ} {l : List (Fin 4 × ZMod 6)} {p : Fin 4 × ZMod 6}
    (h : singleDecode.go c l = some p) :
    p ∈ l ∧ c = p.1.val * 4 ^ (ZMod.val p.2) := by
  induction l with
  | nil => simp [singleDecode.go] at h
  | cons hd tl ih =>
    unfold singleDecode.go at h
    split_ifs at h with hc
    · cases h; exact ⟨List.mem_cons_self, hc⟩
    · obtain ⟨hm, he⟩ := ih h; exact ⟨List.mem_cons_of_mem _ hm, he⟩

theorem singleDecode_ne_zero {c : ℕ} {s : Fin 4} {d : ZMod 6}
    (h : singleDecode c = some (s, d)) : s ≠ 0 := by
  have hm := (singleDecode_go_spec h).1
  have : ∀ p ∈ singleDecodeList, p.1 ≠ 0 := by decide
  exact this (s, d) hm

theorem code_of_singleDecode {c : ℕ} {s : Fin 4} {d : ZMod 6}
    (h : singleDecode c = some (s, d)) :
    code c = fun x => if x = d then s else 0 := by
  have hc := (singleDecode_go_spec h).2
  subst hc
  funext x
  have : ∀ (s : Fin 4) (d x : ZMod 6), code (s.val * 4 ^ (ZMod.val d)) x = if x = d then s else 0 := by
    decide
  exact this s d x

theorem map_singleDecode {c : ℕ} {s : Fin 4} {d : ZMod 6} (τ : LocalOrientation)
    (h : singleDecode c = some (s, d)) :
    mkLook (Look.map τ (code c)) = singleView s (τ.toGlobal d) := by
  rw [code_of_singleDecode h]
  unfold singleView
  congr 1
  funext x
  unfold Look.map
  refine ite_congr (propext ⟨fun hx => ?_, fun hx => ?_⟩) (fun _ => rfl) (fun _ => rfl)
  · rw [← hx, inv_right]
  · rw [hx, inv_left]

/-- Check that every entry in `ent` matches a rotation-equivariant program on the three 1-neighbour
views, with relative answers `a1`, `a3`, `a2` and per-particle frames `τ`. -/
def rotEntOk {n : ℕ} (a1 : ZMod 6) (a3 a2 : Option (ZMod 6))
    (τ : Fin n → LocalOrientation) (ent : List (Fin n × ℕ × Option (ZMod 6))) : Bool :=
  ent.all fun x =>
    match singleDecode x.2.1 with
    | none => false
    | some (s, d) =>
      let e := (τ x.1).toGlobal d
      let exp : Option (ZMod 6) :=
        if s = 1 then some (e + a1)
        else if s = 2 then a2.map (e + ·)
        else if s = 3 then a3.map (e + ·)
        else none
      decide (x.2.2.map (τ x.1).toGlobal = exp)

theorem rotEntOk_sound {n : ℕ} {P : Program} {a1 : ZMod 6} {a3 a2 : Option (ZMod 6)}
    {τ : Fin n → LocalOrientation} {ent : List (Fin n × ℕ × Option (ZMod 6))}
    (h1 : ∀ e, P (oneView e) = .expand (e + a1))
    (h3 : ∀ e, P (threeView e) = act (a3.map (e + ·)))
    (h2 : ∀ e, P (twoView e) = act (a2.map (e + ·)))
    (hok : rotEntOk a1 a3 a2 τ ent = true) :
    ∀ x ∈ ent, Answers P τ x := by
  intro x hx
  have hmem := (List.all_eq_true.1 hok) x hx
  unfold Answers
  cases hdec : singleDecode x.2.1 with
  | none => simp [hdec] at hmem
  | some p =>
    rcases p with ⟨s, d⟩
    have hs0 := singleDecode_ne_zero hdec
    rw [map_singleDecode (τ x.1) hdec]
    simp only [hdec, decide_eq_true_eq] at hmem
    fin_cases s
    · exact absurd rfl hs0
    · change x.2.2.map (τ x.1).toGlobal = some ((τ x.1).toGlobal d + a1) at hmem
      rw [hmem]; exact h1 _
    · change x.2.2.map (τ x.1).toGlobal = a2.map ((τ x.1).toGlobal d + ·) at hmem
      rw [hmem]; exact h2 _
    · change x.2.2.map (τ x.1).toGlobal = a3.map ((τ x.1).toGlobal d + ·) at hmem
      rw [hmem]; exact h3 _

/-- Frame assignment from a boolean reflection array and a global flip. -/
def reflFrames {n : ℕ} (flip : Bool) (r : Fin n → Bool) : Fin n → LocalOrientation :=
  fun i => ⟨0, Bool.xor flip (r i)⟩

/-! ## Generated certificates -/
def cTri3 : Cert 3 := simCert ![(-1, 0), (0, 0), (-1, 2)] [.lk 0 1 (some 2), .lk 1 64 (some 1), .mv 0, .mv 1, .junk 0, .junk 1, .mv 0, .mv 1, .lk 1 16 (some 4), .lk 2 1024 (some 3), .mv 1, .mv 2, .junk 1, .junk 2, .mv 1, .mv 2, .lk 0 4 (some 5), .lk 2 256 (some 0), .mv 2, .mv 0, .junk 0, .junk 2, .mv 2, .mv 0] 0 (0, 0) [(0, 1, some 2), (1, 64, some 1), (1, 16, some 4), (2, 1024, some 3), (0, 4, some 5), (2, 256, some 0)]
def cTri3_refl : Fin 3 → Bool := ![false, false, false]
def cDead_2_0 : Cert 4 := simCert ![(0, -1), (1, -2), (-1, 1), (-2, 1)] [.lk 0 1024 (some 1), .lk 1 16 (some 4), .lk 2 64 (some 5), .lk 3 1 (some 2), .mv 1, .mv 3, .mv 2, .junk 1, .junk 2, .junk 3, .mv 1, .mv 3, .mv 2, .mv 0, .junk 0, .lk 2 768 (some 4), .mv 0, .mv 2] 14 (0, 0) [(0, 1024, some 1), (1, 16, some 4), (2, 64, some 5), (3, 1, some 2), (2, 768, some 4)]
def cDead_2_0_refl : Fin 4 → Bool := ![false, false, false, false]
def cDead_2_6 : Cert 4 := simCert ![(0, -1), (1, -2), (-1, 1), (-2, 1)] [.lk 0 1024 (some 1), .lk 1 16 (some 4), .lk 2 64 (some 5), .lk 3 1 (some 2), .mv 1, .mv 3, .mv 2, .junk 1, .junk 2, .junk 3, .mv 1, .mv 3, .mv 2, .mv 0, .junk 0, .lk 2 768 none, .mv 0, .mv 2] 14 (0, 0) [(0, 1024, some 1), (1, 16, some 4), (2, 64, some 5), (3, 1, some 2), (2, 768, none)]
def cDead_2_6_refl : Fin 4 → Bool := ![false, false, false, false]
def cDead_3_0 : Cert 4 := simCert ![(0, -1), (0, -2), (-1, 1), (-2, 2)] [.lk 0 256 (some 1), .lk 1 4 (some 4), .lk 2 16 (some 5), .lk 3 1024 (some 2), .mv 1, .mv 3, .mv 2, .junk 1, .junk 2, .junk 3, .mv 1, .mv 3, .mv 2, .mv 0, .junk 0, .lk 2 768 (some 4), .mv 0, .mv 2] 14 (0, 0) [(0, 256, some 1), (1, 4, some 4), (2, 16, some 5), (3, 1024, some 2), (2, 768, some 4)]
def cDead_3_0_refl : Fin 4 → Bool := ![false, false, false, false]
def cDead_3_6 : Cert 4 := simCert ![(0, -1), (0, -2), (-1, 1), (-2, 2)] [.lk 0 256 (some 1), .lk 1 4 (some 4), .lk 2 16 (some 5), .lk 3 1024 (some 2), .mv 1, .mv 3, .mv 2, .junk 1, .junk 2, .junk 3, .mv 1, .mv 3, .mv 2, .mv 0, .junk 0, .lk 2 768 none, .mv 0, .mv 2] 14 (0, 0) [(0, 256, some 1), (1, 4, some 4), (2, 16, some 5), (3, 1024, some 2), (2, 768, none)]
def cDead_3_6_refl : Fin 4 → Bool := ![false, false, false, false]
def cPP_2_2 : Cert 6 := simCert ![(0, -1), (1, -2), (1, 1), (0, 2), (-1, 1), (-2, 1)] [.lk 0 1024 (some 1), .lk 1 16 (some 4), .lk 2 16 (some 4), .lk 3 1024 (some 1), .lk 4 64 (some 5), .lk 5 1 (some 2), .mv 1, .mv 3, .mv 5, .mv 4, .junk 1, .junk 3, .junk 4, .junk 5, .mv 1, .mv 3, .mv 5, .mv 4, .mv 0, .junk 0, .lk 4 768 (some 0), .mv 4, .junk 4, .mv 4, .mv 2, .junk 2, .lk 4 12 (some 3), .mv 2, .mv 4, .junk 4, .mv 4, .lk 4 768 (some 0), .mv 0, .mv 4, .junk 0, .junk 4, .mv 4] 25 (0, 0) [(0, 1024, some 1), (1, 16, some 4), (2, 16, some 4), (3, 1024, some 1), (4, 64, some 5), (5, 1, some 2), (4, 768, some 0), (4, 12, some 3)]
def cPP_2_2_refl : Fin 6 → Bool := ![false, false, false, false, false, false]
def cPP_2_3 : Cert 6 := simCert ![(-1, 0), (-1, -1), (2, 0), (2, 1), (0, 1), (-1, 2)] [.lk 0 256 (some 0), .lk 1 4 (some 3), .lk 2 4 (some 3), .lk 3 256 (some 0), .lk 4 16 (some 4), .lk 5 1024 (some 1), .mv 1, .mv 3, .mv 5, .mv 4, .junk 1, .junk 3, .junk 4, .junk 5, .mv 1, .mv 3, .mv 5, .mv 4, .mv 0, .junk 0, .lk 4 192 (some 0), .mv 4, .junk 4, .mv 4, .mv 2, .junk 2, .lk 4 3 (some 3), .mv 2, .mv 4, .junk 4, .mv 4, .lk 4 192 (some 0), .mv 0, .mv 4, .junk 0, .junk 4, .mv 4] 25 (0, 0) [(0, 256, some 0), (1, 4, some 3), (2, 4, some 3), (3, 256, some 0), (4, 16, some 4), (5, 1024, some 1), (4, 192, some 0), (4, 3, some 3)]
def cPP_2_3_refl : Fin 6 → Bool := ![false, false, false, false, false, false]
def cPP_2_4 : Cert 6 := simCert ![(-1, 1), (-2, 1), (2, -1), (3, -1), (0, -1), (1, -2)] [.lk 0 64 (some 5), .lk 1 1 (some 2), .lk 2 1 (some 2), .lk 3 64 (some 5), .lk 4 1024 (some 1), .lk 5 16 (some 4), .mv 1, .mv 3, .mv 5, .mv 4, .junk 1, .junk 3, .junk 4, .junk 5, .mv 1, .mv 3, .mv 5, .mv 4, .mv 0, .junk 0, .lk 4 48 (some 0), .mv 4, .junk 4, .mv 4, .mv 2, .junk 2, .lk 4 3072 (some 3), .mv 2, .mv 4, .junk 4, .mv 4, .lk 4 48 (some 0), .mv 0, .mv 4, .junk 0, .junk 4, .mv 4] 25 (0, 0) [(0, 64, some 5), (1, 1, some 2), (2, 1, some 2), (3, 64, some 5), (4, 1024, some 1), (5, 16, some 4), (4, 48, some 0), (4, 3072, some 3)]
def cPP_2_4_refl : Fin 6 → Bool := ![false, false, false, false, false, false]
def cPP_3_2 : Cert 6 := simCert ![(0, -1), (0, -2), (1, 1), (1, 2), (-1, 1), (-2, 2)] [.lk 0 256 (some 1), .lk 1 4 (some 4), .lk 2 4 (some 4), .lk 3 256 (some 1), .lk 4 16 (some 5), .lk 5 1024 (some 2), .mv 1, .mv 3, .mv 5, .mv 4, .junk 1, .junk 3, .junk 4, .junk 5, .mv 1, .mv 3, .mv 5, .mv 4, .mv 0, .junk 0, .lk 4 768 (some 0), .mv 4, .junk 4, .mv 4, .mv 2, .junk 2, .lk 4 12 (some 3), .mv 2, .mv 4, .junk 4, .mv 4, .lk 4 768 (some 0), .mv 0, .mv 4, .junk 0, .junk 4, .mv 4] 25 (0, 0) [(0, 256, some 1), (1, 4, some 4), (2, 4, some 4), (3, 256, some 1), (4, 16, some 5), (5, 1024, some 2), (4, 768, some 0), (4, 12, some 3)]
def cPP_3_2_refl : Fin 6 → Bool := ![false, false, false, false, false, false]
def cPP_3_3 : Cert 6 := simCert ![(-1, 0), (-2, 0), (2, 0), (3, 0), (0, 1), (0, 2)] [.lk 0 64 (some 0), .lk 1 1 (some 3), .lk 2 1 (some 3), .lk 3 64 (some 0), .lk 4 4 (some 4), .lk 5 256 (some 1), .mv 1, .mv 3, .mv 5, .mv 4, .junk 1, .junk 3, .junk 4, .junk 5, .mv 1, .mv 3, .mv 5, .mv 4, .mv 0, .junk 0, .lk 4 192 (some 0), .mv 4, .junk 4, .mv 4, .mv 2, .junk 2, .lk 4 3 (some 3), .mv 2, .mv 4, .junk 4, .mv 4, .lk 4 192 (some 0), .mv 0, .mv 4, .junk 0, .junk 4, .mv 4] 25 (0, 0) [(0, 64, some 0), (1, 1, some 3), (2, 1, some 3), (3, 64, some 0), (4, 4, some 4), (5, 256, some 1), (4, 192, some 0), (4, 3, some 3)]
def cPP_3_3_refl : Fin 6 → Bool := ![false, false, false, false, false, false]
def cPP_3_4 : Cert 6 := simCert ![(-1, 1), (-2, 2), (2, -1), (3, -2), (0, -1), (0, -2)] [.lk 0 16 (some 5), .lk 1 1024 (some 2), .lk 2 1024 (some 2), .lk 3 16 (some 5), .lk 4 256 (some 1), .lk 5 4 (some 4), .mv 1, .mv 3, .mv 5, .mv 4, .junk 1, .junk 3, .junk 4, .junk 5, .mv 1, .mv 3, .mv 5, .mv 4, .mv 0, .junk 0, .lk 4 48 (some 0), .mv 4, .junk 4, .mv 4, .mv 2, .junk 2, .lk 4 3072 (some 3), .mv 2, .mv 4, .junk 4, .mv 4, .lk 4 48 (some 0), .mv 0, .mv 4, .junk 0, .junk 4, .mv 4] 25 (0, 0) [(0, 16, some 5), (1, 1024, some 2), (2, 1024, some 2), (3, 16, some 5), (4, 256, some 1), (5, 4, some 4), (4, 48, some 0), (4, 3072, some 3)]
def cPP_3_4_refl : Fin 6 → Bool := ![false, false, false, false, false, false]
def cA2_2_0 : Cert 4 := simCert ![(0, -1), (1, -2), (-1, 1), (-2, 1)] [.lk 0 1024 (some 1), .lk 1 16 (some 4), .lk 2 64 (some 5), .lk 3 1 (some 2), .mv 1, .mv 3, .mv 2, .junk 1, .junk 2, .junk 3, .mv 1, .mv 3, .mv 2, .mv 0, .junk 0, .lk 2 768 (some 5), .mv 2, .junk 2, .mv 2, .lk 2 128 (some 3), .mv 2, .mv 0, .junk 2, .lk 0 2048 (some 5), .mv 0, .mv 2, .junk 0, .lk 2 8 (some 1), .mv 2, .mv 0, .junk 2, .lk 0 128 (some 3), .mv 0, .mv 2, .junk 0, .lk 2 2048 (some 5), .mv 2, .mv 0, .junk 2, .lk 0 8 (some 1), .mv 0, .mv 2, .junk 0] 19 (0, 0) [(0, 1024, some 1), (1, 16, some 4), (2, 64, some 5), (3, 1, some 2), (2, 768, some 5), (2, 128, some 3), (0, 2048, some 5), (2, 8, some 1), (0, 128, some 3), (2, 2048, some 5), (0, 8, some 1)]
def cA2_2_0_refl : Fin 4 → Bool := ![false, false, false, false]
def cA2_2_1 : Cert 6 := simCert ![(0, -1), (1, -2), (-1, -3), (-2, -2), (1, 0), (1, 1)] [.lk 0 1024 (some 1), .lk 1 16 (some 4), .lk 2 16 (some 0), .lk 3 1024 (some 3), .lk 4 4 (some 3), .lk 5 256 (some 0), .mv 1, .mv 2, .mv 3, .mv 5, .junk 1, .junk 2, .junk 3, .junk 5, .mv 1, .mv 2, .mv 3, .mv 5, .lk 1 64 (some 5), .lk 2 1 (some 4), .mv 1, .mv 2, .mv 4, .junk 1, .junk 2, .junk 4, .mv 1, .mv 2, .mv 4, .mv 0, .junk 0, .lk 4 768 (some 5), .mv 0, .mv 4, .junk 4, .mv 4, .lk 4 128 (some 4), .mv 4, .junk 4, .mv 4, .lk 4 32 (some 3), .mv 4, .junk 4, .mv 4, .lk 4 8 (some 2), .mv 4, .junk 4, .mv 4, .lk 4 2 (some 1), .mv 4, .junk 4, .mv 4, .lk 4 2048 (some 0), .mv 4, .junk 4, .mv 4] 30 (0, 0) [(0, 1024, some 1), (1, 16, some 4), (2, 16, some 0), (3, 1024, some 3), (4, 4, some 3), (5, 256, some 0), (1, 64, some 5), (2, 1, some 4), (4, 768, some 5), (4, 128, some 4), (4, 32, some 3), (4, 8, some 2), (4, 2, some 1), (4, 2048, some 0)]
def cA2_2_1_refl : Fin 6 → Bool := ![false, false, true, true, false, false]
def cA2_2_2 : Cert 8 := simCert ![(0, -1), (1, -2), (3, -2), (3, -1), (1, 1), (1, 2), (-1, 1), (-2, 1)] [.lk 0 1024 (some 1), .lk 1 16 (some 4), .lk 2 4 (some 3), .lk 3 256 (some 0), .lk 4 4 (some 5), .lk 5 256 (some 0), .lk 6 64 (some 5), .lk 7 1 (some 2), .mv 1, .mv 3, .mv 5, .mv 7, .mv 6, .junk 1, .junk 3, .junk 5, .junk 6, .junk 7, .mv 1, .mv 3, .mv 5, .mv 7, .mv 6, .mv 0, .junk 0, .lk 6 768 (some 5), .mv 6, .junk 6, .mv 6, .lk 6 128 (some 5), .mv 6, .junk 6, .mv 6, .mv 2, .junk 2, .lk 6 3 (some 1), .mv 6, .junk 6, .mv 6, .lk 6 2048 (some 1), .mv 6, .junk 6, .mv 6, .mv 4, .junk 4, .lk 6 48 (some 3), .mv 4, .mv 6, .junk 6, .mv 6, .lk 6 8 (some 3), .mv 6, .junk 6, .mv 6, .lk 6 768 (some 5), .mv 0, .mv 6, .junk 0, .junk 6, .mv 6, .lk 6 128 (some 5), .mv 6, .junk 6, .mv 6, .lk 6 3 (some 1), .mv 2, .mv 6, .junk 2, .junk 6, .mv 6, .lk 6 2048 (some 1), .mv 6, .junk 6, .mv 6] 44 (0, 0) [(0, 1024, some 1), (1, 16, some 4), (2, 4, some 3), (3, 256, some 0), (4, 4, some 5), (5, 256, some 0), (6, 64, some 5), (7, 1, some 2), (6, 768, some 5), (6, 128, some 5), (6, 3, some 1), (6, 2048, some 1), (6, 48, some 3), (6, 8, some 3)]
def cA2_2_2_refl : Fin 8 → Bool := ![false, false, false, false, true, false, false, false]
def cA2_2_3 : Cert 6 := simCert ![(0, -1), (1, -2), (2, 0), (1, 1), (-1, 1), (-2, 1)] [.lk 0 1024 (some 1), .lk 1 16 (some 4), .lk 2 16 (some 4), .lk 3 1024 (some 1), .lk 4 64 (some 5), .lk 5 1 (some 2), .mv 1, .mv 3, .mv 5, .mv 4, .junk 1, .junk 3, .junk 4, .junk 5, .mv 1, .mv 3, .mv 5, .mv 4, .mv 0, .junk 0, .lk 4 768 (some 5), .mv 4, .junk 4, .mv 4, .lk 4 128 (some 0), .mv 4, .junk 4, .mv 4, .mv 2, .junk 2, .lk 4 12 (some 2), .mv 2, .mv 4, .junk 4, .mv 4, .lk 4 2 (some 3), .mv 4, .junk 4, .mv 4, .lk 4 768 (some 5), .mv 0, .mv 4, .junk 0, .junk 4, .mv 4, .lk 4 128 (some 0), .mv 4, .junk 4, .mv 4] 29 (0, 0) [(0, 1024, some 1), (1, 16, some 4), (2, 16, some 4), (3, 1024, some 1), (4, 64, some 5), (5, 1, some 2), (4, 768, some 5), (4, 128, some 0), (4, 12, some 2), (4, 2, some 3)]
def cA2_2_3_refl : Fin 6 → Bool := ![false, false, false, false, false, false]
def cA2_2_4 : Cert 6 := simCert ![(0, -1), (1, -2), (1, 1), (0, 2), (-1, 1), (-2, 1)] [.lk 0 1024 (some 1), .lk 1 16 (some 4), .lk 2 16 (some 4), .lk 3 1024 (some 1), .lk 4 64 (some 5), .lk 5 1 (some 2), .mv 1, .mv 3, .mv 5, .mv 4, .junk 1, .junk 3, .junk 4, .junk 5, .mv 1, .mv 3, .mv 5, .mv 4, .mv 0, .junk 0, .lk 4 768 (some 5), .mv 4, .junk 4, .mv 4, .lk 4 128 (some 1), .mv 4, .junk 4, .mv 4, .mv 2, .junk 2, .lk 4 12 (some 2), .mv 2, .mv 4, .junk 4, .mv 4, .lk 4 2 (some 4), .mv 4, .junk 4, .mv 4, .lk 4 768 (some 5), .mv 0, .mv 4, .junk 0, .junk 4, .mv 4, .lk 4 128 (some 1), .mv 4, .junk 4, .mv 4] 29 (0, 0) [(0, 1024, some 1), (1, 16, some 4), (2, 16, some 4), (3, 1024, some 1), (4, 64, some 5), (5, 1, some 2), (4, 768, some 5), (4, 128, some 1), (4, 12, some 2), (4, 2, some 4)]
def cA2_2_4_refl : Fin 6 → Bool := ![false, false, false, false, false, false]
def cA2_2_5 : Cert 4 := simCert ![(0, -1), (1, -2), (-1, 1), (-2, 1)] [.lk 0 1024 (some 1), .lk 1 16 (some 4), .lk 2 64 (some 5), .lk 3 1 (some 2), .mv 1, .mv 3, .mv 2, .junk 1, .junk 2, .junk 3, .mv 1, .mv 3, .mv 2, .mv 0, .junk 0, .lk 2 768 (some 5), .mv 0, .mv 2, .junk 2, .mv 2, .lk 2 128 (some 2), .mv 2, .junk 2, .mv 2] 14 (0, 0) [(0, 1024, some 1), (1, 16, some 4), (2, 64, some 5), (3, 1, some 2), (2, 768, some 5), (2, 128, some 2)]
def cA2_2_5_refl : Fin 4 → Bool := ![false, false, false, false]
def cA2_2_6 : Cert 10 := simCert ![(-1, -1), (-1, -2), (1, -2), (1, -3), (0, 2), (0, 3), (2, 1), (2, 0), (-1, 1), (-2, 1)] [.lk 0 256 (some 0), .lk 1 4 (some 3), .lk 2 256 (some 0), .lk 3 4 (some 3), .lk 4 4 (some 5), .lk 5 256 (some 0), .lk 6 256 (some 0), .lk 7 4 (some 5), .lk 8 64 (some 5), .lk 9 1 (some 2), .mv 1, .mv 3, .mv 5, .mv 7, .mv 9, .mv 0, .mv 4, .junk 0, .junk 1, .junk 3, .junk 4, .junk 5, .junk 7, .junk 9, .mv 1, .mv 3, .mv 5, .mv 7, .mv 9, .mv 0, .mv 4, .mv 2, .mv 6, .lk 0 2048 none, .junk 2, .lk 4 2 none, .junk 6, .mv 2, .mv 6, .mv 8, .junk 8, .mv 8, .lk 8 256 (some 0), .mv 8, .mv 0, .junk 8, .lk 0 8 none, .mv 8, .lk 8 4 (some 3), .mv 8, .mv 4, .junk 8, .lk 4 512 none, .mv 8] 42 (0, 0) [(0, 256, some 0), (1, 4, some 3), (2, 256, some 0), (3, 4, some 3), (4, 4, some 5), (5, 256, some 0), (6, 256, some 0), (7, 4, some 5), (8, 64, some 5), (9, 1, some 2), (0, 2048, none), (4, 2, none), (8, 256, some 0), (0, 8, none), (8, 4, some 3), (4, 512, none)]
def cA2_2_6_refl : Fin 10 → Bool := ![false, false, false, false, true, false, false, true, false, false]
def cA2_3_0 : Cert 4 := simCert ![(0, -1), (0, -2), (-1, 1), (-2, 2)] [.lk 0 256 (some 1), .lk 1 4 (some 4), .lk 2 16 (some 5), .lk 3 1024 (some 2), .mv 1, .mv 3, .mv 2, .junk 1, .junk 2, .junk 3, .mv 1, .mv 3, .mv 2, .mv 0, .junk 0, .lk 2 768 (some 5), .mv 2, .junk 2, .mv 2, .lk 2 128 (some 3), .mv 2, .mv 0, .junk 2, .lk 0 2048 (some 5), .mv 0, .mv 2, .junk 0, .lk 2 8 (some 1), .mv 2, .mv 0, .junk 2, .lk 0 128 (some 3), .mv 0, .mv 2, .junk 0, .lk 2 2048 (some 5), .mv 2, .mv 0, .junk 2, .lk 0 8 (some 1), .mv 0, .mv 2, .junk 0] 19 (0, 0) [(0, 256, some 1), (1, 4, some 4), (2, 16, some 5), (3, 1024, some 2), (2, 768, some 5), (2, 128, some 3), (0, 2048, some 5), (2, 8, some 1), (0, 128, some 3), (2, 2048, some 5), (0, 8, some 1)]
def cA2_3_0_refl : Fin 4 → Bool := ![false, false, false, false]
def cA2_3_2 : Cert 8 := simCert ![(0, -1), (0, -2), (3, -2), (4, -2), (1, 1), (0, 2), (-1, 1), (-2, 2)] [.lk 0 256 (some 1), .lk 1 4 (some 4), .lk 2 1 (some 3), .lk 3 64 (some 0), .lk 4 16 (some 5), .lk 5 1024 (some 2), .lk 6 16 (some 5), .lk 7 1024 (some 2), .mv 1, .mv 3, .mv 5, .mv 7, .mv 6, .junk 1, .junk 3, .junk 5, .junk 6, .junk 7, .mv 1, .mv 3, .mv 5, .mv 7, .mv 6, .mv 0, .junk 0, .lk 6 768 (some 5), .mv 6, .junk 6, .mv 6, .lk 6 128 (some 5), .mv 6, .junk 6, .mv 6, .mv 2, .junk 2, .lk 6 3 (some 1), .mv 6, .junk 6, .mv 6, .lk 6 2048 (some 1), .mv 6, .junk 6, .mv 6, .mv 4, .junk 4, .lk 6 48 (some 3), .mv 4, .mv 6, .junk 6, .mv 6, .lk 6 8 (some 3), .mv 6, .junk 6, .mv 6, .lk 6 768 (some 5), .mv 0, .mv 6, .junk 0, .junk 6, .mv 6, .lk 6 128 (some 5), .mv 6, .junk 6, .mv 6, .lk 6 3 (some 1), .mv 2, .mv 6, .junk 2, .junk 6, .mv 6, .lk 6 2048 (some 1), .mv 6, .junk 6, .mv 6] 44 (0, 0) [(0, 256, some 1), (1, 4, some 4), (2, 1, some 3), (3, 64, some 0), (4, 16, some 5), (5, 1024, some 2), (6, 16, some 5), (7, 1024, some 2), (6, 768, some 5), (6, 128, some 5), (6, 3, some 1), (6, 2048, some 1), (6, 48, some 3), (6, 8, some 3)]
def cA2_3_2_refl : Fin 8 → Bool := ![false, false, false, false, false, false, false, false]
def cA2_3_3 : Cert 6 := simCert ![(0, -1), (0, -2), (2, 0), (2, 1), (-1, 1), (-2, 2)] [.lk 0 256 (some 1), .lk 1 4 (some 4), .lk 2 4 (some 4), .lk 3 256 (some 1), .lk 4 16 (some 5), .lk 5 1024 (some 2), .mv 1, .mv 3, .mv 5, .mv 4, .junk 1, .junk 3, .junk 4, .junk 5, .mv 1, .mv 3, .mv 5, .mv 4, .mv 0, .junk 0, .lk 4 768 (some 5), .mv 4, .junk 4, .mv 4, .lk 4 128 (some 0), .mv 4, .junk 4, .mv 4, .mv 2, .junk 2, .lk 4 12 (some 2), .mv 2, .mv 4, .junk 4, .mv 4, .lk 4 2 (some 3), .mv 4, .junk 4, .mv 4, .lk 4 768 (some 5), .mv 0, .mv 4, .junk 0, .junk 4, .mv 4, .lk 4 128 (some 0), .mv 4, .junk 4, .mv 4] 29 (0, 0) [(0, 256, some 1), (1, 4, some 4), (2, 4, some 4), (3, 256, some 1), (4, 16, some 5), (5, 1024, some 2), (4, 768, some 5), (4, 128, some 0), (4, 12, some 2), (4, 2, some 3)]
def cA2_3_3_refl : Fin 6 → Bool := ![false, false, false, false, false, false]
def cA2_3_4 : Cert 6 := simCert ![(0, -1), (0, -2), (1, 1), (1, 2), (-1, 1), (-2, 2)] [.lk 0 256 (some 1), .lk 1 4 (some 4), .lk 2 4 (some 4), .lk 3 256 (some 1), .lk 4 16 (some 5), .lk 5 1024 (some 2), .mv 1, .mv 3, .mv 5, .mv 4, .junk 1, .junk 3, .junk 4, .junk 5, .mv 1, .mv 3, .mv 5, .mv 4, .mv 0, .junk 0, .lk 4 768 (some 5), .mv 4, .junk 4, .mv 4, .lk 4 128 (some 1), .mv 4, .junk 4, .mv 4, .mv 2, .junk 2, .lk 4 12 (some 2), .mv 2, .mv 4, .junk 4, .mv 4, .lk 4 2 (some 4), .mv 4, .junk 4, .mv 4, .lk 4 768 (some 5), .mv 0, .mv 4, .junk 0, .junk 4, .mv 4, .lk 4 128 (some 1), .mv 4, .junk 4, .mv 4] 29 (0, 0) [(0, 256, some 1), (1, 4, some 4), (2, 4, some 4), (3, 256, some 1), (4, 16, some 5), (5, 1024, some 2), (4, 768, some 5), (4, 128, some 1), (4, 12, some 2), (4, 2, some 4)]
def cA2_3_4_refl : Fin 6 → Bool := ![false, false, false, false, false, false]
def cA2_3_5 : Cert 4 := simCert ![(0, -1), (0, -2), (-1, 1), (-2, 2)] [.lk 0 256 (some 1), .lk 1 4 (some 4), .lk 2 16 (some 5), .lk 3 1024 (some 2), .mv 1, .mv 3, .mv 2, .junk 1, .junk 2, .junk 3, .mv 1, .mv 3, .mv 2, .mv 0, .junk 0, .lk 2 768 (some 5), .mv 0, .mv 2, .junk 2, .mv 2, .lk 2 128 (some 2), .mv 2, .junk 2, .mv 2] 14 (0, 0) [(0, 256, some 1), (1, 4, some 4), (2, 16, some 5), (3, 1024, some 2), (2, 768, some 5), (2, 128, some 2)]
def cA2_3_5_refl : Fin 4 → Bool := ![false, false, false, false]
def cA2_4_0 : Cert 4 := simCert ![(0, -1), (-1, -1), (-1, 1), (-1, 2)] [.lk 0 64 (some 1), .lk 1 1 (some 4), .lk 2 4 (some 5), .lk 3 256 (some 2), .mv 1, .mv 3, .mv 2, .junk 1, .junk 2, .junk 3, .mv 1, .mv 3, .mv 2, .mv 0, .junk 0, .lk 2 768 (some 5), .mv 2, .junk 2, .mv 2, .lk 2 128 (some 3), .mv 2, .mv 0, .junk 2, .lk 0 2048 (some 5), .mv 0, .mv 2, .junk 0, .lk 2 8 (some 1), .mv 2, .mv 0, .junk 2, .lk 0 128 (some 3), .mv 0, .mv 2, .junk 0, .lk 2 2048 (some 5), .mv 2, .mv 0, .junk 2, .lk 0 8 (some 1), .mv 0, .mv 2, .junk 0] 19 (0, 0) [(0, 64, some 1), (1, 1, some 4), (2, 4, some 5), (3, 256, some 2), (2, 768, some 5), (2, 128, some 3), (0, 2048, some 5), (2, 8, some 1), (0, 128, some 3), (2, 2048, some 5), (0, 8, some 1)]
def cA2_4_0_refl : Fin 4 → Bool := ![false, false, false, false]
def cA2_4_1 : Cert 6 := simCert ![(0, -1), (-1, -1), (-1, -3), (-1, -4), (1, 0), (2, -1)] [.lk 0 64 (some 1), .lk 1 1 (some 4), .lk 2 256 (some 0), .lk 3 4 (some 3), .lk 4 1024 (some 3), .lk 5 16 (some 0), .mv 1, .mv 2, .mv 3, .mv 5, .junk 1, .junk 2, .junk 3, .junk 5, .mv 1, .mv 2, .mv 3, .mv 5, .lk 1 1024 (some 3), .lk 2 16 (some 4), .mv 1, .mv 2, .mv 4, .junk 1, .junk 2, .junk 4, .mv 1, .mv 2, .mv 4, .mv 0, .junk 0, .lk 4 768 (some 5), .mv 0, .mv 4, .junk 4, .mv 4, .lk 4 128 (some 4), .mv 4, .junk 4, .mv 4, .lk 4 32 (some 3), .mv 4, .junk 4, .mv 4, .lk 4 8 (some 2), .mv 4, .junk 4, .mv 4, .lk 4 2 (some 1), .mv 4, .junk 4, .mv 4, .lk 4 2048 (some 0), .mv 4, .junk 4, .mv 4] 30 (0, 0) [(0, 64, some 1), (1, 1, some 4), (2, 256, some 0), (3, 4, some 3), (4, 1024, some 3), (5, 16, some 0), (1, 1024, some 3), (2, 16, some 4), (4, 768, some 5), (4, 128, some 4), (4, 32, some 3), (4, 8, some 2), (4, 2, some 1), (4, 2048, some 0)]
def cA2_4_1_refl : Fin 6 → Bool := ![false, false, true, true, false, false]
def cA2_4_2 : Cert 8 := simCert ![(0, -1), (-1, -1), (3, -2), (4, -3), (1, 1), (1, 2), (-1, 1), (-1, 2)] [.lk 0 64 (some 1), .lk 1 1 (some 4), .lk 2 1024 (some 3), .lk 3 16 (some 0), .lk 4 4 (some 5), .lk 5 256 (some 2), .lk 6 4 (some 5), .lk 7 256 (some 2), .mv 1, .mv 3, .mv 5, .mv 7, .mv 6, .junk 1, .junk 3, .junk 5, .junk 6, .junk 7, .mv 1, .mv 3, .mv 5, .mv 7, .mv 6, .mv 0, .junk 0, .lk 6 768 (some 5), .mv 6, .junk 6, .mv 6, .lk 6 128 (some 5), .mv 6, .junk 6, .mv 6, .mv 2, .junk 2, .lk 6 3 (some 1), .mv 6, .junk 6, .mv 6, .lk 6 2048 (some 1), .mv 6, .junk 6, .mv 6, .mv 4, .junk 4, .lk 6 48 (some 3), .mv 4, .mv 6, .junk 6, .mv 6, .lk 6 8 (some 3), .mv 6, .junk 6, .mv 6, .lk 6 768 (some 5), .mv 0, .mv 6, .junk 0, .junk 6, .mv 6, .lk 6 128 (some 5), .mv 6, .junk 6, .mv 6, .lk 6 3 (some 1), .mv 2, .mv 6, .junk 2, .junk 6, .mv 6, .lk 6 2048 (some 1), .mv 6, .junk 6, .mv 6] 44 (0, 0) [(0, 64, some 1), (1, 1, some 4), (2, 1024, some 3), (3, 16, some 0), (4, 4, some 5), (5, 256, some 2), (6, 4, some 5), (7, 256, some 2), (6, 768, some 5), (6, 128, some 5), (6, 3, some 1), (6, 2048, some 1), (6, 48, some 3), (6, 8, some 3)]
def cA2_4_2_refl : Fin 8 → Bool := ![false, false, false, false, false, false, false, false]
def cA2_4_3 : Cert 6 := simCert ![(0, -1), (-1, -1), (2, 0), (3, 0), (-1, 1), (-1, 2)] [.lk 0 64 (some 1), .lk 1 1 (some 4), .lk 2 1 (some 4), .lk 3 64 (some 1), .lk 4 4 (some 5), .lk 5 256 (some 2), .mv 1, .mv 3, .mv 5, .mv 4, .junk 1, .junk 3, .junk 4, .junk 5, .mv 1, .mv 3, .mv 5, .mv 4, .mv 0, .junk 0, .lk 4 768 (some 5), .mv 4, .junk 4, .mv 4, .lk 4 128 (some 0), .mv 4, .junk 4, .mv 4, .mv 2, .junk 2, .lk 4 12 (some 2), .mv 2, .mv 4, .junk 4, .mv 4, .lk 4 2 (some 3), .mv 4, .junk 4, .mv 4, .lk 4 768 (some 5), .mv 0, .mv 4, .junk 0, .junk 4, .mv 4, .lk 4 128 (some 0), .mv 4, .junk 4, .mv 4] 29 (0, 0) [(0, 64, some 1), (1, 1, some 4), (2, 1, some 4), (3, 64, some 1), (4, 4, some 5), (5, 256, some 2), (4, 768, some 5), (4, 128, some 0), (4, 12, some 2), (4, 2, some 3)]
def cA2_4_3_refl : Fin 6 → Bool := ![false, false, false, false, false, false]
def cA2_4_4 : Cert 6 := simCert ![(0, -1), (-1, -1), (1, 1), (2, 1), (-1, 1), (-1, 2)] [.lk 0 64 (some 1), .lk 1 1 (some 4), .lk 2 1 (some 4), .lk 3 64 (some 1), .lk 4 4 (some 5), .lk 5 256 (some 2), .mv 1, .mv 3, .mv 5, .mv 4, .junk 1, .junk 3, .junk 4, .junk 5, .mv 1, .mv 3, .mv 5, .mv 4, .mv 0, .junk 0, .lk 4 768 (some 5), .mv 4, .junk 4, .mv 4, .lk 4 128 (some 1), .mv 4, .junk 4, .mv 4, .mv 2, .junk 2, .lk 4 12 (some 2), .mv 2, .mv 4, .junk 4, .mv 4, .lk 4 2 (some 4), .mv 4, .junk 4, .mv 4, .lk 4 768 (some 5), .mv 0, .mv 4, .junk 0, .junk 4, .mv 4, .lk 4 128 (some 1), .mv 4, .junk 4, .mv 4] 29 (0, 0) [(0, 64, some 1), (1, 1, some 4), (2, 1, some 4), (3, 64, some 1), (4, 4, some 5), (5, 256, some 2), (4, 768, some 5), (4, 128, some 1), (4, 12, some 2), (4, 2, some 4)]
def cA2_4_4_refl : Fin 6 → Bool := ![false, false, false, false, false, false]
def cA2_4_5 : Cert 4 := simCert ![(0, -1), (-1, -1), (-1, 1), (-1, 2)] [.lk 0 64 (some 1), .lk 1 1 (some 4), .lk 2 4 (some 5), .lk 3 256 (some 2), .mv 1, .mv 3, .mv 2, .junk 1, .junk 2, .junk 3, .mv 1, .mv 3, .mv 2, .mv 0, .junk 0, .lk 2 768 (some 5), .mv 0, .mv 2, .junk 2, .mv 2, .lk 2 128 (some 2), .mv 2, .junk 2, .mv 2] 14 (0, 0) [(0, 64, some 1), (1, 1, some 4), (2, 4, some 5), (3, 256, some 2), (2, 768, some 5), (2, 128, some 2)]
def cA2_4_5_refl : Fin 4 → Bool := ![false, false, false, false]
def cA2_4_6 : Cert 10 := simCert ![(-1, 2), (0, 2), (-2, 1), (-3, 2), (2, -2), (3, -3), (3, -1), (2, 0), (0, -1), (-1, -1)] [.lk 0 1 (some 4), .lk 1 64 (some 1), .lk 2 16 (some 4), .lk 3 1024 (some 3), .lk 4 1024 (some 1), .lk 5 16 (some 0), .lk 6 16 (some 0), .lk 7 1024 (some 1), .lk 8 64 (some 1), .lk 9 1 (some 4), .mv 1, .mv 3, .mv 5, .mv 7, .mv 9, .mv 0, .mv 4, .junk 0, .junk 1, .junk 3, .junk 4, .junk 5, .junk 7, .junk 9, .mv 1, .mv 3, .mv 5, .mv 7, .mv 9, .mv 0, .mv 4, .mv 2, .mv 6, .lk 0 128 none, .junk 2, .lk 4 2 none, .junk 6, .mv 2, .mv 6, .mv 8, .junk 8, .mv 8, .lk 8 16 (some 0), .mv 8, .mv 0, .junk 8, .lk 0 2048 none, .mv 8, .lk 8 1024 (some 3), .mv 8, .mv 4, .junk 8, .lk 4 32 none, .mv 8] 42 (0, 0) [(0, 1, some 4), (1, 64, some 1), (2, 16, some 4), (3, 1024, some 3), (4, 1024, some 1), (5, 16, some 0), (6, 16, some 0), (7, 1024, some 1), (8, 64, some 1), (9, 1, some 4), (0, 128, none), (4, 2, none), (8, 16, some 0), (0, 2048, none), (8, 1024, some 3), (4, 32, none)]
def cA2_4_6_refl : Fin 10 → Bool := ![false, false, true, false, true, false, false, true, false, false]
def cCol_2_2_5 : Cert 6 := simCert ![(-1, 1), (-2, 1), (4, -2), (5, -2), (1, 0), (2, -1)] [.lk 0 64 (some 5), .lk 1 1 (some 2), .lk 2 1 (some 2), .lk 3 64 (some 5), .lk 4 1024 (some 3), .lk 5 16 (some 0), .mv 1, .mv 3, .mv 4, .mv 5, .junk 1, .junk 3, .junk 4, .junk 5, .mv 1, .mv 3, .mv 4, .mv 5, .mv 0, .mv 2, .junk 0, .junk 2, .lk 4 48 (some 0), .lk 5 3072 (some 3), .mv 0, .mv 2, .mv 4, .mv 5, .junk 4, .junk 5, .mv 4, .mv 5, .lk 4 1024 (some 3), .lk 5 16 (some 0), .mv 4, .mv 5, .junk 4, .junk 5, .mv 4, .mv 5] 20 (0, 0) [(0, 64, some 5), (1, 1, some 2), (2, 1, some 2), (3, 64, some 5), (4, 1024, some 3), (5, 16, some 0), (4, 48, some 0), (5, 3072, some 3)]
def cCol_2_2_5_refl : Fin 6 → Bool := ![false, false, false, false, false, false]
def cCol_2_2_0 : Cert 6 := simCert ![(-1, 1), (-2, 1), (4, -1), (5, -1), (1, 0), (2, 0)] [.lk 0 64 (some 5), .lk 1 1 (some 2), .lk 2 1 (some 2), .lk 3 64 (some 5), .lk 4 1 (some 3), .lk 5 64 (some 0), .mv 1, .mv 3, .mv 4, .mv 5, .junk 1, .junk 3, .junk 4, .junk 5, .mv 1, .mv 3, .mv 4, .mv 5, .mv 0, .mv 2, .junk 0, .junk 2, .lk 4 48 (some 0), .lk 5 3072 (some 3), .mv 0, .mv 2, .mv 4, .mv 5, .junk 4, .junk 5, .mv 4, .mv 5, .lk 4 1 (some 3), .lk 5 64 (some 0), .mv 4, .mv 5, .junk 4, .junk 5, .mv 4, .mv 5] 20 (0, 0) [(0, 64, some 5), (1, 1, some 2), (2, 1, some 2), (3, 64, some 5), (4, 1, some 3), (5, 64, some 0), (4, 48, some 0), (5, 3072, some 3)]
def cCol_2_2_0_refl : Fin 6 → Bool := ![false, false, false, false, false, false]
def cCol_2_2_1 : Cert 6 := simCert ![(-1, 1), (-2, 1), (3, 0), (4, 0), (1, 0), (1, 1)] [.lk 0 64 (some 5), .lk 1 1 (some 2), .lk 2 1 (some 2), .lk 3 64 (some 5), .lk 4 4 (some 3), .lk 5 256 (some 0), .mv 1, .mv 3, .mv 4, .mv 5, .junk 1, .junk 3, .junk 4, .junk 5, .mv 1, .mv 3, .mv 4, .mv 5, .mv 0, .mv 2, .junk 0, .junk 2, .lk 4 48 (some 0), .lk 5 3072 (some 3), .mv 0, .mv 2, .mv 4, .mv 5, .junk 4, .junk 5, .mv 4, .mv 5, .lk 4 4 (some 3), .lk 5 256 (some 0), .mv 4, .mv 5, .junk 4, .junk 5, .mv 4, .mv 5] 20 (0, 0) [(0, 64, some 5), (1, 1, some 2), (2, 1, some 2), (3, 64, some 5), (4, 4, some 3), (5, 256, some 0), (4, 48, some 0), (5, 3072, some 3)]
def cCol_2_2_1_refl : Fin 6 → Bool := ![false, false, false, false, false, false]
def cCol_2_3_5 : Cert 6 := simCert ![(-1, 0), (-1, -1), (4, -1), (4, 0), (1, 0), (2, -1)] [.lk 0 256 (some 0), .lk 1 4 (some 3), .lk 2 4 (some 3), .lk 3 256 (some 0), .lk 4 1024 (some 3), .lk 5 16 (some 0), .mv 1, .mv 3, .mv 4, .mv 5, .junk 1, .junk 3, .junk 4, .junk 5, .mv 1, .mv 3, .mv 4, .mv 5, .mv 0, .mv 2, .junk 0, .junk 2, .lk 4 192 (some 0), .lk 5 3 (some 3), .mv 0, .mv 2, .mv 4, .mv 5, .junk 4, .junk 5, .mv 4, .mv 5, .lk 4 1024 (some 3), .lk 5 16 (some 0), .mv 4, .mv 5, .junk 4, .junk 5, .mv 4, .mv 5] 20 (0, 0) [(0, 256, some 0), (1, 4, some 3), (2, 4, some 3), (3, 256, some 0), (4, 1024, some 3), (5, 16, some 0), (4, 192, some 0), (5, 3, some 3)]
def cCol_2_3_5_refl : Fin 6 → Bool := ![false, false, false, false, false, false]
def cCol_2_3_0 : Cert 6 := simCert ![(-1, 0), (-1, -1), (4, 0), (4, 1), (1, 0), (2, 0)] [.lk 0 256 (some 0), .lk 1 4 (some 3), .lk 2 4 (some 3), .lk 3 256 (some 0), .lk 4 1 (some 3), .lk 5 64 (some 0), .mv 1, .mv 3, .mv 4, .mv 5, .junk 1, .junk 3, .junk 4, .junk 5, .mv 1, .mv 3, .mv 4, .mv 5, .mv 0, .mv 2, .junk 0, .junk 2, .lk 4 192 (some 0), .lk 5 3 (some 3), .mv 0, .mv 2, .mv 4, .mv 5, .junk 4, .junk 5, .mv 4, .mv 5, .lk 4 1 (some 3), .lk 5 64 (some 0), .mv 4, .mv 5, .junk 4, .junk 5, .mv 4, .mv 5] 20 (0, 0) [(0, 256, some 0), (1, 4, some 3), (2, 4, some 3), (3, 256, some 0), (4, 1, some 3), (5, 64, some 0), (4, 192, some 0), (5, 3, some 3)]
def cCol_2_3_0_refl : Fin 6 → Bool := ![false, false, false, false, false, false]
def cCol_2_3_1 : Cert 6 := simCert ![(-1, 0), (-1, -1), (3, 1), (3, 2), (1, 0), (1, 1)] [.lk 0 256 (some 0), .lk 1 4 (some 3), .lk 2 4 (some 3), .lk 3 256 (some 0), .lk 4 4 (some 3), .lk 5 256 (some 0), .mv 1, .mv 3, .mv 4, .mv 5, .junk 1, .junk 3, .junk 4, .junk 5, .mv 1, .mv 3, .mv 4, .mv 5, .mv 0, .mv 2, .junk 0, .junk 2, .lk 4 192 (some 0), .lk 5 3 (some 3), .mv 0, .mv 2, .mv 4, .mv 5, .junk 4, .junk 5, .mv 4, .mv 5, .lk 4 4 (some 3), .lk 5 256 (some 0), .mv 4, .mv 5, .junk 4, .junk 5, .mv 4, .mv 5] 20 (0, 0) [(0, 256, some 0), (1, 4, some 3), (2, 4, some 3), (3, 256, some 0), (4, 4, some 3), (5, 256, some 0), (4, 192, some 0), (5, 3, some 3)]
def cCol_2_3_1_refl : Fin 6 → Bool := ![false, false, false, false, false, false]
def cCol_2_4_5 : Cert 6 := simCert ![(0, -1), (1, -2), (3, 0), (2, 1), (1, 0), (2, -1)] [.lk 0 1024 (some 1), .lk 1 16 (some 4), .lk 2 16 (some 4), .lk 3 1024 (some 1), .lk 4 1024 (some 3), .lk 5 16 (some 0), .mv 1, .mv 3, .mv 4, .mv 5, .junk 1, .junk 3, .junk 4, .junk 5, .mv 1, .mv 3, .mv 4, .mv 5, .mv 0, .mv 2, .junk 0, .junk 2, .lk 4 768 (some 0), .lk 5 12 (some 3), .mv 0, .mv 2, .mv 4, .mv 5, .junk 4, .junk 5, .mv 4, .mv 5, .lk 4 1024 (some 3), .lk 5 16 (some 0), .mv 4, .mv 5, .junk 4, .junk 5, .mv 4, .mv 5] 20 (0, 0) [(0, 1024, some 1), (1, 16, some 4), (2, 16, some 4), (3, 1024, some 1), (4, 1024, some 3), (5, 16, some 0), (4, 768, some 0), (5, 12, some 3)]
def cCol_2_4_5_refl : Fin 6 → Bool := ![false, false, false, false, false, false]
def cCol_2_4_0 : Cert 6 := simCert ![(0, -1), (1, -2), (3, 1), (2, 2), (1, 0), (2, 0)] [.lk 0 1024 (some 1), .lk 1 16 (some 4), .lk 2 16 (some 4), .lk 3 1024 (some 1), .lk 4 1 (some 3), .lk 5 64 (some 0), .mv 1, .mv 3, .mv 4, .mv 5, .junk 1, .junk 3, .junk 4, .junk 5, .mv 1, .mv 3, .mv 4, .mv 5, .mv 0, .mv 2, .junk 0, .junk 2, .lk 4 768 (some 0), .lk 5 12 (some 3), .mv 0, .mv 2, .mv 4, .mv 5, .junk 4, .junk 5, .mv 4, .mv 5, .lk 4 1 (some 3), .lk 5 64 (some 0), .mv 4, .mv 5, .junk 4, .junk 5, .mv 4, .mv 5] 20 (0, 0) [(0, 1024, some 1), (1, 16, some 4), (2, 16, some 4), (3, 1024, some 1), (4, 1, some 3), (5, 64, some 0), (4, 768, some 0), (5, 12, some 3)]
def cCol_2_4_0_refl : Fin 6 → Bool := ![false, false, false, false, false, false]
def cCol_2_4_1 : Cert 6 := simCert ![(0, -1), (1, -2), (2, 2), (1, 3), (1, 0), (1, 1)] [.lk 0 1024 (some 1), .lk 1 16 (some 4), .lk 2 16 (some 4), .lk 3 1024 (some 1), .lk 4 4 (some 3), .lk 5 256 (some 0), .mv 1, .mv 3, .mv 4, .mv 5, .junk 1, .junk 3, .junk 4, .junk 5, .mv 1, .mv 3, .mv 4, .mv 5, .mv 0, .mv 2, .junk 0, .junk 2, .lk 4 768 (some 0), .lk 5 12 (some 3), .mv 0, .mv 2, .mv 4, .mv 5, .junk 4, .junk 5, .mv 4, .mv 5, .lk 4 4 (some 3), .lk 5 256 (some 0), .mv 4, .mv 5, .junk 4, .junk 5, .mv 4, .mv 5] 20 (0, 0) [(0, 1024, some 1), (1, 16, some 4), (2, 16, some 4), (3, 1024, some 1), (4, 4, some 3), (5, 256, some 0), (4, 768, some 0), (5, 12, some 3)]
def cCol_2_4_1_refl : Fin 6 → Bool := ![false, false, false, false, false, false]
def cCol_3_2_5 : Cert 6 := simCert ![(-1, 1), (-2, 2), (4, -2), (5, -3), (1, 0), (2, -1)] [.lk 0 16 (some 5), .lk 1 1024 (some 2), .lk 2 1024 (some 2), .lk 3 16 (some 5), .lk 4 1024 (some 3), .lk 5 16 (some 0), .mv 1, .mv 3, .mv 4, .mv 5, .junk 1, .junk 3, .junk 4, .junk 5, .mv 1, .mv 3, .mv 4, .mv 5, .mv 0, .mv 2, .junk 0, .junk 2, .lk 4 48 (some 0), .lk 5 3072 (some 3), .mv 0, .mv 2, .mv 4, .mv 5, .junk 4, .junk 5, .mv 4, .mv 5, .lk 4 1024 (some 3), .lk 5 16 (some 0), .mv 4, .mv 5, .junk 4, .junk 5, .mv 4, .mv 5] 20 (0, 0) [(0, 16, some 5), (1, 1024, some 2), (2, 1024, some 2), (3, 16, some 5), (4, 1024, some 3), (5, 16, some 0), (4, 48, some 0), (5, 3072, some 3)]
def cCol_3_2_5_refl : Fin 6 → Bool := ![false, false, false, false, false, false]
def cCol_3_2_0 : Cert 6 := simCert ![(-1, 1), (-2, 2), (4, -1), (5, -2), (1, 0), (2, 0)] [.lk 0 16 (some 5), .lk 1 1024 (some 2), .lk 2 1024 (some 2), .lk 3 16 (some 5), .lk 4 1 (some 3), .lk 5 64 (some 0), .mv 1, .mv 3, .mv 4, .mv 5, .junk 1, .junk 3, .junk 4, .junk 5, .mv 1, .mv 3, .mv 4, .mv 5, .mv 0, .mv 2, .junk 0, .junk 2, .lk 4 48 (some 0), .lk 5 3072 (some 3), .mv 0, .mv 2, .mv 4, .mv 5, .junk 4, .junk 5, .mv 4, .mv 5, .lk 4 1 (some 3), .lk 5 64 (some 0), .mv 4, .mv 5, .junk 4, .junk 5, .mv 4, .mv 5] 20 (0, 0) [(0, 16, some 5), (1, 1024, some 2), (2, 1024, some 2), (3, 16, some 5), (4, 1, some 3), (5, 64, some 0), (4, 48, some 0), (5, 3072, some 3)]
def cCol_3_2_0_refl : Fin 6 → Bool := ![false, false, false, false, false, false]
def cCol_3_2_1 : Cert 6 := simCert ![(-1, 1), (-2, 2), (3, 0), (4, -1), (1, 0), (1, 1)] [.lk 0 16 (some 5), .lk 1 1024 (some 2), .lk 2 1024 (some 2), .lk 3 16 (some 5), .lk 4 4 (some 3), .lk 5 256 (some 0), .mv 1, .mv 3, .mv 4, .mv 5, .junk 1, .junk 3, .junk 4, .junk 5, .mv 1, .mv 3, .mv 4, .mv 5, .mv 0, .mv 2, .junk 0, .junk 2, .lk 4 48 (some 0), .lk 5 3072 (some 3), .mv 0, .mv 2, .mv 4, .mv 5, .junk 4, .junk 5, .mv 4, .mv 5, .lk 4 4 (some 3), .lk 5 256 (some 0), .mv 4, .mv 5, .junk 4, .junk 5, .mv 4, .mv 5] 20 (0, 0) [(0, 16, some 5), (1, 1024, some 2), (2, 1024, some 2), (3, 16, some 5), (4, 4, some 3), (5, 256, some 0), (4, 48, some 0), (5, 3072, some 3)]
def cCol_3_2_1_refl : Fin 6 → Bool := ![false, false, false, false, false, false]
def cCol_3_3_5 : Cert 6 := simCert ![(-1, 0), (-2, 0), (4, -1), (5, -1), (1, 0), (2, -1)] [.lk 0 64 (some 0), .lk 1 1 (some 3), .lk 2 1 (some 3), .lk 3 64 (some 0), .lk 4 1024 (some 3), .lk 5 16 (some 0), .mv 1, .mv 3, .mv 4, .mv 5, .junk 1, .junk 3, .junk 4, .junk 5, .mv 1, .mv 3, .mv 4, .mv 5, .mv 0, .mv 2, .junk 0, .junk 2, .lk 4 192 (some 0), .lk 5 3 (some 3), .mv 0, .mv 2, .mv 4, .mv 5, .junk 4, .junk 5, .mv 4, .mv 5, .lk 4 1024 (some 3), .lk 5 16 (some 0), .mv 4, .mv 5, .junk 4, .junk 5, .mv 4, .mv 5] 20 (0, 0) [(0, 64, some 0), (1, 1, some 3), (2, 1, some 3), (3, 64, some 0), (4, 1024, some 3), (5, 16, some 0), (4, 192, some 0), (5, 3, some 3)]
def cCol_3_3_5_refl : Fin 6 → Bool := ![false, false, false, false, false, false]
def cCol_3_3_0 : Cert 6 := simCert ![(-1, 0), (-2, 0), (4, 0), (5, 0), (1, 0), (2, 0)] [.lk 0 64 (some 0), .lk 1 1 (some 3), .lk 2 1 (some 3), .lk 3 64 (some 0), .lk 4 1 (some 3), .lk 5 64 (some 0), .mv 1, .mv 3, .mv 4, .mv 5, .junk 1, .junk 3, .junk 4, .junk 5, .mv 1, .mv 3, .mv 4, .mv 5, .mv 0, .mv 2, .junk 0, .junk 2, .lk 4 192 (some 0), .lk 5 3 (some 3), .mv 0, .mv 2, .mv 4, .mv 5, .junk 4, .junk 5, .mv 4, .mv 5, .lk 4 1 (some 3), .lk 5 64 (some 0), .mv 4, .mv 5, .junk 4, .junk 5, .mv 4, .mv 5] 20 (0, 0) [(0, 64, some 0), (1, 1, some 3), (2, 1, some 3), (3, 64, some 0), (4, 1, some 3), (5, 64, some 0), (4, 192, some 0), (5, 3, some 3)]
def cCol_3_3_0_refl : Fin 6 → Bool := ![false, false, false, false, false, false]
def cCol_3_3_1 : Cert 6 := simCert ![(-1, 0), (-2, 0), (3, 1), (4, 1), (1, 0), (1, 1)] [.lk 0 64 (some 0), .lk 1 1 (some 3), .lk 2 1 (some 3), .lk 3 64 (some 0), .lk 4 4 (some 3), .lk 5 256 (some 0), .mv 1, .mv 3, .mv 4, .mv 5, .junk 1, .junk 3, .junk 4, .junk 5, .mv 1, .mv 3, .mv 4, .mv 5, .mv 0, .mv 2, .junk 0, .junk 2, .lk 4 192 (some 0), .lk 5 3 (some 3), .mv 0, .mv 2, .mv 4, .mv 5, .junk 4, .junk 5, .mv 4, .mv 5, .lk 4 4 (some 3), .lk 5 256 (some 0), .mv 4, .mv 5, .junk 4, .junk 5, .mv 4, .mv 5] 20 (0, 0) [(0, 64, some 0), (1, 1, some 3), (2, 1, some 3), (3, 64, some 0), (4, 4, some 3), (5, 256, some 0), (4, 192, some 0), (5, 3, some 3)]
def cCol_3_3_1_refl : Fin 6 → Bool := ![false, false, false, false, false, false]
def cCol_3_4_5 : Cert 6 := simCert ![(0, -1), (0, -2), (3, 0), (3, 1), (1, 0), (2, -1)] [.lk 0 256 (some 1), .lk 1 4 (some 4), .lk 2 4 (some 4), .lk 3 256 (some 1), .lk 4 1024 (some 3), .lk 5 16 (some 0), .mv 1, .mv 3, .mv 4, .mv 5, .junk 1, .junk 3, .junk 4, .junk 5, .mv 1, .mv 3, .mv 4, .mv 5, .mv 0, .mv 2, .junk 0, .junk 2, .lk 4 768 (some 0), .lk 5 12 (some 3), .mv 0, .mv 2, .mv 4, .mv 5, .junk 4, .junk 5, .mv 4, .mv 5, .lk 4 1024 (some 3), .lk 5 16 (some 0), .mv 4, .mv 5, .junk 4, .junk 5, .mv 4, .mv 5] 20 (0, 0) [(0, 256, some 1), (1, 4, some 4), (2, 4, some 4), (3, 256, some 1), (4, 1024, some 3), (5, 16, some 0), (4, 768, some 0), (5, 12, some 3)]
def cCol_3_4_5_refl : Fin 6 → Bool := ![false, false, false, false, false, false]
def cCol_3_4_0 : Cert 6 := simCert ![(0, -1), (0, -2), (3, 1), (3, 2), (1, 0), (2, 0)] [.lk 0 256 (some 1), .lk 1 4 (some 4), .lk 2 4 (some 4), .lk 3 256 (some 1), .lk 4 1 (some 3), .lk 5 64 (some 0), .mv 1, .mv 3, .mv 4, .mv 5, .junk 1, .junk 3, .junk 4, .junk 5, .mv 1, .mv 3, .mv 4, .mv 5, .mv 0, .mv 2, .junk 0, .junk 2, .lk 4 768 (some 0), .lk 5 12 (some 3), .mv 0, .mv 2, .mv 4, .mv 5, .junk 4, .junk 5, .mv 4, .mv 5, .lk 4 1 (some 3), .lk 5 64 (some 0), .mv 4, .mv 5, .junk 4, .junk 5, .mv 4, .mv 5] 20 (0, 0) [(0, 256, some 1), (1, 4, some 4), (2, 4, some 4), (3, 256, some 1), (4, 1, some 3), (5, 64, some 0), (4, 768, some 0), (5, 12, some 3)]
def cCol_3_4_0_refl : Fin 6 → Bool := ![false, false, false, false, false, false]
def cCol_3_4_1 : Cert 6 := simCert ![(0, -1), (0, -2), (2, 2), (2, 3), (1, 0), (1, 1)] [.lk 0 256 (some 1), .lk 1 4 (some 4), .lk 2 4 (some 4), .lk 3 256 (some 1), .lk 4 4 (some 3), .lk 5 256 (some 0), .mv 1, .mv 3, .mv 4, .mv 5, .junk 1, .junk 3, .junk 4, .junk 5, .mv 1, .mv 3, .mv 4, .mv 5, .mv 0, .mv 2, .junk 0, .junk 2, .lk 4 768 (some 0), .lk 5 12 (some 3), .mv 0, .mv 2, .mv 4, .mv 5, .junk 4, .junk 5, .mv 4, .mv 5, .lk 4 4 (some 3), .lk 5 256 (some 0), .mv 4, .mv 5, .junk 4, .junk 5, .mv 4, .mv 5] 20 (0, 0) [(0, 256, some 1), (1, 4, some 4), (2, 4, some 4), (3, 256, some 1), (4, 4, some 3), (5, 256, some 0), (4, 768, some 0), (5, 12, some 3)]
def cCol_3_4_1_refl : Fin 6 → Bool := ![false, false, false, false, false, false]
def cA2_3_1 : Cert 3 := simCert ![(0, 0), (1, 0), (-2, 0)] [.lk 0 1 (some 3), .lk 1 64 (some 0), .mv 0, .junk 0, .mv 0, .lk 0 64 (some 0), .lk 2 1 (some 3), .mv 0, .junk 0, .mv 0, .lk 0 1 (some 3), .mv 0, .junk 0, .mv 0, .lk 0 64 (some 0), .mv 0, .junk 0, .mv 0, .lk 0 1 (some 3), .mv 0, .junk 0, .mv 0, .lk 0 64 (some 0), .mv 0, .junk 0, .mv 0, .lk 0 1 (some 3), .mv 0, .junk 0, .mv 0, .lk 0 64 (some 0), .mv 0, .junk 0, .mv 0, .lk 0 1 (some 3), .mv 0, .junk 0, .mv 0, .lk 0 64 (some 0), .mv 1, .junk 1, .mv 0, .junk 0, .mv 0, .lk 0 2 (some 1), .mv 0, .junk 0, .mv 0, .lk 0 2048 (some 0), .mv 0, .junk 0, .mv 0, .lk 0 512 (some 5), .mv 0, .junk 0, .mv 0, .lk 0 192 (some 4), .mv 0, .junk 0, .mv 0, .lk 0 32 (some 3), .mv 0, .junk 0, .mv 0, .lk 0 8 (some 2), .mv 0, .junk 0, .mv 0, .lk 0 2 (some 1), .mv 2, .junk 2, .mv 0, .mv 2, .junk 0, .mv 0, .lk 0 2048 (some 0), .mv 0, .junk 0, .mv 0, .lk 0 512 (some 5), .mv 0, .junk 0, .mv 0, .mv 1, .lk 0 192 (some 4), .junk 1, .mv 0, .junk 0, .mv 0, .lk 0 32 (some 3), .mv 0, .junk 0, .mv 0, .lk 0 8 (some 2), .mv 0, .junk 0, .mv 0, .lk 0 2 (some 1), .mv 0] 73 (0, 0) [(0, 1, some 3), (0, 2, some 1), (0, 8, some 2), (0, 32, some 3), (0, 64, some 0), (0, 192, some 4), (0, 512, some 5), (0, 2048, some 0), (1, 64, some 0), (2, 1, some 3)]
def cA2_3_1_refl : Fin 3 → Bool := ![false, false, false]
def cA2_3_6 : Cert 7 := simCert ![(-1, 0), (-2, 0), (0, -2), (0, -3), (0, 2), (0, 1), (2, -1)] [.lk 0 64 (some 0), .lk 1 1 (some 3), .lk 2 256 (some 1), .lk 3 4 (some 4), .lk 4 256 (some 1), .lk 5 4 (some 4), .mv 0, .junk 0, .mv 0, .lk 0 4 (some 4), .mv 4, .junk 4, .mv 0, .junk 0, .mv 5, .junk 5, .mv 0, .lk 0 256 (some 1), .mv 5, .lk 5 256 (some 1), .mv 0, .junk 0, .mv 5, .junk 5, .mv 0, .junk 0, .mv 4, .mv 0, .junk 0, .mv 5, .mv 2, .junk 2, .mv 0, .lk 0 4 (some 4), .lk 5 256 (some 1), .mv 2, .lk 2 4 (some 4), .mv 0, .junk 0, .mv 0, .junk 0, .mv 0, .junk 0, .mv 5, .junk 5, .mv 5, .lk 4 256 (some 1), .lk 5 4 (some 4), .mv 0, .junk 0, .mv 0, .junk 0, .mv 5, .junk 5, .mv 5, .lk 5 512 none, .mv 0, .junk 0, .mv 5, .lk 5 512 none, .mv 0, .junk 0, .mv 4, .junk 4, .mv 0, .junk 0, .mv 1, .junk 1, .mv 0, .junk 0, .mv 5, .lk 5 512 none, .mv 5, .lk 5 512 none, .mv 0, .junk 0, .mv 5, .lk 5 512 none, .mv 0, .junk 0, .mv 0, .junk 0, .mv 0, .junk 0, .mv 0, .junk 0, .mv 5, .lk 5 512 none, .mv 4, .mv 5, .lk 5 512 none, .mv 0, .junk 0, .mv 1, .mv 5, .lk 5 512 none, .mv 5, .lk 5 512 none, .mv 0, .junk 0, .mv 5, .lk 5 512 none, .mv 0, .junk 0, .mv 0, .junk 0, .mv 0, .junk 0, .mv 0, .junk 0, .mv 5, .lk 5 512 none, .mv 5, .lk 5 512 none, .mv 5, .lk 5 512 none, .mv 0, .junk 0, .mv 0, .junk 0, .mv 5, .lk 5 512 none, .mv 5, .lk 5 512 none, .mv 0, .junk 0, .mv 0, .junk 0, .mv 5, .lk 5 512 none, .mv 0, .junk 0, .mv 0, .junk 0, .mv 0, .junk 0, .mv 0, .junk 0, .mv 0, .mv 2, .junk 0, .junk 2, .mv 2, .mv 3, .lk 2 512 none, .junk 3, .mv 0, .mv 3, .lk 0 256 (some 1), .mv 0, .mv 2, .junk 0, .lk 2 8 none, .mv 0, .lk 0 4 (some 4), .mv 5, .mv 0, .junk 0, .lk 5 512 none, .mv 0] 148 (0, 0) [(0, 4, some 4), (0, 64, some 0), (0, 256, some 1), (1, 1, some 3), (2, 4, some 4), (2, 8, none), (2, 256, some 1), (2, 512, none), (3, 4, some 4), (4, 256, some 1), (5, 4, some 4), (5, 256, some 1), (5, 512, none)]
def cA2_3_6_refl : Fin 7 → Bool := ![false, false, false, false, false, false, false]

theorem cTri3_ok : cTri3.Ok := by decide +kernel
theorem cDead_2_0_ok : cDead_2_0.Ok := by decide +kernel
theorem cDead_2_6_ok : cDead_2_6.Ok := by decide +kernel
theorem cDead_3_0_ok : cDead_3_0.Ok := by decide +kernel
theorem cDead_3_6_ok : cDead_3_6.Ok := by decide +kernel
theorem cPP_2_2_ok : cPP_2_2.Ok := by decide +kernel
theorem cPP_2_3_ok : cPP_2_3.Ok := by decide +kernel
theorem cPP_2_4_ok : cPP_2_4.Ok := by decide +kernel
theorem cPP_3_2_ok : cPP_3_2.Ok := by decide +kernel
theorem cPP_3_3_ok : cPP_3_3.Ok := by decide +kernel
theorem cPP_3_4_ok : cPP_3_4.Ok := by decide +kernel
theorem cA2_2_0_ok : cA2_2_0.Ok := by decide +kernel
theorem cA2_2_1_ok : cA2_2_1.Ok := by decide +kernel
theorem cA2_2_2_ok : cA2_2_2.Ok := by decide +kernel
theorem cA2_2_3_ok : cA2_2_3.Ok := by decide +kernel
theorem cA2_2_4_ok : cA2_2_4.Ok := by decide +kernel
theorem cA2_2_5_ok : cA2_2_5.Ok := by decide +kernel
theorem cA2_2_6_ok : cA2_2_6.Ok := by decide +kernel
theorem cA2_3_0_ok : cA2_3_0.Ok := by decide +kernel
theorem cA2_3_2_ok : cA2_3_2.Ok := by decide +kernel
theorem cA2_3_3_ok : cA2_3_3.Ok := by decide +kernel
theorem cA2_3_4_ok : cA2_3_4.Ok := by decide +kernel
theorem cA2_3_5_ok : cA2_3_5.Ok := by decide +kernel
theorem cA2_4_0_ok : cA2_4_0.Ok := by decide +kernel
theorem cA2_4_1_ok : cA2_4_1.Ok := by decide +kernel
theorem cA2_4_2_ok : cA2_4_2.Ok := by decide +kernel
theorem cA2_4_3_ok : cA2_4_3.Ok := by decide +kernel
theorem cA2_4_4_ok : cA2_4_4.Ok := by decide +kernel
theorem cA2_4_5_ok : cA2_4_5.Ok := by decide +kernel
theorem cA2_4_6_ok : cA2_4_6.Ok := by decide +kernel
theorem cCol_2_2_5_ok : cCol_2_2_5.Ok := by decide +kernel
theorem cCol_2_2_0_ok : cCol_2_2_0.Ok := by decide +kernel
theorem cCol_2_2_1_ok : cCol_2_2_1.Ok := by decide +kernel
theorem cCol_2_3_5_ok : cCol_2_3_5.Ok := by decide +kernel
theorem cCol_2_3_0_ok : cCol_2_3_0.Ok := by decide +kernel
theorem cCol_2_3_1_ok : cCol_2_3_1.Ok := by decide +kernel
theorem cCol_2_4_5_ok : cCol_2_4_5.Ok := by decide +kernel
theorem cCol_2_4_0_ok : cCol_2_4_0.Ok := by decide +kernel
theorem cCol_2_4_1_ok : cCol_2_4_1.Ok := by decide +kernel
theorem cCol_3_2_5_ok : cCol_3_2_5.Ok := by decide +kernel
theorem cCol_3_2_0_ok : cCol_3_2_0.Ok := by decide +kernel
theorem cCol_3_2_1_ok : cCol_3_2_1.Ok := by decide +kernel
theorem cCol_3_3_5_ok : cCol_3_3_5.Ok := by decide +kernel
theorem cCol_3_3_0_ok : cCol_3_3_0.Ok := by decide +kernel
theorem cCol_3_3_1_ok : cCol_3_3_1.Ok := by decide +kernel
theorem cCol_3_4_5_ok : cCol_3_4_5.Ok := by decide +kernel
theorem cCol_3_4_0_ok : cCol_3_4_0.Ok := by decide +kernel
theorem cCol_3_4_1_ok : cCol_3_4_1.Ok := by decide +kernel
theorem cA2_3_1_ok : cA2_3_1.Ok := by decide +kernel
theorem cA2_3_6_ok : cA2_3_6.Ok := by decide +kernel

/-! ## Theorem 1: No mixed chirality on adjacent 1-neighbour views (`tri3`, all programs) -/

theorem no_mixed_oneView (P : Program)
    (h : ∀ w, model_event_driven.admits P w → w.n ≤ 3 → model_event_driven.Solves P w)
    (e : ZMod 6) :
    ¬ (P (oneView e) = .expand (e + 2) ∧ P (oneView (e + 1)) = .expand (e + 5)) := by
  rintro ⟨h0, h1⟩
  let τ : Fin 3 → LocalOrientation := ![⟨e, false⟩, ⟨e - 2, false⟩, ⟨e - 4, false⟩]
  have ha : ∀ x ∈ cTri3.ent, Answers P τ x := by
    intro x hx
    have hmem : x = (0, 1, some 2) ∨ x = (1, 64, some 1) ∨ x = (1, 16, some 4) ∨
        x = (2, 1024, some 3) ∨ x = (0, 4, some 5) ∨ x = (2, 256, some 0) := by
      simpa [cTri3, simCert, simTrace, mkCert] using hx
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
    · unfold Answers
      rw [map_singleDecode (τ 0) (s := 1) (d := 0) (by decide)]
      simpa [τ, LocalOrientation.toGlobal, act, oneView_eq_singleView] using h0
    · unfold Answers
      rw [map_singleDecode (τ 1) (s := 1) (d := 3) (by decide)]
      have he1 : (τ 1).toGlobal 3 = e + 1 := by fin_cases e <;> simp [τ, LocalOrientation.toGlobal] <;> rfl
      have he2 : (τ 1).toGlobal 1 = e + 5 := by fin_cases e <;> simp [τ, LocalOrientation.toGlobal] <;> rfl
      rw [he1, Option.map_some, he2]; exact h1
    · unfold Answers
      rw [map_singleDecode (τ 1) (s := 1) (d := 2) (by decide)]
      have he1 : (τ 1).toGlobal 2 = e := by fin_cases e <;> simp [τ, LocalOrientation.toGlobal] <;> rfl
      have he2 : (τ 1).toGlobal 4 = e + 2 := by fin_cases e <;> simp [τ, LocalOrientation.toGlobal] <;> rfl
      rw [he1, Option.map_some, he2]; exact h0
    · unfold Answers
      rw [map_singleDecode (τ 2) (s := 1) (d := 5) (by decide)]
      have he1 : (τ 2).toGlobal 5 = e + 1 := by fin_cases e <;> simp [τ, LocalOrientation.toGlobal] <;> rfl
      have he2 : (τ 2).toGlobal 3 = e + 5 := by fin_cases e <;> simp [τ, LocalOrientation.toGlobal] <;> rfl
      rw [he1, Option.map_some, he2]; exact h1
    · unfold Answers
      rw [map_singleDecode (τ 0) (s := 1) (d := 1) (by decide)]
      simpa [τ, LocalOrientation.toGlobal, act, oneView_eq_singleView] using h1
    · unfold Answers
      rw [map_singleDecode (τ 2) (s := 1) (d := 4) (by decide)]
      have he1 : (τ 2).toGlobal 4 = e := by fin_cases e <;> simp [τ, LocalOrientation.toGlobal] <;> rfl
      have he2 : (τ 2).toGlobal 0 = e + 2 := by fin_cases e <;> simp [τ, LocalOrientation.toGlobal] <;> rfl
      rw [he1, Option.map_some, he2]; exact h0
  obtain ⟨hadm, hns⟩ := cTri3.defeats cTri3_ok P τ ha
  exact hns (h _ hadm (by decide))

/-! ## Theorem 2: No rotation-equivariant program on 1-neighbour views solves EDAtOnce -/

/-- A program is rotation-equivariant on the three 1-neighbour views (`oneView`, `twoView`,
`threeView`) if rotating any of those views rotates its answer by the same angle. No reflection
symmetry is assumed, and views with two or more neighbours are unconstrained. -/
def RotEquiv1 (P : Program) : Prop :=
  (∃ a1 : Option (ZMod 6), ∀ e, P (oneView e) = act (a1.map (e + ·))) ∧
  (∃ a3 : Option (ZMod 6), ∀ e, P (threeView e) = act (a3.map (e + ·))) ∧
  (∃ a2 : Option (ZMod 6), ∀ e, P (twoView e) = act (a2.map (e + ·)))

/-- Helper: defeat `P` using a single certificate `C` verified by `rotEntOk`. -/
theorem defeat_rot {n : ℕ} {P : Program} {a1 : ZMod 6} {a3 a2 : Option (ZMod 6)}
    (h1 : ∀ e, P (oneView e) = .expand (e + a1))
    (h3 : ∀ e, P (threeView e) = act (a3.map (e + ·)))
    (h2 : ∀ e, P (twoView e) = act (a2.map (e + ·)))
    (C : Cert n) (hC : C.Ok) (τ : Fin n → LocalOrientation)
    (hok : rotEntOk a1 a3 a2 τ C.ent = true) :
    ∃ w, model_event_driven.admits P w ∧ ¬ model_event_driven.Solves P w :=
  ⟨C.world, C.defeats hC P τ (rotEntOk_sound h1 h3 h2 hok)⟩

theorem no_rot_equivariant_solver (P : Program) (heq : RotEquiv1 P) :
    ∃ w, model_event_driven.admits P w ∧ ¬ model_event_driven.Solves P w := by
  by_contra h
  push Not at h
  have hsmall : ∀ w, model_event_driven.admits P w → w.n ≤ 3 → model_event_driven.Solves P w :=
    fun w hw _ => h w hw
  obtain ⟨⟨a1o, h1o⟩, ⟨a3, h3⟩, ⟨a2, h2⟩⟩ := heq
  have hturn := turns_away P hsmall 0
  have h1_cases : (∀ e, P (oneView e) = .expand (e + 2)) ∨
      (∀ e, P (oneView e) = .expand (e + 3)) ∨
      (∀ e, P (oneView e) = .expand (e + 4)) := by
    cases a1o with
    | none =>
      have := h1o 0
      simp [act] at this
      rcases hturn with ht | ht | ht <;> rw [this] at ht <;> cases ht
    | some a1 =>
      have h0 := h1o 0
      simp [act] at h0
      rcases hturn with ht | ht | ht
      · have ha : a1 = 2 := by rw [h0] at ht; injection ht
        left; intro e; simpa [ha, act] using h1o e
      · have ha : a1 = 3 := by rw [h0] at ht; injection ht
        right; left; intro e; simpa [ha, act] using h1o e
      · have ha : a1 = 4 := by rw [h0] at ht; injection ht
        right; right; intro e; simpa [ha, act] using h1o e
  -- Helper to dispatch all (a1, a3, a2) cases via our 31 verified certificates!
  have go : ∀ a1 : ZMod 6, (a1 = 2 ∨ a1 = 3 ∨ a1 = 4) →
      (∀ e, P (oneView e) = .expand (e + a1)) → False := by
    intro a1 ha1 h1
    have useCert : ∀ {n : ℕ} (C : Cert n), C.Ok → (τ : Fin n → LocalOrientation) →
        rotEntOk a1 a3 a2 τ C.ent = true → False := by
      intro n C hC τ hok
      obtain ⟨w, hw, hns⟩ := defeat_rot h1 h3 h2 C hC τ hok
      exact hns (h w hw)
    rcases ha1 with rfl | rfl | rfl
    · -- a1 = 2
      cases a3 with
      | none => exact useCert cDead_2_6 cDead_2_6_ok (reflFrames false cDead_2_6_refl) (by cases a2 with | none => decide | some d => fin_cases d <;> decide)
      | some d3 =>
        fin_cases d3
        · exact useCert cDead_2_0 cDead_2_0_ok (reflFrames false cDead_2_0_refl) (by cases a2 with | none => decide | some d => fin_cases d <;> decide)
        · -- a3 = 1
          cases a2 with
          | none => exact useCert cA2_2_6 cA2_2_6_ok (reflFrames false cA2_2_6_refl) (by decide)
          | some d2 =>
            fin_cases d2
            · exact useCert cA2_2_0 cA2_2_0_ok (reflFrames false cA2_2_0_refl) (by decide)
            · exact useCert cA2_2_1 cA2_2_1_ok (reflFrames false cA2_2_1_refl) (by decide)
            · exact useCert cA2_2_2 cA2_2_2_ok (reflFrames false cA2_2_2_refl) (by decide)
            · exact useCert cA2_2_3 cA2_2_3_ok (reflFrames false cA2_2_3_refl) (by decide)
            · exact useCert cA2_2_4 cA2_2_4_ok (reflFrames false cA2_2_4_refl) (by decide)
            · exact useCert cA2_2_5 cA2_2_5_ok (reflFrames false cA2_2_5_refl) (by decide)
        · exact useCert cPP_2_2 cPP_2_2_ok (reflFrames false cPP_2_2_refl) (by cases a2 with | none => decide | some d => fin_cases d <;> decide)
        · exact useCert cPP_2_3 cPP_2_3_ok (reflFrames false cPP_2_3_refl) (by cases a2 with | none => decide | some d => fin_cases d <;> decide)
        · exact useCert cPP_2_4 cPP_2_4_ok (reflFrames false cPP_2_4_refl) (by cases a2 with | none => decide | some d => fin_cases d <;> decide)
        · -- a3 = 5: reflection of a1 = 4, a3 = 1!
          cases a2 with
          | none => exact useCert cA2_4_6 cA2_4_6_ok (reflFrames true cA2_4_6_refl) (by decide)
          | some d2 =>
            fin_cases d2
            · exact useCert cA2_4_0 cA2_4_0_ok (reflFrames true cA2_4_0_refl) (by decide)
            · exact useCert cA2_4_5 cA2_4_5_ok (reflFrames true cA2_4_5_refl) (by decide)
            · exact useCert cA2_4_4 cA2_4_4_ok (reflFrames true cA2_4_4_refl) (by decide)
            · exact useCert cA2_4_3 cA2_4_3_ok (reflFrames true cA2_4_3_refl) (by decide)
            · exact useCert cA2_4_2 cA2_4_2_ok (reflFrames true cA2_4_2_refl) (by decide)
            · exact useCert cA2_4_1 cA2_4_1_ok (reflFrames true cA2_4_1_refl) (by decide)
    · -- a1 = 3
      cases a3 with
      | none => exact useCert cDead_3_6 cDead_3_6_ok (reflFrames false cDead_3_6_refl) (by cases a2 with | none => decide | some d => fin_cases d <;> decide)
      | some d3 =>
        fin_cases d3
        · exact useCert cDead_3_0 cDead_3_0_ok (reflFrames false cDead_3_0_refl) (by cases a2 with | none => decide | some d => fin_cases d <;> decide)
        · -- a3 = 1
          cases a2 with
          | none => exact useCert cA2_3_6 cA2_3_6_ok (reflFrames false cA2_3_6_refl) (by decide)
          | some d2 =>
            fin_cases d2
            · exact useCert cA2_3_0 cA2_3_0_ok (reflFrames false cA2_3_0_refl) (by decide)
            · exact useCert cA2_3_1 cA2_3_1_ok (reflFrames false cA2_3_1_refl) (by decide)
            · exact useCert cA2_3_2 cA2_3_2_ok (reflFrames false cA2_3_2_refl) (by decide)
            · exact useCert cA2_3_3 cA2_3_3_ok (reflFrames false cA2_3_3_refl) (by decide)
            · exact useCert cA2_3_4 cA2_3_4_ok (reflFrames false cA2_3_4_refl) (by decide)
            · exact useCert cA2_3_5 cA2_3_5_ok (reflFrames false cA2_3_5_refl) (by decide)
        · exact useCert cPP_3_2 cPP_3_2_ok (reflFrames false cPP_3_2_refl) (by cases a2 with | none => decide | some d => fin_cases d <;> decide)
        · exact useCert cPP_3_3 cPP_3_3_ok (reflFrames false cPP_3_3_refl) (by cases a2 with | none => decide | some d => fin_cases d <;> decide)
        · exact useCert cPP_3_4 cPP_3_4_ok (reflFrames false cPP_3_4_refl) (by cases a2 with | none => decide | some d => fin_cases d <;> decide)
        · -- a3 = 5: reflection of a1 = 3, a3 = 1!
          cases a2 with
          | none => exact useCert cA2_3_6 cA2_3_6_ok (reflFrames true cA2_3_6_refl) (by decide)
          | some d2 =>
            fin_cases d2
            · exact useCert cA2_3_0 cA2_3_0_ok (reflFrames true cA2_3_0_refl) (by decide)
            · exact useCert cA2_3_5 cA2_3_5_ok (reflFrames true cA2_3_5_refl) (by decide)
            · exact useCert cA2_3_4 cA2_3_4_ok (reflFrames true cA2_3_4_refl) (by decide)
            · exact useCert cA2_3_3 cA2_3_3_ok (reflFrames true cA2_3_3_refl) (by decide)
            · exact useCert cA2_3_2 cA2_3_2_ok (reflFrames true cA2_3_2_refl) (by decide)
            · exact useCert cA2_3_1 cA2_3_1_ok (reflFrames true cA2_3_1_refl) (by decide)
    · -- a1 = 4: reflection of a1 = 2 for dead/pp/a3=5, direct for a3=1!
      cases a3 with
      | none => exact useCert cDead_2_6 cDead_2_6_ok (reflFrames true cDead_2_6_refl) (by cases a2 with | none => decide | some d => fin_cases d <;> decide)
      | some d3 =>
        fin_cases d3
        · exact useCert cDead_2_0 cDead_2_0_ok (reflFrames true cDead_2_0_refl) (by cases a2 with | none => decide | some d => fin_cases d <;> decide)
        · -- a3 = 1
          cases a2 with
          | none => exact useCert cA2_4_6 cA2_4_6_ok (reflFrames false cA2_4_6_refl) (by decide)
          | some d2 =>
            fin_cases d2
            · exact useCert cA2_4_0 cA2_4_0_ok (reflFrames false cA2_4_0_refl) (by decide)
            · exact useCert cA2_4_1 cA2_4_1_ok (reflFrames false cA2_4_1_refl) (by decide)
            · exact useCert cA2_4_2 cA2_4_2_ok (reflFrames false cA2_4_2_refl) (by decide)
            · exact useCert cA2_4_3 cA2_4_3_ok (reflFrames false cA2_4_3_refl) (by decide)
            · exact useCert cA2_4_4 cA2_4_4_ok (reflFrames false cA2_4_4_refl) (by decide)
            · exact useCert cA2_4_5 cA2_4_5_ok (reflFrames false cA2_4_5_refl) (by decide)
        · exact useCert cPP_2_4 cPP_2_4_ok (reflFrames true cPP_2_4_refl) (by cases a2 with | none => decide | some d => fin_cases d <;> decide)
        · exact useCert cPP_2_3 cPP_2_3_ok (reflFrames true cPP_2_3_refl) (by cases a2 with | none => decide | some d => fin_cases d <;> decide)
        · exact useCert cPP_2_2 cPP_2_2_ok (reflFrames true cPP_2_2_refl) (by cases a2 with | none => decide | some d => fin_cases d <;> decide)
        · -- a3 = 5: reflection of a1 = 2, a3 = 1!
          cases a2 with
          | none => exact useCert cA2_2_6 cA2_2_6_ok (reflFrames true cA2_2_6_refl) (by decide)
          | some d2 =>
            fin_cases d2
            · exact useCert cA2_2_0 cA2_2_0_ok (reflFrames true cA2_2_0_refl) (by decide)
            · exact useCert cA2_2_5 cA2_2_5_ok (reflFrames true cA2_2_5_refl) (by decide)
            · exact useCert cA2_2_4 cA2_2_4_ok (reflFrames true cA2_2_4_refl) (by decide)
            · exact useCert cA2_2_3 cA2_2_3_ok (reflFrames true cA2_2_3_refl) (by decide)
            · exact useCert cA2_2_2 cA2_2_2_ok (reflFrames true cA2_2_2_refl) (by decide)
            · exact useCert cA2_2_1 cA2_2_1_ok (reflFrames true cA2_2_1_refl) (by decide)
  rcases h1_cases with h1 | h1 | h1
  · exact go 2 (Or.inl rfl) h1
  · exact go 3 (Or.inr (Or.inl rfl)) h1
  · exact go 4 (Or.inr (Or.inr rfl)) h1

/-! ## Theorem 3: Away `threeView` is impossible when the opposite direction is in `im(oneView)` (all programs) -/

/-- Compute per-particle frames for a 6-particle `cCol` certificate: particles 0..3 read `oneView 0`,
particle 4 has rotation `m`, particle 5 has rotation `m + 3`. -/
def colFrames (m : ZMod 6) (flip03 : Bool) (ent : List (Fin 6 × ℕ × Option (ZMod 6)))
    (r : Fin 6 → Bool) : Fin 6 → LocalOrientation := fun i =>
  if i = 4 then ⟨m, false⟩
  else if i = 5 then ⟨m + 3, false⟩
  else
    let d0 : ZMod 6 :=
      match ent.find? (fun x => x.1 == i) with
      | some x => match singleDecode x.2.1 with | some (_, d) => d | none => 0
      | none => 0
    if Bool.xor flip03 (r i) then ⟨d0, true⟩ else ⟨-d0, false⟩

/-- Check that every entry of a `cCol` certificate uses only `P (oneView 0) = .expand a1_0`,
`P (oneView u) = .expand (m + 3)` and `P (threeView d) = .expand m`. -/
def colEntOk (a1_0 d u m : ZMod 6) (τ : Fin 6 → LocalOrientation)
    (ent : List (Fin 6 × ℕ × Option (ZMod 6))) : Bool :=
  ent.all fun x =>
    match singleDecode x.2.1 with
    | none => false
    | some (s, dg) =>
      let e := (τ x.1).toGlobal dg
      let out := x.2.2.map (τ x.1).toGlobal
      if x.1.val < 4 then
        decide (s = 1 ∧ e = 0 ∧ out = some a1_0)
      else
        decide ((s = 1 ∧ e = u ∧ out = some (m + 3)) ∨ (s = 3 ∧ e = d ∧ out = some m))

theorem colEntOk_sound {P : Program} {a1_0 d u m : ZMod 6} {τ : Fin 6 → LocalOrientation}
    {ent : List (Fin 6 × ℕ × Option (ZMod 6))}
    (h0 : P (oneView 0) = .expand a1_0)
    (hu : P (oneView u) = .expand (m + 3))
    (hd : P (threeView d) = .expand m)
    (hok : colEntOk a1_0 d u m τ ent = true) :
    ∀ x ∈ ent, Answers P τ x := by
  intro x hx
  have hmem := (List.all_eq_true.1 hok) x hx
  unfold Answers
  cases hdec : singleDecode x.2.1 with
  | none => simp [hdec] at hmem
  | some p =>
    rcases p with ⟨s, dg⟩
    rw [map_singleDecode (τ x.1) hdec]
    simp only [hdec] at hmem
    split_ifs at hmem with hi
    · simp only [decide_eq_true_eq] at hmem
      obtain ⟨rfl, he, hout⟩ := hmem
      rw [he, hout]; exact h0
    · simp only [decide_eq_true_eq] at hmem
      rcases hmem with ⟨rfl, he, hout⟩ | ⟨rfl, he, hout⟩
      · rw [he, hout]; exact hu
      · rw [he, hout]; exact hd

theorem zmod6_hu_rel : ∀ m u : ZMod 6,
    (m + 3 = u + 2 ∨ m + 3 = u + 3 ∨ m + 3 = u + 4) → (u - m = 5 ∨ u - m = 0 ∨ u - m = 1) := by
  decide

theorem zmod6_hd_rel : ∀ d m : ZMod 6,
    (m = d + 2 ∨ m = d + 3 ∨ m = d + 4) → (d - m = 2 ∨ d - m = 3 ∨ d - m = 4) := by
  decide

theorem zmod6_sub_add : ∀ a b : ZMod 6, a = (a - b) + b := by decide

/-- **No away `threeView` when the opposite direction is in the image of `oneView`** (for any
program, with no equivariance assumption): if `P` scatters all admitted starts of at most 6
particles, `m ∈ {d + 2, d + 3, d + 4}`, and `P (oneView u) = .expand (m + 3)`, then
`P (threeView d) ≠ .expand m`. -/
theorem no_away_threeView_when_opp (P : Program)
    (h : ∀ w, model_event_driven.admits P w → w.n ≤ 6 → model_event_driven.Solves P w)
    (d m u : ZMod 6) (haway : m = d + 2 ∨ m = d + 3 ∨ m = d + 4)
    (hu : P (oneView u) = .expand (m + 3)) :
    P (threeView d) ≠ .expand m := by
  intro hd
  have hsmall3 : ∀ w, model_event_driven.admits P w → w.n ≤ 3 → model_event_driven.Solves P w :=
    fun w hw hn => h w hw (by omega)
  have hu_away := turns_away P hsmall3 u
  have hu_rel : u - m = 5 ∨ u - m = 0 ∨ u - m = 1 := by
    rw [hu] at hu_away
    refine zmod6_hu_rel m u ?_
    rcases hu_away with h1 | h1 | h1 <;> [left; (right; left); (right; right)] <;>
      injection h1
  have hd_rel : d - m = 2 ∨ d - m = 3 ∨ d - m = 4 := zmod6_hd_rel d m haway
  have h0_cases := turns_away P hsmall3 0
  have useCol : ∀ (a1_0 d0 u0 : ZMod 6) (C : Cert 6), C.Ok → (flip03 : Bool) → (r : Fin 6 → Bool) →
      P (oneView 0) = .expand a1_0 →
      P (oneView (u0 + m)) = .expand (m + 3) →
      P (threeView (d0 + m)) = .expand m →
      (∀ m' : ZMod 6, colEntOk a1_0 (d0 + m') (u0 + m') m' (colFrames m' flip03 C.ent r) C.ent = true) → False := by
    intro a1_0 d0 u0 C hC flip03 r h0 hu' hd' hok
    obtain ⟨hadm, hns⟩ := C.defeats hC P (colFrames m flip03 C.ent r) (colEntOk_sound h0 hu' hd' (hok m))
    exact hns (h _ hadm (Nat.le_refl 6))
  have hdm : d = (d - m) + m := zmod6_sub_add d m
  have hum : u = (u - m) + m := zmod6_sub_add u m
  rw [hdm] at hd
  rw [hum] at hu
  rcases h0_cases with h0 | h0 | h0
  · -- a1_0 = 2
    simp only [zero_add] at h0
    rcases hd_rel with hdd | hdd | hdd <;> rcases hu_rel with huu | huu | huu <;>
      (rw [hdd] at hd; rw [huu] at hu)
    · exact useCol 2 2 5 cCol_2_2_5 cCol_2_2_5_ok false cCol_2_2_5_refl h0 hu hd (by decide)
    · exact useCol 2 2 0 cCol_2_2_0 cCol_2_2_0_ok false cCol_2_2_0_refl h0 hu hd (by decide)
    · exact useCol 2 2 1 cCol_2_2_1 cCol_2_2_1_ok false cCol_2_2_1_refl h0 hu hd (by decide)
    · exact useCol 2 3 5 cCol_2_3_5 cCol_2_3_5_ok false cCol_2_3_5_refl h0 hu hd (by decide)
    · exact useCol 2 3 0 cCol_2_3_0 cCol_2_3_0_ok false cCol_2_3_0_refl h0 hu hd (by decide)
    · exact useCol 2 3 1 cCol_2_3_1 cCol_2_3_1_ok false cCol_2_3_1_refl h0 hu hd (by decide)
    · exact useCol 2 4 5 cCol_2_4_5 cCol_2_4_5_ok false cCol_2_4_5_refl h0 hu hd (by decide)
    · exact useCol 2 4 0 cCol_2_4_0 cCol_2_4_0_ok false cCol_2_4_0_refl h0 hu hd (by decide)
    · exact useCol 2 4 1 cCol_2_4_1 cCol_2_4_1_ok false cCol_2_4_1_refl h0 hu hd (by decide)
  · -- a1_0 = 3
    simp only [zero_add] at h0
    rcases hd_rel with hdd | hdd | hdd <;> rcases hu_rel with huu | huu | huu <;>
      (rw [hdd] at hd; rw [huu] at hu)
    · exact useCol 3 2 5 cCol_3_2_5 cCol_3_2_5_ok false cCol_3_2_5_refl h0 hu hd (by decide)
    · exact useCol 3 2 0 cCol_3_2_0 cCol_3_2_0_ok false cCol_3_2_0_refl h0 hu hd (by decide)
    · exact useCol 3 2 1 cCol_3_2_1 cCol_3_2_1_ok false cCol_3_2_1_refl h0 hu hd (by decide)
    · exact useCol 3 3 5 cCol_3_3_5 cCol_3_3_5_ok false cCol_3_3_5_refl h0 hu hd (by decide)
    · exact useCol 3 3 0 cCol_3_3_0 cCol_3_3_0_ok false cCol_3_3_0_refl h0 hu hd (by decide)
    · exact useCol 3 3 1 cCol_3_3_1 cCol_3_3_1_ok false cCol_3_3_1_refl h0 hu hd (by decide)
    · exact useCol 3 4 5 cCol_3_4_5 cCol_3_4_5_ok false cCol_3_4_5_refl h0 hu hd (by decide)
    · exact useCol 3 4 0 cCol_3_4_0 cCol_3_4_0_ok false cCol_3_4_0_refl h0 hu hd (by decide)
    · exact useCol 3 4 1 cCol_3_4_1 cCol_3_4_1_ok false cCol_3_4_1_refl h0 hu hd (by decide)
  · -- a1_0 = 4 (flip particles 0..3 of cCol_2_*!)
    simp only [zero_add] at h0
    rcases hd_rel with hdd | hdd | hdd <;> rcases hu_rel with huu | huu | huu <;>
      (rw [hdd] at hd; rw [huu] at hu)
    · exact useCol 4 2 5 cCol_2_2_5 cCol_2_2_5_ok true cCol_2_2_5_refl h0 hu hd (by decide)
    · exact useCol 4 2 0 cCol_2_2_0 cCol_2_2_0_ok true cCol_2_2_0_refl h0 hu hd (by decide)
    · exact useCol 4 2 1 cCol_2_2_1 cCol_2_2_1_ok true cCol_2_2_1_refl h0 hu hd (by decide)
    · exact useCol 4 3 5 cCol_2_3_5 cCol_2_3_5_ok true cCol_2_3_5_refl h0 hu hd (by decide)
    · exact useCol 4 3 0 cCol_2_3_0 cCol_2_3_0_ok true cCol_2_3_0_refl h0 hu hd (by decide)
    · exact useCol 4 3 1 cCol_2_3_1 cCol_2_3_1_ok true cCol_2_3_1_refl h0 hu hd (by decide)
    · exact useCol 4 4 5 cCol_2_4_5 cCol_2_4_5_ok true cCol_2_4_5_refl h0 hu hd (by decide)
    · exact useCol 4 4 0 cCol_2_4_0 cCol_2_4_0_ok true cCol_2_4_0_refl h0 hu hd (by decide)
    · exact useCol 4 4 1 cCol_2_4_1 cCol_2_4_1_ok true cCol_2_4_1_refl h0 hu hd (by decide)

/-! ## Pinned neighbours

A particle that is expanded toward a node stays expanded as long as each of its Moves happens while
that node is occupied: it is *pinned*. A walking particle that comes back to the target node of every
pinned particle again and again keeps them pinned, and sees each of them as a single expanded
neighbour. The adversary builds such a walk from pairs of adjacent contracted particles: in each pair
one particle becomes the pinned one (or the walker) and the other one leaves. -/

/-- The certificate of a walk among pinned neighbours. The particles `2k` and `2k + 1` start as a
pair; `a` lists the start node, the direction of the only neighbour and the direction chosen.
Particle `0` walks, the other even ones are pinned, the odd ones leave. Each entry of `w` is one look
of the walker: the code of its view, its answer and the pinned particles whose target node it
occupies. With `g = false` the walker does not leave its node. -/
def pinCert (n : ℕ) [NeZero n] (g : Bool) (a : List (Node × ZMod 6 × ZMod 6))
    (w : List (ℕ × Option (ZMod 6) × List (Fin n))) : Cert n :=
  let ms := (List.finRange n).filter fun i => decide (i.val ≠ 0 ∧ i.val % 2 = 0)
  let ps := (List.finRange n).filter (fun i => decide (i.val % 2 = 1)) ++ [0]
  let x : Fin n → Node × ZMod 6 × ZMod 6 := fun i => a.getD i.val ((0, 0), 0, 0)
  let start : List (CEv n) :=
    (List.finRange n).map (fun i => CEv.lk i (4 ^ ZMod.val (x i).2.1) (some (x i).2.2)) ++
      ms.map CEv.mv ++ ps.map CEv.mv ++ ps.map CEv.junk ++ ps.map CEv.mv
  let loop : List (CEv n) := w.flatMap fun y =>
    CEv.lk 0 y.1 y.2.1 :: (y.2.2.map CEv.junk ++ CEv.mv 0 :: (y.2.2.map CEv.mv ++
      if g then [CEv.junk 0, CEv.mv 0] else []))
  let evs := start ++ loop
  simCert (fun i => (x i).1) evs start.length (0, 0)
    (evs.filterMap fun e => match e with
      | .lk i c r => some (i, c, r)
      | _ => none)

def pin0 : Ref := ⟨4, pinCert 4 false [((-1, 1), 3, 5), ((-2, 1), 0, 2), ((1, 0), 1, 3), ((1, 1), 4, 0)] [(3, some 0, [2])], by decide +kernel⟩
def pin1 : Ref := ⟨4, pinCert 4 false [((-1, 0), 3, 0), ((-2, 0), 0, 3), ((1, 0), 0, 3), ((2, 0), 3, 0)] [(3, some 0, [2])], by decide +kernel⟩
def pin2 : Ref := ⟨4, pinCert 4 false [((-1, 1), 3, 5), ((-2, 1), 0, 2), ((1, 0), 1, 3), ((1, 1), 4, 0)] [(3, none, [2])], by decide +kernel⟩
def pin3 : Ref := ⟨4, pinCert 4 false [((-1, 0), 3, 0), ((-2, 0), 0, 3), ((1, 0), 0, 3), ((2, 0), 3, 0)] [(3, none, [2])], by decide +kernel⟩
def pin4 : Ref := ⟨4, pinCert 4 true [((0, 2), 2, 4), ((-1, 3), 5, 1), ((1, 0), 0, 2), ((2, 0), 3, 5)] [(3072, some 4, [2]), (2, some 1, [])], by decide +kernel⟩
def pin5 : Ref := ⟨4, pinCert 4 true [((-1, 1), 2, 5), ((-2, 2), 5, 2), ((1, 0), 5, 2), ((2, -1), 2, 5)] [(2, some 1, []), (3072, some 4, [2])], by decide +kernel⟩
def pin6 : Ref := ⟨4, pinCert 4 true [((-1, 0), 2, 0), ((-2, 1), 5, 1), ((1, 0), 0, 2), ((2, 0), 3, 5)] [(2, some 1, []), (3072, some 4, [2])], by decide +kernel⟩
def pin7 : Ref := ⟨6, pinCert 6 true [((-1, 0), 3, 0), ((-2, 0), 0, 3), ((1, 0), 0, 3), ((2, 0), 3, 0), ((-1, 2), 1, 4), ((-1, 3), 4, 1)] [(3, some 2, [2]), (12, some 5, [4])], by decide +kernel⟩
def pin8 : Ref := ⟨6, pinCert 6 true [((0, -1), 3, 1), ((-1, -1), 0, 2), ((1, 0), 1, 3), ((1, 1), 4, 0), ((-1, 2), 2, 4), ((-2, 3), 5, 1)] [(3, some 2, [2]), (12, some 5, [4])], by decide +kernel⟩
def pin9 : Ref := ⟨6, pinCert 6 true [((-1, 0), 3, 0), ((-2, 0), 0, 3), ((1, 0), 0, 3), ((2, 0), 3, 0), ((-2, 2), 2, 5), ((-3, 3), 5, 2)] [(3, some 2, [2]), (48, some 5, [4])], by decide +kernel⟩
def pin10 : Ref := ⟨6, pinCert 6 true [((0, -1), 3, 1), ((-1, -1), 0, 2), ((1, 0), 1, 3), ((1, 1), 4, 0), ((-2, 2), 3, 5), ((-3, 2), 0, 2)] [(3, some 2, [2]), (48, some 5, [4])], by decide +kernel⟩
def pin11 : Ref := ⟨6, pinCert 6 true [((0, -1), 5, 1), ((1, -2), 2, 4), ((1, 0), 1, 3), ((1, 1), 4, 0), ((-2, 1), 4, 0), ((-2, 0), 1, 3)] [(3, some 2, [2]), (192, some 5, [4])], by decide +kernel⟩
def pin12 : Ref := ⟨6, pinCert 6 true [((0, -1), 4, 1), ((0, -2), 1, 4), ((1, 0), 0, 3), ((2, 0), 3, 0), ((-2, 1), 3, 0), ((-3, 1), 0, 3)] [(3, some 2, [2]), (192, some 5, [4])], by decide +kernel⟩
def pin13 : Ref := ⟨6, pinCert 6 true [((-1, 1), 2, 5), ((-2, 2), 5, 2), ((1, 0), 0, 3), ((2, 0), 3, 0), ((-2, 0), 3, 0), ((-3, 0), 0, 3)] [(3, some 3, [2]), (192, some 0, [4])], by decide +kernel⟩
def pin14 : Ref := ⟨6, pinCert 6 true [((0, -1), 4, 1), ((0, -2), 1, 4), ((1, 0), 5, 2), ((2, -1), 2, 5), ((-2, 2), 2, 5), ((-3, 3), 5, 2)] [(2, some 1, []), (3072, some 3, [2]), (48, some 5, [4])], by decide +kernel⟩
def pin15 : Ref := ⟨6, pinCert 6 true [((0, 2), 2, 4), ((-1, 3), 5, 1), ((1, 0), 0, 2), ((2, 0), 3, 5), ((-2, 1), 4, 0), ((-2, 0), 1, 3)] [(3072, some 3, [2]), (192, some 5, [4]), (2, some 1, [])], by decide +kernel⟩
def pin16 : Ref := ⟨6, pinCert 6 true [((-1, 2), 2, 5), ((-2, 3), 5, 2), ((1, 0), 5, 2), ((2, -1), 2, 5), ((-2, 1), 3, 0), ((-3, 1), 0, 3)] [(3072, some 3, [2]), (192, some 5, [4]), (2, some 1, [])], by decide +kernel⟩
def pin17 : Ref := ⟨6, pinCert 6 true [((0, 2), 1, 4), ((0, 3), 4, 0), ((1, 0), 0, 2), ((2, 0), 3, 5), ((-2, 2), 3, 5), ((-3, 2), 0, 2)] [(3072, some 4, [2]), (2, some 2, []), (48, some 0, [4])], by decide +kernel⟩
def pin18 : Ref := ⟨6, pinCert 6 true [((0, 2), 0, 4), ((1, 2), 3, 5), ((1, 0), 0, 2), ((2, 0), 3, 5), ((-2, 2), 3, 5), ((-3, 2), 0, 2)] [(3072, some 4, [2]), (2, some 2, []), (48, some 0, [4])], by decide +kernel⟩
def pin19 : Ref := ⟨6, pinCert 6 true [((-1, 2), 1, 4), ((-1, 3), 4, 1), ((1, 0), 5, 2), ((2, -1), 2, 5), ((-2, 1), 3, 0), ((-3, 1), 0, 3)] [(192, some 0, [4]), (3072, some 4, [2]), (2, some 2, [])], by decide +kernel⟩
def pin20 : Ref := ⟨6, pinCert 6 true [((-1, 2), 1, 5), ((-1, 3), 4, 0), ((1, 0), 0, 2), ((2, 0), 3, 5), ((-2, 1), 4, 0), ((-2, 0), 1, 3)] [(3072, some 4, [2]), (2, some 2, []), (192, some 0, [4])], by decide +kernel⟩
def pin21 : Ref := ⟨8, pinCert 8 true [((0, -1), 5, 2), ((1, -2), 2, 5), ((1, 0), 0, 3), ((2, 0), 3, 0), ((-1, 2), 1, 4), ((-1, 3), 4, 1), ((-2, 0), 3, 0), ((-3, 0), 0, 3)] [(192, some 0, [6]), (3, some 2, [2]), (12, some 4, [4])], by decide +kernel⟩
def pin22 : Ref := ⟨8, pinCert 8 true [((-2, 1), 3, 0), ((-3, 1), 0, 3), ((1, 0), 0, 3), ((2, 0), 3, 0), ((-1, 2), 1, 4), ((-1, 3), 4, 1), ((-1, -1), 4, 1), ((-1, -2), 1, 4)] [(12, some 4, [4]), (768, some 0, [6]), (3, some 2, [2])], by decide +kernel⟩
def pin23 : Ref := ⟨6, pinCert 6 true [((0, 2), 2, 4), ((-1, 3), 5, 1), ((1, 0), 0, 2), ((2, 0), 3, 5), ((-2, 1), 4, 0), ((-2, 0), 1, 3)] [(3072, some 3, [2]), (192, some 4, [4]), (32, some 0, []), (2, some 1, [])], by decide +kernel⟩
def pin24 : Ref := ⟨6, pinCert 6 true [((-1, 2), 2, 5), ((-2, 3), 5, 2), ((1, 0), 5, 2), ((2, -1), 2, 5), ((-2, 1), 3, 0), ((-3, 1), 0, 3)] [(3072, some 3, [2]), (192, some 4, [4]), (32, some 0, []), (2, some 1, [])], by decide +kernel⟩
def pin25 : Ref := ⟨6, pinCert 6 true [((0, 2), 1, 3), ((0, 3), 4, 0), ((1, 0), 0, 2), ((2, 0), 3, 5), ((-2, 2), 4, 0), ((-2, 1), 1, 3)] [(192, some 4, [4]), (32, some 5, []), (2, some 1, []), (3072, some 2, [2])], by decide +kernel⟩
def pin26 : Ref := ⟨6, pinCert 6 true [((0, 2), 1, 4), ((0, 3), 4, 1), ((1, 0), 5, 2), ((2, -1), 2, 5), ((-2, 2), 3, 0), ((-3, 2), 0, 3)] [(3072, some 2, [2]), (192, some 4, [4]), (32, some 5, []), (2, some 1, [])], by decide +kernel⟩
def pin27 : Ref := ⟨6, pinCert 6 true [((0, -1), 4, 1), ((0, -2), 1, 4), ((1, 0), 5, 2), ((2, -1), 2, 5), ((-2, 1), 2, 5), ((-3, 2), 5, 2)] [(2, some 1, []), (3072, some 3, [2]), (128, some 4, []), (48, some 0, [4])], by decide +kernel⟩
def pin28 : Ref := ⟨6, pinCert 6 true [((-1, 2), 1, 5), ((-1, 3), 4, 0), ((1, 0), 0, 2), ((2, 0), 3, 5), ((-2, 1), 3, 5), ((-3, 1), 0, 2)] [(3072, some 3, [2]), (128, some 4, []), (48, some 0, [4]), (2, some 1, [])], by decide +kernel⟩
def pin29 : Ref := ⟨6, pinCert 6 true [((-1, 0), 3, 0), ((-2, 0), 0, 3), ((1, 0), 5, 2), ((2, -1), 2, 5), ((-2, 2), 2, 5), ((-3, 3), 5, 2)] [(2, some 1, []), (3072, some 2, [2]), (128, some 4, []), (48, some 5, [4])], by decide +kernel⟩
def pin30 : Ref := ⟨6, pinCert 6 true [((0, -1), 3, 1), ((-1, -1), 0, 2), ((1, 0), 0, 2), ((2, 0), 3, 5), ((-2, 2), 3, 5), ((-3, 2), 0, 2)] [(2, some 1, []), (3072, some 2, [2]), (128, some 4, []), (48, some 5, [4])], by decide +kernel⟩
def pin31 : Ref := ⟨8, pinCert 8 true [((0, -1), 4, 2), ((0, -2), 1, 3), ((1, 0), 0, 2), ((2, 0), 3, 5), ((-2, 2), 3, 5), ((-3, 2), 0, 2), ((-2, 0), 4, 0), ((-2, -1), 1, 3)] [(192, some 0, [6]), (2, some 1, []), (3072, some 3, [2]), (48, some 4, [4])], by decide +kernel⟩
def pin32 : Ref := ⟨8, pinCert 8 true [((0, 2), 0, 4), ((1, 2), 3, 5), ((1, 0), 0, 2), ((2, 0), 3, 5), ((-2, 3), 3, 5), ((-3, 3), 0, 2), ((-2, 1), 4, 0), ((-2, 0), 1, 3)] [(3072, some 2, [2]), (48, some 4, [4]), (192, some 5, [6]), (2, some 1, [])], by decide +kernel⟩
def pin33 : Ref := ⟨8, pinCert 8 true [((0, 2), 0, 4), ((1, 2), 3, 5), ((1, 0), 0, 2), ((2, 0), 3, 5), ((-2, 2), 3, 5), ((-3, 2), 0, 2), ((-1, -1), 5, 1), ((0, -2), 2, 4)] [(3072, some 3, [2]), (48, some 4, [4]), (768, some 0, [6]), (2, some 1, [])], by decide +kernel⟩
def pin34 : Ref := ⟨6, pinCert 6 true [((-1, 0), 4, 0), ((-1, -1), 1, 3), ((1, 0), 0, 2), ((2, 0), 3, 5), ((-2, 2), 3, 5), ((-3, 2), 0, 2)] [(2, some 2, []), (48, some 1, [4]), (128, some 5, []), (3072, some 4, [2])], by decide +kernel⟩
def pin35 : Ref := ⟨6, pinCert 6 true [((0, -1), 4, 1), ((0, -2), 1, 3), ((1, 0), 0, 2), ((2, 0), 3, 5), ((-2, 2), 3, 5), ((-3, 2), 0, 2)] [(2, some 2, []), (48, some 1, [4]), (128, some 5, []), (3072, some 4, [2])], by decide +kernel⟩
def pin36 : Ref := ⟨6, pinCert 6 true [((-1, 0), 3, 0), ((-2, 0), 0, 3), ((1, 0), 5, 2), ((2, -1), 2, 5), ((-2, 2), 2, 5), ((-3, 3), 5, 2)] [(2, some 2, []), (48, some 1, [4]), (128, some 5, []), (3072, some 4, [2])], by decide +kernel⟩
def pin37 : Ref := ⟨6, pinCert 6 true [((0, -1), 3, 1), ((-1, -1), 0, 2), ((1, 0), 0, 2), ((2, 0), 3, 5), ((-2, 2), 3, 5), ((-3, 2), 0, 2)] [(2, some 2, []), (48, some 1, [4]), (128, some 5, []), (3072, some 4, [2])], by decide +kernel⟩
def pin38 : Ref := ⟨8, pinCert 8 true [((0, -1), 5, 1), ((1, -2), 2, 4), ((1, 0), 0, 2), ((2, 0), 3, 5), ((-2, 1), 4, 0), ((-2, 0), 1, 3), ((-1, 3), 2, 4), ((-2, 4), 5, 1)] [(2, some 2, []), (192, some 1, [4]), (12, some 5, [6]), (3072, some 4, [2])], by decide +kernel⟩
def pin39 : Ref := ⟨8, pinCert 8 true [((0, -1), 4, 1), ((0, -2), 1, 4), ((1, 0), 5, 2), ((2, -1), 2, 5), ((-2, 1), 3, 0), ((-3, 1), 0, 3), ((-1, 3), 1, 4), ((-1, 4), 4, 1)] [(2, some 2, []), (192, some 1, [4]), (12, some 5, [6]), (3072, some 4, [2])], by decide +kernel⟩
def pin40 : Ref := ⟨8, pinCert 8 true [((0, 2), 0, 3), ((1, 2), 3, 0), ((1, 0), 5, 2), ((2, -1), 2, 5), ((-2, 1), 3, 0), ((-3, 1), 0, 3), ((-2, 3), 2, 5), ((-3, 4), 5, 2)] [(48, some 5, [6]), (3072, some 4, [2]), (2, some 2, []), (192, some 1, [4])], by decide +kernel⟩
def pin41 : Ref := ⟨6, pinCert 6 true [((0, -1), 4, 2), ((0, -2), 1, 3), ((1, 0), 0, 2), ((2, 0), 3, 5), ((-2, 1), 3, 5), ((-3, 1), 0, 2)] [(48, some 1, [4]), (128, some 0, []), (3072, some 4, [2]), (2, some 3, [])], by decide +kernel⟩
def pin42 : Ref := ⟨6, pinCert 6 true [((0, -1), 4, 1), ((0, -2), 1, 3), ((1, 0), 0, 2), ((2, 0), 3, 5), ((-2, 1), 3, 5), ((-3, 1), 0, 2)] [(2, some 3, []), (48, some 1, [4]), (128, some 0, []), (3072, some 4, [2])], by decide +kernel⟩
def pin43 : Ref := ⟨6, pinCert 6 true [((0, -1), 5, 2), ((1, -2), 2, 5), ((1, 0), 5, 2), ((2, -1), 2, 5), ((-2, 1), 2, 5), ((-3, 2), 5, 2)] [(48, some 1, [4]), (128, some 0, []), (3072, some 4, [2]), (2, some 3, [])], by decide +kernel⟩
def pin44 : Ref := ⟨6, pinCert 6 true [((0, -1), 5, 1), ((1, -2), 2, 4), ((1, 0), 0, 2), ((2, 0), 3, 5), ((-2, 1), 3, 5), ((-3, 1), 0, 2)] [(2, some 3, []), (48, some 1, [4]), (128, some 0, []), (3072, some 4, [2])], by decide +kernel⟩

/-- Three free particles that use `oneView 2` and `oneView 4` only; the run drifts. -/
def mix2 : Ref := ⟨3, simCert ![(0, 0), (-2, -1), (0, -1)] [.lk 2 4 (some 3), .lk 0 256 (some 2), .mv 0, .junk 0, .mv 0, .mv 2, .junk 2, .mv 2, .lk 1 1 (some 2), .lk 2 64 (some 1), .mv 1, .junk 1, .mv 1, .mv 2, .junk 2, .mv 2, .lk 2 4 (some 3)] 1 (-1, 1) [(2, 4, some 3), (0, 256, some 2), (1, 1, some 2), (2, 64, some 1)], by decide +kernel⟩

/-- The walks with at most four particles. -/
def bankPin4 : List Ref := [pin0, pin1, pin2, pin3, pin4, pin5, pin6]

/-- The walks with at most six particles that `no_opposite_threeView` needs. -/
def bankPin6 : List Ref := bankPin4 ++ [pin7, pin8, pin9, pin10, pin11, pin12, pin13]

/-- All walks. -/
def bankPin : List Ref := bankPin6 ++ [pin14, pin15, pin16, pin17, pin18, pin19, pin20, pin21,
  pin22, pin23, pin24, pin25, pin26, pin27, pin28, pin29, pin30, pin31, pin32, pin33, pin34, pin35,
  pin36, pin37, pin38, pin39, pin40, pin41, pin42, pin43, pin44]

/-! ## Case trees over the answers to one contracted neighbour -/

/-- The code of the view with one neighbour, with symbol `s`, in direction `e`. -/
def obs (s : Fin 4) (e : ZMod 6) : ℕ := s.val * 4 ^ ZMod.val e

theorem singleDecode_obs : ∀ (s : Fin 4) (e : ZMod 6), s ≠ 0 →
    singleDecode (obs s e) = some (s, e) := by decide

theorem fact_iff {P : Program} {σ : LocalOrientation} {s : Fin 4} {e : ZMod 6}
    {a : Option (ZMod 6)} (hs : s ≠ 0) :
    Fact P σ (obs s e, a) ↔ P (singleView s (σ.toGlobal e)) = act (a.map σ.toGlobal) := by
  unfold Fact
  rw [map_singleDecode σ (singleDecode_obs s e hs)]

/-- A case tree for a program that turns away from one contracted neighbour (`turns_away`). `ask e`
branches on the answer `e + 2`, `e + 3` or `e + 4` to `oneView e`; `mix` and `opp` close a branch by
`no_mixed_oneView` and `no_away_threeView_when_opp`; `leaf` closes it by a certificate. -/
inductive Tree1 where
  | leaf (k : ℕ) (fs : List ℕ)
  | mix (e : ZMod 6)
  | opp (d m u : ZMod 6)
  | ask (e : ZMod 6) (t2 t3 t4 : Tree1)

/-- The check of a tree. `opp` is allowed only if `o` is set, since it needs six particles. -/
def Tree1.ok (b : List Ref) (o : Bool) : Tree1 → Known → Bool
  | .leaf k fs, l => match b[k]? with
    | none => false
    | some r => leafOk r fs l
  | .mix e, l => decide ((obs 1 e, some (e + 2)) ∈ l) && decide ((obs 1 (e + 1), some (e + 5)) ∈ l)
  | .opp d m u, l => o && (decide (m = d + 2 ∨ m = d + 3 ∨ m = d + 4) &&
      (decide ((obs 3 d, some m) ∈ l) && decide ((obs 1 u, some (m + 3)) ∈ l)))
  | .ask e t2 t3 t4, l => t2.ok b o ((obs 1 e, some (e + 2)) :: l) &&
      (t3.ok b o ((obs 1 e, some (e + 3)) :: l) && t4.ok b o ((obs 1 e, some (e + 4)) :: l))

theorem toGlobal_add (σ : LocalOrientation) (e k : ZMod 6) :
    σ.toGlobal (e + k) = if σ.flip = true then σ.toGlobal e - k else σ.toGlobal e + k := by
  obtain ⟨r, f⟩ := σ
  cases f <;> simp only [LocalOrientation.toGlobal, ite_true, ite_false, Bool.false_eq_true] <;> ring

theorem toGlobal_turn (σ : LocalOrientation) (e : ZMod 6) :
    (σ.toGlobal (e + 2) = σ.toGlobal e + 2 ∧ σ.toGlobal (e + 3) = σ.toGlobal e + 3 ∧
      σ.toGlobal (e + 4) = σ.toGlobal e + 4) ∨
    (σ.toGlobal (e + 2) = σ.toGlobal e + 4 ∧ σ.toGlobal (e + 3) = σ.toGlobal e + 3 ∧
      σ.toGlobal (e + 4) = σ.toGlobal e + 2) := by
  simp only [toGlobal_add]
  generalize σ.toGlobal e = x
  generalize σ.flip = f
  revert x f
  decide

theorem toGlobal_mix (σ : LocalOrientation) (e : ZMod 6) :
    (σ.toGlobal (e + 1) = σ.toGlobal e + 1 ∧ σ.toGlobal (e + 2) = σ.toGlobal e + 2 ∧
      σ.toGlobal (e + 5) = σ.toGlobal e + 5) ∨
    (σ.toGlobal e = σ.toGlobal (e + 1) + 1 ∧ σ.toGlobal (e + 5) = σ.toGlobal (e + 1) + 2 ∧
      σ.toGlobal (e + 2) = σ.toGlobal (e + 1) + 5) := by
  simp only [toGlobal_add]
  generalize σ.toGlobal e = x
  generalize σ.flip = f
  revert x f
  decide

/-- **Soundness of the trees**: a program that scatters all admitted starts of at most `N` particles
does not give all the answers of `l`, read in any frame. -/
theorem Tree1.sound {b : List Ref} {P : Program} {N : ℕ} {o : Bool} (hb : ∀ r ∈ b, r.n ≤ N)
    (h3 : 3 ≤ N) (h6 : o = true → 6 ≤ N)
    (h : ∀ w, model_event_driven.admits P w → w.n ≤ N → model_event_driven.Solves P w)
    {σ : LocalOrientation} (t : Tree1) :
    ∀ l : Known, t.ok b o l = true → ¬ ∀ y ∈ l, Fact P σ y := by
  have hs3 : ∀ w, model_event_driven.admits P w → w.n ≤ 3 → model_event_driven.Solves P w :=
    fun w hw hn => h w hw (hn.trans h3)
  have h1 : (1 : Fin 4) ≠ 0 := by decide
  induction t with
  | leaf k fs =>
    intro l hok hl
    unfold Tree1.ok at hok
    split at hok
    · cases hok
    · rename_i r hr
      obtain ⟨r', hr', a1, a2⟩ := leaf_sound (List.mem_of_getElem? hr) hok hl
      exact a2 (h _ a1 (hb r' hr'))
  | mix e =>
    intro l hok hl
    simp only [Tree1.ok, Bool.and_eq_true, decide_eq_true_eq] at hok
    have a1 := (fact_iff h1).1 (hl _ hok.1)
    have a2 := (fact_iff h1).1 (hl _ hok.2)
    change P (oneView _) = .expand (σ.toGlobal (e + 2)) at a1
    change P (oneView _) = .expand (σ.toGlobal (e + 5)) at a2
    rcases toGlobal_mix σ e with ⟨c1, c2, c3⟩ | ⟨c1, c2, c3⟩
    · rw [c2] at a1
      rw [c1, c3] at a2
      exact no_mixed_oneView P hs3 _ ⟨a1, a2⟩
    · rw [c1, c3] at a1
      rw [c2] at a2
      exact no_mixed_oneView P hs3 _ ⟨a2, a1⟩
  | opp d m u =>
    intro l hok hl
    simp only [Tree1.ok, Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨ho, hm, k1, k2⟩ := hok
    have a1 := (fact_iff (by decide)).1 (hl _ k1)
    have a2 := (fact_iff h1).1 (hl _ k2)
    change P (threeView _) = .expand (σ.toGlobal m) at a1
    change P (oneView _) = .expand (σ.toGlobal (m + 3)) at a2
    have e3 : σ.toGlobal (m + 3) = σ.toGlobal m + 3 := by
      rcases toGlobal_turn σ m with c | c <;> exact c.2.1
    rw [e3] at a2
    refine no_away_threeView_when_opp P (fun w hw hn => h w hw (hn.trans (h6 ho))) _ _ _ ?_ a2 a1
    rcases toGlobal_turn σ d with ⟨c1, c2, c3⟩ | ⟨c1, c2, c3⟩ <;> rcases hm with rfl | rfl | rfl
    · exact Or.inl c1
    · exact Or.inr (Or.inl c2)
    · exact Or.inr (Or.inr c3)
    · exact Or.inr (Or.inr c1)
    · exact Or.inr (Or.inl c2)
    · exact Or.inl c3
  | ask e t2 t3 t4 i2 i3 i4 =>
    intro l hok hl
    simp only [Tree1.ok, Bool.and_eq_true] at hok
    obtain ⟨k2, k3, k4⟩ := hok
    have ext : ∀ a : ZMod 6, P (oneView (σ.toGlobal e)) = .expand (σ.toGlobal a) →
        ∀ y ∈ (obs 1 e, some a) :: l, Fact P σ y := by
      intro a ha y hy
      rcases List.mem_cons.1 hy with rfl | hy
      · exact (fact_iff h1).2 ha
      · exact hl y hy
    have ht := turns_away P hs3 (σ.toGlobal e)
    rcases toGlobal_turn σ e with ⟨c1, c2, c3⟩ | ⟨c1, c2, c3⟩
    · rw [← c1, ← c2, ← c3] at ht
      rcases ht with ht | ht | ht
      · exact i2 _ k2 (ext _ ht)
      · exact i3 _ k3 (ext _ ht)
      · exact i4 _ k4 (ext _ ht)
    · rw [← c1, ← c2, ← c3] at ht
      rcases ht with ht | ht | ht
      · exact i4 _ k4 (ext _ ht)
      · exact i3 _ k3 (ext _ ht)
      · exact i2 _ k2 (ext _ ht)

theorem bankPin4_small : ∀ r ∈ bankPin4, r.n ≤ 4 := by decide
theorem bankPin6_small : ∀ r ∈ bankPin6, r.n ≤ 6 := by decide
theorem bankPin_small : ∀ r ∈ bankPin, r.n ≤ 8 := by decide

/-! ## Theorem 4: a contracted particle leaves a neighbour that is expanded toward it -/

/-- **No stay and no step toward the neighbour on `threeView`** (any program): if `P` scatters all
admitted starts of at most 4 particles, then next to one neighbour that is expanded toward it, in
direction `d`, it expands in a direction other than `d`. -/
theorem no_threeView_stay_or_toward (P : Program)
    (h : ∀ w, model_event_driven.admits P w → w.n ≤ 4 → model_event_driven.Solves P w)
    (d : ZMod 6) : P (threeView d) ≠ .stay ∧ P (threeView d) ≠ .expand d := by
  have e0 : ∀ d : ZMod 6, LocalOrientation.toGlobal ⟨d, false⟩ 0 = d := by decide
  constructor
  · intro hP
    refine Tree1.sound (σ := ⟨d, false⟩) (o := false) bankPin4_small (by decide) (by decide) h
      (.ask 3 (.leaf 2 [0, 3, 4, 1]) (.leaf 3 [0, 3, 3, 0]) (.leaf 2 [6, 9, 10, 7]))
      [(obs 3 0, none)] (by decide +kernel) ?_
    intro y hy
    obtain rfl := List.mem_singleton.1 hy
    refine (fact_iff (by decide)).2 ?_
    rw [e0]; exact hP
  · intro hP
    refine Tree1.sound (σ := ⟨d, false⟩) (o := false) bankPin4_small (by decide) (by decide) h
      (.ask 3 (.leaf 0 [0, 3, 4, 1]) (.leaf 1 [0, 3, 3, 0]) (.leaf 0 [6, 9, 10, 7]))
      [(obs 3 0, some 0)] (by decide +kernel) ?_
    intro y hy
    obtain rfl := List.mem_singleton.1 hy
    refine (fact_iff (by decide)).2 ?_
    rw [Option.map_some, e0]; exact hP

/-! ## Theorem 5: no return to a neighbour that was left sideways -/

theorem side_return_frame (P : Program)
    (h : ∀ w, model_event_driven.admits P w → w.n ≤ 4 → model_event_driven.Solves P w)
    (σ : LocalOrientation) :
    ¬ (P (threeView (σ.toGlobal 5)) = .expand (σ.toGlobal 4) ∧
      P (twoView (σ.toGlobal 0)) = .expand (σ.toGlobal 1)) := by
  rintro ⟨a1, a2⟩
  refine Tree1.sound (σ := σ) (o := false) bankPin4_small (by decide) (by decide) h
    (.ask 2 (.leaf 4 [0, 3, 4, 1]) (.leaf 5 [0, 3, 3, 0]) (.leaf 6 [0, 7, 8, 11]))
    [(obs 2 0, some 1), (obs 3 5, some 4)] (by decide +kernel) ?_
  intro y hy
  rcases List.mem_cons.1 hy with rfl | hy
  · exact (fact_iff (by decide)).2 a2
  · obtain rfl := List.mem_singleton.1 hy
    exact (fact_iff (by decide)).2 a1

/-- **No return from the side** (any program): suppose `P` scatters all admitted starts of at most 4
particles and expands in direction `d ∓ 1` next to a neighbour expanded toward it in direction `d`.
At its new node the same neighbour is seen in direction `d ± 1`, expanded away from it, and `P` does
not expand in direction `d ± 2` there, which would lead back to the target of the neighbour. -/
theorem no_side_return (P : Program)
    (h : ∀ w, model_event_driven.admits P w → w.n ≤ 4 → model_event_driven.Solves P w)
    (d : ZMod 6) :
    ¬ (P (threeView d) = .expand (d + 5) ∧ P (twoView (d + 1)) = .expand (d + 2)) ∧
    ¬ (P (threeView d) = .expand (d + 1) ∧ P (twoView (d + 5)) = .expand (d + 4)) := by
  have e1 : ∀ d : ZMod 6, LocalOrientation.toGlobal ⟨d + 1, false⟩ 5 = d ∧
      LocalOrientation.toGlobal ⟨d + 1, false⟩ 4 = d + 5 ∧
      LocalOrientation.toGlobal ⟨d + 1, false⟩ 0 = d + 1 ∧
      LocalOrientation.toGlobal ⟨d + 1, false⟩ 1 = d + 2 := by decide
  have e2 : ∀ d : ZMod 6, LocalOrientation.toGlobal ⟨d + 5, true⟩ 5 = d ∧
      LocalOrientation.toGlobal ⟨d + 5, true⟩ 4 = d + 1 ∧
      LocalOrientation.toGlobal ⟨d + 5, true⟩ 0 = d + 5 ∧
      LocalOrientation.toGlobal ⟨d + 5, true⟩ 1 = d + 4 := by decide
  constructor
  · have k := side_return_frame P h ⟨d + 1, false⟩
    obtain ⟨c1, c2, c3, c4⟩ := e1 d
    rwa [c1, c2, c3, c4] at k
  · have k := side_return_frame P h ⟨d + 5, true⟩
    obtain ⟨c1, c2, c3, c4⟩ := e2 d
    rwa [c1, c2, c3, c4] at k

/-! ## Theorem 6: no two opposite away answers to a neighbour expanded toward the particle -/

/-- The four pairs of opposite away answers up to symmetry: `threeView r.1` answers `r.2.1` and
`threeView r.2.2.1` answers `r.2.2.2`. -/
def oppReps : List (ZMod 6 × ZMod 6 × ZMod 6 × ZMod 6) :=
  [(0, 2, 1, 5), (0, 2, 2, 5), (0, 2, 3, 5), (0, 3, 3, 0)]

theorem oppReps_cover : ∀ d m e : ZMod 6, (m = d + 2 ∨ m = d + 3 ∨ m = d + 4) →
    (m + 3 = e + 2 ∨ m + 3 = e + 3 ∨ m + 3 = e + 4) →
    ∃ r ∈ oppReps, ∃ (ρ : ZMod 6) (f : Bool),
      (LocalOrientation.toGlobal ⟨ρ, f⟩ r.1 = d ∧ LocalOrientation.toGlobal ⟨ρ, f⟩ r.2.1 = m ∧
        LocalOrientation.toGlobal ⟨ρ, f⟩ r.2.2.1 = e ∧
        LocalOrientation.toGlobal ⟨ρ, f⟩ r.2.2.2 = m + 3) ∨
      (LocalOrientation.toGlobal ⟨ρ, f⟩ r.1 = e ∧ LocalOrientation.toGlobal ⟨ρ, f⟩ r.2.1 = m + 3 ∧
        LocalOrientation.toGlobal ⟨ρ, f⟩ r.2.2.1 = d ∧
        LocalOrientation.toGlobal ⟨ρ, f⟩ r.2.2.2 = m) := by
  decide +kernel

theorem opposite_frame (P : Program)
    (h : ∀ w, model_event_driven.admits P w → w.n ≤ 6 → model_event_driven.Solves P w)
    (σ : LocalOrientation) (r : ZMod 6 × ZMod 6 × ZMod 6 × ZMod 6) (hr : r ∈ oppReps) :
    ¬ (P (threeView (σ.toGlobal r.1)) = .expand (σ.toGlobal r.2.1) ∧
      P (threeView (σ.toGlobal r.2.2.1)) = .expand (σ.toGlobal r.2.2.2)) := by
  rintro ⟨a1, a2⟩
  have key : ∀ t : Tree1, t.ok bankPin6 true
      [(obs 3 r.1, some r.2.1), (obs 3 r.2.2.1, some r.2.2.2)] = true → False := by
    intro t ht
    refine Tree1.sound (σ := σ) bankPin6_small (by decide) (fun _ => le_refl 6) h t _ ht ?_
    intro y hy
    rcases List.mem_cons.1 hy with rfl | hy
    · exact (fact_iff (by decide)).2 a1
    · obtain rfl := List.mem_singleton.1 hy
      exact (fact_iff (by decide)).2 a2
  simp only [oppReps, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · exact key (.ask 3 (.opp 0 2 3) (.leaf 7 [0, 3, 3, 0, 4, 1]) (.leaf 8 [0, 9, 10, 7, 11, 8]))
      (by decide +kernel)
  · exact key (.ask 3 (.opp 0 2 3) (.leaf 9 [0, 3, 3, 0, 5, 2]) (.leaf 10 [0, 9, 10, 7, 6, 9]))
      (by decide +kernel)
  · exact key (.ask 1 (.ask 2 (.leaf 11 [3, 0, 0, 2, 2, 0]) (.opp 0 2 2) (.mix 1))
      (.leaf 12 [3, 0, 5, 2, 2, 5]) (.opp 0 2 1)) (by decide +kernel)
  · exact key (.ask 1 (.opp 3 0 1) (.leaf 13 [9, 4, 5, 2, 2, 5]) (.ask 0 (.mix 0) (.opp 3 0 0)
      (.ask 5 (.mix 5) (.leaf 13 [3, 0, 1, 4, 4, 1]) (.opp 3 0 5)))) (by decide +kernel)

/-- **No two opposite away answers on `threeView`** (any program): if `P` scatters all admitted
starts of at most 6 particles and `P (threeView d) = .expand m` with `m ∈ {d + 2, d + 3, d + 4}`, then
no `threeView e` with `m + 3 ∈ {e + 2, e + 3, e + 4}` is answered by `.expand (m + 3)`. Otherwise one
particle bounces for ever between the targets of two pinned neighbours. -/
theorem no_opposite_threeView (P : Program)
    (h : ∀ w, model_event_driven.admits P w → w.n ≤ 6 → model_event_driven.Solves P w)
    (d m e : ZMod 6) (hd : m = d + 2 ∨ m = d + 3 ∨ m = d + 4)
    (he : m + 3 = e + 2 ∨ m + 3 = e + 3 ∨ m + 3 = e + 4) :
    ¬ (P (threeView d) = .expand m ∧ P (threeView e) = .expand (m + 3)) := by
  rintro ⟨a1, a2⟩
  obtain ⟨r, hr, ρ, f, ⟨c1, c2, c3, c4⟩ | ⟨c1, c2, c3, c4⟩⟩ := oppReps_cover d m e hd he
  · refine opposite_frame P h ⟨ρ, f⟩ r hr ?_
    rw [c1, c2, c3, c4]; exact ⟨a1, a2⟩
  · refine opposite_frame P h ⟨ρ, f⟩ r hr ?_
    rw [c1, c2, c3, c4]; exact ⟨a2, a1⟩

/-! ## Theorem 7: mixed turns at distance two -/

/-- **No mixed turns on `oneView e` and `oneView (e + 2)`** (any program): a program that scatters all
admitted starts of at most 3 particles does not expand in direction `e + 2` on `oneView e` and in
direction `e` on `oneView (e + 2)`. With `no_mixed_oneView`: a left turn at `e` excludes a right turn
at `e + 1` and at `e + 2`. -/
theorem no_mixed_oneView_two (P : Program)
    (h : ∀ w, model_event_driven.admits P w → w.n ≤ 3 → model_event_driven.Solves P w)
    (e : ZMod 6) :
    ¬ (P (oneView e) = .expand (e + 2) ∧ P (oneView (e + 2)) = .expand e) := by
  rintro ⟨a1, a2⟩
  have e1 : ∀ e : ZMod 6, LocalOrientation.toGlobal ⟨e + 4, false⟩ 2 = e ∧
      LocalOrientation.toGlobal ⟨e + 4, false⟩ 4 = e + 2 := by decide
  obtain ⟨c1, c2⟩ := e1 e
  refine Tree1.sound (b := [mix2]) (σ := ⟨e + 4, false⟩) (o := false) (by decide) (le_refl 3)
    (by decide) h (.leaf 0 [0, 4, 5]) [(obs 1 2, some 4), (obs 1 4, some 2)] (by decide +kernel) ?_
  intro y hy
  rcases List.mem_cons.1 hy with rfl | hy
  · refine (fact_iff (by decide)).2 ?_
    rw [Option.map_some, c1, c2]; exact a1
  · obtain rfl := List.mem_singleton.1 hy
    refine (fact_iff (by decide)).2 ?_
    rw [Option.map_some, c1, c2]; exact a2

/-! ## Theorem 8: longer closed walks among pinned neighbours -/

/-- Seventeen sets of three or four answers to one expanded neighbour, each with its case tree. Every
set closes a walk among pinned neighbours. `(obs 3 d, some m)` stands for `P (threeView d) = .expand m`
and `(obs 2 d, some m)` for `P (twoView d) = .expand m`. -/
def pinnedWalks : List (Known × Tree1) := [
   ([(obs 2 0, some 1), (obs 3 2, some 5), (obs 3 5, some 3)],
    .ask 4 (.opp 5 3 4) (.leaf 14 [0, 3, 1, 4, 4, 1]) (.opp 2 5 4)),
   ([(obs 2 0, some 1), (obs 3 3, some 5), (obs 3 5, some 3)],
    .ask 2 (.leaf 15 [0, 3, 4, 1, 2, 5]) (.leaf 16 [0, 3, 3, 0, 1, 4]) (.opp 5 3 2)),
   ([(obs 2 0, some 2), (obs 3 2, some 0), (obs 3 5, some 4)],
    .ask 0 (.ask 1 (.opp 2 0 1) (.leaf 17 [0, 4, 0, 3, 3, 0]) (.mix 0)) (.opp 2 0 0) (.leaf 18 [0, 9, 6, 9, 9, 6])),
   ([(obs 2 0, some 2), (obs 3 3, some 0), (obs 3 5, some 4)],
    .ask 1 (.opp 3 0 1) (.leaf 19 [0, 3, 4, 1, 2, 5]) (.leaf 20 [0, 11, 7, 10, 11, 8])),
   ([(obs 3 0, some 2), (obs 3 1, some 4), (obs 3 3, some 0)],
    .ask 5 (.opp 1 4 5) (.leaf 21 [0, 3, 1, 4, 2, 5, 4, 1]) (.opp 3 0 5)),
   ([(obs 3 0, some 2), (obs 3 1, some 4), (obs 3 4, some 0)],
    .ask 3 (.opp 0 2 3) (.leaf 22 [0, 3, 3, 0, 4, 1, 1, 4]) (.opp 1 4 3)),
   ([(obs 2 0, some 1), (obs 2 2, some 0), (obs 3 3, some 4), (obs 3 5, some 3)],
    .ask 2 (.leaf 23 [0, 3, 4, 1, 2, 5]) (.leaf 24 [0, 3, 3, 0, 1, 4]) (.opp 5 3 2)),
   ([(obs 2 0, some 1), (obs 2 2, some 5), (obs 3 3, some 4), (obs 3 5, some 2)],
    .ask 1 (.leaf 25 [0, 3, 5, 2, 3, 0]) (.leaf 26 [0, 3, 4, 1, 2, 5]) (.opp 5 2 1)),
   ([(obs 2 0, some 1), (obs 2 3, some 4), (obs 3 2, some 0), (obs 3 5, some 3)],
    .ask 1 (.opp 2 0 1) (.leaf 27 [3, 0, 4, 1, 1, 4]) (.leaf 28 [0, 11, 7, 10, 10, 7])),
   ([(obs 2 0, some 1), (obs 2 3, some 4), (obs 3 2, some 5), (obs 3 5, some 2)],
    .ask 0 (.opp 2 5 0) (.leaf 29 [3, 0, 5, 2, 2, 5]) (.leaf 30 [3, 6, 6, 9, 9, 6])),
   ([(obs 2 0, some 1), (obs 3 2, some 4), (obs 3 3, some 0), (obs 3 5, some 3)],
    .ask 4 (.opp 5 3 4) (.opp 2 4 4) (.leaf 31 [0, 11, 10, 7, 7, 10, 8, 11])),
   ([(obs 2 0, some 1), (obs 3 2, some 4), (obs 3 3, some 5), (obs 3 5, some 2)],
    .ask 0 (.opp 3 5 0) (.ask 3 (.opp 5 2 3) (.ask 4 (.ask 5 (.opp 2 4 5) (.opp 3 5 5) (.mix 4)) (.opp 2 4 4) (.opp 3 5 4)) (.opp 2 4 3)) (.leaf 32 [0, 9, 6, 9, 9, 6, 10, 7])),
   ([(obs 2 0, some 1), (obs 3 2, some 4), (obs 3 4, some 0), (obs 3 5, some 3)],
    .ask 0 (.ask 1 (.opp 4 0 1) (.ask 3 (.ask 4 (.opp 5 3 4) (.opp 2 4 4) (.mix 3)) (.opp 5 3 3) (.opp 2 4 3)) (.mix 0)) (.opp 4 0 0) (.leaf 33 [0, 9, 6, 9, 9, 6, 11, 8])),
   ([(obs 2 0, some 2), (obs 2 3, some 5), (obs 3 2, some 1), (obs 3 5, some 4)],
    .ask 0 (.ask 1 (.leaf 34 [3, 0, 0, 2, 2, 0]) (.leaf 35 [3, 1, 0, 3, 3, 0]) (.mix 0)) (.leaf 36 [3, 0, 5, 2, 2, 5]) (.leaf 37 [3, 6, 6, 9, 9, 6])),
   ([(obs 2 0, some 2), (obs 3 1, some 5), (obs 3 3, some 1), (obs 3 5, some 4)],
    .ask 0 (.opp 1 5 0) (.ask 4 (.ask 5 (.leaf 38 [0, 3, 1, 4, 0, 2, 3, 0]) (.opp 1 5 5) (.mix 4)) (.leaf 39 [0, 1, 1, 2, 3, 0, 1, 0]) (.opp 1 5 4)) (.opp 3 1 0)),
   ([(obs 2 0, some 2), (obs 3 2, some 5), (obs 3 3, some 1), (obs 3 5, some 4)],
    .ask 0 (.opp 2 5 0) (.leaf 40 [0, 3, 5, 2, 3, 0, 2, 5]) (.opp 3 1 0)),
   ([(obs 2 0, some 3), (obs 2 3, some 0), (obs 3 1, some 2), (obs 3 4, some 5)],
    .ask 1 (.ask 2 (.leaf 41 [6, 0, 4, 1, 1, 4]) (.leaf 42 [6, 0, 5, 2, 2, 5]) (.mix 1)) (.leaf 43 [6, 1, 4, 1, 1, 4]) (.leaf 44 [6, 9, 7, 10, 10, 7]))]

theorem pinnedWalks_ok : ∀ x ∈ pinnedWalks, x.2.ok bankPin true x.1 = true := by decide +kernel

/-- **No closed walk of the list `pinnedWalks`** (any program): a program that scatters all admitted
starts of at most 8 particles does not give all answers of a set of the list, read in any frame `σ`
(six rotations, with or without a reflection). -/
theorem no_pinned_walk (P : Program)
    (h : ∀ w, model_event_driven.admits P w → w.n ≤ 8 → model_event_driven.Solves P w)
    (σ : LocalOrientation) (x : Known × Tree1) (hx : x ∈ pinnedWalks) :
    ¬ ∀ y ∈ x.1, Fact P σ y :=
  Tree1.sound bankPin_small (by decide) (fun _ => by decide) h x.2 x.1 (pinnedWalks_ok x hx)

end MobilityMatters.Survey.ScatteringAmoebots.RowsEventDriven
