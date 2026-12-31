module

public import MobilityMatters.Survey.ScatteringAmoebots.Models.EventDriven

@[expose] public section

/-!
# Algorithm A of [Navarra2025Scattering] deadlocks under ED-Async, "later" reading

Negative results about ONE algorithm, over `laterModel`: the model of the variant `event_driven`
(SILBOT moves, one-hop views, no common orientation) with the state-triggered scheduler
`Silbot.EventDriven` ("later": the adversary may delay an owed activation). Since hub task 7790
(coordinator rulings of 29 and 30 Dec 2026) the generated `model_event_driven` is bound to the "as
soon as" reading `Silbot.EDAtOnce` ([Navarra2025Scattering] §4.1, PDF p. 6), which does not admit
the two runs used here: in both, a move starts while an inactive contracted particle has a
neighbour. So these theorems say nothing about `model_event_driven`; whether Algorithm A scatters
every start there is not decided in this file (hub task 6100).

**Algorithm A** ([Navarra2025Scattering] §4.1, PDF p. 6). Let `I` be the longest interval of
consecutive empty neighbours of a contracted particle. If `2 < |I| < 6` the particle expands toward
the most central node of `I`, "the rightmost one in case of ties"; otherwise it stays. A tie occurs
only for `|I| = 4`. `algorithmA true` takes the rightmost central node as seen from the particle
in its own frame (directions are numbered counterclockwise, so this is the smaller one), and
`algorithmA false` takes the leftmost. The theorems hold for both.

**Why it fails.** A particle may act on an obsolete look, and may expand toward an occupied node
(both §2, PDF p. 2). A particle that looked while the node in front of it was empty expands toward
that node after another particle has moved there. Four particles then block one another forever:
`(-1,0)` is expanded toward the occupied `(0,0)`, `(2,0)` is expanded toward the occupied `(1,0)`,
and the contracted particles on `(0,0)` and `(1,0)` see two opposite occupied neighbours, so
`|I| ≤ 2` and they stay. The induction of Lemma 3 and Theorem 6 (PDF p. 7) does not cover particles
that are already expanded inward from an obsolete look.

**Starts covered.** Definition 2 (PDF p. 2) calls a configuration initial if it is contracted and
connected; §4.1 (PDF p. 6) then admits "any placement of n contracted particles".

| Source | Lean name | Start | Status |
|---|---|---|---|
| Theorem 6 / Corollary 2 (PDF p. 7), Algorithm A, starts of §4.1 | `algA_fails_eventDriven` | `world8`: 8 contracted particles, four disjoint adjacent pairs, NOT connected | REFUTED for Algorithm A under "later" (counterexample PROVED) |
| Theorem 6 / Corollary 2 with the initial configurations of Definition 2 | `connected_start_fails`, `algorithmA_fails_connected` | `world19`: 19 contracted particles, connected (`world19_connected`) | REFUTED for Algorithm A under "later" (counterexample PROVED) |
| Algorithm A (§4.1, PDF p. 6) | `algorithmA`, `centre_spec`, `centre_none` | | DEFINED, rule checked |
| Corollary 2 as an existence statement (some algorithm scatters) | | | NOT STATED here; it stays open |

`algA_fails_eventDriven` uses only two cases of the rule: `|I| = 5` (one neighbour: expand to the
opposite side) and `|I| = 2` with exactly two opposite neighbours (stay).
`connected_start_fails` uses the case `|I| = 5` and the case of two opposite occupied neighbours,
whatever the other four nodes hold (then `|I| ≤ 2`: stay). No tie occurs in either argument.

The connected start was found by a small Python search: the four particles that end in the deadlock
are given one outer neighbour each, and these outer particles are joined by a smallest frame that
avoids the neighbourhoods of the four. No claim is made that 19 is the least number of particles.
-/

namespace MobilityMatters.Survey.ScatteringAmoebots.AlgADeadlock

open MobilityMatters
open MobilityMatters.Matter (Node dirVec lattice Amp LocalOrientation ConnectedShape)
open MobilityMatters.Assemble.Matter (MatterInstance lineInstance)
open MobilityMatters.Assemble.Matter.Silbot
open MobilityMatters.Survey.ScatteringAmoebots.Models

/-- The model of the variant `event_driven` with the "later" scheduler `Silbot.EventDriven`. -/
noncomputable def laterModel : MobilityMatters.Formalization.Model :=
  MobilityMatters.Assemble.Matter.Silbot.model model_event_driven.assumptions
    eventDrivenLaterReading

/-! ## The 8-particle start: four disjoint pairs -/

/-- Initial positions of the 8 particles (4 disjoint adjacent pairs):
`0`: (-2, 0), `1`: (-1, 0), `2`: (0, 1), `3`: (0, 2),
`4`: (1, -1), `5`: (1, -2), `6`: (2, 0), `7`: (3, 0). -/
def initPos : Fin 8 → Node
  | 0 => (-2, 0)
  | 1 => (-1, 0)
  | 2 => (0, 1)
  | 3 => (0, 2)
  | 4 => (1, -1)
  | 5 => (1, -2)
  | 6 => (2, 0)
  | 7 => (3, 0)

/-- All 8 particles are contracted at the start. -/
def init8 : Fin 8 → Shape := fun i => ⟨initPos i, none⟩

/-- The instance with the 8-particle start; it is not connected. -/
def world8 : MatterInstance :=
  { (lineInstance 8) with
    n := 8
    init := init8
    sources := ∅
    colour := fun _ => false }

/-- The 28-step prefix reaching the deadlock, followed by an 8-step periodic loop
on the 4 active particles `{1, 2, 4, 6}` while `{0, 3, 5, 7}` are isolated. -/
def ev8 (t : ℕ) : Event (Fin 8) :=
  match t with
  | 0 => .look 0 | 1 => .look 1 | 2 => .look 2 | 3 => .look 3
  | 4 => .look 4 | 5 => .look 5 | 6 => .look 6 | 7 => .look 7
  | 8 => .move 0 | 9 => .look 0 | 10 => .move 0
  | 11 => .move 3 | 12 => .look 3 | 13 => .move 3
  | 14 => .move 5 | 15 => .look 5 | 16 => .move 5
  | 17 => .move 7 | 18 => .look 7 | 19 => .move 7
  | 20 => .move 2 | 21 => .look 2 | 22 => .move 2
  | 23 => .move 4 | 24 => .look 4 | 25 => .move 4
  | 26 => .move 1 | 27 => .move 6
  | t + 28 =>
    match t % 8 with
    | 0 => .look 1 | 1 => .move 1
    | 2 => .look 2 | 3 => .move 2
    | 4 => .look 4 | 5 => .move 4
    | 6 => .look 6 | _ => .move 6

/-- The run with events `ev8`; every particle has the global orientation. -/
def run8 : Run (Fin 8) := ⟨ev8, fun _ => ⟨0, false⟩⟩

/-- Final deadlocked shapes at t ≥ 28. -/
def deadShape : Fin 8 → Shape
  | 0 => ⟨(-3, 0), none⟩
  | 1 => ⟨(-1, 0), some (0, 0)⟩
  | 2 => ⟨(0, 0), none⟩
  | 3 => ⟨(0, 3), none⟩
  | 4 => ⟨(1, 0), none⟩
  | 5 => ⟨(1, -3), none⟩
  | 6 => ⟨(2, 0), some (1, 0)⟩
  | 7 => ⟨(4, 0), none⟩

/-- Decidable adjacency check on `Node`. -/
def isAdj (x y : Node) : Bool :=
  y == x + (1, 0) || y == x + (0, 1) || y == x + (-1, 1) ||
  y == x + (-1, 0) || y == x + (0, -1) || y == x + (1, -1)

private lemma adj_iff_isAdj (x y : Node) : lattice.Adj x y ↔ isAdj x y = true := by
  constructor
  · rintro ⟨d, rfl⟩
    fin_cases d <;> simp [isAdj, dirVec]
  · simp only [isAdj, Bool.or_eq_true, beq_iff_eq]
    rintro (((((rfl | rfl) | rfl) | rfl) | rfl) | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨3, rfl⟩
    · exact ⟨4, rfl⟩
    · exact ⟨5, rfl⟩

private lemma initPos_inj : ∀ i j : Fin 8, i ≠ j → initPos i ≠ initPos j := by decide

private lemma valid_init8 : Valid init8 :=
  ⟨fun _ => trivial, fun i j hij => ⟨initPos_inj i j hij, fun _ _ h => by simp [init8, Uses] at h⟩⟩

private lemma world8_admits (P : Program) : laterModel.admits P world8 :=
  ⟨by decide, trivial, valid_init8, fun _ => rfl⟩

private lemma cell_empty_of_forall {n : ℕ} {c : Fin n → Shape} {x : Node}
    (h : ∀ i, (c i).head ≠ x) : cell ⟨false, false⟩ c x = .empty :=
  (empty_readings c x (fun ⟨i, hi⟩ => h i hi) false).1

private lemma cell_ne_empty_of_head {n : ℕ} {c : Fin n → Shape} {i : Fin n} {x : Node}
    (h : (c i).head = x) : cell ⟨false, false⟩ c x ≠ .empty := by
  have ho : occupiedAt c x := ⟨i, h⟩
  simp only [cell, ho, ↓reduceIte]
  split_ifs <;> decide

private lemma neighbour_id (s : Shape) (d : ZMod 6) :
    s.neighbour ⟨0, false⟩ d = s.head + dirVec d := by
  simp [Amp.neighbour, LocalOrientation.toGlobal]

/-- The direction of the only neighbour at the start. -/
def initNbrDir : Fin 8 → ZMod 6
  | 0 => 0 | 1 => 3 | 2 => 1 | 3 => 4 | 4 => 4 | 5 => 1 | 6 => 0 | 7 => 3

/-- The only neighbour at the start. -/
def initNbrIdx : Fin 8 → Fin 8
  | 0 => 1 | 1 => 0 | 2 => 3 | 3 => 2 | 4 => 5 | 5 => 4 | 6 => 7 | 7 => 6

/-- The node opposite to the only neighbour: the first target. -/
def initTarget : Fin 8 → Node
  | 0 => (-3, 0) | 1 => (0, 0) | 2 => (0, 0) | 3 => (0, 3)
  | 4 => (1, 0) | 5 => (1, -3) | 6 => (1, 0) | 7 => (4, 0)

private lemma init_nbr_occ : ∀ i : Fin 8, initPos (initNbrIdx i) = initPos i + dirVec (initNbrDir i) := by
  decide

private lemma init_nbr_empty : ∀ i : Fin 8, ∀ e : ZMod 6, e ≠ initNbrDir i →
    ∀ j : Fin 8, initPos j ≠ initPos i + dirVec e := by
  decide

private lemma init_target_eq : ∀ i : Fin 8, initPos i + dirVec (initNbrDir i + 3) = initTarget i := by
  decide

private lemma init_look_decision (P : Program)
    (h1 : ∀ v : View, ∀ d : ZMod 6,
      v.near d ≠ .empty → (∀ e, e ≠ d → v.near e = .empty) → P v = .expand (d + 3))
    (i : Fin 8) :
    resolve (init8 i) ⟨0, false⟩ (P (look ⟨false, false⟩ init8 i ⟨0, false⟩)) =
      .toward (initTarget i) := by
  have hP : P (look ⟨false, false⟩ init8 i ⟨0, false⟩) = .expand (initNbrDir i + 3) := by
    apply h1 _ (initNbrDir i)
    · exact cell_ne_empty_of_head (i := initNbrIdx i) (by simp [init8, neighbour_id, init_nbr_occ])
    · intro e he
      exact cell_empty_of_forall (fun j => by simpa [init8, neighbour_id] using init_nbr_empty i e he j)
  rw [hP]
  simp [resolve, init8, neighbour_id, init_target_eq]

private lemma dead_empty_1245 : ∀ i : Fin 8, (i = 2 ∨ i = 4) →
    ∀ e : ZMod 6, (e = 1 ∨ e = 2 ∨ e = 4 ∨ e = 5) →
    ∀ j : Fin 8, (deadShape j).head ≠ (deadShape i).head + dirVec e := by
  decide

private lemma dead_look_stay (P : Program)
    (h2 : ∀ v : View,
      v.near 0 ≠ .empty → v.near 3 ≠ .empty →
      v.near 1 = .empty → v.near 2 = .empty → v.near 4 = .empty → v.near 5 = .empty →
      P v = .stay)
    (i : Fin 8) (hi : i = 2 ∨ i = 4) :
    resolve (deadShape i) ⟨0, false⟩ (P (look ⟨false, false⟩ deadShape i ⟨0, false⟩)) = .stay := by
  have hP : P (look ⟨false, false⟩ deadShape i ⟨0, false⟩) = .stay := by
    apply h2
    · rcases hi with rfl | rfl
      · exact cell_ne_empty_of_head (i := 4) (by decide)
      · exact cell_ne_empty_of_head (i := 6) (by decide)
    · rcases hi with rfl | rfl
      · exact cell_ne_empty_of_head (i := 1) (by decide)
      · exact cell_ne_empty_of_head (i := 2) (by decide)
    · exact cell_empty_of_forall (fun j => by simpa [neighbour_id] using dead_empty_1245 i hi 1 (by decide) j)
    · exact cell_empty_of_forall (fun j => by simpa [neighbour_id] using dead_empty_1245 i hi 2 (by decide) j)
    · exact cell_empty_of_forall (fun j => by simpa [neighbour_id] using dead_empty_1245 i hi 4 (by decide) j)
    · exact cell_empty_of_forall (fun j => by simpa [neighbour_id] using dead_empty_1245 i hi 5 (by decide) j)
  rw [hP]; rfl

/-- Explicit shapes at `t = 0..28`, given as a fast flat match. -/
def prefShape (t : ℕ) (i : Fin 8) : Shape :=
  match i with
  | 0 => if t ≤ 8 then ⟨(-2, 0), none⟩ else if t ≤ 10 then ⟨(-2, 0), some (-3, 0)⟩ else ⟨(-3, 0), none⟩
  | 3 => if t ≤ 11 then ⟨(0, 2), none⟩ else if t ≤ 13 then ⟨(0, 2), some (0, 3)⟩ else ⟨(0, 3), none⟩
  | 5 => if t ≤ 14 then ⟨(1, -2), none⟩ else if t ≤ 16 then ⟨(1, -2), some (1, -3)⟩ else ⟨(1, -3), none⟩
  | 7 => if t ≤ 17 then ⟨(3, 0), none⟩ else if t ≤ 19 then ⟨(3, 0), some (4, 0)⟩ else ⟨(4, 0), none⟩
  | 2 => if t ≤ 20 then ⟨(0, 1), none⟩ else if t ≤ 22 then ⟨(0, 1), some (0, 0)⟩ else ⟨(0, 0), none⟩
  | 4 => if t ≤ 23 then ⟨(1, -1), none⟩ else if t ≤ 25 then ⟨(1, -1), some (1, 0)⟩ else ⟨(1, 0), none⟩
  | 1 => if t ≤ 26 then ⟨(-1, 0), none⟩ else ⟨(-1, 0), some (0, 0)⟩
  | 6 => if t ≤ 27 then ⟨(2, 0), none⟩ else ⟨(2, 0), some (1, 0)⟩

private lemma prefShape_28 : prefShape 28 = deadShape := by
  funext i; fin_cases i <;> rfl

/-- Whether particle `i` has a pending decision at time `t ≤ 28`, and if contracted what its
target is. We track `pending` cleanly as `Option Decision` where expanded looks store an
arbitrary `some _`. -/
def prefPendingIsSome (t : ℕ) (i : Fin 8) : Bool :=
  if t ≤ 7 then decide ((i : ℕ) < t)
  else match i with
  | 0 => t == 8 || t == 10
  | 3 => t ≤ 11 || t == 13
  | 5 => t ≤ 14 || t == 16
  | 7 => t ≤ 17 || t == 19
  | 2 => t ≤ 20 || t == 22
  | 4 => t ≤ 23 || t == 25
  | 1 => t ≤ 26
  | 6 => t ≤ 27

private lemma step_expand_helper {c : Fin 8 → Shape} {i : Fin 8} {w : Node}
    (ht : (c i).tail = none) (ha : isAdj (c i).head w = true)
    (hf : ∀ j : Fin 8, (c j).tail = none) :
    moveShape c i (.toward w) = ⟨(c i).head, some w⟩ :=
  expand_on_free_edge c i w ht ((adj_iff_isAdj _ _).2 ha)
    (fun ⟨j, hj⟩ => by rcases hj with ⟨_, h⟩ | ⟨_, h⟩ <;> rw [hf j] at h <;> cases h)

private lemma step_contract_helper {c : Fin 8 → Shape} {i : Fin 8} {w : Node} {a : Decision}
    (ht : (c i).tail = some w) (hw : ∀ j : Fin 8, (c j).head ≠ w) :
    moveShape c i a = ⟨w, none⟩ :=
  contract_forced c i w a ht (fun ⟨j, hj⟩ => hw j hj)

private lemma pref_all_contracted_at : ∀ t ∈ ({8, 11, 14, 17, 20, 23, 26} : List ℕ),
    ∀ j : Fin 8, (prefShape t j).tail = none := by decide

private lemma pref_edge_free_27 : ¬ edgeOccupied (prefShape 27) (prefShape 27 6).head (1, 0) := by
  rintro ⟨j, hj⟩
  have h1 : ∀ j : Fin 8, ¬ (((prefShape 27 j).head = (2, 0) ∧ (prefShape 27 j).tail = some (1, 0)) ∨
      ((prefShape 27 j).head = (1, 0) ∧ (prefShape 27 j).tail = some (2, 0))) := by decide
  exact h1 j hj

private lemma pref_upd :
    Function.update (prefShape 8) 0 ⟨(-2, 0), some (-3, 0)⟩ = prefShape 9 ∧
    prefShape 9 = prefShape 10 ∧
    Function.update (prefShape 10) 0 ⟨(-3, 0), none⟩ = prefShape 11 ∧
    Function.update (prefShape 11) 3 ⟨(0, 2), some (0, 3)⟩ = prefShape 12 ∧
    prefShape 12 = prefShape 13 ∧
    Function.update (prefShape 13) 3 ⟨(0, 3), none⟩ = prefShape 14 ∧
    Function.update (prefShape 14) 5 ⟨(1, -2), some (1, -3)⟩ = prefShape 15 ∧
    prefShape 15 = prefShape 16 ∧
    Function.update (prefShape 16) 5 ⟨(1, -3), none⟩ = prefShape 17 ∧
    Function.update (prefShape 17) 7 ⟨(3, 0), some (4, 0)⟩ = prefShape 18 ∧
    prefShape 18 = prefShape 19 ∧
    Function.update (prefShape 19) 7 ⟨(4, 0), none⟩ = prefShape 20 ∧
    Function.update (prefShape 20) 2 ⟨(0, 1), some (0, 0)⟩ = prefShape 21 ∧
    prefShape 21 = prefShape 22 ∧
    Function.update (prefShape 22) 2 ⟨(0, 0), none⟩ = prefShape 23 ∧
    Function.update (prefShape 23) 4 ⟨(1, -1), some (1, 0)⟩ = prefShape 24 ∧
    prefShape 24 = prefShape 25 ∧
    Function.update (prefShape 25) 4 ⟨(1, 0), none⟩ = prefShape 26 ∧
    Function.update (prefShape 26) 1 ⟨(-1, 0), some (0, 0)⟩ = prefShape 27 ∧
    Function.update (prefShape 27) 6 ⟨(2, 0), some (1, 0)⟩ = prefShape 28 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (funext j; fin_cases j <;> rfl)

private lemma pref_isSome_step (t : ℕ) (k : Fin 8) (b : Bool) :
    (t = 8 ∧ k = 0 ∧ b = false) ∨ (t = 9 ∧ k = 0 ∧ b = true) ∨ (t = 10 ∧ k = 0 ∧ b = false) ∨
    (t = 11 ∧ k = 3 ∧ b = false) ∨ (t = 12 ∧ k = 3 ∧ b = true) ∨ (t = 13 ∧ k = 3 ∧ b = false) ∨
    (t = 14 ∧ k = 5 ∧ b = false) ∨ (t = 15 ∧ k = 5 ∧ b = true) ∨ (t = 16 ∧ k = 5 ∧ b = false) ∨
    (t = 17 ∧ k = 7 ∧ b = false) ∨ (t = 18 ∧ k = 7 ∧ b = true) ∨ (t = 19 ∧ k = 7 ∧ b = false) ∨
    (t = 20 ∧ k = 2 ∧ b = false) ∨ (t = 21 ∧ k = 2 ∧ b = true) ∨ (t = 22 ∧ k = 2 ∧ b = false) ∨
    (t = 23 ∧ k = 4 ∧ b = false) ∨ (t = 24 ∧ k = 4 ∧ b = true) ∨ (t = 25 ∧ k = 4 ∧ b = false) ∨
    (t = 26 ∧ k = 1 ∧ b = false) ∨ (t = 27 ∧ k = 6 ∧ b = false) →
    ∀ i : Fin 8, (if i = k then b else prefPendingIsSome t i) = prefPendingIsSome (t + 1) i := by
  rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) <;>
    decide

/-- Exact shape and pending characterization on `t ≤ 28`, parameterized by an opaque `s`
satisfying the `Run.state` recurrence so the kernel never unfolds `Run.state` 28 times. -/
private lemma state_prefix_aux (P : Program)
    (h1 : ∀ v : View, ∀ d : ZMod 6,
      v.near d ≠ .empty → (∀ e, e ≠ d → v.near e = .empty) → P v = .expand (d + 3))
    (s : ℕ → State (Fin 8))
    (hs0 : s 0 = ⟨init8, fun _ => none⟩)
    (hrec : ∀ t, s (t + 1) = (s t).step P ⟨false, false⟩ run8.orient (run8.ev t)) :
    (∀ t ≤ 28, (s t).shape = prefShape t) ∧
    (∀ t ≤ 28, ∀ i : Fin 8, ((s t).pending i).isSome = prefPendingIsSome t i) := by
  -- Step 0..8
  have h08 : ∀ t ≤ 8, (s t).shape = init8 ∧
      ∀ i : Fin 8, (s t).pending i = if (i : ℕ) < t then some (.toward (initTarget i)) else none := by
    intro t ht
    induction t with
    | zero => exact ⟨by rw [hs0], fun i => by simp [hs0]⟩
    | succ t ih =>
      obtain ⟨hsh, hpe⟩ := ih (by omega)
      have hlt : t < 8 := by omega
      have hev : run8.ev t = .look ⟨t, hlt⟩ := by interval_cases t <;> rfl
      have hnone : (s t).pending ⟨t, hlt⟩ = none := by simp [hpe ⟨t, hlt⟩]
      have hstep : s (t + 1) = ⟨init8, Function.update (s t).pending ⟨t, hlt⟩ (some (.toward (initTarget ⟨t, hlt⟩)))⟩ := by
        rw [hrec t, hev]; simp only [State.step, hnone, ↓reduceIte, hsh]
        congr 1; simp only [run8, init_look_decision P h1 ⟨t, hlt⟩]
      rw [hstep]
      refine ⟨rfl, fun i => ?_⟩
      by_cases hi : i = ⟨t, hlt⟩
      · subst hi; simp
      · dsimp only; rw [Function.update_of_ne hi, hpe i]
        have hne : (i : ℕ) ≠ t := fun h => hi (Fin.ext h)
        by_cases h1' : (i : ℕ) < t <;> simp [h1', show ((i : ℕ) < t + 1) ↔ (i : ℕ) < t by omega]
  have hs8_sh : (s 8).shape = prefShape 8 := by
    rw [(h08 8 le_rfl).1]; funext i; fin_cases i <;> rfl
  have hs8_pe : ∀ i : Fin 8, (s 8).pending i = some (.toward (initTarget i)) := by
    intro i; simp [(h08 8 le_rfl).2 i, i.isLt]
  -- Macro-like helper for one expand step when pending i = some (.toward w)
  have do_expand : ∀ (t : ℕ) (i : Fin 8) (w : Node),
      run8.ev t = .move i → (s t).shape = prefShape t → (s t).pending i = some (.toward w) →
      (prefShape t i).tail = none → isAdj (prefShape t i).head w = true →
      ¬ edgeOccupied (prefShape t) (prefShape t i).head w →
      Function.update (prefShape t) i ⟨(prefShape t i).head, some w⟩ = prefShape (t + 1) →
      (s (t + 1)).shape = prefShape (t + 1) ∧ (s (t + 1)).pending = Function.update (s t).pending i none := by
    intro t i w hev hsh hpi ht ha hf hupd
    rw [hrec t, hev]; simp only [State.step, hpi, hsh]
    exact ⟨by rw [expand_on_free_edge (prefShape t) i w ht ((adj_iff_isAdj _ _).2 ha) hf, hupd], trivial⟩
  have do_look : ∀ (t : ℕ) (i : Fin 8),
      run8.ev t = .look i → (s t).shape = prefShape t → (s t).pending i = none →
      prefShape t = prefShape (t + 1) →
      (s (t + 1)).shape = prefShape (t + 1) ∧
      ∃ d, (s (t + 1)).pending = Function.update (s t).pending i (some d) := by
    intro t i hev hsh hpi hsame
    rw [hrec t, hev]; simp only [State.step, hpi, ↓reduceIte, hsh]
    exact ⟨hsame, _, rfl⟩
  have do_contract : ∀ (t : ℕ) (i : Fin 8) (w : Node),
      run8.ev t = .move i → (s t).shape = prefShape t → (∃ d, (s t).pending i = some d) →
      (prefShape t i).tail = some w → (∀ j : Fin 8, (prefShape t j).head ≠ w) →
      Function.update (prefShape t) i ⟨w, none⟩ = prefShape (t + 1) →
      (s (t + 1)).shape = prefShape (t + 1) ∧ (s (t + 1)).pending = Function.update (s t).pending i none := by
    intro t i w hev hsh ⟨d, hpi⟩ ht hw hupd
    rw [hrec t, hev]; simp only [State.step, hpi, hsh]
    exact ⟨by rw [step_contract_helper ht hw, hupd], trivial⟩
  have no_edge : ∀ (t : ℕ) (i : Fin 8) (w : Node),
      (∀ j : Fin 8, (prefShape t j).tail = none) → ¬ edgeOccupied (prefShape t) (prefShape t i).head w :=
    fun t i w hc ⟨j, hj⟩ => by rcases hj with ⟨_, h⟩ | ⟨_, h⟩ <;> rw [hc j] at h <;> cases h
  -- Track pending of untouched particles cleanly without deep simp chains
  have keep3 : ∀ {t : ℕ} {k : Fin 8} {v : Option Decision} {j : Fin 8},
      (s (t + 1)).pending = Function.update (s t).pending k v → j ≠ k →
      (s (t + 1)).pending j = (s t).pending j :=
    fun h hne => by rw [h, Function.update_of_ne hne]
  have hu := pref_upd
  -- Walk t = 8 → 28
  have ⟨hs9_sh, hs9_pe⟩ := do_expand 8 0 (-3, 0) rfl hs8_sh (hs8_pe 0) rfl (by decide)
    (no_edge 8 0 _ (pref_all_contracted_at 8 (by decide))) hu.1
  have ⟨hs10_sh, d10, hs10_pe⟩ := do_look 9 0 rfl hs9_sh (by rw [hs9_pe, Function.update_self]) hu.2.1
  have ⟨hs11_sh, hs11_pe⟩ := do_contract 10 0 (-3, 0) rfl hs10_sh ⟨d10, by rw [hs10_pe, Function.update_self]⟩ rfl (by decide)
    hu.2.2.1
  have h11_rest : ∀ j : Fin 8, j ≠ 0 → (s 11).pending j = some (.toward (initTarget j)) :=
    fun j hj => by rw [keep3 hs11_pe hj, keep3 hs10_pe hj, keep3 hs9_pe hj, hs8_pe j]
  have ⟨hs12_sh, hs12_pe⟩ := do_expand 11 3 (0, 3) rfl hs11_sh (h11_rest 3 (by decide))
    rfl (by decide) (no_edge 11 3 _ (pref_all_contracted_at 11 (by decide))) hu.2.2.2.1
  have ⟨hs13_sh, d13, hs13_pe⟩ := do_look 12 3 rfl hs12_sh (by rw [hs12_pe, Function.update_self]) hu.2.2.2.2.1
  have ⟨hs14_sh, hs14_pe⟩ := do_contract 13 3 (0, 3) rfl hs13_sh ⟨d13, by rw [hs13_pe, Function.update_self]⟩ rfl (by decide)
    hu.2.2.2.2.2.1
  have h14_rest : ∀ j : Fin 8, j ≠ 0 → j ≠ 3 → (s 14).pending j = some (.toward (initTarget j)) :=
    fun j hj0 hj3 => by rw [keep3 hs14_pe hj3, keep3 hs13_pe hj3, keep3 hs12_pe hj3, h11_rest j hj0]
  have ⟨hs15_sh, hs15_pe⟩ := do_expand 14 5 (1, -3) rfl hs14_sh (h14_rest 5 (by decide) (by decide))
    rfl (by decide) (no_edge 14 5 _ (pref_all_contracted_at 14 (by decide))) hu.2.2.2.2.2.2.1
  have ⟨hs16_sh, d16, hs16_pe⟩ := do_look 15 5 rfl hs15_sh (by rw [hs15_pe, Function.update_self]) hu.2.2.2.2.2.2.2.1
  have ⟨hs17_sh, hs17_pe⟩ := do_contract 16 5 (1, -3) rfl hs16_sh ⟨d16, by rw [hs16_pe, Function.update_self]⟩ rfl (by decide)
    hu.2.2.2.2.2.2.2.2.1
  have h17_rest : ∀ j : Fin 8, j ≠ 0 → j ≠ 3 → j ≠ 5 → (s 17).pending j = some (.toward (initTarget j)) :=
    fun j hj0 hj3 hj5 => by rw [keep3 hs17_pe hj5, keep3 hs16_pe hj5, keep3 hs15_pe hj5, h14_rest j hj0 hj3]
  have ⟨hs18_sh, hs18_pe⟩ := do_expand 17 7 (4, 0) rfl hs17_sh (h17_rest 7 (by decide) (by decide) (by decide))
    rfl (by decide) (no_edge 17 7 _ (pref_all_contracted_at 17 (by decide))) hu.2.2.2.2.2.2.2.2.2.1
  have ⟨hs19_sh, d19, hs19_pe⟩ := do_look 18 7 rfl hs18_sh (by rw [hs18_pe, Function.update_self]) hu.2.2.2.2.2.2.2.2.2.2.1
  have ⟨hs20_sh, hs20_pe⟩ := do_contract 19 7 (4, 0) rfl hs19_sh ⟨d19, by rw [hs19_pe, Function.update_self]⟩ rfl (by decide)
    hu.2.2.2.2.2.2.2.2.2.2.2.1
  have h20_rest : ∀ j : Fin 8, j ≠ 0 → j ≠ 3 → j ≠ 5 → j ≠ 7 → (s 20).pending j = some (.toward (initTarget j)) :=
    fun j hj0 hj3 hj5 hj7 => by rw [keep3 hs20_pe hj7, keep3 hs19_pe hj7, keep3 hs18_pe hj7, h17_rest j hj0 hj3 hj5]
  have ⟨hs21_sh, hs21_pe⟩ := do_expand 20 2 (0, 0) rfl hs20_sh (h20_rest 2 (by decide) (by decide) (by decide) (by decide))
    rfl (by decide) (no_edge 20 2 _ (pref_all_contracted_at 20 (by decide))) hu.2.2.2.2.2.2.2.2.2.2.2.2.1
  have ⟨hs22_sh, d22, hs22_pe⟩ := do_look 21 2 rfl hs21_sh (by rw [hs21_pe, Function.update_self]) hu.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have ⟨hs23_sh, hs23_pe⟩ := do_contract 22 2 (0, 0) rfl hs22_sh ⟨d22, by rw [hs22_pe, Function.update_self]⟩ rfl (by decide)
    hu.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h23_rest : ∀ j : Fin 8, j = 4 ∨ j = 1 ∨ j = 6 → (s 23).pending j = some (.toward (initTarget j)) := by
    rintro j (rfl | rfl | rfl) <;>
      rw [keep3 hs23_pe (by decide), keep3 hs22_pe (by decide), keep3 hs21_pe (by decide),
        h20_rest _ (by decide) (by decide) (by decide) (by decide)]
  have ⟨hs24_sh, hs24_pe⟩ := do_expand 23 4 (1, 0) rfl hs23_sh (h23_rest 4 (Or.inl rfl))
    rfl (by decide) (no_edge 23 4 _ (pref_all_contracted_at 23 (by decide))) hu.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have ⟨hs25_sh, d25, hs25_pe⟩ := do_look 24 4 rfl hs24_sh (by rw [hs24_pe, Function.update_self]) hu.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have ⟨hs26_sh, hs26_pe⟩ := do_contract 25 4 (1, 0) rfl hs25_sh ⟨d25, by rw [hs25_pe, Function.update_self]⟩ rfl (by decide)
    hu.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h26_rest : ∀ j : Fin 8, j = 1 ∨ j = 6 → (s 26).pending j = some (.toward (initTarget j)) := by
    rintro j (rfl | rfl) <;>
      rw [keep3 hs26_pe (by decide), keep3 hs25_pe (by decide), keep3 hs24_pe (by decide),
        h23_rest _ (by simp)]
  have ⟨hs27_sh, hs27_pe⟩ := do_expand 26 1 (0, 0) rfl hs26_sh (h26_rest 1 (Or.inl rfl))
    rfl (by decide) (no_edge 26 1 _ (pref_all_contracted_at 26 (by decide))) hu.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have ⟨hs28_sh, hs28_pe⟩ := do_expand 27 6 (1, 0) rfl hs27_sh
    (by rw [keep3 hs27_pe (by decide), h26_rest 6 (Or.inr rfl)]; rfl)
    rfl (by decide) pref_edge_free_27 hu.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  -- Helper for pending isSome at step t+1 from step t
  have upd_isSome : ∀ (p : Fin 8 → Option Decision) (f : Fin 8 → Bool) (k : Fin 8) (v : Option Decision),
      (∀ i, (p i).isSome = f i) → ∀ i, (Function.update p k v i).isSome = if i = k then v.isSome else f i := by
    intro p f k v h i; by_cases hik : i = k <;> simp [hik, h]
  have hp_le8 : ∀ t ≤ 8, ∀ i : Fin 8, ((s t).pending i).isSome = prefPendingIsSome t i := by
    intro t ht i
    rw [(h08 t ht).2 i]
    by_cases ht7 : t ≤ 7
    · by_cases hi : (i : ℕ) < t <;> simp [prefPendingIsSome, ht7, hi]
    · have ht8 : t = 8 := by omega
      subst ht8; fin_cases i <;> rfl
  -- Step isSome from 8 to 28 in one tiny chain
  have step_isSome : ∀ (t : ℕ) (k : Fin 8) (v : Option Decision) (b : Bool),
      v.isSome = b →
      (∀ i, ((s t).pending i).isSome = prefPendingIsSome t i) →
      (s (t + 1)).pending = Function.update (s t).pending k v →
      (∀ i : Fin 8, (if i = k then b else prefPendingIsSome t i) = prefPendingIsSome (t + 1) i) →
      ∀ i, ((s (t + 1)).pending i).isSome = prefPendingIsSome (t + 1) i := by
    intro t k v b hv h hpe hcheck i
    rw [hpe, upd_isSome _ _ _ _ h i, hv, hcheck i]
  have hp9 := step_isSome 8 0 none false rfl (hp_le8 8 le_rfl) hs9_pe (pref_isSome_step 8 0 false (by simp))
  have hp10 := step_isSome 9 0 (some d10) true rfl hp9 hs10_pe (pref_isSome_step 9 0 true (by simp))
  have hp11 := step_isSome 10 0 none false rfl hp10 hs11_pe (pref_isSome_step 10 0 false (by simp))
  have hp12 := step_isSome 11 3 none false rfl hp11 hs12_pe (pref_isSome_step 11 3 false (by simp))
  have hp13 := step_isSome 12 3 (some d13) true rfl hp12 hs13_pe (pref_isSome_step 12 3 true (by simp))
  have hp14 := step_isSome 13 3 none false rfl hp13 hs14_pe (pref_isSome_step 13 3 false (by simp))
  have hp15 := step_isSome 14 5 none false rfl hp14 hs15_pe (pref_isSome_step 14 5 false (by simp))
  have hp16 := step_isSome 15 5 (some d16) true rfl hp15 hs16_pe (pref_isSome_step 15 5 true (by simp))
  have hp17 := step_isSome 16 5 none false rfl hp16 hs17_pe (pref_isSome_step 16 5 false (by simp))
  have hp18 := step_isSome 17 7 none false rfl hp17 hs18_pe (pref_isSome_step 17 7 false (by simp))
  have hp19 := step_isSome 18 7 (some d19) true rfl hp18 hs19_pe (pref_isSome_step 18 7 true (by simp))
  have hp20 := step_isSome 19 7 none false rfl hp19 hs20_pe (pref_isSome_step 19 7 false (by simp))
  have hp21 := step_isSome 20 2 none false rfl hp20 hs21_pe (pref_isSome_step 20 2 false (by simp))
  have hp22 := step_isSome 21 2 (some d22) true rfl hp21 hs22_pe (pref_isSome_step 21 2 true (by simp))
  have hp23 := step_isSome 22 2 none false rfl hp22 hs23_pe (pref_isSome_step 22 2 false (by simp))
  have hp24 := step_isSome 23 4 none false rfl hp23 hs24_pe (pref_isSome_step 23 4 false (by simp))
  have hp25 := step_isSome 24 4 (some d25) true rfl hp24 hs25_pe (pref_isSome_step 24 4 true (by simp))
  have hp26 := step_isSome 25 4 none false rfl hp25 hs26_pe (pref_isSome_step 25 4 false (by simp))
  have hp27 := step_isSome 26 1 none false rfl hp26 hs27_pe (pref_isSome_step 26 1 false (by simp))
  have hp28 := step_isSome 27 6 none false rfl hp27 hs28_pe (pref_isSome_step 27 6 false (by simp))
  refine ⟨?_, ?_⟩
  · intro t ht
    by_cases ht8 : t ≤ 8
    · rw [(h08 t ht8).1]; funext i; fin_cases i <;> simp [prefShape, init8, initPos, ht8, show t ≤ 11 by omega,
        show t ≤ 14 by omega, show t ≤ 17 by omega, show t ≤ 20 by omega, show t ≤ 23 by omega,
        show t ≤ 26 by omega, show t ≤ 27 by omega]
    · rcases (by omega : t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨
        t = 16 ∨ t = 17 ∨ t = 18 ∨ t = 19 ∨ t = 20 ∨ t = 21 ∨ t = 22 ∨ t = 23 ∨ t = 24 ∨
        t = 25 ∨ t = 26 ∨ t = 27 ∨ t = 28) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hs9_sh
      · exact hs10_sh
      · exact hs11_sh
      · exact hs12_sh
      · exact hs13_sh
      · exact hs14_sh
      · exact hs15_sh
      · exact hs16_sh
      · exact hs17_sh
      · exact hs18_sh
      · exact hs19_sh
      · exact hs20_sh
      · exact hs21_sh
      · exact hs22_sh
      · exact hs23_sh
      · exact hs24_sh
      · exact hs25_sh
      · exact hs26_sh
      · exact hs27_sh
      · exact hs28_sh
  · intro t ht
    by_cases ht8 : t ≤ 8
    · exact hp_le8 t ht8
    · rcases (by omega : t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨
        t = 16 ∨ t = 17 ∨ t = 18 ∨ t = 19 ∨ t = 20 ∨ t = 21 ∨ t = 22 ∨ t = 23 ∨ t = 24 ∨
        t = 25 ∨ t = 26 ∨ t = 27 ∨ t = 28) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hp9
      · exact hp10
      · exact hp11
      · exact hp12
      · exact hp13
      · exact hp14
      · exact hp15
      · exact hp16
      · exact hp17
      · exact hp18
      · exact hp19
      · exact hp20
      · exact hp21
      · exact hp22
      · exact hp23
      · exact hp24
      · exact hp25
      · exact hp26
      · exact hp27
      · exact hp28

private lemma state_prefix (P : Program)
    (h1 : ∀ v : View, ∀ d : ZMod 6,
      v.near d ≠ .empty → (∀ e, e ≠ d → v.near e = .empty) → P v = .expand (d + 3)) :
    let s := run8.state P ⟨false, false⟩ init8
    (∀ t ≤ 28, (s t).shape = prefShape t) ∧
    (∀ t ≤ 28, ∀ i : Fin 8, ((s t).pending i).isSome = prefPendingIsSome t i) :=
  state_prefix_aux P h1 (run8.state P ⟨false, false⟩ init8) rfl (fun _ => rfl)

private lemma prefPendingIsSome_28 : ∀ i : Fin 8, prefPendingIsSome 28 i = false := by decide

/-- For `t ≥ 28`, the shape stays `deadShape` forever and `pending` follows the 8-step cycle. -/
private lemma state_tail (P : Program)
    (h1 : ∀ v : View, ∀ d : ZMod 6,
      v.near d ≠ .empty → (∀ e, e ≠ d → v.near e = .empty) → P v = .expand (d + 3))
    (h2 : ∀ v : View,
      v.near 0 ≠ .empty → v.near 3 ≠ .empty →
      v.near 1 = .empty → v.near 2 = .empty → v.near 4 = .empty → v.near 5 = .empty →
      P v = .stay) :
    ∀ k : ℕ, (run8.state P ⟨false, false⟩ init8 (k + 28)).shape = deadShape ∧
      (∀ i, i ≠ 1 → i ≠ 2 → i ≠ 4 → i ≠ 6 → (run8.state P ⟨false, false⟩ init8 (k + 28)).pending i = none) ∧
      ((run8.state P ⟨false, false⟩ init8 (k + 28)).pending 1 = if k % 8 = 1 then some (resolve (deadShape 1) ⟨0, false⟩ (P (look ⟨false, false⟩ deadShape 1 ⟨0, false⟩))) else none) ∧
      ((run8.state P ⟨false, false⟩ init8 (k + 28)).pending 2 = if k % 8 = 3 then some .stay else none) ∧
      ((run8.state P ⟨false, false⟩ init8 (k + 28)).pending 4 = if k % 8 = 5 then some .stay else none) ∧
      ((run8.state P ⟨false, false⟩ init8 (k + 28)).pending 6 = if k % 8 = 7 then some (resolve (deadShape 6) ⟨0, false⟩ (P (look ⟨false, false⟩ deadShape 6 ⟨0, false⟩))) else none) := by
  obtain ⟨hsh, hp⟩ := state_prefix P h1
  have hs28_sh : (run8.state P ⟨false, false⟩ init8 28).shape = deadShape := by
    rw [hsh 28 le_rfl, prefShape_28]
  have hs28_pe : ∀ i : Fin 8, (run8.state P ⟨false, false⟩ init8 28).pending i = none := by
    intro i
    have h := hp 28 le_rfl i
    rw [prefPendingIsSome_28 i] at h
    exact Option.isNone_iff_eq_none.mp (Option.isSome_eq_false_iff.mp h)
  intro k
  induction k with
  | zero =>
    simp only [Nat.zero_add, Nat.zero_mod, OfNat.zero_ne_ofNat, ↓reduceIte]
    exact ⟨hs28_sh, fun i _ _ _ _ => hs28_pe i, hs28_pe 1, hs28_pe 2, hs28_pe 4, hs28_pe 6⟩
  | succ k ih =>
    obtain ⟨hshk, hoth, hp1, hp2, hp4, hp6⟩ := ih
    have hm : k % 8 < 8 := Nat.mod_lt _ (by decide)
    have hstep : run8.state P ⟨false, false⟩ init8 (k + 1 + 28) =
        (run8.state P ⟨false, false⟩ init8 (k + 28)).step P ⟨false, false⟩ run8.orient (ev8 (k + 28)) := rfl
    have hmod_succ : (k + 1) % 8 = (k % 8 + 1) % 8 := by omega
    rw [hstep]
    have hori : ∀ i : Fin 8, run8.orient i = ⟨0, false⟩ := fun _ => rfl
    rcases (by omega : k % 8 = 0 ∨ k % 8 = 1 ∨ k % 8 = 2 ∨ k % 8 = 3 ∨
        k % 8 = 4 ∨ k % 8 = 5 ∨ k % 8 = 6 ∨ k % 8 = 7) with
      h | h | h | h | h | h | h | h
    · have hev : ev8 (k + 28) = .look 1 := by simp [ev8, h]
      have h1n : (run8.state P ⟨false, false⟩ init8 (k + 28)).pending 1 = none := by simp [hp1, h]
      rw [hev]; simp only [State.step, h1n, ↓reduceIte, hshk, hori, hmod_succ]
      refine ⟨trivial, fun i hi1 hi2 hi4 hi6 => by rw [Function.update_of_ne hi1]; exact hoth i hi1 hi2 hi4 hi6,
        by simp [h], by simp [hp2, h], by simp [hp4, h], by simp [hp6, h]⟩
    · have hev : ev8 (k + 28) = .move 1 := by simp [ev8, h]
      rw [hev]; simp only [State.step, hp1, h, ↓reduceIte, hshk, hmod_succ]
      have hcb : ∀ a, moveShape deadShape 1 a = deadShape 1 :=
        fun a => contract_blocked deadShape 1 (0, 0) a rfl ⟨2, rfl⟩
      refine ⟨by rw [hcb, Function.update_eq_self],
        fun i hi1 hi2 hi4 hi6 => by rw [Function.update_of_ne hi1]; exact hoth i hi1 hi2 hi4 hi6,
        by simp, by simp [hp2, h], by simp [hp4, h], by simp [hp6, h]⟩
    · have hev : ev8 (k + 28) = .look 2 := by simp [ev8, h]
      have h2n : (run8.state P ⟨false, false⟩ init8 (k + 28)).pending 2 = none := by simp [hp2, h]
      rw [hev]; simp only [State.step, h2n, ↓reduceIte, hshk, hori, hmod_succ,
        dead_look_stay P h2 2 (Or.inl rfl)]
      refine ⟨trivial, fun i hi1 hi2 hi4 hi6 => by rw [Function.update_of_ne hi2]; exact hoth i hi1 hi2 hi4 hi6,
        by simp [hp1, h], by simp [h], by simp [hp4, h], by simp [hp6, h]⟩
    · have hev : ev8 (k + 28) = .move 2 := by simp [ev8, h]
      rw [hev]; simp only [State.step, hp2, h, ↓reduceIte, hshk, hmod_succ]
      have hst : moveShape deadShape 2 .stay = deadShape 2 := by simp [moveShape, deadShape]
      refine ⟨by rw [hst, Function.update_eq_self],
        fun i hi1 hi2 hi4 hi6 => by rw [Function.update_of_ne hi2]; exact hoth i hi1 hi2 hi4 hi6,
        by simp [hp1, h], by simp, by simp [hp4, h], by simp [hp6, h]⟩
    · have hev : ev8 (k + 28) = .look 4 := by simp [ev8, h]
      have h4n : (run8.state P ⟨false, false⟩ init8 (k + 28)).pending 4 = none := by simp [hp4, h]
      rw [hev]; simp only [State.step, h4n, ↓reduceIte, hshk, hori, hmod_succ,
        dead_look_stay P h2 4 (Or.inr rfl)]
      refine ⟨trivial, fun i hi1 hi2 hi4 hi6 => by rw [Function.update_of_ne hi4]; exact hoth i hi1 hi2 hi4 hi6,
        by simp [hp1, h], by simp [hp2, h], by simp [h], by simp [hp6, h]⟩
    · have hev : ev8 (k + 28) = .move 4 := by simp [ev8, h]
      rw [hev]; simp only [State.step, hp4, h, ↓reduceIte, hshk, hmod_succ]
      have hst : moveShape deadShape 4 .stay = deadShape 4 := by simp [moveShape, deadShape]
      refine ⟨by rw [hst, Function.update_eq_self],
        fun i hi1 hi2 hi4 hi6 => by rw [Function.update_of_ne hi4]; exact hoth i hi1 hi2 hi4 hi6,
        by simp [hp1, h], by simp [hp2, h], by simp, by simp [hp6, h]⟩
    · have hev : ev8 (k + 28) = .look 6 := by simp [ev8, h]
      have h6n : (run8.state P ⟨false, false⟩ init8 (k + 28)).pending 6 = none := by simp [hp6, h]
      rw [hev]; simp only [State.step, h6n, ↓reduceIte, hshk, hori, hmod_succ]
      refine ⟨trivial, fun i hi1 hi2 hi4 hi6 => by rw [Function.update_of_ne hi6]; exact hoth i hi1 hi2 hi4 hi6,
        by simp [hp1, h], by simp [hp2, h], by simp [hp4, h], by simp [h]⟩
    · have hev : ev8 (k + 28) = .move 6 := by simp [ev8, h]
      rw [hev]; simp only [State.step, hp6, h, ↓reduceIte, hshk, hmod_succ]
      have hcb : ∀ a, moveShape deadShape 6 a = deadShape 6 :=
        fun a => contract_blocked deadShape 6 (1, 0) a rfl ⟨4, rfl⟩
      refine ⟨by rw [hcb, Function.update_eq_self],
        fun i hi1 hi2 hi4 hi6 => by rw [Function.update_of_ne hi6]; exact hoth i hi1 hi2 hi4 hi6,
        by simp [hp1, h], by simp [hp2, h], by simp [hp4, h], by simp⟩

-- Fast decidable checks for prefix phasing, isolation, expansion, pending
private lemma pref_phased_look : ∀ t : Fin 28, ∀ i : Fin 8,
    ev8 t.1 = .look i → prefPendingIsSome t.1 i = false := by decide

private lemma pref_phased_move : ∀ t : Fin 28, ∀ i : Fin 8,
    ev8 t.1 = .move i → prefPendingIsSome t.1 i = true := by decide

private lemma pref_isolated_0 : ∀ u : Fin 29, 10 ≤ u.1 → (prefShape u.1 0).tail = none →
    ∀ j : Fin 8, j ≠ 0 → isAdj (prefShape u.1 0).head (prefShape u.1 j).head = false := by decide
private lemma pref_isolated_3 : ∀ u : Fin 29, 13 ≤ u.1 → (prefShape u.1 3).tail = none →
    ∀ j : Fin 8, j ≠ 3 → isAdj (prefShape u.1 3).head (prefShape u.1 j).head = false := by decide
private lemma pref_isolated_5 : ∀ u : Fin 29, 16 ≤ u.1 → (prefShape u.1 5).tail = none →
    ∀ j : Fin 8, j ≠ 5 → isAdj (prefShape u.1 5).head (prefShape u.1 j).head = false := by decide
private lemma pref_isolated_7 : ∀ u : Fin 29, 19 ≤ u.1 → (prefShape u.1 7).tail = none →
    ∀ j : Fin 8, j ≠ 7 → isAdj (prefShape u.1 7).head (prefShape u.1 j).head = false := by decide

private lemma dead_isolated : ∀ i ∈ ({0, 3, 5, 7} : List (Fin 8)), ∀ j : Fin 8, j ≠ i →
    isAdj (deadShape i).head (deadShape j).head = false := by decide

private lemma pref_no_idle_exp_after :
    (∀ t : Fin 29, 10 ≤ t.1 → prefPendingIsSome t.1 0 = false → (prefShape t.1 0).tail = none) ∧
    (∀ t : Fin 29, 13 ≤ t.1 → prefPendingIsSome t.1 3 = false → (prefShape t.1 3).tail = none) ∧
    (∀ t : Fin 29, 16 ≤ t.1 → prefPendingIsSome t.1 5 = false → (prefShape t.1 5).tail = none) ∧
    (∀ t : Fin 29, 19 ≤ t.1 → prefPendingIsSome t.1 7 = false → (prefShape t.1 7).tail = none) := by decide

private lemma pref_pending_none_after :
    (∀ t : Fin 29, 11 ≤ t.1 → prefPendingIsSome t.1 0 = false) ∧
    (∀ t : Fin 29, 14 ≤ t.1 → prefPendingIsSome t.1 3 = false) ∧
    (∀ t : Fin 29, 17 ≤ t.1 → prefPendingIsSome t.1 5 = false) ∧
    (∀ t : Fin 29, 20 ≤ t.1 → prefPendingIsSome t.1 7 = false) := by decide

private lemma pref_look_guard : ∀ t : Fin 28, ∀ i : Fin 8,
    ev8 t.1 = .look i → (prefShape t.1 i).tail = none →
    ∃ j : Fin 8, i ≠ j ∧ isAdj (prefShape t.1 i).head (prefShape t.1 j).head = true := by decide

/-- `run8` is admissible under `eventDrivenLaterReading` for any Algorithm A program `P`. -/
private lemma run8_admissible (P : Program)
    (h1 : ∀ v : View, ∀ d : ZMod 6,
      v.near d ≠ .empty → (∀ e, e ≠ d → v.near e = .empty) → P v = .expand (d + 3))
    (h2 : ∀ v : View,
      v.near 0 ≠ .empty → v.near 3 ≠ .empty →
      v.near 1 = .empty → v.near 2 = .empty → v.near 4 = .empty → v.near 5 = .empty →
      P v = .stay) :
    Admissible eventDrivenLaterReading P world8 run8 := by
  change True ∧ Phased run8 (run8.state P ⟨false, false⟩ init8) ∧
    EventDriven run8 (run8.state P ⟨false, false⟩ init8)
  let s := run8.state P ⟨false, false⟩ init8
  obtain ⟨hsh, hp⟩ := state_prefix P h1
  have htail := state_tail P h1 h2
  have active_look : ∀ i ∈ ({1, 2, 4, 6} : Finset (Fin 8)), ∀ t, ∃ u ≥ t, run8.ev u = .look i := by
    intro i hi t
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl
    · exact ⟨8 * t + 28, by omega, by simp [run8, ev8]⟩
    · exact ⟨8 * t + 2 + 28, by omega, by simp [run8, ev8, Nat.add_mod]⟩
    · exact ⟨8 * t + 4 + 28, by omega, by simp [run8, ev8, Nat.add_mod]⟩
    · exact ⟨8 * t + 6 + 28, by omega, by simp [run8, ev8, Nat.add_mod]⟩
  have active_move : ∀ i ∈ ({1, 2, 4, 6} : Finset (Fin 8)), ∀ t, ∃ u ≥ t, run8.ev u = .move i := by
    intro i hi t
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl
    · exact ⟨8 * t + 1 + 28, by omega, by simp [run8, ev8, Nat.add_mod]⟩
    · exact ⟨8 * t + 3 + 28, by omega, by simp [run8, ev8, Nat.add_mod]⟩
    · exact ⟨8 * t + 5 + 28, by omega, by simp [run8, ev8, Nat.add_mod]⟩
    · exact ⟨8 * t + 7 + 28, by omega, by simp [run8, ev8, Nat.add_mod]⟩
  refine ⟨trivial, ?_, ?_, ?_, ?_, ?_⟩
  · -- Phased
    intro t i
    by_cases ht : t < 28
    · constructor
      · intro hl
        have hf := pref_phased_look ⟨t, ht⟩ i hl
        have h := hp t (by omega) i
        rw [hf] at h
        exact Option.isNone_iff_eq_none.mp (Option.isSome_eq_false_iff.mp h)
      · intro hm
        have ht' := pref_phased_move ⟨t, ht⟩ i hm
        have h := hp t (by omega) i
        rw [ht'] at h
        exact Option.isSome_iff_ne_none.mp h
    · obtain ⟨k, rfl⟩ : ∃ k, t = k + 28 := ⟨t - 28, by omega⟩
      obtain ⟨_, _, hp1, hp2, hp4, hp6⟩ := htail k
      have hm : k % 8 < 8 := Nat.mod_lt _ (by decide)
      rcases (by omega : k % 8 = 0 ∨ k % 8 = 1 ∨ k % 8 = 2 ∨ k % 8 = 3 ∨
          k % 8 = 4 ∨ k % 8 = 5 ∨ k % 8 = 6 ∨ k % 8 = 7) with
        h | h | h | h | h | h | h | h <;>
        constructor <;> intro hev <;> simp [run8, ev8, h] at hev <;>
        cases hev <;> simp [hp1, hp2, hp4, hp6, h]
  · -- EDGuard
    intro t i hl hc
    by_cases ht : t < 28
    · have hst := hsh t (by omega)
      have hc' : (prefShape t i).tail = none := by rw [← hst]; exact hc
      obtain ⟨j, hne, hadj⟩ := pref_look_guard ⟨t, ht⟩ i hl hc'
      exact (triggerAt_iff.2 ⟨hc, j, hne, by rw [hst]; exact (adj_iff_isAdj _ _).2 hadj⟩).owed
    · obtain ⟨k, rfl⟩ : ∃ k, t = k + 28 := ⟨t - 28, by omega⟩
      have hsk := (htail k).1
      have hm : k % 8 < 8 := Nat.mod_lt _ (by decide)
      rcases (by omega : k % 8 = 0 ∨ k % 8 = 1 ∨ k % 8 = 2 ∨ k % 8 = 3 ∨
          k % 8 = 4 ∨ k % 8 = 5 ∨ k % 8 = 6 ∨ k % 8 = 7) with
        h | h | h | h | h | h | h | h <;> simp [run8, ev8, h] at hl
      · subst hl; exfalso; simp [hsk, deadShape, Amp.contracted] at hc
      · subst hl
        exact (triggerAt_iff.2 ⟨hc, 4, by decide, ⟨0, by simp [hsk, deadShape, dirVec]⟩⟩).owed
      · subst hl
        exact (triggerAt_iff.2 ⟨hc, 2, by decide, ⟨3, by simp [hsk, deadShape, dirVec]⟩⟩).owed
      · subst hl; exfalso; simp [hsk, deadShape, Amp.contracted] at hc
  · -- Owed → later look
    intro t i ho
    have isolated_absurd : ∀ (t0 : ℕ) (hhi : i ∈ ({0, 3, 5, 7} : List (Fin 8))),
        run8.ev t0 = .look i →
        (∀ u : Fin 29, t0 + 1 ≤ u.1 → (prefShape u.1 i).tail = none →
          ∀ j : Fin 8, j ≠ i → isAdj (prefShape u.1 i).head (prefShape u.1 j).head = false) →
        ∃ u ≥ t, run8.ev u = .look i := by
      intro t0 hhi hlook hiso
      by_cases ht : t ≤ t0
      · exact ⟨t0, ht, hlook⟩
      · exfalso
        obtain ⟨u, hut, ⟨hcu, j, hne, hadj⟩, hno⟩ := ho
        by_cases hu : u ≤ t0
        · exact hno t0 hu (by omega) hlook
        · rw [adj_iff_isAdj] at hadj
          by_cases hu28 : u ≤ 28
          · rw [hsh u hu28] at hadj hcu
            have hf := hiso ⟨u, by omega⟩ (show t0 + 1 ≤ u by omega) hcu j hne.symm
            rw [hf] at hadj; cases hadj
          · have hsu : (s u).shape = deadShape := by
              simpa [Nat.sub_add_cancel (by omega : 28 ≤ u)] using (htail (u - 28)).1
            rw [hsu] at hadj
            have hf := dead_isolated i hhi j hne.symm
            rw [hf] at hadj; cases hadj
    fin_cases i
    · exact isolated_absurd 9 (by decide) rfl pref_isolated_0
    · exact active_look 1 (by decide) t
    · exact active_look 2 (by decide) t
    · exact isolated_absurd 12 (by decide) rfl pref_isolated_3
    · exact active_look 4 (by decide) t
    · exact isolated_absurd 15 (by decide) rfl pref_isolated_5
    · exact active_look 6 (by decide) t
    · exact isolated_absurd 18 (by decide) rfl pref_isolated_7
  · -- Expanded with pending = none → later look
    intro t i hpnone hexp
    have exp_helper : ∀ (t0 : ℕ), run8.ev t0 = .look i →
        (∀ u : Fin 29, t0 + 1 ≤ u.1 → prefPendingIsSome u.1 i = false → (prefShape u.1 i).tail = none) →
        (deadShape i).tail = none →
        ∃ u ≥ t, run8.ev u = .look i := by
      intro t0 hlook hpc hdc
      by_cases ht : t ≤ t0
      · exact ⟨t0, ht, hlook⟩
      · exfalso
        obtain ⟨w, hw⟩ := hexp
        by_cases hu28 : t ≤ 28
        · have hpf : prefPendingIsSome t i = false := by
            have h := hp t hu28 i
            rw [hpnone] at h; exact h.symm
          rw [hsh t hu28, hpc ⟨t, by omega⟩ (show t0 + 1 ≤ t by omega) hpf] at hw; cases hw
        · have hst : (s t).shape = deadShape := by
            simpa [Nat.sub_add_cancel (by omega : 28 ≤ t)] using (htail (t - 28)).1
          rw [hst, hdc] at hw; cases hw
    fin_cases i
    · exact exp_helper 9 rfl pref_no_idle_exp_after.1 rfl
    · exact active_look 1 (by decide) t
    · exact active_look 2 (by decide) t
    · exact exp_helper 12 rfl pref_no_idle_exp_after.2.1 rfl
    · exact active_look 4 (by decide) t
    · exact exp_helper 15 rfl pref_no_idle_exp_after.2.2.1 rfl
    · exact active_look 6 (by decide) t
    · exact exp_helper 18 rfl pref_no_idle_exp_after.2.2.2 rfl
  · -- Pending ≠ none → later move
    intro t i hpne
    have move_helper : ∀ (t0 : ℕ), run8.ev t0 = .move i →
        (∀ u : Fin 29, t0 + 1 ≤ u.1 → prefPendingIsSome u.1 i = false) →
        i ≠ 1 → i ≠ 2 → i ≠ 4 → i ≠ 6 →
        ∃ u ≥ t, run8.ev u = .move i := by
      intro t0 hmov hpf h1' h2' h4' h6'
      by_cases ht : t ≤ t0
      · exact ⟨t0, ht, hmov⟩
      · exfalso
        by_cases hu28 : t ≤ 28
        · have h := hp t hu28 i
          rw [hpf ⟨t, by omega⟩ (show t0 + 1 ≤ t by omega)] at h
          exact hpne (Option.isNone_iff_eq_none.mp (Option.isSome_eq_false_iff.mp h))
        · have h := (htail (t - 28)).2.1 i h1' h2' h4' h6'
          rw [Nat.sub_add_cancel (by omega : 28 ≤ t)] at h
          exact hpne h
    fin_cases i
    · exact move_helper 10 rfl pref_pending_none_after.1 (by decide) (by decide) (by decide) (by decide)
    · exact active_move 1 (by decide) t
    · exact active_move 2 (by decide) t
    · exact move_helper 13 rfl pref_pending_none_after.2.1 (by decide) (by decide) (by decide) (by decide)
    · exact active_move 4 (by decide) t
    · exact move_helper 16 rfl pref_pending_none_after.2.2.1 (by decide) (by decide) (by decide) (by decide)
    · exact active_move 6 (by decide) t
    · exact move_helper 19 rfl pref_pending_none_after.2.2.2 (by decide) (by decide) (by decide) (by decide)

/-- **Main counterexample**: any program matching Algorithm A of [Navarra2025Scattering]
on 1-neighbor views (`|I| = 5`: expand opposite) and 2-opposite-neighbor views (`|I| = 2`: stay)
fails to solve `world8` under `laterModel`.

The start: `(-2,0), (-1,0)`; `(0,1), (0,2)`; `(1,-1), (1,-2)`; `(2,0), (3,0)` (four disjoint pairs,
so not connected). The 28-step prefix: at `t = 0..7` all look; at `t = 8..19` the outer particles
move to `(-3,0)`, `(0,3)`, `(1,-3)`, `(4,0)` and are isolated; at `t = 20..25` the particles on
`(0,1)` and `(1,-1)` move to `(0,0)` and `(1,0)`; at `t = 26, 27` the particles on `(-1,0)` and
`(2,0)` execute their obsolete decisions and expand toward the occupied nodes `(0,0)` and `(1,0)`.
From `t = 28` on nothing changes. -/
theorem algA_fails_eventDriven (P : Program)
    (h1 : ∀ v : View, ∀ d : ZMod 6,
      v.near d ≠ .empty → (∀ e, e ≠ d → v.near e = .empty) → P v = .expand (d + 3))
    (h2 : ∀ v : View,
      v.near 0 ≠ .empty → v.near 3 ≠ .empty →
      v.near 1 = .empty → v.near 2 = .empty → v.near 4 = .empty → v.near 5 = .empty →
      P v = .stay) :
    ¬ (∀ w, laterModel.admits P w → laterModel.Solves P w) := by
  intro hsol
  obtain ⟨_, hruns⟩ := hsol world8 (world8_admits P)
  obtain ⟨T, ⟨hscat, hstab⟩, _⟩ := hruns run8 (run8_admissible P h1 h2)
  have hT28 : support (run8.state P ⟨false, false⟩ init8 (T + 28)).shape =
      support (run8.state P ⟨false, false⟩ init8 T).shape := hstab (T + 28) (by omega)
  have hdead : (run8.state P ⟨false, false⟩ init8 (T + 28)).shape = deadShape :=
    (state_tail P h1 h2 T).1
  rw [hdead] at hT28
  have h00 : (0, 0) ∈ support (run8.state P ⟨false, false⟩ init8 T).shape := by
    rw [← hT28]; exact Or.inl ⟨2, rfl⟩
  have h10 : (1, 0) ∈ support (run8.state P ⟨false, false⟩ init8 T).shape := by
    rw [← hT28]; exact Or.inl ⟨4, rfl⟩
  exact hscat (0, 0) h00 (1, 0) h10 ⟨0, by simp [dirVec]⟩

/-! ## Algorithm A -/

/-- The `k` consecutive directions `d, d+1, …, d+k-1` are all free. -/
def freeFrom (f : ZMod 6 → Bool) (k : ℕ) (d : ZMod 6) : Bool :=
  (List.range k).all fun j => f (d + (j : ZMod 6))

/-- The first direction from which `k` consecutive directions are free. -/
def findRun (f : ZMod 6 → Bool) (k : ℕ) : Option (ZMod 6) :=
  ([0, 1, 2, 3, 4, 5] : List (ZMod 6)).find? (freeFrom f k)

/-- **The target direction of Algorithm A**: the most central direction of the longest free
interval `I` if `2 < |I| < 6`, and `none` otherwise. For `|I| = 4` there are two central
directions; `right = true` takes the rightmost (the smaller, as directions are numbered
counterclockwise), `right = false` the leftmost. -/
def centre (right : Bool) (f : ZMod 6 → Bool) : Option (ZMod 6) :=
  if freeFrom f 6 0 then none else
  match findRun f 5 with
  | some d => some (d + 2)
  | none => match findRun f 4 with
    | some d => some (if right then d + 1 else d + 2)
    | none => (findRun f 3).map (· + 1)

/-- **Algorithm A** of [Navarra2025Scattering] (§4.1, PDF p. 6), on the one-hop view. -/
def algorithmA (right : Bool) : Program := fun v =>
  match centre right (fun d => decide (v.near d = .empty)) with
  | some d => .expand d
  | none => .stay

/-- `centre` is the paper's rule when `2 < |I| < 6`: if `d, …, d+k-1` is free and no `k+1`
consecutive directions are free, the target is the centre of this interval. -/
theorem centre_spec : ∀ (right : Bool) (f : ZMod 6 → Bool) (d : ZMod 6),
    (freeFrom f 5 d = true → (∀ e, freeFrom f 6 e = false) → centre right f = some (d + 2)) ∧
    (freeFrom f 4 d = true → (∀ e, freeFrom f 5 e = false) →
      centre right f = some (if right then d + 1 else d + 2)) ∧
    (freeFrom f 3 d = true → (∀ e, freeFrom f 4 e = false) → centre right f = some (d + 1)) := by
  decide +kernel

/-- `centre` is the paper's rule when `|I| ≤ 2` or `|I| = 6`: the particle stays. -/
theorem centre_none : ∀ (right : Bool) (f : ZMod 6 → Bool),
    ((∀ e, freeFrom f 3 e = false) ∨ (∀ e, f e = true)) → centre right f = none := by
  decide +kernel

private lemma centre_one : ∀ (right : Bool) (d : ZMod 6),
    centre right (fun e => decide (e ≠ d)) = some (d + 3) := by
  decide +kernel

private lemma centre_opposite : ∀ (right : Bool) (f : ZMod 6 → Bool),
    f 0 = false → f 3 = false → centre right f = none := by
  decide +kernel

/-- Algorithm A with one neighbour (`|I| = 5`): expand to the opposite side. -/
theorem algorithmA_one (right : Bool) (v : View) (d : ZMod 6) (hd : v.near d ≠ .empty)
    (he : ∀ e, e ≠ d → v.near e = .empty) : algorithmA right v = .expand (d + 3) := by
  have hf : (fun e => decide (v.near e = .empty)) = fun e => decide (e ≠ d) := by
    funext e
    by_cases h : e = d
    · subst h; simp [hd]
    · simp [h, he e h]
  simp only [algorithmA, hf, centre_one]

/-- Algorithm A with two opposite neighbours (`|I| ≤ 2`): stay. -/
theorem algorithmA_opposite (right : Bool) (v : View) (h0 : v.near 0 ≠ .empty)
    (h3 : v.near 3 ≠ .empty) : algorithmA right v = .stay := by
  simp only [algorithmA, centre_opposite right (fun d => decide (v.near d = .empty))
    (by simp [h0]) (by simp [h3])]

/-- Algorithm A itself fails on the 8-particle start, with either tie-breaking. -/
theorem algorithmA_fails_eventDriven (right : Bool) :
    ¬ (∀ w, laterModel.admits (algorithmA right) w →
      laterModel.Solves (algorithmA right) w) :=
  algA_fails_eventDriven _ (algorithmA_one right)
    (fun v h0 h3 _ _ _ _ => algorithmA_opposite right v h0 h3)

/-! ## Every guarded finite prefix extends to an ED-Async run ("later" reading) -/

section Continue

variable {n : ℕ}

private lemma step_look {s : State (Fin n)} {i : Fin n} (h : s.pending i = none) (P : Program)
    (sig : Sensing) (o : Fin n → LocalOrientation) :
    s.step P sig o (.look i) = ⟨s.shape, Function.update s.pending i
      (some (resolve (s.shape i) (o i) (P (look sig s.shape i (o i)))))⟩ := by
  simp [State.step, h]

private lemma step_move {s : State (Fin n)} {i : Fin n} {a : Decision}
    (h : s.pending i = some a) (P : Program) (sig : Sensing) (o : Fin n → LocalOrientation) :
    s.step P sig o (.move i) = ⟨Function.update s.shape i (moveShape s.shape i a),
      Function.update s.pending i none⟩ := by
  simp [State.step, h]

private lemma step_none (s : State (Fin n)) (P : Program) (sig : Sensing)
    (o : Fin n → LocalOrientation) (e : Event (Fin n)) (i : Fin n) (h : s.pending i = none)
    (he : e ≠ .look i) : (s.step P sig o e).pending i = none := by
  cases e with
  | idle => exact h
  | look j =>
    have hj : i ≠ j := fun hh => he (by rw [hh])
    simp only [State.step]
    split
    · simp [Function.update_of_ne hj, h]
    · exact h
  | move j =>
    simp only [State.step]
    split
    · exact h
    · by_cases hj : i = j
      · simp [hj]
      · simp [Function.update_of_ne hj, h]

private lemma step_some (s : State (Fin n)) (P : Program) (sig : Sensing)
    (o : Fin n → LocalOrientation) (e : Event (Fin n)) (i : Fin n) (h : s.pending i ≠ none)
    (he : e ≠ .move i) : (s.step P sig o e).pending i ≠ none := by
  cases e with
  | idle => exact h
  | look j =>
    simp only [State.step]
    split
    · rename_i hj
      have hij : i ≠ j := fun hh => h (by rw [hh]; exact hj)
      simpa [Function.update_of_ne hij] using h
    · exact h
  | move j =>
    have hj : i ≠ j := fun hh => he (by rw [hh])
    simp only [State.step]
    split
    · exact h
    · simpa [Function.update_of_ne hj] using h

private lemma step_shape (s : State (Fin n)) (P : Program) (sig : Sensing)
    (o : Fin n → LocalOrientation) (e : Event (Fin n)) (i : Fin n)
    (he : e ≠ .move i) : (s.step P sig o e).shape i = s.shape i := by
  cases e with
  | idle => rfl
  | look j => simp only [State.step]; split <;> rfl
  | move j =>
    have hj : i ≠ j := fun hh => he (by rw [hh])
    simp only [State.step]
    split
    · rfl
    · simp [Function.update_of_ne hj]

private lemma step_move_none (s : State (Fin n)) (P : Program) (sig : Sensing)
    (o : Fin n → LocalOrientation) (i : Fin n) :
    (s.step P sig o (.move i)).pending i = none := by
  simp only [State.step]
  split
  · assumption
  · simp

private lemma owed_succ {r : Run (Fin n)} {s : History (Fin n)} {t : ℕ} {i : Fin n} :
    Owed r s (t + 1) i ↔ (Owed r s t i ∧ r.ev t ≠ .look i) ∨ TriggerAt s (t + 1) i := by
  constructor
  · rintro ⟨u, hu, htr, hno⟩
    rcases Nat.lt_or_eq_of_le hu with h | rfl
    · exact Or.inl ⟨⟨u, by omega, htr, fun v h1 h2 => hno v h1 (by omega)⟩,
        hno t (by omega) (by omega)⟩
    · exact Or.inr htr
  · rintro (⟨⟨u, hu, htr, hno⟩, he⟩ | h)
    · refine ⟨u, by omega, htr, fun v h1 h2 => ?_⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h2) with h | rfl
      · exact hno v h1 h
      · exact he
    · exact h.owed

open Classical in
/-- The event at time `t` of the continuation: the prefix `pre` before `L`, then the particles in
cyclic order, each with a slot to look (if it is inactive and expanded, or owes an activation) and
a slot to move (if it has a pending decision). -/
noncomputable def nextEvent (hn : 0 < n) (pre : ℕ → Event (Fin n)) (L t : ℕ)
    (x : State (Fin n) × (Fin n → Prop)) : Event (Fin n) :=
  if t < L then pre t else
  if t % 2 = 0 then
    if x.1.pending ⟨t / 2 % n, Nat.mod_lt _ hn⟩ = none ∧
        ((x.1.shape ⟨t / 2 % n, Nat.mod_lt _ hn⟩).expanded ∨ x.2 ⟨t / 2 % n, Nat.mod_lt _ hn⟩)
    then .look ⟨t / 2 % n, Nat.mod_lt _ hn⟩ else .idle
  else if x.1.pending ⟨t / 2 % n, Nat.mod_lt _ hn⟩ ≠ none
    then .move ⟨t / 2 % n, Nat.mod_lt _ hn⟩ else .idle

/-- The states of the continuation, with the particles that owe an activation. -/
noncomputable def contHist (hn : 0 < n) (P : Program) (sig : Sensing)
    (o : Fin n → LocalOrientation) (init : Fin n → Shape) (pre : ℕ → Event (Fin n)) (L : ℕ) :
    ℕ → State (Fin n) × (Fin n → Prop)
  | 0 => (⟨init, fun _ => none⟩, fun i => Triggered init i)
  | t + 1 =>
    let x := contHist hn P sig o init pre L t
    let e := nextEvent hn pre L t x
    (x.1.step P sig o e,
      fun i => (x.2 i ∧ e ≠ .look i) ∨ Triggered (x.1.step P sig o e).shape i)

/-- The run that follows `pre` before `L` and the cyclic order afterwards. -/
noncomputable def contRun (hn : 0 < n) (P : Program) (sig : Sensing)
    (o : Fin n → LocalOrientation) (init : Fin n → Shape) (pre : ℕ → Event (Fin n)) (L : ℕ) :
    Run (Fin n) :=
  ⟨fun t => nextEvent hn pre L t (contHist hn P sig o init pre L t), o⟩

variable (hn : 0 < n) (P : Program) (sig : Sensing) (o : Fin n → LocalOrientation)
  (init : Fin n → Shape) (pre : ℕ → Event (Fin n)) (L : ℕ)

private lemma contRun_state (t : ℕ) :
    (contRun hn P sig o init pre L).state P sig init t = (contHist hn P sig o init pre L t).1 := by
  induction t with
  | zero => rfl
  | succ t ih => rw [Run.state, ih]; rfl

private lemma contRun_owed (t : ℕ) (i : Fin n) :
    Owed (contRun hn P sig o init pre L) ((contRun hn P sig o init pre L).state P sig init) t i ↔
      (contHist hn P sig o init pre L t).2 i := by
  induction t with
  | zero =>
    constructor
    · rintro ⟨u, hu, htr, _⟩
      obtain rfl : u = 0 := by omega
      exact htr
    · intro h
      exact TriggerAt.owed h
  | succ t ih =>
    rw [owed_succ, ih, triggerAt_iff, contRun_state]
    rfl

private lemma slot (k : ℕ) (i : Fin n) (b : ℕ) (hb : b < 2) :
    (⟨(2 * (n * k + i) + b) / 2 % n, Nat.mod_lt _ hn⟩ : Fin n) = i := by
  apply Fin.ext
  have h : (2 * (n * k + i) + b) / 2 = n * k + i := by omega
  simp only [h, Nat.mul_add_mod, Nat.mod_eq_of_lt i.isLt]

private lemma ev_look_slot (k : ℕ) (hk : L ≤ k) (i : Fin n)
    (hp : ((contRun hn P sig o init pre L).state P sig init (2 * (n * k + i))).pending i = none)
    (hx : (((contRun hn P sig o init pre L).state P sig init (2 * (n * k + i))).shape i).expanded ∨
      Owed (contRun hn P sig o init pre L) ((contRun hn P sig o init pre L).state P sig init)
        (2 * (n * k + i)) i) :
    (contRun hn P sig o init pre L).ev (2 * (n * k + i)) = .look i := by
  have hge : k ≤ n * k := Nat.le_mul_of_pos_left k hn
  rw [contRun_owed, contRun_state] at hx
  rw [contRun_state] at hp
  have hs := slot hn k i 0 (by decide)
  rw [Nat.add_zero] at hs
  change nextEvent hn pre L _ _ = _
  rw [nextEvent, ite_eq_right (by omega), ite_eq_left (by omega), hs, ite_eq_left ⟨hp, hx⟩]

private lemma ev_move_slot (k : ℕ) (hk : L ≤ k) (i : Fin n)
    (hp : ((contRun hn P sig o init pre L).state P sig init (2 * (n * k + i) + 1)).pending i ≠
      none) :
    (contRun hn P sig o init pre L).ev (2 * (n * k + i) + 1) = .move i := by
  have hge : k ≤ n * k := Nat.le_mul_of_pos_left k hn
  rw [contRun_state] at hp
  have hs := slot hn k i 1 (by decide)
  change nextEvent hn pre L _ _ = _
  rw [nextEvent, ite_eq_right (by omega), ite_eq_right (by omega), hs, ite_eq_left hp]

/-- **Every guarded finite prefix extends to an ED-Async run, "later" reading (`EventDriven`).** If before `L` the prefix looks only
at inactive particles, activates a contracted particle only next to another one, and moves only
particles with a pending decision, then `contRun` alternates looks and moves and is event-driven,
for every program. -/
theorem contRun_eventDriven
    (hpre : ∀ t < L, ∀ i,
      (pre t = .look i →
        ((contRun hn P sig o init pre L).state P sig init t).pending i = none ∧
        ((((contRun hn P sig o init pre L).state P sig init t).shape i).contracted →
          Triggered ((contRun hn P sig o init pre L).state P sig init t).shape i)) ∧
      (pre t = .move i →
        ((contRun hn P sig o init pre L).state P sig init t).pending i ≠ none)) :
    Phased (contRun hn P sig o init pre L) ((contRun hn P sig o init pre L).state P sig init) ∧
    EventDriven (contRun hn P sig o init pre L)
      ((contRun hn P sig o init pre L).state P sig init) := by
  have hlook := ev_look_slot hn P sig o init pre L
  have hmove := ev_move_slot hn P sig o init pre L
  have hst := contRun_state hn P sig o init pre L
  have how := contRun_owed hn P sig o init pre L
  have hev : ∀ t, (contRun hn P sig o init pre L).ev t =
      nextEvent hn pre L t (contHist hn P sig o init pre L t) := fun _ => rfl
  have hrec : ∀ t, (contRun hn P sig o init pre L).state P sig init (t + 1) =
      ((contRun hn P sig o init pre L).state P sig init t).step P sig o
        ((contRun hn P sig o init pre L).ev t) := fun _ => rfl
  -- what a look or a move of the run says about the state
  have hL : ∀ t i, (contRun hn P sig o init pre L).ev t = .look i →
      ((contRun hn P sig o init pre L).state P sig init t).pending i = none ∧
      ((((contRun hn P sig o init pre L).state P sig init t).shape i).contracted →
        Owed (contRun hn P sig o init pre L)
          ((contRun hn P sig o init pre L).state P sig init) t i) := by
    intro t i h
    by_cases ht : t < L
    · have h' : pre t = .look i := by rw [← h, hev, nextEvent, ite_eq_left ht]
      exact ⟨((hpre t ht i).1 h').1, fun hc => TriggerAt.owed (((hpre t ht i).1 h').2 hc)⟩
    · rw [hev, nextEvent, ite_eq_right ht] at h
      split at h
      · split at h
        · rename_i hc
          cases h
          rw [how, hst]
          refine ⟨hc.1, fun hcon => hc.2.resolve_left ?_⟩
          rintro ⟨w, hw⟩
          rw [show _ = none from hcon] at hw
          cases hw
        · cases h
      · split at h <;> cases h
  have hM : ∀ t i, (contRun hn P sig o init pre L).ev t = .move i →
      ((contRun hn P sig o init pre L).state P sig init t).pending i ≠ none := by
    intro t i h
    by_cases ht : t < L
    · exact (hpre t ht i).2 (by rw [← h, hev, nextEvent, ite_eq_left ht])
    · rw [hev, nextEvent, ite_eq_right ht] at h
      split at h
      · split at h <;> cases h
      · split at h
        · rename_i hc
          cases h
          rw [hst]
          exact hc
        · cases h
  generalize hr : contRun hn P sig o init pre L = r at *
  generalize hs : r.state P sig init = s at *
  -- a pending decision is executed
  have hA : ∀ t i, (s t).pending i ≠ none → ∃ u ≥ t, r.ev u = .move i := by
    intro t i hp
    by_contra hno
    push Not at hno
    have hk : ∀ k, (s (t + k)).pending i ≠ none := by
      intro k
      induction k with
      | zero => exact hp
      | succ k ih =>
        rw [← Nat.add_assoc, hrec]
        exact step_some _ P sig o _ i ih (hno _ (by omega))
    have hge : t + L ≤ n * (t + L) := Nat.le_mul_of_pos_left _ hn
    have h := hk (2 * (n * (t + L) + i) + 1 - t)
    rw [Nat.add_sub_cancel' (by omega)] at h
    exact hno _ (by omega) (hmove (t + L) (by omega) i h)
  have hN : ∀ t i, (s t).pending i = none → (∀ u ≥ t, r.ev u ≠ .look i) →
      ∀ u ≥ t, (s u).pending i = none := by
    intro t i hp hno u hu
    induction u, hu using Nat.le_induction with
    | base => exact hp
    | succ u hu ih =>
      rw [hrec]
      exact step_none _ P sig o _ i ih (hno u hu)
  refine ⟨fun t i => ⟨fun h => (hL t i h).1, hM t i⟩, fun t i h hc => (hL t i h).2 hc, ?_, ?_, hA⟩
  · -- an owed activation is served
    intro t i hO
    by_contra hno
    push Not at hno
    have hOk : ∀ u ≥ t, Owed r s u i := by
      intro u hu
      induction u, hu using Nat.le_induction with
      | base => exact hO
      | succ u hu ih => exact owed_succ.2 (Or.inl ⟨ih, hno u hu⟩)
    obtain ⟨t', ht', hp⟩ : ∃ t' ≥ t, (s t').pending i = none := by
      by_cases hp : (s t).pending i = none
      · exact ⟨t, le_rfl, hp⟩
      · obtain ⟨u, hu, he⟩ := hA t i hp
        refine ⟨u + 1, by omega, ?_⟩
        rw [hrec, he]
        exact step_move_none _ P sig o i
    have hge : t' + L ≤ n * (t' + L) := Nat.le_mul_of_pos_left _ hn
    exact hno _ (by omega) (hlook (t' + L) (by omega) i
      (hN t' i hp (fun u hu => hno u (by omega)) _ (by omega)) (Or.inr (hOk _ (by omega))))
  · -- an inactive expanded particle is activated
    intro t i hp hx
    by_contra hno
    push Not at hno
    have hpk := hN t i hp hno
    have hxk : ∀ u ≥ t, ((s u).shape i).expanded := by
      intro u hu
      induction u, hu using Nat.le_induction with
      | base => exact hx
      | succ u hu ih =>
        rw [hrec, step_shape _ P sig o _ i (fun he => hM u i he (hpk u hu))]
        exact ih
    have hge : t + L ≤ n * (t + L) := Nat.le_mul_of_pos_left _ hn
    exact hno _ (by omega) (hlook (t + L) (by omega) i (hpk _ (by omega))
      (Or.inl (hxk _ (by omega))))

end Continue

/-! ## The connected 19-particle start -/

/-- The connected start. The particles `0`, `18`, `14`, `11` on `(-1,0)`, `(2,0)`, `(0,1)`,
`(1,-1)` have exactly one neighbour each and form the deadlock; the other 15 form a frame. -/
def pos19 : Fin 19 → Node :=
  ![(-1, 0), (-2, 0), (-3, 1), (-2, -1), (-3, 2), (-1, -2), (-3, 3),
    (0, -2), (-2, 3), (1, -2), (-1, 3), (1, -1), (0, 2),
    (1, 2), (0, 1), (2, 2), (3, 1), (3, 0), (2, 0)]

/-- All 19 particles are contracted at the start. -/
def init19 : Fin 19 → Shape := fun i => ⟨pos19 i, none⟩

/-- The instance with the connected 19-particle start. -/
def world19 : MatterInstance :=
  { lineInstance 19 with
    n := 19
    init := init19
    sources := ∅
    colour := fun _ => false }

/-- A spanning tree of the start: every particle except `0` is next to a particle of smaller
index. -/
def parent19 : Fin 19 → Fin 19 :=
  ![0, 0, 1, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 12, 13, 15, 16, 17]

private lemma parent19_spec : ∀ i : Fin 19, i ≠ 0 →
    parent19 i < i ∧ isAdj (pos19 i) (pos19 (parent19 i)) = true := by decide

private lemma mem_world19 (x : Node) : x ∈ world19.occupied ↔ ∃ i, pos19 i = x := by
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨i, (Finset.mem_singleton.1 hi).symm⟩
  · rintro ⟨i, rfl⟩
    exact ⟨i, Finset.mem_singleton.2 rfl⟩

/-- **The 19-particle start is connected** (Definition 1, PDF p. 2). -/
theorem world19_connected : ConnectedShape world19.occupied := by
  have h0 : ∀ m : ℕ, ∀ i : Fin 19, (i : ℕ) = m →
      (MobilityMatters.Matter.induced world19.occupied).Reachable
        ⟨pos19 i, (mem_world19 _).2 ⟨i, rfl⟩⟩ ⟨pos19 0, (mem_world19 _).2 ⟨0, rfl⟩⟩ := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro i hi
      by_cases h : i = 0
      · subst h; exact SimpleGraph.Reachable.refl _
      · obtain ⟨hlt, hadj⟩ := parent19_spec i h
        refine SimpleGraph.Reachable.trans (SimpleGraph.Adj.reachable ?_)
          (ih (parent19 i) (by omega) (parent19 i) rfl)
        exact (adj_iff_isAdj _ _).2 hadj
  have : Nonempty world19.occupied := ⟨⟨pos19 0, (mem_world19 _).2 ⟨0, rfl⟩⟩⟩
  refine SimpleGraph.Connected.mk ?_
  rintro ⟨x, hx⟩ ⟨y, hy⟩
  obtain ⟨i, rfl⟩ := (mem_world19 x).1 hx
  obtain ⟨j, rfl⟩ := (mem_world19 y).1 hy
  exact (h0 i i rfl).trans (h0 j j rfl).symm

private lemma pos19_inj : ∀ i j : Fin 19, i ≠ j → pos19 i ≠ pos19 j := by decide

/-- The connected start is admitted by the model, for every program. -/
theorem world19_admits (P : Program) : laterModel.admits P world19 :=
  ⟨by decide, trivial, ⟨fun _ => trivial, fun i j hij =>
    ⟨pos19_inj i j hij, fun _ _ h => by simp [world19, init19, Uses] at h⟩⟩, fun _ => rfl⟩

/-- The 12-event prefix: the four particles `0`, `18`, `14`, `11` look; `14` moves to `(0,0)` and
`11` to `(1,0)`; then `0` and `18` execute their obsolete decisions. -/
def pre19 : ℕ → Event (Fin 19)
  | 0 => .look 0 | 1 => .look 18 | 2 => .look 14 | 3 => .look 11
  | 4 => .move 14 | 5 => .look 14 | 6 => .move 14
  | 7 => .move 11 | 8 => .look 11 | 9 => .move 11
  | 10 => .move 0 | 11 => .move 18
  | _ => .idle

/-- **The deadlocked core**: `0` and `18` are expanded toward the occupied nodes `(0,0)` and
`(1,0)`, on which `14` and `11` are contracted with no decision other than to stay. The other 15
particles are arbitrary. -/
def Core (s : State (Fin 19)) : Prop :=
  s.shape 0 = ⟨(-1, 0), some (0, 0)⟩ ∧ s.shape 14 = ⟨(0, 0), none⟩ ∧
  s.shape 11 = ⟨(1, 0), none⟩ ∧ s.shape 18 = ⟨(2, 0), some (1, 0)⟩ ∧
  (s.pending 14 = none ∨ s.pending 14 = some .stay) ∧
  (s.pending 11 = none ∨ s.pending 11 = some .stay)

private lemma opposite_look_stay (P : Program)
    (h2 : ∀ v : View, v.near 0 ≠ .empty → v.near 3 ≠ .empty → P v = .stay)
    (c : Fin 19 → Shape) (i j k : Fin 19) (hj : (c j).head = (c i).head + dirVec 0)
    (hk : (c k).head = (c i).head + dirVec 3) :
    resolve (c i) ⟨0, false⟩ (P (look ⟨false, false⟩ c i ⟨0, false⟩)) = .stay := by
  rw [h2 _ (cell_ne_empty_of_head (i := j) (by rw [neighbour_id, hj]))
    (cell_ne_empty_of_head (i := k) (by rw [neighbour_id, hk]))]
  rfl

/-- **The core is invariant** under every event, whatever the other particles do. -/
theorem core_step (P : Program)
    (h2 : ∀ v : View, v.near 0 ≠ .empty → v.near 3 ≠ .empty → P v = .stay)
    {s : State (Fin 19)} (h : Core s) (e : Event (Fin 19)) :
    Core (s.step P ⟨false, false⟩ (fun _ => ⟨0, false⟩) e) := by
  obtain ⟨h0, h14, h11, h18, p14, p11⟩ := h
  cases e with
  | idle => exact ⟨h0, h14, h11, h18, p14, p11⟩
  | look j =>
    by_cases hj : s.pending j = none
    · rw [step_look hj]
      refine ⟨h0, h14, h11, h18, ?_, ?_⟩
      · by_cases hh : (14 : Fin 19) = j
        · subst hh
          right
          simp only [Function.update_self]
          rw [opposite_look_stay P h2 s.shape 14 11 0 (by rw [h11, h14]; decide)
            (by rw [h0, h14]; decide)]
        · simpa only [Function.update_of_ne hh] using p14
      · by_cases hh : (11 : Fin 19) = j
        · subst hh
          right
          simp only [Function.update_self]
          rw [opposite_look_stay P h2 s.shape 11 18 14 (by rw [h18, h11]; decide)
            (by rw [h14, h11]; decide)]
        · simpa only [Function.update_of_ne hh] using p11
    · simp only [State.step, hj, ↓reduceIte]
      exact ⟨h0, h14, h11, h18, p14, p11⟩
  | move j =>
    cases hj : s.pending j with
    | none =>
      simp only [State.step, hj]
      exact ⟨h0, h14, h11, h18, p14, p11⟩
    | some a =>
      rw [step_move hj]
      have keep : ∀ k : Fin 19, (k = j → moveShape s.shape k a = s.shape k) →
          Function.update s.shape j (moveShape s.shape j a) k = s.shape k := by
        intro k hk
        by_cases hh : k = j
        · subst hh; rw [Function.update_self, hk rfl]
        · rw [Function.update_of_ne hh]
      have stay : ∀ k : Fin 19, (s.shape k).tail = none →
          (s.pending k = none ∨ s.pending k = some .stay) →
          k = j → moveShape s.shape k a = s.shape k := by
        rintro k ht hp rfl
        rw [hj] at hp
        obtain rfl : a = .stay := by simpa using hp
        simp [moveShape, ht]
      have pend : ∀ k : Fin 19, (s.pending k = none ∨ s.pending k = some .stay) →
          (Function.update s.pending j none k = none ∨
            Function.update s.pending j none k = some .stay) := by
        intro k hk
        by_cases hh : k = j
        · subst hh; simp
        · rwa [Function.update_of_ne hh]
      refine ⟨?_, ?_, ?_, ?_, pend 14 p14, pend 11 p11⟩
      · exact (keep 0 fun _ => contract_blocked s.shape 0 (0, 0) a (by rw [h0])
          ⟨14, by rw [h14]⟩).trans h0
      · exact (keep 14 (stay 14 (by rw [h14]) p14)).trans h14
      · exact (keep 11 (stay 11 (by rw [h11]) p11)).trans h11
      · exact (keep 18 fun _ => contract_blocked s.shape 18 (1, 0) a (by rw [h18])
          ⟨11, by rw [h11]⟩).trans h18

private lemma one_nbr_look (P : Program)
    (h1 : ∀ v : View, ∀ d : ZMod 6,
      v.near d ≠ .empty → (∀ e, e ≠ d → v.near e = .empty) → P v = .expand (d + 3))
    (i j : Fin 19) (d : ZMod 6) (w : Node) (hj : pos19 j = pos19 i + dirVec d)
    (he : ∀ e : ZMod 6, e ≠ d → ∀ k, pos19 k ≠ pos19 i + dirVec e)
    (hw : pos19 i + dirVec (d + 3) = w) :
    resolve (init19 i) ⟨0, false⟩ (P (look ⟨false, false⟩ init19 i ⟨0, false⟩)) = .toward w := by
  rw [h1 _ d (cell_ne_empty_of_head (i := j) (by rw [neighbour_id]; exact hj))
    (fun e hne => cell_empty_of_forall (fun k => by rw [neighbour_id]; exact he e hne k))]
  simp only [resolve, neighbour_id]
  exact congrArg _ hw

private lemma expand_free {c : Fin 19 → Shape} {i : Fin 19} {x w : Node} (hi : c i = ⟨x, none⟩)
    (ha : isAdj x w = true) (hf : ∀ j, (c j).tail ≠ some x ∧ (c j).tail ≠ some w) :
    moveShape c i (.toward w) = ⟨x, some w⟩ := by
  have hx : (c i).head = x := by rw [hi]
  rw [expand_on_free_edge c i w (by rw [hi]; rfl) (by rw [hx]; exact (adj_iff_isAdj _ _).2 ha), hx]
  rw [hx]
  rintro ⟨j, ⟨_, h⟩ | ⟨_, h⟩⟩
  · exact (hf j).2 h
  · exact (hf j).1 h

/-- The shapes after `14` has expanded toward `(0,0)`. -/
def shA : Fin 19 → Shape := Function.update init19 14 ⟨(0, 1), some (0, 0)⟩
/-- The shapes after `14` has reached `(0,0)`. -/
def shB : Fin 19 → Shape := Function.update shA 14 ⟨(0, 0), none⟩
/-- The shapes after `11` has expanded toward `(1,0)`. -/
def shC : Fin 19 → Shape := Function.update shB 11 ⟨(1, -1), some (1, 0)⟩
/-- The shapes after `11` has reached `(1,0)`. -/
def shD : Fin 19 → Shape := Function.update shC 11 ⟨(1, 0), none⟩
/-- The shapes after `0` has expanded toward the occupied node `(0,0)`. -/
def shE : Fin 19 → Shape := Function.update shD 0 ⟨(-1, 0), some (0, 0)⟩
/-- The shapes after `18` has expanded toward the occupied node `(1,0)`: the deadlock. -/
def shF : Fin 19 → Shape := Function.update shE 18 ⟨(2, 0), some (1, 0)⟩

/-- The prefix is guarded and ends in the core. -/
private lemma prefix19 (P : Program)
    (h1 : ∀ v : View, ∀ d : ZMod 6,
      v.near d ≠ .empty → (∀ e, e ≠ d → v.near e = .empty) → P v = .expand (d + 3))
    (s : ℕ → State (Fin 19)) (h0 : s 0 = ⟨init19, fun _ => none⟩)
    (hrec : ∀ t < 12, s (t + 1) = (s t).step P ⟨false, false⟩ (fun _ => ⟨0, false⟩) (pre19 t)) :
    (∀ t < 12, ∀ i,
      (pre19 t = .look i → (s t).pending i = none ∧
        (((s t).shape i).contracted → Triggered (s t).shape i)) ∧
      (pre19 t = .move i → (s t).pending i ≠ none)) ∧ Core (s 12) := by
  have good_look : ∀ (t : ℕ) (k : Fin 19), pre19 t = .look k → (s t).pending k = none →
      (((s t).shape k).contracted → Triggered (s t).shape k) → ∀ i,
      (pre19 t = .look i → (s t).pending i = none ∧
        (((s t).shape i).contracted → Triggered (s t).shape i)) ∧
      (pre19 t = .move i → (s t).pending i ≠ none) := by
    intro t k hk hp htr i
    rw [hk]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · cases h; exact ⟨hp, htr⟩
    · cases h
  have good_move : ∀ (t : ℕ) (k : Fin 19) (a : Decision), pre19 t = .move k →
      (s t).pending k = some a → ∀ i,
      (pre19 t = .look i → (s t).pending i = none ∧
        (((s t).shape i).contracted → Triggered (s t).shape i)) ∧
      (pre19 t = .move i → (s t).pending i ≠ none) := by
    intro t k a hk hp i
    rw [hk]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · cases h
    · cases h; rw [hp]; simp
  have trig : ∀ (k j : Fin 19), k ≠ j → isAdj (pos19 k) (pos19 j) = true →
      Triggered init19 k := fun k j hne ha => ⟨rfl, j, hne, (adj_iff_isAdj _ _).2 ha⟩
  have e1 : s 1 = ⟨init19, Function.update (fun _ => none) 0 (some (.toward (0, 0)))⟩ := by
    rw [hrec 0 (by decide), h0]
    refine (step_look rfl _ _ _).trans ?_
    rw [one_nbr_look P h1 0 1 3 (0, 0) (by decide) (by decide) (by decide)]
  have q1 : (s 1).pending 18 = none := by rw [e1]; simp
  have e2 : s 2 = ⟨init19, Function.update (s 1).pending 18 (some (.toward (1, 0)))⟩ := by
    rw [hrec 1 (by decide)]
    refine (step_look q1 _ _ _).trans ?_
    rw [show (s 1).shape = init19 by rw [e1],
      one_nbr_look P h1 18 17 0 (1, 0) (by decide) (by decide) (by decide)]
  have q2 : (s 2).pending 14 = none := by rw [e2, e1]; simp
  have e3 : s 3 = ⟨init19, Function.update (s 2).pending 14 (some (.toward (0, 0)))⟩ := by
    rw [hrec 2 (by decide)]
    refine (step_look q2 _ _ _).trans ?_
    rw [show (s 2).shape = init19 by rw [e2],
      one_nbr_look P h1 14 12 1 (0, 0) (by decide) (by decide) (by decide)]
  have q3 : (s 3).pending 11 = none := by rw [e3, e2, e1]; simp
  have e4 : s 4 = ⟨init19, Function.update (s 3).pending 11 (some (.toward (1, 0)))⟩ := by
    rw [hrec 3 (by decide)]
    refine (step_look q3 _ _ _).trans ?_
    rw [show (s 3).shape = init19 by rw [e3],
      one_nbr_look P h1 11 9 4 (1, 0) (by decide) (by decide) (by decide)]
  have q4 : (s 4).pending 14 = some (.toward (0, 0)) := by rw [e4, e3]; simp
  have e5 : s 5 = ⟨shA, Function.update (s 4).pending 14 none⟩ := by
    rw [hrec 4 (by decide)]
    refine (step_move q4 _ _ _).trans ?_
    rw [show (s 4).shape = init19 by rw [e4],
      expand_free (x := (0, 1)) (w := (0, 0)) rfl (by decide) (by decide)]
    rfl
  have q5 : (s 5).pending 14 = none := by rw [e5]; simp
  obtain ⟨a, e6⟩ : ∃ a, s 6 = ⟨shA, Function.update (s 5).pending 14 (some a)⟩ :=
    ⟨_, by rw [hrec 5 (by decide)]
           refine (step_look q5 _ _ _).trans ?_
           rw [show (s 5).shape = shA by rw [e5]]⟩
  have q6 : (s 6).pending 14 = some a := by rw [e6]; simp
  have e7 : s 7 = ⟨shB, Function.update (s 6).pending 14 none⟩ := by
    rw [hrec 6 (by decide)]
    refine (step_move q6 _ _ _).trans ?_
    rw [show (s 6).shape = shA by rw [e6], contract_forced shA 14 (0, 0) a rfl
      (fun ⟨j, hj⟩ => (by decide : ∀ j, (shA j).head ≠ (0, 0)) j hj)]
    rfl
  have q7 : (s 7).pending 11 = some (.toward (1, 0)) := by rw [e7, e6, e5, e4]; simp
  have e8 : s 8 = ⟨shC, Function.update (s 7).pending 11 none⟩ := by
    rw [hrec 7 (by decide)]
    refine (step_move q7 _ _ _).trans ?_
    rw [show (s 7).shape = shB by rw [e7],
      expand_free (x := (1, -1)) (w := (1, 0)) rfl (by decide) (by decide)]
    rfl
  have q8 : (s 8).pending 11 = none := by rw [e8]; simp
  obtain ⟨b, e9⟩ : ∃ b, s 9 = ⟨shC, Function.update (s 8).pending 11 (some b)⟩ :=
    ⟨_, by rw [hrec 8 (by decide)]
           refine (step_look q8 _ _ _).trans ?_
           rw [show (s 8).shape = shC by rw [e8]]⟩
  have q9 : (s 9).pending 11 = some b := by rw [e9]; simp
  have e10 : s 10 = ⟨shD, Function.update (s 9).pending 11 none⟩ := by
    rw [hrec 9 (by decide)]
    refine (step_move q9 _ _ _).trans ?_
    rw [show (s 9).shape = shC by rw [e9], contract_forced shC 11 (1, 0) b rfl
      (fun ⟨j, hj⟩ => (by decide : ∀ j, (shC j).head ≠ (1, 0)) j hj)]
    rfl
  have q10 : (s 10).pending 0 = some (.toward (0, 0)) := by
    rw [e10, e9, e8, e7, e6, e5, e4, e3, e2, e1]; simp
  have e11 : s 11 = ⟨shE, Function.update (s 10).pending 0 none⟩ := by
    rw [hrec 10 (by decide)]
    refine (step_move q10 _ _ _).trans ?_
    rw [show (s 10).shape = shD by rw [e10],
      expand_free (x := (-1, 0)) (w := (0, 0)) rfl (by decide) (by decide)]
    rfl
  have q11 : (s 11).pending 18 = some (.toward (1, 0)) := by
    rw [e11, e10, e9, e8, e7, e6, e5, e4, e3, e2]; simp
  have e12 : s 12 = ⟨shF, Function.update (s 11).pending 18 none⟩ := by
    rw [hrec 11 (by decide)]
    refine (step_move q11 _ _ _).trans ?_
    rw [show (s 11).shape = shE by rw [e11],
      expand_free (x := (2, 0)) (w := (1, 0)) rfl (by decide) (by decide)]
    rfl
  refine ⟨?_, ?_⟩
  · intro t ht
    interval_cases t
    · exact good_look 0 0 rfl (by rw [h0]) (fun _ => by rw [h0]; exact trig 0 1 (by decide) (by decide))
    · exact good_look 1 18 rfl q1 (fun _ => by rw [e1]; exact trig 18 17 (by decide) (by decide))
    · exact good_look 2 14 rfl q2 (fun _ => by rw [e2]; exact trig 14 12 (by decide) (by decide))
    · exact good_look 3 11 rfl q3 (fun _ => by rw [e3]; exact trig 11 9 (by decide) (by decide))
    · exact good_move 4 14 _ rfl q4
    · refine good_look 5 14 rfl q5 (fun h => ?_)
      rw [e5] at h; cases h
    · exact good_move 6 14 _ rfl q6
    · exact good_move 7 11 _ rfl q7
    · refine good_look 8 11 rfl q8 (fun h => ?_)
      rw [e8] at h; cases h
    · exact good_move 9 11 _ rfl q9
    · exact good_move 10 0 _ rfl q10
    · exact good_move 11 18 _ rfl q11
  · refine ⟨by rw [e12]; rfl, by rw [e12]; rfl, by rw [e12]; rfl, by rw [e12]; rfl, Or.inl ?_,
      Or.inl ?_⟩
    · rw [e12, e11, e10, e9, e8, e7]; simp
    · rw [e12, e11, e10]; simp

/-- **A connected start defeats Algorithm A.** Every program that expands to the opposite side when
it has exactly one neighbour (`|I| = 5`) and stays when it has two opposite neighbours (`|I| ≤ 2`)
fails on the connected contracted start `world19` under `laterModel`: some admissible
run under the "later" reading of ED-Async keeps two particles on the adjacent nodes `(0,0)` and
`(1,0)` forever. So under "later" the claim of [Navarra2025Scattering] Theorem 6 (PDF p. 7) fails for
Algorithm A also from the initial configurations of Definition 2 (PDF p. 2). The theorem says nothing
about the "as soon as" reading, under which the source proves Theorem 6 (`model_event_driven`). -/
theorem connected_start_fails (P : Program)
    (h1 : ∀ v : View, ∀ d : ZMod 6,
      v.near d ≠ .empty → (∀ e, e ≠ d → v.near e = .empty) → P v = .expand (d + 3))
    (h2 : ∀ v : View, v.near 0 ≠ .empty → v.near 3 ≠ .empty → P v = .stay) :
    laterModel.admits P world19 ∧ (∀ i, (world19.init i).contracted) ∧
      ConnectedShape world19.occupied ∧ ¬ laterModel.Solves P world19 := by
  refine ⟨world19_admits P, fun _ => rfl, world19_connected, ?_⟩
  rintro ⟨_, hruns⟩
  let r : Run (Fin 19) :=
    contRun (by decide) P ⟨false, false⟩ (fun _ => ⟨0, false⟩) init19 pre19 12
  have hrec : ∀ t, r.state P ⟨false, false⟩ init19 (t + 1) =
      (r.state P ⟨false, false⟩ init19 t).step P ⟨false, false⟩ (fun _ => ⟨0, false⟩) (r.ev t) :=
    fun _ => rfl
  obtain ⟨hgood, hcore⟩ := prefix19 P h1 (r.state P ⟨false, false⟩ init19) rfl (fun t ht => by
    rw [hrec, show r.ev t = pre19 t from ite_eq_left ht])
  have hinv : ∀ k, Core (r.state P ⟨false, false⟩ init19 (k + 12)) := by
    intro k
    induction k with
    | zero => rw [Nat.zero_add]; exact hcore
    | succ k ih =>
      rw [Nat.add_right_comm, hrec]
      exact core_step P h2 ih _
  have hadm : Admissible eventDrivenLaterReading P world19 r :=
    ⟨trivial, contRun_eventDriven _ P _ _ init19 pre19 12 hgood⟩
  obtain ⟨T, ⟨hscat, hstab⟩, _⟩ := hruns r hadm
  have hT : support (r.state P ⟨false, false⟩ init19 (T + 12)).shape =
      support (r.state P ⟨false, false⟩ init19 T).shape := hstab (T + 12) (by omega)
  obtain ⟨_, h14, h11, _⟩ := hinv T
  have h00 : (0, 0) ∈ support (r.state P ⟨false, false⟩ init19 T).shape := by
    rw [← hT]; exact Or.inl ⟨14, by rw [h14]⟩
  have h10 : (1, 0) ∈ support (r.state P ⟨false, false⟩ init19 T).shape := by
    rw [← hT]; exact Or.inl ⟨11, by rw [h11]⟩
  exact hscat (0, 0) h00 (1, 0) h10 ⟨0, by simp [dirVec]⟩

/-- **Algorithm A of [Navarra2025Scattering] fails on a connected start**, with the full rule of
§4.1 (centre of the longest free interval when `2 < |I| < 6`) and either tie-breaking: `world19` is
admitted, contracted and connected, and Algorithm A does not scatter it under ED-Async,
"later" reading (`laterModel`). -/
theorem algorithmA_fails_connected (right : Bool) :
    laterModel.admits (algorithmA right) world19 ∧
      (∀ i, (world19.init i).contracted) ∧ ConnectedShape world19.occupied ∧
      ¬ laterModel.Solves (algorithmA right) world19 :=
  connected_start_fails _ (algorithmA_one right) (algorithmA_opposite right)

end MobilityMatters.Survey.ScatteringAmoebots.AlgADeadlock
