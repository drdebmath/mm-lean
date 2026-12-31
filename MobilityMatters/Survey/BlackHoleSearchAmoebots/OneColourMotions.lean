module

public import MobilityMatters.Survey.BlackHoleSearchAmoebots.OneColourSide
public import MobilityMatters.Survey.BlackHoleSearchAmoebots.ProximityRepaired

@[expose] public section

/-!
# One colour and the proximity goal: how many motions one rule has, and lone particles that stay

Hub task #7389 (continues #7383). Model: `model_proximity` of `ParticleModel.lean`, unchanged, with its
declared restrictions (three particles, no Δ start), rotations fixed for the run. Source:
[DiLuna2026Proximity], arXiv 2611.12170v1; pages are PDF pages.

| Source | Lean name | Status |
|---|---|---|
| Corollary 2, second half (p. 6): 3 particles, 1 colour, proximity goal; row `obligation_lb_DiLuna2026Proximity_proximity_1` | `cor2_three_one` (`Lower.lean`) | STATED ONLY; neither proved nor refuted here |
| the same with rotations chosen anew at each look | `cor2_three_one_fresh` (`UniformLower.lean`) | STATED ONLY; neither proved nor refuted here |
| not in the source: one rule with one colour finds the black hole on rhombi of every size, if all three rotations are `0` | `oneColourMotions_common_compass` | PROVED for every admissible run (all fair schedules). Hypotheses: at least 4 nodes in a row and 3 rows; the straight start in the corner; the black hole at any other node; `r.orient = fun _ => ⟨0, false⟩` |
| not in the source: the same rule has two motions in the plane, with translations `(1, 0)` and `(-2, 0)` | `oneColourMotions_two_motions` | PROVED. Round robin; all rotations `0`; one start for each motion |
| not in the source: a solver whose lone particles stay does not separate at a straight side | `oneColourMotions_not_apart` | PROVED, for all rotations; round robin. Hypotheses: `Side a b`; `Start s` in the half-plane; the rule solves every admitted instance; `LoneStays rule` (a particle that sees no other particle stays, also when it sees the boundary) |
| not in the source: so three outcomes are left at a side | `oneColourMotions_side` | PROVED. Hypotheses as before |
| not in the source: a bound on the number of motions of one rule; a missed node for unequal rotations, other areas or starts | - | NOT FORMALISED |

**No survey row is proved here.** `oneColourMotions_common_compass` does **not** refute Corollary 2: a
solver must work for all rotations, all areas and all starts. If Corollary 2 holds, no rule satisfies the
hypotheses of `oneColourMotions_not_apart`, which is then only a necessary condition.

## What this says about the plan of the task

The plan was: (1) bound the number of periodic motions of one rule whose lone particle stays, for one
choice of rotations; (2) conclude that a group that stays together misses a node of a large area.
**Neither (1) nor (2) is proved or refuted here.** With all rotations `0`, on rhombi and from the corner
start, no missed node can be found: the group of `sweeper` finds the black hole wherever it is, on rhombi of
every size. For unequal rotations, other areas and other starts nothing is proved. In the proof a particle enters it (`Finds`), and
the three particles are within distance 2 of each other before each step (`Safe`). So no node other than
the start nodes is missed. The table has a periodic motion to the right, one to the left, and the turns at
the two sides. A proof of Corollary 2 must therefore use other rotations, areas or starts. What the particles gain from
equal rotations is a common compass; the source gives them only a common chirality (p. 3).

## The rule `sweeper`

A particle acts only if it sees both fellows contracted; then `table` gives a direction. In each
configuration of the walk exactly one particle acts. It goes to a free node next to one fellow and within
distance 2 of both. So a decision that is stale when it is executed is a decision to stay, the schedule
does not matter, and the survivors of a death see only each other and stay, near enough to the black
hole. (The same idea as in `ProximityRepaired.lean`, for two colours. `solved_of_finds` follows
`ProximityRepaired.solved_of_hits`, without colours and frames.) One sweep:
* right (`east_one`): `(x,y), (x,y+1), (x-1,y)` moves to `x + 1` in three steps;
* turn at the right side (`turn_right`), into a column;
* left (`west_one`): the column `(x,y), (x,y+1), (x,y+2)` moves to `x - 1` in four steps;
* turn at the left side (`turn_left`, `sweep_start`), one row higher.

## The proof for lone particles that stay

`side_together` of `OneColourSide.lean` needs a new node at depth 40, because a particle that sees nobody
might read the boundary and walk. With `LoneStays` it does not walk (`rdec_lone`). Then the two survivors
of a death at a new node, if far from each other, finish at most one expansion each (`held_step`). So the
group is within 11 at every new node (`together_new`), and there are new nodes for ever.

## What the search says about fresh rotations (a guide, not proved in Lean)

About 28 CPU-minutes, SAT solver plus failing runs, `ownscratch/lane7/t7389` (`g4.cpp`, `ceg4.py`). Only
the plane, without boundary; a rule is a table with one entry per view up to rotation, and at symmetric
views the adversary chooses. The hope was that no table survives there, which would give
`cor2_three_one_fresh`. This is not so for the adversary we tried: a table with 48 entries survived. In it
the group uses expansions toward occupied nodes. The adversary was restricted: a particle looks and
executes its decision at once, and the group is watched only in a bounded window. So the search shows
neither that such a table drifts for ever nor that `cor2_three_one_fresh` is false.

## What is missing for Corollary 2

* An argument that uses different rotations of the three particles.
* The outcome 4 (meetings deeper and deeper), and rules whose lone particle walks.
* Fresh rotations: an argument that uses the boundary, or a stronger adversary (stale decisions).
-/

namespace MobilityMatters.Survey.BlackHoleSearchAmoebots

open MobilityMatters MobilityMatters.Matter MobilityMatters.Formalization
open MobilityMatters.Assemble.Matter

namespace OneColourMotions

open Fresh OneColourFixedOpp OneColourProximity OneColourSide
open ProximityRepaired (N1 N2)

/-! ## The rule -/

/-- What a particle knows of the two sides: is the node at `(1, 0)`, `(-1, 0)`, `(2, 0)`, `(-2, 0)`
from it a boundary node? -/
abbrev Walls := Bool × Bool × Bool × Bool

/-- The displacement of a path of two steps. -/
def off (p : ZMod 6 × ZMod 6) : Node := dirVec p.1 + dirVec p.2

/-- An entry of the table: the displacements of the two fellows, as paths, the condition on the sides,
and the direction of the expansion. -/
structure Entry where
  p : ZMod 6 × ZMod 6
  q : ZMod 6 × ZMod 6
  c : Walls → Bool
  d : ZMod 6

/-- **The table of the rule**, 14 patterns for contracted fellows. -/
def table : List Entry :=
  [⟨(2, 0), (4, 2), fun w => !w.1, 0⟩,          -- fellows at (0,1), (-1,0)
   ⟨(0, 1), (0, 0), fun w => w.2.1, 1⟩,         -- (1,1), (2,0), at the left side
   ⟨(0, 1), (0, 0), fun w => !w.2.1, 0⟩,        -- (1,1), (2,0), else
   ⟨(5, 3), (0, 4), fun _ => true, 0⟩,          -- (0,-1), (1,-1)
   ⟨(4, 2), (0, 4), fun _ => true, 0⟩,          -- (-1,0), (1,-1)
   ⟨(2, 0), (3, 2), fun _ => true, 3⟩,          -- (0,1), (-2,1)
   ⟨(0, 0), (0, 4), fun _ => true, 0⟩,          -- (2,0), (1,-1)
   ⟨(4, 2), (3, 4), fun _ => true, 4⟩,          -- (-1,0), (-1,-1)
   ⟨(0, 1), (1, 5), fun w => w.2.2.1, 1⟩,       -- (1,1), (1,0), two steps from the right side
   ⟨(4, 2), (5, 3), fun _ => true, 2⟩,          -- (-1,0), (0,-1)
   ⟨(3, 1), (2, 1), fun _ => true, 3⟩,          -- (-1,1), (-1,2)
   ⟨(5, 3), (4, 4), fun w => !w.2.2.2, 3⟩,      -- (0,-1), (0,-2)
   ⟨(0, 4), (4, 5), fun _ => true, 4⟩,          -- (1,-1), (1,-2)
   ⟨(2, 0), (1, 1), fun w => w.2.2.2, 2⟩,       -- (0,1), (0,2), two steps from the left side
   ⟨(4, 2), (1, 5), fun _ => true, 1⟩]          -- (-1,0), (1,0): the start

/-- A contracted particle. -/
def isC : Cell 1 → Bool
  | .contracted _ => true
  | _ => false

/-- A boundary node. -/
def isB : Cell 1 → Bool
  | .boundary => true
  | _ => false

/-- The sides as the view shows them. -/
def sides (v : View 1) : Walls := (isB (v.near 0), isB (v.near 3), isB (v.far 0 0), isB (v.far 3 3))

/-- **The rule** (ours): one colour; a particle acts only if it sees both fellows contracted. -/
def rule (v : View 1) : Option (Fin 1) × Silbot.Action :=
  match table.find? fun e => isC (v.far e.p.1 e.p.2) && isC (v.far e.q.1 e.q.2) && e.c (sides v) with
  | none => (none, .stay)
  | some e => (none, .expand e.d)

/-- A cell without its colour, read as a cell of the model with two colours. -/
def upC : Cell 1 → Cell 2
  | .self => .self
  | .boundary => .boundary
  | .empty => .empty
  | .contracted _ => .contracted 0
  | .expanded _ t => .expanded 0 t

/-- The output: the nodes within two hops that are next to me or to a fellow I see. -/
def out (v : View 1) : Finset (List (ZMod 6)) :=
  ProximityRepaired.outRule ⟨fun d => upC (v.near d), fun d e => upC (v.far d e), v.own⟩

/-- **The one-colour algorithm of this file.** -/
abbrev sweeper : Algo := ⟨0, rule, out⟩

theorem sweeper_colours : sweeper.colours = 1 := rfl

/-- A lone particle stays, with or without a boundary in view, and so does a particle that sees only one
contracted fellow. -/
theorem rule_stay {v : View 1} (h : ∀ a b a' b', isC (v.far a b) = true → isC (v.far a' b') = true →
    off (a, b) = off (a', b')) : rule v = (none, .stay) := by
  have ht : ∀ e ∈ table.map fun e => (e.p, e.q), off e.1 ≠ off e.2 := by decide +kernel
  unfold rule
  rw [List.find?_eq_none.2]
  intro e he hc
  simp only [Bool.and_eq_true] at hc
  exact ht _ (List.mem_map_of_mem he) (h _ _ _ _ hc.1.1 hc.1.2)

/-- What the table says for fellows at the displacements `a` and `b`. -/
def pick (w : Walls) (a b : Node) : Option (ZMod 6) :=
  (table.find? fun e => (decide (off e.p = a) || decide (off e.p = b)) &&
    (decide (off e.q = a) || decide (off e.q = b)) && e.c w).map (·.d)

theorem pick_comm (w : Walls) (a b : Node) : pick w a b = pick w b a := by
  unfold pick
  congr 2
  funext e
  rw [Bool.or_comm (decide (off e.p = a)), Bool.or_comm (decide (off e.q = a))]

/-- The sides seen from `u`. -/
def walls (A : Area) (u : Node) : Walls :=
  (decide (¬ A.Has (u + (1, 0))), decide (¬ A.Has (u + (-1, 0))), decide (¬ A.Has (u + (2, 0))),
    decide (¬ A.Has (u + (-2, 0))))

/-- What a particle at `u` with fellows at `a` and `b` does. -/
def choice (A : Area) (u a b : Node) : Option (ZMod 6) := pick (walls A u) (a - u) (b - u)

theorem choice_comm (A : Area) (u a b : Node) : choice A u a b = choice A u b a := pick_comm _ _ _

/-! ## Views -/

theorem at_some {s : Config 1} {x : Node} {j : Fin 3} (h : s.at x = some j) :
    s.alive j = true ∧ (s.shape j).head = x := by
  have := List.find?_some h
  simpa using this

theorem at_eq {s : Config 1} {x : Node} {k : Fin 3} (ha : s.alive k = true)
    (hk : (s.shape k).head = x) (hu : ∀ l, s.alive l = true → (s.shape l).head = x → l = k) :
    s.at x = some k := by
  cases h : s.at x with
  | none =>
    have hm : ∀ j : Fin 3, j ∈ ([0, 1, 2] : List (Fin 3)) := by decide
    have := List.find?_eq_none.1 h k (hm k)
    simp [ha, hk] at this
  | some j => rw [hu j (at_some h).1 (at_some h).2]

theorem cell_isC {A : Area} {s : Config 1} {u x : Node} {o : LocalOrientation}
    (h : isC (cell A s u o x) = true) :
    x ≠ u ∧ ∃ l, s.alive l = true ∧ (s.shape l).tail = none ∧ (s.shape l).head = x := by
  unfold cell at h
  by_cases h1 : A.Has x
  · by_cases h2 : x = u
    · rw [ite_eq_right (not_not.2 h1), ite_eq_left h2] at h; simp [isC] at h
    · rw [ite_eq_right (not_not.2 h1), ite_eq_right h2] at h
      refine ⟨h2, ?_⟩
      cases h3 : s.at x with
      | none => simp [h3, isC] at h
      | some l =>
        refine ⟨l, (at_some h3).1, ?_, (at_some h3).2⟩
        cases h4 : (s.shape l).tail with
        | none => rfl
        | some y => simp [h3, h4, isC] at h
  · rw [ite_eq_left h1] at h; simp [isC] at h

theorem cell_contracted {A : Area} {s : Config 1} {u x : Node} {o : LocalOrientation} {k : Fin 3}
    (hx : A.Has x) (hu : x ≠ u) (hs : s.at x = some k) (ht : (s.shape k).tail = none) :
    isC (cell A s u o x) = true := by
  unfold cell
  rw [ite_eq_right (not_not.2 hx), ite_eq_right hu]
  simp [hs, ht, isC]

theorem isB_cell {A : Area} {s : Config 1} {u x : Node} {o : LocalOrientation} :
    isB (cell A s u o x) = decide (¬ A.Has x) := by
  unfold cell
  by_cases h1 : A.Has x
  · rw [ite_eq_right (not_not.2 h1)]
    split_ifs
    · simp [isB, h1]
    · cases s.at x with
      | none => simp [isB, h1]
      | some l => cases h4 : (s.shape l).tail <;> simp [isB, h1, h4]
  · simp [isB, h1]

/-- The common compass. -/
abbrev north : LocalOrientation := ⟨0, false⟩

theorem far_look (A : Area) (s : Config 1) (i : Fin 3) (a b : ZMod 6) :
    (look A s i north).far a b = cell A s (s.shape i).head north ((s.shape i).head + off (a, b)) := by
  show cell A s _ _ (_ + dirVec (0 + a) + dirVec (0 + b)) = _
  rw [zero_add, zero_add, add_assoc]; rfl

theorem sides_look (A : Area) (s : Config 1) (i : Fin 3) :
    sides (look A s i north) = walls A (s.shape i).head := by
  have h0 : dirVec (0 + 0) = (1, 0) := by decide
  have h3 : dirVec (0 + 3) = (-1, 0) := by decide
  have h00 : off (0, 0) = (2, 0) := by decide
  have h33 : off (3, 3) = (-2, 0) := by decide
  unfold sides walls
  rw [far_look, far_look, h00, h33]
  show (isB (cell A s _ _ (_ + dirVec (0 + 0))), isB (cell A s _ _ (_ + dirVec (0 + 3))), _, _) = _
  rw [h0, h3]
  simp only [isB_cell]

/-- A particle with at most one contracted fellow alive stays. -/
theorem decision_null {A : Area} {s : Config 1} {i k : Fin 3}
    (h : ∀ l, s.alive l = true → (s.shape l).tail = none → l = i ∨ l = k) :
    decision sweeper A s i north = (none, .stay) := by
  unfold decision
  split_ifs with ht
  · have : rule (look A s i north) = (none, .stay) := by
      refine rule_stay fun a b a' b' h1 h2 => ?_
      rw [far_look] at h1 h2
      obtain ⟨n1, l1, a1, t1, e1⟩ := cell_isC h1
      obtain ⟨n2, l2, a2, t2, e2⟩ := cell_isC h2
      have k1 : l1 = k := (h l1 a1 t1).resolve_left fun h => n1 (by rw [← e1, h])
      have k2 : l2 = k := (h l2 a2 t2).resolve_left fun h => n2 (by rw [← e2, h])
      rw [k1] at e1; rw [k2] at e2
      exact add_left_cancel (e1.symm.trans e2)
    show ((rule _).1, resolve A _ _ (rule _).2) = _
    rw [this]; rfl
  · rfl

/-- All alive and contracted, at the nodes `f`. -/
def cf (f : Fin 3 → Node) : Config 1 := ⟨fun i => ⟨f i, none⟩, fun _ => 0, fun _ => true⟩

theorem three : ∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k → ∀ l, l = i ∨ l = j ∨ l = k := by decide

/-- The decision for contracted particles, read from the table. -/
theorem decision_rest {A : Area} {f : Fin 3 → Node} {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k)
    (hjk : j ≠ k) (nij : f i ≠ f j) (nik : f i ≠ f k) (njk : f j ≠ f k) (hj : A.Has (f j))
    (hk : A.Has (f k)) : decision sweeper A (cf f) i north =
      match choice A (f i) (f j) (f k) with
      | none => (none, .stay)
      | some d => (none, if A.Has (f i + dirVec d) then .toward (f i + dirVec d) else .stay) := by
  have hl := three i j k hij hik hjk
  have key : ∀ a b, isC ((look A (cf f) i north).far a b) =
      (decide (off (a, b) = f j - f i) || decide (off (a, b) = f k - f i)) := by
    intro a b
    rw [far_look, Bool.eq_iff_iff, Bool.or_eq_true, decide_eq_true_iff, decide_eq_true_iff,
      eq_sub_iff_add_eq', eq_sub_iff_add_eq']
    change isC (cell A (cf f) (f i) north (f i + off (a, b))) = true ↔ _
    constructor
    · intro h
      obtain ⟨n, l, -, -, e⟩ := cell_isC h
      change f l = _ at e
      rcases hl l with rfl | rfl | rfl
      · exact absurd e.symm n
      · exact Or.inl e.symm
      · exact Or.inr e.symm
    · rintro (h | h) <;> rw [h]
      · refine cell_contracted (k := j) hj nij.symm (at_eq rfl rfl fun l _ e => ?_) rfl
        change f l = f j at e
        rcases hl l with rfl | rfl | rfl
        · exact absurd e nij
        · rfl
        · exact absurd e.symm njk
      · refine cell_contracted (k := k) hk nik.symm (at_eq rfl rfl fun l _ e => ?_) rfl
        change f l = f k at e
        rcases hl l with rfl | rfl | rfl
        · exact absurd e nik
        · exact absurd e njk
        · rfl
  have hr : rule (look A (cf f) i north) = match choice A (f i) (f j) (f k) with
      | none => (none, .stay)
      | some d => (none, .expand d) := by
    unfold rule choice pick
    simp only [key, sides_look]
    change (match List.find? (fun e => _ && _ && e.c (walls A (f i))) table with
      | none => _ | some e => _) = _
    cases List.find? _ table <;> rfl
  show ((rule _).1, resolve A _ _ (rule _).2) = _
  rw [hr]
  cases choice A (f i) (f j) (f k) with
  | none => rfl
  | some d =>
    have z : north.toGlobal d = d := zero_add d
    show (none, if A.Has (f i + dirVec (north.toGlobal d)) then
      Silbot.Decision.toward (f i + dirVec (north.toGlobal d)) else .stay) = _
    rw [z]

/-! ## The walk without a schedule -/

/-- **One safe step**: only the particle at `p` acts. It goes in direction `d` to a free node of the area
that is next to one fellow and within distance 2 of both. -/
def Safe (A : Area) (p q r : Node) (d : ZMod 6) : Prop :=
  (N2 p q ∧ N2 p r ∧ N2 q r) ∧ (choice A q p r = none ∧ choice A r p q = none ∧
    choice A p q r = some d) ∧ A.Has (p + dirVec d) ∧
    N2 (p + dirVec d) q ∧ N2 (p + dirVec d) r ∧ (N1 q (p + dirVec d) ∨ N1 r (p + dirVec d))

/-- **The walk from `f` enters `h`** after finitely many safe steps. -/
inductive Finds (A : Area) (h : Node) : (Fin 3 → Node) → Prop
  | step (f : Fin 3 → Node) (m i j : Fin 3) (d : ZMod 6) (hmi : m ≠ i) (hmj : m ≠ j) (hij : i ≠ j)
      (good : Safe A (f m) (f i) (f j) d)
      (next : f m + dirVec d ≠ h → Finds A h (Function.update f m (f m + dirVec d))) : Finds A h f

/-! ## From the walk to every run with a common compass -/

/-- The decision that changes nothing. -/
abbrev idle : Decided 1 := (none, .stay)

/-- The configuration is `C`, the pending decision of `m` satisfies `Q`, and the others have nothing
pending but `idle`. -/
structure Phase (C : Config 1) (m : Fin 3) (Q : Option (Decided 1) → Prop) (s : State 1) : Prop where
  cfg : s.cfg = C
  mover : Q (s.pending m)
  rest : ∀ i ≠ m, ∀ d, s.pending i = some d → d = idle

/-- Every particle but `m` stays as it is in `C`. -/
def Bystand (A : Area) (h : Node) (C : Config 1) (m : Fin 3) : Prop :=
  ∀ i ≠ m, C.alive i = true ∧ (C.shape i).tail = none ∧ (C.shape i).head ≠ h ∧
    decision sweeper A C i north = idle

theorem act_idle {s : Config 1} {h : Node} {i : Fin 3} (ha : s.alive i = true)
    (ht : (s.shape i).tail = none) (hh : (s.shape i).head ≠ h) : s.act h i ha idle = s := by
  have hm : Silbot.moveShape s.living ⟨i, ha⟩ .stay = s.shape i := by
    simp [Silbot.moveShape, Config.living, ht]
  have hl : decide ((s.shape i).head ≠ h) = s.alive i := by simp [ha, hh]
  simp only [Config.act, hm, hl, Option.getD_none, Function.update_eq_self]

/-- One event of a run. -/
theorem states_succ {w : World} {r : Silbot.Run (Fin 3)} (hK : r.orient = fun _ => north) (t : ℕ) :
    states sweeper w r (t + 1) =
      State.step sweeper w (fun _ => north) (states sweeper w r t) (r.ev t) := by
  rw [← hK]; rfl

theorem Phase.keep {w : World} {C : Config 1}
    {m : Fin 3} {Q : Option (Decided 1) → Prop} (hb : Bystand w.area w.hole C m) {s : State 1}
    (hs : Phase C m Q s) (e : Silbot.Event (Fin 3)) (h1 : e ≠ .look m) (h2 : e ≠ .move m) :
    Phase C m Q (State.step sweeper w (fun _ => north) s e) := by
  obtain ⟨cfg, pend⟩ := s
  obtain ⟨hc, hQ, hr⟩ := hs
  change cfg = C at hc
  subst hc
  change Q (pend m) at hQ
  change ∀ i ≠ m, ∀ d, pend i = some d → d = idle at hr
  have upd : ∀ i ≠ m, ∀ a : Option (Decided 1), (∀ d, a = some d → d = idle) →
      Phase cfg m Q ⟨cfg, Function.update pend i a⟩ := by
    intro i hi a ha
    refine ⟨rfl, ?_, ?_⟩
    · show Q (Function.update pend i a m)
      rw [Function.update_of_ne hi.symm]; exact hQ
    · intro l hl d hd
      change Function.update pend i a l = some d at hd
      by_cases hli : l = i
      · subst hli; rw [Function.update_self] at hd; exact ha d hd
      · rw [Function.update_of_ne hli] at hd; exact hr l hl d hd
  cases e with
  | idle => exact ⟨rfl, hQ, hr⟩
  | look i =>
    have hi : i ≠ m := fun h => h1 (by rw [h])
    by_cases h : cfg.alive i = true ∧ pend i = none
    · rw [step_look (s := ⟨cfg, pend⟩) sweeper w _ h.1 h.2]
      refine upd i hi _ fun d hd => ?_
      rw [← Option.some.inj hd]
      exact (hb i hi).2.2.2
    · rw [step_look_idle (s := ⟨cfg, pend⟩) sweeper w _ h]; exact ⟨rfl, hQ, hr⟩
  | move i =>
    have hi : i ≠ m := fun h => h2 (by rw [h])
    cases hp : pend i with
    | none =>
      rw [step_move_idle (s := ⟨cfg, pend⟩) sweeper w _ (Or.inr hp)]; exact ⟨rfl, hQ, hr⟩
    | some d =>
      obtain ⟨ha, ht, hh, -⟩ := hb i hi
      obtain rfl := hr i hi d hp
      rw [step_move (s := ⟨cfg, pend⟩) sweeper w _ ha hp, act_idle ha ht hh]
      exact upd i hi none fun d hd => nomatch hd

/-- Fairness brings the awaited event, and what every other event keeps still holds then. -/
theorem await {w : World} {r : Silbot.Run (Fin 3)} {e : Silbot.Event (Fin 3)} {I : State 1 → Prop}
    (hI : ∀ t, I (states sweeper w r t) → r.ev t ≠ e → I (states sweeper w r (t + 1)))
    (he : ∀ t, ∃ u ≥ t, r.ev u = e)
    {t : ℕ} (h : I (states sweeper w r t)) : ∃ v ≥ t, r.ev v = e ∧ I (states sweeper w r v) := by
  obtain ⟨u, hu, hue⟩ := he t
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hu
  clear hu
  induction n generalizing t with
  | zero => exact ⟨t, le_rfl, hue, h⟩
  | succ n ih =>
    by_cases h' : r.ev t = e
    · exact ⟨t, le_rfl, h', h⟩
    · obtain ⟨v, hv, h2⟩ := ih (hI t h h') (by rw [← hue]; congr 1; omega)
      exact ⟨v, by omega, h2⟩

/-- The mover `m` is expanded toward `x`. -/
def expd (f : Fin 3 → Node) (m : Fin 3) (x : Node) : Config 1 :=
  ⟨Function.update (fun i => ⟨f i, none⟩) m ⟨f m, some x⟩, fun _ => 0, fun _ => true⟩

/-- The mover `m` has been destroyed at `x`. -/
def dead (f : Fin 3 → Node) (m : Fin 3) (x : Node) : Config 1 :=
  ⟨Function.update (fun i => ⟨f i, none⟩) m ⟨x, none⟩, fun _ => 0, Function.update (fun _ => true) m false⟩

theorem act_expand {f : Fin 3 → Node} {m : Fin 3} {x h : Node}
    (ha : (cf f).alive m = true) (h1 : lattice.Adj (f m) x) (hh : f m ≠ h) :
    (cf f).act h m ha (none, .toward x) = expd f m x := by
  have hm : Silbot.moveShape (cf f).living ⟨m, ha⟩ (.toward x) = ⟨f m, some x⟩ := by
    refine Silbot.expand_on_free_edge _ _ _ rfl h1 ?_
    rintro ⟨⟨j, hj⟩, hu⟩
    simp [Silbot.Uses, Config.living, cf] at hu
  unfold Config.act
  simp only [hm]
  unfold cf expd
  simp only [Config.mk.injEq]
  refine ⟨trivial, by simp, ?_⟩
  funext l
  by_cases hl : l = m
  · subst hl; simpa using hh
  · simp [Function.update_of_ne hl]

theorem act_contract {f : Fin 3 → Node} {m : Fin 3} {x h : Node}
    (ha : (expd f m x).alive m = true) (hfree : ∀ j ≠ m, f j ≠ x) (hne : f m ≠ x) :
    (expd f m x).act h m ha idle = if x = h then dead f m x else cf (Function.update f m x) := by
  have hm : Silbot.moveShape (expd f m x).living ⟨m, ha⟩ .stay = ⟨x, none⟩ := by
    refine Silbot.contract_forced _ _ _ _ (by simp [Config.living, expd]) ?_
    rintro ⟨⟨j, hj⟩, hu⟩
    by_cases hjm : j = m
    · subst hjm; exact hne (by simpa [Config.living, expd] using hu)
    · exact hfree j hjm (by simpa [Config.living, expd, Function.update_of_ne hjm] using hu)
  unfold Config.act
  simp only [hm]
  split_ifs with hp
  · unfold expd dead
    simp [hp]
  · unfold expd cf
    simp only [Config.mk.injEq]
    refine ⟨?_, by simp, ?_⟩ <;> funext l <;> by_cases hl : l = m
    · subst hl; simp
    · simp [Function.update_of_ne hl]
    · subst hl; simpa using hp
    · simp [Function.update_of_ne hl]

/-- The same configuration in the model with two colours, everything of colour `0`. -/
def upK (s : Config 1) : Config 2 := ⟨s.shape, fun _ => 0, s.alive⟩

theorem cell_up (A : Area) (s : Config 1) (u : Node) (o : LocalOrientation) (x : Node) :
    cell A (upK s) u o x = upC (cell A s u o x) := by
  have ha : (upK s).at x = s.at x := rfl
  unfold cell
  rw [ha]
  by_cases h1 : A.Has x
  · rw [ite_eq_right (not_not.2 h1), ite_eq_right (not_not.2 h1)]
    by_cases h2 : x = u
    · rw [ite_eq_left h2, ite_eq_left h2]; rfl
    · rw [ite_eq_right h2, ite_eq_right h2]
      cases s.at x with
      | none => rfl
      | some l =>
        show (match (s.shape l).tail with | none => _ | some y => _) =
          upC (match (s.shape l).tail with | none => _ | some y => _)
        cases (s.shape l).tail <;> rfl
  · rw [ite_eq_left h1, ite_eq_left h1]; rfl

/-- The output of a survivor that sees the other survivor. -/
theorem goal_met {w : World} {s : Config 1} {i k : Fin 3} (hi : s.alive i = true)
    (hk : s.alive k = true) (hkt : (s.shape k).tail = none)
    (only : ∀ l, s.alive l = true → l = i ∨ l = k) (hn : N2 (s.shape i).head (s.shape k).head)
    (hA : w.area.Has (s.shape k).head) (hh : N2 (s.shape i).head w.hole)
    (adj : lattice.Adj (s.shape i).head w.hole ∨ lattice.Adj (s.shape k).head w.hole) :
    GoalAt sweeper w s i north .proximity := by
  have h := ProximityRepaired.goal_met (w := w) (s := upK s) hi hk hkt only hn hA hh adj 0
  have hl : look w.area (upK s) i north = ⟨fun d => upC ((look w.area s i north).near d),
      fun d e => upC ((look w.area s i north).far d e), (look w.area s i north).own⟩ := by
    unfold look
    simp only [cell_up]
    rfl
  have hc : candidates ProximityRepaired.repaired w.area (upK s) i north =
      candidates sweeper w.area s i north := by
    show Finset.image _ (ProximityRepaired.outRule _) = Finset.image _ (ProximityRepaired.outRule _)
    rw [hl]; rfl
  unfold GoalAt at h ⊢
  simp only [hc] at h
  exact h

/-- **The main lemma**: if the walk enters the black hole, every admissible run with a common compass is
solved. -/
theorem solved_of_finds {w : World} {r : Silbot.Run (Fin 3)} (hr : Admissible sweeper w r)
    (hK : r.orient = fun _ => north) {f : Fin 3 → Node} (H : Finds w.area w.hole f) :
    (∀ i, w.area.Has (f i) ∧ f i ≠ w.hole) →
    ∀ t, (states sweeper w r t).cfg = cf f →
      (∀ i d, (states sweeper w r t).pending i = some d → d = idle) →
      ∃ t', SolvedFrom .proximity sweeper w r t' := by
  obtain ⟨-, hph, hf⟩ := hr
  have hf1 : ∀ i t, ∃ u ≥ t, r.ev u = .look i := fun i t => (hf i t).1
  have hf2 : ∀ i t, ∃ u ≥ t, r.ev u = .move i := fun i t => (hf i t).2
  induction H with
  | step f m i j d hmi hmj hij hG _ ih =>
  intro safe t ht hpt
  obtain ⟨⟨nmi, nmj, nij⟩, ⟨idi, idj, hch⟩, hpA, npi, npj, hnext⟩ := hG
  generalize hx : f m + dirVec d = x at *
  have hcases := three m i j hmi hmj hij
  have only : ∀ l, l ≠ m → l = i ∨ l = j := fun l hl => (hcases l).resolve_left hl
  have hadj : lattice.Adj (f m) x := ⟨d, hx.symm⟩
  have hne : f m ≠ x := hadj.ne
  -- the two others stay while nobody is expanded
  have by1 : Bystand w.area w.hole (cf f) m := by
    intro l hl
    refine ⟨rfl, rfl, (safe l).2, ?_⟩
    rcases only l hl with rfl | rfl
    · rw [decision_rest hmi.symm hij hmj nmi.1 nij.1.symm nmj.1.symm (safe m).1 (safe j).1, idi]
    · rw [decision_rest hmj.symm hij.symm hmi nmj.1 nij.1 nmi.1.symm (safe m).1 (safe i).1, idj]
  have hdec : decision sweeper w.area (cf f) m north = (none, .toward x) := by
    rw [decision_rest hmi hmj hij nmi.1.symm nmj.1.symm nij.1.symm (safe i).1 (safe j).1, hch]
    simp only [hx, hpA, ite_true]
  -- 1. wait until the mover looks
  obtain ⟨t1, -, hl1, P1⟩ := await (w := w) (r := r) (e := .look m)
    (I := Phase (cf f) m fun o => ∀ d, o = some d → d = idle)
    (fun t P he => by
      rw [states_succ hK]
      by_cases he' : r.ev t = .move m
      · rw [he']
        generalize states sweeper w r t = s at P
        obtain ⟨cfg, pend⟩ := s
        obtain ⟨hc, hQ, hrr⟩ := P
        change cfg = cf f at hc
        subst hc
        cases hp : pend m with
        | none =>
          rw [step_move_idle (s := ⟨cf f, pend⟩) sweeper w _ (Or.inr hp)]
          exact ⟨rfl, hQ, hrr⟩
        | some d =>
          obtain rfl := hQ d hp
          rw [step_move (s := ⟨cf f, pend⟩) sweeper w _ rfl hp,
            act_idle (s := cf f) rfl rfl (safe m).2]
          refine ⟨rfl, ?_, fun l hl d hd => hrr l hl d ?_⟩
          · intro d hd
            change Function.update pend m none m = some d at hd
            rw [Function.update_self] at hd; exact nomatch hd
          · change Function.update pend m none l = some d at hd
            rwa [Function.update_of_ne hl] at hd
      · exact P.keep by1 _ he he')
    (hf1 m) (t := t) ⟨ht, hpt m, fun l _ => hpt l⟩
  have P2 : Phase (cf f) m (fun o => o = some (none, .toward x)) (states sweeper w r (t1 + 1)) := by
    have hnone : (states sweeper w r t1).pending m = none :=
      (hph t1 m (by rw [P1.cfg]; rfl)).1 hl1
    rw [states_succ hK, hl1, step_look sweeper w _ (by rw [P1.cfg]; rfl) hnone]
    refine ⟨P1.cfg, ?_, fun l hl d hd => P1.rest l hl d ?_⟩
    · show Function.update _ m _ m = _
      rw [Function.update_self, P1.cfg, hdec]
    · change Function.update (states sweeper w r t1).pending m _ l = some d at hd
      rwa [Function.update_of_ne hl] at hd
  -- 2. wait until it expands
  obtain ⟨t2, -, hl2, P3⟩ := await (w := w) (r := r) (e := .move m)
    (I := Phase (cf f) m fun o => o = some (none, .toward x))
    (fun t P he => by
      rw [states_succ hK]
      by_cases he' : r.ev t = .look m
      · rw [he', step_look_idle sweeper w _ fun h => nomatch P.mover.symm.trans h.2]
        exact P
      · exact P.keep by1 _ he' he)
    (hf2 m) P2
  have hfree : ∀ l ≠ m, f l ≠ x := by
    intro l hl
    rcases only l hl with rfl | rfl
    · exact npi.1
    · exact npj.1
  have exp_tail : ((expd f m x).shape m).tail = some x := by simp [expd]
  have exp_other : ∀ l ≠ m, (expd f m x).shape l = ⟨f l, none⟩ := by
    intro l hl; simp [expd, Function.update_of_ne hl]
  -- the fellow of a bystander
  have fellow : ∀ l ≠ m, ∃ k, ∀ a, a ≠ m → a = l ∨ a = k := by
    intro l hl
    rcases only l hl with rfl | rfl
    · exact ⟨j, only⟩
    · exact ⟨i, fun a ha => (only a ha).symm⟩
  have by2 : Bystand w.area w.hole (expd f m x) m := by
    intro l hl
    obtain ⟨k, hk⟩ := fellow l hl
    exact ⟨rfl, by rw [exp_other l hl], by rw [exp_other l hl]; exact (safe l).2,
      decision_null (k := k) fun a _ hat => hk a fun h => by
        rw [h, exp_tail] at hat; exact nomatch hat⟩
  have P4 : Phase (expd f m x) m (fun o => o = none) (states sweeper w r (t2 + 1)) := by
    rw [states_succ hK, hl2]
    generalize states sweeper w r t2 = s at P3
    obtain ⟨cfg, pend⟩ := s
    obtain ⟨hc, hQ, hrr⟩ := P3
    change cfg = cf f at hc
    subst hc
    rw [step_move (s := ⟨cf f, pend⟩) sweeper w _ rfl hQ, act_expand rfl hadj (safe m).2]
    refine ⟨rfl, Function.update_self .., fun l hl d hd => hrr l hl d ?_⟩
    change Function.update pend m none l = some d at hd
    rwa [Function.update_of_ne hl] at hd
  -- 3. wait until it looks again
  obtain ⟨t3, -, hl3, P5⟩ := await (w := w) (r := r) (e := .look m)
    (I := Phase (expd f m x) m fun o => o = none)
    (fun t P he => by
      rw [states_succ hK]
      by_cases he' : r.ev t = .move m
      · rw [he', step_move_idle sweeper w _ (Or.inr P.mover)]
        exact P
      · exact P.keep by2 _ he he')
    (hf1 m) P4
  have P6 : Phase (expd f m x) m (fun o => o = some idle) (states sweeper w r (t3 + 1)) := by
    rw [states_succ hK, hl3, step_look sweeper w _ (by rw [P5.cfg]; rfl) P5.mover]
    refine ⟨P5.cfg, ?_, fun l hl d hd => P5.rest l hl d ?_⟩
    · show Function.update _ m _ m = _
      rw [Function.update_self, P5.cfg]
      unfold decision
      rw [ite_eq_right (by rw [exp_tail]; exact fun h => nomatch h)]
    · change Function.update (states sweeper w r t3).pending m _ l = some d at hd
      rwa [Function.update_of_ne hl] at hd
  -- 4. wait until it contracts
  obtain ⟨t4, -, hl4, P7⟩ := await (w := w) (r := r) (e := .move m)
    (I := Phase (expd f m x) m fun o => o = some idle)
    (fun t P he => by
      rw [states_succ hK]
      by_cases he' : r.ev t = .look m
      · rw [he', step_look_idle sweeper w _ fun h => nomatch P.mover.symm.trans h.2]
        exact P
      · exact P.keep by2 _ he' he)
    (hf2 m) P6
  have P8 : Phase (if x = w.hole then dead f m x else cf (Function.update f m x)) m
      (fun o => o = none) (states sweeper w r (t4 + 1)) := by
    rw [states_succ hK, hl4]
    generalize states sweeper w r t4 = s at P7
    obtain ⟨cfg, pend⟩ := s
    obtain ⟨hc, hQ, hrr⟩ := P7
    change cfg = expd f m x at hc
    subst hc
    rw [step_move (s := ⟨expd f m x, pend⟩) sweeper w _ rfl hQ, act_contract rfl hfree hne]
    refine ⟨rfl, Function.update_self .., fun l hl d hd => hrr l hl d ?_⟩
    change Function.update pend m none l = some d at hd
    rwa [Function.update_of_ne hl] at hd
  by_cases hh : x = w.hole
  · -- the mover is destroyed
    rw [ite_eq_left hh] at P8
    have dead_m : (dead f m x).alive m = false := by simp [dead]
    have dead_alive : ∀ l ≠ m, (dead f m x).alive l = true := by
      intro l hl; simp [dead, Function.update_of_ne hl]
    have dead_shape : ∀ l ≠ m, (dead f m x).shape l = ⟨f l, none⟩ := by
      intro l hl; simp [dead, Function.update_of_ne hl]
    have dead_ne : ∀ l, (dead f m x).alive l = true → l ≠ m := by
      intro l h h'; rw [h', dead_m] at h; exact nomatch h
    have by3 : Bystand w.area w.hole (dead f m x) m := by
      intro l hl
      obtain ⟨k, hk⟩ := fellow l hl
      exact ⟨dead_alive l hl, by rw [dead_shape l hl], by rw [dead_shape l hl]; exact (safe l).2,
        decision_null (k := k) fun a haa _ => hk a (dead_ne a haa)⟩
    have P9 : ∀ n, Phase (dead f m x) m (fun o => o = none) (states sweeper w r (t4 + 1 + n)) := by
      intro n
      induction n with
      | zero => exact P8
      | succ n ihn =>
        rw [← Nat.add_assoc, states_succ hK]
        have hd : (states sweeper w r (t4 + 1 + n)).cfg.alive m = false := by
          rw [ihn.cfg]; exact dead_m
        by_cases h1 : r.ev (t4 + 1 + n) = .look m
        · rw [h1, step_look_idle sweeper w _ fun h => by rw [hd] at h; exact nomatch h.1]
          exact ihn
        · by_cases h2 : r.ev (t4 + 1 + n) = .move m
          · rw [h2, step_move_idle sweeper w _ (Or.inl hd)]; exact ihn
          · exact ihn.keep by3 _ h1 h2
    have ai := dead_alive i hmi.symm
    have aj := dead_alive j hmj.symm
    have si := dead_shape i hmi.symm
    have sj := dead_shape j hmj.symm
    have gi : GoalAt sweeper w (dead f m x) i north .proximity := by
      refine goal_met (k := j) ai aj (by rw [sj]) (fun a ha => only a (dead_ne a ha)) ?_ ?_ ?_ ?_
      · rw [si, sj]; exact nij
      · rw [sj]; exact (safe j).1
      · rw [si, ← hh]; exact npi.symm
      · rw [si, sj, ← hh]; exact hnext.imp N1.adj N1.adj
    have gj : GoalAt sweeper w (dead f m x) j north .proximity := by
      refine goal_met (k := i) aj ai (by rw [si]) (fun a ha => (only a (dead_ne a ha)).symm) ?_ ?_ ?_ ?_
      · rw [si, sj]; exact nij.symm
      · rw [si]; exact (safe i).1
      · rw [sj, ← hh]; exact npj.symm
      · rw [si, sj, ← hh]; exact hnext.symm.imp N1.adj N1.adj
    refine ⟨t4 + 1, ⟨i, by rw [P8.cfg]; exact ai⟩, fun u hu => ?_, fun l hl => ?_⟩
    · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hu
      rw [(P9 n).cfg, P8.cfg]
    · rw [P8.cfg] at hl ⊢
      rw [hK]
      rcases only l (dead_ne l hl) with rfl | rfl
      · exact gi
      · exact gj
  · rw [ite_eq_right hh] at P8
    refine ih hh ?_ (t4 + 1) P8.cfg ?_
    · intro l
      by_cases hl : l = m
      · rw [hl, Function.update_self]; exact ⟨hpA, hh⟩
      · rw [Function.update_of_ne hl]; exact safe l
    · intro l d hd
      by_cases hl : l = m
      · subst hl; exact nomatch P8.mover.symm.trans hd
      · exact P8.rest l hl d hd

/-! ## Steps in local coordinates -/

/-- The three particles of `f` are at `p`, `q`, `r`, in some order. -/
def Real (f : Fin 3 → Node) (p q r : Node) : Prop :=
  ∃ m i j : Fin 3, m ≠ i ∧ m ≠ j ∧ i ≠ j ∧ f m = p ∧ f i = q ∧ f j = r

/-- From particles at `(x, y) + p`, `(x, y) + q`, `(x, y) + r` the walk enters `h`. -/
def Walk (A : Area) (h : Node) (x y : ℤ) (p q r : Node) : Prop :=
  ∀ f, Real f (x + p.1, y + p.2) (x + q.1, y + q.2) (x + r.1, y + r.2) → Finds A h f

section Steps
variable {A : Area} {h : Node} {x y : ℤ} {p q r : Node}

theorem Walk.rot (hW : Walk A h x y q r p) : Walk A h x y p q r := fun _ ⟨m, i, j, a, b, c, d, e, g⟩ =>
  hW _ ⟨i, j, m, c, a.symm, b.symm, e, g, d⟩

theorem Walk.swap (hW : Walk A h x y p r q) : Walk A h x y p q r := fun _ ⟨m, i, j, a, b, c, d, e, g⟩ =>
  hW _ ⟨m, j, i, b, a, c.symm, d, g, e⟩

/-- Another origin. -/
theorem Walk.base (u v : ℤ) (hW : Walk A h (x + u) (y + v) p q r) :
    Walk A h x y (u + p.1, v + p.2) (u + q.1, v + q.2) (u + r.1, v + r.2) := by
  intro f hf
  refine hW f ?_
  simpa only [add_assoc] using hf

/-- The closed part of a safe step: `P`, `Q`, `R` are what is known of the sides at `p`, `q`, `r`. -/
def Fits (p q r : Node) (d : ZMod 6) (P Q R : Walls → Bool) : Prop :=
  (N2 p q ∧ N2 p r ∧ N2 q r) ∧ ((∀ w, Q w = true → pick w (p - q) (r - q) = none) ∧
    (∀ w, R w = true → pick w (p - r) (q - r) = none) ∧
    ∀ w, P w = true → pick w (q - p) (r - p) = some d) ∧
    N2 (p + dirVec d) q ∧ N2 (p + dirVec d) r ∧ (N1 q (p + dirVec d) ∨ N1 r (p + dirVec d))

instance (p q r : Node) (d : ZMod 6) (P Q R : Walls → Bool) : Decidable (Fits p q r d P Q R) := by
  unfold Fits; infer_instance

theorem sub_at (p q : Node) : ((x + p.1, y + p.2) : Node) - (x + q.1, y + q.2) = p - q := by
  ext <;> simp

theorem at_add (p v : Node) : ((x + p.1, y + p.2) : Node) + v = (x + (p + v).1, y + (p + v).2) := by
  ext <;> simp [add_assoc]

theorem n2_at (p q : Node) : N2 (x + p.1, y + p.2) (x + q.1, y + q.2) ↔ N2 p q := by
  unfold ProximityRepaired.N2
  simp only [ne_eq, Prod.ext_iff]
  omega

theorem n1_at (p q : Node) : N1 (x + p.1, y + p.2) (x + q.1, y + q.2) ↔ N1 p q := by
  unfold ProximityRepaired.N1
  simp only [ne_eq, Prod.ext_iff]
  omega

/-- **One step of the walk**: the particle at `p` goes to `t`. If `t` is the black hole we are done. -/
theorem Walk.hop {t : Node} (d : ZMod 6) (P Q R : Walls → Bool) (hF : Fits p q r d P Q R)
    (ht : p + dirVec d = t) (hP : P (walls A (x + p.1, y + p.2)) = true)
    (hQ : Q (walls A (x + q.1, y + q.2)) = true) (hR : R (walls A (x + r.1, y + r.2)) = true)
    (hA : A.Has (x + t.1, y + t.2))
    (next : ((x + t.1, y + t.2) : Node) ≠ h → Walk A h x y t q r) : Walk A h x y p q r := by
  subst ht
  rintro f ⟨m, i, j, h1, h2, h3, e1, e2, e3⟩
  obtain ⟨⟨a1, a2, a3⟩, ⟨b1, b2, b3⟩, c1, c2, c3⟩ := hF
  refine .step f m i j d h1 h2 h3 ?_ fun hh => ?_
  · rw [e1, e2, e3]
    refine ⟨⟨(n2_at _ _).2 a1, (n2_at _ _).2 a2, (n2_at _ _).2 a3⟩, ⟨?_, ?_, ?_⟩, ?_⟩
    · unfold choice; rw [sub_at, sub_at]; exact b1 _ hQ
    · unfold choice; rw [sub_at, sub_at]; exact b2 _ hR
    · unfold choice; rw [sub_at, sub_at]; exact b3 _ hP
    · rw [at_add]
      exact ⟨hA, (n2_at _ _).2 c1, (n2_at _ _).2 c2, c3.imp (n1_at _ _).2 (n1_at _ _).2⟩
  · rw [e1, at_add] at hh ⊢
    exact next hh _ ⟨m, i, j, h1, h2, h3, Function.update_self .., by
      rw [Function.update_of_ne h1.symm, e2], by rw [Function.update_of_ne h2.symm, e3]⟩

end Steps

/-! ## The rhombus -/

/-- The rhombus with `X + 1` nodes in each row and `Y + 1` rows. -/
def rhomb (X Y : ℤ) : Area := ⟨0, X, 0, Y, 0, X + Y⟩

theorem has_rhomb {X Y : ℤ} {u : Node} :
    (rhomb X Y).Has u ↔ (0 ≤ u.1 ∧ u.1 ≤ X) ∧ 0 ≤ u.2 ∧ u.2 ≤ Y := by
  simp only [Area.Has, rhomb]; omega

theorem walls_rhomb {X Y : ℤ} {u : Node} (hu : (rhomb X Y).Has u) : walls (rhomb X Y) u =
    (decide (u.1 = X), decide (u.1 = 0), decide (X < u.1 + 2), decide (u.1 < 2)) := by
  rw [has_rhomb] at hu
  unfold walls
  simp only [has_rhomb, Prod.fst_add, Prod.snd_add, Prod.mk.injEq, decide_eq_decide]
  omega

section Rhombus
variable {X Y : ℤ} {h : Node} {x y : ℤ}

/-- Nothing is known of the sides. -/
abbrev any : Walls → Bool := fun _ => true

/-- One column to the right: the particles are at `(x, y)`, `(x, y+1)`, `(x-1, y)`. -/
theorem east_one (h1 : 2 ≤ x) (h2 : x < X) (h3 : 0 ≤ y) (h4 : y + 1 ≤ Y)
    (next : ((x + 1, y) : Node) ≠ h → ((x + 1, y + 1) : Node) ≠ h →
      Walk (rhomb X Y) h (x + 1) y (0, 0) (0, 1) (-1, 0)) :
    Walk (rhomb X Y) h x y (0, 0) (0, 1) (-1, 0) := by
  refine Walk.hop (t := (1, 0)) 0 (fun w => !w.1) any (fun w => !w.2.2.1) (by decide +kernel) (by decide)
    ?_ rfl ?_ ?_ fun e1 => ?_
  · rw [walls_rhomb (by rw [has_rhomb]; dsimp only; omega)]; simp; omega
  · rw [walls_rhomb (by rw [has_rhomb]; dsimp only; omega)]; simp; omega
  · rw [has_rhomb]; dsimp only; omega
  refine Walk.rot (Walk.rot ?_)
  refine Walk.hop (t := (0, 0)) 0 (fun w => !w.2.1) any any (by decide +kernel) (by decide)
    ?_ rfl rfl ?_ fun _ => ?_
  · rw [walls_rhomb (by rw [has_rhomb]; dsimp only; omega)]; simp; omega
  · rw [has_rhomb]; dsimp only; omega
  refine Walk.rot (Walk.rot ?_)
  refine Walk.hop (t := (1, 1)) 0 any any any (by decide +kernel) (by decide)
    rfl rfl rfl ?_ fun e2 => ?_
  · rw [has_rhomb]; dsimp only; omega
  refine Walk.swap (Walk.rot (Walk.swap ?_))
  exact Walk.base (p := (0, 0)) (q := (0, 1)) (r := (-1, 0)) 1 0
    (by simpa using next (by simpa using e1) (by simpa using e2))

/-- The turn at the right side. -/
theorem turn_right (h1 : 3 ≤ X) (h3 : 0 ≤ y) (h4 : y + 2 ≤ Y)
    (next : Walk (rhomb X Y) h (X - 1) y (0, 2) (0, 1) (0, 0)) :
    Walk (rhomb X Y) h X y (0, 0) (0, 1) (-1, 0) := by
  refine Walk.rot (Walk.rot ?_)
  refine Walk.hop (t := (-1, 1)) 1 (fun w => w.2.2.1) (fun w => w.1) any (by decide +kernel) (by decide)
    ?_ ?_ rfl ?_ fun _ => ?_
  · rw [walls_rhomb (by rw [has_rhomb]; dsimp only; omega)]; simp; omega
  · rw [walls_rhomb (by rw [has_rhomb]; dsimp only; omega)]; simp
  · rw [has_rhomb]; dsimp only; omega
  refine Walk.rot (Walk.rot ?_)
  refine Walk.hop (t := (-1, 2)) 2 any any any (by decide +kernel) (by decide) rfl rfl rfl ?_ fun _ => ?_
  · rw [has_rhomb]; dsimp only; omega
  refine Walk.rot (Walk.rot ?_)
  refine Walk.hop (t := (-1, 0)) 3 any any any (by decide +kernel) (by decide) rfl rfl rfl ?_ fun _ => ?_
  · rw [has_rhomb]; dsimp only; omega
  exact Walk.base (p := (0, 0)) (q := (0, 2)) (r := (0, 1)) (-1) 0
    (Walk.rot (by simpa [sub_eq_add_neg] using next))

/-- One column to the left: the particles are at `(x, y)`, `(x, y+1)`, `(x, y+2)`. -/
theorem west_one (h1 : 2 ≤ x) (h2 : x ≤ X) (h3 : 0 ≤ y) (h4 : y + 2 ≤ Y)
    (next : ((x - 1, y + 2) : Node) ≠ h → Walk (rhomb X Y) h (x - 1) y (0, 2) (0, 1) (0, 0)) :
    Walk (rhomb X Y) h x y (0, 2) (0, 1) (0, 0) := by
  refine Walk.hop (t := (-1, 2)) 3 (fun w => !w.2.2.2) any (fun w => !w.2.2.2) (by decide +kernel)
    (by decide) ?_ rfl ?_ ?_ fun e => ?_
  · rw [walls_rhomb (by rw [has_rhomb]; dsimp only; omega)]; simp; omega
  · rw [walls_rhomb (by rw [has_rhomb]; dsimp only; omega)]; simp; omega
  · rw [has_rhomb]; dsimp only; omega
  refine Walk.hop (t := (-1, 1)) 4 any any any (by decide +kernel) (by decide) rfl rfl rfl ?_ fun _ => ?_
  · rw [has_rhomb]; dsimp only; omega
  refine Walk.rot ?_
  refine Walk.hop (t := (-1, 2)) 2 any any any (by decide +kernel) (by decide) rfl rfl rfl ?_ fun _ => ?_
  · rw [has_rhomb]; dsimp only; omega
  refine Walk.rot ?_
  refine Walk.hop (t := (-1, 0)) 3 any any any (by decide +kernel) (by decide) rfl rfl rfl ?_ fun _ => ?_
  · rw [has_rhomb]; dsimp only; omega
  exact Walk.base (p := (0, 0)) (q := (0, 1)) (r := (0, 2)) (-1) 0
    (Walk.swap (Walk.rot (by simpa [sub_eq_add_neg] using next (by simpa [sub_eq_add_neg] using e))))

/-- The turn at the left side: the next sweep starts one row higher. -/
theorem turn_left (h1 : 3 ≤ X) (h3 : 0 ≤ y) (h4 : y + 2 ≤ Y)
    (next : Walk (rhomb X Y) h 0 (y + 1) (0, 0) (1, 1) (2, 0)) :
    Walk (rhomb X Y) h 1 y (0, 2) (0, 1) (0, 0) := by
  refine Walk.rot (Walk.rot ?_)
  refine Walk.hop (t := (-1, 1)) 2 (fun w => w.2.2.2) (fun w => w.2.2.2) any (by decide +kernel)
    (by decide) ?_ ?_ rfl ?_ fun _ => ?_
  · rw [walls_rhomb (by rw [has_rhomb]; dsimp only; omega)]; simp
  · rw [walls_rhomb (by rw [has_rhomb]; dsimp only; omega)]; simp
  · rw [has_rhomb]; dsimp only; omega
  refine Walk.rot (Walk.rot ?_)
  refine Walk.hop (t := (1, 1)) 0 (fun w => !w.1) (fun w => !w.2.2.1) any (by decide +kernel)
    (by decide) ?_ ?_ rfl ?_ fun _ => ?_
  · rw [walls_rhomb (by rw [has_rhomb]; dsimp only; omega)]; simp; omega
  · rw [walls_rhomb (by rw [has_rhomb]; dsimp only; omega)]; simp; omega
  · rw [has_rhomb]; dsimp only; omega
  exact Walk.base (x := 1) (y := y) (p := (2, 0)) (q := (0, 0)) (r := (1, 1)) (-1) 1
    (Walk.rot (by simpa using next))

/-- The start of a sweep: the particles are at `(0, y)`, `(1, y+1)`, `(2, y)`. -/
theorem sweep_start (h1 : 3 ≤ X) (h3 : 0 ≤ y) (h4 : y + 1 ≤ Y)
    (next : ((0, y + 1) : Node) ≠ h → ((2, y + 1) : Node) ≠ h → ((1, y) : Node) ≠ h →
      Walk (rhomb X Y) h 2 y (0, 0) (0, 1) (-1, 0)) :
    Walk (rhomb X Y) h 0 y (0, 0) (1, 1) (2, 0) := by
  refine Walk.hop (t := (0, 1)) 1 (fun w => w.2.1) any any (by decide +kernel) (by decide)
    ?_ rfl rfl ?_ fun e1 => ?_
  · rw [walls_rhomb (by rw [has_rhomb]; dsimp only; omega)]; simp
  · rw [has_rhomb]; dsimp only; omega
  refine Walk.rot ?_
  refine Walk.hop (t := (2, 1)) 0 any any any (by decide +kernel) (by decide) rfl rfl rfl ?_ fun e2 => ?_
  · rw [has_rhomb]; dsimp only; omega
  refine Walk.rot ?_
  refine Walk.hop (t := (1, 0)) 3 any any any (by decide +kernel) (by decide) rfl rfl rfl ?_ fun e3 => ?_
  · rw [has_rhomb]; dsimp only; omega
  refine Walk.rot ?_
  refine Walk.hop (t := (1, 1)) 0 any any any (by decide +kernel) (by decide) rfl rfl rfl ?_ fun _ => ?_
  · rw [has_rhomb]; dsimp only; omega
  refine Walk.rot ?_
  refine Walk.hop (t := (2, 0)) 4 any any any (by decide +kernel) (by decide) rfl rfl rfl ?_ fun _ => ?_
  · rw [has_rhomb]; dsimp only; omega
  refine Walk.rot (Walk.rot ?_)
  refine Walk.hop (t := (2, 1)) 0 any any any (by decide +kernel) (by decide) rfl rfl rfl ?_ fun _ => ?_
  · rw [has_rhomb]; dsimp only; omega
  exact Walk.base (x := 0) (y := y) (p := (0, 1)) (q := (0, 0)) (r := (-1, 0)) 2 0
    (Walk.swap (Walk.rot (Walk.rot (by
      simpa using next (by simpa using e1) (by simpa using e2) (by simpa using e3)))))

/-- The first step from the straight start. -/
theorem first_step (h1 : 3 ≤ X) (h2 : 2 ≤ Y)
    (next : ((1, 1) : Node) ≠ h → Walk (rhomb X Y) h 0 0 (0, 0) (1, 1) (2, 0)) :
    Walk (rhomb X Y) h 0 0 (1, 0) (0, 0) (2, 0) := by
  refine Walk.hop (t := (1, 1)) 1 any any any (by decide +kernel) (by decide) rfl rfl rfl ?_ fun e => ?_
  · rw [has_rhomb]; dsimp only; omega
  exact Walk.rot (Walk.swap (next (by simpa using e)))

/-- To the right until the side, or until the black hole is found in one of the two rows. -/
theorem east (hh : (rhomb X Y).Has h) (h3 : 0 ≤ y) (h4 : y + 1 ≤ Y) (n : ℕ) : ∀ x : ℤ, x + n = X →
    2 ≤ x → ((x + 1 ≤ h.1 ∧ (h.2 = y ∨ h.2 = y + 1)) ∨
      Walk (rhomb X Y) h X y (0, 0) (0, 1) (-1, 0)) →
    Walk (rhomb X Y) h x y (0, 0) (0, 1) (-1, 0) := by
  rw [has_rhomb] at hh
  induction n with
  | zero =>
    intro x hx _ hd
    obtain rfl : x = X := by simpa using hx
    exact hd.resolve_left fun h' => by omega
  | succ n ih =>
    intro x hx h1 hd
    refine east_one h1 (by push_cast at hx; omega) h3 h4 fun e1 e2 => ih (x + 1) (by push_cast at hx; omega)
      (by omega) (hd.imp_left fun ⟨a, b⟩ => ⟨?_, b⟩)
    simp only [ne_eq, Prod.ext_iff] at e1 e2
    omega

/-- To the left until the column `1`. -/
theorem west (h3 : 0 ≤ y) (h4 : y + 2 ≤ Y)
    (hw : ((1, y + 2) : Node) ≠ h → Walk (rhomb X Y) h 1 y (0, 2) (0, 1) (0, 0)) (n : ℕ) :
    2 + (n : ℤ) ≤ X → Walk (rhomb X Y) h (2 + n) y (0, 2) (0, 1) (0, 0) := by
  induction n with
  | zero =>
    intro hx
    refine west_one (by simp) hx h3 h4 fun e => ?_
    have h1 : (2 : ℤ) + ((0 : ℕ) : ℤ) - 1 = 1 := by simp
    rw [h1] at e ⊢; exact hw e
  | succ n ih =>
    intro hx
    refine west_one (by omega) hx h3 h4 fun _ => ?_
    have h1 : (2 : ℤ) + ((n + 1 : ℕ) : ℤ) - 1 = 2 + n := by push_cast; ring
    rw [h1]; exact ih (by push_cast at hx; omega)

/-- **The sweeps find the black hole.** -/
theorem sweeps (h1 : 3 ≤ X) (hh : (rhomb X Y).Has h) (n : ℕ) : ∀ y : ℤ, 0 ≤ y → y + 1 ≤ Y →
    h.2 ≤ y + 1 + n → (y + 1 ≤ h.2 ∨ y = 0 ∧ h.2 = 0) → ((0, y) : Node) ≠ h → ((1, y + 1) : Node) ≠ h →
    ((2, y) : Node) ≠ h → Walk (rhomb X Y) h 0 y (0, 0) (1, 1) (2, 0) := by
  have hh' := has_rhomb.1 hh
  induction n with
  | zero =>
    intro y h3 h4 h5 h6 a1 a2 a3
    refine sweep_start h1 h3 h4 fun b1 b2 b3 => ?_
    refine east hh h3 h4 (X - 2).toNat 2 (by omega) le_rfl (Or.inl ⟨?_, by omega⟩)
    simp only [ne_eq, Prod.ext_iff] at a1 a2 a3 b1 b2 b3
    omega
  | succ n ih =>
    intro y h3 h4 h5 h6 a1 a2 a3
    refine sweep_start h1 h3 h4 fun b1 b2 b3 => ?_
    refine east hh h3 h4 (X - 2).toNat 2 (by omega) le_rfl ?_
    simp only [ne_eq, Prod.ext_iff] at a1 a2 a3 b1 b2 b3
    by_cases h7 : h.2 ≤ y + 1
    · exact Or.inl ⟨by omega, by omega⟩
    · right
      refine turn_right h1 h3 (by omega) ?_
      have hx : X - 1 = 2 + ((X - 3).toNat : ℤ) := by omega
      rw [hx]
      refine west h3 (by omega) (fun e => turn_left h1 h3 (by omega) ?_) _ (by omega)
      refine ih (y + 1) (by omega) (by omega) (by push_cast at h5; omega) (by omega) ?_ ?_ ?_
      · simp only [ne_eq, Prod.ext_iff]; omega
      · rw [show y + 1 + 1 = y + 2 by ring]; exact e
      · simp only [ne_eq, Prod.ext_iff]; omega

end Rhombus

/-! ## The instances -/

/-- The straight start in the corner. -/
def corner : Fin 3 → Node := ![(0, 0), (1, 0), (2, 0)]

/-- Two particles next to the one at `s k`, and two that are not next to each other. -/
theorem start_of {s : Fin 3 → Node} (k : Fin 3) (hi : Function.Injective s)
    (h : ∀ i, i ≠ k → lattice.Adj (s k) (s i)) (hd : ∃ i j, i ≠ j ∧ ∀ d, s j ≠ s i + dirVec d) :
    Start s := by
  refine ⟨hi, ?_, fun hD => ?_⟩
  · refine SimpleGraph.connected_iff_exists_forall_reachable _ |>.2 ⟨⟨s k, k, rfl⟩, ?_⟩
    rintro ⟨_, ⟨i, rfl⟩⟩
    by_cases hik : i = k
    · subst hik; exact SimpleGraph.Reachable.refl _
    · have a : (induced (Set.range s)).Adj ⟨s k, k, rfl⟩ ⟨s i, i, rfl⟩ := h i hik
      exact a.reachable
  · obtain ⟨i, j, hij, hn⟩ := hd
    obtain ⟨d, e⟩ := hD i j hij
    exact hn d e

theorem corner_start : Start corner :=
  start_of 1 (by decide) (by unfold lattice; decide) ⟨0, 2, by decide, by decide⟩

theorem rhomb_proper {X Y : ℤ} (h1 : 2 ≤ X) (h2 : 2 ≤ Y) : (rhomb X Y).Proper := by
  have key : ∀ (P : Node → Prop) [DecidablePred P] (x y z : Node), (rhomb X Y).Has x →
      (rhomb X Y).Has y → (rhomb X Y).Has z → P x → P y → P z → x ≠ y → x ≠ z → y ≠ z →
      SideOK ((rhomb X Y).nodes.filter P) := fun P _ x y z h1 h2 h3 k1 k2 k3 a b c =>
    Or.inr (Finset.two_lt_card_iff.2 ⟨x, y, z, Finset.mem_filter.2 ⟨Area.mem_nodes.2 h1, k1⟩,
      Finset.mem_filter.2 ⟨Area.mem_nodes.2 h2, k2⟩, Finset.mem_filter.2 ⟨Area.mem_nodes.2 h3, k3⟩,
      a, b, c⟩)
  have one : ∀ (P : Node → Prop) [DecidablePred P] (x : Node), (rhomb X Y).Has x → P x →
      (∀ v, (rhomb X Y).Has v → P v → v = x) → SideOK ((rhomb X Y).nodes.filter P) :=
    fun P _ x h1 h2 h3 => Or.inl (Finset.card_eq_one.2 ⟨x, by
      ext v
      rw [Finset.mem_filter, Finset.mem_singleton, Area.mem_nodes]
      exact ⟨fun h => h3 v h.1 h.2, fun h => h ▸ ⟨h1, h2⟩⟩⟩)
  refine ⟨⟨by simp only [rhomb]; omega, by simp only [rhomb]; omega, by simp only [rhomb]; omega⟩,
    ⟨key _ (0, 0) (0, 1) (0, 2) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_,
      key _ (X, 0) (X, 1) (X, 2) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩,
    ⟨key _ (0, 0) (1, 0) (2, 0) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_,
      key _ (0, Y) (1, Y) (2, Y) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩,
    one _ (0, 0) ?_ ?_ ?_, one _ (X, Y) ?_ ?_ ?_⟩ <;>
  first
    | exact rfl
    | (simp only [has_rhomb]; omega)
    | (simp only [ne_eq, Prod.mk.injEq]; omega)
    | (simp only [rhomb]; omega)
    | (rintro ⟨v1, v2⟩ hv hs; rw [has_rhomb] at hv; simp only [rhomb] at hs hv; ext <;> dsimp only <;> omega)

/-- The instance: the rhombus, the straight start in the corner, the black hole at `h`. -/
abbrev cornerWorld (X Y : ℤ) (h : Node) : World := ⟨rhomb X Y, h, corner⟩

theorem corner_admitted {X Y : ℤ} (h1 : 2 ≤ X) (h2 : 2 ≤ Y) {h : Node} (hh : (rhomb X Y).Has h)
    (hs : ∀ i, corner i ≠ h) : (cornerWorld X Y h).Admitted :=
  ⟨rhomb_proper h1 h2, hh, fun i => by
    rw [has_rhomb]; fin_cases i <;> simp [corner] <;> omega, hs, corner_start.distinct,
    corner_start.connected, corner_start.not_delta⟩

/-- **With a common compass one colour is enough on every rhombus.** -/
theorem compass_solved {X Y : ℤ} (h1 : 3 ≤ X) (h2 : 2 ≤ Y) {h : Node} (hh : (rhomb X Y).Has h)
    (hs : ∀ i, corner i ≠ h) {r : Silbot.Run (Fin 3)} (hr : Admissible sweeper (cornerWorld X Y h) r)
    (hK : r.orient = fun _ => north) : ∃ t, SolvedFrom .proximity sweeper (cornerWorld X Y h) r t := by
  have hh' := has_rhomb.1 hh
  have a0 : ((0, 0) : Node) ≠ h := hs 0
  have a1 : ((1, 0) : Node) ≠ h := hs 1
  have a2 : ((2, 0) : Node) ≠ h := hs 2
  have W : Walk (rhomb X Y) h 0 0 (1, 0) (0, 0) (2, 0) := first_step h1 h2 fun e =>
    sweeps h1 hh (Y.toNat) 0 le_rfl (by omega) (by omega) (by omega) a0 (by simpa using e) a2
  have F : Finds (rhomb X Y) h corner := W _ ⟨1, 0, 2, by decide, by decide, by decide,
    by simp [corner], by simp [corner], by simp [corner]⟩
  exact solved_of_finds hr hK F (fun i => ⟨(corner_admitted (by omega) h2 hh hs).start_mem i, hs i⟩) 0 rfl
    fun i d hd => by simp [states, initial] at hd

/-! ## The plane: two different motions of one rule -/

/-- The start of the motion to the right. -/
def rightward : Fin 3 → Node := ![(0, 0), (-1, 0), (0, 1)]

/-- The start of the motion to the left: a column. -/
def leftward : Fin 3 → Node := ![(0, 2), (0, 1), (0, 0)]

/-- One period to the right, turn by turn. -/
def rightList : List Cf :=
  [![⟨(0, 0), some (1, 0)⟩, ⟨(-1, 0), none⟩, ⟨(0, 1), none⟩],
   ![⟨(0, 0), some (1, 0)⟩, ⟨(-1, 0), none⟩, ⟨(0, 1), none⟩],
   ![⟨(0, 0), some (1, 0)⟩, ⟨(-1, 0), none⟩, ⟨(0, 1), none⟩],
   ![⟨(1, 0), none⟩, ⟨(-1, 0), none⟩, ⟨(0, 1), none⟩],
   ![⟨(1, 0), none⟩, ⟨(-1, 0), some (0, 0)⟩, ⟨(0, 1), none⟩],
   ![⟨(1, 0), none⟩, ⟨(-1, 0), some (0, 0)⟩, ⟨(0, 1), none⟩],
   ![⟨(1, 0), none⟩, ⟨(-1, 0), some (0, 0)⟩, ⟨(0, 1), none⟩],
   ![⟨(1, 0), none⟩, ⟨(0, 0), none⟩, ⟨(0, 1), none⟩],
   ![⟨(1, 0), none⟩, ⟨(0, 0), none⟩, ⟨(0, 1), some (1, 1)⟩],
   ![⟨(1, 0), none⟩, ⟨(0, 0), none⟩, ⟨(0, 1), some (1, 1)⟩],
   ![⟨(1, 0), none⟩, ⟨(0, 0), none⟩, ⟨(0, 1), some (1, 1)⟩],
   ![⟨(1, 0), none⟩, ⟨(0, 0), none⟩, ⟨(1, 1), none⟩]]

/-- One period to the left, turn by turn. -/
def leftList : List Cf :=
  [![⟨(0, 2), some (-1, 2)⟩, ⟨(0, 1), none⟩, ⟨(0, 0), none⟩],
   ![⟨(0, 2), some (-1, 2)⟩, ⟨(0, 1), none⟩, ⟨(0, 0), none⟩],
   ![⟨(0, 2), some (-1, 2)⟩, ⟨(0, 1), none⟩, ⟨(0, 0), none⟩],
   ![⟨(-1, 2), none⟩, ⟨(0, 1), none⟩, ⟨(0, 0), none⟩],
   ![⟨(-1, 2), none⟩, ⟨(0, 1), none⟩, ⟨(0, 0), none⟩],
   ![⟨(-1, 2), none⟩, ⟨(0, 1), none⟩, ⟨(0, 0), none⟩],
   ![⟨(-1, 2), some (-1, 1)⟩, ⟨(0, 1), none⟩, ⟨(0, 0), none⟩],
   ![⟨(-1, 2), some (-1, 1)⟩, ⟨(0, 1), none⟩, ⟨(0, 0), none⟩],
   ![⟨(-1, 2), some (-1, 1)⟩, ⟨(0, 1), none⟩, ⟨(0, 0), none⟩],
   ![⟨(-1, 1), none⟩, ⟨(0, 1), none⟩, ⟨(0, 0), none⟩],
   ![⟨(-1, 1), none⟩, ⟨(0, 1), some (-1, 2)⟩, ⟨(0, 0), none⟩],
   ![⟨(-1, 1), none⟩, ⟨(0, 1), some (-1, 2)⟩, ⟨(0, 0), none⟩],
   ![⟨(-1, 1), none⟩, ⟨(0, 1), some (-1, 2)⟩, ⟨(0, 0), none⟩],
   ![⟨(-1, 1), none⟩, ⟨(-1, 2), none⟩, ⟨(0, 0), none⟩],
   ![⟨(-1, 1), none⟩, ⟨(-1, 2), none⟩, ⟨(0, 0), some (-1, 0)⟩],
   ![⟨(-1, 1), none⟩, ⟨(-1, 2), none⟩, ⟨(0, 0), some (-1, 0)⟩],
   ![⟨(-1, 1), none⟩, ⟨(-1, 2), none⟩, ⟨(0, 0), some (-1, 0)⟩],
   ![⟨(-1, 1), none⟩, ⟨(-1, 2), none⟩, ⟨(-1, 0), none⟩],
   ![⟨(-1, 1), none⟩, ⟨(-1, 2), none⟩, ⟨(-1, 0), none⟩],
   ![⟨(-1, 1), none⟩, ⟨(-1, 2), some (-2, 2)⟩, ⟨(-1, 0), none⟩],
   ![⟨(-1, 1), none⟩, ⟨(-1, 2), some (-2, 2)⟩, ⟨(-1, 0), none⟩],
   ![⟨(-1, 1), none⟩, ⟨(-1, 2), some (-2, 2)⟩, ⟨(-1, 0), none⟩],
   ![⟨(-1, 1), none⟩, ⟨(-2, 2), none⟩, ⟨(-1, 0), none⟩],
   ![⟨(-1, 1), none⟩, ⟨(-2, 2), none⟩, ⟨(-1, 0), none⟩],
   ![⟨(-1, 1), none⟩, ⟨(-2, 2), none⟩, ⟨(-1, 0), none⟩],
   ![⟨(-1, 1), none⟩, ⟨(-2, 2), some (-2, 1)⟩, ⟨(-1, 0), none⟩],
   ![⟨(-1, 1), none⟩, ⟨(-2, 2), some (-2, 1)⟩, ⟨(-1, 0), none⟩],
   ![⟨(-1, 1), none⟩, ⟨(-2, 2), some (-2, 1)⟩, ⟨(-1, 0), none⟩],
   ![⟨(-1, 1), none⟩, ⟨(-2, 1), none⟩, ⟨(-1, 0), none⟩],
   ![⟨(-1, 1), none⟩, ⟨(-2, 1), none⟩, ⟨(-1, 0), none⟩],
   ![⟨(-1, 1), some (-2, 2)⟩, ⟨(-2, 1), none⟩, ⟨(-1, 0), none⟩],
   ![⟨(-1, 1), some (-2, 2)⟩, ⟨(-2, 1), none⟩, ⟨(-1, 0), none⟩],
   ![⟨(-1, 1), some (-2, 2)⟩, ⟨(-2, 1), none⟩, ⟨(-1, 0), none⟩],
   ![⟨(-2, 2), none⟩, ⟨(-2, 1), none⟩, ⟨(-1, 0), none⟩],
   ![⟨(-2, 2), none⟩, ⟨(-2, 1), none⟩, ⟨(-1, 0), none⟩],
   ![⟨(-2, 2), none⟩, ⟨(-2, 1), none⟩, ⟨(-1, 0), some (-2, 0)⟩],
   ![⟨(-2, 2), none⟩, ⟨(-2, 1), none⟩, ⟨(-1, 0), some (-2, 0)⟩],
   ![⟨(-2, 2), none⟩, ⟨(-2, 1), none⟩, ⟨(-1, 0), some (-2, 0)⟩],
   ![⟨(-2, 2), none⟩, ⟨(-2, 1), none⟩, ⟨(-2, 0), none⟩]]

/-- The configurations of the list follow `c`, from the turn `t` on. -/
def follows : ℕ → Cf → List Cf → Bool
  | t, c, c' :: l => decide (act rule (fun _ => 0) c (tn t) = c') && follows (t + 1) c' l
  | _, _, [] => true

theorem flow_follows {c : Cf} (l : List Cf) : ∀ (t : ℕ) (e : Cf), flow rule (fun _ => 0) c t = e →
    follows t e l = true → flow rule (fun _ => 0) c (t + l.length) = (e :: l).getLast (by simp) := by
  induction l with
  | nil => intro t e h _; exact h
  | cons e' l ih =>
    intro t e h hf
    have hf' := Bool.and_eq_true_iff.1 hf
    rw [decide_eq_true_iff] at hf'
    have h' : flow rule (fun _ => 0) c (t + 1) = e' := by rw [flow, h]; exact hf'.1
    have := ih (t + 1) e' h' hf'.2
    rw [List.length_cons, List.getLast_cons (by simp), ← this]
    congr 1; omega

theorem drift_of {c : Cf} {D : Node} {q : ℕ} (hq : 0 < q) (h3 : tn q = tn 0)
    (h : flow rule (fun _ => 0) c q = shift D c) : Drift rule (fun _ => 0) c D :=
  ⟨0, q, hq, fun n => by rw [Nat.zero_add]; exact flow_shift h3 h n⟩

/-! ## Survivors that see nobody -/

/-- The view shows no other particle. It may show the boundary. -/
def Nobody (v : View 1) : Prop :=
  (∀ d, v.near d = .empty ∨ v.near d = .boundary) ∧
    ∀ d e, v.far d e = .self ∨ v.far d e = .empty ∨ v.far d e = .boundary

/-- **A particle that sees no other particle stays**, with or without a boundary in view. -/
def LoneStays (rule : View 1 → Option (Fin 1) × Silbot.Action) : Prop :=
  ∀ v, Nobody v → (rule v).2 = .stay

theorem seesNone_nobody : Nobody seesNone := by
  refine ⟨fun _ => Or.inl rfl, fun d e => ?_⟩
  unfold seesNone
  dsimp only
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)

/-- The rule of this file has the property. -/
theorem rule_loneStays : LoneStays OneColourMotions.rule := by
  intro v hv
  rw [rule_stay]
  intro a b a' b' h
  rcases hv.2 a b with e | e | e <;> rw [e] at h <;> exact nomatch h

section Region
variable {rule : View 1 → Option (Fin 1) × Silbot.Action} {K : Fin 3 → ZMod 6} {H : Node → Prop}
  [DecidablePred H]

/-- In every region a contracted particle with nobody within two hops stays. -/
theorem rdec_lone (hl : LoneStays rule) {f : Conf} {x : Fin 3} {S : Silbot.Shape} (hx : f x = some S)
    (hsee : ∀ j T, j ≠ x → f j = some T → ¬ Box 2 (T.head - S.head)) : rdec rule K H f x S = .stay := by
  unfold rdec
  split_ifs with ht
  · obtain ⟨p, tl⟩ := S
    change tl = none at ht
    subst ht
    have hn : pview f x ⟨K x, false⟩ = seesNone := pview_none hx (fun j T hj hT => hsee j T hj hT) _ rfl
    have h1 : ∀ d, (rview H f x ⟨K x, false⟩).near d =
        if ¬ H (((full f).shape x).head + dirVec ((⟨K x, false⟩ : LocalOrientation).toGlobal d))
          then .boundary else seesNone.near d := fun d => by rw [← hn]; rfl
    have h2 : ∀ d e, (rview H f x ⟨K x, false⟩).far d e =
        if ¬ H (((full f).shape x).head + dirVec ((⟨K x, false⟩ : LocalOrientation).toGlobal d) +
          dirVec ((⟨K x, false⟩ : LocalOrientation).toGlobal e))
          then .boundary else seesNone.far d e := fun d e => by rw [← hn]; rfl
    have hv : Nobody (rview H f x ⟨K x, false⟩) := by
      refine ⟨fun d => ?_, fun d e => ?_⟩
      · rw [h1]
        by_cases hH : H (((full f).shape x).head + dirVec ((⟨K x, false⟩ : LocalOrientation).toGlobal d))
        · rw [ite_eq_right (not_not.2 hH)]; exact seesNone_nobody.1 d
        · rw [ite_eq_left hH]; exact Or.inr rfl
      · rw [h2]
        by_cases hH : H (((full f).shape x).head + dirVec ((⟨K x, false⟩ : LocalOrientation).toGlobal d) +
            dirVec ((⟨K x, false⟩ : LocalOrientation).toGlobal e))
        · rw [ite_eq_right (not_not.2 hH)]; exact seesNone_nobody.2 d e
        · rw [ite_eq_left hH]; exact Or.inr (Or.inr rfl)
    rw [hl _ hv]; rfl
  · rfl

/-- One turn of a particle that sees nobody: it stays, or it finishes its expansion. -/
theorem lone_turn' (hl : LoneStays rule) {A : Area} {b : Node} {f : Conf} {x : Fin 3}
    {S : Silbot.Shape} (hx : f x = some S) (hSb : S.head ≠ b)
    (hsee : ∀ j T, j ≠ x → f j = some T → ¬ Box 2 (T.head - S.head)) :
    ap rule A K b f (.one x) = f ∨ ∃ w, S.tail = some w ∧
      ap rule A K b f (.one x) = Function.update f x (if w = b then none else some ⟨w, none⟩) := by
  have hw : wf rule A K f x = .stay := by
    rw [wf_region (H := A.Has) hx fun _ _ => Iff.rfl]; exact rdec_lone hl hx hsee
  have hpu : ap rule A K b f (.one x) = Function.update f x
      (if (mv f S .stay).head = b then none else some (mv f S .stay)) := by
    simp only [ap, push, hx, hw]
  have same : mv f S .stay = S → ap rule A K b f (.one x) = f := by
    intro e
    rw [hpu, e, ite_eq_right hSb, ← hx, Function.update_eq_self]
  obtain ⟨p, tl⟩ := S
  cases tl with
  | none => exact Or.inl (same rfl)
  | some w =>
    by_cases ho : Occ f w
    · exact Or.inl (same (by simp only [mv, ho, ↓reduceIte]))
    · refine Or.inr ⟨w, rfl, ?_⟩
      rw [hpu]; simp only [mv, ho, ↓reduceIte]

/-- Two survivors that are far from each other finish at most one expansion each. -/
theorem held_step (hl : LoneStays rule) {A : Area} {b : Node} {c : Cf} {z y x : Fin 3} {f : Conf}
    (hzy : z ≠ y) (hzx : z ≠ x) (hyx : y ≠ x) (hz : f z = none) (hy : Held b (c y) (f y))
    (hx : Held b (c x) (f x)) (hv : ∀ j, Val (c j)) (hb : ∀ j, (c j).head ≠ b)
    (hfar : ¬ Box 4 ((c x).head - (c y).head)) (k : Fin 3) :
    ap rule A K b f (.one k) z = none ∧ Held b (c y) (ap rule A K b f (.one k) y) ∧
      Held b (c x) (ap rule A K b f (.one k) x) := by
  have hcase : ∀ m : Fin 3, m = z ∨ m = y ∨ m = x := by
    revert hzy hzx hyx; clear * -; revert z y x; decide
  have held : ∀ j ≠ z, Held b (c j) (f j) := fun j hj => by
    rcases hcase j with rfl | rfl | rfl
    · exact absurd rfl hj
    · exact hy
    · exact hx
  have far : ∀ i j, i ≠ z → j ≠ z → i ≠ j → ¬ Box 4 ((c i).head - (c j).head) := by
    intro i j hi hj hij h
    apply hfar
    rcases hcase i with rfl | rfl | rfl <;> rcases hcase j with rfl | rfl | rfl <;>
      first
        | exact absurd rfl hi
        | exact absurd rfl hj
        | exact absurd rfl hij
        | (simp only [Box, Prod.fst_sub, Prod.snd_sub] at *; omega)
  have main : ap rule A K b f (.one k) z = none ∧ ∀ j ≠ z, Held b (c j) (ap rule A K b f (.one k) j) := by
    cases hS : f k with
    | none => rw [ap_dead hS]; exact ⟨hz, held⟩
    | some S =>
      have hkz : k ≠ z := fun h => by rw [h, hz] at hS; exact nomatch hS
      have hk : Held b (c k) (some S) := hS ▸ held k hkz
      have hSb : S.head ≠ b := by
        rcases hk with h | ⟨h, -⟩ | ⟨w, hw, -, h⟩ <;> cases h
        · exact hb k
        · exact hw
      rcases lone_turn' (K := K) (A := A) (b := b) hl hS hSb (fun j T hj hT hB => by
        have hjz : j ≠ z := fun h => by rw [h, hz] at hT; exact nomatch hT
        have h1 := Held.near (hv k) hk
        have h2 := Held.near (hv j) (hT ▸ held j hjz)
        apply far j k hjz hkz hj
        simp only [Box, Prod.fst_sub, Prod.snd_sub] at *; omega) with e | ⟨w, hw, e⟩
      · rw [e]; exact ⟨hz, held⟩
      · rw [e]
        refine ⟨by rw [Function.update_of_ne hkz.symm]; exact hz, fun j hj => ?_⟩
        by_cases hjk : j = k
        · subst hjk
          rw [Function.update_self]
          rcases hk with h | ⟨h, -⟩ | ⟨w', -, -, h⟩ <;> cases h
          · by_cases hwb : w = b
            · right; left; exact ⟨ite_eq_left hwb, hwb ▸ hw⟩
            · right; right; exact ⟨w, hwb, hw, ite_eq_right hwb⟩
          · cases hw
        · rw [Function.update_of_ne hjk]; exact held j hj
  exact ⟨main.1, main.2 y hzy.symm, main.2 x hzx.symm⟩

/-- The particle that enters a new node was close to another one. -/
theorem mover_near' (hl : LoneStays rule) {s : Fin 3 → Node} {t : ℕ}
    (hnew : RNew rule K H (con s) t) : ∃ j, j ≠ tn t ∧
      Box 5 ((rflow rule K H (con s) t j).head - (rflow rule K H (con s) t (tn t)).head) := by
  have hv := con_val s
  have htl : (rflow rule K H (con s) t (tn t)).tail = some (rflow rule K H (con s) (t + 1) (tn t)).head := by
    have h := OneColourProximity.mv_head (emb (rflow rule K H (con s) t)) (rflow rule K H (con s) t (tn t))
      (rdec rule K H (emb (rflow rule K H (con s) t)) (tn t) (rflow rule K H (con s) t (tn t)))
    rw [← rflow_self] at h
    exact h.resolve_left fun h => hnew t le_rfl _ h.symm
  obtain ⟨r, rfl⟩ : ∃ r, t = r + 3 := by
    by_contra hc
    have ht : t = 0 ∨ t = 1 ∨ t = 2 := by
      by_contra h; exact hc ⟨t - 3, by omega⟩
    have h0 : rflow rule K H (con s) t (tn t) = con s (tn t) := by
      rcases ht with rfl | rfl | rfl
      · rfl
      · rw [rflow_other (by decide)]; rfl
      · rw [rflow_other (by decide), rflow_other (by decide)]; rfl
    rw [h0] at htl
    cases htl
  have e : tn (r + 3) = tn r := Fin.ext (by simp only [tn]; omega)
  have e1 : tn r ≠ tn (r + 1) := fun h => by
    have := congrArg Fin.val h; simp only [tn] at this; omega
  have e2 : tn r ≠ tn (r + 2) := fun h => by
    have := congrArg Fin.val h; simp only [tn] at this; omega
  have e3 : rflow rule K H (con s) (r + 3) (tn (r + 3)) = rflow rule K H (con s) (r + 1) (tn r) := by
    rw [e, rflow_other e2, rflow_other e1]
  obtain ⟨v, hv'⟩ : ∃ v, v = (rflow rule K H (con s) (r + 3 + 1) (tn (r + 3))).head := ⟨_, rfl⟩
  have hnew' : ∀ u ≤ r + 3, ∀ j, (rflow rule K H (con s) u j).head ≠ v := by rw [hv']; exact hnew
  rw [← hv', e3, rflow_self] at htl
  -- the turn in which it expanded
  have hsee : (rflow rule K H (con s) r (tn r)).tail = none ∧
      ∃ j, j ≠ tn r ∧ Box 2 ((rflow rule K H (con s) r j).head - (rflow rule K H (con s) r (tn r)).head) := by
    by_contra hcon
    have hstay : (rflow rule K H (con s) r (tn r)).tail = none →
        rdec rule K H (emb (rflow rule K H (con s) r)) (tn r) (rflow rule K H (con s) r (tn r)) = .stay :=
      fun hn => rdec_lone hl rfl fun j T hj hT hB => by
        cases hT; exact hcon ⟨hn, j, hj, hB⟩
    cases hS : rflow rule K H (con s) r (tn r) with
    | mk p tl =>
      rw [hS] at htl hstay
      cases tl with
      | some w =>
        simp only [mv] at htl
        split_ifs at htl with ho
        · cases htl
          obtain ⟨j, hj⟩ := ho
          exact hnew' r (by omega) j (Option.some.inj hj)
      | none => rw [hstay rfl] at htl; cases htl
  obtain ⟨hnone, j, hj, hB⟩ := hsee
  have hhead : (rflow rule K H (con s) (r + 3) (tn (r + 3))).head =
      (rflow rule K H (con s) r (tn r)).head := by
    rw [e3, rflow_self]
    exact (OneColourProximity.mv_head _ _ _).resolve_right (by rw [hnone]; simp)
  refine ⟨j, e ▸ hj, ?_⟩
  rw [hhead]
  have h1 := rflow_near' (rule := rule) (K := K) (H := H) hv r 3 j
  simp only [Box, Prod.fst_sub, Prod.snd_sub, Nat.cast_ofNat] at *; omega

end Region

/-- Around the origin, up to any distance, `H` looks like a proper area. -/
def motionsLike (H : Node → Prop) : Prop :=
  ∀ L : ℤ, ∃ A : Area, A.Proper ∧ ∀ x, Box L x → (A.Has x ↔ H x)

/-- The same, with areas that have a node at any distance: `H` is unbounded. -/
def motionsLong (H : Node → Prop) : Prop :=
  ∀ L : ℤ, ∃ A : Area, A.Proper ∧ (∀ x, Box L x → (A.Has x ↔ H x)) ∧ ∃ h, A.Has h ∧ ¬ Box (L - 1) h

theorem motionsLong.like {H : Node → Prop} (h : motionsLong H) : motionsLike H := fun L =>
  let ⟨A, h1, h2, _⟩ := h L
  ⟨A, h1, h2⟩

theorem motions_start_in {H : Node → Prop} {s : Fin 3 → Node} (hh : ∀ i, H (s i)) (i : Fin 3) :
    H (con s i).head ∧ ∀ w, (con s i).tail = some w → H w := ⟨hh i, fun _ h => by cases h⟩

/-- The half-plane looks like a proper area up to any distance, via `sideArea`. -/
theorem motions_like_half {a b : ℤ} (hs : Side a b) : motionsLike (Half a b) := fun L =>
  ⟨sideArea a b (2 * (max L 0 + 2)), by exact hexa_proper _ _ (by omega),
    fun x hx => sideArea_has (B := L) (N := 2 * (max L 0 + 2)) hs (by omega) hx⟩

/-- **Together at each new node**: for every region that looks like proper areas; a proper area
itself is one. `together_new` is this at `H := Half a b`. -/
theorem motions_together {rule : View 1 → Option (Fin 1) × Silbot.Action} {K : Fin 3 → ZMod 6}
    {out : View 1 → Finset (List (ZMod 6))} {H : Node → Prop} [DecidablePred H] {s : Fin 3 → Node}
    (hL : motionsLike H) (hl : LoneStays rule) (hst : Start s) (hh : ∀ i, H (s i))
    (hsol : ∀ w : World, w.Admitted → Solves .proximity (alg rule out) w) {t : ℕ}
    (hnew : RNew rule K H (con s) t) : Together 11 (rflow rule K H (con s) t) := by
  obtain ⟨y, hy, hyB⟩ := mover_near' hl hnew
  obtain ⟨x, hxz, hxy⟩ : ∃ x, x ≠ tn t ∧ x ≠ y := by
    revert hy; clear * -; generalize tn t = z; revert z y; decide
  obtain ⟨h, hhe⟩ : ∃ h, h = (rflow rule K H (con s) (t + 1) (tn t)).head := ⟨_, rfl⟩
  have hval := rflow_val (rule := rule) (K := K) (H := H) (con_val s) t
  have hz1 : Box 1 (h - (rflow rule K H (con s) t (tn t)).head) := by
    rw [hhe]; exact rflow_near (con_val s) _ _
  have hyx : Box 6 ((rflow rule K H (con s) t x).head - (rflow rule K H (con s) t y).head) := by
    by_contra hcon
    obtain ⟨n, hn, hsn⟩ := start_box s
    have hnew' : ∀ u ≤ t, ∀ j, (rflow rule K H (con s) u j).head ≠ h := by rw [hhe]; exact hnew
    have hbB : Box (n + (t + 1 : ℕ)) h := hhe ▸ rflow_box (con_val s) hsn (t + 1) (tn t)
    obtain ⟨N, hNe⟩ : ∃ N : ℤ, N = n + t + 21 := ⟨_, rfl⟩
    have hN : ∀ u ≤ t, ∀ i, Box N (rflow rule K H (con s) u i).head := fun u hu i =>
      (rflow_box (con_val s) hsn u i).mono (by omega)
    have hbN : Box (N - 20) h := hbB.mono (by push_cast; omega)
    have hhole : H h := hhe ▸ (rflow_in (motions_start_in hh) (t + 1) (tn t)).1
    obtain ⟨A, hP, hagree⟩ := hL (N + 2)
    have hsol' := hsol ⟨A, h, s⟩ ⟨hP, (hagree _ (hbN.mono (by omega))).2 hhole,
      fun i => (hagree _ ((hsn i).mono (by omega))).2 (hh i), fun i => hnew' 0 (by omega) i, hst.distinct,
      hst.connected, hst.not_delta⟩
    obtain ⟨u, hrest, hg⟩ := solved_run (K := K) hsol' rr rr_fair
    change ∀ v ≥ u, sq rule A K h rr (emb (con s)) v = sq rule A K h rr (emb (con s)) u at hrest
    change ∀ i S, sq rule A K h rr (emb (con s)) u i = some S → InN2 S.head h at hg
    have hr := run_region (rule := rule) (K := K) (b := h) (c := con s) (T := t) hagree
      (fun v hv i => hN v hv.le i) (fun v hv i => hnew' (v + 1) hv i)
    have hsep : ∀ m, sq rule A K h rr (emb (con s)) (t + 1 + m) (tn t) = none ∧
        Held h (rflow rule K H (con s) t y) (sq rule A K h rr (emb (con s)) (t + 1 + m) y) ∧
        Held h (rflow rule K H (con s) t x) (sq rule A K h rr (emb (con s)) (t + 1 + m) x) := by
      intro m
      induction m with
      | zero =>
        have hw := wf_region (rule := rule) (K := K) (H := H) (A := A)
          (f := emb (rflow rule K H (con s) t)) (i := tn t) rfl (fun v hv => hagree v (by
            have := hN t le_rfl (tn t)
            simp only [Box, Prod.fst_sub, Prod.snd_sub] at *; omega))
        have e : sq rule A K h rr (emb (con s)) (t + 1) =
            Function.update (emb (rflow rule K H (con s) t)) (tn t) none := by
          rw [OneColourFixedOpp.sq, hr t le_rfl, rr, ap, hw]
          simp only [push, emb]
          rw [ite_eq_left (by rw [hhe, rflow_self])]
        rw [add_zero, e]
        exact ⟨Function.update_self _ _ _, Or.inl (Function.update_of_ne hy _ _),
          Or.inl (Function.update_of_ne hxz _ _)⟩
      | succ m ih =>
        rw [← add_assoc, OneColourFixedOpp.sq]
        exact held_step hl hy.symm hxz.symm hxy.symm ih.1 ih.2.1 ih.2.2 hval
          (fun j => hnew' t le_rfl j) (fun h => hcon (h.mono (by norm_num))) _
    obtain ⟨-, h1, h2⟩ := hsep u
    have hclose : ∀ j, Held h (rflow rule K H (con s) t j)
        (sq rule A K h rr (emb (con s)) (t + 1 + u) j) → Box 3 (h - (rflow rule K H (con s) t j).head) := by
      intro j hj
      cases hf : sq rule A K h rr (emb (con s)) (t + 1 + u) j with
      | none =>
        rw [hf] at hj
        rcases hj with h | ⟨-, h⟩ | ⟨w, -, -, h⟩
        · cases h
        · obtain ⟨d, hd⟩ := hval j _ h
          rw [hd, add_sub_cancel_left]; exact (box_dir d).mono (by norm_num)
        · cases h
      | some S =>
        have h3 := Held.near (hval j) (hf ▸ hj)
        rw [hrest (t + 1 + u) (by omega)] at hf
        have h4 := box_of_inN2 (hg j S hf)
        simp only [Box, Prod.fst_sub, Prod.snd_sub] at *; omega
    have hx3 := hclose x h2
    have hy3 := hclose y h1
    apply hcon
    simp only [Box, Prod.fst_sub, Prod.snd_sub] at *; omega
  have hcase : ∀ m : Fin 3, m = tn t ∨ m = y ∨ m = x := by
    revert hy hxz hxy; clear * -; generalize tn t = z; revert z y x; decide
  intro i j
  rcases hcase i with rfl | rfl | rfl <;> rcases hcase j with rfl | rfl | rfl <;>
    (simp only [Box, Prod.fst_sub, Prod.snd_sub] at *; omega)

/-- **Together at each new node**, at every distance from the side. -/
theorem together_new {a b : ℤ} (hs : Side a b) {rule : View 1 → Option (Fin 1) × Silbot.Action}
    {K : Fin 3 → ZMod 6} {out : View 1 → Finset (List (ZMod 6))} (hl : LoneStays rule)
    {s : Fin 3 → Node} (hst : OneColourProximity.Start s) (hh : ∀ i, Half a b (s i))
    (hsol : ∀ w : World, w.Admitted → Solves .proximity (alg rule out) w) {t : ℕ}
    (hnew : RNew rule K (Half a b) (con s) t) : Together 11 (rflow rule K (Half a b) (con s) t) := motions_together (motions_like_half hs) hl hst hh hsol hnew

end OneColourMotions

/-! ## The results -/

open OneColourMotions in
/-- **One one-colour rule finds the black hole on every rhombus, if the particles share their compass.**
The rule `sweeper` has one colour, and a particle that sees no other particle stays. For every rhombus
with at least four nodes in a row and three rows, with the straight start in the corner and the black hole
anywhere else, the instance is admitted; every admissible run in which all rotations are `0` is solved for
the proximity goal, under every schedule. In the proof (`sweeps`, `Finds`) a particle enters the black
hole, wherever it is. Nothing is said about unequal rotations, other areas or other starts. -/
theorem oneColourMotions_common_compass {X Y : ℤ} (hX : 3 ≤ X) (hY : 2 ≤ Y) {h : Node}
    (hh : (rhomb X Y).Has h) (hs : ∀ i, corner i ≠ h) :
    sweeper.colours = 1 ∧ LoneStays sweeper.rule ∧ (cornerWorld X Y h).Admitted ∧
      (∃ r, Admissible sweeper (cornerWorld X Y h) r ∧ r.orient = fun _ => ⟨0, false⟩) ∧
      ∀ r, Admissible sweeper (cornerWorld X Y h) r → (r.orient = fun _ => ⟨0, false⟩) →
        ∃ t, SolvedFrom .proximity sweeper (cornerWorld X Y h) r t :=
  ⟨rfl, rule_loneStays, corner_admitted (by omega) hY hh hs, ⟨roundRobin, exists_admissible _ _, rfl⟩,
    fun _ hr hK => compass_solved hX hY hh hs hr hK⟩

open OneColourMotions OneColourProximity in
/-- **The same rule has two motions in the plane**, one to the right and one to the left, from two starts
that are not a Δ. The rotations are all `0`. -/
theorem oneColourMotions_two_motions :
    Start rightward ∧ Drift rule (fun _ => 0) (con rightward) (1, 0) ∧
    Start leftward ∧ Drift rule (fun _ => 0) (con leftward) (-2, 0) :=
  ⟨start_of 0 (by decide) (by unfold lattice; decide) ⟨1, 2, by decide, by decide⟩,
    drift_of (q := 12) (by norm_num) (by decide)
      ((flow_follows rightList 0 _ rfl (by decide +kernel)).trans (by decide +kernel)),
    start_of 1 (by decide) (by unfold lattice; decide) ⟨0, 2, by decide, by decide⟩,
    drift_of (q := 39) (by norm_num) (by decide)
      ((flow_follows leftList 0 _ rfl (by decide +kernel)).trans (by decide +kernel))⟩

open OneColourMotions OneColourSide OneColourProximity Fresh in
/-- **Separation along a side is impossible for a solver whose lone particles stay.** Hypotheses: the rule
solves every admitted instance, and a particle that sees no other particle stays, with or without a
boundary in view. Then at a straight side the group is together again and again, within 11, at new nodes.
So the third outcome of `oneColourSide_outcomes` does not occur. -/
theorem oneColourMotions_not_apart (rule : View 1 → Option (Fin 1) × Silbot.Action)
    (out : View 1 → Finset (List (ZMod 6)))
    (hsol : ∀ w : World, w.Admitted → Solves .proximity (alg rule out) w) (hl : LoneStays rule)
    (K : Fin 3 → ZMod 6) {a b : ℤ} (hs : Side a b) {s : Fin 3 → Node} (h0 : Start s)
    (hh : ∀ i, Half a b (s i)) :
    (∀ T : ℕ, ∃ t ≥ T, RNew rule K (Half a b) (con s) t ∧
      Together 11 (rflow rule K (Half a b) (con s) t)) ∧ ¬ Apart (rflow rule K (Half a b) (con s)) := by
  have key : ∀ T : ℕ, ∃ t ≥ T, RNew rule K (Half a b) (con s) t ∧
      Together 11 (rflow rule K (Half a b) (con s) t) := fun T =>
    let ⟨t, ht, hn⟩ := side_new_infinite (out := out) hs h0 hh hsol T
    ⟨t, ht, hn, together_new hs hl h0 hh hsol hn⟩
  refine ⟨key, fun hA => ?_⟩
  obtain ⟨T, hT⟩ := hA 11
  obtain ⟨t, ht, -, h⟩ := key T
  exact hT t ht h

open OneColourMotions OneColourSide OneColourProximity Fresh in
/-- **A solver at a straight side, if lone particles stay**: three outcomes are left of the four of
`oneColourSide_solver`. -/
theorem oneColourMotions_side (rule : View 1 → Option (Fin 1) × Silbot.Action)
    (out : View 1 → Finset (List (ZMod 6)))
    (hsol : ∀ w : World, w.Admitted → Solves .proximity (alg rule out) w) (hl : LoneStays rule)
    (K : Fin 3 → ZMod 6) {a b : ℤ} (hs : Side a b) {s : Fin 3 → Node} (h0 : Start s)
    (hh : ∀ i, Half a b (s i)) :
    (∃ E, E ≠ 0 ∧ ht a b E = 0 ∧ RDrift rule K (Half a b) (con s) E) ∨
    (∃ D, ht a b D < 0 ∧ ∃ r q, 0 < q ∧ ∀ n,
      (∀ i, ht a b (rflow rule K (Half a b) (con s) (r + n) i).head ≤ -2) ∧
      rflow rule K (Half a b) (con s) (r + q + n) = shift D (rflow rule K (Half a b) (con s) (r + n))) ∨
    ∀ T : ℕ, ∃ r ≥ T, 3 ∣ r ∧ (∀ i, ht a b (rflow rule K (Half a b) (con s) r i).head ≤ -T) ∧
      Apart (flow rule K (rflow rule K (Half a b) (con s) r)) := by
  rcases oneColourSide_solver rule out hsol (hl _ seesNone_nobody) K hs h0 hh with h | h | ⟨h, -⟩ | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact absurd h (oneColourMotions_not_apart rule out hsol hl K hs h0 hh).2
  · exact Or.inr (Or.inr h)

end MobilityMatters.Survey.BlackHoleSearchAmoebots
