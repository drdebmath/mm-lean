module
public import MobilityMatters.Survey.BlackHoleSearchAmoebots.OneColourSmallStep
@[expose] public section
/-!
# One colour and the proximity goal: rules with at most one enabled particle, for every order of atomic turns

Hub task #7455 (continues #7448). Model: `model_proximity` of `ParticleModel.lean`, unchanged, with its
declared restrictions (three particles, no Δ start), rotations fixed for the run. Source:
[DiLuna2026Proximity], arXiv 2611.12170v1; pages are PDF pages. The source gives the particles a common
chirality only (p. 3) and a fair asynchronous scheduler (p. 4), so the adversary chooses the three rotations and the
order of the looks and moves.

The class of this file has two conditions. `Free rule`: the rule does not use the compass (in every region the decision
is the same for all rotations of the particle). `OneEnabled rule`: in every region, for all rotations and in every
configuration on three different nodes with at most one expanded particle, at most one particle is about to move
(`Pend`: it is expanded, or its next look makes it expand). `Strip`, `Skew` are as in `OneColourReturn.lean`, `Start` as
in `OneColourProximity.lean`; `snake` is the rule of `OneColourSmallStep.lean`. `tflow … τ` is the motion without a black
hole if the turns (look and move at once) have the order `τ`, any sequence; for the round robin it is `rflow`.

| Source | Lean name | Status |
|---|---|---|
| Corollary 2, second half (p. 6): 3 particles, 1 colour, proximity goal; row `obligation_lb_DiLuna2026Proximity_proximity_1` | `cor2_three_one` (`Lower.lean`) | STATED ONLY; neither proved nor refuted here |
| not in the source, (3) of the task: **a rule of the class never enters a node that is far from the boundary and from the start** | `oneColourSchedules_never_enters` | PROVED for every region, all rotations and every order of the turns. Hypotheses: `Free rule`; `OneEnabled rule`; the start on three different nodes of the region; all nodes within 19 hops of `x` are in the region; no start node within 16 hops of `x` |
| not in the source, (3) of the task: **no rule of the class enters every node ahead in a strip of width `W ≥ 38`**, from any start | `oneColourSchedules_strip` | PROVED for all strips and both directions along them, all rotations and every order of the turns. Hypotheses: `Free rule`; `OneEnabled rule`; `Skew j k`; `38 ≤ W`; the start on three different nodes of the strip |
| the same in the round robin, in the words of `oneColourSmallStep_sweeps` | `oneColourSchedules_round_robin` | PROVED. Hypotheses: `Free rule`; `OneEnabled rule`; `38 ≤ W`; the strip between the sides 2 and 5; `Start s` in it; `e ≠ 0` |
| not in the source: the class contains a rule that moves | `oneColourSchedules_class_moves` | PROVED for the rule `pivot`. No hypothesis |
| not in the source, (2) of the task: `snake` is not in the class: on the straight line both ends are enabled at once | `oneColourSchedules_snake_two` | PROVED. No hypothesis |
| not in the source, (2) of the task: a schedule under which `snake` fails on a parallelogram: all look, then all move | `oneColourSchedules_snake_fails` | PROVED for both goals and every output rule. No hypothesis. It is `OneColourFixed.fails` for this rule. The statement says that the run `OneColourFixed.run` is admissible and that the world is not solved; that this run is the one that fails is in the proof of `OneColourFixed.fails`, not in the statement |
| not in the source: the theorems about the class for the runs of `Solves` (`Phased`: a look and its move are separate events, a decision can be stale) instead of `tflow` (look and move at once) | - | NOT FORMALISED; expected, since only the enabled particle can change the configuration |
| (1) of the task: the schedules that a solver must survive (p. 4) | `oneColourSchedules_all_runs` | PROVED (it unfolds `Solves` and `Admissible`) |
| not in the source: the same class with "at most one enabled particle" only in the configurations that are reached | - | NOT FORMALISED; open, see the search |
| not in the source: rules that use the compass; rules with two enabled particles | - | NOT FORMALISED; open |
| not in the source, (4) of the task: the return for a step above `OneColourSweep.bound` | - | NOT FORMALISED; open, not attempted |

**No survey row is proved here.** The theorems about the class are about its rules and have no hypothesis "the rule
solves every admitted instance". That no rule without compass is a solver was known
(`oneColourFixed_noCompass_fails`). The theorems about solvers in `OneColourSweep.lean` and `OneColourReturn.lean` have
no instance if Corollary 2 holds.

## Which schedules a solver must survive

`Solves` asks for a solved state in **every** run with `Admissible`: `CommonChirality` (any three rotations, fixed for
the run), `Phased` (a particle looks, then moves; other events may come between, so a decision can be stale) and
`Silbot.Fair`. So the adversary may let all particles look before anybody moves. If at most one particle is enabled, only
that particle can change the configuration; rules of this kind were searched in #7448.

## What this says about Corollary 2

* The search of #7448 found no rule with one enabled particle for the widths 4, 5, 6. For the class here and widths from
  38 on there is none, by proof. Widths between 4 and 37 are not decided here.
* The two cycles of shapes in the plane that #7448 reports go through the Δ. There the three views are equal up to a
  rotation, so without compass all three particles are enabled or none is. For the class no cycle is left
  (`Gd.bound`).
* So a compass-free rule that sweeps wide strips has a configuration with two enabled particles, as `snake` has. It is
  not proved that such a configuration is reached, nor that the schedule then matters.
* A solver uses the compass (`oneColourFixed_solver_uses_compass`). The bound does not extend to such rules, see below.

## The proof

* `G rule a b`: the direction in which a particle expands if it sees contracted fellows at `a` and `b` and no boundary.
  Without compass it commutes with the six rotations (`gd_of`).
* `Gd.see`: **a particle that does not see both fellows stays.** Otherwise put the third particle far away: the other
  two see each other in views that are equal up to half a turn, and both are enabled.
* `Gd.twin`: a particle stays if its view is symmetric, or equal to the view of a fellow up to a rotation.
* `Gd.apart_bound`: if two particles do not see each other, only the third one can move, and it stays near them.
* `kinds`: otherwise nobody moves, or the group has one of three shapes `can`. The rule gives one move for each shape.
  `tbl` lists the results: 13 moves lead again to one of the three shapes. `walk_test`: for each of the 150 choices the
  place of the group comes back after at most 38 moves and stays within 3 hops (`decide +kernel`, small).
* `Gd.bound`: so in the plane every particle stays within 13 hops of its start.
* `Inv.turn`: in a region, a turn deep inside is a move of the plane. `oneColourSchedules_never_enters`: go back in time
  from the moment when `x` is entered. The group is near `x`, hence deep inside, hence it was near `x` one move before.

## What the search says (a guide, not proved in Lean)

About 6 CPU-minutes, `ownscratch/lane3/t7455`.
* `pl.py`, compass-free rules in the plane, simple cycles of shapes: for the class no cycle moves the group on. If one
  asks for one enabled particle only in the configurations of the cycle, there are 149 such cycles, and in each of them a
  particle moves that sees only one fellow.
* `one.cpp`, rules with compass and at most one enabled particle for all rotations: one table moves the group on in the
  plane from the straight and from the bent start for all 216 rotations. So `Free` cannot be dropped in `Gd.bound`.
* `sat.cpp`, the same rules on one area without a black hole: on the triangle with 6 nodes and on the rhombus with 9
  nodes one table enters every node from every start for all rotations. Areas with 10 and 12 nodes: not decided in 55
  seconds each.

## What is left

Rules with compass and at most one enabled particle (two survivors that see only each other stay), and point (4) of the task. Import closure: 55 files (the task allows 64).
-/

namespace MobilityMatters.Survey.BlackHoleSearchAmoebots
open MobilityMatters MobilityMatters.Matter MobilityMatters.Formalization
open MobilityMatters.Assemble.Matter
namespace OneColourSchedules
open Fresh OneColourFixedOpp OneColourProximity OneColourSide OneColourStarts OneColourNear OneColourMotions
  OneColourReturn OneColourSweep OneColourSmallStep
open OneColourFixed (Hex dir_bound)

/-! ## Rotations of the plane -/

/-- The rotation of the plane by `r` sixths of a turn. -/
def R (r : ZMod 6) (v : Node) : Node :=
  (v.1 * (dirVec r).1 + v.2 * (dirVec (r + 1)).1, v.1 * (dirVec r).2 + v.2 * (dirVec (r + 1)).2)

instance (n : ℤ) (v : Node) : Decidable (Hex n v) := by unfold Hex; infer_instance

theorem dir_inj : ∀ d e : ZMod 6, dirVec d = dirVec e → d = e := by decide
theorem R_dir : ∀ r d : ZMod 6, R r (dirVec d) = dirVec (r + d) := by decide

theorem R_add (r : ZMod 6) (v w : Node) : R r (v + w) = R r v + R r w := by
  refine Prod.ext ?_ ?_ <;> simp only [R, Prod.fst_add, Prod.snd_add] <;> ring

theorem R_sub (r : ZMod 6) (v w : Node) : R r (v - w) = R r v - R r w := by
  refine Prod.ext ?_ ?_ <;> simp only [R, Prod.fst_sub, Prod.snd_sub] <;> ring

theorem R_mul (r s : ZMod 6) (v : Node) : R r (R s v) = R (r + s) v := by
  have h1 := R_dir r s
  have h2 := R_dir r (s + 1)
  rw [← add_assoc] at h2
  have a1 := congrArg Prod.fst h1
  have a2 := congrArg Prod.snd h1
  have b1 := congrArg Prod.fst h2
  have b2 := congrArg Prod.snd h2
  simp only [R] at a1 a2 b1 b2
  refine Prod.ext ?_ ?_
  · simp only [R]; linear_combination v.1 * a1 + v.2 * b1
  · simp only [R]; linear_combination v.1 * a2 + v.2 * b2

theorem R_zero (v : Node) : R 0 v = v := by
  have h0 : dirVec 0 = (1, 0) := by decide
  have h1 : dirVec (0 + 1) = (0, 1) := by decide
  unfold R
  rw [h0, h1]
  refine Prod.ext ?_ ?_ <;> simp only [] <;> ring

theorem R_three (v : Node) : R 3 v = -v := by
  have h0 : dirVec 3 = (-1, 0) := by decide
  have h1 : dirVec (3 + 1) = (0, -1) := by decide
  refine Prod.ext ?_ ?_ <;> simp [R, h0, h1]

theorem R_inj (r : ZMod 6) {v w : Node} : R r v = R r w ↔ v = w := by
  refine ⟨fun h => ?_, fun h => by rw [h]⟩
  have := congrArg (R (-r)) h
  rwa [R_mul, R_mul, neg_add_cancel, R_zero, R_zero] at this

theorem R_nil (r : ZMod 6) : R r 0 = 0 := by simp [R]

theorem R_hex {n : ℤ} {v : Node} (h : Hex n v) (r : ZMod 6) : Hex n (R r v) := by
  have key : ∀ r : ZMod 6, (dirVec r = (1, 0) ∧ dirVec (r + 1) = (0, 1)) ∨
      (dirVec r = (0, 1) ∧ dirVec (r + 1) = (-1, 1)) ∨ (dirVec r = (-1, 1) ∧ dirVec (r + 1) = (-1, 0)) ∨
      (dirVec r = (-1, 0) ∧ dirVec (r + 1) = (0, -1)) ∨ (dirVec r = (0, -1) ∧ dirVec (r + 1) = (1, -1)) ∨
      (dirVec r = (1, -1) ∧ dirVec (r + 1) = (1, 0)) := by decide
  rcases key r with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ <;>
    simp only [Hex, R, a, b] at h ⊢ <;> omega

theorem hex_plus {m n : ℤ} {v w : Node} (h : Hex m v) (h' : Hex n w) : Hex (m + n) (v + w) := by
  simp only [Hex, Prod.fst_add, Prod.snd_add] at *; omega

theorem hex_dir (d : ZMod 6) : Hex 1 (dirVec d) := by
  have := dir_bound d; simp only [Hex]; omega

/-! ## What a contracted particle decides if it sees at most two contracted fellows -/

/-- What a particle at `0` reads at `x`, if its fellows are at `a` and `b`, contracted. -/
def cel (a b x : Node) : Cell 1 :=
  if x = 0 then .self else if x = a ∨ x = b then .contracted 0 else .empty

/-- Its view, if its rotation is `k`. -/
def vue (a b : Node) (k : ZMod 6) : View 1 :=
  ⟨fun d => cel a b (dirVec (k + d)), fun d e => cel a b (dirVec (k + d) + dirVec (k + e)), none⟩

/-- The direction of an action, seen from outside. -/
def out0 (k : ZMod 6) : Silbot.Action → Option (ZMod 6)
  | .stay => none
  | .expand d => some (k + d)

/-- The plane without a boundary. -/
def Un : Node → Prop := fun _ => True
instance : DecidablePred Un := fun _ => by unfold Un; infer_instance

/-- **The decision in the plane**: the direction in which the particle at `0` expands, if its fellows are contracted
and at `a` and `b`. -/
def G (rule : View 1 → Option (Fin 1) × Silbot.Action) (a b : Node) : Option (ZMod 6) :=
  out0 0 (rule (vue a b 0)).2

theorem at_con (s : Fin 3 → Node) (x : Node) : (full (emb (con s))).at x =
    if s 0 = x then some 0 else if s 1 = x then some 1 else if s 2 = x then some 2 else none := by
  unfold Config.at
  by_cases h0 : s 0 = x <;> by_cases h1 : s 1 = x <;> by_cases h2 : s 2 = x <;>
    simp [List.find?, full, emb, con, h0, h1, h2]

theorem cell_con (s : Fin 3 → Node) {i j l : Fin 3} (h : i ≠ j ∧ i ≠ l ∧ j ≠ l) (o : LocalOrientation) (y : Node) :
    rcell Un (emb (con s)) (s i) o (s i + y) = cel (s j - s i) (s l - s i) y := by
  have e1 : s i + y = s i ↔ y = 0 := add_eq_left
  have e2 : ∀ m, y = s m - s i ↔ s m = s i + y := fun m =>
    ⟨fun h => by rw [h]; abel, fun h => by rw [h]; abel⟩
  have t : ∀ m, ((full (emb (con s))).shape m).tail = none := fun _ => rfl
  unfold rcell pcell cel
  rw [at_con]
  simp only [Un, not_true_eq_false, ite_false, e1, e2]
  by_cases h0 : y = 0
  · simp only [h0, ite_true]
  have hi : ¬ s i = s i + y := fun h => h0 (e1.1 h.symm)
  simp only [h0, ite_false]
  by_cases hj : s j = s i + y <;> by_cases hl : s l = s i + y <;>
    fin_cases i <;> fin_cases j <;> fin_cases l <;> simp_all

theorem view_con (s : Fin 3 → Node) {i j l : Fin 3} (h : i ≠ j ∧ i ≠ l ∧ j ≠ l) (k : ZMod 6) :
    rview Un (emb (con s)) i ⟨k, false⟩ = vue (s j - s i) (s l - s i) k := by
  have e : ((full (emb (con s))).shape i).head = s i := rfl
  have t : ((full (emb (con s))).shape i).tail = none := rfl
  have g : ∀ d : ZMod 6, (⟨k, false⟩ : LocalOrientation).toGlobal d = k + d := fun _ => rfl
  unfold rview vue
  simp only [e, t, g, add_assoc, cell_con s h, Option.bind_none]

theorem aim_out (p : Node) (k : ZMod 6) (a : Silbot.Action) : clip Un (aim p k a) =
    match out0 k a with
    | none => .stay
    | some d => .toward (p + dirVec d) := by
  cases a with
  | stay => rfl
  | expand d => simp [aim, clip, out0, Un, LocalOrientation.toGlobal]

/-- **The rule does not use the compass**: in every region, the decision of a particle is the same for all its
rotations. -/
def Free (rule : View 1 → Option (Fin 1) × Silbot.Action) : Prop :=
  ∀ (H : Node → Prop) [DecidablePred H] (f : Conf) (i : Fin 3) (S : Silbot.Shape) (K K' : Fin 3 → ZMod 6),
    rdec rule K H f i S = rdec rule K' H f i S

/-- The particle is about to move: it is expanded, or its next look makes it expand. -/
def Pend (rule : View 1 → Option (Fin 1) × Silbot.Action) (K : Fin 3 → ZMod 6) (H : Node → Prop) [DecidablePred H]
    (c : Cf) (i : Fin 3) : Prop := (c i).tail ≠ none ∨ rdec rule K H (emb c) i (c i) ≠ .stay

/-- **At most one particle is enabled**: in every region, for all rotations, and in every configuration in which the
particles are on different nodes and at most one is expanded, at most one particle is about to move. -/
def OneEnabled (rule : View 1 → Option (Fin 1) × Silbot.Action) : Prop :=
  ∀ (H : Node → Prop) [DecidablePred H] (K : Fin 3 → ZMod 6) (c : Cf),
    Function.Injective (fun i => (c i).head) → (∀ i, H (c i).head) → (∀ i, Val (c i)) →
    (∀ i w, (c i).tail = some w → H w) → (∀ i j, (c i).tail ≠ none → (c j).tail ≠ none → i = j) →
    ∀ i j, Pend rule K H c i → Pend rule K H c j → i = j

section Rule
variable {rule : View 1 → Option (Fin 1) × Silbot.Action}

theorem out_free (hf : Free rule) (a b : Node) (k : ZMod 6) : out0 k (rule (vue a b k)).2 = G rule a b := by
  have h := hf Un (emb (con ![0, a, b])) 0 ⟨0, none⟩ (fun _ => k) (fun _ => 0)
  have v := view_con ![0, a, b] (i := 0) (j := 1) (l := 2) (by decide)
  simp only [Matrix.cons_val, sub_zero] at v
  unfold rdec at h
  simp only [v, aim_out, ite_true] at h
  unfold G
  cases h1 : out0 k (rule (vue a b k)).2 <;> cases h2 : out0 0 (rule (vue a b 0)).2 <;> rw [h1, h2] at h
  · cases h
  · cases h
  · simp only [Silbot.Decision.toward.injEq, zero_add] at h
    rw [dir_inj _ _ h]

theorem dec_con (hf : Free rule) (K : Fin 3 → ZMod 6) (s : Fin 3 → Node) {i j l : Fin 3}
    (h : i ≠ j ∧ i ≠ l ∧ j ≠ l) : rdec rule K Un (emb (con s)) i (con s i) =
      match G rule (s j - s i) (s l - s i) with
      | none => .stay
      | some d => .toward (s i + dirVec d) := by
  unfold rdec
  rw [view_con s h, aim_out, out_free hf]
  rfl

end Rule

/-! ## The properties of the decision in the plane -/

/-- What the proof uses of a rule of the class. -/
structure Gd (G : Node → Node → Option (ZMod 6)) : Prop where
  sym : ∀ a b, G a b = G b a
  eqv : ∀ r a b, G (R r a) (R r b) = (G a b).map (r + ·)
  far : ∀ a b b', ¬ Hex 2 b → ¬ Hex 2 b' → G a b = G a b'
  one : ∀ a b, a ≠ 0 → b ≠ 0 → a ≠ b → G a b ≠ none → G (-a) (b - a) = none

theorem cel_R (r : ZMod 6) (a b x : Node) : cel (R r a) (R r b) (R r x) = cel a b x := by
  have h0 : R r x = 0 ↔ x = 0 := by
    have := R_inj r (v := x) (w := 0)
    rwa [R_nil] at this
  simp only [cel, h0, R_inj]

theorem gd_of {rule : View 1 → Option (Fin 1) × Silbot.Action} (hf : Free rule) (ho : OneEnabled rule) :
    Gd (G rule) where
  sym a b := by
    have : vue a b 0 = vue b a 0 := by simp only [vue, cel, or_comm]
    unfold G; rw [this]
  eqv r a b := by
    have : vue (R r a) (R r b) r = vue a b 0 := by
      simp only [vue, ← R_dir, ← R_add, cel_R, zero_add]
    rw [← out_free hf (R r a) (R r b) r, this, G]
    cases (rule (vue a b 0)).2 <;> simp [out0]
  far a b b' h h' := by
    have key : ∀ x, Hex 2 x → cel a b x = cel a b' x := fun x hx => by
      have h1 : x ≠ b := fun e => h (e ▸ hx)
      have h2 : x ≠ b' := fun e => h' (e ▸ hx)
      simp only [cel, h1, h2]
    have : vue a b 0 = vue a b' 0 := by
      unfold vue
      congr 1
      · funext d
        exact key _ (by have := hex_dir (0 + d); simp only [Hex] at *; omega)
      · funext d e
        exact key _ (hex_plus (hex_dir _) (hex_dir _))
    unfold G; rw [this]
  one a b ha hb hab hG := by
    by_contra h
    have h1 := dec_con hf (fun _ => 0) ![0, a, b] (i := 0) (j := 1) (l := 2) (by decide)
    have h2 := dec_con hf (fun _ => 0) ![0, a, b] (i := 1) (j := 0) (l := 2) (by decide)
    simp only [Matrix.cons_val, sub_zero, zero_sub] at h1 h2
    refine absurd (ho Un (fun _ => 0) (con ![0, a, b]) ?_ (fun _ => trivial) (fun _ _ h => by cases h)
      (fun _ _ h => by cases h) (fun _ _ h => absurd rfl h) 0 1 (Or.inr ?_) (Or.inr ?_)) (by decide)
    · intro i j hij
      simp only [con] at hij
      fin_cases i <;> fin_cases j <;> simp_all [eq_comm]
    · rw [h1]
      cases h3 : G rule a b with
      | none => exact absurd h3 hG
      | some d => simp
    · rw [h2]
      cases h3 : G rule (-a) (b - a) with
      | none => exact absurd h3 h
      | some d => simp

section Plane
variable {G : Node → Node → Option (ZMod 6)}

theorem Gd.neg (h : Gd G) (a b : Node) : G (-a) (-b) = (G a b).map (3 + ·) := by
  rw [← h.eqv, R_three, R_three]

theorem Gd.see2 (h : Gd G) {a b : Node} (ha : a ≠ 0) (hG : G a b ≠ none) : Hex 2 b := by
  by_contra hb
  have main : ∀ p q : Node, p ≠ 0 → q ≠ 0 → p ≠ q → ¬ Hex 2 (q - p) → ¬ Hex 2 (-q) → G p q ≠ none → False := by
    intro p q h1 h2 h3 h4 h5 h6
    have := h.one p q h1 h2 h3 h6
    rw [h.far _ _ _ h4 h5, h.neg, Option.map_eq_none_iff] at this
    exact h6 this
  by_cases h2 : Hex 2 a
  · refine main a (10, 0) ha (by decide) ?_ ?_ (by decide) ?_
    · rintro rfl; exact absurd h2 (by decide)
    · simp only [Hex, Prod.fst_sub, Prod.snd_sub] at *; omega
    · rwa [← h.far a b (10, 0) hb (by decide)]
  · refine main (0, 10) (10, 0) (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rwa [h.sym, h.far _ (0, 10) a (by decide) h2, h.sym, ← h.far a b (10, 0) hb (by decide)]

theorem Gd.see (h : Gd G) {a b : Node} (ha : a ≠ 0) (hb : b ≠ 0) (hG : G a b ≠ none) : Hex 2 a ∧ Hex 2 b :=
  ⟨h.see2 hb (by rwa [h.sym]), h.see2 ha hG⟩

/-- The decision of particle `i` in the contracted configuration `s`. -/
def Gat (G : Node → Node → Option (ZMod 6)) (s : Fin 3 → Node) (i : Fin 3) : Option (ZMod 6) :=
  G (s (i + 1) - s i) (s (i + 2) - s i)

/-- One particle moves to a free node next to it. -/
def St (G : Node → Node → Option (ZMod 6)) (s s' : Fin 3 → Node) : Prop :=
  ∃ i d, Gat G s i = some d ∧ (∀ j, s j ≠ s i + dirVec d) ∧ s' = Function.update s i (s i + dirVec d)

/-- Nobody decides to move. -/
def Quiet (G : Node → Node → Option (ZMod 6)) (s : Fin 3 → Node) : Prop := ∀ i, Gat G s i = none

/-- Two particles do not see each other. -/
def Apart (s : Fin 3 → Node) : Prop := ∃ i j, i ≠ j ∧ ¬ Hex 2 (s j - s i)
instance (s : Fin 3 → Node) : Decidable (Apart s) := by unfold Apart; infer_instance

theorem fin_ne : ∀ i : Fin 3, i + 1 ≠ i ∧ i + 2 ≠ i ∧ i + 1 ≠ i + 2 := by decide
theorem fin_two : ∀ i j : Fin 3, i ≠ j → j = i + 1 ∨ j = i + 2 := by decide

theorem Gat_ne {s : Fin 3 → Node} (hs : Function.Injective s) (i : Fin 3) :
    s (i + 1) - s i ≠ 0 ∧ s (i + 2) - s i ≠ 0 ∧ s (i + 1) - s i ≠ s (i + 2) - s i :=
  ⟨fun h => (fin_ne i).1 (hs (sub_eq_zero.1 h)), fun h => (fin_ne i).2.1 (hs (sub_eq_zero.1 h)),
    fun h => (fin_ne i).2.2 (hs (sub_left_injective h))⟩

theorem Gd.sees (h : Gd G) {s : Fin 3 → Node} (hs : Function.Injective s) {i : Fin 3} (hG : Gat G s i ≠ none)
    (j : Fin 3) : Hex 2 (s j - s i) := by
  obtain ⟨a, b, -⟩ := Gat_ne hs i
  have := h.see a b hG
  by_cases hj : i = j
  · rw [hj, sub_self]; decide
  · rcases fin_two i j hj with rfl | rfl
    · exact this.1
    · exact this.2

theorem Gd.uniq (h : Gd G) {s : Fin 3 → Node} (hs : Function.Injective s) {i j : Fin 3} (hi : Gat G s i ≠ none)
    (hj : Gat G s j ≠ none) : i = j := by
  by_contra hij
  have e : ∀ i : Fin 3, i + 1 + 1 = i + 2 ∧ i + 1 + 2 = i ∧ i + 2 + 1 = i ∧ i + 2 + 2 = i + 1 := by decide
  obtain ⟨e1, e2, e3, e4⟩ := e i
  obtain ⟨a, b, c⟩ := Gat_ne hs i
  rcases fin_two i j hij with rfl | rfl
  · refine hj ?_
    have := h.one _ _ a b c hi
    unfold Gat
    rw [e1, e2, h.sym]
    rwa [neg_sub, sub_sub_sub_cancel_right] at this
  · refine hj ?_
    have := h.one _ _ b a c.symm (by rw [h.sym]; exact hi)
    unfold Gat
    rw [e3, e4]
    rwa [neg_sub, sub_sub_sub_cancel_right] at this

theorem St.inj {s s' : Fin 3 → Node} (hs : Function.Injective s) (h : St G s s') : Function.Injective s' := by
  obtain ⟨i, d, -, h2, rfl⟩ := h
  intro j k hjk
  by_cases hj : j = i <;> by_cases hk : k = i
  · rw [hj, hk]
  · subst hj; rw [Function.update_self, Function.update_of_ne hk] at hjk; exact absurd hjk.symm (h2 k)
  · subst hk; rw [Function.update_self, Function.update_of_ne hj] at hjk; exact absurd hjk (h2 j)
  · rw [Function.update_of_ne hj, Function.update_of_ne hk] at hjk; exact hs hjk

theorem quiet_end {s s' : Fin 3 → Node} (hq : Quiet G s) (h : Relation.ReflTransGen (St G) s s') : s' = s := by
  induction h with
  | refl => rfl
  | tail _ h ih =>
    subst ih
    obtain ⟨i, d, h1, -⟩ := h
    rw [hq i] at h1; cases h1

/-- If two particles do not see each other, only the third one can move, and it stays near them. -/
theorem Gd.apart_bound (h : Gd G) {s s' : Fin 3 → Node} (hs : Function.Injective s) (ha : Apart s)
    (hr : Relation.ReflTransGen (St G) s s') (m : Fin 3) : Hex 5 (s' m - s m) := by
  obtain ⟨i, j, hij, hf⟩ := ha
  have main : Function.Injective s' ∧ s' i = s i ∧ s' j = s j ∧ ∀ l, l ≠ i → l ≠ j →
      s' l = s l ∨ (Hex 2 (s l - s i) ∧ Hex 3 (s' l - s i)) := by
    induction hr with
    | refl => exact ⟨hs, rfl, rfl, fun _ _ _ => Or.inl rfl⟩
    | @tail b c _ hst ih =>
      obtain ⟨i1, i2, i3, i4⟩ := ih
      refine ⟨hst.inj i1, ?_⟩
      obtain ⟨m, d, g1, -, rfl⟩ := hst
      have sees := h.sees i1 (i := m) (by rw [g1]; simp)
      have mi : m ≠ i := by rintro rfl; have := sees j; rw [i2, i3] at this; exact hf this
      have mj : m ≠ j := by
        rintro rfl; have := sees i; rw [i2, i3] at this
        exact hf (by simp only [Hex, Prod.fst_sub, Prod.snd_sub] at *; omega)
      refine ⟨by rw [Function.update_of_ne mi.symm, i2], by rw [Function.update_of_ne mj.symm, i3], fun l li lj => ?_⟩
      have lm : l = m := (by decide : ∀ i j m l : Fin 3, i ≠ j → m ≠ i → m ≠ j → l ≠ i → l ≠ j → l = m)
        i j m l hij mi mj li lj
      subst lm
      rw [Function.update_self]
      have hd := hex_dir d
      have hi := sees i
      rw [i2] at hi
      rcases i4 l li lj with h' | ⟨h1, h2⟩
      · rw [h'] at hi ⊢
        right
        simp only [Hex, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add] at *; omega
      · refine Or.inr ⟨h1, ?_⟩
        simp only [Hex, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add] at *; omega
  obtain ⟨-, h2, h3, h4⟩ := main
  by_cases mi : m = i
  · rw [mi, h2, sub_self]; decide
  by_cases mj : m = j
  · rw [mj, h3, sub_self]; decide
  rcases h4 m mi mj with h' | ⟨h1, h2⟩
  · rw [h', sub_self]; decide
  · simp only [Hex, Prod.fst_sub, Prod.snd_sub] at *; omega

/-! ### Symmetric configurations -/

/-- The view with the fellows `a`, `b` is the view of a fellow up to a rotation, or it is symmetric itself. -/
def Twin (a b : Node) : Prop := b = -a ∨ ∃ r : ZMod 6, (R r a = -a ∧ R r b = b - a) ∨ (R r a = b - a ∧ R r b = -a) ∨
  (R r a = -b ∧ R r b = a - b) ∨ (R r a = a - b ∧ R r b = -b)
instance (a b : Node) : Decidable (Twin a b) := by unfold Twin; infer_instance

theorem Gd.twin (h : Gd G) {a b : Node} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) (ht : Twin a b) : G a b = none := by
  by_contra hG
  have h1 := h.one a b ha hb hab hG
  have h2 := h.one b a hb ha hab.symm (by rwa [h.sym])
  have key : ∀ r, G (R r a) (R r b) ≠ none := fun r hr => by
    rw [h.eqv, Option.map_eq_none_iff] at hr; exact hG hr
  rcases ht with rfl | ⟨r, ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩⟩
  · have e := h.neg a (-a)
    rw [neg_neg, h.sym] at e
    cases hd : G a (-a) with
    | none => exact hG hd
    | some d =>
      rw [hd] at e
      exact absurd (Option.some.inj e) ((by decide : ∀ d : ZMod 6, d ≠ 3 + d) d)
  all_goals have k := key r; rw [e1, e2] at k
  · exact k h1
  · exact k (by rw [h.sym]; exact h1)
  · exact k h2
  · exact k (by rw [h.sym]; exact h2)

/-- Each view is twin to the view of a fellow, or symmetric. -/
def Dead (s : Fin 3 → Node) : Prop := ∀ i : Fin 3, Twin (s (i + 1) - s i) (s (i + 2) - s i)
instance (s : Fin 3 → Node) : Decidable (Dead s) := by unfold Dead; infer_instance

theorem Gd.dead (h : Gd G) {s : Fin 3 → Node} (hs : Function.Injective s) (hd : Dead s) : Quiet G s := fun i =>
  let ⟨a, b, c⟩ := Gat_ne hs i
  h.twin a b c (hd i)

/-! ### The three shapes in which somebody can move and all see each other -/

/-- The three shapes. -/
def can : Fin 3 → Fin 3 → Node :=
  ![![(0, 0), (0, 1), (1, -1)], ![(0, 0), (0, 1), (2, -1)], ![(0, 0), (0, 1), (2, 0)]]

/-- The six orders of the particles. -/
def perms : List (Fin 3 → Fin 3) := [![0, 1, 2], ![0, 2, 1], ![1, 0, 2], ![1, 2, 0], ![2, 0, 1], ![2, 1, 0]]

/-- `s` is `u`, with the particles in the order `p`, turned by `r` and moved by `v`. -/
def Im (v : Node) (r : ZMod 6) (p : Fin 3 → Fin 3) (u s : Fin 3 → Node) : Prop := ∀ i, s i = v + R r (u (p i))
instance (v : Node) (r : ZMod 6) (p : Fin 3 → Fin 3) (u s : Fin 3 → Node) : Decidable (Im v r p u s) := by
  unfold Im; infer_instance

/-- A place: the shape, the rotation and the translation. -/
abbrev Pla := Fin 3 × ZMod 6 × Node

/-- `s` has this place. -/
def At (e : Pla) (s : Fin 3 → Node) : Prop := ∃ p ∈ perms, Im e.2.2 e.2.1 p (can e.1) s

theorem perm_next : ∀ p ∈ perms, ∀ i : Fin 3, (p (i + 1) = p i + 1 ∧ p (i + 2) = p i + 2) ∨
    (p (i + 1) = p i + 2 ∧ p (i + 2) = p i + 1) := by decide
theorem perm_onto : ∀ p ∈ perms, ∀ i : Fin 3, ∃ j, p j = i := by decide
theorem perm_inj : ∀ p ∈ perms, ∀ i j : Fin 3, p i = p j → i = j := by decide
theorem perm_comp : ∀ p ∈ perms, ∀ q ∈ perms, (fun i => p (q i)) ∈ perms := by decide

theorem Im.gat (h : Gd G) {v : Node} {r : ZMod 6} {p : Fin 3 → Fin 3} (hp : p ∈ perms) {u s : Fin 3 → Node}
    (hs : Im v r p u s) (i : Fin 3) : Gat G s i = (Gat G u (p i)).map (r + ·) := by
  have e : ∀ j, s j - s i = R r (u (p j) - u (p i)) := fun j => by rw [hs j, hs i, R_sub]; abel
  unfold Gat
  rw [e, e]
  rcases perm_next p hp i with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a, b]
  · rw [h.eqv]
  · rw [h.sym, h.eqv]

theorem Im.apart {v : Node} {r : ZMod 6} {p : Fin 3 → Fin 3} (hp : p ∈ perms) {u s : Fin 3 → Node}
    (hs : Im v r p u s) (ha : Apart u) : Apart s := by
  obtain ⟨i, j, hij, hf⟩ := ha
  obtain ⟨i', rfl⟩ := perm_onto p hp i
  obtain ⟨j', rfl⟩ := perm_onto p hp j
  refine ⟨i', j', fun e => hij (by rw [e]), fun hx => hf ?_⟩
  have e : R (-r) (s j' - s i') = u (p j') - u (p i') := by
    rw [hs j', hs i', add_sub_add_left_eq_sub, ← R_sub, R_mul, neg_add_cancel, R_zero]
  rw [← e]; exact R_hex hx _

/-- The moves from one of the three shapes to one of them. -/
def ins : Fin 3 → List Pla := ![
  [(0, 3, (1, 0)), (1, 0, (0, 0)), (1, 2, (1, -1)), (2, 1, (1, -1)), (2, 5, (-1, 1))],
  [(0, 0, (0, 0)), (0, 4, (1, 0)), (2, 0, (0, 0)), (2, 2, (2, -1))],
  [(0, 1, (1, 0)), (0, 5, (0, 1)), (1, 0, (0, 0)), (1, 4, (1, 1))]]

/-- The configuration `u` after particle `m` has moved in direction `d`. -/
def upd (u : Fin 3 → Node) (m : Fin 3) (d : ZMod 6) : Fin 3 → Node := Function.update u m (u m + dirVec d)

theorem tbl : ∀ (σ m : Fin 3) (d : ZMod 6), (∃ j, can σ j = can σ m + dirVec d) ∨ Apart (upd (can σ) m d) ∨
    Dead (upd (can σ) m d) ∨ ∃ e ∈ ins σ, ∃ p ∈ perms, Im e.2.2 e.2.1 p (can e.1) (upd (can σ) m d) := by
  decide +kernel

theorem cls : ∀ a1 ∈ Finset.Icc (-2 : ℤ) 2, ∀ a2 ∈ Finset.Icc (-2 : ℤ) 2, ∀ b1 ∈ Finset.Icc (-2 : ℤ) 2,
    ∀ b2 ∈ Finset.Icc (-2 : ℤ) 2, (a1, a2) ≠ ((0, 0) : Node) → (b1, b2) ≠ ((0, 0) : Node) →
    ((a1, a2) : Node) ≠ (b1, b2) → Hex 2 (a1, a2) → Hex 2 (b1, b2) → Hex 2 (b1 - a1, b2 - a2) →
    Dead ![(0, 0), (a1, a2), (b1, b2)] ∨ ∃ m σ r, ∃ p ∈ perms,
      Im (![(0, 0), (a1, a2), (b1, b2)] m) r p (can σ) ![(0, 0), (a1, a2), (b1, b2)] := by
  decide +kernel

theorem can_inj : ∀ σ i j : Fin 3, can σ i = can σ j → i = j := by decide
theorem can_hex : ∀ σ i : Fin 3, Hex 2 (can σ i) := by decide

/-- **Three kinds of configurations.** -/
theorem kinds {s : Fin 3 → Node} (hs : Function.Injective s) : Apart s ∨ Dead s ∨ ∃ e, At e s := by
  by_cases ha : Apart s
  · exact Or.inl ha
  right
  have hx : ∀ i j, Hex 2 (s j - s i) := fun i j => by
    by_cases hij : i = j
    · rw [hij, sub_self]; decide
    · by_contra h; exact ha ⟨i, j, hij, h⟩
  have h1 := hx 0 1
  have h2 := hx 0 2
  have h3 := hx 1 2
  have n1 : s 1 - s 0 ≠ 0 := fun h => absurd (hs (sub_eq_zero.1 h)) (by decide)
  have n2 : s 2 - s 0 ≠ 0 := fun h => absurd (hs (sub_eq_zero.1 h)) (by decide)
  have n3 : s 1 - s 0 ≠ s 2 - s 0 := fun h => absurd (hs (sub_left_injective h)) (by decide)
  have e : ∀ i, ![(0, 0), s 1 - s 0, s 2 - s 0] i = s i - s 0 := fun i => by
    fin_cases i
    · exact (sub_self _).symm
    · rfl
    · rfl
  have k := cls (s 1 - s 0).1 (Finset.mem_Icc.2 h1.1) (s 1 - s 0).2 (Finset.mem_Icc.2 h1.2.1) (s 2 - s 0).1
    (Finset.mem_Icc.2 h2.1) (s 2 - s 0).2 (Finset.mem_Icc.2 h2.2.1) n1 n2 n3 h1 h2
    (by simp only [Hex, Prod.fst_sub, Prod.snd_sub] at *; omega)
  rcases k with k | ⟨m, σ, r, p, hp, k⟩
  · left
    intro i
    have := k i
    change Twin (![(0, 0), s 1 - s 0, s 2 - s 0] (i + 1) - ![(0, 0), s 1 - s 0, s 2 - s 0] i)
      (![(0, 0), s 1 - s 0, s 2 - s 0] (i + 2) - ![(0, 0), s 1 - s 0, s 2 - s 0] i) at this
    rwa [e, e, e, sub_sub_sub_cancel_right, sub_sub_sub_cancel_right] at this
  · right
    refine ⟨(σ, r, s m), p, hp, fun i => ?_⟩
    have := k i
    change ![(0, 0), s 1 - s 0, s 2 - s 0] i = ![(0, 0), s 1 - s 0, s 2 - s 0] m + _ at this
    rw [e, e, sub_add_eq_add_sub, sub_left_inj] at this
    exact this

/-! ### The motion of the places is bounded -/

/-- The next place, if `o` gives the move of each shape. -/
def stp (o : Fin 3 → Option Pla) (e : Pla) : Pla :=
  match o e.1 with
  | none => e
  | some e' => (e'.1, e.2.1 + e'.2.1, e.2.2 + R e.2.1 e'.2.2)

/-- The choices for a shape. -/
def ons (σ : Fin 3) : List (Option Pla) := none :: (ins σ).map some

/-- The place stays near `0` for `n` moves. -/
def walkB (o : Fin 3 → Option Pla) : ℕ → Pla → Bool
  | 0, _ => true
  | n + 1, e => decide (Hex 3 e.2.2) && walkB o n (stp o e)

theorem walk_test : ∀ o0 ∈ ons 0, ∀ o1 ∈ ons 1, ∀ o2 ∈ ons 2, ∀ σ : Fin 3,
    walkB ![o0, o1, o2] 38 (σ, 0, (0, 0)) = true ∧
      (stp ![o0, o1, o2])^[38] (σ, 0, (0, 0)) = (stp ![o0, o1, o2])^[2] (σ, 0, (0, 0)) := by decide +kernel

theorem walkB_sound {o : Fin 3 → Option Pla} : ∀ (n : ℕ) (e : Pla), walkB o n e = true → ∀ m < n,
    Hex 3 ((stp o)^[m] e).2.2 := by
  intro n
  induction n with
  | zero => intro e _ m hm; omega
  | succ n ih =>
    intro e h m hm
    simp only [walkB, Bool.and_eq_true, decide_eq_true_eq] at h
    cases m with
    | zero => exact h.1
    | succ m => rw [Function.iterate_succ_apply]; exact ih _ h.2 m (by omega)

theorem walk {o : Fin 3 → Option Pla} (ho : ∀ σ, o σ ∈ ons σ) (σ : Fin 3) (n : ℕ) :
    Hex 3 ((stp o)^[n] (σ, 0, (0, 0))).2.2 := by
  have eo : ![o 0, o 1, o 2] = o := by funext i; fin_cases i <;> rfl
  obtain ⟨h1, h2⟩ := walk_test _ (ho 0) _ (ho 1) _ (ho 2) σ
  rw [eo] at h1 h2
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hn : n < 38
    · exact walkB_sound 38 _ h1 n hn
    · have := ih (n - 36) (by omega)
      rwa [show n - 36 = (n - 38) + 2 by omega, Function.iterate_add_apply, ← h2, ← Function.iterate_add_apply,
        show n - 38 + 38 = n by omega] at this

/-- A place, turned by `r` and moved by `v`. -/
def turn (r : ZMod 6) (v : Node) (e : Pla) : Pla := (e.1, r + e.2.1, v + R r e.2.2)

theorem stp_turn (o : Fin 3 → Option Pla) (r : ZMod 6) (v : Node) (e : Pla) :
    stp o (turn r v e) = turn r v (stp o e) := by
  unfold stp turn
  dsimp only
  cases o e.1 with
  | none => rfl
  | some e' => simp only [R_add, R_mul, add_assoc]

theorem walk_all {o : Fin 3 → Option Pla} (ho : ∀ σ, o σ ∈ ons σ) (e : Pla) (n : ℕ) :
    Hex 3 (((stp o)^[n] e).2.2 - e.2.2) := by
  have h0 : e = turn e.2.1 e.2.2 (e.1, 0, (0, 0)) := by
    unfold turn
    have : R e.2.1 ((0, 0) : Node) = 0 := R_nil _
    simp only [this, add_zero]
  have h : ∀ n x, (stp o)^[n] (turn e.2.1 e.2.2 x) = turn e.2.1 e.2.2 ((stp o)^[n] x) := by
    intro n
    induction n with
    | zero => intro x; rfl
    | succ n ih => intro x; rw [Function.iterate_succ_apply, stp_turn, ih, ← Function.iterate_succ_apply]
  have h1 : ((stp o)^[n] e).2.2 = e.2.2 + R e.2.1 ((stp o)^[n] (e.1, 0, (0, 0))).2.2 := by
    conv_lhs => rw [h0, h]
    rfl
  rw [h1, add_sub_cancel_left]
  exact R_hex (walk ho _ _) _

/-- The moves that the decision `G` gives. -/
theorem Gd.moves (h : Gd G) (σ : Fin 3) : ∃ o ∈ ons σ, ∀ m d, Gat G (can σ) m = some d →
    (∃ j, can σ j = can σ m + dirVec d) ∨ Apart (upd (can σ) m d) ∨ Dead (upd (can σ) m d) ∨
      ∃ e, o = some e ∧ ∃ p ∈ perms, Im e.2.2 e.2.1 p (can e.1) (upd (can σ) m d) := by
  have hi : Function.Injective (can σ) := fun i j => can_inj σ i j
  by_cases hx : ∃ m d, Gat G (can σ) m = some d
  · obtain ⟨m, d, hg⟩ := hx
    have un : ∀ m' d', Gat G (can σ) m' = some d' → m' = m ∧ d' = d := fun m' d' h' => by
      obtain rfl := h.uniq hi (i := m') (j := m) (by rw [h']; simp) (by rw [hg]; simp)
      exact ⟨rfl, Option.some.inj (h'.symm.trans hg)⟩
    rcases tbl σ m d with t | t | t | ⟨e, he, t⟩
    · exact ⟨none, by simp [ons], fun m' d' h' => by obtain ⟨rfl, rfl⟩ := un m' d' h'; exact Or.inl t⟩
    · exact ⟨none, by simp [ons], fun m' d' h' => by obtain ⟨rfl, rfl⟩ := un m' d' h'; exact Or.inr (Or.inl t)⟩
    · exact ⟨none, by simp [ons], fun m' d' h' => by
        obtain ⟨rfl, rfl⟩ := un m' d' h'; exact Or.inr (Or.inr (Or.inl t))⟩
    · exact ⟨some e, by simp [ons, he], fun m' d' h' => by
        obtain ⟨rfl, rfl⟩ := un m' d' h'; exact Or.inr (Or.inr (Or.inr ⟨e, rfl, t⟩))⟩
  · exact ⟨none, by simp [ons], fun m d h' => absurd ⟨m, d, h'⟩ hx⟩

/-- **In the plane every particle stays within 13 hops of its start.** -/
theorem Gd.bound (h : Gd G) {s s' : Fin 3 → Node} (hs : Function.Injective s)
    (hr : Relation.ReflTransGen (St G) s s') (i : Fin 3) : Hex 13 (s' i - s i) := by
  rcases kinds hs with ha | hd | ⟨e, he⟩
  · have := h.apart_bound hs ha hr i
    simp only [Hex] at *; omega
  · rw [quiet_end (h.dead hs hd) hr, sub_self]; decide
  choose o ho1 ho2 using h.moves
  have near : ∀ {e : Pla} {s : Fin 3 → Node}, At e s → ∀ i, Hex 2 (s i - e.2.2) := by
    rintro e s ⟨p, -, hs⟩ i
    rw [hs i, add_sub_cancel_left]; exact R_hex (can_hex _ _) _
  have main : (∃ n, At ((stp o)^[n] e) s') ∨ ∃ s1, Function.Injective s1 ∧ (∀ i, Hex 6 (s1 i - e.2.2)) ∧
      (Apart s1 ∨ Quiet G s1) ∧ Relation.ReflTransGen (St G) s1 s' := by
    suffices key : Function.Injective s' ∧ ((∃ n, At ((stp o)^[n] e) s') ∨ ∃ s1, Function.Injective s1 ∧
        (∀ i, Hex 6 (s1 i - e.2.2)) ∧ (Apart s1 ∨ Quiet G s1) ∧ Relation.ReflTransGen (St G) s1 s') from key.2
    induction hr with
    | refl => exact ⟨hs, Or.inl ⟨0, he⟩⟩
    | @tail b c _ hst ih =>
      obtain ⟨i1, ih⟩ := ih
      have hc := hst.inj i1
      refine ⟨hc, ?_⟩
      rcases ih with ⟨n, hn⟩ | ⟨s1, a1, a2, a3, a4⟩
      swap
      · exact Or.inr ⟨s1, a1, a2, a3, a4.tail hst⟩
      have hw := walk_all ho1 e n
      have hnear := near hn
      generalize hE : (stp o)^[n] e = E at hn hw hnear
      obtain ⟨p, hp, hb⟩ := hn
      obtain ⟨m, d, g1, g2, rfl⟩ := hst
      have g3 := Im.gat h hp hb m
      rw [g1] at g3
      obtain ⟨d', g4, g5⟩ := Option.map_eq_some_iff.1 g3.symm
      have hstep : b m + dirVec d = E.2.2 + R E.2.1 (can E.1 (p m) + dirVec d') := by
        rw [hb m, R_add, R_dir, ← g5, add_assoc]
      have hc' : Im E.2.2 E.2.1 p (upd (can E.1) (p m) d') (Function.update b m (b m + dirVec d)) := by
        intro k
        unfold upd
        by_cases hk : k = m
        · subst hk; rw [Function.update_self, Function.update_self, hstep]
        · rw [Function.update_of_ne hk, Function.update_of_ne fun e => hk (perm_inj p hp _ _ e), hb k]
      have close : ∀ i, Hex 6 (Function.update b m (b m + dirVec d) i - e.2.2) := by
        intro i
        by_cases hk : i = m
        · subst hk
          rw [Function.update_self]
          have h1 := hnear i
          have h2 := hex_dir d
          simp only [Hex, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add] at *; omega
        · rw [Function.update_of_ne hk]
          have h1 := hnear i
          simp only [Hex, Prod.fst_sub, Prod.snd_sub] at *; omega
      rcases ho2 E.1 (p m) d' g4 with ⟨j, t⟩ | t | t | ⟨e', t1, q, hq, t2⟩
      · obtain ⟨j', rfl⟩ := perm_onto p hp j
        exact absurd (by rw [hstep, ← t, hb j']) (g2 j')
      · exact Or.inr ⟨_, hc, close, Or.inl (Im.apart hp hc' t), .refl⟩
      · refine Or.inr ⟨_, hc, close, Or.inr fun k => ?_, .refl⟩
        have hu : Function.Injective (upd (can E.1) (p m) d') := fun a b hab => by
          obtain ⟨a', rfl⟩ := perm_onto p hp a
          obtain ⟨b', rfl⟩ := perm_onto p hp b
          exact congrArg p (hc (by rw [hc' a', hc' b', hab]))
        rw [Im.gat h hp hc' k, h.dead hu t, Option.map_none]
      · refine Or.inl ⟨n + 1, ?_⟩
        rw [Function.iterate_succ_apply', hE]
        unfold stp
        rw [t1]
        refine ⟨_, perm_comp q hq p hp, fun k => ?_⟩
        rw [hc' k, t2 (p k), R_add, R_mul, add_assoc]
  have h0 := near he i
  rcases main with ⟨n, hn⟩ | ⟨s1, a1, a2, a3, a4⟩
  · have h1 := near hn i
    have h2 := walk_all ho1 e n
    simp only [Hex, Prod.fst_sub, Prod.snd_sub] at *; omega
  · have h1 := a2 i
    have h2 : Hex 5 (s' i - s1 i) := by
      rcases a3 with a3 | a3
      · exact h.apart_bound a1 a3 a4 i
      · rw [quiet_end a3 a4, sub_self]; decide
    simp only [Hex, Prod.fst_sub, Prod.snd_sub] at *; omega

end Plane

/-! ## The motion in a region, for every order of the turns -/

section Region
variable {rule : View 1 → Option (Fin 1) × Silbot.Action}

/-- **The motion in the region `H` if the particles have their turns in the order `τ`**: any sequence, fair or not.
There is no black hole. -/
def tflow (rule : View 1 → Option (Fin 1) × Silbot.Action) (K : Fin 3 → ZMod 6) (H : Node → Prop) [DecidablePred H]
    (τ : ℕ → Fin 3) (c : Cf) : ℕ → Cf
  | 0 => c
  | t + 1 => ract rule K H (tflow rule K H τ c t) (τ t)

/-- The nodes of the particles. -/
def hd (c : Cf) : Fin 3 → Node := fun i => (c i).head

variable {K : Fin 3 → ZMod 6} {H : Node → Prop} [DecidablePred H]

theorem rflow_eq (c : Cf) (t : ℕ) : rflow rule K H c t = tflow rule K H tn c t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [rflow, tflow, ih]

/-- If all nodes within two hops are in the region, the decision is the one in the plane. -/
theorem rdec_deep (c : Cf) (i : Fin 3) (hd : ∀ y, Hex 2 y → H ((c i).head + y)) :
    rdec rule K H (emb c) i (c i) = rdec rule K Un (emb c) i (c i) := by
  have e : ((full (emb c)).shape i).head = (c i).head := rfl
  have hc : ∀ y, Hex 2 y → ∀ o, rcell H (emb c) (c i).head o ((c i).head + y) =
      rcell Un (emb c) (c i).head o ((c i).head + y) := fun y hy o => by
    simp [rcell, hd y hy, Un]
  have h1 : ∀ d, Hex 2 (dirVec d) := fun d => by have := hex_dir d; simp only [Hex] at *; omega
  have hv : ∀ o, rview H (emb c) i o = rview Un (emb c) i o := fun o => by
    unfold rview
    rw [e]
    simp only [View.mk.injEq]
    refine ⟨funext fun d => hc _ (h1 _) o, funext fun d => funext fun f => ?_, trivial⟩
    rw [add_assoc]; exact hc _ (hex_plus (hex_dir _) (hex_dir _)) o
  unfold rdec
  rw [hv]
  congr 1
  cases (rule (rview Un (emb c) i ⟨K i, false⟩)).2 with
  | stay => rfl
  | expand d => simp only [aim, clip, hd _ (h1 _), Un]

/-- What holds along the motion of a rule of the class. The last field remembers why a particle is expanded. -/
structure Inv (rule : View 1 → Option (Fin 1) × Silbot.Action) (H : Node → Prop) (c : Cf) : Prop where
  inj : Function.Injective (hd c)
  mem : ∀ i, H (c i).head
  val : ∀ i, Val (c i)
  tl : ∀ i w, (c i).tail = some w → H w
  ex : ∀ i j, (c i).tail ≠ none → (c j).tail ≠ none → i = j
  deep : ∀ i w, (c i).tail = some w → (∀ y, Hex 2 y → H ((c i).head + y)) →
    ∃ d, Gat (G rule) (hd c) i = some d ∧ w = (c i).head + dirVec d

omit [DecidablePred H] in
theorem inv_con {s : Fin 3 → Node} (hs : Function.Injective s) (hm : ∀ i, H (s i)) : Inv rule H (con s) :=
  { inj := hs
    mem := hm
    val := fun _ _ h => (Option.some_ne_none _ h.symm).elim
    tl := fun _ _ h => (Option.some_ne_none _ h.symm).elim
    ex := fun _ _ h => absurd rfl h
    deep := fun _ _ h => (Option.some_ne_none _ h.symm).elim }

/-- One turn: nobody changes the node, or the expanded particle enters the free node `w`; in the deep part this is
a move of the plane. -/
theorem Inv.turn (hf : Free rule) (ho : OneEnabled rule) {c : Cf} (h : Inv rule H c) (i : Fin 3) :
    Inv rule H (ract rule K H c i) ∧ (hd (ract rule K H c i) = hd c ∨ ∃ w e, w = (c i).head + dirVec e ∧
      hd (ract rule K H c i) = Function.update (hd c) i w ∧
      ((∀ y, Hex 2 y → H ((c i).head + y)) → St (G rule) (hd c) (hd (ract rule K H c i)) ∧
        ∀ j, Hex 2 ((c j).head - (c i).head))) := by
  have hone := ho H K c h.inj h.mem h.val h.tl h.ex
  have same : ract rule K H c i = c →
      Inv rule H (ract rule K H c i) ∧ (hd (ract rule K H c i) = hd c ∨ ∃ w e, w = (c i).head + dirVec e ∧
      hd (ract rule K H c i) = Function.update (hd c) i w ∧
      ((∀ y, Hex 2 y → H ((c i).head + y)) → St (G rule) (hd c) (hd (ract rule K H c i)) ∧
        ∀ j, Hex 2 ((c j).head - (c i).head))) := fun e => by rw [e]; exact ⟨h, Or.inl rfl⟩
  cases ht : (c i).tail with
  | none =>
    cases hdec : rdec rule K H (emb c) i (c i) with
    | stay =>
      refine same ?_
      unfold ract mv
      rw [hdec, ht]
      exact Function.update_eq_self i c
    | toward w =>
      have hw : H w ∧ ∃ e, w = (c i).head + dirVec e := by
        unfold rdec at hdec
        rw [ite_eq_left ht] at hdec
        cases ha : (rule (rview H (emb c) i ⟨K i, false⟩)).2 with
        | stay => rw [ha] at hdec; cases hdec
        | expand d =>
          rw [ha] at hdec
          simp only [aim, clip] at hdec
          split_ifs at hdec with hH
          cases hdec
          exact ⟨hH, _, rfl⟩
      have pi : Pend rule K H c i := Or.inr (by rw [hdec]; simp)
      have others : ∀ j, (c j).tail = none := fun j => by
        by_contra hj
        have := hone i j pi (Or.inl hj)
        rw [← this] at hj; exact hj ht
      by_cases hg : (∃ d, w = (c i).head + dirVec d) ∧ ¬ Edg (emb c) (c i).head w
      swap
      · refine same ?_
        unfold ract mv
        rw [hdec, ht]
        dsimp only
        rw [ite_eq_right hg]
        exact Function.update_eq_self i c
      have hr : ract rule K H c i = Function.update c i ⟨(c i).head, some w⟩ := by
        unfold ract mv
        rw [hdec, ht]
        dsimp only
        rw [ite_eq_left hg]
      have hh : hd (ract rule K H c i) = hd c := by
        rw [hr]; funext j
        unfold hd
        by_cases hj : j = i
        · subst hj; rw [Function.update_self]
        · rw [Function.update_of_ne hj]
      have hsh : ∀ j x, (ract rule K H c i j).tail = some x → j = i ∧ x = w := fun j x hx => by
        rw [hr] at hx
        by_cases hj : j = i
        · subst hj; rw [Function.update_self] at hx; exact ⟨rfl, (Option.some.inj hx).symm⟩
        · rw [Function.update_of_ne hj, others j] at hx; cases hx
      have hj' : ∀ j, (ract rule K H c i j).head = (c j).head := fun j => congrFun hh j
      refine ⟨⟨by rw [hh]; exact h.inj, fun j => by rw [hj']; exact h.mem j, fun j x hx => ?_, fun j x hx => ?_,
        fun j l hj hl => ?_, fun j x hx hdp => ?_⟩, Or.inl hh⟩
      · obtain ⟨rfl, rfl⟩ := hsh j x hx
        rw [hj']; exact hw.2
      · obtain ⟨rfl, rfl⟩ := hsh j x hx
        exact hw.1
      · obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.1 hj
        obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 hl
        rw [(hsh j x hx).1, (hsh l y hy).1]
      · obtain ⟨rfl, rfl⟩ := hsh j x hx
        rw [hj'] at hdp ⊢
        rw [hh]
        have hc : c = con (hd c) := funext fun m => by
          have := others m
          unfold con hd
          generalize c m = S at this
          obtain ⟨a, b⟩ := S
          cases this; rfl
        have h1 := rdec_deep (rule := rule) (K := K) c j hdp
        rw [hdec, hc] at h1
        have h2 := dec_con hf K (hd c) (i := j) (j := j + 1) (l := j + 2)
          ⟨(fin_ne j).1.symm, (fin_ne j).2.1.symm, (fin_ne j).2.2⟩
        rw [← h1] at h2
        unfold Gat
        cases h3 : G rule (hd c (j + 1) - hd c j) (hd c (j + 2) - hd c j) with
        | none => rw [h3] at h2; cases h2
        | some d => rw [h3] at h2; exact ⟨d, rfl, Silbot.Decision.toward.inj h2⟩
  | some w =>
    by_cases hocc : Occ (emb c) w
    · refine same ?_
      unfold ract mv
      rw [ht]
      dsimp only
      rw [ite_eq_left hocc]
      exact Function.update_eq_self i c
    have hr : ract rule K H c i = Function.update c i ⟨w, none⟩ := by
      unfold ract mv
      rw [ht]
      dsimp only
      rw [ite_eq_right hocc]
    have hfree : ∀ j, hd c j ≠ w := fun j e => hocc ⟨j, by rw [← e]; rfl⟩
    have others : ∀ j, j ≠ i → (c j).tail = none := fun j hj => by
      by_contra hn
      exact hj (h.ex j i hn (by rw [ht]; simp))
    have hh : hd (ract rule K H c i) = Function.update (hd c) i w := by
      rw [hr]; funext j
      unfold hd
      by_cases hj : j = i
      · subst hj; rw [Function.update_self, Function.update_self]
      · rw [Function.update_of_ne hj, Function.update_of_ne hj]
    have hno : ∀ j, (ract rule K H c i j).tail = none := fun j => by
      rw [hr]
      by_cases hj : j = i
      · subst hj; rw [Function.update_self]
      · rw [Function.update_of_ne hj]; exact others j hj
    obtain ⟨e, he⟩ := h.val i w ht
    refine ⟨⟨?_, fun j => ?_, fun j x hx => ?_, fun j x hx => ?_, fun j _ hj => absurd (hno j) hj, fun j x hx => ?_⟩,
      Or.inr ⟨w, e, he, hh, fun hdp => ?_⟩⟩
    · rw [hh]
      intro j l hjl
      by_cases hj : j = i <;> by_cases hl : l = i
      · rw [hj, hl]
      · subst hj; rw [Function.update_self, Function.update_of_ne hl] at hjl; exact absurd hjl.symm (hfree l)
      · subst hl; rw [Function.update_self, Function.update_of_ne hj] at hjl; exact absurd hjl (hfree j)
      · rw [Function.update_of_ne hj, Function.update_of_ne hl] at hjl; exact h.inj hjl
    · rw [hr]
      by_cases hj : j = i
      · subst hj; rw [Function.update_self]; exact h.tl j w ht
      · rw [Function.update_of_ne hj]; exact h.mem j
    · rw [hno j] at hx; cases hx
    · rw [hno j] at hx; cases hx
    · rw [hno j] at hx; cases hx
    · obtain ⟨d, g1, g2⟩ := h.deep i w ht hdp
      refine ⟨⟨i, d, g1, fun j => ?_, ?_⟩, fun j => (gd_of hf ho).sees h.inj (by rw [g1]; simp) j⟩
      · have := hfree j; rw [g2] at this; exact this
      · rw [hh, g2]; rfl

theorem inv_all (hf : Free rule) (ho : OneEnabled rule) (τ : ℕ → Fin 3) {c : Cf} (h : Inv rule H c) (t : ℕ) :
    Inv rule H (tflow rule K H τ c t) := by
  induction t with
  | zero => exact h
  | succ t ih => exact (ih.turn hf ho (τ t)).1

end Region

end OneColourSchedules

open OneColourSchedules OneColourSweep OneColourReturn OneColourMotions OneColourProximity OneColourSide Fresh in
/-- **A rule of the class never enters a node that is far from the boundary and from the start.** The rule does not
use the compass, and at most one particle is enabled in each configuration. Let `H` be any region (an area, a strip, the
plane) and `x` a node such that all nodes within 19 hops are in `H`. If all three particles start at more than 16 hops
from `x`, then nobody ever enters `x`: for all rotations, and whatever the order `τ` of the turns. -/
theorem oneColourSchedules_never_enters (rule : View 1 → Option (Fin 1) × Silbot.Action) (hf : Free rule)
    (ho : OneEnabled rule) (H : Node → Prop) [DecidablePred H] {x : Node}
    (hx : ∀ y, OneColourFixed.Hex 19 y → H (x + y)) {s : Fin 3 → Node} (hs : Function.Injective s) (hm : ∀ i, H (s i))
    (hfar : ∀ i, ¬ OneColourFixed.Hex 16 (s i - x)) (K : Fin 3 → ZMod 6) (τ : ℕ → Fin 3) (t : ℕ) (i : Fin 3) :
    (tflow rule K H τ (con s) t i).head ≠ x := by
  intro hti
  have hex : ∃ t, ∃ i, (tflow rule K H τ (con s) t i).head = x := ⟨t, i, hti⟩
  classical
  obtain ⟨i, hi⟩ := Nat.find_spec hex
  have hmin := fun m (h : m < Nat.find hex) => Nat.find_min hex h
  generalize Nat.find hex = T at hi hmin
  have hinv := fun t => inv_all (K := K) hf ho τ (inv_con (rule := rule) hs hm) t
  have hg := gd_of hf ho
  cases T with
  | zero =>
    refine hfar i ?_
    have : s i = x := hi
    rw [this, sub_self]; decide
  | succ m =>
    have deep : ∀ p, OneColourFixed.Hex 17 (p - x) → ∀ y, OneColourFixed.Hex 2 y → H (p + y) := fun p hp y hy => by
      rw [show p + y = x + (p - x + y) by abel]
      refine hx _ ?_
      have := hex_plus hp hy
      norm_num at this; exact this
    have hlast : ∀ j, OneColourFixed.Hex 3 (hd (tflow rule K H τ (con s) m) j - x) := by
      rcases ((hinv m).turn (K := K) hf ho (τ m)).2 with h | ⟨w, e, h1, h2, h3⟩
      · exact absurd ⟨i, (congrFun h i).symm.trans hi⟩ (hmin m (Nat.lt_succ_self m))
      · have hw : i = τ m := by
          by_contra hne
          have := congrFun h2 i
          rw [Function.update_of_ne hne] at this
          exact hmin m (Nat.lt_succ_self m) ⟨i, this.symm.trans hi⟩
        have hxw : x = w := by
          have := congrFun h2 i
          rw [hw, Function.update_self] at this
          rw [← this, ← hw]; exact hi.symm.trans (by rw [hw]; rfl)
        have hd1 := hex_dir e
        have h4 := (h3 (deep _ (by
          rw [hxw, h1]
          simp only [OneColourFixed.Hex, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add] at *; omega))).2
        intro j
        have h5 := h4 j
        unfold hd
        rw [hxw, h1]
        simp only [OneColourFixed.Hex, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add] at *; omega
    have back : ∀ k ≤ m, Relation.ReflTransGen (St (G rule)) (hd (tflow rule K H τ (con s) (m - k)))
        (hd (tflow rule K H τ (con s) m)) := by
      intro k
      induction k with
      | zero => intro _; exact .refl
      | succ k ih =>
        intro hk
        have ih := ih (by omega)
        have hn : m - k = (m - (k + 1)) + 1 := by omega
        rcases ((hinv (m - (k + 1))).turn (K := K) hf ho (τ (m - (k + 1)))).2 with h | ⟨w, e, h1, h2, h3⟩
        · rw [hn] at ih
          change Relation.ReflTransGen _ (hd (ract rule K H _ _)) _ at ih
          rwa [h] at ih
        · have hst := fun h => (h3 (deep _ h)).1
          change _ → St _ _ (hd (tflow rule K H τ (con s) (m - (k + 1) + 1))) at hst
          rw [← hn] at hst
          refine Relation.ReflTransGen.head (hst ?_) ih
          have b1 := hg.bound (hinv (m - k)).inj ih (τ (m - (k + 1)))
          have b2 := hlast (τ (m - (k + 1)))
          have b3 : hd (tflow rule K H τ (con s) (m - k)) (τ (m - (k + 1))) = w := by
            rw [hn]
            have := congrFun h2 (τ (m - (k + 1)))
            rw [Function.update_self] at this
            exact this
          have b4 := hex_dir e
          rw [b3, h1] at b1
          simp only [OneColourFixed.Hex, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add] at *; omega
    have b := back m le_rfl
    rw [Nat.sub_self] at b
    have b1 := hg.bound hs b i
    have b2 := hlast i
    refine hfar i ?_
    simp only [OneColourFixed.Hex, Prod.fst_sub, Prod.snd_sub] at *; omega

namespace OneColourSchedules
open OneColourFixed (Hex)
open OneColourSide OneColourNear

theorem hgt_hex {n : ℤ} {v : Node} (h : Hex n v) (j : ZMod 6) : -n ≤ hgt j v ∧ hgt j v ≤ n := by
  have key : ∀ j, sd j = (1, 0) ∨ sd j = (0, 1) ∨ sd j = (-1, 0) ∨ sd j = (0, -1) ∨ sd j = (1, 1) ∨
      sd j = (-1, -1) := by decide
  rcases key j with e | e | e | e | e | e <;> simp only [hgt, ht, e, Hex] at * <;> omega

theorem hgt_plus (j : ZMod 6) (v w : Node) : hgt j (v + w) = hgt j v + hgt j w := by
  simp only [hgt, ht, Prod.fst_add, Prod.snd_add]; ring

end OneColourSchedules

open OneColourSchedules OneColourSweep OneColourReturn OneColourMotions OneColourProximity OneColourSide Fresh
  OneColourNear in
/-- **No rule of the class sweeps a strip of width at least 38 and enters every node ahead**, from any start on three
nodes, for any rotations and any order of the turns: on both sides, arbitrarily far along the strip, there are nodes
that nobody enters. -/
theorem oneColourSchedules_strip (rule : View 1 → Option (Fin 1) × Silbot.Action) (hf : Free rule)
    (ho : OneEnabled rule) {j k : ZMod 6} (hk : Skew j k) {W : ℤ} (hW : 38 ≤ W) {s : Fin 3 → Node}
    (hs : Function.Injective s) (hm : ∀ i, Strip j W (s i)) (n : ℤ) :
    ∃ x, Strip j W x ∧ n ≤ hgt k x ∧ ∀ (K : Fin 3 → ZMod 6) (τ : ℕ → Fin 3) (t : ℕ) (i : Fin 3),
      (tflow rule K (Strip j W) τ (con s) t i).head ≠ x := by
  obtain ⟨x, h1, h2⟩ := node hk (-19)
    (max n (max (hgt k (s 0)) (max (hgt k (s 1)) (hgt k (s 2))) + 17))
  refine ⟨x, ⟨by omega, by omega⟩, by omega, fun K τ t i => ?_⟩
  refine oneColourSchedules_never_enters rule hf ho (Strip j W) (fun y hy => ?_) hs hm (fun m hm => ?_) K τ t i
  · have := hgt_hex hy j
    unfold Strip
    rw [hgt_plus]; omega
  · have h3 := (hgt_hex hm k).1
    have h4 : hgt k (s m) = hgt k (s m - x) + hgt k x := by rw [← hgt_plus, sub_add_cancel]
    have h5 : hgt k (s m) ≤ max (hgt k (s 0)) (max (hgt k (s 1)) (hgt k (s 2))) := by
      fin_cases m
      · exact le_max_left _ _
      · exact (le_max_left _ _).trans (le_max_right _ _)
      · exact (le_max_right _ _).trans (le_max_right _ _)
    omega

open OneColourSchedules OneColourSweep OneColourReturn OneColourMotions OneColourProximity OneColourSide Fresh
  OneColourNear in
/-- The same in the round robin, in the words of `oneColourSmallStep_sweeps`: no rule of the class does for one width
`W ≥ 38` what `snake` does for all of them. -/
theorem oneColourSchedules_round_robin (rule : View 1 → Option (Fin 1) × Silbot.Action) (hf : Free rule)
    (ho : OneEnabled rule) {W : ℤ} (hW : 38 ≤ W) (K : Fin 3 → ZMod 6) {s : Fin 3 → Node} (hs : Start s)
    (hm : ∀ i, Strip 2 W (s i)) (e : ℤ) (he : e ≠ 0) (n : ℤ) :
    ¬ ∀ x, Strip 2 W x → n ≤ e * x.1 → ∃ t i, (rflow rule K (Strip 2 W) (con s) t i).head = x := by
  intro h
  obtain ⟨k, hk, hs'⟩ : ∃ k : ZMod 6, Skew 2 k ∧ ∀ x : Node, |n| ≤ hgt k x → n ≤ e * x.1 := by
    have e0 : sd 0 = (1, 0) := by decide
    have e3 : sd 3 = (-1, 0) := by decide
    rcases lt_or_gt_of_ne he with h0 | h0
    · refine ⟨3, ⟨by decide, by decide⟩, fun x hx => ?_⟩
      simp only [hgt, ht, e3] at hx
      have := le_abs_self n
      nlinarith [abs_nonneg n]
    · refine ⟨0, ⟨by decide, by decide⟩, fun x hx => ?_⟩
      simp only [hgt, ht, e0] at hx
      have := le_abs_self n
      nlinarith [abs_nonneg n]
  obtain ⟨x, h1, h2, h3⟩ := oneColourSchedules_strip rule hf ho hk hW hs.distinct hm |n|
  obtain ⟨t, i, hti⟩ := h x h1 (hs' x h2)
  rw [rflow_eq] at hti
  exact h3 K tn t i hti

/-! ## `snake`: two enabled particles, and a schedule under which it fails -/

namespace OneColourSchedules
open OneColourMotions OneColourProximity OneColourSide OneColourSmallStep Fresh

theorem snake_free : Free snake := fun _ _ f i S K K' => rdec_free K K' f i S

section Look
variable (A : Area) (s : Config 1)

theorem isC_look (u : Node) (o o' : LocalOrientation) (x : Node) : isC (cell A s u o x) = isC (cell A s u o' x) := by
  unfold cell
  split_ifs <;> first
    | rfl
    | cases s.at x with
      | none => rfl
      | some l => dsimp only; cases (s.shape l).tail <;> rfl

theorem isB_look (u : Node) (o o' : LocalOrientation) (x : Node) : isB (cell A s u o x) = isB (cell A s u o' x) := by
  unfold cell
  split_ifs <;> first
    | rfl
    | cases s.at x with
      | none => rfl
      | some l => dsimp only; cases (s.shape l).tail <;> rfl

theorem tells_look (i : Fin 3) (k a : ZMod 6) :
    tells (look A s i ⟨k, false⟩) a = tells (look A s i ⟨0, false⟩) (k + a) := by
  have g : ∀ k d : ZMod 6, (⟨k, false⟩ : LocalOrientation).toGlobal d = k + d := fun _ _ => rfl
  have e1 : ∀ d p : ZMod 6, k + (a - d + p) = 0 + (k + a - d + p) := fun _ _ => by ring
  have c1 := fun x => isC_look A s (s.shape i).head ⟨k, false⟩ ⟨0, false⟩ x
  have c2 := fun x => isB_look A s (s.shape i).head ⟨k, false⟩ ⟨0, false⟩ x
  unfold tells fits
  simp only [look, g, e1, c1, c2]

theorem pick_look (i : Fin 3) (k : ZMod 6) :
    (pick (look A s i ⟨k, false⟩)).map (k + ·) = pick (look A s i ⟨0, false⟩) := by
  refine Option.ext fun a => ?_
  rw [Option.map_eq_some_iff]
  constructor
  · rintro ⟨b, hb, rfl⟩
    rw [pick_some] at hb ⊢
    refine ⟨by rw [← tells_look]; exact hb.1, fun c hc => ?_⟩
    have := hb.2 (c - k) (by rw [tells_look, add_sub_cancel]; exact hc)
    rw [← this, add_sub_cancel]
  · intro ha
    refine ⟨a - k, ?_, add_sub_cancel k a⟩
    rw [pick_some] at ha ⊢
    refine ⟨by rw [tells_look, add_sub_cancel]; exact ha.1, fun c hc => ?_⟩
    rw [tells_look] at hc
    rw [← ha.2 _ hc, add_sub_cancel_left]

end Look

/-- `snake` does not use the compass, in the words of `OneColourFixed.lean`. -/
theorem snake_noCompass (out : View 1 → Finset (List (ZMod 6))) : OneColourFixed.NoCompass (alg snake out) := by
  intro A s i ρ ρ'
  have key : ∀ k, resolve A (s.shape i) ⟨k, false⟩ (snake (look A s i ⟨k, false⟩)).2 =
      match pick (look A s i ⟨0, false⟩) with
      | none => .stay
      | some a => if A.Has ((s.shape i).head + dirVec a) then .toward ((s.shape i).head + dirVec a) else .stay := by
    intro k
    rw [← pick_look A s i k]
    unfold snake
    cases pick (look A s i ⟨k, false⟩) <;> rfl
  have h1 : ∀ k, decision (alg snake out) A s i ⟨k, false⟩ =
      if (s.shape i).tail = none then (none, resolve A (s.shape i) ⟨k, false⟩ (snake (look A s i ⟨k, false⟩)).2)
      else (none, .stay) := fun _ => rfl
  rw [h1, h1, key, key]

/-! ## A rule of the class that moves -/

/-- The fellows are two steps away, in the directions `a` and `a + 2`. -/
def wide (v : View 1) (a : ZMod 6) : Bool := isC (v.far a a) && isC (v.far (a + 2) (a + 2))

/-- The direction for which this holds, if there is exactly one. -/
def only (T : ZMod 6 → Bool) : Option (ZMod 6) :=
  dirs.find? fun a => T a && dirs.all fun b => !T b || decide (b = a)

/-- **The rule** (ours): the particle between two fellows that are two steps away, in the directions `a` and `a + 2`,
expands between them. Nobody else moves. -/
def pivot (v : View 1) : Option (Fin 1) × Silbot.Action :=
  (none, match only (wide v) with
    | none => .stay
    | some a => .expand (a + 1))

theorem only_some {T : ZMod 6 → Bool} {a : ZMod 6} : only T = some a ↔ T a = true ∧ ∀ b, T b = true → b = a := by
  have key : ∀ a, (T a && dirs.all fun b => !T b || decide (b = a)) = true ↔
      T a = true ∧ ∀ b, T b = true → b = a := fun a => by
    simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq]
    refine and_congr_right fun _ => ⟨fun h b hb => ?_, fun h b _ => ?_⟩
    · rcases h b (all_dirs b) with h' | h'
      · rw [hb] at h'; cases h'
      · exact h'
    · cases hb : T b with
      | false => exact Or.inl rfl
      | true => exact Or.inr (h b hb)
  constructor
  · intro h
    have h' := List.find?_some h
    exact (key a).1 h'
  · intro h
    unfold only
    cases hf : dirs.find? fun a => T a && dirs.all fun b => !T b || decide (b = a) with
    | none => exact absurd ((key a).2 h) (List.find?_eq_none.1 hf a (all_dirs a))
    | some b =>
      have h' := List.find?_some hf
      rw [h.2 b ((key b).1 h').1]

theorem only_shift {T T' : ZMod 6 → Bool} {k : ZMod 6} (h : ∀ a, T a = T' (k + a)) :
    (only T).map (k + ·) = only T' := by
  refine Option.ext fun a => ?_
  rw [Option.map_eq_some_iff]
  constructor
  · rintro ⟨b, hb, rfl⟩
    rw [only_some] at hb ⊢
    refine ⟨by rw [← h]; exact hb.1, fun c hc => ?_⟩
    rw [← hb.2 (c - k) (by rw [h, add_sub_cancel]; exact hc), add_sub_cancel]
  · intro ha
    refine ⟨a - k, ?_, add_sub_cancel k a⟩
    rw [only_some] at ha ⊢
    refine ⟨by rw [h, add_sub_cancel]; exact ha.1, fun c hc => ?_⟩
    rw [h] at hc
    rw [← ha.2 _ hc, add_sub_cancel_left]

theorem pivot_free : Free pivot := by
  intro H _ f i S K K'
  have g : ∀ k d : ZMod 6, (⟨k, false⟩ : LocalOrientation).toGlobal d = k + d := fun _ _ => rfl
  have hw : ∀ k a, wide (rview H f i ⟨k, false⟩) a = wide (rview H f i ⟨0, false⟩) (k + a) := fun k a => by
    have c := fun x => isC_free (H := H) f ((full f).shape i).head ⟨k, false⟩ ⟨0, false⟩ x
    unfold wide
    simp only [rview, g, c, zero_add, add_assoc]
  have key : ∀ k, aim S.head k (pivot (rview H f i ⟨k, false⟩)).2 =
      match only (wide (rview H f i ⟨0, false⟩)) with
      | none => .stay
      | some a => .toward (S.head + dirVec (a + 1)) := fun k => by
    rw [← only_shift (hw k)]
    unfold pivot
    cases only (wide (rview H f i ⟨k, false⟩)) with
    | none => rfl
    | some a => simp only [aim, g, Option.map_some, add_assoc]
  unfold rdec
  rw [key, key]

/-- If the rule makes a particle move, the fellows are contracted and two steps away. -/
theorem pivot_sees {H : Node → Prop} [DecidablePred H] {K : Fin 3 → ZMod 6} {c : Cf} {i : Fin 3}
    (h : rdec pivot K H (emb c) i (c i) ≠ .stay) : ∃ a : ZMod 6,
      (∃ m, (c m).head = (c i).head + dirVec a + dirVec a ∧ (c m).tail = none) ∧
      ∃ m, (c m).head = (c i).head + dirVec (a + 2) + dirVec (a + 2) ∧ (c m).tail = none := by
  rw [pivot_free H (emb c) i (c i) K (fun _ => 0)] at h
  have hc : ∀ u o x, isC (rcell H (emb c) u o x) = true → ∃ m, (c m).head = x ∧ (c m).tail = none := by
    intro u o x hx
    unfold rcell pcell at hx
    by_cases hH : H x
    swap
    · rw [ite_eq_left hH] at hx; exact absurd hx (by decide)
    rw [ite_eq_right (not_not.2 hH)] at hx
    by_cases hu : x = u
    · rw [ite_eq_left hu] at hx; exact absurd hx (by decide)
    · rw [ite_eq_right hu] at hx
      cases hat : (full (emb c)).at x with
      | none => rw [hat] at hx; exact absurd hx (by simp [isC])
      | some m =>
        rw [hat] at hx
        refine ⟨m, ?_, ?_⟩
        · have := List.find?_some hat
          simp only [Bool.and_eq_true, decide_eq_true_eq] at this
          exact this.2
        · cases ht : ((full (emb c)).shape m).tail with
          | none => exact ht
          | some y => dsimp only at hx; rw [ht] at hx; exact absurd hx (by simp [isC])
  unfold rdec at h
  split_ifs at h with ht
  · unfold pivot at h
    cases ho : only (wide (rview H (emb c) i ⟨0, false⟩)) with
    | none => rw [ho] at h; exact absurd rfl h
    | some a =>
      have hw := (only_some.1 ho).1
      unfold wide at hw
      rw [Bool.and_eq_true] at hw
      have g : ∀ d : ZMod 6, (⟨0, false⟩ : LocalOrientation).toGlobal d = d := fun d => zero_add d
      have h1 := hc _ _ _ hw.1
      have h2 := hc _ _ _ hw.2
      simp only [g] at h1 h2
      exact ⟨a, h1, h2⟩
  · exact absurd rfl h

theorem pivot_one : OneEnabled pivot := by
  intro H _ K c hinj _ _ _ hex i j hi hj
  by_contra hij
  have two : ∀ {i a}, (∃ m, (c m).head = (c i).head + dirVec a + dirVec a ∧ (c m).tail = none) →
      (∃ m, (c m).head = (c i).head + dirVec (a + 2) + dirVec (a + 2) ∧ (c m).tail = none) →
      ∀ l, l ≠ i → (c l).tail = none ∧ ((c l).head - (c i).head = dirVec a + dirVec a ∨
        (c l).head - (c i).head = dirVec (a + 2) + dirVec (a + 2)) := by
    rintro i a ⟨m, h1, h2⟩ ⟨n, h3, h4⟩ l hl
    have n1 : ∀ a : ZMod 6, dirVec a + dirVec a ≠ 0 ∧ dirVec a + dirVec a ≠ dirVec (a + 2) + dirVec (a + 2) := by decide
    have mi : m ≠ i := by
      rintro rfl; rw [add_assoc] at h1; exact (n1 a).1 (left_eq_add.1 h1)
    have ni : n ≠ i := by
      rintro rfl; rw [add_assoc] at h3; exact (n1 _).1 (left_eq_add.1 h3)
    have mn : m ≠ n := by
      rintro rfl; rw [h1, add_assoc, add_assoc] at h3; exact (n1 a).2 (add_left_cancel h3)
    rcases (by decide : ∀ i m n l : Fin 3, m ≠ i → n ≠ i → m ≠ n → l ≠ i → l = m ∨ l = n) i m n l mi ni mn hl
      with rfl | rfl
    · exact ⟨h2, Or.inl (by rw [h1]; abel)⟩
    · exact ⟨h4, Or.inr (by rw [h3]; abel)⟩
  have moves : ∀ {i j}, i ≠ j → Pend pivot K H c i → Pend pivot K H c j →
      rdec pivot K H (emb c) i (c i) ≠ .stay := by
    intro i j hij hi hj
    rcases hi with hi | hi
    · rcases hj with hj | hj
      · exact absurd (hex i j hi hj) hij
      · obtain ⟨a, h1, h2⟩ := pivot_sees hj
        exact absurd (two h1 h2 i hij).1 hi
    · exact hi
  obtain ⟨a, a1, a2⟩ := pivot_sees (moves hij hi hj)
  obtain ⟨b, b1, b2⟩ := pivot_sees (moves (Ne.symm hij) hj hi)
  obtain ⟨l, li, lj⟩ : ∃ l : Fin 3, l ≠ i ∧ l ≠ j := (by decide : ∀ i j : Fin 3, ∃ l, l ≠ i ∧ l ≠ j) i j
  have e1 := (two a1 a2 l li).2
  have e2 := (two a1 a2 j (Ne.symm hij)).2
  have e3 := (two b1 b2 l lj).2
  have hne : (c l).head - (c i).head ≠ (c j).head - (c i).head := fun h => lj (hinj (sub_left_injective h))
  have e : (c l).head - (c j).head = ((c l).head - (c i).head) - ((c j).head - (c i).head) := by abel
  rw [e] at e3
  have far : ∀ a b : ZMod 6, (dirVec a + dirVec a) - (dirVec (a + 2) + dirVec (a + 2)) ≠ dirVec b + dirVec b ∧
      (dirVec (a + 2) + dirVec (a + 2)) - (dirVec a + dirVec a) ≠ dirVec b + dirVec b := by decide
  rcases e1 with e1 | e1 <;> rcases e2 with e2 | e2 <;> rw [e1, e2] at e3 hne
  · exact hne rfl
  · rcases e3 with e3 | e3
    · exact (far a b).1 e3
    · exact (far a (b + 2)).1 e3
  · rcases e3 with e3 | e3
    · exact (far a b).2 e3
    · exact (far a (b + 2)).2 e3
  · exact hne rfl

end OneColourSchedules

open OneColourSchedules OneColourSmallStep OneColourProximity OneColourSide Fresh in
/-- **The class is not empty, and it contains a rule that moves**: `pivot` does not use the compass, at most one
particle is enabled, and from the start `(0, 0)`, `(2, 0)`, `(-2, 2)` particle `0` enters `(0, 1)`. -/
theorem oneColourSchedules_class_moves : Free pivot ∧ OneEnabled pivot ∧ ∀ K : Fin 3 → ZMod 6,
    (rflow pivot K Un (con ![(0, 0), (2, 0), (-2, 2)]) 4 0).head = (0, 1) := by
  refine ⟨pivot_free, pivot_one, fun K => ?_⟩
  have h : ∀ t, rflow pivot K Un (con ![(0, 0), (2, 0), (-2, 2)]) t =
      rflow pivot (fun _ => 0) Un (con ![(0, 0), (2, 0), (-2, 2)]) t := fun t => by
    induction t with
    | zero => rfl
    | succ t ih => rw [rflow, rflow, ih, ract, ract, pivot_free Un _ _ _ K (fun _ => 0)]
  rw [h]
  decide +kernel

open OneColourSchedules OneColourSmallStep OneColourProximity OneColourSide Fresh in
/-- **`snake` is not in the class**: it does not use the compass, but on the straight line both ends are enabled at
the same time, for all rotations. -/
theorem oneColourSchedules_snake_two : Free snake ∧ ¬ OneEnabled snake ∧ ∀ K : Fin 3 → ZMod 6,
    Pend snake K Un (con ![(-1, 0), (0, 0), (1, 0)]) 0 ∧ Pend snake K Un (con ![(-1, 0), (0, 0), (1, 0)]) 2 := by
  have h : ∀ K : Fin 3 → ZMod 6,
      Pend snake K Un (con ![(-1, 0), (0, 0), (1, 0)]) 0 ∧ Pend snake K Un (con ![(-1, 0), (0, 0), (1, 0)]) 2 := by
    intro K
    unfold Pend
    rw [snake_free Un _ _ _ K (fun _ => 0), snake_free Un _ _ _ K (fun _ => 0)]
    exact ⟨Or.inr (by decide +kernel), Or.inr (by decide +kernel)⟩
  refine ⟨snake_free, fun ho => ?_, h⟩
  refine absurd (ho Un (fun _ => 0) (con ![(-1, 0), (0, 0), (1, 0)]) (by decide) (fun _ => trivial)
    (fun _ _ h => (Option.some_ne_none _ h.symm).elim) (fun _ _ _ => trivial) (fun _ _ h => absurd rfl h) 0 2
    (h _).1 (h _).2) (by decide)

open OneColourSchedules OneColourSmallStep Fresh in
/-- **`snake` is no solver**: with every output rule it fails on one admitted instance, for both goals. The area is the
rhombus with 25 nodes on each side, the start is the straight line in its centre, the black hole is at `(8, 0)`. The
schedule is `OneColourFixed.run`: all three look, then all three move; the two ends have opposite rotations. -/
theorem oneColourSchedules_snake_fails (g : Goal) (out : View 1 → Finset (List (ZMod 6))) :
    OneColourFixed.world.Admitted ∧ Admissible (alg snake out) OneColourFixed.world OneColourFixed.run ∧
      ¬ Solves g (alg snake out) OneColourFixed.world :=
  ⟨line_admitted (by decide), OneColourFixed.run_admissible (snake_noCompass out),
    OneColourFixed.fails g _ (snake_noCompass out)⟩

/-- **The schedules that a solver must survive** are all admissible runs: any three rotations with common chirality,
looks and moves as separate events, and fairness. `OneColourFixed.run` is one of them (`OneColourFixed.run_admissible`). -/
theorem oneColourSchedules_all_runs (g : Goal) (P : Algo) (w : World) :
    Solves g P w ↔ ∀ r : Silbot.Run (Fin 3), CommonChirality r.orient → Phased r (states P w r) → Silbot.Fair r →
      ∃ t, SolvedFrom g P w r t :=
  ⟨fun h r a b c => h r ⟨a, b, c⟩, fun h r hr => h r hr.1 hr.2.1 hr.2.2⟩

end MobilityMatters.Survey.BlackHoleSearchAmoebots
