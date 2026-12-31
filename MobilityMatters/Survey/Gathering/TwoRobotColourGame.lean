module

public import Mathlib.Tactic
public import Mathlib.Data.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Nat.Log
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.EquivFin

@[expose] public section

/-!
# The colour game of two robots whose frames hide every distance

This module is pure combinatorics; `TwoRobotNormalised.lean` connects it to the plane engine.

Two robots stand at two distinct points.  In every round the scheduler activates robot `0`,
robot `1`, or both (`Move`).  An activated robot with colour `a`, looking at a robot of colour
`b`, computes a destination, which matters only through its **class** `D a b`: it is the other
robot's point (`hit`), its own point (`stay`), or some other point (`other`).  It then shows
the colour `N a b`.  This is exactly what a program of the generated two-robot models can do
when the adversary gives each robot, in every round, the frame in which the robot stands at the
origin and the other robot at `(1, 0)` (`TwoRobotNormalised.normalised_view`): the view is
then a function of the two colours only.

A move is **safe** (`Game.safe`) when it certainly does not gather the two robots:

* a single robot that does not `hit` does not land on the other robot (the destination is the
  other robot's point exactly when it is `hit`);
* when both move, the robots stay apart if one `hit`s and the other does not `stay` (the first
  lands on the second's old point, the second leaves it), or if both `stay`.

The adversary **wins** (`Game.Wins`) when it has a schedule of safe moves that activates each
robot infinitely often.  Two facts are proved:

* `wins_of_own`: if the class and the new colour depend on the robot's **own** colour only
  (internal lights, FSTA; or one colour, whatever the access), the adversary wins, for every
  number of colours;
* `wins_fcom_two`: if they depend on the **other** robot's colour only (external lights, FCOM)
  and there are at most two colours, the adversary wins.  The proof is a finite check
  (`fcomOk_all`, by `decide`) of a greedy adversary on the eight states (two colours and a
  phase bit) of each of the 72 programs, transported to any colour type with two elements
  (`Game.wins_of_equiv`).

With three FCOM colours the greedy adversary does not win (Algorithm 3 of
[Flocchini2016Constant] gathers, `TwoFcomSolves.lean`), which is why the bound is three.
-/

namespace MobilityMatters.Survey.Gathering.TwoRobotColourGame

/-- The class of a destination: the other robot's point, the robot's own point, or another
point. -/
inductive Cls where
  | hit
  | stay
  | other
  deriving DecidableEq, Repr

instance : Fintype Cls :=
  ⟨{.hit, .stay, .other}, by intro x; cases x <;> simp⟩

/-- The activation set of a round: robot `0`, robot `1`, or both. -/
inductive Move where
  | r0
  | r1
  | both
  deriving DecidableEq, Repr

/-- Robot `0` is activated. -/
def Move.act0 : Move → Bool
  | .r0 => true
  | .r1 => false
  | .both => true

/-- Robot `1` is activated. -/
def Move.act1 : Move → Bool
  | .r0 => false
  | .r1 => true
  | .both => true

/-- A program of two robots, read through the colours: the initial colour, the class of the
destination and the new colour of a robot of colour `a` that sees a robot of colour `b`. -/
structure Game (C : Type*) where
  x : C
  D : C → C → Cls
  N : C → C → C

variable {C : Type*}

/-- A move that certainly keeps the robots apart (Boolean form). -/
def Game.safeB [DecidableEq C] (G : Game C) (s : C × C) : Move → Bool
  | .r0 => G.D s.1 s.2 != .hit
  | .r1 => G.D s.2 s.1 != .hit
  | .both => (G.D s.1 s.2 == .hit && G.D s.2 s.1 != .stay) ||
      (G.D s.2 s.1 == .hit && G.D s.1 s.2 != .stay) ||
      (G.D s.1 s.2 == .stay && G.D s.2 s.1 == .stay)

/-- A move that certainly keeps the robots apart. -/
def Game.safe (G : Game C) (s : C × C) : Move → Prop
  | .r0 => G.D s.1 s.2 ≠ .hit
  | .r1 => G.D s.2 s.1 ≠ .hit
  | .both => (G.D s.1 s.2 = .hit ∧ G.D s.2 s.1 ≠ .stay) ∨
      (G.D s.2 s.1 = .hit ∧ G.D s.1 s.2 ≠ .stay) ∨
      (G.D s.1 s.2 = .stay ∧ G.D s.2 s.1 = .stay)

theorem Game.safe_of_safeB [DecidableEq C] (G : Game C) (s : C × C) (m : Move)
    (h : G.safeB s m = true) : G.safe s m := by
  cases m <;> simp_all [Game.safeB, Game.safe, or_assoc]

/-- The colours after a move. -/
def Game.next (G : Game C) (s : C × C) : Move → C × C
  | .r0 => (G.N s.1 s.2, s.2)
  | .r1 => (s.1, G.N s.2 s.1)
  | .both => (G.N s.1 s.2, G.N s.2 s.1)

/-- The colours along a schedule, from the initial colour of both robots. -/
def Game.state (G : Game C) (μ : ℕ → Move) : ℕ → C × C
  | 0 => (G.x, G.x)
  | t + 1 => G.next (G.state μ t) (μ t)

/-- **The adversary wins**: a schedule of safe moves that activates each robot infinitely
often. -/
def Game.Wins (G : Game C) : Prop :=
  ∃ μ : ℕ → Move, (∀ t, G.safe (G.state μ t) (μ t)) ∧
    (∀ T, ∃ t ≥ T, (μ t).act0 = true) ∧ (∀ T, ∃ t ≥ T, (μ t).act1 = true)

/-- **A policy that wins**: an adversary with a state `σ`, an invariant, safe moves, and each
robot activated within `K` rounds from every state of the invariant. -/
theorem Game.wins_of_policy (G : Game C) {σ : Type*} (s0 : σ) (col : σ → C × C)
    (mv : σ → Move) (nx : σ → σ) (Inv : σ → Prop) (K : ℕ)
    (h0 : Inv s0) (hcol0 : col s0 = (G.x, G.x))
    (hinv : ∀ s, Inv s → Inv (nx s)) (hsafe : ∀ s, Inv s → G.safe (col s) (mv s))
    (hnext : ∀ s, Inv s → col (nx s) = G.next (col s) (mv s))
    (hf0 : ∀ s, Inv s → ∃ k ≤ K, (mv (nx^[k] s)).act0 = true)
    (hf1 : ∀ s, Inv s → ∃ k ≤ K, (mv (nx^[k] s)).act1 = true) : G.Wins := by
  have hI : ∀ t, Inv (nx^[t] s0) := by
    intro t
    induction t with
    | zero => exact h0
    | succ t ih => rw [Function.iterate_succ_apply']; exact hinv _ ih
  have hst : ∀ t, G.state (fun t => mv (nx^[t] s0)) t = col (nx^[t] s0) := by
    intro t
    induction t with
    | zero => exact hcol0.symm
    | succ t ih =>
      rw [Function.iterate_succ_apply', hnext _ (hI t), ← ih]
      rfl
  refine ⟨fun t => mv (nx^[t] s0), fun t => ?_, fun T => ?_, fun T => ?_⟩
  · rw [hst t]; exact hsafe _ (hI t)
  · obtain ⟨k, -, hk⟩ := hf0 _ (hI T)
    refine ⟨k + T, by omega, ?_⟩
    show (mv (nx^[k + T] s0)).act0 = true
    rw [Function.iterate_add_apply]; exact hk
  · obtain ⟨k, -, hk⟩ := hf1 _ (hI T)
    refine ⟨k + T, by omega, ?_⟩
    show (mv (nx^[k + T] s0)).act1 = true
    rw [Function.iterate_add_apply]; exact hk

/-! ## The robot reads its own colour only -/

section Own

variable (G : Game C)

/-- The adversary against an own-colour program, in phase `false` on the diagonal: both robots
if the colour `hit`s, robot `0` otherwise; in phase `true`, robot `1`. -/
noncomputable def ownMv : C × C × Bool → Move
  | (a, b, false) => open Classical in if G.D a b = .hit then .both else .r0
  | (_, _, true) => .r1

/-- The next state of the adversary against an own-colour program. -/
noncomputable def ownNx (s : C × C × Bool) : C × C × Bool :=
  ((G.next (s.1, s.2.1) (ownMv G s)).1, (G.next (s.1, s.2.1) (ownMv G s)).2, match s.2.2 with
    | false => open Classical in !(decide (G.D s.1 s.2.1 = .hit))
    | true => false)

/-- **An own-colour program never gathers two robots** (for every number of colours): the
robots run in step, both at once when their colour `hit`s, one after the other otherwise. -/
theorem wins_of_own (hD : ∀ a b b', G.D a b = G.D a b') (hN : ∀ a b b', G.N a b = G.N a b') :
    G.Wins := by
  classical
  let Inv : C × C × Bool → Prop := fun s =>
    (s.2.2 = false → s.1 = s.2.1) ∧
      (s.2.2 = true → G.D s.2.1 s.1 ≠ .hit ∧ s.1 = G.N s.2.1 s.1)
  refine G.wins_of_policy (G.x, G.x, false) (fun s => (s.1, s.2.1)) (ownMv G) (ownNx G) Inv 1
    ⟨fun _ => rfl, fun h => by simp at h⟩ rfl ?_ ?_ ?_ ?_ ?_
  · rintro ⟨a, b, ph⟩ ⟨h1, h2⟩
    cases ph with
    | false =>
      obtain rfl : a = b := h1 rfl
      by_cases hh : G.D a a = .hit
      · simp [ownNx, ownMv, hh, Game.next, Inv]
      · simp only [ownNx, ownMv, hh, ite_false, Game.next, Inv, decide_false, Bool.not_false]
        refine ⟨fun h => by simp at h, fun _ => ⟨?_, ?_⟩⟩
        · rw [hD a (G.N a a) a]; exact hh
        · exact hN a a (G.N a a)
    | true =>
      simp [ownNx, ownMv, Game.next, Inv]
      exact (h2 rfl).2
  · rintro ⟨a, b, ph⟩ ⟨h1, h2⟩
    cases ph with
    | false =>
      obtain rfl : a = b := h1 rfl
      by_cases hh : G.D a a = .hit
      · simp only [ownMv, hh, ite_true, Game.safe]; left; exact ⟨trivial, by decide⟩
      · simp only [ownMv, hh, ite_false, Game.safe]; exact hh
    | true => exact (h2 rfl).1
  · rintro ⟨a, b, ph⟩ -
    rfl
  · rintro ⟨a, b, ph⟩ ⟨h1, -⟩
    cases ph with
    | false =>
      refine ⟨0, by omega, ?_⟩
      simp only [Function.iterate_zero, id, ownMv]
      split_ifs <;> rfl
    | true =>
      refine ⟨1, le_rfl, ?_⟩
      simp only [Function.iterate_one, ownNx, ownMv]
      split_ifs <;> rfl
  · rintro ⟨a, b, ph⟩ ⟨h1, -⟩
    cases ph with
    | false =>
      obtain rfl : a = b := h1 rfl
      by_cases hh : G.D a a = .hit
      · exact ⟨0, by omega, by simp [ownMv, hh, Move.act1]⟩
      · refine ⟨1, le_rfl, ?_⟩
        simp [ownNx, ownMv, hh, Move.act1]
    | true => exact ⟨0, by omega, rfl⟩

end Own

/-! ## Relabelling the colours -/

/-- **The game does not depend on the names of the colours**: a winning schedule of a
relabelled game wins the original game. -/
theorem Game.wins_of_equiv {C' : Type*} (G : Game C) (G' : Game C') (e : C ≃ C')
    (hx : G'.x = e G.x) (hD : ∀ a b, G'.D (e a) (e b) = G.D a b)
    (hN : ∀ a b, G'.N (e a) (e b) = e (G.N a b)) (h : G'.Wins) : G.Wins := by
  obtain ⟨μ, hs, h0, h1⟩ := h
  have hst : ∀ t, G'.state μ t = ((e (G.state μ t).1), e (G.state μ t).2) := by
    intro t
    induction t with
    | zero => simp [Game.state, hx]
    | succ t ih =>
      simp only [Game.state]
      rw [ih]
      cases μ t <;> simp [Game.next, hN]
  refine ⟨μ, fun t => ?_, h0, h1⟩
  have := hs t
  rw [hst t] at this
  cases hm : μ t <;> rw [hm] at this <;> simpa [Game.safe, hD] using this

/-! ## The robot reads the other robot's colour only, two colours -/

section Fcom

/-- The FCOM program of two colours with classes `d0, d1` and new colours `g0, g1` (for the
other robot's colour `0`, `1`), starting from the colour `x`. -/
def fcomGame (d0 d1 : Cls) (g0 g1 x : Fin 2) : Game (Fin 2) where
  x := x
  D := fun _ b => ![d0, d1] b
  N := fun _ b => ![g0, g1] b

/-- The greedy adversary: both robots when that is safe; otherwise one robot, the one of the
phase if that is safe, and the phase turns. -/
def greedyMv (G : Game (Fin 2)) : Fin 2 × Fin 2 × Bool → Move
  | (a, b, ph) =>
    if G.safeB (a, b) .both then .both
    else if ph = false then (if G.safeB (a, b) .r0 then .r0 else .r1)
    else (if G.safeB (a, b) .r1 then .r1 else .r0)

/-- The next state of the greedy adversary. -/
def greedyNx (G : Game (Fin 2)) (s : Fin 2 × Fin 2 × Bool) : Fin 2 × Fin 2 × Bool :=
  ((G.next (s.1, s.2.1) (greedyMv G s)).1, (G.next (s.1, s.2.1) (greedyMv G s)).2,
    if G.safeB (s.1, s.2.1) .both then s.2.2 else !s.2.2)

/-- The first nine states of the greedy adversary: every state it reaches (there are eight). -/
def greedyStates (G : Game (Fin 2)) : List (Fin 2 × Fin 2 × Bool) :=
  (List.range 9).map fun k => (greedyNx G)^[k] (G.x, G.x, false)

/-- The finite check, for one program: the states are closed, every move is safe, and each
robot is activated within three rounds. -/
def fcomOk (d0 d1 : Cls) (g0 g1 x : Fin 2) : Bool :=
  let G := fcomGame d0 d1 g0 g1 x
  (greedyStates G).all fun s =>
    (greedyStates G).contains (greedyNx G s) && G.safeB (s.1, s.2.1) (greedyMv G s) &&
      ((List.range 4).any fun k => (greedyMv G ((greedyNx G)^[k] s)).act0) &&
      ((List.range 4).any fun k => (greedyMv G ((greedyNx G)^[k] s)).act1)

/-- **The finite check holds for all 72 two-colour FCOM programs.** -/
theorem fcomOk_all : ∀ (d0 d1 : Cls) (g0 g1 x : Fin 2), fcomOk d0 d1 g0 g1 x = true := by
  decide

/-- **Every two-colour FCOM program of the colour game loses.** -/
theorem wins_fcomGame (d0 d1 : Cls) (g0 g1 x : Fin 2) : (fcomGame d0 d1 g0 g1 x).Wins := by
  have hok := fcomOk_all d0 d1 g0 g1 x
  set G := fcomGame d0 d1 g0 g1 x with hG
  have hall : ∀ s ∈ greedyStates G,
      (greedyStates G).contains (greedyNx G s) = true ∧ G.safeB (s.1, s.2.1) (greedyMv G s) = true ∧
      ((List.range 4).any fun k => (greedyMv G ((greedyNx G)^[k] s)).act0) = true ∧
      ((List.range 4).any fun k => (greedyMv G ((greedyNx G)^[k] s)).act1) = true := by
    intro s hs
    have := List.all_eq_true.1 hok s hs
    simp only [Bool.and_eq_true] at this
    exact ⟨this.1.1.1, this.1.1.2, this.1.2, this.2⟩
  refine G.wins_of_policy (G.x, G.x, false) (fun s => (s.1, s.2.1)) (greedyMv G) (greedyNx G)
    (fun s => s ∈ greedyStates G) 3 ?_ rfl ?_ ?_ ?_ ?_ ?_
  · simp only [greedyStates, List.mem_map, List.mem_range]
    exact ⟨0, by omega, rfl⟩
  · intro s hs
    simpa using (hall s hs).1
  · intro s hs
    exact G.safe_of_safeB _ _ (hall s hs).2.1
  · intro s _
    rfl
  · intro s hs
    obtain ⟨k, hk, h⟩ := List.any_eq_true.1 (hall s hs).2.2.1
    exact ⟨k, by simp at hk; omega, h⟩
  · intro s hs
    obtain ⟨k, hk, h⟩ := List.any_eq_true.1 (hall s hs).2.2.2
    exact ⟨k, by simp at hk; omega, h⟩

/-- **An FCOM program with at most two colours never gathers two robots**: the class and the
new colour depend on the other robot's colour only, and the colour type has at most two
elements. -/
theorem wins_fcom_two [Fintype C] (G : Game C) (hcard : Fintype.card C ≤ 2)
    (hD : ∀ a a' b, G.D a b = G.D a' b) (hN : ∀ a a' b, G.N a b = G.N a' b) : G.Wins := by
  classical
  have hpos : 0 < Fintype.card C := Fintype.card_pos_iff.2 ⟨G.x⟩
  rcases (by omega : Fintype.card C = 1 ∨ Fintype.card C = 2) with h1 | h2
  · -- one colour: the program reads nothing
    have hsub : ∀ a b : C, a = b := fun a b =>
      Fintype.card_le_one_iff.1 (by omega) a b
    exact wins_of_own G (fun a b b' => by rw [hsub b b']) (fun a b b' => by rw [hsub b b'])
  · let e : C ≃ Fin 2 := Fintype.equivFinOfCardEq h2
    refine G.wins_of_equiv (fcomGame (G.D G.x (e.symm 0)) (G.D G.x (e.symm 1))
      (e (G.N G.x (e.symm 0))) (e (G.N G.x (e.symm 1))) (e G.x)) e rfl ?_ ?_
      (wins_fcomGame _ _ _ _ _)
    · intro a b
      simp only [fcomGame]
      obtain ⟨b', rfl⟩ := e.symm.surjective b
      rw [e.apply_symm_apply, hD a G.x]
      fin_cases b' <;> rfl
    · intro a b
      simp only [fcomGame]
      obtain ⟨b', rfl⟩ := e.symm.surjective b
      rw [e.apply_symm_apply, hN a G.x]
      fin_cases b' <;> rfl

end Fcom

end MobilityMatters.Survey.Gathering.TwoRobotColourGame
