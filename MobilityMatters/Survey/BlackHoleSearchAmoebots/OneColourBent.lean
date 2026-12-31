module
public import MobilityMatters.Survey.BlackHoleSearchAmoebots.OneColourReached
public import Mathlib.Data.List.GetD
@[expose] public section
/-!
# One colour and the proximity goal: at most one enabled particle in the reached configurations, from every start

Hub task #7500 (continues #7493). Model: `model_proximity` of `ParticleModel.lean`, unchanged, with its declared
restrictions (three particles, no Δ start), rotations fixed for the run. Source: [DiLuna2026Proximity], arXiv
2611.12170v1; pages are PDF pages. The source gives the particles a common chirality only (p. 3) and a fair asynchronous
scheduler (p. 4), so the adversary chooses the rotations and the order of the looks and moves.

`Free rule`: the rule does not use the compass. `OneReached B rule` (`OneColourReached.lean`): in every region, for all
rotations and every order of the turns, at most one particle is enabled in each configuration that is reached from a start
in the set `B`. `Start s`: three different nodes, connected, not a Δ. `Hex n y`: the node `y` is within `n` hops of the
origin.

| Source | Lean name | Status |
|---|---|---|
| Corollary 2, second half (p. 6): 3 particles, 1 colour, proximity goal; row `obligation_lb_DiLuna2026Proximity_proximity_1` | `cor2_three_one` (`Lower.lean`) | STATED ONLY; neither proved nor refuted here |
| not in the source, (2) of the task and more: **no rule of the class solves the instances with one given start, bent or straight, on one given area** | `oneColourBent_fails` | PROVED: some black hole within 7 hops of a named particle gives an admitted instance that is not solved, for every output rule. Hypotheses: `Free rule`; `OneReached B rule`; `A.Proper`; `Start s`; `B s`; the area contains all nodes within 9 hops of one particle of the start |
| not in the source, (2) of the task: the same for one named area and one named bent start, for all rules of the class | `oneColourBent_named` | PROVED for the rhombus `sy 20 0` and the start `bent`. Hypotheses: `Free rule`; `OneReached` for this start only |
| not in the source: the class of `oneColourBent_fails` contains a rule that moves (`twoGaits`), and it fails | `oneColourBent_twoGaits` | PROVED. Hypotheses: `A.Proper`; `Start s`; the area contains all nodes within 9 hops of one particle |
| not in the source, (1) of the task: no rule of the class enters every node of every area from all bent starts, or a rule that does | - | NOT FORMALISED; open. The search speaks against an exclusion by one small area, see below. (2) is proved without it |
| not in the source, (3) of the task: two enabled particles in a reached configuration, and the transfer of the runs | - | NOT FORMALISED; not attempted in Lean, only a search, see below |

**No survey row is proved here.** That no rule without compass solves *all* admitted instances was known
(`oneColourFixed_noCompass_fails`, from the straight start). New is that a rule of the class fails from *every* start, also
from each bent one, in the interior of every area that is not too small. So the straight start is not needed to exclude
the class. Corollary 2 stays open for rules with compass and for rules with more than one enabled particle.

## Why a sweep does not help

`twoGaits` enters every node ahead in a wide strip, so an argument that uses only the motion without a black hole must use
corners or closed areas. Here the deaths are used. Each new node could be the black hole. If a particle dies there, the
two survivors must come to rest within two hops of it (Definition 2, p. 4). Without a compass the views of two survivors
that see each other are equal up to half a turn. So they decide in opposite directions, and there are only three such
views up to rotations. This leaves no rule that moves on for ever from the bent start, already far from the boundary.

## The proof

* `Lost`: some fair schedule does not lead to rest within two hops of the black hole; a solver excludes it (`not_lost`,
  from `solved_run`). `lost_cycle`: a cycle of turns, or rest away from the black hole, is `Lost`.
* `cn u`: contracted particles, some of them dead. `rn_one`: one particle looks and moves. `rn_two`: two particles look
  and then both move. The adversary uses only these two pieces.
* A rule of the class is a table in the plane: `key` gives a number to a view up to rotations, and `look` reads the table.
  `look_sound`: the table and the decision `G` of `OneColourSchedules.lean` agree.
* `pr` follows two survivors for at most 4 moves: one of them moves, or both at the same time. `pr_sound`: if it says `bad`,
  the configuration is `Lost`. Where a survivor wants to enter the node of the other one, nothing is claimed.
* `chk` follows the group from the start. When an entry of the table is needed that is open, it goes through its seven
  values. A branch ends if two particles are enabled (excluded by `OneReached`), if nobody moves or the enabled particle is
  blocked (`rest_no`, `stuck_no`), if the same configuration comes back at the same place (`Iv.back`), or if a new node is
  a black hole that `pr` calls `bad` (`Iv.death`). `chk_sound`: if `chk` accepts, no rule of the class is left.
* `bent_ok`, `straight_ok`: `chk` accepts both starts (`decide +kernel`, about 25 seconds). The group stays within 3 hops of
  the middle particle of the start. `two_starts`: up to rotations, shifts and the order of the particles there are no others.
* `Fit.turn_at`, `Atomic.step_at` and `atomic_run_at` are not needed: for a negative result it is enough that the adversary
  chooses atomic and simultaneous turns.

## What the search says (a guide, not proved in Lean)

`ownscratch/lane3/t7500`, about 15 CPU-minutes.
* `pl.py`: without deaths 372 tables move the group on in the plane from the bent start, the number of #7493. With deaths
  none is left. `pl2.py`: single moves alone leave 20 tables, single and simultaneous moves without the cycles leave 8.
* For (1), motion without a black hole. `e1.cpp`: for each of the 15 areas (up to rotations) with sides up to 4 there is a
  table that enters every node from all bent starts with at most one enabled particle *in this area*; one table does it
  for 10 areas at once. `e2.cpp`: so it is for the rhombus with 9 nodes per side. `e3.cpp`: with at most one enabled
  particle in *every* region (test of #7493) there is one table for the parallelograms with 3 rows and 3, 4, 5 and 6 nodes per
  row, and one for the triangles with 7, 8 and 9 nodes per side. For the rhombus with 9 nodes per side none was found in 40
  seconds, which decides nothing.
* For (3): `ck3.py`, any number of enabled particles, no compass, no move toward the node of a fellow: not decided.
  `ck4.py`, the same with **at most two** enabled particles in the reached configurations: the game with single and
  simultaneous moves refutes all tables from both starts (depth 32, about 2 million states; not checked by a second
  program). It is too large for `chk` as it is.
-/
namespace MobilityMatters.Survey.BlackHoleSearchAmoebots
open MobilityMatters MobilityMatters.Matter MobilityMatters.Formalization
open MobilityMatters.Assemble.Matter
namespace OneColourBent
open Fresh OneColourFixedOpp OneColourProximity OneColourSide OneColourNear OneColourReturn OneColourSchedules
  OneColourPhased OneColourReached
open OneColourFixed (Hex)

/-! ## The checker

Directions are numbers from `0` to `5`. A table is a list of pairs: the number of a view, and a direction or `6` for "stay". -/

/-- The class and the direction of the 18 nodes in sight; class `3`: not in sight. -/
def rows : List (List (ℕ × ℕ)) := [[],
  [(3, 0), (3, 0), (3, 0), (1, 3), (2, 2), (1, 2)],
  [(3, 0), (3, 0), (2, 3), (0, 3), (0, 2), (2, 1)],
  [(3, 0), (1, 4), (0, 4), (3, 0), (0, 1), (1, 1)],
  [(3, 0), (2, 4), (0, 5), (0, 0), (2, 0)],
  [(3, 0), (1, 5), (2, 5), (1, 0)]]

def cd (x : Node) : ℕ × ℕ := (rows.getD (x.1 + 3).toNat []).getD (x.2 + 3).toNat (3, 0)

/-- The number of the view of a particle that sees fellows at `p` and `q`, turned so that `p` is in direction `0`. -/
def key (p q : ℕ × ℕ) : ℕ × ℕ :=
  (match Nat.beq q.1 3 with
    | true => p.1 * 64 + 24
    | false => p.1 * 64 + q.1 * 8 + (q.2 + 6 - p.2) % 6, p.2)

/-- The number of a view and its rotation; `none`: the view is symmetric. -/
def nrm (p q : ℕ × ℕ) : Option (ℕ × ℕ) :=
  match Nat.beq p.1 q.1 with
  | false => match Nat.ble p.1 q.1 with
    | true => some (key p q)
    | false => some (key q p)
  | true => match Nat.beq p.1 3 with
    | true => none
    | false => match (q.2 + 6 - p.2) % 6 with
      | 3 => none
      | 4 | 5 => some (key q p)
      | _ => some (key p q)

/-- An answer of the table: the entry `k` is open, stay, or go in direction `d`. -/
inductive Lk | ask (k : ℕ) | stay | go (d : ℕ)

def val (r v : ℕ) : Lk := match Nat.ble 6 v with
  | true => .stay
  | false => .go ((v + r) % 6)

def fnd (k r : ℕ) : List (ℕ × ℕ) → Lk
  | [] => .ask k
  | e :: T => match Nat.beq e.1 k with
    | true => val r e.2
    | false => fnd k r T

/-- What the table says to a particle with fellows at `x` and `y`. -/
def look (T : List (ℕ × ℕ)) (x y : Node) : Lk :=
  match nrm (cd x) (cd y) with
  | none => .stay
  | some (k, r) => fnd k r T

/-- The neighbour in direction `d`. -/
def stp (p : Node) : ℕ → Node
  | 0 => (p.1 + 1, p.2)
  | 1 => (p.1, p.2 + 1)
  | 2 => (p.1 - 1, p.2 + 1)
  | 3 => (p.1 - 1, p.2)
  | 4 => (p.1, p.2 - 1)
  | _ => (p.1 + 1, p.2 - 1)

def opp (d : ℕ) : ℕ := (d + 3) % 6

def eqn (p q : Node) : Bool := decide (p.1 = q.1) && decide (p.2 = q.2)
def hx (n : ℤ) (p : Node) : Bool := decide (-n ≤ p.1) && decide (p.1 ≤ n) && decide (-n ≤ p.2) && decide (p.2 ≤ n) &&
  decide (-n ≤ p.1 + p.2) && decide (p.1 + p.2 ≤ n)
def sb (p q : Node) : Node := (p.1 - q.1, p.2 - q.2)
def far : Node := (10, 0)

/-- The fate of two survivors. -/
inductive Rs | bad | ask (k : ℕ) | ok

def lone (q b : Node) : Rs := match hx 2 (sb b q) with
  | true => .ok
  | false => .bad

/-- The survivors, now at `x` and `y`, always move at the same time; do they come back to `p`, `q`? -/
def cyc (T : List (ℕ × ℕ)) (b p q : Node) : ℕ → Node → Node → Rs
  | 0, _, _ => .ok
  | n + 1, x, y => match eqn x p && eqn y q with
    | true => .bad
    | false => match hx 3 x && hx 3 y with
      | false => .ok
      | true => match look T (sb y x) far with
        | .go d => match eqn (stp x d) y || eqn (stp x d) (stp y (opp d)) || eqn (stp x d) b ||
              eqn (stp y (opp d)) b with
          | true => .ok
          | false => cyc T b p q n (stp x d) (stp y (opp d))
        | _ => .ok

def Rs.or (r : Rs) (k : Unit → Rs) : Rs := match r with
  | .ok => k ()
  | r => r

/-- The survivors at `p` and `q` after a death at `b`. `bad`: some schedule does not lead to the goal. -/
def pr (T : List (ℕ × ℕ)) (b : Node) : ℕ → Node → Node → Rs
  | 0, _, _ => .ok
  | n + 1, p, q => match hx 3 p && hx 3 q with
    | false => .ok
    | true => match look T (sb q p) far with
      | .ask k => .ask k
      | .stay => match hx 2 (sb b p) && hx 2 (sb b q) with
        | true => .ok
        | false => .bad
      | .go d => match eqn (stp p d) q with
        | true => .ok
        | false =>
          (match eqn (stp p d) b with
            | true => lone q b
            | false => pr T b n (stp p d) q).or fun _ =>
          (match eqn (stp q (opp d)) b with
            | true => lone p b
            | false => pr T b n p (stp q (opp d))).or fun _ =>
          match eqn (stp p d) (stp q (opp d)) with
            | true => .ok
            | false => match eqn (stp p d) b with
              | true => lone (stp q (opp d)) b
              | false => match eqn (stp q (opp d)) b with
                | true => lone (stp p d) b
                | false => (pr T b n (stp p d) (stp q (opp d))).or fun _ =>
                    cyc T b p q 7 (stp p d) (stp q (opp d))

abbrev Tp := Node × Node × Node
def eq3 (s t : Tp) : Bool := eqn s.1 t.1 && eqn s.2.1 t.2.1 && eqn s.2.2 t.2.2

/-- The mover goes to `x`; `p`, `q` are the others and `t` is the next configuration. -/
def goB (T : List (ℕ × ℕ)) (rec : List (ℕ × ℕ) → Tp → List Node → List Tp → Bool) (s : Tp) (vis : List Node)
    (mem : List Tp) (x p q : Node) (t : Tp) : Bool :=
  match eqn x p || eqn x q with
  | true => true
  | false => match hx 3 x with
    | false => false
    | true => match vis.any (eqn x) with
      | true => (s :: mem).any (eq3 t) || rec T t vis (s :: mem)
      | false => match pr T x 4 p q with
        | .bad => true
        | .ask k => [6, 0, 1, 2, 3, 4, 5].all fun v => rec ((k, v) :: T) s vis mem
        | .ok => (s :: mem).any (eq3 t) || rec T t (x :: vis) (s :: mem)

/-- **The checker.** -/
def chk : ℕ → List (ℕ × ℕ) → Tp → List Node → List Tp → Bool
  | 0, _, _, _, _ => false
  | n + 1, T, (a, b, c), vis, mem =>
    match look T (sb b a) (sb c a) with
    | .ask k => [6, 0, 1, 2, 3, 4, 5].all fun v => chk n ((k, v) :: T) (a, b, c) vis mem
    | l0 => match look T (sb c b) (sb a b) with
      | .ask k => [6, 0, 1, 2, 3, 4, 5].all fun v => chk n ((k, v) :: T) (a, b, c) vis mem
      | l1 => match look T (sb a c) (sb b c) with
        | .ask k => [6, 0, 1, 2, 3, 4, 5].all fun v => chk n ((k, v) :: T) (a, b, c) vis mem
        | l2 => match l0, l1, l2 with
          | .go d, .stay, .stay => goB T (chk n) (a, b, c) vis mem (stp a d) b c (stp a d, b, c)
          | .stay, .go d, .stay => goB T (chk n) (a, b, c) vis mem (stp b d) c a (a, stp b d, c)
          | .stay, .stay, .go d => goB T (chk n) (a, b, c) vis mem (stp c d) a b (a, b, stp c d)
          | _, _, _ => true

/-- The bent start and the straight start. -/
def bt : Tp := ((1, 0), (0, 0), (-1, 1))
def st3 : Tp := ((1, 0), (0, 0), (-1, 0))

/-! ## The table and the decision -/

/-- What the proof uses of the decision `G` in the plane. -/
structure Gs (G : Node → Node → Option (ZMod 6)) : Prop where
  sym : ∀ a b, G a b = G b a
  eqv : ∀ r a b, G (R r a) (R r b) = (G a b).map (r + ·)
  far : ∀ a b b', ¬ Hex 2 b → ¬ Hex 2 b' → G a b = G a b'

theorem gs_of {rule : View 1 → Option (Fin 1) × Silbot.Action} (hf : Free rule) : Gs (G rule) where
  sym := g_sym
  eqv r a b := by
    have h := want_turn (rule := rule) r 0 a b
    unfold OneColourPhased.want at h
    rw [out_free hf, out_free hf] at h
    exact h
  far a _ _ h h' := want_far (rule := rule) 0 a h h'

/-- The node that stands for a class. -/
def bs : ℕ → Node
  | 0 => (1, 0)
  | 1 => (2, 0)
  | 2 => (1, 1)
  | _ => (10, 0)

/-- The decision for the view with the number `k`. -/
def sem (G : Node → Node → Option (ZMod 6)) (k : ℕ) : Option (ZMod 6) :=
  G (bs (k / 64)) (R ((k % 8 : ℕ) : ZMod 6) (bs (k / 8 % 8)))

/-- The meaning of a value of the table. -/
def dv (v : ℕ) : Option (ZMod 6) := if v < 6 then some (v : ZMod 6) else none

def Val (G : Node → Node → Option (ZMod 6)) (T : List (ℕ × ℕ)) : Prop := ∀ e ∈ T, sem G e.1 = dv e.2

theorem row0 (i : ℕ) : (rows.getD i []).getD 0 (3, 0) = (3, 0) := by
  by_cases h : i < 6
  · interval_cases i <;> rfl
  · rw [List.getD_eq_default _ _ (show rows.length ≤ i by simp [rows]; omega)]; rfl

theorem row7 (i j : ℕ) (hj : 6 ≤ j) : (rows.getD i []).getD j (3, 0) = (3, 0) := by
  by_cases h : i < 6
  · refine List.getD_eq_default _ _ ?_
    interval_cases i <;> simp [rows] <;> omega
  · rw [List.getD_eq_default _ _ (show rows.length ≤ i by simp [rows]; omega)]; rfl

theorem cd_spec (x : Node) : (cd x = (3, 0) ∧ (x = 0 ∨ ¬ Hex 2 x)) ∨
    ((cd x).1 < 3 ∧ (cd x).2 < 6 ∧ x = R ((cd x).2 : ZMod 6) (bs (cd x).1)) := by
  by_cases h : (-2 ≤ x.1 ∧ x.1 ≤ 2) ∧ -2 ≤ x.2 ∧ x.2 ≤ 2
  · obtain ⟨a, b⟩ := x
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    dsimp only at h1 h2 h3 h4
    interval_cases a <;> interval_cases b <;> decide
  · refine Or.inl ⟨?_, Or.inr fun h' => h ⟨h'.1, h'.2.1⟩⟩
    unfold cd
    by_cases h1 : x.2 + 3 ≤ 0
    · rw [Int.toNat_of_nonpos h1]; exact row0 _
    by_cases h2 : 6 ≤ x.2 + 3
    · exact row7 _ _ (by omega)
    by_cases h3 : x.1 + 3 ≤ 0
    · rw [Int.toNat_of_nonpos h3]; rfl
    · rw [List.getD_eq_default rows [] (show rows.length ≤ (x.1 + 3).toNat by simp [rows]; omega)]; rfl

def rp (p : ℕ × ℕ) : Node := if p.1 = 3 then (10, 0) else R (p.2 : ZMod 6) (bs p.1)
def Cl (p : ℕ × ℕ) : Prop := p = (3, 0) ∨ (p.1 < 3 ∧ p.2 < 6)

theorem far_out : ¬ Hex 2 ((10, 0) : Node) := by decide
theorem far_turn (r : ZMod 6) : ¬ Hex 2 (R r ((10, 0) : Node)) := by revert r; decide

section Look
variable {G : Node → Node → Option (ZMod 6)}

theorem cl_cd (x : Node) : Cl (cd x) := by
  rcases cd_spec x with h | h
  · exact Or.inl h.1
  · exact Or.inr ⟨h.1, h.2.1⟩

theorem Gs.rep1 (h : Gs G) {x : Node} (hx : x ≠ 0) (y : Node) : G x y = G (rp (cd x)) y := by
  rcases cd_spec x with ⟨h1, h2⟩ | ⟨h1, -, h2⟩
  · rw [h1, h.sym, h.sym (rp _)]
    exact h.far _ _ _ (h2.resolve_left hx) far_out
  · unfold rp
    rw [ite_eq_right (by omega), ← h2]

theorem Gs.rep (h : Gs G) {x y : Node} (hx : x ≠ 0) (hy : y ≠ 0) : G x y = G (rp (cd x)) (rp (cd y)) := by
  rw [h.rep1 hx, h.sym, h.rep1 hy, h.sym]

theorem diff : ∀ a : ℕ, a < 6 → ∀ b : ℕ, b < 6 → ((b : ℕ) : ZMod 6) = (a : ZMod 6) + (((b + 6 - a) % 6 : ℕ) : ZMod 6) := by decide

theorem key_sound (h : Gs G) {p q : ℕ × ℕ} (h1 : p.1 < 3) (h2 : p.2 < 6) (hq : Cl q) :
    G (rp p) (rp q) = (sem G (key p q).1).map (((key p q).2 : ZMod 6) + ·) ∧ (key p q).2 = p.2 := by
  refine ⟨?_, rfl⟩
  have e : rp p = R (p.2 : ZMod 6) (bs p.1) := ite_eq_right (by omega)
  rcases hq with rfl | ⟨h3, h4⟩
  · have k1 : key p (3, 0) = (p.1 * 64 + 24, p.2) := rfl
    rw [k1, e]
    unfold sem
    dsimp only
    rw [show (p.1 * 64 + 24) / 64 = p.1 by omega, show (p.1 * 64 + 24) % 8 = 0 by omega,
      show (p.1 * 64 + 24) / 8 % 8 = 3 by omega, ← h.eqv]
    exact h.far _ _ _ far_out (by rw [R_mul]; exact far_turn _)
  · have hb : Nat.beq q.1 3 = false := by
      rw [Bool.eq_false_iff]; intro hb; have := Nat.eq_of_beq_eq_true hb; omega
    have k1 : key p q = (p.1 * 64 + q.1 * 8 + (q.2 + 6 - p.2) % 6, p.2) := by unfold key; rw [hb]
    have hd := Nat.mod_lt (q.2 + 6 - p.2) (show 0 < 6 by decide)
    have e' : rp q = R (q.2 : ZMod 6) (bs q.1) := ite_eq_right (by omega)
    rw [k1, e, e']
    unfold sem
    dsimp only
    rw [show (p.1 * 64 + q.1 * 8 + (q.2 + 6 - p.2) % 6) / 64 = p.1 by omega,
      show (p.1 * 64 + q.1 * 8 + (q.2 + 6 - p.2) % 6) % 8 = (q.2 + 6 - p.2) % 6 by omega,
      show (p.1 * 64 + q.1 * 8 + (q.2 + 6 - p.2) % 6) / 8 % 8 = q.1 by omega, ← h.eqv, R_mul]
    rw [← diff _ h2 _ h4]

theorem Gs.half (h : Gs G) (a : Node) : G a (-a) = none := by
  have e := h.eqv 3 a (-a)
  rw [R_three, R_three, neg_neg, h.sym] at e
  cases hg : G a (-a) with
  | none => rfl
  | some d =>
    rw [hg] at e
    have : ∀ d : ZMod 6, d ≠ 3 + d := by decide
    exact absurd (Option.some.inj e) (this d)

theorem Gs.blind (h : Gs G) : G (10, 0) (10, 0) = none := by
  rw [h.far _ _ (-(10, 0)) far_out (by decide)]; exact h.half _

theorem nrm_sound (h : Gs G) {p q : ℕ × ℕ} (hp : Cl p) (hq : Cl q) :
    (nrm p q = none ∧ G (rp p) (rp q) = none) ∨
      ∃ k r, nrm p q = some (k, r) ∧ G (rp p) (rp q) = (sem G k).map ((r : ZMod 6) + ·) := by
  have h1 : ∀ p q, Cl p → p.1 < 3 → Cl q → ∃ k r, some (key p q) = some (k, r) ∧
      G (rp p) (rp q) = (sem G k).map ((r : ZMod 6) + ·) := fun p q c a b =>
    ⟨_, _, rfl, (key_sound h a (by rcases c with rfl | c; exacts [by decide, c.2]) b).1⟩
  have h2 : ∀ p q, Cl p → Cl q → q.1 < 3 → ∃ k r, some (key q p) = some (k, r) ∧
      G (rp p) (rp q) = (sem G k).map ((r : ZMod 6) + ·) := fun p q a b c => by
    rw [h.sym]; exact h1 q p b c a
  have le3 : ∀ p, Cl p → p.1 ≤ 3 := fun p hp => by rcases hp with rfl | hp <;> omega
  have l1 := le3 p hp
  have l2 := le3 q hq
  unfold nrm
  cases hb : Nat.beq p.1 q.1 with
  | false =>
    have ne := Nat.ne_of_beq_eq_false hb
    cases hl : Nat.ble p.1 q.1 with
    | true => have := Nat.le_of_ble_eq_true hl; exact Or.inr (h1 p q hp (by omega) hq)
    | false =>
      have : ¬ p.1 ≤ q.1 := fun hc => by rw [Nat.ble_eq_true_of_le hc] at hl; cases hl
      exact Or.inr (h2 p q hp hq (by omega))
  | true =>
    have e := Nat.eq_of_beq_eq_true hb
    cases hc : Nat.beq p.1 3 with
    | true =>
      have e3 := Nat.eq_of_beq_eq_true hc
      left
      refine ⟨rfl, ?_⟩
      unfold rp
      rw [ite_eq_left e3, ite_eq_left (by omega)]; exact h.blind
    | false =>
      have e3 := Nat.ne_of_beq_eq_false hc
      have p6 : p.2 < 6 := by rcases hp with rfl | hp; exacts [absurd rfl e3, hp.2]
      have q6 : q.2 < 6 := by rcases hq with rfl | hq; exacts [absurd e e3, hq.2]
      dsimp only
      split
      · rename_i h3
        left
        refine ⟨rfl, ?_⟩
        have ed := diff _ p6 _ q6
        rw [h3] at ed
        have : rp q = - rp p := by
          unfold rp
          rw [ite_eq_right e3, ite_eq_right (by omega), ← e, ed, ← R_three, R_mul, add_comm]; rfl
        rw [this]; exact h.half _
      · exact Or.inr (h2 p q hp hq (by omega))
      · exact Or.inr (h2 p q hp hq (by omega))
      · exact Or.inr (h1 p q hp (by omega) hq)

theorem dv_add : ∀ v < 6, ∀ r : ℕ, ((((v + r) % 6 : ℕ)) : ZMod 6) = (r : ZMod 6) + (v : ZMod 6) := by
  intro v _ r
  rw [ZMod.natCast_mod, Nat.cast_add, add_comm]

theorem fnd_sound {k r : ℕ} : ∀ {T : List (ℕ × ℕ)}, Val G T → (fnd k r T = .stay → sem G k = none) ∧
    ∀ d, fnd k r T = .go d → d < 6 ∧ (sem G k).map ((r : ZMod 6) + ·) = some (d : ZMod 6)
  | [], _ => ⟨(fun h => by cases h), (fun d h => by cases h)⟩
  | e :: T, hT => by
    unfold fnd
    cases hb : Nat.beq e.1 k with
    | false => exact fnd_sound fun e he => hT e (List.mem_cons_of_mem _ he)
    | true =>
      have hk := Nat.eq_of_beq_eq_true hb
      have h1 := hT e List.mem_cons_self
      rw [hk] at h1
      rw [h1]
      unfold dv val
      cases hv : Nat.ble 6 e.2 with
      | true =>
        have := Nat.le_of_ble_eq_true hv
        rw [ite_eq_right (by omega)]
        exact ⟨fun _ => rfl, fun d h => by cases h⟩
      | false =>
        have h6 : e.2 < 6 := by
          by_contra hc; rw [Nat.ble_eq_true_of_le (by omega)] at hv; cases hv
        rw [ite_eq_left h6]
        refine ⟨(fun h => by cases h), fun d h => ?_⟩
        cases h
        exact ⟨Nat.mod_lt _ (by decide), by rw [Option.map_some, dv_add _ h6]⟩

theorem look_sound (h : Gs G) {T : List (ℕ × ℕ)} (hT : Val G T) {x y : Node} (hx : x ≠ 0) (hy : y ≠ 0) :
    (look T x y = .stay → G x y = none) ∧ ∀ d, look T x y = .go d → d < 6 ∧ G x y = some (d : ZMod 6) := by
  rw [h.rep hx hy]
  unfold look
  rcases nrm_sound h (cl_cd x) (cl_cd y) with ⟨h1, h2⟩ | ⟨k, r, h1, h2⟩
  · rw [h1, h2]; exact ⟨fun _ => rfl, fun d h => by cases h⟩
  · rw [h1, h2]
    exact ⟨fun h => by rw [(fnd_sound hT).1 h]; rfl, (fnd_sound hT).2⟩

/-- Some child of a question is right. -/
theorem ask_sound (G : Node → Node → Option (ZMod 6)) {T : List (ℕ × ℕ)} (hT : Val G T) (k : ℕ) :
    ∃ v ∈ [6, 0, 1, 2, 3, 4, 5], Val G ((k, v) :: T) := by
  have key : ∀ o : Option (ZMod 6), ∃ v ∈ [6, 0, 1, 2, 3, 4, 5], o = dv v := by decide
  obtain ⟨v, hv, e⟩ := key (sem G k)
  refine ⟨v, hv, fun x hx => ?_⟩
  rcases List.mem_cons.1 hx with rfl | hx
  · exact e
  · exact hT x hx

end Look

theorem stp_eq (p : Node) : ∀ d < 6, stp p d = p + dirVec (d : ZMod 6) := by
  intro d hd
  have h : dirVec ((0 : ℕ) : ZMod 6) = (1, 0) ∧ dirVec ((1 : ℕ) : ZMod 6) = (0, 1) ∧ dirVec ((2 : ℕ) : ZMod 6) = (-1, 1) ∧
    dirVec ((3 : ℕ) : ZMod 6) = (-1, 0) ∧ dirVec ((4 : ℕ) : ZMod 6) = (0, -1) ∧ dirVec ((5 : ℕ) : ZMod 6) = (1, -1) := by
    decide
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := h
  interval_cases d <;> simp only [h0, h1, h2, h3, h4, h5] <;> refine Prod.ext ?_ ?_ <;>
    simp [stp, sub_eq_add_neg]

theorem opp_lt (d : ℕ) : opp d < 6 := Nat.mod_lt _ (by decide)
theorem opp_eq (d : ℕ) : ((opp d : ℕ) : ZMod 6) = 3 + (d : ZMod 6) := by
  unfold opp; rw [ZMod.natCast_mod, Nat.cast_add, add_comm]; rfl

theorem eqn_iff {p q : Node} : eqn p q = true ↔ p = q := by
  simp [eqn, Prod.ext_iff]
theorem hx_iff {n : ℤ} {p : Node} : hx n p = true ↔ Hex n p := by
  simp only [hx, Hex, Bool.and_eq_true, decide_eq_true_eq]; tauto
theorem sb_eq (p q : Node) : sb p q = p - q := rfl

/-! ## Schedules that do not lead to the goal -/

section Engine
variable {rule : View 1 → Option (Fin 1) × Silbot.Action} {A : Area} {b : Node}

/-- All rotations are the same; a rule without compass does not see them. -/
abbrev K0 : Fin 3 → ZMod 6 := fun _ => 0

/-- Some fair schedule from the configuration `f` never comes to rest within two hops of `b`. -/
def Lost (rule : View 1 → Option (Fin 1) × Silbot.Action) (A : Area) (b : Node) (f : Conf) : Prop :=
  ∃ ms : ℕ → Mac, (∀ i t, ∃ u ≥ t, (ms u).Has i) ∧
    ∀ t, ¬ ((∀ u ≥ t, sq rule A K0 b ms f u = sq rule A K0 b ms f t) ∧
      ∀ i S, sq rule A K0 b ms f t i = some S → InN2 S.head b)

theorem not_lost {out : View 1 → Finset (List (ZMod 6))} {w : World} (hs : Solves .proximity (alg rule out) w) :
    ¬ Lost rule w.area w.hole (strt w) := by
  rintro ⟨ms, hf, hn⟩
  obtain ⟨t, h⟩ := solved_run (K := K0) hs ms hf
  exact hn t h

theorem Lost.cons {f : Conf} (m : Mac) (h : Lost rule A b (ap rule A K0 b f m)) : Lost rule A b f := by
  obtain ⟨ms, hf, hn⟩ := h
  let ms' : ℕ → Mac := fun t => Nat.casesOn t m ms
  have hs : ∀ t, sq rule A K0 b ms' f (t + 1) = sq rule A K0 b ms (ap rule A K0 b f m) t := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih => rw [OneColourFixedOpp.sq, ih]; rfl
  refine ⟨ms', fun i t => ?_, fun t ⟨hq, hg⟩ => hn t ⟨fun u hu => ?_, ?_⟩⟩
  · obtain ⟨u, hu, h1⟩ := hf i t
    exact ⟨u + 1, by omega, h1⟩
  · rw [← hs, ← hs, hq (u + 1) (by omega), hq (t + 1) (by omega)]
  · rw [← hs, hq (t + 1) (by omega)]; exact hg

theorem Lost.of_list {f : Conf} : ∀ (l : List Mac), Lost rule A b (rn rule A K0 b f l) → Lost rule A b f
  | [], h => h
  | m :: l, h => Lost.cons m (Lost.of_list l h)

/-- **A cycle**: a list of turns in which everybody has a turn leads back to `f`, and `f` is not a final configuration
at the goal. -/
theorem lost_cycle {f : Conf} (L L' : List Mac) (hr : rn rule A K0 b f (L ++ L') = f)
    (hh : ∀ i, ∃ m ∈ L ++ L', Mac.Has m i)
    (hc : rn rule A K0 b f L ≠ f ∨ ∃ i S, f i = some S ∧ ¬ InN2 S.head b) : Lost rule A b f := by
  generalize hM : L ++ L' = M at hr hh
  have hpos : 0 < M.length := by
    obtain ⟨m, hm, -⟩ := hh 0
    exact List.length_pos_of_mem hm
  let ms : ℕ → Mac := fun t => M.getD (t % M.length) .nop
  have h1 : ∀ k j, j < M.length → ms (M.length * k + j) = M.getD j .nop := fun k j hj => by
    simp only [ms, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
  have h2 : ∀ k, sq rule A K0 b ms f (M.length * k) = f → ∀ j ≤ M.length,
      sq rule A K0 b ms f (M.length * k + j) = rn rule A K0 b f (M.take j) := by
    intro k hk j
    induction j with
    | zero => intro _; rw [add_zero, hk]; rfl
    | succ j ih =>
      intro hj
      rw [← add_assoc, OneColourFixedOpp.sq, ih (by omega), h1 k j (by omega), ← List.take_concat_get' M j (by omega), rn_append,
        List.getD_eq_getElem _ _ (by omega)]
      rfl
  have h3 : ∀ k, sq rule A K0 b ms f (M.length * k) = f := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [Nat.mul_succ, h2 k ih _ le_rfl, List.take_length, hr]
  refine ⟨ms, fun i t => ?_, fun t ⟨hq, hg⟩ => ?_⟩
  · obtain ⟨m, hm, hi⟩ := hh i
    obtain ⟨j, hj, e⟩ := List.getElem_of_mem hm
    refine ⟨M.length * t + j, by nlinarith, ?_⟩
    rw [h1 t j hj, List.getD_eq_getElem _ _ hj, e]; exact hi
  · have ht : t ≤ M.length * t := by nlinarith
    have e := (hq _ ht).symm.trans (h3 t)
    rcases hc with hc | ⟨i, S, hS, hn⟩
    · have hl : L.length ≤ M.length := by rw [← hM, List.length_append]; omega
      have e2 := h2 t (h3 t) _ hl
      rw [← hM, List.take_left, hM, hq _ (by omega), e] at e2
      exact hc e2.symm
    · exact hn (hg i S (by rw [e]; exact hS))

/-! ## Contracted configurations, also with dead particles -/

/-- Contracted particles; `none`: the particle is dead. -/
def cn (u : Fin 3 → Option Node) : Conf := fun i => (u i).map fun p => ⟨p, none⟩

/-- The particles are on different nodes. -/
def Dj (u : Fin 3 → Option Node) : Prop := ∀ i j p, u i = some p → u j = some p → i = j

/-- Where a particle at `p` sees particle `j`; a dead one is out of sight. -/
def off (u : Fin 3 → Option Node) (p : Node) (j : Fin 3) : Node :=
  match u j with
  | none => (10, 0)
  | some q => q - p

/-- The decision of the particle `i` at `p`. -/
def dn (rule : View 1 → Option (Fin 1) × Silbot.Action) (u : Fin 3 → Option Node) (i : Fin 3) (p : Node) :
    Option (ZMod 6) := G rule (off u p (i + 1)) (off u p (i + 2))

/-- All nodes within four hops are in the area. -/
def Dp (A : Area) (p : Node) : Prop := ∀ y, Hex 4 y → A.Has (p + y)

variable {u : Fin 3 → Option Node} {i : Fin 3} {p : Node} {d : ZMod 6}

theorem cn_some (h : u i = some p) : cn u i = some ⟨p, none⟩ := by simp [cn, h]

theorem cn_inv {j : Fin 3} {S : Silbot.Shape} (h : cn u j = some S) : u j = some S.head ∧ S.tail = none := by
  unfold cn at h
  cases hj : u j with
  | none => rw [hj] at h; cases h
  | some q => rw [hj] at h; cases h; exact ⟨rfl, rfl⟩

theorem cn_inj (hu : Dj u) : Inj (cn u) := fun a c S T ha hc e => by
  have h1 := (cn_inv ha).1
  rw [e] at h1
  exact hu a c _ h1 (cn_inv hc).1

theorem cn_cell (hu : Dj u) (h : u i = some p) (o : LocalOrientation) {x : Node} (hx : Hex 2 x) :
    pcell (cn u) p o (p + x) = cel (off u p (i + 1)) (off u p (i + 2)) x := by
  unfold pcell cel
  by_cases h0 : x = 0
  · subst h0; simp
  have h1 : p + x ≠ p := fun e => h0 (add_eq_left.1 e)
  rw [ite_eq_right h1, ite_eq_right h0]
  have offe : ∀ j, x = off u p j ↔ u j = some (p + x) := fun j => by
    unfold off
    cases hj : u j with
    | none => exact ⟨(fun e => absurd (show Hex 2 ((10, 0) : Node) from (show x = (10, 0) from e) ▸ hx) far_out), fun e => by cases e⟩
    | some q =>
      simp only [Option.some.injEq]
      exact ⟨fun e => by rw [e]; abel, fun e => by rw [e]; abel⟩
  by_cases hj : ∃ j, u j = some (p + x)
  · obtain ⟨j, hj⟩ := hj
    have hat : (full (cn u)).at (p + x) = some j := at_some (cn_inj hu) (cn_some hj)
    have hs : ((full (cn u)).shape j).tail = none := by simp [full, cn_some hj]
    rw [hat]; dsimp only; rw [hs]
    have hji : i ≠ j := by rintro rfl; rw [h] at hj; exact h1 (Option.some.inj hj).symm
    rw [ite_eq_left]
    rcases fin_two i j hji with rfl | rfl
    · exact Or.inl ((offe _).2 hj)
    · exact Or.inr ((offe _).2 hj)
  · have hat : (full (cn u)).at (p + x) = none := at_none fun j S hS e => hj ⟨j, by rw [(cn_inv hS).1, e]⟩
    rw [hat, ite_eq_right]
    rintro (e | e)
    · exact hj ⟨_, (offe _).1 e⟩
    · exact hj ⟨_, (offe _).1 e⟩

theorem wf_cn (hu : Dj u) (h : u i = some p) (hp : Dp A p) : wf rule A K0 (cn u) i =
    match dn rule u i p with
    | none => .stay
    | some d => .toward (p + dirVec d) := by
  have hS := cn_some h
  have e : ((full (cn u)).shape i) = ⟨p, none⟩ := by simp [full, hS]
  rw [wf_region (H := Un) hS fun x hx => ⟨fun _ => trivial, fun _ => by
    have := hp (x - p) (by simp only [Box, Hex] at *; omega)
    rwa [add_sub_cancel] at this⟩]
  have hc : ∀ x, Hex 2 x → ∀ o, rcell Un (cn u) p o (p + x) = cel (off u p (i + 1)) (off u p (i + 2)) x :=
    fun x hx o => by
      unfold rcell
      rw [ite_eq_right (not_not.2 (show Un _ from trivial))]; exact cn_cell hu h o hx
  have hv : rview Un (cn u) i ⟨0, false⟩ = vue (off u p (i + 1)) (off u p (i + 2)) 0 := by
    have g : ∀ d : ZMod 6, (⟨0, false⟩ : LocalOrientation).toGlobal d = 0 + d := fun _ => rfl
    unfold rview vue
    simp only [e, g, View.mk.injEq]
    refine ⟨funext fun d => hc _ ?_ _, funext fun d => funext fun e => ?_, rfl⟩
    · have := hex_dir (0 + d); simp only [Hex] at *; omega
    · rw [add_assoc]; exact hc _ (hex_plus (hex_dir _) (hex_dir _)) _
  unfold rdec
  rw [ite_eq_left rfl]
  show clip Un (aim p 0 (rule (rview Un (cn u) i ⟨0, false⟩)).2) = _
  rw [hv, aim_out]; rfl

/-- Particle `i` is expanded toward `x`. -/
def xn (u : Fin 3 → Option Node) (i : Fin 3) (p x : Node) : Conf := Function.update (cn u) i (some ⟨p, some x⟩)

theorem push_out (h : u i = some p) (hb : p ≠ b) (d : ZMod 6) :
    push b (cn u) i (.toward (p + dirVec d)) = xn u i p (p + dirVec d) := by
  unfold push
  rw [cn_some h]
  have : ¬ Edg (cn u) p (p + dirVec d) := by
    rintro ⟨j, h | h⟩ <;> · have := (cn_inv h).2; cases this
  have e : mv (cn u) ⟨p, none⟩ (.toward (p + dirVec d)) = ⟨p, some (p + dirVec d)⟩ := by
    unfold mv; exact ite_eq_left ⟨⟨d, rfl⟩, this⟩
  dsimp only
  rw [e, ite_eq_right hb]; rfl

theorem push_stay (h : u i = some p) (hb : p ≠ b) : push b (cn u) i .stay = cn u := by
  unfold push
  rw [cn_some h]
  show Function.update (cn u) i (if p = b then none else some ⟨p, none⟩) = _
  rw [ite_eq_right hb, ← cn_some h, Function.update_eq_self]

/-- A particle whose decision is to stay changes nothing. -/
theorem ap_stay (hu : Dj u) (h : ∀ p, u i = some p → Dp A p ∧ p ≠ b ∧ dn rule u i p = none) :
    ap rule A K0 b (cn u) (.one i) = cn u := by
  cases hi : u i with
  | none => exact ap_dead (by simp [cn, hi])
  | some p =>
    obtain ⟨h1, h2, h3⟩ := h p hi
    simp only [ap]
    rw [wf_cn hu hi h1, h3]; exact push_stay hi h2

theorem ap_out (hu : Dj u) (h : u i = some p) (hp : Dp A p) (hb : p ≠ b) (hd : dn rule u i p = some d) :
    ap rule A K0 b (cn u) (.one i) = xn u i p (p + dirVec d) := by
  simp only [ap]
  rw [wf_cn hu h hp, hd]; exact push_out h hb d

theorem ap_in {x : Node} (h : u i = some p) (hx : ∀ j, u j ≠ some x) :
    ap rule A K0 b (xn u i p x) (.one i) = cn (Function.update u i (if x = b then none else some x)) := by
  have hS : xn u i p x i = some ⟨p, some x⟩ := Function.update_self _ _ _
  have ho : ¬ Occ (xn u i p x) x := by
    rintro ⟨j, hj⟩
    by_cases hji : j = i
    · subst hji
      rw [hS] at hj
      exact hx j (by rw [h]; exact hj)
    · unfold xn at hj
      rw [Function.update_of_ne hji] at hj
      unfold cn at hj
      cases hq : u j with
      | none => rw [hq] at hj; cases hj
      | some q => rw [hq] at hj; exact hx j (by rw [hq]; exact hj)
  simp only [ap, push, hS]
  have e : mv (xn u i p x) ⟨p, some x⟩ (wf rule A K0 (xn u i p x) i) = ⟨x, none⟩ := by
    unfold mv; exact ite_eq_right ho
  rw [e]
  unfold xn
  rw [Function.update_idem]
  funext j
  by_cases hji : j = i
  · subst hji
    unfold cn
    rw [Function.update_self, Function.update_self]
    split_ifs <;> rfl
  · unfold cn
    rw [Function.update_of_ne hji, Function.update_of_ne hji]

/-- **One particle moves**: it looks, expands and contracts. -/
theorem rn_one (hu : Dj u) (h : u i = some p) (hp : Dp A p) (hb : p ≠ b) (hd : dn rule u i p = some d)
    (hx : ∀ j, u j ≠ some (p + dirVec d)) : rn rule A K0 b (cn u) [.one i, .one i] =
      cn (Function.update u i (if p + dirVec d = b then none else some (p + dirVec d))) := by
  show ap rule A K0 b (ap rule A K0 b (cn u) (.one i)) (.one i) = _
  rw [ap_out hu h hp hb hd, ap_in h hx]

/-- **Two particles move at the same time**: both look, both expand, both contract. -/
theorem rn_two {j : Fin 3} {q : Node} {e : ZMod 6} (hij : i ≠ j) (hu : Dj u) (h : u i = some p) (h' : u j = some q)
    (hp : Dp A p) (hq : Dp A q) (hb : p ≠ b) (hb' : q ≠ b) (hd : dn rule u i p = some d) (he : dn rule u j q = some e)
    (hx : ∀ l, u l ≠ some (p + dirVec d)) (hy : ∀ l, u l ≠ some (q + dirVec e)) (hxy : p + dirVec d ≠ q + dirVec e) :
    rn rule A K0 b (cn u) [.two i j hij, .two i j hij] =
      cn (Function.update (Function.update u i (if p + dirVec d = b then none else some (p + dirVec d))) j
        (if q + dirVec e = b then none else some (q + dirVec e))) := by
  generalize hX : p + dirVec d = x at *
  generalize hY : q + dirVec e = y at *
  have hpq : p ≠ q := fun e => hij (hu i j p h (by rw [h', e]))
  let f : Conf := Function.update (Function.update (cn u) i (some ⟨p, some x⟩)) j (some ⟨q, some y⟩)
  have s1 : ap rule A K0 b (cn u) (.two i j hij) = f := by
    simp only [ap]
    rw [wf_cn hu h hp, wf_cn hu h' hq, hd, he]
    dsimp only
    rw [push_out h hb, hX, hY]
    have hS : xn u i p x j = some ⟨q, none⟩ := by
      unfold xn; rw [Function.update_of_ne hij.symm]; exact cn_some h'
    have hE : ¬ Edg (xn u i p x) q y := by
      rintro ⟨l, hl⟩
      by_cases hli : l = i
      · subst hli
        unfold xn at hl
        rw [Function.update_self] at hl
        rcases hl with hl | hl <;> cases hl
        · exact hpq rfl
        · exact hy l h
      · unfold xn at hl
        rw [Function.update_of_ne hli] at hl
        rcases hl with hl | hl <;> · have := (cn_inv hl).2; cases this
    unfold push
    rw [hS]
    have : mv (xn u i p x) ⟨q, none⟩ (.toward y) = ⟨q, some y⟩ := by
      unfold mv; exact ite_eq_left ⟨⟨e, hY.symm⟩, hE⟩
    dsimp only
    rw [this, ite_eq_right hb']; rfl
  have fi : f i = some ⟨p, some x⟩ := by simp only [f]; rw [Function.update_of_ne hij, Function.update_self]
  have fj : f j = some ⟨q, some y⟩ := Function.update_self _ _ _
  have fl : ∀ l, l ≠ i → l ≠ j → f l = cn u l := fun l h1 h2 => by
    simp only [f]; rw [Function.update_of_ne h2, Function.update_of_ne h1]
  have wi : wf rule A K0 f i = .stay := by unfold wf; rw [fi]; rfl
  have wj : wf rule A K0 f j = .stay := by unfold wf; rw [fj]; rfl
  have free : ∀ l z, l ≠ i → l ≠ j → (∀ l, u l ≠ some z) → (f l).map (·.head) ≠ some z := fun l z h1 h2 hz hl => by
    rw [fl l h1 h2] at hl
    unfold cn at hl
    cases hq : u l with
    | none => rw [hq] at hl; cases hl
    | some r => rw [hq] at hl; exact hz l (by rw [hq]; exact hl)
  show ap rule A K0 b (ap rule A K0 b (cn u) (.two i j hij)) (.two i j hij) = _
  rw [s1]
  simp only [ap]
  rw [wi, wj]
  have o1 : ¬ Occ f x := by
    rintro ⟨l, hl⟩
    by_cases h1 : l = i
    · subst h1; rw [fi] at hl; exact hx l (by rw [h]; exact hl)
    by_cases h2 : l = j
    · subst h2; rw [fj] at hl; exact hx l (by rw [h']; exact hl)
    · exact free l x h1 h2 hx hl
  let f' : Conf := Function.update f i (if x = b then none else some ⟨x, none⟩)
  have p1 : push b f i .stay = f' := by
    unfold push; rw [fi]
    have : mv f ⟨p, some x⟩ .stay = ⟨x, none⟩ := by unfold mv; exact ite_eq_right o1
    dsimp only; rw [this]
  have fj' : f' j = some ⟨q, some y⟩ := by simp only [f']; rw [Function.update_of_ne hij.symm, fj]
  have o2 : ¬ Occ f' y := by
    rintro ⟨l, hl⟩
    by_cases h1 : l = i
    · subst h1
      simp only [f', Function.update_self] at hl
      split_ifs at hl
      · cases hl
      · exact hxy (Option.some.inj hl)
    by_cases h2 : l = j
    · subst h2; rw [fj'] at hl; exact hy l (by rw [h']; exact hl)
    · simp only [f'] at hl
      rw [Function.update_of_ne h1] at hl
      exact free l y h1 h2 hy hl
  have p2 : push b f' j .stay = Function.update f' j (if y = b then none else some ⟨y, none⟩) := by
    unfold push; rw [fj']
    have : mv f' ⟨q, some y⟩ .stay = ⟨y, none⟩ := by unfold mv; exact ite_eq_right o2
    dsimp only; rw [this]
  rw [p1, p2]
  funext l
  by_cases h2 : l = j
  · subst h2; unfold cn; rw [Function.update_self, Function.update_self]; split_ifs <;> rfl
  by_cases h1 : l = i
  · subst h1; unfold cn; simp only [f']
    rw [Function.update_of_ne h2, Function.update_of_ne h2, Function.update_self, Function.update_self]
    split_ifs <;> rfl
  · unfold cn; simp only [f']
    rw [Function.update_of_ne h2, Function.update_of_ne h2, Function.update_of_ne h1, Function.update_of_ne h1,
      fl l h1 h2]; rfl

/-- **Rest away from the goal.** -/
theorem lost_rest (hu : Dj u) (h : ∀ i p, u i = some p → Dp A p ∧ p ≠ b ∧ dn rule u i p = none)
    (hn : ∃ i p, u i = some p ∧ ¬ InN2 p b) : Lost rule A b (cn u) := by
  have e : ∀ i, ap rule A K0 b (cn u) (.one i) = cn u := fun i => ap_stay hu (h i)
  obtain ⟨i, p, hi, hp⟩ := hn
  refine lost_cycle [.one 0, .one 1, .one 2] [] ?_ (fun i => ⟨.one i, by fin_cases i <;> simp, rfl⟩)
    (Or.inr ⟨i, ⟨p, none⟩, cn_some hi, hp⟩)
  simp only [rn, List.append_nil, List.foldl, e]

end Engine

/-! ## The survivors after a death -/

/-- The plane, turned by `g` and moved by `v`. -/
def Tr (v : Node) (g : ZMod 6) (x : Node) : Node := v + R g x

section Tr
variable {v : Node} {g : ZMod 6}

theorem Tr_sub (p q : Node) : Tr v g q - Tr v g p = R g (q - p) := by unfold Tr; rw [R_sub]; abel
theorem Tr_inj {p q : Node} : Tr v g p = Tr v g q ↔ p = q := by unfold Tr; rw [add_right_inj, R_inj]
theorem Tr_dir (p : Node) (d : ZMod 6) : Tr v g (p + dirVec d) = Tr v g p + dirVec (g + d) := by
  unfold Tr; rw [R_add, R_dir, add_assoc]
theorem Tr_stp (p : Node) {d : ℕ} (hd : d < 6) : Tr v g (stp p d) = Tr v g p + dirVec (g + (d : ZMod 6)) := by
  rw [stp_eq p d hd, Tr_dir]

theorem hex_of_inN2 {p b : Node} (h : InN2 p b) : Hex 2 (b - p) := by
  obtain ⟨-, d, h | ⟨e, h⟩⟩ := h
  · have := hex_dir d
    rw [h, add_sub_cancel_left]; simp only [Hex] at *; omega
  · rw [h, add_assoc, add_sub_cancel_left]; exact hex_plus (hex_dir _) (hex_dir _)

theorem hex_back {n : ℤ} {x : Node} (h : Hex n (R g x)) : Hex n x := by
  have := R_hex h (-g)
  rwa [R_mul, neg_add_cancel, R_zero] at this

theorem not_near {p b : Node} (h : ¬ Hex 2 (b - p)) : ¬ InN2 (Tr v g p) (Tr v g b) := fun h' =>
  h (hex_back (by rw [← Tr_sub (v := v)]; exact hex_of_inN2 h'))
end Tr

/-- Two survivors. -/
def pu (y z : Fin 3) (p q : Node) : Fin 3 → Option Node := fun j => if j = y then some p else if j = z then some q else none
/-- One survivor. -/
def lu (z : Fin 3) (q : Node) : Fin 3 → Option Node := fun j => if j = z then some q else none

theorem pu_swap {y z : Fin 3} (h : y ≠ z) (p q : Node) : pu y z p q = pu z y q p := by
  funext j; unfold pu
  by_cases h1 : j = y
  · subst h1; rw [ite_eq_left rfl, ite_eq_right h, ite_eq_left rfl]
  · by_cases h2 : j = z
    · subst h2; rw [ite_eq_right h1, ite_eq_left rfl, ite_eq_left rfl]
    · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h2, ite_eq_right h1]

theorem pu_y (y z : Fin 3) (p q : Node) : pu y z p q y = some p := ite_eq_left rfl
theorem pu_z {y z : Fin 3} (h : y ≠ z) (p q : Node) : pu y z p q z = some q := by rw [pu_swap h]; exact pu_y _ _ _ _

theorem pu_cases {y z j : Fin 3} {p q r : Node} (h : pu y z p q j = some r) : (j = y ∧ r = p) ∨ (j = z ∧ r = q) := by
  unfold pu at h
  split_ifs at h with h1 h2
  · exact Or.inl ⟨h1, (Option.some.inj h).symm⟩
  · exact Or.inr ⟨h2, (Option.some.inj h).symm⟩

theorem pu_dj {y z : Fin 3} {p q : Node} (h : p ≠ q) : Dj (pu y z p q) := fun i j r hi hj => by
  rcases pu_cases hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases pu_cases hj with ⟨rfl, e⟩ | ⟨rfl, e⟩
  · rfl
  · exact absurd e h
  · exact absurd e.symm h
  · rfl

theorem pu_free {y z : Fin 3} {p q x : Node} (h1 : x ≠ p) (h2 : x ≠ q) (j : Fin 3) : pu y z p q j ≠ some x := fun h => by
  rcases pu_cases h with ⟨-, e⟩ | ⟨-, e⟩
  · exact h1 e
  · exact h2 e

theorem pu_up {y z : Fin 3} (p q : Node) (o : Option Node) : Function.update (pu y z p q) y o =
    fun j => if j = y then o else if j = z then some q else none := by
  funext j
  by_cases h : j = y
  · subst h; rw [Function.update_self, ite_eq_left rfl]
  · rw [Function.update_of_ne h, ite_eq_right h]; unfold pu; rw [ite_eq_right h]

theorem lu_eq {y z : Fin 3} (h : y ≠ z) (q : Node) : (fun j => if j = y then none else if j = z then some q else none) = lu z q := by
  funext j
  unfold lu
  by_cases h1 : j = y
  · subst h1; rw [ite_eq_left rfl, ite_eq_right h]
  · rw [ite_eq_right h1]

theorem lu_eq' (y z : Fin 3) (q : Node) : (fun j => if j = y then some q else if j = z then none else none) = lu y q := by
  funext j; unfold lu; simp only [ite_self]

theorem m34 {p : Node} (h : Hex 3 p) : Hex 4 p := by simp only [Hex] at *; omega

section Pair
variable {rule : View 1 → Option (Fin 1) × Silbot.Action} {A : Area} {v : Node} {g : ZMod 6}

theorem dn_pu (hG : Gs (G rule)) {y z : Fin 3} (h : y ≠ z) (p q : Node) :
    dn rule (pu y z p q) y p = G rule (q - p) (10, 0) := by
  have hn : ∀ j, j ≠ y → j ≠ z → off (pu y z p q) p j = (10, 0) := fun j h1 h2 => by
    unfold off pu; rw [ite_eq_right h1, ite_eq_right h2]
  have hz : off (pu y z p q) p z = q - p := by unfold off; rw [pu_z h]
  obtain ⟨f1, f2, f3⟩ := fin_ne y
  unfold dn
  rcases fin_two y z h with rfl | rfl
  · rw [hz, hn _ f2 f3.symm]
  · rw [hz, hn _ f1 f3, hG.sym]

theorem dn_lu (hG : Gs (G rule)) (z : Fin 3) (q : Node) : dn rule (lu z q) z q = none := by
  have hn : ∀ j, j ≠ z → off (lu z q) q j = (10, 0) := fun j h1 => by unfold off lu; rw [ite_eq_right h1]
  unfold dn
  rw [hn _ (fin_ne z).1, hn _ (fin_ne z).2.1]; exact hG.blind

/-- The decisions of the two survivors: they are opposite. -/
theorem two_dec (hG : Gs (G rule)) {T : List (ℕ × ℕ)} (hT : Val (G rule) T) {p q : Node} (hpq : p ≠ q) :
    (look T (sb q p) far = .stay → G rule (Tr v g q - Tr v g p) (10, 0) = none ∧
      G rule (Tr v g p - Tr v g q) (10, 0) = none) ∧
    ∀ d, look T (sb q p) far = .go d → d < 6 ∧ G rule (Tr v g q - Tr v g p) (10, 0) = some (g + (d : ZMod 6)) ∧
      G rule (Tr v g p - Tr v g q) (10, 0) = some (g + ((opp d : ℕ) : ZMod 6)) := by
  have hs := look_sound hG hT (x := sb q p) (y := far) (sub_ne_zero.2 hpq.symm) (by decide)
  have e1 : G rule (Tr v g q - Tr v g p) (10, 0) = (G rule (sb q p) far).map (g + ·) := by
    rw [Tr_sub, ← hG.eqv]; exact hG.far _ _ _ far_out (far_turn _)
  have e2 : G rule (Tr v g p - Tr v g q) (10, 0) = (G rule (Tr v g q - Tr v g p) (10, 0)).map (3 + ·) := by
    rw [← hG.eqv, R_three, neg_sub]; exact hG.far _ _ _ far_out (far_turn _)
  refine ⟨fun h => ?_, fun d h => ?_⟩
  · rw [e2, e1, hs.1 h]; exact ⟨rfl, rfl⟩
  · obtain ⟨h1, h2⟩ := hs.2 d h
    rw [e2, e1, h2, opp_eq]
    refine ⟨h1, rfl, ?_⟩
    simp only [Option.map_some]; congr 1; ring

variable (hG : Gs (G rule)) (hA : ∀ p, Hex 4 p → Dp A (Tr v g p)) {T : List (ℕ × ℕ)} (hT : Val (G rule) T) {b : Node}
include hG hA hT

omit hT in
theorem lone_sound {q : Node} (hq : Hex 4 q) (hb : q ≠ b) (h : lone q b = .bad) (z : Fin 3) :
    Lost rule A (Tr v g b) (cn (lu z (Tr v g q))) := by
  have hn : ¬ Hex 2 (b - q) := fun hc => by
    unfold lone at h; rw [sb_eq, hx_iff.2 hc] at h; cases h
  have hu : ∀ {i p}, lu z (Tr v g q) i = some p → i = z ∧ p = Tr v g q := fun {i p} hi => by
    unfold lu at hi; split_ifs at hi with h1
    exact ⟨h1, (Option.some.inj hi).symm⟩
  refine lost_rest (fun i j p hi hj => (hu hi).1.trans (hu hj).1.symm) (fun i p hi => ?_)
    ⟨z, _, ite_eq_left rfl, not_near hn⟩
  obtain ⟨rfl, rfl⟩ := hu hi
  exact ⟨hA q hq, fun e => hb (Tr_inj.1 e), dn_lu hG _ _⟩

/-- Both survivors move at the same time. -/
theorem sync {p q : Node} (hpq : p ≠ q) (hp : Hex 3 p) (hq : Hex 3 q) (hpb : p ≠ b) (hqb : q ≠ b) {d : ℕ}
    (hd : look T (sb q p) far = .go d) (h1 : stp p d ≠ q) (h2 : stp p d ≠ stp q (opp d)) {y z : Fin 3} (hyz : y ≠ z) :
    rn rule A K0 (Tr v g b) (cn (pu y z (Tr v g p) (Tr v g q))) [.two y z hyz, .two y z hyz] =
      cn (fun j => if j = y then (if stp p d = b then none else some (Tr v g (stp p d))) else
        if j = z then (if stp q (opp d) = b then none else some (Tr v g (stp q (opp d)))) else none) := by
  obtain ⟨d6, g1, g2⟩ := (two_dec (v := v) (g := g) hG hT hpq).2 d hd
  have o6 := opp_lt d
  have ne : ∀ (p : Node) (d : ℕ), d < 6 → stp p d ≠ p := fun p d h e => by
    rw [stp_eq p d h, add_eq_left] at e
    exact absurd e (dirVec_ne _)
  have h3 : stp q (opp d) ≠ p := fun e => h1 (by
    rw [stp_eq _ _ o6, opp_eq] at e
    have : ∀ d : ZMod 6, dirVec (3 + d) + dirVec d = 0 := by decide
    rw [stp_eq _ _ d6, ← e, add_assoc, this, add_zero])
  have hT' : ∀ {a c : Node}, a ≠ c → Tr v g a ≠ Tr v g c := fun h e => h (Tr_inj.1 e)
  rw [rn_two hyz (pu_dj (hT' hpq)) (pu_y _ _ _ _) (pu_z hyz _ _) (hA p (m34 hp)) (hA q (m34 hq)) (hT' hpb) (hT' hqb)
    (by rw [dn_pu hG hyz]; exact g1) (by rw [pu_swap hyz, dn_pu hG hyz.symm]; exact g2)
    (by rw [← Tr_stp p d6]; exact pu_free (hT' (ne _ _ d6)) (hT' h1))
    (by rw [← Tr_stp q o6]; exact pu_free (hT' h3) (hT' (ne _ _ o6)))
    (by rw [← Tr_stp p d6, ← Tr_stp q o6]; exact hT' h2)]
  rw [← Tr_stp p d6, ← Tr_stp q o6, pu_up]
  simp only [Tr_inj]
  congr 1
  funext j
  by_cases hz : j = z
  · subst hz; rw [Function.update_self, ite_eq_right hyz.symm, ite_eq_left rfl]
  · rw [Function.update_of_ne hz]
    by_cases hy : j = y
    · rw [ite_eq_left hy, ite_eq_left hy]
    · rw [ite_eq_right hy, ite_eq_right hy, ite_eq_right hz, ite_eq_right hz]

theorem cyc_sound {p q : Node} {y z : Fin 3} (hyz : y ≠ z) : ∀ (n : ℕ) (x x' : Node), x ≠ x' → x ≠ b → x' ≠ b →
    cyc T b p q n x x' = .bad → ∃ L, rn rule A K0 (Tr v g b) (cn (pu y z (Tr v g x) (Tr v g x'))) L =
      cn (pu y z (Tr v g p) (Tr v g q))
  | 0, _, _, _, _, _, h => by cases h
  | n + 1, x, x', hne, hb, hb', h => by
    unfold cyc at h
    split at h
    · rename_i he
      rw [Bool.and_eq_true, eqn_iff, eqn_iff] at he
      exact ⟨[], by rw [he.1, he.2]; rfl⟩
    split at h
    · cases h
    rename_i hx
    rw [Bool.and_eq_true, hx_iff, hx_iff] at hx
    split at h
    swap
    · cases h
    rename_i d hd
    split at h
    · cases h
    rename_i hc
    have ff : ∀ {p q : Node}, eqn p q = false → p ≠ q := fun h e => by rw [eqn_iff.2 e] at h; cases h
    rw [Bool.or_eq_false_iff, Bool.or_eq_false_iff, Bool.or_eq_false_iff] at hc
    obtain ⟨⟨⟨c1, c2⟩, c3⟩, c4⟩ := hc
    replace c1 := ff c1; replace c2 := ff c2; replace c3 := ff c3; replace c4 := ff c4
    obtain ⟨L, hL⟩ := cyc_sound hyz n _ _ c2 c3 c4 h
    refine ⟨[.two y z hyz, .two y z hyz] ++ L, ?_⟩
    rw [rn_append, sync hG hA hT hne hx.1 hx.2 hb hb' hd c1 c2 hyz, ite_eq_right c3, ite_eq_right c4]
    exact hL

omit hG hA hT in
theorem or_bad {r : Rs} {k : Unit → Rs} (h : r.or k = .bad) : r = .bad ∨ k () = .bad := by
  cases r with
  | bad => exact Or.inl rfl
  | ask k => cases h
  | ok => exact Or.inr h

/-- **If the table says `bad`, some schedule after the death does not lead to the goal.** -/
theorem pr_sound : ∀ (n : ℕ) (p q : Node), p ≠ q → p ≠ b → q ≠ b → pr T b n p q = .bad → ∀ y z : Fin 3, y ≠ z →
    Lost rule A (Tr v g b) (cn (pu y z (Tr v g p) (Tr v g q)))
  | 0, _, _, _, _, _, h => by cases h
  | n + 1, p, q, hpq, hpb, hqb, h => by
    intro y z hyz
    have hT' : ∀ {a c : Node}, a ≠ c → Tr v g a ≠ Tr v g c := fun h e => h (Tr_inj.1 e)
    have hdj : Dj (pu y z (Tr v g p) (Tr v g q)) := pu_dj (hT' hpq)
    unfold pr at h
    split at h
    · cases h
    rename_i hx
    rw [Bool.and_eq_true, hx_iff, hx_iff] at hx
    obtain ⟨hp, hq⟩ := hx
    split at h
    · cases h
    · -- both rest
      rename_i hs
      obtain ⟨g1, g2⟩ := (two_dec (v := v) (g := g) hG hT hpq).1 hs
      split at h
      · cases h
      rename_i hn
      refine lost_rest hdj (fun i r hi => ?_) ?_
      · rcases pu_cases hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨hA p (m34 hp), hT' hpb, by rw [dn_pu hG hyz]; exact g1⟩
        · exact ⟨hA q (m34 hq), hT' hqb, by rw [pu_swap hyz, dn_pu hG hyz.symm]; exact g2⟩
      · rw [Bool.and_eq_false_iff] at hn
        rcases hn with hn | hn
        · exact ⟨y, _, pu_y _ _ _ _, not_near fun hc => by rw [sb_eq, hx_iff.2 hc] at hn; cases hn⟩
        · exact ⟨z, _, pu_z hyz _ _, not_near fun hc => by rw [sb_eq, hx_iff.2 hc] at hn; cases hn⟩
    · rename_i d hd
      obtain ⟨d6, g1, g2⟩ := (two_dec (v := v) (g := g) hG hT hpq).2 d hd
      have o6 := opp_lt d
      split at h
      · cases h
      rename_i h1
      rw [Bool.eq_false_iff, ne_eq, eqn_iff] at h1
      have ne : ∀ (p : Node) (d : ℕ), d < 6 → stp p d ≠ p := fun p d h e => by
        rw [stp_eq p d h, add_eq_left] at e
        exact absurd e (dirVec_ne _)
      have h3 : stp q (opp d) ≠ p := fun e => h1 (by
        rw [stp_eq _ _ o6, opp_eq] at e
        have : ∀ d : ZMod 6, dirVec (3 + d) + dirVec d = 0 := by decide
        rw [stp_eq _ _ d6, ← e, add_assoc, this, add_zero])
      have hex : ∀ {p : Node} {d : ℕ}, d < 6 → Hex 3 p → Hex 4 (stp p d) := fun {p d} h hp => by
        rw [stp_eq p d h]; exact hex_plus hp (hex_dir _)
      rcases or_bad h with h | h
      · -- the first one moves
        refine Lost.of_list [.one y, .one y] ?_
        rw [rn_one hdj (pu_y _ _ _ _) (hA p (m34 hp)) (hT' hpb) (by rw [dn_pu hG hyz]; exact g1)
          (by rw [← Tr_stp p d6]; exact pu_free (hT' (ne _ _ d6)) (hT' h1)), ← Tr_stp p d6, pu_up]
        simp only [Tr_inj]
        split at h
        · rename_i e; rw [eqn_iff] at e
          rw [ite_eq_left e, lu_eq hyz]; exact lone_sound hG hA (m34 hq) hqb h z
        · rename_i e; rw [Bool.eq_false_iff, ne_eq, eqn_iff] at e
          rw [ite_eq_right e]; exact pr_sound n _ _ h1 e hqb h y z hyz
      rcases or_bad h with h | h
      · -- the second one moves
        refine Lost.of_list [.one z, .one z] ?_
        rw [pu_swap hyz] at hdj ⊢
        rw [rn_one hdj (pu_y _ _ _ _) (hA q (m34 hq)) (hT' hqb) (by rw [dn_pu hG hyz.symm]; exact g2)
          (by rw [← Tr_stp q o6]; exact pu_free (hT' (ne _ _ o6)) (hT' h3)), ← Tr_stp q o6, pu_up]
        simp only [Tr_inj]
        split at h
        · rename_i e; rw [eqn_iff] at e
          rw [ite_eq_left e, lu_eq hyz.symm]; exact lone_sound hG hA (m34 hp) hpb h y
        · rename_i e; rw [Bool.eq_false_iff, ne_eq, eqn_iff] at e
          rw [ite_eq_right e]
          have := pr_sound n _ _ h3.symm hpb e h y z hyz
          rw [pu_swap hyz] at this; exact this
      -- both move
      split at h
      · cases h
      rename_i h2
      rw [Bool.eq_false_iff, ne_eq, eqn_iff] at h2
      have hs := sync hG hA hT hpq hp hq hpb hqb hd h1 h2 hyz
      split at h
      · rename_i e; rw [eqn_iff] at e
        have e' : stp q (opp d) ≠ b := fun e' => h2 (e.trans e'.symm)
        refine Lost.of_list [.two y z hyz, .two y z hyz] ?_
        rw [hs, ite_eq_left e, ite_eq_right e', lu_eq hyz]
        exact lone_sound hG hA (hex o6 hq) e' h z
      rename_i e; rw [Bool.eq_false_iff, ne_eq, eqn_iff] at e
      split at h
      · rename_i e'; rw [eqn_iff] at e'
        refine Lost.of_list [.two y z hyz, .two y z hyz] ?_
        rw [hs, ite_eq_left e', ite_eq_right e, lu_eq']
        exact lone_sound hG hA (hex d6 hp) e h y
      rename_i e'; rw [Bool.eq_false_iff, ne_eq, eqn_iff] at e'
      rw [ite_eq_right e, ite_eq_right e'] at hs
      rcases or_bad h with h | h
      · refine Lost.of_list [.two y z hyz, .two y z hyz] ?_
        rw [hs]; exact pr_sound n _ _ h2 e e' h y z hyz
      · obtain ⟨L, hL⟩ := cyc_sound hG hA hT hyz 7 _ _ h2 e e' h
        obtain ⟨w, hwy, hwz, hw⟩ : ∃ w : Fin 3, w ≠ y ∧ w ≠ z ∧ ∀ i, i = w ∨ i = y ∨ i = z :=
          (by decide : ∀ y z : Fin 3, y ≠ z → ∃ w, w ≠ y ∧ w ≠ z ∧ ∀ i, i = w ∨ i = y ∨ i = z) y z hyz
        have hdead : ap rule A K0 (Tr v g b) (cn (pu y z (Tr v g p) (Tr v g q))) (.one w) =
            cn (pu y z (Tr v g p) (Tr v g q)) := ap_dead (by
          unfold cn pu; rw [ite_eq_right hwy, ite_eq_right hwz]; rfl)
        have h0 : rn rule A K0 (Tr v g b) (cn (pu y z (Tr v g p) (Tr v g q))) [.one w, .two y z hyz, .two y z hyz] =
            cn (pu y z (Tr v g (stp p d)) (Tr v g (stp q (opp d)))) := by
          rw [← List.singleton_append, rn_append]
          show rn rule A K0 _ (ap rule A K0 _ _ (.one w)) _ = _
          rw [hdead, hs]; rfl
        refine lost_cycle [.one w, .two y z hyz, .two y z hyz] L (by rw [rn_append, h0, hL]) (fun i => ?_)
          (Or.inl fun hc => ?_)
        · rcases hw i with rfl | rfl | rfl
          · exact ⟨.one i, by simp, rfl⟩
          · exact ⟨.two i z hyz, by simp, Or.inl rfl⟩
          · exact ⟨.two y i hyz, by simp, Or.inr rfl⟩
        · rw [h0] at hc
          have h7 := congrFun hc y
          rw [cn_some (pu_y _ _ _ _), cn_some (pu_y _ _ _ _)] at h7
          exact hT' (ne p d d6) (congrArg (fun S => S.head) (Option.some.inj h7))

end Pair

/-! ## The group of three: the checker is correct -/

/-- The nodes of a configuration of the checker. -/
def gt (s : Tp) : Fin 3 → Node := ![s.1, s.2.1, s.2.2]

theorem eq3_iff {s t : Tp} : eq3 s t = true ↔ s = t := by
  obtain ⟨a, b, c⟩ := s; obtain ⟨a', b', c'⟩ := t
  simp only [eq3, Bool.and_eq_true, eqn_iff, Prod.mk.injEq, and_assoc]

section Main
variable {rule : View 1 → Option (Fin 1) × Silbot.Action} {A : Area} {v : Node} {g : ZMod 6} {π : Fin 3 → Fin 3}
  {s0 : Fin 3 → Node}

/-- The nodes of the particles. The checker has the plane without `Tr` and the particles in the order `π`. -/
def pos (v : Node) (g : ZMod 6) (π : Fin 3 → Fin 3) (s : Tp) : Fin 3 → Node := fun i => Tr v g (gt s (π i))
def ac (v : Node) (g : ZMod 6) (π : Fin 3 → Fin 3) (s : Tp) : Fin 3 → Option Node := fun i => some (pos v g π s i)

/-- What holds along the branch of the checker, if the rule solves every instance on the area `A` from `s0`. -/
structure Iv (rule : View 1 → Option (Fin 1) × Silbot.Action) (A : Area) (v : Node) (g : ZMod 6) (π : Fin 3 → Fin 3)
    (s0 : Fin 3 → Node) (s : Tp) (vis : List Node) (mem : List Tp) : Prop where
  inj : Function.Injective (gt s)
  bd : ∀ x ∈ vis, Hex 3 x
  on : ∀ i, gt s i ∈ vis
  rch : ∃ τ n, tflow rule K0 A.Has τ (con s0) n = con (pos v g π s)
  win : ∀ b, b ∉ vis → Hex 6 b → ¬ Lost rule A (Tr v g b) (cn (ac v g π s))
  mem : ∀ t ∈ mem, ∃ L, rn rule A K0 (Tr v g (6, 0)) (cn (ac v g π t)) L = cn (ac v g π s) ∧ ∀ i, ∃ m ∈ L, Mac.Has m i

/-- The decision of particle `m` in a configuration of the checker. -/
def gd (rule : View 1 → Option (Fin 1) × Silbot.Action) (s : Tp) (m : Fin 3) : Option (ZMod 6) :=
  G rule (gt s (m + 1) - gt s m) (gt s (m + 2) - gt s m)

theorem dn_ac (hG : Gs (G rule)) (hπ : π ∈ perms) (s : Tp) (i : Fin 3) :
    dn rule (ac v g π s) i (pos v g π s i) = (gd rule s (π i)).map (g + ·) := by
  have e : ∀ j, off (ac v g π s) (pos v g π s i) j = R g (gt s (π j) - gt s (π i)) := fun j => Tr_sub _ _
  unfold dn gd
  rw [e, e]
  rcases perm_next π hπ i with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
  · exact hG.eqv _ _ _
  · rw [hG.eqv, hG.sym]

theorem ac_dj (hπ : π ∈ perms) {s : Tp} (hi : Function.Injective (gt s)) : Dj (ac v g π s) := fun i j p h1 h2 => by
  have := (Option.some.inj h1).trans (Option.some.inj h2).symm
  exact OneColourSchedules.perm_inj π hπ i j (hi (Tr_inj.1 this))

theorem far_b0 {x : Node} (h : Hex 3 x) : ¬ InN2 (Tr v g x) (Tr v g (6, 0)) :=
  not_near fun h' => by simp only [Hex, Prod.fst_sub, Prod.snd_sub] at *; omega

theorem b0_out {vis : List Node} (h : ∀ x ∈ vis, Hex 3 x) : ((6, 0) : Node) ∉ vis := fun hc => absurd (h _ hc) (by decide)

variable (hG : Gs (G rule)) (hA : ∀ p, Hex 4 p → Dp A (Tr v g p)) (hπ : π ∈ perms)
  (one : ∀ τ n i j, Pend rule K0 A.Has (tflow rule K0 A.Has τ (con s0) n) i →
    Pend rule K0 A.Has (tflow rule K0 A.Has τ (con s0) n) j → i = j)
include hG hA hπ one

omit hG hA hπ one in
theorem wf_has {f : Conf} {i : Fin 3} {S : Silbot.Shape} (h : f i = some S) :
    wf rule A K0 f i = rdec rule K0 A.Has f i S := wf_region (H := A.Has) h fun _ _ => Iff.rfl

omit one in
theorem rdec_ac {s : Tp} (hi : Function.Injective (gt s)) (hb : ∀ i, Hex 3 (gt s i)) (i : Fin 3) :
    rdec rule K0 A.Has (emb (con (pos v g π s))) i (con (pos v g π s) i) =
      match (gd rule s (π i)).map (g + ·) with
      | none => .stay
      | some d => .toward (pos v g π s i + dirVec d) := by
  have h := wf_cn (rule := rule) (ac_dj (v := v) (g := g) hπ hi) (i := i) rfl (hA _ (m34 (hb _)))
  rw [dn_ac hG hπ] at h
  rw [← h]; exact (wf_has rfl).symm

theorem at_most {s : Tp} {vis mem} (h : Iv rule A v g π s0 s vis mem) {m m' : Fin 3} (h1 : gd rule s m ≠ none)
    (h2 : gd rule s m' ≠ none) : m = m' := by
  obtain ⟨τ, n, hr⟩ := h.rch
  have key : ∀ i, gd rule s (π i) ≠ none → Pend rule K0 A.Has (tflow rule K0 A.Has τ (con s0) n) i := fun i hi => by
    rw [hr]
    refine Or.inr ?_
    rw [rdec_ac hG hA hπ h.inj (fun i => h.bd _ (h.on i))]
    cases hd : gd rule s (π i) with
    | none => exact absurd hd hi
    | some d => simp
  obtain ⟨i, rfl⟩ := perm_surj π hπ m
  obtain ⟨j, rfl⟩ := perm_surj π hπ m'
  rw [one τ n i j (key i h1) (key j h2)]

omit one in
/-- Nobody is enabled: then a black hole far away is not found. -/
theorem rest_no {s : Tp} {vis mem} (h : Iv rule A v g π s0 s vis mem) (hn : ∀ m, gd rule s m = none) : False := by
  have hb := fun i => h.bd _ (h.on i)
  refine h.win _ (b0_out h.bd) (by decide) (lost_rest (ac_dj hπ h.inj) (fun i p hi => ?_) ⟨0, _, rfl, far_b0 (hb _)⟩)
  obtain rfl : pos v g π s i = p := Option.some.inj hi
  refine ⟨hA _ (m34 (hb _)), fun e => b0_out h.bd ?_, ?_⟩
  · rw [← Tr_inj.1 e]; exact h.on _
  · rw [dn_ac hG hπ, hn]; rfl

/-- The enabled particle wants to enter the node of a fellow: then nobody moves any more. -/
theorem stuck_no {s : Tp} {vis mem} (h : Iv rule A v g π s0 s vis mem) {m : Fin 3} {d : ℕ} (d6 : d < 6)
    (hd : gd rule s m = some (d : ZMod 6)) {l : Fin 3} (hl : gt s l = stp (gt s m) d) : False := by
  have hb := fun i => h.bd _ (h.on i)
  obtain ⟨i, rfl⟩ := perm_surj π hπ m
  obtain ⟨l, rfl⟩ := perm_surj π hπ l
  obtain ⟨τ, n, hr⟩ := h.rch
  have hdd : dn rule (ac v g π s) i (pos v g π s i) = some (g + (d : ZMod 6)) := by rw [dn_ac hG hπ, hd]; rfl
  have hx : pos v g π s l = pos v g π s i + dirVec (g + (d : ZMod 6)) := by
    unfold pos; rw [hl, Tr_stp _ d6]
  generalize g + (d : ZMod 6) = D at hdd hx
  have nb : ∀ j, pos v g π s j ≠ Tr v g (6, 0) := fun j e => b0_out h.bd (by rw [← Tr_inj.1 e]; exact h.on _)
  refine h.win _ (b0_out h.bd) (by decide) (Lost.of_list [.one i] ?_)
  show Lost rule A _ (ap rule A K0 _ (cn (ac v g π s)) (.one i))
  rw [ap_out (ac_dj hπ h.inj) (show ac v g π s i = some (Tr v g (gt s (π i))) from rfl) (hA _ (m34 (hb _))) (nb i) hdd]
  have ef : xn (ac v g π s) i (Tr v g (gt s (π i))) (Tr v g (gt s (π i)) + dirVec D) = emb (Xp (pos v g π s) i D) := by
    funext j
    unfold xn emb Xp
    by_cases hj : j = i
    · subst hj; rw [Function.update_self, Function.update_self]; rfl
    · rw [Function.update_of_ne hj, Function.update_of_ne hj]; rfl
  rw [ef]
  have hrd : rdec rule K0 A.Has (emb (con (pos v g π s))) i (con (pos v g π s) i) = .toward (pos v g π s i + dirVec D) := by
    have h1 := wf_cn (rule := rule) (ac_dj (v := v) (g := g) hπ h.inj) (i := i) rfl (hA _ (m34 (hb _)))
    rw [hdd] at h1
    exact (wf_has rfl).symm.trans h1
  obtain ⟨τ', hr'⟩ := tflow_more (rule := rule) (K := K0) (H := A.Has) τ (con s0) n i
  rw [hr, ract_go hrd] at hr'
  have fix : ∀ j, ap rule A K0 (Tr v g (6, 0)) (emb (Xp (pos v g π s) i D)) (.one j) = emb (Xp (pos v g π s) i D) := by
    intro j
    have hS : emb (Xp (pos v g π s) i D) j = some (Xp (pos v g π s) i D j) := rfl
    have hmv : mv (emb (Xp (pos v g π s) i D)) (Xp (pos v g π s) i D j)
        (wf rule A K0 (emb (Xp (pos v g π s) i D)) j) = Xp (pos v g π s) i D j := by
      by_cases hj : j = i
      · subst hj
        unfold mv
        rw [xp_tail]
        exact ite_eq_left ⟨l, congrArg some ((xp_head _ _ _ _).trans hx)⟩
      · have : rdec rule K0 A.Has (emb (Xp (pos v g π s) i D)) j (Xp (pos v g π s) i D j) = .stay := by
          by_contra hc
          refine hj (one τ' (n + 1) j i ?_ ?_) <;> rw [hr']
          · exact Or.inr hc
          · exact Or.inl (by rw [xp_tail]; simp)
        rw [wf_has hS, this, xp_other _ _ hj]; rfl
    simp only [ap, push, hS]
    rw [hmv, ite_eq_right (by rw [xp_head]; exact nb j), ← hS, Function.update_eq_self]
  refine lost_cycle [.one 0, .one 1, .one 2] [] ?_ (fun i => ⟨.one i, by fin_cases i <;> simp, rfl⟩)
    (Or.inr ⟨i, _, rfl, ?_⟩)
  · simp only [rn, List.append_nil, List.foldl, fix]
  · rw [xp_head]; exact far_b0 (hb _)

omit one in
/-- Each particle has a turn, the enabled one twice. -/
theorem block {s t : Tp} (hi : Function.Injective (gt s)) (hb : ∀ i, Hex 3 (gt s i)) {i : Fin 3} {d : ℕ} (d6 : d < 6)
    (hd : gd rule s (π i) = some (d : ZMod 6)) (ho : ∀ m, m ≠ π i → gd rule s m = none)
    (hf : ∀ j, gt s j ≠ stp (gt s (π i)) d) (ht : gt t = Function.update (gt s) (π i) (stp (gt s (π i)) d)) {b : Node}
    (hsb : ∀ j, gt s j ≠ b) (hx : stp (gt s (π i)) d ≠ b) :
    rn rule A K0 (Tr v g b) (cn (ac v g π s)) [.one (i + 1), .one (i + 2), .one i, .one i] = cn (ac v g π t) := by
  have hdj : Dj (ac v g π s) := ac_dj hπ hi
  have st : ∀ j, j ≠ i → ap rule A K0 (Tr v g b) (cn (ac v g π s)) (.one j) = cn (ac v g π s) := fun j hj =>
    ap_stay hdj fun p hp => by
      obtain rfl : pos v g π s j = p := Option.some.inj hp
      refine ⟨hA _ (m34 (hb _)), fun e => hsb _ (Tr_inj.1 e), ?_⟩
      rw [dn_ac hG hπ, ho _ fun e => hj (OneColourSchedules.perm_inj π hπ _ _ e)]; rfl
  show rn rule A K0 _ (ap rule A K0 _ (ap rule A K0 _ _ (.one (i + 1))) (.one (i + 2))) [.one i, .one i] = _
  rw [st _ (fin_ne i).1, st _ (fin_ne i).2.1]
  have hdd : dn rule (ac v g π s) i (Tr v g (gt s (π i))) = some (g + (d : ZMod 6)) := by
    have := dn_ac (v := v) (g := g) hG hπ s i
    rw [hd] at this; exact this
  rw [rn_one hdj (show ac v g π s i = some (Tr v g (gt s (π i))) from rfl) (hA _ (m34 (hb _))) (fun e => hsb _ (Tr_inj.1 e)) hdd (fun j e => by
    rw [← Tr_stp _ d6] at e; exact hf _ (Tr_inj.1 (Option.some.inj e))), ← Tr_stp _ d6,
    ite_eq_right (fun e => hx (Tr_inj.1 e))]
  congr 1
  funext j
  unfold ac pos
  rw [ht]
  by_cases hj : j = i
  · subst hj; rw [Function.update_self, Function.update_self]
  · rw [Function.update_of_ne hj, Function.update_of_ne fun e => hj (OneColourSchedules.perm_inj π hπ _ _ e)]

omit one in
/-- **One step of the group.** -/
theorem Iv.step {s t : Tp} {vis vis' mem} (h : Iv rule A v g π s0 s vis mem) {m : Fin 3} {d : ℕ} (d6 : d < 6)
    (hd : gd rule s m = some (d : ZMod 6)) (ho : ∀ m', m' ≠ m → gd rule s m' = none)
    (hf : ∀ j, gt s j ≠ stp (gt s m) d) (ht : gt t = Function.update (gt s) m (stp (gt s m) d))
    (hv : ∀ y ∈ vis, y ∈ vis') (hx : stp (gt s m) d ∈ vis') (hb' : ∀ y ∈ vis', Hex 3 y) :
    Iv rule A v g π s0 t vis' (s :: mem) := by
  have hb := fun i => h.bd _ (h.on i)
  obtain ⟨i, rfl⟩ := perm_surj π hπ m
  have bl : ∀ {b : Node}, b ∉ vis' → rn rule A K0 (Tr v g b) (cn (ac v g π s))
      [.one (i + 1), .one (i + 2), .one i, .one i] = cn (ac v g π t) := fun {b} hn =>
    block hG hA hπ h.inj hb d6 hd ho hf ht (fun j e => hn (e ▸ hv _ (h.on j))) fun e => hn (e ▸ hx)
  have full : ∀ L : List Mac, ∀ j, ∃ m ∈ L ++ [.one (i + 1), .one (i + 2), .one i, .one i], Mac.Has m j := fun L j => by
    by_cases hj : i = j
    · exact ⟨.one i, by simp, hj.symm⟩
    · rcases fin_two i j hj with e | e
      · exact ⟨.one (i + 1), by simp, e⟩
      · exact ⟨.one (i + 2), by simp, e⟩
  refine ⟨?_, hb', fun j => ?_, ?_, fun b hn hb6 hl => ?_, fun q hq => ?_⟩
  · rw [ht]; exact upd_inj h.inj _ hf
  · rw [ht]
    by_cases hj : j = π i
    · subst hj; rw [Function.update_self]; exact hx
    · rw [Function.update_of_ne hj]; exact hv _ (h.on j)
  · obtain ⟨τ, n, hr⟩ := h.rch
    have hrd := rdec_ac (v := v) (g := g) hG hA hπ h.inj hb i
    rw [hd] at hrd
    obtain ⟨τ1, h1⟩ := tflow_more (rule := rule) (K := K0) (H := A.Has) τ (con s0) n i
    rw [hr, ract_go hrd] at h1
    obtain ⟨τ2, h2⟩ := tflow_more (rule := rule) (K := K0) (H := A.Has) τ1 (con s0) (n + 1) i
    have e : pos v g π s i + dirVec (g + (d : ZMod 6)) = Tr v g (stp (gt s (π i)) d) := (Tr_stp _ d6).symm
    rw [h1, ract_xp, act_go (fun j => by rw [e]; exact fun e => hf _ (Tr_inj.1 e)), e] at h2
    refine ⟨τ2, _, h2.trans (congrArg con ?_)⟩
    funext j
    unfold pos
    rw [ht]
    by_cases hj : j = i
    · subst hj; rw [Function.update_self, Function.update_self]
    · rw [Function.update_of_ne hj, Function.update_of_ne fun e => hj (OneColourSchedules.perm_inj π hπ _ _ e)]
  · refine h.win b (fun hc => hn (hv _ hc)) hb6 
      (Lost.of_list [.one (i + 1), .one (i + 2), .one i, .one i] ?_)
    rw [bl hn]; exact hl
  · have h0 := bl (b0_out hb')
    rcases List.mem_cons.1 hq with rfl | hq
    · exact ⟨_, h0, full []⟩
    · obtain ⟨L, hL, -⟩ := h.mem q hq
      exact ⟨L ++ _, by rw [rn_append, hL]; exact h0, full L⟩

omit hG hA hπ one in
/-- The same configuration comes back: then a black hole far away is not found. -/
theorem Iv.back {s : Tp} {vis mem} (h : Iv rule A v g π s0 s vis mem) (hs : s ∈ mem) : False := by
  obtain ⟨L, h1, h2⟩ := h.mem s hs
  exact h.win _ (b0_out h.bd) (by decide) (lost_cycle [] L h1 h2 (Or.inr ⟨0, _, rfl, far_b0 (h.bd _ (h.on _))⟩))

omit one in
/-- A new node could be the black hole. -/
theorem Iv.death {s : Tp} {vis mem T} (h : Iv rule A v g π s0 s vis mem) (hT : Val (G rule) T) {m : Fin 3} {d : ℕ}
    (d6 : d < 6) (hd : gd rule s m = some (d : ZMod 6)) (hf : ∀ j, gt s j ≠ stp (gt s m) d) (hx : stp (gt s m) d ∉ vis)
    (h3 : Hex 3 (stp (gt s m) d)) {n : ℕ} (hp : pr T (stp (gt s m) d) n (gt s (m + 1)) (gt s (m + 2)) = .bad) : False := by
  have hb := fun i => h.bd _ (h.on i)
  obtain ⟨i, rfl⟩ := perm_surj π hπ m
  obtain ⟨f1, f2, f3⟩ := fin_ne (π i)
  have ne : ∀ {a c : Fin 3}, a ≠ c → gt s a ≠ gt s c := fun h' e => h' (h.inj e)
  have hdd : dn rule (ac v g π s) i (Tr v g (gt s (π i))) = some (g + (d : ZMod 6)) := by
    have := dn_ac (v := v) (g := g) hG hπ s i
    rw [hd] at this; exact this
  refine h.win _ hx (by simp only [Hex] at *; omega) (Lost.of_list [.one i, .one i] ?_)
  rw [rn_one (ac_dj hπ h.inj) (show ac v g π s i = some (Tr v g (gt s (π i))) from rfl) (hA _ (m34 (hb _))) (fun e => hf _ (Tr_inj.1 e)) hdd (fun j e => by
    rw [← Tr_stp _ d6] at e; exact hf _ (Tr_inj.1 (Option.some.inj e))), ← Tr_stp _ d6, ite_eq_left rfl]
  have key := pr_sound (v := v) (g := g) hG hA hT n _ _ (ne f3) (hf _) (hf _) hp
  have cov : ∀ i j : Fin 3, j = i ∨ j = i + 1 ∨ j = i + 2 := by decide
  obtain ⟨e1, e2, e3⟩ := fin_ne i
  rcases perm_next π hπ i with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have := key (i + 1) (i + 2) e3
    convert this using 2
    funext j
    unfold pu
    rcases cov i j with rfl | rfl | rfl
    · rw [Function.update_self, ite_eq_right e1.symm, ite_eq_right e2.symm]
    · rw [Function.update_of_ne e1, ite_eq_left rfl, ← h1]; rfl
    · rw [Function.update_of_ne e2, ite_eq_right e3.symm, ite_eq_left rfl, ← h2]; rfl
  · have := key (i + 2) (i + 1) e3.symm
    convert this using 2
    funext j
    unfold pu
    rcases cov i j with rfl | rfl | rfl
    · rw [Function.update_self, ite_eq_right e2.symm, ite_eq_right e1.symm]
    · rw [Function.update_of_ne e1, ite_eq_right e3, ite_eq_left rfl, ← h1]; rfl
    · rw [Function.update_of_ne e2, ite_eq_left rfl, ← h2]; rfl

theorem goB_sound {rec : List (ℕ × ℕ) → Tp → List Node → List Tp → Bool}
    (ih : ∀ T s vis mem, Val (G rule) T → Iv rule A v g π s0 s vis mem → rec T s vis mem = true → False)
    {T : List (ℕ × ℕ)} {s t : Tp} {vis mem} (hT : Val (G rule) T) (h : Iv rule A v g π s0 s vis mem) {m : Fin 3} {d : ℕ}
    (hd : d < 6 ∧ gd rule s m = some (d : ZMod 6)) (ht : gt t = Function.update (gt s) m (stp (gt s m) d))
    (hc : goB T rec s vis mem (stp (gt s m) d) (gt s (m + 1)) (gt s (m + 2)) t = true) : False := by
  obtain ⟨d6, hd⟩ := hd
  have ho : ∀ m', m' ≠ m → gd rule s m' = none := fun m' hm => by
    by_contra hn
    exact hm (at_most hG hA hπ one h hn (by rw [hd]; simp))
  have fin : ∀ vis', (∀ y ∈ vis, y ∈ vis') → stp (gt s m) d ∈ vis' → (∀ y ∈ vis', Hex 3 y) →
      (∀ j, gt s j ≠ stp (gt s m) d) → ((s :: mem).any (eq3 t) || rec T t vis' (s :: mem)) = true → False :=
    fun vis' h1 h2 h3 h4 h5 => by
      have hI := h.step hG hA hπ d6 hd ho h4 ht h1 h2 h3
      rw [Bool.or_eq_true, List.any_eq_true] at h5
      rcases h5 with ⟨q, hq, e⟩ | h5
      · rw [eq3_iff] at e; subst e; exact hI.back hq
      · exact ih _ _ _ _ hT hI h5
  unfold goB at hc
  split at hc
  · rename_i he
    rw [Bool.or_eq_true, eqn_iff, eqn_iff] at he
    rcases he with he | he
    · exact stuck_no hG hA hπ one h d6 hd he.symm
    · exact stuck_no hG hA hπ one h d6 hd he.symm
  rename_i he
  rw [Bool.or_eq_false_iff, Bool.eq_false_iff, Bool.eq_false_iff, ne_eq, ne_eq, eqn_iff, eqn_iff] at he
  have hf : ∀ j, gt s j ≠ stp (gt s m) d := fun j e => by
    by_cases hj : m = j
    · subst hj
      rw [stp_eq _ _ d6] at e
      exact dirVec_ne _ (add_eq_left.1 e.symm)
    · rcases fin_two m j hj with rfl | rfl
      · exact he.1 e.symm
      · exact he.2 e.symm
  split at hc
  · cases hc
  rename_i h3
  rw [hx_iff] at h3
  split at hc
  · rename_i hv
    rw [List.any_eq_true] at hv
    obtain ⟨y, hy, e⟩ := hv
    rw [eqn_iff] at e
    exact fin vis (fun _ h => h) (e ▸ hy) h.bd hf hc
  rename_i hv
  have hv' : stp (gt s m) d ∉ vis := fun hn => by
    rw [List.any_eq_true.2 ⟨_, hn, eqn_iff.2 rfl⟩] at hv; cases hv
  split at hc
  · rename_i hp
    exact h.death hG hA hπ hT d6 hd hf hv' h3 hp
  · rename_i k _
    obtain ⟨w, hw, hT'⟩ := ask_sound (G rule) hT k
    exact ih _ _ _ _ hT' h (List.all_eq_true.1 hc w hw)
  · refine fin (stp (gt s m) d :: vis) (fun _ h => List.mem_cons_of_mem _ h) List.mem_cons_self (fun y hy => ?_) hf hc
    rcases List.mem_cons.1 hy with rfl | hy
    · exact h3
    · exact h.bd y hy

/-- **If the checker accepts, no rule of the class solves every instance on the area from this start.** -/
theorem chk_sound : ∀ (n : ℕ) (T : List (ℕ × ℕ)) (s : Tp) (vis : List Node) (mem : List Tp), Val (G rule) T →
    Iv rule A v g π s0 s vis mem → chk n T s vis mem = true → False
  | 0, _, _, _, _, _, _, h => by cases h
  | n + 1, T, (a, b, c), vis, mem, hT, hI, h => by
    have ih := chk_sound n
    have ask : ∀ k, ([6, 0, 1, 2, 3, 4, 5].all fun v => chk n ((k, v) :: T) (a, b, c) vis mem) = true → False :=
      fun k hk => by
        obtain ⟨w, hw, hT'⟩ := ask_sound (G rule) hT k
        exact ih _ _ _ _ hT' hI (List.all_eq_true.1 hk w hw)
    have nz : ∀ {i j : Fin 3}, i ≠ j → gt (a, b, c) i - gt (a, b, c) j ≠ 0 := fun h' => sub_ne_zero.2 fun e => h' (hI.inj e)
    have l0 : (look T (sb b a) (sb c a) = .stay → gd rule (a, b, c) 0 = none) ∧
        ∀ d, look T (sb b a) (sb c a) = .go d → d < 6 ∧ gd rule (a, b, c) 0 = some (d : ZMod 6) :=
      look_sound hG hT (nz (i := 1) (j := 0) (by decide)) (nz (i := 2) (j := 0) (by decide))
    have l1 : (look T (sb c b) (sb a b) = .stay → gd rule (a, b, c) 1 = none) ∧
        ∀ d, look T (sb c b) (sb a b) = .go d → d < 6 ∧ gd rule (a, b, c) 1 = some (d : ZMod 6) :=
      look_sound hG hT (nz (i := 2) (j := 1) (by decide)) (nz (i := 0) (j := 1) (by decide))
    have l2 : (look T (sb a c) (sb b c) = .stay → gd rule (a, b, c) 2 = none) ∧
        ∀ d, look T (sb a c) (sb b c) = .go d → d < 6 ∧ gd rule (a, b, c) 2 = some (d : ZMod 6) :=
      look_sound hG hT (nz (i := 0) (j := 2) (by decide)) (nz (i := 1) (j := 2) (by decide))
    have two : ∀ {m m' : Fin 3} {d d' : ℕ}, m ≠ m' → (d < 6 ∧ gd rule (a, b, c) m = some (d : ZMod 6)) →
        (d' < 6 ∧ gd rule (a, b, c) m' = some (d' : ZMod 6)) → False := fun hm h1 h2 =>
      hm (at_most hG hA hπ one hI (by rw [h1.2]; simp) (by rw [h2.2]; simp))
    unfold chk at h
    cases e0 : look T (sb b a) (sb c a) with
    | ask k => simp only [e0] at h; exact ask k h
    | stay =>
      cases e1 : look T (sb c b) (sb a b) with
      | ask k => simp only [e0, e1] at h; exact ask k h
      | stay =>
        cases e2 : look T (sb a c) (sb b c) with
        | ask k => simp only [e0, e1, e2] at h; exact ask k h
        | stay =>
          refine rest_no hG hA hπ hI fun m => ?_
          fin_cases m
          · exact l0.1 e0
          · exact l1.1 e1
          · exact l2.1 e2
        | go d =>
          simp only [e0, e1, e2] at h
          exact goB_sound hG hA hπ one ih hT hI (m := 2) (l2.2 d e2) (by funext j; fin_cases j <;> rfl) h
      | go d =>
        cases e2 : look T (sb a c) (sb b c) with
        | ask k => simp only [e0, e1, e2] at h; exact ask k h
        | stay =>
          simp only [e0, e1, e2] at h
          exact goB_sound hG hA hπ one ih hT hI (m := 1) (l1.2 d e1) (by funext j; fin_cases j <;> rfl) h
        | go d' => exact two (by decide) (l1.2 d e1) (l2.2 d' e2)
    | go d =>
      cases e1 : look T (sb c b) (sb a b) with
      | ask k => simp only [e0, e1] at h; exact ask k h
      | stay =>
        cases e2 : look T (sb a c) (sb b c) with
        | ask k => simp only [e0, e1, e2] at h; exact ask k h
        | stay =>
          simp only [e0, e1, e2] at h
          exact goB_sound hG hA hπ one ih hT hI (m := 0) (l0.2 d e0) (by funext j; fin_cases j <;> rfl) h
        | go d' => exact two (by decide) (l0.2 d e0) (l2.2 d' e2)
      | go d' => exact two (by decide) (l0.2 d e0) (l1.2 d' e1)

end Main

/-- Up to a rotation, a shift and the order of the particles there are two starts. -/
theorem two_starts : ∀ d1 d2 : ZMod 6, d2 ≠ d1 → d2 ≠ d1 + 1 → d1 ≠ d2 + 1 → ∃ g : ZMod 6, ∃ p ∈ perms,
    (∀ j, (![dirVec d1, 0, dirVec d2] : Fin 3 → Node) j = R g (gt bt (p j))) ∨
      ∀ j, (![dirVec d1, 0, dirVec d2] : Fin 3 → Node) j = R g (gt st3 (p j)) := by decide +kernel

theorem straight_ok : chk 40 [] st3 [(1, 0), (0, 0), (-1, 0)] [] = true := by decide +kernel
/-- **The checker accepts the bent start** (about 8000 case distinctions). -/
theorem bent_ok : chk 40 [] bt [(1, 0), (0, 0), (-1, 1)] [] = true := by decide +kernel

end OneColourBent

/-! ## The theorems -/

open OneColourBent OneColourReached OneColourSchedules OneColourProximity Fresh in
/-- **No rule of the class solves the instances with one given start on one given area.** The rule does not use the
compass, and in the configurations that it reaches from the starts in `B` at most one particle is enabled. The start `s`
is any admitted start in `B`, bent or straight, and the area is any proper area that contains the nodes within 9 hops of
one of the particles. Then for some place `b` of the black hole, within 7 hops of this particle, the instance is
admitted and is not solved, for every output rule. -/
theorem oneColourBent_fails (rule : View 1 → Option (Fin 1) × Silbot.Action) (hf : Free rule)
    {B : (Fin 3 → Node) → Prop} (ho : OneReached B rule) (out : View 1 → Finset (List (ZMod 6))) (A : Area)
    (hp : A.Proper) {s : Fin 3 → Node} (hs : Start s) (hB : B s) (a : Fin 3)
    (hx : ∀ y, OneColourFixed.Hex 9 y → A.Has (s a + y)) : ∃ b, OneColourFixed.Hex 7 (b - s a) ∧
      (⟨A, b, s⟩ : World).Admitted ∧ ¬ Solves .proximity (alg rule out) ⟨A, b, s⟩ := by
  by_contra hcon
  obtain ⟨v, d1, d2, p, hp1, n1, n2, n3, hsv⟩ := start_shape hs
  obtain ⟨g, p', hp2, hg⟩ := two_starts d1 d2 n1 n2 n3
  have hπ := OneColourReached.perm_comp p hp1 p' hp2
  have main : ∀ t : Tp, chk 40 [] t [t.1, t.2.1, t.2.2] [] = true → (∀ i, OneColourFixed.Hex 1 (gt t i)) →
      (∀ j, (![dirVec d1, 0, dirVec d2] : Fin 3 → Node) j = R g (gt t (p' j))) → False := by
    intro t hc h1 hgt
    have hst : s = pos v g (fun i => p' (p i)) t := funext fun i => by rw [hsv, hgt]; rfl
    have hsa : s a = v + R g (gt t (p' (p a))) := by rw [hst]; rfl
    have hw : ∀ y, OneColourFixed.Hex 8 y → A.Has (v + y) := fun y hy => by
      have := hx (y - R g (gt t (p' (p a)))) (by
        have := R_hex (h1 (p' (p a))) g
        simp only [OneColourFixed.Hex, Prod.fst_sub, Prod.snd_sub] at *; omega)
      rwa [hsa, add_assoc, add_sub_cancel] at this
    have hA : ∀ p, OneColourFixed.Hex 4 p → Dp A (Tr v g p) := fun p hp y hy => by
      unfold Tr; rw [add_assoc]; exact hw _ (hex_plus (R_hex hp g) hy)
    have hm : ∀ i, A.Has (s i) := fun i => by
      rw [hst]; exact hw _ (by have := R_hex (h1 (p' (p i))) g; simp only [OneColourFixed.Hex] at *; omega)
    have on : ∀ i, gt t i ∈ [t.1, t.2.1, t.2.2] := fun i => by fin_cases i <;> simp [gt]
    have hti : Function.Injective (gt t) := fun i j e => by
      obtain ⟨i, rfl⟩ := perm_surj _ hπ i
      obtain ⟨j, rfl⟩ := perm_surj _ hπ j
      have : s i = s j := by rw [hst]; exact congrArg (Tr v g) e
      rw [hs.distinct this]
    refine chk_sound (rule := rule) (A := A) (v := v) (g := g) (π := fun i => p' (p i)) (s0 := s) (gs_of hf) hA hπ
      (fun τ n i j => ho A.Has K0 s hB hs.distinct hm τ n i j) 40 [] t _ [] (fun e he => by cases he) ⟨hti, ?_, on,
      ⟨fun _ => 0, 0, by rw [← hst]; rfl⟩, ?_, fun q hq => by cases hq⟩ hc
    · intro x hxm
      have : ∃ i, gt t i = x := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hxm
        rcases hxm with rfl | rfl | rfl
        exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]
      obtain ⟨i, rfl⟩ := this
      have := h1 i; simp only [OneColourFixed.Hex] at *; omega
    · intro b hb h6 hl
      refine hcon ⟨Tr v g b, ?_, ⟨hp, hw _ (by have := R_hex h6 g; simp only [OneColourFixed.Hex] at *; omega), hm,
        fun i e => hb ?_, hs.distinct, hs.connected, hs.not_delta⟩, fun hsol => ?_⟩
      · have a1 := R_hex h6 g
        have a2 := R_hex (h1 (p' (p a))) g
        rw [hsa]; unfold Tr
        simp only [OneColourFixed.Hex, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add] at *; omega
      · have e' : Tr v g (gt t (p' (p i))) = Tr v g b := by
          have e : s i = Tr v g b := e
          rw [← e, hst]; rfl
        rw [← Tr_inj.1 e']; exact on _
      · refine not_lost hsol ?_
        show Lost rule A (Tr v g b) (cn fun i => some (s i))
        rw [hst]; exact hl
  rcases hg with hg | hg
  · exact main bt bent_ok (by decide) hg
  · exact main st3 straight_ok (by decide) hg

open OneColourBent OneColourReached OneColourSchedules OneColourProximity Fresh in
/-- **One named area and one named bent start for the whole class**: the rhombus `sy 20 0` and the start `bent`, that is
`(0,0)`, `(1,0)`, `(1,1)`. "At most one enabled particle" is asked for this start only. -/
theorem oneColourBent_named (rule : View 1 → Option (Fin 1) × Silbot.Action) (hf : Free rule)
    (ho : OneReached (fun s => s = bent) rule) (out : View 1 → Finset (List (ZMod 6))) :
    ∃ b, (⟨OneColourFixedOpp.sy 20 0, b, bent⟩ : World).Admitted ∧
      ¬ Solves .proximity (alg rule out) ⟨OneColourFixedOpp.sy 20 0, b, bent⟩ := by
  have hb : Start bent := ⟨by unfold bent; decide, bent_connected, bent_not_delta⟩
  obtain ⟨b, -, h⟩ := oneColourBent_fails rule hf ho out (OneColourFixedOpp.sy 20 0)
    (OneColourFixedOpp.sy_big (by simp [Box]) (by norm_num)).1 hb rfl 0 fun y hy => has_sy (by
      have e : bent 0 = (0, 0) := rfl
      rw [e]
      simp only [OneColourFixed.Hex, Box, Prod.fst_add, Prod.snd_add] at *; omega)
  exact ⟨b, h⟩

open OneColourBent OneColourReached OneColourSchedules OneColourProximity Fresh in
/-- The class has a rule that moves for ever: `twoGaits` sweeps strips (`oneColourReached_sweeps`), and it fails from
every admitted start on every area as in `oneColourBent_fails`. -/
theorem oneColourBent_twoGaits (out : View 1 → Finset (List (ZMod 6))) (A : Area) (hp : A.Proper) {s : Fin 3 → Node}
    (hs : Start s) (a : Fin 3) (hx : ∀ y, OneColourFixed.Hex 9 y → A.Has (s a + y)) : ∃ b,
      (⟨A, b, s⟩ : World).Admitted ∧ ¬ Solves .proximity (alg twoGaits out) ⟨A, b, s⟩ := by
  obtain ⟨b, -, h⟩ := oneColourBent_fails twoGaits twoGaits_free twoGaits_one out A hp hs hs a hx
  exact ⟨b, h⟩

end MobilityMatters.Survey.BlackHoleSearchAmoebots
