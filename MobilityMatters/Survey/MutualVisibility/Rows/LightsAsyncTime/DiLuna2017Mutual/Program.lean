module

public import MobilityMatters.Survey.MutualVisibility.Models.LightsAsyncTime
public import MobilityMatters.Formalization.Bound.MutualVisibility.LightsAsyncTime
public import MobilityMatters.Survey.MutualVisibility.Rows.LightsSsyncNonrigid.Hull.Frame
public import MobilityMatters.Survey.MutualVisibility.Shared.TwostartInjective

@[expose] public section

/-!
# Mutual visibility, Lights ASYNC rigid: a three-colour program after [DiLuna2017Mutual] Algorithm 2

Hub task #7602 (design; prerequisite of #1862).  `SafetyStmt` and `ProgressStmt` are proved, not in this file, through `Run.SolvesStmt`: `DiLuna2017Mutual.lean` proves `LineStart.solves : SolvesStmt`, and `Run.row_of_solves` derives `SafetyStmt` and `ProgressStmt` from it.  So the row `obligation_DiLuna2017Mutual_lights_async_time_0` is PROVED through `LineStart.solves`; `row_of_stmts` in this file is the conditional step.

## The question E4 of #1862, settled

[DiLuna2017Mutual] Theorem 5.1 pp. 44-45 says that in the vertex phase "a robot waits until it is
sure that no robot is in the middle of a move", because "as soon as one of them moves it becomes
visible to all other robots".

* **False for Algorithm 2 as printed** on the collinear start `(0,0), (1,0), (2,0), (3,0)`.  The end
  robots `r`, `s` both turn `Adjusting`, with targets `(0,1)` and `(3,-1)`.  At `r = (0,1/10)`,
  `s = (3,-1/10)` the inner robots are corners and turn `External` (l. 33).  `s` arrives; at
  `r = (0,1/5)` it turns `External` and does not terminate, since `(1,0)` is inside the hull (l. 25).
  At `r = (0,1/2)` the robot `(1,0)` hides `r` from `s` (`hidden_mover`), `s` sees only `External`
  robots and starts its default move while `r` moves.  (Exact replay outside Lean; Lean proves the
  sight fact only.)  This refutes the argument of the paper, not its theorem: no failure of
  Algorithm 2 was found.
* **True when every robot is on the boundary of the hull at the first default *Look***: (V) below.
* **The change**: a segment breaker terminates as soon as it turns `External`.

## The program (`rule`; `p` own point, `V` seen points; colours `Off`, `Ext`, `Adj`)

| | seen | light | move |
|---|---|---|---|
| T0 | nobody else | `Ext`, halt | none |
| T1 | one robot `q`, own light `Off` | `Adj` | quarter turn of `q` about `p` |
| T1' | one robot, own light `Adj` | `Ext`, halt | none |
| T2 | two robots, collinear with `p`, both `Ext`, own light not `Adj` | `Adj` | quarter turn of one of them |
| T3 | `p` on the boundary, own light `Adj`, no `Off` or some `Ext` seen | `Ext`, halt | none |
| T4 | `p` a corner, all seen `Ext` (own light too) | `Adj` | `p/2 + (a+b)/4`, `a`, `b` the hull neighbours |
| T5 | `p` on the boundary, own light `Off`; no `Adj` seen, or exactly two robots seen and these at an acute angle, or a corner and two `Adj` seen | `Ext` | none |
| T6 | `p` inside, own light `Off`, no `Adj` seen | `Off` | to a point `q` with `Dep p O q` |

Otherwise the robot keeps its light and stays.  T6 replaces the three cases of l. 40-54 of the
paper.  `Dep p O q`: `q` is free, strictly between two seen `Ext` robots `a`, `b`, `V` is on one side
of the line `ab` (outward normal `n`), and every seen `Off` robot `z` has `(z-p)·(q-p) ≤ 0` and
`(z-p)·n ≤ 0`.  The choices left open (side of the turn, `q`) are a fixed function of the local
view; the proofs may use only `Allowed` (`rule_allowed`), which every similarity keeps
(`allowed_sim`).

## The argument by hand (for `SafetyStmt` and `ProgressStmt`; NOT formalised unless named below)

Write `[x,y,z]` for `tri x y z`, twice the signed area.

**(H) Hidden robots.**  A robot hides only robots behind it on the same ray.  So a robot is on the
boundary, or a corner, in its view iff it is in the configuration.

**(D) Depletion, start not collinear.**  Until the first T4 *Look*, no light is `Adj`, only inner
robots move, and `Ext` robots are on the boundary, so the hull is fixed.
* *A T4 Look finds nobody inside.*  If `c` sees only `Ext` and `i` is inside, `i` is hidden from `c`
  by an `Ext` robot strictly between a hull point and an inner point, which is inside: contradiction.
  An inner robot with a pending move has not arrived, so it is inside too: at this *Look* no move
  is pending.
* *The target `q` is on the true hull and free.*  A robot beyond the line `ab` would be hidden
  behind a seen `z` with `(z-p)·n > 0`; `z` is inside, so it is `Off`, against `Dep`.  A robot at `q`
  would be hidden by some `z` between `p` and `q`, again inside and `Off` with `(z-p)·n > 0`.
* *No collision.*  Each inner robot moves once.  Let `i` look first and `j` later.  Both conditions
  `(q-p)·(z-p) ≤ 0` hold for hidden inner robots too, by (H).  `no_meet_async` excludes a meeting
  while both move or one waits.  If `i` has arrived when `j` looks, `j` sees it on the line and
  avoids it.  A mover is inside until it arrives, so it meets no boundary robot on the way.
* *Progress.*  If all is still, the boundary robots are `Ext` and `I ≠ ∅` are the inner robots, take
  `i ∈ I` and an edge line `ab` (ends corners) with the least distance; the foot `f` of `i` is
  strictly inside the edge (the disc about `i` through `f` lies in the hull).  All of `I` satisfies
  `(z-i)·n ≤ 0`, so nothing hides `a`, `b` from `i`.  Among the robots of `I` at this distance from
  `ab` take `i` at an end of their row.  A point `q` near `f`, shifted away from the row, is free
  and satisfies `Dep`.

**(V) Vertex phase.**  From the first T4 *Look* on: every robot is on the boundary at the start of
the phase, and a robot makes at most one T4 move (then T3 halts it).  Let `x₀` be its point before
the move and `x₁ = x₀/2 + (a+b)/4` its target, `a`, `b` the neighbours' points at its *Look*.
* *Claim G.*  At time `t` give every robot a version: `1` only if it has looked for T4 before `t`,
  `0` only if it has not left `x₀` by `t`.  For distinct `x, y, z` in the cyclic order of the start,
  `[x,y,z] ≥ 0`.  Induct on the times of the *Looks* in the triple.  Expand the version-1 robot `x`
  with the latest *Look*, at `t'`: `[x₁,y,z] = [x₀,y,z]/2 + [a,y,z]/4 + [b,y,z]/4` (`tri_target`).
  All terms are versions at `t'`, unless a neighbour, say `b = y₀`, was pending at `t'` and `y` has
  version 1.  Then `y₁ = y₀/2 + x₀/4 + u/4` and `tri_pending` gives
  `[x₁,y₁,z] = 3/16 [x₀,y₀,z] + 1/8 [x₀,u,z] + 1/16 [y₀,u,z] + 1/4 [a,y₁,z]`.
  If `z` looked before `y`, all terms are versions at the *Look* of `y`; if `z` is the robot `u`
  itself with version 1, expand `z` as well (`tri_pending_next`: the coefficient of `[x₀,y₀,u₀]`
  stays positive).  If `z` looked after `y`, expand `z` first.  If both neighbours of `x` are
  pending, split `[x₀,y,z]/2` into two quarters, one for each (`tri_pending_half`).
* *Claim S.*  `[x,y,z] > 0` if the middle robot `y` has version 1: the same expansion, with
  `[a,y₀,b] > 0` since `y` was a corner at its *Look*.
* `[·,·,·]` is affine in each point, so G and S hold for robots in the middle of a move.  By G the
  robots are in convex position in a fixed cyclic order; by S a robot that has left its point is a
  strict corner, so it meets nobody, hides nobody and is seen by all.  **This is E4**: a T4 *Look*
  that sees no `Adj` finds every robot at `x₀` or at `x₁`, as the versions above assume.
* *Progress.*  T4 needs neighbours that are `Ext`, so of the robots next to an `Off`
  robot none has light `Adj`; hence an `Adj` robot that sees `Off` robots also sees an `Ext` robot, and
  T3 applies.  When all is still, no light is `Adj` and, by T5, all are
  `Ext`; so every corner has halted.  If a robot is not a corner, it is strictly between two
  corners on a line `L`.  A robot that made a T4 move is a strict corner on no such line; so both
  ends are segment breakers, which (B) excludes.  Hence all robots are corners and see each other.

**(B) Collinear start.**  An end robot sees one robot, the others wait.
* *Two robots*: each turns once about the other; the turns do not meet, and each halts.
* *Only one end `r` leaves the line before the other end `s` looks*: `s` sees `r` and its line
  neighbour at an acute angle and turns `Ext` (T5); the line neighbour of `r` has an obtuse angle.  All
  others see `r` with light `Adj` until it has arrived, seen `s` and halted.  Then (D) or (V) applies.
* *Both ends move, four robots or more*: with end gaps `a`, `b` and length `X > a + b`, the line
  neighbours `r'`, `s'` of the ends are corners when both have arrived, on different sides of the
  line `rs` if the ends went to different sides.  A light turns `Ext` only when `r'` or `s'` is a corner
  and sees both `Adj` robots off the line.  From then on every line robot sees `r` until it halts, and
  `s` until it halts, because a line robot hides nothing off the line from another line robot.  So no
  T4 or T6 *Look* happens before both have arrived.  `r` and `s` are never the ends of a hull line
  with a third robot between them.
* *Three robots, both ends move*: if `r, q, s` end collinear, `r` and `s` see only `q` and halt
  (T1'), then `q` sees two `Ext` robots and leaves the line (T2).  Otherwise (V) applies.
* The breakers move away from the line on normals through distinct points, so nobody collides.

**Tests** (exact rationals, movers stopped at the instants where they are collinear with two
others, 3 to 7 robots; notes of #7602): 21183 runs of the program and 9969517 triples of G and S
without a violation.  This is evidence, not proof.

**Import closure**: 63 files (budget 60).  The surplus comes from `Hull/Frame.lean`, reused for the
similarities `Sim`; it imports the program and the model of the SSYNC variant.

| source | Lean name | status |
|---|---|---|
| the program (after [DiLuna2017Mutual] Algorithm 2 pp. 23-25, changed: T3, T6) | `rule`, `containProg`, `containAlgo` | DEFINED |
| three colours | `containProg_c` | PROVED |
| the rule follows T0-T6; a halting robot stays | `rule_allowed`, `rule_halts` | PROVED |
| the rules are invariant under similarities, reflections included | `allowed_sim` | PROVED |
| [DiLuna2017Mutual] Lemma 5.2 pp. 42-43 (algebra: stale *Look*, two depletion moves) | `no_meet_async` | PROVED |
| the orientation identities of (V) | `tri_target`, `tri_pending`, `tri_pending_half`, `tri_pending_next` | PROVED |
| p. 44, "visible to all": the hidden mover | `hidden_mover` | PROVED (the sight fact; the run is replayed outside Lean) |
| Theorem 5.1, no collision | `SafetyStmt` | PROVED through `LineStart.solves` (in `DiLuna2017Mutual.lean`, via `Run.row_of_solves`); the argument above is the hand proof |
| Theorem 5.1, termination in mutual visibility | `ProgressStmt` | PROVED through `LineStart.solves` (in `DiLuna2017Mutual.lean`, via `Run.row_of_solves`); the argument above is the hand proof |
| Theorem 1.1(c) p. 5, the row | `row_of_stmts` | PROVED (CONDITIONAL: `SafetyStmt`, `ProgressStmt`); PROVED through `LineStart.solves` |
-/

namespace MobilityMatters.Survey.MutualVisibility.LightsAsyncTime.DiLuna2017Mutual.Program

open MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Common
  MobilityMatters.Formalization MobilityMatters.Plane
open MobilityMatters.Survey.MutualVisibility.Models
open MobilityMatters.Survey.MutualVisibility.LightsAsyncTime.Sharma2015Optimal.Program (IsExt)
open MobilityMatters.Survey.MutualVisibility.LightsSsyncNonrigid.Hull.Frame (Sim)

/-- The colour `Off` (the initial colour). -/
def cO : Fin 3 := 0
/-- The colour `External`. -/
def cE : Fin 3 := 1
/-- The colour `Adjusting`. -/
def cA : Fin 3 := 2

/-! ## The hull predicates on a view -/

/-- The seen points of a view (own point included). -/
noncomputable def seen (O : Finset (P × Fin 3)) : Finset P := O.image Prod.fst

/-- The seen points other than the own point `p`. -/
noncomputable def others (p : P) (O : Finset (P × Fin 3)) : Finset P := (seen O).erase p

/-- All points of `V` are on one line through `p`. -/
def Lined (p : P) (V : Finset P) : Prop := ∃ n : P, n ≠ 0 ∧ ∀ x ∈ V, inner ℝ (x - p) n = 0

/-- `a` is a **hull neighbour** of `p`: `V` is on one side of the line `pa`. -/
def Nbr (p : P) (V : Finset P) (a : P) : Prop :=
  a ∈ V ∧ a ≠ p ∧ ∃ n : P, n ≠ 0 ∧ inner ℝ (a - p) n = 0 ∧ ∀ x ∈ V, inner ℝ (x - p) n ≤ 0

/-- `p` is on the **boundary** of the hull of `V`. -/
def OnBdry (p : P) (V : Finset P) : Prop := ∃ a, Nbr p V a

/-- Two seen robots are at an acute angle at `p`. -/
def Acute (p : P) (V : Finset P) : Prop :=
  ∃ a ∈ V, ∃ b ∈ V, a ≠ b ∧ 0 < inner ℝ (a - p) (b - p)

/-- `d` is a **quarter turn** of `q` about `p` (one of the two). -/
def Turn (p q d : P) : Prop := inner ℝ (d - p) (q - p) = 0 ∧ dist d p = dist q p

/-- The quarter turn the program takes in its local coordinates. -/
noncomputable def turn (p q : P) : P := p + !₂[-(q 1 - p 1), q 0 - p 0]

open Classical in
/-- The target of the default move: `p/2 + (a+b)/4` for the hull neighbours `a`, `b` of `p`. -/
noncomputable def dflt (p : P) (V : Finset P) : P :=
  p + (1 / 4 : ℝ) • ∑ a ∈ V.filter (Nbr p V), (a - p)

/-- `q` is an admissible **depletion target** of the inner robot at `p`: a free point strictly
between two seen `Ext` robots whose line bounds the view, such that every seen `Off` robot is
neither ahead in the direction of `q` nor nearer to that line. -/
def Dep (p : P) (O : Finset (P × Fin 3)) (q : P) : Prop :=
  ∃ a b n : P, (a, cE) ∈ O ∧ (b, cE) ∈ O ∧ a ≠ b ∧ q ∈ openSegment ℝ a b ∧
    inner ℝ (b - a) n = 0 ∧ 0 < inner ℝ (q - p) n ∧ (∀ x ∈ seen O, inner ℝ (x - q) n ≤ 0) ∧
    q ∉ seen O ∧
    ∀ z ∈ O, z.2 = cO → inner ℝ (z.1 - p) (q - p) ≤ 0 ∧ inner ℝ (z.1 - p) n ≤ 0

/-! ## The guards of the rules -/

open Classical in
/-- T0, T1', T3, T5: the robot turns `Ext` and stays. -/
def TurnsExt (p : P) (col : Fin 3) (O : Finset (P × Fin 3)) : Prop :=
  (others p O).card = 0 ∨ ((others p O).card = 1 ∧ col = cA) ∨
    (¬ Lined p (seen O) ∧ OnBdry p (seen O) ∧
      ((col = cA ∧ ((∀ x ∈ O, x.2 ≠ cO) ∨ ∃ x ∈ O, x.2 = cE)) ∨
        (col = cO ∧ ((∀ x ∈ O, x.2 ≠ cA) ∨ ((others p O).card = 2 ∧ Acute p (others p O)) ∨
          (IsExt p (seen O) ∧ 2 ≤ (O.filter (fun x => x.2 = cA)).card)))))

/-- T1, T2: the robot turns `Adj` and leaves the line. -/
def Breaks (p : P) (col : Fin 3) (O : Finset (P × Fin 3)) : Prop :=
  ((others p O).card = 1 ∧ col = cO) ∨
    ((others p O).card = 2 ∧ Lined p (seen O) ∧ col ≠ cA ∧ ∀ x ∈ O, x.1 ≠ p → x.2 = cE)

/-- T4: a corner that sees only `Ext` robots. -/
def Adjusts (p : P) (col : Fin 3) (O : Finset (P × Fin 3)) : Prop :=
  col = cE ∧ ¬ Lined p (seen O) ∧ IsExt p (seen O) ∧ ∀ x ∈ O, x.2 = cE

/-- T6: an inner `Off` robot that sees no `Adj` robot may go to `q`. -/
def Depletes (p : P) (col : Fin 3) (O : Finset (P × Fin 3)) (q : P) : Prop :=
  col = cO ∧ ¬ Lined p (seen O) ∧ ¬ OnBdry p (seen O) ∧ (∀ x ∈ O, x.2 ≠ cA) ∧ Dep p O q

open Classical in
/-- **The rule** on the own point `p`, the own light `col` and the seen robots `O` (own robot
included): the new light and the destination. -/
noncomputable def rule (p : P) (col : Fin 3) (O : Finset (P × Fin 3)) : Fin 3 × P :=
  if TurnsExt p col O then (cE, p)
  else if Breaks p col O then
    (cA, if h : (others p O).Nonempty then turn p h.choose else p)
  else if Adjusts p col O then (cA, dflt p (seen O))
  else if h : ∃ q, Depletes p col O q then (cO, h.choose)
  else (col, p)

/-- The robot **terminates**: it has nobody to see, or it turns from `Adj` to `Ext`. -/
def Halts (p : P) (col : Fin 3) (O : Finset (P × Fin 3)) : Prop :=
  (others p O).card = 0 ∨ (col = cA ∧ TurnsExt p col O)

/-- **The outputs the rules T0-T6 permit** on a view. -/
def Allowed (p : P) (col : Fin 3) (O : Finset (P × Fin 3)) (out : Fin 3 × P) : Prop :=
  (TurnsExt p col O ∧ out = (cE, p)) ∨
  (¬ TurnsExt p col O ∧ Breaks p col O ∧ out.1 = cA ∧ ∃ q ∈ others p O, Turn p q out.2) ∨
  (¬ TurnsExt p col O ∧ ¬ Breaks p col O ∧ Adjusts p col O ∧ out = (cA, dflt p (seen O))) ∨
  (¬ TurnsExt p col O ∧ ¬ Breaks p col O ∧ ¬ Adjusts p col O ∧ out.1 = cO ∧
    Depletes p col O out.2) ∨
  (¬ TurnsExt p col O ∧ ¬ Breaks p col O ∧ ¬ Adjusts p col O ∧ (¬ ∃ q, Depletes p col O q) ∧
    out = (col, p))

/-- `turn` is a quarter turn. -/
theorem turn_spec (p q : P) : Turn p q (turn p q) := by
  unfold Turn turn
  constructor
  · rw [add_sub_cancel_left]
    simp [PiLp.inner_apply, Fin.sum_univ_two]
    ring
  · rw [dist_eq_norm, dist_eq_norm, add_sub_cancel_left, EuclideanSpace.norm_eq,
      EuclideanSpace.norm_eq]
    congr 1
    simp [Fin.sum_univ_two]
    ring

/-- A breaking robot sees somebody. -/
theorem breaks_nonempty {p : P} {col : Fin 3} {O : Finset (P × Fin 3)} (h : Breaks p col O) :
    (others p O).Nonempty := by
  rw [← Finset.card_pos]
  rcases h with h | h
  · rw [h.1]; exact one_pos
  · rw [h.1]; exact two_pos

/-- **The rule follows T0-T6** on every view. -/
theorem rule_allowed (p : P) (col : Fin 3) (O : Finset (P × Fin 3)) :
    Allowed p col O (rule p col O) := by
  unfold rule
  by_cases h1 : TurnsExt p col O
  · rw [ite_eq_left h1]
    exact Or.inl ⟨h1, rfl⟩
  rw [ite_eq_right h1]
  by_cases h2 : Breaks p col O
  · have hn := breaks_nonempty h2
    rw [ite_eq_left h2, dite_eq_left hn]
    exact Or.inr (Or.inl ⟨h1, h2, rfl, _, hn.choose_spec, turn_spec _ _⟩)
  rw [ite_eq_right h2]
  by_cases h3 : Adjusts p col O
  · rw [ite_eq_left h3]
    exact Or.inr (Or.inr (Or.inl ⟨h1, h2, h3, rfl⟩))
  rw [ite_eq_right h3]
  by_cases h4 : ∃ q, Depletes p col O q
  · rw [dite_eq_left h4]
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2, h3, rfl, h4.choose_spec⟩)))
  · rw [dite_eq_right h4]
    exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h1, h2, h3, h4, rfl⟩)))

/-- **A terminating robot stays and shows `Ext`.** -/
theorem rule_halts {p : P} {col : Fin 3} {O : Finset (P × Fin 3)} (h : Halts p col O) :
    rule p col O = (cE, p) := by
  have h1 : TurnsExt p col O := h.elim Or.inl And.right
  unfold rule
  exact ite_eq_left h1

/-! ## Frame invariance -/

section Frames

variable {g : P → P} {L : P ≃ₗᵢ[ℝ] P} {s : ℝ}

/-- The view in the coordinates `g`. -/
noncomputable def img (g : P → P) (O : Finset (P × Fin 3)) : Finset (P × Fin 3) :=
  O.image (fun x => (g x.1, x.2))

theorem seen_img (g : P → P) (O : Finset (P × Fin 3)) : seen (img g O) = (seen O).image g := by
  unfold seen img
  rw [Finset.image_image, Finset.image_image]
  rfl

theorem others_img (h : Sim g L s) (p : P) (O : Finset (P × Fin 3)) :
    others (g p) (img g O) = (others p O).image g := by
  unfold others
  rw [seen_img, Finset.image_erase h.inj]

theorem card_others_img (h : Sim g L s) (p : P) (O : Finset (P × Fin 3)) :
    (others (g p) (img g O)).card = (others p O).card := by
  rw [others_img h, Finset.card_image_of_injective _ h.inj]

theorem inner_L_nonpos (h : Sim g L s) (x y n : P) :
    inner ℝ (g x - g y) (L n) ≤ 0 ↔ inner ℝ (x - y) n ≤ 0 := by
  rw [h.inner_L]
  exact ⟨fun h1 => by by_contra h2; linarith [mul_pos h.pos (not_le.1 h2)],
    fun h1 => mul_nonpos_of_nonneg_of_nonpos h.pos.le h1⟩

theorem inner_L_zero (h : Sim g L s) (x y n : P) :
    inner ℝ (g x - g y) (L n) = 0 ↔ inner ℝ (x - y) n = 0 := by
  rw [h.inner_L, mul_eq_zero]
  exact ⟨fun h1 => h1.resolve_left h.pos.ne', Or.inr⟩

/-- A statement about some direction holds in the frame iff it holds outside. -/
theorem exists_dir (L : P ≃ₗᵢ[ℝ] P) (Q : P → Prop) : (∃ n, Q n) ↔ ∃ n, Q (L n) :=
  ⟨fun ⟨n, hn⟩ => ⟨L.symm n, by rw [L.apply_symm_apply]; exact hn⟩, fun ⟨n, hn⟩ => ⟨L n, hn⟩⟩

theorem L_ne_zero (L : P ≃ₗᵢ[ℝ] P) (n : P) : L n ≠ 0 ↔ n ≠ 0 :=
  not_congr ⟨fun h => L.injective (h.trans (map_zero L).symm), fun h => by rw [h, map_zero]⟩

theorem lined_img (h : Sim g L s) (p : P) (V : Finset P) :
    Lined (g p) (V.image g) ↔ Lined p V := by
  unfold Lined
  rw [exists_dir L]
  refine exists_congr fun n => and_congr (L_ne_zero L n) ?_
  rw [Finset.forall_mem_image]
  exact forall₂_congr fun x _ => inner_L_zero h x p n

theorem nbr_img (h : Sim g L s) (p a : P) (V : Finset P) :
    Nbr (g p) (V.image g) (g a) ↔ Nbr p V a := by
  unfold Nbr
  rw [h.inj.mem_finset_image, h.inj.ne_iff, exists_dir L]
  refine and_congr Iff.rfl (and_congr Iff.rfl (exists_congr fun n =>
    and_congr (L_ne_zero L n) (and_congr (inner_L_zero h a p n) ?_)))
  rw [Finset.forall_mem_image]
  exact forall₂_congr fun x _ => inner_L_nonpos h x p n

theorem onBdry_img (h : Sim g L s) (p : P) (V : Finset P) :
    OnBdry (g p) (V.image g) ↔ OnBdry p V := by
  constructor
  · rintro ⟨a', ha⟩
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 ha.1
    exact ⟨a, (nbr_img h p a V).1 ha⟩
  · rintro ⟨a, ha⟩
    exact ⟨g a, (nbr_img h p a V).2 ha⟩

theorem inner_gg_pos (h : Sim g L s) (a b p : P) :
    0 < inner ℝ (g a - g p) (g b - g p) ↔ 0 < inner ℝ (a - p) (b - p) := by
  rw [h.inner_gg, mul_pos_iff_of_pos_left h.pos, mul_pos_iff_of_pos_left h.pos]

theorem acute_img (h : Sim g L s) (p : P) (V : Finset P) :
    Acute (g p) (V.image g) ↔ Acute p V := by
  unfold Acute
  constructor
  · rintro ⟨a', ha, b', hb, hne, hi⟩
    obtain ⟨a, ha1, rfl⟩ := Finset.mem_image.1 ha
    obtain ⟨b, hb1, rfl⟩ := Finset.mem_image.1 hb
    exact ⟨a, ha1, b, hb1, fun h0 => hne (by rw [h0]), (inner_gg_pos h a b p).1 hi⟩
  · rintro ⟨a, ha, b, hb, hne, hi⟩
    exact ⟨g a, Finset.mem_image_of_mem g ha, g b, Finset.mem_image_of_mem g hb,
      h.inj.ne hne, (inner_gg_pos h a b p).2 hi⟩

/-- **The default target** is mapped to the default target. -/
theorem dflt_img (h : Sim g L s) (p : P) (V : Finset P) :
    dflt (g p) (V.image g) = g (dflt p V) := by
  classical
  unfold dflt
  have h1 : (V.image g).filter (Nbr (g p) (V.image g)) = (V.filter (Nbr p V)).image g := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, hy⟩
      exact ⟨x, ⟨hx, (nbr_img h p x V).1 hy⟩, rfl⟩
    · rintro ⟨x, ⟨hx, hy⟩, rfl⟩
      exact ⟨⟨x, hx, rfl⟩, (nbr_img h p x V).2 hy⟩
  rw [h1, Finset.sum_image (fun x _ y _ hxy => h.inj hxy), h.map_add_smul, map_sum,
    Finset.sum_congr rfl (fun x _ => h.diff x p), ← Finset.smul_sum, smul_smul, mul_comm]

theorem turn_img (h : Sim g L s) {p q d : P} (ht : Turn p q d) : Turn (g p) (g q) (g d) := by
  refine ⟨?_, ?_⟩
  · rw [h.inner_gg, ht.1, mul_zero, mul_zero]
  · rw [h.dist_gg, h.dist_gg, ht.2]

theorem img_injective (h : Sim g L s) :
    Function.Injective (fun x : P × Fin 3 => (g x.1, x.2)) := by
  intro x y hxy
  have h1 : (g x.1, x.2) = (g y.1, y.2) := hxy
  exact Prod.ext (h.inj (Prod.mk.inj h1).1) (Prod.mk.inj h1).2

theorem mem_img (h : Sim g L s) (O : Finset (P × Fin 3)) (a : P) (c : Fin 3) :
    (g a, c) ∈ img g O ↔ (a, c) ∈ O :=
  (img_injective h).mem_finset_image (a := (a, c))

theorem forall_img (O : Finset (P × Fin 3)) (Q : P × Fin 3 → Prop) :
    (∀ x ∈ img g O, Q x) ↔ ∀ x ∈ O, Q (g x.1, x.2) := by
  unfold img
  exact Finset.forall_mem_image

/-- **Depletion targets** are kept, both ways. -/
theorem dep_img (h : Sim g L s) (p q : P) (O : Finset (P × Fin 3)) :
    Dep (g p) (img g O) (g q) ↔ Dep p O q := by
  have key : ∀ a b n : P,
      ((g a, cE) ∈ img g O ∧ (g b, cE) ∈ img g O ∧ g a ≠ g b ∧ g q ∈ openSegment ℝ (g a) (g b) ∧
        inner ℝ (g b - g a) (L n) = 0 ∧ 0 < inner ℝ (g q - g p) (L n) ∧
        (∀ x ∈ seen (img g O), inner ℝ (x - g q) (L n) ≤ 0) ∧ g q ∉ seen (img g O) ∧
        ∀ z ∈ img g O, z.2 = cO →
          inner ℝ (z.1 - g p) (g q - g p) ≤ 0 ∧ inner ℝ (z.1 - g p) (L n) ≤ 0) ↔
      ((a, cE) ∈ O ∧ (b, cE) ∈ O ∧ a ≠ b ∧ q ∈ openSegment ℝ a b ∧
        inner ℝ (b - a) n = 0 ∧ 0 < inner ℝ (q - p) n ∧ (∀ x ∈ seen O, inner ℝ (x - q) n ≤ 0) ∧
        q ∉ seen O ∧
        ∀ z ∈ O, z.2 = cO → inner ℝ (z.1 - p) (q - p) ≤ 0 ∧ inner ℝ (z.1 - p) n ≤ 0) := by
    intro a b n
    rw [mem_img h, mem_img h, h.inj.ne_iff, h.mem_openSegment, inner_L_zero h, h.inner_L q p n,
      mul_pos_iff_of_pos_left h.pos, seen_img, h.inj.mem_finset_image, Finset.forall_mem_image,
      forall_img]
    refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl
      (and_congr Iff.rfl (and_congr Iff.rfl (and_congr ?_ (and_congr Iff.rfl ?_)))))))
    · exact forall₂_congr fun x _ => inner_L_nonpos h x q n
    · exact forall₂_congr fun x _ => imp_congr Iff.rfl
        (and_congr (h.inner_gg_nonpos x.1 p q p) (inner_L_nonpos h x.1 p n))
  constructor
  · rintro ⟨a', b', n', hD⟩
    obtain ⟨x, -, hx⟩ := Finset.mem_image.1 hD.1
    obtain ⟨y, -, hy⟩ := Finset.mem_image.1 hD.2.1
    obtain rfl : g x.1 = a' := congrArg Prod.fst hx
    obtain rfl : g y.1 = b' := congrArg Prod.fst hy
    obtain ⟨n, rfl⟩ : ∃ n, L n = n' := ⟨L.symm n', L.apply_symm_apply n'⟩
    exact ⟨x.1, y.1, n, (key _ _ _).1 hD⟩
  · rintro ⟨a, b, n, hD⟩
    exact ⟨g a, g b, L n, (key a b n).2 hD⟩

/-- A depletion target of the image view is the image of a point. -/
theorem dep_img_exists (h : Sim g L s) {p q' : P} {O : Finset (P × Fin 3)}
    (hD : Dep p (img g O) q') : ∃ q, q' = g q := by
  obtain ⟨a', b', n', ha, hb, -, hq, -⟩ := hD
  obtain ⟨x, -, hx⟩ := Finset.mem_image.1 ha
  obtain ⟨y, -, hy⟩ := Finset.mem_image.1 hb
  obtain rfl : g x.1 = a' := congrArg Prod.fst hx
  obtain rfl : g y.1 = b' := congrArg Prod.fst hy
  have h1 : openSegment ℝ (g x.1) (g y.1) = g '' openSegment ℝ x.1 y.1 :=
    (image_openSegment ℝ h.aff x.1 y.1).symm
  rw [h1] at hq
  obtain ⟨q, -, rfl⟩ := hq
  exact ⟨q, rfl⟩

theorem turnsExt_img (h : Sim g L s) (p : P) (col : Fin 3) (O : Finset (P × Fin 3)) :
    TurnsExt (g p) col (img g O) ↔ TurnsExt p col O := by
  classical
  have hc : ((img g O).filter (fun x => x.2 = cA)).card = (O.filter (fun x => x.2 = cA)).card := by
    unfold img
    rw [Finset.filter_image, Finset.card_image_of_injective _ (img_injective h)]
  have he : (∃ x ∈ img g O, x.2 = cE) ↔ ∃ x ∈ O, x.2 = cE := by
    unfold img
    exact Finset.exists_mem_image
  unfold TurnsExt
  rw [card_others_img h, others_img h, seen_img, lined_img h, onBdry_img h, acute_img h,
    h.isExt_iff, he, forall_img, forall_img]
  simp only [hc]

theorem breaks_img (h : Sim g L s) (p : P) (col : Fin 3) (O : Finset (P × Fin 3)) :
    Breaks (g p) col (img g O) ↔ Breaks p col O := by
  unfold Breaks
  rw [card_others_img h, seen_img, lined_img h, forall_img]
  simp only [h.inj.ne_iff]

theorem adjusts_img (h : Sim g L s) (p : P) (col : Fin 3) (O : Finset (P × Fin 3)) :
    Adjusts (g p) col (img g O) ↔ Adjusts p col O := by
  unfold Adjusts
  rw [seen_img, lined_img h, h.isExt_iff, forall_img]

theorem depletes_img (h : Sim g L s) (p q : P) (col : Fin 3) (O : Finset (P × Fin 3)) :
    Depletes (g p) col (img g O) (g q) ↔ Depletes p col O q := by
  unfold Depletes
  rw [seen_img, lined_img h, onBdry_img h, forall_img, dep_img h]

/-- **Termination does not depend on the frame.** -/
theorem halts_img (h : Sim g L s) (p : P) (col : Fin 3) (O : Finset (P × Fin 3)) :
    Halts (g p) col (img g O) ↔ Halts p col O := by
  unfold Halts
  rw [card_others_img h, turnsExt_img h]

/-- **The rules are invariant under similarities**, reflections included: `g` maps a view and an
output the rules permit to a view and an output the rules permit. -/
theorem allowed_sim (h : Sim g L s) (p : P) (col : Fin 3) (O : Finset (P × Fin 3))
    (out : Fin 3 × P) (ha : Allowed p col O out) :
    Allowed (g p) col (img g O) (out.1, g out.2) := by
  unfold Allowed
  rw [turnsExt_img h, breaks_img h, adjusts_img h]
  rcases ha with ⟨h1, h2⟩ | ⟨h1, h2, h3, q, hq, ht⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4, h5⟩ |
    ⟨h1, h2, h3, h4, h5⟩
  · exact Or.inl ⟨h1, by rw [h2]⟩
  · refine Or.inr (Or.inl ⟨h1, h2, h3, g q, ?_, turn_img h ht⟩)
    rw [others_img h]
    exact Finset.mem_image_of_mem g hq
  · refine Or.inr (Or.inr (Or.inl ⟨h1, h2, h3, ?_⟩))
    rw [h4, seen_img, dflt_img h]
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2, h3, h4, (depletes_img h p _ col O).2 h5⟩)))
  · refine Or.inr (Or.inr (Or.inr (Or.inr ⟨h1, h2, h3, ?_, by rw [h5]⟩)))
    rintro ⟨q', hq'⟩
    obtain ⟨q, rfl⟩ := dep_img_exists h hq'.2.2.2.2
    exact h4 ⟨q, (depletes_img h p q col O).1 hq'⟩

end Frames

/-! ## The program -/

open Classical in
/-- **The program**: three colours, `Off` at the start; a robot halts by `Halts`. -/
noncomputable def containProg : PlaneUniformProgram axes_lights_async_time where
  c := 3
  init := fun _ => false
  initLight := cO
  compute := fun _ v =>
    (fun _ => false, (rule v.own (v.ownLight.getD cO) v.othersLights).1,
      (rule v.own (v.ownLight.getD cO) v.othersLights).2)
  halt := fun _ v => decide (Halts v.own (v.ownLight.getD cO) v.othersLights)

/-- The program as an algorithm of the generated model. -/
noncomputable def containAlgo : model_lights_async_time.Algo :=
  ⟨containProg, Compose.Parts.uniform_admissible parts_lights_async_time
    axes_lights_async_time goal_lights_async_time rfl containProg⟩

/-- The program uses three colours. -/
theorem containProg_c : containProg.c = 3 := rfl

/-! ## Facts used by the argument -/

/-- **Two depletion moves do not meet** ([DiLuna2017Mutual] Lemma 5.2 pp. 42-43, with a stale
*Look*).  `r` looks first, with displacement `u`; `s` looks when `r` has done the part `α'` of it,
with displacement `v`.  Neither displacement points towards the other robot at its own *Look*.
Then `r` at any later part `α ≥ α'` and `s` at any part `β ≥ 0` are at different points. -/
theorem no_meet_async {r s u v : P} {α α' β : ℝ} (hrs : r ≠ s) (h0 : 0 ≤ α') (hα : α' ≤ α)
    (hβ : 0 ≤ β) (h1 : inner ℝ u (s - r) ≤ 0) (h2 : inner ℝ v (r + α' • u - s) ≤ 0) :
    r + α • u ≠ s + β • v := by
  intro h
  have hd : s - r = α • u - β • v := by
    have h3 : s = r + α • u - β • v := by rw [h, add_sub_cancel_right]
    rw [h3]; abel
  have hd0 : 0 < inner ℝ (s - r) (s - r) := by
    rw [real_inner_self_eq_norm_sq]
    exact pow_pos (norm_pos_iff.2 (sub_ne_zero.2 hrs.symm)) 2
  have h4 : inner ℝ v (r + α' • u - s) = α' * inner ℝ u v - inner ℝ (s - r) v := by
    have e : r + α' • u - s = α' • u - (s - r) := by abel
    rw [e, inner_sub_right, real_inner_smul_right, real_inner_comm u v, real_inner_comm (s - r) v]
  rw [h4] at h2
  have e1 : inner ℝ u (s - r) = α * inner ℝ u u - β * inner ℝ u v := by
    rw [hd, inner_sub_right, real_inner_smul_right, real_inner_smul_right]
  have e2 : inner ℝ (s - r) v = α * inner ℝ u v - β * inner ℝ v v := by
    rw [hd, inner_sub_left, real_inner_smul_left, real_inner_smul_left]
  have e3 : inner ℝ (s - r) (s - r) =
      α * inner ℝ u (s - r) - β * inner ℝ (s - r) v := by
    calc inner ℝ (s - r) (s - r) = inner ℝ (α • u - β • v) (s - r) := by rw [← hd]
      _ = α * inner ℝ u (s - r) - β * inner ℝ (s - r) v := by
        rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left,
          real_inner_comm (s - r) v]
  have hv : 0 ≤ inner ℝ v v := real_inner_self_nonneg
  have h5 : α * inner ℝ u (s - r) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (h0.trans hα) h1
  have h6 : β * inner ℝ (s - r) v < 0 := by linarith
  have h7 : inner ℝ (s - r) v < 0 := by
    by_contra hc
    linarith [mul_nonneg hβ (not_lt.1 hc)]
  have h8 : 0 ≤ β * inner ℝ v v := mul_nonneg hβ hv
  -- `α (u·v) = (s-r)·v + β |v|²` and `α' (u·v) ≤ (s-r)·v < 0`
  have h9 : inner ℝ u v < 0 := by
    by_contra hc
    linarith [mul_nonneg h0 (not_lt.1 hc)]
  have h10 : α * inner ℝ u v ≤ α' * inner ℝ u v := mul_le_mul_of_nonpos_right hα h9.le
  have h11 : β * inner ℝ v v = 0 := by linarith
  rcases mul_eq_zero.1 h11 with h12 | h12
  · rw [h12, zero_mul] at h6
    exact lt_irrefl _ h6
  · rw [inner_self_eq_zero.1 h12, inner_zero_right] at h7
    exact lt_irrefl _ h7

/-- Twice the signed area of the triangle `x y z`. -/
def tri (x y z : P) : ℝ := (y 0 - x 0) * (z 1 - x 1) - (y 1 - x 1) * (z 0 - x 0)

/-- The target of a default move of a robot at `x` with hull neighbours `a` and `b`. -/
noncomputable def mid (x a b : P) : P := (1 / 2 : ℝ) • x + (1 / 4 : ℝ) • a + (1 / 4 : ℝ) • b

theorem mid_apply (x a b : P) (i : Fin 2) :
    mid x a b i = 1 / 2 * x i + 1 / 4 * a i + 1 / 4 * b i := by
  simp [mid]

/-- The orientation of a triple with a target is the average of three orientations. -/
theorem tri_target (x a b y z : P) :
    tri (mid x a b) y z = 1 / 2 * tri x y z + 1 / 4 * tri a y z + 1 / 4 * tri b y z := by
  simp only [tri, mid_apply]
  ring

/-- **The pending neighbour**: `y` looked first, seeing `x`; then `x` looked, seeing `y` still at
its old point.  Every coefficient is positive. -/
theorem tri_pending (x y z w u : P) :
    tri (mid x w y) (mid y x u) z = 3 / 16 * tri x y z + 1 / 8 * tri x u z + 1 / 16 * tri y u z +
      1 / 4 * tri w (mid y x u) z := by
  simp only [tri, mid_apply]
  ring

/-- The share of one pending neighbour when both neighbours of `x` are pending. -/
theorem tri_pending_half (x y z u : P) :
    tri x (mid y x u) z + tri y (mid y x u) z =
      1 / 4 * tri x y z + 1 / 4 * tri x u z + 1 / 4 * tri y u z := by
  simp only [tri, mid_apply]
  ring

/-- The same when the third robot is the other neighbour `u` of `y`, itself at a target computed
with `y` at its old point: the coefficient of `tri x y u` is still positive. -/
theorem tri_pending_next (x y u w : P) :
    tri x (mid y x u) (mid u y w) + tri y (mid y x u) (mid u y w) =
      1 / 16 * tri x y u + 1 / 16 * tri x y w + 1 / 16 * tri x u w + 1 / 16 * tri y u w := by
  simp only [tri, mid_apply]
  ring

/-- The configuration of the E4 schedule: the robot 0 is half way to `(0,1)`, the robot 3 has
arrived at `(3,-1)`. -/
noncomputable def e4Conf : Config 4 := ![!₂[0, 1 / 2], !₂[1, 0], !₂[2, 0], !₂[3, -1]]

/-- **The moving robot is hidden** ([DiLuna2017Mutual] p. 44 says it is visible to all): in
`e4Conf` the robot 3 does not see the robot 0, and it sees the robots 1 and 2. -/
theorem hidden_mover :
    ¬ SeesOpaque e4Conf 3 0 ∧ SeesOpaque e4Conf 3 1 ∧ SeesOpaque e4Conf 3 2 := by
  refine ⟨fun h => ?_, ?_, ?_⟩
  · refine h 1 (by decide) (by decide) ⟨1 / 3, 2 / 3, by norm_num, by norm_num, by norm_num, ?_⟩
    ext i
    fin_cases i <;> norm_num [e4Conf]
  all_goals
    rintro l hl1 hl2 ⟨a, b, ha, hb, hab, h⟩
    have h0 := congrArg (fun z : P => z 0) h
    have h1 := congrArg (fun z : P => z 1) h
    fin_cases l <;> simp [e4Conf] at hl1 hl2 h0 h1 <;> linarith

/-! ## The per-run statements and the row -/

/-- The event runs of the program run by `k` robots on the instance `inst`. -/
abbrev Run (k : ℕ) (inst : PlaneInstance k) :=
  PlaneEventRun axes_lights_async_time ((containProg.run k).at inst.pattern)

/-- An event run is **admitted** on the instance `inst` (initial configuration of `inst`, any
similarity as frame at every *Look*, no fault, fairness, halted robots have no event). -/
def RunAdmitted {k : ℕ} (inst : PlaneInstance k) (r : Run k inst) (d : PlaneEventCrash r) :
    Prop :=
  parts_lights_async_time.eventAdmitted axes_lights_async_time
    (PlaneInstance.initialConf axes_lights_async_time ((containProg.run k).at inst.pattern)
      rfl inst) r d

/-- **Safety** (stated here, PROVED through `LineStart.solves`; argument (D), (V), (B) of the module docstring): no two robots share a
point at any event time, on every admitted run from distinct points. -/
def SafetyStmt : Prop :=
  ∀ (k : ℕ) (inst : PlaneInstance k), 2 ≤ k → Function.Injective inst.start →
    ∀ (r : Run k inst) (d : PlaneEventCrash r), RunAdmitted inst r d →
      ∀ t, NoCollisionOn Finset.univ (r.posAt t)

/-- **Progress** (stated here, PROVED through `LineStart.solves`; argument (D), (V), (B) of the module docstring): on every admitted
run from distinct points there is a time from which no robot moves and every two robots see each
other. -/
def ProgressStmt : Prop :=
  ∀ (k : ℕ) (inst : PlaneInstance k), 2 ≤ k → Function.Injective inst.start →
    ∀ (r : Run k inst) (d : PlaneEventCrash r), RunAdmitted inst r d →
      ∃ T, (∀ i, Survey.MutualVisibility.StoppedFrom r.posAt i T) ∧
        ∀ t ≥ T, SeeEachOtherOn Finset.univ (r.posAt t)

/-- **The model-level solver from the two statements** (CONDITIONAL: `SafetyStmt`,
`ProgressStmt`). -/
theorem solver_of_stmts (hS : SafetyStmt) (hP : ProgressStmt) :
    ∀ w : model_lights_async_time.World, model_lights_async_time.admits containAlgo w →
      model_lights_async_time.coloursAt containAlgo w ≤ 3 ∧
        model_lights_async_time.Solves containAlgo w := by
  rintro ⟨⟨k, inst⟩, hwf⟩ -
  have hT : TeamOk goal_lights_async_time.team k := hwf.1
  have hk : 2 ≤ k := hT
  have hinj : Function.Injective inst.start := hwf.2.2
  have hev : (parts_lights_async_time.readings axes_lights_async_time
      goal_lights_async_time).events := ⟨rfl, rfl⟩
  have hrun : Compose.uniformRun axes_lights_async_time goal_lights_async_time
      (parts_lights_async_time.readings axes_lights_async_time goal_lights_async_time)
      (parts_lights_async_time.admitsIdle axes_lights_async_time
        goal_lights_async_time rfl) containAlgo () k =
      ⟨k, containProg.run k, containAlgo.2 k hT⟩ := by
    unfold Compose.uniformRun
    exact dite_eq_left hT
  refine ⟨?_, ?_⟩
  · show (parts_lights_async_time.readings axes_lights_async_time
        goal_lights_async_time).colours
      (Compose.uniformRun axes_lights_async_time goal_lights_async_time
        (parts_lights_async_time.readings axes_lights_async_time goal_lights_async_time)
        (parts_lights_async_time.admitsIdle axes_lights_async_time
          goal_lights_async_time rfl) containAlgo () k).2.1.c ≤ 3
    rw [hrun]
    show containProg.c ≤ 3
    exact le_of_eq containProg_c
  · show (Compose.modelOf axes_lights_async_time goal_lights_async_time
        (parts_lights_async_time.readings axes_lights_async_time
          goal_lights_async_time)).Solves
      (Compose.uniformRun axes_lights_async_time goal_lights_async_time
        (parts_lights_async_time.readings axes_lights_async_time goal_lights_async_time)
        (parts_lights_async_time.admitsIdle axes_lights_async_time
          goal_lights_async_time rfl) containAlgo () k) ⟨⟨k, inst⟩, hwf⟩
    rw [hrun]
    refine ⟨rfl, ?_⟩
    rw [ite_eq_left hev]
    intro h r d hadm
    obtain ⟨T, hst, hsee⟩ := hP k inst hk hinj r d hadm
    show mutualVisibilityHolds .terminating r.posAt
    exact mutualVisibilityHolds_iff.2 ⟨T, hS k inst hk hinj r d hadm, fun i _ => hst i, hsee⟩

/-- The start of two robots at `(0,0)` and `(1,0)`. -/
noncomputable def containPairStart : Config 2 :=
  fun i => ((i : ℕ) : ℝ) • (EuclideanSpace.single 0 1 : P)

/-- A well-formed world of the model with two robots (non-vacuity of the class `finite`). -/
noncomputable def containPairWorld : (Compose.compose axes_lights_async_time goal_lights_async_time
    parts_lights_async_time).World :=
  ⟨⟨2, ⟨containPairStart, 0⟩⟩, ⟨(by decide : 2 ≤ 2), trivial,
    MobilityMatters.Survey.MutualVisibility.Shared.injective_of_eq_smul containPairStart fun _ => rfl⟩⟩

/-- **The row from the two statements**: [DiLuna2017Mutual] Theorem 1.1(c) p. 5 at the model.
CONDITIONAL on `SafetyStmt` and `ProgressStmt`, which later files prove (`LineStart.solves`): this
theorem alone does not discharge the row. -/
theorem row_of_stmts (hS : SafetyStmt) (hP : ProgressStmt) :
    Claims.mutual_visibility.obligation_DiLuna2017Mutual_lights_async_time_0_at_model := by
  refine ⟨containAlgo, 0, ⟨containPairWorld, ?_⟩, fun w hw => (solver_of_stmts hS hP w hw.1).1, trivial,
    trivial, fun w hw => (solver_of_stmts hS hP w hw.1).2⟩
  exact ⟨Compose.composeT_admits _ rfl containAlgo containPairWorld, trivial⟩

end MobilityMatters.Survey.MutualVisibility.LightsAsyncTime.DiLuna2017Mutual.Program
