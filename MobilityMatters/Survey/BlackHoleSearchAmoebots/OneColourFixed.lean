module

public import MobilityMatters.Survey.BlackHoleSearchAmoebots.UniformLower

@[expose] public section

/-!
# Rotations fixed for the run: Theorem 3, and algorithms that ignore their compass

Hub task #7367. Model: `ParticleModel.lean`, unchanged, with its declared restrictions (three
particles, no Δ start, "exact" means that every survivor names the black hole). Source:
[DiLuna2026Proximity], arXiv 2611.12170v1; pages are PDF pages.

| Source | Lean name | Status |
|---|---|---|
| Corollary 2, second half (p. 6): 3 particles, 1 colour, proximity goal; row `obligation_lb_DiLuna2026Proximity_proximity_1` | `cor2_three_one` (`Lower.lean`) | STATED ONLY |
| the same with rotations chosen anew at each look | `cor2_three_one_fresh` (`UniformLower.lean`) | STATED ONLY |
| Theorem 3 (p. 5): 3 particles, 1 colour, exact goal, rotations fixed for the run | `thm3` (`Lower.lean`), proved by `oneColourFixed_thm3` | PROVED (by our own proof, see below) |
| not in the source: both goals, any number of colours, rotations fixed, for algorithms whose decisions do not depend on the rotation | `oneColourFixed_noCompass_fails` | PROVED (CONDITIONAL: `OneColourFixed.NoCompass P`) |
| not in the source: an algorithm that solves every admitted instance decides differently in two frames | `oneColourFixed_solver_uses_compass` | PROVED |

**No survey row is proved here.** The row for the exact goal also needs Theorem 4 (`thm4`, one marking
particle), and the row for the proximity goal needs `cor2_three_one`; both are open. `NoCompass` is a restriction on the algorithm and not a clause of the
source. It holds for some algorithms (`OneColourFixed.still_noCompass`).

## What the conditional theorem says

With fixed rotations each particle owns a private compass. `NoCompass P` says that `P` does not use
it: in every area and configuration the decision (new colour, and target node) of a particle is the
same for its six rotations. Nothing is assumed about the output rule. Such an algorithm fails on the
straight start `y = (-1,0)`, `m = (0,0)`, `z = (1,0)` in the centre of a rhombus with 25 nodes on each
side, with the black hole at `(8,0)`.

The number of colours plays no role, so this is **no evidence for a colour bound**. The reason is the
symmetry of the start, as in Theorem 2 (p. 5) for the Δ start. The source excludes Δ only.

Proof. All three look, then all three move, and the rotations of `y` and `z` are opposite.
* `decide_z`: `z` decides the reflection of what `y` decides. This needs no hypothesis on `P`.
* `decide_m`: the view of `m` is the same in two opposite frames, so `m` stays for ever.
* `decide_y`: three hops away from `m`, `y` sees nobody and no boundary. All frames look alike, so it
  stays. Hence `y` never gets further than three hops from `m` (`symmetric`).
* `fails`: `(8,0)` is not in the two-hop range of `y`, so the proximity goal is not met. For the exact
  goal the outputs of `y` and `z` are reflections of each other, so they do not both name `(8,0)`.

A proof of `cor2_three_one` must therefore deal with rules that move `m` by its compass, or that let a
particle that sees nobody walk. For the exact goal the next section does this.

## Theorem 3 with fixed rotations (`oneColourFixed_thm3`, namespace `OneColourFixedOpp`)

The proof is not the one in the source. The start is the same straight line `y`, `m`, `z`. The
adversary chooses the rotations once, the black hole `b` near the line, the area, and the order of the
moves; the area may depend on the algorithm.

* **Mirror lemma** (`mirror`): two contracted survivors at `p ≠ q` in *opposite* frames lose, unless `b`
  is the midpoint of `p` and `q`. Their views agree whenever both are contracted.
  * `stay_mirror`: a particle that sees nobody stays. A lone survivor then never moves again and names
    `b` from at most one position, and the adversary can choose between two. Two survivors that are at
    rest name mirrored nodes, so not both name `b`. If they keep moving, the adversary holds them in a
    bounded part of the area and the configurations repeat without coming to rest.
  * `walk_mirror`: a particle that sees nobody walks. In a large area a lone survivor loses: at rest and
    right, it would be near `b`, where it sees nobody and no boundary, so it would move. Now take an
    area that is symmetric about the midpoint (`sy`) and compare the hole `b` with its mirror image
    under one schedule. A death leaves a lone survivor. Without a death the two runs are the same, and
    their final configuration would name two holes.
* **Reduction** (`case_one`, `m_side`, `case_two`): from the line the adversary lets one particle die at
  a new node that it chooses as `b`, and leaves the other two in opposite frames. Three cases, by what
  `m` does in the line: it expands toward an end for some rotation, it leaves sideways, it never moves.
  In the first case `z`, who sees the same thing for two choices of `b`, would have to name both.
* A configuration that never changes is wrong for one of the holes `(5,0)`, `(6,0)` (`frozen_two`).

The mirror lemma is for the exact goal only: with the proximity goal it is enough that the survivors
stand within two hops of `b`, and mirrored positions can do that. So nothing follows here for
`cor2_three_one`.

## What was tried for the open statement `cor2_three_one`

* **Search** (a guide, not a proof; ownscratch/lane6/7367, `c.cpp`, `d.cpp`; about 28 CPU-minutes).
  Rule tables with one colour, one entry per view up to rotation, for the proximity goal; at a
  symmetric view the adversary chooses among the equivalent directions. The goal was tested only
  through the positions of the survivors, not through an output rule. A SAT solver proposes a table and
  every failing run gives a clause. On the triangle with 6 nodes a table passes for all starts, all
  black holes and all interleavings, so this area alone gives no lower bound for these tables. On single
  areas with 9 to 91 nodes every run ended at its time limit, with neither a table that passed all tests
  nor a proof that there is none. The search is not exhaustive and does not settle the statement.
* **Theorem 3 by the proof of `thm3_fresh`** does not work: that proof keeps two survivors in place by
  choosing their rotations again at each look. The mirror lemma replaces `win_single` and
  `win_adjacent`.
-/

namespace MobilityMatters.Survey.BlackHoleSearchAmoebots

open MobilityMatters MobilityMatters.Matter MobilityMatters.Formalization
open MobilityMatters.Assemble.Matter

namespace OneColourFixed

variable {c : ℕ}

/-- **The algorithm does not use the compass**: no decision depends on the particle's rotation. -/
def NoCompass (P : Algo) : Prop :=
  ∀ (A : Area) (s : Config (P.extra + 1)) (i : Fin 3) (ρ ρ' : ZMod 6),
    decision P A s i ⟨ρ, false⟩ = decision P A s i ⟨ρ', false⟩

/-- An algorithm that never moves does not use the compass: the hypothesis can hold. -/
theorem still_noCompass (n : ℕ) (out : View (n + 1) → Finset (List (ZMod 6))) :
    NoCompass (still n out) := by
  intro A s i ρ ρ'
  simp only [decision, still, resolve]

/-- The node is within `n` hops of the origin. -/
def Hex (n : ℤ) (v : Node) : Prop :=
  (-n ≤ v.1 ∧ v.1 ≤ n) ∧ (-n ≤ v.2 ∧ v.2 ≤ n) ∧ -n ≤ v.1 + v.2 ∧ v.1 + v.2 ≤ n

theorem dir_bound : ∀ d : ZMod 6, (-1 ≤ (dirVec d).1 ∧ (dirVec d).1 ≤ 1) ∧
    (-1 ≤ (dirVec d).2 ∧ (dirVec d).2 ≤ 1) ∧
    -1 ≤ (dirVec d).1 + (dirVec d).2 ∧ (dirVec d).1 + (dirVec d).2 ≤ 1 := by decide

theorem dir_flip : ∀ ρ d : ZMod 6, dirVec (ρ + 3 + d) = -dirVec (ρ + d) := by decide

theorem dir_turn : ∀ d : ZMod 6, dirVec (0 + d) ≠ dirVec (1 + d) := by decide

theorem dir_back : ∀ d : ZMod 6, dirVec (0 + d) ≠ dirVec (3 + d) := by decide

theorem dir_zero : ∀ d e : ZMod 6, dirVec (0 + d) + dirVec (0 + e) = 0 ↔
    dirVec (1 + d) + dirVec (1 + e) = 0 := by decide

theorem dir_ne : ∀ d : ZMod 6, dirVec d ≠ 0 := by decide

theorem dir_odd : ∀ d : ZMod 6, (dirVec d).1 % 2 ≠ 0 ∨ (dirVec d).2 % 2 ≠ 0 := by decide

/-- `y` at `p` with target `t`, `m` contracted at the origin, `z` opposite to `y`. -/
def sym (p : Node) (t : Option Node) (k k' : Fin c) : Config c :=
  ⟨![⟨p, t⟩, ⟨0, none⟩, ⟨-p, t.map (-·)⟩], ![k, k', k], fun _ => true⟩

/-- `y` is within three hops of `m`, and so is its target. -/
def Ok (p : Node) (t : Option Node) : Prop :=
  p ≠ 0 ∧ Hex 3 p ∧ ∀ w, t = some w → Hex 3 w ∧ ∃ d, w = p + dirVec d

/-! ### The reflected view -/

theorem has_neg (x : Node) : Fresh.field.Has (-x) ↔ Fresh.field.Has x := by
  simp only [Area.Has, Fresh.field, Prod.fst_neg, Prod.snd_neg]
  omega

theorem inN2_neg (u y : Node) : InN2 (-u) (-y) ↔ InN2 u y := by
  have h3 : ∀ d : ZMod 6, dirVec (d + 3) = -dirVec d := dirVec_add_three
  have key : ∀ u y : Node, InN2 u y → InN2 (-u) (-y) := by
    rintro u y ⟨h, d, hd⟩
    refine ⟨fun e => h (neg_injective e), d + 3, ?_⟩
    rcases hd with rfl | ⟨e, rfl⟩
    · left; rw [h3]; abel
    · right; exact ⟨e + 3, by rw [h3, h3]; abel⟩
  exact ⟨fun h => by simpa using key _ _ h, key u y⟩

theorem dirTo_neg (ρ : ZMod 6) (x y : Node) :
    dirTo ⟨ρ + 3, false⟩ (-x) (-y) = dirTo ⟨ρ, false⟩ x y := by
  unfold dirTo
  congr 1
  funext d
  have : (-y = -x + dirVec (ρ + 3 + d)) ↔ y = x + dirVec (ρ + d) := by
    rw [dir_flip, ← neg_add, neg_inj]
  exact decide_eq_decide.2 this

theorem at_sym (p : Node) (t : Option Node) (k k' : Fin c) (x : Node) :
    (sym p t k k').at x =
      if p = x then some 0 else if 0 = x then some 1 else if -p = x then some 2 else none := by
  by_cases h0 : p = x <;> by_cases h1 : (0 : Node) = x <;> by_cases h2 : -p = x <;>
    simp [Config.at, sym, List.find?, h0, h1, h2]

theorem cell_neg {p : Node} (hp : p ≠ 0) (t : Option Node) (k k' : Fin c) (u : Node) (ρ : ZMod 6)
    (x : Node) : cell Fresh.field (sym p t k k') (-u) ⟨ρ + 3, false⟩ (-x) =
      cell Fresh.field (sym p t k k') u ⟨ρ, false⟩ x := by
  have hpp : -p ≠ p := by
    intro h
    apply hp
    simp only [Prod.ext_iff, Prod.fst_neg, Prod.snd_neg] at h
    exact Prod.ext (by simp only [Prod.fst_zero]; omega) (by simp only [Prod.snd_zero]; omega)
  unfold cell
  simp only [has_neg, neg_inj, at_sym]
  by_cases hA : Fresh.field.Has x
  swap
  · simp [hA]
  by_cases hu : x = u
  · simp [hu]
  simp only [hA, hu, not_true_eq_false, ite_false]
  have e0 : (p = -x) ↔ (-p = x) := by rw [eq_neg_iff_add_eq_zero, neg_eq_iff_add_eq_zero]
  have e1 : ((0 : Node) = -x) ↔ (0 = x) := by rw [zero_eq_neg]; exact eq_comm
  simp only [e0, e1]
  by_cases h1 : p = x
  · subst h1
    simp only [hpp, hp.symm, ite_false, ite_true]
    cases t with
    | none => simp [sym]
    | some w => simp [sym, inN2_neg, dirTo_neg]
  by_cases h2 : -p = x
  · subst h2
    simp only [hpp.symm, ite_false, ite_true, show ¬ (0 : Node) = -p from fun h => hp (by simpa using h.symm)]
    cases t with
    | none => simp [sym]
    | some w =>
      have := inN2_neg u (-w)
      have h4 := dirTo_neg ρ (-p) (-w)
      rw [neg_neg] at this
      rw [neg_neg, neg_neg] at h4
      simp [sym, this, h4, eq_neg_iff_add_eq_zero, neg_eq_iff_add_eq_zero]
  · by_cases h3 : (0 : Node) = x
    · subst h3; simp [h1, h2, sym]
    · simp [h1, h2, h3]

theorem look_neg {p : Node} (hp : p ≠ 0) (t : Option Node) (k k' : Fin c) (i j : Fin 3)
    (hh : ((sym p t k k').shape j).head = -((sym p t k k').shape i).head)
    (ht : ((sym p t k k').shape j).tail = ((sym p t k k').shape i).tail.map (-·)) (ρ : ZMod 6) :
    look Fresh.field (sym p t k k') j ⟨ρ + 3, false⟩ = look Fresh.field (sym p t k k') i ⟨ρ, false⟩ := by
  unfold look
  simp only [hh, ht, View.mk.injEq]
  refine ⟨?_, ?_, ?_⟩
  · funext d
    rw [← cell_neg hp t k k' _ ρ]
    congr 1
    show _ + dirVec (ρ + 3 + d) = -(_ + dirVec (ρ + d))
    rw [dir_flip]; abel
  · funext d e
    rw [← cell_neg hp t k k' _ ρ]
    congr 1
    show _ + dirVec (ρ + 3 + d) + dirVec (ρ + 3 + e) = -(_ + dirVec (ρ + d) + dirVec (ρ + e))
    rw [dir_flip, dir_flip]; abel
  · cases ((sym p t k k').shape i).tail with
    | none => rfl
    | some y => exact dirTo_neg ρ _ y

/-! ### The decisions -/

/-- The reflected decision. -/
def negD : Silbot.Decision → Silbot.Decision
  | .stay => .stay
  | .toward w => .toward (-w)

variable {P : Algo}

/-- `z` decides the reflection of what `y` decides, when its rotation is the opposite one. This holds
for every algorithm. -/
theorem decide_z {p : Node} (hp : p ≠ 0) (t : Option Node) (k k' : Fin (P.extra + 1)) :
    decision P Fresh.field (sym p t k k') 2 ⟨3, false⟩ =
      ((decision P Fresh.field (sym p t k k') 0 ⟨0, false⟩).1,
        negD (decision P Fresh.field (sym p t k k') 0 ⟨0, false⟩).2) := by
  have hl := look_neg hp t k k' 0 2 rfl rfl 0
  rw [show (0 : ZMod 6) + 3 = 3 by decide] at hl
  unfold decision
  rw [hl]
  cases t with
  | some w => simp [sym, negD]
  | none =>
    simp only [sym, Matrix.cons_val, Option.map_none, ite_true]
    generalize (P.rule _).2 = a
    cases a with
    | stay => rfl
    | expand d =>
      have e : -p + dirVec (3 + d) = -(p + dirVec (0 + d)) := by
        have := dir_flip 0 d
        rw [show (0 : ZMod 6) + 3 = 3 by decide] at this
        rw [this]; abel
      simp only [resolve, LocalOrientation.toGlobal, Bool.false_eq_true, ite_false, e, has_neg]
      split_ifs <;> rfl

/-- The middle stays, because its view is the same in two opposite frames. -/
theorem decide_m (h : NoCompass P) {p : Node} (hp : p ≠ 0) (t : Option Node)
    (k k' : Fin (P.extra + 1)) :
    (decision P Fresh.field (sym p t k k') 1 ⟨0, false⟩).2 = .stay := by
  have hl := look_neg hp t k k' 1 1 (by simp [sym]) (by simp [sym]) 0
  rw [show (0 : ZMod 6) + 3 = 3 by decide] at hl
  have hd := congrArg Prod.snd (h Fresh.field (sym p t k k') 1 0 3)
  unfold decision at hd ⊢
  rw [hl] at hd
  simp only [sym, Matrix.cons_val, ite_true] at hd ⊢
  generalize (P.rule _).2 = a at hd ⊢
  cases a with
  | stay => rfl
  | expand d =>
    exfalso
    have hH : ∀ d : ZMod 6, Fresh.field.Has (dirVec d) := by decide
    simp only [resolve, LocalOrientation.toGlobal, Bool.false_eq_true, ite_false, hH, ite_true,
      zero_add (dirVec _), Silbot.Decision.toward.injEq] at hd
    exact dir_back d hd

/-- What `y` can decide: to stay, or to expand toward a node within three hops of `m`. At three hops
it sees nobody, all frames look alike, and it stays. -/
theorem decide_y (h : NoCompass P) {p : Node} {t : Option Node} (hk : Ok p t)
    (k k' : Fin (P.extra + 1)) :
    (decision P Fresh.field (sym p t k k') 0 ⟨0, false⟩).2 = .stay ∨
      t = none ∧ ∃ d, Hex 3 (p + dirVec d) ∧
        (decision P Fresh.field (sym p t k k') 0 ⟨0, false⟩).2 = .toward (p + dirVec d) := by
  obtain ⟨hp, h3, -⟩ := hk
  cases t with
  | some w => left; simp [decision, sym]
  | none =>
  by_cases h2 : Hex 2 p
  · unfold decision
    simp only [sym, Matrix.cons_val, ite_true]
    generalize (P.rule _).2 = a
    cases a with
    | stay => exact Or.inl rfl
    | expand d =>
      simp only [resolve]
      split_ifs
      · refine Or.inr ⟨trivial, _, ?_, rfl⟩
        have := dir_bound ((⟨0, false⟩ : LocalOrientation).toGlobal d)
        simp only [Hex, Prod.fst_add, Prod.snd_add] at h2 ⊢
        omega
      · exact Or.inl rfl
  · left
    have hcell : ∀ o : LocalOrientation, ∀ v : Node, Hex 2 v → cell Fresh.field (sym p none k k') p o (p + v) =
        if v = 0 then .self else .empty := by
      intro o v hv
      have hA : Fresh.field.Has (p + v) := by
        simp only [Hex, Area.Has, Fresh.field, Prod.fst_add, Prod.snd_add] at *; omega
      have a1 : ¬ (0 : Node) = p + v := by
        intro e
        simp only [Prod.ext_iff, Prod.fst_zero, Prod.snd_zero, Prod.fst_add, Prod.snd_add] at e
        simp only [Hex] at *; omega
      have a2 : ¬ -p = p + v := by
        intro e
        simp only [Prod.ext_iff, Prod.fst_neg, Prod.snd_neg, Prod.fst_add, Prod.snd_add] at e
        simp only [Hex] at *; omega
      by_cases hv0 : v = 0
      · subst hv0; simp only [add_zero] at hA ⊢; simp [cell, hA]
      · simp [cell, hA, at_sym, a1, a2, hv0]
    have b1 : ∀ d : ZMod 6, Hex 2 (dirVec d) := by
      intro d; have := dir_bound d; simp only [Hex]; omega
    have b2 : ∀ d e : ZMod 6, Hex 2 (dirVec d + dirVec e) := by
      intro d e; have := dir_bound d; have := dir_bound e
      simp only [Hex, Prod.fst_add, Prod.snd_add]; omega
    have hl : look Fresh.field (sym p none k k') 0 ⟨0, false⟩ =
        look Fresh.field (sym p none k k') 0 ⟨1, false⟩ := by
      unfold look
      rw [View.mk.injEq]
      refine ⟨?_, ?_, rfl⟩
      · funext d
        exact (hcell _ _ (b1 _)).trans ((by rw [ite_eq_right (dir_ne _), ite_eq_right (dir_ne _)] :
          (if dirVec _ = 0 then _ else _) = if dirVec _ = 0 then _ else _).trans (hcell _ _ (b1 _)).symm)
      · funext d e
        show cell _ _ p _ (p + dirVec (0 + d) + dirVec (0 + e)) =
          cell _ _ p _ (p + dirVec (1 + d) + dirVec (1 + e))
        rw [add_assoc, add_assoc, hcell _ _ (b2 _ _), hcell _ _ (b2 _ _)]
        simp only [dir_zero]
    have hd := congrArg Prod.snd (h Fresh.field (sym p none k k') 0 0 1)
    unfold decision at hd ⊢
    rw [← hl] at hd
    simp only [sym, Matrix.cons_val, ite_true] at hd ⊢
    generalize (P.rule _).2 = a at hd ⊢
    cases a with
    | stay => rfl
    | expand d =>
      exfalso
      have hH : ∀ e : ZMod 6, Fresh.field.Has (p + dirVec e) := by
        intro e
        have := dir_bound e
        simp only [Hex, Area.Has, Fresh.field, Prod.fst_add, Prod.snd_add] at *; omega
      simp only [resolve, LocalOrientation.toGlobal, Bool.false_eq_true, ite_false, hH, ite_true,
        Silbot.Decision.toward.injEq, add_right_inj] at hd
      exact dir_turn d hd

/-! ### The moves -/

theorem move_all (s : Config c) (hal : ∀ j, s.alive j = true) (i : Fin 3) (h : s.alive i = true)
    (a : Silbot.Decision) : Silbot.moveShape s.living ⟨i, h⟩ a = Silbot.moveShape s.shape i a := by
  have h1 : ∀ x, Silbot.occupiedAt s.living x ↔ Silbot.occupiedAt s.shape x := fun x =>
    ⟨fun ⟨j, hj⟩ => ⟨j.1, hj⟩, fun ⟨j, hj⟩ => ⟨⟨j, hal j⟩, hj⟩⟩
  have h2 : ∀ x y, Silbot.edgeOccupied s.living x y ↔ Silbot.edgeOccupied s.shape x y := fun x y =>
    ⟨fun ⟨j, hj⟩ => ⟨j.1, hj⟩, fun ⟨j, hj⟩ => ⟨⟨j, hal j⟩, hj⟩⟩
  have hl : s.living ⟨i, h⟩ = s.shape i := rfl
  cases ht : (s.shape i).tail with
  | some w =>
    by_cases ho : Silbot.occupiedAt s.shape w
    · rw [Silbot.contract_blocked _ i w a ht ho,
        Silbot.contract_blocked _ ⟨i, h⟩ w a (hl ▸ ht) ((h1 w).2 ho), hl]
    · rw [Silbot.contract_forced _ i w a ht ho,
        Silbot.contract_forced _ ⟨i, h⟩ w a (hl ▸ ht) (fun x => ho ((h1 w).1 x))]
  | none =>
    cases a with
    | stay => simp only [Silbot.moveShape, hl, ht]
    | toward w =>
      have h3 := h2 (s.shape i).head w
      by_cases he : lattice.Adj (s.shape i).head w ∧ ¬ Silbot.edgeOccupied s.shape (s.shape i).head w
      · have he' : lattice.Adj (s.shape i).head w ∧
            ¬ Silbot.edgeOccupied s.living (s.shape i).head w := ⟨he.1, fun x => he.2 (h3.1 x)⟩
        simp only [Silbot.moveShape, hl, ht]
        rw [ite_eq_left he]
        exact ite_eq_left he'
      · have he' : ¬ (lattice.Adj (s.shape i).head w ∧
            ¬ Silbot.edgeOccupied s.living (s.shape i).head w) := fun x => he ⟨x.1, fun y => x.2 (h3.2 y)⟩
        simp only [Silbot.moveShape, hl, ht]
        rw [ite_eq_right he]
        exact ite_eq_right he'

/-- The next shape of `y`. A target at the origin is blocked by `m`. -/
def nxt (p : Node) (t : Option Node) (a : Silbot.Decision) : Silbot.Shape :=
  match t, a with
  | some w, _ => if w = 0 then ⟨p, some w⟩ else ⟨w, none⟩
  | none, .stay => ⟨p, none⟩
  | none, .toward w => ⟨p, some w⟩

/-- The decision `a` is one that `y` can take. -/
def Can (p : Node) (t : Option Node) (a : Silbot.Decision) : Prop :=
  a = .stay ∨ t = none ∧ ∃ d, Hex 3 (p + dirVec d) ∧ a = .toward (p + dirVec d)

theorem nxt_ok {p : Node} {t : Option Node} {a : Silbot.Decision} (hk : Ok p t) (ha : Can p t a) :
    Ok (nxt p t a).head (nxt p t a).tail := by
  obtain ⟨hp, h3, ht⟩ := hk
  cases t with
  | some w =>
    simp only [nxt]
    split_ifs with hw
    · exact ⟨hp, h3, ht⟩
    · exact ⟨hw, (ht w rfl).1, by simp⟩
  | none =>
    rcases ha with rfl | ⟨-, d, hd, rfl⟩
    · exact ⟨hp, h3, by simp [nxt]⟩
    · refine ⟨hp, h3, fun w hw => ?_⟩
      obtain rfl : p + dirVec d = w := by simpa [nxt] using hw
      exact ⟨hd, d, rfl⟩

/-- `p` and `-p` are neither equal nor adjacent. -/
theorem no_meet {p : Node} (hp : p ≠ 0) : -p ≠ p ∧ ∀ d, p + dirVec d ≠ -p := by
  constructor
  · intro h
    apply hp
    simp only [Prod.ext_iff, Prod.fst_neg, Prod.snd_neg] at h
    exact Prod.ext (by simp only [Prod.fst_zero]; omega) (by simp only [Prod.snd_zero]; omega)
  · intro d h
    have := dir_odd d
    simp only [Prod.ext_iff, Prod.fst_neg, Prod.snd_neg, Prod.fst_add, Prod.snd_add] at h
    omega

theorem ne_zero_neg {w : Node} (h : w ≠ 0) : -w ≠ w := (no_meet h).1

theorem move_y {p : Node} {t : Option Node} {a : Silbot.Decision} (hk : Ok p t) (ha : Can p t a) :
    Silbot.moveShape ![⟨p, t⟩, ⟨0, none⟩, ⟨-p, t.map (-·)⟩] 0 a = nxt p t a := by
  obtain ⟨hp, -, ht⟩ := hk
  cases t with
  | some w =>
    obtain ⟨-, d, rfl⟩ := ht w rfl
    by_cases hw : p + dirVec d = 0
    · rw [Silbot.contract_blocked _ _ (p + dirVec d) _ rfl ⟨1, hw.symm⟩]
      simp only [nxt, hw, ite_true]; rfl
    · rw [Silbot.contract_forced _ _ (p + dirVec d) _ rfl]
      · simp only [nxt, hw, ite_false]
      · rintro ⟨j, hj⟩
        fin_cases j
        · exact dir_ne d (by simpa using hj)
        · exact hw hj.symm
        · exact (no_meet hp).2 d hj.symm
  | none =>
    rcases ha with rfl | ⟨-, d, hd, rfl⟩
    · rfl
    · refine Silbot.expand_on_free_edge _ _ _ rfl ⟨d, rfl⟩ ?_
      rintro ⟨j, hj⟩
      fin_cases j <;> simp [Silbot.Uses] at hj

theorem move_z {p : Node} {t : Option Node} {a : Silbot.Decision} (hk : Ok p t) (ha : Can p t a) :
    Silbot.moveShape ![nxt p t a, ⟨0, none⟩, ⟨-p, t.map (-·)⟩] 2 (negD a) =
      ⟨-(nxt p t a).head, (nxt p t a).tail.map (-·)⟩ := by
  obtain ⟨hp, -, ht⟩ := hk
  cases t with
  | some w =>
    obtain ⟨-, d, rfl⟩ := ht w rfl
    by_cases hw : p + dirVec d = 0
    · rw [Silbot.contract_blocked _ _ (-(p + dirVec d)) _ rfl ⟨1, by rw [hw]; simp⟩]
      simp only [nxt, hw, ite_true]; rfl
    · rw [Silbot.contract_forced _ _ (-(p + dirVec d)) _ rfl]
      · simp only [nxt, hw, ite_false, Option.map_none]
      · rintro ⟨j, hj⟩
        fin_cases j
        · simp only [nxt, hw, ite_false] at hj
          exact ne_zero_neg hw hj.symm
        · exact hw (neg_eq_zero.1 hj.symm)
        · exact dir_ne d (by simpa using hj)
  | none =>
    rcases ha with rfl | ⟨-, d, hd, rfl⟩
    · rfl
    · refine Silbot.expand_on_free_edge _ _ _ rfl ⟨d + 3, ?_⟩ ?_
      · show -(p + dirVec d) = -p + dirVec (d + 3)
        rw [dirVec_add_three]; abel
      rintro ⟨j, hj⟩
      fin_cases j
      · rcases hj with ⟨h1, -⟩ | ⟨h1, -⟩
        · exact (no_meet hp).1 h1.symm
        · exact (no_meet hp).2 d (by rw [← neg_eq_iff_eq_neg]; exact h1.symm)
      · simp [Silbot.Uses] at hj
      · simp [Silbot.Uses] at hj

/-! ### One period of the synchronous run -/

/-- The world: the straight start in the centre of the large rhombus, the black hole at `(8,0)`. -/
abbrev world : World := Fresh.line (8, 0)

/-- The schedule: all look, then all move. The rotations of `y` and `z` are opposite. -/
def run : Silbot.Run (Fin 3) :=
  ⟨fun t => match t % 6 with
    | 0 => .look 0 | 1 => .look 1 | 2 => .look 2 | 3 => .move 0 | 4 => .move 1 | _ => .move 2,
   ![⟨0, false⟩, ⟨0, false⟩, ⟨3, false⟩]⟩

theorem ev_run (n : ℕ) : run.ev (6 * n) = .look 0 ∧ run.ev (6 * n + 1) = .look 1 ∧
    run.ev (6 * n + 2) = .look 2 ∧ run.ev (6 * n + 3) = .move 0 ∧ run.ev (6 * n + 4) = .move 1 ∧
    run.ev (6 * n + 5) = .move 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [run, show 6 * n % 6 = 0 by omega]
  · simp only [run, show (6 * n + 1) % 6 = 1 by omega]
  · simp only [run, show (6 * n + 2) % 6 = 2 by omega]
  · simp only [run, show (6 * n + 3) % 6 = 3 by omega]
  · simp only [run, show (6 * n + 4) % 6 = 4 by omega]
  · simp only [run, show (6 * n + 5) % 6 = 5 by omega]

theorem ne_hole {v : Node} (h : Hex 3 v) : v ≠ (8, 0) := by
  rintro rfl
  simp only [Hex] at h
  omega

theorem hex_neg {n : ℤ} {v : Node} (h : Hex n v) : Hex n (-v) := by
  simp only [Hex, Prod.fst_neg, Prod.snd_neg] at *
  omega

/-- A configuration written out. -/
def mk (a b d : Silbot.Shape) (k k' k'' : Fin c) : Config c := ⟨![a, b, d], ![k, k', k''], fun _ => true⟩

theorem act_mk (a b d : Silbot.Shape) (k k' k'' : Fin c) (i : Fin 3) (x : Decided c)
    (hh : (Silbot.moveShape ![a, b, d] i x.2).head ≠ (8, 0)) :
    (mk a b d k k' k'').act (8, 0) i rfl x =
      ⟨Function.update ![a, b, d] i (Silbot.moveShape ![a, b, d] i x.2),
        Function.update ![k, k', k''] i (x.1.getD (![k, k', k''] i)), fun _ => true⟩ := by
  have hm := move_all (mk a b d k k' k'') (fun _ => rfl) i rfl x.2
  simp only [Config.act, hm]
  show Config.mk _ _ (Function.update (fun _ => true) i
    (decide ((Silbot.moveShape ![a, b, d] i x.2).head ≠ (8, 0)))) = _
  rw [decide_eq_true hh]
  congr 1
  exact Function.update_eq_self i _

/-- The pending decisions. -/
abbrev Pend (c : ℕ) := Fin 3 → Option (Decided c)

/-- **One period.** Six events lead from a symmetric configuration to a symmetric configuration, and
respect the phase discipline. -/
theorem period (h : NoCompass P) (n : ℕ) {p : Node} {t : Option Node} {k k' : Fin (P.extra + 1)}
    (hk : Ok p t) (hs : states P world run (6 * n) = ⟨sym p t k k', ![none, none, none]⟩) :
    (∃ p' t' l l', Ok p' t' ∧
      states P world run (6 * n + 6) = ⟨sym p' t' l l', ![none, none, none]⟩) ∧
    (states P world run (6 * n + 1)).pending 1 = none ∧
    (states P world run (6 * n + 2)).pending 2 = none ∧
    (states P world run (6 * n + 3)).pending 0 ≠ none ∧
    (states P world run (6 * n + 4)).pending 1 ≠ none ∧
    (states P world run (6 * n + 5)).pending 2 ≠ none := by
  obtain ⟨e0, e1, e2, e3, e4, e5⟩ := ev_run n
  have hz := decide_z (P := P) hk.1 t k k'
  have hm := decide_m h hk.1 t k k'
  have hy : Can p t _ := decide_y h hk k k'
  set dy := decision P Fresh.field (sym p t k k') 0 ⟨0, false⟩ with hdy
  set dm := decision P Fresh.field (sym p t k k') 1 ⟨0, false⟩ with hdm
  set dz := decision P Fresh.field (sym p t k k') 2 ⟨3, false⟩ with hdz
  have hok := nxt_ok hk hy
  have s1 : states P world run (6 * n + 1) = ⟨sym p t k k', ![some dy, none, none]⟩ := by
    rw [states, hs, e0]
    refine (step_look P world run.orient (i := 0) rfl rfl).trans ?_
    congr 1
    funext j; fin_cases j <;> rfl
  have s2 : states P world run (6 * n + 2) = ⟨sym p t k k', ![some dy, some dm, none]⟩ := by
    rw [states, s1, e1]
    refine (step_look P world run.orient (i := 1) rfl rfl).trans ?_
    congr 1
    funext j; fin_cases j <;> rfl
  have s3 : states P world run (6 * n + 3) = ⟨sym p t k k', ![some dy, some dm, some dz]⟩ := by
    rw [states, s2, e2]
    refine (step_look P world run.orient (i := 2) rfl rfl).trans ?_
    congr 1
    funext j; fin_cases j <;> rfl
  have s4 : states P world run (6 * n + 4) =
      ⟨mk (nxt p t dy.2) ⟨0, none⟩ ⟨-p, t.map (-·)⟩ (dy.1.getD k) k' k, ![none, some dm, some dz]⟩ := by
    rw [states, s3, e3]
    refine (step_move P world run.orient (i := 0) (a := dy) rfl rfl).trans ?_
    have hmv := move_y hk hy
    have := act_mk ⟨p, t⟩ ⟨0, none⟩ ⟨-p, t.map (-·)⟩ k k' k 0 dy (by rw [hmv]; exact ne_hole hok.2.1)
    rw [hmv] at this
    refine congrArg₂ State.mk (this.trans ?_) ?_
    · unfold mk
      congr 1 <;> (funext j; fin_cases j <;> rfl)
    · funext j; fin_cases j <;> rfl
  have s5 : states P world run (6 * n + 5) =
      ⟨mk (nxt p t dy.2) ⟨0, none⟩ ⟨-p, t.map (-·)⟩ (dy.1.getD k) (dm.1.getD k') k,
        ![none, none, some dz]⟩ := by
    rw [states, s4, e4]
    refine (step_move P world run.orient (i := 1) (a := dm) rfl rfl).trans ?_
    have hmv : Silbot.moveShape ![nxt p t dy.2, ⟨0, none⟩, ⟨-p, t.map (-·)⟩] 1 dm.2 = ⟨0, none⟩ := by
      rw [hm]; rfl
    have := act_mk (nxt p t dy.2) ⟨0, none⟩ ⟨-p, t.map (-·)⟩ (dy.1.getD k) k' k 1 dm
      (by rw [hmv]; decide)
    rw [hmv] at this
    refine congrArg₂ State.mk (this.trans ?_) ?_
    · unfold mk
      congr 1 <;> (funext j; fin_cases j <;> rfl)
    · funext j; fin_cases j <;> rfl
  have s6 : states P world run (6 * n + 6) =
      ⟨sym (nxt p t dy.2).head (nxt p t dy.2).tail (dy.1.getD k) (dm.1.getD k'),
        ![none, none, none]⟩ := by
    rw [states, s5, e5]
    refine (step_move P world run.orient (i := 2) (a := dz) rfl rfl).trans ?_
    have hmv := move_z hk hy
    have hz2 : dz.2 = negD dy.2 := congrArg Prod.snd hz
    have hz1 : dz.1 = dy.1 := by rw [hz]
    rw [← hz2] at hmv
    have := act_mk (nxt p t dy.2) ⟨0, none⟩ ⟨-p, t.map (-·)⟩ (dy.1.getD k) (dm.1.getD k') k 2 dz
      (by rw [hmv]; exact ne_hole (hex_neg hok.2.1))
    rw [hmv, hz1] at this
    refine congrArg₂ State.mk (this.trans ?_) ?_
    · unfold sym
      congr 1 <;> (funext j; fin_cases j <;> rfl)
    · funext j; fin_cases j <;> rfl
  refine ⟨⟨_, _, _, _, hok, s6⟩, ?_, ?_, ?_, ?_, ?_⟩
  · rw [s1]; rfl
  · rw [s2]; rfl
  · rw [s3]; exact Option.some_ne_none _
  · rw [s4]; exact Option.some_ne_none _
  · rw [s5]; exact Option.some_ne_none _

/-- At the start of every period the configuration is symmetric and `y` is within three hops. -/
theorem symmetric (h : NoCompass P) (n : ℕ) : ∃ p t k k', Ok p t ∧
    states P world run (6 * n) = ⟨sym p t k k', ![none, none, none]⟩ := by
  induction n with
  | zero =>
    refine ⟨(-1, 0), none, 0, 0, ⟨by decide, by unfold Hex; decide, by simp⟩, ?_⟩
    show initial P world = _
    unfold initial sym
    congr 1
    · congr 1 <;> (funext j; fin_cases j <;> rfl)
    · funext j; fin_cases j <;> rfl
  | succ n ih =>
    obtain ⟨p, t, k, k', hk, hs⟩ := ih
    exact (period h n hk hs).1

theorem run_admissible (h : NoCompass P) : Admissible P world run := by
  refine ⟨fun i => by fin_cases i <;> rfl, fun t i _ => ?_, fun i t => ?_⟩
  · obtain ⟨n, m, hm, rfl⟩ : ∃ n m, m < 6 ∧ t = 6 * n + m := ⟨t / 6, t % 6, by omega, by omega⟩
    obtain ⟨p, q, k, k', hk, hs⟩ := symmetric h n
    obtain ⟨-, a1, a2, a3, a4, a5⟩ := period h n hk hs
    obtain ⟨e0, e1, e2, e3, e4, e5⟩ := ev_run n
    interval_cases m
    · rw [add_zero, e0]
      exact ⟨fun e => by cases e; rw [hs]; rfl, fun e => by cases e⟩
    · rw [e1]; exact ⟨fun e => by cases e; exact a1, fun e => by cases e⟩
    · rw [e2]; exact ⟨fun e => by cases e; exact a2, fun e => by cases e⟩
    · rw [e3]; exact ⟨fun e => (by cases e), fun e => by cases e; exact a3⟩
    · rw [e4]; exact ⟨fun e => (by cases e), fun e => by cases e; exact a4⟩
    · rw [e5]; exact ⟨fun e => (by cases e), fun e => by cases e; exact a5⟩
  · obtain ⟨e0, e1, e2, e3, e4, e5⟩ := ev_run t
    fin_cases i
    · exact ⟨⟨_, by omega, e0⟩, ⟨_, by omega, e3⟩⟩
    · exact ⟨⟨_, by omega, e1⟩, ⟨_, by omega, e4⟩⟩
    · exact ⟨⟨_, by omega, e2⟩, ⟨_, by omega, e5⟩⟩

theorem walk_neg (u : Node) (l : List (ZMod 6)) :
    walk ⟨3, false⟩ (-u) l = -walk ⟨0, false⟩ u l := by
  induction l generalizing u with
  | nil => rfl
  | cons d l ih =>
    have e : -u + dirVec (3 + d) = -(u + dirVec (0 + d)) := by
      have := dir_flip 0 d
      rw [show (0 : ZMod 6) + 3 = 3 by decide] at this
      rw [this]; abel
    show walk ⟨3, false⟩ (-u + dirVec (3 + d)) l = -walk ⟨0, false⟩ (u + dirVec (0 + d)) l
    rw [e]; exact ih _

/-- **An algorithm that does not use the compass fails, with any number of colours and for both
goals**, although the rotations are fixed for the whole run. -/
theorem fails (g : Goal) (P : Algo) (h : NoCompass P) : ¬ Solves g P world := by
  intro hs
  obtain ⟨t, -, hq, hg⟩ := hs run (run_admissible h)
  obtain ⟨p, q, k, k', ⟨hp, h3, -⟩, he⟩ := symmetric h t
  have hc := hq (6 * t) (by omega)
  rw [he] at hc
  rw [← hc] at hg
  have g0 := hg 0 rfl
  have g2 := hg 2 rfl
  cases g with
  | proximity =>
    obtain ⟨-, d, hd⟩ := (g0.2 _ g0.1).1
    change ((8, 0) : Node) = p + dirVec d ∨ ∃ e, ((8, 0) : Node) = p + dirVec d + dirVec e at hd
    have := dir_bound d
    rcases hd with hd | ⟨e, hd⟩
    · simp only [Prod.ext_iff, Prod.fst_add, Prod.snd_add] at hd
      simp only [Hex] at h3
      omega
    · have := dir_bound e
      simp only [Prod.ext_iff, Prod.fst_add, Prod.snd_add] at hd
      simp only [Hex] at h3
      omega
  | exact =>
    change candidates P Fresh.field (sym p q k k') 0 ⟨0, false⟩ = {(8, 0)} at g0
    change candidates P Fresh.field (sym p q k k') 2 ⟨3, false⟩ = {(8, 0)} at g2
    have hm : ((8, 0) : Node) ∈ candidates P Fresh.field (sym p q k k') 0 ⟨0, false⟩ := by
      rw [g0]; exact Finset.mem_singleton_self _
    obtain ⟨l, hl, hw⟩ := Finset.mem_image.1 hm
    have hv := look_neg hp q k k' 0 2 rfl rfl 0
    rw [show (0 : ZMod 6) + 3 = 3 by decide] at hv
    have hm2 : -((8, 0) : Node) ∈ candidates P Fresh.field (sym p q k k') 2 ⟨3, false⟩ := by
      refine Finset.mem_image.2 ⟨l, by rw [hv]; exact hl, ?_⟩
      rw [← hw]; exact walk_neg p l
    rw [g2, Finset.mem_singleton] at hm2
    exact absurd hm2 (by decide)

end OneColourFixed

/-- The uniform form of `OneColourFixed.fails`. -/
theorem oneColourFixed_noCompass_fails (g : Goal) (P : Algo) (h : OneColourFixed.NoCompass P) :
    ∃ w : World, w.Admitted ∧ ¬ Solves g P w :=
  ⟨OneColourFixed.world, line_admitted (by decide), OneColourFixed.fails g P h⟩

/-- **A solver needs the compass**: if an algorithm solves every admitted instance, then in some
configuration a particle decides differently in two frames. -/
theorem oneColourFixed_solver_uses_compass (g : Goal) (P : Algo)
    (h : ∀ w : World, w.Admitted → Solves g P w) :
    ∃ (A : Area) (s : Config (P.extra + 1)) (i : Fin 3) (ρ ρ' : ZMod 6),
      decision P A s i ⟨ρ, false⟩ ≠ decision P A s i ⟨ρ', false⟩ := by
  by_contra hcon
  push Not at hcon
  obtain ⟨w, hw, hn⟩ := oneColourFixed_noCompass_fails g P hcon
  exact hn (h w hw)

/-! # Two survivors in opposite frames: Theorem 3 with rotations fixed for the run -/

namespace OneColourFixedOpp

open Fresh

/-! ## Runs of a one-colour algorithm with fixed rotations, as sequences of short pieces -/

/-- A short piece of a run: nothing; `i` looks and moves; `i` and `j` look, then both move. -/
inductive Mac where
  | nop
  | one (i : Fin 3)
  | two (i j : Fin 3) (h : i ≠ j)

/-- The particle takes part in the piece. -/
def Mac.Has : Mac → Fin 3 → Prop
  | .nop, _ => False
  | .one i, x => x = i
  | .two i j _, x => x = i ∨ x = j

section Engine
variable (rule : View 1 → Option (Fin 1) × Silbot.Action) (out : View 1 → Finset (List (ZMod 6)))
  (A : Area) (K : Fin 3 → ZMod 6)

/-- What particle `i` sees. Its rotation is `K i`, for the whole run. -/
def vf (f : Conf) (i : Fin 3) : View 1 := look A (full f) i ⟨K i, false⟩

/-- What particle `i` decides. -/
def wf (f : Conf) (i : Fin 3) : Silbot.Decision :=
  match f i with
  | none => .stay
  | some S => if S.tail = none then resolve A S ⟨K i, false⟩ (rule (vf A K f i)).2 else .stay

/-- The configuration after a piece, with the black hole at `b`. -/
def ap (b : Node) (f : Conf) : Mac → Conf
  | .nop => f
  | .one i => push b f i (wf rule A K f i)
  | .two i j _ => push b (push b f i (wf rule A K f i)) j (wf rule A K f j)

/-- The configurations of a run. -/
def sq (b : Node) (ms : ℕ → Mac) (f : Conf) : ℕ → Conf
  | 0 => f
  | t + 1 => ap rule A K b (sq b ms f t) (ms t)

/-- Some particle is alive, and the output of every survivor names `b`. -/
def Nm (b : Node) (f : Conf) : Prop :=
  (∃ i, f i ≠ none) ∧ ∀ i S, f i = some S →
    (out (vf A K f i)).Nonempty ∧ ∀ l ∈ out (vf A K f i), b = S.head + disp (K i) l

/-- **The adversary defeats the algorithm from the particles `f`**, with these fixed rotations: some
fair run never reaches a final configuration in which all survivors name `b`. -/
def WinC (b : Node) (f : Conf) : Prop :=
  ∃ ms : ℕ → Mac, (∀ i t, ∃ u ≥ t, (ms u).Has i) ∧
    ∀ t, ¬ ((∀ u ≥ t, sq rule A K b ms f u = sq rule A K b ms f t) ∧
      Nm out A K b (sq rule A K b ms f t))

/-- The configuration after a list of pieces. -/
def rn (b : Node) (f : Conf) (l : List Mac) : Conf := l.foldl (ap rule A K b) f

variable {rule out A K}

theorem rn_append (b : Node) (f : Conf) (l m : List Mac) :
    rn rule A K b f (l ++ m) = rn rule A K b (rn rule A K b f l) m := by simp [rn]

theorem WinC.cons {b : Node} {f : Conf} (m : Mac) (h : WinC rule out A K b (ap rule A K b f m)) :
    WinC rule out A K b f := by
  obtain ⟨ms, hf, hn⟩ := h
  let ms' : ℕ → Mac := fun t => Nat.casesOn t m ms
  have hs : ∀ t, sq rule A K b ms' f (t + 1) = sq rule A K b ms (ap rule A K b f m) t := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih => rw [sq, ih]; rfl
  refine ⟨ms', fun i t => ?_, ?_⟩
  · obtain ⟨u, hu, h1⟩ := hf i t
    exact ⟨u + 1, by omega, h1⟩
  · rintro t ⟨hq, hg⟩
    refine hn t ⟨fun u hu => ?_, ?_⟩
    · rw [← hs, ← hs, hq (u + 1) (by omega), hq (t + 1) (by omega)]
    · rw [← hs, hq (t + 1) (by omega)]; exact hg

theorem WinC.of_list {b : Node} {f : Conf} (l : List Mac)
    (h : WinC rule out A K b (rn rule A K b f l)) : WinC rule out A K b f := by
  induction l generalizing f with
  | nil => exact h
  | cons m l ih => exact (ih h).cons m

theorem ap_dead {b : Node} {f : Conf} {i : Fin 3} (h : f i = none) :
    ap rule A K b f (.one i) = f := by simp only [ap, push, h]

/-- **Traps** with fixed rotations. -/
theorem win_of_trap {b : Node} (Z : Conf → Prop)
    (h : ∀ f, Z f → ∃ l1 l2, Z (rn rule A K b f (l1 ++ l2)) ∧
      (∀ i, f i ≠ none → ∃ m ∈ l1 ++ l2, Mac.Has m i) ∧
      (¬ Nm out A K b f ∨ rn rule A K b f l1 ≠ f))
    {f : Conf} (hf : Z f) : WinC rule out A K b f := by
  classical
  have h' : ∀ f, Z f → ∃ l, Z (rn rule A K b f l) ∧ (∀ i, ∃ m ∈ l, Mac.Has m i) ∧
      (¬ Nm out A K b f ∨ ∃ n ≤ l.length, rn rule A K b f (l.take n) ≠ f) := by
    intro f hf
    obtain ⟨l1, l2, h1, h2, h3⟩ := h f hf
    have hd : ∀ L : List (Fin 3), (∀ i ∈ L, f i = none) → rn rule A K b f (L.map .one) = f := by
      intro L
      induction L with
      | nil => intro _; rfl
      | cons a L ih =>
        intro hL
        have e : rn rule A K b f ((a :: L).map .one) =
          rn rule A K b (ap rule A K b f (.one a)) (L.map .one) := rfl
        rw [e, ap_dead (hL a (by simp))]
        exact ih fun i hi => hL i (by simp [hi])
    obtain ⟨D, hD, hD'⟩ : ∃ D : List Mac, rn rule A K b f D = f ∧ ∀ i, f i = none → .one i ∈ D := by
      refine ⟨(([0, 1, 2] : List (Fin 3)).filter fun i => decide (f i = none)).map .one,
        hd _ fun i hi => by simpa using (List.mem_filter.1 hi).2, fun i hi =>
        List.mem_map.2 ⟨i, List.mem_filter.2 ⟨by clear hi; fin_cases i <;> simp, by simpa using hi⟩, rfl⟩⟩
    refine ⟨(D ++ l1) ++ l2, ?_, fun i => ?_, ?_⟩
    · rw [List.append_assoc, rn_append, hD]; exact h1
    · by_cases hi : f i = none
      · refine ⟨.one i, ?_, rfl⟩
        rw [List.append_assoc]
        exact List.mem_append_left _ (hD' i hi)
      · obtain ⟨m, hm, hh⟩ := h2 i hi
        refine ⟨m, ?_, hh⟩
        rw [List.append_assoc]
        exact List.mem_append_right _ hm
    · refine h3.imp id fun h3 => ⟨(D ++ l1).length, ?_, ?_⟩
      · rw [List.length_append (as := D ++ l1)]; omega
      · rw [List.take_left, rn_append, hD]; exact h3
  clear h
  choose! B hB1 hB2 hB3 using h'
  let nx : Conf × List Mac → Conf × List Mac := fun x =>
    match x.2 with
    | [] => (x.1, B x.1)
    | e :: l => (ap rule A K b x.1 e, l)
  let X : ℕ → Conf × List Mac := fun t => nx^[t] (f, [])
  have hX : ∀ t, X (t + 1) = nx (X t) := fun t => Function.iterate_succ_apply' _ _ _
  let cur : ℕ → Mac := fun t => ((X t).2.head?).getD .nop
  have hst : ∀ t, sq rule A K b cur f t = (X t).1 := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [sq, ih, hX]
      rcases hx : (X t).2 with _ | ⟨e, l⟩
      · simp [cur, nx, hx, ap]
      · simp [cur, nx, hx]
  have hinv : ∀ t, Z (rn rule A K b (X t).1 (X t).2) := by
    intro t
    induction t with
    | zero => exact hf
    | succ t ih =>
      rw [hX]
      rcases hx : (X t).2 with _ | ⟨e, l⟩
      · rw [hx] at ih
        simp only [nx, hx]
        exact hB1 _ ih
      · rw [hx] at ih
        simp only [nx, hx]
        exact ih
  have hadv : ∀ n t, n ≤ (X t).2.length → (X (t + n)).1 = rn rule A K b (X t).1 ((X t).2.take n) ∧
      (X (t + n)).2 = (X t).2.drop n := by
    intro n
    induction n with
    | zero => intro t _; exact ⟨by simp [rn], by simp⟩
    | succ n ih =>
      intro t hn
      rcases hx : (X t).2 with _ | ⟨e, l⟩
      · simp [hx] at hn
      · have h1 : X (t + 1) = (ap rule A K b (X t).1 e, l) := by rw [hX]; simp only [nx, hx]
        have h2 := ih (t + 1) (by rw [h1]; simp only [hx, List.length_cons] at hn; simp; omega)
        rw [h1] at h2
        rw [show t + (n + 1) = t + 1 + n by omega]
        exact ⟨by rw [h2.1]; rfl, by rw [h2.2]; rfl⟩
  have hbd : ∀ t, ∃ u ≥ t, (X u).2 = [] := fun t =>
    ⟨t + (X t).2.length, by omega, by rw [(hadv _ t le_rfl).2]; simp⟩
  have hblock : ∀ u, (X u).2 = [] → Z (X u).1 ∧ X (u + 1) = ((X u).1, B (X u).1) := by
    intro u hu
    have := hinv u
    rw [hu] at this
    exact ⟨this, by rw [hX]; simp only [nx, hu]⟩
  refine ⟨cur, fun i t => ?_, ?_⟩
  · obtain ⟨u, hu, h0⟩ := hbd t
    obtain ⟨hz, h1⟩ := hblock u h0
    obtain ⟨m, hm, hmi⟩ := hB2 _ hz i
    obtain ⟨a, c, hac⟩ := List.append_of_mem hm
    have h2 := (hadv a.length (u + 1) (by rw [h1, hac]; simp)).2
    rw [h1, hac] at h2
    refine ⟨u + 1 + a.length, by omega, ?_⟩
    have : cur (u + 1 + a.length) = m := by simp [cur, h2]
    rw [this]; exact hmi
  · rintro t ⟨hq, hg⟩
    obtain ⟨u, hu, h0⟩ := hbd t
    obtain ⟨hz, h1⟩ := hblock u h0
    have hcu := hq u hu
    rw [hst u] at hcu
    rcases hB3 _ hz with hb | ⟨n, hle, hn⟩
    · exact hb (hcu ▸ hg)
    · apply hn
      have h2 := (hadv n (u + 1) (by rw [h1]; exact hle)).1
      rw [h1] at h2
      rw [← h2, ← hst, hq _ (by omega), hcu]

/-- A configuration that nobody changes, and in which somebody does not name `b`. -/
theorem win_frozen {b : Node} {f : Conf} (h : ∀ i, f i ≠ none → ap rule A K b f (.one i) = f)
    (hg : ¬ Nm out A K b f) : WinC rule out A K b f := by
  have h' : ∀ i, ap rule A K b f (.one i) = f := fun i => by
    by_cases hi : f i = none
    · exact ap_dead hi
    · exact h i hi
  refine win_of_trap (fun g => g = f) ?_ rfl
  rintro g rfl
  refine ⟨[.one 0, .one 1, .one 2], [], ?_, fun i _ => ⟨.one i, by fin_cases i <;> simp, rfl⟩, Or.inl hg⟩
  simp only [rn, List.append_nil, List.foldl, h']

/-! ### From these runs to the runs of the model -/

theorem look_full' {s : Config 1} {f : Conf} (ha : ∀ i, s.alive i = (f i).isSome)
    (hs : ∀ i S, f i = some S → s.shape i = S) {i : Fin 3} (hi : f i ≠ none)
    (o : LocalOrientation) : look A s i o = look A (full f) i o := by
  have hsh : ∀ j, f j ≠ none → s.shape j = (full f).shape j := by
    intro j hj
    obtain ⟨S, hS⟩ := Option.ne_none_iff_exists'.1 hj
    rw [hs j S hS]; simp [full, hS]
  have hat : ∀ x, s.at x = (full f).at x := by
    intro x
    unfold Config.at
    congr 1
    funext j
    by_cases hj : f j = none
    · simp [ha, full, hj]
    · rw [hsh j hj, ha]; rfl
  have hc : ∀ u x, cell A s u o x = cell A (full f) u o x := by
    intro u x
    unfold cell
    rw [hat]
    cases hx : (full f).at x with
    | none => rfl
    | some j =>
      have hj : f j ≠ none := by
        intro h0
        have := List.find?_some hx
        simp [full, h0] at this
      simp only [hsh j hj]
      congr 1
      congr 1
      cases ((full f).shape j).tail with
      | none => exact congrArg Cell.contracted (Subsingleton.elim (α := Fin 1) _ _)
      | some y => exact congrArg (Cell.expanded · _) (Subsingleton.elim (α := Fin 1) _ _)
  unfold look
  simp only [hsh i hi, hc]

section Bridge
variable {w : World}

/-- The rotations of the run. -/
def ori (K : Fin 3 → ZMod 6) : Fin 3 → LocalOrientation := fun i => ⟨K i, false⟩

/-- The phase discipline at one event. -/
def Ph (s : State 1) (e : Silbot.Event (Fin 3)) : Prop := ∀ i, s.cfg.alive i = true →
  (e = .look i → s.pending i = none) ∧ (e = .move i → s.pending i ≠ none)

theorem st_look {s : State 1} {f : Conf} {p : Fin 3 → Option Silbot.Decision} (h : Rel s f p)
    (i : Fin 3) (hp : f i ≠ none → p i = none) :
    Ph s (.look i) ∧ Rel (s.step (alg rule out) w (ori K) (.look i)) f
      (Function.update p i (some (wf rule w.area K f i))) := by
  obtain ⟨ha, hs, hq⟩ := h
  by_cases hi : f i = none
  · have hal : s.cfg.alive i = false := by rw [ha, hi]; rfl
    refine ⟨fun j hj => ⟨fun e => ?_, fun e => ?_⟩, ?_⟩
    · cases e; simp [hal] at hj
    · cases e
    · rw [step_look_idle _ _ _ (by simp [hal])]
      refine ⟨ha, hs, fun j hj => ?_⟩
      rw [Function.update_of_ne (by rintro rfl; exact hj hi)]
      exact hq j hj
  · have hn : s.pending i = none := by have := hq i hi; rw [hp hi] at this; simpa using this
    have hal : s.cfg.alive i = true := by rw [ha]; exact Option.isSome_iff_ne_none.2 hi
    refine ⟨fun j _ => ⟨fun e => ?_, fun e => ?_⟩, ?_⟩
    · cases e; exact hn
    · cases e
    · rw [step_look (alg rule out) w (ori K) hal hn]
      refine ⟨ha, hs, fun j hj => ?_⟩
      by_cases hji : j = i
      · subst hji
        simp only [Function.update_self, Option.map_some, Option.some.injEq]
        obtain ⟨S, hS⟩ := Option.ne_none_iff_exists'.1 hi
        have hl := look_full' (A := w.area) ha hs hi (ori K j)
        unfold decision wf
        rw [hs j S hS]
        simp only [hS]
        split_ifs with ht
        · show resolve w.area S (ori K j) (rule (look w.area s.cfg j (ori K j))).2 = _
          rw [hl]; rfl
        · rfl
      · simp only [Function.update_of_ne hji]; exact hq j hj

theorem st_move {s : State 1} {f : Conf} {p : Fin 3 → Option Silbot.Decision} (h : Rel s f p)
    (i : Fin 3) {a : Silbot.Decision} (hp : f i ≠ none → p i = some a) :
    Ph s (.move i) ∧ Rel (s.step (alg rule out) w (ori K) (.move i)) (push w.hole f i a)
      (Function.update p i none) := by
  obtain ⟨ha, hs, hq⟩ := h
  by_cases hi : f i = none
  · have hal : s.cfg.alive i = false := by rw [ha, hi]; rfl
    refine ⟨fun j hj => ⟨fun e => ?_, fun e => ?_⟩, ?_⟩
    · cases e
    · cases e; simp [hal] at hj
    · rw [step_move_idle _ _ _ (Or.inl hal)]
      simp only [push, hi]
      refine ⟨ha, hs, fun j hj => ?_⟩
      rw [Function.update_of_ne (by rintro rfl; exact hj hi)]
      exact hq j hj
  · obtain ⟨S, hS⟩ := Option.ne_none_iff_exists'.1 hi
    have hn := hq i hi
    rw [hp hi] at hn
    obtain ⟨c, hc, hca⟩ := Option.map_eq_some_iff.1 hn
    have hal : s.cfg.alive i = true := by rw [ha]; exact Option.isSome_iff_ne_none.2 hi
    refine ⟨fun j _ => ⟨fun e => ?_, fun e => ?_⟩, ?_⟩
    · cases e
    · cases e; rw [hc]; simp
    · rw [step_move (alg rule out) w (ori K) hal hc]
      have hm := mv_eq ha hs hS hal a
      have hpu : push w.hole f i a =
          Function.update f i (if (mv f S a).head = w.hole then none else some (mv f S a)) := by
        simp only [push, hS]
      rw [hpu]
      refine ⟨fun j => ?_, fun j T hT => ?_, fun j hj => ?_⟩
      · by_cases hji : j = i
        · subst hji
          simp only [Config.act, Function.update_self, hca, hm]
          split_ifs with hb <;> simp [hb]
        · simp only [Config.act, Function.update_of_ne hji]; exact ha j
      · by_cases hji : j = i
        · subst hji
          simp only [Function.update_self] at hT
          simp only [Config.act, Function.update_self, hca, hm]
          split_ifs at hT with hb
          exact Option.some.inj hT
        · simp only [Function.update_of_ne hji] at hT
          simp only [Config.act, Function.update_of_ne hji]; exact hs j T hT
      · by_cases hji : j = i
        · subst hji; simp
        · simp only [Function.update_of_ne hji] at hj ⊢; exact hq j hj

/-- The four events of a piece. -/
def blk : Mac → ℕ → Silbot.Event (Fin 3)
  | .nop, _ => .idle
  | .one i, r => if r = 0 then .look i else if r = 1 then .move i else .idle
  | .two i j _, r => if r = 0 then .look i else if r = 1 then .look j else if r = 2 then .move i else .move j

theorem st_blk {s : State 1} {f : Conf} (h : Rel s f fun _ => none) (m : Mac) :
    ∃ s1 s2 s3, s1 = s.step (alg rule out) w (ori K) (blk m 0) ∧
      s2 = s1.step (alg rule out) w (ori K) (blk m 1) ∧ s3 = s2.step (alg rule out) w (ori K) (blk m 2) ∧
      Ph s (blk m 0) ∧ Ph s1 (blk m 1) ∧ Ph s2 (blk m 2) ∧ Ph s3 (blk m 3) ∧
      Rel (s3.step (alg rule out) w (ori K) (blk m 3)) (ap rule w.area K w.hole f m) fun _ => none := by
  have hid : ∀ s, Ph s (.idle : Silbot.Event (Fin 3)) := fun s i _ => ⟨by simp, by simp⟩
  refine ⟨_, _, _, rfl, rfl, rfl, ?_⟩
  cases m with
  | nop => exact ⟨hid _, hid _, hid _, hid _, h⟩
  | one i =>
    obtain ⟨o1, r1⟩ := st_look (rule := rule) (out := out) (w := w) (K := K) h i fun _ => rfl
    obtain ⟨o2, r2⟩ := st_move (rule := rule) (out := out) (w := w) (K := K) r1 i
      fun _ => Function.update_self _ _ _
    refine ⟨o1, o2, hid _, hid _, ?_⟩
    simp only [Function.update_idem] at r2
    rw [show Function.update (fun _ => none) i none = fun _ : Fin 3 => (none : Option Silbot.Decision)
      from Function.update_eq_self _ _] at r2
    exact r2
  | two i j hij =>
    obtain ⟨o1, r1⟩ := st_look (rule := rule) (out := out) (w := w) (K := K) h i fun _ => rfl
    obtain ⟨o2, r2⟩ := st_look (rule := rule) (out := out) (w := w) (K := K) r1 j
      fun _ => by rw [Function.update_of_ne hij.symm]
    obtain ⟨o3, r3⟩ := st_move (rule := rule) (out := out) (w := w) (K := K) r2 i
      (a := wf rule w.area K f i) fun _ => by rw [Function.update_of_ne hij, Function.update_self]
    obtain ⟨o4, r4⟩ := st_move (rule := rule) (out := out) (w := w) (K := K) r3 j
      (a := wf rule w.area K f j) fun _ => by rw [Function.update_of_ne hij.symm, Function.update_self]
    refine ⟨o1, o2, o3, o4, ?_⟩
    obtain ⟨c1, c2, c3⟩ := r4
    refine ⟨c1, c2, fun x hne => (c3 x hne).trans ?_⟩
    by_cases hx : x = j
    · subst hx; simp
    · by_cases hy : x = i
      · subst hy; rw [Function.update_of_ne hij, Function.update_self]
      · simp [hx, hy]

/-- The configuration of the living particles is determined by the state. -/
theorem rel_unique {s s' : State 1} {f f' : Conf} {p p' : Fin 3 → Option Silbot.Decision}
    (h : Rel s f p) (h' : Rel s' f' p') (e : s.cfg = s'.cfg) : f = f' := by
  funext i
  have h1 := h.1 i
  have h2 := h'.1 i
  rw [← e, h1] at h2
  cases hf : f i with
  | none =>
    rw [hf] at h2
    cases hf' : f' i with
    | none => rfl
    | some S => rw [hf'] at h2; simp at h2
  | some S =>
    rw [hf] at h2
    cases hf' : f' i with
    | none => rw [hf'] at h2; simp at h2
    | some T => rw [← h.2.1 i S hf, ← h'.2.1 i T hf', e]

/-- The start of a world. -/
def strt (w : World) : Conf := fun i => some ⟨w.start i, none⟩

/-- **The bridge**: if the adversary wins from the start, the algorithm does not solve the world with
rotations fixed for the run. -/
theorem not_solves (h : WinC rule out w.area K w.hole (strt w)) :
    ¬ Solves .exact (alg rule out) w := by
  obtain ⟨ms, hf, hn⟩ := h
  intro hs
  let r : Silbot.Run (Fin 3) := ⟨fun t => blk (ms (t / 4)) (t % 4), ori K⟩
  have hev : ∀ n k, k < 4 → r.ev (4 * n + k) = blk (ms n) k := by
    intro n k hk
    show blk (ms ((4 * n + k) / 4)) ((4 * n + k) % 4) = _
    rw [show (4 * n + k) / 4 = n by omega, show (4 * n + k) % 4 = k by omega]
  have hst : ∀ t, states (alg rule out) w r (t + 1) =
      (states (alg rule out) w r t).step (alg rule out) w (ori K) (r.ev t) := fun _ => rfl
  have main : ∀ n, Rel (states (alg rule out) w r (4 * n)) (sq rule w.area K w.hole ms (strt w) n)
      fun _ => none := by
    intro n
    induction n with
    | zero =>
      refine ⟨fun i => rfl, fun i S hS => Option.some.inj hS, fun _ _ => rfl⟩
    | succ n ih =>
      obtain ⟨s1, s2, s3, e1, e2, e3, -, -, -, -, hr⟩ :=
        st_blk (rule := rule) (out := out) (w := w) (K := K) ih (ms n)
      have f0 := hst (4 * n)
      have f1 := hst (4 * n + 1)
      have f2 := hst (4 * n + 2)
      have f3 := hst (4 * n + 3)
      have e0 := hev n 0 (by omega)
      rw [add_zero] at e0
      rw [e0, ← e1] at f0
      rw [f0, hev n 1 (by omega), ← e2] at f1
      rw [f1, hev n 2 (by omega), ← e3] at f2
      rw [f2, hev n 3 (by omega)] at f3
      rw [show 4 * (n + 1) = 4 * n + 3 + 1 by omega, f3]
      exact hr
  have hph : ∀ t, Ph (states (alg rule out) w r t) (r.ev t) := by
    intro t
    obtain ⟨n, hN⟩ : ∃ n, t = 4 * n ∨ t = 4 * n + 1 ∨ t = 4 * n + 2 ∨ t = 4 * n + 3 :=
      ⟨t / 4, by omega⟩
    obtain ⟨s1, s2, s3, e1, e2, e3, p0, p1, p2, p3, -⟩ :=
      st_blk (rule := rule) (out := out) (w := w) (K := K) (main n) (ms n)
    have f0 := hst (4 * n)
    have f1 := hst (4 * n + 1)
    have f2 := hst (4 * n + 2)
    have e0 := hev n 0 (by omega)
    rw [add_zero] at e0
    rw [e0, ← e1] at f0
    rw [f0, hev n 1 (by omega), ← e2] at f1
    rw [f1, hev n 2 (by omega), ← e3] at f2
    rcases hN with h | h | h | h
    · rw [h, e0]; exact p0
    · rw [h, f0, hev n 1 (by omega)]; exact p1
    · rw [h, f1, hev n 2 (by omega)]; exact p2
    · rw [h, f2, hev n 3 (by omega)]; exact p3
  have hfair : Silbot.Fair r := by
    intro i t
    obtain ⟨u, hu, hm⟩ := hf i t
    have h0 := hev u 0 (by omega)
    have h1 := hev u 1 (by omega)
    have h2 := hev u 2 (by omega)
    have h3 := hev u 3 (by omega)
    cases hmu : ms u with
    | nop => rw [hmu] at hm; exact hm.elim
    | one j =>
      rw [hmu] at hm h0 h1
      obtain rfl : i = j := hm
      exact ⟨⟨4 * u + 0, by omega, h0⟩, ⟨4 * u + 1, by omega, h1⟩⟩
    | two j k hjk =>
      rw [hmu] at hm h0 h1 h2 h3
      rcases (hm : i = j ∨ i = k) with rfl | rfl
      · exact ⟨⟨4 * u + 0, by omega, h0⟩, ⟨4 * u + 2, by omega, h2⟩⟩
      · exact ⟨⟨4 * u + 1, by omega, h1⟩, ⟨4 * u + 3, by omega, h3⟩⟩
  obtain ⟨t, ⟨i0, hi0⟩, hc, hg⟩ := hs r ⟨fun _ => rfl, hph, hfair⟩
  refine hn t ⟨fun u hu => ?_, ?_⟩
  · exact rel_unique (main u) (main t) ((hc (4 * u) (by omega)).trans (hc (4 * t) (by omega)).symm)
  · have hm := main t
    have hcc := hc (4 * t) (by omega)
    obtain ⟨ha, hsh, -⟩ := hm
    rw [hcc] at ha hsh
    refine ⟨⟨i0, fun h0 => ?_⟩, fun i S hS => ?_⟩
    · have := ha i0; rw [hi0, h0] at this; simp at this
    · have hne : sq rule w.area K w.hole ms (strt w) t i ≠ none := by rw [hS]; simp
      have h1 := hg i (by rw [ha, hS]; rfl)
      change (out (look w.area _ i (ori K i))).image (walk (ori K i) _) = {w.hole} at h1
      rw [look_full' ha hsh hne, hsh i S hS] at h1
      change (out (vf w.area K _ i)).image (walk ⟨K i, false⟩ S.head) = {w.hole} at h1
      refine ⟨?_, fun l hl => ?_⟩
      · have : w.hole ∈ (out (vf w.area K (sq rule w.area K w.hole ms (strt w) t) i)).image
            (walk ⟨K i, false⟩ S.head) := by rw [h1]; simp
        obtain ⟨l, hl, -⟩ := Finset.mem_image.1 this
        exact ⟨l, hl⟩
      · have := Finset.mem_image_of_mem (walk ⟨K i, false⟩ S.head) hl
        rw [h1, Finset.mem_singleton, walk_eq] at this
        exact this.symm

end Bridge
end Engine

/-! ## The half-turn that exchanges two particles -/

/-- The shape after the half-turn `x ↦ σ - x`. -/
def rs (σ : Node) (S : Silbot.Shape) : Silbot.Shape := ⟨σ - S.head, S.tail.map (σ - ·)⟩

/-- The exchange of `i` and `j`. -/
def ex (i j x : Fin 3) : Fin 3 := if x = i then j else if x = j then i else x

theorem ex_ex : ∀ i j x : Fin 3, ex i j (ex i j x) = x := by decide

/-- The configuration after the half-turn, with `i` and `j` exchanged. -/
def rc (σ : Node) (i j : Fin 3) (f : Conf) : Conf := fun x => (f (ex i j x)).map (rs σ)

theorem rc_pr (σ : Node) {i j : Fin 3} (hij : i ≠ j) (a c : Option Silbot.Shape) :
    rc σ i j (pr i j a c) = pr i j (c.map (rs σ)) (a.map (rs σ)) := by
  funext x
  by_cases h1 : x = i
  · subst h1; simp [rc, ex, pr, hij.symm]
  · by_cases h2 : x = j
    · subst h2; simp [rc, ex, pr, h1]
    · simp [rc, ex, pr, h1, h2]

/-- No two particles have the same head. -/
def Inj (f : Conf) : Prop := ∀ x y S T, f x = some S → f y = some T → S.head = T.head → x = y

theorem at_some {f : Conf} (hi : Inj f) {j : Fin 3} {S : Silbot.Shape} (hj : f j = some S) :
    (full f).at S.head = some j := by
  cases h : (full f).at S.head with
  | none =>
    exfalso
    have := List.find?_eq_none.1 h j (by clear hj h; fin_cases j <;> simp)
    simp [full, hj] at this
  | some k =>
    have hk := List.find?_some h
    simp only [full, Bool.and_eq_true] at hk
    obtain ⟨T, hT⟩ := Option.isSome_iff_exists.1 hk.1
    have : T.head = S.head := by simpa [hT] using hk.2
    rw [hi k j T S hT hj this]

theorem at_none {f : Conf} {x : Node} (h : ∀ j S, f j = some S → S.head ≠ x) : (full f).at x = none := by
  refine List.find?_eq_none.2 fun j _ hj => ?_
  simp only [full, Bool.and_eq_true] at hj
  obtain ⟨T, hT⟩ := Option.isSome_iff_exists.1 hj.1
  exact h j T hT (by simpa [hT] using hj.2)

theorem rc_some {σ : Node} {i j x : Fin 3} {f : Conf} {S : Silbot.Shape} (h : f x = some S) :
    rc σ i j f (ex i j x) = some (rs σ S) := by simp [rc, ex_ex, h]

theorem rc_inv {σ : Node} {i j x : Fin 3} {f : Conf} {T : Silbot.Shape} (h : rc σ i j f x = some T) :
    ∃ S, f (ex i j x) = some S ∧ T = rs σ S := by
  obtain ⟨S, h1, h2⟩ := Option.map_eq_some_iff.1 h
  exact ⟨S, h1, h2.symm⟩

theorem rc_inj {σ : Node} {i j : Fin 3} {f : Conf} (hi : Inj f) : Inj (rc σ i j f) := by
  intro x y S T hx hy h
  obtain ⟨S', h1, rfl⟩ := rc_inv hx
  obtain ⟨T', h2, rfl⟩ := rc_inv hy
  have := hi _ _ _ _ h1 h2 (sub_right_injective h)
  rw [← ex_ex i j x, this, ex_ex]

theorem inN2_rot (σ u y : Node) : InN2 (σ - u) (σ - y) ↔ InN2 u y := by
  have key : ∀ u y : Node, InN2 u y → InN2 (σ - u) (σ - y) := by
    rintro u y ⟨h, d, hd⟩
    refine ⟨fun e => h (sub_right_injective e), d + 3, ?_⟩
    rcases hd with rfl | ⟨e, rfl⟩
    · left; rw [dirVec_add_three]; abel
    · right; exact ⟨e + 3, by rw [dirVec_add_three, dirVec_add_three]; abel⟩
  exact ⟨fun h => by simpa using key _ _ h, key u y⟩

theorem dirTo_rot (σ : Node) (k : ZMod 6) (x y : Node) :
    dirTo ⟨k + 3, false⟩ (σ - x) (σ - y) = dirTo ⟨k, false⟩ x y := by
  unfold dirTo
  congr 1
  funext d
  have : (σ - y = σ - x + dirVec (k + 3 + d)) ↔ y = x + dirVec (k + d) := by
    rw [dirVec_opp]
    constructor
    · intro h
      have := congrArg (σ - ·) h
      simp only [sub_sub_cancel] at this
      rw [this]; abel
    · rintro rfl; abel
  exact decide_eq_decide.2 this

theorem cell_rot (A : Area) (σ : Node) (i j : Fin 3) {f : Conf} (hi : Inj f) (u : Node) (k : ZMod 6)
    {x : Node} (hA : A.Has (σ - x) ↔ A.Has x) :
    cell A (full (rc σ i j f)) (σ - u) ⟨k + 3, false⟩ (σ - x) = cell A (full f) u ⟨k, false⟩ x := by
  unfold cell
  by_cases hx : A.Has x
  swap
  · rw [ite_eq_left hx, ite_eq_left (fun h => hx (hA.1 h))]
  rw [ite_eq_right (not_not.2 hx), ite_eq_right (not_not.2 (hA.2 hx))]
  by_cases hu : x = u
  · subst hu; simp
  rw [ite_eq_right hu, ite_eq_right (fun h => hu (sub_right_injective h))]
  by_cases hex : ∃ y S, f y = some S ∧ S.head = x
  · obtain ⟨y, S, hS, rfl⟩ := hex
    have h1 := at_some hi hS
    have h2 := at_some (rc_inj (σ := σ) (i := i) (j := j) hi) (rc_some hS)
    have h2' : (full (rc σ i j f)).at (σ - S.head) = some (ex i j y) := h2
    rw [h1, h2']
    have s1 : (full f).shape y = S := by simp [full, hS]
    have s2 : (full (rc σ i j f)).shape (ex i j y) = rs σ S := by simp [full, rc_some hS]
    simp only [s1, s2, rs]
    cases S.tail with
    | none => rfl
    | some t =>
      simp only [Option.map_some, dirTo_rot, inN2_rot, sub_right_inj]
      rfl
  · rw [at_none (fun y S h e => hex ⟨y, S, h, e⟩), at_none]
    intro y S h e
    obtain ⟨T, hT, rfl⟩ := rc_inv h
    exact hex ⟨_, T, hT, sub_right_injective e⟩

/-- **Opposite frames after a half-turn give equal views.** -/
theorem look_rot (A : Area) (σ : Node) (i j : Fin 3) {f : Conf} (hi : Inj f) {x : Fin 3}
    {S : Silbot.Shape} (hS : f x = some S) (k : ZMod 6)
    (h1 : ∀ d, A.Has (σ - (S.head + dirVec d)) ↔ A.Has (S.head + dirVec d))
    (h2 : ∀ d e, A.Has (σ - (S.head + dirVec d + dirVec e)) ↔ A.Has (S.head + dirVec d + dirVec e)) :
    look A (full (rc σ i j f)) (ex i j x) ⟨k + 3, false⟩ = look A (full f) x ⟨k, false⟩ := by
  have s1 : (full f).shape x = S := by simp [full, hS]
  have s2 : (full (rc σ i j f)).shape (ex i j x) = rs σ S := by simp [full, rc_some hS]
  unfold look
  simp only [s1, s2, View.mk.injEq]
  refine ⟨?_, ?_, ?_⟩
  · funext d
    refine Eq.trans ?_ (cell_rot A σ i j hi S.head k (h1 (k + d)))
    congr 1
    show σ - S.head + dirVec (k + 3 + d) = σ - (S.head + dirVec (k + d))
    rw [dirVec_opp]; abel
  · funext d e
    refine Eq.trans ?_ (cell_rot A σ i j hi S.head k (h2 (k + d) (k + e)))
    congr 1
    show σ - S.head + dirVec (k + 3 + d) + dirVec (k + 3 + e) =
      σ - (S.head + dirVec (k + d) + dirVec (k + e))
    rw [dirVec_opp, dirVec_opp]; abel
  · cases hT : S.tail with
    | none => simp [rs, hT]
    | some t => simp only [rs, hT, Option.map_some, Option.bind_some, dirTo_rot]

theorem inj_pr {i j : Fin 3} {a c : Option Silbot.Shape}
    (h : ∀ S T, a = some S → c = some T → S.head ≠ T.head) : Inj (pr i j a c) := by
  intro x y S T hx hy e
  by_cases x1 : x = i <;> by_cases x2 : x = j <;> by_cases y1 : y = i <;> by_cases y2 : y = j <;>
    simp only [pr, x1, x2, y1, y2, ite_true, ite_false, reduceCtorEq] at hx hy ⊢ <;>
    first
    | exact absurd e (h _ _ hx hy)
    | exact absurd e.symm (h _ _ hy hx)
    | simp_all

/-! ## Moves of two survivors in a large area -/

/-- A proper area that contains the rhombus with 25 nodes on each side. -/
def Big (A : Area) : Prop := A.Proper ∧ ∀ x, Box 12 x → A.Has x

theorem big_field : Big field := ⟨field_proper, fun _ h => h.has⟩

theorem dv_inj : ∀ a c : ZMod 6, dirVec a = dirVec c → a = c := by decide

theorem opp_symm {K : Fin 3 → ZMod 6} {i j : Fin 3} (h : K j = K i + 3) : K i = K j + 3 := by
  rw [h, add_assoc, show (3 : ZMod 6) + 3 = 0 by decide, add_zero]

section Moves
variable {rule : View 1 → Option (Fin 1) × Silbot.Action} {out : View 1 → Finset (List (ZMod 6))}
  {A : Area} {K : Fin 3 → ZMod 6} (hA : Big A)
include hA

theorem vf_big {f : Conf} {i : Fin 3} {S : Silbot.Shape} (hS : f i = some S) (hb : Box 10 S.head) :
    vf A K f i = Fresh.vw f i (K i) := by
  have s1 : (full f).shape i = S := by simp [full, hS]
  have h1 : ∀ d, A.Has (S.head + dirVec d) := fun d => hA.2 _ ((hb.add d).mono (by norm_num))
  have h2 : ∀ d e, A.Has (S.head + dirVec d + dirVec e) := fun d e =>
    hA.2 _ (((hb.add d).add e).mono (by norm_num))
  have hc : ∀ x o, A.Has x → field.Has x →
      cell A (full f) S.head o x = cell field (full f) S.head o x := by
    intro x o a c
    unfold cell
    rw [ite_eq_right (not_not.2 a), ite_eq_right (not_not.2 c)]
  unfold vf Fresh.vw look
  simp only [s1, View.mk.injEq]
  exact ⟨funext fun d => hc _ _ (h1 _) (has_near hb _),
    funext fun d => funext fun e => hc _ _ (h2 _ _) (has_far hb _ _), trivial⟩

theorem wf_big {f : Conf} {i : Fin 3} {S : Silbot.Shape} (hS : f i = some S) (hb : Box 10 S.head) :
    wf rule A K f i = Fresh.want rule f i (K i) := by
  unfold wf Fresh.want
  rw [vf_big hA hS hb]
  simp only [hS]
  split_ifs
  · generalize (rule (Fresh.vw f i (K i))).2 = a
    cases a with
    | stay => rfl
    | expand d =>
      show (if A.Has (S.head + dirVec (K i + d)) then _ else _) =
        if field.Has (S.head + dirVec (K i + d)) then _ else _
      rw [ite_eq_left (hA.2 _ ((hb.add _).mono (by norm_num))), ite_eq_left (has_near hb _)]
  · rfl

theorem ap_big (b : Node) {f : Conf} {i : Fin 3} {S : Silbot.Shape} (hS : f i = some S)
    (hb : Box 10 S.head) :
    ap rule A K b f (.one i) = push b f i (Fresh.want rule f i (K i)) := by
  simp only [ap]; rw [wf_big hA hS hb]

section Two
variable {b : Node} {i j : Fin 3} (hij : i ≠ j) {p : Node} (hp : Box 10 p) {T : Option Silbot.Shape}
include hp

theorem mv_stay (hb : p ≠ b) (hr : (rule (Fresh.vw (pr i j (C p) T) i (K i))).2 = .stay) :
    ap rule A K b (pr i j (C p) T) (.one i) = pr i j (C p) T := by
  rw [ap_big hA b (pr_left _ _ _ _) hp, want_stay (pr_left _ _ _ _) hr, push_stay hb]

include hij

theorem mv_out (hb : p ≠ b) {d : ZMod 6}
    (hr : (rule (Fresh.vw (pr i j (C p) T) i (K i))).2 = .expand d)
    (hT : T ≠ some ⟨p + dirVec (K i + d), some p⟩) (hT' : ∀ U, T = some U → U.head ≠ p) :
    ap rule A K b (pr i j (C p) T) (.one i) = pr i j (X p (p + dirVec (K i + d))) T := by
  rw [ap_big hA b (pr_left _ _ _ _) hp, want_out (pr_left _ _ _ _) hr (hp.mono (by norm_num)),
    push_out hij hb _ hT (fun h => hT' _ h rfl)]

theorem mv_in {t : Node} (hpt : p ≠ t) (hT : T.map (·.head) ≠ some t) :
    ap rule A K b (pr i j (X p t) T) (.one i) = pr i j (if t = b then none else C t) T := by
  rw [ap_big hA b (pr_left _ _ _ _) hp, push_in hij hpt hT]

theorem mv_blk {t : Node} (hb : p ≠ b) (hT : T.map (·.head) = some t) :
    ap rule A K b (pr i j (X p t) T) (.one i) = pr i j (X p t) T := by
  rw [ap_big hA b (pr_left _ _ _ _) hp, push_block hij hb hT]

theorem mv_taken (hb : p ≠ b) {t : Node} {d : ZMod 6} (ht : p + dirVec (K i + d) = t)
    (hr : (rule (Fresh.vw (pr i j (C p) (X t p)) i (K i))).2 = .expand d) :
    ap rule A K b (pr i j (C p) (X t p)) (.one i) = pr i j (C p) (X t p) := by
  rw [ap_big hA b (pr_left _ _ _ _) hp, want_out (pr_left _ _ _ _) hr (hp.mono (by norm_num)), ht,
    push_taken hij hb]

end Two

omit hA in
/-- The other particle of a pair moves. -/
theorem flip1 {b : Node} {i j x : Fin 3} (hij : i ≠ j) {a c a' c' : Option Silbot.Shape}
    (h : ap rule A K b (pr j i c a) (.one x) = pr j i c' a') :
    ap rule A K b (pr i j a c) (.one x) = pr i j a' c' := by
  rw [pr_comm hij, pr_comm hij]; exact h

omit hA in
theorem act_cases (r : Silbot.Action) (k e : ZMod 6) :
    (r = .stay ∨ ∃ d, r = .expand d ∧ k + d = e) ∨ ∃ d, r = .expand d ∧ k + d ≠ e := by
  cases r with
  | stay => exact Or.inl (Or.inl rfl)
  | expand d =>
    by_cases h : k + d = e
    · exact Or.inl (Or.inr ⟨d, rfl, h⟩)
    · exact Or.inr ⟨d, rfl, h⟩

section Push
variable {b : Node} {i j : Fin 3} (hij : i ≠ j) {p : Node} (hp : Box 9 p) (hb : p ≠ b) {e : ZMod 6}
include hij hp hb

/-- `j` is expanded toward `i`, which leaves; `j` follows. -/
theorem foll {d : ZMod 6}
    (hr : (rule (Fresh.vw (pr i j (C p) (X (p + dirVec e) p)) i (K i))).2 = .expand d)
    (hd : K i + d ≠ e) (ht : p + dirVec (K i + d) ≠ b) :
    rn rule A K b (pr i j (C p) (X (p + dirVec e) p)) [.one i, .one i, .one j] =
      pr j i (C p) (C (p + dirVec (K i + d))) := by
  have hw : p + dirVec e ≠ p + dirVec (K i + d) := fun h => hd (dv_inj _ _ (add_left_cancel h)).symm
  have g1 := mv_out (rule := rule) (K := K) hA hij (hp.mono (by norm_num)) hb hr
    (by intro h; simp only [Option.some.injEq, Amp.mk.injEq] at h; exact hw h.1)
    (by rintro U h; cases h; exact (ne_add_dirVec p e).symm)
  have g2 := mv_in (rule := rule) (K := K) (b := b) hA hij (p := p) (hp.mono (by norm_num))
    (t := p + dirVec (K i + d)) (T := X (p + dirVec e) p) (ne_add_dirVec p _)
    (by simpa using fun h => hw (by rw [h]))
  rw [ite_eq_right ht] at g2
  have g3 := mv_in (rule := rule) (K := K) (b := b) hA hij.symm (p := p + dirVec e)
    ((hp.add e).mono (by norm_num)) (t := p) (T := C (p + dirVec (K i + d))) (ne_add_dirVec p e).symm
    (by simpa using (ne_add_dirVec p (K i + d)).symm)
  rw [ite_eq_right hb] at g3
  simp only [rn, List.foldl, g1, g2]
  rw [pr_comm hij]
  exact g3

/-- `j` is expanded toward `i`, which does not leave: the adversary wins, or the output names `b`. -/
theorem frz (hb' : p + dirVec e ≠ b)
    (hs : (rule (Fresh.vw (pr i j (C p) (X (p + dirVec e) p)) i (K i))).2 = .stay ∨
      ∃ d, (rule (Fresh.vw (pr i j (C p) (X (p + dirVec e) p)) i (K i))).2 = .expand d ∧ K i + d = e)
    (hW : ¬ WinC rule out A K b (pr i j (C p) (X (p + dirVec e) p))) :
    (out (Fresh.vw (pr i j (C p) (X (p + dirVec e) p)) i (K i))).Nonempty ∧
      ∀ l ∈ out (Fresh.vw (pr i j (C p) (X (p + dirVec e) p)) i (K i)), b = p + disp (K i) l := by
  by_contra hcon
  refine hW (win_frozen (fun x hx => ?_) fun hN => hcon ?_)
  · by_cases h1 : x = i
    · subst h1
      rcases hs with h | ⟨d, h, hd⟩
      · exact mv_stay hA (hp.mono (by norm_num)) hb h
      · exact mv_taken hA hij (hp.mono (by norm_num)) hb (by rw [hd]) h
    · by_cases h2 : x = j
      · subst h2
        exact flip1 hij (mv_blk hA hij.symm ((hp.add e).mono (by norm_num)) hb' (by simp))
      · exact absurd (by simp [pr, h1, h2]) hx
  · have := hN.2 i _ (pr_left _ _ _ _)
    rwa [vf_big hA (pr_left _ _ _ _) (hp.mono (by norm_num))] at this

omit hb hA in
/-- The two orders in which neighbours can push each other give equal views in opposite frames. -/
theorem push_view (k : ZMod 6) :
    Fresh.vw (pr j i (C (p + dirVec e)) (X p (p + dirVec e))) j (k + 3) =
      Fresh.vw (pr i j (C p) (X (p + dirVec e) p)) i k := by
  have hq : Box 10 (p + dirVec e) := (hp.add e).mono (by norm_num)
  have h := look_rot field (p + (p + dirVec e)) i j (f := pr i j (C p) (X (p + dirVec e) p))
    (inj_pr (by rintro S T h1 h2; cases h1; cases h2; exact ne_add_dirVec p e))
    (x := i) (S := ⟨p, none⟩) (pr_left _ _ _ _) k
    (fun d => iff_of_true (by
      rw [show p + (p + dirVec e) - (p + dirVec d) = p + dirVec e + dirVec (d + 3) by
        rw [dirVec_add_three]; abel]
      exact has_near hq _) (has_near (hp.mono (by norm_num)) _))
    (fun d d' => iff_of_true (by
      rw [show p + (p + dirVec e) - (p + dirVec d + dirVec d') =
        p + dirVec e + dirVec (d + 3) + dirVec (d' + 3) by
        rw [dirVec_add_three, dirVec_add_three]; abel]
      exact has_far hq _ _) (has_far (hp.mono (by norm_num)) _ _))
  rw [rc_pr _ hij, show ex i j i = j by simp [ex]] at h
  have e1 : (X (p + dirVec e) p).map (rs (p + (p + dirVec e))) = X p (p + dirVec e) := by
    simp [rs]
  have e2 : (C p).map (rs (p + (p + dirVec e))) = C (p + dirVec e) := by simp [rs]
  rw [e1, e2, ← pr_comm hij.symm] at h
  exact h

end Push
end Moves

/-! ## Opposite survivors, when a particle that sees nobody stays -/

section Stay
variable {rule : View 1 → Option (Fin 1) × Silbot.Action} {out : View 1 → Finset (List (ZMod 6))}
  {K : Fin 3 → ZMod 6} {b : Node} (hl : (rule seesNone).2 = .stay)

include hl in
/-- A lone survivor stays, so it must name `b` from where it stands. -/
theorem lone {i j : Fin 3} (hij : i ≠ j) {p : Node} (hp : Box 10 p) (hb : p ≠ b)
    (hW : ¬ WinC rule out field K b (pr i j (C p) none)) :
    (out seesNone).Nonempty ∧ ∀ l ∈ out seesNone, b = p + disp (K i) l := by
  have hv := vw_none hij hp (T := none) (by simp) (K i)
  by_contra hcon
  refine hW (win_frozen (fun x hx => ?_) fun hN => hcon ?_)
  · by_cases h1 : x = i
    · subst h1; exact mv_stay big_field hp hb (by rw [hv]; exact hl)
    · exact absurd (by simp [pr, h1]) hx
  · have := hN.2 i _ (pr_left _ _ _ _)
    rwa [vf_big big_field (pr_left _ _ _ _) hp, hv] at this

section Pair
variable {i j : Fin 3} (hij : i ≠ j) (hK : K j = K i + 3) {p q : Node} (hp : Box 9 p) (hq : Box 9 q)
  (hpq : p ≠ q) (hpb : p ≠ b) (hqb : q ≠ b) {d : ZMod 6}
  (hr : (rule (Fresh.vw (pr i j (C p) (C q)) i (K i))).2 = .expand d) (h1 : q ≠ p + dirVec (K i + d))
include hij hK hp hq hpq hpb hqb hr h1

/-- Both look, then both expand. -/
theorem go2 : ap rule field K b (pr i j (C p) (C q)) (.two i j hij) =
    pr i j (X p (p + dirVec (K i + d))) (X q (q - dirVec (K i + d))) := by
  have hr' : (rule (Fresh.vw (pr i j (C p) (C q)) j (K j))).2 = .expand d := by
    rw [hK, vw_mirror hij (hp.mono (by norm_num)) (hq.mono (by norm_num)) hpq]; exact hr
  have hD : q + dirVec (K j + d) = q - dirVec (K i + d) := by rw [hK, dirVec_opp, ← sub_eq_add_neg]
  simp only [ap]
  rw [wf_big big_field (pr_left _ _ _ _) (hp.mono (by norm_num)),
    wf_big big_field (pr_right hij _ _) (hq.mono (by norm_num)),
    want_out (pr_left _ _ _ _) hr (hp.mono (by norm_num)),
    want_out (pr_right hij _ _) hr' (hq.mono (by norm_num)),
    push_out hij hpb _ (by simp) (by intro h; exact hpq (by simpa using h.symm)),
    pr_comm hij (some ⟨p, some _⟩), push_out hij.symm hqb _ ?_ ?_, ← pr_comm hij, hD]
  · intro h
    simp only [Option.some.injEq, Amp.mk.injEq] at h
    exact h1 h.2.symm
  · intro h
    simp only [Option.some.injEq, Amp.mk.injEq] at h
    exact hpq h.1

include hl in
/-- Nobody enters the black hole: the other one would be alone at two different places. -/
theorem no_die (h2 : q - dirVec (K i + d) ≠ p + dirVec (K i + d))
    (hW : ¬ WinC rule out field K b (pr i j (C p) (C q))) : p + dirVec (K i + d) ≠ b := by
  intro hD
  have hqD : q - dirVec (K i + d) ≠ b := fun h => h2 (h.trans hD.symm)
  have hqq : q ≠ q - dirVec (K i + d) := by
    intro h; exact dirVec_ne (K i + d) (by simpa using (congrArg (q - ·) h).symm)
  have g1 := mv_out (rule := rule) (K := K) (b := b) big_field hij (hp.mono (by norm_num)) hpb hr
    (by simp) (by rintro U h; cases h; exact hpq.symm)
  have g2 := mv_in (rule := rule) (K := K) (b := b) big_field hij (p := p) (hp.mono (by norm_num))
    (t := p + dirVec (K i + d)) (T := C q) (ne_add_dirVec p _) (by simpa using h1)
  rw [ite_eq_left hD, pr_comm hij none] at g2
  have n1 := lone (out := out) (K := K) hl hij.symm (hq.mono (by norm_num)) hqb
    fun h => hW ((((g2 ▸ h : WinC rule out field K b
      (ap rule field K b (pr i j (X p (p + dirVec (K i + d))) (C q)) (.one i))).cons (.one i)) |>
        fun h => (g1 ▸ h : WinC rule out field K b (ap rule field K b _ (.one i)))).cons (.one i))
  have k1 := go2 hij hK hp hq hpq hpb hqb hr h1
  have k2 := mv_in (rule := rule) (K := K) (b := b) big_field hij (p := p) (hp.mono (by norm_num))
    (t := p + dirVec (K i + d)) (T := X q (q - dirVec (K i + d))) (ne_add_dirVec p _) (by simpa using h1)
  rw [ite_eq_left hD, pr_comm hij none] at k2
  have k3 := mv_in (rule := rule) (K := K) (b := b) big_field hij.symm (p := q) (hq.mono (by norm_num))
    (t := q - dirVec (K i + d)) (T := none) hqq (by simp)
  rw [ite_eq_right hqD] at k3
  have hbox : Box 10 (q - dirVec (K i + d)) := by
    have := (hq.add (K i + d + 3)).mono (by norm_num : (9 + 1 : ℤ) ≤ 10)
    rwa [dirVec_add_three, ← sub_eq_add_neg] at this
  have n2 := lone (out := out) (K := K) hl hij.symm hbox hqD fun h => hW (WinC.of_list
    [.two i j hij, .one i, .one j] (by simp only [rn, List.foldl, k1, k2, k3]; exact h))
  obtain ⟨⟨l, hl1⟩, e1⟩ := n1
  have := (e1 l hl1).symm.trans (n2.2 l hl1)
  exact hqq (add_right_cancel this)

end Pair

section Sides
variable {i j : Fin 3} (hij : i ≠ j) (hK : K j = K i + 3) {p q : Node} (hp : Box 9 p) (hq : Box 9 q)
  (hpq : p ≠ q) (hpb : p ≠ b) (hqb : q ≠ b) {d : ZMod 6}
  (hr : (rule (Fresh.vw (pr i j (C p) (C q)) i (K i))).2 = .expand d) (h1 : q ≠ p + dirVec (K i + d))
include hij hK hp hq hpq hpb hqb hr h1

include hl in
/-- Both move, in opposite directions, and nobody dies. -/
theorem sides (h2 : q - dirVec (K i + d) ≠ p + dirVec (K i + d))
    (hW : ¬ WinC rule out field K b (pr i j (C p) (C q))) :
    p + dirVec (K i + d) ≠ b ∧ q - dirVec (K i + d) ≠ b ∧
      rn rule field K b (pr i j (C p) (C q)) [.two i j hij] ≠ pr i j (C p) (C q) ∧
      rn rule field K b (pr i j (C p) (C q)) [.two i j hij, .one i, .one j] =
        pr i j (C (p + dirVec (K i + d))) (C (q - dirVec (K i + d))) := by
  have a1 := no_die hl hij hK hp hq hpq hpb hqb hr h1 h2 hW
  have hD : q + dirVec (K j + d) = q - dirVec (K i + d) := by rw [hK, dirVec_opp, ← sub_eq_add_neg]
  have hD' : p - dirVec (K j + d) = p + dirVec (K i + d) := by rw [hK, dirVec_opp, sub_neg_eq_add]
  have hr' : (rule (Fresh.vw (pr j i (C q) (C p)) j (K j))).2 = .expand d := by
    rw [← pr_comm hij, hK, vw_mirror hij (hp.mono (by norm_num)) (hq.mono (by norm_num)) hpq]; exact hr
  have h1' : p ≠ q + dirVec (K j + d) := by
    rw [hD]; intro h; apply h1; rw [h]; abel
  have a2 := no_die (out := out) hl hij.symm (opp_symm hK) hq hp hpq.symm hqb hpb hr' h1'
    (by rw [hD, hD']; exact h2.symm) (by rw [← pr_comm hij]; exact hW)
  rw [hD] at a2
  have k1 := go2 hij hK hp hq hpq hpb hqb hr h1
  have k2 := mv_in (rule := rule) (K := K) (b := b) big_field hij (p := p) (hp.mono (by norm_num))
    (t := p + dirVec (K i + d)) (T := X q (q - dirVec (K i + d))) (ne_add_dirVec p _) (by simpa using h1)
  rw [ite_eq_right a1] at k2
  have hqq : q ≠ q - dirVec (K i + d) := by
    intro h; exact dirVec_ne (K i + d) (by simpa using (congrArg (q - ·) h).symm)
  have k3 := flip1 hij (mv_in (rule := rule) (K := K) (b := b) big_field hij.symm (p := q)
    (hq.mono (by norm_num)) (t := q - dirVec (K i + d)) (T := C (p + dirVec (K i + d))) hqq
    (by simpa using h2.symm))
  rw [ite_eq_right a2] at k3
  refine ⟨a1, a2, ?_, by simp only [rn, List.foldl, k1, k2, k3]⟩
  simp only [rn, List.foldl, k1]
  intro h
  have := congrFun h i
  simp [pr] at this

omit hr h1 in
/-- Both stay for ever: they name mirrored nodes. -/
theorem both_stay (hr : (rule (Fresh.vw (pr i j (C p) (C q)) i (K i))).2 = .stay)
    (hb : b + b ≠ p + q) : WinC rule out field K b (pr i j (C p) (C q)) := by
  have hv := vw_mirror hij (hp.mono (by norm_num)) (hq.mono (by norm_num)) hpq (K i)
  refine win_frozen (fun x hx => ?_) fun hN => ?_
  · by_cases h1 : x = i
    · subst h1; exact mv_stay big_field (hp.mono (by norm_num)) hpb hr
    · by_cases h2 : x = j
      · subst h2
        exact flip1 hij (mv_stay big_field (hq.mono (by norm_num)) hqb
          (by rw [← pr_comm hij, hK, hv]; exact hr))
      · exact absurd (by simp [pr, h1, h2]) hx
  · obtain ⟨⟨l, hl⟩, e1⟩ := hN.2 i _ (pr_left _ _ _ _)
    have e2 := (hN.2 j _ (pr_right hij _ _)).2
    rw [vf_big big_field (pr_left _ _ _ _) (hp.mono (by norm_num))] at hl e1
    rw [vf_big big_field (pr_right hij _ _) (hq.mono (by norm_num)), hK, hv] at e2
    have e1 := e1 l hl
    have e2 := e2 l hl
    rw [disp_opp] at e2
    refine hb ?_
    nth_rewrite 1 [e1]
    rw [e2]
    show p + disp (K i) l + (q + -disp (K i) l) = p + q
    abel

end Sides

/-- Two neighbours that expand toward each other: the adversary chooses the order, and leads the pair
to a new pair of neighbours near `x` or near `b`. -/
theorem turn {i j : Fin 3} (hij : i ≠ j) (hK : K j = K i + 3) {x : Node} (hx : Box 7 x) {e d : ZMod 6}
    (hxb : x ≠ b) (hyb : x + dirVec e ≠ b) (hd : K i + d = e)
    (hr : (rule (Fresh.vw (pr i j (C x) (C (x + dirVec e))) i (K i))).2 = .expand d)
    (hW : ¬ WinC rule out field K b (pr i j (C x) (C (x + dirVec e)))) :
    ∃ (i' j' : Fin 3) (l1 l2 : List Mac) (x' : Node) (e' : ZMod 6), i' ≠ j' ∧ K j' = K i' + 3 ∧
      rn rule field K b (pr i j (C x) (C (x + dirVec e))) (l1 ++ l2) =
        pr i' j' (C x') (C (x' + dirVec e')) ∧ x' ≠ b ∧ x' + dirVec e' ≠ b ∧
      (x' = x ∨ ∃ u v, x' = b + dirVec u + dirVec v) ∧
      rn rule field K b (pr i j (C x) (C (x + dirVec e))) l1 ≠ pr i j (C x) (C (x + dirVec e)) ∧
      (.one i ∈ l1 ++ l2 ∧ .one j ∈ l1 ++ l2) := by
  have hy : Box 8 (x + dirVec e) := hx.add e
  have hne := ne_add_dirVec x e
  have hv := vw_mirror hij (hx.mono (by norm_num)) (hy.mono (by norm_num)) hne (K i)
  have hdj : K j + d = e + 3 := by rw [hK, ← hd]; ring
  have hback := dirVec_back x e
  have g1 : ap rule field K b (pr i j (C x) (C (x + dirVec e))) (.one j) =
      pr i j (C x) (X (x + dirVec e) x) := by
    have g := flip1 hij (mv_out (rule := rule) (K := K) (b := b) big_field hij.symm (T := C x)
      (hy.mono (by norm_num)) hyb (d := d) (by rw [← pr_comm hij, hK, hv]; exact hr) (by simp)
      (by rintro U h; cases h; exact hne))
    rwa [hdj, hback] at g
  have g2 : ap rule field K b (pr i j (C x) (C (x + dirVec e))) (.one i) =
      pr i j (X x (x + dirVec e)) (C (x + dirVec e)) := by
    have g := mv_out (rule := rule) (K := K) (b := b) big_field hij (T := C (x + dirVec e))
      (hx.mono (by norm_num)) hxb hr (by simp) (by rintro U h; cases h; exact hne.symm)
    rwa [hd] at g
  have w1 : ¬ WinC rule out field K b (pr i j (C x) (X (x + dirVec e) x)) := fun h =>
    hW (WinC.cons (.one j) (by rw [g1]; exact h))
  have w2 : ¬ WinC rule out field K b (pr j i (C (x + dirVec e)) (X x (x + dirVec e))) := fun h =>
    hW (WinC.cons (.one i) (by rw [g2, pr_comm hij]; exact h))
  have hpv := push_view hij (hx.mono (by norm_num : (7 : ℤ) ≤ 9)) (e := e) (K i)
  rw [← hK] at hpv
  rcases act_cases (rule (Fresh.vw (pr i j (C x) (X (x + dirVec e) x)) i (K i))).2 (K i) e with
    hs | ⟨a, ha, hae⟩
  · exfalso
    obtain ⟨⟨l, hl⟩, n1⟩ := frz big_field hij (hx.mono (by norm_num)) hxb hyb hs w1
    have hs' : (rule (Fresh.vw (pr j i (C (x + dirVec e)) (X x (x + dirVec e))) j (K j))).2 = .stay ∨
        ∃ a, (rule (Fresh.vw (pr j i (C (x + dirVec e)) (X x (x + dirVec e))) j (K j))).2 = .expand a ∧
          K j + a = e + 3 := by
      rw [hpv]
      refine hs.imp id ?_
      rintro ⟨a, h1, h2⟩
      exact ⟨a, h1, by rw [hK, ← h2]; ring⟩
    have n2 := frz (rule := rule) (out := out) (K := K) (b := b) big_field hij.symm (p := x + dirVec e)
      (hy.mono (by norm_num)) hyb (e := e + 3) (by rw [hback]; exact hxb)
    rw [hback] at n2
    have n2 := (n2 hs' w2).2
    rw [hpv] at n2
    have e1 := n1 l hl
    have e2 := n2 l hl
    rw [hK, disp_opp] at e2
    refine dirVec_odd b e x ?_
    nth_rewrite 1 [e1]
    rw [e2]; abel
  · by_cases ht : x + dirVec (K i + a) = b
    · -- the other order; the new anchor is close to `b`
      have hD : dirVec (K j + a) = -dirVec (K i + a) := by rw [hK, dirVec_opp]
      have hja : K j + a ≠ e + 3 := fun h => hae (by
        have := congrArg (· + 3) h
        simp only [hK] at this
        rw [show K i + 3 + a + 3 = K i + a + (3 + 3) by ring, add_assoc e,
          show (3 : ZMod 6) + 3 = 0 by decide, add_zero, add_zero] at this
        exact this)
      have ht' : x + dirVec e + dirVec (K j + a) ≠ b := by
        intro h
        refine dirVec_odd b e x ?_
        nth_rewrite 1 [← ht]
        rw [← h, hD]; abel
      have f1 := foll (rule := rule) (K := K) (b := b) big_field hij.symm (p := x + dirVec e)
        (hy.mono (by norm_num)) hyb (e := e + 3) (d := a)
      rw [hback] at f1
      have f1 := f1 (by rw [hpv]; exact ha) hja ht'
      refine ⟨i, j, [.one i], [.one j, .one j, .one i], x + dirVec e, K j + a, hij, hK, ?_, hyb, ht',
        Or.inr ⟨K j + a, e, ?_⟩, ?_, by simp⟩
      · rw [rn_append, show rn rule field K b _ [.one i] = _ from g2, pr_comm hij]; exact f1
      · rw [← ht, hD]; abel
      · rw [show rn rule field K b _ [.one i] = _ from g2]
        intro h
        have := congrFun h i
        simp [pr] at this
    · refine ⟨j, i, [.one j], [.one i, .one i, .one j], x, K i + a, hij.symm, opp_symm hK, ?_, hxb, ht,
        Or.inl rfl, ?_, by simp⟩
      · rw [rn_append, show rn rule field K b _ [.one j] = _ from g1]
        exact foll big_field hij (hx.mono (by norm_num)) hxb ha hae ht
      · rw [show rn rule field K b _ [.one j] = _ from g1]
        intro h
        have := congrFun h j
        simp [pr, hij.symm] at this

theorem par : ∀ a e : ZMod 6, (dirVec a).1 % 2 = (dirVec e).1 % 2 → (dirVec a).2 % 2 = (dirVec e).2 % 2 →
    a = e ∨ a = e + 3 := by decide

include hl in
/-- A pair that is too far apart to see each other sees nobody, and stays. -/
theorem visible {i j : Fin 3} (hij : i ≠ j) {p q : Node} (hp : Box 10 p) {d : ZMod 6}
    (hr : (rule (Fresh.vw (pr i j (C p) (C q)) i (K i))).2 = .expand d) : Vis (q - p) := by
  by_contra hv
  rw [vw_none hij hp ?_, hl] at hr
  · cases hr
  · rintro U hU x y h
    cases hU
    refine hv ⟨x, y, ?_⟩
    simp only at h
    rw [h]; abel

theorem off_next {p q D : Node} (hv : Vis (q - p)) (hD : ∃ a, D = dirVec a) (h : q - D ≠ p + D) :
    Off (q - D - (p + D)) := by
  obtain ⟨x, y, hxy⟩ := hv
  obtain ⟨a, rfl⟩ := hD
  have e : q - dirVec a - (p + dirVec a) = dirVec x + dirVec y - dirVec a - dirVec a := by
    rw [← hxy]; abel
  rw [e]
  exact off_visible _ _ _ (by rw [← e]; exact sub_ne_zero.2 h)

theorem off_dir : ∀ e, Off (dirVec e) := by decide

include hl in
/-- **Two neighbours in opposite frames lose**, when a particle that sees nobody stays. -/
theorem stay_adj (hbb : Box 4 b) {i j : Fin 3} (hij : i ≠ j) (hK : K j = K i + 3) {x : Node}
    (hx : Box 6 x) {e : ZMod 6} (hxb : x ≠ b) (hyb : x + dirVec e ≠ b) :
    WinC rule out field K b (pr i j (C x) (C (x + dirVec e))) := by
  by_contra hcon
  refine hcon (win_of_trap (fun f => ¬ WinC rule out field K b f ∧ ∃ (i j : Fin 3) (p q x : Node)
    (e : ZMod 6), i ≠ j ∧ K j = K i + 3 ∧ f = pr i j (C p) (C q) ∧ p + q = x + (x + dirVec e) ∧
      Off (q - p) ∧ p ≠ b ∧ q ≠ b ∧ Box 6 x) ?_
    ⟨hcon, i, j, x, _, x, e, hij, hK, rfl, rfl, by simpa using off_dir e, hxb, hyb, hx⟩)
  clear hcon hij hK hx hxb hyb x e i j
  rintro f ⟨hW, i, j, p, q, x, e, hij, hK, rfl, hs, hoff, hpb, hqb, hx⟩
  have hpq : p ≠ q := fun h => hoff.1 (by rw [h, sub_self])
  have hbox : Box 8 p ∧ Box 8 q := by
    have e1 := congrArg Prod.fst hs
    have e2 := congrArg Prod.snd hs
    have := dirVec_le e
    obtain ⟨-, o1, o2, -⟩ := hoff
    simp only [Box, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub] at *
    omega
  have hp := hbox.1.mono (by norm_num : (8 : ℤ) ≤ 9)
  have hq := hbox.2.mono (by norm_num : (8 : ℤ) ≤ 9)
  have hcov : ∀ l : List Mac, .one i ∈ l → .one j ∈ l → ∀ y, pr i j (C p) (C q) y ≠ none →
      ∃ m ∈ l, Mac.Has m y := by
    intro l h1 h2 y hy
    by_cases y1 : y = i
    · exact ⟨_, h1, y1⟩
    · by_cases y2 : y = j
      · exact ⟨_, h2, y2⟩
      · exact absurd (by simp [pr, y1, y2]) hy
  rcases hr : (rule (Fresh.vw (pr i j (C p) (C q)) i (K i))).2 with _ | d
  · exact absurd (both_stay hij hK hp hq hpq hpb hqb hr (by rw [hs]; exact dirVec_odd b e x)) hW
  by_cases h1 : q = p + dirVec (K i + d)
  · -- toward each other: the pair stands at `x` and `x + dirVec e`
    have hpar : K i + d = e ∨ K i + d = e + 3 := by
      rw [h1] at hs
      have e1 := congrArg Prod.fst hs
      have e2 := congrArg Prod.snd hs
      simp only [Prod.fst_add, Prod.snd_add] at e1 e2
      exact par _ _ (by omega) (by omega)
    have key : ∀ {i' j' : Fin 3} {d' : ZMod 6}, i' ≠ j' → K j' = K i' + 3 → K i' + d' = e →
        pr i j (C p) (C q) = pr i' j' (C x) (C (x + dirVec e)) → x ≠ b → x + dirVec e ≠ b →
        (rule (Fresh.vw (pr i j (C p) (C q)) i' (K i'))).2 = .expand d' →
        (i' = i ∧ j' = j ∨ i' = j ∧ j' = i) →
        ∃ l1 l2, (∃ (i₁ j₁ : Fin 3) (x₁ : Node) (e₁ : ZMod 6), i₁ ≠ j₁ ∧ K j₁ = K i₁ + 3 ∧
          rn rule field K b (pr i j (C p) (C q)) (l1 ++ l2) = pr i₁ j₁ (C x₁) (C (x₁ + dirVec e₁)) ∧
          x₁ ≠ b ∧ x₁ + dirVec e₁ ≠ b ∧ Box 6 x₁) ∧
          rn rule field K b (pr i j (C p) (C q)) l1 ≠ pr i j (C p) (C q) ∧
          .one i ∈ l1 ++ l2 ∧ .one j ∈ l1 ++ l2 := by
      intro i' j' d' h1 h2 h3 h4 h5 h6 h7 h8
      rw [h4] at h7 ⊢
      obtain ⟨i₁, j₁, l1, l2, x₁, e₁, a1, a2, a3, a4, a5, a6, a7, a8⟩ :=
        turn (out := out) h1 h2 (hx.mono (by norm_num)) h5 h6 h3 h7 (by rw [← h4]; exact hW)
      refine ⟨l1, l2, ⟨i₁, j₁, x₁, e₁, a1, a2, a3, a4, a5, ?_⟩, a7, ?_⟩
      · rcases a6 with rfl | ⟨u, v, rfl⟩
        · exact hx
        · exact ((hbb.add u).add v).mono (by norm_num)
      · rcases h8 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact a8
        · exact a8.symm
    have res : ∃ l1 l2, (∃ (i₁ j₁ : Fin 3) (x₁ : Node) (e₁ : ZMod 6), i₁ ≠ j₁ ∧ K j₁ = K i₁ + 3 ∧
          rn rule field K b (pr i j (C p) (C q)) (l1 ++ l2) = pr i₁ j₁ (C x₁) (C (x₁ + dirVec e₁)) ∧
          x₁ ≠ b ∧ x₁ + dirVec e₁ ≠ b ∧ Box 6 x₁) ∧
          rn rule field K b (pr i j (C p) (C q)) l1 ≠ pr i j (C p) (C q) ∧
          .one i ∈ l1 ++ l2 ∧ .one j ∈ l1 ++ l2 := by
      rcases hpar with h | h
      · have hpx : p = x := by
          rw [h1, h] at hs
          have e1 := congrArg Prod.fst hs
          have e2 := congrArg Prod.snd hs
          simp only [Prod.fst_add, Prod.snd_add] at e1 e2
          exact Prod.ext (by omega) (by omega)
        have hqx : q = x + dirVec e := by rw [h1, h, hpx]
        exact key hij hK h (by rw [hpx, hqx]) (hpx ▸ hpb) (hqx ▸ hqb) hr (Or.inl ⟨rfl, rfl⟩)
      · have hqx : q = x := by
          rw [h1, h, dirVec_add_three] at hs
          rw [h1, h, dirVec_add_three]
          have e1 := congrArg Prod.fst hs
          have e2 := congrArg Prod.snd hs
          simp only [Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg] at e1 e2
          exact Prod.ext (by simp only [Prod.fst_add, Prod.fst_neg]; omega)
            (by simp only [Prod.snd_add, Prod.snd_neg]; omega)
        have hpx : p = x + dirVec e := by
          rw [← hqx, h1, h, dirVec_add_three]; abel
        refine key hij.symm (opp_symm hK) (d' := d) ?_ (by rw [hpx, hqx, pr_comm hij]) (hqx ▸ hqb)
          (hpx ▸ hpb) ?_ (Or.inr ⟨rfl, rfl⟩)
        · rw [hK, show K i + 3 + d = K i + d + 3 by ring, h, add_assoc,
            show (3 : ZMod 6) + 3 = 0 by decide, add_zero]
        · rw [hK, vw_mirror hij (hp.mono (by norm_num)) (hq.mono (by norm_num)) hpq]; exact hr
    obtain ⟨l1, l2, ⟨i₁, j₁, x₁, e₁, a1, a2, a3, a4, a5, a6⟩, a7, a8, a9⟩ := res
    exact ⟨l1, l2, ⟨fun h => hW (WinC.of_list _ h), i₁, j₁, x₁, _, x₁, e₁, a1, a2, a3, rfl,
      by simpa using off_dir e₁, a4, a5, a6⟩, hcov _ a8 a9, Or.inr a7⟩
  · have h2 : q - dirVec (K i + d) ≠ p + dirVec (K i + d) := by
      intro h
      refine dirVec_odd (p + dirVec (K i + d)) e x ?_
      rw [← hs]; nth_rewrite 2 [← h]; abel
    obtain ⟨a1, a2, a3, a4⟩ := sides hl hij hK hp hq hpq hpb hqb hr h1 h2 hW
    refine ⟨[.two i j hij], [.one i, .one j], ⟨fun h => hW (WinC.of_list _ h), i, j, _, _, x, e, hij, hK,
      a4, by rw [← hs]; abel, off_next (visible hl hij (hp.mono (by norm_num)) hr) ⟨_, rfl⟩ h2, a1, a2,
      hx⟩, hcov _ (by simp) (by simp), Or.inr a3⟩

include hl in
/-- **The mirror lemma with fixed rotations**, when a particle that sees nobody stays: two contracted
survivors in opposite frames lose, unless the black hole is their midpoint. -/
theorem stay_mirror (hbb : Box 4 b) {i j : Fin 3} (hij : i ≠ j) (hK : K j = K i + 3) {p q : Node}
    (hs : Box 6 (p + q)) (hb : b + b ≠ p + q) (hoff : Off (q - p)) (hpb : p ≠ b) (hqb : q ≠ b) :
    WinC rule out field K b (pr i j (C p) (C q)) := by
  obtain ⟨σ, hσ⟩ : ∃ σ, p + q = σ := ⟨_, rfl⟩
  rw [hσ] at hs hb
  by_contra hcon
  refine hcon (win_of_trap (fun f => ¬ WinC rule out field K b f ∧ ∃ p q : Node,
    f = pr i j (C p) (C q) ∧ p + q = σ ∧ Off (q - p) ∧ p ≠ b ∧ q ≠ b) ?_
    ⟨hcon, p, q, rfl, hσ, hoff, hpb, hqb⟩)
  clear hcon hσ hoff hpb hqb p q
  rintro f ⟨hW, p, q, rfl, hσ, hoff, hpb, hqb⟩
  have hpq : p ≠ q := fun h => hoff.1 (by rw [h, sub_self])
  have hbox : Box 5 p ∧ Box 5 q := by
    have e1 := congrArg Prod.fst hσ
    have e2 := congrArg Prod.snd hσ
    obtain ⟨-, o1, o2, -⟩ := hoff
    simp only [Box, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub] at *
    omega
  have hp := hbox.1.mono (by norm_num : (5 : ℤ) ≤ 9)
  have hq := hbox.2.mono (by norm_num : (5 : ℤ) ≤ 9)
  rcases hr : (rule (Fresh.vw (pr i j (C p) (C q)) i (K i))).2 with _ | d
  · exact absurd (both_stay hij hK hp hq hpq hpb hqb hr (by rw [hσ]; exact hb)) hW
  by_cases h1 : q = p + dirVec (K i + d)
  · subst h1
    exact absurd (stay_adj hl hbb hij hK (hbox.1.mono (by norm_num)) hpb hqb) hW
  by_cases h2 : q - dirVec (K i + d) = p + dirVec (K i + d)
  · -- toward the node between them: only one goes
    exfalso
    have hM : p + dirVec (K i + d) ≠ b := by
      rintro rfl
      apply hb
      rw [← hσ]; nth_rewrite 2 [← h2]; abel
    have g1 := mv_out (rule := rule) (K := K) (b := b) big_field hij (hp.mono (by norm_num)) hpb hr
      (by simp) (by rintro U h; cases h; exact hpq.symm)
    have g2 := mv_in (rule := rule) (K := K) (b := b) big_field hij (p := p) (hp.mono (by norm_num))
      (t := p + dirVec (K i + d)) (T := C q) (ne_add_dirVec p _) (by simpa using h1)
    rw [ite_eq_right hM] at g2
    have e : q = p + dirVec (K i + d) + dirVec (K i + d) := by rw [← h2]; abel
    have := stay_adj (out := out) hl hbb hij hK (x := p + dirVec (K i + d)) (e := K i + d)
      ((hbox.1.add _).mono (by norm_num)) hM (by rw [← e]; exact hqb)
    rw [← e] at this
    exact hW (WinC.of_list [.one i, .one i] (by simp only [rn, List.foldl, g1, g2]; exact this))
  obtain ⟨a1, a2, a3, a4⟩ := sides hl hij hK hp hq hpq hpb hqb hr h1 h2 hW
  refine ⟨[.two i j hij], [.one i, .one j], ⟨fun h => hW (WinC.of_list _ h), _, _,
    a4, by rw [← hσ]; abel, off_next (visible hl hij (hp.mono (by norm_num)) hr) ⟨_, rfl⟩ h2, a1, a2⟩,
    fun y hy => ?_, Or.inr a3⟩
  by_cases y1 : y = i
  · exact ⟨.one i, by simp, y1⟩
  · by_cases y2 : y = j
    · exact ⟨.one j, by simp, y2⟩
    · exact absurd (by simp [pr, y1, y2]) hy

end Stay

/-! ## Opposite survivors, when a particle that sees nobody walks away -/

theorem finite_cell : Finite (Cell 1) := by
  refine Finite.of_surjective (fun x : Option (Option (Option (Option (Option (ZMod 6))))) =>
    match x with
    | none => (.self : Cell 1)
    | some none => .boundary
    | some (some none) => .empty
    | some (some (some none)) => .contracted 0
    | some (some (some (some t))) => .expanded 0 t) ?_
  intro c
  cases c with
  | self => exact ⟨none, rfl⟩
  | boundary => exact ⟨some none, rfl⟩
  | empty => exact ⟨some (some none), rfl⟩
  | contracted k => exact ⟨some (some (some none)), congrArg Cell.contracted (Subsingleton.elim _ _)⟩
  | expanded k t =>
    exact ⟨some (some (some (some t))), congrArg (Cell.expanded · t) (Subsingleton.elim _ _)⟩

theorem finite_view : Finite (View 1) := by
  have := finite_cell
  refine Finite.of_injective (fun v : View 1 => (v.near, v.far, v.own)) ?_
  rintro ⟨a, b, c⟩ ⟨a', b', c'⟩ h
  simp only [Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  rfl

/-- The paths in the output have a bounded length, because there are finitely many views. -/
theorem out_bound (out : View 1 → Finset (List (ZMod 6))) : ∃ R : ℕ, ∀ v, ∀ l ∈ out v, l.length ≤ R := by
  have := finite_view
  obtain ⟨R, hR⟩ := (Set.finite_range fun v => (out v).sup List.length).bddAbove
  exact ⟨R, fun v l hl => (Finset.le_sup (f := List.length) hl).trans (hR ⟨v, rfl⟩)⟩

theorem disp_box (k : ZMod 6) (l : List (ZMod 6)) : Box (l.length : ℤ) (disp k l) := by
  induction l with
  | nil => simp [disp, Box]
  | cons d l ih =>
    have e : disp k (d :: l) = dirVec (k + d) + disp k l := by simp [disp]
    have := dirVec_le (k + d)
    rw [e]
    simp only [Box, Prod.fst_add, Prod.snd_add, List.length_cons, Nat.cast_add, Nat.cast_one] at ih ⊢
    omega

/-- The rhombus that is symmetric under the half-turn `x ↦ σ - x`. -/
def sy (N : ℤ) (σ : Node) : Area := ⟨-N, N + σ.1, -N, N + σ.2, -N + -N, N + σ.1 + (N + σ.2)⟩

theorem sy_rot (N : ℤ) (σ x : Node) : (sy N σ).Has (σ - x) ↔ (sy N σ).Has x := by
  simp only [Area.Has, sy, Prod.fst_sub, Prod.snd_sub]
  omega

theorem sy_big {N : ℤ} {σ : Node} (hσ : Box 6 σ) (hN : 20 ≤ N) : Big (sy N σ) := by
  simp only [Box] at hσ
  refine ⟨⟨⟨by simp only [sy]; omega, by simp only [sy]; omega, by simp only [sy]; omega⟩, ⟨?_, ?_⟩,
    ⟨?_, ?_⟩, ?_, ?_⟩, fun x hx => ?_⟩
  · exact Or.inr (Finset.two_lt_card_iff.2 ⟨(-N, 0), (-N, 1), (-N, 2),
      Finset.mem_filter.2 ⟨Area.mem_nodes.2 (by simp only [Area.Has, sy]; omega), rfl⟩,
      Finset.mem_filter.2 ⟨Area.mem_nodes.2 (by simp only [Area.Has, sy]; omega), rfl⟩,
      Finset.mem_filter.2 ⟨Area.mem_nodes.2 (by simp only [Area.Has, sy]; omega), rfl⟩,
      by simp, by simp, by simp⟩)
  · exact Or.inr (Finset.two_lt_card_iff.2 ⟨(N + σ.1, 0), (N + σ.1, 1), (N + σ.1, 2),
      Finset.mem_filter.2 ⟨Area.mem_nodes.2 (by simp only [Area.Has, sy]; omega), rfl⟩,
      Finset.mem_filter.2 ⟨Area.mem_nodes.2 (by simp only [Area.Has, sy]; omega), rfl⟩,
      Finset.mem_filter.2 ⟨Area.mem_nodes.2 (by simp only [Area.Has, sy]; omega), rfl⟩,
      by simp, by simp, by simp⟩)
  · exact Or.inr (Finset.two_lt_card_iff.2 ⟨(0, -N), (1, -N), (2, -N),
      Finset.mem_filter.2 ⟨Area.mem_nodes.2 (by simp only [Area.Has, sy]; omega), rfl⟩,
      Finset.mem_filter.2 ⟨Area.mem_nodes.2 (by simp only [Area.Has, sy]; omega), rfl⟩,
      Finset.mem_filter.2 ⟨Area.mem_nodes.2 (by simp only [Area.Has, sy]; omega), rfl⟩,
      by simp, by simp, by simp⟩)
  · exact Or.inr (Finset.two_lt_card_iff.2 ⟨(0, N + σ.2), (1, N + σ.2), (2, N + σ.2),
      Finset.mem_filter.2 ⟨Area.mem_nodes.2 (by simp only [Area.Has, sy]; omega), rfl⟩,
      Finset.mem_filter.2 ⟨Area.mem_nodes.2 (by simp only [Area.Has, sy]; omega), rfl⟩,
      Finset.mem_filter.2 ⟨Area.mem_nodes.2 (by simp only [Area.Has, sy]; omega), rfl⟩,
      by simp, by simp, by simp⟩)
  · refine Or.inl (Finset.card_eq_one.2 ⟨(-N, -N), ?_⟩)
    ext ⟨x, y⟩
    rw [Finset.mem_filter, Area.mem_nodes, Finset.mem_singleton]
    simp only [Area.Has, sy, Prod.mk.injEq]
    omega
  · refine Or.inl (Finset.card_eq_one.2 ⟨(N + σ.1, N + σ.2), ?_⟩)
    ext ⟨x, y⟩
    rw [Finset.mem_filter, Area.mem_nodes, Finset.mem_singleton]
    simp only [Area.Has, sy, Prod.mk.injEq]
    omega
  · simp only [Box] at hx
    simp only [Area.Has, sy]
    omega

section Turned
variable {σ : Node} {i j : Fin 3}

theorem rs_rs (S : Silbot.Shape) : rs σ (rs σ S) = S := by
  obtain ⟨h, t⟩ := S
  cases t <;> simp [rs]

theorem rc_rc (f : Conf) : rc σ i j (rc σ i j f) = f := by
  funext x
  simp only [rc, ex_ex]
  cases f x with
  | none => rfl
  | some S => simp [rs_rs]

theorem occ_rot (f : Conf) (t : Node) : Occ (rc σ i j f) (σ - t) ↔ Occ f t := by
  have key : ∀ (f : Conf) (t : Node), Occ f t → Occ (rc σ i j f) (σ - t) := by
    rintro f t ⟨x, hx⟩
    obtain ⟨S, hS, rfl⟩ := Option.map_eq_some_iff.1 hx
    exact ⟨ex i j x, by rw [rc_some hS]; rfl⟩
  refine ⟨fun h => ?_, key f t⟩
  have := key _ _ h
  rwa [rc_rc, sub_sub_cancel] at this

theorem edg_rot (f : Conf) (h t : Node) : Edg (rc σ i j f) (σ - h) (σ - t) ↔ Edg f h t := by
  have key : ∀ (f : Conf) (h t : Node), Edg f h t → Edg (rc σ i j f) (σ - h) (σ - t) := by
    rintro f h t ⟨x, hx | hx⟩
    · exact ⟨ex i j x, Or.inl (rc_some hx)⟩
    · exact ⟨ex i j x, Or.inr (rc_some hx)⟩
  refine ⟨fun h' => ?_, key f h t⟩
  have := key _ _ _ h'
  rwa [rc_rc, sub_sub_cancel, sub_sub_cancel] at this

/-- The decision after the half-turn. -/
def na (σ : Node) : Silbot.Decision → Silbot.Decision
  | .stay => .stay
  | .toward w => .toward (σ - w)

theorem dir_rot (h : Node) (d : ZMod 6) : σ - (h + dirVec d) = σ - h + dirVec (d + 3) := by
  rw [dirVec_add_three]; abel

theorem adj_rot (h w : Node) : (∃ d, σ - w = σ - h + dirVec d) ↔ ∃ d, w = h + dirVec d := by
  constructor
  · rintro ⟨d, hd⟩
    refine ⟨d + 3, ?_⟩
    rw [dirVec_add_three]
    have := congrArg (σ - ·) hd
    simp only [sub_sub_cancel] at this
    rw [this]; abel
  · rintro ⟨d, rfl⟩; exact ⟨d + 3, dir_rot h d⟩

theorem mv_rot (f : Conf) (S : Silbot.Shape) (a : Silbot.Decision) :
    mv (rc σ i j f) (rs σ S) (na σ a) = rs σ (mv f S a) := by
  obtain ⟨h, t⟩ := S
  cases t with
  | some w =>
    simp only [mv, rs, Option.map_some, occ_rot]
    split_ifs <;> rfl
  | none =>
    cases a with
    | stay => rfl
    | toward w =>
      simp only [mv, rs, na, Option.map_none, adj_rot, edg_rot]
      split_ifs <;> rfl

theorem push_rot (b : Node) (f : Conf) (x : Fin 3) (a : Silbot.Decision) :
    rc σ i j (push b f x a) = push (σ - b) (rc σ i j f) (ex i j x) (na σ a) := by
  cases hS : f x with
  | none =>
    have : rc σ i j f (ex i j x) = none := by simp [rc, ex_ex, hS]
    simp only [push, hS, this]
  | some S =>
    simp only [push, hS, rc_some hS, mv_rot]
    funext y
    by_cases hy : y = ex i j x
    · subst hy
      have e : (σ - (mv f S a).head = σ - b) ↔ (mv f S a).head = b := sub_right_inj
      simp only [rc, ex_ex, Function.update_self]
      show _ = if σ - (mv f S a).head = σ - b then none else _
      by_cases hb : (mv f S a).head = b
      · rw [ite_eq_left hb, ite_eq_left (e.2 hb)]; rfl
      · rw [ite_eq_right hb, ite_eq_right (fun h => hb (e.1 h))]; rfl
    · have : ex i j y ≠ x := fun h => hy (by rw [← h, ex_ex])
      simp only [rc, Function.update_of_ne hy, Function.update_of_ne this]

/-- The configurations that two survivors reach. -/
def Ok (i j : Fin 3) (f : Conf) : Prop := Inj f ∧
  (∀ x S t, f x = some S → S.tail = some t → ∃ d, t = S.head + dirVec d) ∧
  ∀ x, x ≠ i → x ≠ j → f x = none

theorem push_inv {b : Node} {f : Conf} {x y : Fin 3} {a : Silbot.Decision} {T : Silbot.Shape}
    (h : push b f x a y = some T) :
    (y = x ∧ ∃ S, f x = some S ∧ T = mv f S a) ∨ y ≠ x ∧ f y = some T := by
  cases hS : f x with
  | none =>
    simp only [push, hS] at h
    refine Or.inr ⟨?_, h⟩
    rintro rfl; rw [hS] at h; cases h
  | some S =>
    simp only [push, hS] at h
    by_cases hy : y = x
    · subst hy
      simp only [Function.update_self] at h
      split_ifs at h
      exact Or.inl ⟨rfl, S, rfl, (Option.some.inj h).symm⟩
    · rw [Function.update_of_ne hy] at h
      exact Or.inr ⟨hy, h⟩

theorem push_none {b : Node} {f : Conf} {x y : Fin 3} {a : Silbot.Decision} (h : f y = none) :
    push b f x a y = none := by
  by_contra hcon
  obtain ⟨T, hT⟩ := Option.ne_none_iff_exists'.1 hcon
  rcases push_inv hT with ⟨rfl, S, hS, -⟩ | ⟨-, hS⟩ <;> · rw [h] at hS; cases hS

theorem mv_head (f : Conf) (S : Silbot.Shape) (a : Silbot.Decision) :
    (mv f S a).head = S.head ∨ ¬ Occ f (mv f S a).head := by
  obtain ⟨h, t⟩ := S
  cases t with
  | some w =>
    by_cases ho : Occ f w
    · left; simp [mv, ho]
    · right; simp [mv, ho]
  | none =>
    left
    cases a with
    | stay => rfl
    | toward w => simp only [mv]; split_ifs <;> rfl

theorem ok_push {b : Node} {f : Conf} (h : Ok i j f) (x : Fin 3) (a : Silbot.Decision) :
    Ok i j (push b f x a) := by
  obtain ⟨h1, h2, h3⟩ := h
  have hn : ∀ S y T, f x = some S → y ≠ x → f y = some T → (mv f S a).head ≠ T.head := by
    intro S y T hS hy hT e
    rcases mv_head f S a with h | h
    · exact hy (h1 y x T S hT hS (e.symm.trans h))
    · exact h ⟨y, by rw [hT, e]; rfl⟩
  refine ⟨fun y z S T hy hz e => ?_, fun y S t hy ht => ?_, fun y y1 y2 => push_none (h3 y y1 y2)⟩
  · rcases push_inv hy with ⟨rfl, U, hU, rfl⟩ | ⟨n1, hS⟩ <;> rcases push_inv hz with ⟨rfl, V, hV, rfl⟩ | ⟨n2, hT⟩
    · rfl
    · exact absurd e (hn U z T hU n2 hT)
    · exact absurd e.symm (hn V y S hV n1 hS)
    · exact h1 y z S T hS hT e
  · rcases push_inv hy with ⟨rfl, U, hU, rfl⟩ | ⟨n1, hS⟩
    · obtain ⟨u, v⟩ := U
      cases v with
      | some w =>
        simp only [mv] at ht ⊢
        split_ifs at ht ⊢ with ho
        exact h2 _ _ _ hU ht
      | none =>
        cases a with
        | stay => cases ht
        | toward w =>
          simp only [mv] at ht ⊢
          split_ifs at ht ⊢ with ho
          cases ht
          exact ho.1
    · exact h2 y S t hS ht

theorem ex_K {K : Fin 3 → ZMod 6} (hij : i ≠ j) (hK : K j = K i + 3) {x : Fin 3} (hx : x = i ∨ x = j) :
    K (ex i j x) = K x + 3 := by
  rcases hx with rfl | rfl
  · simp [ex, hK]
  · simp [ex, hij.symm, opp_symm hK]

variable {rule : View 1 → Option (Fin 1) × Silbot.Action} {K : Fin 3 → ZMod 6} {N : ℤ}

theorem vf_rot {f : Conf} (hf : Ok i j f) {x : Fin 3} {S : Silbot.Shape} (hS : f x = some S)
    (hx : K (ex i j x) = K x + 3) :
    vf (sy N σ) K (rc σ i j f) (ex i j x) = vf (sy N σ) K f x := by
  unfold vf
  rw [hx]
  exact look_rot (sy N σ) σ i j hf.1 hS (K x) (fun _ => sy_rot _ _ _) (fun _ _ => sy_rot _ _ _)

theorem wf_rot {f : Conf} (hf : Ok i j f) {x : Fin 3} {S : Silbot.Shape} (hS : f x = some S)
    (hx : K (ex i j x) = K x + 3) :
    wf rule (sy N σ) K (rc σ i j f) (ex i j x) = na σ (wf rule (sy N σ) K f x) := by
  unfold wf
  rw [vf_rot hf hS hx, rc_some hS, hS, hx]
  obtain ⟨h, t⟩ := S
  cases t with
  | some w => simp [rs, na]
  | none =>
    simp only [rs, Option.map_none, ite_true]
    generalize (rule (vf (sy N σ) K f x)).2 = a
    cases a with
    | stay => rfl
    | expand d =>
      have e : σ - h + dirVec (K x + 3 + d) = σ - (h + dirVec (K x + d)) := by
        rw [dirVec_opp]; abel
      show (if (sy N σ).Has (σ - h + dirVec (K x + 3 + d)) then
        Silbot.Decision.toward (σ - h + dirVec (K x + 3 + d)) else .stay) =
        na σ (if (sy N σ).Has (h + dirVec (K x + d)) then .toward (h + dirVec (K x + d)) else .stay)
      rw [e]
      by_cases hh : (sy N σ).Has (h + dirVec (K x + d))
      · rw [ite_eq_left hh, ite_eq_left ((sy_rot _ _ _).2 hh)]; rfl
      · rw [ite_eq_right hh, ite_eq_right (fun h' => hh ((sy_rot _ _ _).1 h'))]; rfl

end Turned

/-- At most one particle is alive. -/
def One (f : Conf) : Prop := ∃ k, ∀ m, m ≠ k → f m = none

section Walk
variable {rule : View 1 → Option (Fin 1) × Silbot.Action} {out : View 1 → Finset (List (ZMod 6))}
  {K : Fin 3 → ZMod 6} {b : Node} {d0 : ZMod 6} (hl : (rule seesNone).2 = .expand d0)
include hl

/-- A lone survivor that has come to rest cannot name `b`: it would be near `b`, see nobody and no
boundary, and move. -/
theorem lone_moves {A : Area} {R : ℕ} (hR : ∀ v, ∀ l ∈ out v, l.length ≤ R) (hbb : Box 4 b)
    (hA : ∀ u, Box (R + 4) u → (∀ d, A.Has (u + dirVec d)) ∧ ∀ d e, A.Has (u + dirVec d + dirVec e))
    {i j : Fin 3} {f : Conf} (hf : Ok i j f) (h1 : One f) (hN : Nm out A K b f)
    (hc : ∀ k, f k ≠ none → ap rule A K b f (.one k) = f) : False := by
  obtain ⟨k, hk⟩ := h1
  obtain ⟨⟨k', hk'⟩, hN⟩ := hN
  obtain rfl : k' = k := by by_contra h; exact hk' (hk k' h)
  obtain ⟨S, hS⟩ := Option.ne_none_iff_exists'.1 hk'
  have e := congrFun (hc k' hk') k'
  rw [hS] at e
  obtain ⟨p, t⟩ := S
  have e : mv f ⟨p, t⟩ (wf rule A K f k') = ⟨p, t⟩ := by
    rcases push_inv (show push b f k' (wf rule A K f k') k' = _ from e) with ⟨-, U, hU, h⟩ | ⟨h, -⟩
    · rw [hS] at hU; cases hU; exact h.symm
    · exact absurd rfl h
  have hocc : ∀ x, Occ f x → x = p := by
    rintro x ⟨m, hm⟩
    by_cases h : m = k'
    · subst h; rw [hS] at hm; simpa using hm.symm
    · rw [hk m h] at hm; cases hm
  cases t with
  | some w =>
    obtain ⟨d, hd⟩ := hf.2.1 _ _ w hS rfl
    have : ¬ Occ f w := fun h => ne_add_dirVec p d (by rw [← hocc w h]; exact hocc w h ▸ hd)
    simp [mv, this] at e
  | none =>
    obtain ⟨⟨l, hl'⟩, h2⟩ := hN k' _ hS
    have hb := h2 l hl'
    have hlen := hR _ l hl'
    have hd := disp_box (K k') l
    have hp : Box (R + 4) p := by
      have e1 := congrArg Prod.fst hb
      have e2 := congrArg Prod.snd hb
      simp only [Box, Prod.fst_add, Prod.snd_add] at *
      omega
    obtain ⟨a1, a2⟩ := hA p hp
    have hcell : ∀ x o, A.Has x → cell A (full f) p o x = if x = p then .self else .empty := by
      intro x o hx
      unfold cell
      rw [ite_eq_right (not_not.2 hx)]
      by_cases hxp : x = p
      · rw [ite_eq_left hxp, ite_eq_left hxp]
      · rw [ite_eq_right hxp, ite_eq_right hxp, at_none]
        intro m T hT h
        exact hxp (hocc x ⟨m, by rw [hT, ← h]; rfl⟩)
    have hv : vf A K f k' = seesNone := by
      have s1 : (full f).shape k' = ⟨p, none⟩ := by simp [full, hS]
      unfold vf look seesNone
      simp only [s1, View.mk.injEq]
      refine ⟨?_, ?_, rfl⟩
      · funext d
        refine (hcell _ _ (a1 _)).trans ?_
        simp [dirVec_ne]
      · funext d e
        refine (hcell _ _ (a2 _ _)).trans ?_
        simp only [add_assoc, add_eq_left]
        exact if_congr (rot_zero _ d e) rfl rfl
    have hw : wf rule A K f k' = .toward (p + dirVec (K k' + d0)) := by
      unfold wf
      rw [hv, hl, hS]
      show (if A.Has (p + dirVec (K k' + d0)) then _ else _) = _
      rw [ite_eq_left (a1 _)]; rfl
    have hE : ¬ Edg f p (p + dirVec (K k' + d0)) := by
      rintro ⟨m, hm⟩
      by_cases h : m = k'
      · subst h; rw [hS] at hm; simp at hm
      · rw [hk m h] at hm; simp at hm
    rw [hw] at e
    simp only [mv] at e
    rw [ite_eq_left ⟨⟨_, rfl⟩, hE⟩] at e
    simp at e

/-- **The mirror lemma with fixed rotations**, when a particle that sees nobody walks away. The area is
symmetric about the two survivors. One schedule is compared for the black hole `b` and for its mirror
image: a death leaves a lone survivor, which loses; without a death one final configuration would be
right for both. -/
theorem walk_mirror (hbb : Box 4 b) {i j : Fin 3} (hij : i ≠ j) (hK : K j = K i + 3) {p q : Node}
    (hs : Box 6 (p + q)) (hb : b + b ≠ p + q) (hpq : p ≠ q) :
    ∃ A, Big A ∧ WinC rule out A K b (pr i j (C p) (C q)) := by
  obtain ⟨R, hR⟩ := out_bound out
  obtain ⟨σ, hσ⟩ : ∃ σ, p + q = σ := ⟨_, rfl⟩
  rw [hσ] at hs hb
  refine ⟨sy (R + 30) σ, sy_big hs (by omega), ?_⟩
  have hdeep : ∀ u, Box (R + 4) u → (∀ d, (sy (R + 30) σ).Has (u + dirVec d)) ∧
      ∀ d e, (sy (R + 30) σ).Has (u + dirVec d + dirVec e) := by
    intro u hu
    refine ⟨fun d => ?_, fun d e => ?_⟩
    · have := hu.add d
      simp only [Box, Area.Has, sy] at *; omega
    · have := (hu.add d).add e
      simp only [Box, Area.Has, sy] at *; omega
  by_contra hW
  unfold WinC at hW
  push Not at hW
  set f0 := pr i j (C p) (C q) with hf0
  have ok0 : Ok i j f0 := by
    refine ⟨inj_pr (by rintro S T h1 h2; cases h1; cases h2; exact hpq), fun x S t hx ht => ?_,
      fun x h1 h2 => by simp [hf0, pr, h1, h2]⟩
    exfalso
    by_cases h1 : x = i
    · subst h1; rw [hf0, pr_left] at hx; cases hx; cases ht
    · by_cases h2 : x = j
      · subst h2; rw [hf0, pr_right hij] at hx; cases hx; cases ht
      · simp [hf0, pr, h1, h2] at hx
  have rc0 : rc σ i j f0 = f0 := by
    rw [hf0, rc_pr σ hij, ← hσ]
    simp [rs]
  let cyc : ℕ → Fin 3 := fun t => ⟨t % 3, by omega⟩
  have hcyc : ∀ (x : Fin 3) t, ∃ u ≥ t, cyc u = x := fun x t =>
    ⟨3 * t + x.val, by omega, Fin.ext (by show (3 * t + x.val) % 3 = x.val; omega)⟩
  obtain ⟨T1, c1, n1⟩ := hW (fun t => .one (cyc t)) (fun x t => by
    obtain ⟨u, hu, h⟩ := hcyc x t; exact ⟨u, hu, h.symm⟩)
  obtain ⟨T2, c2, n2⟩ := hW (fun t => .one (ex i j (cyc t))) (fun x t => by
    obtain ⟨u, hu, h⟩ := hcyc (ex i j x) t
    exact ⟨u, hu, by show x = ex i j (cyc u); rw [h, ex_ex]⟩)
  set A := sy (R + 30) σ with hA
  let X := sq rule A K b (fun t => .one (cyc t)) f0
  let Y := sq rule A K b (fun t => .one (ex i j (cyc t))) f0
  have sX : ∀ t, X (t + 1) = push b (X t) (cyc t) (wf rule A K (X t) (cyc t)) := fun _ => rfl
  have sY : ∀ t, Y (t + 1) = push b (Y t) (ex i j (cyc t)) (wf rule A K (Y t) (ex i j (cyc t))) :=
    fun _ => rfl
  have okX : ∀ t, Ok i j (X t) := by
    intro t
    induction t with
    | zero => exact ok0
    | succ t ih => rw [sX]; exact ok_push ih _ _
  have okY : ∀ t, Ok i j (Y t) := by
    intro t
    induction t with
    | zero => exact ok0
    | succ t ih => rw [sY]; exact ok_push ih _ _
  have alive : ∀ {f : Conf} {x : Fin 3} {S : Silbot.Shape}, Ok i j f → f x = some S → x = i ∨ x = j := by
    intro f x S hf hS
    by_contra h
    rw [not_or] at h
    rw [hf.2.2 x h.1 h.2] at hS; cases hS
  -- the second run, turned, is the first run with the black hole at `σ - b`
  have sZ : ∀ t, rc σ i j (Y (t + 1)) = push (σ - b) (rc σ i j (Y t)) (cyc t)
      (wf rule A K (rc σ i j (Y t)) (cyc t)) := by
    intro t
    rw [sY, push_rot, ex_ex]
    cases hS : Y t (ex i j (cyc t)) with
    | none =>
      have : rc σ i j (Y t) (cyc t) = none := by simp [rc, hS]
      simp only [push, this]
    | some S =>
      have h := wf_rot (rule := rule) (N := R + 30) (σ := σ) (okY t) hS (ex_K hij hK (alive (okY t) hS))
      rw [ex_ex] at h
      rw [h]
  have mono : ∀ {Z : ℕ → Conf} {x : ℕ → Fin 3} {a : ℕ → Silbot.Decision},
      (∀ t, Z (t + 1) = push b (Z t) (x t) (a t)) → ∀ {s t}, s ≤ t → One (Z s) → One (Z t) := by
    intro Z x a hZ s t hst h
    induction t, hst using Nat.le_induction with
    | base => exact h
    | succ t _ ih =>
      obtain ⟨k, hk⟩ := ih
      exact ⟨k, fun m hm => by rw [hZ]; exact push_none (hk m hm)⟩
  have loseX : ∀ s, ¬ One (X s) := by
    intro s h
    have h1 := mono sX (le_max_left s T1) h
    have hc : ∀ u ≥ max s T1, X u = X (max s T1) := fun u hu =>
      (c1 u (le_trans (le_max_right _ _) hu)).trans (c1 _ (le_max_right _ _)).symm
    refine lone_moves (K := K) hl hR hbb hdeep (okX _) h1
      (by rw [show X (max s T1) = X T1 from c1 _ (le_max_right _ _)]; exact n1) fun k _ => ?_
    obtain ⟨u, hu, hk⟩ := hcyc k (max s T1)
    have e := hc (u + 1) (by omega)
    rw [sX, hc u hu, hk] at e
    exact e
  have loseY : ∀ s, ¬ One (Y s) := by
    intro s h
    have h1 := mono sY (le_max_left s T2) h
    have hc : ∀ u ≥ max s T2, Y u = Y (max s T2) := fun u hu =>
      (c2 u (le_trans (le_max_right _ _) hu)).trans (c2 _ (le_max_right _ _)).symm
    refine lone_moves (K := K) hl hR hbb hdeep (okY _) h1
      (by rw [show Y (max s T2) = Y T2 from c2 _ (le_max_right _ _)]; exact n2) fun k _ => ?_
    obtain ⟨u, hu, hk⟩ := hcyc (ex i j k) (max s T2)
    have e := hc (u + 1) (by omega)
    rw [sY, hc u hu, hk, ex_ex] at e
    exact e
  have one_dead : ∀ {f : Conf} {x : Fin 3} {S : Silbot.Shape}, Ok i j f → f x = some S →
      One (Function.update f x none) := by
    intro f x S hf hS
    refine ⟨ex i j x, fun m hm => ?_⟩
    by_cases h : m = x
    · subst h; simp
    · rw [Function.update_of_ne h]
      have : ∀ i j x m : Fin 3, (x = i ∨ x = j) → m ≠ ex i j x → m ≠ x → m ≠ i ∧ m ≠ j := by decide
      obtain ⟨h1, h2⟩ := this i j x m (alive hf hS) hm h
      exact hf.2.2 m h1 h2
  have comp : ∀ t, X t = rc σ i j (Y t) := by
    intro t
    induction t with
    | zero => exact rc0.symm
    | succ t ih =>
      have e1 := sX t
      have e2 := sZ t
      rw [← ih] at e2
      cases hS : X t (cyc t) with
      | none =>
        simp only [push, hS] at e1 e2
        rw [e1, e2]
      | some S =>
        simp only [push, hS] at e1 e2
        by_cases h1 : (mv (X t) S (wf rule A K (X t) (cyc t))).head = b
        · rw [ite_eq_left h1] at e1
          exact absurd (by rw [e1]; exact one_dead (okX t) hS) (loseX (t + 1))
        · by_cases h2 : (mv (X t) S (wf rule A K (X t) (cyc t))).head = σ - b
          · rw [ite_eq_left h2] at e2
            obtain ⟨k, hk⟩ := one_dead (okX t) hS
            rw [← e2] at hk
            refine absurd ⟨ex i j k, fun m hm => ?_⟩ (loseY (t + 1))
            have := hk (ex i j m) (fun h => hm (by rw [← h, ex_ex]))
            simpa [rc, ex_ex] using this
          · rw [ite_eq_right h1] at e1
            rw [ite_eq_right h2] at e2
            rw [e1, e2]
  -- one configuration for two black holes
  have hX : X (max T1 T2) = X T1 := c1 _ (le_max_left _ _)
  have hY : Y (max T1 T2) = Y T2 := c2 _ (le_max_right _ _)
  have h := comp (max T1 T2)
  rw [hX, hY] at h
  have n1 : Nm out A K b (X T1) := n1
  have n2 : Nm out A K b (Y T2) := n2
  obtain ⟨⟨x, hx⟩, g2⟩ := n2
  obtain ⟨S, hS⟩ := Option.ne_none_iff_exists'.1 hx
  obtain ⟨⟨l, hl'⟩, g3⟩ := g2 x S hS
  have hKx := ex_K hij hK (alive (okY T2) hS)
  have g4 := (n1.2 (ex i j x) (rs σ S) (by rw [h]; exact rc_some hS)).2 l
    (by rw [h, vf_rot (N := R + 30) (okY T2) hS hKx]; exact hl')
  have g5 := g3 l hl'
  rw [hKx, disp_opp] at g4
  apply hb
  nth_rewrite 1 [g4]
  rw [g5]
  show σ - S.head + -disp (K x) l + (S.head + disp (K x) l) = σ
  abel

end Walk

/-! ## Three particles in a line -/

section Row
variable (rule : View 1 → Option (Fin 1) × Silbot.Action) (out : View 1 → Finset (List (ZMod 6)))

/-- The adversary wins from `f` in some large area. -/
def Wn (K : Fin 3 → ZMod 6) (b : Node) (f : Conf) : Prop := ∃ A, Big A ∧ WinC rule out A K b f

variable {rule out} {K : Fin 3 → ZMod 6} {b : Node}

/-- **The mirror lemma**: two contracted survivors in opposite frames lose, unless the black hole is
their midpoint. -/
theorem mirror (hbb : Box 4 b) {i j : Fin 3} (hij : i ≠ j) (hK : K j = K i + 3) {p q : Node}
    (hs : Box 6 (p + q)) (hb : b + b ≠ p + q) (hoff : Off (q - p)) (hpb : p ≠ b) (hqb : q ≠ b) :
    Wn rule out K b (pr i j (C p) (C q)) := by
  rcases hl : (rule seesNone).2 with _ | d
  · exact ⟨field, big_field, stay_mirror hl hbb hij hK hs hb hoff hpb hqb⟩
  · exact walk_mirror hl hbb hij hK hs hb fun h => hoff.1 (by rw [h, sub_self])

/-- One particle looks and moves. -/
theorem Wn.mv {f f' : Conf} {i : Fin 3} {S : Silbot.Shape} (hS : f i = some S) (hb : Box 10 S.head)
    (h : push b f i (Fresh.want rule f i (K i)) = f') (hw : Wn rule out K b f') : Wn rule out K b f := by
  obtain ⟨A, hA, hw⟩ := hw
  exact ⟨A, hA, WinC.cons (.one i) (by rw [ap_big hA b hS hb, h]; exact hw)⟩

theorem mv_exp {f f' : Conf} {i : Fin 3} {p : Node} {d g : ZMod 6} (hf : f i = C p) (hp : Box 10 p)
    (hr : (rule (Fresh.vw f i (K i))).2 = .expand d) (hg : K i + d = g)
    (h : push b f i (.toward (p + dirVec g)) = f') :
    push b f i (Fresh.want rule f i (K i)) = f' := by
  rw [want_out hf hr (hp.mono (by norm_num)), hg, h]

theorem mv_con {f f' : Conf} {i : Fin 3} {p t : Node} (hf : f i = X p t) (h : push b f i .stay = f') :
    push b f i (Fresh.want rule f i (K i)) = f' := by
  rw [want_exp rule hf, h]

theorem mv_st {f : Conf} {i : Fin 3} {p : Node} (hf : f i = C p)
    (hr : (rule (Fresh.vw f i (K i))).2 = .stay) (h : push b f i .stay = f) :
    push b f i (Fresh.want rule f i (K i)) = f := by
  rw [want_stay hf hr, h]

/-- A configuration that never changes is wrong for one of two black holes. -/
theorem frozen_two {b b' : Node} (hbb : b ≠ b') {f : Conf} (hn : ∀ i S, f i = some S → Box 10 S.head)
    (ha : f 0 ≠ none)
    (h : ∀ i, push b f i (Fresh.want rule f i (K i)) = f)
    (h' : ∀ i, push b' f i (Fresh.want rule f i (K i)) = f) :
    Wn rule out K b f ∨ Wn rule out K b' f := by
  by_contra hcon
  rw [not_or] at hcon
  have key : ∀ c, (∀ i, push c f i (Fresh.want rule f i (K i)) = f) → ¬ Wn rule out K c f →
      Nm out field K c f := by
    intro c hc hw
    by_contra hN
    refine hw ⟨field, big_field, win_frozen (fun i hi => ?_) hN⟩
    obtain ⟨S, hS⟩ := Option.ne_none_iff_exists'.1 hi
    rw [ap_big big_field c hS (hn i S hS), hc i]
  obtain ⟨S, hS⟩ := Option.ne_none_iff_exists'.1 ha
  obtain ⟨⟨l, hl⟩, e1⟩ := (key b h hcon.1).2 0 S hS
  exact hbb ((e1 l hl).trans ((key b' h' hcon.2).2 0 S hS |>.2 l hl).symm)

/-- `j` is expanded toward `i`, in the opposite frame. If the adversary does not win, then `i` stays and
names `b`, or `i` leaves into `b`. -/
theorem push_or (hbb : Box 4 b) {i j : Fin 3} (hij : i ≠ j) (hK : K j = K i + 3) {p : Node}
    (hp : Box 2 p) {e : ZMod 6} (hpb : p ≠ b) (hqb : p + dirVec e ≠ b)
    (hW : ¬ Wn rule out K b (pr i j (C p) (X (p + dirVec e) p))) :
    ((rule (Fresh.vw (pr i j (C p) (X (p + dirVec e) p)) i (K i))).2 = .stay ∨
      ∃ d, (rule (Fresh.vw (pr i j (C p) (X (p + dirVec e) p)) i (K i))).2 = .expand d ∧ K i + d = e) ∧
      ((out (Fresh.vw (pr i j (C p) (X (p + dirVec e) p)) i (K i))).Nonempty ∧
        ∀ l ∈ out (Fresh.vw (pr i j (C p) (X (p + dirVec e) p)) i (K i)), b = p + disp (K i) l) ∨
    ∃ d, (rule (Fresh.vw (pr i j (C p) (X (p + dirVec e) p)) i (K i))).2 = .expand d ∧ K i + d ≠ e ∧
      b = p + dirVec (K i + d) := by
  rcases act_cases (rule (Fresh.vw (pr i j (C p) (X (p + dirVec e) p)) i (K i))).2 (K i) e with
    hs | ⟨d, hd, hde⟩
  · exact Or.inl ⟨hs, frz big_field hij (hp.mono (by norm_num)) hpb hqb hs
      fun h => hW ⟨field, big_field, h⟩⟩
  · by_cases ht : p + dirVec (K i + d) = b
    · exact Or.inr ⟨d, hd, hde, ht.symm⟩
    · exfalso
      obtain ⟨A, hA, hw⟩ := mirror (rule := rule) (out := out) hbb hij.symm (opp_symm hK) (p := p)
        (q := p + dirVec (K i + d)) (by
          have := dirVec_le (K i + d)
          simp only [Box, Prod.fst_add, Prod.snd_add] at *; omega)
        (dirVec_odd _ _ _) (by simpa using off_dir (K i + d)) hpb ht
      exact hW ⟨A, hA, WinC.of_list [.one i, .one i, .one j]
        (by rw [foll hA hij (hp.mono (by norm_num)) hpb hd hde ht]; exact hw)⟩

variable (H : ∀ K b, Free b → ¬ Wn rule out K b row)
include H

/-- A configuration that is reached from the row and never changes: impossible. -/
theorem no_rest {f : Conf} (hn : ∀ i S, f i = some S → Box 10 S.head) (ha : f 0 ≠ none)
    (hr : ∀ b, Far b → Wn rule out K b f → Wn rule out K b row)
    (h : ∀ b, Far b → ∀ i, push b f i (Fresh.want rule f i (K i)) = f) : False := by
  rcases frozen_two (rule := rule) (out := out) (K := K) (b := (5, 0)) (b' := (6, 0)) (by decide) hn ha
    (h _ (Or.inl rfl)) (h _ (Or.inr rfl)) with hw | hw
  · exact H K _ (by decide) (hr _ (Or.inl rfl) hw)
  · exact H K _ (by decide) (hr _ (Or.inr rfl) hw)

omit H in
theorem conf_box {a c d : Node} {s t u : Option Node} (ha : Box 10 a) (hc : Box 10 c) (hd : Box 10 d) :
    ∀ i S, (![some ⟨a, s⟩, some ⟨c, t⟩, some ⟨d, u⟩] : Conf) i = some S → Box 10 S.head := by
  intro i S h
  fin_cases i <;> (cases h; assumption)

/-- While `m` is expanded toward `z`, the particle `z` does not leave. -/
theorem z_stuck (hK1 : K 1 = K 0 + 3) (e : Option (ZMod 6)) (he : e ≠ some 0)
    (hr : ∀ b, b ≠ (0, 0) → b ≠ (-1, 0) → b ≠ spot e →
      Wn rule out K b ![C (spot e), X (0, 0) (1, 0), C (1, 0)] → Wn rule out K b row) :
    (rule (Fresh.vw ![C (spot e), X (0, 0) (1, 0), C (1, 0)] 2 (K 2))).2 = .stay ∨
      ∃ d, (rule (Fresh.vw ![C (spot e), X (0, 0) (1, 0), C (1, 0)] 2 (K 2))).2 = .expand d ∧
        K 2 + d = 3 := by
  rcases act_cases (rule (Fresh.vw ![C (spot e), X (0, 0) (1, 0), C (1, 0)] 2 (K 2))).2 (K 2) 3 with
    h | ⟨d, hd, hne⟩
  · exact h
  exfalso
  obtain ⟨g, hg⟩ : ∃ g, K 2 + d = g := ⟨_, rfl⟩
  rw [hg] at hne
  have k0 : ∀ g : ZMod 6, Free ((1, 0) + dirVec g) ∨ g = 3 := by decide
  have k1 : ∀ e : Option (ZMod 6), ∀ g : ZMod 6, e ≠ some 0 → g ≠ 3 →
      (1, 0) + dirVec g ≠ (0, 0) ∧ (1, 0) + dirVec g ≠ (-1, 0) ∧ (1, 0) + dirVec g ≠ spot e := by
    decide +kernel
  have k2 : ∀ e : Option (ZMod 6), ∀ g : ZMod 6, e ≠ some 0 → g ≠ 3 →
      push ((1, 0) + dirVec g) ![C (spot e), X (0, 0) (1, 0), C (1, 0)] 2 (.toward ((1, 0) + dirVec g)) =
        ![C (spot e), X (0, 0) (1, 0), X (1, 0) ((1, 0) + dirVec g)] := by decide +kernel
  have k3 : ∀ e : Option (ZMod 6), ∀ g : ZMod 6, e ≠ some 0 → g ≠ 3 →
      push ((1, 0) + dirVec g) ![C (spot e), X (0, 0) (1, 0), X (1, 0) ((1, 0) + dirVec g)] 2 .stay =
        ![C (spot e), X (0, 0) (1, 0), none] := by decide +kernel
  have k4 : ∀ e : Option (ZMod 6), ∀ g : ZMod 6, e ≠ some 0 → g ≠ 3 →
      push ((1, 0) + dirVec g) ![C (spot e), X (0, 0) (1, 0), none] 1 .stay =
        ![C (spot e), C (1, 0), none] := by decide +kernel
  have k5 : ∀ e : Option (ZMod 6), ∀ g : ZMod 6, e ≠ some 0 → g ≠ 3 →
      (1, 0) + dirVec g + ((1, 0) + dirVec g) ≠ spot e + (1, 0) := by decide +kernel
  have k6 : ∀ e : Option (ZMod 6), e ≠ some 0 → Off ((1, 0) - spot e) ∧ Box 6 (spot e + (1, 0)) := by
    unfold Box; decide +kernel
  have k7 : ∀ g : ZMod 6, Box 4 ((1, 0) + dirVec g) := by unfold Box; decide
  obtain ⟨a1, a2, a3⟩ := k1 e g he hne
  refine H K ((1, 0) + dirVec g) ((k0 g).resolve_right hne) (hr _ a1 a2 a3 ?_)
  refine Wn.mv (i := 2) rfl (by unfold Box; decide) (mv_exp rfl (by unfold Box; decide) hd hg
    (k2 e g he hne)) ?_
  refine Wn.mv (i := 2) rfl (show Box 10 ((1, 0) : Node) by unfold Box; decide)
    (mv_con rfl (k3 e g he hne)) ?_
  refine Wn.mv (i := 1) rfl (by unfold Box; decide) (mv_con rfl (k4 e g he hne)) ?_
  rw [pr_zero_one]
  exact mirror (k7 g) (by decide) hK1 (k6 e he).2 (k5 e g he hne) (k6 e he).1 (Ne.symm a3)
    (ne_add_dirVec _ _)

/-- The same when `y` is blocked behind `m`. -/
theorem z_stuck' (hK1 : K 1 = K 0 + 3) (w : Node) (hw : w = (-1, 0) ∨ w = (-1, 1) ∨ w = (0, -1))
    (hr : ∀ b, b ≠ (0, 0) → b ≠ (-1, 0) → b ≠ w →
      Wn rule out K b ![X w (0, 0), X (0, 0) (1, 0), C (1, 0)] → Wn rule out K b row) :
    (rule (Fresh.vw ![X w (0, 0), X (0, 0) (1, 0), C (1, 0)] 2 (K 2))).2 = .stay ∨
      ∃ d, (rule (Fresh.vw ![X w (0, 0), X (0, 0) (1, 0), C (1, 0)] 2 (K 2))).2 = .expand d ∧
        K 2 + d = 3 := by
  rcases act_cases (rule (Fresh.vw ![X w (0, 0), X (0, 0) (1, 0), C (1, 0)] 2 (K 2))).2 (K 2) 3 with
    h | ⟨d, hd, hne⟩
  · exact h
  exfalso
  obtain ⟨g, hg⟩ : ∃ g, K 2 + d = g := ⟨_, rfl⟩
  rw [hg] at hne
  have k0 : ∀ g : ZMod 6, Free ((1, 0) + dirVec g) ∨ g = 3 := by decide
  have k1 : ∀ g : ZMod 6, g ≠ 3 →
      (1, 0) + dirVec g ≠ (0, 0) ∧ (1, 0) + dirVec g ≠ (-1, 0) ∧ (1, 0) + dirVec g ≠ w := by
    rcases hw with rfl | rfl | rfl <;> decide +kernel
  have k2 : ∀ g : ZMod 6, g ≠ 3 →
      push ((1, 0) + dirVec g) ![X w (0, 0), X (0, 0) (1, 0), C (1, 0)] 2 (.toward ((1, 0) + dirVec g)) =
        ![X w (0, 0), X (0, 0) (1, 0), X (1, 0) ((1, 0) + dirVec g)] := by
    clear hr hd; rcases hw with rfl | rfl | rfl <;> decide +kernel
  have k3 : ∀ g : ZMod 6, g ≠ 3 →
      push ((1, 0) + dirVec g) ![X w (0, 0), X (0, 0) (1, 0), X (1, 0) ((1, 0) + dirVec g)] 2 .stay =
        ![X w (0, 0), X (0, 0) (1, 0), none] := by
    clear hr hd; rcases hw with rfl | rfl | rfl <;> decide +kernel
  have k4 : ∀ g : ZMod 6, g ≠ 3 →
      push ((1, 0) + dirVec g) ![X w (0, 0), X (0, 0) (1, 0), none] 1 .stay =
        ![X w (0, 0), C (1, 0), none] := by
    clear hr hd; rcases hw with rfl | rfl | rfl <;> decide +kernel
  have k5 : ∀ g : ZMod 6, g ≠ 3 →
      push ((1, 0) + dirVec g) ![X w (0, 0), C (1, 0), none] 0 .stay =
        ![C (0, 0), C (1, 0), none] := by
    clear hr hd; rcases hw with rfl | rfl | rfl <;> decide +kernel
  have k7 : ∀ g : ZMod 6, Box 4 ((1, 0) + dirVec g) := by unfold Box; decide
  have k8 : Box 10 w := by rcases hw with rfl | rfl | rfl <;> (unfold Box; decide)
  obtain ⟨a1, a2, a3⟩ := k1 g hne
  refine H K ((1, 0) + dirVec g) ((k0 g).resolve_right hne) (hr _ a1 a2 a3 ?_)
  refine Wn.mv (i := 2) rfl (by unfold Box; decide) (mv_exp rfl (by unfold Box; decide) hd hg
    (k2 g hne)) ?_
  refine Wn.mv (i := 2) rfl (show Box 10 ((1, 0) : Node) by unfold Box; decide)
    (mv_con rfl (k3 g hne)) ?_
  refine Wn.mv (i := 1) rfl (by unfold Box; decide) (mv_con rfl (k4 g hne)) ?_
  refine Wn.mv (i := 0) rfl k8 (mv_con rfl (k5 g hne)) ?_
  rw [pr_zero_one]
  exact mirror (k7 g) (by decide) hK1 (by unfold Box; decide) (dirVec_odd _ 0 (0, 0)) (by decide)
    (Ne.symm a1) (ne_add_dirVec _ _)

omit H in
/-- `z` and `m` do not change the configuration, for a black hole far away. -/
theorem rest_zm {a : Silbot.Shape} {b : Node} (hb : Far b)
    (hz : (rule (Fresh.vw ![some a, X (0, 0) (1, 0), C (1, 0)] 2 (K 2))).2 = .stay ∨
      ∃ d, (rule (Fresh.vw ![some a, X (0, 0) (1, 0), C (1, 0)] 2 (K 2))).2 = .expand d ∧ K 2 + d = 3) :
    push b ![some a, X (0, 0) (1, 0), C (1, 0)] 1
      (Fresh.want rule ![some a, X (0, 0) (1, 0), C (1, 0)] 1 (K 1)) =
        ![some a, X (0, 0) (1, 0), C (1, 0)] ∧
    push b ![some a, X (0, 0) (1, 0), C (1, 0)] 2
      (Fresh.want rule ![some a, X (0, 0) (1, 0), C (1, 0)] 2 (K 2)) =
        ![some a, X (0, 0) (1, 0), C (1, 0)] := by
  have b1 : ((0, 0) : Node) ≠ b := by rcases hb with rfl | rfl <;> decide
  have b2 : ((1, 0) : Node) ≠ b := by rcases hb with rfl | rfl <;> decide
  refine ⟨mv_con rfl ?_, ?_⟩
  · have e : Fresh.mv ![some a, X (0, 0) (1, 0), C (1, 0)] ⟨(0, 0), some (1, 0)⟩ .stay =
        ⟨(0, 0), some (1, 0)⟩ := by
      have : Occ ![some a, X (0, 0) (1, 0), C (1, 0)] (1, 0) := ⟨2, rfl⟩
      simp only [Fresh.mv, this, ite_true]
    rw [push_alive rfl e b1]
    funext x; fin_cases x <;> rfl
  · rcases hz with h | ⟨d, h, hd⟩
    · refine mv_st rfl h ?_
      rw [push_alive (N := ⟨(1, 0), none⟩) rfl rfl b2]
      funext x; fin_cases x <;> rfl
    · refine mv_exp rfl (by unfold Box; decide) h hd ?_
      have e : Fresh.mv ![some a, X (0, 0) (1, 0), C (1, 0)] ⟨(1, 0), none⟩
          (.toward ((1, 0) + dirVec 3)) = ⟨(1, 0), none⟩ := by
        have : Edg ![some a, X (0, 0) (1, 0), C (1, 0)] (1, 0) ((1, 0) + dirVec 3) :=
          ⟨1, Or.inr rfl⟩
        simp only [Fresh.mv, this, not_true_eq_false, and_false, ite_false]
      rw [push_alive rfl e b2]
      funext x; fin_cases x <;> rfl

/-- `y` does not get blocked behind `m`. -/
theorem y_free (hK1 : K 1 = K 0 + 3) (w : Node) (hw : w = (-1, 0) ∨ w = (-1, 1) ∨ w = (0, -1))
    (hr : ∀ b, b ≠ (0, 0) → b ≠ (-1, 0) → b ≠ w →
      Wn rule out K b ![X w (0, 0), X (0, 0) (1, 0), C (1, 0)] → Wn rule out K b row) : False := by
  have hz := z_stuck' H hK1 w hw hr
  refine no_rest H (K := K) (conf_box (by rcases hw with rfl | rfl | rfl <;> (unfold Box; decide))
    (by unfold Box; decide) (by unfold Box; decide)) (by simp) (fun b hb => hr b ?_ ?_ ?_) fun b hb i => ?_
  · rcases hb with rfl | rfl <;> decide
  · rcases hb with rfl | rfl <;> decide
  · rcases hb with rfl | rfl <;> rcases hw with rfl | rfl | rfl <;> decide
  · obtain ⟨h1, h2⟩ := rest_zm (rule := rule) (K := K) hb hz
    fin_cases i
    · refine mv_con rfl ?_
      clear hr hz h1 h2
      rcases hb with rfl | rfl <;> rcases hw with rfl | rfl | rfl <;> decide +kernel
    · exact h1
    · exact h2

/-- If `y` dies at `t` while `m` is expanded toward `z`, then `z` does not leave, and names `t`. -/
theorem names (hK1 : K 1 = K 2 + 3) {w t : Node} (hw : Box 10 w) (hwt : w ≠ t) (ht : Free t)
    (htb : Box 4 t)
    (hr : Wn rule out K t ![X w t, X (0, 0) (1, 0), C (1, 0)] → Wn rule out K t row) :
    (((rule (Fresh.vw (pr 2 1 (C (1, 0)) (X (0, 0) (1, 0))) 2 (K 2))).2 = .stay ∨
      ∃ d, (rule (Fresh.vw (pr 2 1 (C (1, 0)) (X (0, 0) (1, 0))) 2 (K 2))).2 = .expand d ∧ K 2 + d = 3) ∧
      ((out (Fresh.vw (pr 2 1 (C (1, 0)) (X (0, 0) (1, 0))) 2 (K 2))).Nonempty ∧
        ∀ l ∈ out (Fresh.vw (pr 2 1 (C (1, 0)) (X (0, 0) (1, 0))) 2 (K 2)), t = (1, 0) + disp (K 2) l)) ∨
    ∃ d, (rule (Fresh.vw (pr 2 1 (C (1, 0)) (X (0, 0) (1, 0))) 2 (K 2))).2 = .expand d ∧ K 2 + d ≠ 3 ∧
      t = (1, 0) + dirVec (K 2 + d) := by
  obtain ⟨h0, h1, h2, h3⟩ := ht
  have e0 : ((1, 0) : Node) + dirVec 3 = (0, 0) := by decide
  have h := push_or (rule := rule) (out := out) (K := K) (b := t) htb (i := 2) (j := 1) (by decide) hK1
    (p := (1, 0)) (by unfold Box; decide) (e := 3) (Ne.symm h3) (by rw [e0]; exact Ne.symm h2)
  rw [e0] at h
  refine h fun hw' => H K t ⟨h0, h1, h2, h3⟩ (hr (Wn.mv (i := 0) rfl hw (mv_con rfl ?_)
    (by rw [pr_comm (by decide : (2 : Fin 3) ≠ 1), ← pr_one_two] at hw'; exact hw')))
  have e : Fresh.mv ![X w t, X (0, 0) (1, 0), C (1, 0)] ⟨w, some t⟩ .stay = ⟨t, none⟩ := by
    have : ¬ Occ ![X w t, X (0, 0) (1, 0), C (1, 0)] t := by
      rintro ⟨x, hx⟩
      fin_cases x
      · exact hwt (by simpa using hx)
      · exact h2 (by simpa using hx.symm)
      · exact h3 (by simpa using hx.symm)
    simp only [Fresh.mv, this, ite_false]
  rw [push_dead rfl e rfl]
  funext x; fin_cases x <;> rfl

/-- **Case I**: with some rotation the middle particle first expands toward `z`. -/
theorem case_one (r d : ZMod 6) (hd : (rule (Fresh.vw row 1 r)).2 = .expand d) (h0 : r + d = 0) :
    False := by
  obtain ⟨K, hK⟩ : ∃ K : Fin 3 → ZMod 6, K = ![r + 3, r, r + 3] := ⟨_, rfl⟩
  have kk1 : K 1 = r := by rw [hK]; rfl
  have hK1 : K 1 = K 0 + 3 := by
    have : K 0 = K 1 + 3 := by rw [hK]; rfl
    exact opp_symm this
  have hK2 : K 1 = K 2 + 3 := by
    have : K 2 = K 1 + 3 := by rw [hK]; rfl
    exact opp_symm this
  clear hK
  -- `m` expands toward `z`
  have r1 : ∀ b, b ≠ (0, 0) → Wn rule out K b ![C (-1, 0), X (0, 0) (1, 0), C (1, 0)] →
      Wn rule out K b row := by
    intro b hb
    refine Wn.mv (i := 1) rfl (by unfold Box; decide)
      (mv_exp (g := 0) rfl (by unfold Box; decide) (d := d) (by rw [kk1]; exact hd)
        (by rw [kk1]; exact h0) ?_)
    have e : Fresh.mv row ⟨(0, 0), none⟩ (.toward ((0, 0) + dirVec 0)) = ⟨(0, 0), some (1, 0)⟩ := by
      decide +kernel
    rw [push_alive rfl e (Ne.symm hb)]
    funext x; fin_cases x <;> rfl
  have z1 := z_stuck H hK1 none (by simp) (fun b h _ _ => r1 b h)
  change (rule (Fresh.vw ![C (-1, 0), X (0, 0) (1, 0), C (1, 0)] 2 (K 2))).2 = .stay ∨ ∃ d,
    (rule (Fresh.vw ![C (-1, 0), X (0, 0) (1, 0), C (1, 0)] 2 (K 2))).2 = .expand d ∧ K 2 + d = 3 at z1
  have hfar : ∀ b, Far b → b ≠ (0, 0) ∧ b ≠ (-1, 0) := by rintro b (rfl | rfl) <;> decide
  rcases ha : (rule (Fresh.vw ![C (-1, 0), X (0, 0) (1, 0), C (1, 0)] 0 (K 0))).2 with _ | d
  · refine no_rest H (K := K) (conf_box (by unfold Box; decide) (by unfold Box; decide)
      (by unfold Box; decide)) (by simp) (fun b hb => r1 b (hfar b hb).1) fun b hb i => ?_
    obtain ⟨h1, h2⟩ := rest_zm (rule := rule) (K := K) hb z1
    fin_cases i
    · exact mv_st rfl ha (by clear h1 h2; rcases hb with rfl | rfl <;> decide +kernel)
    · exact h1
    · exact h2
  -- `y` expands toward `w`
  obtain ⟨g, hg⟩ : ∃ g, K 0 + d = g := ⟨_, rfl⟩
  have m1 : ∀ b, b ≠ (-1, 0) → push b ![C (-1, 0), X (0, 0) (1, 0), C (1, 0)] 0
      (Fresh.want rule ![C (-1, 0), X (0, 0) (1, 0), C (1, 0)] 0 (K 0)) =
      ![X (-1, 0) ((-1, 0) + dirVec g), X (0, 0) (1, 0), C (1, 0)] := by
    intro b hb
    refine mv_exp rfl (by unfold Box; decide) ha hg ?_
    have e : ∀ g, Fresh.mv ![C (-1, 0), X (0, 0) (1, 0), C (1, 0)] ⟨(-1, 0), none⟩
        (.toward ((-1, 0) + dirVec g)) = ⟨(-1, 0), some ((-1, 0) + dirVec g)⟩ := by decide +kernel
    rw [push_alive rfl (e g) (Ne.symm hb)]
    funext x; fin_cases x <;> rfl
  have r2 : ∀ b, b ≠ (0, 0) → b ≠ (-1, 0) →
      Wn rule out K b ![X (-1, 0) ((-1, 0) + dirVec g), X (0, 0) (1, 0), C (1, 0)] →
      Wn rule out K b row := fun b b0 b1 h =>
    r1 b b0 (Wn.mv (i := 0) rfl (by unfold Box; decide) (m1 b b1) h)
  by_cases hg0 : g = 0
  · subst hg0
    exact y_free H hK1 (-1, 0) (Or.inl rfl) (fun b b0 b1 _ => r2 b b0 b1)
  have hwF : Free ((-1, 0) + dirVec g) := by
    have : ∀ g : ZMod 6, g ≠ 0 → Free ((-1, 0) + dirVec g) := by decide
    exact this g hg0
  have hwB : ∀ g : ZMod 6, Box 4 ((-1, 0) + dirVec g) := by unfold Box; decide
  have n1 := names H hK2 (w := (-1, 0)) (by unfold Box; decide) (ne_add_dirVec _ _) hwF (hwB g)
    (r2 _ hwF.2.2.1 hwF.2.1)
  -- `w` is no neighbour of `z`
  have hnn : ∀ g x : ZMod 6, g ≠ 0 → (-1, 0) + dirVec g ≠ (1, 0) + dirVec x := by decide
  obtain ⟨st, n1⟩ := n1.resolve_right (by rintro ⟨x, -, -, h⟩; exact hnn g _ hg0 h)
  -- `y` enters `w`
  obtain ⟨w, hw⟩ : ∃ w, w = (-1, 0) + dirVec g := ⟨_, rfl⟩
  have hws : w = spot (some g) := hw
  rw [← hw] at hwF n1 m1 r2
  have m2 : ∀ b, b ≠ w → push b ![X (-1, 0) w, X (0, 0) (1, 0), C (1, 0)] 0
      (Fresh.want rule ![X (-1, 0) w, X (0, 0) (1, 0), C (1, 0)] 0 (K 0)) =
      ![C w, X (0, 0) (1, 0), C (1, 0)] := by
    intro b hb
    refine mv_con rfl ?_
    have e : Fresh.mv ![X (-1, 0) w, X (0, 0) (1, 0), C (1, 0)] ⟨(-1, 0), some w⟩ .stay = ⟨w, none⟩ := by
      have : ¬ Occ ![X (-1, 0) w, X (0, 0) (1, 0), C (1, 0)] w := by
        rintro ⟨x, hx⟩
        fin_cases x
        · exact hwF.2.1 (by simpa using hx.symm)
        · exact hwF.2.2.1 (by simpa using hx.symm)
        · exact hwF.2.2.2 (by simpa using hx.symm)
      simp only [Fresh.mv, this, ite_false]
    rw [push_alive rfl e (Ne.symm hb)]
    funext x; fin_cases x <;> rfl
  have r3 : ∀ b, b ≠ (0, 0) → b ≠ (-1, 0) → b ≠ w →
      Wn rule out K b ![C w, X (0, 0) (1, 0), C (1, 0)] → Wn rule out K b row := fun b b0 b1 b2 h =>
    r2 b b0 b1 (Wn.mv (i := 0) rfl (show Box 10 ((-1, 0) : Node) by unfold Box; decide) (m2 b b2) h)
  have z2 := z_stuck H hK1 (some g) (by simpa using hg0) (by rw [← hws]; exact r3)
  rw [← hws] at z2
  have hwfar : ∀ b, Far b → b ≠ (0, 0) ∧ b ≠ (-1, 0) ∧ b ≠ w := by
    have : ∀ g : ZMod 6, (5, 0) ≠ (-1, 0) + dirVec g ∧ (6, 0) ≠ (-1, 0) + dirVec g := by decide
    rintro b (rfl | rfl)
    · exact ⟨by decide, by decide, by rw [hw]; exact (this g).1⟩
    · exact ⟨by decide, by decide, by rw [hw]; exact (this g).2⟩
  have hw4 : Box 4 w := by rw [hw]; exact hwB g
  have hw10 : Box 10 w := hw4.mono (by norm_num)
  rcases hc : (rule (Fresh.vw ![C w, X (0, 0) (1, 0), C (1, 0)] 0 (K 0))).2 with _ | a
  · refine no_rest H (K := K) (conf_box hw10 (by unfold Box; decide) (by unfold Box; decide)) (by simp)
      (fun b hb => r3 b (hwfar b hb).1 (hwfar b hb).2.1 (hwfar b hb).2.2) fun b hb i => ?_
    obtain ⟨h1, h2⟩ := rest_zm (rule := rule) (K := K) hb z2
    fin_cases i
    · refine mv_st rfl hc ?_
      change push b ![C w, X (0, 0) (1, 0), C (1, 0)] 0 .stay = ![C w, X (0, 0) (1, 0), C (1, 0)]
      rw [push_alive (N := ⟨w, none⟩) rfl rfl (Ne.symm (hwfar b hb).2.2)]
      funext x; fin_cases x <;> rfl
    · exact h1
    · exact h2
  -- `y` expands from `w` toward `t`
  obtain ⟨g', hg'⟩ : ∃ g', K 0 + a = g' := ⟨_, rfl⟩
  have m3 : ∀ b, b ≠ w → push b ![C w, X (0, 0) (1, 0), C (1, 0)] 0
      (Fresh.want rule ![C w, X (0, 0) (1, 0), C (1, 0)] 0 (K 0)) =
      ![X w (w + dirVec g'), X (0, 0) (1, 0), C (1, 0)] := by
    intro b hb
    refine mv_exp rfl hw10 hc hg' ?_
    have e : ∀ g g' : ZMod 6, g ≠ 0 → Fresh.mv ![C ((-1, 0) + dirVec g), X (0, 0) (1, 0), C (1, 0)]
        ⟨(-1, 0) + dirVec g, none⟩ (.toward ((-1, 0) + dirVec g + dirVec g')) =
        ⟨(-1, 0) + dirVec g, some ((-1, 0) + dirVec g + dirVec g')⟩ := by decide +kernel
    have e := e g g' hg0
    rw [← hw] at e
    rw [push_alive rfl e (Ne.symm hb)]
    funext x; fin_cases x <;> rfl
  have r4 : ∀ b, b ≠ (0, 0) → b ≠ (-1, 0) → b ≠ w →
      Wn rule out K b ![X w (w + dirVec g'), X (0, 0) (1, 0), C (1, 0)] →
      Wn rule out K b row := fun b b0 b1 b2 h =>
    r3 b b0 b1 b2 (Wn.mv (i := 0) rfl hw10 (m3 b b2) h)
  by_cases ht0 : w + dirVec g' = (0, 0)
  · rw [ht0] at r4
    refine y_free H hK1 w (Or.inr ?_) r4
    have : ∀ g g' : ZMod 6, g ≠ 0 → (-1, 0) + dirVec g + dirVec g' = (0, 0) →
        (-1, 0) + dirVec g = (-1, 1) ∨ (-1, 0) + dirVec g = (0, -1) := by decide +kernel
    rw [hw] at ht0 ⊢
    exact this g g' hg0 ht0
  by_cases ht1 : w + dirVec g' = (-1, 0)
  · -- `y` oscillates between `(-1,0)` and `w`
    rw [ht1] at m3
    have hb : Far (5, 0) := Or.inl rfl
    obtain ⟨b0, b1, b2⟩ := hwfar _ hb
    have m4 : push (5, 0) ![X w (-1, 0), X (0, 0) (1, 0), C (1, 0)] 0
        (Fresh.want rule ![X w (-1, 0), X (0, 0) (1, 0), C (1, 0)] 0 (K 0)) =
        ![C (-1, 0), X (0, 0) (1, 0), C (1, 0)] := by
      refine mv_con rfl ?_
      have e : Fresh.mv ![X w (-1, 0), X (0, 0) (1, 0), C (1, 0)] ⟨w, some (-1, 0)⟩ .stay =
          ⟨(-1, 0), none⟩ := by
        have : ¬ Occ ![X w (-1, 0), X (0, 0) (1, 0), C (1, 0)] (-1, 0) := by
          rintro ⟨x, hx⟩
          fin_cases x
          · exact hwF.2.1 (by simpa using hx)
          · simp at hx
          · simp at hx
        simp only [Fresh.mv, this, ite_false]
      rw [push_alive rfl e (Ne.symm b1)]
      funext x; fin_cases x <;> rfl
    obtain ⟨h1, h2⟩ := rest_zm (rule := rule) (K := K) hb z1
    refine H K (5, 0) (by decide) (r1 _ b0 ⟨field, big_field, ?_⟩)
    have ap0 : ∀ (f : Conf) (i : Fin 3) (S : Silbot.Shape), f i = some S → Box 10 S.head →
        ap rule field K (5, 0) f (.one i) = push (5, 0) f i (Fresh.want rule f i (K i)) :=
      fun f i S hS hS' => ap_big big_field _ hS hS'
    have q1 := (ap0 _ 1 _ rfl (by unfold Box; decide)).trans h1
    have q2 := (ap0 _ 2 _ rfl (by unfold Box; decide)).trans h2
    have q3 := (ap0 _ 0 _ rfl (by unfold Box; decide)).trans (m1 _ b1)
    have q4 := (ap0 _ 0 _ rfl (show Box 10 ((-1, 0) : Node) by unfold Box; decide)).trans (m2 _ b2)
    have q5 := (ap0 _ 0 _ rfl hw10).trans (m3 _ b2)
    have q6 := (ap0 _ 0 _ rfl hw10).trans m4
    refine win_of_trap (fun f => f = ![C (-1, 0), X (0, 0) (1, 0), C (1, 0)]) ?_ rfl
    rintro f rfl
    refine ⟨[.one 1, .one 2, .one 0], [.one 0, .one 0, .one 0], ?_,
      fun i _ => ⟨.one i, by fin_cases i <;> simp, rfl⟩, Or.inr fun h => ?_⟩
    · simp only [rn, List.cons_append, List.nil_append, List.foldl, q1, q2, q3, q4, q5, q6]
    · simp only [rn, List.foldl, q1, q2, q3] at h
      have := congrFun h 0
      simp at this
  · -- a second new node: `z` would have to name both
    have htF : ∀ g g' : ZMod 6, g ≠ 0 → (-1, 0) + dirVec g + dirVec g' ≠ (0, 0) →
        (-1, 0) + dirVec g + dirVec g' ≠ (-1, 0) → (-1, 0) + dirVec g + dirVec g' ≠ (1, 0) ∧
        (-1, 0) + dirVec g + dirVec g' ∈ (Finset.Icc (-3 : ℤ) 3 ×ˢ Finset.Icc (-3 : ℤ) 3) := by
      decide +kernel
    have hwt : w ≠ w + dirVec g' := ne_add_dirVec _ _
    have h1 := htF g g' hg0 (by rw [← hw]; exact ht0) (by rw [← hw]; exact ht1)
    rw [← hw, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at h1
    have htB : Box 4 (w + dirVec g') := by
      obtain ⟨-, h2, h3⟩ := h1
      exact ⟨⟨by omega, by omega⟩, by omega, by omega⟩
    have n2 := names H hK2 hw10 hwt ⟨htB.mono (by norm_num), ht1, ht0, h1.1⟩ htB
      (r4 _ ht0 ht1 (Ne.symm hwt))
    rcases n2 with ⟨-, -, n2⟩ | ⟨x, hx, hx', -⟩
    · obtain ⟨⟨l, hl⟩, n1⟩ := n1
      exact hwt ((n1 l hl).trans (n2 l hl).symm)
    · rcases st with h | ⟨y, h, hy⟩
      · rw [h] at hx; cases hx
      · rw [h] at hx; cases hx; exact hx' hy

/-- The middle particle does not leave sideways. -/
theorem m_side (r d : ZMod 6) (hd : (rule (Fresh.vw row 1 r)).2 = .expand d) (h0 : r + d ≠ 0)
    (h3 : r + d ≠ 3) : False := by
  obtain ⟨g, hg⟩ : ∃ g, r + d = g := ⟨_, rfl⟩
  rw [hg] at h0 h3
  have k : ∀ g : ZMod 6, g ≠ 0 → g ≠ 3 → Free ((0, 0) + dirVec g) ∧
      push ((0, 0) + dirVec g) row 1 (.toward ((0, 0) + dirVec g)) =
        ![C (-1, 0), X (0, 0) ((0, 0) + dirVec g), C (1, 0)] ∧
      push ((0, 0) + dirVec g) ![C (-1, 0), X (0, 0) ((0, 0) + dirVec g), C (1, 0)] 1 .stay =
        ![C (-1, 0), none, C (1, 0)] ∧
      (0, 0) + dirVec g + ((0, 0) + dirVec g) ≠ (-1, 0) + (1, 0) := by decide +kernel
  have k7 : ∀ g : ZMod 6, Box 4 ((0, 0) + dirVec g) := by unfold Box; decide
  obtain ⟨a1, a2, a3, a4⟩ := k g h0 h3
  refine H ![3, r, 0] _ a1 ?_
  refine Wn.mv (i := 1) rfl (by unfold Box; decide) (mv_exp rfl (by unfold Box; decide) hd hg a2) ?_
  refine Wn.mv (i := 1) rfl (show Box 10 ((0, 0) : Node) by unfold Box; decide) (mv_con rfl a3) ?_
  rw [pr_zero_two]
  exact mirror (k7 g) (by decide) (show (0 : ZMod 6) = 3 + 3 by decide) (by unfold Box; decide) a4 (by decide) (Ne.symm a1.2.1)
    (Ne.symm a1.2.2.2)

omit H in
theorem push_views : Fresh.vw (pr 2 0 (C (0, 0)) (X (-1, 0) (0, 0))) 2 3 =
    Fresh.vw (pr 0 2 (C (0, 0)) (X (1, 0) (0, 0))) 0 0 := by
  unfold Fresh.vw look
  rw [View.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

omit H in
/-- The two ends are expanded toward `(0,0)` and the middle is dead: the adversary wins, because the two
ends have the same view there. -/
theorem ends (hK0 : K 0 = 0) (hK2 : K 2 = 3) {b : Node} (hbb : Box 4 b) (hb : Free b)
    (h0 : ¬ Wn rule out K b (pr 0 2 (C (0, 0)) (X (1, 0) (0, 0))))
    (h2 : ¬ Wn rule out K b (pr 2 0 (C (0, 0)) (X (-1, 0) (0, 0)))) : False := by
  have e0 : ((0, 0) : Node) + dirVec 0 = (1, 0) := by decide
  have e3 : ((0, 0) : Node) + dirVec 3 = (-1, 0) := by decide
  have h3 : (3 : ZMod 6) = 0 + 3 := by decide
  have q0 := push_or (rule := rule) (out := out) (K := K) hbb (i := 0) (j := 2)
    (by decide) (by rw [hK0, hK2]; exact h3) (p := (0, 0)) (by unfold Box; decide) (e := 0)
    (Ne.symm hb.2.2.1) (by rw [e0]; exact Ne.symm hb.2.2.2) (by rw [e0]; exact h0)
  have q2 := push_or (rule := rule) (out := out) (K := K) hbb (i := 2) (j := 0)
    (by decide) (by rw [hK0, hK2]; decide) (p := (0, 0)) (by unfold Box; decide) (e := 3)
    (Ne.symm hb.2.2.1) (by rw [e3]; exact Ne.symm hb.2.1) (by rw [e3]; exact h2)
  rw [e0, hK0] at q0
  rw [e3, hK2, push_views] at q2
  have neg : ∀ v : Node, b = (0, 0) + v → b = (0, 0) + -v → False := by
    intro v h1 h2
    refine hb.2.2.1 ?_
    rw [Prod.ext_iff] at h1 h2 ⊢
    simp only [Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg] at h1 h2 ⊢
    exact ⟨by omega, by omega⟩
  rcases q0 with ⟨s0, ⟨l, hl⟩, n0⟩ | ⟨x, hx, hx0, n0⟩ <;> rcases q2 with ⟨s2, -, n2⟩ | ⟨y, hy, hy0, n2⟩
  · have e2 := n2 l hl
    rw [h3, disp_opp] at e2
    exact neg _ (n0 l hl) e2
  · rcases s0 with h | ⟨x, h, hx⟩
    · rw [h] at hy; cases hy
    · rw [h] at hy; cases hy
      exact hy0 (by simpa using hx)
  · rcases s2 with h | ⟨y, h, hy⟩
    · rw [h] at hx; cases hx
    · rw [h] at hx; cases hx
      exact hx0 (by simpa using hy)
  · rw [hx] at hy; cases hy
    rw [h3, dirVec_opp] at n2
    exact neg _ n0 n2

/-- **Case II**: the middle particle stays, with every rotation. -/
theorem case_two (hm : ∀ r, (rule (Fresh.vw row 1 r)).2 = .stay) : False := by
  have ap2 := row_mirror
  rcases act_cases (rule (Fresh.vw row 0 0)).2 0 0 with (h | ⟨d, h, hd⟩) | ⟨g, h, hg⟩
  · -- everybody stays
    refine no_rest H (K := ![0, 0, 3]) (conf_box (by unfold Box; decide) (by unfold Box; decide)
      (by unfold Box; decide)) (by simp) (fun _ _ h => h) fun b hb i => ?_
    fin_cases i
    · exact mv_st rfl h (by rcases hb with rfl | rfl <;> decide +kernel)
    · exact mv_st rfl (hm 0) (by rcases hb with rfl | rfl <;> decide +kernel)
    · exact mv_st rfl (by show (rule (Fresh.vw row 2 3)).2 = _; rw [ap2]; exact h)
        (by rcases hb with rfl | rfl <;> decide +kernel)
  · -- both ends expand toward the middle
    obtain rfl : d = 0 := by simpa using hd
    have h' : (rule (Fresh.vw row 2 3)).2 = .expand 0 := by rw [ap2]; exact h
    have r1 : ∀ b, b ≠ (-1, 0) ∧ b ≠ (1, 0) →
        Wn rule out ![0, 0, 3] b ![X (-1, 0) (0, 0), C (0, 0), X (1, 0) (0, 0)] →
        Wn rule out ![0, 0, 3] b row := by
      rintro b hb ⟨A, hA, hw⟩
      refine ⟨A, hA, WinC.cons (.two 0 2 (by decide)) ?_⟩
      have e : ap rule A ![0, 0, 3] b row (.two 0 2 (by decide)) =
          ![X (-1, 0) (0, 0), C (0, 0), X (1, 0) (0, 0)] := by
        simp only [ap]
        rw [wf_big hA (f := row) (i := 0) rfl (by unfold Box; decide),
          wf_big hA (f := row) (i := 2) rfl (by unfold Box; decide)]
        have w0 : Fresh.want rule row 0 ((![0, 0, 3] : Fin 3 → ZMod 6) 0) = .toward (0, 0) :=
          (want_out (p := (-1, 0)) rfl h (by unfold Box; decide)).trans (by decide)
        have w2 : Fresh.want rule row 2 ((![0, 0, 3] : Fin 3 → ZMod 6) 2) = .toward (0, 0) :=
          (want_out (p := (1, 0)) rfl h' (by unfold Box; decide)).trans (by decide)
        rw [w0, w2]
        have e1 : push b row 0 (.toward (0, 0)) = ![X (-1, 0) (0, 0), C (0, 0), C (1, 0)] := by
          have e : Fresh.mv row ⟨(-1, 0), none⟩ (.toward (0, 0)) = ⟨(-1, 0), some (0, 0)⟩ := by
            decide +kernel
          rw [push_alive rfl e (Ne.symm hb.1)]
          funext x; fin_cases x <;> rfl
        rw [e1]
        have e : Fresh.mv ![X (-1, 0) (0, 0), C (0, 0), C (1, 0)] ⟨(1, 0), none⟩ (.toward (0, 0)) =
            ⟨(1, 0), some (0, 0)⟩ := by decide +kernel
        rw [push_alive rfl e (Ne.symm hb.2)]
        funext x; fin_cases x <;> rfl
      rw [e]; exact hw
    have frozen : (∀ b, Far b → push b ![X (-1, 0) (0, 0), C (0, 0), X (1, 0) (0, 0)] 1
        (Fresh.want rule ![X (-1, 0) (0, 0), C (0, 0), X (1, 0) (0, 0)] 1
          ((![0, 0, 3] : Fin 3 → ZMod 6) 1)) = ![X (-1, 0) (0, 0), C (0, 0), X (1, 0) (0, 0)]) → False := by
      intro h1
      refine no_rest H (K := ![0, 0, 3]) (conf_box (by unfold Box; decide) (by unfold Box; decide)
        (by unfold Box; decide)) (by simp) (fun b hb => r1 b ?_) fun b hb i => ?_
      · rcases hb with rfl | rfl <;> decide
      · fin_cases i
        · exact mv_con rfl (by rcases hb with rfl | rfl <;> decide +kernel)
        · exact h1 b hb
        · exact mv_con rfl (by rcases hb with rfl | rfl <;> decide +kernel)
    rcases hr : (rule (Fresh.vw ![X (-1, 0) (0, 0), C (0, 0), X (1, 0) (0, 0)] 1 0)).2 with _ | g
    · exact frozen fun b hb => mv_st rfl hr (by rcases hb with rfl | rfl <;> decide +kernel)
    by_cases hg : g = 0 ∨ g = 3
    · refine frozen fun b hb => mv_exp (g := g) rfl (by unfold Box; decide) hr (zero_add g) ?_
      clear hr; rcases hb with rfl | rfl <;> rcases hg with rfl | rfl <;> decide +kernel
    rw [not_or] at hg
    -- the middle dies at `b`; the ends are both expanded toward `(0,0)`
    have k : ∀ g : ZMod 6, g ≠ 0 ∧ g ≠ 3 → Free ((0, 0) + dirVec g) ∧
        push ((0, 0) + dirVec g) ![X (-1, 0) (0, 0), C (0, 0), X (1, 0) (0, 0)] 1
          (.toward ((0, 0) + dirVec g)) =
          ![X (-1, 0) (0, 0), X (0, 0) ((0, 0) + dirVec g), X (1, 0) (0, 0)] ∧
        push ((0, 0) + dirVec g) ![X (-1, 0) (0, 0), X (0, 0) ((0, 0) + dirVec g), X (1, 0) (0, 0)] 1
          .stay = ![X (-1, 0) (0, 0), none, X (1, 0) (0, 0)] ∧
        push ((0, 0) + dirVec g) ![X (-1, 0) (0, 0), none, X (1, 0) (0, 0)] 0 .stay =
          ![C (0, 0), none, X (1, 0) (0, 0)] ∧
        push ((0, 0) + dirVec g) ![X (-1, 0) (0, 0), none, X (1, 0) (0, 0)] 2 .stay =
          ![X (-1, 0) (0, 0), none, C (0, 0)] := by decide +kernel
    have k7 : ∀ g : ZMod 6, Box 4 ((0, 0) + dirVec g) := by unfold Box; decide
    obtain ⟨a1, a2, a3, a4, a5⟩ := k g hg
    have dead : ¬ Wn rule out ![0, 0, 3] ((0, 0) + dirVec g)
        ![X (-1, 0) (0, 0), none, X (1, 0) (0, 0)] := fun hw =>
      H _ _ a1 (r1 _ ⟨a1.2.1, a1.2.2.2⟩ (Wn.mv (i := 1) rfl (by unfold Box; decide)
        (mv_exp rfl (by unfold Box; decide) hr (zero_add g) a2)
        (Wn.mv (i := 1) rfl (show Box 10 ((0, 0) : Node) by unfold Box; decide) (mv_con rfl a3) hw)))
    exact ends (rule := rule) (out := out) (K := ![0, 0, 3]) rfl rfl (k7 g) a1
      (fun hw => dead (Wn.mv (i := 0) rfl (by unfold Box; decide) (mv_con rfl a4)
        (by rw [pr_zero_two]; exact hw)))
      (fun hw => dead (Wn.mv (i := 2) rfl (by unfold Box; decide) (mv_con rfl a5)
        (by rw [pr_zero_two, pr_comm (by decide)]; exact hw)))
  · -- an end leaves: it dies, and the other two are neighbours in opposite frames
    rw [zero_add] at hg
    have k : ∀ g : ZMod 6, g ≠ 0 → Free ((-1, 0) + dirVec g) ∧
        push ((-1, 0) + dirVec g) row 0 (.toward ((-1, 0) + dirVec g)) =
          ![X (-1, 0) ((-1, 0) + dirVec g), C (0, 0), C (1, 0)] ∧
        push ((-1, 0) + dirVec g) ![X (-1, 0) ((-1, 0) + dirVec g), C (0, 0), C (1, 0)] 0 .stay =
          ![none, C (0, 0), C (1, 0)] := by decide +kernel
    have k7 : ∀ g : ZMod 6, Box 4 ((-1, 0) + dirVec g) := by unfold Box; decide
    obtain ⟨a1, a2, a3⟩ := k g hg
    refine H ![0, 0, 3] _ a1 ?_
    refine Wn.mv (i := 0) rfl (by unfold Box; decide) (mv_exp rfl (by unfold Box; decide) h
      (zero_add g) a2) ?_
    refine Wn.mv (i := 0) rfl (show Box 10 ((-1, 0) : Node) by unfold Box; decide) (mv_con rfl a3) ?_
    rw [pr_one_two]
    exact mirror (k7 g) (by decide) (by decide) (by unfold Box; decide) (dirVec_odd _ 0 (0, 0))
      (by decide) (Ne.symm a1.2.2.1) (Ne.symm a1.2.2.2)

end Row

/-- **Every one-colour algorithm loses from the straight start**, with rotations fixed for the run, for
some rotations, some black hole and some large area. -/
theorem exists_loss (rule : View 1 → Option (Fin 1) × Silbot.Action)
    (out : View 1 → Finset (List (ZMod 6))) : ∃ K b, Free b ∧ Wn rule out K b row := by
  by_contra hcon
  have H : ∀ K b, Free b → ¬ Wn rule out K b row := fun K b hb hw => hcon ⟨K, b, hb, hw⟩
  by_cases hm : ∀ r, (rule (Fresh.vw row 1 r)).2 = .stay
  · exact case_two H hm
  push Not at hm
  obtain ⟨r, hr⟩ := hm
  rcases hd : (rule (Fresh.vw row 1 r)).2 with _ | d
  · exact hr hd
  by_cases h0 : r + d = 0
  · exact case_one H r d hd h0
  by_cases h3 : r + d = 3
  · -- the view of the middle is the same after a half-turn
    have hv : ∀ r : ZMod 6, Fresh.vw row 1 (r + 3) = Fresh.vw row 1 r := by
      intro r
      have h := look_rot field (0 : Node) 0 2 (f := row) (by
        intro x y S T hx hy e
        fin_cases x <;> fin_cases y <;> first | rfl | (cases hx; cases hy; simp at e)) (x := 1)
        (S := ⟨(0, 0), none⟩) rfl r (by decide) (by decide +kernel)
      have e : rc 0 0 2 row = row := by decide +kernel
      rw [e] at h
      exact h
    refine case_one H (r + 3) d (by rw [hv]; exact hd) ?_
    rw [add_right_comm, h3]; decide
  · exact m_side H r d hd h0 h3

end OneColourFixedOpp

/-- **[DiLuna2026Proximity], Theorem 3 (p. 5), with rotations fixed for the run**: for every algorithm
with one colour there is an admitted instance on which it does not identify the black hole, although
the particles share a common chirality. -/
theorem oneColourFixed_thm3 : thm3 := by
  rintro ⟨extra, rule, out⟩ hP
  obtain rfl : extra = 0 := by simpa [Algo.colours] using hP
  obtain ⟨K, b, hb, A, hA, hw⟩ := OneColourFixedOpp.exists_loss rule out
  have hs : ∀ i, Fresh.Box 12 (rowStart i) := by unfold Fresh.Box; decide
  refine ⟨⟨A, b, rowStart⟩, ⟨hA.1, hA.2 _ (hb.1.mono (by norm_num)), fun i => hA.2 _ (hs i),
    (line_admitted hb).start_safe, by show Function.Injective rowStart; decide, row_connected,
    row_not_delta⟩, ?_⟩
  refine OneColourFixedOpp.not_solves (w := ⟨A, b, rowStart⟩) (K := K) ?_
  have e : OneColourFixedOpp.strt ⟨A, b, rowStart⟩ = Fresh.row := by
    funext i; fin_cases i <;> rfl
  rw [e]; exact hw

end MobilityMatters.Survey.BlackHoleSearchAmoebots
