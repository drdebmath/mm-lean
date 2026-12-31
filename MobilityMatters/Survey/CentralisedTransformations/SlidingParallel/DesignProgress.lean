module

public import MobilityMatters.Survey.CentralisedTransformations.SlidingParallel.DesignCharge

@[expose] public section

/-!
# Centralised transformations, variant `sliding`, parallel time: our rule can get stuck

Hub task #7015, obligation O3 (`Progress`) of the design for `compact_skyline` in CompactDesign.lean
(hub task #7004). **O3 is false**: `not_progress`. This refutes *our own* rule (its release clause), not
`compact_skyline` (hub task #1765), and it says nothing about the printed schedule of
[Michail2019Transformation] Theorem 19 (p. 32), which the rule replaces.

| Source | Lean name | Status |
|---|---|---|
| O3 of hub task #7004 (own; cf. [Michail2019Transformation] Thm 19 p. 32) | `not_progress` : `¬ Progress` | PROVED (the negation; no hypothesis) |
| the two rounds of the rule from the start shape (own) | `Stuck.isRun` | PROVED (no hypothesis) |
| the invariant holds in the last configuration (own) | `Stuck.inv` | PROVED (no hypothesis) |
| no round of the rule is possible there (own) | `Stuck.no_round` | PROVED (no hypothesis) |
| [Michail2019Transformation] Theorem 19 itself; `compact_skyline` (#1765) | none | NOT STATED here |

## The run

22 modules, anchor `R = (0, 0)`; `q` is a parked module, `=` the line, the top row is `y = 4`:

```
.###..      .###..      .###...
##.#..      ##.#..      ##.#...
#.##..      #.##..      #.##...
#..#..      #.q...      #.q....
##..#R      ##..#R      ##..#R=
.####.      .####.      .##.#..
..###.      ..###.      ..###..
```

* Round 1 (`round1`, park): `(-2, 1)` is the first module that may leave. Its route goes through the
  pocket on the left and crosses its first move again with move 5, so it stops after one move, in
  `(-3, 1)`, and is parked.
* Round 2 (`round2`, go): `(-2, -1)` walks to the end of the line.
* Now the shape is a single path from the end of the line to the parked module `(-3, 1)`. Every module
  that is neither parked nor in the line is a cut vertex (`not_movable`), so no module may leave and
  there is no plug either. Only `(-3, 2)` has nothing but parked modules beyond it, and it supports no
  state of the contour that is scanned: its empty sides lie in the pocket behind the diagonal contact
  `(-3, 1)`, `(-4, 0)` and in the hole `(-3, 3)`. So nothing is released.

**Consequence.** `exists_finished` and `compactSkyline_of_design` (CompactDesign.lean) have `Progress` as
a hypothesis, so they hold vacuously (as already for `ChargeLinear`, DesignCharge.lean).

**A repair (tested, not proved; the 22-module run above is not claimed to be minimal).** Release all parked modules when the scan ends without an event
and some module is parked. The programs and the numbers of runs are in the notes of hub task #7015. This
does not repair `ChargeLinear`.

The shapes are lists of cells, and the finite facts about them are checked by `decide +kernel` (no
compiled code). O1, O2 and O4-O8 are not used.

Axioms: propext, Classical.choice, Quot.sound.
-/

namespace MobilityMatters.Survey.CentralisedTransformations.SlidingParallel.CompactDesign.Stuck

open MobilityMatters.Problems (unit4 rot90)

/-! ## Shapes given by lists -/

/-- The shape with the cells of a list. -/
def cS (l : List Cell) : Set Cell := {p | p ∈ l}

theorem mem_cS {l : List Cell} {p : Cell} : p ∈ cS l ↔ p ∈ l := Iff.rfl

/-- `fwd` for a list. -/
def fl (l : List Cell) (s : Cell × Cell) : Cell × Cell :=
  if s.1 + rot90 s.2 ∈ l then (s.1, rot90 s.2)
  else if s.1 + rot90 s.2 + s.2 ∈ l then (s.1 + rot90 s.2, s.2)
  else (s.1 + rot90 s.2 + s.2, -rot90 s.2)

/-- `bwd` for a list. -/
def bl (l : List Cell) (s : Cell × Cell) : Cell × Cell :=
  if s.1 - rot90 s.2 ∈ l then (s.1, -rot90 s.2)
  else if s.1 - rot90 s.2 + s.2 ∈ l then (s.1 - rot90 s.2, s.2)
  else (s.1 - rot90 s.2 + s.2, rot90 s.2)

theorem fwd_cS (l : List Cell) : fwd (cS l) = fl l := by
  funext s
  unfold fwd fl
  simp only [mem_cS]

theorem bwd_cS (l : List Cell) : bwd (cS l) = bl l := by
  funext s
  unfold bwd bl
  simp only [mem_cS]

theorem cS_del {l l' : List Cell} {x : Cell} (h : ∀ p ∈ l, p ≠ x → p ∈ l')
    (h' : ∀ p ∈ l', p ∈ l ∧ p ≠ x) : cS l \ {x} = cS l' :=
  Set.ext fun p => ⟨fun hp => h p hp.1 hp.2, fun hp => h' p hp⟩

theorem cS_ins {l l' : List Cell} {x : Cell} (h : ∀ p ∈ l, p ∈ l')
    (h' : ∀ p ∈ l', p = x ∨ p ∈ l) (hx : x ∈ l') : insert x (cS l) = cS l' :=
  Set.ext fun p => ⟨fun hp => hp.elim (fun e => e ▸ hx) (h p), fun hp => h' p hp⟩

/-- Two cells are neighbours (decidable form). -/
def Nb (p q : Cell) : Prop := (q.1 = p.1 + 1 ∧ q.2 = p.2) ∨ (q.1 = p.1 ∧ q.2 = p.2 + 1) ∨
  (q.1 = p.1 - 1 ∧ q.2 = p.2) ∨ (q.1 = p.1 ∧ q.2 = p.2 - 1)

instance (p q : Cell) : Decidable (Nb p q) := by unfold Nb; infer_instance

theorem adj_nb {p q : Cell} : grid.Adj p q ↔ Nb p q := LComb.adj_iff

/-- A list in which every cell but the first has an earlier neighbour is a connected shape. -/
theorem conn_cS {l : List Cell} {o : Cell} (ho : o ∈ l)
    (h : ∀ p ∈ l, p ≠ o → ∃ q ∈ l, Nb p q ∧ l.idxOf q < l.idxOf p) : ConnectedShape (cS l) :=
  LComb.conn_of_descent (S := cS l) ho (fun p => l.idxOf p) fun p hp hpo => by
    obtain ⟨q, hq, hn, hlt⟩ := h p hp hpo
    exact ⟨q, hq, adj_nb.2 hn, hlt⟩

/-- No neighbour in `l` other than `x` leaves the part `C`. -/
def Sep (l C : List Cell) (x : Cell) : Prop :=
  ∀ p ∈ C, ∀ q ∈ l, q ≠ x → Nb p q → q ∈ C

instance (l C : List Cell) (x : Cell) : Decidable (Sep l C x) := by unfold Sep; infer_instance

theorem sep_not_conn {l C : List Cell} {x a b : Cell} {A : Set Cell} (h : Sep l C x)
    (hA : A ⊆ cS l \ {x}) (ha : a ∈ A) (hb : b ∈ A) (haC : a ∈ C) (hbC : b ∉ C) :
    ¬ ConnectedShape A :=
  LComb.not_conn (fun p => p ∈ C) ha hb haC hbC fun p _ q hq hpq hp =>
    h p hp q (hA hq).1 (hA hq).2 (adj_nb.1 hpq)

/-- A module that cuts the shape may not leave. -/
theorem not_movable_of_sep {l C : List Cell} {r x : Cell} {Q : Set Cell} {L : ℕ} (a b : Cell)
    (h : Sep l C x) (ha : a ∈ l ∧ a ≠ x ∧ a ∈ C) (hb : b ∈ l ∧ b ≠ x ∧ b ∉ C) :
    ¬ Movable r ⟨cS l, Q, L⟩ x := fun hm =>
  sep_not_conn h subset_rfl (show a ∈ cS l \ {x} from ⟨ha.1, ha.2.1⟩) ⟨hb.1, hb.2.1⟩ ha.2.2 hb.2.2
    hm.2.2.2

/-- An unparked module beyond `x` forbids the release at `x`. -/
theorem not_releases_of_sep {l C : List Cell} {r x : Cell} {Q : Set Cell} {L : ℕ} (b : Cell)
    (h : Sep l C x) (ht : tipCell r L ∈ C) (hb : b ∈ l ∧ b ≠ x ∧ b ∉ C) (hQ : b ∉ Q) :
    ¬ Releases r ⟨cS l, Q, L⟩ x := fun hr =>
  hQ (hr.2.2 ⟨hb.1, hb.2.1, fun ⟨_, hA, hc, hbA, htA⟩ => sep_not_conn h hA htA hbA ht hb.2.2 hc⟩)

theorem not_releases_tip {S Q : Set Cell} {r : Cell} {L : ℕ} (b : Cell)
    (hb : b ∈ S ∧ b ≠ tipCell r L) (hQ : b ∉ Q) : ¬ Releases r ⟨S, Q, L⟩ (tipCell r L) := fun hr =>
  hQ (hr.2.2 ⟨hb.1, hb.2, fun ⟨_, hA, _, _, htA⟩ => (hA htA).2 rfl⟩)

theorem up_cS (r : Cell) (l : List Cell) (Q : Set Cell) (L k : ℕ) :
    up r ⟨cS l, Q, L⟩ k = (bl l)^[k] (goalCell r L, (-1, 0)) := by
  unfold up
  rw [bwd_cS]

/-- The scan passes a state if it moves on to another cell there, or if the next module may leave. -/
theorem quiet {r : Cell} {X : Cfg} {k : ℕ} (h1 : ¬ Releases r X (sup (up r X k)))
    (h2 : ¬ Movable r X (sup (up r X k)))
    (h3 : (up r X (k + 1)).1 ≠ (up r X k).1 ∨ Movable r X (sup (up r X (k + 1)))) : Quiet r X k :=
  ⟨h1, h2, fun _ ha => h3.elim (fun h => h ha.1) ha.2.1⟩

/-- A route from an explicit contour `st` and the explicit indices `e` of the last visits. -/
theorem route_cS {r : Cell} {l l' : List Cell} {Q : Set Cell} {L : ℕ} {s : Cell × Cell} {x : Cell}
    {len : ℕ} (b u M : ℕ) (st : ℕ → Cell × Cell) (e : ℕ → ℕ) (hT : cS l \ {x} = cS l')
    (hb : ∀ i < b, sup ((fl l)^[i] s) = x) (hb' : sup ((fl l)^[b] s) ≠ x)
    (hu : ∀ i < u, ((bl l')^[i] ((fl l)^[b] s)).1 ≠ x)
    (h0 : st 0 = (bl l')^[u] ((fl l)^[b] s)) (hx : (st 0).1 = x)
    (hstep : ∀ i < M, st (i + 1) = fl l' (st i))
    (hM : (st M).1 = goalCell r L) (hne : ∀ i < M, (st i).1 ≠ goalCell r L)
    (he0 : (st (e 0)).1 = x) (hel : e len = M) (he : ∀ j < len, e j < M)
    (hlast : ∀ j ≤ len, ∀ i ≤ M, e j < i → (st i).1 ≠ (st (e j)).1)
    (hnext : ∀ j < len, (st (e (j + 1))).1 = (st (e j + 1)).1) :
    Route r ⟨cS l, Q, L⟩ s x len (fun j => (st (e j)).1) (fun j => (st (e j)).2) := by
  have key : ∀ i ≤ M, (fl l')^[i] (st 0) = st i := by
    intro i
    induction i with
    | zero => exact fun _ => rfl
    | succ i ih =>
      intro hi
      rw [Function.iterate_succ_apply', ih (by omega), hstep i (by omega)]
  have he' : ∀ j ≤ len, e j ≤ M := fun j hj => by
    rcases hj.lt_or_eq with h | rfl
    · exact (he j h).le
    · exact hel.le
  refine ⟨b, u, M, fun i => (fl l')^[i] (st 0), e, ?_⟩
  simp only [hT, fwd_cS, bwd_cS]
  refine ⟨hb, hb', hu, h0, hx, fun i => Function.iterate_succ_apply' _ _ _, ?_, ?_, he0, ?_, ?_, ?_⟩
  · rw [key M le_rfl]; exact hM
  · intro i hi
    rw [key i hi.le]; exact hne i hi
  · rw [hel]; exact hM
  · intro j hj
    refine ⟨he' j hj, by rw [key _ (he' j hj)], fun i hi hi' => ?_⟩
    rw [key i hi']; exact hlast j hj i hi' hi
  · intro j hj
    rw [key _ (he j hj), key _ (he j hj).le]
    exact ⟨hnext j hj, rfl⟩

/-! ## The three configurations -/

/-- The path that no round touches, from the anchor to the module above the parked one. -/
def path : List Cell :=
  [(0, 0), (-1, 0), (-1, -1), (-1, -2), (-2, -2), (-3, -2), (-3, -1), (-4, -1), (-4, 0), (-5, 0),
    (-5, 1), (-5, 2), (-5, 3), (-4, 3), (-4, 4), (-3, 4), (-2, 4), (-2, 3), (-2, 2), (-3, 2)]

/-- The start shape. -/
def l0 : List Cell := path ++ [(-2, -1), (-2, 1)]
/-- The start shape without the module of round 1. -/
def l0' : List Cell := path ++ [(-2, -1)]
/-- The shape after round 1. -/
def l1 : List Cell := path ++ [(-2, -1), (-3, 1)]
/-- The shape after round 1 without the module of round 2. -/
def l1' : List Cell := path ++ [(-3, 1)]
/-- The shape after round 2, a path. -/
def l2 : List Cell := (1, 0) :: (path ++ [(-3, 1)])

/-- The start. -/
def X0 : Cfg := ⟨cS l0, ∅, 0⟩
/-- The configuration after round 1. -/
def X1 : Cfg := ⟨cS l1, {(-3, 1)}, 0⟩
/-- The configuration after round 2. -/
def X2 : Cfg := ⟨cS l2, {(-3, 1)}, 1⟩

theorem del0 : cS l0 \ {(-2, 1)} = cS l0' := cS_del (by decide +kernel) (by decide +kernel)
theorem del1 : cS l1 \ {(-2, -1)} = cS l1' := cS_del (by decide +kernel) (by decide +kernel)
theorem conn0 : ConnectedShape (cS l0) := conn_cS (o := (0, 0)) (by decide) (by decide +kernel)
theorem conn0' : ConnectedShape (cS l0') := conn_cS (o := (0, 0)) (by decide) (by decide +kernel)
theorem conn1' : ConnectedShape (cS l1') := conn_cS (o := (0, 0)) (by decide) (by decide +kernel)
theorem conn2 : ConnectedShape (cS l2) := conn_cS (o := (1, 0)) (by decide) (by decide +kernel)

theorem conn0'' : ConnectedShape (cS l0' \ {(-2, -1)}) := by
  rw [cS_del (l' := path) (by decide +kernel) (by decide +kernel)]
  exact conn_cS (o := (0, 0)) (by decide) (by decide +kernel)

/-! ## Round 1: `(-2, 1)` is parked after one move -/

/-- The contour of the route of round 1. -/
def st0 (i : ℕ) : Cell × Cell :=
  [((-2, 1), (0, 1)), ((-3, 1), (0, 1)), ((-4, 2), (1, 0)), ((-4, 2), (0, 1)), ((-4, 2), (-1, 0)),
    ((-4, 1), (-1, 0)), ((-4, 1), (0, -1)), ((-3, 0), (-1, 0)), ((-3, 0), (0, -1)),
    ((-2, 0), (0, -1)), ((-2, 0), (1, 0)), ((-1, 1), (0, -1)), ((0, 1), (0, -1)),
    ((1, 0), (-1, 0))].getD i ((0, 0), (0, 0))

/-- The last visits of the route of round 1. -/
def e0 (j : ℕ) : ℕ := [0, 1, 4, 6, 8, 10, 11, 12, 13].getD j 0

theorem movable0 : Movable (0, 0) X0 (-2, 1) :=
  ⟨show (-2, 1) ∈ l0 by decide, fun h => absurd h.1 (by decide), fun h => h, by
    change ConnectedShape (cS l0 \ {(-2, 1)}); rw [del0]; exact conn0'⟩

theorem anchor_not_movable {S Q : Set Cell} {L : ℕ} : ¬ Movable (0, 0) ⟨S, Q, L⟩ (0, 0) := fun h =>
  h.2.1 ⟨rfl, le_rfl, by simp⟩

theorem route0 : Route (0, 0) X0 ((-1, 1), (-1, 0)) (-2, 1) 8 (fun j => (st0 (e0 j)).1)
    (fun j => (st0 (e0 j)).2) :=
  route_cS 1 11 13 st0 e0 del0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem partner0 : Partner (0, 0) X0 (-2, 1) (-2, -1) := by
  unfold Partner
  change ∃ k, _ = sup (up (0, 0) ⟨cS l0 \ {(-2, 1)}, ∅, 0⟩ k) ∧
    Movable (0, 0) ⟨cS l0 \ {(-2, 1)}, ∅, 0⟩ _ ∧
    ∀ i < k, ¬ Movable (0, 0) ⟨cS l0 \ {(-2, 1)}, ∅, 0⟩ (sup (up (0, 0) ⟨cS l0 \ {(-2, 1)}, ∅, 0⟩ i))
  rw [del0]
  have hc : ¬ Movable (0, 0) ⟨cS l0', ∅, 0⟩ (-1, 0) :=
    not_movable_of_sep (C := [(0, 0)]) (0, 0) (-1, -1) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
  refine ⟨4, by rw [up_cS]; decide +kernel, ⟨show (-2, -1) ∈ l0' by decide,
    fun h => absurd h.1 (by decide), fun h => h, conn0''⟩, fun i hi => ?_⟩
  rw [up_cS]
  have h4 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases h4 with rfl | rfl | rfl | rfl
  · rw [show sup ((bl l0')^[0] (goalCell (0, 0) 0, (-1, 0))) = (0, 0) by decide +kernel]
    exact anchor_not_movable
  · rw [show sup ((bl l0')^[1] (goalCell (0, 0) 0, (-1, 0))) = (0, 0) by decide +kernel]
    exact anchor_not_movable
  · rw [show sup ((bl l0')^[2] (goalCell (0, 0) 0, (-1, 0))) = (-1, 0) by decide +kernel]
    exact hc
  · rw [show sup ((bl l0')^[3] (goalCell (0, 0) 0, (-1, 0))) = (-1, 0) by decide +kernel]
    exact hc

theorem stops0 : Stops (0, 0) X0 (-2, 1) 8 (fun j => (st0 (e0 j)).1) (fun j => (st0 (e0 j)).2) 0 := by
  refine ⟨by omega, Or.inl ⟨5, by omega, by omega, ⟨(-2, 1), ?_, ?_⟩, (-2, -1), partner0, ?_⟩⟩
  · exact Or.inl (by decide +kernel)
  · refine Or.inr (Or.inr ⟨?_, by decide +kernel⟩)
    rw [adj_nb]; decide +kernel
  · unfold arrival
    split_ifs <;> decide +kernel

/-- The action of round 1. -/
def a0 : Act := ⟨.park, 0 + 1, fun j => (st0 (e0 j)).1, fun j => (st0 (e0 j)).2⟩

theorem round1 : Round (0, 0) X0 a0 X1 := by
  have u0 : up (0, 0) X0 0 = ((1, 0), (-1, 0)) := (up_cS ..).trans (by decide +kernel)
  have u1 : up (0, 0) X0 1 = ((0, 1), (0, -1)) := (up_cS ..).trans (by decide +kernel)
  have u2 : up (0, 0) X0 2 = ((-1, 1), (0, -1)) := (up_cS ..).trans (by decide +kernel)
  have u3 : up (0, 0) X0 3 = ((-1, 1), (-1, 0)) := (up_cS ..).trans (by decide +kernel)
  have s3 : sup (up (0, 0) X0 3) = (-2, 1) := by rw [u3]; decide
  have hr : ∀ x, ¬ Releases (0, 0) X0 x := LComb.not_releases rfl
  have h := Round.park (r := (0, 0)) (X := X0) 3 8 0 (fun j => (st0 (e0 j)).1)
    (fun j => (st0 (e0 j)).2) (fun i hi => ?_) (hr _) (by rw [s3]; exact movable0)
    (by rw [s3, u3]; exact route0) (by rw [s3]; exact stops0) (fun j hj => absurd hj (by omega))
  · have e : (⟨insert (st0 (e0 (0 + 1))).1 (X0.S \ {(st0 (e0 0)).1}),
        insert (st0 (e0 (0 + 1))).1 X0.Q, X0.L⟩ : Cfg) = X1 := by
      have e1 : (st0 (e0 (0 + 1))).1 = (-3, 1) := by decide
      have e2 : (st0 (e0 0)).1 = (-2, 1) := by decide
      rw [e1, e2]
      change (⟨insert (-3, 1) (cS l0 \ {(-2, 1)}), insert (-3, 1) ∅, 0⟩ : Cfg) = _
      rw [del0, cS_ins (l' := l1) (by decide +kernel) (by decide +kernel) (by decide),
        insert_empty_eq]
      rfl
    rw [← e]; exact h
  · have h3 : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases h3 with rfl | rfl | rfl
    · refine quiet (hr _) ?_ (Or.inl ?_)
      · rw [u0]; exact anchor_not_movable
      · rw [u0, u1]; decide
    · refine quiet (hr _) ?_ (Or.inl ?_)
      · rw [u1]; exact anchor_not_movable
      · rw [u1, u2]; decide
    · refine quiet (hr _) ?_ (Or.inr (by rw [s3]; exact movable0))
      rw [u2]
      exact not_movable_of_sep (C := [(0, 0)]) (0, 0) (-1, -1) (by decide +kernel)
        (by decide +kernel) (by decide +kernel)

/-! ## Round 2: `(-2, -1)` walks to the end of the line -/

/-- The contour of the route of round 2. -/
def st1 (i : ℕ) : Cell × Cell :=
  [((-2, -1), (1, 0)), ((-2, 0), (1, 0)), ((-1, 1), (0, -1)), ((0, 1), (0, -1)),
    ((1, 0), (-1, 0))].getD i ((0, 0), (0, 0))

/-- The action of round 2. -/
def a1 : Act := ⟨.go, 4, fun j => (st1 j).1, fun j => (st1 j).2⟩

theorem movable1 : Movable (0, 0) X1 (-2, -1) :=
  ⟨show (-2, -1) ∈ l1 by decide, fun h => absurd h.1 (by decide),
    fun h => absurd (Set.mem_singleton_iff.1 h) (by decide), by
    change ConnectedShape (cS l1 \ {(-2, -1)}); rw [del1]; exact conn1'⟩

theorem route1 : Route (0, 0) X1 ((-2, 0), (0, -1)) (-2, -1) 4 (fun j => (st1 j).1)
    (fun j => (st1 j).2) :=
  route_cS 1 1 4 st1 id del1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

/-- No cell of the route of round 2 before the last is next to the parked module. -/
theorem no_stop1 (i : ℕ) : ¬ Stops (0, 0) X1 (-2, -1) 4 (fun j => (st1 j).1)
    (fun j => (st1 j).2) i := by
  rintro ⟨hi, ⟨j, h1, h2, -⟩ | ⟨v, hv, -, -, -, h⟩⟩
  · omega
  have hv' : v ∈ [((1, 0) : Cell), (0, 1), (-1, 0), (0, -1)] := by
    rcases hv with rfl | rfl | rfl | rfl <;> decide
  have key : ∀ i < 3, ∀ v ∈ [((1, 0) : Cell), (0, 1), (-1, 0), (0, -1)],
      (st1 (i + 1)).1 + v ≠ (-3, 1) ∧ (st1 (i + 1)).1 + rot90 v ≠ (-3, 1) := by decide +kernel
  exact h.elim (key i (by omega) v hv').1 (key i (by omega) v hv').2

theorem round2 : Round (0, 0) X1 a1 X2 := by
  have u0 : up (0, 0) X1 0 = ((1, 0), (-1, 0)) := (up_cS ..).trans (by decide +kernel)
  have u1 : up (0, 0) X1 1 = ((0, 1), (0, -1)) := (up_cS ..).trans (by decide +kernel)
  have u2 : up (0, 0) X1 2 = ((-1, 1), (0, -1)) := (up_cS ..).trans (by decide +kernel)
  have u3 : up (0, 0) X1 3 = ((-2, 0), (1, 0)) := (up_cS ..).trans (by decide +kernel)
  have u4 : up (0, 0) X1 4 = ((-2, 0), (0, -1)) := (up_cS ..).trans (by decide +kernel)
  have s4 : sup (up (0, 0) X1 4) = (-2, -1) := by rw [u4]; decide
  have q : ∀ b : Cell, b ≠ (-3, 1) → b ∉ X1.Q := fun b h h' => h h'
  have r0 : ¬ Releases (0, 0) X1 (0, 0) := by
    have := not_releases_tip (S := cS l1) (Q := X1.Q) (r := (0, 0)) (L := 0) (-1, 0)
      ⟨show _ ∈ l1 by decide, by decide⟩ (q _ (by decide))
    exact this
  have r1 : ¬ Releases (0, 0) X1 (-1, 0) :=
    not_releases_of_sep (C := [(0, 0)]) (-1, -1) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (q _ (by decide))
  have m1 : ¬ Movable (0, 0) X1 (-1, 0) :=
    not_movable_of_sep (C := [(0, 0)]) (0, 0) (-1, -1) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
  have r4 : ¬ Releases (0, 0) X1 (-2, -1) := by
    rintro ⟨-, ⟨y, hy, hne, hn⟩, -⟩
    refine hn ⟨cS l1 \ {(-2, -1)}, subset_rfl, ?_, ⟨hy, hne⟩, show _ ∈ l1 by decide, by decide⟩
    rw [del1]; exact conn1'
  have h := Round.go (r := (0, 0)) (X := X1) 4 4 (fun j => (st1 j).1)
    (fun j => (st1 j).2) (fun i hi => ?_) (by rw [s4]; exact r4) (by rw [s4]; exact movable1)
    (by omega) (by rw [s4, u4]; exact route1) (by rw [s4]; exact no_stop1)
  · have e : (⟨insert (st1 4).1 (X1.S \ {(st1 0).1}), X1.Q, X1.L + 1⟩ : Cfg) = X2 := by
      have e1 : (st1 4).1 = (1, 0) := by decide
      have e2 : (st1 0).1 = (-2, -1) := by decide
      rw [e1, e2]
      change (⟨insert (1, 0) (cS l1 \ {(-2, -1)}), _, 1⟩ : Cfg) = _
      rw [del1, cS_ins (l' := l2) (by decide +kernel) (by decide +kernel) (by decide)]
      rfl
    rw [← e]; exact h
  · have h3 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases h3 with rfl | rfl | rfl | rfl
    · refine quiet (by rw [u0]; exact r0) (by rw [u0]; exact anchor_not_movable) (Or.inl ?_)
      rw [u0, u1]; decide
    · refine quiet (by rw [u1]; exact r0) (by rw [u1]; exact anchor_not_movable) (Or.inl ?_)
      rw [u1, u2]; decide
    · refine quiet (by rw [u2]; exact r1) (by rw [u2]; exact m1) (Or.inl ?_)
      rw [u2, u3]; decide
    · exact quiet (by rw [u3]; exact r1) (by rw [u3]; exact m1) (Or.inr (by rw [s4]; exact movable1))

/-! ## The last configuration -/

/-- The part of the path before `x`. -/
def before (x : Cell) : List Cell := l2.takeWhile (fun p => decide (p ≠ x))

/-- No module may leave: each is in the line, parked, or a cut vertex. -/
theorem not_movable (x : Cell) : ¬ Movable (0, 0) X2 x := by
  intro hm
  have h : ∀ x ∈ l2, x = (1, 0) ∨ x = (-3, 1) ∨ (Sep l2 (before x) x ∧
      ((1, 0) ∈ l2 ∧ (1, 0) ≠ x ∧ (1, 0) ∈ before x) ∧
      ((-3, 1) ∈ l2 ∧ (-3, 1) ≠ x ∧ (-3, 1) ∉ before x)) := by decide +kernel
  rcases h x hm.1 with rfl | rfl | ⟨h1, h2, h3⟩
  · exact hm.2.1 ⟨rfl, by decide, by decide⟩
  · exact hm.2.2.1 rfl
  · exact not_movable_of_sep _ _ h1 h2 h3 hm

/-- Only at `(-3, 2)` are all modules beyond parked. -/
theorem not_releases {x : Cell} (hx : x ∈ l2) (hne : x ≠ (-3, 2)) : ¬ Releases (0, 0) X2 x := by
  have hq : ((-3, 2) : Cell) ∉ X2.Q := fun h => absurd (Set.mem_singleton_iff.1 h) (by decide)
  have h : ∀ x ∈ l2, x ≠ (-3, 2) → x = (1, 0) ∨ x = (-3, 1) ∨ (Sep l2 (before x) x ∧
      tipCell (0, 0) 1 ∈ before x ∧ ((-3, 2) ∈ l2 ∧ (-3, 2) ≠ x ∧ (-3, 2) ∉ before x)) := by
    decide +kernel
  rcases h x hx hne with rfl | rfl | ⟨h1, h2, h3⟩
  · have := not_releases_tip (S := cS l2) (Q := X2.Q) (r := (0, 0)) (L := 1) (-3, 2)
      ⟨show _ ∈ l2 by decide, by decide⟩ hq
    exact this
  · exact fun h => h.1 rfl
  · exact not_releases_of_sep _ h1 h2 h3 hq

/-- The states of the scanned contour. -/
def cyc : List (Cell × Cell) :=
  [((2, 0), (-1, 0)), ((1, 1), (0, -1)), ((0, 1), (0, -1)), ((-1, 1), (0, -1)), ((-2, 0),
    (1, 0)), ((-2, -1), (1, 0)), ((-2, -1), (0, -1)), ((-2, -1), (-1, 0)), ((-3, 0), (0, -1)),
    ((-3, 0), (-1, 0)), ((-3, 0), (0, 1)), ((-2, 1), (-1, 0)), ((-2, 1), (0, 1)), ((-1, 2),
    (-1, 0)), ((-1, 3), (-1, 0)), ((-1, 4), (-1, 0)), ((-2, 5), (0, -1)), ((-3, 5), (0, -1)),
    ((-4, 5), (0, -1)), ((-5, 4), (1, 0)), ((-5, 4), (0, -1)), ((-6, 3), (1, 0)), ((-6, 2),
    (1, 0)), ((-6, 1), (1, 0)), ((-6, 0), (1, 0)), ((-5, -1), (0, 1)), ((-5, -1), (1, 0)),
    ((-4, -2), (0, 1)), ((-4, -2), (1, 0)), ((-3, -3), (0, 1)), ((-2, -3), (0, 1)), ((-1, -3),
    (0, 1)), ((0, -2), (-1, 0)), ((0, -1), (-1, 0)), ((0, -1), (0, 1)), ((1, -1), (0, 1))]

/-- The scan never meets `(-3, 2)`. -/
theorem scan (k : ℕ) : sup (up (0, 0) X2 k) ∈ l2 ∧ sup (up (0, 0) X2 k) ≠ (-3, 2) := by
  have h : ∀ s ∈ cyc, bl l2 s ∈ cyc ∧ sup s ∈ l2 ∧ sup s ≠ (-3, 2) := by decide +kernel
  have key : ∀ k, up (0, 0) X2 k ∈ cyc := by
    intro k
    rw [show up (0, 0) X2 k = (bl l2)^[k] (goalCell (0, 0) 1, (-1, 0)) from up_cS ..]
    induction k with
    | zero => decide +kernel
    | succ k ih => rw [Function.iterate_succ_apply']; exact (h _ ih).1
  exact (h _ (key k)).2

/-- **The rule is stuck**: no round is possible in the last configuration. -/
theorem no_round (b : Act) (Y : Cfg) : ¬ Round (0, 0) X2 b Y := by
  intro h
  cases h with
  | release k c d _ hr => exact not_releases (scan k).1 (scan k).2 hr
  | go k len c d _ _ hm => exact not_movable _ hm
  | park k len i c d _ _ hm => exact not_movable _ hm
  | plug k len c d _ _ _ hp =>
    obtain ⟨-, -, p, x, x', w, p₁, x₁, x₁', w₁, -, -, -, -, -, hc⟩ := hp
    exact not_movable _ hc.1.2.1

/-- The configurations of the run. -/
def X : ℕ → Cfg
  | 0 => X0
  | 1 => X1
  | _ => X2

/-- The actions of the run. -/
def a : ℕ → Act
  | 0 => a0
  | _ => a1

theorem finite_cS (l : List Cell) : (cS l).Finite := l.finite_toSet

/-- The two rounds are a run of the rule. -/
theorem isRun : IsRun (cS l0) (0, 0) 2 X a where
  conn := conn0
  fin := finite_cS l0
  anchor := ⟨show _ ∈ l0 by decide, show ∀ p ∈ l0, _ by decide +kernel⟩
  init := rfl
  round := by
    intro m hm
    have h2 : m = 0 ∨ m = 1 := by omega
    rcases h2 with rfl | rfl
    · exact round1
    · exact round2

theorem ncard_cS {l : List Cell} (h : l.Nodup) : (cS l).ncard = l.length := by
  rw [← List.toFinset_card_of_nodup h, ← Set.ncard_coe_finset]
  congr 1
  ext p
  simp [cS]

/-- The invariant holds in the last configuration. -/
theorem inv : Inv (cS l0).ncard (0, 0) X2 where
  fin := finite_cS l2
  card := by
    change (cS l2).ncard = _
    rw [ncard_cS (by decide +kernel), ncard_cS (by decide +kernel)]; rfl
  conn := conn2
  line := by
    rintro ⟨x, y⟩ ⟨h1, h2, h3⟩
    simp only [X2, Nat.cast_one] at h1 h2 h3
    have hx : x = 0 ∨ x = 1 := by omega
    subst h1
    rcases hx with rfl | rfl
    · exact show _ ∈ l2 by decide
    · exact show _ ∈ l2 by decide
  parked := by
    rintro p hp
    obtain rfl : p = (-3, 1) := hp
    exact ⟨show _ ∈ l2 by decide, fun h => absurd h.1 (by decide)⟩
  side := by
    rintro p ⟨hp, hl⟩
    have h : ∀ p ∈ l2, (p.2 = 0 ∧ 0 ≤ p.1 ∧ p.1 ≤ 0 + ((1 : ℕ) : ℤ)) ∨ p.1 < 0 := by decide +kernel
    exact (h p hp).elim (fun h' => absurd h' hl) Or.inl

end Stuck

/-- **O3 is false**: the rule of hub task #7004 can get stuck before the shape is the line. From the shape
`Stuck.l0` of 22 modules it parks `(-2, 1)` in `(-3, 1)` and brings `(-2, -1)` to the line; then no round
is possible. -/
theorem not_progress : ¬ Progress := by
  intro h
  obtain ⟨b, Y, hb⟩ := h _ _ _ _ _ Stuck.isRun Stuck.inv fun e => by
    have h1 : ((-1, 0) : Cell) ∈ (Stuck.X 2).S := show _ ∈ Stuck.l2 by decide
    rw [e] at h1
    exact absurd h1.2.1 (by decide)
  exact Stuck.no_round b Y hb

end MobilityMatters.Survey.CentralisedTransformations.SlidingParallel.CompactDesign
