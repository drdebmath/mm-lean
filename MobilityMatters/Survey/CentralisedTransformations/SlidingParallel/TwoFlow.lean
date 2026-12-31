module

public import MobilityMatters.Survey.CentralisedTransformations.SlidingParallel.TwoRest
public import MobilityMatters.Survey.CentralisedTransformations.SlidingParallel.TwoFinish

@[expose] public section

/-!
# Centralised transformations, variant `sliding`, second design: the macro round of the holes

Hub task #7137, obligation **M** (`FlowStmt`) of the plan in TwoPlan.lean (#7110), for the second design of
`compact_skyline` (#1765). **Our own schedule, not the printed one** of [Michail2019Transformation]
Theorem 19 (p. 32). The idea of moving modules as holes inside a thick body is that of Akitaya, Fekete,
Kramer, Molaei, Rieck, Stock, Wallner, *Sliding Squares in Parallel*, arXiv 2412.05523v2 (Phase I).
`FlowStmt` is a statement about our own invariant `Ok`; no paper states it.

## Status

| source | Lean name | status |
|---|---|---|
| obligation M as named in TwoPlan.lean (own) | `flowStmt` | PROVED (no hypothesis; `RestStmt` and `CornerStmt` are premises inside the statement `FlowStmt`; `RestStmt` is not used) |
| the macro round costs `O(1)` (own) | `flow_of_corner` | PROVED (CONDITIONAL: `CornerStmt`, itself PROVED as `cornerStmt` in TwoCorner.lean) |
| the shape is connected while many leaves are half emptied (own) | `conn_many` | PROVED (premises: `Ok σ`, the root is thick, each block of the body is thick or a leaf with a first part of a filling order, living cells are missing only on spots of thick blocks, dead modules lie in the body or in thick blocks with living cells) |
| holes that go away from the root keep distance 3 (own) | `Ok.gap_child` | PROVED (premises: `Ok σ`, two holes at distance at least 3, each goes to a child) |
| every hole on its way can move (own) | `Ok.exists_does` | PROVED (premises: `Ok σ`; no unprotected leaf without dead modules; no full leaf with as many holes as dead modules; the root has an unprotected child) |
| the mass gives the root another child (own) | `Ok.mass_le` | PROVED (premises: `Ok σ`, the body has at most two blocks) |
| leaves leave the body without a move (own) | `Ok.cut` | PROVED (premises: `Ok σ`, the leaves hold nothing dead, or holes for all their dead modules) |
| runs in disjoint zones at the same time, forwards and then backwards (own) | `Duo.add`, `Duo.parRun` | PROVED (premises: disjoint zones, finitely many, the last shape is connected) |

No row of the survey is booked. The other open obligations of the plan (`EventStmt`, `GrowStmt`, `EndStmt`)
are not treated here.

## Proof

`w` is the block that is filled from the root, if there is one (`Held`).

0. No module moves: every leaf without dead modules, except `w`, leaves the body; then every full leaf with a
   hole on its way and with at least as many holes as dead modules (`Ok.cut`).
1. Every hole on its way now has something to do (`Does`): it goes to a full child; or it takes the last
   module of a half emptied child; or, in a leaf, it takes a dead corner module, or the last dead module of
   the leaf, or the last two if a second hole rests there. A hole at the root has a child other than `w`,
   since the body has at least three blocks: this is where the mass 4788 is used (`Ok.mass_le`).
2. The state after the holes of any set `D` have moved is explicit (`aft`). Only `fil`, `hol` and `stay`
   change. Its shape is connected for every `D` (`Acts.conn`): `conn_many` is `restStmt` for many leaves.
3. First the dead corner modules, one at a time (`Acts.corner_run`). The window of such a move is the whole
   plane, but each move takes a module out of a corner for good, so it is paid by `d` in `Go`. If a hole rests
   in the leaf, it waits in the parent meanwhile, since the living cells of the leaf may hang on that spot.
4. Then the other holes, in 25 colours, `b` modulo 5 in both coordinates (`Acts.colour`). The zones of one
   colour are disjoint. In a zone, holes hop forwards (`hopAt`), and leaves are emptied by the filling moves
   backwards (`IsOrder.empty`). All forward parts of one colour run at the same time, then all backward parts.
   A leaf that holds a hole first gives it to its parent.
5. The last state satisfies `Ok` (`Acts.after`). Two holes hop to children of blocks at distance at least 3,
   so their new distance is at least 3.

The constant is `c + 15200`, with `c` the constant of `CornerStmt` (126 in TwoCorner.lean). It is not optimal.

**Test before the proof** (evidence only): 16116 random literal states at side 40 with the mass 4788, with
holes at rest, half emptied leaves, dead corners and living cells that hang only on a leaf: no failure of `Ok`
(the filling orders were only tested for connectivity), `Clear`, `Held` or of an intermediate shape. Without
the mass, 201 of 14265 states are stuck.

Imports: TwoRest.lean (`next_touch`, `rest_thick`, `rest_next`) and TwoFinish.lean (`LocalRun.window`,
`LocalRun.parRun`).

Axioms: propext, Classical.choice, Quot.sound.
-/

namespace MobilityMatters.Survey.CentralisedTransformations.SlidingParallel.CompactDesign.Two.Plan

open MobilityMatters.Assemble.Matter.Centralised.Parallel

/-! ## Trees -/

/-- The distances to the root of two neighbours differ by one. -/
theorem Ok.up {σ : St} (h : Ok σ) {a b : Cell} (hab : σ.H.Adj a b) :
    σ.H.dist σ.r a = σ.H.dist σ.r b + 1 ∨ σ.H.dist σ.r b = σ.H.dist σ.r a + 1 :=
  h.acyc.dist_eq_dist_add_one_of_adj_of_reachable _ hab (h.reach _ (h.edge _ _ hab).1)

/-- A block has one neighbour nearer to the root. -/
theorem Ok.par {σ : St} (h : Ok σ) {x x' b : Cell} (h1 : σ.H.Adj x b) (h2 : σ.H.Adj x' b)
    (e1 : σ.H.dist σ.r b = σ.H.dist σ.r x + 1) (e2 : σ.H.dist σ.r b = σ.H.dist σ.r x' + 1) : x = x' := by
  obtain ⟨p, hp⟩ := (h.reach _ (h.edge _ _ h1).1).exists_walk_length_eq_dist
  obtain ⟨q, hq⟩ := (h.reach _ (h.edge _ _ h2).1).exists_walk_length_eq_dist
  have hp' : (p.concat h1).IsPath := SimpleGraph.Walk.isPath_of_length_eq_dist _ (by simp [hp, e1])
  have hq' : (q.concat h2).IsPath := SimpleGraph.Walk.isPath_of_length_eq_dist _ (by simp [hq, e2])
  have e := congrArg Subtype.val ((h.acyc.subsingleton_path σ.r b).elim ⟨_, hp'⟩ ⟨_, hq'⟩)
  have e' := congrArg SimpleGraph.Walk.penultimate e
  simpa using e'

/-- A block other than the root has a parent. -/
theorem Ok.exists_par {σ : St} (h : Ok σ) {b : Cell} (hb : b ∈ σ.T) (hr : b ≠ σ.r) :
    ∃ a, σ.H.Adj a b ∧ σ.H.dist σ.r b = σ.H.dist σ.r a + 1 := by
  obtain ⟨p, hp⟩ := (h.reach b hb).symm.exists_walk_length_eq_dist
  cases p with
  | nil => exact absurd rfl hr
  | @cons _ a _ hab q =>
    refine ⟨a, hab.symm, (h.up hab).resolve_right fun e => ?_⟩
    have h1 := SimpleGraph.dist_le q
    rw [SimpleGraph.Walk.length_cons, SimpleGraph.dist_comm] at hp
    rw [SimpleGraph.dist_comm] at h1
    omega

/-- A leaf is one edge further from the root than its parent. -/
theorem Ok.leaf_dist {σ : St} (h : Ok σ) {a x : Cell} (hl : Leaf σ a x) (hx : x ≠ σ.r) :
    σ.H.dist σ.r x = σ.H.dist σ.r a + 1 := by
  obtain ⟨a', h1, h2⟩ := h.exists_par (h.edge _ _ hl.1).2.1 hx
  obtain rfl := hl.2 a' h1
  exact h2

/-- The block on which a leaf hangs is not a leaf, or it is the root. -/
theorem Ok.no_two {σ : St} (h : Ok σ) {a x z : Cell} (hl : Leaf σ a x) (hx : x ≠ σ.r)
    (hl' : Leaf σ z a) (ha : a ≠ σ.r) : False := by
  obtain rfl := hl'.2 x hl.1.symm
  have h1 := h.leaf_dist hl hx
  have h2 := h.leaf_dist hl' ha
  omega

/-- Two edges give distance at most 2. -/
theorem dist_two {H : SimpleGraph Cell} {a x b : Cell} (h1 : H.Adj a x) (h2 : H.Adj x b) : H.dist a b ≤ 2 :=
  SimpleGraph.dist_le (.cons h1 (.cons h2 .nil))

/-- One edge gives distance at most 1. -/
theorem dist_one {H : SimpleGraph Cell} {a b : Cell} (h1 : H.Adj a b) : H.dist a b ≤ 1 :=
  SimpleGraph.dist_le (.cons h1 .nil)

/-- **Holes that go away from the root keep their distance.** -/
theorem Ok.gap_child {σ : St} (h : Ok σ) {b b' c c' : Cell} (h1 : σ.H.Adj b c) (h2 : σ.H.Adj b' c')
    (e1 : σ.H.dist σ.r c = σ.H.dist σ.r b + 1) (e2 : σ.H.dist σ.r c' = σ.H.dist σ.r b' + 1)
    (hne : b ≠ b') (hd : 3 ≤ σ.H.dist b b') : 3 ≤ σ.H.dist c c' := by
  by_contra hlt
  have hr : σ.H.Reachable c c' :=
    (h.reach _ (h.edge _ _ h1).2.1).symm.trans (h.reach _ (h.edge _ _ h2).2.1)
  obtain ⟨p, hp⟩ := hr.exists_walk_length_eq_dist
  cases p with
  | nil => exact hne (h.par h1 h2 e1 e2)
  | @cons _ x _ a1 q =>
    cases q with
    | nil =>
      rcases h.up a1 with e | e
      · obtain rfl := h.par h1 a1.symm e1 e
        have := dist_one h2.symm; rw [SimpleGraph.dist_comm] at hd; have := dist_one h2; omega
      · obtain rfl := h.par h2 a1 e2 e
        have := dist_one h1; omega
    | @cons _ y _ a2 q' =>
      cases q' with
      | nil =>
        rcases h.up a1 with e | e
        · obtain rfl := h.par h1 a1.symm e1 e
          rcases h.up a2 with e' | e'
          · have := dist_two a2 h2.symm; omega
          · exact hne (h.par a2 h2 e' e2)
        · rcases h.up a2 with e' | e'
          · obtain rfl := h.par a1 a2.symm e e'
            exact hne (h.par h1 h2 e1 e2)
          · obtain rfl := h.par h2 a2 e2 e'
            have := dist_two h1 a1; omega
      | cons _ _ =>
        simp only [SimpleGraph.Walk.length_cons] at hp
        omega

/-! ## Rounds in zones -/

private theorem fl_adj {a b : Cell} (h : grid.Adj a b) : (b.1 = a.1 + 1 ∧ b.2 = a.2) ∨
    (b.1 = a.1 ∧ b.2 = a.2 + 1) ∨ (b.1 = a.1 - 1 ∧ b.2 = a.2) ∨ (b.1 = a.1 ∧ b.2 = a.2 - 1) := by
  obtain ⟨w, hw, rfl⟩ := h
  have := mem_unit4_iff.1 hw
  simp only [Prod.fst_add, Prod.snd_add]
  omega

/-- All cells at distance at most 2 from the block `b` and its neighbours. -/
def zone (b : Cell) : Set Cell :=
  {p | 40 * b.1 - 42 ≤ p.1 ∧ p.1 < 40 * b.1 + 82 ∧ 40 * b.2 - 42 ≤ p.2 ∧ p.2 < 40 * b.2 + 82}

/-- The window of `b` or a neighbour with `b` or a neighbour lies in the zone of `b`. -/
theorem win_zone {A B b : Cell} (hA : A = b ∨ grid.Adj b A) (hB : B = b ∨ grid.Adj b B) :
    win A B ⊆ zone b := by
  have key : ∀ C, (C = b ∨ grid.Adj b C) → ∀ q ∈ blk C, ∀ p : Cell, |p.1 - q.1| ≤ 2 → |p.2 - q.2| ≤ 2 →
      p ∈ zone b := by
    rintro C hC q ⟨q1, q2, q3, q4⟩ p h1 h2
    rw [abs_le] at h1 h2
    have : (C.1 = b.1 ∧ C.2 = b.2) ∨ (C.1 = b.1 + 1 ∧ C.2 = b.2) ∨ (C.1 = b.1 ∧ C.2 = b.2 + 1) ∨
        (C.1 = b.1 - 1 ∧ C.2 = b.2) ∨ (C.1 = b.1 ∧ C.2 = b.2 - 1) := by
      rcases hC with rfl | hC
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr (fl_adj hC)
    simp only [zone, Set.mem_ofPred_eq]
    omega
  rintro p ⟨q, hq | hq, h1, h2⟩
  · exact key A hA q hq p h1 h2
  · exact key B hB q hq p h1 h2

/-- The colour of a block, one of 25. -/
def col (b : Cell) : ℕ := (b.1 % 5 * 5 + b.2 % 5).toNat

/-- There are 25 colours. -/
theorem col_lt (b : Cell) : col b < 25 := by unfold col; omega

/-- Zones of blocks of one colour are disjoint. -/
theorem zone_disj {b b' : Cell} (hne : b ≠ b') (hc : col b = col b') : Disjoint (zone b) (zone b') := by
  refine Set.disjoint_left.2 ?_
  rintro p ⟨h1, h2, h3, h4⟩ ⟨g1, g2, g3, g4⟩
  unfold col at hc
  exact hne (Prod.ext (by omega) (by omega))

/-- A local run changes nothing outside its window. -/
theorem run_out {c : ℕ} {W S X : Set Cell} (h : LocalRun c W S X) {p : Cell} (hp : p ∉ W) :
    p ∈ X ↔ p ∈ S := by
  obtain ⟨τ, h0, h1, hs⟩ := h
  have key : ∀ t ≤ c, (p ∈ τ t ↔ p ∈ S) := by
    intro t
    induction t with
    | zero => intro _; rw [h0]
    | succ t ih =>
      intro ht
      rw [← ih (by omega)]
      rcases hs t (by omega) with h2 | ⟨a, b, d, h2, h3⟩
      · rw [h2]
      · rw [h3]
        have ha : p ≠ a := fun e => hp (e ▸ h2.start_mem)
        have hb : p ≠ b := fun e => hp (e ▸ h2.end_mem)
        simp [ha, hb]
  rw [← h1]
  exact key c le_rfl

/-- A local run depends only on the modules in its window. -/
theorem run_congr {c : ℕ} {W S S' X : Set Cell} (h : LocalRun c W S X) (he : ∀ p ∈ W, (p ∈ S' ↔ p ∈ S)) :
    ∃ X', LocalRun c W S' X' ∧ ∀ p ∈ W, (p ∈ X' ↔ p ∈ X) := by
  obtain ⟨τ, h0, h1, hs⟩ := h
  refine ⟨{p | (p ∈ W ∧ p ∈ X) ∨ (p ∉ W ∧ p ∈ S')},
    ⟨fun t => {p | (p ∈ W ∧ p ∈ τ t) ∨ (p ∉ W ∧ p ∈ S')}, ?_, by simp only [h1], fun t ht => ?_⟩, ?_⟩
  · ext p
    simp only [Set.mem_ofPred_eq, h0]
    by_cases hp : p ∈ W
    · simp [hp, he p hp]
    · simp [hp]
  · rcases hs t ht with h2 | ⟨a, b, d, h2, h3⟩
    · exact Or.inl (by simp only [h2])
    · refine Or.inr ⟨a, b, d, h2.congr fun p hp => by simp [hp], ?_⟩
      ext p
      simp only [Set.mem_ofPred_eq, h3, Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff]
      have ha : p = a → p ∈ W := fun e => e ▸ h2.start_mem
      have hb : p = b → p ∈ W := fun e => e ▸ h2.end_mem
      tauto
  · intro p hp
    simp [hp]

/-- Local runs in the zones of the blocks of `P`, all from `S`, give `M`. -/
structure Rnd (c : ℕ) (P S M : Set Cell) : Prop where
  run : ∀ b ∈ P, ∃ X, LocalRun c (zone b) S X ∧ ∀ p ∈ zone b, (p ∈ M ↔ p ∈ X)
  out : ∀ p, (∀ b ∈ P, p ∉ zone b) → (p ∈ M ↔ p ∈ S)

/-- The round without runs. -/
theorem Rnd.nil (c : ℕ) (S : Set Cell) : Rnd c ∅ S S :=
  ⟨fun b hb => absurd hb (Set.notMem_empty b), fun _ _ => Iff.rfl⟩

/-- One more run in a zone apart from the others. -/
theorem Rnd.add {c : ℕ} {P S M N X S' M' : Set Cell} {b : Cell} (h : Rnd c P S M)
    (hd : ∀ b' ∈ P, Disjoint (zone b') (zone b)) (hr : LocalRun c (zone b) N X)
    (h1 : ∀ p ∈ zone b, (p ∈ S' ↔ p ∈ N)) (h2 : ∀ p, p ∉ zone b → (p ∈ S' ↔ p ∈ S))
    (h3 : ∀ p ∈ zone b, (p ∈ M' ↔ p ∈ X)) (h4 : ∀ p, p ∉ zone b → (p ∈ M' ↔ p ∈ M)) :
    Rnd c (insert b P) S' M' := by
  refine ⟨?_, fun p hp => ?_⟩
  · rintro b' (rfl | hb')
    · obtain ⟨X', g1, g2⟩ := run_congr hr h1
      exact ⟨X', g1, fun p hp => (h3 p hp).trans (g2 p hp).symm⟩
    · obtain ⟨Y, g1, g2⟩ := h.run b' hb'
      have hn : ∀ p ∈ zone b', p ∉ zone b := fun p hp => Set.disjoint_left.1 (hd b' hb') hp
      obtain ⟨Y', k1, k2⟩ := run_congr g1 fun p hp => h2 p (hn p hp)
      exact ⟨Y', k1, fun p hp => ((h4 p (hn p hp)).trans (g2 p hp)).trans (k2 p hp).symm⟩
  · have hb := hp b (Or.inl rfl)
    rw [h4 p hb, h2 p hb]
    exact h.out p fun b' hb' => hp b' (Or.inr hb')

/-- Runs in disjoint zones are a round of the design. -/
theorem Rnd.opRound {c : ℕ} {P S M : Set Cell} (h : Rnd c P S M) (hf : P.Finite)
    (hd : ∀ b ∈ P, ∀ b' ∈ P, b ≠ b' → Disjoint (zone b) (zone b')) : OpRound c S M := by
  classical
  have hex : ∀ b, ∃ X, b ∈ P → LocalRun c (zone b) S X ∧ ∀ p ∈ zone b, (p ∈ M ↔ p ∈ X) := by
    intro b
    by_cases hb : b ∈ P
    · obtain ⟨X, hX⟩ := h.run b hb
      exact ⟨X, fun _ => hX⟩
    · exact ⟨∅, fun h => absurd h hb⟩
  choose X hX using hex
  have hmem : ∀ i, i ∈ hf.toFinset.image (Encodable.encode : Cell → ℕ) → ∃ b ∈ P, Encodable.encode b = i := by
    intro i hi
    obtain ⟨b, hb, e⟩ := Finset.mem_image.1 hi
    exact ⟨b, hf.mem_toFinset.1 hb, e⟩
  have eq : ∀ (Z : Cell → Set Cell) (b : Cell),
      {p | ∃ b', Encodable.encode b' = Encodable.encode b ∧ p ∈ Z b'} = Z b := by
    intro Z b
    ext p
    constructor
    · rintro ⟨b', h1, h2⟩
      exact Encodable.encode_injective h1 ▸ h2
    · exact fun h1 => ⟨b, rfl, h1⟩
  refine ⟨hf.toFinset.image Encodable.encode, fun i => {p | ∃ b, Encodable.encode b = i ∧ p ∈ X b},
    fun i => {p | ∃ b, Encodable.encode b = i ∧ p ∈ zone b}, ?_, ?_, ?_, ?_⟩
  · intro i hi j hj hne
    obtain ⟨b, hb, rfl⟩ := hmem i hi
    obtain ⟨b', hb', rfl⟩ := hmem j hj
    change Disjoint {p | _} {p | _}
    rw [eq, eq]
    exact hd b hb b' hb' fun e => hne (e ▸ rfl)
  · intro i hi
    obtain ⟨b, hb, rfl⟩ := hmem i hi
    change LocalRun c {p | _} S {p | _}
    rw [eq, eq]
    exact (hX b hb).1
  · intro i hi p hp
    obtain ⟨b, hb, rfl⟩ := hmem i hi
    change p ∈ {p | _} at hp
    change _ ↔ p ∈ {p | _}
    rw [eq] at hp ⊢
    exact (hX b hb).2 p hp
  · intro p hp
    refine h.out p fun b hb hpb => hp (Encodable.encode b) ?_ ⟨b, rfl, hpb⟩
    exact Finset.mem_image_of_mem _ (hf.mem_toFinset.2 hb)

/-- Forwards to a common shape `M`, then backwards to `N`. -/
def Duo (c : ℕ) (P S N : Set Cell) : Prop := ∃ M, Rnd c P S M ∧ Rnd c P N M

/-- One more hole, forwards and backwards in its own zone. -/
theorem Duo.add {c : ℕ} {P S N N' X : Set Cell} {b : Cell} (h : Duo c P S N)
    (hd : ∀ b' ∈ P, Disjoint (zone b') (zone b)) (h1 : LocalRun c (zone b) N X)
    (h2 : LocalRun c (zone b) N' X) : Duo c (insert b P) S N' := by
  obtain ⟨M, hS, hN⟩ := h
  have hout : ∀ p ∈ zone b, ∀ b' ∈ P, p ∉ zone b' := fun p hp b' hb' h3 =>
    Set.disjoint_left.1 (hd b' hb') h3 hp
  refine ⟨{p | (p ∈ zone b ∧ p ∈ X) ∨ (p ∉ zone b ∧ p ∈ M)}, hS.add hd h1 (fun p hp => ?_)
    (fun _ _ => Iff.rfl) (fun p hp => by simp [hp]) (fun p hp => by simp [hp]),
    hN.add hd h2 (fun _ _ => Iff.rfl) (fun p hp => ?_) (fun p hp => by simp [hp]) (fun p hp => by simp [hp])⟩
  · rw [← hS.out p (hout p hp), hN.out p (hout p hp)]
  · rw [← run_out h2 hp, run_out h1 hp]

/-- The forward runs at the same time, then the backward runs at the same time. -/
theorem Duo.parRun {c : ℕ} {P S N : Set Cell} (h : Duo c P S N) (hf : P.Finite)
    (hd : ∀ b ∈ P, ∀ b' ∈ P, b ≠ b' → Disjoint (zone b) (zone b')) (hN : ConnectedShape N) :
    ParRun (c + c) S N := by
  obtain ⟨M, h1, h2⟩ := h
  exact (opStep_parRun (Or.inl (h1.opRound hf hd))).append (opStep_parRun (Or.inr ⟨hN, h2.opRound hf hd⟩))

/-! ## Connected, whatever the holes have done -/

private theorem fl_symm {R : Set Cell} {u v : Cell} (h : Rch R u v) : Rch R v u := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hl ih => exact Relation.ReflTransGen.head ⟨hl.1.symm, hl.2.2, hl.2.1⟩ ih

/-- **The shape is connected while many leaves are half emptied**: every block of the body is thick in `S`,
or it is a leaf on a thick block and holds its living cells and a first part of a filling order. -/
theorem conn_many {σ : St} (hσ : Ok σ) {S : Set Cell} (hrT : Thick S σ.r)
    (hal' : ∀ p ∈ σ.al, p ∉ S → ∃ x, Thick S x ∧ p ∈ spots x)
    (hT : ∀ x ∈ σ.T, Thick S x ∨ ∃ (a : Cell) (m : ℕ) (y : ℕ → Cell) (j : ℕ), Leaf σ a x ∧ Thick S a ∧
      IsOrder 130 a x (σ.al ∩ blk x) m y ∧ j ≤ m ∧ ∀ p ∈ blk x, (p ∈ S ↔ p ∈ σ.al ∨ ∃ i < j, p = y i))
    (hO : ∀ p ∈ S, p ∉ σ.al → ∃ x, p ∈ blk x ∧ (x ∈ σ.T ∨ Thick S x ∧ (σ.al ∩ blk x).Nonempty)) :
    ConnectedShape S := by
  have hblk : ∀ x, Thick S x → Rch S (cen σ.r) (cen x) → ∀ p ∈ S, p ∈ blk x →
      Rch S (cen σ.r) p := fun x h1 h3 p hp hpx => h3.trans (rest_thick h1 hp hpx)
  have htree : ∀ x, Relation.ReflTransGen σ.H.Adj σ.r x →
      (Thick S x ∧ Rch S (cen σ.r) (cen x)) ∨
      ∃ z, Leaf σ z x ∧ Thick S z ∧ Rch S (cen σ.r) (cen z) := by
    intro x hx
    induction hx with
    | refl => exact Or.inl ⟨hrT, Relation.ReflTransGen.refl⟩
    | @tail x x' _ hl ih =>
      rcases ih with ⟨h1, h3⟩ | ⟨z, h1, h2, h4⟩
      · obtain ⟨-, hx'T, hg⟩ := hσ.edge x x' hl
        rcases hT x' hx'T with h4 | ⟨a', m, y, j, h4, -⟩
        · exact Or.inl ⟨h4, h3.trans (rest_next hg h1 h4)⟩
        · obtain rfl := h4.2 x hl
          exact Or.inr ⟨x, h4, h1, h3⟩
      · obtain rfl := h1.2 x' hl.symm
        exact Or.inl ⟨h2, h4⟩
  have hal : ∀ p ∈ σ.al, p ∈ S ∨ ∃ x, Thick S x ∧ p ∈ spots x := fun p hp =>
    (Classical.em (p ∈ S)).imp id (hal' p hp)
  have hlive : ∀ p ∈ σ.al, (p ∈ S ∧ Rch S (cen σ.r) p) ∨
      ∃ x, Thick S x ∧ p ∈ spots x ∧ Rch S (cen σ.r) (cen x) := by
    rcases hσ.att with h0 | ⟨p, hp, hpr⟩
    · intro p hp
      rw [h0] at hp
      exact absurd hp (Set.notMem_empty p)
    have base : (p ∈ S ∧ Rch S (cen σ.r) p) ∨
        ∃ x, Thick S x ∧ p ∈ spots x ∧ Rch S (cen σ.r) (cen x) := by
      by_cases hpb : p ∈ blk σ.r
      · rcases hal p hp with h1 | ⟨x, h1, h3⟩
        · exact Or.inl ⟨h1, rest_thick hrT h1 hpb⟩
        · obtain rfl := blk_unique hpb (spot_nb h3).1.1
          exact Or.inr ⟨_, h1, h3, Relation.ReflTransGen.refl⟩
      · obtain ⟨q, hq, hpq⟩ := hpr.resolve_left hpb
        have hqR : q ∈ S := by
          by_contra hqR
          exact hpb ((spot_nb (hrT ⟨hq, hqR⟩)).2 p hpq.symm).1.1
        rcases hal p hp with h1 | ⟨x, h1, h3⟩
        · exact Or.inl ⟨h1, (rest_thick hrT hqR hq.1).tail ⟨hpq.symm, hqR, h1⟩⟩
        · have h4 := ((spot_nb h3).2 q hpq).1.1
          obtain rfl := blk_unique hq.1 h4
          exact absurd (spot_nb h3).1.1 hpb
    have hc : ConnectedShape σ.al := by
      rcases hσ.alive with h0 | h0
      · rw [h0] at hp
        exact absurd hp (Set.notMem_empty p)
      · exact h0
    intro p' hp'
    have hr := rch_of_conn hc hp hp'
    clear hp'
    induction hr with
    | refl => exact base
    | @tail u v _ hl ih =>
      obtain ⟨g1, g2, g3⟩ := hl
      rcases hal v g3 with h1 | ⟨x, h1, h3⟩
      · refine Or.inl ⟨h1, ?_⟩
        rcases ih with ⟨h4, h5⟩ | ⟨x, h4, h6, h7⟩
        · exact h5.tail ⟨g1, h4, h1⟩
        · exact hblk x h4 h7 v h1 ((spot_nb h6).2 v g1).1.1
      · refine Or.inr ⟨x, h1, h3, ?_⟩
        have h8 := ((spot_nb h3).2 u g1.symm).1.1
        rcases ih with ⟨h4, h5⟩ | ⟨x', -, h6, h7⟩
        · exact h5.trans (fl_symm (rest_thick h1 h4 h8))
        · obtain rfl := blk_unique h8 (spot_nb h6).1.1
          exact h7
  have hlive' : ∀ p ∈ σ.al, p ∈ S → Rch S (cen σ.r) p := by
    intro p hp hpR
    rcases hlive p hp with h1 | ⟨x, h1, h3, h4⟩
    · exact h1.2
    · exact hblk x h1 h4 p hpR (spot_nb h3).1.1
  refine conn_of_rch (cen_mem hrT) fun p hpS => ?_
  by_cases hp : p ∈ σ.al
  · exact hlive' p hp hpS
  obtain ⟨x, hpx, hx⟩ := hO p hpS hp
  by_cases hxf : Thick S x
  · rcases hx with hxT | ⟨-, q, hq, hqx⟩
    · rcases htree x ((SimpleGraph.reachable_iff_reflTransGen _ _).1 (hσ.reach x hxT)) with
        ⟨-, h1⟩ | ⟨z, h1, h2, h4⟩
      · exact hblk x hxf h1 p hpS hpx
      · exact hblk x hxf (h4.trans (rest_next (hσ.edge z x h1.1).2.2 h2 hxf)) p hpS hpx
    · refine hblk x hxf ?_ p hpS hpx
      rcases hlive q hq with ⟨h2, h3⟩ | ⟨x', -, h2, h3⟩
      · exact h3.trans (fl_symm (rest_thick hxf h2 hqx))
      · obtain rfl := blk_unique hqx (spot_nb h2).1.1
        exact h3
  · have hxT : x ∈ σ.T := hx.resolve_right fun h => hxf h.1
    obtain ⟨z, h1, h2, h4⟩ := (htree x ((SimpleGraph.reachable_iff_reflTransGen _ _).1
      (hσ.reach x hxT))).resolve_left fun h => hxf h.1
    obtain ⟨a', m, y, j, g1, -, g3, g4, g5⟩ := (hT x hxT).resolve_left hxf
    obtain rfl := g1.unique h1
    have hzx : a' ≠ x := g1.1.ne
    have hy : ∀ i, i < j → y i ∈ body x ∧ y i ∈ S := by
      intro i hi
      have k := ((g3.cells (y i)).2 ⟨i, hi.trans_le g4, rfl⟩).1
      exact ⟨k, (g5 _ k.1).2 (Or.inr ⟨i, hi, rfl⟩)⟩
    have hlink : ∀ i, i < j → Rch S (cen σ.r) (y i) := by
      intro i
      induction i using Nat.strong_induction_on with
      | _ i ih =>
      intro hi
      have hnot : y i ∉ (σ.al ∩ blk x) ∪ {p | ∃ i' < i, p = y i'} := by
        rintro (k | ⟨i', k1, k2⟩)
        · exact ((g3.cells (y i)).2 ⟨i, hi.trans_le g4, rfl⟩).2 k
        · have := g3.inj i (hi.trans_le g4) i' (k1.trans (hi.trans_le g4)) k2
          omega
      have hsub : (σ.al ∩ blk x) ∪ {p | ∃ i' < i, p = y i'} ⊆ blk x := by
        rintro q (k | ⟨i', k1, rfl⟩)
        · exact k.2
        · exact (hy i' (k1.trans hi)).1.1
      obtain ⟨q, hq, hqa⟩ := next_touch hzx hsub ⟨(hy i hi).1, hnot⟩ (g3.next i (hi.trans_le g4))
      rcases hq with hq | hq | ⟨i', k1, rfl⟩
      · have hqR : q ∈ S := by
          by_contra hqR
          have k := ((spot_nb (h2 ⟨hq, hqR⟩)).2 _ hqa).1.1
          exact hzx (blk_unique k (hy i hi).1.1)
        exact (hblk a' h2 h4 q hqR hq.1).tail ⟨hqa, hqR, (hy i hi).2⟩
      · have hqR := (g5 q hq.2).2 (Or.inl hq.1)
        exact (hlive' q hq.1 hqR).tail ⟨hqa, hqR, (hy i hi).2⟩
      · exact (ih i' k1 (k1.trans hi)).tail ⟨hqa, (hy i' (k1.trans hi)).2, (hy i hi).2⟩
    obtain ⟨i, hi, rfl⟩ := ((g5 p hpx).1 hpS).resolve_left hp
    exact hlink i hi

/-! ## What a hole does in one macro round -/

/-- A third spot of a block. -/
def nook (b : Cell) : Cell := (40 * b.1 + 32, 40 * b.2 + 32)

/-- The third spot is a spot. -/
theorem nook_mem_spots (b : Cell) : nook b ∈ spots b :=
  ⟨8, 8, by norm_num, by norm_num, by norm_num, by norm_num, by simp [nook]⟩

/-- The third spot lies in the body. -/
theorem nook_mem_body (b : Cell) : nook b ∈ body b := by
  simp only [nook, body, blk, Set.mem_ofPred_eq]
  omega

/-- The first and the third spot differ. -/
theorem mid_ne_nook (a b : Cell) : mid a ≠ nook b := by
  intro h
  have h1 : 40 * a.1 + 20 = 40 * b.1 + 32 := congrArg Prod.fst h
  omega

/-- The second and the third spot differ. -/
theorem bay_ne_nook (a b : Cell) : bay a ≠ nook b := by
  intro h
  have h1 : 40 * a.1 + 8 = 40 * b.1 + 32 := congrArg Prod.fst h
  omega

/-- **What the hole of the block `b` does** in one macro round. `L`: the dead modules that leave their
cells; `N`: the block with the hole afterwards; `Q`: the block whose hole at rest is filled. -/
inductive Does (σ : St) (b : Cell) : Set Cell → Set Cell → Set Cell → Prop
  /-- it goes to the next block -/
  | hop {c : Cell} : σ.H.Adj b c → σ.H.dist σ.r c = σ.H.dist σ.r b + 1 → Full σ c → Does σ b ∅ {c} ∅
  /-- it takes the last module of a half emptied leaf that hangs on `b` -/
  | take {c : Cell} {m : ℕ} {y : ℕ → Cell} {j : ℕ} : Leaf σ b c → c ≠ σ.r → ¬ Full σ c →
      IsOrder 130 b c (σ.al ∩ blk c) m y → j < m → (∀ p ∈ blk c, (p ∈ σ.fil ↔ ∃ i < j + 1, p = y i)) →
      Does σ b {y j} ∅ ∅
  /-- it takes a module of the full leaf `b` itself -/
  | one {a : Cell} {m : ℕ} {y : ℕ → Cell} : Leaf σ a b → b ≠ σ.r → b ∉ σ.stay →
      IsOrder 130 a b (σ.al ∩ blk b) (m + 1) y → (∀ p ∈ blk b, (p ∈ σ.fil ↔ ∃ i < m + 1, p = y i)) →
      Does σ b {y m} ∅ ∅
  /-- the same with the hole at rest in `b` -/
  | two {a : Cell} {m : ℕ} {y : ℕ → Cell} : Leaf σ a b → b ≠ σ.r → b ∈ σ.stay →
      IsOrder 130 a b (σ.al ∩ blk b) (m + 2) y → (∀ p ∈ blk b, (p ∈ σ.fil ↔ ∃ i < m + 2, p = y i)) →
      Does σ b {p | p = y m ∨ p = y (m + 1)} ∅ {b}
  /-- it takes a dead corner module of the full leaf `b` -/
  | corner {a g : Cell} : Leaf σ a b → b ≠ σ.r → g ∈ σ.fil → g ∈ blk b → g ∉ body b → Does σ b {g} ∅ ∅

/-- The block `x` is a leaf that holds, besides its living cells, a first part of a filling order. -/
def Dr (σ : St) (fil : Set Cell) (x : Cell) : Prop :=
  ∃ (a : Cell) (m : ℕ) (y : ℕ → Cell) (j : ℕ), Leaf σ a x ∧ x ≠ σ.r ∧
    IsOrder 130 a x (σ.al ∩ blk x) m y ∧ j < m ∧ ∀ p ∈ blk x, (p ∈ fil ↔ ∃ i < j, p = y i)

/-- What a hole takes: nothing, a corner module, or the end of a filling order. -/
theorem Does.lost {σ : St} {b : Cell} {L N Q : Set Cell} (h : Does σ b L N Q) : L = ∅ ∨
    (∃ g, L = {g} ∧ g ∈ blk b ∧ g ∉ body b ∧ g ∈ σ.fil) ∨
    ∃ x, L ⊆ blk x ∧ L ⊆ σ.fil ∧ (x = b ∨ Leaf σ b x ∧ ¬ Full σ x) ∧ Dr σ (σ.fil \ L) x ∧
      (x = b → b ∈ σ.stay → b ∈ Q) := by
  cases h with
  | hop h1 h2 h3 => exact Or.inl rfl
  | corner h1 h2 h3 h4 h5 => exact Or.inr (Or.inl ⟨_, rfl, h4, h5, h3⟩)
  | @take c m y j h1 h2 h3 h4 h5 h6 =>
    have hy : y j ∈ blk c := ((h4.cells (y j)).2 ⟨j, h5, rfl⟩).1.1
    refine Or.inr (Or.inr ⟨c, ?_, ?_, Or.inr ⟨h1, h3⟩, ⟨b, m, y, j, h1, h2, h4, h5, fun p hp => ?_⟩, ?_⟩)
    · rintro _ rfl; exact hy
    · rintro _ rfl; exact (h6 _ hy).2 ⟨j, by omega, rfl⟩
    · rw [Set.mem_sdiff, h6 p hp, Set.mem_singleton_iff]
      constructor
      · rintro ⟨⟨i, hi, rfl⟩, hne⟩
        exact ⟨i, lt_of_le_of_ne (by omega) fun e => hne (by rw [e]), rfl⟩
      · rintro ⟨i, hi, rfl⟩
        exact ⟨⟨i, by omega, rfl⟩, fun e => by have := h4.inj i (by omega) j h5 e; omega⟩
    · rintro rfl; exact absurd rfl h1.1.ne
  | @one a m y h1 h2 h3 h4 h5 =>
    have hy : y m ∈ blk b := ((h4.cells (y m)).2 ⟨m, by omega, rfl⟩).1.1
    refine Or.inr (Or.inr ⟨b, ?_, ?_, Or.inl rfl, ⟨a, m + 1, y, m, h1, h2, h4, by omega, fun p hp => ?_⟩,
      fun _ h => absurd h h3⟩)
    · rintro _ rfl; exact hy
    · rintro _ rfl; exact (h5 _ hy).2 ⟨m, by omega, rfl⟩
    · rw [Set.mem_sdiff, h5 p hp, Set.mem_singleton_iff]
      constructor
      · rintro ⟨⟨i, hi, rfl⟩, hne⟩
        exact ⟨i, lt_of_le_of_ne (by omega) fun e => hne (by rw [e]), rfl⟩
      · rintro ⟨i, hi, rfl⟩
        exact ⟨⟨i, by omega, rfl⟩, fun e => by have := h4.inj i (by omega) m (by omega) e; omega⟩
  | @two a m y h1 h2 h3 h4 h5 =>
    have hy : y m ∈ blk b := ((h4.cells (y m)).2 ⟨m, by omega, rfl⟩).1.1
    have hy' : y (m + 1) ∈ blk b := ((h4.cells (y (m + 1))).2 ⟨m + 1, by omega, rfl⟩).1.1
    refine Or.inr (Or.inr ⟨b, ?_, ?_, Or.inl rfl, ⟨a, m + 2, y, m, h1, h2, h4, by omega, fun p hp => ?_⟩,
      fun _ _ => rfl⟩)
    · rintro _ (rfl | rfl)
      · exact hy
      · exact hy'
    · rintro _ (rfl | rfl)
      · exact (h5 _ hy).2 ⟨m, by omega, rfl⟩
      · exact (h5 _ hy').2 ⟨m + 1, by omega, rfl⟩
    · rw [Set.mem_sdiff, h5 p hp, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨⟨i, hi, rfl⟩, hne⟩
        refine ⟨i, ?_, rfl⟩
        have e1 : i ≠ m := fun e => hne (Or.inl (by rw [e]))
        have e2 : i ≠ m + 1 := fun e => hne (Or.inr (by rw [e]))
        omega
      · rintro ⟨i, hi, rfl⟩
        refine ⟨⟨i, by omega, rfl⟩, ?_⟩
        rintro (e | e)
        · have := h4.inj i (by omega) m (by omega) e; omega
        · have := h4.inj i (by omega) (m + 1) (by omega) e; omega

/-- The hole goes to a full child. -/
theorem Does.new {σ : St} {b c : Cell} {L N Q : Set Cell} (h : Does σ b L N Q) (hc : c ∈ N) :
    σ.H.Adj b c ∧ σ.H.dist σ.r c = σ.H.dist σ.r b + 1 ∧ Full σ c := by
  cases h with
  | hop h1 h2 h3 => obtain rfl := hc; exact ⟨h1, h2, h3⟩
  | _ => exact absurd hc (Set.notMem_empty c)

/-- A hole at rest is filled only in the block itself. -/
theorem Does.rest {σ : St} {b c : Cell} {L N Q : Set Cell} (h : Does σ b L N Q) (hc : c ∈ Q) :
    c = b ∧ b ∈ σ.stay := by
  cases h with
  | two h1 h2 h3 => exact ⟨hc, h3⟩
  | _ => exact absurd hc (Set.notMem_empty c)

/-- The holes of `P`, all holes on their way in the body, and what they do. -/
structure Acts (σ : St) (P : Set Cell) (L N Q : Cell → Set Cell) : Prop where
  ok : Ok σ
  mem : ∀ b, b ∈ P ↔ b ∈ σ.hol ∧ b ∈ σ.T
  act : ∀ b ∈ P, Does σ b (L b) (N b) (Q b)

/-- The state after the holes of `D` have moved. -/
def aft (σ : St) (L N Q : Cell → Set Cell) (D : Set Cell) : St where
  al := σ.al
  fil := {p | p ∈ σ.fil ∧ ∀ b ∈ D, p ∉ L b}
  hol := {c | (c ∈ σ.hol ∧ c ∉ D) ∨ ∃ b ∈ D, c ∈ N b}
  stay := {c | c ∈ σ.stay ∧ ∀ b ∈ D, c ∉ Q b}
  T := σ.T
  H := σ.H
  r := σ.r

/-- A full block is thick. -/
theorem Full.thick {σ : St} {x : Cell} (h : Full σ x) : Thick σ.shape x := by
  intro p hp
  by_contra hs
  refine hp.2 ⟨h hp.1, ?_⟩
  rintro (⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩)
  · obtain rfl := blk_unique (mid_mem_body a).1 hp.1.1
    exact hs (mid_mem_spots _)
  · obtain rfl := blk_unique (bay_mem_body a).1 hp.1.1
    exact hs (bay_mem_spots _)

/-- The middle spot is full if no hole is there. -/
theorem mid_mem_shape {σ : St} {x : Cell} (h : Full σ x) (hx : x ∉ σ.hol) : mid x ∈ σ.shape := by
  refine ⟨h (mid_mem_body x), ?_⟩
  rintro (⟨a, ha, e⟩ | ⟨a, -, e⟩)
  · exact hx (mid_inj e ▸ ha)
  · exact mid_ne_bay _ _ e

/-- The third spot of a full block is full. -/
theorem nook_mem_shape {σ : St} {x : Cell} (h : Full σ x) : nook x ∈ σ.shape := by
  refine ⟨h (nook_mem_body x), ?_⟩
  rintro (⟨a, -, e⟩ | ⟨a, -, e⟩)
  · exact mid_ne_nook _ _ e.symm
  · exact bay_ne_nook _ _ e.symm

/-- A hole on its way is empty. -/
theorem mid_notMem_shape {σ : St} {x : Cell} (hx : x ∈ σ.hol) : mid x ∉ σ.shape :=
  fun h => h.2 (Or.inl ⟨x, hx, rfl⟩)

/-- A hole at rest is empty. -/
theorem bay_notMem_shape {σ : St} {x : Cell} (hx : x ∈ σ.stay) : bay x ∉ σ.shape :=
  fun h => h.2 (Or.inr ⟨x, hx, rfl⟩)

/-- The modules in one block. -/
theorem mem_shape_blk {σ : St} {x p : Cell} (hp : p ∈ blk x) :
    p ∈ σ.shape ↔ (p ∈ σ.al ∨ p ∈ σ.fil) ∧ ¬ (x ∈ σ.hol ∧ p = mid x) ∧ ¬ (x ∈ σ.stay ∧ p = bay x) := by
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun h => h2 (Or.inl ⟨x, h⟩), fun h => h2 (Or.inr ⟨x, h⟩)⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, ?_⟩
    rintro (⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩)
    · obtain rfl := blk_unique (mid_mem_body a).1 hp
      exact h2 ⟨ha, rfl⟩
    · obtain rfl := blk_unique (bay_mem_body a).1 hp
      exact h3 ⟨ha, rfl⟩

section Acts

variable {σ : St} {P : Set Cell} {L N Q : Cell → Set Cell}

/-- A block with a hole is full. -/
theorem Acts.full (h : Acts σ P L N Q) {b : Cell} (hb : b ∈ P) : Full σ b :=
  (h.ok.hole b (Or.inl ((h.mem b).1 hb).1)).1

/-- No two holes on their way are at distance at most 2. -/
theorem Acts.far (h : Acts σ P L N Q) {b b' : Cell} (hb : b ∈ P) (hb' : b' ∈ P)
    (hd : σ.H.dist b b' ≤ 2) : b = b' := by
  by_contra hne
  have := h.ok.gap b ((h.mem b).1 hb).1 b' ((h.mem b').1 hb').1 ((h.mem b).1 hb).2 ((h.mem b').1 hb').2 hne
  omega

/-- The modules taken lie in the block itself or in a half emptied leaf that hangs on it. -/
theorem Acts.lost_blk (h : Acts σ P L N Q) {b p : Cell} (hb : b ∈ P) (hp : p ∈ L b) :
    p ∈ σ.fil ∧ ∃ x, p ∈ blk x ∧ (x = b ∨ Leaf σ b x ∧ ¬ Full σ x) := by
  rcases (h.act b hb).lost with h1 | ⟨g, h1, h2, h3, h4⟩ | ⟨x, h1, h2, h3, -⟩
  · rw [h1] at hp; exact absurd hp (Set.notMem_empty p)
  · rw [h1] at hp; obtain rfl := hp; exact ⟨h4, b, h2, Or.inl rfl⟩
  · exact ⟨h2 hp, x, h1 hp, h3⟩

/-- Different holes take modules from different blocks. -/
theorem Acts.sep (h : Acts σ P L N Q) {b b' x p : Cell} (hb : b ∈ P) (hb' : b' ∈ P) (hp : p ∈ L b')
    (hpx : p ∈ blk x) (hx : x = b ∨ Leaf σ b x ∧ ¬ Full σ x) : b' = b := by
  obtain ⟨-, x', h1, h2⟩ := h.lost_blk hb' hp
  obtain rfl := blk_unique hpx h1
  rcases hx with rfl | ⟨h3, h4⟩ <;> rcases h2 with h5 | ⟨h5, h6⟩
  · exact h5.symm
  · exact absurd (h.full hb) h6
  · rw [h5] at h4; exact absurd (h.full hb') h4
  · exact h5.unique h3

/-- **The blocks after the holes of `D` have moved.** -/
theorem Acts.status (h : Acts σ P L N Q) {D : Set Cell} (hD : D ⊆ P) {x : Cell}
    (hx : Full σ x ∨ x ∈ σ.T) : (Full σ x ∧ Full (aft σ L N Q D) x) ∨
      (Dr σ (aft σ L N Q D).fil x ∧ x ∈ σ.T ∧ (Full σ x → x ∈ D ∧ (x ∈ σ.stay → x ∈ Q x))) := by
  by_cases hq : ∃ b ∈ D, ∃ p ∈ L b, p ∈ body x
  · obtain ⟨b, hb, p, hp, hpx⟩ := hq
    rcases (h.act b (hD hb)).lost with h1 | ⟨g, h1, h2, h3, h4⟩ | ⟨x', h1, h2, h3, h4, h5⟩
    · rw [h1] at hp; exact absurd hp (Set.notMem_empty p)
    · rw [h1] at hp; obtain rfl := hp
      obtain rfl := blk_unique hpx.1 h2
      exact absurd hpx h3
    · obtain rfl := blk_unique hpx.1 (h1 hp)
      obtain ⟨a, m, y, j, k1, k2, k3, k4, k5⟩ := h4
      refine Or.inr ⟨⟨a, m, y, j, k1, k2, k3, k4, fun q hq => ?_⟩, (h.ok.edge _ _ k1.1).2.1, fun hf => ?_⟩
      · rw [← k5 q hq]
        constructor
        · exact fun k => ⟨k.1, k.2 b hb⟩
        · refine fun k => ⟨k.1, fun b' hb' hqb => k.2 ?_⟩
          rwa [← h.sep (hD hb) (hD hb') hqb hq h3]
      · obtain rfl := h3.resolve_right fun k => k.2 hf
        exact ⟨hb, h5 rfl⟩
  · have hno : ∀ p ∈ body x, p ∈ σ.fil → p ∈ (aft σ L N Q D).fil := fun p hp hpf =>
      ⟨hpf, fun b hb hpb => hq ⟨b, hb, p, hpb, hp⟩⟩
    by_cases hf : Full σ x
    · exact Or.inl ⟨hf, fun p hp => (hf hp).imp id (hno p hp)⟩
    · have hxT := hx.resolve_left hf
      obtain ⟨a, m, y, j, k1, k2, k3, k4, k5⟩ := (h.ok.part x hxT).resolve_left hf
      refine Or.inr ⟨⟨a, m, y, j, k1, fun e => hf (e ▸ h.ok.rootFull), k3, k4, fun p hp => ?_⟩, hxT,
        fun k => absurd k hf⟩
      rw [← k5 p hp]
      refine ⟨fun k => k.1, fun k => hno p ?_ k⟩
      obtain ⟨i, hi, rfl⟩ := (k5 p hp).1 k
      exact ((k3.cells _).2 ⟨i, hi.trans k4, rfl⟩).1

/-- A half emptied leaf is not full. -/
theorem Dr.notFull {D : Set Cell} {x : Cell} (h : Dr σ (aft σ L N Q D).fil x) :
    ¬ Full (aft σ L N Q D) x := by
  obtain ⟨a, m, y, j, k1, k2, k3, k4, k5⟩ := h
  intro hf
  have h1 := (k3.cells (y j)).2 ⟨j, k4, rfl⟩
  rcases hf h1.1 with h2 | h2
  · exact h1.2 ⟨h2, h1.1.1⟩
  · obtain ⟨i, hi, e⟩ := (k5 _ h1.1.1).1 h2
    have := k3.inj j k4 i (hi.trans k4) e
    omega

/-- The block on which a leaf hangs stays full. -/
theorem Acts.parent (h : Acts σ P L N Q) {D : Set Cell} (hD : D ⊆ P) {a x : Cell} (hl : Leaf σ a x)
    (hx : x ≠ σ.r) : Full (aft σ L N Q D) a := by
  rcases h.status hD (Or.inr (h.ok.edge _ _ hl.1).1) with h1 | ⟨⟨z, m, y, j, k1, k2, -⟩, -⟩
  · exact h1.2
  · exact (h.ok.no_two hl hx k1 k2).elim

/-- Holes lie in full blocks. -/
theorem Acts.hole_full (h : Acts σ P L N Q) {D : Set Cell} (hD : D ⊆ P) {x : Cell}
    (hx : x ∈ (aft σ L N Q D).hol ∨ x ∈ (aft σ L N Q D).stay) : Full σ x ∧ Full (aft σ L N Q D) x := by
  have key : Full σ x → (x ∈ D → x ∈ σ.stay ∧ x ∉ Q x) → Full σ x ∧ Full (aft σ L N Q D) x := by
    intro hf hn
    rcases h.status hD (Or.inl hf) with h1 | ⟨-, -, h1⟩
    · exact h1
    · obtain ⟨h2, h3⟩ := h1 hf
      exact absurd (h3 (hn h2).1) (hn h2).2
  rcases hx with (⟨h1, h2⟩ | ⟨b, hb, h1⟩) | ⟨h1, h2⟩
  · exact key (h.ok.hole x (Or.inl h1)).1 fun h3 => absurd h3 h2
  · obtain ⟨k1, -, k2⟩ := (h.act b (hD hb)).new h1
    refine key k2 fun h3 => ?_
    have := h.far (hD hb) (hD h3) ((dist_one k1).trans (by norm_num))
    exact absurd this k1.ne
  · exact key (h.ok.hole x (Or.inr h1)).1 fun h3 => ⟨h1, h2 x h3⟩

/-- **The shape is connected after the moves of the holes of `D`.** -/
theorem Acts.conn (h : Acts σ P L N Q) {D : Set Cell} (hD : D ⊆ P) :
    ConnectedShape (aft σ L N Q D).shape := by
  refine conn_many h.ok ?_ ?_ ?_ ?_
  · rcases h.status hD (Or.inr h.ok.root) with h1 | ⟨⟨z, m, y, j, k1, k2, -⟩, -⟩
    · exact h1.2.thick
    · exact absurd rfl k2
  · intro p hp hpS
    have hq : (∃ b ∈ (aft σ L N Q D).hol, p = mid b) ∨ ∃ b ∈ (aft σ L N Q D).stay, p = bay b := by
      by_contra hn
      exact hpS ⟨Or.inl hp, hn⟩
    rcases hq with ⟨b, hb, rfl⟩ | ⟨b, hb, rfl⟩
    · exact ⟨b, (h.hole_full hD (Or.inl hb)).2.thick, mid_mem_spots b⟩
    · exact ⟨b, (h.hole_full hD (Or.inr hb)).2.thick, bay_mem_spots b⟩
  · intro x hx
    rcases h.status hD (Or.inr hx) with h1 | ⟨hdr, -, -⟩
    · exact Or.inl h1.2.thick
    · have hn := hdr.notFull
      obtain ⟨a, m, y, j, k1, k2, k3, k4, k5⟩ := hdr
      refine Or.inr ⟨a, m, y, j, k1, (h.parent hD k1 k2).thick, k3, k4.le, fun p hp => ?_⟩
      rw [mem_shape_blk hp, ← k5 p hp]
      have n1 : x ∉ (aft σ L N Q D).hol := fun k => hn (h.hole_full hD (Or.inl k)).2
      have n2 : x ∉ (aft σ L N Q D).stay := fun k => hn (h.hole_full hD (Or.inr k)).2
      simp only [n1, n2, false_and, not_false_eq_true, and_true]
      rfl
  · intro p hp hpa
    have hpf := (hp.1.resolve_left hpa).1
    obtain ⟨x, hx, hpx⟩ := h.ok.home p hpf
    refine ⟨x, hpx, ?_⟩
    by_cases hxT : x ∈ σ.T
    · exact Or.inl hxT
    · obtain ⟨k1, k2⟩ := h.ok.hole x (hx.resolve_left hxT)
      rcases h.status hD (Or.inl k1) with h1 | ⟨-, h1, -⟩
      · exact Or.inr ⟨h1.2.thick, (k2 hxT).1⟩
      · exact absurd h1 hxT

/-- The shapes are finite. -/
theorem aft_finite (h : Ok σ) (D : Set Cell) : (aft σ L N Q D).shape.Finite :=
  h.fin.subset fun _ hp => hp.1.imp id fun k => k.1

/-- **The shape after one more hole has moved.** -/
theorem Acts.shape_insert (h : Acts σ P L N Q) {D : Set Cell} (hD : D ⊆ P) {b : Cell} (hb : b ∈ P)
    (hbD : b ∉ D) (p : Cell) : p ∈ (aft σ L N Q (insert b D)).shape ↔
      (p ∈ (aft σ L N Q D).shape ∨ p = mid b ∨ (b ∈ Q b ∧ p = bay b)) ∧ p ∉ L b ∧ ∀ c ∈ N b, p ≠ mid c := by
  have hbh := ((h.mem b).1 hb).1
  have hf := h.full hb
  have hnl : ∀ p ∈ body b, ∀ b' ∈ D, p ∉ L b' := fun p hp b' hb' hpb =>
    hbD (h.sep hb (hD hb') hpb hp.1 (Or.inl rfl) ▸ hb')
  have hnn : ∀ b' ∈ D, b ∉ N b' := fun b' hb' hn => by
    have h1 := ((h.act b' (hD hb')).new hn).1
    exact h1.ne (h.far (hD hb') hb ((dist_one h1).trans (by norm_num)))
  have hnb : b ∉ N b := fun hn => ((h.act b hb).new hn).1.ne rfl
  constructor
  · rintro ⟨h1, h2⟩
    have hU : p ∈ (aft σ L N Q D).al ∪ (aft σ L N Q D).fil :=
      h1.imp id fun k => ⟨k.1, fun b' hb' => k.2 b' (Or.inr hb')⟩
    refine ⟨?_, ?_, fun c hc e => h2 (Or.inl ⟨c, Or.inr ⟨b, Or.inl rfl, hc⟩, e⟩)⟩
    · by_contra hn
      have hq : (∃ c ∈ (aft σ L N Q D).hol, p = mid c) ∨ ∃ c ∈ (aft σ L N Q D).stay, p = bay c := by
        by_contra hn'
        exact hn (Or.inl ⟨hU, hn'⟩)
      rcases hq with ⟨c, ⟨k1, k2⟩ | ⟨b', k1, k2⟩, e⟩ | ⟨c, ⟨k1, k2⟩, e⟩
      · by_cases hcb : c = b
        · exact hn (Or.inr (Or.inl (hcb ▸ e)))
        · exact h2 (Or.inl ⟨c, Or.inl ⟨k1, fun k => k.elim hcb k2⟩, e⟩)
      · exact h2 (Or.inl ⟨c, Or.inr ⟨b', Or.inr k1, k2⟩, e⟩)
      · by_cases hcb : c ∈ Q b
        · obtain rfl := ((h.act b hb).rest hcb).1
          exact hn (Or.inr (Or.inr ⟨hcb, e⟩))
        · refine h2 (Or.inr ⟨c, ⟨k1, ?_⟩, e⟩)
          rintro b' (rfl | hb')
          · exact hcb
          · exact k2 b' hb'
    · rcases h1 with h1 | h1
      · exact fun k => Set.disjoint_left.1 h.ok.dis h1 (h.lost_blk hb k).1
      · exact h1.2 b (Or.inl rfl)
  · rintro ⟨h1, h2, h3⟩
    have hU : p ∈ σ.al ∪ σ.fil ∧ (p ∈ σ.fil → ∀ b' ∈ D, p ∉ L b') := by
      rcases h1 with h1 | rfl | ⟨-, rfl⟩
      · refine ⟨h1.1.imp id fun k => k.1, fun hp => ?_⟩
        exact (h1.1.resolve_left fun k => Set.disjoint_left.1 h.ok.dis k hp).2
      · exact ⟨hf (mid_mem_body b), fun _ => hnl _ (mid_mem_body b)⟩
      · exact ⟨hf (bay_mem_body b), fun _ => hnl _ (bay_mem_body b)⟩
    refine ⟨hU.1.imp id fun k => ⟨k, ?_⟩, ?_⟩
    · rintro b' (rfl | hb')
      · exact h2
      · exact hU.2 k b' hb'
    · rintro (⟨c, ⟨k1, k2⟩ | ⟨b', rfl | k1, k2⟩, e⟩ | ⟨c, ⟨k1, k2⟩, e⟩)
      · rcases h1 with h1 | rfl | ⟨-, rfl⟩
        · exact h1.2 (Or.inl ⟨c, Or.inl ⟨k1, fun k => k2 (Or.inr k)⟩, e⟩)
        · exact k2 (Or.inl (mid_inj e).symm)
        · exact mid_ne_bay _ _ e.symm
      · exact h3 c k2 e
      · rcases h1 with h1 | rfl | ⟨-, rfl⟩
        · exact h1.2 (Or.inl ⟨c, Or.inr ⟨b', k1, k2⟩, e⟩)
        · exact hnn b' k1 (mid_inj e ▸ k2)
        · exact mid_ne_bay _ _ e.symm
      · rcases h1 with h1 | rfl | ⟨k3, rfl⟩
        · exact h1.2 (Or.inr ⟨c, ⟨k1, fun b' hb' => k2 b' (Or.inr hb')⟩, e⟩)
        · exact mid_ne_bay _ _ e
        · exact k2 b (Or.inl rfl) (bay_inj e ▸ k3)

end Acts

/-! ## One hole moves -/

/-- A block stays thick if only spots become empty. -/
theorem thick_mono {S S' : Set Cell} {A : Cell} (h : Thick S A) (hs : ∀ p ∈ body A, p ∉ spots A → p ∈ S → p ∈ S') :
    Thick S' A := by
  intro p hp
  by_contra hn
  exact hp.2 (hs p hp.1 hn (by_contra fun k => hn (h ⟨hp.1, k⟩)))

/-- Set identity for `Does.two`: the holes go through `a` and `k`. -/
theorem mem_two {S : Set Cell} {a k m b y y' : Cell} (ha : a ∈ S) (hk : k ∈ S) (h1 : a ≠ m) (h2 : a ≠ b)
    (h3 : a ≠ y) (h4 : a ≠ y') (h5 : a ≠ k) (g1 : k ≠ m) (g2 : k ≠ b) (g3 : k ≠ y) (g4 : k ≠ y') (p : Cell) :
    p ∈ insert k (insert a (insert b (insert m (S \ {a}) \ {k}) \ {y'}) \ {y}) ↔
      (p ∈ S ∨ p = m ∨ p = b) ∧ ¬ (p = y ∨ p = y') := by
  by_cases e1 : p = a
  · subst e1; simp [ha, h1, h2, h3, h4, h5]
  by_cases e2 : p = k
  · subst e2; simp [hk, g1, g2, g3, g4]
  simp only [Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff, e1, e2, false_or, not_false_eq_true,
    and_true]
  tauto

/-- Set identity for `Does.corner` with a hole at rest. -/
theorem mem_corner {S : Set Cell} {a k m b g : Cell} (ha : a ∈ S) (hk : k ∈ S) (hb : b ∉ S) (h1 : a ≠ m)
    (h2 : a ≠ b) (h3 : a ≠ g) (h5 : a ≠ k) (g1 : k ≠ m) (g2 : k ≠ b) (g3 : k ≠ g) (h6 : b ≠ m) (p : Cell) :
    p ∈ insert k (insert a (insert b (insert m (S \ {a}) \ {k}) \ {g}) \ {b}) ↔
      (p ∈ S ∨ p = m) ∧ p ≠ g := by
  by_cases e1 : p = a
  · subst e1; simp [ha, h1, h2, h3, h5]
  by_cases e2 : p = k
  · subst e2; simp [hk, g1, g2, g3]
  by_cases e3 : p = b
  · subst e3; simp [hb, h6, e2]
  simp only [Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff, e1, e2, e3, false_or,
    not_false_eq_true, and_true]
  tauto

/-- One hole has gone to `a`: the modules elsewhere. -/
theorem mem_hop_one {S : Set Cell} {a m p : Cell} (h : p ≠ a) : p ∈ insert m (S \ {a}) ↔ p ∈ S ∨ p = m := by
  simp [h, or_comm]

/-- Two holes have gone to `a` and `k`: the modules elsewhere. -/
theorem mem_hop_two {S : Set Cell} {a k m b p : Cell} (h : p ≠ a) (h' : p ≠ k) :
    p ∈ insert b (insert m (S \ {a}) \ {k}) ↔ p ∈ S ∨ p = m ∨ p = b := by
  simp only [Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff, h, h', not_false_eq_true, and_true]
  tauto

/-- Set identity for `Does.corner` without a hole at rest. -/
theorem mem_corner_one {S : Set Cell} {a m g : Cell} (ha : a ∈ S) (h1 : a ≠ m) (h3 : a ≠ g) (p : Cell) :
    p ∈ insert a (insert m (S \ {a}) \ {g}) ↔ (p ∈ S ∨ p = m) ∧ p ≠ g := by
  by_cases e1 : p = a
  · subst e1; simp [ha, h1, h3]
  simp only [Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff, e1, false_or, not_false_eq_true,
    and_true]
  tauto

section Steps

variable {σ : St} {P : Set Cell} {L N Q : Cell → Set Cell}

/-- The next block away from the root has no hole on its way. -/
theorem Acts.child_free (h : Acts σ P L N Q) {D : Set Cell} (hD : D ⊆ P) {b c : Cell} (hb : b ∈ P)
    (hbD : b ∉ D) (h1 : σ.H.Adj b c) (h2 : σ.H.dist σ.r c = σ.H.dist σ.r b + 1) :
    c ∉ (aft σ L N Q D).hol ∧ c ∉ P := by
  have hcP : c ∉ P := fun k => h1.ne (h.far hb k ((dist_one h1).trans (by norm_num)))
  refine ⟨?_, hcP⟩
  rintro (⟨k, -⟩ | ⟨b', hb', k⟩)
  · exact hcP ((h.mem c).2 ⟨k, (h.ok.edge _ _ h1).2.1⟩)
  · obtain ⟨k1, k2, -⟩ := (h.act b' (hD hb')).new k
    exact hbD (h.ok.par h1 k1 h2 k2 ▸ hb')

/-- The block on which a leaf with a hole hangs has no hole on its way. -/
theorem Acts.parent_free (h : Acts σ P L N Q) {D : Set Cell} (hD : D ⊆ P) {a b : Cell} (hb : b ∈ P)
    (hbD : b ∉ D) (h1 : σ.H.Adj a b) : a ∉ (aft σ L N Q D).hol := by
  rintro (⟨k, -⟩ | ⟨b', hb', k⟩)
  · exact h1.ne (h.far ((h.mem a).2 ⟨k, (h.ok.edge _ _ h1).1⟩) hb ((dist_one h1).trans (by norm_num)))
  · exact hbD (h.far (hD hb') hb (dist_two ((h.act b' (hD hb')).new k).1 h1) ▸ hb')

/-- The content of a block with a hole that has not moved yet. -/
theorem Acts.content (h : Acts σ P L N Q) {D : Set Cell} (hD : D ⊆ P) {b : Cell} (hb : b ∈ P)
    (hbD : b ∉ D) {p : Cell} (hp : p ∈ blk b) :
    (p ∈ (aft σ L N Q D).shape ∨ p = mid b ∨ (b ∈ σ.stay ∧ p = bay b)) ↔ p ∈ σ.al ∨ p ∈ σ.fil := by
  have hU : (p ∈ (aft σ L N Q D).al ∨ p ∈ (aft σ L N Q D).fil) ↔ p ∈ σ.al ∨ p ∈ σ.fil :=
    or_congr Iff.rfl ⟨fun k => k.1, fun k => ⟨k, fun b' hb' hpb =>
      hbD (h.sep hb (hD hb') hpb hp (Or.inl rfl) ▸ hb')⟩⟩
  have hs : b ∈ (aft σ L N Q D).stay → b ∈ σ.stay := fun k => k.1
  constructor
  · rintro (k | rfl | ⟨-, rfl⟩)
    · exact hU.1 k.1
    · exact h.full hb (mid_mem_body b)
    · exact h.full hb (bay_mem_body b)
  · intro k
    by_cases h1 : p = mid b
    · exact Or.inr (Or.inl h1)
    by_cases h2 : b ∈ σ.stay ∧ p = bay b
    · exact Or.inr (Or.inr h2)
    · exact Or.inl ((mem_shape_blk hp).2 ⟨hU.2 k, fun h3 => h1 h3.2, fun h3 => h2 ⟨hs h3.1, h3.2⟩⟩)

/-- The hole at rest is still there before the hole on its way has moved. -/
theorem Acts.stay_mem (h : Acts σ P L N Q) {D : Set Cell} (hD : D ⊆ P) {b : Cell} (hbD : b ∉ D)
    (hs : b ∈ σ.stay) : b ∈ (aft σ L N Q D).stay :=
  ⟨hs, fun b' hb' k => hbD (((h.act b' (hD hb')).rest k).1 ▸ hb')⟩

/-- **One hole moves**, forwards and then backwards in its zone; the corners are treated apart. -/
theorem Acts.step (h : Acts σ P L N Q) {D : Set Cell} (hD : D ⊆ P) {b : Cell} (hb : b ∈ P)
    (hbD : b ∉ D) (hnc : ∀ p ∈ L b, p ∉ corners) : ∃ X,
      LocalRun 304 (zone b) (aft σ L N Q D).shape X ∧
      LocalRun 304 (zone b) (aft σ L N Q (insert b D)).shape X := by
  have hs := h.shape_insert hD hb hbD
  have hct := fun p hp => h.content hD hb hbD (p := p) hp
  have hbh : b ∈ (aft σ L N Q D).hol := Or.inl ⟨((h.mem b).1 hb).1, hbD⟩
  have hmb := mid_notMem_shape hbh
  have hTb := (h.hole_full hD (Or.inl hbh)).2.thick
  have ha := h.act b hb
  have hst := h.stay_mem hD (b := b) hbD
  have hpar : ∀ a, Leaf σ a b → b ≠ σ.r → Thick (aft σ L N Q D).shape a ∧
      mid a ∈ (aft σ L N Q D).shape ∧ nook a ∈ (aft σ L N Q D).shape := fun a h1 h2 =>
    ⟨(h.parent hD h1 h2).thick, mid_mem_shape (h.parent hD h1 h2) (h.parent_free hD hb hbD h1.1),
      nook_mem_shape (h.parent hD h1 h2)⟩
  have hchild := fun c => h.child_free hD (c := c) hb hbD
  have hhf := fun x => h.hole_full hD (x := x)
  have hstat := fun x => h.status hD (x := x)
  have hsep := fun b' x p (hb' : b' ∈ D) => h.sep (b' := b') (x := x) (p := p) hb (hD hb')
  have hfil : ∀ p, p ∈ (aft σ L N Q D).fil ↔ p ∈ σ.fil ∧ ∀ b ∈ D, p ∉ L b := fun _ => Iff.rfl
  have hal : (aft σ L N Q D).al = σ.al := rfl
  obtain ⟨S, hS⟩ : ∃ S, S = (aft σ L N Q D).shape := ⟨_, rfl⟩
  obtain ⟨S', hS'⟩ : ∃ S', S' = (aft σ L N Q (insert b D)).shape := ⟨_, rfl⟩
  obtain ⟨l, hl⟩ : ∃ l, l = L b := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n, n = N b := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = Q b := ⟨_, rfl⟩
  rw [← hl, ← hn, ← hq] at ha
  simp only [← hl, ← hn, ← hq, ← hS, ← hS'] at hs hnc
  simp only [← hS] at hct hmb hTb hpar
  rw [← hS, ← hS']
  have nb : ∀ {u v : Cell}, u ≠ v → ∀ {p p' : Cell}, p ∈ blk u → p' ∈ blk v → p ≠ p' :=
    fun huv _ _ h1 h2 e => huv (blk_unique h1 (e ▸ h2))
  have mb : ∀ x, mid x ∈ blk x := fun x => (mid_mem_body x).1
  have bb : ∀ x, bay x ∈ blk x := fun x => (bay_mem_body x).1
  have kb : ∀ x, nook x ∈ blk x := fun x => (nook_mem_body x).1
  cases ha with
  | @hop c h1 h2 h3 =>
    obtain ⟨g1, g2⟩ := hchild c h1 h2
    have hg := (h.ok.edge _ _ h1).2.2
    have hfc : Full (aft σ L N Q D) c := by
      rcases hstat c (Or.inl h3) with k | ⟨-, -, k⟩
      · exact k.2
      · exact absurd (hD (k h3).1) g2
    have hmc : mid c ∈ S := hS ▸ mid_mem_shape hfc g1
    have hrun := hopAt S b c (mid b) (mid c) (Or.inr hg) hTb (hS ▸ hfc.thick) (mid_mem_spots b) hmb
      (mid_mem_spots c) hmc
    refine ⟨S', ?_, LocalRun.idle _ _ _⟩
    have e : S' = insert (mid b) (S \ {mid c}) := by
      ext p
      have k : p = mid b → p ≠ mid c := fun e e' => nb h1.ne (mb b) (mb c) (e.symm.trans e')
      rw [hs p]
      simp only [Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_empty_iff_false,
        forall_eq]
      tauto
    rw [e]
    exact (hrun.window (win_zone (Or.inl rfl) (Or.inr hg))).mono (by norm_num)
  | @take c m y j h1 h2 h3 h4 h5 h6 =>
    have hg := (h.ok.edge _ _ h1.1).2.2
    have hy := ((h4.cells (y j)).2 ⟨j, h5, rfl⟩).1.1
    have hcont : ∀ p ∈ blk c, (p ∈ S ↔ p ∈ (σ.al ∩ blk c) ∪ {p | ∃ i ≤ j, p = y i}) := by
      intro p hp
      have n1 : c ∉ (aft σ L N Q D).hol := fun k => h3 (hhf c (Or.inl k)).1
      have n2 : c ∉ (aft σ L N Q D).stay := fun k => h3 (hhf c (Or.inr k)).1
      have h7 : p ∈ (aft σ L N Q D).fil ↔ p ∈ σ.fil := by
        rw [hfil]
        exact ⟨fun k => k.1, fun k => ⟨k, fun b' hb' hpb => hbD (hsep b' c p hb' hpb hp (Or.inr ⟨h1, h3⟩) ▸ hb')⟩⟩
      rw [hS, mem_shape_blk hp, h7, h6 p hp, hal]
      simp only [n1, n2, false_and, not_false_eq_true, and_true, Set.mem_union, Set.mem_inter_iff, hp,
        Set.mem_ofPred_eq, Nat.lt_succ_iff]
    have hrun := h4.empty h1.1.ne h5 hcont hTb (mid_mem_spots b) hmb
    refine ⟨S, LocalRun.idle _ _ _, ?_⟩
    have e : S' = insert (mid b) (S \ {y j}) := by
      ext p
      have k : p = mid b → p ≠ y j := fun e e' => nb h1.1.ne (mb b) hy (e.symm.trans e')
      rw [hs p]
      simp only [Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_empty_iff_false]
      tauto
    rw [e]
    exact (hrun.window (win_zone (Or.inl rfl) (Or.inr hg))).mono (by norm_num)
  | @one a m y h1 h2 h3 h4 h5 =>
    have hg := (h.ok.edge _ _ h1.1).2.2
    obtain ⟨hTa, hma, -⟩ := hpar a h1 h2
    have hy := ((h4.cells (y m)).2 ⟨m, by omega, rfl⟩).1.1
    have hrun := hopAt S b a (mid b) (mid a) (Or.inr hg.symm) hTb hTa (mid_mem_spots b) hmb
      (mid_mem_spots a) hma
    obtain ⟨S₁, hS₁⟩ : ∃ S₁, S₁ = insert (mid b) (S \ {mid a}) := ⟨_, rfl⟩
    rw [← hS₁] at hrun
    have m₁ : ∀ p, p ∈ S₁ ↔ p = mid b ∨ (p ∈ S ∧ p ≠ mid a) := fun p => by rw [hS₁]; rfl
    have hcont : ∀ p ∈ blk b, (p ∈ S₁ ↔ p ∈ (σ.al ∩ blk b) ∪ {p | ∃ i ≤ m, p = y i}) := by
      intro p hp
      have k1 : p ≠ mid a := (nb h1.1.ne (mb a) hp).symm
      have k2 := hct p hp
      rw [h5 p hp] at k2
      simp only [h3, false_and, or_false] at k2
      rw [m₁]
      simp only [Set.mem_union, Set.mem_inter_iff, hp, Set.mem_ofPred_eq, and_true, ← Nat.lt_succ_iff]
      rw [← k2]
      tauto
    have hT₁ : Thick S₁ a := thick_mono hTa fun p hp hn hpS =>
      (m₁ p).2 (Or.inr ⟨hpS, fun e => hn (e ▸ mid_mem_spots a)⟩)
    have hrun' := h4.empty h1.1.ne (j := m) (by omega) hcont hT₁ (mid_mem_spots a)
      (fun k => ((m₁ _).1 k).elim (nb h1.1.ne (mb a) (mb b)) fun k => k.2 rfl)
    refine ⟨S₁, (hrun.window (win_zone (Or.inl rfl) (Or.inr hg.symm))).mono (by norm_num), ?_⟩
    have e : S' = insert (mid a) (S₁ \ {y m}) := by
      ext p
      have k1 : p = mid a → p ∈ S ∧ p ≠ mid b ∧ p ≠ y m := by
        rintro rfl; exact ⟨hma, nb h1.1.ne (mb a) (mb b), nb h1.1.ne (mb a) hy⟩
      rw [hs p]
      simp only [Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_empty_iff_false, m₁]
      tauto
    rw [e]
    exact (hrun'.window (win_zone (Or.inr hg.symm) (Or.inl rfl))).mono (by norm_num)
  | @two a m y h1 h2 h3 h4 h5 =>
    have hg := (h.ok.edge _ _ h1.1).2.2
    obtain ⟨hTa, hma, hka⟩ := hpar a h1 h2
    have hy := ((h4.cells (y m)).2 ⟨m, by omega, rfl⟩).1.1
    have hy' := ((h4.cells (y (m + 1))).2 ⟨m + 1, by omega, rfl⟩).1.1
    have hbb : bay b ∉ S := hS ▸ bay_notMem_shape (hst h3)
    have hrun := hopAt S b a (mid b) (mid a) (Or.inr hg.symm) hTb hTa (mid_mem_spots b) hmb
      (mid_mem_spots a) hma
    obtain ⟨S₁, hS₁⟩ : ∃ S₁, S₁ = insert (mid b) (S \ {mid a}) := ⟨_, rfl⟩
    rw [← hS₁] at hrun
    have m₁ : ∀ p, p ∈ S₁ ↔ p = mid b ∨ (p ∈ S ∧ p ≠ mid a) := fun p => by rw [hS₁]; rfl
    have hT₁ : Thick S₁ a := thick_mono hTa fun p hp hn hpS =>
      (m₁ p).2 (Or.inr ⟨hpS, fun e => hn (e ▸ mid_mem_spots a)⟩)
    have hT₁' : Thick S₁ b := thick_mono hTb fun p hp hn hpS =>
      (m₁ p).2 (Or.inr ⟨hpS, (nb h1.1.ne (mb a) hp.1).symm⟩)
    have hrun₂ := hopAt S₁ b a (bay b) (nook a) (Or.inr hg.symm) hT₁' hT₁ (bay_mem_spots b)
      (fun k => ((m₁ _).1 k).elim (fun e => mid_ne_bay _ _ e.symm) fun k => hbb k.1)
      (nook_mem_spots a) ((m₁ _).2 (Or.inr ⟨hka, (mid_ne_nook a a).symm⟩))
    obtain ⟨S₂, hS₂⟩ : ∃ S₂, S₂ = insert (bay b) (S₁ \ {nook a}) := ⟨_, rfl⟩
    rw [← hS₂] at hrun₂
    have m₂ : ∀ p, p ∈ S₂ ↔ p = bay b ∨ (p ∈ S₁ ∧ p ≠ nook a) := fun p => by rw [hS₂]; rfl
    have hT₂ : Thick S₂ a := thick_mono hT₁ fun p hp hn hpS =>
      (m₂ p).2 (Or.inr ⟨hpS, fun e => hn (e ▸ nook_mem_spots a)⟩)
    have hcont : ∀ p ∈ blk b, (p ∈ S₂ ↔ p ∈ σ.al ∨ ∃ i < m + 2, p = y i) := by
      intro p hp
      have k1 : p ≠ mid a := (nb h1.1.ne (mb a) hp).symm
      have k3 : p ≠ nook a := (nb h1.1.ne (kb a) hp).symm
      have k2 := hct p hp
      rw [h5 p hp] at k2
      simp only [h3, true_and] at k2
      rw [m₂, m₁, ← k2]
      tauto
    have hrun₃ := h4.empty h1.1.ne (j := m + 1) (S := S₂) (by omega) (fun p hp => by
        rw [hcont p hp]
        simp only [Set.mem_union, Set.mem_inter_iff, hp, Set.mem_ofPred_eq, and_true]
        exact or_congr Iff.rfl ⟨fun ⟨i, k, e⟩ => ⟨i, by omega, e⟩, fun ⟨i, k, e⟩ => ⟨i, by omega, e⟩⟩)
      hT₂ (mid_mem_spots a) (fun k => by
        rcases (m₂ _).1 k with k | ⟨k, -⟩
        · exact mid_ne_bay _ _ k
        · exact ((m₁ _).1 k).elim (nb h1.1.ne (mb a) (mb b)) fun k => k.2 rfl)
    obtain ⟨S₃, hS₃⟩ : ∃ S₃, S₃ = insert (mid a) (S₂ \ {y (m + 1)}) := ⟨_, rfl⟩
    rw [← hS₃] at hrun₃
    have m₃ : ∀ p, p ∈ S₃ ↔ p = mid a ∨ (p ∈ S₂ ∧ p ≠ y (m + 1)) := fun p => by rw [hS₃]; rfl
    have hT₃ : Thick S₃ a := thick_mono hT₂ fun p hp hn hpS =>
      (m₃ p).2 (Or.inr ⟨hpS, nb h1.1.ne hp.1 hy'⟩)
    have hrun₄ := h4.empty h1.1.ne (j := m) (S := S₃) (by omega) (fun p hp => by
        have k1 : p ≠ mid a := (nb h1.1.ne (mb a) hp).symm
        rw [m₃, hcont p hp]
        simp only [Set.mem_union, Set.mem_inter_iff, hp, Set.mem_ofPred_eq, and_true, k1, false_or]
        constructor
        · rintro ⟨k | ⟨i, k, rfl⟩, k'⟩
          · exact Or.inl k
          · have : i ≠ m + 1 := fun e => k' (by rw [e])
            exact Or.inr ⟨i, by omega, rfl⟩
        · rintro (k | ⟨i, k, rfl⟩)
          · refine ⟨Or.inl k, fun e => ?_⟩
            exact ((h4.cells (y (m + 1))).2 ⟨m + 1, by omega, rfl⟩).2 (e ▸ ⟨k, hp⟩)
          · refine ⟨Or.inr ⟨i, by omega, rfl⟩, fun e => ?_⟩
            have := h4.inj i (by omega) (m + 1) (by omega) e
            omega)
      hT₃ (nook_mem_spots a) (fun k => by
        rcases (m₃ _).1 k with k | ⟨k, -⟩
        · exact mid_ne_nook _ _ k.symm
        · rcases (m₂ _).1 k with k | ⟨-, k⟩
          · exact bay_ne_nook _ _ k.symm
          · exact k rfl)
    refine ⟨S₂, ((hrun.append hrun₂).window (win_zone (Or.inl rfl) (Or.inr hg.symm))).mono (by norm_num), ?_⟩
    have e : S' = insert (nook a) (S₃ \ {y m}) := by
      ext p
      rw [hS₃, hS₂, hS₁, mem_two hma hka (nb h1.1.ne (mb a) (mb b)) (mid_ne_bay _ _) (nb h1.1.ne (mb a) hy)
        (nb h1.1.ne (mb a) hy') (mid_ne_nook _ _) (nb h1.1.ne (kb a) (mb b)) (nb h1.1.ne (kb a) (bb b))
        (nb h1.1.ne (kb a) hy) (nb h1.1.ne (kb a) hy'), hs p]
      simp only [Set.mem_singleton_iff, Set.mem_empty_iff_false, Set.mem_ofPred_eq, true_and, false_imp_iff,
        implies_true, and_true]
    rw [e]
    exact ((hrun₄.append hrun₃).window (win_zone (Or.inr hg.symm) (Or.inl rfl))).mono (by norm_num)
  | @corner a g h1 h2 h3 h4 h5 => exact absurd ⟨b, h4, h5⟩ (hnc g rfl)

/-! ## A dead corner module -/

/-- Without the dead modules of a leaf, and with one or two more holes in its parent, the shape is
connected. -/
theorem Acts.conn_corner (h : Acts σ P L N Q) {D : Set Cell} (hD : D ⊆ P) {a b : Cell} (hl : Leaf σ a b)
    (hbr : b ≠ σ.r) {Z : Set Cell} (hZ : ∀ p ∈ Z, p ∈ spots a) :
    ConnectedShape ((((aft σ L N Q D).shape \ Z) \ blk b) ∪ (σ.al ∩ blk b)) := by
  obtain ⟨Y, hY⟩ : ∃ Y, Y = (((aft σ L N Q D).shape \ Z) \ blk b) ∪ (σ.al ∩ blk b) := ⟨_, rfl⟩
  rw [← hY]
  have mY : ∀ p, p ∈ Y ↔ ((p ∈ (aft σ L N Q D).shape ∧ p ∉ Z) ∧ p ∉ blk b) ∨ (p ∈ σ.al ∧ p ∈ blk b) :=
    fun p => by rw [hY]; rfl
  have hth : ∀ x, x ≠ b → Thick (aft σ L N Q D).shape x → Thick Y x := fun x hx ht =>
    fun p hp => by
      have h1 : p ∉ blk b := fun k => hx (blk_unique hp.1.1 k)
      by_cases h2 : p ∈ Z
      · have h3 := hZ p h2
        obtain rfl := blk_unique hp.1.1 (spot_nb h3).1.1
        exact h3
      · exact ht ⟨hp.1, fun k => hp.2 ((mY p).2 (Or.inl ⟨⟨k, h2⟩, h1⟩))⟩
  have hab : a ≠ b := hl.1.ne
  have hTa : Thick Y a := hth a hab (h.parent hD hl hbr).thick
  refine conn_many h.ok ?_ ?_ ?_ ?_
  · rcases h.status hD (Or.inr h.ok.root) with h1 | ⟨⟨z, m, y, j, k1, k2, -⟩, -⟩
    · exact hth _ hbr.symm h1.2.thick
    · exact absurd rfl k2
  · intro p hp hpY
    have hpb : p ∉ blk b := fun k => hpY ((mY p).2 (Or.inr ⟨hp, k⟩))
    by_cases hpZ : p ∈ Z
    · exact ⟨a, hTa, hZ p hpZ⟩
    have hq : (∃ b ∈ (aft σ L N Q D).hol, p = mid b) ∨ ∃ b ∈ (aft σ L N Q D).stay, p = bay b := by
      by_contra hn
      exact hpY ((mY p).2 (Or.inl ⟨⟨⟨Or.inl hp, hn⟩, hpZ⟩, hpb⟩))
    rcases hq with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
    · exact ⟨x, hth x (fun e => hpb (e ▸ (mid_mem_body x).1)) (h.hole_full hD (Or.inl hx)).2.thick,
        mid_mem_spots x⟩
    · exact ⟨x, hth x (fun e => hpb (e ▸ (bay_mem_body x).1)) (h.hole_full hD (Or.inr hx)).2.thick,
        bay_mem_spots x⟩
  · intro x hx
    by_cases hxb : x = b
    · subst hxb
      obtain ⟨m, y, hy⟩ := fillOrdAt a x (σ.al ∩ blk x) (h.ok.edge _ _ hl.1).2.2
      refine Or.inr ⟨a, m, y, 0, hl, hTa, hy, Nat.zero_le _, fun p hp => ?_⟩
      rw [mY]
      simp [hp]
    · rcases h.status hD (Or.inr hx) with h1 | ⟨hdr, -, -⟩
      · exact Or.inl (hth x hxb h1.2.thick)
      · have hn := hdr.notFull
        obtain ⟨z, m, y, j, k1, k2, k3, k4, k5⟩ := hdr
        have hzb : z ≠ b := by
          rintro rfl
          exact h.ok.no_two k1 k2 hl hbr
        refine Or.inr ⟨z, m, y, j, k1, hth z hzb (h.parent hD k1 k2).thick, k3, k4.le, fun p hp => ?_⟩
        have n1 : x ∉ (aft σ L N Q D).hol := fun k => hn (h.hole_full hD (Or.inl k)).2
        have n2 : x ∉ (aft σ L N Q D).stay := fun k => hn (h.hole_full hD (Or.inr k)).2
        have n3 : p ∉ blk b := fun k => hxb (blk_unique hp k)
        have n4 : p ∉ Z := fun k => by
          obtain rfl := blk_unique hp (spot_nb (hZ p k)).1.1
          exact hn (h.parent hD hl hbr)
        rw [mY, mem_shape_blk hp, ← k5 p hp]
        simp only [n1, n2, n3, n4, false_and, not_false_eq_true, and_true, and_false, or_false]
        rfl
  · intro p hp hpa
    obtain ⟨⟨h1, -⟩, h2⟩ := ((mY p).1 hp).resolve_right fun k => hpa k.1
    have hpf := (h1.1.resolve_left hpa).1
    obtain ⟨x, hx, hpx⟩ := h.ok.home p hpf
    refine ⟨x, hpx, ?_⟩
    by_cases hxT : x ∈ σ.T
    · exact Or.inl hxT
    · obtain ⟨k1, k2⟩ := h.ok.hole x (hx.resolve_left hxT)
      rcases h.status hD (Or.inl k1) with h3 | ⟨-, h3, -⟩
      · exact Or.inr ⟨hth x (fun e => h2 (e ▸ hpx)) h3.2.thick, (k2 hxT).1⟩
      · exact absurd h3 hxT

/-- **A dead corner module fills the hole of its block**, and pays for it. -/
theorem Acts.corner_step {c : ℕ} (hC : ∀ (S X : Set Cell) (A B q g : Cell), grid.Adj A B → Thick S A →
      body B ⊆ S → q ∈ spots A → q ∉ S → g ∈ S → g ∈ blk B → g ∉ body B → X ⊆ S ∩ blk B → g ∉ X →
      (∀ p ∈ blk B, grid.Adj p g → p ∉ X) → ConnectedShape S → ConnectedShape ((S \ blk B) ∪ X) →
      LocalRun c Set.univ S (insert q (S \ {g})))
    (h : Acts σ P L N Q) {D : Set Cell} (hD : D ⊆ P) {b : Cell} (hb : b ∈ P)
    (hbD : b ∉ D) (hnc : ¬ ∀ p ∈ L b, p ∉ corners) :
    ParRun (c + 456) (aft σ L N Q D).shape (aft σ L N Q (insert b D)).shape ∧
      cnum (aft σ L N Q (insert b D)).shape + 1 ≤ cnum (aft σ L N Q D).shape := by
  have hs := h.shape_insert hD hb hbD
  have hct := fun p hp => h.content hD hb hbD (p := p) hp
  have hbh : b ∈ (aft σ L N Q D).hol := Or.inl ⟨((h.mem b).1 hb).1, hbD⟩
  have hmb := mid_notMem_shape hbh
  have hTb := (h.hole_full hD (Or.inl hbh)).2.thick
  have ha := h.act b hb
  have hst := h.stay_mem hD (b := b) hbD
  have hconn := h.conn hD
  have hfin := aft_finite (L := L) (N := N) (Q := Q) h.ok D
  obtain ⟨l, hl⟩ : ∃ l, l = L b := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n, n = N b := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = Q b := ⟨_, rfl⟩
  rw [← hl, ← hn, ← hq] at ha
  simp only [← hl, ← hn, ← hq] at hs hnc
  have ybody : ∀ {a b : Cell} {X : Set Cell} {m : ℕ} {y : ℕ → Cell}, IsOrder 130 a b X m y → ∀ i < m,
      y i ∉ corners := by
    rintro a b X m y ho i hi ⟨x, k1, k2⟩
    have k3 := ((ho.cells (y i)).2 ⟨i, hi, rfl⟩).1
    exact k2 (blk_unique k3.1 k1 ▸ k3)
  cases ha with
  | hop h1 h2 h3 => exact absurd (fun p hp => absurd hp (Set.notMem_empty p)) hnc
  | take h1 h2 h3 h4 h5 h6 => exact absurd (by rintro _ rfl; exact ybody h4 _ h5) hnc
  | one h1 h2 h3 h4 h5 => exact absurd (by rintro _ rfl; exact ybody h4 _ (by omega)) hnc
  | two h1 h2 h3 h4 h5 =>
    exact absurd (by rintro _ (rfl | rfl) <;> exact ybody h4 _ (by omega)) hnc
  | @corner a g h1 h2 h3 h4 h5 =>
  have hg := (h.ok.edge _ _ h1.1).2.2
  have hPa := h.parent hD h1 h2
  have hTa := hPa.thick
  have hma := mid_mem_shape hPa (h.parent_free hD hb hbD h1.1)
  have hka := nook_mem_shape hPa
  have hcc : ∀ Z : Set Cell, (∀ p ∈ Z, p ∈ spots a) →
      ConnectedShape ((((aft σ L N Q D).shape \ Z) \ blk b) ∪ (σ.al ∩ blk b)) :=
    fun Z hZ => h.conn_corner hD h1 h2 hZ
  obtain ⟨S, hS⟩ : ∃ S, S = (aft σ L N Q D).shape := ⟨_, rfl⟩
  obtain ⟨S', hS'⟩ : ∃ S', S' = (aft σ L N Q (insert b D)).shape := ⟨_, rfl⟩
  simp only [← hS, ← hS'] at hs hct hmb hTb hconn hfin hTa hma hka hcc ⊢
  have nb : ∀ {u v : Cell}, u ≠ v → ∀ {p p' : Cell}, p ∈ blk u → p' ∈ blk v → p ≠ p' :=
    fun huv _ _ h1 h2 e => huv (blk_unique h1 (e ▸ h2))
  have mb : ∀ x, mid x ∈ blk x := fun x => (mid_mem_body x).1
  have bb : ∀ x, bay x ∈ blk x := fun x => (bay_mem_body x).1
  have kb : ∀ x, nook x ∈ blk x := fun x => (nook_mem_body x).1
  have hgm : g ≠ mid b := fun e => h5 (e ▸ mid_mem_body b)
  have hgb : g ≠ bay b := fun e => h5 (e ▸ bay_mem_body b)
  have hgS : g ∈ S := by
    rcases (hct g h4).2 (Or.inr h3) with k | k | ⟨-, k⟩
    · exact k
    · exact absurd k hgm
    · exact absurd k hgb
  have hgal : g ∉ σ.al := fun k => Set.disjoint_left.1 h.ok.dis k h3
  have hdead : ∀ p ∈ blk b, grid.Adj p g → p ∉ σ.al ∩ blk b := fun p hp hpg k =>
    h.ok.dead g h3 ⟨b, h4, h5⟩ b h4 p hp hpg k.1
  have hab := h1.1.ne
  -- the corner is paid
  have hpay : cnum S' + 1 ≤ cnum S := by
    have hgc : g ∈ S ∩ corners := ⟨hgS, b, h4, h5⟩
    have hf : (S ∩ corners).Finite := hfin.subset Set.inter_subset_left
    have hsub : S' ∩ corners ⊆ (S ∩ corners) \ {g} := by
      rintro p ⟨k1, k2⟩
      obtain ⟨k3, k4, -⟩ := (hs p).1 k1
      refine ⟨⟨?_, k2⟩, k4⟩
      rcases k3 with k3 | rfl | ⟨k3, -⟩
      · exact k3
      · obtain ⟨x, k5, k6⟩ := k2
        exact absurd (blk_unique (mb b) k5 ▸ mid_mem_body b) k6
      · exact absurd k3 (Set.notMem_empty b)
    have e1 := Set.ncard_le_ncard hsub (hf.subset Set.sdiff_subset)
    have e2 := Set.ncard_sdiff_singleton_add_one hgc hf
    unfold cnum
    omega
  refine ⟨?_, hpay⟩
  have hrun := hopAt S b a (mid b) (mid a) (Or.inr hg.symm) hTb hTa (mid_mem_spots b) hmb
    (mid_mem_spots a) hma
  obtain ⟨S₁, hS₁⟩ : ∃ S₁, S₁ = insert (mid b) (S \ {mid a}) := ⟨_, rfl⟩
  rw [← hS₁] at hrun
  have m₁ : ∀ p, p ∈ S₁ ↔ p = mid b ∨ (p ∈ S ∧ p ≠ mid a) := fun p => by rw [hS₁]; rfl
  have hT₁ : Thick S₁ a := thick_mono hTa fun p hp hn hpS =>
    (m₁ p).2 (Or.inr ⟨hpS, fun e => hn (e ▸ mid_mem_spots a)⟩)
  have r₁ := (hrun.window (Set.subset_univ _)).parRun
  obtain ⟨-, c₁⟩ := parRun_good r₁ hconn hfin
  by_cases hbs : b ∈ σ.stay
  · have hbb : bay b ∉ S := hS ▸ bay_notMem_shape (hst hbs)
    have hT₁' : Thick S₁ b := thick_mono hTb fun p hp hn hpS =>
      (m₁ p).2 (Or.inr ⟨hpS, (nb hab (mb a) hp.1).symm⟩)
    have hrun₂ := hopAt S₁ b a (bay b) (nook a) (Or.inr hg.symm) hT₁' hT₁ (bay_mem_spots b)
      (fun k => ((m₁ _).1 k).elim (fun e => mid_ne_bay _ _ e.symm) fun k => hbb k.1)
      (nook_mem_spots a) ((m₁ _).2 (Or.inr ⟨hka, (mid_ne_nook a a).symm⟩))
    obtain ⟨S₂, hS₂⟩ : ∃ S₂, S₂ = insert (bay b) (S₁ \ {nook a}) := ⟨_, rfl⟩
    rw [← hS₂] at hrun₂
    have m₂ : ∀ p, p ∈ S₂ ↔ p = bay b ∨ (p ∈ S₁ ∧ p ≠ nook a) := fun p => by rw [hS₂]; rfl
    have hT₂ : Thick S₂ a := thick_mono hT₁ fun p hp hn hpS =>
      (m₂ p).2 (Or.inr ⟨hpS, fun e => hn (e ▸ nook_mem_spots a)⟩)
    have r₂ := (hrun₂.window (Set.subset_univ _)).parRun
    obtain ⟨-, c₂⟩ := parRun_good (r₁.append r₂) hconn hfin
    have hcont : ∀ p ∈ blk b, (p ∈ S₂ ↔ p ∈ σ.al ∨ p ∈ σ.fil) := by
      intro p hp
      have k1 : p ≠ mid a := (nb hab (mb a) hp).symm
      have k3 : p ≠ nook a := (nb hab (kb a) hp).symm
      have k2 := hct p hp
      simp only [hbs, true_and] at k2
      rw [hS₂, hS₁, mem_hop_two k1 k3, k2]
    have hY := hcc {p | p = mid a ∨ p = nook a} (by
      rintro _ (rfl | rfl)
      · exact mid_mem_spots a
      · exact nook_mem_spots a)
    have e2 : (S₂ \ blk b) ∪ (σ.al ∩ blk b) =
        ((S \ {p | p = mid a ∨ p = nook a}) \ blk b) ∪ (σ.al ∩ blk b) := by
      ext p
      by_cases hp : p ∈ blk b
      · simp [hp]
      · have k1 : p ≠ mid b := fun e => hp (e ▸ mb b)
        have k2 : p ≠ bay b := fun e => hp (e ▸ bb b)
        simp only [Set.mem_union, Set.mem_sdiff, m₂, m₁, Set.mem_ofPred_eq, Set.mem_inter_iff, hp, k1, k2,
          false_or, and_false, or_false, not_false_eq_true, and_true, not_or, and_assoc]
    have hma₂ : mid a ∉ S₂ := fun k => by
      rcases (m₂ _).1 k with k | ⟨k, -⟩
      · exact mid_ne_bay _ _ k
      · exact ((m₁ _).1 k).elim (nb hab (mb a) (mb b)) fun k => k.2 rfl
    have hrun₃ := hC S₂ (σ.al ∩ blk b) a b (mid a) g hg hT₂
      (fun p hp => (hcont p hp.1).2 (h.full hb hp)) (mid_mem_spots a) hma₂
      ((hcont g h4).2 (Or.inr h3)) h4 h5 (fun p hp => ⟨(hcont p hp.2).2 (Or.inl hp.1), hp.2⟩)
      (fun k => hgal k.1) hdead c₂ (by rw [e2]; exact hY)
    obtain ⟨S₃, hS₃⟩ : ∃ S₃, S₃ = insert (mid a) (S₂ \ {g}) := ⟨_, rfl⟩
    rw [← hS₃] at hrun₃
    have m₃ : ∀ p, p ∈ S₃ ↔ p = mid a ∨ (p ∈ S₂ ∧ p ≠ g) := fun p => by rw [hS₃]; rfl
    have hT₃ : Thick S₃ a := thick_mono hT₂ fun p hp hn hpS =>
      (m₃ p).2 (Or.inr ⟨hpS, nb hab hp.1 h4⟩)
    have hT₃' : Thick S₃ b := fun p hp => absurd ((m₃ p).2 (Or.inr
      ⟨(hcont p hp.1.1).2 (h.full hb hp.1), fun e => h5 (e ▸ hp.1)⟩)) hp.2
    have hrun₄ := hopAt S₃ a b (nook a) (bay b) (Or.inr hg) hT₃ hT₃' (nook_mem_spots a) (fun k => by
        rcases (m₃ _).1 k with k | ⟨k, -⟩
        · exact mid_ne_nook _ _ k.symm
        · rcases (m₂ _).1 k with k | ⟨-, k⟩
          · exact bay_ne_nook _ _ k.symm
          · exact k rfl) (bay_mem_spots b)
      ((m₃ _).2 (Or.inr ⟨(m₂ _).2 (Or.inl rfl), hgb.symm⟩))
    have e : S' = insert (nook a) (S₃ \ {bay b}) := by
      ext p
      rw [hS₃, hS₂, hS₁, mem_corner hma hka hbb (nb hab (mb a) (mb b)) (mid_ne_bay _ _) (nb hab (mb a) h4)
        (mid_ne_nook _ _) (nb hab (kb a) (mb b)) (nb hab (kb a) (bb b)) (nb hab (kb a) h4)
        (mid_ne_bay _ _).symm, hs p]
      simp only [Set.mem_singleton_iff, Set.mem_empty_iff_false, false_and, or_false, false_imp_iff,
        implies_true, and_true, ne_eq]
    rw [e]
    have r := ((r₁.append r₂).append hrun₃.parRun).append (hrun₄.window (Set.subset_univ _)).parRun
    rwa [show 152 + 152 + c + 152 = c + 456 by omega] at r
  · have hcont : ∀ p ∈ blk b, (p ∈ S₁ ↔ p ∈ σ.al ∨ p ∈ σ.fil) := by
      intro p hp
      have k1 : p ≠ mid a := (nb hab (mb a) hp).symm
      have k2 := hct p hp
      simp only [hbs, false_and, or_false] at k2
      rw [hS₁, mem_hop_one k1, k2]
    have hY := hcc {mid a} (by rintro _ rfl; exact mid_mem_spots a)
    have e2 : (S₁ \ blk b) ∪ (σ.al ∩ blk b) = ((S \ {mid a}) \ blk b) ∪ (σ.al ∩ blk b) := by
      ext p
      by_cases hp : p ∈ blk b
      · simp [hp]
      · have k1 : p ≠ mid b := fun e => hp (e ▸ mb b)
        simp only [Set.mem_union, Set.mem_sdiff, m₁, Set.mem_singleton_iff, Set.mem_inter_iff, hp, k1,
          false_or, and_false, or_false, not_false_eq_true, and_true, ne_eq]
    have hrun₃ := hC S₁ (σ.al ∩ blk b) a b (mid a) g hg hT₁
      (fun p hp => (hcont p hp.1).2 (h.full hb hp)) (mid_mem_spots a)
      (fun k => ((m₁ _).1 k).elim (nb hab (mb a) (mb b)) fun k => k.2 rfl)
      ((hcont g h4).2 (Or.inr h3)) h4 h5 (fun p hp => ⟨(hcont p hp.2).2 (Or.inl hp.1), hp.2⟩)
      (fun k => hgal k.1) hdead c₁ (by rw [e2]; exact hY)
    have e : S' = insert (mid a) (S₁ \ {g}) := by
      ext p
      rw [hS₁, mem_corner_one hma (nb hab (mb a) (mb b)) (nb hab (mb a) h4), hs p]
      simp only [Set.mem_singleton_iff, Set.mem_empty_iff_false, false_and, or_false, false_imp_iff,
        implies_true, and_true, ne_eq]
    rw [e]
    have r := (r₁.append hrun₃.parRun).append (LocalRun.idle 304 Set.univ (insert (mid a) (S₁ \ {g}))).parRun
    rwa [show 152 + c + 304 = c + 456 by omega] at r

end Steps

/-! ## All holes move -/

section Phases

variable {σ : St} {P : Set Cell} {L N Q : Cell → Set Cell}

/-- There are finitely many holes. -/
theorem Acts.finite (h : Acts σ P L N Q) : P.Finite := by
  refine Set.Finite.of_finite_image (f := mid) (h.ok.fin.subset ?_) fun a _ b _ e => mid_inj e
  rintro _ ⟨b, hb, rfl⟩
  exact h.full hb (mid_mem_body b)

/-- At first nothing has moved. -/
theorem aft_empty : (aft σ L N Q ∅).shape = σ.shape := by
  ext p
  simp [aft, St.shape]

/-- Corners are only left, never entered. -/
theorem cnum_mono (h : Ok σ) {D D' : Set Cell} (hD : D ⊆ D') :
    cnum (aft σ L N Q D').shape ≤ cnum (aft σ L N Q D).shape := by
  refine Set.ncard_le_ncard ?_ ((aft_finite h D).subset Set.inter_subset_left)
  rintro p ⟨⟨h1, -⟩, x, h3, h4⟩
  refine ⟨⟨h1.imp id fun k => ⟨k.1, fun b hb => k.2 b (hD hb)⟩, ?_⟩, x, h3, h4⟩
  rintro (⟨b, -, rfl⟩ | ⟨b, -, rfl⟩)
  · exact h4 (blk_unique (mid_mem_body b).1 h3 ▸ mid_mem_body b)
  · exact h4 (blk_unique (bay_mem_body b).1 h3 ▸ bay_mem_body b)

/-- **The dead corner modules move one at a time.** -/
theorem Acts.corner_run {c : ℕ} (hC : ∀ (S X : Set Cell) (A B q g : Cell), grid.Adj A B → Thick S A →
      body B ⊆ S → q ∈ spots A → q ∉ S → g ∈ S → g ∈ blk B → g ∉ body B → X ⊆ S ∩ blk B → g ∉ X →
      (∀ p ∈ blk B, grid.Adj p g → p ∉ X) → ConnectedShape S → ConnectedShape ((S \ blk B) ∪ X) →
      LocalRun c Set.univ S (insert q (S \ {g})))
    (h : Acts σ P L N Q) {C : Set Cell} (hCP : C ⊆ P) (hc : ∀ b ∈ C, ¬ ∀ p ∈ L b, p ∉ corners) :
    ∃ t d, ParRun t σ.shape (aft σ L N Q C).shape ∧ cnum (aft σ L N Q C).shape + d ≤ cnum σ.shape ∧
      t ≤ (c + 456) * d := by
  refine Set.Finite.induction_on_subset (motive := fun D _ => ∃ t d,
    ParRun t σ.shape (aft σ L N Q D).shape ∧ cnum (aft σ L N Q D).shape + d ≤ cnum σ.shape ∧
      t ≤ (c + 456) * d) C (h.finite.subset hCP) ?_ ?_
  · exact ⟨0, 0, by rw [aft_empty]; exact ParRun.nil _, by rw [aft_empty]; omega, by omega⟩
  · rintro b D hb hD hbD ⟨t, d, h1, h2, h3⟩
    obtain ⟨g1, g2⟩ := h.corner_step hC (hD.trans hCP) (hCP hb) hbD (hc b hb)
    refine ⟨t + (c + 456), d + 1, h1.append g1, by omega, ?_⟩
    rw [Nat.mul_add, Nat.mul_one]
    omega

/-- **Holes of one colour move at the same time.** -/
theorem Acts.colour (h : Acts σ P L N Q) {D E : Set Cell} (hD : D ⊆ P) (hE : E ⊆ P)
    (hDE : ∀ b ∈ E, b ∉ D) (hc : ∀ b ∈ E, ∀ p ∈ L b, p ∉ corners) {n : ℕ} (hn : ∀ b ∈ E, col b = n) :
    ParRun 608 (aft σ L N Q D).shape (aft σ L N Q (D ∪ E)).shape := by
  have hd : ∀ b ∈ E, ∀ b' ∈ E, b ≠ b' → Disjoint (zone b) (zone b') := fun b hb b' hb' hne =>
    zone_disj hne ((hn b hb).trans (hn b' hb').symm)
  have key : Duo 304 E (aft σ L N Q D).shape (aft σ L N Q (D ∪ E)).shape := by
    refine Set.Finite.induction_on_subset (motive := fun E' _ =>
      Duo 304 E' (aft σ L N Q D).shape (aft σ L N Q (D ∪ E')).shape) E (h.finite.subset hE) ?_ ?_
    · rw [Set.union_empty]
      exact ⟨_, Rnd.nil _ _, Rnd.nil _ _⟩
    · intro b E' hb hE' hbE' ih
      obtain ⟨X, g1, g2⟩ := h.step (Set.union_subset hD (hE'.trans hE)) (hE hb)
        (fun k => k.elim (hDE b hb) hbE') (hc b hb)
      rw [Set.union_insert]
      exact ih.add (fun b' hb' => hd b' (hE' hb') b hb fun e => hbE' (e ▸ hb')) g1 g2
  exact key.parRun (h.finite.subset hE) hd (h.conn (Set.union_subset hD hE))

/-- **All holes move** in `O(1)` steps, and `O(1)` more for every module that leaves a corner. -/
theorem Acts.run {c : ℕ} (hC : ∀ (S X : Set Cell) (A B q g : Cell), grid.Adj A B → Thick S A →
      body B ⊆ S → q ∈ spots A → q ∉ S → g ∈ S → g ∈ blk B → g ∉ body B → X ⊆ S ∩ blk B → g ∉ X →
      (∀ p ∈ blk B, grid.Adj p g → p ∉ X) → ConnectedShape S → ConnectedShape ((S \ blk B) ∪ X) →
      LocalRun c Set.univ S (insert q (S \ {g})))
    (h : Acts σ P L N Q) : Go (c + 15200) σ.shape (aft σ L N Q P).shape := by
  obtain ⟨C, hCd⟩ : ∃ C, C = {b | b ∈ P ∧ ¬ ∀ p ∈ L b, p ∉ corners} := ⟨_, rfl⟩
  have mC : ∀ b, b ∈ C ↔ b ∈ P ∧ ¬ ∀ p ∈ L b, p ∉ corners := fun b => by rw [hCd]; rfl
  have hCP : C ⊆ P := fun b hb => ((mC b).1 hb).1
  obtain ⟨t, d, h1, h2, h3⟩ := h.corner_run hC hCP fun b hb => ((mC b).1 hb).2
  have key : ∀ n : ℕ, ParRun (608 * n) (aft σ L N Q C).shape
      (aft σ L N Q {b | b ∈ P ∧ (b ∈ C ∨ col b < n)}).shape := by
    intro n
    induction n with
    | zero =>
      have e : {b | b ∈ P ∧ (b ∈ C ∨ col b < 0)} = C := by
        ext b
        exact ⟨fun k => k.2.resolve_right (Nat.not_lt_zero _), fun k => ⟨hCP k, Or.inl k⟩⟩
      rw [e]
      exact ParRun.nil _
    | succ n ih =>
      have e : {b | b ∈ P ∧ (b ∈ C ∨ col b < n + 1)} =
          {b | b ∈ P ∧ (b ∈ C ∨ col b < n)} ∪ {b | b ∈ P ∧ b ∉ C ∧ col b = n} := by
        ext b
        simp only [Set.mem_ofPred_eq, Set.mem_union, Nat.lt_succ_iff_lt_or_eq]
        tauto
      rw [e]
      refine ih.append (h.colour (n := n) (fun b hb => hb.1) (fun b hb => hb.1) ?_ ?_ fun b hb => hb.2.2)
      · rintro b ⟨-, k1, k2⟩ ⟨-, k3 | k3⟩
        · exact k1 k3
        · omega
      · intro b hb
        by_contra k
        exact hb.2.1 ((mC b).2 ⟨hb.1, k⟩)
  have e : {b | b ∈ P ∧ (b ∈ C ∨ col b < 25)} = P := by
    ext b
    exact ⟨fun k => k.1, fun k => ⟨k, Or.inr (col_lt b)⟩⟩
  have h4 := key 25
  rw [e] at h4
  refine ⟨t + 608 * 25, d, h1.append h4, ?_, ?_⟩
  · have := cnum_mono (L := L) (N := N) (Q := Q) h.ok hCP
    omega
  · have : (c + 456) * d ≤ (c + 15200) * d := Nat.mul_le_mul_right d (by omega)
    omega

/-- **The state after the macro round keeps the invariant.** -/
theorem Acts.after (h : Acts σ P L N Q) : Ok (aft σ L N Q P) := by
  have hP : P ⊆ P := subset_rfl
  have hnew : ∀ c, c ∈ (aft σ L N Q P).hol → c ∈ σ.T → ∃ b ∈ P, σ.H.Adj b c ∧
      σ.H.dist σ.r c = σ.H.dist σ.r b + 1 := by
    rintro c (⟨k1, k2⟩ | ⟨b, hb, k⟩) hc
    · exact absurd ((h.mem c).2 ⟨k1, hc⟩) k2
    · obtain ⟨k1, k2, -⟩ := (h.act b hb).new k
      exact ⟨b, hb, k1, k2⟩
  exact
    { fin := h.ok.fin.subset fun _ hp => hp.imp id fun k => k.1
      dis := h.ok.dis.mono_right fun _ hp => hp.1
      conn := h.conn hP
      alive := h.ok.alive
      home := by
        intro p hp
        obtain ⟨b, hb, hpb⟩ := h.ok.home p hp.1
        refine ⟨b, ?_, hpb⟩
        by_cases hbT : b ∈ σ.T
        · exact Or.inl hbT
        · have hn : b ∉ P := fun k => hbT ((h.mem b).1 k).2
          refine Or.inr ((hb.resolve_left hbT).imp (fun k => Or.inl ⟨k, hn⟩) fun k => ⟨k, ?_⟩)
          exact fun b' hb' k' => hn (((h.act b' hb').rest k').1 ▸ hb')
      root := h.ok.root
      edge := h.ok.edge
      reach := h.ok.reach
      acyc := h.ok.acyc
      rootFull := by
        rcases h.status hP (Or.inr h.ok.root) with h1 | ⟨⟨z, m, y, j, k1, k2, -⟩, -⟩
        · exact h1.2
        · exact absurd rfl k2
      part := by
        intro b hb
        rcases h.status hP (Or.inr hb) with h1 | ⟨⟨a, m, y, j, k1, k2, k3, k4, k5⟩, -⟩
        · exact Or.inl h1.2
        · exact Or.inr ⟨a, m, y, j, k1, h.parent hP k1 k2, k3, k4, k5⟩
      hole := by
        intro b hb
        refine ⟨(h.hole_full hP hb).2, fun hbT => ?_⟩
        have hbT' : b ∉ σ.T := hbT
        have hn : b ∉ P := fun k => hbT' ((h.mem b).1 k).2
        have hb' : b ∈ σ.hol ∨ b ∈ σ.stay := by
          rcases hb with (k | ⟨b', hb', k⟩) | k
          · exact Or.inl k.1
          · exact absurd (h.ok.edge _ _ ((h.act b' hb').new k).1).2.1 hbT'
          · exact Or.inr k.1
        obtain ⟨k1, k2⟩ := (h.ok.hole b hb').2 hbT'
        have hle : ((aft σ L N Q P).fil ∩ blk b).ncard ≤ (σ.fil ∩ blk b).ncard :=
          Set.ncard_le_ncard (fun p hp => ⟨hp.1.1, hp.2⟩) ((blk_finite b).subset Set.inter_subset_right)
        refine ⟨k1, k2.imp hle.trans fun k => ⟨Or.inl ⟨k.1, hn⟩, ⟨k.2.1, ?_⟩, hle.trans k.2.2⟩⟩
        exact fun b' hb' k' => hn (((h.act b' hb').rest k').1 ▸ hb')
      gap := by
        intro c hc c' hc' hcT hcT' hne
        obtain ⟨b, hb, k1, k2⟩ := hnew c hc hcT
        obtain ⟨b', hb', k3, k4⟩ := hnew c' hc' hcT'
        by_cases e : b = b'
        · subst e
          obtain hc | ⟨b₁, hb₁, n1⟩ := hc
          · exact absurd ((h.mem c).2 ⟨hc.1, hcT⟩) hc.2
          obtain hc' | ⟨b₂, hb₂, n2⟩ := hc'
          · exact absurd ((h.mem c').2 ⟨hc'.1, hcT'⟩) hc'.2
          obtain ⟨g1, g2, -⟩ := (h.act b₁ hb₁).new n1
          obtain ⟨g3, g4, -⟩ := (h.act b₂ hb₂).new n2
          obtain rfl := h.ok.par k1 g1 k2 g2
          obtain rfl := h.ok.par k3 g3 k4 g4
          exfalso
          have ha := h.act b hb
          revert n1 n2 ha
          generalize L b = l, N b = n, Q b = q
          intro n1 n2 ha
          cases ha with
          | hop => exact hne (Eq.trans n1 (Eq.symm n2))
          | _ => exact absurd n1 (Set.notMem_empty c)
        · refine h.ok.gap_child k1 k3 k2 k4 e ?_
          exact h.ok.gap b ((h.mem b).1 hb).1 b' ((h.mem b').1 hb').1 ((h.mem b).1 hb).2
            ((h.mem b').1 hb').2 e
      att := h.ok.att
      dead := fun g hg => h.ok.dead g hg.1 }

/-- Every hole on its way is one edge further from the root. -/
theorem Acts.clear (h : Acts σ P L N Q) {k : ℕ} (hk : Clear k σ) : Clear (k + 1) (aft σ L N Q P) := by
  rintro c (⟨k1, k2⟩ | ⟨b, hb, k1⟩) hc
  · exact absurd ((h.mem c).2 ⟨k1, hc⟩) k2
  · obtain ⟨-, k2, -⟩ := (h.act b hb).new k1
    have := hk b ((h.mem b).1 hb).1 ((h.mem b).1 hb).2
    change k + 1 ≤ σ.H.dist σ.r c
    omega

end Phases

/-! ## Leaves that leave the body as they are -/

/-- The tree without the blocks of `Z`. -/
def cutG (H : SimpleGraph Cell) (Z : Set Cell) : SimpleGraph Cell where
  Adj a b := H.Adj a b ∧ a ∉ Z ∧ b ∉ Z
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

/-- The state in which the blocks of `Z` have left the body. No module moves. -/
def cut (σ : St) (Z : Set Cell) : St := { σ with T := σ.T \ Z, H := cutG σ.H Z }

/-- A leaf stays a leaf. -/
theorem Leaf.cut {σ : St} {Z : Set Cell} {a b : Cell} (h : Leaf σ a b) (ha : a ∉ Z) (hb : b ∉ Z) :
    Leaf (cut σ Z) a b := ⟨⟨h.1, ha, hb⟩, fun x hx => h.2 x hx.1⟩

/-- **Leaves leave the body**: they hold nothing dead, or holes for all their dead modules. -/
theorem Ok.cut {σ : St} (h : Ok σ) {Z : Set Cell} (hZ : ∀ z ∈ Z, z ≠ σ.r ∧ (∃ a, Leaf σ a z) ∧
      (z ∈ σ.hol ∨ z ∈ σ.stay → (σ.al ∩ blk z).Nonempty ∧ ((σ.fil ∩ blk z).ncard ≤ 1 ∨
        z ∈ σ.hol ∧ z ∈ σ.stay ∧ (σ.fil ∩ blk z).ncard ≤ 2)) ∧
      (∀ p ∈ σ.fil, p ∈ blk z → z ∈ σ.hol ∨ z ∈ σ.stay)) :
    Ok (Plan.cut σ Z) ∧ ∀ k, Clear k σ → Clear k (Plan.cut σ Z) := by
  have hr : σ.r ∉ Z := fun k => (hZ _ k).1 rfl
  have hpar : ∀ a b, Leaf σ a b → b ≠ σ.r → a ∉ Z := fun a b h1 h2 k => by
    obtain ⟨k1, ⟨z, k2⟩, -⟩ := hZ a k
    exact h.no_two h1 h2 k2 k1
  have hle : cutG σ.H Z ≤ σ.H := fun a b k => k.1
  have hreach : ∀ x, Relation.ReflTransGen σ.H.Adj σ.r x → (x ∉ Z → (cutG σ.H Z).Reachable σ.r x) ∧
      ∀ a, Leaf σ a x → x ∈ Z → a ∉ Z ∧ (cutG σ.H Z).Reachable σ.r a := by
    intro x hx
    induction hx with
    | refl => exact ⟨fun _ => SimpleGraph.Reachable.refl _, fun _ _ k => absurd k hr⟩
    | @tail x x' _ hl ih =>
      by_cases hxZ : x ∈ Z
      · obtain ⟨-, ⟨a, k1⟩, -⟩ := hZ x hxZ
        obtain ⟨k2, k3⟩ := ih.2 a k1 hxZ
        obtain rfl := k1.2 x' hl.symm
        exact ⟨fun _ => k3, fun _ _ k => absurd k k2⟩
      · refine ⟨fun k => (ih.1 hxZ).trans (SimpleGraph.Adj.reachable (G := cutG σ.H Z) ⟨hl, hxZ, k⟩),
          fun a k1 _ => ?_⟩
        obtain rfl := k1.2 x hl
        exact ⟨hxZ, ih.1 hxZ⟩
  have hre : ∀ b ∈ σ.T, b ∉ Z → (cutG σ.H Z).Reachable σ.r b := fun b hb hbZ =>
    (hreach b ((SimpleGraph.reachable_iff_reflTransGen _ _).1 (h.reach b hb))).1 hbZ
  refine ⟨?_, fun k hk b hb hbT => (hk b hb hbT.1).trans ((hre b hbT.1 hbT.2).dist_anti hle)⟩
  exact
    { fin := h.fin
      dis := h.dis
      conn := h.conn
      alive := h.alive
      home := by
        intro p hp
        obtain ⟨b, hb, hpb⟩ := h.home p hp
        refine ⟨b, ?_, hpb⟩
        by_cases hbZ : b ∈ Z
        · exact Or.inr ((hZ b hbZ).2.2.2 p hp hpb)
        · exact hb.imp_left fun k => ⟨k, hbZ⟩
      root := ⟨h.root, hr⟩
      edge := fun a b k => ⟨⟨(h.edge a b k.1).1, k.2.1⟩, ⟨(h.edge a b k.1).2.1, k.2.2⟩, (h.edge a b k.1).2.2⟩
      reach := fun b hb => hre b hb.1 hb.2
      acyc := h.acyc.anti hle
      rootFull := h.rootFull
      part := by
        intro b hb
        by_cases hf : Full σ b
        · exact Or.inl hf
        · obtain ⟨a, m, y, j, k1, k2, k3⟩ := (h.part b hb.1).resolve_left hf
          exact Or.inr ⟨a, m, y, j,
            k1.cut (hpar a b k1 fun e => hf (e ▸ h.rootFull)) hb.2, k2, k3⟩
      hole := by
        intro b hb
        obtain ⟨k1, k2⟩ := h.hole b hb
        refine ⟨k1, fun hbT => ?_⟩
        by_cases hbZ : b ∈ Z
        · exact (hZ b hbZ).2.2.1 hb
        · exact k2 fun k => hbT ⟨k, hbZ⟩
      gap := fun a ha b hb haT hbT hne => (h.gap a ha b hb haT.1 hbT.1 hne).trans
        (((hre a haT.1 haT.2).symm.trans (hre b hbT.1 hbT.2)).dist_anti hle)
      att := h.att
      dead := h.dead }

/-! ## Every hole has something to do -/

/-- **Every hole on its way has something to do.** `H₀` holds the block that is being filled. -/
theorem Ok.exists_does {σ : St} (h : Ok σ) {H₀ : Set Cell} (hH : ∀ c ∈ H₀, Leaf σ σ.r c ∧ ¬ Full σ c)
    (hE : ∀ c ∈ σ.T, c ∉ H₀ → ¬ Full σ c → ∃ q ∈ σ.fil, q ∈ blk c)
    (hF : ∀ a b, Leaf σ a b → b ≠ σ.r → b ∈ σ.hol →
      ¬ ((σ.fil ∩ blk b).ncard ≤ 1 ∨ b ∈ σ.stay ∧ (σ.fil ∩ blk b).ncard ≤ 2))
    (hr : ∃ c, σ.H.Adj σ.r c ∧ c ∉ H₀) {b : Cell} (hb : b ∈ σ.hol) (hbT : b ∈ σ.T) :
    ∃ L N Q, Does σ b L N Q ∧ ∀ c ∈ H₀, ∀ q ∈ L, q ∉ blk c := by
  have hbf := (h.hole b (Or.inl hb)).1
  have hbH : ∀ c ∈ H₀, ∀ q ∈ blk b, q ∉ blk c := fun c hc q hq hqc =>
    (hH c hc).2 (blk_unique hq hqc ▸ hbf)
  by_cases hch : ∃ c, σ.H.Adj b c ∧ σ.H.dist σ.r c = σ.H.dist σ.r b + 1 ∧ c ∉ H₀
  · obtain ⟨c, h1, h2, h3⟩ := hch
    by_cases hcf : Full σ c
    · exact ⟨_, _, _, .hop h1 h2 hcf, fun _ _ q hq => absurd hq (Set.notMem_empty q)⟩
    · have hcT := (h.edge _ _ h1).2.1
      obtain ⟨a, m, y, j, k1, -, k3, k4, k5⟩ := (h.part c hcT).resolve_left hcf
      obtain rfl := k1.2 b h1
      obtain ⟨q, hq, hqc⟩ := hE c hcT h3 hcf
      obtain ⟨i, hi, -⟩ := (k5 q hqc).1 hq
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le i) hi)
      rw [Nat.zero_add] at k4 k5
      refine ⟨_, _, _, .take (j := j) k1 (fun e => hcf (e ▸ h.rootFull)) hcf k3 (by omega) k5, ?_⟩
      rintro c' hc' _ rfl hq'
      have := ((k3.cells (y j)).2 ⟨j, by omega, rfl⟩).1.1
      exact h3 (blk_unique this hq' ▸ hc')
  · have hbr : b ≠ σ.r := by
      rintro rfl
      obtain ⟨c, h1, h2⟩ := hr
      refine hch ⟨c, h1, (h.up h1).resolve_left fun e => ?_, h2⟩
      rw [SimpleGraph.dist_self] at e
      omega
    obtain ⟨a, h1, h2⟩ := h.exists_par hbT hbr
    have hl : Leaf σ a b := by
      refine ⟨h1, fun x hx => ?_⟩
      rcases h.up hx with e | e
      · by_cases hxH : x ∈ H₀
        · exact absurd ((hH x hxH).1.2 b hx.symm) hbr
        · exact absurd ⟨x, hx.symm, e, hxH⟩ hch
      · exact h.par hx h1 e h2
    by_cases hg : ∃ g ∈ σ.fil, g ∈ blk b ∧ g ∉ body b
    · obtain ⟨g, g1, g2, g3⟩ := hg
      refine ⟨_, _, _, .corner hl hbr g1 g2 g3, ?_⟩
      rintro c hc _ rfl
      exact hbH c hc _ g2
    · obtain ⟨m, y, hy⟩ := fillOrdAt a b (σ.al ∩ blk b) (h.edge _ _ h1).2.2
      have hcon : ∀ p ∈ blk b, (p ∈ σ.fil ↔ ∃ i < m, p = y i) := by
        intro p hp
        rw [← hy.cells p]
        constructor
        · intro k
          exact ⟨by_contra fun k' => hg ⟨p, k, hp, k'⟩, fun k' => Set.disjoint_left.1 h.dis k'.1 k⟩
        · exact fun k => (hbf k.1).resolve_left fun k' => k.2 ⟨k', hp⟩
      have hm : 2 ≤ m := by
        by_contra hm
        refine hF a b hl hbr hb (Or.inl ?_)
        have hs : σ.fil ∩ blk b ⊆ {y 0} := by
          rintro p ⟨k1, k2⟩
          obtain ⟨i, hi, rfl⟩ := (hcon p k2).1 k1
          obtain rfl : i = 0 := by omega
          rfl
        exact (Set.ncard_le_ncard hs (Set.finite_singleton _)).trans (Set.ncard_singleton _).le
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hm
      rw [Nat.add_comm] at hy hcon
      have hyb : ∀ i < m + 2, y i ∈ blk b := fun i hi => ((hy.cells _).2 ⟨i, hi, rfl⟩).1.1
      by_cases hs : b ∈ σ.stay
      · refine ⟨_, _, _, .two hl hbr hs hy hcon, ?_⟩
        rintro c hc _ (rfl | rfl)
        · exact hbH c hc _ (hyb _ (by omega))
        · exact hbH c hc _ (hyb _ (by omega))
      · refine ⟨_, _, _, .one (m := m + 1) hl hbr hs hy hcon, ?_⟩
        rintro c hc _ rfl
        exact hbH c hc _ (hyb _ (by omega))

/-! ## The mass gives the root another child -/

/-- A block has at most 1600 cells. -/
private theorem flow_blk_card (b : Cell) : (blk b).ncard ≤ 1600 := by
  have h : blk b ⊆ ((Finset.Icc (40 * b.1) (40 * b.1 + 39) ×ˢ Finset.Icc (40 * b.2) (40 * b.2 + 39) :
      Finset (ℤ × ℤ)) : Set (ℤ × ℤ)) := by
    rintro p ⟨h1, h2, h3, h4⟩
    simp only [Finset.coe_product, Finset.coe_Icc, Set.mem_prod, Set.mem_Icc]
    omega
  refine (Set.ncard_le_ncard h (Finset.finite_toSet _)).trans ?_
  rw [Set.ncard_coe_finset, Finset.card_product, Int.card_Icc, Int.card_Icc]
  have e1 : (40 * b.1 + 39 + 1 - 40 * b.1).toNat = 40 := by omega
  have e2 : (40 * b.2 + 39 + 1 - 40 * b.2).toNat = 40 := by omega
  rw [e1, e2]

/-- If every block of the body is `u` or `v`, the shape has at most 3200 modules more than living cells:
outside the body the holes pay for the dead modules. -/
theorem Ok.mass_le {σ : St} (h : Ok σ) {u v : Cell} (hT : ∀ b ∈ σ.T, b = u ∨ b = v) :
    σ.shape.ncard ≤ σ.al.ncard + 3200 := by
  classical
  obtain ⟨Ho, hHo⟩ : ∃ Ho : Set Cell, Ho = (σ.al ∪ σ.fil) \ σ.shape := ⟨_, rfl⟩
  obtain ⟨F, hF⟩ : ∃ F : Set Cell, F = {p | p ∈ σ.fil ∧ p ∉ blk u ∧ p ∉ blk v} := ⟨_, rfl⟩
  have fHo : Ho.Finite := by rw [hHo]; exact h.fin.subset Set.sdiff_subset
  have fF : F.Finite := by rw [hF]; exact h.fin.subset fun p hp => Or.inr hp.1
  have fa : σ.al.Finite := h.fin.subset Set.subset_union_left
  let f : Cell → Cell := fun p => (p.1 / 40, p.2 / 40)
  have hf : ∀ p b : Cell, f p = b ↔ p ∈ blk b := by
    rintro ⟨x, y⟩ ⟨b1, b2⟩
    simp only [f, blk, Prod.mk.injEq, Set.mem_ofPred_eq]
    omega
  have hmid : ∀ b ∈ σ.hol, mid b ∈ Ho := fun b hb => by
    rw [hHo]; exact ⟨(h.hole b (Or.inl hb)).1 (mid_mem_body b), mid_notMem_shape hb⟩
  have hbay : ∀ b ∈ σ.stay, bay b ∈ Ho := fun b hb => by
    rw [hHo]; exact ⟨(h.hole b (Or.inr hb)).1 (bay_mem_body b), bay_notMem_shape hb⟩
  have key : fF.toFinset.card ≤ fHo.toFinset.card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := f) (t := fF.toFinset.image f)
      (fun p hp => Finset.mem_coe.2 (Finset.mem_image_of_mem f (Finset.mem_coe.1 hp)))]
    refine le_trans (Finset.sum_le_sum fun b hb => ?_)
      ((Finset.sum_card_fiberwise_eq_card_filter fHo.toFinset (fF.toFinset.image f) f).le.trans
        (Finset.card_filter_le _ _))
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hb
    generalize hbe : f p = b
    have hpb := (hf p b).1 hbe
    have hpF := fF.mem_toFinset.1 hp
    rw [hF] at hpF
    obtain ⟨x, hx, hpx⟩ := h.home p hpF.1
    obtain rfl := blk_unique hpb hpx
    have hbT : b ∉ σ.T := fun k => by
      rcases hT b k with rfl | rfl
      · exact hpF.2.1 hpb
      · exact hpF.2.2 hpb
    have hle : (fF.toFinset.filter fun a => f a = b).card ≤ (σ.fil ∩ blk b).ncard := by
      rw [← Set.ncard_coe_finset]
      refine Set.ncard_le_ncard ?_ ((blk_finite b).subset Set.inter_subset_right)
      intro q hq
      obtain ⟨q1, q2⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hq)
      have q3 := fF.mem_toFinset.1 q1
      rw [hF] at q3
      exact ⟨q3.1, (hf q b).1 q2⟩
    have hx' := hx.resolve_left hbT
    have m1 : b ∈ σ.hol → mid b ∈ fHo.toFinset.filter fun a => f a = b := fun k =>
      Finset.mem_filter.2 ⟨fHo.mem_toFinset.2 (hmid b k), (hf _ _).2 (mid_mem_body b).1⟩
    have m2 : b ∈ σ.stay → bay b ∈ fHo.toFinset.filter fun a => f a = b := fun k =>
      Finset.mem_filter.2 ⟨fHo.mem_toFinset.2 (hbay b k), (hf _ _).2 (bay_mem_body b).1⟩
    rcases ((h.hole b hx').2 hbT).2 with k | ⟨k1, k2, k3⟩
    · refine hle.trans (k.trans (Finset.card_pos.2 ?_))
      exact hx'.elim (fun k => ⟨_, m1 k⟩) fun k => ⟨_, m2 k⟩
    · refine hle.trans (k3.trans ?_)
      rw [← Finset.card_pair (mid_ne_bay b b)]
      refine Finset.card_le_card ?_
      intro q hq
      rcases Finset.mem_insert.1 hq with rfl | hq
      · exact m1 k1
      · rw [Finset.mem_singleton.1 hq]; exact m2 k2
  rw [← Set.ncard_eq_toFinset_card _ fF, ← Set.ncard_eq_toFinset_card _ fHo] at key
  have e1 : Ho.ncard + σ.shape.ncard = (σ.al ∪ σ.fil).ncard := by
    rw [hHo]; exact Set.ncard_sdiff_add_ncard_of_subset Set.sdiff_subset h.fin
  have e2 : (σ.al ∪ σ.fil).ncard ≤ σ.al.ncard + (F.ncard + ((blk u).ncard + (blk v).ncard)) := by
    have hs : σ.al ∪ σ.fil ⊆ σ.al ∪ (F ∪ (blk u ∪ blk v)) := by
      rintro p (k | k)
      · exact Or.inl k
      · rw [hF]
        by_cases k1 : p ∈ blk u
        · exact Or.inr (Or.inr (Or.inl k1))
        by_cases k2 : p ∈ blk v
        · exact Or.inr (Or.inr (Or.inr k2))
        · exact Or.inr (Or.inl ⟨k, k1, k2⟩)
    refine (Set.ncard_le_ncard hs (fa.union (fF.union ((blk_finite u).union (blk_finite v))))).trans ?_
    refine (Set.ncard_union_le _ _).trans (Nat.add_le_add_left ?_ _)
    exact (Set.ncard_union_le _ _).trans (Nat.add_le_add_left (Set.ncard_union_le _ _) _)
  have := flow_blk_card u
  have := flow_blk_card v
  omega

/-! ## The macro round -/

/-- The macro round, if nothing is left to leave the body. -/
theorem Ok.round {σ : St} {c : ℕ} (hC : ∀ (S X : Set Cell) (A B q g : Cell), grid.Adj A B → Thick S A →
      body B ⊆ S → q ∈ spots A → q ∉ S → g ∈ S → g ∈ blk B → g ∉ body B → X ⊆ S ∩ blk B → g ∉ X →
      (∀ p ∈ blk B, grid.Adj p g → p ∉ X) → ConnectedShape S → ConnectedShape ((S \ blk B) ∪ X) →
      LocalRun c Set.univ S (insert q (S \ {g})))
    (h : Ok σ) (hM : Mass 4788 σ) {w : Cell} {H₀ : Set Cell}
    (hH : ∀ x ∈ H₀, x = w ∧ Leaf σ σ.r x ∧ ¬ Full σ x)
    (hE : ∀ c ∈ σ.T, c ∉ H₀ → ¬ Full σ c → ∃ q ∈ σ.fil, q ∈ blk c)
    (hF : ∀ a b, Leaf σ a b → b ≠ σ.r → b ∈ σ.hol →
      ¬ ((σ.fil ∩ blk b).ncard ≤ 1 ∨ b ∈ σ.stay ∧ (σ.fil ∩ blk b).ncard ≤ 2)) :
    ∃ σ' : St, Next (c + 15200) σ σ' ∧ (∀ k, Clear k σ → Clear (k + 1) σ') ∧
      ∀ x ∈ H₀, Leaf σ' σ'.r x ∧ σ'.fil ∩ blk x = σ.fil ∩ blk x := by
  have hr : ∃ c, σ.H.Adj σ.r c ∧ c ∉ H₀ := by
    by_contra hn
    have hcl : ∀ x, Relation.ReflTransGen σ.H.Adj σ.r x → x = σ.r ∨ x ∈ H₀ := by
      intro x hx
      induction hx with
      | refl => exact Or.inl rfl
      | @tail x x' _ hl ih =>
        rcases ih with rfl | ih
        · exact Or.inr (by_contra fun k => hn ⟨x', hl, k⟩)
        · exact Or.inl ((hH x ih).2.1.2 x' hl.symm)
    have := h.mass_le (u := σ.r) (v := w) fun b hb =>
      (hcl b ((SimpleGraph.reachable_iff_reflTransGen _ _).1 (h.reach b hb))).imp id fun k => (hH b k).1
    unfold Mass at hM
    omega
  have hex : ∀ b, ∃ L N Q : Set Cell, b ∈ σ.hol ∧ b ∈ σ.T → Does σ b L N Q ∧
      ∀ c ∈ H₀, ∀ q ∈ L, q ∉ blk c := by
    intro b
    by_cases hb : b ∈ σ.hol ∧ b ∈ σ.T
    · obtain ⟨L, N, Q, h1⟩ := h.exists_does (fun c hc => (hH c hc).2) hE hF hr hb.1 hb.2
      exact ⟨L, N, Q, fun _ => h1⟩
    · exact ⟨∅, ∅, ∅, fun k => absurd k hb⟩
  choose L N Q hd using hex
  have ha : Acts σ {b | b ∈ σ.hol ∧ b ∈ σ.T} L N Q := ⟨h, fun _ => Iff.rfl, fun b hb => (hd b hb).1⟩
  refine ⟨aft σ L N Q {b | b ∈ σ.hol ∧ b ∈ σ.T},
    ⟨ha.after, ha.run hC, rfl, rfl, fun _ k => k.1, subset_rfl⟩, fun k hk => ha.clear hk, fun x hx => ?_⟩
  refine ⟨(hH x hx).2.1, ?_⟩
  ext p
  exact ⟨fun k => ⟨k.1.1, k.2⟩, fun k => ⟨⟨k.1, fun b hb hpb => (hd b hb).2 x hx p hpb k.2⟩, k.2⟩⟩

/-- **M, the macro round**, from the corner obligation alone. -/
theorem flow_of_corner (hC : CornerStmt) : Flow := by
  obtain ⟨c, hC⟩ := hC
  refine ⟨c + 15200, fun σ w h hM => ?_⟩
  obtain ⟨H₀, hH₀⟩ : ∃ H₀ : Set Cell, H₀ = {x | x = w ∧ Held σ w} := ⟨_, rfl⟩
  have hH : ∀ x ∈ H₀, x = w ∧ Leaf σ σ.r x ∧ ¬ Full σ x := by
    rw [hH₀]; rintro x ⟨rfl, k⟩; exact ⟨rfl, k⟩
  have hrf := h.rootFull
  -- leaves without dead modules
  obtain ⟨Z₁, hZ₁⟩ : ∃ Z₁ : Set Cell, Z₁ = {c | c ∈ σ.T ∧ c ∉ H₀ ∧ ¬ Full σ c ∧ ∀ q ∈ σ.fil, q ∉ blk c} :=
    ⟨_, rfl⟩
  have m₁ : ∀ c, c ∈ Z₁ ↔ c ∈ σ.T ∧ c ∉ H₀ ∧ ¬ Full σ c ∧ ∀ q ∈ σ.fil, q ∉ blk c := fun c => by rw [hZ₁]; rfl
  obtain ⟨h₁, c₁⟩ := h.cut (Z := Z₁) (by
    intro z hz
    obtain ⟨k1, k2, k3, k4⟩ := (m₁ z).1 hz
    refine ⟨fun e => k3 (e ▸ hrf), ?_, fun k => absurd (h.hole z k).1 k3, fun p hp hpz => absurd hpz (k4 p hp)⟩
    obtain ⟨a, m, y, j, k5, -⟩ := (h.part z k1).resolve_left k3
    exact ⟨a, k5⟩)
  have hH₁ : ∀ x ∈ H₀, x = w ∧ Leaf (cut σ Z₁) σ.r x ∧ ¬ Full σ x := fun x hx =>
    ⟨(hH x hx).1, (hH x hx).2.1.cut (fun k => ((m₁ _).1 k).2.2.1 hrf) (fun k => ((m₁ _).1 k).2.1 hx),
      (hH x hx).2.2⟩
  generalize hσ₁ : cut σ Z₁ = σ₁ at h₁ c₁ hH₁
  have a₁ : σ₁.al = σ.al ∧ σ₁.fil = σ.fil ∧ σ₁.hol = σ.hol ∧ σ₁.stay = σ.stay ∧ σ₁.r = σ.r ∧
      σ₁.T = σ.T \ Z₁ ∧ σ₁.shape = σ.shape := by
    subst hσ₁; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  -- full leaves with as many holes as dead modules
  obtain ⟨Z₂, hZ₂⟩ : ∃ Z₂ : Set Cell, Z₂ = {b | b ≠ σ₁.r ∧ b ∈ σ₁.hol ∧ (∃ a, Leaf σ₁ a b) ∧
      ((σ₁.fil ∩ blk b).ncard ≤ 1 ∨ b ∈ σ₁.stay ∧ (σ₁.fil ∩ blk b).ncard ≤ 2)} := ⟨_, rfl⟩
  have m₂ : ∀ b, b ∈ Z₂ ↔ b ≠ σ₁.r ∧ b ∈ σ₁.hol ∧ (∃ a, Leaf σ₁ a b) ∧
      ((σ₁.fil ∩ blk b).ncard ≤ 1 ∨ b ∈ σ₁.stay ∧ (σ₁.fil ∩ blk b).ncard ≤ 2) := fun b => by rw [hZ₂]; rfl
  obtain ⟨h₂, c₂⟩ := h₁.cut (Z := Z₂) (by
    intro z hz
    obtain ⟨k1, k2, k3, k4⟩ := (m₂ z).1 hz
    refine ⟨k1, k3, fun _ => ⟨?_, k4.imp id fun k => ⟨k2, k⟩⟩, fun _ _ _ => Or.inl k2⟩
    by_contra hn
    have hf := (h₁.hole z (Or.inl k2)).1
    have hall : ∀ p ∈ body z, p ∈ σ₁.fil ∩ blk z := fun p hp =>
      ⟨(hf hp).resolve_left fun k => hn ⟨p, k, hp.1⟩, hp.1⟩
    have h3 : ({mid z, bay z, nook z} : Set Cell) ⊆ σ₁.fil ∩ blk z := by
      rintro _ (rfl | rfl | rfl)
      · exact hall _ (mid_mem_body z)
      · exact hall _ (bay_mem_body z)
      · exact hall _ (nook_mem_body z)
    have h4 := Set.ncard_le_ncard h3 ((blk_finite z).subset Set.inter_subset_right)
    have h5 : ({mid z, bay z, nook z} : Set Cell).ncard = 3 :=
      Set.ncard_eq_three.2 ⟨_, _, _, mid_ne_bay _ _, mid_ne_nook _ _, bay_ne_nook _ _, rfl⟩
    omega)
  have hfull : ∀ x, Full σ₁ x ↔ Full σ x := fun x => by unfold Full; rw [a₁.1, a₁.2.1]
  have hH₂ : ∀ x ∈ H₀, x = w ∧ Leaf (cut σ₁ Z₂) (cut σ₁ Z₂).r x ∧ ¬ Full (cut σ₁ Z₂) x := by
    intro x hx
    obtain ⟨k1, k2, k3⟩ := hH₁ x hx
    have k3' : ¬ Full σ₁ x := fun k => k3 ((hfull x).1 k)
    refine ⟨k1, Leaf.cut (a₁.2.2.2.2.1 ▸ k2) (fun k => ((m₂ _).1 k).1 rfl) fun k => ?_, k3'⟩
    exact k3' (h₁.hole x (Or.inl ((m₂ _).1 k).2.1)).1
  have hM₂ : Mass 4788 (cut σ₁ Z₂) := by
    have : Mass 4788 σ₁ := by unfold Mass at hM ⊢; rw [a₁.1, a₁.2.2.2.2.2.2]; exact hM
    exact this
  obtain ⟨σ', b1, b2, b3⟩ := h₂.round hC hM₂ hH₂ (by
      intro c hc hcH hcf
      by_contra hn
      have hc₁ : c ∈ σ₁.T := hc.1
      rw [a₁.2.2.2.2.2.1] at hc₁
      refine hc₁.2 ((m₁ c).2 ⟨hc₁.1, hcH, fun k => hcf ((hfull c).2 k), fun q hq hqc => hn ⟨q, ?_, hqc⟩⟩)
      change q ∈ σ₁.fil
      rw [a₁.2.1]; exact hq) (by
      intro a b hl hbr hb hfew
      have hbT := (h₂.edge _ _ hl.1).2.1
      refine hbT.2 ((m₂ b).2 ⟨hbr, hb, ⟨a, hl.1.1, fun x hx => ?_⟩, hfew⟩)
      by_cases hxZ : x ∈ Z₂
      · exfalso
        have k := h₁.gap x ((m₂ x).1 hxZ).2.1 b hb (h₁.edge _ _ hx).1 hbT.1 hx.ne
        have := dist_one hx
        omega
      · exact hl.2 x ⟨hx, hxZ, hbT.2⟩)
  have hsh : (cut σ₁ Z₂).shape = σ.shape := a₁.2.2.2.2.2.2
  refine ⟨σ', ⟨b1.ok, hsh ▸ b1.go, b1.al.trans a₁.1, b1.r.trans a₁.2.2.2.2.1, ?_, ?_⟩,
    fun k hk => b2 k (c₂ k (c₁ k hk)), fun hw => ?_⟩
  · exact b1.stay.trans a₁.2.2.2.1.subset
  · refine b1.T.trans (Set.sdiff_subset.trans ?_)
    rw [a₁.2.2.2.2.2.1]
    exact Set.sdiff_subset
  · obtain ⟨k1, k2⟩ := b3 w (by rw [hH₀]; exact ⟨rfl, hw⟩)
    refine ⟨k1, k2.trans ?_⟩
    change σ₁.fil ∩ blk w = _
    rw [a₁.2.1]

/-- **M: `FlowStmt` as named.** The premise `RestStmt` is not used: `conn_many` treats all leaves at once. -/
theorem flowStmt : FlowStmt := fun _ hC => flow_of_corner hC

end MobilityMatters.Survey.CentralisedTransformations.SlidingParallel.CompactDesign.Two.Plan
