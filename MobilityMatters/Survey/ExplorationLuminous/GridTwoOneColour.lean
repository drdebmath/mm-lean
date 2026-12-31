module

public import MobilityMatters.Survey.ExplorationLuminous.GridOneRobot

@[expose] public section

/-!
# Two robots with one colour cannot explore a grid and stop (12 Nov 2026)

The row `lb_Bramas2023Chirality_grid_fsync_stop_chirality_phi2_1` (and the lower half of
`optimal_colours_grid_fsync_stop_chirality_phi2`): no algorithm of two robots with one colour
(oblivious: the generated model allows one state) explores every grid and stops, FSYNC, `φ = 2`,
a common chirality, from the algorithm's designated start.

[Bramas2023Chirality] Theorem 2 proves this for **perpetual** exploration; its Lemma 1 (start from
any configuration the run reaches) does not hold for terminating exploration from a designated
start, and [Nagahama2022Grid] Table 1 cites it for the terminating case
(`proof/grid-terminating-two-one-colour.md`).  The argument here is for the terminating case.

**The adversary** (rotations only), on the grid `20 × 20`; a robot is *deep* when it sees no wall
(`deepZ`: every node within distance 2 is in the grid):
* two deep robots that see each other (or share a node) get frames a half turn apart: their views
  are equal, so they take the same local action and move in opposite directions, and the sum of
  their positions is fixed;
* a deep robot that does not see its partner sees the same view in every frame, and the adversary
  sends any step to its *trap partner* (the node of the same row whose column differs in the last
  bit, `tr`): it oscillates between two nodes;
* every other robot gets the identity frame.

**The positions follow a step relation** (`Step`, part A) and **a corner of the core `7..12 ×
7..12` is never visited** (`avoids`): before the first visit of the core, no core node is
visited; from it on, the robots stay in a ball of radius 4 around their midpoint (`IA`), or
oscillate between four nodes (`JP`), or one is trapped deep while the other stays near the walls
(`IB`).

**Simulated first** (`search/grid-two-one-colour/relaxed.py`): the relaxed game in which every
robot chooses freely in every round (except the opposite moves of a deep pair) never covers the
core on `14 × 14` (core depth `≥ 5`: at most 14 of 16 core nodes) or `10 × 16` (depth `≥ 4`: 12
of 16); `20 × 20` with depth `≥ 7` is used here because its invariants are simple.
-/

namespace MobilityMatters.Survey.ExplorationLuminous.GridTwoOneColour

open MobilityMatters.Assemble.GridEgo

/-! ## A. Positions -/

/-- A point of the plane. -/
abbrev Pt := ℤ × ℤ

/-- A **deep** point of the grid `20 × 20`: every point within distance 2 is in the grid. -/
def deepZ (p : Pt) : Prop := 2 ≤ p.1 ∧ p.1 ≤ 17 ∧ 2 ≤ p.2 ∧ p.2 ≤ 17

/-- The column paired with `c`: the other column of `{2k, 2k + 1}`. -/
def trc (c : ℤ) : ℤ := c + 1 - 2 * (c % 2)

/-- The **trap partner**: same row, the paired column. -/
def tr (p : Pt) : Pt := (p.1, trc p.2)

/-- The **core**: rows and columns `7..12`. -/
def coreZ (p : Pt) : Prop := 7 ≤ p.1 ∧ p.1 ≤ 12 ∧ 7 ≤ p.2 ∧ p.2 ≤ 12

/-- Two robots see each other. -/
def near (P Q : Pt) : Prop := mNorm (Q - P) ≤ 2

/-- The move of one robot, its partner fixed: trapped if it is deep and alone, otherwise at most
one step. -/
def Mv (X Y X' : Pt) : Prop :=
  (deepZ X ∧ ¬ near X Y ∧ (X' = X ∨ X' = tr X)) ∨ (¬ (deepZ X ∧ ¬ near X Y) ∧ mNorm (X' - X) ≤ 1)

/-- **One round** of the positions under the adversary. -/
def Step (P Q P' Q' : Pt) : Prop :=
  (deepZ P ∧ deepZ Q ∧ near P Q ∧ ∃ m : Pt, mNorm m ≤ 1 ∧ P' = P + m ∧ Q' = Q - m) ∨
  (deepZ P ∧ deepZ Q ∧ ¬ near P Q ∧ ((P' = P ∧ Q' = Q) ∨ (P' = tr P ∧ Q' = tr Q))) ∨
  (¬ (deepZ P ∧ deepZ Q) ∧ Mv P Q P' ∧ Mv Q P Q')

/-- `2p - c`. -/
def b2 (p c : Pt) : Pt := (2 * p.1 - c.1, 2 * p.2 - c.2)

/-- The ball of radius 4 around `c / 2`. -/
def Ball8 (c p : Pt) : Prop := mNorm (b2 p c) ≤ 8

/-- The points within distance 2 of `c / 2` are deep. -/
def BallDeep (c : Pt) : Prop := ∀ p : Pt, mNorm (b2 p c) ≤ 4 → deepZ p

/-- **A deep pair around `c / 2`**: both deep, the sum of the positions `c`, close now or after
the next trap step. -/
def JA (c P Q : Pt) : Prop :=
  deepZ P ∧ deepZ Q ∧ P + Q = c ∧ (mNorm (Q - P) ≤ 4 ∨ mNorm (tr Q - tr P) ≤ 4)

/-- **Two trapped robots**: at `(P0, Q0)` or at their trap partners, never in sight. -/
def JP (P0 Q0 P Q : Pt) : Prop :=
  ((P = P0 ∧ Q = Q0) ∨ (P = tr P0 ∧ Q = tr Q0)) ∧ deepZ P0 ∧ deepZ Q0 ∧ ¬ near P0 Q0 ∧
    ¬ near (tr P0) (tr Q0)

/-- **The invariant around a midpoint**. -/
def IA (c P Q : Pt) : Prop :=
  BallDeep c ∧ (JA c P Q ∨ ∃ P0 Q0, JP P0 Q0 P Q ∧ Ball8 c P0 ∧ Ball8 c Q0 ∧ Ball8 c (tr P0) ∧
    Ball8 c (tr Q0))

/-- A point near a wall: a coordinate at most 3 from an edge of the grid. -/
def low (p : Pt) : Prop := p.1 ≤ 3 ∨ 16 ≤ p.1 ∨ p.2 ≤ 3 ∨ 16 ≤ p.2

/-- Depth at least 6. -/
def deep6 (p : Pt) : Prop := 6 ≤ p.1 ∧ p.1 ≤ 13 ∧ 6 ≤ p.2 ∧ p.2 ≤ 13

/-- **One robot trapped deep** (`P`, in `{R0, tr R0}`), the other near the walls. -/
def IB (R0 P Q : Pt) : Prop :=
  (P = R0 ∨ P = tr R0) ∧ deep6 R0 ∧ deep6 (tr R0) ∧ (¬ deepZ Q ∨ (deepZ Q ∧ low Q ∧ low (tr Q)))

/-- The corners of the core. -/
def corner (X : Pt) : Prop := X = (7, 7) ∨ X = (7, 12) ∨ X = (12, 7) ∨ X = (12, 12)

theorem corner_core {X : Pt} (h : corner X) : coreZ X := by
  rcases h with rfl | rfl | rfl | rfl <;> simp [coreZ]

/-- Unfold the predicates on points into the integers. -/
macro "zify_pts" : tactic => `(tactic| (
  simp only [deepZ, trc, tr, coreZ, near, mNorm, b2, Ball8, low, deep6, Prod.ext_iff,
    Prod.mk_add_mk, Prod.mk_sub_mk, Prod.neg_mk,
    Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, Prod.fst_neg, Prod.snd_neg,
    true_and, and_true] at *;
  try dsimp only at *))

theorem near_comm (P Q : Pt) : near P Q ↔ near Q P := by
  obtain ⟨p1, p2⟩ := P; obtain ⟨q1, q2⟩ := Q
  zify_pts; omega

/-- The step relation is symmetric in the two robots. -/
theorem step_swap {P Q P' Q' : Pt} (h : Step P Q P' Q') : Step Q P Q' P' := by
  rcases h with ⟨hP, hQ, hn, m, hm, rfl, rfl⟩ | ⟨hP, hQ, hn, hs⟩ | ⟨hd, h1, h2⟩
  · refine Or.inl ⟨hQ, hP, (near_comm _ _).1 hn, -m, ?_, ?_, ?_⟩
    · obtain ⟨m1, m2⟩ := m; zify_pts; omega
    · exact sub_eq_add_neg _ _
    · rw [sub_neg_eq_add]
  · refine Or.inr (Or.inl ⟨hQ, hP, fun h => hn ((near_comm _ _).1 h), ?_⟩)
    rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
  · exact Or.inr (Or.inr ⟨fun h => hd ⟨h.2, h.1⟩, h2, h1⟩)

theorem tr_tr (p : Pt) : tr (tr p) = p := by
  obtain ⟨x, y⟩ := p; zify_pts; omega

theorem deepZ_tr {p : Pt} (h : deepZ p) : deepZ (tr p) := by
  obtain ⟨x, y⟩ := p; zify_pts; omega

/-! ### The closure of the three invariants -/

theorem JP_step {P0 Q0 P Q P' Q' : Pt} (h : JP P0 Q0 P Q) (hs : Step P Q P' Q') :
    JP P0 Q0 P' Q' := by
  obtain ⟨hpos, hP0, hQ0, hn0, hn1⟩ := h
  refine ⟨?_, hP0, hQ0, hn0, hn1⟩
  have hdP : deepZ P := by rcases hpos with ⟨rfl, -⟩ | ⟨rfl, -⟩; exacts [hP0, deepZ_tr hP0]
  have hdQ : deepZ Q := by rcases hpos with ⟨-, rfl⟩ | ⟨-, rfl⟩; exacts [hQ0, deepZ_tr hQ0]
  have hnn : ¬ near P Q := by rcases hpos with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [hn0, hn1]
  rcases hs with ⟨-, -, hn, -⟩ | ⟨-, -, -, hs⟩ | ⟨hd, -⟩
  · exact absurd hn hnn
  · rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hpos
    · rcases hpos with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
      · exact Or.inl ⟨tr_tr _, tr_tr _⟩
  · exact absurd ⟨hdP, hdQ⟩ hd

theorem IA_step {c P Q P' Q' : Pt} (h : IA c P Q) (hs : Step P Q P' Q') : IA c P' Q' := by
  obtain ⟨hbd, hJ | ⟨P0, Q0, hJP, h1, h2, h3, h4⟩⟩ := h
  · obtain ⟨hP, hQ, hsum, hcl⟩ := hJ
    refine ⟨hbd, ?_⟩
    rcases hs with ⟨-, -, hn, m, hm, rfl, rfl⟩ | ⟨-, -, hn, hs⟩ | ⟨hd, -⟩
    · -- a pair: opposite moves
      left
      have hb1 : mNorm (b2 (P + m) c) ≤ 4 := by
        rw [← hsum]; obtain ⟨p1, p2⟩ := P; obtain ⟨q1, q2⟩ := Q; obtain ⟨m1, m2⟩ := m
        zify_pts; omega
      have hb2 : mNorm (b2 (Q - m) c) ≤ 4 := by
        rw [← hsum]; obtain ⟨p1, p2⟩ := P; obtain ⟨q1, q2⟩ := Q; obtain ⟨m1, m2⟩ := m
        zify_pts; omega
      refine ⟨hbd _ hb1, hbd _ hb2, ?_, Or.inl ?_⟩
      · rw [← hsum]; abel
      · obtain ⟨p1, p2⟩ := P; obtain ⟨q1, q2⟩ := Q; obtain ⟨m1, m2⟩ := m
        zify_pts; omega
    · rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨hP, hQ, hsum, hcl⟩
      · by_cases he : trc P.2 + trc Q.2 = P.2 + Q.2
        · -- opposite trap steps: the sum is kept
          left
          refine ⟨deepZ_tr hP, deepZ_tr hQ, ?_, ?_⟩
          · rw [← hsum]; clear hsum hcl hbd hn
            obtain ⟨p1, p2⟩ := P; obtain ⟨q1, q2⟩ := Q
            zify_pts; omega
          · rw [tr_tr, tr_tr]; exact hcl.symm
        · -- trap steps in the same direction: trapped for ever
          right
          refine ⟨P, Q, ⟨Or.inr ⟨rfl, rfl⟩, hP, hQ, hn, ?_⟩, ?_, ?_, ?_, ?_⟩ <;>
            (try rw [← hsum]) <;> (obtain ⟨p1, p2⟩ := P; obtain ⟨q1, q2⟩ := Q; zify_pts; omega)
    · exact absurd ⟨hP, hQ⟩ hd
  · exact ⟨hbd, Or.inr ⟨P0, Q0, JP_step hJP hs, h1, h2, h3, h4⟩⟩

theorem IB_step {R0 P Q P' Q' : Pt} (h : IB R0 P Q) (hs : Step P Q P' Q') : IB R0 P' Q' := by
  obtain ⟨hr, h6, h6t, hq⟩ := h
  have hd6 : deep6 P := by rcases hr with rfl | rfl; exacts [h6, h6t]
  have hdP : deepZ P := by obtain ⟨x, y⟩ := P; zify_pts; omega
  have hfar : ¬ near P Q := by
    rcases hq with hq | ⟨-, hq, -⟩
    · obtain ⟨x, y⟩ := P; obtain ⟨u, v⟩ := Q; zify_pts; omega
    · obtain ⟨x, y⟩ := P; obtain ⟨u, v⟩ := Q; zify_pts; omega
  have hrP' : ∀ P', (P' = P ∨ P' = tr P) → (P' = R0 ∨ P' = tr R0) := by
    rintro P' (rfl | rfl)
    · exact hr
    · rcases hr with rfl | rfl
      · exact Or.inr rfl
      · exact Or.inl (tr_tr _)
  rcases hs with ⟨-, -, hn, -⟩ | ⟨-, hdQ, -, hs⟩ | ⟨hd, h1, h2⟩
  · exact absurd hn hfar
  · -- both deep: both trapped
    have hlow : low Q ∧ low (tr Q) := by
      rcases hq with hq | ⟨-, hl⟩
      · exact absurd hdQ hq
      · exact hl
    rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨hrP' _ (Or.inl rfl), h6, h6t, Or.inr ⟨hdQ, hlow⟩⟩
    · refine ⟨hrP' _ (Or.inr rfl), h6, h6t, Or.inr ⟨deepZ_tr hdQ, hlow.2, ?_⟩⟩
      rw [tr_tr]; exact hlow.1
  · -- the partner is near a wall: it moves at most one step
    have hdQ : ¬ deepZ Q := fun hQ => hd ⟨hdP, hQ⟩
    refine ⟨?_, h6, h6t, ?_⟩
    · rcases h1 with ⟨-, -, hx⟩ | ⟨hx, -⟩
      · exact hrP' _ hx
      · exact absurd ⟨hdP, hfar⟩ hx
    · rcases h2 with ⟨hx, -⟩ | ⟨-, hm⟩
      · exact absurd hx hdQ
      · by_cases hQ' : deepZ Q'
        · right
          refine ⟨hQ', ?_, ?_⟩ <;>
            (obtain ⟨u, v⟩ := Q; obtain ⟨u', v'⟩ := Q'; zify_pts; omega)
        · exact Or.inl hQ'

/-! ### A corner the robots never reach -/

theorem corner_not_both_ball (c : Pt) : ¬ (Ball8 c (7, 7) ∧ Ball8 c (12, 12)) := by
  obtain ⟨c1, c2⟩ := c; rintro ⟨h1, h2⟩; zify_pts; omega

/-- Two trap pairs miss a corner. -/
theorem corner_free (A B : Pt) :
    ∃ X, corner X ∧ X ≠ A ∧ X ≠ tr A ∧ X ≠ B ∧ X ≠ tr B := by
  by_contra hno
  have key : ∀ X, corner X → X = A ∨ X = tr A ∨ X = B ∨ X = tr B := by
    intro X hX
    by_contra hX'
    simp only [not_or] at hX'
    exact hno ⟨X, hX, hX'.1, hX'.2.1, hX'.2.2.1, hX'.2.2.2⟩
  have h1 := key (7, 7) (Or.inl rfl)
  have h2 := key (7, 12) (Or.inr (Or.inl rfl))
  have h3 := key (12, 7) (Or.inr (Or.inr (Or.inl rfl)))
  have h4 := key (12, 12) (Or.inr (Or.inr (Or.inr rfl)))
  clear key hno
  obtain ⟨a1, a2⟩ := A; obtain ⟨b1, b2⟩ := B
  zify_pts
  omega

theorem low_not_corner {X Q : Pt} (hX : corner X) (h : ¬ deepZ Q ∨ (deepZ Q ∧ low Q ∧ low (tr Q))) :
    Q ≠ X := by
  rintro rfl
  have := corner_core hX
  obtain ⟨u, v⟩ := Q
  rcases h with h | ⟨-, h, -⟩ <;> (zify_pts; omega)

theorem deepZ_of_core {P : Pt} (h : coreZ P) : deepZ P := by
  obtain ⟨x, y⟩ := P; zify_pts; omega

set_option maxHeartbeats 2000000 in
theorem ballDeep_entry {P Q : Pt} (hc : coreZ P)
    (hcl : mNorm (Q - P) ≤ 4 ∨ mNorm (tr Q - tr P) ≤ 4) : BallDeep (P + Q) := by
  intro p hp
  obtain ⟨x, y⟩ := P; obtain ⟨u, v⟩ := Q; obtain ⟨p1, p2⟩ := p
  rcases hcl with hcl | hcl <;> (zify_pts; omega)

theorem ball_of_JA {c P Q : Pt} (h : JA c P Q) : Ball8 c P ∧ Ball8 c Q := by
  obtain ⟨-, -, hs, hc⟩ := h
  subst hs
  obtain ⟨x, y⟩ := P; obtain ⟨u, v⟩ := Q
  rcases hc with hc | hc <;> (zify_pts; omega)

theorem ball_of_IA {c P Q : Pt} (h : IA c P Q) : Ball8 c P ∧ Ball8 c Q := by
  rcases h with ⟨-, hJ | ⟨P0, Q0, ⟨hpos, -⟩, h1, h2, h3, h4⟩⟩
  · exact ball_of_JA hJ
  · rcases hpos with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [⟨h1, h2⟩, ⟨h3, h4⟩]

theorem JP_entry {P Q : Pt} (hP : deepZ P) (hQ : deepZ Q)
    (hcl : ¬ (mNorm (Q - P) ≤ 4 ∨ mNorm (tr Q - tr P) ≤ 4)) : JP P Q P Q := by
  refine ⟨Or.inl ⟨rfl, rfl⟩, hP, hQ, ?_, ?_⟩ <;>
    (obtain ⟨x, y⟩ := P; obtain ⟨u, v⟩ := Q; zify_pts; omega)

theorem IB_entry {P Q : Pt} (hc : coreZ P) (hQ : ¬ deepZ Q) : IB P P Q := by
  refine ⟨Or.inl rfl, ?_, ?_, Or.inl hQ⟩ <;> (obtain ⟨x, y⟩ := P; zify_pts; omega)

/-- Avoid a corner while staying in the ball of radius 4 around `c / 2`. -/
theorem corner_out_ball (c : Pt) : ∃ X, corner X ∧ ¬ Ball8 c X := by
  by_cases hX : Ball8 c (7, 7)
  · exact ⟨(12, 12), Or.inr (Or.inr (Or.inr rfl)), fun h => corner_not_both_ball c ⟨hX, h⟩⟩
  · exact ⟨(7, 7), Or.inl rfl, hX⟩

/-- **After the first visit of the core**: from a configuration with the first robot in the core,
some corner is never visited again. -/
theorem after_entry (pos : ℕ → Pt × Pt)
    (hstep : ∀ t, Step (pos t).1 (pos t).2 (pos (t + 1)).1 (pos (t + 1)).2) (t0 : ℕ)
    (hc : coreZ (pos t0).1) :
    ∃ X, corner X ∧ ∀ t, t0 ≤ t → (pos t).1 ≠ X ∧ (pos t).2 ≠ X := by
  have hind : ∀ (I : Pt → Pt → Prop), (∀ P Q P' Q', I P Q → Step P Q P' Q' → I P' Q') →
      I (pos t0).1 (pos t0).2 → ∀ t, t0 ≤ t → I (pos t).1 (pos t).2 := by
    intro I hI h0 t ht
    induction t, ht using Nat.le_induction with
    | base => exact h0
    | succ t _ ih => exact hI _ _ _ _ ih (hstep t)
  have hPd := deepZ_of_core hc
  by_cases hQd : deepZ (pos t0).2
  · by_cases hcl : mNorm ((pos t0).2 - (pos t0).1) ≤ 4 ∨
        mNorm (tr (pos t0).2 - tr (pos t0).1) ≤ 4
    · -- the midpoint invariant
      have hI := hind (IA ((pos t0).1 + (pos t0).2)) (fun _ _ _ _ h hs => IA_step h hs)
        ⟨ballDeep_entry hc hcl, Or.inl ⟨hPd, hQd, rfl, hcl⟩⟩
      obtain ⟨X, hX, hout⟩ := corner_out_ball ((pos t0).1 + (pos t0).2)
      refine ⟨X, hX, fun t ht => ?_⟩
      obtain ⟨b1, b2'⟩ := ball_of_IA (hI t ht)
      exact ⟨fun h => hout (h ▸ b1), fun h => hout (h ▸ b2')⟩
    · -- two trapped robots, never in sight
      have hI := hind (JP (pos t0).1 (pos t0).2) (fun _ _ _ _ h hs => JP_step h hs)
        (JP_entry hPd hQd hcl)
      obtain ⟨X, hX, h1, h2, h3, h4⟩ := corner_free (pos t0).1 (pos t0).2
      refine ⟨X, hX, fun t ht => ?_⟩
      obtain ⟨hpos, -⟩ := hI t ht
      rcases hpos with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e1, e2]
      exacts [⟨h1.symm, h3.symm⟩, ⟨h2.symm, h4.symm⟩]
  · -- the first robot trapped deep, the other near the walls
    have hI := hind (IB (pos t0).1) (fun _ _ _ _ h hs => IB_step h hs) (IB_entry hc hQd)
    obtain ⟨X, hX, h1, h2, -, -⟩ := corner_free (pos t0).1 (pos t0).1
    refine ⟨X, hX, fun t ht => ?_⟩
    obtain ⟨hr, -, -, hq⟩ := hI t ht
    refine ⟨?_, low_not_corner hX hq⟩
    rcases hr with e | e <;> rw [e]
    exacts [h1.symm, h2.symm]

/-- **Some corner of the core is never visited**, along any sequence of positions that follows
the step relation. -/
theorem avoids (pos : ℕ → Pt × Pt)
    (hstep : ∀ t, Step (pos t).1 (pos t).2 (pos (t + 1)).1 (pos (t + 1)).2) :
    ∃ X, corner X ∧ ∀ t, (pos t).1 ≠ X ∧ (pos t).2 ≠ X := by
  classical
  by_cases hex : ∃ t, coreZ (pos t).1 ∨ coreZ (pos t).2
  · set t0 := Nat.find hex with ht0
    have hbefore : ∀ t, t < t0 → ¬ coreZ (pos t).1 ∧ ¬ coreZ (pos t).2 := by
      intro t ht
      have := Nat.find_min hex ht
      push_neg at this
      exact this
    have hafter : ∃ X, corner X ∧ ∀ t, t0 ≤ t → (pos t).1 ≠ X ∧ (pos t).2 ≠ X := by
      rcases Nat.find_spec hex with h | h
      · exact after_entry pos hstep t0 h
      · obtain ⟨X, hX, hall⟩ := after_entry (fun t => ((pos t).2, (pos t).1))
          (fun t => step_swap (hstep t)) t0 h
        exact ⟨X, hX, fun t ht => ⟨(hall t ht).2, (hall t ht).1⟩⟩
    obtain ⟨X, hX, hall⟩ := hafter
    refine ⟨X, hX, fun t => ?_⟩
    by_cases ht : t0 ≤ t
    · exact hall t ht
    · obtain ⟨h1, h2⟩ := hbefore t (by omega)
      exact ⟨fun e => h1 (e ▸ corner_core hX), fun e => h2 (e ▸ corner_core hX)⟩
  · push_neg at hex
    refine ⟨(7, 7), Or.inl rfl, fun t => ⟨fun e => (hex t).1 (e ▸ corner_core (Or.inl rfl)),
      fun e => (hex t).2 (e ▸ corner_core (Or.inl rfl))⟩⟩

end MobilityMatters.Survey.ExplorationLuminous.GridTwoOneColour
