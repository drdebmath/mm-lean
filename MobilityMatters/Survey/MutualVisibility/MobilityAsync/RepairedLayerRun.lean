module

public import MobilityMatters.Survey.MutualVisibility.MobilityAsync.RepairedLayerGeometry

@[expose] public section

/-!
# Runs of the repaired one-layer program: the run invariant and Spread

Hub task 6909, stage 1, part (i).  **A program of our own, not the one of [Pramanick2026Mutual]**
(publisher PDF, pp. 470-486; Theorem 1, p. 486).  It replaces the last step of the paper's first
part (p. 476) and Alg. 3 (pp. 479-482), for starts with one layer that are not on a line.

`TableB` is the rule, as a condition on the output, so that everything holds for **any** program
that
agrees with it on the views `LayerView` (not on a line, only the five colours).  `LayerRun` is a run
under ASYNC in global coordinates: any robot of `F` may stop anywhere on its way, a Look may be
stale, moves overlap freely.  The theorems speak of every run and every set `F`.

**The argument.**  By induction over time, every robot is `Small`-displaced (`inv`, `small`), so no
two robots meet and every view is a view of the table.  Heights over a start edge only grow.  When a
robot commits to a move, of any two robots on different sides of it on its edge one is `Settled`:
off
the edge, or DONE (`edge_clean`).  Hence no robot that has moved is hidden behind another
(`chain_run`, `not_hidden`).  In every two epochs one more robot commits (`two_epochs`): the waiting
robot farthest from the origin is not blocked.

| source | Lean name | status |
|---|---|---|
| own, table B | `TableB`, `LayerView`, `LayerRun` | DEFINITION |
| own, NoCollision | `LayerRun.noCollision` | PROVED |
| own, only views of the table occur | `LayerRun.layerView` | PROVED |
| own, Certify (second clause) | `LayerRun.certify` | PROVED |
| own, neighbours that move together, a third robot stopped on its way | `LayerRun.edge_clean`, `LayerRun.chain_run` | PROVED |
| own, all DONE within `2 k + 2` epochs | `LayerRun.all_done` | PROVED |
| own, Spread | `LayerRun.spread` | PROVED |
| p. 486 Theorem 1, the survey row | none | STATED ONLY elsewhere; not proved here |

The link from the runs of the model to `LayerRun` is in `RepairedStageOne.lean`.
-/

namespace MobilityMatters.Survey.MutualVisibility.MobilityAsync.RepairedLayer

open MobilityMatters.Plane

noncomputable section

open Classical

/-! ## Table B -/

/-- The five **colours** of the one-layer program. -/
inductive LayerColour where
  /-- the start colour -/
  | off
  /-- on the boundary of the hull of the view -/
  | outer
  /-- inside the hull of the view -/
  | inner
  /-- moving -/
  | move
  /-- the move has ended -/
  | done
  deriving DecidableEq

variable {k : ℕ} {L : Type}

/-- The points of a coloured view. -/
def pts (O : Finset (P × L)) : Finset P := O.image Prod.fst

/-- The average of a finite set of points. -/
def mean (S : Finset P) : P := (S.card : ℝ)⁻¹ • ∑ x ∈ S, x

/-- `δ` is at most **a sixteenth of the width** of the view: of every altitude of every
non-collinear triple. -/
def WidthOK (S : Finset P) (δ : ℝ) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, cr a b c ≠ 0 → 16 * (δ * dist a b) ≤ |cr a b c|

/-- The view shows OFF, INNER or MOVE: an OUTER robot waits. -/
def Waits (ι : LayerColour → L) (O : Finset (P × L)) : Prop :=
  ∃ a ∈ O, a.2 = ι .off ∨ a.2 = ι .inner ∨ a.2 = ι .move

/-- The robot is strictly between two robots of its view, neither of them DONE. -/
def Blocked (ι : LayerColour → L) (p : P) (O : Finset (P × L)) : Prop :=
  ∃ a ∈ O, ∃ b ∈ O, a.1 ≠ b.1 ∧ p ∈ openSegment ℝ a.1 b.1 ∧ a.2 ≠ ι .done ∧ b.2 ≠ ι .done

/-- The views on which table B speaks: not on one line, and only the five colours. -/
def LayerView (ι : LayerColour → L) (O : Finset (P × L)) : Prop :=
  (∃ a ∈ pts O, ∃ b ∈ pts O, ∃ c ∈ pts O, cr a b c ≠ 0) ∧ ∀ a ∈ O, ∃ c, a.2 = ι c

/-- **Table B** (contract of #6909, part B): the robot at `p` with colour `c` and coloured view `O`
(its own point included) computes the colour `out.1` and the target `out.2`.  The step length is any
positive factor that respects the width; the concrete program takes the largest power of `1/2`. -/
def TableB (ι : LayerColour → L) (p : P) (c : LayerColour) (O : Finset (P × L)) (out : L × P) :
    Prop :=
  match c with
  | .off => out =
      (if p ∈ frontier (convexHull ℝ (pts O : Set P)) then ι .outer else ι .inner, p)
  | .inner => out = (ι .inner, p)
  | .outer => (Waits ι O ∨ Blocked ι p O → out = (ι .outer, p)) ∧
      (¬ (Waits ι O ∨ Blocked ι p O) → out.1 = ι .move ∧ ∃ e : ℝ, 0 < e ∧ e ≤ 1 / 2 ∧
        WidthOK (pts O) ‖e • (mean (pts O) - p)‖ ∧ out.2 = p + e • (mean (pts O) - p))
  | .move => out = (ι .done, p)
  | .done => out = (ι .done, p)

/-! ## Runs in global coordinates -/

/-- The coloured view of robot `i` in a snapshot, in global coordinates. -/
def viewOf (cf : Fin k → P × L) (i : Fin k) : Finset (P × L) :=
  (Finset.univ.filter fun j => j = i ∨ SeesOpaque (fun j => (cf j).1) i j).image cf

/-- The phase of a robot: waiting, holding a snapshot, or moving to a target. -/
inductive LPhase (k : ℕ) (L : Type) where
  /-- waiting -/
  | idle
  /-- the robot holds a snapshot -/
  | looked (cf : Fin k → P × L)
  /-- the robot moves to its target -/
  | moving (y : P)

/-- Positions, colours and phases. -/
structure LState (k : ℕ) (L : Type) where
  /-- the positions -/
  pos : Fin k → P
  /-- the colours -/
  col : Fin k → L
  /-- the phases -/
  ph : Fin k → LPhase k L

/-- What there is to see. -/
def LState.snap (s : LState k L) : Fin k → P × L := fun j => (s.pos j, s.col j)

/-- **One event** of a run of a program that agrees with table B; the robots of `F` may stop
anywhere
on their way. -/
inductive LStep (ι : LayerColour → L) (F : Set (Fin k)) (s s' : LState k L) : Prop where
  | rest (h : s' = s)
  | look (i : Fin k) (h : s.ph i = .idle) (hp : s'.pos = s.pos) (hc : s'.col = s.col)
      (hh : s'.ph = Function.update s.ph i (.looked s.snap))
  | compute (i : Fin k) (cf : Fin k → P × L) (c' : L) (y : P) (h : s.ph i = .looked cf)
      (hp : s'.pos = s.pos) (hc : s'.col = Function.update s.col i c')
      (hh : s'.ph = Function.update s.ph i (.moving y))
      (hB : ∀ c, (cf i).2 = ι c → LayerView ι (viewOf cf i) →
        TableB ι (cf i).1 c (viewOf cf i) (c', y))
  | advance (i : Fin k) (y q : P) (h : s.ph i = .moving y) (hq : q ∈ segment ℝ (s.pos i) y)
      (hp : s'.pos = Function.update s.pos i q) (hc : s'.col = s.col) (hh : s'.ph = s.ph)
  | arrive (i : Fin k) (y q : P) (h : s.ph i = .moving y) (hq : q = y ∨ q = s.pos i ∧ i ∈ F)
      (hp : s'.pos = Function.update s.pos i q) (hc : s'.col = s.col)
      (hh : s'.ph = Function.update s.ph i .idle)

/-- A **run from a one-layer start that is not on a line**, of any program that agrees with
table B. -/
structure LayerRun (ι : LayerColour → L) (k : ℕ) where
  /-- the state at every time -/
  st : ℕ → LState k L
  /-- the faulty robots -/
  F : Set (Fin k)
  step : ∀ t, LStep ι F (st t) (st (t + 1))
  col0 : ∀ i, (st 0).col i = ι .off
  ph0 : ∀ i, (st 0).ph i = .idle
  inj : Function.Injective (st 0).pos
  nonLinear : NonLinear (st 0).pos
  layer : OneLayer (st 0).pos
  ιinj : Function.Injective ι

/-! ## Averages -/

theorem wedge_sum (n : P) (S : Finset P) : wedge n (∑ x ∈ S, x) = ∑ x ∈ S, wedge n x := by
  induction S using Finset.induction_on with
  | empty => simp [wedge]
  | insert a S ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, wedge_add_right, ih]

theorem mean_ge {n : P} {m : ℝ} {S : Finset P} (hS : S.Nonempty) (h : ∀ x ∈ S, m ≤ wedge n x) :
    m ≤ wedge n (mean S) := by
  have c : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
  rw [mean, wedge_smul_right, wedge_sum, inv_mul_eq_div, le_div_iff₀ c]
  have := Finset.card_nsmul_le_sum S _ m h
  rw [nsmul_eq_mul] at this; linarith

theorem mean_gt {n : P} {m : ℝ} {S : Finset P} (h : ∀ x ∈ S, m ≤ wedge n x)
    (h' : ∃ x ∈ S, m < wedge n x) : m < wedge n (mean S) := by
  have hS : S.Nonempty := ⟨_, h'.choose_spec.1⟩
  have c : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
  rw [mean, wedge_smul_right, wedge_sum, inv_mul_eq_div, lt_div_iff₀ c]
  have := Finset.sum_lt_sum h h'
  rw [Finset.sum_const, nsmul_eq_mul] at this; linarith

namespace LayerRun

variable {ι : LayerColour → L} (r : LayerRun ι k)

/-- The start point of robot `i`. -/
def s0 : Config k := (r.st 0).pos

/-- Robot `i` **commits** at the Look of time `t`: at its start point with the colour OUTER it
sees what lets it move, and `δ` respects the width of its view. -/
def Commit (t : ℕ) (i : Fin k) (δ : ℝ) : Prop :=
  (r.st t).col i = ι .outer ∧ (r.st t).pos i = r.s0 i ∧ ¬ Waits ι (viewOf (r.st t).snap i) ∧
    ¬ Blocked ι ((r.st t).pos i) (viewOf (r.st t).snap i) ∧
    WidthOK (pts (viewOf (r.st t).snap i)) δ

/-- The **invariant** of robot `i` at time `t`, on its position `p`, colour `c` and phase `h`. -/
structure RInv (t : ℕ) (i : Fin k) (p : P) (c : L) (h : LPhase k L) : Prop where
  /-- only four colours occur -/
  cols : c = ι .off ∨ c = ι .outer ∨ c = ι .move ∨ c = ι .done
  /-- OFF and OUTER robots are at their start points -/
  home : c = ι .off ∨ c = ι .outer → p = r.s0 i
  /-- a snapshot shows an earlier configuration, in which the robot is as now -/
  lk : ∀ cf, h = .looked cf → ∃ t₀ < t, cf = (r.st t₀).snap ∧ (r.st t₀).pos i = p ∧
    (r.st t₀).col i = c
  /-- only MOVE robots move -/
  stay : ∀ y, h = .moving y → c ≠ ι .move → y = p
  /-- a MOVE or DONE robot has committed, and is within the width it saw -/
  com : c = ι .move ∨ c = ι .done → ∃ t₀ < t, ∃ δ, r.Commit t₀ i δ ∧ ‖p - r.s0 i‖ ≤ δ ∧
    ∀ y, h = .moving y → ‖y - r.s0 i‖ ≤ δ
  /-- robots stay in every half-plane that contains the start -/
  low : ∀ n m, (∀ j, m ≤ wedge n (r.s0 j)) → m ≤ wedge n p ∧ ∀ y, h = .moving y → m ≤ wedge n y
  /-- a move does not lose height over a start edge -/
  up : ∀ n, Supp r.s0 i n → ∀ y, h = .moving y → wedge n p ≤ wedge n y
  /-- a robot on its start edge is at its start point -/
  on : ∀ n, Supp r.s0 i n → wedge n p = wedge n (r.s0 i) → p = r.s0 i
  /-- the target is off the start edge, and a robot that is not faulty gets there -/
  strict : ∀ n, Supp r.s0 i n →
    (c = ι .move → ∀ y, h = .moving y → wedge n (r.s0 i) < wedge n y) ∧
    (c = ι .move → (∀ y, h ≠ .moving y) → i ∉ r.F → wedge n (r.s0 i) < wedge n p) ∧
    (c = ι .done → i ∉ r.F → wedge n (r.s0 i) < wedge n p)

/-- The invariant at time `t`. -/
def Inv (t : ℕ) : Prop := ∀ i, r.RInv t i ((r.st t).pos i) ((r.st t).col i) ((r.st t).ph i)

variable {r}

theorem RInv.succ {t : ℕ} {i : Fin k} {p : P} {c : L} {h : LPhase k L} (H : r.RInv t i p c h) :
    r.RInv (t + 1) i p c h :=
  { H with
    lk := fun cf e => by
      obtain ⟨t₀, h1, h2⟩ := H.lk cf e
      exact ⟨t₀, by omega, h2⟩
    com := fun e => by
      obtain ⟨t₀, h1, h2⟩ := H.com e
      exact ⟨t₀, by omega, h2⟩ }

theorem inv_zero : r.Inv 0 := fun i => by
  rw [r.col0, r.ph0]
  have ne : ∀ c, c ≠ .off → ι .off ≠ ι c := fun c hc e => hc (r.ιinj e).symm
  exact
  { cols := Or.inl rfl
    home := fun _ => rfl
    lk := fun _ e => by cases e
    stay := fun _ e => by cases e
    com := fun e => by rcases e with e | e <;> exact absurd e (ne _ (by simp))
    low := fun n m h => ⟨h i, fun _ e => by cases e⟩
    up := fun _ _ _ e => by cases e
    on := fun _ _ _ => rfl
    strict := fun _ _ => ⟨fun e => absurd e (ne _ (by simp)), fun e => absurd e (ne _ (by simp)),
      fun e => absurd e (ne _ (by simp))⟩ }

/-- Membership in a view. -/
theorem mem_view {cf : Fin k → P × L} {i j : Fin k}
    (h : j = i ∨ SeesOpaque (fun j => (cf j).1) i j) : cf j ∈ viewOf cf i :=
  Finset.mem_image.2 ⟨j, by simpa using h, rfl⟩

theorem mem_view_iff {cf : Fin k → P × L} {i : Fin k} {x : P × L} (h : x ∈ viewOf cf i) :
    ∃ j, (j = i ∨ SeesOpaque (fun j => (cf j).1) i j) ∧ cf j = x := by
  obtain ⟨j, hj, e⟩ := Finset.mem_image.1 h
  exact ⟨j, by simpa using hj, e⟩

theorem mem_pts {O : Finset (P × L)} {x : P × L} (h : x ∈ O) : x.1 ∈ pts O :=
  Finset.mem_image_of_mem _ h

theorem s0_ne {i j : Fin k} (h : i ≠ j) : r.s0 i ≠ r.s0 j := fun e => h (r.inj e)

/-- The width bound of a commitment holds for all triples of robots, seen or hidden. -/
theorem Commit.width {t : ℕ} {i : Fin k} {δ : ℝ} (h : r.Commit t i δ) (j l : Fin k)
    (hc : cr ((r.st t).pos i) ((r.st t).pos j) ((r.st t).pos l) ≠ 0) :
    16 * (δ * dist ((r.st t).pos i) ((r.st t).pos j)) ≤
      |cr ((r.st t).pos i) ((r.st t).pos j) ((r.st t).pos l)| := by
  refine width_hidden (q := (r.st t).pos) (fun a b ha hb hab => ?_) j l hc
  exact h.2.2.2.2 _ (mem_pts (mem_view (Or.inl rfl))) _ (mem_pts (mem_view (Or.inr ha))) _
    (mem_pts (mem_view (Or.inr hb))) hab

/-- **All displacements are small** as long as the invariant holds. -/
theorem small_of_inv : ∀ t, (∀ t' ≤ t, r.Inv t') → ∀ j, Small r.s0 j ((r.st t).pos j) := by
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    intro H j
    have I := H t le_rfl j
    have hcom : (r.st t).col j = ι .move ∨ (r.st t).col j = ι .done →
        Small r.s0 j ((r.st t).pos j) := by
      intro hc
      obtain ⟨t₀, ht, δ, C, hd, -⟩ := I.com hc
      exact small_of_width r.nonLinear (ih t₀ ht fun t' h' => H t' (by omega)) C.2.1
        ((norm_nonneg _).trans hd) C.width hd
    rcases I.cols with c | c | c | c
    · rw [I.home (Or.inl c)]; exact small_self _ _
    · rw [I.home (Or.inr c)]; exact small_self _ _
    · exact hcom (Or.inl c)
    · exact hcom (Or.inr c)

/-- **The views that occur are views of table B**: not on a line, with the five colours only. -/
theorem layerView_of_inv {t : ℕ} (H : ∀ t' ≤ t, r.Inv t') (i : Fin k) :
    LayerView ι (viewOf (r.st t).snap i) := by
  have S := small_of_inv t H
  constructor
  · obtain ⟨j, hj⟩ : ∃ j, r.s0 i ≠ r.s0 j := by
      by_contra h
      push Not at h
      obtain ⟨a, b, c, hc⟩ := r.nonLinear
      apply hc
      change cr (r.s0 a) (r.s0 b) (r.s0 c) = 0
      rw [← h a, ← h b]; simp [cr, wedge]
    obtain ⟨l, hl⟩ := exists_off_line r.nonLinear hj
    have hc := small_cr_ne S hl
    have hil : r.s0 i ≠ r.s0 l := fun e => by
      change cr (r.s0 i) (r.s0 j) (r.s0 l) ≠ 0 at hl
      exact hl (by rw [← e]; simp [cr, wedge])
    obtain ⟨j', -, sj, a, a0, -, ea⟩ := exists_seen _ (small_ne r.nonLinear S hj)
    obtain ⟨l', -, sl, b, b0, -, eb⟩ := exists_seen _ (small_ne r.nonLinear S hil)
    refine ⟨_, mem_pts (mem_view (Or.inl rfl)), _, mem_pts (mem_view (Or.inr sj)), _,
      mem_pts (mem_view (Or.inr sl)), ?_⟩
    have ec : cr ((r.st t).pos i) ((r.st t).pos j') ((r.st t).pos l') =
        a * b * cr ((r.st t).pos i) ((r.st t).pos j) ((r.st t).pos l) := by
      simp only [cr, ea, eb]; simp only [wedge, PiLp.smul_apply, smul_eq_mul]; ring
    change cr ((r.st t).pos i) ((r.st t).pos j') ((r.st t).pos l') ≠ 0
    rw [ec]; exact mul_ne_zero (mul_pos a0 b0).ne' hc
  · intro x hx
    obtain ⟨j, -, rfl⟩ := mem_view_iff hx
    rcases (H t le_rfl j).cols with c | c | c | c <;> exact ⟨_, c⟩

/-- The heights of a view over a line below the start. -/
theorem view_low {t : ℕ} (H : r.Inv t) {i : Fin k} {n : P} {m : ℝ}
    (h : ∀ j, m ≤ wedge n (r.s0 j)) : ∀ x ∈ pts (viewOf (r.st t).snap i), m ≤ wedge n x := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
  obtain ⟨j, -, rfl⟩ := mem_view_iff hy
  exact ((H j).low n m h).1

/-- A robot that computes nothing new keeps the invariant. -/
theorem RInv.recolour {t : ℕ} {i : Fin k} {p : P} {c c' : L} {cf : Fin k → P × L}
    (H : r.RInv t i p c (.looked cf))
    (h : c' = c ∧ c ≠ ι .move ∨ c = ι .off ∧ c' = ι .outer ∨ c = ι .move ∧ c' = ι .done) :
    r.RInv (t + 1) i p c' (.moving p) := by
  have ne : ∀ {a b : LayerColour}, a ≠ b → ι a ≠ ι b := fun hab e => hab (r.ιinj e)
  have Hs := H.succ
  refine ⟨?_, ?_, fun _ e => (by cases e), fun y e _ => (by cases e; rfl), ?_, ?_, ?_, H.on, ?_⟩
  · rcases h with ⟨rfl, -⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩
    · exact H.cols
    · simp
    · simp
  · rcases h with ⟨rfl, -⟩ | ⟨h, rfl⟩ | ⟨-, rfl⟩
    · exact H.home
    · exact fun _ => H.home (Or.inl h)
    · intro e; rcases e with e | e <;> exact absurd e (ne (by simp))
  · intro e
    have hc : c = ι .move ∨ c = ι .done := by
      rcases h with ⟨rfl, -⟩ | ⟨-, rfl⟩ | ⟨h, rfl⟩
      · exact e
      · rcases e with e | e <;> exact absurd e (ne (by simp))
      · exact Or.inl h
    obtain ⟨t₀, h1, δ, C, hd, -⟩ := Hs.com hc
    exact ⟨t₀, h1, δ, C, hd, fun y e => by cases e; exact hd⟩
  · exact fun n m hm => ⟨(H.low n m hm).1, fun y e => by cases e; exact (H.low n m hm).1⟩
  · exact fun n _ y e => by cases e; exact le_rfl
  · intro n hn
    obtain ⟨-, s2, s3⟩ := H.strict n hn
    refine ⟨fun e y _ => ?_, fun _ e => absurd rfl (e p), fun e hF => ?_⟩
    · rcases h with ⟨rfl, h⟩ | ⟨-, rfl⟩ | ⟨h, rfl⟩
      · exact absurd e h
      · exact absurd e (ne (by simp))
      · exact absurd e (ne (by simp))
    · rcases h with ⟨rfl, -⟩ | ⟨-, rfl⟩ | ⟨h, rfl⟩
      · exact s3 e hF
      · exact absurd e (ne (by simp))
      · exact s2 h (fun y e => by cases e) hF

/-- The step of an OUTER robot that commits: it keeps the invariant. -/
theorem RInv.commit {t : ℕ} (Hall : ∀ t' ≤ t, r.Inv t') {i : Fin k} {p : P} {cf : Fin k → P × L}
    (H : r.RInv t i p (ι .outer) (.looked cf)) {e : ℝ} (e0 : 0 < e) (e1 : e ≤ 1 / 2)
    (hW : ¬ Waits ι (viewOf cf i)) (hB : ¬ Blocked ι (cf i).1 (viewOf cf i))
    (hδ : WidthOK (pts (viewOf cf i)) ‖e • (mean (pts (viewOf cf i)) - p)‖) :
    r.RInv (t + 1) i p (ι .move) (.moving (p + e • (mean (pts (viewOf cf i)) - p))) := by
  have ne : ∀ {a b : LayerColour}, a ≠ b → ι a ≠ ι b := fun hab e => hab (r.ιinj e)
  have hp := H.home (Or.inr rfl)
  obtain ⟨t₀, ht, rfl, hpos, hcol⟩ := H.lk cf rfl
  have I₀ := Hall t₀ (by omega)
  obtain ⟨⟨a, ha, b, hb, c, hc, habc⟩, -⟩ := layerView_of_inv (fun t' h => Hall t' (by omega)) i
    (t := t₀)
  have hself : p ∈ pts (viewOf (r.st t₀).snap i) := by
    rw [← hpos]; exact mem_pts (mem_view (cf := (r.st t₀).snap) (i := i) (Or.inl rfl))
  set V := pts (viewOf (r.st t₀).snap i) with hV
  have wy : ∀ n, wedge n (p + e • (mean V - p)) = wedge n p + e * (wedge n (mean V) - wedge n p) :=
    fun n => by rw [wedge_add_right, wedge_smul_right, wedge_sub_right]
  have st : ∀ n, Supp r.s0 i n → wedge n p < wedge n (mean V) := by
    intro n hn
    have hl : ∀ x ∈ V, wedge n p ≤ wedge n x := by rw [hp]; exact view_low I₀ hn.2
    refine mean_gt hl ?_
    by_contra h
    push Not at h
    have he : ∀ x ∈ V, wedge n x = wedge n p := fun x hx => le_antisymm (h x hx) (hl x hx)
    exact habc (cr_eq_zero hn.1 ((he b hb).trans (he a ha).symm) ((he c hc).trans (he a ha).symm))
  refine ⟨by simp, ?_, fun _ e => (by cases e), fun y _ h => absurd rfl h, ?_, ?_, ?_, H.on, ?_⟩
  · intro e; rcases e with e | e <;> exact absurd e (ne (by simp))
  · refine fun _ => ⟨t₀, by omega, _, ⟨hcol, hpos.trans hp, hW, hB, hδ⟩, ?_, ?_⟩
    · rw [hp, sub_self, norm_zero]; exact norm_nonneg _
    · rintro y ⟨⟩
      rw [← hp, add_sub_cancel_left]
  · refine fun n m hm => ⟨(H.low n m hm).1, ?_⟩
    rintro y ⟨⟩
    have h1 := (H.low n m hm).1
    have h2 := mean_ge ⟨p, hself⟩ (view_low I₀ hm)
    rw [wy]; nlinarith
  · rintro n hn y ⟨⟩
    rw [wy]; nlinarith [st n hn]
  · refine fun n hn => ⟨?_, fun _ e => absurd rfl (e _), fun e => absurd e (ne (by simp))⟩
    rintro - y ⟨⟩
    rw [wy, ← hp]; nlinarith [st n hn, mul_pos e0 (sub_pos.2 (st n hn))]

/-- The *Compute* of table B keeps the invariant. -/
theorem RInv.compute {t : ℕ} (Hall : ∀ t' ≤ t, r.Inv t') {i : Fin k} {p : P} {c c' : L}
    {cf : Fin k → P × L} {y : P} (H : r.RInv t i p c (.looked cf))
    (hB : ∀ c, (cf i).2 = ι c → LayerView ι (viewOf cf i) →
      TableB ι (cf i).1 c (viewOf cf i) (c', y)) :
    r.RInv (t + 1) i p c' (.moving y) := by
  have ne : ∀ {a b : LayerColour}, a ≠ b → ι a ≠ ι b := fun hab e => hab (r.ιinj e)
  obtain ⟨t₀, ht, hcf, hpos, hcol⟩ := H.lk cf rfl
  have e1 : (cf i).1 = p := by rw [hcf]; exact hpos
  have e2 : (cf i).2 = c := by rw [hcf]; exact hcol
  have V : LayerView ι (viewOf cf i) := by
    rw [hcf]; exact layerView_of_inv (fun t' h => Hall t' (by omega)) i
  rcases H.cols with h | h | h | h
  · have T := hB .off (e2.trans h) V
    rw [e1] at T
    have hf : p ∈ frontier (convexHull ℝ (pts (viewOf cf i) : Set P)) := by
      have hp := H.home (Or.inl h)
      obtain ⟨n, hn⟩ := exists_supp r.nonLinear (r.layer i)
      refine mem_frontier_of_supp hn.1 ?_ ?_
      · rw [← e1]; exact mem_pts (mem_view (Or.inl rfl))
      · rw [hp, hcf]; exact view_low (Hall t₀ (by omega)) hn.2
    simp only [TableB, hf, ite_true, Prod.mk.injEq] at T
    obtain ⟨rfl, rfl⟩ := T
    exact H.recolour (Or.inr (Or.inl ⟨h, rfl⟩))
  · have T := hB .outer (e2.trans h) V
    rw [e1] at T
    by_cases hw : Waits ι (viewOf cf i) ∨ Blocked ι p (viewOf cf i)
    · have := T.1 hw
      simp only [Prod.mk.injEq] at this
      obtain ⟨rfl, rfl⟩ := this
      exact H.recolour (Or.inl ⟨h.symm, by rw [h]; exact ne (by simp)⟩)
    · obtain ⟨h1, e, e0, e1', hδ, h2⟩ := T.2 hw
      simp only at h1 h2
      subst h h1 h2
      push Not at hw
      exact RInv.commit Hall H e0 e1' hw.1 (by rw [e1]; exact hw.2) hδ
  · have T := hB .move (e2.trans h) V
    rw [e1] at T
    simp only [TableB, Prod.mk.injEq] at T
    obtain ⟨rfl, rfl⟩ := T
    exact H.recolour (Or.inr (Or.inr ⟨h, rfl⟩))
  · have T := hB .done (e2.trans h) V
    rw [e1] at T
    simp only [TableB, Prod.mk.injEq] at T
    obtain ⟨rfl, rfl⟩ := T
    exact H.recolour (Or.inl ⟨h.symm, by rw [h]; exact ne (by simp)⟩)

/-- A move along the path keeps the invariant. -/
theorem RInv.advance {t : ℕ} {i : Fin k} {p : P} {c : L} {y q : P}
    (H : r.RInv t i p c (.moving y)) (hq : q ∈ segment ℝ p y) :
    r.RInv (t + 1) i q c (.moving y) := by
  by_cases hc : c = ι .move
  · obtain ⟨a, b, ha, hb, hab, e⟩ := id hq
    have wq : ∀ n, wedge n q = a * wedge n p + b * wedge n y := fun n => by
      rw [← e, wedge_add_right, wedge_smul_right, wedge_smul_right]
    have ea : a = 1 - b := by linarith
    subst ea
    refine ⟨H.cols, ?_, fun _ e => (by cases e), fun y _ h => absurd hc h, ?_, ?_, ?_, ?_, ?_⟩
    · intro h
      rw [hc] at h
      rcases h with e | e <;> exact absurd (r.ιinj e) (by simp)
    · intro h
      obtain ⟨t₀, h1, δ, C, hd, hy⟩ := H.succ.com h
      refine ⟨t₀, h1, δ, C, ?_, hy⟩
      have h2 := (convex_closedBall (r.s0 i) δ).segment_subset (mem_closedBall_iff_norm.2 hd)
        (mem_closedBall_iff_norm.2 (hy y rfl)) hq
      exact mem_closedBall_iff_norm.1 h2
    · refine fun n m hm => ⟨?_, (H.low n m hm).2⟩
      have h1 := (H.low n m hm).1
      have h2 := (H.low n m hm).2 y rfl
      rw [wq]; nlinarith
    · rintro n hn y' ⟨⟩
      have := H.up n hn y rfl
      rw [wq]; nlinarith
    · intro n hn h
      have h1 := (H.strict n hn).1 hc y rfl
      have h2 := (H.low n _ hn.2).1
      rw [wq] at h
      have hb0 : b = 0 := by
        by_contra hb'
        have := lt_of_le_of_ne hb (Ne.symm hb')
        nlinarith [mul_pos this (sub_pos.2 h1), mul_nonneg ha (sub_nonneg.2 h2)]
      subst hb0
      have hqp : q = p := by rw [← e]; simp
      rw [hqp]; exact H.on n hn (by linarith)
    · exact fun n hn => ⟨(H.strict n hn).1, fun _ e => absurd rfl (e y),
        fun e => absurd (r.ιinj (hc.symm.trans e)) (by simp)⟩
  · have hy := H.stay y rfl hc
    rw [hy, segment_same] at hq
    rw [Set.mem_singleton_iff.1 hq]; exact H.succ

/-- The end of a move keeps the invariant. -/
theorem RInv.arrive {t : ℕ} {i : Fin k} {p : P} {c : L} {y q : P}
    (H : r.RInv t i p c (.moving y)) (hq : q = y ∨ q = p ∧ i ∈ r.F) :
    r.RInv (t + 1) i q c .idle := by
  have Hq : r.RInv (t + 1) i q c (.moving y) := by
    refine H.advance ?_
    rcases hq with rfl | ⟨rfl, -⟩
    · exact right_mem_segment ℝ _ _
    · exact left_mem_segment ℝ _ _
  refine ⟨Hq.cols, Hq.home, fun _ e => (by cases e), fun _ e => (by cases e), fun h => ?_,
    fun n m hm => ⟨(Hq.low n m hm).1, fun _ e => by cases e⟩, fun _ _ _ e => (by cases e), Hq.on,
    fun n hn => ⟨fun _ _ e => (by cases e), fun hc _ hF => ?_, (Hq.strict n hn).2.2⟩⟩
  · obtain ⟨t₀, h1, δ, C, hd, -⟩ := Hq.com h
    exact ⟨t₀, h1, δ, C, hd, fun _ e => by cases e⟩
  · rcases hq with rfl | ⟨-, h⟩
    · exact (H.strict n hn).1 hc _ rfl
    · exact absurd h hF

/-- **The invariant is kept by every event.** -/
theorem inv_succ {t : ℕ} (Hall : ∀ t' ≤ t, r.Inv t') : r.Inv (t + 1) := by
  intro j
  have H := Hall t le_rfl j
  cases r.step t with
  | rest h => rw [h]; exact H.succ
  | look i h hp hc hh =>
    rw [hp, hc, hh]
    by_cases hj : j = i
    · subst hj
      rw [Function.update_self]
      rw [h] at H
      have H' := H.succ
      exact ⟨H'.cols, H'.home, fun cf e => by cases e; exact ⟨t, by omega, rfl, rfl, rfl⟩,
        fun _ e => (by cases e), fun h => by
          obtain ⟨t₀, h1, δ, C, hd, -⟩ := H'.com h
          exact ⟨t₀, h1, δ, C, hd, fun _ e => by cases e⟩,
        fun n m hm => ⟨(H'.low n m hm).1, fun _ e => by cases e⟩, fun _ _ _ e => (by cases e),
        H'.on, fun n hn => ⟨fun _ _ e => (by cases e),
          fun hc _ => (H'.strict n hn).2.1 hc (fun _ e => by cases e), (H'.strict n hn).2.2⟩⟩
    · rw [Function.update_of_ne hj]; exact H.succ
  | compute i cf c' y h hp hc hh hB =>
    rw [hp, hc, hh]
    by_cases hj : j = i
    · subst hj
      rw [Function.update_self, Function.update_self]
      rw [h] at H
      exact H.compute Hall hB
    · rw [Function.update_of_ne hj, Function.update_of_ne hj]; exact H.succ
  | advance i y q h hq hp hc hh =>
    rw [hp, hc, hh]
    by_cases hj : j = i
    · subst hj
      rw [Function.update_self]
      rw [h] at H ⊢
      exact H.advance hq
    · rw [Function.update_of_ne hj]; exact H.succ
  | arrive i y q h hq hp hc hh =>
    rw [hp, hc, hh]
    by_cases hj : j = i
    · subst hj
      rw [Function.update_self, Function.update_self]
      rw [h] at H
      exact H.arrive hq
    · rw [Function.update_of_ne hj, Function.update_of_ne hj]; exact H.succ

/-- **The run invariant holds at every time.** -/
theorem inv (r : LayerRun ι k) : ∀ t, r.Inv t := by
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    cases t with
    | zero => exact inv_zero
    | succ t => exact inv_succ fun t' h => ih t' (by omega)

theorem small (r : LayerRun ι k) (t : ℕ) (j : Fin k) : Small r.s0 j ((r.st t).pos j) :=
  small_of_inv t (fun t' _ => r.inv t') j

/-- **NoCollision**: no two robots ever share a point (faulty robots included). -/
theorem noCollision (r : LayerRun ι k) (t : ℕ) {i j : Fin k} (h : i ≠ j) :
    (r.st t).pos i ≠ (r.st t).pos j :=
  small_ne r.nonLinear (r.small t) (s0_ne h)

/-- **Every view of the run is a view of table B.** -/
theorem layerView (r : LayerRun ι k) (t : ℕ) (i : Fin k) :
    LayerView ι (viewOf (r.st t).snap i) :=
  layerView_of_inv (fun t' _ => r.inv t') i

/-! ## Colours only advance -/

/-- The colour of robot `i` at time `t`. -/
def lc (r : LayerRun ι k) (t : ℕ) (i : Fin k) : LayerColour :=
  if (r.st t).col i = ι .off then .off else if (r.st t).col i = ι .outer then .outer else
    if (r.st t).col i = ι .move then .move else .done

theorem col_eq (r : LayerRun ι k) (t : ℕ) (i : Fin k) : (r.st t).col i = ι (r.lc t i) := by
  unfold lc
  rcases (r.inv t i).cols with h | h | h | h <;> split_ifs <;> simp_all

/-- The order of the colours. -/
def rank : LayerColour → ℕ
  | .off => 0
  | .outer => 1
  | .inner => 1
  | .move => 2
  | .done => 3

theorem lc_ne_inner (r : LayerRun ι k) (t : ℕ) (i : Fin k) : r.lc t i ≠ .inner := by
  unfold lc; split_ifs <;> simp

/-- The *Compute* of robot `i` from a snapshot: the snapshot is the configuration of an earlier
time,
and the robot leaves the colour and target of table B. -/
theorem compute_out {t : ℕ} {i : Fin k} {cf : Fin k → P × L} (h : (r.st t).ph i = .looked cf)
    (h' : (r.st (t + 1)).ph i ≠ .looked cf) : ∃ y, (r.st (t + 1)).ph i = .moving y ∧
      ∃ t₀ < t, cf = (r.st t₀).snap ∧ r.lc t₀ i = r.lc t i ∧
        TableB ι ((r.st t₀).pos i) (r.lc t i) (viewOf (r.st t₀).snap i)
          ((r.st (t + 1)).col i, y) := by
  cases r.step t with
  | rest e => rw [e] at h'; exact absurd h h'
  | look j e hp hc hh =>
    rw [hh] at h'
    by_cases hj : i = j
    · subst hj; rw [h] at e; cases e
    · rw [Function.update_of_ne hj] at h'; exact absurd h h'
  | compute j cf' c' y e hp hc hh hB =>
    by_cases hj : i = j
    · subst hj
      rw [h] at e
      cases e
      refine ⟨y, by rw [hh, Function.update_self], ?_⟩
      obtain ⟨t₀, ht, rfl, -, h2⟩ := (r.inv t i).lk cf h
      have e3 : r.lc t₀ i = r.lc t i := r.ιinj (by rw [← r.col_eq, ← r.col_eq, h2])
      refine ⟨t₀, ht, rfl, e3, ?_⟩
      rw [hc, Function.update_self]
      exact hB _ (by rw [← r.col_eq, ← h2]; rfl) (r.layerView t₀ i)
    · rw [hh, Function.update_of_ne hj] at h'; exact absurd h h'
  | advance j y q e hq hp hc hh => rw [hh] at h'; exact absurd h h'
  | arrive j y q e hq hp hc hh =>
    rw [hh] at h'
    by_cases hj : i = j
    · subst hj; rw [h] at e; cases e
    · rw [Function.update_of_ne hj] at h'; exact absurd h h'

/-- What table B does to a colour. -/
theorem tableB_colour (hι : Function.Injective ι) {p : P} {c c' : LayerColour}
    {O : Finset (P × L)} {y : P} (h : TableB ι p c O (ι c', y)) (hc : c ≠ .inner)
    (hc' : c' ≠ .inner) : (c = .off → c' = .outer) ∧ (c = .move → c' = .done) ∧
      (c = .done → c' = .done) ∧ (c = .outer → c' = .outer ∨ c' = .move) := by
  cases c with
  | off =>
    simp only [TableB, Prod.mk.injEq] at h
    have h1 := h.1
    split_ifs at h1
    · simp [hι h1]
    · exact absurd (hι h1) hc'
  | inner => exact absurd rfl hc
  | outer =>
    by_cases hw : Waits ι O ∨ Blocked ι p O
    · have := h.1 hw; simp only [Prod.mk.injEq] at this; simp [hι this.1]
    · simp [hι (h.2 hw).1]
  | move => simp only [TableB, Prod.mk.injEq] at h; simp [hι h.1]
  | done => simp only [TableB, Prod.mk.injEq] at h; simp [hι h.1]

/-- A colour changes only at a *Compute*. -/
theorem lc_step (t : ℕ) (i : Fin k) : r.lc (t + 1) i = r.lc t i ∨
    ∃ cf, (r.st t).ph i = .looked cf ∧ (r.st (t + 1)).ph i ≠ .looked cf := by
  have key : (r.st (t + 1)).col i = (r.st t).col i → r.lc (t + 1) i = r.lc t i := fun h =>
    r.ιinj (by rw [← r.col_eq, ← r.col_eq, h])
  cases r.step t with
  | rest e => exact Or.inl (key (by rw [e]))
  | look j e hp hc hh => exact Or.inl (key (by rw [hc]))
  | compute j cf' c' y e hp hc hh hB =>
    by_cases hj : i = j
    · subst hj; exact Or.inr ⟨cf', e, by rw [hh, Function.update_self]; simp⟩
    · exact Or.inl (key (by rw [hc, Function.update_of_ne hj]))
  | advance j y q e hq hp hc hh => exact Or.inl (key (by rw [hc]))
  | arrive j y q e hq hp hc hh => exact Or.inl (key (by rw [hc]))

theorem rank_step (t : ℕ) (i : Fin k) : rank (r.lc t i) ≤ rank (r.lc (t + 1) i) := by
  rcases r.lc_step t i with h | ⟨cf, h, h'⟩
  · rw [h]
  · obtain ⟨y, -, t₀, -, -, -, T⟩ := compute_out h h'
    rw [r.col_eq] at T
    have := tableB_colour r.ιinj T (r.lc_ne_inner _ _) (r.lc_ne_inner _ _)
    have hn := r.lc_ne_inner t i
    cases hc : r.lc t i <;> simp_all [rank]
    rcases this with h | h <;> simp [h]

/-- **Colours only advance**: OFF, OUTER, MOVE, DONE. -/
theorem rank_mono (r : LayerRun ι k) (i : Fin k) {t t' : ℕ} (h : t ≤ t') :
    rank (r.lc t i) ≤ rank (r.lc t' i) := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (rank_step _ i)

theorem lc_done {t t' : ℕ} {i : Fin k} (h : t ≤ t') (hd : r.lc t i = .done) :
    r.lc t' i = .done := by
  have := r.rank_mono i h
  rw [hd] at this
  cases hc : r.lc t' i <;> simp_all [rank]

theorem pos_home {t : ℕ} {i : Fin k} (h : rank (r.lc t i) ≤ 1) : (r.st t).pos i = r.s0 i := by
  refine (r.inv t i).home ?_
  rw [r.col_eq]
  have := r.lc_ne_inner t i
  cases hc : r.lc t i <;> simp_all [rank]

/-- **Robots only gain height over their start edges.** -/
theorem height_mono (r : LayerRun ι k) {i : Fin k} {n : P} (hn : Supp r.s0 i n) {t t' : ℕ}
    (h : t ≤ t') : wedge n ((r.st t).pos i) ≤ wedge n ((r.st t').pos i) := by
  induction h with
  | refl => exact le_rfl
  | @step t' _ ih =>
    refine ih.trans ?_
    have seg : ∀ y q, (r.st t').ph i = .moving y → q ∈ segment ℝ ((r.st t').pos i) y →
        wedge n ((r.st t').pos i) ≤ wedge n q := by
      rintro y q hy ⟨a, b, ha, hb, hab, rfl⟩
      have := (r.inv t' i).up n hn y hy
      rw [wedge_add_right, wedge_smul_right, wedge_smul_right]
      have ea : a = 1 - b := by linarith
      subst ea
      nlinarith
    cases r.step t' with
    | rest e => rw [e]
    | look j e hp hc hh => rw [hp]
    | compute j cf' c' y e hp hc hh hB => rw [hp]
    | advance j y q e hq hp hc hh =>
      rw [hp]
      by_cases hj : i = j
      · subst hj; rw [Function.update_self]; exact seg y q e hq
      · rw [Function.update_of_ne hj]
    | arrive j y q e hq hp hc hh =>
      rw [hp]
      by_cases hj : i = j
      · subst hj
        rw [Function.update_self]
        refine seg y q e ?_
        rcases hq with rfl | ⟨rfl, -⟩
        · exact right_mem_segment ℝ _ _
        · exact left_mem_segment ℝ _ _
      · rw [Function.update_of_ne hj]

/-- **A DONE robot stands still for ever.** -/
theorem done_still {t t' : ℕ} {i : Fin k} (h : t ≤ t') (hd : r.lc t i = .done) :
    (r.st t').pos i = (r.st t).pos i := by
  induction h with
  | refl => rfl
  | @step t' h ih =>
    rw [← ih]
    have hd' := lc_done h hd
    have hy : ∀ y, (r.st t').ph i = .moving y → y = (r.st t').pos i := fun y e =>
      (r.inv t' i).stay y e (by rw [r.col_eq, hd']; exact fun e => by cases r.ιinj e)
    cases r.step t' with
    | rest e => rw [e]
    | look j e hp hc hh => rw [hp]
    | compute j cf' c' y e hp hc hh hB => rw [hp]
    | advance j y q e hq hp hc hh =>
      rw [hp]
      by_cases hj : i = j
      · subst hj
        rw [hy y e, segment_same] at hq
        rw [Function.update_self]; exact hq
      · rw [Function.update_of_ne hj]
    | arrive j y q e hq hp hc hh =>
      rw [hp]
      by_cases hj : i = j
      · subst hj
        rw [Function.update_self]
        rcases hq with rfl | ⟨rfl, -⟩
        · exact hy _ e
        · rfl
      · rw [Function.update_of_ne hj]

/-- **Certify, second clause**: a DONE robot that is still on its start edge is faulty and never
moves in the whole run. -/
theorem certify (r : LayerRun ι k) {t : ℕ} {i : Fin k} {n : P} (hn : Supp r.s0 i n)
    (hd : r.lc t i = .done) (h : wedge n ((r.st t).pos i) = wedge n (r.s0 i)) :
    i ∈ r.F ∧ ∀ t', (r.st t').pos i = r.s0 i := by
  constructor
  · by_contra hF
    have := ((r.inv t i).strict n hn).2.2 (by rw [r.col_eq, hd]) hF
    linarith
  · intro t'
    rcases le_total t t' with ht | ht
    · rw [done_still ht hd]; exact (r.inv t i).on n hn h
    · refine (r.inv t' i).on n hn (le_antisymm ?_ ((r.inv t' i).low n _ hn.2).1)
      rw [← h]; exact r.height_mono hn ht

/-! ## One start edge is worked from its ends -/

/-- Robot `j` is **settled** over the line `n` at time `t`: off its start edge, or DONE. -/
def Settled (r : LayerRun ι k) (t : ℕ) (n : P) (j : Fin k) : Prop :=
  wedge n (r.s0 j) < wedge n ((r.st t).pos j) ∨ r.lc t j = .done

theorem Settled.mono {t t' : ℕ} {n : P} {j : Fin k} (hn : Supp r.s0 j n) (h : r.Settled t n j)
    (ht : t ≤ t') : r.Settled t' n j :=
  h.imp (fun h => h.trans_le (r.height_mono hn ht)) (lc_done ht)

/-- A vector parallel to two vectors, one of them not zero. -/
theorem wedge_trans {n u v : P} (hu : u ≠ 0) (h1 : wedge n u = 0) (h2 : wedge u v = 0) :
    wedge n v = 0 := by
  have h : 0 < ‖u‖ ^ 2 := by positivity
  rw [norm_sq_coord] at h
  have e : (u 0 ^ 2 + u 1 ^ 2) * wedge n v = 0 := by
    simp only [wedge] at *
    linear_combination (u 0 * v 0 + u 1 * v 1) * h1 + (n 0 * u 0 + n 1 * u 1) * h2
  exact (mul_eq_zero.1 e).resolve_left h.ne'

/-- The nearest robot on the edge towards `a`: it is seen, and at its start point. -/
theorem edge_neighbour (r : LayerRun ι k) {t : ℕ} {i a : Fin k} {n : P} (hn : Supp r.s0 i n)
    (hi : (r.st t).pos i = r.s0 i) (ha : (r.st t).pos a = r.s0 a) (hia : i ≠ a)
    (hw : wedge n (r.s0 a) = wedge n (r.s0 i)) :
    ∃ d, d ≠ i ∧ SeesOpaque (r.st t).pos i d ∧ Supp r.s0 d n ∧ (r.st t).pos d = r.s0 d ∧
      ∃ x : ℝ, 0 < x ∧ x ≤ 1 ∧ r.s0 d - r.s0 i = x • (r.s0 a - r.s0 i) := by
  obtain ⟨d, hd, hs, x, x0, x1, e⟩ := exists_seen (r.st t).pos (r.noCollision t hia)
  rw [hi, ha] at e
  have hwd : wedge n ((r.st t).pos d) = wedge n (r.s0 i) := by
    have : wedge n ((r.st t).pos d - r.s0 i) = 0 := by
      rw [e, wedge_smul_right, wedge_sub_right, hw, sub_self, mul_zero]
    rw [wedge_sub_right] at this; linarith
  have hsd : wedge n (r.s0 d) = wedge n (r.s0 i) := by
    have hc : cr (r.s0 i) (r.s0 a) (r.s0 d) = 0 := by
      by_contra hc
      refine small_cr_ne (r.small t) hc ?_
      rw [hi, ha, cr, e]; simp [wedge]; ring
    have := wedge_trans (n := n) (sub_ne_zero.2 (s0_ne (r := r) hia).symm)
      (by rw [wedge_sub_right, hw, sub_self]) hc
    rw [wedge_sub_right] at this; linarith
  have hS := hn.of_eq hsd
  have hp := (r.inv t d).on n hS (hwd.trans hsd.symm)
  exact ⟨d, fun h => hd (by rw [h]), hs, hS, hp, x, x0, x1, by rw [← hp]; exact e⟩

/-- **An edge is worked from its ends**: when robot `i` commits, of any two robots of its start edge
on different sides of it one is settled. -/
theorem edge_clean (r : LayerRun ι k) : ∀ t i δ, r.Commit t i δ → ∀ n, Supp r.s0 i n → ∀ a c,
    r.s0 a ≠ r.s0 c → r.s0 i ∈ openSegment ℝ (r.s0 a) (r.s0 c) →
    r.Settled t n a ∨ r.Settled t n c := by
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    intro i δ C n hn a c hac hb
    by_contra hcon
    push Not at hcon
    obtain ⟨hna, hnc⟩ := hcon
    obtain ⟨ea, ec⟩ := supp_of_between hn hb
    have hlc : r.lc t i = .outer := r.ιinj (by rw [← r.col_eq]; exact C.1)
    have hiS : ¬ r.Settled t n i := by
      rintro (h | h)
      · rw [C.2.1] at h; exact lt_irrefl _ h
      · rw [hlc] at h; cases h
    -- a DONE neighbour on one side forces the robot behind it to be settled
    have side : ∀ a d, i ≠ a → Supp r.s0 a n → ¬ r.Settled t n a → Supp r.s0 d n →
        r.lc t d = .done →
        (∃ x : ℝ, 0 < x ∧ x ≤ 1 ∧ r.s0 d - r.s0 i = x • (r.s0 a - r.s0 i)) → False := by
      rintro a d hia hSa hna hSd hdone ⟨x, x0, x1, e⟩
      have hda : d ≠ a := by rintro rfl; exact hna (Or.inr hdone)
      have hx : x ≠ 1 := by
        rintro rfl
        rw [one_smul] at e
        exact s0_ne (r := r) hda (sub_left_injective e)
      obtain ⟨t₁, ht, δ', C', -, -⟩ := (r.inv t d).com (Or.inr (by rw [r.col_eq, hdone]))
      have hd : r.s0 d ∈ openSegment ℝ (r.s0 i) (r.s0 a) := by
        rw [openSegment_eq_image']
        exact ⟨x, ⟨x0, lt_of_le_of_ne x1 hx⟩, by simp only; rw [← e]; abel⟩
      rcases ih t₁ ht d δ' C' n hSd i a (s0_ne hia) hd with h | h
      · exact hiS (h.mono hn ht.le)
      · exact hna (h.mono hSa ht.le)
    have hSa := hn.of_eq ea
    have hSc := hn.of_eq ec
    have home : ∀ j, Supp r.s0 j n → ¬ r.Settled t n j → (r.st t).pos j = r.s0 j := by
      intro j hj h
      refine (r.inv t j).on n hj (le_antisymm ?_ ((r.inv t j).low n _ hj.2).1)
      by_contra h'
      exact h (Or.inl (not_le.1 h'))
    have hia : i ≠ a := by rintro rfl; exact hiS.elim (by
      exfalso
      obtain ⟨x, y, hx, hy, hxy, e⟩ := hb
      apply hac
      have : y • (r.s0 c - r.s0 i) = 0 := by
        have ex : x = 1 - y := by linarith
        subst ex
        rw [show y • (r.s0 c - r.s0 i) = ((1 - y) • r.s0 i + y • r.s0 c) - r.s0 i by module, e,
          sub_self]
      exact (sub_eq_zero.1 ((smul_eq_zero.1 this).resolve_left hy.ne')).symm)
    have hic : i ≠ c := by rintro rfl; exact hiS.elim (by
      exfalso
      obtain ⟨x, y, hx, hy, hxy, e⟩ := hb
      apply hac
      have : x • (r.s0 a - r.s0 i) = 0 := by
        have ey : y = 1 - x := by linarith
        subst ey
        rw [show x • (r.s0 a - r.s0 i) = (x • r.s0 a + (1 - x) • r.s0 i) - r.s0 i by module, e,
          sub_self]
      exact sub_eq_zero.1 ((smul_eq_zero.1 this).resolve_left hx.ne'))
    obtain ⟨d, hdi, sd, hSd, pd, hx⟩ := r.edge_neighbour hn C.2.1 (home a hSa hna) hia ea
    obtain ⟨e, hei, se, hSe, pe, hy⟩ := r.edge_neighbour hn C.2.1 (home c hSc hnc) hic ec
    refine C.2.2.2.1 ⟨_, mem_view (cf := (r.st t).snap) (Or.inr sd), _,
      mem_view (cf := (r.st t).snap) (Or.inr se), ?_, ?_, ?_, ?_⟩
    · change (r.st t).pos d ≠ (r.st t).pos e
      refine r.noCollision t ?_
      rintro rfl
      obtain ⟨x, x0, x1, ex⟩ := hx
      obtain ⟨y, y0, y1, ey⟩ := hy
      obtain ⟨u, v, hu, hv, huv, eb⟩ := hb
      have hz : u • (r.s0 a - r.s0 i) + v • (r.s0 c - r.s0 i) = 0 := by
        have eu : u = 1 - v := by linarith
        subst eu
        rw [show (1 - v) • (r.s0 a - r.s0 i) + v • (r.s0 c - r.s0 i) =
          ((1 - v) • r.s0 a + v • r.s0 c) - r.s0 i by module, eb, sub_self]
      have : (u / x + v / y) • (r.s0 d - r.s0 i) = 0 := by
        rw [add_smul]
        nth_rewrite 1 [ex]
        rw [ey, smul_smul, smul_smul, div_mul_cancel₀ _ x0.ne', div_mul_cancel₀ _ y0.ne', hz]
      exact s0_ne (r := r) hdi (sub_eq_zero.1 ((smul_eq_zero.1 this).resolve_left (by positivity)))
    · change (r.st t).pos i ∈ openSegment ℝ ((r.st t).pos d) ((r.st t).pos e)
      rw [C.2.1, pd, pe]
      obtain ⟨x, x0, x1, ex⟩ := hx
      obtain ⟨y, y0, y1, ey⟩ := hy
      obtain ⟨u, v, hu, hv, huv, eb⟩ := hb
      have D : 0 < u * y + v * x := by positivity
      refine ⟨u * y / (u * y + v * x), v * x / (u * y + v * x), by positivity, by positivity,
        by field_simp, ?_⟩
      have ed : r.s0 d = r.s0 i + x • (r.s0 a - r.s0 i) := by rw [← ex]; abel
      have ee : r.s0 e = r.s0 i + y • (r.s0 c - r.s0 i) := by rw [← ey]; abel
      have eu : u = 1 - v := by linarith
      have hz : u • (r.s0 a - r.s0 i) + v • (r.s0 c - r.s0 i) = 0 := by
        subst eu
        rw [show (1 - v) • (r.s0 a - r.s0 i) + v • (r.s0 c - r.s0 i) =
          ((1 - v) • r.s0 a + v • r.s0 c) - r.s0 i by module, eb, sub_self]
      have hS : u * y / (u * y + v * x) + v * x / (u * y + v * x) = 1 := by field_simp
      rw [ed, ee]
      calc _ = (u * y / (u * y + v * x) + v * x / (u * y + v * x)) • r.s0 i +
            (x * y / (u * y + v * x)) • (u • (r.s0 a - r.s0 i) + v • (r.s0 c - r.s0 i)) := by
            module
        _ = r.s0 i := by rw [hS, hz, one_smul, smul_zero, add_zero]
    · change (r.st t).col d ≠ ι .done
      rw [r.col_eq]
      exact fun h => side a d hia hSa hna hSd (r.ιinj h) hx
    · change (r.st t).col e ≠ ι .done
      rw [r.col_eq]
      exact fun h => side c e hic hSc hnc hSe (r.ιinj h) hy

/-! ## Nobody is hidden -/

/-- **The chain of one start edge in a run.**  Robot `b` stands between `a` and `c` on a start edge
and committed at time `t₀`, when `a` or `c` was off the edge.  Then `b` is never on the segment
between them, whatever they do: `a` may move at the same time from a stale Look, and `c` may have
died in the middle of its move. -/
theorem chain_run (r : LayerRun ι k) {t₀ t : ℕ} (ht : t₀ ≤ t) {a b c : Fin k} {δ : ℝ} {n : P}
    (C : r.Commit t₀ b δ) (hd : ‖(r.st t).pos b - r.s0 b‖ ≤ δ) (hn : Supp r.s0 b n) (hac : a ≠ c)
    (hb : r.s0 b ∈ openSegment ℝ (r.s0 a) (r.s0 c))
    (hoff : wedge n (r.s0 a) < wedge n ((r.st t₀).pos a) ∨
      wedge n (r.s0 c) < wedge n ((r.st t₀).pos c)) :
    (r.st t).pos b ∉ openSegment ℝ ((r.st t).pos a) ((r.st t).pos c) := by
  obtain ⟨ea, ec⟩ := supp_of_between hn hb
  have hSa := hn.of_eq ea
  have hSc := hn.of_eq ec
  have pa := ((r.inv t₀ a).low n _ hn.2).1
  have pc := ((r.inv t₀ c).low n _ hn.2).1
  have hab : r.s0 a ≠ r.s0 b := by
    intro h
    refine s0_ne (r := r) hac ?_
    obtain ⟨x, y, hx, hy, hxy, e⟩ := hb
    have ex : x = 1 - y := by linarith
    subst ex
    have : y • (r.s0 c - r.s0 a) = 0 := by
      rw [show y • (r.s0 c - r.s0 a) = ((1 - y) • r.s0 a + y • r.s0 c) - r.s0 a by module, e, h,
        sub_self]
    exact (sub_eq_zero.1 ((smul_eq_zero.1 this).resolve_left hy.ne')).symm
  have hcb : r.s0 c ≠ r.s0 b := by
    intro h
    refine s0_ne (r := r) hac ?_
    obtain ⟨x, y, hx, hy, hxy, e⟩ := hb
    have ey : y = 1 - x := by linarith
    subst ey
    have : x • (r.s0 a - r.s0 c) = 0 := by
      rw [show x • (r.s0 a - r.s0 c) = (x • r.s0 a + (1 - x) • r.s0 c) - r.s0 c by module, e, h,
        sub_self]
    exact sub_eq_zero.1 ((smul_eq_zero.1 this).resolve_left hx.ne')
  have dd := fun t j l (h : r.s0 j ≠ r.s0 l) => (r.small t j).le_dist r.nonLinear h
  have W : ∀ j l, cr (r.s0 b) ((r.st t₀).pos j) ((r.st t₀).pos l) ≠ 0 →
      16 * (δ * dist (r.s0 b) ((r.st t₀).pos j)) ≤
        |cr (r.s0 b) ((r.st t₀).pos j) ((r.st t₀).pos l)| := by
    intro j l h
    have := C.width j l
    rw [C.2.1] at this
    exact this h
  rw [ea, ec] at hoff
  have h0 := chain_ne hn.1 ea ec hb (s0_ne hac) (dd t₀ a b hab) (dd t₀ c b hcb) pa pc hoff
  have w2 := W c a (by rw [cr_swap]; simpa using h0)
  rw [abs_cr_swap] at w2
  exact chain_strict hn.1 ea ec hb (s0_ne hac) (dd t₀ a b hab) (dd t a b hab) (dd t₀ c b hcb)
    (dd t c b hcb) (by rw [dist_comm]; exact dd t b a hab.symm)
    (by rw [dist_comm]; exact dd t b c hcb.symm) pa pc (r.height_mono hSa ht)
    (r.height_mono hSc ht) hoff hd (W a c h0) w2

/-- **Nobody hides two robots that are not faulty**, as soon as the robot between them has
committed. -/
theorem not_hidden (r : LayerRun ι k) {t : ℕ} {a b c : Fin k} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) (hb : 2 ≤ rank (r.lc t b)) (ha : a ∉ r.F) (hc : c ∉ r.F) :
    (r.st t).pos b ∉ openSegment ℝ ((r.st t).pos a) ((r.st t).pos c) := by
  have dd := fun j l (h : j ≠ l) => (r.small t j).le_dist r.nonLinear (s0_ne (r := r) h)
  by_cases h0 : cr (r.s0 a) (r.s0 b) (r.s0 c) = 0
  · rcases between_cases h0 (s0_ne hab) (s0_ne hac) (s0_ne hbc) with h | h | h
    · obtain ⟨n, hn⟩ := exists_supp r.nonLinear (r.layer b)
      change Supp r.s0 b n at hn
      obtain ⟨t₀, ht, δ, C, hd, -⟩ := (r.inv t b).com (by
        rw [r.col_eq]
        cases hc : r.lc t b <;> simp_all [rank])
      obtain ⟨ea, ec⟩ := supp_of_between hn h
      have key : ∀ j, j ∉ r.F → wedge n (r.s0 j) = wedge n (r.s0 b) → r.Settled t₀ n j →
          wedge n (r.s0 j) < wedge n ((r.st t₀).pos j) := by
        intro j hj e hs
        rcases hs with hs | hs
        · exact hs
        · exact ((r.inv t₀ j).strict n (hn.of_eq e)).2.2 (by rw [r.col_eq, hs]) hj
      exact r.chain_run ht.le C hd hn hac h
        ((r.edge_clean t₀ b δ C n hn a c (s0_ne hac) h).imp (key a ha ea) (key c hc ec))
    · exact order_kept h (s0_ne hbc) (dd a b hab) (dd a c hac)
        (by rw [dist_comm]; exact dd b a hab.symm) (by rw [dist_comm]; exact dd c a hac.symm)
    · rw [openSegment_symm]
      rw [openSegment_symm] at h
      exact order_kept h (s0_ne hab.symm) (dd c b hbc.symm) (dd c a hac.symm)
        (by rw [dist_comm]; exact dd b c hbc) (by rw [dist_comm]; exact dd a c hac)
  · intro h
    refine small_cr_ne (r.small t) h0 ?_
    obtain ⟨x, y, hx, hy, hxy, e⟩ := h
    have ex : x = 1 - y := by linarith
    subst ex
    rw [← e]; simp [cr, wedge]; ring

/-! ## Epochs and progress -/

/-- Robot `i` looks at time `t`. -/
def Looks (r : LayerRun ι k) (t : ℕ) (i : Fin k) : Prop :=
  (r.st (t + 1)).ph i = .looked (r.st t).snap

/-- Robot `i` ends a cycle at time `t`. -/
def Completes (r : LayerRun ι k) (t : ℕ) (i : Fin k) : Prop := ∃ y, (r.st t).ph i = .moving y

/-- An epoch: every robot looks and then ends a cycle. -/
def Epoch (r : LayerRun ι k) (u v : ℕ) : Prop :=
  u ≤ v ∧ ∀ i, ∃ a b, u ≤ a ∧ a ≤ b ∧ b < v ∧ r.Looks a i ∧ r.Completes b i

/-- `m` consecutive epochs. -/
def Epochs (r : LayerRun ι k) : ℕ → ℕ → ℕ → Prop
  | 0, u, v => u ≤ v
  | m + 1, u, v => ∃ w, r.Epoch u w ∧ r.Epochs m w v

theorem Epochs.le {r : LayerRun ι k} : ∀ {m u v : ℕ}, r.Epochs m u v → u ≤ v
  | 0, _, _, h => h
  | _ + 1, _, _, ⟨_, h, h'⟩ => h.1.trans h'.le

/-- In an epoch every robot computes from a snapshot taken in the epoch. -/
theorem epoch_compute {u v : ℕ} (h : r.Epoch u v) (i : Fin k) : ∃ a c, u ≤ a ∧ a < c ∧ c < v ∧
    ∃ y, TableB ι ((r.st a).pos i) (r.lc a i) (viewOf (r.st a).snap i)
      (ι (r.lc (c + 1) i), y) := by
  obtain ⟨a, b, hua, hab, hbv, hl, y, hy⟩ := h.2 i
  have key : ∀ m, a + 1 ≤ m → m ≤ b → (r.st m).ph i = .looked (r.st a).snap ∨
      ∃ c, a < c ∧ c < m ∧ (r.st c).ph i = .looked (r.st a).snap ∧
        (r.st (c + 1)).ph i ≠ .looked (r.st a).snap := by
    intro m hm
    induction hm with
    | refl => exact fun _ => Or.inl hl
    | @step m hm ih =>
      intro hmb
      have hm' : a + 1 ≤ m := hm
      rcases ih (by omega) with h | ⟨c, h1, h2, h3⟩
      · by_cases h' : (r.st (m + 1)).ph i = .looked (r.st a).snap
        · exact Or.inl h'
        · exact Or.inr ⟨m, by omega, by omega, h, h'⟩
      · exact Or.inr ⟨c, h1, by omega, h3⟩
  have hab' : a ≠ b := by
    rintro rfl
    -- a robot that looks was waiting
    cases r.step a with
    | rest e => rw [Looks, e, hy] at hl; cases hl
    | look j e hp hc hh =>
      by_cases hj : i = j
      · subst hj; rw [hy] at e; cases e
      · rw [Looks, hh, Function.update_of_ne hj, hy] at hl; cases hl
    | compute j cf' c' y' e hp hc hh hB =>
      by_cases hj : i = j
      · subst hj; rw [hy] at e; cases e
      · rw [Looks, hh, Function.update_of_ne hj, hy] at hl; cases hl
    | advance j y' q e hq hp hc hh => rw [Looks, hh, hy] at hl; cases hl
    | arrive j y' q e hq hp hc hh =>
      by_cases hj : i = j
      · subst hj; rw [Looks, hh, Function.update_self] at hl; cases hl
      · rw [Looks, hh, Function.update_of_ne hj, hy] at hl; cases hl
  rcases key b (by omega) le_rfl with h | ⟨c, h1, h2, h3, h4⟩
  · rw [hy] at h; cases h
  · obtain ⟨y', -, t₀, -, hs, hlc, T⟩ := compute_out h3 h4
    have e1 : (r.st t₀).pos i = (r.st a).pos i := (congrArg Prod.fst (congrFun hs i)).symm
    have e2 : r.lc a i = r.lc t₀ i :=
      r.ιinj (by rw [← r.col_eq, ← r.col_eq]; exact congrArg Prod.snd (congrFun hs i))
    refine ⟨a, c, hua, h1, by omega, y', ?_⟩
    rw [← hlc, ← e2, ← hs, e1, r.col_eq] at T
    exact T

/-- **Detect**: after one epoch nobody is OFF. -/
theorem epoch_off {u v : ℕ} (h : r.Epoch u v) (i : Fin k) : 1 ≤ rank (r.lc v i) := by
  obtain ⟨a, c, -, -, hcv, y, T⟩ := epoch_compute h i
  have h1 := tableB_colour r.ιinj T (r.lc_ne_inner _ _) (r.lc_ne_inner _ _)
  have h2 := r.rank_mono i (show c + 1 ≤ v by omega)
  have h3 := r.lc_ne_inner a i
  refine le_trans ?_ h2
  cases hc : r.lc a i <;> simp_all [rank]
  rcases h1 with h | h <;> simp [h]

/-- After an epoch a robot that was MOVE is DONE. -/
theorem epoch_move {u v : ℕ} (h : r.Epoch u v) {i : Fin k} (hi : 2 ≤ rank (r.lc u i)) :
    r.lc v i = .done := by
  obtain ⟨a, c, hua, -, hcv, y, T⟩ := epoch_compute h i
  have h1 := tableB_colour r.ιinj T (r.lc_ne_inner _ _) (r.lc_ne_inner _ _)
  have h2 := hi.trans (r.rank_mono i hua)
  refine lc_done (show c + 1 ≤ v by omega) ?_
  cases hc : r.lc a i <;> simp_all [rank]

/-- The robots that have not committed. -/
def waiting (r : LayerRun ι k) (t : ℕ) : Finset (Fin k) :=
  Finset.univ.filter fun i => rank (r.lc t i) ≤ 1

theorem mem_waiting {t : ℕ} {i : Fin k} : i ∈ r.waiting t ↔ rank (r.lc t i) ≤ 1 := by
  simp [waiting]

theorem waiting_anti {t t' : ℕ} (h : t ≤ t') : r.waiting t' ⊆ r.waiting t := fun i hi =>
  mem_waiting.2 ((r.rank_mono i h).trans (mem_waiting.1 hi))

/-- A point strictly between two different points is not the farthest from the origin. -/
theorem norm_lt_of_between {a b x : P} (hab : a ≠ b) (hx : x ∈ openSegment ℝ a b) {R : ℝ}
    (ha : ‖a‖ ≤ R) (hb : ‖b‖ ≤ R) : ‖x‖ < R := by
  obtain ⟨u, v, hu, hv, huv, rfl⟩ := hx
  have hR : 0 ≤ R := (norm_nonneg a).trans ha
  have h1 : 0 < ‖a - b‖ ^ 2 := by have := sub_ne_zero.2 hab; positivity
  have e : ‖u • a + v • b‖ ^ 2 = u * ‖a‖ ^ 2 + v * ‖b‖ ^ 2 - u * v * ‖a - b‖ ^ 2 := by
    have eu : u = 1 - v := by linarith
    subst eu
    simp only [norm_sq_coord, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; ring
  have ha2 : ‖a‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg _) ha 2
  have hb2 : ‖b‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hb 2
  refine lt_of_pow_lt_pow_left₀ 2 hR ?_
  rw [e]
  have h2 : u * ‖a‖ ^ 2 + v * ‖b‖ ^ 2 ≤ R ^ 2 := by
    calc _ ≤ u * R ^ 2 + v * R ^ 2 := by gcongr
      _ = R ^ 2 := by rw [← add_mul, huv, one_mul]
  linarith [mul_pos (mul_pos hu hv) h1]

/-- **Progress**: in two epochs without OFF robots at the start, one more robot commits, if any is
left. -/
theorem two_epochs {u v w : ℕ} (h1 : r.Epoch u v) (h2 : r.Epoch v w)
    (hoff : ∀ i, 1 ≤ rank (r.lc u i)) : (r.waiting w).card ≤ (r.waiting u).card - 1 := by
  by_contra hcon
  push Not at hcon
  have huw : u ≤ w := h1.1.trans h2.1
  have hsub := r.waiting_anti huw
  have heq : r.waiting w = r.waiting u :=
    Finset.eq_of_subset_of_card_le hsub (by omega)
  have stay : ∀ i t, u ≤ t → t ≤ w → (rank (r.lc t i) ≤ 1 ↔ i ∈ r.waiting w) := by
    intro i t ht ht'
    constructor
    · intro h; rw [heq]; exact mem_waiting.2 ((r.rank_mono i ht).trans h)
    · intro h; exact (r.rank_mono i ht').trans (mem_waiting.1 h)
  have hne : (r.waiting w).Nonempty := Finset.card_pos.1 (by omega)
  obtain ⟨x, hx, hmax⟩ := (r.waiting w).exists_max_image (fun i => ‖r.s0 i‖) hne
  obtain ⟨a, c, hva, hac, hcw, y, T⟩ := epoch_compute h2 x
  have hua : u ≤ a := h1.1.trans hva
  have outer : ∀ i, i ∈ r.waiting w → r.lc a i = .outer := by
    intro i hi
    have e1 := (stay i a hua (by omega)).2 hi
    have e2 := (hoff i).trans (r.rank_mono i hua)
    have e3 := r.lc_ne_inner a i
    cases hc : r.lc a i <;> simp_all [rank]
  have done : ∀ i, i ∉ r.waiting w → r.lc a i = .done := by
    intro i hi
    refine lc_done hva (epoch_move h1 ?_)
    by_contra h
    exact hi ((stay i u le_rfl huw).1 (by omega))
  rw [outer x hx] at T
  have hnot : ¬ (Waits ι (viewOf (r.st a).snap x) ∨
      Blocked ι ((r.st a).pos x) (viewOf (r.st a).snap x)) := by
    rintro (⟨p, hp, h⟩ | ⟨p, hp, q, hq, hpq, hb, hpd, hqd⟩)
    · obtain ⟨j, -, rfl⟩ := mem_view_iff hp
      change (r.st a).col j = _ ∨ (r.st a).col j = _ ∨ (r.st a).col j = _ at h
      rw [r.col_eq] at h
      by_cases hj : j ∈ r.waiting w
      · rw [outer j hj] at h
        rcases h with h | h | h <;> exact absurd (r.ιinj h) (by simp)
      · rw [done j hj] at h
        rcases h with h | h | h <;> exact absurd (r.ιinj h) (by simp)
    · obtain ⟨j, -, rfl⟩ := mem_view_iff hp
      obtain ⟨l, -, rfl⟩ := mem_view_iff hq
      have wait : ∀ j, (r.st a).col j ≠ ι .done → j ∈ r.waiting w := by
        intro j hj
        by_contra h
        exact hj (by rw [r.col_eq, done j h])
      have hj := wait j hpd
      have hl := wait l hqd
      have home : ∀ i, i ∈ r.waiting w → (r.st a).pos i = r.s0 i := fun i hi =>
        pos_home (by rw [outer i hi]; simp [rank])
      change (r.st a).pos j ≠ (r.st a).pos l at hpq
      change (r.st a).pos x ∈ openSegment ℝ ((r.st a).pos j) ((r.st a).pos l) at hb
      rw [home j hj, home l hl] at hpq hb
      rw [home x hx] at hb
      exact lt_irrefl _ (norm_lt_of_between hpq hb (hmax j hj) (hmax l hl))
  have hm : r.lc (c + 1) x = .move := r.ιinj (T.2 hnot).1
  have := (stay x (c + 1) (by omega) (by omega)).2 hx
  rw [hm] at this
  simp [rank] at this

/-- After `2 m + 1` epochs without OFF robots at the start, `m` bounding the robots that have not
committed, every robot is DONE. -/
theorem all_done_aux : ∀ m u v, (∀ i, 1 ≤ rank (r.lc u i)) → (r.waiting u).card ≤ m →
    r.Epochs (2 * m + 1) u v → ∀ i, r.lc v i = .done := by
  intro m
  induction m with
  | zero =>
    rintro u v - hm ⟨w, hw, hv⟩ i
    refine lc_done hv.le (epoch_move hw ?_)
    by_contra h
    have : i ∈ r.waiting u := mem_waiting.2 (by omega)
    rw [Finset.card_eq_zero.1 (Nat.le_zero.1 hm)] at this
    simp at this
  | succ m ih =>
    rintro u v hoff hm ⟨w₁, h1, w₂, h2, h3⟩
    refine ih w₂ v (fun i => (hoff i).trans (r.rank_mono i (h1.1.trans h2.1))) ?_ h3
    have := two_epochs h1 h2 hoff
    omega

/-- **Every robot is DONE within `2 k + 2` epochs.** -/
theorem all_done (r : LayerRun ι k) {T : ℕ} (h : r.Epochs (2 * k + 2) 0 T) (i : Fin k) :
    r.lc T i = .done := by
  obtain ⟨w, h1, h2⟩ := h
  refine all_done_aux k w T (epoch_off h1) ?_ h2 i
  exact (Finset.card_le_univ _).trans (by simp)

/-- **Spread**: after `2 k + 2` epochs all robots stand still for ever, and any two robots that are
not faulty see each other. -/
theorem spread (r : LayerRun ι k) {T : ℕ} (h : r.Epochs (2 * k + 2) 0 T) :
    (∀ i, ∀ t ≥ T, (r.st t).pos i = (r.st T).pos i) ∧
      ∀ t ≥ T, ∀ i j, i ∉ r.F → j ∉ r.F → i ≠ j → SeesOpaque (r.st t).pos i j := by
  refine ⟨fun i t ht => done_still ht (r.all_done h i), fun t ht i j hi hj hij l hli hlj => ?_⟩
  exact r.not_hidden hli.symm hij hlj (by rw [lc_done ht (r.all_done h l)]; simp [rank]) hi hj

end LayerRun

end

end MobilityMatters.Survey.MutualVisibility.MobilityAsync.RepairedLayer
