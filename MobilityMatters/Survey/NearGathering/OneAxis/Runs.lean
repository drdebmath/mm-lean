module

public import MobilityMatters.Survey.NearGathering.OneAxis.Step
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Near-gathering, ASYNC, one common axis: the runs of Figure 2

Hub task 6836.  The correctness of the protocol of [Pagli2015Near] (Figure 2, p. 10) on abstract
runs: positions `x t i` and pending destinations `y t i`, one event at a time, `V = 1`.  At every Look
each robot may exchange its two axes, as Corollary 5 (p. 23) needs.

The program here is **Figure 2 with a corrected stop test**.  The changed line is, on p. 10,
"If ∀r1, r2 ∈ Z, dist(Pos[r1], Pos[r2]) ≤ ε0 Then Terminate".  The correction asks that the *box* of
the visible robots, with sides parallel to the axes of Figure 2, has diagonal at most `ε0`
(`BoxStop`).  Theorem 4 (p. 22) is not proved as printed: `OneAxis/Figure2.lean` refutes it.

| source | Lean name | status |
|---|---|---|
| runs, pending destinations (Definition 6, p. 12) | `Run`, `Inv` | DEFINED |
| Observation 4, p. 12 (symmetry in `x` and `y`) | `Run.swap` | PROVED |
| Lemma 1, p. 14, along a run | `Run.inv` | PROVED |
| Lemma 4, p. 19 (no collision) | `Run.inv`, `Inv.injective` | PROVED (another proof) |
| Lemma 5, pp. 20-22 (one limit point) | `Run.same_limit` | PROVED (repaired proof) |
| Lemma 6, p. 22, for the corrected stop test | `Inv.box_of_stop` | PROVED (CORRECTED TEST) |
| Theorem 4, p. 22, for the corrected stop test | `Run.near_gathers` | PROVED (CORRECTED TEST) |
| Theorem 4 as printed | `OneAxis/Figure2.lean` | REFUTED there |

## Differences from the paper's proofs

* **Lemma 4.**  The invariant `Inv` says that the pending moves are pairwise disjoint.  This replaces
  the paper's case analysis, and Lemmas 2 and 3 are not needed: awareness is kept only for the pairs
  of the strong start graph.
* **Lemma 5.**  The paper picks a time after which a certain robot is blocked by nobody; such a time
  need not exist.  `Run.not_always_blocked` repairs the step: while every robot of the group is
  blocked, the largest pending destination of the group stays constant, so the robot that holds it is
  blocked by nobody at its next Look.
* **After a stop.**  A robot that stopped sees the whole team in a small box, and `Run.box_mono` keeps
  that box, so every later Look also stops.  The printed test has no such property.
-/

@[expose] public section

namespace MobilityMatters.Survey.NearGathering.OneAxis

noncomputable section

variable {ρ : ℝ}

/-! ## Runs -/

variable {n : ℕ}

open scoped Classical in
/-- What robot `i` sees at distance at most `V = 1`, in coordinates relative to itself. -/
def rel (x : Fin n → ℝ × ℝ) (i : Fin n) : Finset (ℝ × ℝ) :=
  (Finset.univ.filter fun j => (x j - x i).1 ^ 2 + (x j - x i).2 ^ 2 ≤ 1).image fun j => x j - x i

/-- A move of length `D` cut short by the scheduler: at least `δ`, or the whole move. -/
def Stopped (δ D e : ℝ) : Prop := 0 ≤ e ∧ e ≤ D ∧ (e = D ∨ δ ≤ e)

/-- The displacement `d` is a (cut short) move of Figure 2 for the view `Z`.  Both choices are
allowed when `dp.x = dp.y`. -/
def Goes (ρ δ : ℝ) (Z : Finset (ℝ × ℝ)) (d : ℝ × ℝ) : Prop :=
  (reachY ρ Z ≤ reach ρ Z ∧ ∃ e, Stopped δ (reach ρ Z / 2) e ∧ d = (e, 0)) ∨
    (reach ρ Z ≤ reachY ρ Z ∧ ∃ e, Stopped δ (reachY ρ Z / 2) e ∧ d = (0, e))

/-- Robot `i` advances on its pending move. -/
def MoveStep (x y x' y' : Fin n → ℝ × ℝ) (i : Fin n) : Prop :=
  y' = y ∧ (∀ j, j ≠ i → x' j = x j) ∧ x' i ∈ segment ℝ (x i) (y i)

/-- Robot `i` looks, with the stop test `St`. -/
def LookStep (St : Finset (ℝ × ℝ) → Prop) (ρ δ : ℝ) (x y x' y' : Fin n → ℝ × ℝ) (i : Fin n) :
    Prop :=
  x' = x ∧ y i = x i ∧ (∀ j, j ≠ i → y' j = y j) ∧
    ((St (rel x i) ∧ y' i = x i) ∨ (¬ St (rel x i) ∧ Goes ρ δ (rel x i) (y' i - x i)))

/-- An ASYNC run in tilted coordinates: positions `x`, pending destinations `y`. -/
structure Run (St : Finset (ℝ × ℝ) → Prop) (ρ δ : ℝ) (x y : ℕ → Fin n → ℝ × ℝ) : Prop where
  start : y 0 = x 0
  inj : Function.Injective (x 0)
  step : ∀ t, ∃ i, MoveStep (x t) (y t) (x (t + 1)) (y (t + 1)) i ∨
    LookStep St ρ δ (x t) (y t) (x (t + 1)) (y (t + 1)) i

theorem mem_rel {x : Fin n → ℝ × ℝ} {i : Fin n} {u : ℝ × ℝ} :
    u ∈ rel x i ↔ ∃ j, (x j - x i).1 ^ 2 + (x j - x i).2 ^ 2 ≤ 1 ∧ x j - x i = u := by
  simp [rel]

theorem zero_mem_rel (x : Fin n → ℝ × ℝ) (i : Fin n) : (0 : ℝ × ℝ) ∈ rel x i :=
  mem_rel.2 ⟨i, by simp, by simp⟩

theorem rel_swap (x : Fin n → ℝ × ℝ) (i : Fin n) :
    rel (fun j => (x j).swap) i = (rel x i).image Prod.swap := by
  ext u
  simp only [mem_rel, Finset.mem_image]
  constructor
  · rintro ⟨j, h, rfl⟩
    exact ⟨x j - x i, ⟨j, by simp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_swap,
      Prod.snd_swap] at h ⊢; linarith, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨j, h, rfl⟩, rfl⟩
    exact ⟨j, by simp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_swap,
      Prod.snd_swap] at h ⊢; linarith, rfl⟩

theorem image_swap_swap (Z : Finset (ℝ × ℝ)) : (Z.image Prod.swap).image Prod.swap = Z := by
  simp [Finset.image_image]

/-- **Observation 4** (p. 12): the algorithm is symmetric in the two coordinates. -/
theorem Goes.swap {δ : ℝ} {Z : Finset (ℝ × ℝ)} {d : ℝ × ℝ} (h : Goes ρ δ Z d) :
    Goes ρ δ (Z.image Prod.swap) d.swap := by
  unfold Goes reachY at *
  rw [image_swap_swap]
  rcases h with ⟨h, e, he, rfl⟩ | ⟨h, e, he, rfl⟩
  · exact Or.inr ⟨h, e, he, rfl⟩
  · exact Or.inl ⟨h, e, he, rfl⟩

theorem segment_swap {p a b : ℝ × ℝ} (h : p ∈ segment ℝ a b) :
    p.swap ∈ segment ℝ a.swap b.swap := by
  obtain ⟨s, t, hs, ht, hst, rfl⟩ := h
  exact ⟨s, t, hs, ht, hst, by ext <;> simp⟩

theorem LookStep.swap {St : Finset (ℝ × ℝ) → Prop} {δ : ℝ} {x y x' y' : Fin n → ℝ × ℝ} {i : Fin n}
    (h : LookStep St ρ δ x y x' y' i) :
    LookStep (fun Z => St (Z.image Prod.swap)) ρ δ (fun j => (x j).swap) (fun j => (y j).swap)
      (fun j => (x' j).swap) (fun j => (y' j).swap) i := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨by rw [h1], congrArg Prod.swap h2, fun j hj => congrArg Prod.swap (h3 j hj), ?_⟩
  simp only [rel_swap, image_swap_swap]
  exact h4.imp (fun h => ⟨h.1, by rw [h.2]⟩) fun h => ⟨h.1, h.2.swap⟩

theorem Run.swap {St : Finset (ℝ × ℝ) → Prop} {δ : ℝ} {x y : ℕ → Fin n → ℝ × ℝ}
    (R : Run St ρ δ x y) : Run (fun Z => St (Z.image Prod.swap)) ρ δ
      (fun t j => (x t j).swap) (fun t j => (y t j).swap) where
  start := by funext j; rw [R.start]
  inj := fun a b h => R.inj (Prod.swap_injective h)
  step t := by
    obtain ⟨i, h | h⟩ := R.step t
    · exact ⟨i, Or.inl ⟨by rw [h.1], fun j hj => congrArg Prod.swap (h.2.1 j hj), segment_swap h.2.2⟩⟩
    · exact ⟨i, Or.inr h.swap⟩

/-! ## The invariants -/

/-- `p` lies on the pending move from `a` to `b`. -/
def OnMove (p a b : ℝ × ℝ) : Prop := a.1 ≤ p.1 ∧ p.1 ≤ b.1 ∧ a.2 ≤ p.2 ∧ p.2 ≤ b.2

/-- The invariants of a run: pending moves are short, disjoint, and keep the awareness of the pairs
of `G`. -/
structure Inv (ρ : ℝ) (G : SimpleGraph (Fin n)) (x y : Fin n → ℝ × ℝ) : Prop where
  pend : ∀ i, Pend ρ (x i) (y i)
  disj : ∀ i j, i ≠ j → ∀ p, OnMove p (x i) (y i) → ¬ OnMove p (x j) (y j)
  aware : ∀ i j, G.Adj i j → InR ρ (x i - x j) ∧ InR ρ (x i - y j) ∧ InR ρ (y i - x j) ∧
    InR ρ (y i - y j)

variable {G : SimpleGraph (Fin n)} {x y : Fin n → ℝ × ℝ}

theorem Inv.swap (h : Inv ρ G x y) :
    Inv ρ G (fun j => (x j).swap) (fun j => (y j).swap) where
  pend i := (h.pend i).swap
  disj i j hij p h1 h2 := h.disj i j hij p.swap ⟨h1.2.2.1, h1.2.2.2, h1.1, h1.2.1⟩
    ⟨h2.2.2.1, h2.2.2.2, h2.1, h2.2.1⟩
  aware i j hij := ⟨(h.aware i j hij).1.swap, (h.aware i j hij).2.1.swap,
    (h.aware i j hij).2.2.1.swap, (h.aware i j hij).2.2.2.swap⟩

theorem OnMove.left {a b : ℝ × ℝ} (h : Pend ρ a b) : OnMove a a b :=
  ⟨le_rfl, h.fst, le_rfl, h.snd⟩

/-- A move that advances keeps the invariants. -/
theorem Inv.move (h : Inv ρ G x y) {x' : Fin n → ℝ × ℝ} {i : Fin n}
    (hne : ∀ j, j ≠ i → x' j = x j) (hi : OnMove (x' i) (x i) (y i)) : Inv ρ G x' y := by
  have hon : ∀ j, OnMove (x' j) (x j) (y j) := by
    intro j
    by_cases hj : j = i
    · rw [hj]; exact hi
    · rw [hne j hj]; exact OnMove.left (h.pend j)
  have hsub : ∀ j p, OnMove p (x' j) (y j) → OnMove p (x j) (y j) := fun j p hp =>
    ⟨(hon j).1.trans hp.1, hp.2.1, (hon j).2.2.1.trans hp.2.2.1, hp.2.2.2⟩
  refine ⟨fun j => ?_, fun a b hab p h1 h2 => h.disj a b hab p (hsub a p h1) (hsub b p h2), ?_⟩
  · obtain ⟨p1, p2, pa, p3, p4⟩ := h.pend j
    obtain ⟨q1, q2, q3, q4⟩ := hon j
    exact ⟨q2, q4, pa.imp (fun e => by linarith) (fun e => by linarith), by linarith, by linarith⟩
  · intro a b hab
    obtain ⟨h1, h2, h3, h4⟩ := h.aware a b hab
    have hA := hon a
    have hB := hon b
    have key1 : ∀ s, InR ρ (x a - s) → InR ρ (y a - s) → InR ρ (x' a - s) := fun s g1 g2 =>
      inR_between (h.pend a).axis g1 g2 hA.1 hA.2.1 hA.2.2.1 hA.2.2.2
    have key2 : ∀ s, InR ρ (s - x b) → InR ρ (s - y b) → InR ρ (s - x' b) := fun s g1 g2 =>
      (inR_between (h.pend b).axis g1.symm g2.symm hB.1 hB.2.1 hB.2.2.1 hB.2.2.2).symm
    exact ⟨key1 _ (key2 _ h1 h2) (key2 _ h3 h4), key1 _ h2 h4, key2 _ h3 h4, h4⟩

theorem visible_of_inR (h0 : 0 < ρ) (h1 : ρ ≤ 1 / 4) {i j : Fin n} (h : InR ρ (x j - x i)) :
    x j - x i ∈ rel x i :=
  mem_rel.2 ⟨j, h.2.2.trans (by nlinarith), rfl⟩

/-- **Lemmas 1 and 4 for one Look**: a new pending move to the right by at most half the reach keeps
the invariants. -/
theorem Inv.right (h0 : 0 < ρ) (h1 : ρ ≤ 1 / 4) (h : Inv ρ G x y) {y' : Fin n → ℝ × ℝ} {i : Fin n}
    (hy : y i = x i) (hne : ∀ j, j ≠ i → y' j = y j) {e : ℝ} (he : 0 ≤ e)
    (hr : e ≤ reach ρ (rel x i) / 2) (hi : y' i = x i + (e, 0)) : Inv ρ G x y' := by
  have he4 : e ≤ ρ / 4 := by linarith [reach_le_half (ρ := ρ) (rel x i)]
  have h1i : (y' i).1 = (x i).1 + e := by rw [hi]; rfl
  have h2i : (y' i).2 = (x i).2 := by rw [hi]; simp
  have hpi : Pend ρ (x i) (y' i) :=
    ⟨by linarith, by linarith, Or.inr h2i, by linarith, by linarith⟩
  have key : ∀ j, j ≠ i → ∀ p, OnMove p (x i) (y' i) → ¬ OnMove p (x j) (y j) := by
    intro j hj p hp hq
    obtain ⟨p1, p2, p3, p4⟩ := hp
    obtain ⟨q1, q2, q3, q4⟩ := hq
    have hpj := h.pend j
    have hp2 : p.2 = (x i).2 := by linarith
    refine disjoint_right (u := x j - x i) (u' := y j - x i) (d := reach ρ (rel x i)) (e := e)
      (t := p.1 - (x i).1) (by linarith) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals try simp only [Prod.fst_sub, Prod.snd_sub]
    all_goals try linarith
    · intro g1 g2 g3
      have hv : x j - x i ∈ rel x i := by
        refine mem_rel.2 ⟨j, ?_, rfl⟩
        simp only [Prod.fst_sub, Prod.snd_sub]
        have a1 : ((x j).1 - (x i).1) ^ 2 ≤ (1 / 16) ^ 2 := sq_le_sq' (by linarith) (by linarith)
        have a2 : ((x j).2 - (x i).2) ^ 2 ≤ (1 / 16) ^ 2 :=
          sq_le_sq' (by linarith [hpj.short2]) (by linarith)
        linarith
      exact (reach_le_cap hv).trans (cap_le_fst g1 g3)
    · rintro ⟨g1, g2, g3, g4⟩
      exact h.disj i j hj.symm (x i) (OnMove.left (h.pend i))
        ⟨by linarith, by linarith, by linarith, by linarith⟩
  have aw : ∀ j, G.Adj i j → InR ρ (x j - y' i) ∧ InR ρ (y j - y' i) := by
    intro j hj
    obtain ⟨a1, a2, -, -⟩ := h.aware i j hj
    have hpj := h.pend j
    have := aware_right h0 h1 a1.symm a2.symm (e := e)
      ⟨by simpa using hpj.fst, by simpa using hpj.snd, by simpa using hpj.axis,
        by simpa using hpj.short1, by simpa using hpj.short2⟩ he
      (by linarith [reach_le_cap (ρ := ρ) (visible_of_inR h0 h1 a1.symm)]) he4
    rw [hi]
    simpa [sub_sub] using this
  refine ⟨fun j => ?_, fun a b hab p g1 g2 => ?_, fun a b hab => ?_⟩
  · by_cases hj : j = i
    · rw [hj]; exact hpi
    · rw [hne j hj]; exact h.pend j
  · by_cases ha : a = i
    · subst ha
      rw [hne b hab.symm] at g2
      exact key b hab.symm p g1 g2
    · rw [hne a ha] at g1
      by_cases hb : b = i
      · subst hb
        exact key a ha p g2 g1
      · rw [hne b hb] at g2
        exact h.disj a b hab p g1 g2
  · by_cases ha : a = i
    · subst ha
      rw [hne b hab.ne']
      obtain ⟨a1, a2, -, -⟩ := h.aware a b hab
      exact ⟨a1, a2, (aw b hab).1.symm, (aw b hab).2.symm⟩
    · rw [hne a ha]
      by_cases hb : b = i
      · subst hb
        obtain ⟨a1, -, a2, -⟩ := h.aware a b hab
        exact ⟨a1, (aw a hab.symm).1, a2, (aw a hab.symm).2⟩
      · rw [hne b hb]; exact h.aware a b hab

/-- The symmetric step upwards. -/
theorem Inv.up (h0 : 0 < ρ) (h1 : ρ ≤ 1 / 4) (h : Inv ρ G x y) {y' : Fin n → ℝ × ℝ} {i : Fin n}
    (hy : y i = x i) (hne : ∀ j, j ≠ i → y' j = y j) {e : ℝ} (he : 0 ≤ e)
    (hr : e ≤ reachY ρ (rel x i) / 2) (hi : y' i = x i + (0, e)) : Inv ρ G x y' := by
  refine (Inv.right h0 h1 h.swap (y' := fun j => (y' j).swap) (i := i) (e := e) (congrArg Prod.swap hy)
    (fun j hj => congrArg Prod.swap (hne j hj)) he (by rw [rel_swap]; exact hr) ?_).swap
  rw [hi]; ext <;> simp

/-- A Look keeps the invariants. -/
theorem Inv.look (h0 : 0 < ρ) (h1 : ρ ≤ 1 / 4) (h : Inv ρ G x y) {St : Finset (ℝ × ℝ) → Prop}
    {δ : ℝ} {x' y' : Fin n → ℝ × ℝ} {i : Fin n} (hl : LookStep St ρ δ x y x' y' i) :
    Inv ρ G x' y' := by
  obtain ⟨rfl, hy, hne, ⟨-, hs⟩ | ⟨-, ⟨-, e, he, hd⟩ | ⟨-, e, he, hd⟩⟩⟩ := hl
  · convert h using 1
    funext j
    by_cases hj : j = i
    · rw [hj, hs, hy]
    · exact hne j hj
  · exact h.right h0 h1 hy hne he.1 he.2.1 (by rw [← hd]; abel)
  · exact h.up h0 h1 hy hne he.1 he.2.1 (by rw [← hd]; abel)

section RunFacts

variable {St : Finset (ℝ × ℝ) → Prop} {δ : ℝ} {x y : ℕ → Fin n → ℝ × ℝ}

theorem onMove_of_segment {p a b : ℝ × ℝ} (h : Pend ρ a b) (hp : p ∈ segment ℝ a b) :
    OnMove p a b := by
  obtain ⟨s, t, hs, ht, hst, rfl⟩ := hp
  obtain rfl : s = 1 - t := by linarith
  have h1 := mul_nonneg ht (sub_nonneg.2 h.fst)
  have h2 := mul_nonneg ht (sub_nonneg.2 h.snd)
  have h3 := mul_nonneg hs (sub_nonneg.2 h.fst)
  have h4 := mul_nonneg hs (sub_nonneg.2 h.snd)
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> linarith

/-- The invariants hold along the run (Lemma 3 for the pairs of the start graph, and Lemma 4). -/
theorem Run.inv (h0 : 0 < ρ) (h1 : ρ ≤ 1 / 4) (R : Run St ρ δ x y)
    (hG : ∀ i j, G.Adj i j → InR ρ (x 0 i - x 0 j)) (t : ℕ) : Inv ρ G (x t) (y t) := by
  induction t with
  | zero =>
    rw [R.start]
    refine ⟨fun i => ⟨le_rfl, le_rfl, Or.inl rfl, by linarith, by linarith⟩, ?_,
      fun i j hij => ⟨hG i j hij, hG i j hij, hG i j hij, hG i j hij⟩⟩
    rintro i j hij p ⟨a1, a2, a3, a4⟩ ⟨b1, b2, b3, b4⟩
    exact hij (R.inj (Prod.ext (by linarith) (by linarith)))
  | succ t ih =>
    obtain ⟨i, h | h⟩ := R.step t
    · rw [h.1]
      exact ih.move h.2.1 (onMove_of_segment (ih.pend i) h.2.2)
    · exact ih.look h0 h1 h

/-- **Lemma 4** (p. 19): no two robots ever meet. -/
theorem Inv.injective {x y : Fin n → ℝ × ℝ} (h : Inv ρ G x y) : Function.Injective x := by
  intro i j hij
  by_contra hne
  refine h.disj i j hne (x i) (OnMove.left (h.pend i)) ?_
  rw [hij]
  exact OnMove.left (h.pend j)

/-- One step: positions and destinations do not decrease, positions do not pass destinations. -/
theorem Run.step_le (h0 : 0 < ρ) (h1 : ρ ≤ 1 / 4) (R : Run St ρ δ x y) (t : ℕ) (i : Fin n) :
    (x t i).1 ≤ (y t i).1 ∧ (x t i).1 ≤ (x (t + 1) i).1 ∧ (x (t + 1) i).1 ≤ (y t i).1 ∧
      (y t i).1 ≤ (y (t + 1) i).1 := by
  have hI : ∀ t, Inv ρ (⊥ : SimpleGraph (Fin n)) (x t) (y t) :=
    R.inv h0 h1 (fun i j h => absurd h (by simp))
  have hp := (hI t).pend i
  have hp' := (hI (t + 1)).pend i
  obtain ⟨k, h | h⟩ := R.step t
  · rw [h.1]
    by_cases hi : i = k
    · subst hi
      have := onMove_of_segment hp h.2.2
      exact ⟨hp.fst, this.1, this.2.1, le_rfl⟩
    · rw [h.2.1 i hi]; exact ⟨hp.fst, le_rfl, hp.fst, le_rfl⟩
  · have hx := h.1
    refine ⟨hp.fst, by rw [hx], by rw [hx]; exact hp.fst, ?_⟩
    by_cases hi : i = k
    · subst hi
      rw [h.2.1, ← hx]; exact hp'.fst
    · rw [h.2.2.1 i hi]

theorem Run.mono_x (h0 : 0 < ρ) (h1 : ρ ≤ 1 / 4) (R : Run St ρ δ x y) (i : Fin n) :
    Monotone fun t => (x t i).1 :=
  monotone_nat_of_le_succ fun t => (R.step_le h0 h1 t i).2.1

theorem Run.mono_y (h0 : 0 < ρ) (h1 : ρ ≤ 1 / 4) (R : Run St ρ δ x y) (i : Fin n) :
    Monotone fun t => (y t i).1 :=
  monotone_nat_of_le_succ fun t => (R.step_le h0 h1 t i).2.2.2

/-- The horizontal part of a move of Figure 2 is at most half the reach. -/
theorem Goes.fst_le {Z : Finset (ℝ × ℝ)} {d : ℝ × ℝ} (h0 : 0 < ρ) (h1 : ρ ≤ 1 / 4)
    (h : Goes ρ δ Z d) : d.1 ≤ reach ρ Z / 2 := by
  rcases h with ⟨-, e, he, rfl⟩ | ⟨-, e, he, rfl⟩
  · exact he.2.1
  · exact div_nonneg (reach_nonneg h0 h1 Z) zero_le_two

/-- **Rule 3**: no pending destination is right of all robots. -/
theorem Run.dest_le (h0 : 0 < ρ) (h1 : ρ ≤ 1 / 4) (R : Run St ρ δ x y) (t : ℕ) :
    ∀ i, ∃ k, (y t i).1 ≤ (x t k).1 := by
  induction t with
  | zero => exact fun i => ⟨i, by rw [R.start]⟩
  | succ t ih =>
    intro i
    have old : (y (t + 1) i).1 = (y t i).1 → ∃ k, (y (t + 1) i).1 ≤ (x (t + 1) k).1 := by
      intro h
      obtain ⟨k, hk⟩ := ih i
      exact ⟨k, by rw [h]; exact hk.trans (R.step_le h0 h1 t k).2.1⟩
    obtain ⟨k, h | h⟩ := R.step t
    · exact old (by rw [h.1])
    · by_cases hi : i = k
      · subst hi
        obtain ⟨hx, hy, -, ⟨-, hs⟩ | ⟨-, hg⟩⟩ := h
        · exact old (by rw [hs, hy])
        · obtain ⟨u, hu, hru⟩ := reach_le_fst (ρ := ρ) _ (zero_mem_rel (x t) i)
          obtain ⟨k, -, rfl⟩ := mem_rel.1 hu
          have h2 := hg.fst_le h0 h1
          have h3 := reach_nonneg h0 h1 (rel (x t) i)
          simp only [Prod.fst_sub] at h2 hru
          exact ⟨k, by rw [hx]; linarith⟩
      · exact old (by rw [h.2.2.1 i hi])

/-- After the time `t₀` no robot goes beyond the rightmost robot of that time. -/
theorem Run.dest_le_from (h0 : 0 < ρ) (h1 : ρ ≤ 1 / 4) (R : Run St ρ δ x y) (t₀ t : ℕ)
    (ht : t₀ ≤ t) : ∀ i, ∃ k, (y t i).1 ≤ (x t₀ k).1 := by
  induction t, ht using Nat.le_induction with
  | base => exact R.dest_le h0 h1 t₀
  | succ t _ ih =>
    intro i
    obtain ⟨k, hk⟩ := R.dest_le h0 h1 (t + 1) i
    obtain ⟨k', hk'⟩ := ih k
    exact ⟨k', hk.trans ((R.step_le h0 h1 t k).2.2.1.trans hk')⟩

/-! ## Lemma 5: convergence -/

/-- The run has a Look of robot `i` at time `t`. -/
def LookAt (St : Finset (ℝ × ℝ) → Prop) (ρ δ : ℝ) (x y : ℕ → Fin n → ℝ × ℝ) (t : ℕ) (i : Fin n) :
    Prop := LookStep St ρ δ (x t) (y t) (x (t + 1)) (y (t + 1)) i

/-- **The step that repairs the proof of Lemma 5** (pp. 20-22).  A team `A` cannot have, at every late
Look, a member that blocks the looking robot: then the largest pending destination of `A` never
grows, so the robot that has it is blocked by nobody at its next Look. -/
theorem Run.not_always_blocked (h0 : 0 < ρ) (h1 : ρ ≤ 1 / 4) (R : Run St ρ δ x y)
    (hl : ∀ i T, ∃ t ≥ T, LookAt St ρ δ x y t i) {A : Finset (Fin n)} (hA : A.Nonempty) (T : ℕ)
    (h : ∀ t ≥ T, ∀ i ∈ A, LookAt St ρ δ x y t i →
      ∃ p ∈ A, (x t i).1 < (x t p).1 ∧ (y (t + 1) i).1 < (x t p).1) : False := by
  obtain ⟨k, hk, hmax⟩ := A.exists_max_image (fun i => (y T i).1) hA
  have key : ∀ t ≥ T, ∀ i ∈ A, (y t i).1 ≤ (y T k).1 := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact hmax
    | succ t ht ih =>
      intro i hi
      obtain ⟨j, hs | hs⟩ := R.step t
      · rw [hs.1]; exact ih i hi
      · by_cases hij : i = j
        · subst hij
          obtain ⟨p, hp, -, h3⟩ := h t ht i hi hs
          exact h3.le.trans ((R.step_le h0 h1 t p).1.trans (ih p hp))
        · rw [hs.2.2.1 i hij]; exact ih i hi
  obtain ⟨t, ht, hs⟩ := hl k T
  obtain ⟨p, hp, h2, -⟩ := h t ht k hk hs
  have h3 := (R.step_le h0 h1 t p).1.trans (key t ht p hp)
  have h4 : (y T k).1 ≤ (y t k).1 := R.mono_y h0 h1 k ht
  rw [hs.2.1] at h4
  linarith

open Filter Topology

/-- Each coordinate of a position converges. -/
theorem Run.exists_limit (h0 : 0 < ρ) (h1 : ρ ≤ 1 / 4) (R : Run St ρ δ x y) (i : Fin n) :
    ∃ a, Tendsto (fun t => (x t i).1) atTop (𝓝 a) := by
  have : Nonempty (Fin n) := ⟨i⟩
  obtain ⟨m, hm⟩ := Finite.exists_max fun k => (x 0 k).1
  refine ⟨_, tendsto_atTop_ciSup (R.mono_x h0 h1 i) ⟨(x 0 m).1, ?_⟩⟩
  rintro _ ⟨t, rfl⟩
  obtain ⟨k, hk⟩ := R.dest_le_from h0 h1 0 t (Nat.zero_le t) i
  exact (R.step_le h0 h1 t i).1.trans (hk.trans (hm k))

/-- Pending destinations stay below the limit of a robot that looks for ever. -/
theorem Run.dest_le_limit (h0 : 0 < ρ) (h1 : ρ ≤ 1 / 4) (R : Run St ρ δ x y)
    (hl : ∀ i T, ∃ t ≥ T, LookAt St ρ δ x y t i) {i : Fin n} {a : ℝ}
    (ha : Tendsto (fun t => (x t i).1) atTop (𝓝 a)) (t : ℕ) : (y t i).1 ≤ a := by
  obtain ⟨t', ht', hs⟩ := hl i t
  refine (R.mono_y h0 h1 i ht').trans ?_
  change (y t' i).1 ≤ a
  rw [hs.2.1]
  exact (R.mono_x h0 h1 i).ge_of_tendsto ha t'

/-- The late moves are short, so both reaches are small at every late Look. -/
theorem Run.reach_small (h0 : 0 < ρ) (h1 : ρ ≤ 1 / 4) (hδ : 0 < δ) (R : Run St ρ δ x y)
    (hl : ∀ i T, ∃ t ≥ T, LookAt St ρ δ x y t i) (hn : ∀ t i, LookAt St ρ δ x y t i → ¬ St (rel (x t) i))
    {X Y : Fin n → ℝ} (hX : ∀ i, Tendsto (fun t => (x t i).1) atTop (𝓝 (X i)))
    (hY : ∀ i, Tendsto (fun t => (x t i).2) atTop (𝓝 (Y i))) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ t in atTop, ∀ i, LookAt St ρ δ x y t i →
      reach ρ (rel (x t) i) < c ∧ reachY ρ (rel (x t) i) < c := by
  rw [eventually_all]
  intro i
  have hm : 0 < min δ (c / 2) := lt_min hδ (by linarith)
  filter_upwards [(hX i).eventually_const_lt (sub_lt_self _ hm),
    (hY i).eventually_const_lt (sub_lt_self _ hm)] with t h2 h3 hs
  have hd1 : (y (t + 1) i).1 ≤ X i := R.dest_le_limit h0 h1 hl (hX i) (t + 1)
  have hd2 : (y (t + 1) i).2 ≤ Y i := R.swap.dest_le_limit h0 h1
    (fun i T => (hl i T).imp fun t h => ⟨h.1, h.2.swap⟩) (hY i) (t + 1)
  have m1 := min_le_left δ (c / 2)
  have m2 := min_le_right δ (c / 2)
  have hno := hn t i hs
  obtain ⟨-, -, -, ⟨hst, -⟩ | ⟨-, ⟨hr, e, he, hd⟩ | ⟨hr, e, he, hd⟩⟩⟩ := hs
  · exact absurd hst hno
  · have : (y (t + 1) i).1 - (x t i).1 = e := congrArg Prod.fst hd
    rcases he.2.2 with h | h
    · exact ⟨by linarith, by linarith⟩
    · linarith
  · have : (y (t + 1) i).2 - (x t i).2 = e := congrArg Prod.snd hd
    rcases he.2.2 with h | h
    · exact ⟨by linarith, by linarith⟩
    · linarith

/-- A gap above a value, for finitely many values. -/
theorem exists_gap (f : Fin n → ℝ) (a : ℝ) : ∃ c > 0, ∀ j, a < f j → a + c ≤ f j := by
  classical
  rcases (Finset.univ.filter fun j => a < f j).eq_empty_or_nonempty with h | h
  · refine ⟨1, one_pos, fun j hj => ?_⟩
    have : j ∈ Finset.univ.filter fun j => a < f j := by simp [hj]
    rw [h] at this
    simp at this
  · obtain ⟨m, hm, hmin⟩ := Finset.exists_min_image _ f h
    have := (Finset.mem_filter.1 hm).2
    exact ⟨f m - a, by linarith, fun j hj => by linarith [hmin j (by simp [hj])]⟩

/-- The squared distance of two robots converges. -/
theorem tendsto_sq {X Y : Fin n → ℝ} (hX : ∀ i, Tendsto (fun t => (x t i).1) atTop (𝓝 (X i)))
    (hY : ∀ i, Tendsto (fun t => (x t i).2) atTop (𝓝 (Y i))) (i j : Fin n) :
    Tendsto (fun t => (x t j - x t i).1 ^ 2 + (x t j - x t i).2 ^ 2) atTop
      (𝓝 ((X j - X i) ^ 2 + (Y j - Y i) ^ 2)) :=
  (((hX j).sub (hX i)).pow 2).add (((hY j).sub (hY i)).pow 2)

/-- What holds at every late time, for the limits `X`, `Y` and a gap `c`. -/
theorem late {X Y : Fin n → ℝ} (hX : ∀ i, Tendsto (fun t => (x t i).1) atTop (𝓝 (X i)))
    (hY : ∀ i, Tendsto (fun t => (x t i).2) atTop (𝓝 (Y i))) (h0 : 0 < ρ) (h1 : ρ ≤ 1 / 4)
    {c : ℝ} (hc : 0 < c) : ∀ᶠ t in atTop, ∀ i,
      (X i - c < (x t i).1 ∧ (x t i).1 < X i + c ∧ Y i - c < (x t i).2 ∧ (x t i).2 < Y i + c) ∧
      ∀ j, ((X j - X i) ^ 2 + (Y j - Y i) ^ 2 < 1 → x t j - x t i ∈ rel (x t) i) ∧
        (1 ≤ (X j - X i) ^ 2 + (Y j - Y i) ^ 2 → ¬ InR ρ (x t j - x t i)) := by
  rw [eventually_all]
  intro i
  refine ((((hX i).eventually_const_lt (sub_lt_self _ hc)).and
    (((hX i).eventually_lt_const (lt_add_of_pos_right _ hc)).and
    (((hY i).eventually_const_lt (sub_lt_self _ hc)).and
    ((hY i).eventually_lt_const (lt_add_of_pos_right _ hc)))))).and ?_
  rw [eventually_all]
  intro j
  refine Filter.Eventually.and ?_ ?_
  · by_cases h : (X j - X i) ^ 2 + (Y j - Y i) ^ 2 < 1
    · filter_upwards [(tendsto_sq hX hY i j).eventually_lt_const h] with t ht _
      exact mem_rel.2 ⟨j, ht.le, rfl⟩
    · exact Eventually.of_forall fun t ht => absurd ht h
  · by_cases h : 1 ≤ (X j - X i) ^ 2 + (Y j - Y i) ^ 2
    · have h2 : (1 - ρ / 2) ^ 2 < (X j - X i) ^ 2 + (Y j - Y i) ^ 2 :=
        lt_of_lt_of_le (by nlinarith) h
      filter_upwards [(tendsto_sq hX hY i j).eventually_const_lt h2] with t ht _ hR
      exact absurd hR.2.2 (not_le.2 ht)
    · exact Eventually.of_forall fun t ht => absurd ht h

/-- **Lemma 5, first case** (Figure 8 (a), p. 21): some robot converges to a point strictly to the
right of the lowest leftmost limit `(a, b)` and at distance less than `1` from it. -/
theorem Run.no_right (h0 : 0 < ρ) (h1 : ρ ≤ 1 / 4) (hδ : 0 < δ) (R : Run St ρ δ x y)
    (hl : ∀ i T, ∃ t ≥ T, LookAt St ρ δ x y t i) (hn : ∀ t i, LookAt St ρ δ x y t i → ¬ St (rel (x t) i))
    {X Y : Fin n → ℝ} (hX : ∀ i, Tendsto (fun t => (x t i).1) atTop (𝓝 (X i)))
    (hY : ∀ i, Tendsto (fun t => (x t i).2) atTop (𝓝 (Y i))) {r s : Fin n}
    (hmin : ∀ j, X r ≤ X j) (hlow : ∀ j, X j = X r → Y r ≤ Y j) (hs : X r < X s)
    (hv : (X s - X r) ^ 2 + (Y s - Y r) ^ 2 < 1) : False := by
  classical
  obtain ⟨c1, hc1, g1⟩ := exists_gap X (X r)
  obtain ⟨c2, hc2, g2⟩ := exists_gap Y (Y r)
  obtain ⟨c, hc, k1, k2, k3⟩ : ∃ c > 0, 4 * c ≤ c1 ∧ 4 * c ≤ c2 ∧ 4 * c ≤ ρ := by
    refine ⟨min (min c1 c2) ρ / 4, by positivity, ?_, ?_, ?_⟩
    · linarith [min_le_left (min c1 c2) ρ, min_le_left c1 c2]
    · linarith [min_le_left (min c1 c2) ρ, min_le_right c1 c2]
    · linarith [min_le_right (min c1 c2) ρ]
  obtain ⟨T, hT⟩ := eventually_atTop.1
    ((late hX hY h0 h1 hc).and (R.reach_small h0 h1 hδ hl hn hX hY hc))
  refine R.not_always_blocked h0 h1 hl
    (A := Finset.univ.filter fun i => X i = X r ∧ Y i = Y r) ⟨r, by simp⟩ T ?_
  intro t ht i hi hlook
  obtain ⟨hL, hS⟩ := hT t ht
  obtain ⟨hi1, hi2⟩ := (Finset.mem_filter.1 hi).2
  have hci := (hL i).1
  rw [hi1, hi2] at hci
  have hvis := ((hL i).2 s).1 (by rw [hi1, hi2]; exact hv)
  obtain ⟨u, hu, hcap⟩ := exists_cap_lt (ρ := ρ) (zero_mem_rel (x t) i) (c := c) (by linarith)
    ⟨_, hvis, by simp only [Prod.fst_sub]; linarith [(hL s).1.1, g1 s hs]⟩ (hS i hlook).1
  have hru := reach_le_cap (ρ := ρ) hu
  obtain ⟨p, -, rfl⟩ := mem_rel.1 hu
  have hcp := (hL p).1
  rcases of_cap_lt h0 h1 (by linarith) hcap with ⟨q1, q2, q3⟩ | ⟨-, q⟩
  · have hcf := cap_le_fst (ρ := ρ) q1 q2
    simp only [Prod.fst_sub, Prod.snd_sub] at q1 q2 q3 hcf
    have hp1 : X p = X r := by
      by_contra hne
      linarith [g1 p (lt_of_le_of_ne (hmin p) (Ne.symm hne))]
    have hp2 : Y p = Y r := by
      by_contra hne
      linarith [g2 p (lt_of_le_of_ne (hlow p hp1) (Ne.symm hne))]
    refine ⟨p, by simp [hp1, hp2], by linarith, ?_⟩
    obtain ⟨-, -, -, ⟨hst, -⟩ | ⟨-, hg⟩⟩ := id hlook
    · exact absurd hst (hn t i hlook)
    · have := hg.fst_le h0 h1
      simp only [Prod.fst_sub] at this
      linarith
  · simp only [Prod.fst_sub] at q
    linarith [hmin p]

/-- **Lemma 5, second case** (Figure 8 (b), (c), p. 21): all robots that converge to the right of the
lowest leftmost limit stay out of its reach, and some robot converges to a point above it. -/
theorem Run.no_above (h0 : 0 < ρ) (h1 : ρ ≤ 1 / 4) (hδ : 0 < δ) (R : Run St ρ δ x y)
    (hl : ∀ i T, ∃ t ≥ T, LookAt St ρ δ x y t i) (hn : ∀ t i, LookAt St ρ δ x y t i → ¬ St (rel (x t) i))
    {X Y : Fin n → ℝ} (hX : ∀ i, Tendsto (fun t => (x t i).1) atTop (𝓝 (X i)))
    (hY : ∀ i, Tendsto (fun t => (x t i).2) atTop (𝓝 (Y i))) {r s : Fin n}
    (hmin : ∀ j, X r ≤ X j) (hlow : ∀ j, X j = X r → Y r ≤ Y j) (hs : Y r < Y s)
    (hv : (X s - X r) ^ 2 + (Y s - Y r) ^ 2 < 1)
    (hfar : ∀ j, X r < X j → 1 ≤ (X j - X r) ^ 2 + (Y j - Y r) ^ 2) : False := by
  classical
  obtain ⟨c1, hc1, g1⟩ := exists_gap X (X r)
  obtain ⟨c2, hc2, g2⟩ := exists_gap Y (Y r)
  obtain ⟨c, hc, k1, k2, k3⟩ : ∃ c > 0, 4 * c ≤ c1 ∧ 4 * c ≤ c2 ∧ 4 * c ≤ ρ := by
    refine ⟨min (min c1 c2) ρ / 4, by positivity, ?_, ?_, ?_⟩
    · linarith [min_le_left (min c1 c2) ρ, min_le_left c1 c2]
    · linarith [min_le_left (min c1 c2) ρ, min_le_right c1 c2]
    · linarith [min_le_right (min c1 c2) ρ]
  obtain ⟨T, hT⟩ := eventually_atTop.1
    ((late hX hY h0 h1 hc).and (R.reach_small h0 h1 hδ hl hn hX hY hc))
  refine R.swap.not_always_blocked h0 h1 (fun i T => (hl i T).imp fun t h => ⟨h.1, h.2.swap⟩)
    (A := Finset.univ.filter fun i => X i = X r ∧ Y i = Y r) ⟨r, by simp⟩ T ?_
  intro t ht i hi hlook
  replace hlook : LookAt St ρ δ x y t i := by
    have := LookStep.swap hlook
    simpa [LookAt, image_swap_swap] using this
  obtain ⟨hL, hS⟩ := hT t ht
  obtain ⟨hi1, hi2⟩ := (Finset.mem_filter.1 hi).2
  have hci := (hL i).1
  rw [hi1, hi2] at hci
  have hvis := ((hL i).2 s).1 (by rw [hi1, hi2]; exact hv)
  obtain ⟨u, hu, hcap⟩ := exists_cap_lt (ρ := ρ) (Z := (rel (x t) i).image Prod.swap)
    (Finset.mem_image.2 ⟨0, zero_mem_rel (x t) i, rfl⟩) (c := c) (by linarith)
    ⟨_, Finset.mem_image_of_mem _ hvis, by
      simp only [Prod.fst_swap, Prod.snd_sub]; linarith [(hL s).1.2.2.1, g2 s hs]⟩ (hS i hlook).2
  have hru := reach_le_cap (ρ := ρ) hu
  obtain ⟨v, hv', rfl⟩ := Finset.mem_image.1 hu
  obtain ⟨p, -, rfl⟩ := mem_rel.1 hv'
  have hcp := (hL p).1
  rcases of_cap_lt h0 h1 (by linarith) hcap with ⟨q1, q2, q3⟩ | ⟨hR, q⟩
  · have hcf := cap_le_fst (ρ := ρ) q1 q2
    simp only [Prod.fst_swap, Prod.snd_swap, Prod.fst_sub, Prod.snd_sub] at q1 q2 q3 hcf
    have hp1 : X p = X r := by
      by_contra hne
      linarith [g1 p (lt_of_le_of_ne (hmin p) (Ne.symm hne))]
    have hp2 : Y p = Y r := by
      by_contra hne
      linarith [g2 p (lt_of_le_of_ne (hlow p hp1) (Ne.symm hne))]
    refine ⟨p, by simp [hp1, hp2], by simp only [Prod.fst_swap]; linarith, ?_⟩
    obtain ⟨-, -, -, ⟨hst, -⟩ | ⟨-, hg⟩⟩ := id hlook
    · exact absurd hst (hn t i hlook)
    · have := hg.swap.fst_le h0 h1
      simp only [Prod.fst_swap, Prod.snd_sub] at this ⊢
      linarith
  · have hR' : InR ρ (x t p - x t i) := hR.swap
    simp only [Prod.fst_swap, Prod.snd_sub] at q
    by_cases hp1 : X p = X r
    · linarith [hlow p hp1]
    · refine absurd hR' (((hL i).2 p).2 ?_)
      rw [hi1, hi2]
      exact hfar p (lt_of_le_of_ne (hmin p) (Ne.symm hp1))

/-- A connected graph has an edge that leaves a set which is neither empty nor everything. -/
theorem exists_crossing (hG : G.Connected) {A : Fin n → Prop} {r j : Fin n} (hr : A r)
    (hj : ¬ A j) : ∃ a b, A a ∧ ¬ A b ∧ G.Adj a b := by
  by_contra hcon
  push Not at hcon
  have := (SimpleGraph.reachable_iff_reflTransGen r j).1 (hG.preconnected r j)
  refine hj ?_
  clear hj
  induction this with
  | refl => exact hr
  | tail _ hbc ih => by_contra hc; exact hcon _ _ ih hc hbc

/-- **Lemma 5** (p. 20): if no robot ever terminates, all robots converge to the same point. -/
theorem Run.same_limit (h0 : 0 < ρ) (h1 : ρ ≤ 1 / 4) (hδ : 0 < δ) (R : Run St ρ δ x y)
    (hG : G.Connected) (hGR : ∀ i j, G.Adj i j → InR ρ (x 0 i - x 0 j))
    (hl : ∀ i T, ∃ t ≥ T, LookAt St ρ δ x y t i)
    (hn : ∀ t i, LookAt St ρ δ x y t i → ¬ St (rel (x t) i)) :
    ∃ a b, ∀ i, Tendsto (fun t => (x t i).1) atTop (𝓝 a) ∧
      Tendsto (fun t => (x t i).2) atTop (𝓝 b) := by
  classical
  choose X hX using R.exists_limit h0 h1
  choose Y hY using R.swap.exists_limit h0 h1
  replace hY : ∀ i, Tendsto (fun t => (x t i).2) atTop (𝓝 (Y i)) := hY
  have := hG.nonempty
  obtain ⟨r₀, hr₀⟩ := Finite.exists_min X
  obtain ⟨r, hr, hrmin⟩ := Finset.exists_min_image (Finset.univ.filter fun j => X j = X r₀) Y
    ⟨r₀, by simp⟩
  have hXr : X r = X r₀ := (Finset.mem_filter.1 hr).2
  have hmin : ∀ j, X r ≤ X j := fun j => hXr ▸ hr₀ j
  have hlow : ∀ j, X j = X r → Y r ≤ Y j := fun j hj => hrmin j (by simp [hj, hXr])
  by_cases hall : ∀ j, X j = X r ∧ Y j = Y r
  · exact ⟨X r, Y r, fun i => ⟨(hall i).1 ▸ hX i, (hall i).2 ▸ hY i⟩⟩
  exfalso
  push Not at hall
  obtain ⟨j, hj⟩ := hall
  obtain ⟨a, b, ⟨ha1, ha2⟩, hb, hab⟩ := exists_crossing hG (A := fun i => X i = X r ∧ Y i = Y r)
    (r := r) (j := j) ⟨rfl, rfl⟩ (fun h => hj h.1 h.2)
  have hv : (X b - X r) ^ 2 + (Y b - Y r) ^ 2 < 1 := by
    have h2 : (X b - X a) ^ 2 + (Y b - Y a) ^ 2 ≤ (1 - ρ / 2) ^ 2 :=
      le_of_tendsto (tendsto_sq hX hY a b) (Eventually.of_forall fun t =>
        ((R.inv h0 h1 hGR t).aware b a hab.symm).1.2.2)
    rw [ha1, ha2] at h2
    exact lt_of_le_of_lt h2 (by nlinarith)
  by_cases hc : ∃ s, X r < X s ∧ (X s - X r) ^ 2 + (Y s - Y r) ^ 2 < 1
  · obtain ⟨s, hs, hv'⟩ := hc
    exact R.no_right h0 h1 hδ hl hn hX hY hmin hlow hs hv'
  · push Not at hc
    have hbX : X b = X r := by
      by_contra hne
      exact absurd hv (not_lt.2 (hc b (lt_of_le_of_ne (hmin b) (Ne.symm hne))))
    exact R.no_above h0 h1 hδ hl hn hX hY hmin hlow
      (lt_of_le_of_ne (hlow b hbX) fun h => hb ⟨hbX, h.symm⟩) hv hc

/-! ## Lemma 6 and Theorem 4 with the corrected stop test -/

/-- **The corrected stop test**: the box of the visible robots has a diagonal of at most `ε`.  Figure 2
asks this of the distances of all pairs instead. -/
def BoxStop (ε : ℝ) (Z : Finset (ℝ × ℝ)) : Prop :=
  ∀ a ∈ Z, ∀ b ∈ Z, ∀ c ∈ Z, ∀ d ∈ Z, (a.1 - b.1) ^ 2 + (c.2 - d.2) ^ 2 ≤ ε ^ 2

/-- The box of the whole team has a diagonal of at most `ε`. -/
def Box (ε : ℝ) (x : Fin n → ℝ × ℝ) : Prop :=
  ∀ a b c d, ((x a).1 - (x b).1) ^ 2 + ((x c).2 - (x d).2) ^ 2 ≤ ε ^ 2

theorem Box.stop {ε : ℝ} {x : Fin n → ℝ × ℝ} (h : Box ε x) (i : Fin n) : BoxStop ε (rel x i) := by
  intro a ha b hb c hc d hd
  obtain ⟨a, -, rfl⟩ := mem_rel.1 ha
  obtain ⟨b, -, rfl⟩ := mem_rel.1 hb
  obtain ⟨c, -, rfl⟩ := mem_rel.1 hc
  obtain ⟨d, -, rfl⟩ := mem_rel.1 hd
  simpa using h a b c d

theorem norm_step {a b c d r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (h1 : a ^ 2 + b ^ 2 ≤ r ^ 2)
    (h2 : c ^ 2 + d ^ 2 ≤ s ^ 2) : (a + c) ^ 2 + (b + d) ^ 2 ≤ (r + s) ^ 2 := by
  have h3 : (a * c + b * d) ^ 2 ≤ (r * s) ^ 2 := by
    have := mul_le_mul h1 h2 (by positivity) (by positivity)
    nlinarith [sq_nonneg (a * d - b * c)]
  have h4 := abs_le_of_sq_le_sq h3 (mul_nonneg hr hs)
  nlinarith [(abs_le.1 h4).2]

/-- **Lemma 6** (p. 22): a robot that terminates sees the whole team. -/
theorem Inv.box_of_stop (h0 : 0 < ρ) (h1 : ρ ≤ 1 / 4) {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ ρ / 2)
    {x y : Fin n → ℝ × ℝ} (h : Inv ρ G x y) (hG : G.Connected) {i : Fin n}
    (hs : BoxStop ε (rel x i)) : Box ε x := by
  have hall : ∀ j, x j - x i ∈ rel x i := by
    intro j
    have := (SimpleGraph.reachable_iff_reflTransGen i j).1 (hG.preconnected i j)
    induction this with
    | refl => rw [sub_self]; exact zero_mem_rel x i
    | @tail b c _ hbc ih =>
      have h2 := hs _ ih _ (zero_mem_rel x i) _ ih _ (zero_mem_rel x i)
      have h3 := (h.aware c b hbc.symm).1.2.2
      simp only [Prod.fst_zero, Prod.snd_zero, sub_zero] at h2
      have h4 := norm_step hε.le (by linarith) h2 h3
      refine mem_rel.2 ⟨c, ?_, rfl⟩
      have h5 : (ε + (1 - ρ / 2)) ^ 2 ≤ 1 := by nlinarith
      calc _ = ((x b - x i).1 + (x c - x b).1) ^ 2 + ((x b - x i).2 + (x c - x b).2) ^ 2 := by
            simp only [Prod.fst_sub, Prod.snd_sub]; ring
        _ ≤ 1 := h4.trans h5
  intro a b c d
  simpa using hs _ (hall a) _ (hall b) _ (hall c) _ (hall d)

/-- The box of the team does not grow. -/
theorem Run.box_mono (h0 : 0 < ρ) (h1 : ρ ≤ 1 / 4) (R : Run St ρ δ x y) {ε : ℝ} {t₀ t : ℕ}
    (ht : t₀ ≤ t) (h : Box ε (x t₀)) : Box ε (x t) := by
  have key : ∀ {St : Finset (ℝ × ℝ) → Prop} {x y : ℕ → Fin n → ℝ × ℝ}, Run St ρ δ x y →
      ∀ a b, ∃ a' b', ((x t a).1 - (x t b).1) ^ 2 ≤ ((x t₀ a').1 - (x t₀ b').1) ^ 2 := by
    intro St x y R a b
    have up : ∀ a, ∃ k, (x t a).1 ≤ (x t₀ k).1 := fun a => by
      obtain ⟨k, hk⟩ := R.dest_le_from h0 h1 t₀ t ht a
      exact ⟨k, (R.step_le h0 h1 t a).1.trans hk⟩
    have lo : ∀ a, (x t₀ a).1 ≤ (x t a).1 := fun a => R.mono_x h0 h1 a ht
    rcases le_total (x t a).1 (x t b).1 with hab | hab
    · obtain ⟨k, hk⟩ := up b
      exact ⟨a, k, sq_le_sq.2 (abs_le_abs_of_nonpos (by linarith) (by linarith [lo a]))⟩
    · obtain ⟨k, hk⟩ := up a
      exact ⟨k, b, sq_le_sq.2 (abs_le_abs_of_nonneg (by linarith) (by linarith [lo b]))⟩
  intro a b c d
  obtain ⟨a', b', hab⟩ := key R a b
  obtain ⟨c', d', hcd⟩ := key R.swap c d
  simp only [Prod.fst_swap] at hcd
  linarith [h a' b' c' d']

/-- **Theorem 4 with the corrected stop test**, for the runs in tilted coordinates.  `hf` is
fairness: every robot looks for ever, or terminates at a Look.  No two robots ever meet, every robot
terminates, and from some time on nobody moves and the box of the team has diagonal at most `ε`. -/
theorem Run.near_gathers (h0 : 0 < ρ) (h1 : ρ ≤ 1 / 4) (hδ : 0 < δ) {ε : ℝ} (hε : 0 < ε)
    (hε' : ε ≤ ρ / 2) (R : Run (BoxStop ε) ρ δ x y) (hG : G.Connected)
    (hGR : ∀ i j, G.Adj i j → InR ρ (x 0 i - x 0 j))
    (hf : ∀ i T, (∃ t, LookAt (BoxStop ε) ρ δ x y t i ∧ BoxStop ε (rel (x t) i)) ∨
      ∃ t ≥ T, LookAt (BoxStop ε) ρ δ x y t i) :
    (∀ t, Function.Injective (x t)) ∧
      (∀ i, ∃ t, LookAt (BoxStop ε) ρ δ x y t i ∧ BoxStop ε (rel (x t) i)) ∧
      ∃ T, (∀ t ≥ T, x t = x T) ∧ Box ε (x T) := by
  classical
  have hI := R.inv h0 h1 hGR
  have hfirst : ∃ i t, LookAt (BoxStop ε) ρ δ x y t i ∧ BoxStop ε (rel (x t) i) := by
    by_contra hcon
    push Not at hcon
    have hl : ∀ i T, ∃ t ≥ T, LookAt (BoxStop ε) ρ δ x y t i := fun i T =>
      (hf i T).resolve_left fun ⟨t, h2, h3⟩ => hcon i t h2 h3
    obtain ⟨a, b, hab⟩ := R.same_limit h0 h1 hδ hG hGR hl fun t i => hcon i t
    have hc : 0 < ε / 4 := by linarith
    have hev : ∀ᶠ t in atTop, ∀ i, (a - ε / 4 < (x t i).1 ∧ (x t i).1 < a + ε / 4) ∧
        (b - ε / 4 < (x t i).2 ∧ (x t i).2 < b + ε / 4) := by
      rw [eventually_all]
      intro i
      exact (((hab i).1.eventually_const_lt (sub_lt_self _ hc)).and
        ((hab i).1.eventually_lt_const (lt_add_of_pos_right _ hc))).and
        (((hab i).2.eventually_const_lt (sub_lt_self _ hc)).and
        ((hab i).2.eventually_lt_const (lt_add_of_pos_right _ hc)))
    obtain ⟨T, hT⟩ := eventually_atTop.1 hev
    obtain ⟨i⟩ := hG.nonempty
    obtain ⟨t, ht, hs⟩ := hl i T
    refine hcon i t hs (Box.stop (fun p q r s => ?_) i)
    have e1 : ((x t p).1 - (x t q).1) ^ 2 ≤ (ε / 2) ^ 2 :=
      sq_le_sq' (by linarith [(hT t ht p).1.1, (hT t ht q).1.2])
        (by linarith [(hT t ht p).1.2, (hT t ht q).1.1])
    have e2 : ((x t r).2 - (x t s).2) ^ 2 ≤ (ε / 2) ^ 2 :=
      sq_le_sq' (by linarith [(hT t ht r).2.1, (hT t ht s).2.2])
        (by linarith [(hT t ht r).2.2, (hT t ht s).2.1])
    nlinarith
  obtain ⟨i₀, t₀, -, hs₀⟩ := hfirst
  have hbox := (hI t₀).box_of_stop h0 h1 hε hε' hG hs₀
  have hstop : ∀ i, ∃ t, LookAt (BoxStop ε) ρ δ x y t i ∧ BoxStop ε (rel (x t) i) := by
    intro i
    rcases hf i t₀ with h | ⟨t, ht, h⟩
    · exact h
    · exact ⟨t, h, (R.box_mono h0 h1 ht hbox).stop i⟩
  refine ⟨fun t => (hI t).injective, hstop, ?_⟩
  choose τ hτ1 hτ2 using hstop
  have hstay : ∀ i, ∀ t ≥ τ i + 1, y t i = x t i ∧ x t i = x (τ i) i := by
    intro i t ht
    have hb := (hI (τ i)).box_of_stop h0 h1 hε hε' hG (hτ2 i)
    induction t, ht using Nat.le_induction with
    | base =>
      obtain ⟨g1, g2, -, ⟨-, g4⟩ | ⟨g4, -⟩⟩ := hτ1 i
      · rw [g4, g1]; exact ⟨rfl, rfl⟩
      · exact absurd (hτ2 i) g4
    | succ t ht ih =>
      obtain ⟨k, h | h⟩ := R.step t
      · by_cases hk : i = k
        · subst hk
          have := h.2.2
          rw [ih.1, segment_same, Set.mem_singleton_iff] at this
          rw [h.1, ih.1, this]; exact ⟨rfl, ih.2⟩
        · rw [h.1, h.2.1 i hk]; exact ih
      · rw [h.1]
        by_cases hk : i = k
        · subst hk
          obtain ⟨-, -, -, ⟨-, g4⟩ | ⟨g4, -⟩⟩ := h
          · exact ⟨g4, ih.2⟩
          · exact absurd ((R.box_mono h0 h1 (by omega) hb).stop i) g4
        · rw [h.2.2.1 i hk]; exact ih
  obtain ⟨T, hT⟩ := (Set.finite_range τ).bddAbove
  have hT' : ∀ i, τ i ≤ T := fun i => hT ⟨i, rfl⟩
  refine ⟨max (T + 1) t₀, fun t ht => funext fun i => ?_, R.box_mono h0 h1 (le_max_right _ _) hbox⟩
  have ha := le_max_left (T + 1) t₀
  have hi := hT' i
  rw [(hstay i t (by omega)).2, (hstay i _ (by omega : max (T + 1) t₀ ≥ τ i + 1)).2]

end RunFacts

end

end MobilityMatters.Survey.NearGathering.OneAxis
