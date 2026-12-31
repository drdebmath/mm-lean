module

public import MobilityMatters.Survey.ExplorationLuminous.GridAsyncPhi2.Certificate
public import MobilityMatters.Survey.ExplorationLuminous.GridAsyncPhi2.A1Wide.Defs
public import MobilityMatters.Survey.ExplorationLuminous.GridAsyncPhi2.A1Wide.Cycle

@[expose] public section

/-! Bramas2026AsyncGrid, §4.1 (PDF p. 10), Theorem 4 (PDF p. 12), under fair atomic rounds. -/

/-!
## Status

Four oblivious robots with one colour, visibility two and common chirality perpetually explore
every grid with both sides at least five, from the designated L of Fig. 2, under every fair round
schedule and every choice of oriented frames (`Explores`). The schedule is the hub model's fair
atomic rounds (GR-async): activated robots look and move within one round. This is not the
paper's ASYNC scheduler, whose Look, Compute and Move phases may interleave.

| source | Lean name | status |
|---|---|---|
| §4.1 rules of A1 (simulator file of footnote 4, PDF p. 10; the printed Figs. 4–9 are incomplete) | `A1W.a1Table`, `A1W.a1Rule` | definitions |
| one round of the model = one move of the abstract run (well-definedness under rotations) | `A1W.step_bridge` | PROVED (subtask #615) |
| quarter-turn symmetry of the run | `A1W.reach_rho` | PROVED (subtask #616) |
| Figs. 2–4: lap start, translation | `A1W.a1_init`, `A1W.a1_transL` | PROVED (subtask #617) |
| Figs. 5–6: U-turn | `A1W.a1_uturn` | PROVED (subtask #618) |
| translation back | `A1W.a1_transR` | PROVED (subtask #619) |
| Figs. 7–10: sentinel shift, rows/columns switch | `A1W.a1_shift`, `A1W.a1_switch` | PROVED (subtask #620) |
| sweeps repeat up to rotation and cover the grid; unique enabled robot | `A1W.a1_cycle` | PROVED (subtask #621) |
| Theorems 1 (PDF p. 8) and 4 (PDF p. 12), for fair atomic rounds (GR-async), not the paper's ASYNC: fairness gives progress of the unique enabled robot | `a1w_iterate_reach`, `a1Wide` | PROVED (hub task 600) |

The proof of `a1Wide` uses `A1W.a1_cycle` and `A1W.step_bridge`, both proved: the
positions follow the abstract run (`a1Move`), inactive or disabled robots stutter, and fairness
activates the unique enabled robot (`a1w_iterate_reach`). The paper's base case "established
using our simulator" is replaced by the parametric lap lemmas of the subtasks, which hold for
all `a, b ≥ 5`; no computation enters the proof. (Simulations on the grids from 5 × 5 to
15 × 15, run in hub task 600 while the lemmas were designed, are not part of the argument.)

`A1W.a1Table` was transcribed in hub task 600 from the authors' simulator rule file
(robots.app.bramas.fr, `async/2d/finite-grid/with-chirality/range-2/4-robots-1-colors`).
Cleanup task 671 did not re-compare the table with that file; the Lean theorem concerns the
rule as defined here, whatever its agreement with the simulator.
-/

namespace MobilityMatters.Survey.ExplorationLuminous.GridAsyncPhi2

open Classical in
/-- Fairness gives progress: a sequence that moves by `f` whenever its enabled robot is
activated, and otherwise stays, reaches every iterate of `f` after any time. -/
theorem a1w_iterate_reach {α ι : Type*} (X : ℕ → α) (σ : ℕ → Set ι)
    (hσ : ∀ r t, ∃ t' ≥ t, r ∈ σ t') (en : α → ι) (f : α → α)
    (hX : ∀ t, X (t + 1) = if en (X t) ∈ σ t then f (X t) else X t) :
    ∀ k T, ∃ t ≥ T, X t = f^[k] (X T) := by
  have one : ∀ t, ∃ t' ≥ t, X t' = f (X t) := by
    intro t
    obtain ⟨t1, ht1, hr⟩ := hσ (en (X t)) t
    have key : ∀ m s, s + m = t1 → t ≤ s → X s = X t → ∃ t' ≥ t, X t' = f (X t) := by
      intro m
      induction m with
      | zero =>
        intro s hs hts hX'
        refine ⟨s + 1, by omega, ?_⟩
        rw [hX s, hX', ite_eq_left (by rw [show s = t1 by omega]; exact hr)]
      | succ m ih =>
        intro s hs hts hX'
        by_cases ha : en (X s) ∈ σ s
        · exact ⟨s + 1, by omega, by rw [hX s, ite_eq_left ha, hX']⟩
        · exact ih (s + 1) (by omega) (by omega) (by rw [hX s, ite_eq_right ha, hX'])
    exact key (t1 - t) t (by omega) le_rfl rfl
  intro k
  induction k with
  | zero => intro T; exact ⟨T, le_rfl, rfl⟩
  | succ k ih =>
    intro T
    obtain ⟨t, ht, hXt⟩ := ih T
    obtain ⟨t', ht', hXt'⟩ := one t
    exact ⟨t', by omega, by rw [hXt', hXt, Function.iterate_succ_apply']⟩

open MobilityMatters.Assemble.GridEgo A1W in
/-- The designated start of A1 (Fig. 2): three robots on row `b - 2`, the rightmost against the
wall, and one robot below the leftmost. -/
def a1WStart (a b : ℕ) (ha : 5 ≤ a) (hb : 5 ≤ b) : Fin 4 → Fin a × Fin b :=
  ![(⟨a - 3, by omega⟩, ⟨b - 2, by omega⟩), (⟨a - 2, by omega⟩, ⟨b - 2, by omega⟩),
    (⟨a - 1, by omega⟩, ⟨b - 2, by omega⟩), (⟨a - 3, by omega⟩, ⟨b - 3, by omega⟩)]

open MobilityMatters.Assemble.GridEgo A1W in
/-- On a grid with `a, b ≥ 5`, the nodes occupied in the designated start `a1WStart`, in axial
coordinates, are the L of Fig. 2 on row `b - 2`, `cfgL a (b - 2)`. -/
theorem a1WStart_image (a b : ℕ) (ha : 5 ≤ a) (hb : 5 ≤ b) :
    (Finset.univ.image fun j => gAx (a1WStart a b ha hb j)) = cfgL a ((b : ℤ) - 2) := by
  ext q
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Fin.exists_fin_succ,
    Fin.exists_fin_zero, cfgL, Finset.mem_insert, Finset.mem_singleton]
  simp only [a1WStart, gAx]
  simp
  obtain ⟨x, y⟩ := q
  simp only [Prod.mk.injEq]
  constructor
  · rintro (h | h | h | h | h) <;> omega
  · rintro (h | h | h | h) <;> omega

open MobilityMatters.Assemble.GridEgo A1W in
/-- The abstract move of the indexed robots: every robot moves by its unique direction. -/
def a1Move (a b : ℕ) (P : Fin 4 → ℤ × ℤ) : Fin 4 → ℤ × ℤ :=
  fun j => step1 a b (Finset.univ.image P) (P j)

open MobilityMatters.Assemble.GridEgo A1W in
/-- The nodes occupied after the indexed move `a1Move` are the abstract move `nxt` of the nodes occupied
before it. -/
theorem image_a1Move (a b : ℕ) (P : Fin 4 → ℤ × ℤ) :
    Finset.univ.image (a1Move a b P) = nxt a b (Finset.univ.image P) := by
  rw [nxt, Finset.image_image]
  rfl

open MobilityMatters.Assemble.GridEgo A1W in
/-- The nodes occupied after `n` indexed moves from `P` are the abstract run, after `n` moves, from the
nodes occupied in `P`. -/
theorem image_iterate_a1Move (a b : ℕ) (P : Fin 4 → ℤ × ℤ) (n : ℕ) :
    Finset.univ.image ((a1Move a b)^[n] P) = run a b (Finset.univ.image P) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', image_a1Move, ih, run, run,
      Function.iterate_succ_apply']

open Classical MobilityMatters.Assemble.GridEgo A1W in
/-- The enabled robot of an indexed configuration. -/
noncomputable def a1En (a b : ℕ) (P : Fin 4 → ℤ × ℤ) : Fin 4 :=
  if h : ∃ k, hits a b (Finset.univ.image P) (P k) ≠ [] then Classical.choose h else 0

open MobilityMatters.Assemble.GridEgo A1W in
/-- If four robots occupy four distinct nodes, then no two of them share a node: their positions `P` are
injective. -/
theorem injective_of_card {P : Fin 4 → ℤ × ℤ} (h : (Finset.univ.image P).card = 4) :
    Function.Injective P := by
  have h' : (Finset.univ.image P).card = (Finset.univ : Finset (Fin 4)).card := by
    rw [h]; rfl
  have := Finset.card_image_iff.mp h'
  intro i j hij
  exact this (Finset.mem_coe.mpr (Finset.mem_univ i)) (Finset.mem_coe.mpr (Finset.mem_univ j)) hij

open MobilityMatters.Assemble.GridEgo A1W in
/-- In a `Good` configuration, the enabled robot, its direction, and the effect of `a1Move`. -/
theorem good_indexed (a b : ℕ) (P : Fin 4 → ℤ × ℤ) (hg : Good a b (Finset.univ.image P)) :
    Function.Injective P ∧ ∃ k u, hits a b (Finset.univ.image P) (P k) = [u] ∧
      inG a b (P k + u) ∧ (∀ j, j ≠ k → hits a b (Finset.univ.image P) (P j) = []) ∧
      a1En a b P = k ∧ ∀ j, a1Move a b P j = if j = k then P k + u else P j := by
  obtain ⟨hcard, -, p, hp, u, hu, hin, -, hoth⟩ := hg
  have hinj := injective_of_card hcard
  obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hp
  have hj : ∀ j, j ≠ k → hits a b (Finset.univ.image P) (P j) = [] := fun j hjk =>
    hoth (P j) (Finset.mem_image_of_mem _ (Finset.mem_univ j)) (fun h => hjk (hinj h))
  refine ⟨hinj, k, u, hu, hin, hj, ?_, ?_⟩
  · have hex : ∃ k', hits a b (Finset.univ.image P) (P k') ≠ [] := ⟨k, by rw [hu]; simp⟩
    rw [a1En, dite_eq_left hex]
    by_contra hne
    exact Classical.choose_spec hex (hj _ hne)
  · intro j
    by_cases hjk : j = k
    · subst hjk; rw [ite_eq_left rfl, a1Move, step1, hu]
    · rw [ite_eq_right hjk, a1Move, step1, hj j hjk]

/-- A per-grid certificate for A1 on the grids in the stated size range. -/
theorem a1Wide (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hsize : 5 ≤ a ∧ 5 ≤ b) :
    ∃ (start : Fin 4 → Fin a × Fin b) (rule : Rule 1),
      Explores (fun _ => 0) 0 start rule := by
  classical
  obtain ⟨h5a, h5b⟩ := hsize
  refine ⟨a1WStart a b h5a h5b, A1W.a1Rule, ?_⟩
  intro e h0 hfair hor v T
  obtain ⟨hgood, hcov⟩ := A1W.a1_cycle a b h5a h5b
  set P : ℕ → Fin 4 → ℤ × ℤ := fun t j => MobilityMatters.Assemble.GridEgo.gAx (e.conf t j).1.1
    with hPdef
  have hP0 : Finset.univ.image (P 0) = A1W.cfgL a ((b : ℤ) - 2) := by
    rw [← a1WStart_image a b h5a h5b]
    simp only [hPdef, h0]
  -- one round: the enabled robot moves if it is active, nobody else moves
  have hstep : ∀ t m, P t = (a1Move a b)^[m] (P 0) →
      P (t + 1) = if a1En a b (P t) ∈ e.sched t then a1Move a b (P t) else P t := by
    intro t m hm
    have hg : A1W.Good a b (Finset.univ.image (P t)) := by
      rw [hm, image_iterate_a1Move, hP0]; exact hgood m
    obtain ⟨hinj, k, u, hu, hin, hj, hen, hmove⟩ := good_indexed a b (P t) hg
    have hb := A1W.step_bridge (e.conf t) (e.sched t) (e.adv t) (hor t) hinj k u hu hj hin
    rw [hen]
    funext j
    have := hb j
    rw [← e.step_eq t] at this
    change P (t + 1) j = _ at this
    rw [this]
    by_cases hk : k ∈ e.sched t
    · rw [ite_eq_left hk, hmove j]
      by_cases hjk : j = k
      · rw [ite_eq_left ⟨hjk, hk⟩, ite_eq_left hjk]
      · rw [ite_eq_right (fun h => hjk h.1), ite_eq_right hjk]
    · rw [ite_eq_right hk, ite_eq_right (fun h => hk h.2)]
  have hinv : ∀ t, ∃ m, P t = (a1Move a b)^[m] (P 0) := by
    intro t
    induction t with
    | zero => exact ⟨0, rfl⟩
    | succ t ih =>
      obtain ⟨m, hm⟩ := ih
      rw [hstep t m hm]
      split_ifs
      · exact ⟨m + 1, by rw [hm, Function.iterate_succ_apply']⟩
      · exact ⟨m, hm⟩
  have hX : ∀ t, P (t + 1) = if a1En a b (P t) ∈ e.sched t then a1Move a b (P t) else P t :=
    fun t => hstep t _ (hinv t).choose_spec
  obtain ⟨m, hm⟩ := hinv T
  have hvG : A1W.inG a b (MobilityMatters.Assemble.GridEgo.gAx v) := by
    simp only [A1W.inG, MobilityMatters.Assemble.GridEgo.gAx]
    have := v.1.isLt; have := v.2.isLt
    omega
  obtain ⟨n, hn, hvn⟩ := hcov _ hvG m
  obtain ⟨t, ht, hPt⟩ := a1w_iterate_reach P e.sched hfair (a1En a b) (a1Move a b) hX (n - m) T
  have hPt' : P t = (a1Move a b)^[n] (P 0) := by
    rw [hPt, hm, ← Function.iterate_add_apply, Nat.sub_add_cancel hn]
  rw [← hP0, ← image_iterate_a1Move, ← hPt'] at hvn
  obtain ⟨i, -, hi⟩ := Finset.mem_image.mp hvn
  exact ⟨t, ht, i, MobilityMatters.Assemble.GridEgo.gAx_injective a b hi⟩

end MobilityMatters.Survey.ExplorationLuminous.GridAsyncPhi2
