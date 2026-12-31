module

public import MobilityMatters.Survey.OnlineExploration.Rows.Estimates
public import MobilityMatters.Survey.OnlineExploration.Rows.EstimatesComplete
public import MobilityMatters.Survey.OnlineExploration.Rows.EstimatesDebt
public import MobilityMatters.Survey.OnlineExploration.Rows.EstimatesUpper

/-!
# Online exploration, variant `estimates`: a bound at one `ϑ` moves to every `ϑ`, and a better bound for `2.692 ≤ ϑ < 941/251`

Hub task #7532, on row E2, `obligation_lb_Gehnen2025Graph_estimates_0`: no algorithm has a competitive ratio
below `min(ϑ, 2)` ([Gehnen2025Graph], Theorem 3, p. 7, and Remark 4, p. 9; `ϑ` is the paper's `α`; the problem is
Definition 2, p. 3).

**Results.**
1. *Moving a bound.*  A lower bound `v` at `θ₀` gives the lower bound `v min(1, θ/θ₀)` at every `θ ≥ 1` (`GamesLower.move`), and a strategy with
   ratio `R` at `θ` gives one with ratio `R max(1, θ₀/θ)` at every `θ₀` (`GamesUpper.move`).  So the best lower bound, as a function of `ϑ`,
   does not fall, and rises by at most `b - a` from `a` to `b` (`gamesValue_step`).
2. *A better bound.*  For every `ϑ` with `673/250 ≤ ϑ < 941/251` the bound `gamesBound ϑ` is above the best one known before,
   the larger one of `EstimatesDebt.debtBound` and `EstimatesUpper.upperBest` (`gamesOld_lt_gamesBound`); also on nine short ranges below
   `673/250` (`gamesOld_lt_of_window`).

**Row E2 is not proved here**: it stays open for `5/3 < ϑ < 941/251`.

The games of this file, each with its ratio for every `ϑ` from the given one on:

| `ϑ` from | here | before | `ϑ` from | here | before |
|---|---|---|---|---|---|
| `27/10` | `1.7726` | `1.7706` | `16/5` | `1.9103` | `1.892` |
| `109/40` | `1.7808` | `1.7706` | `13/4` | `1.9197` | `1.892` |
| `11/4` | `1.7890` | `1.7768` | `33/10` | `1.9289` | `1.918` |
| `111/40` | `1.7952` | `1.7768` | `67/20` | `1.9393` | `1.918` |
| `14/5` | `1.8053` | `1.8` | `17/5` | `1.9480` | `1.945` |
| `57/20` | `1.8207` | `1.8` | `69/20` | `1.9563` | `1.945` |
| `29/10` | `1.8365` | `1.83` | `7/2` | `1.9644` | `1.964` |
| `59/20` | `1.8514` | `1.83` | `71/20` | `1.9720` | `1.964` |
| `3` | `1.8662` | `1.865` | `18/5` | `1.9795` | `1.979` |
| `61/20` | `1.8780` | `1.865` | `73/20` | `1.9873` | `1.979` |
| `31/10` | `1.8859` | `1.882` | `37/10` | `1.9938` | `1.993` |
| `63/20` | `1.8982` | `1.882` | `149/40` | `1.9969` | `1.993` |

## The idea

* *Moving a bound.*  Let `A` be an algorithm for `θ`, and let an instance with `ϑ = θ₀` be given.  Replace every interval by `[ℓ, θ ℓ]` and every
  true weight `w` by `min(w, θ ℓ)`, and let `A` play there.  The robot can do this online, since it knows `ℓ` in advance and sees `w`.  No weight
  grows, so the offline optimum does not grow; and `w ≤ max(1, θ₀/θ) min(w, θ ℓ)`, so the robot pays at most this factor more.
* *The games* have seven nodes and no components, and are checked by `EstimatesMiddle.Compact.check` (`decide +kernel`).  They lie between the
  games of `EstimatesFree` and `EstimatesUpper`, and were found from these.  From `ϑ = 2.7` on they beat the five-node games with
  components of `EstimatesDebt`.  There is no new idea in them.

## Numerical search (not used in the proofs; about 23 CPU-minutes, local, so NOT upper limits)

Larger games with components gave **no gain**.  The first three rows were started from the best smaller game.

| game | `ϑ` | ratio found | its start, or the best known |
|---|---|---|---|
| 6 nodes, 2 of them components | `2.4`, `2.79` | `1.7268`, `1.7752` | `1.7298`, `1.7822` |
| 5 nodes, 3 of them components | `2.4`, `2.79` | `1.7278`, `1.7801` | `1.7298`, `1.7822` |
| 7 nodes, 1 of them a component (each of the five inner nodes) | `2.8` | `1.7989` | `1.8055` |
| 6 nodes, 2 components, random starts | `2.38`, `2.6`, `2.8` | `1.556`, `1.704`, `1.731` | `1.7276`, `1.7566`, `1.8055` |

In rows 2 and 3 the return price of the added component stayed near `0`.  One hint for later work, not proved: at `ϑ = 2.8` a
five-node game with two components, used as a component itself, reached target `1.772` at debt `0.65`, where chains of levels reach `1.744`
(`EstimatesDebt.debt_levels_iff`).  Only a robot that starts at one port and makes one visit was tested.

## Status

| source | Lean | status |
|---|---|---|
| (none) the algorithm for another `ϑ` | `gamesAlg_ratio_le` | PROVED (hypotheses: `1 ≤ θ`, the algorithm explores every instance) |
| (none) a lower bound moves | `GamesLower.move` | PROVED (hypotheses: `GamesLower θ₀ v`, `0 < θ₀`, `1 ≤ θ`) |
| (none) a strategy moves | `GamesUpper.move` | PROVED (hypotheses: `GamesUpper θ R`, `1 ≤ θ`) |
| (none) the best lower bound does not fall and has no jump | `gamesValue_step` | PROVED (hypotheses: `1 ≤ a ≤ b`) |
| [Gehnen2025Graph] Thm 3 p. 7 with the values of the first table for `min(ϑ, 2)` | `games_ge_2700` … `games_ge_3725` | PROVED (hypothesis: `θ` at least the entry of the table) |
| (none) the gain | `gamesOld_lt_gamesBound`, `gamesOld_lt_of_window` | PROVED (hypotheses: `673/250 ≤ θ < 941/251`; for the second `GamesWindow θ`) |
| (none) the best bound so far on `model_estimates`, for all `ϑ ≥ 1` | `needsAt_gamesBound`, `gamesOld_le_gamesBound` | PROVED |
| (none) instances that meet these hypotheses | `games_nonvacuous` | PROVED |
| [Gehnen2025Graph] Thm 3 p. 7, Remark 4 p. 9 for all `ϑ ≥ 1` (row E2) | none | STATED ONLY: open for `5/3 < ϑ < 941/251` |

## What is not covered

* The bound `min(ϑ, 2)` for `5/3 < ϑ < 941/251`, and any better bound than before for `5/3 < ϑ < 1199/500`.
* A game with more than seven numbers, and one with components, that beats the known ones: searched without success, see above.
* A family of games whose ratio grows with the number of nodes, and a proof that some class of games stays below a ratio: not attempted.
* Randomised algorithms.
-/

@[expose] public section

namespace MobilityMatters.Survey.OnlineExploration.EstimatesGames

open MobilityMatters.Formalization
open MobilityMatters.Assemble.WeightEstimates

/-! ## Bounds at one `ϑ`, and how they move -/

/-- **A lower bound at `θ`**: every algorithm that explores all instances has ratio at least `v` on some instance with `ϑ = θ`. -/
def GamesLower (θ v : ℝ) : Prop :=
  ∀ A : Algorithm, (∀ I : Instance, Solves A I) → ∃ I : Instance, I.known.vartheta = θ ∧ v ≤ ratio A I

/-- **An upper bound at `θ`**: some algorithm explores all instances and has ratio at most `R` on every instance with `ϑ = θ`. -/
def GamesUpper (θ R : ℝ) : Prop :=
  ∃ A : Algorithm, (∀ I : Instance, Solves A I) ∧ ∀ I : Instance, I.known.vartheta = θ → ratio A I ≤ R

/-- The known data with every interval replaced by `[ℓ(e), θ ℓ(e)]`. -/
noncomputable def gamesKnown (θ : ℝ) (hθ : 1 ≤ θ) (K : Known) : Known where
  n := K.n
  G := K.G
  connected := K.connected
  lo := K.lo
  hi := fun e => θ * K.lo e
  lo_pos := K.lo_pos
  lo_le_hi := fun e he => le_mul_of_one_le_left (K.lo_pos e he).le hθ
  s := K.s
  t := K.t
  s_ne_t := K.s_ne_t

/-- The instance with the intervals `[ℓ(e), θ ℓ(e)]` and the true weights `min (w e) (θ ℓ(e))`. -/
noncomputable def gamesInst (θ : ℝ) (hθ : 1 ≤ θ) (I : Instance) : Instance where
  known := gamesKnown θ hθ I.known
  w := fun e => min (I.w e) (θ * I.known.lo e)
  w_mem := fun e he => ⟨le_min (I.w_mem e he).1 (le_mul_of_one_le_left (I.known.lo_pos e he).le hθ), min_le_right _ _⟩

/-- The algorithm that plays `A` on the changed instance: it cuts every revealed weight at `θ ℓ(e)`.  This uses the view only. -/
noncomputable def gamesAlg (θ : ℝ) (hθ : 1 ≤ θ) (A : Algorithm) : Algorithm where
  next := fun K v => A.next (gamesKnown θ hθ K) ⟨v.walk, fun e => (v.revealed e).map fun x => min x (θ * K.lo e)⟩

theorem games_edge {V : Type} {G : SimpleGraph V} {a b : V} (h : a ≠ b) (p : G.Walk a b) : ∃ x y, G.Adj x y := by
  cases p with
  | nil => exact absurd rfl h
  | cons h' _ => exact ⟨_, _, h'⟩

theorem gamesKnown_vartheta {θ : ℝ} (hθ : 1 ≤ θ) (K : Known) : (gamesKnown θ hθ K).vartheta = θ := by
  obtain ⟨p⟩ := K.connected.preconnected K.s K.t
  obtain ⟨x, y, hxy⟩ := games_edge K.s_ne_t p
  have : Nonempty (gamesKnown θ hθ K).G.edgeSet := ⟨⟨s(x, y), hxy⟩⟩
  have hc : ∀ e : (gamesKnown θ hθ K).G.edgeSet, (gamesKnown θ hθ K).hi e / (gamesKnown θ hθ K).lo e = θ :=
    fun e => mul_div_cancel_right₀ θ (K.lo_pos e.1 e.2).ne'
  simp only [Known.vartheta, hc, ciSup_const]

/-- `gamesAlg A` walks on `I` as `A` walks on the changed instance. -/
theorem gamesAlg_run {θ : ℝ} (hθ : 1 ≤ θ) (A : Algorithm) (I : Instance) :
    ∀ k, run (gamesAlg θ hθ A) I k = run A (gamesInst θ hθ I) k
  | 0 => rfl
  | k + 1 => by
    have ih := gamesAlg_run hθ A I k
    have hv : (gamesAlg θ hθ A).next I.known (view I (run A (gamesInst θ hθ I) k)) =
        A.next (gamesInst θ hθ I).known (view (gamesInst θ hθ I) (run A (gamesInst θ hθ I) k)) := by
      have e : (fun e => (revealed I (run A (gamesInst θ hθ I) k) e).map fun x => min x (θ * I.known.lo e)) =
          revealed (gamesInst θ hθ I) (run A (gamesInst θ hθ I) k) := by
        funext e
        unfold revealed
        split_ifs <;> first | rfl | contradiction
      exact congrArg (fun r => A.next (gamesKnown θ hθ I.known) ⟨run A (gamesInst θ hθ I) k, r⟩) e
    simp only [run]
    rw [ih, hv]
    rfl

theorem gamesAlg_solves {θ : ℝ} (hθ : 1 ≤ θ) {A : Algorithm} (h : ∀ I : Instance, Solves A I) (I : Instance) :
    Solves (gamesAlg θ hθ A) I := by
  obtain ⟨k, hk⟩ := h (gamesInst θ hθ I)
  exact ⟨k, by rw [gamesAlg_run]; exact hk⟩

theorem games_travelled_eq {A : Algorithm} {I : Instance} (h : Solves A I) :
    ∃ k, Done I.known (run A I k) ∧ (∀ j < k, ¬ Done I.known (run A I j)) ∧ travelled A I = walkWeight I.w (run A I k) := by
  classical
  have h' : ∃ k, Done I.known (run A I k) := h
  refine ⟨Nat.find h', Nat.find_spec h', fun j hj => Nat.find_min h' hj, ?_⟩
  unfold travelled
  rw [dite_eq_left h']

theorem games_travelled_nonneg {A : Algorithm} {I : Instance} (h : Solves A I) : 0 ≤ travelled A I := by
  obtain ⟨k, -, -, e⟩ := games_travelled_eq h
  rw [e]
  exact RowsEstimates.walkWeight_nonneg (fun x y h => (RowsEstimates.weight_pos I x y h).le) _ (RowsEstimatesComplete.run_isChain A I k)

/-- The offline optimum is positive, since `s ≠ t`. -/
theorem games_opt_pos (I : Instance) : 0 < opt I := by
  have hT := RowsEstimates.shortestWalk_isTour I.known
  have hopt : walkWeight I.known.lo (RowsEstimates.shortestWalk I.known) ≤ opt I := by
    refine le_csInf ⟨_, RowsEstimates.shortestWalk I.known, hT, rfl⟩ ?_
    rintro _ ⟨P, hP, rfl⟩
    refine (RowsEstimates.shortestWalk_le I.known hP).trans ?_
    have := RowsEstimates.walkWeight_le_mul (f := I.known.lo) (g := I.w) (c := 1)
      (fun x y (h : I.known.G.Adj x y) => by rw [one_mul]; exact (I.w_mem _ h).1) P hP.2.2.1
    rwa [one_mul] at this
  refine lt_of_lt_of_le ?_ hopt
  obtain ⟨q1, q2, q3, -⟩ := hT
  match RowsEstimates.shortestWalk I.known, q1, q2, q3 with
  | [], q1, _, _ => simp at q1
  | [x], q1, q2, _ =>
    simp at q1 q2
    exact absurd (q1.symm.trans q2) I.known.s_ne_t
  | x :: y :: l, _, _, q3 =>
    have q4 := List.isChain_cons_cons.1 q3
    have r1 := I.known.lo_pos s(x, y) q4.1
    have r2 := RowsEstimates.walkWeight_nonneg (f := I.known.lo) (fun x y h => (I.known.lo_pos _ h).le) _ q4.2
    show 0 < I.known.lo s(x, y) + walkWeight I.known.lo (y :: l)
    linarith

theorem gamesInst_opt_le {θ : ℝ} (hθ : 1 ≤ θ) (I : Instance) : opt (gamesInst θ hθ I) ≤ opt I := by
  refine le_csInf ⟨_, I.known.tour, I.known.tour_spec, rfl⟩ ?_
  rintro _ ⟨P, hP, rfl⟩
  refine (csInf_le ⟨0, ?_⟩ ⟨P, hP, rfl⟩ : opt (gamesInst θ hθ I) ≤ walkWeight (gamesInst θ hθ I).w P).trans ?_
  · rintro _ ⟨Q, hQ, rfl⟩
    exact RowsEstimates.walkWeight_nonneg (fun x y h => (RowsEstimates.weight_pos (gamesInst θ hθ I) x y h).le) Q hQ.2.2.1
  · have := RowsEstimates.walkWeight_le_mul (f := (gamesInst θ hθ I).w) (g := I.w) (c := 1)
      (fun x y (_ : I.known.G.Adj x y) => by rw [one_mul]; exact min_le_left _ _) P hP.2.2.1
    rwa [one_mul] at this

/-- **One algorithm for another `ϑ`.**  On `I` the algorithm `gamesAlg A` has at most `max 1 (ϑ(I)/θ)` times the ratio that `A` has on
the changed instance, whose `ϑ` is `θ`. -/
theorem gamesAlg_ratio_le {θ : ℝ} (hθ : 1 ≤ θ) {A : Algorithm} (hsol : ∀ I : Instance, Solves A I) (I : Instance) :
    ratio (gamesAlg θ hθ A) I ≤ max 1 (I.known.vartheta / θ) * ratio A (gamesInst θ hθ I) := by
  have h0 : 0 < θ := by linarith
  set c := max 1 (I.known.vartheta / θ) with hc
  have c1 : 1 ≤ c := le_max_left _ _
  obtain ⟨k, d1, m1, e1⟩ := games_travelled_eq (gamesAlg_solves hθ hsol I)
  obtain ⟨j, d2, m2, e2⟩ := games_travelled_eq (hsol (gamesInst θ hθ I))
  have hkj : k = j := by
    rcases lt_trichotomy k j with h | h | h
    · refine absurd ?_ (m2 k h)
      rw [gamesAlg_run] at d1; exact d1
    · exact h
    · refine absurd ?_ (m1 j h)
      rw [gamesAlg_run]; exact d2
  subst hkj
  have ht : travelled (gamesAlg θ hθ A) I ≤ c * travelled A (gamesInst θ hθ I) := by
    rw [e1, e2, gamesAlg_run]
    refine RowsEstimates.walkWeight_le_mul (R := I.known.G.Adj) ?_ _ (RowsEstimatesComplete.run_isChain A (gamesInst θ hθ I) k)
    intro x y hxy
    show I.w s(x, y) ≤ c * min (I.w s(x, y)) (θ * I.known.lo s(x, y))
    have w0 := RowsEstimates.weight_pos I x y hxy
    have l0 := I.known.lo_pos s(x, y) hxy
    rcases le_total (I.w s(x, y)) (θ * I.known.lo s(x, y)) with h | h
    · rw [min_eq_left h]; exact le_mul_of_one_le_left w0.le c1
    · rw [min_eq_right h]
      refine ((I.w_mem _ hxy).2.trans (RowsEstimates.hi_le_vartheta_mul I.known hxy)).trans ?_
      have : I.known.vartheta ≤ c * θ := (div_le_iff₀ h0).1 (le_max_right _ _)
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right this l0.le
  unfold ratio
  rw [← mul_div_assoc]
  exact div_le_div₀ (mul_nonneg (by linarith) (games_travelled_nonneg (hsol _))) ht (games_opt_pos _) (gamesInst_opt_le hθ I)

/-- **A lower bound at one `θ₀` is a lower bound at every `θ ≥ 1`**, with the factor `min 1 (θ/θ₀)`. -/
theorem GamesLower.move {θ₀ θ v : ℝ} (h : GamesLower θ₀ v) (h0 : 0 < θ₀) (hθ : 1 ≤ θ) : GamesLower θ (v * min 1 (θ / θ₀)) := by
  intro A hsol
  obtain ⟨I, e, hI⟩ := h (gamesAlg θ hθ A) (gamesAlg_solves hθ hsol)
  refine ⟨gamesInst θ hθ I, gamesKnown_vartheta hθ I.known, ?_⟩
  have k := hI.trans (gamesAlg_ratio_le hθ hsol I)
  rw [e] at k
  have hp : 0 < θ := by linarith
  have m0 : 0 < min 1 (θ / θ₀) := lt_min one_pos (div_pos hp h0)
  have hm : max 1 (θ₀ / θ) * min 1 (θ / θ₀) = 1 := by
    rcases le_total θ θ₀ with h | h
    · rw [max_eq_right ((one_le_div hp).2 h), min_eq_right ((div_le_one h0).2 h)]
      field_simp
    · rw [max_eq_left ((div_le_one hp).2 h), min_eq_left ((one_le_div h0).2 h), one_mul]
  calc v * min 1 (θ / θ₀) ≤ max 1 (θ₀ / θ) * ratio A (gamesInst θ hθ I) * min 1 (θ / θ₀) := mul_le_mul_of_nonneg_right k m0.le
    _ = max 1 (θ₀ / θ) * min 1 (θ / θ₀) * ratio A (gamesInst θ hθ I) := by ring
    _ = _ := by rw [hm, one_mul]

/-- **A strategy for one `θ` is a strategy for every `θ₀`**, with the factor `max 1 (θ₀/θ)`. -/
theorem GamesUpper.move {θ₀ θ R : ℝ} (h : GamesUpper θ R) (hθ : 1 ≤ θ) : GamesUpper θ₀ (max 1 (θ₀ / θ) * R) := by
  obtain ⟨A, hsol, hR⟩ := h
  refine ⟨gamesAlg θ hθ A, gamesAlg_solves hθ hsol, fun I e => ?_⟩
  have k := gamesAlg_ratio_le hθ hsol I
  rw [e] at k
  exact k.trans (mul_le_mul_of_nonneg_left (hR _ (gamesKnown_vartheta hθ I.known)) (zero_le_one.trans (le_max_left _ _)))

/-! ## The best lower bound as a function of `ϑ` -/

theorem GamesLower.mono {θ v w : ℝ} (h : GamesLower θ v) (hw : w ≤ v) : GamesLower θ w := fun A hsol =>
  (h A hsol).imp fun _ hI => ⟨hI.1, hw.trans hI.2⟩

theorem GamesLower.max {θ v w : ℝ} (h : GamesLower θ v) (h' : GamesLower θ w) : GamesLower θ (max v w) := by
  rcases le_total v w with e | e
  · rwa [max_eq_right e]
  · rwa [max_eq_left e]

theorem games_lower_zero {θ : ℝ} (hθ : 1 ≤ θ) : GamesLower θ 0 := fun _ hsol =>
  ⟨pairInstance θ hθ, pairKnown_vartheta θ hθ, div_nonneg (games_travelled_nonneg (hsol _)) (games_opt_pos _).le⟩

theorem GamesLower.le_upper {θ v R : ℝ} (h : GamesLower θ v) (h' : GamesUpper θ R) : v ≤ R := by
  obtain ⟨A, hsol, hR⟩ := h'
  obtain ⟨I, e, hI⟩ := h A hsol
  exact hI.trans (hR I e)

theorem games_upper_self (θ : ℝ) : GamesUpper θ θ :=
  ⟨RowsEstimates.followShortest, RowsEstimates.followShortest_solves, fun I e => e ▸ RowsEstimates.followShortest_ratio_le I⟩

/-- **The best lower bound at `θ`** on the ratio of all algorithms that explore every instance. -/
noncomputable def gamesValue (θ : ℝ) : ℝ := sSup {v | GamesLower θ v}

theorem games_bdd (θ : ℝ) : BddAbove {v | GamesLower θ v} := ⟨θ, fun _ h => h.le_upper (games_upper_self θ)⟩

theorem GamesLower.le_value {θ v : ℝ} (h : GamesLower θ v) : v ≤ gamesValue θ := le_csSup (games_bdd θ) h

theorem gamesValue_le {θ : ℝ} (hθ : 1 ≤ θ) : gamesValue θ ≤ θ :=
  csSup_le ⟨0, games_lower_zero hθ⟩ fun _ h => h.le_upper (games_upper_self θ)

/-- **The best lower bound grows with `ϑ`, but not faster than `ϑ` itself**: for `1 ≤ a ≤ b` it is not smaller at `b`, its quotient by
`ϑ` is not larger at `b`, and it grows by at most `b - a`.  So it has no jump. -/
theorem gamesValue_step {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    gamesValue a ≤ gamesValue b ∧ gamesValue b / b ≤ gamesValue a / a ∧ gamesValue b ≤ gamesValue a + (b - a) := by
  have a0 : 0 < a := by linarith
  have b0 : 0 < b := by linarith
  have k1 : gamesValue a ≤ gamesValue b := by
    refine csSup_le ⟨0, games_lower_zero ha⟩ fun v h => ?_
    have := h.move a0 (ha.trans hab)
    rw [min_eq_left ((one_le_div a0).2 hab), mul_one] at this
    exact this.le_value
  have k2 : gamesValue b ≤ gamesValue a / a * b := by
    refine csSup_le ⟨0, games_lower_zero (ha.trans hab)⟩ fun v h => ?_
    have := (h.move b0 ha).le_value
    rw [min_eq_right ((div_le_one b0).2 hab), ← mul_div_assoc, div_le_iff₀ b0] at this
    rw [div_mul_eq_mul_div, le_div_iff₀ a0]
    exact this
  refine ⟨k1, (div_le_iff₀ b0).2 k2, ?_⟩
  have k3 : gamesValue a / a ≤ 1 := (div_le_one a0).2 (gamesValue_le ha)
  have k4 : gamesValue a / a * a = gamesValue a := div_mul_cancel₀ _ a0.ne'
  nlinarith

/-! ## The games -/

section games

open EstimatesMiddle

/-- **The game at `θ = 27 / 10`**, seven nodes, ratio `8863 / 5000`. -/
def gamesPlain2700 : EstimatesMiddle.Compact where
  n := 7
  s := 0
  t := 6
  lo := [0, 161331, 130760, 190872, 118710, 118712, 161850,
    161331, 0, 65940, 133980, 103720, 103720, 200000,
    130760, 65940, 0, 119120, 79300, 79300, 189190,
    190872, 133980, 119120, 0, 107530, 107530, 189190,
    118710, 103720, 79300, 107530, 0, 123140, 177790,
    118712, 103720, 79300, 107530, 123140, 0, 177790,
    161850, 200000, 189190, 189190, 177790, 177790, 0]
  hi := [0, 161331, 353052, 190872, 320517, 118712, 436995,
    161331, 0, 178038, 361746, 280044, 280044, 540000,
    353052, 178038, 0, 321624, 214110, 214110, 510813,
    190872, 361746, 321624, 0, 290331, 290331, 510813,
    320517, 280044, 214110, 290331, 0, 332478, 480033,
    118712, 280044, 214110, 290331, 332478, 0, 480033,
    436995, 540000, 510813, 510813, 480033, 480033, 0]
  tab := []
  tours := [[0, 5, 3, 4, 2, 1, 6], [0, 5, 3, 4, 1, 2, 6], [0, 4, 2, 1, 5, 3, 6], [0, 5, 2, 4, 3, 1, 6],
    [0, 5, 2, 1, 4, 3, 6], [0, 5, 1, 4, 3, 2, 6], [0, 4, 2, 1, 3, 5, 6], [0, 5, 3, 1, 4, 2, 6],
    [0, 5, 1, 4, 2, 3, 6], [0, 1, 2, 5, 3, 4, 6], [0, 4, 3, 1, 5, 2, 6], [0, 4, 1, 2, 5, 3, 6],
    [0, 5, 4, 2, 3, 1, 6], [0, 4, 3, 2, 5, 1, 6], [0, 5, 2, 1, 4, 3, 2, 6],
    [0, 5, 4, 1, 2, 3, 6], [0, 5, 2, 1, 3, 4, 6], [0, 1, 2, 4, 3, 5, 6], [0, 5, 4, 2, 1, 3, 6],
    [0, 1, 5, 2, 4, 3, 6], [0, 1, 4, 2, 5, 3, 6], [0, 3, 4, 1, 2, 5, 6], [0, 5, 3, 2, 4, 1, 6],
    [0, 4, 1, 5, 1, 3, 2, 6], [0, 3, 5, 1, 2, 4, 6], [0, 3, 5, 1, 4, 2, 6],
    [0, 4, 1, 5, 2, 3, 6], [0, 4, 2, 5, 2, 3, 1, 6], [0, 5, 4, 3, 2, 1, 2, 6],
    [0, 4, 3, 5, 2, 1, 6], [0, 3, 5, 2, 4, 1, 6], [0, 3, 5, 2, 1, 4, 6], [0, 1, 2, 3, 4, 5, 6],
    [0, 3, 5, 4, 1, 2, 6], [0, 3, 4, 2, 1, 5, 6], [0, 3, 1, 2, 4, 5, 6], [0, 3, 5, 4, 2, 1, 6],
    [0, 3, 2, 4, 1, 5, 6], [0, 2, 4, 1, 3, 5, 6], [0, 3, 2, 5, 1, 4, 6], [0, 2, 5, 1, 3, 4, 6],
    [0, 5, 4, 1, 3, 2, 6], [0, 5, 2, 1, 2, 3, 4, 6], [0, 3, 2, 1, 4, 5, 6],
    [0, 2, 1, 4, 5, 3, 6], [0, 5, 1, 2, 4, 3, 6], [0, 5, 1, 2, 4, 3, 4, 6],
    [0, 5, 4, 3, 4, 2, 1, 6], [0, 1, 2, 4, 5, 3, 6], [0, 2, 4, 1, 5, 3, 6],
    [0, 5, 2, 4, 1, 3, 6], [0, 3, 1, 4, 2, 5, 6], [0, 4, 2, 5, 3, 1, 6],
    [0, 5, 2, 3, 2, 4, 1, 6], [0, 5, 1, 3, 1, 4, 2, 6], [0, 3, 4, 1, 5, 2, 6],
    [0, 2, 5, 1, 4, 3, 6], [0, 4, 2, 5, 1, 3, 6], [0, 3, 1, 5, 2, 4, 6], [0, 3, 4, 2, 5, 1, 6],
    [0, 4, 2, 3, 2, 5, 1, 6], [0, 4, 1, 3, 1, 5, 2, 6]]
  off := [0, 517, 157, 37, 7, 1, 0, 0]
  msk := digits [0x28288883030a112830a18101850c1830311224a98a22449531852c583030a12b0586142660b0e2c688da3440,
    0x8888301448c18140d408240d81030250a830a18281850c1818844a8288483030250a830a18181850c1818885,
    0xa141448c181850c181850c180c2860c0c0d0a2140d40a18844a818884280c48a140c0d0a2240d81228848b02,
    0x41042010202080840804041080220402101040808042080220404101040808082080420404200c2860c0c48,
    0x804021080120402101040808402080120404101040808082080420414300820404204041020208100820404,
    0x104080840208012040410104080840208022040410082040420404102020810082040402104204020208084,
    0x4021008408040410802204021004204022040410202081004204024080401102010804408024080801204011,
    0x210202080410202204021020108100410202408020108101040440802400880120401100840804021082160,
    0x202081010408041020240802010810104042040240084011020108082040402104215020208082040404104,
    0x2022040210201081004204022040410202081008204042040410202081008204042040410202081004102021,
    0x120208000010800200000000000000008804200000020208000000808200410202102020810104080410,
    0x2000800000080020000000000000000480220000012020800000880820000000000000000000020,
    0x88042000002202080010008002000000000000000000000000000000000000000000000000000000000008,
    0x28022000000a02080000088082000000000000000008002000000a0208000010808200000000000000,
    0x80020000002000800000880420000000000,
    0x8002000000a02080000108082000000000000000000000000000000080000108002000000,
    0x8002000000a01080008008042000000000000000008002000000a0208001000808200,
    0x880820000000000000000480220000000020800000880820000000000000000000000000000000000000000,
    0x48022000000000000000008002000000000000000008082000000000000000028022002400200080000,
    0x108000008804200000000000000000000000000000000000000000000000000000000000800200000020008,
    0x80420000000000000000280220022002000802080880420000000000000000480220000012,
    0x8002000000200080000048022000000000000000008002000]
  pick := digits [0x1010101010e0e0e01011520011c04091515152a0202020204040404091f040b040404150404040404040404,
    0x10401040b0b010b0b0b01040b1f0b0b0e0e0e0e010101210b2c01210f0f0f0f0f0f0b0b202b0f0f01010101,
    0x2021122022d0202020202020104010101010104010101010404040408080101010101010101010101010101,
    0xc1202120623121200000000000000000006000300000623002f09100622102e020202020202020218180202,
    0x200000202000202020202181802020c0c0c0c000000240230002412120612,
    0x10101000101010101010911150909000200000000000200000000020202020f120000,
    0x110111000006110000000000000000000000000000000000110000000006110000000906110918,
    0x91d0009010900000909001d00000909001d00000000,
    0x141414140414020b063314320505050519191919023101190808080805080202252508080000000000000000,
    0x81601070202010700000000000006060606072600000606060607340726070703030303031e031e0b14001e,
    0x2727081a00070007050500070000030307360707000716351616161600000000000002020002020200000808,
    0x3030303030303031313003b1313131302130202103a13390505050505050505043801370808081a051a0404,
    0xd0d04040404040403031a1a0d0d01050404010a000000000000101003100a2800000310101003030a28030a,
    0x30300001b1b1b1b0c0c000000000c1c010a010a0505010a010103030a3d0a0a030a0d3c0d0d0d0d00000000,
    0x50505050c0c000300030c0c05170505050a051705050101171717172929000000000c1c0303030303030303,
    0x3000d000d0505000700000005000000000003070700000000000e000e000001050101000c01050101010e,
    0x10a010101050103010100030a0a0103]

theorem gamesPlain2700_valid : gamesPlain2700.Valid 27 10 := by decide +kernel

theorem gamesPlain2700_check : gamesPlain2700.check 8863 5000 = true := by decide +kernel

/-- **The game at `θ = 109 / 40`**, seven nodes, ratio `1113 / 625`. -/
def gamesPlain2725 : EstimatesMiddle.Compact where
  n := 7
  s := 0
  t := 6
  lo := [0, 163360, 132275, 194028, 120420, 120401, 140640,
    163360, 0, 65600, 131160, 104120, 104120, 200000,
    132275, 65600, 0, 119760, 80040, 80040, 189160,
    194028, 131160, 119760, 0, 108160, 108160, 189160,
    120420, 104120, 80040, 108160, 0, 84480, 177520,
    120401, 104120, 80040, 108160, 84480, 0, 177600,
    140640, 200000, 189160, 189160, 177520, 177600, 0]
  hi := [0, 445156, 132275, 194028, 120420, 120401, 383244,
    445156, 0, 178760, 357411, 283727, 283727, 545000,
    132275, 178760, 0, 326346, 218109, 218109, 515461,
    194028, 357411, 326346, 0, 294736, 294736, 515461,
    120420, 283727, 218109, 294736, 0, 230208, 483742,
    120401, 283727, 218109, 294736, 230208, 0, 483960,
    383244, 545000, 515461, 515461, 483742, 483960, 0]
  tab := []
  tours := [[0, 4, 3, 5, 2, 1, 6], [0, 5, 2, 1, 4, 3, 6], [0, 5, 3, 1, 4, 2, 6], [0, 4, 1, 5, 3, 2, 6],
    [0, 4, 2, 5, 3, 1, 6], [0, 5, 2, 1, 3, 4, 6], [0, 4, 1, 2, 5, 3, 6], [0, 4, 3, 1, 5, 2, 6],
    [0, 5, 4, 1, 3, 2, 6], [0, 1, 2, 4, 3, 5, 6], [0, 3, 4, 1, 2, 5, 6], [0, 5, 1, 4, 2, 3, 6],
    [0, 4, 5, 2, 1, 3, 6], [0, 5, 4, 3, 2, 1, 6], [0, 1, 2, 5, 3, 4, 6], [0, 5, 4, 1, 2, 3, 6],
    [0, 5, 3, 2, 4, 1, 6], [0, 1, 5, 2, 4, 3, 6], [0, 3, 4, 2, 5, 1, 6], [0, 5, 3, 4, 1, 2, 6],
    [0, 4, 2, 1, 3, 5, 6], [0, 1, 4, 2, 5, 3, 6], [0, 4, 1, 5, 2, 3, 6], [0, 5, 4, 2, 3, 1, 6],
    [0, 5, 2, 1, 4, 3, 2, 6], [0, 4, 2, 1, 5, 3, 6], [0, 3, 4, 5, 2, 1, 6],
    [0, 5, 3, 4, 2, 1, 6], [0, 3, 4, 1, 5, 2, 6], [0, 3, 5, 2, 1, 4, 6], [0, 1, 2, 3, 4, 5, 6],
    [0, 1, 2, 5, 4, 3, 6], [0, 4, 2, 3, 2, 5, 1, 6], [0, 2, 1, 4, 5, 3, 6],
    [0, 3, 5, 4, 1, 2, 6], [0, 3, 2, 4, 1, 5, 6], [0, 2, 4, 1, 3, 5, 6],
    [0, 5, 2, 3, 2, 4, 1, 6], [0, 5, 1, 3, 1, 4, 2, 6], [0, 3, 2, 5, 1, 4, 6],
    [0, 2, 5, 1, 3, 4, 6], [0, 4, 1, 3, 1, 5, 2, 6], [0, 5, 2, 4, 2, 3, 1, 6],
    [0, 4, 5, 1, 3, 2, 6], [0, 5, 1, 4, 1, 3, 2, 6], [0, 5, 2, 1, 2, 3, 4, 6],
    [0, 5, 4, 3, 2, 1, 2, 6], [0, 3, 2, 1, 4, 5, 6], [0, 3, 1, 2, 5, 4, 6],
    [0, 2, 1, 5, 3, 4, 6], [0, 3, 5, 1, 4, 2, 6], [0, 2, 4, 1, 5, 3, 6], [0, 5, 2, 4, 1, 3, 6],
    [0, 3, 1, 4, 2, 5, 6], [0, 3, 5, 2, 4, 1, 6], [0, 2, 5, 1, 4, 3, 6], [0, 4, 2, 5, 1, 3, 6],
    [0, 3, 1, 5, 2, 4, 6], [0, 5, 2, 4, 3, 1, 6], [0, 4, 3, 2, 5, 1, 6], [0, 4, 5, 2, 3, 1, 6],
    [0, 4, 5, 3, 1, 2, 6]]
  off := [0, 517, 157, 37, 7, 1, 0, 0]
  msk := digits [0x28288893030a112830a18181850c1830311224a98a22449531852c58303095830686142660b0e2c688d63440,
    0x8888301448c18140d408240d81030250a830a18281850c1818844a828848b030a08b030a18181850c1818885,
    0xa141448c181850c181850c180c2860c0c0d0a2140d40a18844a818884280c48a140c0d0a2240d81228848b02,
    0x41042010202080840804041082260402101040808042080220404101040808082080420414300c2860c0c48,
    0x804021082040402101040808022082040404101040808082080420414300820404204041020208100820404,
    0x104080840208012060410104080840208022040410082040420404102020810082040402104a15020208084,
    0x4021008408040410802204021004204022040410202081004204024080401102012804408024080801204013,
    0x210202080410202204021020108100410202408020108101040440802400880120401100840804021082160,
    0x202081010408041020240802010810104042040240084011020108082040402104215020208082040404104,
    0x2022040210201081004204022040410202081008204042040410202081008204042040410202081004102021,
    0x120008000010800200000000000000808804200000220208041010808200410202102020810104080410,
    0x2000800000080020000000000000000480220044002000800000880820000000000000000000020,
    0x88042000002202080410008002000000000000000000000000000000000000000000000000000000000008,
    0x800200000020008000008808200000000000000000000000000020008000000800200000000000000,
    0x280220000002000800000880420000000000,
    0x8002000000a02080000108082000000000000000000000000000000080000108002000000,
    0x8002000000a01080000008002000000000000000008002000000a0208000004800200,
    0x880820000000000000000480220000000020800000880820000000000000000000000000000000000000000,
    0x48022000000000000000008002000000000000000008082000000000000000028022002400200080000,
    0x1080000088042000000000000000000000000000000000000000000000000000000002008002000000a0008,
    0x80420000000000000000280220022002000800000880420000000000000000480220000000,
    0x2008002000000a00080000048022000000000000000008002000,
    0x220090000000000000000000000000000000000000020010000000000000000000000000000000000]
  pick := digits [0x80801010e18181801130a1e1e2e01050a0a0a2d01010101010101010e1d010601010a0a0101010101010101,
    0x10101010606010606060101061d06060808081813130322062113220f210f0f0f0f06061e2f0f0f01010101,
    0x1010a0a0101010101010101010101010101010101010101010101010f0f0101010101010202020203030001,
    0x10101010a0a01010000000000000000000505050505000505050105050a050501010101010101010e1d0106,
    0x10c1a0c1a0000001a011f001a01010c1f0c1f010c05300c0c00000000000000000001000001010001,
    0x202000000130e0e0013090909130005090a0a0e000100000000000100000000010101010c0c0000,
    0x91b0009090900000909001b00000009091b00000000000000000009000000000909001b000009090e31,
    0xe050e0000050e000000000000000000000000,
    0x151515150115060614350c340303030303030303063302320b0b0b0b030b060b23230b0b0000000000000000,
    0xb10020206190202000000000000141404140224000004141414020402240202040404040404040406150036,
    0x27270b160202020203030202020202022626020202021025102510100000000010101919061906190204060b,
    0x404040412121212111100121111111111110c1105390c38030303031c1c181c0137071c0b0b161603160101,
    0x10100010101000d0116163b030701010707000000000000050505050728000005050505073a07280707,
    0x40404042a3c2a171717000000000d0d000700070303000700000404292907070007202012200d0d00000000,
    0x3030303080804040404080d082c0308070d082c0308023d2b2b08080808000000000d0d0417040400000417,
    0xd12001200000202020203030202020202020202020202020d1000100303020302020d17020302020808,
    0x70007030300070000040407070407]

theorem gamesPlain2725_valid : gamesPlain2725.Valid 109 40 := by decide +kernel

theorem gamesPlain2725_check : gamesPlain2725.check 1113 625 = true := by decide +kernel

/-- **The game at `θ = 11 / 4`**, seven nodes, ratio `1789 / 1000`. -/
def gamesPlain2750 : EstimatesMiddle.Compact where
  n := 7
  s := 0
  t := 6
  lo := [0, 33052, 26721, 39482, 24212, 24184, 28112,
    33052, 0, 13192, 26376, 20820, 20812, 40000,
    26721, 13192, 0, 24072, 16188, 16184, 37832,
    39482, 26376, 24072, 0, 21684, 21692, 37832,
    24212, 20820, 16188, 21684, 0, 17156, 35364,
    24184, 20812, 16184, 21692, 17156, 0, 35452,
    28112, 40000, 37832, 37832, 35364, 35452, 0]
  hi := [0, 90893, 26721, 39482, 24212, 24184, 77308,
    90893, 0, 36278, 72534, 57255, 57233, 110000,
    26721, 36278, 0, 66198, 44517, 44506, 104038,
    39482, 72534, 66198, 0, 59631, 59653, 104038,
    24212, 57255, 44517, 59631, 0, 47179, 97251,
    24184, 57233, 44506, 59653, 47179, 0, 97493,
    77308, 110000, 104038, 104038, 97251, 97493, 0]
  tab := []
  tours := [[0, 4, 3, 5, 2, 1, 6], [0, 5, 2, 1, 4, 3, 6], [0, 4, 2, 5, 3, 1, 6], [0, 4, 1, 5, 3, 2, 6],
    [0, 5, 2, 1, 3, 4, 6], [0, 4, 3, 1, 5, 2, 6], [0, 2, 4, 1, 5, 3, 6], [0, 1, 2, 4, 3, 5, 6],
    [0, 5, 4, 1, 3, 2, 6], [0, 5, 3, 1, 4, 2, 6], [0, 3, 4, 1, 2, 5, 6], [0, 4, 1, 2, 5, 3, 6],
    [0, 1, 5, 2, 4, 3, 6], [0, 4, 2, 3, 2, 5, 1, 6], [0, 1, 2, 5, 3, 4, 6],
    [0, 5, 4, 1, 2, 3, 6], [0, 4, 5, 2, 1, 3, 6], [0, 5, 4, 3, 2, 1, 2, 6],
    [0, 5, 3, 2, 4, 1, 6], [0, 1, 4, 2, 5, 3, 6], [0, 4, 2, 1, 3, 5, 6], [0, 4, 1, 5, 2, 3, 6],
    [0, 5, 4, 2, 3, 1, 6], [0, 3, 5, 4, 1, 2, 6], [0, 3, 4, 1, 5, 2, 6], [0, 3, 4, 2, 5, 1, 6],
    [0, 3, 2, 1, 4, 5, 6], [0, 3, 4, 5, 2, 1, 6], [0, 5, 3, 4, 2, 1, 6], [0, 3, 5, 2, 1, 4, 6],
    [0, 5, 2, 1, 2, 3, 4, 6], [0, 1, 2, 5, 4, 3, 6], [0, 4, 3, 2, 5, 1, 6],
    [0, 2, 1, 4, 5, 3, 6], [0, 5, 3, 4, 1, 2, 6], [0, 3, 2, 4, 1, 5, 6], [0, 2, 4, 1, 3, 5, 6],
    [0, 4, 2, 1, 5, 3, 6], [0, 5, 2, 3, 2, 4, 1, 6], [0, 5, 1, 3, 1, 4, 2, 6],
    [0, 3, 2, 5, 1, 4, 6], [0, 2, 5, 1, 3, 4, 6], [0, 4, 1, 3, 1, 5, 2, 6],
    [0, 5, 2, 4, 2, 3, 1, 6], [0, 4, 5, 1, 3, 2, 6], [0, 5, 1, 4, 1, 3, 2, 6],
    [0, 5, 2, 1, 4, 3, 2, 6], [0, 3, 1, 2, 5, 4, 6], [0, 2, 1, 5, 3, 4, 6],
    [0, 5, 1, 4, 2, 3, 6], [0, 3, 5, 1, 4, 2, 6], [0, 5, 2, 4, 1, 3, 6], [0, 3, 1, 4, 2, 5, 6],
    [0, 3, 5, 2, 4, 1, 6], [0, 2, 5, 1, 4, 3, 6], [0, 4, 2, 5, 1, 3, 6], [0, 3, 1, 5, 2, 4, 6],
    [0, 4, 5, 2, 3, 1, 6], [0, 4, 5, 3, 1, 2, 6], [0, 5, 4, 3, 1, 2, 6]]
  off := [0, 517, 157, 37, 7, 1, 0, 0]
  msk := digits [0x28288893030a112830a18181850c1830311224a98a22449531852c58303095830686142660b0e2c688d63440,
    0x8889301448c18140d408240d81030250a830a18281850c1818844a828848b030a08b030a18181850c1818885,
    0xa141448c181850c181850c180c2860c0c0d0a2140d40a18844a818884280c48a140c0d0a2240d81228848b02,
    0x41042010202080840804041082260402101040808042080220404101040808082080420414300c2860c0c48,
    0x804021082040402101040808022082040404101040808082080420414300820404204041020208100820404,
    0x104080840208012060410104080840208022040410082040420404102020810082040402104a15020208084,
    0x4021008408040410922604021004204022040410202081004204024080401102012804408024080801204013,
    0x2210202080410202204021020108100410202408020108101040440802400880120401100840804021082160,
    0x202081010408041020240802010810104042040240084011020108082040402104215020208082040404105,
    0x2022040210201081004204022040410202081008204042040410202081008204042040410202081004102021,
    0x120008000010800200000000000000808804200000220208041010808200410202102020810104080410,
    0x2000800000080420000000000000000480220044002000800000880820000000000000000000020,
    0x88042000002202080410008002000000000000000000000000000000000000000000000000000000000008,
    0x800200000020008000008808200000000000000000000000000020008000000800200000000000000,
    0x280220002002000800000880420000000000,
    0x8042000000a02080000108082000000000000000000000000000000080000108002000000,
    0x8002000000a01080000008002000000000000000008002000000a0208000004800200,
    0x880820000000000000000480220004002000800000880820000000000000000000000000000000000000000,
    0x48022000000000000000008002000000000000010008082000000000000000028022002400200080000,
    0x108000008804200000000000000000000000000000000000000000000000000000000200800200000020008,
    0x80080420000000000000000280220022002000800000880420000000000000000480220002002,
    0x2008002000000200080000048022000000000000000008002000,
    0x220090000000000000000000000000000000000000020010000000000000000000000000000000000]
  pick := digits [0x80801010e1e1e2e01110a1a1a1101040a0a0a1e01010101010101010e1d010b01010a0a0101010101010101,
    0x10101010b0b010b0b0b01010b1d010b08110811171703170b2117170f210f0f0f0f0b0b1a1a0f0f01010101,
    0x1010a0a0101010101010101010101010101010101010101010101010f0f0101010101010303030303030001,
    0x10101010a0a01010000000000000000000404040404000404040104040a040401010101010101010e1d010b,
    0x1101b101b0000001b011f001b0101101f101f0110042f101000000000000000000001000001010001,
    0x707000000220e0e0017070707220004070a0a0e0001000000000001000000000101010110100000,
    0x71c0007070700000707001c00000007071c00000000000000000007000000000707001c000007070e30,
    0xe040e0000040e000000000000000000000000,
    0x131313130113060b143413330303030303030303060603320101060606060606232306310000000000000000,
    0x612030306060309000000000000141402140924000002141414020209240209020202020202020206130035,
    0x2828151502090209030302090202020227270909020912261226121200000000121206060625062502020606,
    0x2020202191919190c0c00190c0c0c0c0c0c0c0c04380c370303030318181818013605180601011503150101,
    0x10100010101000d15151520030501010505000000000000040404040529000004040404050505290505,
    0x20202022b392b1616160000000011110005000503030005000002022a2a050500050d0d0d0d202000000000,
    0x30303030808020202020816082d0308053b082d0308093a2c2c080808080000000011110216020200000216,
    0xd0d000d00000209020903030209020202020909020902020d12000d0303030303030d16030303030808,
    0x50005030300050000020205050205]

theorem gamesPlain2750_valid : gamesPlain2750.Valid 11 4 := by decide +kernel

theorem gamesPlain2750_check : gamesPlain2750.check 1789 1000 = true := by decide +kernel

/-- **The game at `θ = 111 / 40`**, seven nodes, ratio `1122 / 625`. -/
def gamesPlain2775 : EstimatesMiddle.Compact where
  n := 7
  s := 0
  t := 6
  lo := [0, 166400, 135010, 200000, 120949, 120949, 162000,
    166400, 0, 66600, 132040, 103560, 103560, 199760,
    135010, 66600, 0, 120720, 81680, 81680, 191960,
    200000, 132040, 120720, 0, 108360, 108360, 189880,
    120949, 103560, 81680, 108360, 0, 87160, 179360,
    120949, 103560, 81680, 108360, 87160, 0, 179880,
    162000, 199760, 191960, 189880, 179360, 179880, 0]
  hi := [0, 461760, 135010, 555000, 120949, 120949, 449550,
    461760, 0, 184815, 366411, 287379, 287379, 554334,
    135010, 184815, 0, 334998, 226662, 226662, 532689,
    555000, 366411, 334998, 0, 300699, 300699, 526917,
    120949, 287379, 226662, 300699, 0, 241869, 497724,
    120949, 287379, 226662, 300699, 241869, 0, 499167,
    449550, 554334, 532689, 526917, 497724, 499167, 0]
  tab := []
  tours := [[0, 5, 3, 4, 2, 1, 6], [0, 4, 1, 2, 5, 3, 6], [0, 5, 1, 4, 3, 2, 6], [0, 5, 2, 4, 3, 1, 6],
    [0, 4, 2, 1, 5, 3, 6], [0, 5, 3, 1, 4, 2, 6], [0, 1, 2, 5, 3, 4, 6], [0, 1, 2, 4, 3, 5, 6],
    [0, 2, 5, 1, 4, 3, 6], [0, 4, 3, 1, 5, 2, 6], [0, 3, 5, 4, 1, 2, 6], [0, 5, 4, 2, 3, 1, 6],
    [0, 5, 4, 1, 2, 3, 6], [0, 4, 2, 1, 3, 5, 6], [0, 5, 2, 3, 2, 4, 1, 6],
    [0, 5, 2, 1, 3, 4, 6], [0, 1, 5, 2, 4, 3, 6], [0, 1, 2, 4, 5, 3, 6], [0, 4, 3, 2, 5, 1, 6],
    [0, 3, 2, 1, 4, 5, 6], [0, 1, 4, 2, 5, 3, 6], [0, 4, 1, 5, 1, 3, 2, 6],
    [0, 5, 2, 1, 4, 3, 6], [0, 3, 5, 1, 2, 4, 6], [0, 2, 4, 1, 5, 3, 6], [0, 3, 5, 1, 4, 2, 6],
    [0, 3, 5, 2, 4, 1, 6], [0, 5, 2, 1, 2, 3, 4, 6], [0, 2, 1, 3, 4, 5, 6],
    [0, 4, 2, 5, 2, 3, 1, 6], [0, 5, 4, 3, 2, 1, 2, 6], [0, 4, 3, 5, 2, 1, 6],
    [0, 2, 4, 1, 3, 5, 6], [0, 5, 3, 2, 4, 1, 6], [0, 2, 5, 1, 3, 4, 6], [0, 3, 4, 1, 2, 5, 6],
    [0, 3, 5, 2, 1, 4, 6], [0, 2, 1, 4, 5, 3, 6], [0, 5, 1, 2, 4, 3, 6], [0, 3, 4, 2, 1, 5, 6],
    [0, 5, 4, 2, 1, 3, 6], [0, 3, 5, 4, 2, 1, 6], [0, 5, 3, 4, 1, 2, 6], [0, 3, 2, 4, 1, 5, 6],
    [0, 5, 1, 3, 1, 4, 2, 6], [0, 3, 2, 5, 1, 4, 6], [0, 4, 2, 3, 2, 5, 1, 6],
    [0, 5, 4, 1, 3, 2, 6], [0, 5, 2, 1, 4, 3, 2, 6], [0, 5, 1, 2, 4, 3, 4, 6],
    [0, 5, 4, 3, 4, 2, 1, 6], [0, 3, 1, 2, 4, 5, 6], [0, 2, 1, 4, 3, 5, 6],
    [0, 5, 1, 4, 2, 3, 6], [0, 5, 2, 4, 1, 3, 6], [0, 3, 1, 4, 2, 5, 6], [0, 4, 2, 5, 3, 1, 6],
    [0, 4, 1, 5, 2, 3, 6], [0, 3, 4, 1, 5, 2, 6], [0, 4, 2, 5, 1, 3, 6], [0, 3, 1, 5, 2, 4, 6],
    [0, 3, 4, 2, 5, 1, 6], [0, 4, 1, 3, 1, 5, 2, 6]]
  off := [0, 517, 157, 37, 7, 1, 0, 0]
  msk := digits [0x28288893030a112830a18181850c1830311224a98a22449531852c583030a12b0586142660b0e2c688da3440,
    0x8889301448c18140d408240d81030250a830a18281850c1818844a828848b030250a830a18181850c1818885,
    0xa141448c181850c181850c180c2860c0c0d0a2140d40a18844a818885280c48a140c0d0a2240d81228848b02,
    0x41042010202080840804041082260402101040808042080220404101040808082080420414300c2860c0c48,
    0x80402108a160402101040808402080120404101040808082080420414300820404204041020208100820404,
    0x104080840208012060410104080840208022040410082040420404102020810082040402104204020208084,
    0x4021008408040410922604021004204022040410202081004204024080401102012804408024080801204013,
    0x2250202080410202204021020108100410203408020108101040440802400880120401100840804021082160,
    0x202081010408041020240802010810104042040240084011020108082040402104215020208082040404105,
    0x2022040210201081004204022040410202081008204042040410202081008204042040410202081004102021,
    0x120008000010800200000000000000808804200040020208041010808200410202102020810104080410,
    0x2000800000080020000000000000000480220044002000800000880820000000000000000000020,
    0x88042000002202080410008002000000000000000000000000000000000000000000000000000000000008,
    0x28022000400200080000088082000000000000000008002000000a0008000010808200000000000000,
    0x80020000002000800000880420000000000,
    0x8042000000a02080000108082000000000000000000000000000000080000108002000000,
    0x8002000000a01080000008002000000000000000008002000000a0208000004800200,
    0x880820000000000000000480220004012000800000880820000000000000000000000000000000000000000,
    0x48022000000000000000008002000000000000000008082000000000000000028022002400a02080000,
    0x80000088042000000000000000000000000000000000000000000000000000000002008002000100a0088,
    0x80420000000000000000280220022002000800000880420000000000000000480220002002,
    0x2008002000000200080000048022000000000000000008002000]
  pick := digits [0x2020202061b1b3002021313131e060613231b1b010101010116010106240101010116230116010101010101,
    0x10101010101010101010101012401010a0a0a0a0a0a0a0a01250a0a0c250a0c0c0c010113130c0c02020202,
    0x40407270426040404040404010101010101010101010101010101010c0c01010101020c0101010102020101,
    0x111104110d331128000000000000001c000d001c0000071c1c32060f07270f31010404040426040417170404,
    0x400000404000404040104171704040b0b0b0b000000290411002904041111,
    0x50000002a0606000a0707072a010607340606000100000000000100000000040404040c280000,
    0x70707000007070000000000000000000000000000000000070000000007070000000007070617,
    0x61f0006060600000606001f00000606061f00000000,
    0x14140114011401012037143602020202191919190418051901010118041801042b2b18350000000000000000,
    0x210205010405050000000000000d0d0d0d052000000d0d0d0d053805200505030303031a1a1a1a0114001a,
    0x2d2d08390005000502020005000003032c2c050500050e0e0e0e212100000000000001010004010400000118,
    0x3030303030303030810003d1010101004100810223c103b02020202020202020808023a0101010801080808,
    0x12120808011608160203080808120202010802090000000000000f0f030f09220000030f0f0f030309220309,
    0x30300001d1d1d1d0b0b000000000b1e030903090202030903030303093e09090309122e122e121200000000,
    0x20202020a0a030303030b0b021502020209021502020505151515152f2f000000000b1e0303030303030303,
    0x303000e000e0202000500000002000300000003050500050000000e000e000002020202000b02020202030e,
    0x2090203020203030203000309090309]

theorem gamesPlain2775_valid : gamesPlain2775.Valid 111 40 := by decide +kernel

theorem gamesPlain2775_check : gamesPlain2775.check 1122 625 = true := by decide +kernel

/-- **The game at `θ = 14 / 5`**, seven nodes, ratio `18053 / 10000`. -/
def gamesPlain2800 : EstimatesMiddle.Compact where
  n := 7
  s := 0
  t := 6
  lo := [0, 33305, 26893, 40000, 24714, 24665, 27690,
    33305, 0, 12730, 27725, 20715, 20705, 39320,
    26893, 12730, 0, 23890, 16170, 16165, 37165,
    40000, 27725, 23890, 0, 21615, 21630, 37165,
    24714, 20715, 16170, 21615, 0, 24140, 34760,
    24665, 20705, 16165, 21630, 24140, 0, 34900,
    27690, 39320, 37165, 37165, 34760, 34900, 0]
  hi := [0, 93254, 26893, 112000, 24714, 69062, 77532,
    93254, 0, 35644, 77630, 58002, 57974, 110096,
    26893, 35644, 0, 66892, 45276, 45262, 104062,
    112000, 77630, 66892, 0, 60522, 60564, 104062,
    24714, 58002, 45276, 60522, 0, 67592, 97328,
    69062, 57974, 45262, 60564, 67592, 0, 97720,
    77532, 110096, 104062, 104062, 97328, 97720, 0]
  tab := []
  tours := [[0, 4, 3, 5, 2, 1, 6], [0, 5, 2, 1, 4, 3, 6], [0, 4, 1, 5, 3, 2, 6], [0, 4, 2, 5, 3, 1, 6],
    [0, 5, 2, 1, 3, 4, 6], [0, 4, 3, 1, 5, 2, 6], [0, 5, 3, 1, 4, 2, 6],
    [0, 5, 4, 1, 2, 3, 2, 6], [0, 1, 2, 4, 3, 5, 6], [0, 5, 1, 4, 2, 3, 6],
    [0, 4, 1, 2, 5, 3, 6], [0, 1, 2, 5, 3, 4, 6], [0, 4, 3, 2, 5, 1, 6], [0, 4, 2, 5, 1, 3, 6],
    [0, 3, 4, 1, 2, 5, 6], [0, 5, 3, 2, 4, 1, 6], [0, 4, 5, 2, 1, 3, 6], [0, 4, 2, 1, 3, 5, 6],
    [0, 5, 2, 4, 2, 3, 1, 6], [0, 4, 2, 1, 5, 3, 6], [0, 3, 4, 5, 2, 1, 6],
    [0, 4, 1, 5, 2, 3, 6], [0, 3, 4, 1, 5, 2, 6], [0, 5, 4, 3, 1, 2, 6],
    [0, 5, 0, 4, 1, 3, 2, 6], [0, 5, 4, 1, 2, 3, 6], [0, 3, 4, 2, 5, 1, 6],
    [0, 5, 3, 4, 1, 2, 6], [0, 5, 3, 4, 2, 1, 6], [0, 5, 2, 4, 1, 3, 6],
    [0, 5, 1, 4, 1, 3, 2, 6], [0, 3, 5, 2, 1, 4, 6], [0, 5, 2, 1, 2, 3, 4, 6],
    [0, 5, 1, 3, 1, 4, 2, 6], [0, 4, 1, 3, 1, 5, 2, 6], [0, 4, 0, 5, 1, 3, 2, 6],
    [0, 1, 2, 3, 4, 5, 6], [0, 3, 5, 4, 1, 2, 6], [0, 3, 2, 4, 1, 5, 6], [0, 3, 1, 4, 2, 5, 6],
    [0, 5, 2, 3, 2, 4, 1, 6], [0, 3, 2, 5, 1, 4, 6], [0, 2, 5, 1, 4, 3, 6],
    [0, 3, 1, 5, 2, 4, 6], [0, 4, 2, 3, 2, 5, 1, 6], [0, 5, 4, 2, 3, 1, 6],
    [0, 5, 4, 3, 2, 1, 2, 6], [0, 5, 2, 1, 4, 3, 2, 6], [0, 3, 2, 1, 4, 5, 6],
    [0, 2, 1, 4, 5, 3, 6], [0, 3, 1, 2, 5, 4, 6], [0, 1, 2, 5, 4, 3, 6], [0, 2, 1, 4, 3, 5, 6],
    [0, 2, 1, 5, 3, 4, 6], [0, 3, 5, 1, 4, 2, 6], [0, 2, 4, 1, 5, 3, 6], [0, 3, 5, 2, 4, 1, 6],
    [0, 1, 4, 2, 5, 3, 6], [0, 2, 4, 1, 3, 5, 6], [0, 1, 5, 2, 4, 3, 6], [0, 2, 5, 1, 3, 4, 6],
    [0, 4, 0, 5, 2, 3, 1, 6], [0, 5, 4, 1, 3, 2, 6], [0, 5, 3, 2, 1, 4, 1, 6],
    [0, 4, 3, 2, 1, 5, 1, 6]]
  off := [0, 517, 157, 37, 7, 1, 0, 0]
  msk := digits [0x28288883030a112830a18181850c1830311224a98a22449531852c58303095830686142660b0e2c688d63440,
    0x8888301448c18140d408240d81030250a830a18281850c18188442828848b030a08b030a18181850c1818885,
    0xa141448c181850c181850c180c2860c0c0d0a2140d40a188442818884280c48a140c0d0a2240d81228848302,
    0x41042010202080840804041080220402101040808042080220404101040808082080420414300c2860c0c48,
    0x804021082040402101040808022082040404101040808082080420414300820404204041020208100820404,
    0x104080840208012040410104080840208022040410082040420404102020810082040402104011020208084,
    0x4021008408040410802204021004204022040410202081004204024080401102010804408024080801204011,
    0x210202080410202204021020108100410202408020108101040440802408080120401100840804021080120,
    0x202081010408041020240802010810104042040240804011020108082040402104011020208082040404104,
    0x2022040210201081004204022040410202081008204042040410202081008204042040410202081004102021,
    0x120208000010800200000000000000808804200040220208041010808200410202102020810104080410,
    0x2000800000080420000000000000000480220004012020800000880820000000000000000000020,
    0x88042000002202080410008002000000000000000000000000000000000000000000000000000000000008,
    0x800200000020008000008808200000000000000000000000000020008000000808200000000000000,
    0x28022000000a010800000880420000000000,
    0x8002000000a02080000108082000000000000000000000000000000080000108002000000,
    0x2008002000000a01080008048042000000000000002008002000000a0208001004808200,
    0x880820000000000000000480220004002020800000880820000000000000000000000000000000000000000,
    0x48022000000000000002008002000000000000010008082000000000000084028022000400202080210,
    0x108000008804200000000000000000000000000000000000000000000000000000000200800200000020008,
    0x80080420000000000000000280220000000010800000880420000000000000000480220000000,
    0x2008002000000200080000048022000000000000002008002000,
    0x220090000000000000000000000000000000000000020010000000000000000000000000000000000]
  pick := digits [0x70701010b20202f01070e24072e01040e0e0e2001010101010101010b1f010a01010e0e0101010101010101,
    0x10101010a0a010a0a0a01010a1f010a07070707070702250a311b250707191907190a0a2430191901010101,
    0x1010e0e01010101010101010101010101010101010102020101010107070101010101010202020202020002,
    0x10101010e0e01010000000000000000000404040404000404040104040e040401010101010101010b1f010a,
    0x114141414000000140133001410100410101001100432101000000000000000000001000001010001,
    0x6060000001b0b0b001b0808081b000408340b0b0001000000000001000000000101010110100000,
    0x81c0008080800000808001c00000008001c00000000000000000008000000000808001c080b08080b35,
    0xb0b0b0000040b000000000000000000000000,
    0xd0d1d1d011d010127270d1d0202020202020202133702360909090902090909262609090000000000000000,
    0x90f0202091302060000000000001111111106110000111111110303063a030603030303030300000a390338,
    0x2929091503060306020f0606030303032121062103060f280f280f0f000300000f0f13130913131302030909,
    0x30303031a1a1a1a2a3b0c1a0d0d0d0d030d0d0d2b2b0d0d0202020216161616012a16160909151502150101,
    0x10100010101000c15150c0c0205010105050000000000000404040404040000040404040505053c0505,
    0x3120303123d12122d2d00000000171700050005020c0505000003032222052200050c2c0c2c0c0c00000000,
    0x20202020707030303031717181e021e0540181e021e063f23231818073e0000000017170312031200000312,
    0xc0c0c0c00000306030602020306030303030606060603030f0f070f0202020202021223020202021818,
    0x50005020200050000030305050505]

theorem gamesPlain2800_valid : gamesPlain2800.Valid 14 5 := by decide +kernel

theorem gamesPlain2800_check : gamesPlain2800.check 18053 10000 = true := by decide +kernel

/-- **The game at `θ = 57 / 20`**, seven nodes, ratio `18207 / 10000`. -/
def gamesPlain2850 : EstimatesMiddle.Compact where
  n := 7
  s := 0
  t := 6
  lo := [0, 165300, 132824, 200000, 121241, 120417, 133300,
    165300, 0, 63020, 128160, 100400, 100260, 190720,
    132824, 63020, 0, 116780, 80040, 79840, 179900,
    200000, 128160, 116780, 0, 104720, 105280, 179900,
    121241, 100400, 80040, 104720, 0, 84260, 167300,
    120417, 100260, 79840, 105280, 84260, 0, 168420,
    133300, 190720, 179900, 179900, 167300, 168420, 0]
  hi := [0, 471105, 132824, 570000, 121241, 120417, 379905,
    471105, 0, 179607, 365256, 286140, 285741, 543552,
    132824, 179607, 0, 332823, 228114, 227544, 512715,
    570000, 365256, 332823, 0, 298452, 300048, 512715,
    121241, 286140, 228114, 298452, 0, 240141, 476805,
    120417, 285741, 227544, 300048, 240141, 0, 479997,
    379905, 543552, 512715, 512715, 476805, 479997, 0]
  tab := []
  tours := [[0, 4, 3, 5, 2, 1, 6], [0, 5, 2, 1, 4, 3, 6], [0, 5, 3, 1, 4, 2, 6], [0, 5, 1, 4, 3, 2, 6],
    [0, 4, 2, 5, 3, 1, 6], [0, 5, 2, 1, 3, 4, 6], [0, 4, 3, 1, 5, 2, 6], [0, 2, 4, 1, 5, 3, 6],
    [0, 2, 1, 4, 3, 5, 6], [0, 3, 5, 4, 1, 2, 6], [0, 4, 1, 2, 5, 3, 6], [0, 4, 2, 5, 1, 3, 6],
    [0, 4, 5, 2, 3, 1, 6], [0, 5, 3, 2, 4, 1, 6], [0, 4, 3, 2, 5, 1, 6], [0, 4, 5, 2, 1, 3, 6],
    [0, 1, 2, 5, 3, 4, 6], [0, 2, 4, 1, 3, 5, 6], [0, 2, 5, 1, 4, 3, 6], [0, 5, 4, 1, 2, 3, 6],
    [0, 1, 2, 4, 3, 5, 6], [0, 3, 4, 1, 2, 5, 6], [0, 5, 4, 3, 2, 1, 2, 6],
    [0, 5, 4, 1, 3, 2, 6], [0, 5, 3, 4, 2, 1, 6], [0, 3, 5, 1, 4, 2, 6], [0, 5, 4, 2, 3, 1, 6],
    [0, 5, 2, 1, 2, 3, 4, 6], [0, 3, 4, 5, 2, 1, 6], [0, 5, 2, 4, 1, 3, 6],
    [0, 5, 2, 4, 2, 3, 1, 6], [0, 5, 1, 4, 1, 3, 2, 6], [0, 3, 5, 2, 1, 4, 6],
    [0, 1, 2, 3, 4, 5, 6], [0, 5, 1, 3, 1, 4, 2, 6], [0, 2, 5, 1, 3, 4, 6],
    [0, 3, 4, 2, 5, 1, 6], [0, 4, 1, 3, 1, 5, 2, 6], [0, 5, 3, 4, 1, 2, 6],
    [0, 3, 2, 4, 1, 5, 6], [0, 4, 2, 1, 3, 5, 6], [0, 4, 2, 1, 5, 3, 6],
    [0, 5, 2, 3, 2, 4, 1, 6], [0, 3, 2, 5, 1, 4, 6], [0, 4, 2, 3, 2, 5, 1, 6],
    [0, 5, 3, 4, 3, 2, 1, 6], [0, 5, 4, 3, 2, 1, 6], [0, 4, 5, 1, 3, 2, 6],
    [0, 5, 2, 1, 4, 3, 2, 6], [0, 3, 2, 1, 4, 5, 6], [0, 2, 1, 4, 5, 3, 6],
    [0, 3, 1, 2, 5, 4, 6], [0, 1, 2, 5, 4, 3, 6], [0, 2, 1, 5, 3, 4, 6], [0, 5, 1, 4, 2, 3, 6],
    [0, 3, 1, 4, 2, 5, 6], [0, 3, 5, 2, 4, 1, 6], [0, 1, 4, 2, 5, 3, 6], [0, 4, 1, 5, 2, 3, 6],
    [0, 3, 4, 1, 5, 2, 6], [0, 3, 1, 5, 2, 4, 6], [0, 1, 5, 2, 4, 3, 6],
    [0, 5, 3, 2, 1, 4, 1, 6]]
  off := [0, 517, 157, 37, 7, 1, 0, 0]
  msk := digits [0x28288893030a112830a18181850c1830311224a98a22449531852c58303095830686142660b0e2c688d63440,
    0x8889301448c18140d408240d81030250a830a18281850c18188442828848b030a08b030a18181850c1818885,
    0xa141448c181850c181850c180c2860c0c0d0a2140d40a188442818885280c48a140c0d0a2240d81228848302,
    0x41042010202080840804041092260402101040808042080220404101040808082080420414300c2860c0c48,
    0x804021082040402101040808022082040404101040808082080420414300820404204041020208100820404,
    0x104080840208012060410104080840208022040410082040420404102020810082040402104011020208084,
    0x4021008408040410922604021004204022040410202081004204024080401102012804408024080801204013,
    0x2250202080410202204021020108100410202408020108101040440802400880120401100840804021080120,
    0x202081010408041020340802010810104042040240084011020108082040102104011020208082040404105,
    0x2022040210201081004204022040410202081008204042040410202081008204042040410202081004102021,
    0x120008000010800200000000000000808804200040220208041010808200410202102020810104080410,
    0x2000800000080420000000000000000480220004002000800000880820000000000000000000020,
    0x88042000402202080410008002000000000000000000000000000000000000000000000000000000000008,
    0x800200000020008000008808200000000000000000000000000020008000000808200000000000000,
    0x28022000000a010800000880420000000000,
    0x8042000400a02080000108082000000000000000000000000000000080000108002000000,
    0x2008002000000a01080000008002000000000000002008002000000a0208000004808200,
    0x880820000000000000000480220004002000800000880820000000000000000000000000000000000000000,
    0x48022000000000000002008002000000000000010008082000000000000000028022000000002080000,
    0x80000088042000000000000000000000000000000000000000000000000000000002008002000000a0008,
    0x80080420000000000000800280220000002010800000880420000000000000000480220002002,
    0x2008002000100a00880000048022000000000000002008002000,
    0x220090000000000000000000000000000000000000020010000000000000000000000000000000000]
  pick := digits [0x30301011b1b1b3001160821211601050815151b01010101010101011020010a010108150101010101010101,
    0x10101010a0a010a0a0a01010a20010a09090909090909090a3209090101091313130a0a2131131301010101,
    0x101081501010101010101010101010101010101010102020101010113130101010101010202020203030003,
    0x10101010815010100000000000000000505050505050005050501050515050501010101010101011020010a,
    0xf0c0c0c0c1c1c001c0134001c0f0f050f0f0f010f05330f0f00000000000000000001000001010001,
    0x202000100261010000908080826000508080810000100000000000100000000010101010f0f0000,
    0x141800140814000008140018000000140018000000000000000000080000000008140018000008141035,
    0x1800000000000000000010101000000510000000000000000000000000,
    0xb0b1d1d011d070a11370b1d0303030319191919070702190107070707070707272707360000000000000000,
    0x70d020207070202000400000000111111280211000011111128020202110202040404040404040407390438,
    0x2b2b123a02020202030d0202020202042222022202020d2a0d2a0d0d000400000d0d07070729072902040707,
    0x40404042424010b123d0e240b0b0b0b040b0b0b233c0b0b03030303030303030112033b0101121201120101,
    0x10100010101000001120e0e030301120306000000000000050505050623000005050505060606230606,
    0x40c04041e0c1e1a1a1a002d002d161600060006030e0606000604042525062506060e2c0e2c0e0e00000000,
    0x3030303090c040404040c0c171f031f062e171f031f023e2f2f17171717000000001616041e040c002e041e,
    0xe0e0e0e00000202020203030202020202020202020202020d0d0d0d0909030302031a1a030302030c0c,
    0x60006030300060000040406060606]

theorem gamesPlain2850_valid : gamesPlain2850.Valid 57 20 := by decide +kernel

theorem gamesPlain2850_check : gamesPlain2850.check 18207 10000 = true := by decide +kernel

/-- **The game at `θ = 29 / 10`**, seven nodes, ratio `3673 / 2000`. -/
def gamesPlain2900 : EstimatesMiddle.Compact where
  n := 7
  s := 0
  t := 6
  lo := [0, 165080, 139332, 200000, 121700, 122764, 131110,
    165080, 0, 62190, 125670, 98890, 99070, 184840,
    139332, 62190, 0, 117010, 81460, 81710, 176180,
    200000, 125670, 117010, 0, 103090, 102370, 171600,
    121700, 98890, 81460, 103090, 0, 82300, 162630,
    122764, 99070, 81710, 102370, 82300, 0, 162800,
    131110, 184840, 176180, 171600, 162630, 162800, 0]
  hi := [0, 478732, 139332, 200000, 121700, 122764, 380219,
    478732, 0, 180351, 364443, 286781, 287303, 536036,
    139332, 180351, 0, 339329, 236234, 236959, 510922,
    200000, 364443, 339329, 0, 298961, 296873, 497640,
    121700, 286781, 236234, 298961, 0, 238670, 471627,
    122764, 287303, 236959, 296873, 238670, 0, 472120,
    380219, 536036, 510922, 497640, 471627, 472120, 0]
  tab := []
  tours := [[0, 5, 3, 4, 2, 1, 6], [0, 4, 1, 2, 5, 3, 6], [0, 4, 2, 1, 5, 3, 6], [0, 5, 2, 4, 3, 1, 6],
    [0, 5, 1, 4, 3, 2, 6], [0, 5, 3, 1, 4, 2, 6], [0, 1, 2, 5, 3, 4, 6], [0, 1, 2, 4, 3, 5, 6],
    [0, 4, 3, 1, 5, 2, 6], [0, 5, 4, 3, 2, 1, 2, 6], [0, 2, 5, 1, 4, 3, 6],
    [0, 5, 4, 2, 3, 1, 6], [0, 5, 3, 2, 4, 1, 6], [0, 5, 2, 1, 3, 4, 6], [0, 4, 2, 1, 3, 5, 6],
    [0, 5, 2, 4, 1, 3, 6], [0, 4, 3, 2, 5, 1, 6], [0, 5, 4, 1, 3, 2, 6], [0, 3, 5, 4, 1, 2, 6],
    [0, 4, 1, 5, 2, 3, 6], [0, 2, 4, 1, 5, 3, 6], [0, 2, 1, 4, 5, 3, 6], [0, 5, 4, 2, 1, 3, 6],
    [0, 3, 5, 4, 2, 1, 6], [0, 3, 4, 1, 2, 5, 6], [0, 3, 5, 1, 2, 4, 6], [0, 4, 3, 5, 2, 1, 6],
    [0, 3, 5, 1, 4, 2, 6], [0, 3, 5, 2, 4, 1, 6], [0, 4, 2, 5, 1, 3, 6],
    [0, 5, 2, 1, 2, 3, 4, 6], [0, 4, 2, 5, 2, 3, 1, 6], [0, 4, 1, 5, 1, 3, 2, 6],
    [0, 5, 2, 1, 4, 3, 6], [0, 1, 2, 3, 4, 5, 6], [0, 1, 2, 4, 5, 3, 6], [0, 2, 4, 1, 3, 5, 6],
    [0, 5, 2, 3, 2, 4, 1, 6], [0, 5, 1, 3, 1, 4, 2, 6], [0, 2, 5, 1, 3, 4, 6],
    [0, 4, 2, 3, 2, 5, 1, 6], [0, 4, 1, 3, 1, 5, 2, 6], [0, 3, 5, 2, 1, 4, 6],
    [0, 5, 4, 1, 2, 3, 6], [0, 5, 1, 2, 4, 3, 6], [0, 3, 4, 2, 1, 5, 6], [0, 2, 1, 3, 4, 5, 6],
    [0, 5, 3, 4, 1, 2, 6], [0, 3, 2, 4, 1, 5, 6], [0, 3, 2, 5, 1, 4, 6],
    [0, 4, 3, 5, 3, 1, 2, 6], [0, 4, 5, 3, 1, 2, 6], [0, 5, 4, 3, 2, 1, 6],
    [0, 4, 5, 1, 3, 2, 6], [0, 5, 2, 1, 4, 3, 2, 6], [0, 3, 2, 1, 4, 5, 6],
    [0, 5, 1, 2, 4, 3, 4, 6], [0, 5, 4, 3, 4, 2, 1, 6], [0, 4, 3, 1, 2, 5, 6],
    [0, 3, 1, 2, 4, 5, 6], [0, 2, 1, 4, 3, 5, 6], [0, 5, 1, 4, 2, 3, 6], [0, 4, 1, 5, 3, 2, 6],
    [0, 3, 1, 4, 2, 5, 6], [0, 1, 4, 2, 5, 3, 6], [0, 5, 2, 4, 1, 3, 1, 6],
    [0, 5, 1, 4, 2, 3, 2, 6], [0, 3, 4, 1, 5, 2, 6], [0, 3, 1, 5, 2, 4, 6],
    [0, 3, 4, 2, 5, 1, 6], [0, 1, 5, 2, 4, 3, 6], [0, 4, 2, 5, 1, 3, 1, 6],
    [0, 4, 1, 5, 2, 3, 2, 6], [0, 4, 5, 2, 3, 1, 6], [0, 5, 3, 1, 4, 1, 2, 6],
    [0, 4, 3, 1, 5, 1, 2, 6]]
  off := [0, 517, 157, 37, 7, 1, 0, 0]
  msk := digits [0x28288893030a112830a18181850c1830311224a98a22449531852c583030a12b0586142660b0e2c688da3440,
    0x8889301448c18140d408240d81030250a830a18281850c1818844a828848b030250a830a18181850c1818885,
    0xa141448c181850c181850c180c2860c0c0d0a2140d40a188442818884280c48a140c0d0a2240d81228848302,
    0x41042010202080840804041092260402101040808042080220404101040808082080420414300c2860c0c48,
    0x80402108a160402101040808402080120404101040808082080420414300820404204041020208100820404,
    0x104080840208012060410104080840208022040410082040420404102020810082040402104204020208084,
    0x4021008408040410922604021004204022040410202081004204034080401102012804408034080801204013,
    0x210202080410202204021020108100410202408820108101040440802408080120401100840804021080120,
    0x202081010408041020240882010810104042040240804011020108082040402104011020208082040404104,
    0x2022040210201081004204022040410202081008204042040410202081008204042040410202081004102021,
    0x120008000010808200000000000000808804200040220208041010808200410202102020810104080410,
    0x2000800000080420000000000000000480220004002000800000880820000000000000000000020,
    0x8088042000402202080410008002000000000000000000000000000000000000000000000000000000000008,
    0x28022000400200080000088082000000000000000008002000000a0208000010808200000000000000,
    0x80020000002000800000880420000000000,
    0x8042000400a02080000108082000000000000000000000000000000080000108002000000,
    0x8002000000a01080000008002000000000000000008002000000a0208000000008200,
    0x880820000000000000000480220004002000800000880820000000000000000000000000000000000000000,
    0x48022000000000000002008002000000000000010048082000000000000000028022000000002080000,
    0x1080000088042000000000000000000000000000000000000000000000000000000002008002000000a0008,
    0x80480420000000000000000280220000000010800000880420000000000000000480220000000,
    0x2008002000000a00080000048022000000000000002008002000,
    0x220090000000000000000000000000000000000000020010000000000000000000000000000000000]
  pick := digits [0x40404041e1e1e3604091822220906061818061e0101010101210101062a0101010118180121010101010101,
    0x10101010101010101010101012a010109090912121212120115121201011515151501012237152b04040404,
    0x202072d022c02020202020201010101010101010101010101010101152b0101010109090101010109090104,
    0x162302160e3b1616000000000000003a000e002e0000072e00390d0d072d0d3802020202022c020219190202,
    0x160000000000000000000200000202000202020202191902020b170b17171700170223001702021623,
    0x50001002f060600120707072f0106073c0606000200000000000200000000020202020f160000,
    0x70700070707000007070000000000000000000000000000000000070000000007070000000007070619,
    0x12000000000000000000000000060600060606001a0606001a000006061a1a00000000,
    0xf0f0f0f010f0101243f0f0f040404041b1b1b3e02141b1b01021414021402023030133d0000000000000000,
    0xc0c0405011405050000000000000e240e0e050e00000e0e0e0e05050e240505030303031c1c1c1c01400c1c,
    0x3131131300050005044205050005034126260526050525250c250c0c00000000000c021400020214000b0214,
    0x3030303030303030a4603450f0f1d1d021d0a1d27440f1d04040404040404040a0a04431313131304130a0a,
    0x10100a0a01210a0a03030a0a0a1004040a0a04080003000000000d270d0d080d00030d0d0d0d030803270308,
    0x30b00331f491f0b0b0b00320032090903080308044808080308034729290829080828281028101000030003,
    0x4040404090b030303030b0b11201120344b11201120334a353511111111000000000909031f030b1a34031f,
    0x30310101010090900050005040c0005000003030505050500000c0c0c0c0000040404040b0b040404041111,
    0x3080308041003080303030308080808]

theorem gamesPlain2900_valid : gamesPlain2900.Valid 29 10 := by decide +kernel

theorem gamesPlain2900_check : gamesPlain2900.check 3673 2000 = true := by decide +kernel

/-- **The game at `θ = 59 / 20`**, seven nodes, ratio `9257 / 5000`. -/
def gamesPlain2950 : EstimatesMiddle.Compact where
  n := 7
  s := 0
  t := 6
  lo := [0, 163718, 146220, 200000, 121080, 121322, 130280,
    163718, 0, 61020, 123180, 96540, 96580, 178400,
    146220, 61020, 0, 117360, 83440, 83500, 172580,
    200000, 123180, 117360, 0, 100080, 99920, 162900,
    121080, 96540, 83440, 100080, 0, 81700, 157020,
    121322, 96580, 83500, 99920, 81700, 0, 157060,
    130280, 178400, 172580, 162900, 157020, 157060, 0]
  hi := [0, 163718, 431349, 200000, 357186, 121322, 384326,
    163718, 0, 180009, 363381, 284793, 284911, 526280,
    431349, 180009, 0, 346212, 246148, 246325, 509111,
    200000, 363381, 346212, 0, 295236, 294764, 480555,
    357186, 284793, 246148, 295236, 0, 241015, 463209,
    121322, 284911, 246325, 294764, 241015, 0, 463327,
    384326, 526280, 509111, 480555, 463209, 463327, 0]
  tab := []
  tours := [[0, 5, 3, 4, 2, 1, 6], [0, 5, 2, 1, 4, 3, 6], [0, 4, 2, 1, 5, 3, 6],
    [0, 5, 4, 1, 2, 3, 2, 6], [0, 5, 2, 4, 3, 1, 6], [0, 5, 1, 3, 1, 4, 2, 6],
    [0, 1, 2, 4, 3, 5, 6], [0, 1, 2, 5, 3, 4, 6], [0, 4, 1, 5, 3, 2, 6], [0, 4, 3, 1, 5, 2, 6],
    [0, 4, 1, 2, 5, 3, 6], [0, 4, 2, 5, 1, 3, 6], [0, 4, 2, 3, 5, 1, 6], [0, 5, 2, 1, 3, 4, 6],
    [0, 4, 2, 1, 3, 5, 6], [0, 5, 4, 3, 2, 1, 6], [0, 5, 3, 4, 1, 2, 6], [0, 2, 4, 1, 5, 3, 6],
    [0, 1, 5, 2, 4, 3, 6], [0, 2, 1, 4, 5, 3, 6], [0, 3, 5, 4, 2, 1, 6], [0, 3, 5, 2, 4, 1, 6],
    [0, 5, 4, 2, 1, 3, 6], [0, 4, 2, 5, 2, 3, 1, 6], [0, 4, 1, 5, 1, 3, 2, 6],
    [0, 3, 4, 1, 2, 5, 6], [0, 3, 5, 1, 2, 4, 6], [0, 4, 3, 5, 2, 1, 6], [0, 5, 2, 4, 1, 3, 6],
    [0, 5, 3, 1, 4, 2, 6], [0, 5, 2, 1, 2, 3, 4, 6], [0, 5, 2, 3, 2, 4, 1, 6],
    [0, 3, 4, 1, 5, 2, 6], [0, 4, 3, 2, 5, 1, 6], [0, 4, 3, 5, 3, 1, 2, 6],
    [0, 5, 4, 2, 3, 1, 6], [0, 1, 2, 3, 4, 5, 6], [0, 1, 2, 4, 5, 3, 6], [0, 5, 1, 4, 2, 3, 6],
    [0, 2, 4, 1, 3, 5, 6], [0, 2, 5, 1, 4, 3, 6], [0, 2, 5, 1, 3, 4, 6],
    [0, 4, 2, 3, 2, 5, 1, 6], [0, 4, 1, 3, 1, 5, 2, 6], [0, 5, 4, 1, 3, 2, 6],
    [0, 3, 5, 2, 1, 4, 6], [0, 3, 5, 4, 1, 2, 6], [0, 5, 1, 2, 4, 3, 6], [0, 3, 4, 2, 1, 5, 6],
    [0, 2, 1, 3, 4, 5, 6], [0, 3, 2, 4, 1, 5, 6], [0, 3, 5, 1, 4, 2, 6], [0, 5, 3, 2, 4, 1, 6],
    [0, 3, 2, 5, 1, 4, 6], [0, 3, 4, 2, 5, 1, 6], [0, 4, 5, 1, 3, 2, 6],
    [0, 5, 2, 1, 4, 3, 2, 6], [0, 5, 4, 1, 2, 3, 6], [0, 3, 2, 1, 4, 5, 6],
    [0, 5, 1, 2, 4, 3, 4, 6], [0, 5, 4, 3, 4, 2, 1, 6], [0, 3, 1, 2, 4, 5, 6],
    [0, 2, 1, 4, 3, 5, 6], [0, 3, 1, 4, 2, 5, 6], [0, 1, 4, 2, 5, 3, 6], [0, 4, 2, 5, 3, 1, 6],
    [0, 5, 2, 4, 1, 3, 1, 6], [0, 5, 1, 4, 2, 3, 2, 6], [0, 4, 1, 5, 2, 3, 6],
    [0, 3, 1, 5, 2, 4, 6], [0, 4, 2, 5, 1, 3, 1, 6], [0, 4, 1, 5, 2, 3, 2, 6],
    [0, 4, 5, 2, 3, 1, 6], [0, 4, 5, 3, 1, 2, 6], [0, 5, 3, 1, 4, 1, 2, 6],
    [0, 4, 3, 1, 5, 1, 2, 6]]
  off := [0, 517, 157, 37, 7, 1, 0, 0]
  msk := digits [0x28288893030a112830a18181850c1830310a24a98a22449531852c583030a12b0586142660b0e2c688da3440,
    0x8889301448c18140d408240d81030250a830a18281850c1818844a828848b030250a830a18181850c1818885,
    0xa141448c181850c181850c180c2860c0c0d0a2140d40a188442818885280c48a140c0d0a2240d81228848302,
    0x41042010202080840804041092260402101040808042080220404101040808082080420414300c2860c0c48,
    0x80402108a160402101040808402080120404101040808082080420414300820404204041020208100820404,
    0x104080840208012060410104080840208022040410082040420404102020810082040402104204020208084,
    0x4021008408040410922604021004204022040410202081004204034080401102102804408034080801204013,
    0x2250202080410202204021020108100410202408820108101040440802408080120401100840804021080120,
    0x202081010408041020242080810810104042040240804011020108082040402104015020208082040204105,
    0x2022040210201081004204022040410202081008204042040410202081008204042040410202081004102021,
    0x120008000010808200000000000000808804200040220208041010808200410202102020810104080410,
    0x2000800000080420000000000000000480220004002000800000880820000000000000000000020,
    0x8088042000402202080410008002000000000000000000000000000000000000000000000000000000000008,
    0x28022000400200080000088082000000000000008008002000000a0208000010808200000000000000,
    0x80020000002000800000880420000000000,
    0x8042000000a00080000108082000000000000000000000000000000080000108002000000,
    0x8002000000a01080000008002000000000000000008002000000a0208000000008200,
    0x880820000000000000000480220004002000800000880820000000000000000000000000000000000000000,
    0x48022000000000000002008012000000000000010048082000000000000000028022000000002080000,
    0x80000088042000000000000000000000000000000000000000000000000000000002008002000000a0008,
    0x80480420000000000000000280220000002010800000880420000000000001040480220002012,
    0x82028002002100a00880004048022000000000000002008012000,
    0x220090000000000000000000000000000000000000020010000000000000000000000000000000000]
  pick := digits [0x30301011e1e1e3801031924240301071919011e0101010101010101072d0a0a010119190101010101010101,
    0x10101010a0a010a0a0a01010a2d010a030303030303032e0a13102e0101131313130a13243a133901010101,
    0x2020630022f0202020202020101010101010101010102020101010103030101010101010303030310100103,
    0x162502160e3d16160000000000000000000e003100000631003c0d0d06300d3b02020202022f02021a1a0202,
    0x1600000000000000000002000002020002020202021a1a020214141414141400140225001402021625,
    0x100001001007070010060610100107063e07070002000100000002000100000202020213160000,
    0x6060006060600000606000000000000000000000000000000000006000000000606000000000606071a,
    0x10000000000000000000000000070700070707001b0707001b0000001b1b1b00000000,
    0xb0b1c1c041c0a0a273f1c1c0808080808080808021133330102111102110202323226260000000000000000,
    0xc0c05050211051d0000000000150e270e0e060e00000e0e0e0e151d0e27151d04040404151515410a401515,
    0x35352644000500050343050500050442050505051d1d1f1f1f1f343400000000000c021100021111000c0211,
    0x404040404040404121236360b0b0b0b020b0b0b29450b0b0808080820200101012820200101012801280101,
    0xf12120112121201011212042104050b0b09090101000100040d290d0d070d00010d0d0d0d040904290409,
    0x4170049174817232323002200220f0f0509040903470509050504462b2b092b09092a2a0c2a212100000000,
    0x30803080303040404040f23181808180f4b18180818104a37372c03032c002200220f0f041704170f0f0417,
    0x4040c0c0c0c0f0f00050005030c000500000404050505050000030303030000030303030c0c03030303032c,
    0x4090405032105090405040409090509]

theorem gamesPlain2950_valid : gamesPlain2950.Valid 59 20 := by decide +kernel

theorem gamesPlain2950_check : gamesPlain2950.check 9257 5000 = true := by decide +kernel

/-- **The game at `θ = 3`**, seven nodes, ratio `9331 / 5000`. -/
def gamesPlain3000 : EstimatesMiddle.Compact where
  n := 7
  s := 0
  t := 6
  lo := [0, 8170, 7663, 10000, 6162, 6127, 7843,
    8170, 0, 3007, 6116, 4774, 4766, 8638,
    7663, 3007, 0, 5888, 4258, 4254, 8470,
    10000, 6116, 5888, 0, 4890, 4900, 7746,
    6162, 4774, 4258, 4890, 0, 5440, 7654,
    6127, 4766, 4254, 4900, 5440, 0, 7645,
    7843, 8638, 8470, 7746, 7654, 7645, 0]
  hi := [0, 8170, 22989, 10000, 18486, 6127, 23529,
    8170, 0, 9021, 18348, 14322, 14298, 25914,
    22989, 9021, 0, 17664, 12774, 12762, 25410,
    10000, 18348, 17664, 0, 14670, 14700, 23238,
    18486, 14322, 12774, 14670, 0, 16320, 22962,
    6127, 14298, 12762, 14700, 16320, 0, 22935,
    23529, 25914, 25410, 23238, 22962, 22935, 0]
  tab := []
  tours := [[0, 4, 3, 5, 2, 1, 6], [0, 5, 1, 2, 4, 3, 6], [0, 5, 2, 1, 4, 3, 6], [0, 4, 2, 5, 3, 1, 6],
    [0, 5, 1, 4, 3, 2, 6], [0, 5, 3, 1, 4, 2, 6], [0, 1, 2, 4, 3, 5, 6], [0, 5, 2, 1, 3, 4, 6],
    [0, 5, 1, 2, 3, 4, 6], [0, 2, 4, 1, 5, 3, 6], [0, 4, 3, 1, 5, 2, 6], [0, 4, 2, 5, 1, 3, 6],
    [0, 5, 3, 4, 1, 2, 6], [0, 4, 5, 2, 1, 3, 6], [0, 4, 5, 1, 2, 3, 6], [0, 4, 3, 2, 5, 1, 6],
    [0, 1, 2, 5, 3, 4, 6], [0, 5, 3, 2, 4, 1, 6], [0, 2, 5, 1, 4, 3, 6], [0, 3, 4, 5, 1, 2, 6],
    [0, 4, 2, 1, 3, 5, 6], [0, 5, 4, 3, 1, 2, 6], [0, 5, 1, 4, 2, 3, 2, 6],
    [0, 3, 4, 5, 2, 1, 6], [0, 4, 0, 5, 2, 1, 3, 6], [0, 3, 4, 1, 2, 5, 6],
    [0, 1, 4, 2, 5, 3, 6], [0, 3, 4, 2, 5, 1, 6], [0, 5, 3, 4, 2, 1, 6],
    [0, 5, 2, 3, 2, 4, 1, 6], [0, 5, 2, 4, 2, 3, 1, 6], [0, 5, 1, 4, 1, 3, 2, 6],
    [0, 3, 4, 2, 1, 5, 6], [0, 3, 5, 1, 2, 4, 6], [0, 2, 4, 1, 3, 5, 6],
    [0, 5, 1, 3, 1, 4, 2, 6], [0, 4, 2, 3, 2, 5, 1, 6], [0, 4, 1, 3, 1, 5, 2, 6],
    [0, 5, 4, 1, 3, 2, 6], [0, 4, 2, 1, 5, 3, 6], [0, 4, 5, 1, 2, 3, 2, 6],
    [0, 4, 3, 5, 1, 2, 6], [0, 4, 1, 2, 5, 3, 6], [0, 4, 5, 2, 1, 3, 1, 6],
    [0, 5, 1, 4, 2, 3, 6], [0, 3, 2, 4, 1, 5, 6], [0, 3, 5, 1, 4, 2, 6], [0, 5, 2, 4, 1, 3, 6],
    [0, 3, 5, 2, 4, 1, 6], [0, 4, 1, 5, 2, 3, 6], [0, 3, 2, 5, 1, 4, 6], [0, 3, 4, 1, 5, 2, 6],
    [0, 3, 1, 5, 2, 4, 6], [0, 1, 5, 2, 4, 3, 6], [0, 5, 2, 1, 4, 1, 3, 6],
    [0, 5, 4, 2, 3, 1, 6], [0, 3, 2, 1, 5, 4, 6], [0, 2, 1, 5, 4, 3, 6], [0, 3, 5, 2, 1, 4, 6],
    [0, 3, 1, 2, 5, 4, 6], [0, 1, 2, 5, 4, 3, 6], [0, 2, 1, 4, 3, 5, 6], [0, 4, 1, 5, 3, 2, 6],
    [0, 3, 1, 4, 2, 5, 6], [0, 5, 2, 4, 1, 6, 3, 6], [0, 5, 2, 4, 1, 3, 1, 6],
    [0, 4, 2, 5, 1, 6, 3, 6], [0, 4, 2, 5, 1, 3, 1, 6], [0, 4, 1, 5, 2, 3, 2, 6],
    [0, 4, 5, 1, 3, 2, 6], [0, 4, 1, 3, 5, 2, 6], [0, 4, 2, 3, 5, 1, 6]]
  off := [0, 517, 157, 37, 7, 1, 0, 0]
  msk := digits [0x28288893030a093030a18181850c18303110a4a98a22449531852c58303095830686133060d0e2c688d62c40,
    0x8889301448c18140d408240d81030250a830a18281850c18188442828848b030a08b030a18181850c1818884,
    0xa141448c181850c181850c180c2860c0c0d0a2148442a18844a818885280c48a140c0d0a2240d81228848b02,
    0x41040210202080840804041082020402101040808042082040404101040808082080420414300c2860c0c48,
    0x804021082040402101040808022082040404101040808082080420414300820404204041020208100820404,
    0x104080840208012040410104080840208022040410082040420404102020810082040402104011020208084,
    0x4021008408040410922604021004204022040410202081004204034080401102010804408034080801204011,
    0x225020208041020220402102010810041020240882010810104044080240808012040110084080402108a120,
    0x202081010408041020240882010810104042040202884015021020082040402104a11010208082040404105,
    0x2022040210201081004204022040410202081008204042040410202081008204042040410202081004102021,
    0x20008000000808200000000000000808804200040220208041000808200410202102020810104080410,
    0x220002012010800000880420000000000000000080000000002000800000080820000000000000000000000,
    0x8088042000402202080410008002000000000000000000000000000000000000000000000000000000000048,
    0x800200000020008000008808200000000000000000000000000020008000000808200000000000000,
    0x28022000000a010800000880420000000000,
    0x8008002000000a02080000108082000000000000000000000000000000080000108002000000,
    0x8012000200a01080008048042000000000000000008012000400a0208001004808200,
    0x880820000000000000000480220004002000800000880820000000000000000000000000000000000000000,
    0x48022000000000000002008002000000000000010048082000000000000000028022000400202080000,
    0x1080000088042000000000000000000000000000000000000000000000000000000002008002000000a0008,
    0x201080000008002000000000000004028022000000a010802080880420000000000000040480220002012,
    0x2008002000000a00080000048022000000000020002028002000,
    0x20010000000000000000000000000000000000000000000000000000000000000000000000000000]
  pick := digits [0x404010108080808080808080808010808200808010101010101010121210127010106200101010101010101,
    0x13913130e0e0e0e0e0e010e08380e0e010101010c0c01010101010101010101010101010120010101010101,
    0x20219190202020202020202010101010101010101010101010101010e0e0129010101011328132813131313,
    0x2020202191902020000000000000000070707070707000707070207071907070202020202020202103a2a2a,
    0xd172b172b17170017023c00170d0d0d0d0d0d020d073b0d0d00000000000000000002000002020002,
    0x5050002000c0c0c020c06060c0c0007063d1010000200010000000200010000020202020d0d0000,
    0x6060606060600000606001c00000606001c00000000000000000006000000000606001c010806061021,
    0xc00000000001c00000000000010100010001000000710000000000000000000000000,
    0x1021a1a02400b1a223f2f2f040404161616163e09092e2e01010909010909092d2d2c2c0000000000000000,
    0x91104050909050503030003000314221414051400031414141403050322030503030303030303031a1a3030,
    0x323231310505050504160505050503412323052305051d1d111d111100030003111109090127090903030909,
    0x30303031b1b1b0f01351b1b010101350142070734340b0b0404041604040404021233330102011201120202,
    0xf0f021200021212000f0212120f04040212040a183602180b1801010b0b0b0b0236181801180b0b0b0b0b0b,
    0x30303031e1e1e1e3737000000001515000a000a04440a0a000a034325250a250a0a24240f240f0f00000000,
    0x40404041515030303031515041f04040429041f0404050c1f451f2626260000000015150303030300000303,
    0xf0f000f0000030503050404030501030303050505050303111100110c0c040404041647040404041d46,
    0xa000a0004000a000003030a0a000a]

theorem gamesPlain3000_valid : gamesPlain3000.Valid 3 1 := by decide +kernel

theorem gamesPlain3000_check : gamesPlain3000.check 9331 5000 = true := by decide +kernel

/-- **The game at `θ = 61 / 20`**, seven nodes, ratio `939 / 500`. -/
def gamesPlain3050 : EstimatesMiddle.Compact where
  n := 7
  s := 0
  t := 6
  lo := [0, 163217, 161418, 200000, 121620, 123511, 155020,
    163217, 0, 59120, 119080, 93380, 93820, 167240,
    161418, 59120, 0, 118500, 86940, 87020, 166580,
    200000, 119080, 118500, 0, 96740, 95860, 146880,
    121620, 93380, 86940, 96740, 0, 78540, 151740,
    123511, 93820, 87020, 95860, 78540, 0, 150660,
    155020, 167240, 166580, 146880, 151740, 150660, 0]
  hi := [0, 163217, 161418, 200000, 370941, 123511, 472811,
    163217, 0, 180316, 363194, 284809, 286151, 510082,
    161418, 180316, 0, 361425, 265167, 265411, 508069,
    200000, 363194, 361425, 0, 295057, 292373, 447984,
    370941, 284809, 265167, 295057, 0, 239547, 462807,
    123511, 286151, 265411, 292373, 239547, 0, 459513,
    472811, 510082, 508069, 447984, 462807, 459513, 0]
  tab := []
  tours := [[0, 5, 3, 4, 2, 1, 6], [0, 5, 2, 1, 4, 3, 6], [0, 5, 4, 1, 2, 3, 2, 6],
    [0, 4, 2, 1, 5, 3, 6], [0, 5, 2, 4, 3, 1, 6], [0, 4, 1, 3, 1, 5, 2, 6],
    [0, 5, 3, 4, 1, 2, 6], [0, 4, 2, 1, 3, 5, 6], [0, 5, 4, 2, 1, 3, 1, 6],
    [0, 4, 1, 2, 5, 3, 6], [0, 5, 1, 4, 3, 2, 6], [0, 5, 2, 1, 3, 4, 6], [0, 1, 2, 5, 3, 4, 6],
    [0, 1, 2, 4, 3, 5, 6], [0, 5, 3, 1, 4, 2, 6], [0, 4, 2, 3, 5, 1, 6], [0, 5, 1, 2, 4, 3, 6],
    [0, 5, 4, 3, 2, 1, 6], [0, 2, 4, 1, 5, 3, 6], [0, 2, 5, 1, 4, 3, 6], [0, 1, 2, 3, 4, 5, 6],
    [0, 3, 5, 2, 4, 1, 6], [0, 4, 3, 1, 5, 2, 6], [0, 3, 5, 1, 2, 4, 6], [0, 1, 2, 4, 5, 3, 6],
    [0, 4, 3, 5, 2, 1, 6], [0, 3, 5, 1, 4, 2, 6], [0, 5, 4, 1, 3, 2, 6], [0, 3, 4, 1, 2, 5, 6],
    [0, 2, 1, 4, 5, 3, 6], [0, 5, 1, 4, 2, 3, 6], [0, 1, 4, 2, 5, 3, 6],
    [0, 5, 2, 3, 2, 4, 1, 6], [0, 5, 1, 3, 1, 4, 2, 6], [0, 4, 1, 5, 2, 3, 6],
    [0, 4, 2, 5, 2, 3, 1, 6], [0, 3, 5, 2, 1, 4, 6], [0, 4, 1, 5, 2, 3, 2, 6],
    [0, 4, 2, 5, 1, 3, 1, 6], [0, 1, 5, 2, 4, 3, 6], [0, 4, 3, 2, 5, 1, 6],
    [0, 4, 2, 3, 2, 5, 1, 6], [0, 5, 4, 1, 2, 3, 6], [0, 3, 5, 4, 1, 2, 6],
    [0, 3, 4, 2, 1, 5, 6], [0, 5, 4, 2, 1, 3, 6], [0, 3, 5, 4, 2, 1, 6], [0, 3, 2, 4, 1, 5, 6],
    [0, 5, 2, 4, 1, 3, 6], [0, 3, 1, 4, 2, 5, 6], [0, 5, 3, 2, 4, 1, 6], [0, 3, 2, 5, 1, 4, 6],
    [0, 3, 4, 1, 5, 2, 6], [0, 4, 2, 5, 1, 3, 6], [0, 3, 1, 5, 2, 4, 6], [0, 3, 4, 2, 5, 1, 6],
    [0, 4, 1, 5, 1, 3, 2, 6], [0, 5, 2, 1, 2, 3, 4, 6], [0, 5, 4, 3, 2, 1, 2, 6],
    [0, 3, 2, 1, 4, 5, 6], [0, 5, 4, 1, 2, 6, 3, 6], [0, 5, 1, 2, 1, 3, 4, 6],
    [0, 5, 4, 3, 1, 2, 1, 6], [0, 2, 1, 3, 4, 5, 6], [0, 3, 1, 2, 4, 5, 6],
    [0, 5, 4, 2, 1, 6, 3, 6], [0, 2, 1, 4, 3, 5, 6], [0, 5, 3, 4, 1, 2, 4, 6],
    [0, 5, 1, 4, 2, 6, 3, 6], [0, 4, 1, 5, 3, 2, 6], [0, 4, 2, 5, 3, 1, 6],
    [0, 2, 4, 1, 3, 5, 6], [0, 5, 2, 4, 1, 3, 1, 6], [0, 5, 1, 4, 2, 3, 2, 6],
    [0, 4, 1, 5, 2, 6, 3, 6], [0, 4, 2, 5, 1, 6, 3, 6], [0, 2, 5, 1, 3, 4, 6],
    [0, 5, 4, 2, 3, 1, 6], [0, 4, 5, 1, 3, 2, 6]]
  off := [0, 517, 157, 37, 7, 1, 0, 0]
  msk := digits [0x282888930302912830a18181850c1830311224a98a22449531852c583030a12b0586142660b0e2c688da3440,
    0x8889301448c18140d408240d81030850a830a18281850c1818844a828848b030250a830a18181850c1818885,
    0xa141448c181850c181850c180c2860c0c0d0a2140d42818844a818885280c48a140c0d0a2240d83028848b02,
    0x41042010202080840804041092220402101040808402080220404101040808082080420404100c2860c0c48,
    0x80402108a120502101040808408080120404101040808082080420404100820404204041020208100820404,
    0x104080802808012040410104080840208022040410082040420404102020810082040402104204020208084,
    0x4021008408040410922204021004204022040410202081004204034080401102102804408034080801204011,
    0x221020208041020220402102010810041020240882010810104044080240808012040110084080402108a120,
    0x202081010408041020240882010810104042040240804011020108082040402104a11020208082040404105,
    0x2022040210201081004204022040410202081008204042040410202081008204042040410202081004102021,
    0x120208000010808200000000000000808804200040220208041010808200410202102020810104080410,
    0x2000800000080420000000000000000480220004002020800000880820000000000000080080420,
    0x8088042000402202080410108082000000000000000000000000000000000000000000000000000000000000,
    0x28022000400202080000088082000000000000008008002000000a0208000010808200000000000000,
    0x80000000002000800000880420000000000,
    0xa00080000108082000000000000000000000000000000080000108002000000,
    0x8002000000a01080000008042000000000000000008002000400a0208000004808200,
    0x880820000000000000000480220004002020800000880820000000000000000000000000000000000000000,
    0x48022000000000000002008002000000000000000008082000000000000000028022000400202080000,
    0x1080000088042000000000000000000000000000000000000000000000000000000002008002000000a0008,
    0x80420000000000000000280220002002010800000880420000000000000000480220002002,
    0x2008002000000a00080000048022000000000000002008002000,
    0x20010000000000000000000000000000000000000000000000000000000000000000000000000000]
  pick := digits [0x20206060214021401021414023a010c141c013901010101010101012424090901011c1c0101010101090109,
    0x1090101090901090909010109240109020202020202022b091d062b01011d1d013c091d143b2a2a01010101,
    0x3030d2c10100303030303030101010101010101010102030101010102020101010601020202020206060101,
    0x1841070707402d2d0000000000000000000707070000073f003e0b0b072c0b3d030303031010030317170303,
    0x8000000000000000000030003030300030303030317170303080808080808082e0318002e03181818,
    0x6000100060606000606060606010c1c420c0c0003000100000003000100000303030308080000,
    0xd0d000d0d0d0000070d000000000000000000000000000000000000004300000d0d0000030c0d0d0c17,
    0x6060000000000000000000000000c0c0c0c0c0c00190b0c191900000019001900000000,
    0x1011f1f011f0909313130300a0a0a251a1a1a4503121a1a01031212034403032f2f1e1e0000000000000000,
    0x1e0f0a0e03120e0e000000000015074707070707000007070707060e0707060e0404042615151546091f1515,
    0x33332222000e0008024908210508044821210e210e0e202020203232000000000f0f031200031212000f031e,
    0x4040426040404041027373701032727034b1010363635350a0a0a250a0a0a0a0113343401011313014a0101,
    0x11110113010113130404012222280505011305160101000100040b4c0b0b0b0b00010b0b0b0b10160b0b1616,
    0x404000023232323084d00000000111105050505022505050505042605050505161629290f29282801040001,
    0x202020202020404040408080a1b021b0a110a1b020a0606384e3802021b0000000011110404040404110404,
    0x4040f0f000f0a0a00080005020200050000040405080005000002020002000002020202080f02020202021b,
    0x4050105020204050104040405050505]

theorem gamesPlain3050_valid : gamesPlain3050.Valid 61 20 := by decide +kernel

theorem gamesPlain3050_check : gamesPlain3050.check 939 500 = true := by decide +kernel

/-- **The game at `θ = 31 / 10`**, seven nodes, ratio `18859 / 10000`. -/
def gamesPlain3100 : EstimatesMiddle.Compact where
  n := 7
  s := 0
  t := 6
  lo := [0, 159726, 159185, 200000, 119742, 116680, 151000,
    159726, 0, 57420, 116040, 90150, 89160, 161620,
    159185, 57420, 0, 115870, 87860, 88850, 161730,
    200000, 116040, 115870, 0, 92970, 94600, 142170,
    119742, 90150, 87860, 92970, 0, 76260, 141930,
    116680, 89160, 88850, 94600, 76260, 0, 147770,
    151000, 161620, 161730, 142170, 141930, 147770, 0]
  hi := [0, 159726, 159185, 200000, 119742, 361708, 468100,
    159726, 0, 178002, 359724, 279465, 276396, 501022,
    159185, 178002, 0, 359197, 272366, 275435, 501363,
    200000, 359724, 359197, 0, 288207, 293260, 440727,
    119742, 279465, 272366, 288207, 0, 236406, 439983,
    361708, 276396, 275435, 293260, 236406, 0, 458087,
    468100, 501022, 501363, 440727, 439983, 458087, 0]
  tab := []
  tours := [[0, 5, 3, 4, 2, 1, 6], [0, 5, 2, 1, 4, 3, 6], [0, 5, 1, 2, 4, 3, 6],
    [0, 4, 5, 2, 1, 3, 1, 6], [0, 5, 1, 4, 3, 2, 6], [0, 5, 2, 1, 3, 4, 6],
    [0, 5, 3, 1, 4, 2, 6], [0, 5, 2, 4, 3, 1, 6], [0, 5, 1, 2, 3, 4, 6],
    [0, 4, 5, 1, 2, 3, 2, 6], [0, 5, 3, 4, 1, 2, 6], [0, 1, 2, 5, 3, 4, 6],
    [0, 2, 4, 1, 5, 3, 6], [0, 5, 4, 3, 2, 1, 6], [0, 2, 1, 4, 3, 5, 6], [0, 4, 2, 1, 3, 5, 6],
    [0, 2, 5, 1, 4, 3, 6], [0, 4, 3, 1, 5, 2, 6], [0, 3, 5, 2, 4, 1, 6], [0, 4, 3, 5, 2, 1, 6],
    [0, 5, 3, 2, 4, 1, 6], [0, 4, 3, 2, 5, 1, 6], [0, 4, 1, 2, 5, 3, 6], [0, 3, 5, 1, 4, 2, 6],
    [0, 5, 1, 3, 1, 4, 2, 6], [0, 5, 4, 1, 3, 2, 6], [0, 3, 4, 2, 1, 5, 6],
    [0, 1, 2, 5, 4, 3, 6], [0, 5, 1, 4, 2, 6, 3, 6], [0, 5, 2, 4, 1, 6, 3, 6],
    [0, 5, 2, 3, 2, 4, 1, 6], [0, 4, 1, 3, 1, 5, 2, 6], [0, 5, 2, 4, 2, 3, 1, 6],
    [0, 4, 2, 1, 5, 3, 6], [0, 3, 5, 1, 2, 4, 6], [0, 4, 5, 1, 2, 3, 6], [0, 2, 1, 5, 4, 3, 6],
    [0, 3, 4, 5, 1, 2, 6], [0, 3, 4, 1, 2, 5, 6], [0, 5, 1, 4, 2, 3, 6],
    [0, 5, 1, 4, 2, 3, 2, 6], [0, 5, 2, 4, 1, 3, 1, 6], [0, 1, 5, 2, 4, 3, 6],
    [0, 4, 2, 3, 2, 5, 1, 6], [0, 5, 4, 2, 3, 1, 6], [0, 4, 5, 2, 1, 3, 6],
    [0, 3, 4, 5, 2, 1, 6], [0, 1, 2, 4, 3, 5, 6], [0, 3, 2, 4, 1, 5, 6], [0, 5, 2, 4, 1, 3, 6],
    [0, 3, 1, 4, 2, 5, 6], [0, 1, 4, 2, 5, 3, 6], [0, 4, 1, 5, 2, 3, 6], [0, 3, 2, 5, 1, 4, 6],
    [0, 3, 4, 1, 5, 2, 6], [0, 4, 2, 5, 1, 3, 6], [0, 3, 1, 5, 2, 4, 6], [0, 3, 4, 2, 5, 1, 6],
    [0, 5, 1, 4, 1, 3, 2, 6], [0, 5, 1, 2, 4, 6, 3, 6], [0, 3, 2, 1, 5, 4, 6],
    [0, 4, 5, 1, 2, 6, 3, 6], [0, 4, 3, 5, 1, 2, 6], [0, 5, 2, 1, 4, 6, 3, 6],
    [0, 3, 5, 2, 1, 4, 6], [0, 3, 1, 2, 5, 4, 6], [0, 4, 5, 2, 1, 6, 3, 6],
    [0, 4, 3, 5, 2, 1, 2, 6], [0, 4, 1, 5, 3, 2, 6], [0, 4, 2, 5, 3, 1, 6],
    [0, 2, 4, 1, 3, 5, 6], [0, 4, 1, 5, 2, 6, 3, 6], [0, 4, 2, 5, 1, 6, 3, 6],
    [0, 2, 5, 1, 3, 4, 6], [0, 4, 2, 5, 1, 3, 1, 6], [0, 4, 1, 5, 2, 3, 2, 6]]
  off := [0, 517, 157, 37, 7, 1, 0, 0]
  msk := digits [0x28288893030a093030a18181850c1830311224a98a22449531852c18303095830686133060d0e2c688d62c40,
    0x8889301448c18140d428240d81030a10a830a18281850c1818844a828848b030a08b030a18181850c1818885,
    0xa141448c181850c181850c180c2860c0c0d0a2140d42818844a818885280c48a140c0d0a2240d83028848b02,
    0x41052210302080840804041082020402101040808042082040404101040808082080420404100c2860c0c48,
    0x804021082020402101040808022082040404101040808082080420404100820404204041020208100820404,
    0x104080802208012060410104080840208022040410082040420404102020810082040402104a11030208084,
    0x4021008408040410822204021004204022040410202081004204034080401102010804408034080801204011,
    0x2210202080410202204021020108100410202408820108101040440802408080120401100840804021082120,
    0x202081010408041020240882010810104042040240804011020108082040402104a11020208082040404105,
    0x2022040210201081004204022040410202081008204042040410202081008204042040410202081004102021,
    0x20008000000000200000000000000808804200040220208041010808200410202102020810104080410,
    0x220002002010800000880420000000000000000000000000002000800000080820000000000000000000000,
    0x8088042000402202080410108082000000000000000000000000000000000000000000000000000000000048,
    0x800000000020008000008808200000000000000000000000000020008000000000200000000000000,
    0x280220002002010800000880420000000000,
    0x42000400a02080000108082000000000000000000000000000000000000108002000000,
    0x8002000000a01080000000042000000000000000028012000400a0208001004808200,
    0x880820000000000000000480220044002020800000880820000000000000000000000000000000000000000,
    0x48022000000000000002008002000000000000000008082000000000000000028022002400202080000,
    0x108000008804200000000000000000000000000000000000000000000000000000000200800200000020008,
    0x420000000000000000280220002002010800000880420000000000000000480220002002,
    0x2008002000000a00080000048022000000000000002008002000,
    0x20010000000000000000000000000000000000000000000000000000000000000000000000000000]
  pick := digits [0x90902020808080808080808080802080808080802020202020202022222212102021a1a0202023b02020202,
    0x224252502022424023d0808083c2323020202020a0a0002020202020202010202020202021a020202020202,
    0x10126260101013f01010101010201010101010201010202020202020909233e020202090909090909090925,
    0x10101010e26010100010001030300010505050505050505050501050505050501010101010101010b401616,
    0x103030303030303032e011b132e01011b1b1b42050505412d2d00010101000000000101010101010101,
    0xa0000010a0a0a000a0a0a0a0a010b0e0e0b0b0101010101010101010101010101010103031313,
    0xe0e000e000e00000e0e000000000000000000000000000000000000000000000e2f000000001a2f0b22,
    0xa0a0000000000000000000000000b0b0b0b0b0b0013050b13130a0a0b0b0a4300000000,
    0x1d1d1d33011d16163232313104040428171717440c0c17171c1c1c0c021c0c0c303027270000000000000000,
    0xc1404060c0c06060000000000120f46000f060f00000f0f0f0f06060f0f0606070707291212124516331212,
    0x353534340606000604280618060606291818181806061e1e1e1e14140000000014140c0c00210c0c0014270c,
    0x707072907070707022a39390102482a022a0202383837370404042804040404011036360101471001100101,
    0x1515011001011010070701101015040401101111010700010007054905050505000105050505021105051111,
    0x3070000202020202c2c000000000d0d03110303044b031f0303074a1f1f111f11112b2b152b151501070001,
    0x40404040d0d030303030d0d04040404040d04190404060a3a093a191919000000000d0d03070307070d0307,
    0x3070909000904040006000604040006000003030606000600000d120012000004040404092c040404040319,
    0x3030103040403030103030303030303]

theorem gamesPlain3100_valid : gamesPlain3100.Valid 31 10 := by decide +kernel

theorem gamesPlain3100_check : gamesPlain3100.check 18859 10000 = true := by decide +kernel

/-- **The game at `θ = 63 / 20`**, seven nodes, ratio `9491 / 5000`. -/
def gamesPlain3150 : EstimatesMiddle.Compact where
  n := 7
  s := 0
  t := 6
  lo := [0, 81471, 81471, 200000, 74240, 79785, 83820,
    81471, 0, 48480, 71860, 54680, 50860, 97600,
    81471, 48480, 0, 71860, 54680, 50860, 97600,
    200000, 71860, 71860, 0, 70620, 65180, 102840,
    74240, 54680, 54680, 70620, 0, 57060, 91140,
    79785, 50860, 50860, 65180, 57060, 0, 86280,
    83820, 97600, 97600, 102840, 91140, 86280, 0]
  hi := [0, 81471, 81471, 200000, 233856, 79785, 264033,
    81471, 0, 152712, 226359, 172242, 160209, 307440,
    81471, 152712, 0, 226359, 172242, 160209, 307440,
    200000, 226359, 226359, 0, 222453, 205317, 323946,
    233856, 172242, 172242, 222453, 0, 179739, 287091,
    79785, 160209, 160209, 205317, 179739, 0, 271782,
    264033, 307440, 307440, 323946, 287091, 271782, 0]
  tab := []
  tours := [[0, 4, 2, 5, 1, 3, 1, 6], [0, 4, 1, 5, 2, 3, 2, 6], [0, 4, 2, 1, 5, 3, 6],
    [0, 4, 1, 2, 5, 3, 6], [0, 4, 5, 1, 3, 2, 6], [0, 4, 2, 5, 3, 1, 6], [0, 4, 2, 3, 1, 5, 6],
    [0, 5, 4, 1, 2, 3, 2, 6], [0, 2, 5, 1, 3, 4, 6], [0, 5, 4, 2, 1, 3, 1, 6],
    [0, 4, 3, 1, 5, 2, 6], [0, 4, 3, 2, 5, 1, 6], [0, 4, 1, 5, 1, 3, 2, 6],
    [0, 4, 1, 3, 2, 5, 6], [0, 4, 2, 5, 2, 3, 1, 6], [0, 2, 5, 1, 4, 3, 6],
    [0, 5, 3, 4, 1, 2, 6], [0, 5, 1, 4, 2, 3, 6], [0, 5, 3, 2, 4, 1, 6], [0, 4, 2, 5, 1, 3, 6],
    [0, 5, 3, 4, 2, 1, 6], [0, 5, 4, 1, 2, 3, 6], [0, 5, 4, 2, 1, 3, 6], [0, 4, 5, 2, 3, 1, 6],
    [0, 5, 3, 1, 4, 2, 6], [0, 4, 3, 5, 3, 1, 2, 6], [0, 1, 2, 5, 3, 4, 6],
    [0, 4, 3, 2, 1, 5, 6], [0, 4, 3, 1, 2, 5, 6], [0, 5, 2, 1, 4, 3, 6],
    [0, 5, 3, 5, 1, 2, 4, 6], [0, 5, 1, 2, 4, 3, 6], [0, 5, 3, 5, 1, 4, 2, 6],
    [0, 2, 4, 1, 5, 3, 6], [0, 5, 2, 4, 1, 3, 6], [0, 4, 2, 3, 2, 5, 1, 6],
    [0, 4, 1, 3, 1, 5, 2, 6], [0, 5, 2, 3, 1, 4, 6], [0, 5, 1, 3, 1, 4, 2, 6],
    [0, 5, 4, 3, 1, 2, 6], [0, 2, 1, 4, 3, 5, 6], [0, 5, 3, 5, 2, 1, 4, 6],
    [0, 1, 2, 4, 3, 5, 6], [0, 5, 1, 3, 2, 4, 6], [0, 4, 1, 5, 2, 3, 6],
    [0, 5, 2, 3, 2, 4, 1, 6], [0, 5, 2, 1, 2, 3, 4, 6], [0, 2, 3, 2, 1, 4, 5, 6],
    [0, 5, 3, 5, 4, 1, 2, 6], [0, 4, 1, 2, 5, 2, 3, 6], [0, 5, 1, 2, 1, 3, 4, 6],
    [0, 1, 3, 1, 2, 4, 5, 6], [0, 5, 3, 5, 4, 2, 1, 6], [0, 4, 2, 1, 5, 1, 3, 6],
    [0, 2, 3, 2, 4, 1, 5, 6], [0, 1, 3, 1, 4, 2, 5, 6], [0, 5, 1, 4, 2, 3, 2, 6],
    [0, 2, 3, 2, 5, 1, 4, 6], [0, 5, 1, 4, 3, 2, 6], [0, 5, 2, 4, 3, 1, 6],
    [0, 5, 4, 2, 3, 1, 6], [0, 5, 3, 1, 2, 4, 2, 6], [0, 4, 3, 1, 2, 5, 2, 6],
    [0, 5, 4, 1, 3, 2, 6], [0, 5, 3, 1, 4, 1, 2, 6], [0, 4, 3, 1, 5, 1, 2, 6],
    [0, 4, 3, 4, 1, 2, 5, 6], [0, 1, 4, 3, 2, 5, 6], [0, 5, 4, 3, 2, 1, 2, 6],
    [0, 1, 2, 3, 4, 5, 6], [0, 2, 1, 4, 5, 3, 6], [0, 5, 3, 2, 1, 4, 6], [0, 2, 1, 5, 3, 4, 6],
    [0, 4, 3, 4, 2, 1, 5, 6], [0, 2, 4, 3, 1, 5, 6], [0, 5, 4, 3, 1, 2, 1, 6],
    [0, 2, 1, 3, 4, 5, 6], [0, 1, 2, 4, 5, 3, 6], [0, 5, 3, 1, 2, 4, 6], [0, 2, 3, 1, 5, 4, 6],
    [0, 1, 3, 2, 5, 4, 6], [0, 4, 2, 3, 1, 5, 1, 6], [0, 4, 1, 3, 2, 5, 1, 6],
    [0, 4, 1, 5, 3, 2, 6], [0, 5, 3, 5, 2, 4, 1, 6], [0, 1, 4, 2, 5, 3, 6],
    [0, 5, 2, 4, 1, 3, 1, 6], [0, 1, 5, 2, 3, 4, 6], [0, 4, 3, 4, 1, 5, 2, 6],
    [0, 1, 3, 1, 5, 2, 4, 6], [0, 4, 3, 4, 2, 5, 1, 6], [0, 1, 5, 2, 4, 3, 6],
    [0, 5, 2, 1, 3, 4, 6]]
  off := [0, 517, 157, 37, 7, 1, 0, 0]
  msk := digits [0x282888830302912830a18201850c1830311224a98a22609531850c14aa30a12b0586142660b0e2c68e1a3440,
    0x8888301448c1814890a224890a2302409830281181850c1818844a8288483030250a830a18201850c1818885,
    0xa141448c181850c181850c180c2860c0c0d0a2140d428188502818890280c48a140c0d0a2240d0a228848302,
    0x41042050202080840804041080220402101040808442080220404101040808082080420404100c2860c0c48,
    0x804021080120402101040808422080120404101040808082080420404100820404204041020208100820404,
    0x104080940800812041020104080a40801022041020082040420404102020810082040402104205020208084,
    0x4021008408040410820204021004204022040410202081004204020208401102010804408020208801204011,
    0x210202080410202204009020088100410202408820108101040440802428880120401100840804021082020,
    0x202081010408041020240882010810104042040240804011020108082040402104011020208082040404104,
    0x2022040210201081004204022040410202081008204042040410202081008204042040410202081004102021,
    0x120208000010808200000000000000008804200000220208000010808200410202102020810104080410,
    0x20002002000800000880420000000000000040480220004012020800000880820000000000000080080420,
    0x88042000002202080000108082000000000000000000000000000000000000000000000000000000000008,
    0x4028022000400a02080000088082000000000000008008042000000a0208000010808200000000000000,
    0x80020002002000800000880420000000000,
    0x8042002400a02080000108082000000000000000008042004401202080000108082000000,
    0x2000000a0000000004800000000000000000000000200000000000000000000000,
    0x880820000000000000000480220004002020800000880820000000000000000000000000000000000000000,
    0x48022000000000000082008002000000a02080000048082000000000000000028022000400202080000,
    0x1080000088042000000000000000000000000000000000000000000000000000000002008002000000a0008,
    0x8042000000000000000028022000000a010800000880420000000000000000480220000012,
    0x2008002000000a00080000048022000000000000002008002000]
  pick := digits [0x7071b1b101b071b07071b4507441a2e1b431a2e030303031d1d030329290303030328421d1d1a1a28281a1a,
    0x303031003030203030303032947030307070707073007100346103015071515071503152f2f151501010101,
    0x2022a491f1f1a1e2a2a1e48010301011d030103010102021131113107150310101007070110010110100110,
    0x9160216333316160000000009091c1c141c091c09091c4c094b08321c4a0832020202021f1f02021e1e0202,
    0x1414090900050000141400050202021402020202020202021e4e02020909090909340914024d143416091616,
    0x104010104040606060606060606064f04040404010401040002000013020002000002021335133509160214,
    0x500000c0c0c5100000d0d0d0d010106060606000b000017170d0d0d0d060d0d0d0d501717171700170017,
    0x10101010404040c0407050e050e04090000000000000000010101520000082b2b2b01010825252500000000,
    0x1322001313220322373722220101010120202053022120201111012c11110211363611110101010100040101,
    0x1112040c0221181800000000050e0606060606060000060d050e01010606040c000000000505050503550554,
    0x25392c2c00260018123800180000055618052626181812122d2d121200050005121202210202212100050211,
    0x3b1f5b0b5a00000808003b131308591313010101010101013a0f0f0a5801013957013a0f0f,
    0xb0b0f0f030f0f0f000b0f0f0b0b01010f0f0a0a0000000000000808080808080000080808080a0a5c080a0a,
    0x50e3d3d0e0e0e0e3c3c191919192727000a000a0101000a00000000242424240a0a232323230b0b000b000b,
    0x10401040404000500050404040c040c4141040c040c40400c0c0c0c3f3f191919192727050e050e3e3e0e0e,
    0xa0a0123010b0b0b000000000138000000000005002600180505012d01121212010101010004010101010101,
    0x1010000000000000024000a]

theorem gamesPlain3150_valid : gamesPlain3150.Valid 63 20 := by decide +kernel

theorem gamesPlain3150_check : gamesPlain3150.check 9491 5000 = true := by decide +kernel

/-- **The game at `θ = 16 / 5`**, seven nodes, ratio `19103 / 10000`. -/
def gamesPlain3200 : EstimatesMiddle.Compact where
  n := 7
  s := 0
  t := 6
  lo := [0, 16325, 16323, 40000, 15173, 16075, 16830,
    16325, 0, 9985, 14105, 11135, 10125, 19230,
    16323, 9985, 0, 14105, 11135, 10125, 19230,
    40000, 14105, 14105, 0, 13750, 12735, 20115,
    15173, 11135, 11135, 13750, 0, 11275, 18215,
    16075, 10125, 10125, 12735, 11275, 0, 17040,
    16830, 19230, 19230, 20115, 18215, 17040, 0]
  hi := [0, 52240, 16323, 128000, 15173, 16075, 53856,
    52240, 0, 31952, 45136, 35632, 32400, 61536,
    16323, 31952, 0, 45136, 35632, 32400, 61536,
    128000, 45136, 45136, 0, 44000, 40752, 64368,
    15173, 35632, 35632, 44000, 0, 36080, 58288,
    16075, 32400, 32400, 40752, 36080, 0, 54528,
    53856, 61536, 61536, 64368, 58288, 54528, 0]
  tab := []
  tours := [[0, 4, 2, 5, 1, 3, 1, 6], [0, 4, 1, 5, 2, 3, 2, 6], [0, 4, 2, 1, 5, 3, 6],
    [0, 5, 2, 1, 4, 3, 6], [0, 4, 2, 3, 1, 5, 6], [0, 4, 2, 5, 3, 1, 6],
    [0, 5, 4, 1, 2, 3, 2, 6], [0, 4, 1, 5, 3, 2, 6], [0, 5, 4, 2, 1, 3, 1, 6],
    [0, 2, 5, 1, 3, 4, 6], [0, 4, 1, 2, 5, 3, 6], [0, 4, 2, 5, 1, 3, 6], [0, 4, 3, 1, 5, 2, 6],
    [0, 4, 1, 5, 2, 3, 6], [0, 4, 3, 2, 5, 1, 6], [0, 4, 2, 5, 2, 3, 1, 6],
    [0, 5, 1, 2, 4, 3, 6], [0, 4, 1, 5, 1, 3, 2, 6], [0, 5, 3, 4, 1, 2, 6],
    [0, 5, 4, 1, 2, 3, 6], [0, 5, 3, 4, 2, 1, 6], [0, 5, 4, 2, 1, 3, 6], [0, 2, 4, 1, 5, 3, 6],
    [0, 5, 3, 2, 1, 4, 6], [0, 5, 3, 1, 4, 2, 6], [0, 4, 3, 5, 3, 1, 2, 6],
    [0, 5, 3, 2, 4, 1, 6], [0, 4, 3, 2, 1, 5, 6], [0, 4, 3, 1, 2, 5, 6], [0, 2, 5, 1, 4, 3, 6],
    [0, 5, 2, 4, 1, 3, 6], [0, 4, 2, 3, 2, 5, 1, 6], [0, 4, 1, 3, 1, 5, 2, 6],
    [0, 2, 3, 2, 1, 4, 5, 6], [0, 5, 4, 2, 3, 1, 6], [0, 5, 1, 4, 2, 3, 6],
    [0, 5, 1, 3, 1, 4, 2, 6], [0, 5, 4, 3, 1, 2, 6], [0, 5, 3, 5, 1, 2, 4, 6],
    [0, 1, 3, 1, 4, 2, 5, 6], [0, 5, 4, 1, 3, 2, 6], [0, 5, 2, 3, 2, 4, 1, 6],
    [0, 4, 3, 4, 1, 2, 5, 6], [0, 5, 3, 5, 2, 1, 4, 6], [0, 5, 2, 1, 2, 3, 4, 6],
    [0, 4, 1, 2, 5, 2, 3, 6], [0, 4, 3, 4, 2, 1, 5, 6], [0, 5, 1, 2, 1, 3, 4, 6],
    [0, 1, 3, 1, 2, 4, 5, 6], [0, 4, 2, 1, 5, 1, 3, 6], [0, 2, 3, 2, 4, 1, 5, 6],
    [0, 5, 3, 5, 1, 4, 2, 6], [0, 5, 3, 5, 2, 4, 1, 6], [0, 1, 4, 2, 5, 3, 6],
    [0, 5, 1, 4, 2, 3, 2, 6], [0, 2, 3, 2, 5, 1, 4, 6], [0, 4, 3, 4, 1, 5, 2, 6],
    [0, 4, 3, 4, 2, 5, 1, 6], [0, 1, 5, 2, 4, 3, 6], [0, 5, 3, 1, 2, 4, 2, 6],
    [0, 4, 3, 1, 2, 5, 2, 6], [0, 5, 3, 1, 4, 1, 2, 6], [0, 4, 3, 1, 5, 1, 2, 6],
    [0, 1, 4, 3, 2, 5, 6], [0, 5, 4, 3, 2, 1, 2, 6], [0, 1, 2, 3, 4, 5, 6],
    [0, 5, 3, 5, 4, 1, 2, 6], [0, 2, 1, 4, 5, 3, 6], [0, 1, 4, 5, 3, 2, 6],
    [0, 2, 4, 3, 1, 5, 6], [0, 5, 4, 3, 1, 2, 1, 6], [0, 2, 1, 3, 4, 5, 6],
    [0, 5, 3, 5, 4, 2, 1, 6], [0, 1, 2, 4, 5, 3, 6], [0, 2, 4, 5, 3, 1, 6],
    [0, 5, 3, 1, 2, 4, 6], [0, 4, 1, 3, 2, 5, 6], [0, 5, 2, 4, 1, 3, 1, 6],
    [0, 5, 1, 4, 3, 2, 6], [0, 1, 3, 1, 5, 2, 4, 6], [0, 5, 2, 4, 3, 1, 6]]
  off := [0, 517, 157, 37, 7, 1, 0, 0]
  msk := digits [0x282888830302912830a18101850c1830311224a98a22609531850c183030a12b0586142660b0e2c68e1a3448,
    0x8888301448c181489428248983030a183030a18301850c1818844a8288483030250a830a18101850c1818885,
    0xa141448c181850c181850c180c2860c0c0d0a2140d428188442818884280c48a140c0d0a2240d0a228848302,
    0x41042050202080840804041080220402101040808442080220404101040808082080420410100c2860c0c48,
    0x804021080120402101040808422080120404101040808082080420410100820404204041020208100820404,
    0x104080840808204041020104080840808204041020082040420404102020810082040402104205020208084,
    0x4021008408040410820204021004204022040410202081004204024080420402102004408024080820404102,
    0x210202080410202204009020088100410202408820108101040440802428880120401100840804021082020,
    0x202081010408041020240882010810104042040240804011020108082040402104011020208082040404104,
    0x2022040210201081004204022040410202081008204042040410202081008204042040410202081004102021,
    0x120208000010808200000000000000008804200000220208001000808200410202102020810104080410,
    0x20002002000800000880420000000000000040480220004012020800000880820000000000000080080420,
    0x88042000002202080010008082000000000000000000000000000000000000000000000000000000000008,
    0x4028022000400a02080000088082000000000000008008042000000a0208000010808200000000000000,
    0x80020002002000800000880420000000000,
    0x0,
    0x0,
    0x880820000000000000000480220004002020800000880820000000000000000000000000000000000000000,
    0x48022000000000000082008002000000a02080000048082000000000000000028022000400202080000,
    0x1080000088042000000000000000000000000000000000000000000000000000000002008002000000a0008,
    0x48042000000000000000028022000200a010800000880420000000000000000480220002012,
    0x2008002000000a00080000048022000000000000002008002000]
  pick := digits [0x6061b1b121b061b06061b410640172c1b3f172c03030303030303032b2b0a0a03032a2a0303030303030303,
    0xa0303120a0a020a0a0a030317170a0a06060606064406120a4312421306131306130a132121131301010101,
    0x2022e2e1010101010101010010a01010303010a010102020d2d0d2d06130a12121206130107010112120107,
    0x8150215303015150000000008081c1c141c081c08081c470846092f1c45092f020202021010020226260202,
    0x141408150005000014140005020202140202020202020202264b020208080808084a08140249144815081515,
    0x101000101010417010101280427040404170421000200000b0b0002000002020b310b3108150214,
    0x1000000000404000000010404000000000000000000000417000000220404040404170421,
    0x10100000000000000000000000000000000000100000000010900000001000900000000,
    0xb1e000b0b1e0a1e27271e1e0101010107070707161633330d23010d0d230216323223230000000000000000,
    0x161a07070216181800000000050f0404040404040000044c050f010104040711000000000505050535353434,
    0x37370d0d00240018073600180000054d1805242418181a0729291a1a000500051a1a02160202161600050216,
    0x503a3a393900000b0b000b0b0b094f0b0b010101010101014e1d1d383801010d0d010d030d,
    0xe0e031d03031d1d000e030d0d0e0101031d0c0c000000000000090909090909000e090909090c0c09090c0c,
    0x50f3b3b0f0f0f0f2222191919192525000c000c0101000c00000000202020200c0c1f1f1f1f0e0e000e000e,
    0x10701070606000500050808071107113e3e111107113d3d111111112828191919192525050f050f3c3c0f0f,
    0xc0c011f010e0e0e0000000001360000000000050024001805050129011a0707010101010022010101010101,
    0x1010000000000000020000c]

theorem gamesPlain3200_valid : gamesPlain3200.Valid 16 5 := by decide +kernel

theorem gamesPlain3200_check : gamesPlain3200.check 19103 10000 = true := by decide +kernel

/-- **The game at `θ = 13 / 4`**, seven nodes, ratio `19197 / 10000`. -/
def gamesPlain3250 : EstimatesMiddle.Compact where
  n := 7
  s := 0
  t := 6
  lo := [0, 16485, 16485, 40000, 15328, 16233, 16848,
    16485, 0, 10092, 13932, 11244, 10228, 19060,
    16485, 10092, 0, 13932, 11244, 10228, 19060,
    40000, 13932, 13932, 0, 13580, 12572, 19796,
    15328, 11244, 11244, 13580, 0, 11384, 18052,
    16233, 10228, 10228, 12572, 11384, 0, 16888,
    16848, 19060, 19060, 19796, 18052, 16888, 0]
  hi := [0, 16485, 16485, 40000, 49816, 16233, 54756,
    16485, 0, 32799, 45279, 36543, 33241, 61945,
    16485, 32799, 0, 45279, 36543, 33241, 61945,
    40000, 45279, 45279, 0, 44135, 40859, 64337,
    49816, 36543, 36543, 44135, 0, 36998, 58669,
    16233, 33241, 33241, 40859, 36998, 0, 54886,
    54756, 61945, 61945, 64337, 58669, 54886, 0]
  tab := []
  tours := [[0, 4, 2, 5, 1, 3, 1, 6], [0, 4, 1, 5, 2, 3, 2, 6], [0, 4, 2, 1, 5, 3, 6],
    [0, 4, 5, 2, 3, 1, 6], [0, 5, 2, 1, 4, 3, 6], [0, 4, 1, 5, 1, 3, 2, 6],
    [0, 4, 3, 1, 5, 2, 6], [0, 5, 3, 4, 2, 1, 6], [0, 4, 2, 3, 1, 5, 6], [0, 5, 3, 4, 1, 2, 6],
    [0, 5, 4, 1, 2, 3, 6], [0, 4, 3, 2, 5, 1, 6], [0, 5, 2, 1, 3, 4, 6], [0, 4, 1, 5, 2, 3, 6],
    [0, 5, 1, 2, 4, 3, 6], [0, 5, 4, 2, 1, 3, 6], [0, 4, 1, 3, 2, 5, 6],
    [0, 4, 2, 5, 2, 3, 1, 6], [0, 5, 3, 1, 4, 2, 6], [0, 5, 3, 2, 4, 1, 6],
    [0, 4, 2, 5, 1, 3, 6], [0, 4, 1, 2, 5, 3, 6], [0, 4, 5, 1, 3, 2, 6], [0, 2, 4, 1, 5, 3, 6],
    [0, 5, 4, 1, 2, 3, 2, 6], [0, 5, 4, 2, 1, 3, 1, 6], [0, 4, 3, 5, 3, 1, 2, 6],
    [0, 1, 2, 3, 4, 0, 5, 6], [0, 2, 1, 3, 4, 0, 5, 6], [0, 5, 2, 3, 1, 4, 6],
    [0, 5, 3, 5, 1, 4, 2, 6], [0, 5, 3, 5, 2, 4, 1, 6], [0, 2, 5, 1, 4, 3, 6],
    [0, 5, 2, 4, 1, 3, 6], [0, 5, 1, 3, 2, 4, 6], [0, 5, 1, 4, 2, 3, 6],
    [0, 5, 1, 3, 1, 4, 2, 6], [0, 5, 4, 3, 1, 2, 6], [0, 5, 3, 5, 2, 1, 4, 6],
    [0, 5, 2, 1, 2, 3, 4, 6], [0, 5, 3, 5, 1, 2, 4, 6], [0, 2, 3, 1, 5, 4, 6],
    [0, 1, 3, 2, 5, 4, 6], [0, 5, 2, 3, 2, 4, 1, 6], [0, 4, 2, 3, 2, 5, 1, 6],
    [0, 4, 1, 3, 1, 5, 2, 6], [0, 4, 3, 4, 1, 2, 5, 6], [0, 2, 3, 2, 1, 4, 5, 6],
    [0, 5, 3, 5, 4, 1, 2, 6], [0, 2, 1, 4, 5, 3, 6], [0, 4, 1, 2, 5, 2, 3, 6],
    [0, 4, 3, 4, 2, 1, 5, 6], [0, 5, 1, 2, 1, 3, 4, 6], [0, 1, 3, 1, 2, 4, 5, 6],
    [0, 5, 3, 5, 4, 2, 1, 6], [0, 1, 2, 4, 5, 3, 6], [0, 4, 2, 1, 5, 1, 3, 6],
    [0, 2, 3, 2, 4, 1, 5, 6], [0, 1, 3, 1, 4, 2, 5, 6], [0, 1, 4, 2, 5, 3, 6],
    [0, 5, 2, 4, 1, 3, 1, 6], [0, 5, 1, 4, 2, 3, 2, 6], [0, 4, 3, 4, 1, 5, 2, 6],
    [0, 4, 3, 4, 2, 5, 1, 6], [0, 1, 5, 2, 4, 3, 6], [0, 5, 4, 2, 3, 1, 6],
    [0, 5, 3, 1, 2, 4, 2, 6], [0, 4, 3, 1, 2, 5, 2, 6], [0, 5, 4, 1, 3, 2, 6],
    [0, 5, 3, 1, 4, 1, 2, 6], [0, 4, 3, 1, 5, 1, 2, 6], [0, 1, 4, 3, 2, 5, 6],
    [0, 5, 4, 3, 2, 1, 2, 6], [0, 1, 2, 3, 4, 5, 6], [0, 1, 4, 5, 3, 2, 6],
    [0, 5, 3, 2, 1, 4, 6], [0, 2, 4, 3, 1, 5, 6], [0, 5, 4, 3, 1, 2, 1, 6],
    [0, 2, 1, 3, 4, 5, 6], [0, 2, 4, 5, 3, 1, 6], [0, 5, 3, 1, 2, 4, 6],
    [0, 4, 2, 3, 1, 5, 1, 6], [0, 4, 1, 3, 2, 5, 1, 6], [0, 1, 3, 2, 4, 0, 5, 6],
    [0, 2, 3, 2, 5, 1, 4, 6], [0, 5, 1, 4, 3, 2, 6], [0, 1, 3, 1, 5, 2, 4, 6],
    [0, 5, 2, 4, 3, 1, 6], [0, 2, 5, 1, 3, 4, 6]]
  off := [0, 517, 157, 37, 7, 1, 0, 0]
  msk := digits [0x282888830302912830a18101850c1830311224a98a22609531850c14aa30a12b0586142660b0e2c68e1a3440,
    0x8888301448c1814890a224890a2302409830281181850c1818844a8288483030250a830a18101850c1818885,
    0xa141448c181850c181850c180c2860c0c0d0a2140d428188442818884280c48a140c0d0a2240d0a228848302,
    0x41042050202080840804041080220402101040808442080220404101040808082080420410100c2860c0c48,
    0x804021080120402101040808422080120404101040808082080420410100820404204041020208100820404,
    0x104080940800812061020104080a40801022061020082040420404102020810082040402104205020208084,
    0x4021008408040410820204021004204022040410202081004204020208401102010804408020208801204011,
    0x210202080410202204009020088100410202408820108101040440802428880120401100840804021082020,
    0x200881008408041020240882010810104042040240804011020108082040402104011020208082040404104,
    0x2022040210201081004204022040410202081008204042040410202081008204042040410202081004102021,
    0x120208000010808200000000000000008804200000220208001000808200410202102020810104080410,
    0x20002002000800000880420000000000000040480220004012020800000880820000000000000080080420,
    0x88042000002202080010008082000000000000000000000000000000000000000000000000000000000008,
    0x4028022000400a02080000088082000000000000008008042000000a0208000010808200000000000000,
    0x80020002002000800000880420000000000,
    0x8042002400a02080000108082000000000000000008042004401202080000108082000000,
    0x2000000a0000000004800000000000000000000000200000000000000000000000,
    0x880820000000000000040480220004002020800000880820000000000000000000000000000000000000000,
    0x48022000000000000082008002000000a02080000048082000000000000004028022000400202080000,
    0x1080000088042000000000000000000000000000000000000000000000000000000002008002000000a0008,
    0x48042000000000000000028022000200a010800000880420000000000000000480220002012,
    0x2008002000000a00080000048022000000000000002008002000]
  pick := digits [0x9181b1b091b091b09181b4909480c271b47272704040404040404042626151504042e2e0404040404040404,
    0x150404091515021515150404264b0d1518181818304a1809313109300a0a0a0a0a0a0a0a2f2f0a0a01010101,
    0x20233330e0e0e0e0e0e0e0e010a01010404010a010102020d320d320a0a090909090a0a0109010909090109,
    0xf0f020f35350f0f0000000007191c1c071c071c07191c4e074d0c341c4c0c34020202020e0e020228280202,
    0x7070f0f00070007070700070202020702020202020202022850020219191919364f1907373707360f0f0f0f,
    0x10601061616080808080808292908291616161605160516000200000e0e000200000202143814380f0f0707,
    0x30000050505510000101010100101080808080003000303031010101010102a2a102a0303030303030303,
    0x101010305050505031803110311031900000000000000000101015200001d22222201011d1d1d1d00000000,
    0x14210014142115213a3a2121010101011e1e1e1e17171e1e0d23010d0d230217393923230101010100160101,
    0x1713050502171212000000000311085308080808000010100311010108080505000000001f1f1f1f3b3b1f1f,
    0x1d540d0d00240012133d001200003c3c12122424121213132b2b131300070007131302170202171700130217,
    0x5740403f3f0000141400140e1422561414010101010101015520203e3e01010d0d010d040d,
    0xb0b042004042020000b040d0b0b0101042006060000000000000c580c0c060c000b0c0c0c0c06060c0c0606,
    0x31142421111111141411a1a1a1a252500060006010100060000000006062d2d06060b0b2c2c0b0b000b000b,
    0x105010503030003000303030505050546460505050545450505050544441a1a1a1a25250311031143430311,
    0x6060b2c010b0b0b00000000013d000000000012002400121212012b01131313010101010016010101010103,
    0x600000101000000000000062d0006]

theorem gamesPlain3250_valid : gamesPlain3250.Valid 13 4 := by decide +kernel

theorem gamesPlain3250_check : gamesPlain3250.check 19197 10000 = true := by decide +kernel

/-- **The game at `θ = 33 / 10`**, seven nodes, ratio `19289 / 10000`. -/
def gamesPlain3300 : EstimatesMiddle.Compact where
  n := 7
  s := 0
  t := 6
  lo := [0, 83198, 83200, 200000, 77403, 81932, 84290,
    83198, 0, 50940, 68830, 56740, 51650, 94470,
    83200, 50940, 0, 68830, 56740, 51650, 94470,
    200000, 68830, 68830, 0, 67090, 62060, 97460,
    77403, 56740, 56740, 67090, 0, 57450, 89430,
    81932, 51650, 51650, 62060, 57450, 0, 83670,
    84290, 94470, 94470, 97460, 89430, 83670, 0]
  hi := [0, 83198, 274560, 200000, 77403, 81932, 278157,
    83198, 0, 168102, 227139, 187242, 170445, 311751,
    274560, 168102, 0, 227139, 187242, 170445, 311751,
    200000, 227139, 227139, 0, 221397, 204798, 321618,
    77403, 187242, 187242, 221397, 0, 189585, 295119,
    81932, 170445, 170445, 204798, 189585, 0, 276111,
    278157, 311751, 311751, 321618, 295119, 276111, 0]
  tab := []
  tours := [[0, 4, 2, 5, 1, 3, 1, 6], [0, 4, 1, 5, 2, 3, 2, 6], [0, 4, 2, 1, 5, 3, 6],
    [0, 4, 5, 2, 3, 1, 6], [0, 5, 2, 1, 4, 3, 6], [0, 4, 1, 5, 1, 3, 2, 6],
    [0, 4, 3, 1, 5, 2, 6], [0, 5, 3, 4, 2, 1, 6], [0, 4, 2, 3, 1, 5, 6], [0, 5, 3, 4, 1, 2, 6],
    [0, 4, 3, 2, 5, 1, 6], [0, 5, 4, 1, 2, 3, 6], [0, 4, 1, 5, 2, 3, 6], [0, 2, 5, 1, 3, 4, 6],
    [0, 5, 4, 2, 1, 3, 6], [0, 4, 1, 3, 2, 5, 6], [0, 4, 2, 5, 2, 3, 1, 6],
    [0, 5, 1, 2, 4, 3, 6], [0, 5, 3, 1, 4, 2, 6], [0, 5, 3, 2, 4, 1, 6], [0, 4, 2, 5, 1, 3, 6],
    [0, 4, 5, 1, 3, 2, 6], [0, 4, 1, 2, 5, 3, 6], [0, 2, 4, 1, 5, 3, 6],
    [0, 5, 4, 1, 2, 3, 2, 6], [0, 5, 4, 2, 1, 3, 1, 6], [0, 4, 3, 5, 3, 1, 2, 6],
    [0, 2, 5, 1, 4, 3, 6], [0, 1, 2, 3, 4, 0, 5, 6], [0, 2, 1, 3, 4, 0, 5, 6],
    [0, 5, 1, 4, 2, 3, 2, 6], [0, 5, 2, 4, 1, 3, 6], [0, 5, 3, 5, 2, 4, 1, 6],
    [0, 5, 2, 1, 2, 3, 4, 6], [0, 5, 1, 3, 1, 4, 2, 6], [0, 4, 1, 3, 1, 5, 2, 6],
    [0, 5, 4, 3, 1, 2, 6], [0, 5, 3, 5, 2, 1, 4, 6], [0, 4, 1, 2, 5, 2, 3, 6],
    [0, 5, 3, 5, 1, 2, 4, 6], [0, 4, 2, 1, 5, 1, 3, 6], [0, 2, 3, 1, 5, 4, 6],
    [0, 1, 3, 2, 5, 4, 6], [0, 5, 2, 3, 1, 4, 6], [0, 5, 1, 3, 2, 4, 6], [0, 5, 1, 4, 2, 3, 6],
    [0, 5, 3, 5, 1, 4, 2, 6], [0, 5, 2, 3, 2, 4, 1, 6], [0, 4, 2, 3, 2, 5, 1, 6],
    [0, 4, 3, 4, 1, 2, 5, 6], [0, 2, 3, 2, 1, 4, 5, 6], [0, 5, 3, 5, 4, 1, 2, 6],
    [0, 2, 1, 4, 5, 3, 6], [0, 4, 3, 4, 2, 1, 5, 6], [0, 5, 1, 2, 1, 3, 4, 6],
    [0, 1, 3, 1, 2, 4, 5, 6], [0, 5, 3, 5, 4, 2, 1, 6], [0, 1, 2, 4, 5, 3, 6],
    [0, 2, 3, 2, 4, 1, 5, 6], [0, 1, 3, 1, 4, 2, 5, 6], [0, 1, 4, 2, 5, 3, 6],
    [0, 4, 2, 5, 3, 1, 6], [0, 2, 3, 2, 5, 1, 4, 6], [0, 4, 3, 4, 1, 5, 2, 6],
    [0, 4, 3, 4, 2, 5, 1, 6], [0, 1, 5, 2, 4, 3, 6], [0, 5, 2, 1, 3, 4, 6],
    [0, 5, 4, 2, 3, 1, 6], [0, 5, 3, 1, 2, 4, 2, 6], [0, 4, 3, 1, 2, 5, 2, 6],
    [0, 5, 4, 1, 3, 2, 6], [0, 5, 3, 1, 4, 1, 2, 6], [0, 4, 3, 1, 5, 1, 2, 6],
    [0, 1, 4, 3, 2, 5, 6], [0, 5, 4, 3, 2, 1, 2, 6], [0, 1, 2, 3, 4, 5, 6],
    [0, 1, 4, 5, 3, 2, 6], [0, 5, 3, 2, 1, 4, 6], [0, 2, 4, 3, 1, 5, 6],
    [0, 5, 4, 3, 1, 2, 1, 6], [0, 2, 1, 3, 4, 5, 6], [0, 2, 4, 5, 3, 1, 6],
    [0, 5, 3, 1, 2, 4, 6], [0, 4, 2, 3, 1, 5, 1, 6], [0, 4, 1, 3, 2, 5, 1, 6],
    [0, 4, 1, 5, 3, 2, 6], [0, 5, 2, 4, 1, 3, 1, 6], [0, 5, 1, 4, 3, 2, 6],
    [0, 1, 3, 1, 5, 2, 4, 6], [0, 5, 2, 4, 3, 1, 6], [0, 4, 3, 1, 2, 5, 1, 6]]
  off := [0, 517, 157, 37, 7, 1, 0, 0]
  msk := digits [0x282888830302912830a18101850c1830311224a98a22609531850c14aa30a12b0586142660b0e2c68e1a3440,
    0x8888301448c1814890a224890a2302409830281181850c1818844a8288483030250a830a18101850c1818885,
    0xa141448c181850c181850c180c2860c0c0d0a2140d428188442818884280c48a140c0d0a2240d0a228848302,
    0x41042050202080840804041080220402101040808442080220404101040808082080420410100c2860c0c48,
    0x804021080120402101040808422080120404101040808082080420410100820404204041020208100820404,
    0x104080940800812061020104080a40801022061020082040420404102020810082040402104205020208084,
    0x4021008408040410820204021004204022040410202081004204020208401102010804408020208801204011,
    0x2010202080410202204009020088100410202408820108101040440803428880120401100840804021082020,
    0x200881008408041020240882010810104042040240804011020108082040402104201020208082040404104,
    0x2022040210201081004204022040410202081008204042040410202081008204042040410202081004102021,
    0x120208000010808200000000000000008804200000220208001000808200410202102020810104080410,
    0x20002002000800000880420000000000000040480220004000020800000880820000000000000080080420,
    0x88042000002202080010008082000000000000000000000000000000000000000000000000000000000048,
    0x4028022000400002080000088082000000000000008008042000000a0208000010808200000000000000,
    0x280020002002000800000880420000000000,
    0x8042002400a02080000108082000000000000000008042004401202080000108082000000,
    0x12000000a0000000004800000000000000000000000200000000000000000000000,
    0x880820000000000000040480220004002020800000880820000000000000000000000000000000000000000,
    0x48022000000000000002008002000000a02080000048082000000000000004028022000400202080000,
    0x1080000088042000000000000000000000000000000000000000000000000000000002008002000000a0008,
    0x800000480420000000000000000280220002002010800000880420000000000000000480220002002,
    0x2008002000000a00080000048022000000000000002008002000]
  pick := digits [0x9181c1c091c091c09181c4b094a21211c492121040404040404040425251616040431310404040404040404,
    0x40404091616021616160404254d0c1618181818334c1809343409330b0b0b0b0b0b0b0b32320b0b01010101,
    0x20235351111111111111111010b01010404010b0101020226260c260b0b090909090b0b0109010909090109,
    0xe0e020e37370e0e0000000007191d1d071d071d07191d50074f0d361d4e0d36020202021111020227270202,
    0x7070e0e0007000707070007020202070202020202020202275202021919191938511907393907380e0e0e0e,
    0x10601061515080808080808292908291515151505150515000200001111000200000202282814280e0e0707,
    0x300000505055300000f0f0f0f0101080808080003000303030f0f0f0f0f0f2a2a0f2a0303030303030303,
    0x101010305050505031803100310031900000000000000030101035400000d2c2c2c01010d2b2b2b00000000,
    0x141f0014141f161f3b3b1f1f010101011e551e2e17172e2e0c1e010c0c2d02173a3a2d2d0101010100150101,
    0x171305050217121200000000031008080808080800000f0f031001010808050500000000203d20203c3c2020,
    0x3e3e0c0c00220012131e001200003d5612122222121213132f2f131300070007131302170202171700130217,
    0x594141404014000014001414140d58141401010101010101571b1b3f3f0c01010c010c0c0c,
    0xa0a041b04041b1b000a040c0a0a01011b1b0606000a000000000d0d0d420642000a0d0d0d5a06060d0d0606,
    0x31044441010101043431a1a1a1a24240023000601010006000000000606232306060a0a30300a0a000a000a,
    0x105050503030003030303030505050548480505050547470505050546461a1a1a1a24240310031045451010,
    0x6060a30010a0a0a00000000011e000000000012002200121212012f01131313010101010015010101010103,
    0x60006010100000000000006230006]

theorem gamesPlain3300_valid : gamesPlain3300.Valid 33 10 := by decide +kernel

theorem gamesPlain3300_check : gamesPlain3300.check 19289 10000 = true := by decide +kernel

/-- **The game at `θ = 67 / 20`**, seven nodes, ratio `19393 / 10000`. -/
def gamesPlain3350 : EstimatesMiddle.Compact where
  n := 7
  s := 0
  t := 6
  lo := [0, 85847, 85847, 200000, 74860, 75469, 82320,
    85847, 0, 43440, 66900, 53080, 53820, 94200,
    85847, 43440, 0, 66900, 53080, 53820, 94200,
    200000, 66900, 66900, 0, 63400, 62040, 95020,
    74860, 53080, 53080, 63400, 0, 53440, 84740,
    75469, 53820, 53820, 62040, 53440, 0, 78160,
    82320, 94200, 94200, 95020, 84740, 78160, 0]
  hi := [0, 85847, 85847, 200000, 250781, 75469, 275772,
    85847, 0, 145524, 224115, 177818, 180297, 315570,
    85847, 145524, 0, 224115, 177818, 180297, 315570,
    200000, 224115, 224115, 0, 212390, 207834, 318317,
    250781, 177818, 177818, 212390, 0, 179024, 283879,
    75469, 180297, 180297, 207834, 179024, 0, 261836,
    275772, 315570, 315570, 318317, 283879, 261836, 0]
  tab := []
  tours := [[0, 4, 2, 5, 1, 3, 1, 6], [0, 5, 1, 4, 2, 3, 2, 6], [0, 4, 2, 1, 5, 3, 6],
    [0, 5, 2, 1, 4, 3, 6], [0, 4, 5, 2, 3, 1, 6], [0, 5, 4, 1, 2, 3, 2, 6],
    [0, 5, 1, 4, 1, 3, 2, 6], [0, 5, 4, 2, 1, 3, 1, 6], [0, 4, 3, 1, 5, 2, 6],
    [0, 5, 3, 1, 4, 2, 6], [0, 5, 3, 4, 2, 1, 6], [0, 4, 3, 2, 5, 1, 6], [0, 5, 1, 2, 4, 3, 6],
    [0, 4, 1, 2, 5, 3, 6], [0, 5, 2, 1, 3, 4, 6], [0, 5, 3, 4, 1, 2, 6], [0, 5, 1, 3, 2, 4, 6],
    [0, 4, 1, 3, 2, 5, 6], [0, 5, 3, 2, 4, 1, 6], [0, 4, 1, 5, 2, 3, 6], [0, 5, 4, 1, 2, 3, 6],
    [0, 5, 4, 2, 1, 3, 6], [0, 4, 2, 1, 3, 5, 6], [0, 5, 2, 4, 2, 3, 1, 6],
    [0, 5, 2, 4, 1, 3, 6], [0, 4, 5, 1, 3, 2, 6], [0, 4, 2, 3, 1, 5, 6],
    [0, 5, 3, 5, 2, 4, 1, 6], [0, 4, 3, 5, 3, 1, 2, 6], [0, 5, 2, 3, 1, 4, 6],
    [0, 1, 2, 3, 4, 0, 5, 6], [0, 2, 1, 3, 4, 0, 5, 6], [0, 5, 1, 4, 2, 3, 6],
    [0, 4, 1, 3, 1, 5, 2, 6], [0, 2, 4, 1, 5, 3, 6], [0, 5, 1, 3, 1, 4, 2, 6],
    [0, 4, 3, 4, 1, 5, 2, 6], [0, 2, 5, 1, 4, 3, 6], [0, 5, 3, 5, 1, 4, 2, 6],
    [0, 4, 2, 5, 1, 3, 6], [0, 5, 4, 3, 1, 2, 6], [0, 5, 3, 5, 2, 1, 4, 6],
    [0, 5, 2, 1, 2, 3, 4, 6], [0, 5, 3, 5, 1, 2, 4, 6], [0, 5, 2, 3, 2, 4, 1, 6],
    [0, 4, 3, 4, 2, 5, 1, 6], [0, 4, 2, 3, 2, 5, 1, 6], [0, 4, 1, 5, 2, 3, 2, 6],
    [0, 4, 3, 4, 1, 2, 5, 6], [0, 2, 3, 2, 1, 4, 5, 6], [0, 5, 3, 5, 4, 1, 2, 6],
    [0, 2, 1, 4, 5, 3, 6], [0, 5, 2, 1, 4, 2, 3, 6], [0, 4, 3, 4, 2, 1, 5, 6],
    [0, 5, 1, 2, 1, 3, 4, 6], [0, 5, 3, 5, 4, 2, 1, 6], [0, 1, 2, 4, 5, 3, 6],
    [0, 5, 1, 2, 4, 1, 3, 6], [0, 2, 3, 2, 4, 1, 5, 6], [0, 1, 3, 1, 4, 2, 5, 6],
    [0, 5, 2, 4, 1, 3, 1, 6], [0, 2, 3, 2, 5, 1, 4, 6], [0, 1, 3, 1, 5, 2, 4, 6],
    [0, 5, 4, 2, 3, 1, 6], [0, 5, 3, 1, 2, 4, 2, 6], [0, 4, 3, 1, 2, 5, 2, 6],
    [0, 5, 4, 1, 3, 2, 6], [0, 5, 3, 1, 4, 1, 2, 6], [0, 4, 3, 1, 5, 1, 2, 6],
    [0, 1, 4, 3, 2, 5, 6], [0, 5, 4, 3, 2, 1, 2, 6], [0, 1, 2, 3, 4, 5, 6],
    [0, 5, 3, 2, 1, 4, 6], [0, 2, 4, 3, 1, 5, 6], [0, 5, 4, 3, 1, 2, 1, 6],
    [0, 2, 1, 3, 4, 5, 6], [0, 1, 3, 1, 2, 4, 5, 6], [0, 5, 3, 1, 2, 4, 6],
    [0, 5, 1, 3, 2, 4, 1, 6], [0, 5, 2, 3, 1, 4, 1, 6], [0, 1, 4, 2, 5, 3, 6],
    [0, 2, 4, 1, 3, 5, 6], [0, 1, 5, 2, 4, 3, 6], [0, 2, 5, 1, 3, 4, 6], [0, 5, 2, 4, 3, 1, 6]]
  off := [0, 517, 157, 37, 7, 1, 0, 0]
  msk := digits [0x282888830302912830a18101850c1830311224a98a22449531850c14aa30a12b0586142660b0e2c68e1a3440,
    0x8888301448c1814890a224890a2302481830288181850c1818844a8288483030250a830a18101850c1818885,
    0xa141448c181850c181850c180c2860c0c0d0a2140d428188442818884280c48a140c0d0a2240d83028848302,
    0x41042040202080840804041080220402101040808402080220404101040808082080420404100c2860c0c48,
    0x804021080120402101040808402080120404101040808082080420404100820404204041020208100820404,
    0x104080940808012061020104080a40808022061020082040420404102020810082040402104204020208084,
    0x4021008408040410820204021004204022040410202081004204020208401102010804408020208801204011,
    0x2010202080410202204009020088100410202408820108101040440802408080120401100840804021082020,
    0x200881008408041020240882010810104042040240804011020108082040402104201020208082040404104,
    0x2022040210201081004204022040410202081008204042040410202081008204042040410202081004102021,
    0x120208000010808200000000000000808804200040220208001010808200410202102020810104080410,
    0x20002002000800000880420000000000000040480220004012020800000880820000000000000080080420,
    0x8088042000402202080010108082000000000000000000000000000000000000000000000000000000000008,
    0x4028022000400a02080000088082000000000000008008042000000a0208000010808200000000000000,
    0x80020002002000800000880420000000000,
    0x80028042000000a02080000108082000000000000100048042000001202080000108082000000,
    0x1200000020000000000800000000000000000000000200000000000000000000000,
    0x880820000000000000040480220004002020800000880820000000000000000000000000000000000000000,
    0x48022000000000000002008002000000000000000000082000000000000004028022000400202080000,
    0x1080000088042000000000000000000000000000000000000000000000000000000002008002000000a0008,
    0x80420000000000000040280220002002010800000880420000000000000040480220002002,
    0x2008002000000a00080000048022000000000000002008002000]
  pick := digits [0x5051e1e0f1e051e05051e4705460e2a1e452a2a030303030303030329290d0d030330300303030303030303,
    0xd03030f0d0d020d0d0d030329480d0d050505050532050f33330f3214051414051414143131141401010101,
    0x20235350c0c0c0c0c0c0c0c010d010303030103010102021434143405140f0f0f0f0505010f01090f0f050f,
    0x7151515164c15150007000007071f1f0a1f071f07071f4b074a0e361f490e36020202020c0c02022b2b0202,
    0xa0a0707000a000a0a0a000a0202020a02020202020202022b4d0202070707070737070a38380a3715071515,
    0x108010819191a1a101a101a101010101010191905190519000200020c0c0002000002021539153907150a0a,
    0x40400120101014e00001111111101011a1a1a1a0004000404041111111111111d1d1111041d040404040404,
    0x101040406060606050504170417070700000000000000040606044f00001010101001011d1d1d1d00000000,
    0x1818001818180d183b3b181801010101012601260222262613010113012002203a3a20200106010101190101,
    0x2012010102220909000a00001b1b165116160916000716161616090916160909000000001b1b1b1b0d501b1b,
    0x3d3d1313002300230101000900003c3c09092323090912122c2c1212000a000a121202220202222200120220,
    0x2d000b0c522d2d1800001800270c273e3e27270101010124242408032524241313011313130313,
    0xb0b032503032525000b0313130b060603250808000b000000000e530e0e080e000b0e0e0e0e08080e0e0808,
    0x4174040171717173f3f1c1c1c1c2828002100212f2f0021000800000808212108080b0b2e2e0b0b0054000b,
    0x606060604050404040404070606060644440606060643430606060642421c1c1c1c28280417041741410417,
    0x8080b2e010b0b0b000900070101000000000009072300090909052c01121212010101010019010101010404,
    0x80008052f00000000000008210008]

theorem gamesPlain3350_valid : gamesPlain3350.Valid 67 20 := by decide +kernel

theorem gamesPlain3350_check : gamesPlain3350.check 19393 10000 = true := by decide +kernel

/-- **The game at `θ = 17 / 5`**, seven nodes, ratio `487 / 250`. -/
def gamesPlain3400 : EstimatesMiddle.Compact where
  n := 7
  s := 0
  t := 6
  lo := [0, 85155, 85155, 200000, 75009, 76195, 81585,
    85155, 0, 44430, 65410, 53380, 53390, 92065,
    85155, 44430, 0, 65410, 53380, 53390, 92065,
    200000, 65410, 65410, 0, 62230, 60380, 92485,
    75009, 53380, 53380, 62230, 0, 53035, 83400,
    76195, 53390, 53390, 60380, 53035, 0, 77120,
    81585, 92065, 92065, 92485, 83400, 77120, 0]
  hi := [0, 289527, 85155, 680000, 75009, 259063, 277389,
    289527, 0, 151062, 222394, 181492, 181526, 313021,
    85155, 151062, 0, 222394, 181492, 181526, 313021,
    680000, 222394, 222394, 0, 211582, 205292, 314449,
    75009, 181492, 181492, 211582, 0, 180319, 283560,
    259063, 181526, 181526, 205292, 180319, 0, 262208,
    277389, 313021, 313021, 314449, 283560, 262208, 0]
  tab := []
  tours := [[0, 5, 2, 4, 1, 3, 1, 6], [0, 5, 4, 1, 2, 3, 2, 6], [0, 4, 2, 1, 5, 3, 6],
    [0, 5, 2, 1, 4, 3, 6], [0, 5, 3, 1, 4, 2, 6], [0, 4, 2, 1, 3, 5, 6], [0, 4, 3, 1, 5, 2, 6],
    [0, 5, 4, 2, 1, 3, 1, 6], [0, 4, 1, 5, 2, 3, 2, 6], [0, 5, 2, 1, 3, 4, 6],
    [0, 4, 3, 2, 5, 1, 6], [0, 4, 2, 5, 2, 3, 1, 6], [0, 4, 1, 5, 1, 3, 2, 6],
    [0, 4, 1, 2, 5, 3, 6], [0, 5, 1, 2, 4, 3, 6], [0, 5, 3, 4, 2, 1, 6], [0, 5, 3, 4, 1, 2, 6],
    [0, 5, 1, 4, 2, 3, 6], [0, 4, 2, 5, 1, 3, 6], [0, 5, 4, 1, 2, 3, 6], [0, 5, 4, 2, 1, 3, 6],
    [0, 5, 3, 2, 4, 1, 6], [0, 4, 3, 5, 3, 1, 2, 6], [0, 4, 3, 4, 2, 5, 1, 6],
    [0, 1, 2, 3, 4, 0, 5, 6], [0, 2, 1, 3, 4, 0, 5, 6], [0, 2, 4, 1, 5, 3, 6],
    [0, 4, 1, 5, 2, 3, 6], [0, 4, 1, 3, 1, 5, 2, 6], [0, 5, 3, 2, 1, 4, 6],
    [0, 2, 3, 2, 4, 1, 5, 6], [0, 5, 2, 4, 1, 3, 6], [0, 5, 1, 3, 1, 4, 2, 6],
    [0, 2, 5, 1, 4, 3, 6], [0, 2, 3, 2, 1, 4, 5, 6], [0, 5, 3, 5, 1, 4, 2, 6],
    [0, 5, 4, 3, 1, 2, 6], [0, 5, 2, 1, 2, 3, 4, 6], [0, 5, 3, 5, 4, 1, 2, 6],
    [0, 4, 1, 2, 5, 2, 3, 6], [0, 5, 3, 5, 1, 2, 4, 6], [0, 5, 3, 5, 4, 2, 1, 6],
    [0, 4, 2, 1, 5, 1, 3, 6], [0, 1, 3, 1, 4, 2, 5, 6], [0, 5, 3, 5, 2, 4, 1, 6],
    [0, 5, 2, 3, 2, 4, 1, 6], [0, 5, 1, 4, 2, 3, 2, 6], [0, 4, 3, 4, 1, 5, 2, 6],
    [0, 4, 2, 3, 2, 5, 1, 6], [0, 4, 2, 5, 1, 3, 1, 6], [0, 5, 4, 2, 3, 1, 6],
    [0, 5, 4, 1, 3, 2, 6], [0, 4, 3, 4, 1, 2, 5, 6], [0, 5, 3, 5, 2, 1, 4, 6],
    [0, 2, 1, 4, 5, 3, 6], [0, 4, 3, 4, 2, 1, 5, 6], [0, 5, 1, 2, 1, 3, 4, 6],
    [0, 1, 2, 4, 5, 3, 6], [0, 2, 3, 2, 5, 1, 4, 6], [0, 1, 3, 1, 5, 2, 4, 6],
    [0, 5, 3, 1, 2, 4, 2, 6], [0, 4, 3, 1, 2, 5, 2, 6], [0, 5, 3, 1, 4, 1, 2, 6],
    [0, 4, 3, 1, 5, 1, 2, 6], [0, 1, 4, 3, 2, 5, 6], [0, 5, 4, 3, 2, 1, 2, 6],
    [0, 1, 2, 3, 4, 5, 6], [0, 2, 4, 3, 1, 5, 6], [0, 5, 4, 3, 1, 2, 1, 6],
    [0, 2, 1, 3, 4, 5, 6], [0, 1, 3, 1, 2, 4, 5, 6], [0, 5, 3, 1, 2, 4, 6],
    [0, 1, 4, 2, 5, 3, 6], [0, 2, 4, 1, 3, 5, 6], [0, 1, 5, 2, 4, 3, 6], [0, 2, 5, 1, 3, 4, 6],
    [0, 5, 2, 4, 3, 1, 6]]
  off := [0, 517, 157, 37, 7, 1, 0, 0]
  msk := digits [0x282888830302912830a18101850c1830311224a98a22449531850c183030a12b0586142660b0e2c68e1a3448,
    0x8888301448c181489428248983030a183030a18301850c1818844a8288483030250a830a18101850c1818885,
    0xa141448c181850c181850c180c2860c0c0d0a2140d428188442818884280c48a140c0c2a2240d83028848302,
    0x41042050202080840804041080220402101040808402080220404101040808082080420410100c2860c0c48,
    0x804021080120402101040808402080120404101040808082080420410100820404204041020208100820404,
    0x104080840808204041020104080840808204041020082040420404102020810082040402104205020208084,
    0x4021008408020410802201021004204022040410202081004204024080420402102004408024080820404102,
    0x2010202080410202204009020088100410203028828140181040440802408080120401100840801021088120,
    0x200881008408041020240882010810104042040240804011020108082040402104201020208082040404104,
    0x2022040210201081004204022040410202081008204042040410202081008204042040410202081004102021,
    0x120208000010808200000000000000008804200000220208001000808200410202102020810104080410,
    0x20002002000800000880420000000000000040480220004012020800000880820000000000000080080420,
    0x88042000002202080010008082000000000000000000000000000000000000000000000000000000000048,
    0x4028022000400a02080000088082000000000000008008042000000a0208000010808200000000000000,
    0x280020002002000800000880420000000000,
    0x0,
    0x0,
    0x880820000000000001000480220004012020802000880820000000000000000000000000000000000000000,
    0x4048022000000000000002008002000000000000000008082000000000000084028022000000a02080010,
    0x1080000088042000000000000000000000000000000000000000000000000000000000028002000000a0088,
    0x480420000000000000040280220002002010800000880420000000000000040480220002002,
    0x2008002000000a00080000048022000000000000002008002000]
  pick := digits [0x101181810180118010118420141092518402525030303030303030335350d0d030334340303030303030303,
    0x30303100d0d0d0d0d0d03031d1d0d0d01010101012601103636262613011313011313132222131301010101,
    0x20237370e0e0e0e0e0e0e0e010d010103030103010102022727132701131010101001010110010410100110,
    0x714141405461414000700000707191905190519070719450744093819430938020202020e0e020228280202,
    0xf0f0707000f000f0f0f050f0202020f020202020202020228470202070707070729070f3939292914071414,
    0x10100000001000900000004052b0101011d0522000200020e0e0002000002022a2a142a07140f0f,
    0x100000000020500000001000500000000000000000000051d00000015051e0101011d0522,
    0x100000000080900010106020900000000,
    0x12121f1f001f0d122b2b1f1f0808080823230211021a23231111111111111e1e1e1e11110000000000000000,
    0x4040402021a040400050000000005490505040500050505050504040505040400000000002c0d0d0d482c2c,
    0x3a3a1b1b002000202e2e00040004000004042020040415152d2d1515000f000f15150202021a1a1a0404021a,
    0x1717170a0e4a17171212001212120e123b3b121208080808082f080603212f2f11080811081b031b,
    0xa0a032103032121000a031b1b0a060603210606000a00001717094b09090609000a09090909060609090606,
    0xb0b3c3c0b0b0b0b3232161616162424001c001c0808001c0006313106061c1c06060a0a30300a0a004c000a,
    0xc0c0c0c01010b0b0b0b07070c0c0c0c3f3f0c0c0c0c3e3e0c0c0c0c33331616161624240b0b0b0b3d3d0b0b,
    0x6060a30080a0a0a00040004012e000000000000042000040404012d01151515010101010732010101010033,
    0x600060808000000000631061c0006]

theorem gamesPlain3400_valid : gamesPlain3400.Valid 17 5 := by decide +kernel

theorem gamesPlain3400_check : gamesPlain3400.check 487 250 = true := by decide +kernel

/-- **The game at `θ = 69 / 20`**, seven nodes, ratio `19563 / 10000`. -/
def gamesPlain3450 : EstimatesMiddle.Compact where
  n := 7
  s := 0
  t := 6
  lo := [0, 84497, 84497, 200000, 75960, 78265, 81480,
    84497, 0, 46820, 64420, 54360, 53040, 90240,
    84497, 46820, 0, 64420, 54360, 53040, 90240,
    200000, 64420, 64420, 0, 61800, 58960, 90580,
    75960, 54360, 54360, 61800, 0, 52720, 83020,
    78265, 53040, 53040, 58960, 52720, 0, 77100,
    81480, 90240, 90240, 90580, 83020, 77100, 0]
  hi := [0, 84497, 84497, 200000, 262062, 78265, 281106,
    84497, 0, 161529, 222249, 187542, 182988, 311328,
    84497, 161529, 0, 222249, 187542, 182988, 311328,
    200000, 222249, 222249, 0, 213210, 203412, 312501,
    262062, 187542, 187542, 213210, 0, 181884, 286419,
    78265, 182988, 182988, 203412, 181884, 0, 265995,
    281106, 311328, 311328, 312501, 286419, 265995, 0]
  tab := []
  tours := [[0, 4, 2, 5, 1, 3, 1, 6], [0, 4, 1, 5, 2, 3, 2, 6], [0, 4, 2, 1, 5, 3, 6],
    [0, 4, 5, 1, 3, 2, 6], [0, 5, 2, 1, 4, 3, 6], [0, 4, 5, 2, 3, 1, 6], [0, 5, 3, 1, 4, 2, 6],
    [0, 5, 4, 1, 2, 3, 2, 6], [0, 5, 4, 2, 1, 3, 1, 6], [0, 4, 3, 1, 5, 2, 6],
    [0, 4, 3, 2, 5, 1, 6], [0, 5, 3, 4, 2, 1, 6], [0, 5, 2, 1, 3, 4, 6], [0, 5, 1, 4, 2, 3, 6],
    [0, 5, 1, 2, 4, 3, 6], [0, 4, 1, 5, 1, 3, 2, 6], [0, 5, 3, 4, 1, 2, 6],
    [0, 5, 1, 3, 2, 4, 6], [0, 4, 1, 3, 2, 5, 6], [0, 5, 2, 4, 1, 3, 6], [0, 4, 1, 2, 5, 3, 6],
    [0, 5, 4, 1, 2, 3, 6], [0, 5, 4, 2, 1, 3, 6], [0, 4, 2, 1, 3, 5, 6], [0, 5, 3, 2, 4, 1, 6],
    [0, 4, 2, 5, 2, 3, 1, 6], [0, 2, 5, 1, 4, 3, 6], [0, 4, 2, 3, 1, 5, 6],
    [0, 4, 3, 5, 3, 1, 2, 6], [0, 2, 4, 1, 5, 3, 6], [0, 5, 3, 5, 2, 4, 1, 6],
    [0, 1, 2, 3, 4, 0, 5, 6], [0, 2, 1, 3, 4, 0, 5, 6], [0, 5, 2, 3, 1, 4, 6],
    [0, 4, 1, 3, 1, 5, 2, 6], [0, 5, 3, 5, 1, 4, 2, 6], [0, 5, 1, 3, 1, 4, 2, 6],
    [0, 4, 1, 2, 5, 2, 3, 6], [0, 4, 2, 1, 5, 1, 3, 6], [0, 4, 1, 5, 2, 3, 6],
    [0, 4, 2, 5, 1, 3, 6], [0, 5, 4, 3, 1, 2, 6], [0, 5, 3, 5, 2, 1, 4, 6],
    [0, 5, 2, 1, 2, 3, 4, 6], [0, 5, 3, 5, 1, 2, 4, 6], [0, 2, 4, 1, 3, 5, 6],
    [0, 5, 2, 3, 2, 4, 1, 6], [0, 5, 1, 4, 2, 3, 2, 6], [0, 4, 2, 3, 2, 5, 1, 6],
    [0, 4, 3, 4, 1, 2, 5, 6], [0, 2, 3, 2, 1, 4, 5, 6], [0, 5, 3, 5, 4, 1, 2, 6],
    [0, 2, 1, 4, 5, 3, 6], [0, 4, 3, 4, 2, 1, 5, 6], [0, 5, 1, 2, 1, 3, 4, 6],
    [0, 5, 3, 5, 4, 2, 1, 6], [0, 1, 2, 4, 5, 3, 6], [0, 2, 4, 5, 3, 1, 6],
    [0, 2, 3, 2, 4, 1, 5, 6], [0, 1, 3, 1, 4, 2, 5, 6], [0, 1, 4, 2, 5, 3, 6],
    [0, 5, 2, 4, 1, 3, 1, 6], [0, 2, 3, 2, 5, 1, 4, 6], [0, 4, 3, 4, 1, 5, 2, 6],
    [0, 1, 3, 1, 5, 2, 4, 6], [0, 4, 3, 4, 2, 5, 1, 6], [0, 1, 5, 2, 4, 3, 6],
    [0, 5, 2, 4, 3, 1, 6], [0, 5, 4, 2, 3, 1, 6], [0, 5, 3, 1, 2, 4, 2, 6],
    [0, 4, 3, 1, 2, 5, 2, 6], [0, 5, 4, 1, 3, 2, 6], [0, 5, 3, 1, 4, 1, 2, 6],
    [0, 4, 3, 1, 5, 1, 2, 6], [0, 1, 4, 3, 2, 5, 6], [0, 5, 4, 3, 2, 1, 2, 6],
    [0, 1, 2, 3, 4, 5, 6], [0, 1, 4, 5, 3, 2, 6], [0, 5, 3, 2, 1, 4, 6], [0, 2, 4, 3, 1, 5, 6],
    [0, 5, 4, 3, 1, 2, 1, 6], [0, 2, 1, 3, 4, 5, 6], [0, 1, 3, 1, 2, 4, 5, 6],
    [0, 5, 3, 1, 2, 4, 6], [0, 4, 2, 3, 1, 5, 1, 6], [0, 4, 1, 3, 2, 5, 1, 6],
    [0, 4, 1, 5, 3, 2, 6], [0, 4, 2, 5, 3, 1, 6], [0, 5, 1, 4, 3, 2, 6], [0, 2, 5, 1, 3, 4, 6]]
  off := [0, 517, 157, 37, 7, 1, 0, 0]
  msk := digits [0x282888830302912830a18101850c1830311224a98a22449531850c14aa30a12b0586142660b0e2c68e1a3440,
    0x8888301448c1814890a224890a2302481830288181850c1818844a8288483030250a830a18101850c1818885,
    0xa141448c181850c181850c180c2860c0c0d0a2140d428188442818884280c48a140c0c2a2240d83028848302,
    0x41042050202080840804041082020402101040808402080220404101040808082080420410100c2860c0c48,
    0x804021082020402101040808402080120404101040808082080420410100820404204041020208100820404,
    0x104080940808012061020104080a40808022061020082040420404102020810082040402104205020208084,
    0x4021008408040410802204021004204022040410202081004204020208401102010804408020208801204011,
    0x2010202080410202204009020088100410202408822040101040440802400880120401100840804021080120,
    0x200881008408041020240882010810104042040240804011020108082040402104201020208082040404104,
    0x2022040210201081004204022040410202081008204042040410202081008204042040410202081004102021,
    0x120208000010808200000000000000008804200000220208001000808200410202102020810104080410,
    0x20002002000800000880420000000000000040480220004002020800000880820000000000000080080420,
    0x88042000002202080010008082000000000000000000000000000000000000000000000000000000000048,
    0x4028022000400202080000088082000000000000008008042000000a0208000010808200000000000000,
    0x280020002002000800000880420000000000,
    0x28042000000a02080000108082000000000000000048042000001202080000108082000000,
    0x12000000a0000000004800000000000000000000000200000000000000000000000,
    0x880820000000000000040480220004000020800000880820000000000000000000000000000000000000000,
    0x48022000000000000002008012000000000000000048082000000000000004028022000400002080000,
    0x108000008804200000000000000000000000000000000000000000000000000000000200800200000020008,
    0x480420000000000000040280220002002010800000880420000000000000040480220002002,
    0x2008002000000a00080000048022000000000000002008002000]
  pick := digits [0x7071f1f101f071f07071f4c074b0c2b1f4a2b2b04040404040404042a2a1414040431310404040404040404,
    0x404041014141414141404042a4e141407070707074d07103434333315070715071515153232151501070101,
    0x20235350e0e0e0e0e0e0e0e011501040404010d010102022525252507151010101007150110011010100110,
    0x81616161752161600080000080820200b2008200808205108500c36204f0c36020202020e0e02022c2c0202,
    0xb0b0816000b000b0b0b000b0202020b02020202020202022c530202080808080839080b3838373716080816,
    0x303010303031b1b111b111b111111110311030303030303001600020e0e0002000002022626262608160b0b,
    0x50500180f0f0f5400001212121201011b1b1b1b050500050505121212121212212112120521050505050505,
    0x1010105030f030f070705190519080800000000000000050101055500001111111101011121212100000000,
    0x13131313131313133b3b131301010101235623231d1d23230d0d0d0d0d0d0d0d3a3a0d0d0103010103030103,
    0x60603061d1d0606000b00001e1e172d17172d2d000b17171717060617170606000000001e571e1e3c3c1e1e,
    0x3e3e2727002400242f2f000600063d3d06062424060618182e2e18180039000b1818021d02021d1d06060606,
    0x43000a424241411300001300280e284040282801010101015801091a1a3f3f0d01010d0127041a,
    0xa0a041a04041a1a000a1a1a270a01011a1a0909000a000a00000c590c0c090c000a0c0c0c0c09090c0c0909,
    0x51945451919191944441c1c1c1c29290022002201010022000900000909222209090a0a30300a0a0043000a,
    0x30303030307050505050308030f030f4949030f030f48480f0f0f0f47471c1c1c1c29290519051946460519,
    0x9090a30010a0a0a00060000012f000000000006062400060606072e01181818010301010003010101010105,
    0x90009010100000000000009220009]

theorem gamesPlain3450_valid : gamesPlain3450.Valid 69 20 := by decide +kernel

theorem gamesPlain3450_check : gamesPlain3450.check 19563 10000 = true := by decide +kernel

/-- **The game at `θ = 7 / 2`**, seven nodes, ratio `4911 / 2500`. -/
def gamesPlain3500 : EstimatesMiddle.Compact where
  n := 7
  s := 0
  t := 6
  lo := [0, 17738, 17738, 40000, 16262, 16966, 19018,
    17738, 0, 10382, 13422, 11694, 11154, 18710,
    17738, 10382, 0, 13422, 11694, 11154, 18710,
    40000, 13422, 13422, 0, 12974, 12180, 18768,
    16262, 11694, 11694, 12974, 0, 12548, 17474,
    16966, 11154, 11154, 12180, 12548, 0, 16292,
    19018, 18710, 18710, 18768, 17474, 16292, 0]
  hi := [0, 17738, 17738, 40000, 16262, 59381, 66563,
    17738, 0, 36337, 46977, 40929, 39039, 65485,
    17738, 36337, 0, 46977, 40929, 39039, 65485,
    40000, 46977, 46977, 0, 45409, 42630, 65688,
    16262, 40929, 40929, 45409, 0, 43918, 61159,
    59381, 39039, 39039, 42630, 43918, 0, 57022,
    66563, 65485, 65485, 65688, 61159, 57022, 0]
  tab := []
  tours := [[0, 5, 3, 4, 2, 1, 6], [0, 4, 2, 5, 1, 3, 1, 6], [0, 5, 3, 4, 1, 2, 6],
    [0, 4, 1, 5, 2, 3, 2, 6], [0, 4, 2, 1, 5, 3, 6], [0, 5, 2, 1, 4, 3, 6],
    [0, 5, 3, 1, 4, 2, 6], [0, 4, 3, 1, 5, 2, 6], [0, 2, 1, 5, 3, 4, 6], [0, 4, 3, 2, 5, 1, 6],
    [0, 4, 2, 5, 2, 3, 1, 6], [0, 4, 1, 5, 1, 3, 2, 6], [0, 5, 4, 1, 2, 3, 6],
    [0, 5, 4, 2, 1, 3, 6], [0, 4, 1, 5, 2, 3, 6], [0, 5, 1, 2, 4, 3, 6], [0, 4, 1, 2, 5, 3, 6],
    [0, 2, 1, 4, 3, 5, 6], [0, 5, 2, 4, 1, 3, 6], [0, 4, 2, 1, 3, 5, 6], [0, 5, 3, 2, 4, 1, 6],
    [0, 5, 4, 1, 2, 3, 2, 6], [0, 5, 4, 2, 1, 3, 1, 6], [0, 5, 1, 4, 2, 3, 6],
    [0, 5, 2, 1, 3, 4, 6], [0, 4, 3, 5, 3, 1, 2, 6], [0, 4, 2, 5, 1, 3, 6],
    [0, 2, 4, 1, 5, 3, 6], [0, 5, 3, 5, 2, 4, 1, 6], [0, 1, 2, 3, 4, 0, 5, 6],
    [0, 2, 1, 3, 4, 0, 5, 6], [0, 4, 3, 5, 2, 1, 6], [0, 2, 5, 1, 4, 3, 6],
    [0, 4, 1, 3, 1, 5, 2, 6], [0, 5, 4, 3, 2, 1, 2, 6], [0, 5, 3, 5, 1, 4, 2, 6],
    [0, 5, 1, 3, 1, 4, 2, 6], [0, 4, 1, 2, 5, 2, 3, 6], [0, 4, 2, 1, 5, 1, 3, 6],
    [0, 5, 3, 5, 2, 1, 4, 6], [0, 5, 2, 1, 2, 3, 4, 6], [0, 5, 3, 5, 4, 1, 2, 6],
    [0, 5, 3, 5, 1, 2, 4, 6], [0, 5, 3, 5, 4, 2, 1, 6], [0, 1, 2, 4, 3, 5, 6],
    [0, 2, 4, 1, 3, 5, 6], [0, 4, 2, 3, 5, 1, 6], [0, 5, 4, 1, 3, 2, 6],
    [0, 4, 3, 4, 1, 2, 5, 6], [0, 2, 3, 2, 1, 4, 5, 6], [0, 2, 1, 4, 5, 3, 6],
    [0, 4, 3, 4, 2, 1, 5, 6], [0, 5, 1, 2, 1, 3, 4, 6], [0, 1, 2, 4, 5, 3, 6],
    [0, 2, 3, 2, 4, 1, 5, 6], [0, 1, 3, 1, 4, 2, 5, 6], [0, 1, 4, 2, 5, 3, 6],
    [0, 4, 2, 5, 3, 1, 6], [0, 5, 2, 3, 2, 4, 1, 6], [0, 5, 2, 4, 1, 3, 1, 6],
    [0, 2, 3, 2, 5, 1, 4, 6], [0, 4, 3, 4, 1, 5, 2, 6], [0, 1, 3, 1, 5, 2, 4, 6],
    [0, 4, 3, 4, 2, 5, 1, 6], [0, 1, 5, 2, 4, 3, 6], [0, 2, 5, 1, 3, 4, 6],
    [0, 4, 2, 3, 2, 5, 1, 6], [0, 5, 4, 2, 3, 1, 6], [0, 5, 3, 1, 2, 4, 2, 6],
    [0, 4, 3, 1, 2, 5, 2, 6], [0, 5, 3, 1, 4, 1, 2, 6], [0, 4, 3, 1, 5, 1, 2, 6],
    [0, 1, 4, 3, 2, 5, 6], [0, 1, 2, 3, 4, 5, 6], [0, 1, 4, 5, 3, 2, 6], [0, 5, 3, 2, 1, 4, 6],
    [0, 4, 1, 2, 3, 5, 3, 6], [0, 2, 4, 3, 1, 5, 6], [0, 5, 4, 3, 1, 2, 1, 6],
    [0, 2, 1, 3, 4, 5, 6], [0, 1, 3, 1, 2, 4, 5, 6], [0, 2, 4, 5, 3, 1, 6],
    [0, 5, 3, 1, 2, 4, 6], [0, 4, 2, 1, 3, 5, 3, 6], [0, 4, 1, 5, 3, 2, 6],
    [0, 5, 1, 4, 2, 3, 2, 6], [0, 5, 1, 4, 3, 2, 6], [0, 5, 2, 4, 3, 1, 6],
    [0, 4, 3, 1, 2, 5, 1, 6]]
  off := [0, 517, 157, 37, 7, 1, 0, 0]
  msk := digits [0x282888830302912830a18101850c1830311224a98a22449531850c183030a12b0586142660b0e2c688da3440,
    0x8888301448c18140d408240d81030a182834201081850c1818844a8288483030250a830a18101850c1818885,
    0xa141448c181850c181850c180c2860c0c0d0a2140d428188442818884280c48a140c0c2a2240d83028848302,
    0x41042050202080840804041080220402101040808442080220404101040808082080420410100c2860c0c48,
    0x804021080120402101040808422080120404101040808082080420410100820404204041020208100820404,
    0x104080840808012040410000080804208022060410082040420404102020810082040402104205020208084,
    0x4021008408040410802204021004204022040410202081004204034080401102812804408034080801204013,
    0x2010202080410202204009020088100410202408822040101040440802400880120401100840804021080120,
    0x200881008408041020340882010810104042040202884011020108082040402104201020208082040404104,
    0x2022040210201081004204022040410202081008204042040410202081008204042040410202081004102021,
    0x120208000010808200000000000000008804200000220208001000808200410202102020810104080410,
    0x20002002000800000880420000000000000040480220004000020800000880820000000000001080080420,
    0x88042000002202080010008082000000000000000000000000000000000000000000000000000000000048,
    0x4028022000400002080000088082000000000000088008042000000a0208000010808200000000000000,
    0x280020002002000800000880420000000000,
    0x8000000200100000000048042004401202000000108082000000,
    0x2028012002200a01080000048042000000000000000008002000000a0208001004808200,
    0x880820000000000000040480220004000020800000880820000000000000000000000000000000000000000,
    0x48022000000000000002008012000000000000000048082000000000000004028022000400002080000,
    0x108000008804200000000000000000000000000000000000000000000000000000000200800200000020008,
    0x800000480420000000000000040280220002002010800000880420000000000000040480220002002,
    0x2008002000000a00080000048022000000000000002028002000]
  pick := digits [0x2151d1d021d021d02151d49022218281d482828050505050505051027271010050530300505050505050505,
    0x50502021010101010100505274b101015151515294a1502323229290c0c0c0c0c0c0c0c31310c0c02020202,
    0x40433330f0f0f0f0f0f0f0f030e03050505030e0303044c252525250c0c020202020c0c0202020202020202,
    0xd0d0d0d13500d0d0000000000161e1e001e001e00161e4f004e08341e4d1834040404040f0f04042a2a0404,
    0xd0d00000000000000000404000004040404040404042a520404161616162b51160035352b2b0d0d0d0d,
    0x200000000020208110202020211110202020202020202011a01040f0f010401010453262626260d0d0000,
    0x11110011021100001111000000000000000000000000000000000000080800000000111108082c2c082c,
    0x20202020202000000000000000000000000080808080808000008081f1f0000081f1f1f00000000,
    0x12121212121212123737121203030303235423231b1b23230e17171717171717363617170000000000000000,
    0x60606061b1b0606000000001c1c132d13132d2d000013131313020613130606010101011c391c1c38381c1c,
    0x3c3c0e0e012401242e55012401063b3b06062424060614143a3a1414003900001414041b04041b1b06060606,
    0x10101010157010940403f3f1201011a011a1a1a3e3e1a1a030303030356030720203d3d0e03030e030e0e0e,
    0x90905050505202001090e0e0e09030320200707010901090101184107070741010918181858070718180707,
    0xa0a44440a0a0a0a4343191919192222012101210303012101070101070721210707090942420909011f0109,
    0x30b0b0b1515010a0a0a16160b0b0b0b47470b0b0b0b46460b0b0b0b2f2f1919191922220a0a0a0a45450a0a,
    0x707032e0309090901010101031401010101010601060106000603140314001403030303012e03030303032f,
    0x1070101030301010101010101210107]

theorem gamesPlain3500_valid : gamesPlain3500.Valid 7 2 := by decide +kernel

theorem gamesPlain3500_check : gamesPlain3500.check 4911 2500 = true := by decide +kernel

/-- **The game at `θ = 71 / 20`**, seven nodes, ratio `493 / 250`. -/
def gamesPlain3550 : EstimatesMiddle.Compact where
  n := 7
  s := 0
  t := 6
  lo := [0, 179292, 191760, 134240, 188080, 191762, 180720,
    179292, 0, 127960, 139740, 130520, 127960, 188860,
    191760, 127960, 0, 143880, 121540, 116860, 199200,
    134240, 139740, 143880, 0, 129720, 143880, 200000,
    188080, 130520, 121540, 129720, 0, 121540, 176340,
    191762, 127960, 116860, 143880, 121540, 0, 199200,
    180720, 188860, 199200, 200000, 176340, 199200, 0]
  hi := [0, 179292, 680748, 476552, 667684, 191762, 641556,
    179292, 0, 454258, 496077, 463346, 454258, 670453,
    680748, 454258, 0, 510774, 431467, 414853, 707160,
    476552, 496077, 510774, 0, 460506, 510774, 710000,
    667684, 463346, 431467, 460506, 0, 431467, 626007,
    191762, 454258, 414853, 510774, 431467, 0, 707160,
    641556, 670453, 707160, 710000, 626007, 707160, 0]
  tab := []
  tours := [[0, 4, 2, 5, 1, 3, 1, 6], [0, 5, 4, 2, 3, 1, 6], [0, 5, 4, 1, 3, 2, 6],
    [0, 5, 1, 2, 4, 3, 6], [0, 5, 2, 1, 4, 3, 6], [0, 4, 3, 2, 5, 1, 6], [0, 4, 3, 1, 5, 2, 6],
    [0, 5, 2, 1, 3, 4, 6], [0, 5, 4, 2, 1, 3, 6], [0, 5, 1, 2, 3, 4, 6], [0, 4, 5, 1, 2, 3, 6],
    [0, 4, 5, 2, 1, 3, 6], [0, 4, 1, 5, 2, 3, 2, 6], [0, 1, 3, 2, 4, 5, 6],
    [0, 1, 3, 1, 5, 4, 2, 6], [0, 2, 5, 1, 4, 3, 6], [0, 1, 5, 4, 3, 2, 6],
    [0, 4, 5, 2, 1, 3, 1, 6], [0, 4, 2, 5, 2, 3, 1, 6], [0, 5, 1, 3, 2, 4, 6],
    [0, 4, 1, 5, 1, 3, 2, 6], [0, 4, 5, 3, 1, 2, 6], [0, 4, 3, 5, 1, 2, 6],
    [0, 4, 3, 5, 2, 1, 6], [0, 4, 2, 5, 1, 3, 6], [0, 5, 2, 3, 1, 4, 6], [0, 5, 4, 3, 2, 1, 6],
    [0, 1, 5, 2, 4, 2, 3, 6], [0, 4, 1, 5, 2, 3, 6], [0, 5, 3, 4, 3, 2, 1, 6],
    [0, 4, 3, 4, 2, 1, 5, 6], [0, 4, 3, 4, 1, 2, 5, 6], [0, 4, 1, 2, 5, 1, 3, 6],
    [0, 4, 1, 3, 2, 5, 6], [0, 4, 2, 3, 1, 5, 6], [0, 1, 2, 4, 5, 3, 6],
    [0, 2, 4, 5, 1, 3, 1, 6], [0, 5, 3, 2, 4, 2, 1, 6], [0, 5, 1, 4, 3, 2, 6],
    [0, 4, 2, 1, 5, 3, 6], [0, 1, 5, 2, 4, 3, 6], [0, 4, 1, 2, 5, 3, 6],
    [0, 4, 2, 3, 2, 5, 1, 6], [0, 4, 1, 3, 1, 5, 2, 6], [0, 1, 5, 2, 3, 4, 6],
    [0, 4, 3, 4, 5, 1, 2, 6], [0, 1, 5, 4, 2, 3, 2, 6], [0, 4, 3, 4, 5, 2, 1, 6],
    [0, 2, 3, 1, 4, 5, 6], [0, 5, 3, 5, 4, 2, 1, 6], [0, 2, 4, 5, 1, 3, 6],
    [0, 4, 5, 3, 2, 1, 6], [0, 4, 3, 4, 2, 5, 1, 6], [0, 5, 2, 4, 3, 1, 6],
    [0, 2, 5, 1, 3, 4, 6], [0, 5, 2, 3, 2, 4, 1, 6], [0, 5, 3, 5, 1, 2, 4, 6],
    [0, 2, 3, 2, 1, 5, 4, 6], [0, 2, 1, 5, 4, 3, 6], [0, 5, 3, 5, 2, 1, 4, 6],
    [0, 1, 3, 1, 2, 5, 4, 6], [0, 1, 2, 5, 4, 3, 6], [0, 4, 1, 3, 2, 5, 1, 6],
    [0, 1, 3, 1, 2, 4, 5, 6], [0, 2, 4, 5, 3, 1, 6], [0, 2, 3, 2, 4, 5, 1, 6],
    [0, 1, 5, 4, 2, 3, 6], [0, 4, 5, 2, 3, 2, 1, 6], [0, 4, 3, 4, 1, 5, 2, 6],
    [0, 1, 3, 1, 5, 2, 4, 6], [0, 4, 3, 2, 5, 2, 1, 6], [0, 5, 3, 2, 1, 4, 1, 6],
    [0, 4, 3, 2, 1, 5, 1, 6], [0, 5, 3, 1, 4, 2, 6], [0, 5, 1, 3, 1, 4, 2, 6],
    [0, 4, 3, 2, 1, 5, 6], [0, 1, 5, 2, 3, 4, 3, 6], [0, 4, 3, 1, 2, 5, 6],
    [0, 2, 5, 4, 3, 1, 6], [0, 4, 3, 1, 2, 5, 1, 6], [0, 4, 2, 3, 1, 5, 1, 6],
    [0, 1, 3, 2, 4, 5, 2, 6], [0, 2, 3, 2, 5, 1, 4, 6], [0, 5, 1, 4, 2, 3, 2, 6]]
  off := [0, 517, 157, 37, 7, 1, 0, 0]
  msk := digits [0x28288893030a093030a18101850c1830311224a98a2660d181850c18303095830686133060d0e2c4ae162c48,
    0x8889301448c1814890a224890a230810a830091281850c18188442828848b030a08b030a18101850c1818884,
    0xa141448c1818508981850c180c2860c0c0d0a2140d428188442818884280c48a140c090a2248489228848302,
    0x41040210202080840804041082060402101040808042082020404101040808082080420404100c2860c0c48,
    0x804021082060402101040808022082020404101040808082080420404100820404204041020208100820404,
    0x104080802208012040410104080a44209022060410082040420404102020810082040402104011020208084,
    0x4021008408040410920604021004204022040410202081004204024008401102010804408020208801204011,
    0x210202080410202204009020088100410103020820108101040440802020880120401300840805021088120,
    0x202081010408041020240882010810104042040240084011020108082040402104011020208082040404104,
    0x2022040210201081004204022040410202081008204042040401202081008204042040410202081004102021,
    0x40020208000010808200000000000020808804200040220208001010808200410202102020810104080410,
    0x220002000010800000880420000000000000000480020004002000800000880820000000000000000000000,
    0x8088042008402202080010108082000000000000000000000000000000000000000000000000000000004048,
    0x2800200040020008000008808200000000000000000000000040020208000010808200000000000020,
    0x40280220002000010800000880420000000000,
    0x28042000000a02080000108082000000000000000048042000001202080400108082000000,
    0x2000000000000000000000000000000000000000012000000a0000000004800000,
    0x880820000000000000000480020004002000800000880820000000000000000000000000000000000000000,
    0x4048022000000000000000008000002400a02080010048082000000000000000028022000000a02080000,
    0x1080000088042000000000000000000000002000000000000000000000000000000000028012000000a0088,
    0x480420000000000000040280220002000010800000880420000000000000040480220002000,
    0x2008002000000a00080000048022000000000000002008012000,
    0x80000000800000000000000000000000000000000010000000800000000000000000000000000]
  pick := digits [0x101003060909092c0909092c090909091e1e090903030303030303033838272703031e1e0303030303030303,
    0x3a3a2d2d0a0a0a0a0a0a0a0a39390a0a05060610161609160303031603030328030303031e4b030303060606,
    0x4041f1f0404040404040404031b0303284c031b030327271b1b1b1b0a0a161616160a0a102e102e1010102d,
    0x40404041f4d040400000005111100050707070707070707070707071f1f070704040404040404043b3b2929,
    0x17170b0b11111111114e112f3d3d2f2f0b0b0b0b0b0b0b0b3c3c0b0b00050005171707170404041704040404,
    0x202020202020d0d0d30020202023030020219022121191900040000034f002000042929202020200b0b1717,
    0x10100001414015000000d212121020c0d22222200000001010100011313010101010d0d0101091322221313,
    0x20202020214021402020112011201010000000000000005003e0c3e000013131313020c1919191900000000,
    0x8080808080808083f3f080801020102151502150808231508080808080808080d0d08080202020200010202,
    0x41410e0e32320e0e00000000010100010151010101010d0d0101010101010101012401244040232323233131,
    0x2c521c1c000e010e102e010e0100111131150e0e151533254343333301240124010108080e0e243201014242,
    0x350034282834341800181800181818454518180c0c0c0c26260c060f0f44441c0c1c1c0c1c0f0f,
    0x505040f04040f0f00050f0f050506060f0f0606000500000000073607073636000507070707060607070606,
    0x11225251212120101011d151d1d1a1a00060006050c0006000000002b2b2b2b06062a2a2a2a050500050005,
    0x2020202010201010101010114140214484802140214474726261a101a1a1d151d1d1a1a1212011246460112,
    0x606050505050505000000002653000000003535004a004a494937370c372525020202020001020202020202,
    0x50500000000000000060006]

theorem gamesPlain3550_valid : gamesPlain3550.Valid 71 20 := by decide +kernel

theorem gamesPlain3550_check : gamesPlain3550.check 493 250 = true := by decide +kernel

/-- **The game at `θ = 18 / 5`**, seven nodes, ratio `3959 / 2000`. -/
def gamesPlain3600 : EstimatesMiddle.Compact where
  n := 7
  s := 0
  t := 6
  lo := [0, 37177, 38439, 25390, 40000, 38439, 36005,
    37177, 0, 27000, 28570, 24255, 27000, 38660,
    38439, 27000, 0, 28940, 24310, 25870, 39700,
    25390, 28570, 28940, 0, 25680, 28940, 39970,
    40000, 24255, 24310, 25680, 0, 24310, 36405,
    38439, 27000, 25870, 28940, 24310, 0, 39700,
    36005, 38660, 39700, 39970, 36405, 39700, 0]
  hi := [0, 37177, 38439, 91404, 144000, 38439, 129618,
    37177, 0, 97200, 102852, 87318, 97200, 139176,
    38439, 97200, 0, 104184, 87516, 93132, 142920,
    91404, 102852, 104184, 0, 92448, 104184, 143892,
    144000, 87318, 87516, 92448, 0, 87516, 131058,
    38439, 97200, 93132, 104184, 87516, 0, 142920,
    129618, 139176, 142920, 143892, 131058, 142920, 0]
  tab := []
  tours := [[0, 5, 4, 2, 3, 1, 6], [0, 5, 1, 4, 1, 3, 2, 6], [0, 5, 2, 1, 4, 3, 6],
    [0, 5, 2, 3, 4, 1, 6], [0, 5, 1, 2, 4, 3, 6], [0, 4, 3, 1, 5, 2, 6], [0, 5, 1, 3, 2, 4, 6],
    [0, 5, 2, 3, 1, 4, 6], [0, 2, 4, 5, 1, 3, 6], [0, 1, 5, 4, 3, 2, 6], [0, 4, 5, 2, 1, 3, 6],
    [0, 1, 3, 1, 5, 4, 2, 6], [0, 5, 2, 4, 2, 3, 1, 6], [0, 5, 2, 1, 3, 4, 6],
    [0, 4, 5, 1, 2, 3, 6], [0, 5, 1, 2, 3, 4, 6], [0, 4, 1, 5, 2, 3, 6],
    [0, 2, 5, 4, 1, 3, 1, 6], [0, 4, 2, 5, 1, 3, 6], [0, 5, 4, 2, 1, 3, 1, 6],
    [0, 4, 3, 5, 1, 2, 6], [0, 4, 3, 5, 2, 1, 6], [0, 5, 4, 2, 1, 3, 6], [0, 2, 5, 1, 4, 3, 6],
    [0, 5, 1, 4, 3, 2, 6], [0, 5, 2, 4, 3, 1, 6], [0, 4, 3, 2, 5, 1, 6], [0, 4, 2, 3, 1, 5, 6],
    [0, 5, 4, 3, 2, 1, 6], [0, 1, 5, 2, 4, 2, 3, 6], [0, 4, 1, 3, 2, 5, 6],
    [0, 4, 5, 3, 2, 1, 6], [0, 5, 3, 4, 3, 2, 1, 6], [0, 4, 3, 4, 2, 1, 5, 6],
    [0, 4, 3, 4, 1, 2, 5, 6], [0, 4, 3, 4, 5, 2, 1, 6], [0, 2, 5, 1, 4, 1, 3, 6],
    [0, 2, 4, 5, 3, 1, 6], [0, 5, 3, 1, 4, 2, 6], [0, 4, 2, 1, 5, 3, 6], [0, 4, 1, 2, 5, 3, 6],
    [0, 4, 1, 3, 1, 5, 2, 6], [0, 5, 3, 2, 4, 2, 1, 6], [0, 1, 5, 2, 4, 3, 6],
    [0, 2, 3, 2, 1, 5, 4, 6], [0, 4, 3, 4, 5, 1, 2, 6], [0, 1, 5, 4, 2, 3, 2, 6],
    [0, 1, 3, 1, 2, 5, 4, 6], [0, 4, 5, 1, 3, 2, 6], [0, 4, 5, 2, 3, 1, 6],
    [0, 5, 2, 3, 1, 4, 1, 6], [0, 5, 4, 1, 3, 2, 6], [0, 1, 3, 1, 2, 4, 5, 6],
    [0, 4, 3, 4, 1, 5, 2, 6], [0, 5, 1, 4, 2, 3, 2, 6], [0, 4, 3, 4, 2, 5, 1, 6],
    [0, 4, 2, 5, 1, 3, 1, 6], [0, 4, 2, 3, 2, 5, 1, 6], [0, 5, 3, 5, 1, 2, 4, 6],
    [0, 1, 5, 2, 3, 4, 6], [0, 2, 1, 5, 4, 3, 6], [0, 5, 3, 5, 2, 1, 4, 6],
    [0, 1, 2, 5, 4, 3, 6], [0, 5, 3, 5, 4, 2, 1, 6], [0, 1, 2, 4, 5, 3, 6],
    [0, 1, 5, 4, 2, 3, 6], [0, 5, 4, 2, 3, 2, 1, 6], [0, 2, 3, 2, 5, 1, 4, 6],
    [0, 1, 3, 1, 5, 2, 4, 6], [0, 1, 3, 2, 5, 0, 4, 6], [0, 5, 3, 2, 1, 4, 1, 6],
    [0, 5, 1, 3, 1, 4, 2, 6], [0, 4, 3, 2, 1, 5, 6], [0, 1, 5, 2, 3, 4, 3, 6],
    [0, 4, 3, 1, 2, 5, 6], [0, 2, 5, 4, 3, 1, 6], [0, 2, 5, 1, 3, 4, 3, 6],
    [0, 2, 3, 1, 5, 4, 6], [0, 1, 3, 2, 5, 4, 6], [0, 5, 1, 3, 2, 4, 1, 6],
    [0, 1, 3, 5, 4, 2, 6], [0, 5, 4, 2, 1, 6, 3, 6], [0, 1, 2, 4, 5, 6, 3, 6],
    [0, 1, 3, 2, 4, 5, 6], [0, 2, 3, 2, 4, 5, 1, 6], [0, 2, 4, 5, 1, 6, 3, 6],
    [0, 1, 5, 4, 2, 6, 3, 6], [0, 4, 1, 5, 2, 3, 2, 6], [0, 5, 2, 3, 4, 3, 1, 6],
    [0, 5, 1, 3, 4, 3, 2, 6], [0, 5, 2, 3, 2, 4, 1, 6]]
  off := [0, 517, 157, 37, 7, 1, 0, 0]
  msk := digits [0x28288893030a093030a18101850c1830311284a98a2660d111850c14283095830686133060d0e2c4ae162c48,
    0x8889301448c1814890a224890a2308483030888301850c18188442828848b030a08b030a18101850c1818884,
    0xa141448c1818508981850c180c2860c0c0d0a2140d0a2188442818884280c48a140c0d0a2248981228848b02,
    0x41040210202080840804041082060402101040808042082020404101040808082080420404100c2860c0c48,
    0x804021082060402101040808022082020404101040808082080420404100820404204041020208100820404,
    0x104080802208012040410104080204209022060410082040420404102020810082040402104011020208084,
    0x4021008408060410822204021004204022040410202081004204024008401102010804408020208801204011,
    0x210202080410202204009020088100410103020820108101040440802020880120401300840804021088120,
    0x200881008408041020240882010810104042040342884011020108082040402104011020208082040404104,
    0x2022040210201081004204022040410202081008204042040401202081008204042040410202081004102021,
    0x40020208000010808200000000000020808804200040220208001010808200410202102020810104080410,
    0x220002000010800000880420000000000000000480020004002020800000880820000000000000000000000,
    0x8088042008402202080010108082000000000000000000000000000000000000000000000000000000004048,
    0x2800200040020008000008808200000000000000000000000040020208000010808200000000000020,
    0x40280220002000010800000880420000000000,
    0x28042000000202080000108082000000000000108048042000001202080400108082000000,
    0x2000000a00000000000000000000000000000000012000000a0000000004800200,
    0x880820000000000000000480220044012020800000880820000000000000000000000000000000000000000,
    0x4048022000000000000000000002000000a02080010048002000000000000000028022002400a02080000,
    0x1080000088042000000000000000000000002000000000000000000000000000000002028012000000a0088,
    0xa010800000480420000000000000040280220002000010800000880420000000000000040480220002000,
    0x2008002000000a00080000048022000000000000002008002000,
    0x80000000800000000000000002000000000000000010000000800000000000000000000000000,
    0x200000]
  pick := digits [0x90904090f0f0f3b0f0f0f3b0f0f060f21210f0f04040404040404043a3a2727040421210404040404040404,
    0x3c3c2d2d0e0e0e0e0e0e0e0e2c2c0e0e0509050914140914040404140404042b040404042148040404050505,
    0x20222220202020202020202041d04040249041d040427271d1d1d1d0e0e141414140909092e092e0909092d,
    0x2020202224a020202030303111102030d0d0d0d0d0d0d0d0d0d070d22220d0d02020202020202023d3d2828,
    0x15150a0a11111111234b23233e3e23230a0a0a0a0a0a0a0a2f2f0a0a03030303151503150202021502020202,
    0x50505050b0b06062c4d303006060606060606001b1b060602020202024c022402022828242424240a0a1515,
    0x101004f000c1e1e1e1e01011b1b1b0103030303111111112f4e313107070707070707071e1e0707,
    0x1010303010101013333000c000c000000030003000000030332323200000606060601010707070700000000,
    0x161616521651161634341616050505050b0b000008080b5008080808080808081b1b08080101010100000101,
    0x540b0b08080b0b00000000000000000000000000003453000000000000000000130013132513254040253f,
    0x434310100000000b002e0000000013133f130b0b25251f1f42421f1f00130013000004080856085500004141,
    0x19381938191919372b2b37371212121212121212444412121836183618181835171735351010101010101010,
    0x30302170202171703031017030301051717050503030303000c060606450545000c0606000c010107070101,
    0xc2a2a0c0c0c000000201f20201c1c0129050503570505010519380505292905051a1a39391a1a03030303,
    0x1010101003300000000000001010101593001010101464618181c091c1c201f20201c1c0c0c000c5831000c,
    0x5051a391a1a031a012601261836010b0101191926470b472626035a03032a2a010101010000010101010303,
    0x1050105030301050101050505290505]

theorem gamesPlain3600_valid : gamesPlain3600.Valid 18 5 := by decide +kernel

theorem gamesPlain3600_check : gamesPlain3600.check 3959 2000 = true := by decide +kernel

/-- **The game at `θ = 73 / 20`**, seven nodes, ratio `19873 / 10000`. -/
def gamesPlain3650 : EstimatesMiddle.Compact where
  n := 7
  s := 0
  t := 6
  lo := [0, 185974, 192140, 128400, 200000, 192131, 178400,
    185974, 0, 134960, 140240, 121300, 134960, 190300,
    192140, 134960, 0, 142020, 121580, 129440, 195320,
    128400, 140240, 142020, 0, 125880, 142020, 195520,
    200000, 121300, 121580, 125880, 0, 121580, 179180,
    192131, 134960, 129440, 142020, 121580, 0, 195320,
    178400, 190300, 195320, 195520, 179180, 195320, 0]
  hi := [0, 185974, 701311, 468660, 730000, 192131, 651160,
    185974, 0, 492604, 511876, 442745, 492604, 694595,
    701311, 492604, 0, 518373, 443767, 472456, 712918,
    468660, 511876, 518373, 0, 459462, 518373, 713648,
    730000, 442745, 443767, 459462, 0, 443767, 654007,
    192131, 492604, 472456, 518373, 443767, 0, 712918,
    651160, 694595, 712918, 713648, 654007, 712918, 0]
  tab := []
  tours := [[0, 5, 4, 2, 3, 1, 6], [0, 5, 1, 4, 1, 3, 2, 6], [0, 5, 2, 1, 4, 3, 6],
    [0, 5, 2, 3, 4, 1, 6], [0, 5, 1, 2, 4, 3, 6], [0, 4, 3, 1, 5, 2, 6], [0, 5, 1, 3, 2, 4, 6],
    [0, 2, 4, 5, 1, 3, 6], [0, 1, 3, 1, 5, 4, 2, 6], [0, 1, 5, 4, 3, 2, 6],
    [0, 5, 2, 1, 3, 4, 6], [0, 4, 5, 2, 1, 3, 6], [0, 5, 2, 4, 2, 3, 1, 6],
    [0, 4, 5, 1, 2, 3, 6], [0, 5, 1, 2, 3, 4, 6], [0, 4, 1, 5, 2, 3, 6], [0, 4, 2, 3, 1, 5, 6],
    [0, 4, 2, 5, 1, 3, 6], [0, 5, 4, 2, 1, 3, 1, 6], [0, 4, 3, 5, 2, 1, 6],
    [0, 5, 4, 2, 1, 3, 6], [0, 2, 5, 1, 4, 3, 6], [0, 5, 2, 4, 3, 1, 6], [0, 4, 3, 2, 5, 1, 6],
    [0, 2, 5, 4, 3, 1, 6], [0, 5, 2, 1, 4, 1, 3, 6], [0, 5, 1, 4, 3, 2, 6],
    [0, 5, 4, 3, 2, 1, 6], [0, 4, 3, 4, 2, 1, 5, 6], [0, 4, 3, 5, 1, 2, 6],
    [0, 1, 5, 2, 4, 2, 3, 6], [0, 5, 2, 3, 1, 4, 6], [0, 4, 5, 3, 2, 1, 6],
    [0, 5, 3, 4, 3, 2, 1, 6], [0, 4, 3, 4, 1, 2, 5, 6], [0, 1, 3, 2, 4, 5, 6],
    [0, 5, 3, 1, 4, 2, 6], [0, 4, 2, 1, 5, 3, 6], [0, 2, 4, 5, 3, 1, 6],
    [0, 4, 1, 5, 2, 3, 2, 6], [0, 4, 1, 3, 1, 5, 2, 6], [0, 5, 3, 2, 4, 2, 1, 6],
    [0, 1, 5, 2, 4, 3, 6], [0, 2, 3, 2, 1, 5, 4, 6], [0, 4, 3, 4, 5, 1, 2, 6],
    [0, 1, 5, 4, 2, 3, 2, 6], [0, 4, 3, 4, 5, 2, 1, 6], [0, 4, 5, 1, 3, 2, 6],
    [0, 4, 1, 3, 2, 5, 6], [0, 5, 4, 1, 3, 2, 6], [0, 5, 3, 5, 4, 2, 1, 6],
    [0, 4, 3, 4, 1, 5, 2, 6], [0, 4, 3, 4, 2, 5, 1, 6], [0, 4, 2, 5, 1, 3, 1, 6],
    [0, 4, 2, 3, 2, 5, 1, 6], [0, 5, 3, 5, 1, 2, 4, 6], [0, 1, 5, 2, 3, 4, 6],
    [0, 4, 3, 2, 1, 5, 6], [0, 2, 1, 5, 4, 3, 6], [0, 4, 1, 2, 5, 3, 6],
    [0, 5, 3, 5, 2, 1, 4, 6], [0, 1, 3, 1, 2, 5, 4, 6], [0, 1, 2, 5, 4, 3, 6],
    [0, 2, 5, 4, 1, 3, 1, 6], [0, 5, 2, 3, 1, 4, 1, 6], [0, 1, 3, 1, 2, 4, 5, 6],
    [0, 1, 2, 4, 5, 3, 6], [0, 2, 3, 2, 4, 5, 1, 6], [0, 1, 5, 4, 2, 3, 6],
    [0, 5, 4, 2, 3, 2, 1, 6], [0, 2, 3, 2, 5, 1, 4, 6], [0, 1, 3, 1, 5, 2, 4, 6],
    [0, 1, 3, 2, 5, 0, 4, 6], [0, 5, 3, 2, 1, 4, 1, 6], [0, 5, 1, 3, 1, 4, 2, 6],
    [0, 1, 5, 2, 3, 4, 3, 6], [0, 4, 3, 1, 2, 5, 6], [0, 5, 2, 1, 3, 4, 3, 6],
    [0, 2, 3, 1, 5, 4, 6], [0, 5, 1, 3, 2, 4, 1, 6], [0, 1, 3, 5, 4, 2, 6],
    [0, 5, 4, 2, 1, 6, 3, 6], [0, 1, 2, 4, 5, 6, 3, 6], [0, 2, 4, 5, 1, 6, 3, 6],
    [0, 1, 5, 4, 2, 6, 3, 6], [0, 4, 5, 2, 3, 1, 6], [0, 5, 2, 3, 4, 3, 1, 6],
    [0, 5, 1, 3, 4, 3, 2, 6], [0, 5, 2, 3, 2, 4, 1, 6], [0, 5, 1, 4, 2, 3, 2, 6]]
  off := [0, 517, 157, 37, 7, 1, 0, 0]
  msk := digits [0x28281893030a093030a18101850c1830311284a98a2660d111850c18283095830686133060d0e2c4ae162c48,
    0x8889301448c1814890a224890a230810a830888301850c18188442828848b030a08b030a18101850c1818884,
    0xa141448c1818508981850c180c2860c0c0d0a2140d0a2188442818884280c48a140c0d0a2248981228848b02,
    0x41040210202080840802408082060402101040808042082020404101040808082080420404100c2860c0c48,
    0x804021082060402101040808022082020404101040808082080420404100820404204041020208100820404,
    0x104080802208012040410104080204209022060410082040420404102020810082040402104011020208084,
    0x4021008408060410922204021004204022040410202081004204024008401102010804408020208801204011,
    0x210202080410202204009020088100410103020820108101040440802020880120401300840804021088120,
    0x200881008408041020240882010810104042040342884011020108082040402104011020208082040404104,
    0x2022040210201081004204022040410202081008204042040401202081008204042040410202081004102021,
    0x40020208000010808200000000000020808804200040220208001010808200410202102020810104080410,
    0x220002000010800000880420000000000000000080020004002020800000880820000000000000000000000,
    0x8088042008402202080010108082000000000000000000000000000000000000000000000000000000004048,
    0x2800200040020008000008808200000000000000000000000040020208000010808200000000000020,
    0x40280220002000010800000880420000000000,
    0x28042000000a02080000108082000000000000108048042000001202080400108082000000,
    0x2000000800000000000000000000000000000000012000000a0000000004800000,
    0x880820000000000000000480220000012020800000880820000000000000000000000000000000000000000,
    0x4048022000000000000000000002000000a02080010048002000000000000000028022002400a02080000,
    0x1080000088042000000000000000000000002000000000000000000000000000000002028012000000a0088,
    0xa010800000480420000000000000040280220002000010800000880420000000000000040480220002000,
    0x2008002000000a00080000048022000000000000002008002000,
    0x80000000800000000000000002000000000000000010000000800000000000000000000000000,
    0x200000]
  pick := digits [0x90904090e0e0e380e0e0e380e0e060e1c1c0e0e04040404040404043737252504041c1c0404040404040404,
    0x3a3a2c2c0d0d0d0d0d0d0d0d2b2b0d0d050905091d1d0404091c04390404042a040404041c39040404050505,
    0x20222220202020202020202041e0404024b041e040425251e1e1e1e0d0d1d1d1d1d0909092d092d0909092c,
    0x2020202224c020202030303181802030a0a0a0a0a0a0a0a0a0a0a0a22220a0a02020202020202023c3c3b3b,
    0x13130b0b183f183f1818182e3e3e2e2e0b0b0b0b0b0b0b0b3d3d0b0b03030303131303130202021302020202,
    0x5050505080806062b4e2f2f06060606060606001010060602020202024d021902021919191919190b0b1313,
    0x101004f000c23303030010110101010000000000000000006060000000023230000060610100606,
    0x1010303010101013131000c000c000003030003000003030340014000000606060601011f1f1f1f00000000,
    0x1414145214511414414114140505050508080000070708500707070707070707101007070101010100000101,
    0x4343080807070808000000000000000000000000000023230000000000000000001200121226122642423232,
    0x46460f0f00000008002d00080000121232120808262620204545202000120012000004070754075300004444,
    0x16351635161616342a2a343411111111111111114747111127271a271a1a1a33151533330f0f0f0f0f0f0f0f,
    0x30302150202151503030f15030301051515050503030303000c060606480548000c0606000c01011f1f0101,
    0xc29290c0c0c000000212021211b1b01280505032705050105163505052828050517173636171703030303,
    0x1010101003100000000000001010101572f0101010149491a1a1b091b1b212021211b1b0c0c000c5655000c,
    0x505173617170317012401241a59010801011616244a084a2424035803032929010101010000010101010303,
    0x1050105030301050101050505280505]

theorem gamesPlain3650_valid : gamesPlain3650.Valid 73 20 := by decide +kernel

theorem gamesPlain3650_check : gamesPlain3650.check 19873 10000 = true := by decide +kernel

/-- **The game at `θ = 37 / 10`**, seven nodes, ratio `9969 / 5000`. -/
def gamesPlain3700 : EstimatesMiddle.Compact where
  n := 7
  s := 0
  t := 6
  lo := [0, 188010, 190918, 132170, 200000, 190920, 175470,
    188010, 0, 132030, 137470, 126210, 132030, 187410,
    190918, 132030, 0, 139570, 123450, 129410, 189760,
    132170, 137470, 139570, 0, 123750, 139570, 190850,
    200000, 126210, 123450, 123750, 0, 123450, 178550,
    190920, 132030, 129410, 139570, 123450, 0, 189760,
    175470, 187410, 189760, 190850, 178550, 189760, 0]
  hi := [0, 695637, 190918, 489029, 200000, 706404, 649239,
    695637, 0, 488511, 508639, 466977, 488511, 693417,
    190918, 488511, 0, 516409, 456765, 478817, 702112,
    489029, 508639, 516409, 0, 457875, 516409, 706145,
    200000, 466977, 456765, 457875, 0, 456765, 660635,
    706404, 488511, 478817, 516409, 456765, 0, 702112,
    649239, 693417, 702112, 706145, 660635, 702112, 0]
  tab := []
  tours := [[0, 5, 4, 2, 3, 1, 6], [0, 5, 1, 4, 1, 3, 2, 6], [0, 5, 2, 1, 4, 3, 6],
    [0, 5, 1, 2, 4, 3, 6], [0, 5, 2, 3, 4, 1, 6], [0, 4, 3, 1, 5, 2, 6], [0, 5, 2, 1, 3, 4, 6],
    [0, 5, 4, 1, 3, 2, 6], [0, 5, 4, 2, 1, 3, 6], [0, 5, 2, 4, 3, 1, 6], [0, 1, 5, 4, 3, 2, 6],
    [0, 5, 4, 2, 1, 3, 1, 6], [0, 4, 5, 2, 1, 3, 6], [0, 5, 1, 2, 3, 4, 6],
    [0, 4, 5, 1, 2, 3, 6], [0, 4, 1, 5, 2, 3, 6], [0, 4, 1, 3, 2, 5, 6], [0, 4, 2, 5, 1, 3, 6],
    [0, 5, 1, 3, 2, 4, 6], [0, 5, 2, 4, 2, 3, 1, 6], [0, 4, 5, 3, 1, 2, 6],
    [0, 4, 3, 5, 1, 2, 6], [0, 2, 5, 4, 3, 1, 6], [0, 4, 3, 5, 2, 1, 6], [0, 4, 3, 2, 5, 1, 6],
    [0, 2, 5, 1, 4, 1, 3, 6], [0, 5, 1, 4, 3, 2, 6], [0, 5, 4, 3, 2, 1, 6],
    [0, 1, 5, 2, 4, 2, 3, 6], [0, 5, 2, 3, 1, 4, 6], [0, 1, 3, 2, 4, 5, 6],
    [0, 2, 5, 1, 4, 3, 6], [0, 5, 3, 4, 3, 2, 1, 6], [0, 4, 3, 4, 2, 1, 5, 6],
    [0, 1, 5, 4, 2, 3, 2, 6], [0, 4, 3, 4, 1, 2, 5, 6], [0, 4, 2, 3, 1, 5, 6],
    [0, 2, 4, 5, 1, 3, 6], [0, 5, 1, 3, 4, 2, 6], [0, 5, 3, 2, 4, 2, 1, 6],
    [0, 4, 2, 1, 5, 3, 6], [0, 4, 1, 2, 5, 3, 6], [0, 2, 4, 5, 3, 1, 6],
    [0, 5, 1, 4, 2, 3, 2, 6], [0, 4, 2, 5, 1, 3, 1, 6], [0, 4, 1, 3, 1, 5, 2, 6],
    [0, 4, 3, 4, 5, 1, 2, 6], [0, 4, 3, 4, 5, 2, 1, 6], [0, 2, 3, 1, 4, 5, 6],
    [0, 5, 3, 5, 4, 2, 1, 6], [0, 4, 5, 3, 2, 1, 6], [0, 4, 3, 4, 1, 5, 2, 6],
    [0, 4, 3, 4, 2, 5, 1, 6], [0, 2, 5, 1, 3, 4, 6], [0, 4, 2, 3, 2, 5, 1, 6],
    [0, 5, 3, 5, 1, 2, 4, 6], [0, 1, 5, 2, 3, 4, 6], [0, 2, 3, 2, 1, 5, 4, 6],
    [0, 2, 1, 5, 4, 3, 6], [0, 1, 5, 2, 3, 4, 3, 6], [0, 5, 3, 5, 2, 1, 4, 6],
    [0, 1, 3, 1, 2, 5, 4, 6], [0, 1, 2, 5, 4, 3, 6], [0, 2, 5, 4, 1, 3, 1, 6],
    [0, 2, 5, 1, 3, 4, 3, 6], [0, 5, 2, 3, 1, 4, 1, 6], [0, 1, 3, 1, 2, 4, 5, 6],
    [0, 1, 2, 4, 5, 3, 6], [0, 1, 3, 1, 5, 4, 2, 6], [0, 2, 3, 2, 4, 5, 1, 6],
    [0, 1, 5, 4, 2, 3, 6], [0, 5, 4, 2, 3, 2, 1, 6], [0, 2, 3, 2, 5, 1, 4, 6],
    [0, 1, 3, 1, 5, 2, 4, 6], [0, 1, 5, 2, 4, 3, 6], [0, 5, 4, 3, 1, 2, 6],
    [0, 5, 3, 2, 1, 4, 1, 6], [0, 5, 3, 1, 4, 2, 6], [0, 4, 3, 2, 1, 5, 6],
    [0, 4, 3, 1, 2, 5, 6], [0, 5, 1, 3, 2, 4, 1, 6], [0, 5, 4, 2, 1, 6, 3, 6],
    [0, 1, 2, 4, 5, 6, 3, 6], [0, 2, 4, 5, 1, 6, 3, 6], [0, 1, 5, 4, 2, 6, 3, 6],
    [0, 4, 1, 5, 2, 3, 2, 6], [0, 4, 5, 2, 3, 1, 6], [0, 5, 2, 3, 4, 3, 1, 6],
    [0, 4, 5, 1, 3, 2, 6], [0, 5, 1, 3, 4, 3, 2, 6], [0, 5, 2, 3, 2, 4, 1, 6],
    [0, 5, 1, 3, 1, 4, 2, 6]]
  off := [0, 517, 157, 37, 7, 1, 0, 0]
  msk := digits [0x28288893030a093030a18101850c1830311224a98a2660d181850c18303095830686133060d0e2c4ae162c48,
    0x8889301448c1814890a224890a230810a830091281850c18188442828848b030a08b030a18101850c1818884,
    0xa141448c18185089818509180c2860c0c0d0a2140d428188442818884280c48a140c0d0a2248889228848b02,
    0x41040210202080840804041082060402101040808042082020404101040808082080420404100c2860c0c48,
    0x804021082060402101040808022082020404101040808082080420404100820404204041020208100820404,
    0x104080802208012040410104080844209022060410082040420404102020810082040402104011020208084,
    0x4021008408040410920604021004204022040410202081004204024008401102010804408020208801204011,
    0x210202080410202204009020088100410103020820108101040440802020880120401300840805021088120,
    0x200881008408041020240882010810104042040240084011020108082040402104011020208082040404104,
    0x2022040210201081004204022040410202081008204042040401202081008204042040402202081004102021,
    0x40020208000010808200000000000020808804200040220208001010808200410202102020810104080410,
    0x220002000010800000880420000000000000000480020004002020800000880820000000000000000000000,
    0x8088042000402202080010108082000000000000000000000000000000000000000000000000000000004048,
    0x2800200040020208000008808200000000000000000000000040020208000010808200000000000020,
    0x40280220002000010800000880420000000000,
    0x28042000000a02080000108082000000000000108048042000001202080410108082000000,
    0x2000000000000000000000000000000000000000012000000a0000000004800000,
    0x880820000000000000000480220004002000800000880820000000000000000000000000000000000000000,
    0x4048022000000000000000008002002400a02080010048082000000000000000028022000400a02080000,
    0x1080000088042000000000000000000000002000000000000000000000000000000002028012000000a0088,
    0x480420000000000000040280220002000010800000880420000000000000040480220002000,
    0x2008012000000a00080000048022000000000000002008012000,
    0x80000000800000000000000002000000000000000100000000800000000000000000000000000,
    0x200000]
  pick := digits [0xa0a030a0d0d0d380d0d0d380d0d0d0d21210d0d030303030303030337372828030321210303030303030303,
    0x3a3a2e2e0e0e0e0e0e0e0e0e39390e0e050a050a15150a15030303150303030303030303214e030303050505,
    0x20223230202020202020202031c03033b3b031c030328281c1c1c1c0e0e151515150a0a0a220a220a0a0a2e,
    0x2020202234f020202040404161602040606060606060606060606062323060602020202020202023c3c2929,
    0x17170c0c163f163f1616162f3e3e2f2f0c0c0c0c0c0c0c0c3d3d0c0c04090409171704170202021702020202,
    0x70707070707070710300707070730300707101010101d1d021902024040021902022929191919190c0c1717,
    0x101005000131010101001011024242400000000000000001212000000001e1e00000d1224241212,
    0x101040401010101070700130013000004040104000004040441014100001212121201011d1d1d1d00000000,
    0x3080852085108084242080800070007141407140808141408080808080808081e1e08080101010100000101,
    0x454522262525444400000000000000000022000000001e1e0000000000000000000b000b2a2a2a2a43433131,
    0x48480f0f000b000b0a22000b00000b0b310b0b0b1414322747473232000b000b000003252554255300004646,
    0x92c092c090909344a4a34341111111111111111494911112b2b1a2b1a1a1a331f1f33330f0f0f0f0f0f0f0f,
    0x404021f0202021f04040f1f04040105191f0505040402040909063506063535020406060606050506060505,
    0x13272709094b160b4b201420201b1b012d05050455050505052c2c05052d2d050518183636181804090409,
    0x10101010707001300090000010101015958010101014c4c1a1a1b0a1b1b201420201b1b1313001357560913,
    0x505183618180a18012601261a2b010b01010909265b0b264d4d045a04042727010101010000010101010404,
    0x10501050404010501010505052d0505]

theorem gamesPlain3700_valid : gamesPlain3700.Valid 37 10 := by decide +kernel

theorem gamesPlain3700_check : gamesPlain3700.check 9969 5000 = true := by decide +kernel

/-- **The game at `θ = 149 / 40`**, seven nodes, ratio `19969 / 10000`. -/
def gamesPlain3725 : EstimatesMiddle.Compact where
  n := 7
  s := 0
  t := 6
  lo := [0, 188875, 188880, 116360, 200000, 185987, 173760,
    188875, 0, 131520, 137280, 120360, 134120, 187520,
    188880, 131520, 0, 137280, 120360, 134120, 187520,
    116360, 137280, 137280, 0, 122280, 136440, 187600,
    200000, 120360, 120360, 122280, 0, 120240, 172640,
    185987, 134120, 134120, 136440, 120240, 0, 185200,
    173760, 187520, 187520, 187600, 172640, 185200, 0]
  hi := [0, 188875, 703578, 433441, 200000, 185987, 647256,
    188875, 0, 489912, 511368, 448341, 499597, 698512,
    703578, 489912, 0, 511368, 448341, 499597, 698512,
    433441, 511368, 511368, 0, 455493, 508239, 698810,
    200000, 448341, 448341, 455493, 0, 447894, 643084,
    185987, 499597, 499597, 508239, 447894, 0, 689870,
    647256, 698512, 698512, 698810, 643084, 689870, 0]
  tab := []
  tours := [[0, 5, 2, 4, 1, 3, 1, 6], [0, 5, 4, 1, 3, 2, 6], [0, 5, 1, 2, 4, 3, 6],
    [0, 5, 4, 2, 3, 1, 6], [0, 5, 2, 1, 4, 3, 6], [0, 4, 3, 1, 5, 2, 6], [0, 5, 3, 1, 4, 2, 6],
    [0, 5, 1, 4, 1, 3, 2, 6], [0, 5, 3, 2, 4, 1, 6], [0, 4, 3, 2, 5, 1, 6],
    [0, 2, 4, 1, 5, 3, 6], [0, 5, 2, 4, 2, 3, 1, 6], [0, 5, 1, 2, 3, 4, 6],
    [0, 4, 5, 1, 2, 3, 6], [0, 5, 2, 1, 3, 4, 6], [0, 2, 5, 4, 3, 1, 6], [0, 5, 2, 3, 1, 4, 6],
    [0, 4, 1, 5, 2, 3, 2, 6], [0, 4, 5, 2, 1, 3, 6], [0, 5, 1, 3, 2, 4, 6],
    [0, 1, 5, 4, 3, 2, 6], [0, 4, 2, 5, 1, 3, 6], [0, 2, 4, 1, 3, 5, 6], [0, 2, 5, 1, 4, 3, 6],
    [0, 4, 3, 5, 1, 2, 6], [0, 5, 1, 2, 4, 2, 3, 6], [0, 4, 3, 5, 2, 1, 6],
    [0, 5, 2, 1, 4, 1, 3, 6], [0, 5, 3, 4, 3, 1, 2, 6], [0, 5, 2, 4, 1, 3, 6],
    [0, 5, 1, 3, 1, 4, 2, 6], [0, 4, 1, 5, 2, 3, 6], [0, 4, 3, 4, 2, 1, 5, 6],
    [0, 4, 3, 4, 1, 2, 5, 6], [0, 4, 3, 4, 2, 5, 1, 6], [0, 4, 1, 3, 1, 5, 2, 6],
    [0, 2, 3, 2, 4, 1, 5, 6], [0, 1, 3, 1, 4, 2, 5, 6], [0, 5, 3, 5, 1, 4, 2, 6],
    [0, 5, 2, 3, 2, 4, 1, 6], [0, 4, 3, 4, 1, 5, 2, 6], [0, 5, 4, 3, 1, 2, 6],
    [0, 4, 3, 4, 5, 1, 2, 6], [0, 1, 5, 4, 2, 3, 2, 6], [0, 4, 3, 4, 5, 2, 1, 6],
    [0, 2, 5, 4, 1, 3, 1, 6], [0, 5, 3, 5, 2, 4, 1, 6], [0, 5, 1, 4, 2, 3, 2, 6],
    [0, 4, 2, 3, 2, 5, 1, 6], [0, 4, 2, 1, 5, 3, 6], [0, 5, 3, 5, 1, 2, 4, 6],
    [0, 2, 3, 2, 1, 5, 4, 6], [0, 2, 1, 5, 4, 3, 6], [0, 5, 1, 2, 3, 4, 3, 6],
    [0, 4, 1, 2, 5, 3, 6], [0, 5, 3, 5, 2, 1, 4, 6], [0, 1, 3, 1, 2, 5, 4, 6],
    [0, 1, 2, 5, 4, 3, 6], [0, 5, 2, 1, 3, 4, 3, 6], [0, 2, 3, 1, 4, 5, 4, 6],
    [0, 1, 3, 2, 4, 5, 4, 6], [0, 5, 1, 4, 2, 3, 6], [0, 1, 4, 2, 5, 3, 6],
    [0, 2, 3, 2, 5, 1, 4, 6], [0, 1, 3, 1, 5, 2, 4, 6], [0, 1, 5, 2, 4, 3, 6],
    [0, 4, 2, 5, 1, 3, 1, 6], [0, 5, 3, 1, 2, 4, 2, 6], [0, 5, 2, 3, 4, 3, 1, 6],
    [0, 5, 3, 1, 4, 1, 2, 6], [0, 5, 1, 3, 4, 3, 2, 6], [0, 4, 3, 2, 1, 5, 6],
    [0, 4, 3, 1, 2, 5, 6], [0, 5, 1, 3, 2, 4, 1, 6], [0, 5, 2, 3, 1, 4, 1, 6],
    [0, 5, 1, 4, 2, 6, 3, 6], [0, 2, 4, 1, 5, 6, 3, 6], [0, 4, 1, 5, 3, 2, 6],
    [0, 5, 2, 4, 1, 6, 3, 6], [0, 1, 4, 2, 5, 6, 3, 6], [0, 4, 2, 5, 3, 1, 6],
    [0, 5, 1, 4, 3, 2, 6], [0, 5, 2, 4, 3, 1, 6], [0, 5, 2, 3, 1, 6, 4, 6],
    [0, 5, 1, 3, 2, 6, 4, 6]]
  off := [0, 517, 157, 37, 7, 1, 0, 0]
  msk := digits [0x28288893030a093030a18101850c1830311284a98a22449531850c18b23095830686133060d0e2c68e162c48,
    0x8889301448c1814890a224890a2308489830889181850c18188442828848b030a08b030a18101850c1818884,
    0xa141448c181850c181850c180c2860c0c0c2a2140d0a2188442818884280c48a140c0d0a2240d0b028848b02,
    0x41040210202080840804041082060402101040808042082020404101040808082080420404100c2860c0c48,
    0x804021082060402101040808022082020404101040808082080420404100820404204041020208100820404,
    0x104080802208a04061020104080804209204061020082040420404102020810082040402104011020208084,
    0x4021008408040410902204021004204022040410202081004204020208401102010804408020208801204011,
    0x210202080410202204009020088100410203408820108101040440802028880120401100840804021088120,
    0x200881008408041020240880a04010104042040302084011020108082040402104011020208082040404104,
    0x2022040210201081004204022040410202081008204042040410202081008204042040410202081004102021,
    0x40020208000010808200000000000020808804200840220208001010808200410202102020810104080410,
    0x220002000010800000880420000000000000000480020004002020800000880820000000000000000000000,
    0x8088042008402202080010108082000000000000000000000000000000000000000000000000000000004048,
    0x2800200040020208000008808200000000000000000000000040020208000010808200000000000020,
    0x40280220002000010800000880420000000000,
    0x28042000000a02080000008002000000000000000048042000001202080000008002000000,
    0x12000000a00000000048000000000000000000000012000000a0208000004808200,
    0x880820000000000000040480220004012020800000880820000000000000000000000000000000000000000,
    0x48022000000000000002028002000000200000000048082000000000000004028022000400a02080000,
    0x1080000088042000000000000000000000000000000000000000000000000000000002008002000000a0088,
    0xa010800000480420000000000000040280220002000010800000880420000000000000040480220002000,
    0x2008012000000200080000048022000000000000002028012000,
    0x10000000000000000000000000000000000000000010000000000000000000000000000000000]
  pick := digits [0x141402140c0c0c0c0c0c0c0c0c0c0c0c20200c0c020202020202020232323131020220200202020202020202,
    0x34342a2a0d0d0d0d0d0d0d0d33330d0d05140514181814180202021802020202020202022047020202050505,
    0x40421210404040404040404021902023535021902021919191919190d0d181818180d0d2b2b142b1414142a,
    0x404040421480404000900090f0f000f0e0e0e0e0e0e0e0e0e0e0e0e21210e0e040404040404040437373636,
    0x1a1a0f0f2d2d0f2d0f0f0f2c39392c2c121212121212121238381212000f000f1a1a0f1a0404041a04040404,
    0x1010101010101013b3b0101101010101010010101010101001b00043a3a001b00041b1b1b1b1b1b12121a1a,
    0x30707034900002525000001072424010703030303030303033c3c0303131313131313030303030303,
    0x10101010707070701010b0b0b0b030300000000030300090707094a00001013131301071010101000000000,
    0xa1d1d4f1d4e1d1d25251d1d11111111264d26060a0a26260a0a0a4c0a4b0a0a24243d3d0101010103030101,
    0x80801060a0a0606080808080000161606060616000016161616060616160606000000002e5000083e3e2e2e,
    0x3f3f1f1f001e061e2f2f061e0606000006061e1e06060808272708080008000808080a0a0a0a0a0a03080a0a,
    0x22522222414122221515151515151515404015151111111128511128171728281f111f1f111f1717,
    0x909041704040417170505050505050517170505000900090b0b0c100554095300001313030b010710100107,
    0x30b43430b0b0b0303031c1c1c1c2929002300051111002300054242050523230505090930300909000f000f,
    0x10701010101030b030303030707010746460107010745450707070101011c1c1c1c29290b0b030b4444030b,
    0x50509300909090900060006082f000600000000061e061e0606082708270808010101010303010101010101,
    0x50000091100000000050505230005]

theorem gamesPlain3725_valid : gamesPlain3725.Valid 149 40 := by decide +kernel

theorem gamesPlain3725_check : gamesPlain3725.check 19969 10000 = true := by decide +kernel

/-- **Ratio `8863 / 5000` for every algorithm and every `θ ≥ 27 / 10`.** -/
theorem games_ge_2700 {θ : ℝ} (hθ : 27 / 10 ≤ θ) : GamesLower θ (8863 / 5000) := by
  intro A hsol
  simpa using EstimatesMiddle.Compact.ratio_ge_of_check gamesPlain2700_valid (by norm_num) (by norm_num)
    gamesPlain2700_check A hsol θ (by linarith) (by norm_num; linarith)

/-- **Ratio `1113 / 625` for every algorithm and every `θ ≥ 109 / 40`.** -/
theorem games_ge_2725 {θ : ℝ} (hθ : 109 / 40 ≤ θ) : GamesLower θ (1113 / 625) := by
  intro A hsol
  simpa using EstimatesMiddle.Compact.ratio_ge_of_check gamesPlain2725_valid (by norm_num) (by norm_num)
    gamesPlain2725_check A hsol θ (by linarith) (by norm_num; linarith)

/-- **Ratio `1789 / 1000` for every algorithm and every `θ ≥ 11 / 4`.** -/
theorem games_ge_2750 {θ : ℝ} (hθ : 11 / 4 ≤ θ) : GamesLower θ (1789 / 1000) := by
  intro A hsol
  simpa using EstimatesMiddle.Compact.ratio_ge_of_check gamesPlain2750_valid (by norm_num) (by norm_num)
    gamesPlain2750_check A hsol θ (by linarith) (by norm_num; linarith)

/-- **Ratio `1122 / 625` for every algorithm and every `θ ≥ 111 / 40`.** -/
theorem games_ge_2775 {θ : ℝ} (hθ : 111 / 40 ≤ θ) : GamesLower θ (1122 / 625) := by
  intro A hsol
  simpa using EstimatesMiddle.Compact.ratio_ge_of_check gamesPlain2775_valid (by norm_num) (by norm_num)
    gamesPlain2775_check A hsol θ (by linarith) (by norm_num; linarith)

/-- **Ratio `18053 / 10000` for every algorithm and every `θ ≥ 14 / 5`.** -/
theorem games_ge_2800 {θ : ℝ} (hθ : 14 / 5 ≤ θ) : GamesLower θ (18053 / 10000) := by
  intro A hsol
  simpa using EstimatesMiddle.Compact.ratio_ge_of_check gamesPlain2800_valid (by norm_num) (by norm_num)
    gamesPlain2800_check A hsol θ (by linarith) (by norm_num; linarith)

/-- **Ratio `18207 / 10000` for every algorithm and every `θ ≥ 57 / 20`.** -/
theorem games_ge_2850 {θ : ℝ} (hθ : 57 / 20 ≤ θ) : GamesLower θ (18207 / 10000) := by
  intro A hsol
  simpa using EstimatesMiddle.Compact.ratio_ge_of_check gamesPlain2850_valid (by norm_num) (by norm_num)
    gamesPlain2850_check A hsol θ (by linarith) (by norm_num; linarith)

/-- **Ratio `3673 / 2000` for every algorithm and every `θ ≥ 29 / 10`.** -/
theorem games_ge_2900 {θ : ℝ} (hθ : 29 / 10 ≤ θ) : GamesLower θ (3673 / 2000) := by
  intro A hsol
  simpa using EstimatesMiddle.Compact.ratio_ge_of_check gamesPlain2900_valid (by norm_num) (by norm_num)
    gamesPlain2900_check A hsol θ (by linarith) (by norm_num; linarith)

/-- **Ratio `9257 / 5000` for every algorithm and every `θ ≥ 59 / 20`.** -/
theorem games_ge_2950 {θ : ℝ} (hθ : 59 / 20 ≤ θ) : GamesLower θ (9257 / 5000) := by
  intro A hsol
  simpa using EstimatesMiddle.Compact.ratio_ge_of_check gamesPlain2950_valid (by norm_num) (by norm_num)
    gamesPlain2950_check A hsol θ (by linarith) (by norm_num; linarith)

/-- **Ratio `9331 / 5000` for every algorithm and every `θ ≥ 3`.** -/
theorem games_ge_3000 {θ : ℝ} (hθ : 3 ≤ θ) : GamesLower θ (9331 / 5000) := by
  intro A hsol
  simpa using EstimatesMiddle.Compact.ratio_ge_of_check gamesPlain3000_valid (by norm_num) (by norm_num)
    gamesPlain3000_check A hsol θ (by linarith) (by norm_num; linarith)

/-- **Ratio `939 / 500` for every algorithm and every `θ ≥ 61 / 20`.** -/
theorem games_ge_3050 {θ : ℝ} (hθ : 61 / 20 ≤ θ) : GamesLower θ (939 / 500) := by
  intro A hsol
  simpa using EstimatesMiddle.Compact.ratio_ge_of_check gamesPlain3050_valid (by norm_num) (by norm_num)
    gamesPlain3050_check A hsol θ (by linarith) (by norm_num; linarith)

/-- **Ratio `18859 / 10000` for every algorithm and every `θ ≥ 31 / 10`.** -/
theorem games_ge_3100 {θ : ℝ} (hθ : 31 / 10 ≤ θ) : GamesLower θ (18859 / 10000) := by
  intro A hsol
  simpa using EstimatesMiddle.Compact.ratio_ge_of_check gamesPlain3100_valid (by norm_num) (by norm_num)
    gamesPlain3100_check A hsol θ (by linarith) (by norm_num; linarith)

/-- **Ratio `9491 / 5000` for every algorithm and every `θ ≥ 63 / 20`.** -/
theorem games_ge_3150 {θ : ℝ} (hθ : 63 / 20 ≤ θ) : GamesLower θ (9491 / 5000) := by
  intro A hsol
  simpa using EstimatesMiddle.Compact.ratio_ge_of_check gamesPlain3150_valid (by norm_num) (by norm_num)
    gamesPlain3150_check A hsol θ (by linarith) (by norm_num; linarith)

/-- **Ratio `19103 / 10000` for every algorithm and every `θ ≥ 16 / 5`.** -/
theorem games_ge_3200 {θ : ℝ} (hθ : 16 / 5 ≤ θ) : GamesLower θ (19103 / 10000) := by
  intro A hsol
  simpa using EstimatesMiddle.Compact.ratio_ge_of_check gamesPlain3200_valid (by norm_num) (by norm_num)
    gamesPlain3200_check A hsol θ (by linarith) (by norm_num; linarith)

/-- **Ratio `19197 / 10000` for every algorithm and every `θ ≥ 13 / 4`.** -/
theorem games_ge_3250 {θ : ℝ} (hθ : 13 / 4 ≤ θ) : GamesLower θ (19197 / 10000) := by
  intro A hsol
  simpa using EstimatesMiddle.Compact.ratio_ge_of_check gamesPlain3250_valid (by norm_num) (by norm_num)
    gamesPlain3250_check A hsol θ (by linarith) (by norm_num; linarith)

/-- **Ratio `19289 / 10000` for every algorithm and every `θ ≥ 33 / 10`.** -/
theorem games_ge_3300 {θ : ℝ} (hθ : 33 / 10 ≤ θ) : GamesLower θ (19289 / 10000) := by
  intro A hsol
  simpa using EstimatesMiddle.Compact.ratio_ge_of_check gamesPlain3300_valid (by norm_num) (by norm_num)
    gamesPlain3300_check A hsol θ (by linarith) (by norm_num; linarith)

/-- **Ratio `19393 / 10000` for every algorithm and every `θ ≥ 67 / 20`.** -/
theorem games_ge_3350 {θ : ℝ} (hθ : 67 / 20 ≤ θ) : GamesLower θ (19393 / 10000) := by
  intro A hsol
  simpa using EstimatesMiddle.Compact.ratio_ge_of_check gamesPlain3350_valid (by norm_num) (by norm_num)
    gamesPlain3350_check A hsol θ (by linarith) (by norm_num; linarith)

/-- **Ratio `487 / 250` for every algorithm and every `θ ≥ 17 / 5`.** -/
theorem games_ge_3400 {θ : ℝ} (hθ : 17 / 5 ≤ θ) : GamesLower θ (487 / 250) := by
  intro A hsol
  simpa using EstimatesMiddle.Compact.ratio_ge_of_check gamesPlain3400_valid (by norm_num) (by norm_num)
    gamesPlain3400_check A hsol θ (by linarith) (by norm_num; linarith)

/-- **Ratio `19563 / 10000` for every algorithm and every `θ ≥ 69 / 20`.** -/
theorem games_ge_3450 {θ : ℝ} (hθ : 69 / 20 ≤ θ) : GamesLower θ (19563 / 10000) := by
  intro A hsol
  simpa using EstimatesMiddle.Compact.ratio_ge_of_check gamesPlain3450_valid (by norm_num) (by norm_num)
    gamesPlain3450_check A hsol θ (by linarith) (by norm_num; linarith)

/-- **Ratio `4911 / 2500` for every algorithm and every `θ ≥ 7 / 2`.** -/
theorem games_ge_3500 {θ : ℝ} (hθ : 7 / 2 ≤ θ) : GamesLower θ (4911 / 2500) := by
  intro A hsol
  simpa using EstimatesMiddle.Compact.ratio_ge_of_check gamesPlain3500_valid (by norm_num) (by norm_num)
    gamesPlain3500_check A hsol θ (by linarith) (by norm_num; linarith)

/-- **Ratio `493 / 250` for every algorithm and every `θ ≥ 71 / 20`.** -/
theorem games_ge_3550 {θ : ℝ} (hθ : 71 / 20 ≤ θ) : GamesLower θ (493 / 250) := by
  intro A hsol
  simpa using EstimatesMiddle.Compact.ratio_ge_of_check gamesPlain3550_valid (by norm_num) (by norm_num)
    gamesPlain3550_check A hsol θ (by linarith) (by norm_num; linarith)

/-- **Ratio `3959 / 2000` for every algorithm and every `θ ≥ 18 / 5`.** -/
theorem games_ge_3600 {θ : ℝ} (hθ : 18 / 5 ≤ θ) : GamesLower θ (3959 / 2000) := by
  intro A hsol
  simpa using EstimatesMiddle.Compact.ratio_ge_of_check gamesPlain3600_valid (by norm_num) (by norm_num)
    gamesPlain3600_check A hsol θ (by linarith) (by norm_num; linarith)

/-- **Ratio `19873 / 10000` for every algorithm and every `θ ≥ 73 / 20`.** -/
theorem games_ge_3650 {θ : ℝ} (hθ : 73 / 20 ≤ θ) : GamesLower θ (19873 / 10000) := by
  intro A hsol
  simpa using EstimatesMiddle.Compact.ratio_ge_of_check gamesPlain3650_valid (by norm_num) (by norm_num)
    gamesPlain3650_check A hsol θ (by linarith) (by norm_num; linarith)

/-- **Ratio `9969 / 5000` for every algorithm and every `θ ≥ 37 / 10`.** -/
theorem games_ge_3700 {θ : ℝ} (hθ : 37 / 10 ≤ θ) : GamesLower θ (9969 / 5000) := by
  intro A hsol
  simpa using EstimatesMiddle.Compact.ratio_ge_of_check gamesPlain3700_valid (by norm_num) (by norm_num)
    gamesPlain3700_check A hsol θ (by linarith) (by norm_num; linarith)

/-- **Ratio `19969 / 10000` for every algorithm and every `θ ≥ 149 / 40`.** -/
theorem games_ge_3725 {θ : ℝ} (hθ : 149 / 40 ≤ θ) : GamesLower θ (19969 / 10000) := by
  intro A hsol
  simpa using EstimatesMiddle.Compact.ratio_ge_of_check gamesPlain3725_valid (by norm_num) (by norm_num)
    gamesPlain3725_check A hsol θ (by linarith) (by norm_num; linarith)

end games

/-! ## The bound -/

open MobilityMatters.Survey.OnlineExploration.EstimatesDebt (debtBound debtStepBound DebtRange transferBound_le_debtBound)
open MobilityMatters.Survey.OnlineExploration.EstimatesTransfer (transferBound transferStepBound targetsBound_le_transferBound)
open MobilityMatters.Survey.OnlineExploration.EstimatesTargets (targetsBound targetsRoot)
open MobilityMatters.Survey.OnlineExploration.EstimatesFree (freeBound freeStep)
open MobilityMatters.Survey.OnlineExploration.EstimatesUpper (upperBest upperStep targetsBound_le_upperBest)

/-- The pairs `(θ₀, v)` of games used here: nine of `EstimatesTransfer` and `EstimatesDebt`, the `24` games of this file, and the one of
`EstimatesUpper` with the ratio `2`. -/
noncomputable def gamesTable : List (ℝ × ℝ) :=
  [(12 / 5, 1081 / 625), (97 / 40, 8657 / 5000), (49 / 20, 8661 / 5000), (493 / 200, 347 / 200), (5 / 2, 1741 / 1000), (51 / 20, 1749 / 1000),
   (13 / 5, 439 / 250), (53 / 20, 141 / 80), (107 / 40, 1767 / 1000), (27 / 10, 8863 / 5000), (109 / 40, 1113 / 625), (11 / 4, 1789 / 1000),
   (111 / 40, 1122 / 625), (14 / 5, 18053 / 10000), (57 / 20, 18207 / 10000), (29 / 10, 3673 / 2000), (59 / 20, 9257 / 5000), (3, 9331 / 5000),
   (61 / 20, 939 / 500), (31 / 10, 18859 / 10000), (63 / 20, 9491 / 5000), (16 / 5, 19103 / 10000), (13 / 4, 19197 / 10000), (33 / 10, 19289 / 10000),
   (67 / 20, 19393 / 10000), (17 / 5, 487 / 250), (69 / 20, 19563 / 10000), (7 / 2, 4911 / 2500), (71 / 20, 493 / 250), (18 / 5, 3959 / 2000),
   (73 / 20, 19873 / 10000), (37 / 10, 9969 / 5000), (149 / 40, 19969 / 10000), (941 / 251, 2)]

/-- Every pair of the table is a lower bound at its `θ₀`. -/
theorem gamesTable_lower : ∀ p ∈ gamesTable, 0 < p.1 ∧ GamesLower p.1 p.2 := by
  unfold gamesTable
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by norm_num, fun A hsol => EstimatesDebt.ratio_ge_debtB A hsol _ le_rfl⟩
  · exact ⟨by norm_num, fun A hsol => EstimatesDebt.ratio_ge_debtC A hsol _ le_rfl⟩
  · exact ⟨by norm_num, fun A hsol => EstimatesTransfer.ratio_ge_transferA A hsol _ le_rfl⟩
  · exact ⟨by norm_num, fun A hsol => EstimatesTransfer.ratio_ge_transferB A hsol _ le_rfl⟩
  · exact ⟨by norm_num, fun A hsol => EstimatesTransfer.ratio_ge_transferC A hsol _ le_rfl⟩
  · exact ⟨by norm_num, fun A hsol => EstimatesTransfer.ratio_ge_transferD A hsol _ le_rfl⟩
  · exact ⟨by norm_num, fun A hsol => EstimatesTransfer.ratio_ge_transferE A hsol _ le_rfl⟩
  · exact ⟨by norm_num, fun A hsol => EstimatesTransfer.ratio_ge_transferF A hsol _ le_rfl⟩
  · exact ⟨by norm_num, fun A hsol => EstimatesDebt.ratio_ge_debtD A hsol _ le_rfl⟩
  · exact ⟨by norm_num, games_ge_2700 le_rfl⟩
  · exact ⟨by norm_num, games_ge_2725 le_rfl⟩
  · exact ⟨by norm_num, games_ge_2750 le_rfl⟩
  · exact ⟨by norm_num, games_ge_2775 le_rfl⟩
  · exact ⟨by norm_num, games_ge_2800 le_rfl⟩
  · exact ⟨by norm_num, games_ge_2850 le_rfl⟩
  · exact ⟨by norm_num, games_ge_2900 le_rfl⟩
  · exact ⟨by norm_num, games_ge_2950 le_rfl⟩
  · exact ⟨by norm_num, games_ge_3000 le_rfl⟩
  · exact ⟨by norm_num, games_ge_3050 le_rfl⟩
  · exact ⟨by norm_num, games_ge_3100 le_rfl⟩
  · exact ⟨by norm_num, games_ge_3150 le_rfl⟩
  · exact ⟨by norm_num, games_ge_3200 le_rfl⟩
  · exact ⟨by norm_num, games_ge_3250 le_rfl⟩
  · exact ⟨by norm_num, games_ge_3300 le_rfl⟩
  · exact ⟨by norm_num, games_ge_3350 le_rfl⟩
  · exact ⟨by norm_num, games_ge_3400 le_rfl⟩
  · exact ⟨by norm_num, games_ge_3450 le_rfl⟩
  · exact ⟨by norm_num, games_ge_3500 le_rfl⟩
  · exact ⟨by norm_num, games_ge_3550 le_rfl⟩
  · exact ⟨by norm_num, games_ge_3600 le_rfl⟩
  · exact ⟨by norm_num, games_ge_3650 le_rfl⟩
  · exact ⟨by norm_num, games_ge_3700 le_rfl⟩
  · exact ⟨by norm_num, games_ge_3725 le_rfl⟩
  · exact ⟨by norm_num, fun A hsol => EstimatesUpper.ratio_ge_upperI A hsol _ le_rfl⟩

/-- The best value at `θ` of the pairs of a list, each moved to `θ` by `GamesLower.move`. -/
noncomputable def gamesEnv (T : List (ℝ × ℝ)) (θ : ℝ) : ℝ := T.foldr (fun p r => max (p.2 * min 1 (θ / p.1)) r) 0

theorem games_env_ge {p : ℝ × ℝ} : ∀ {T : List (ℝ × ℝ)}, p ∈ T → ∀ θ, p.2 * min 1 (θ / p.1) ≤ gamesEnv T θ
  | q :: T, h, θ => by
    rcases List.mem_cons.1 h with rfl | h
    · exact le_max_left _ _
    · exact (games_env_ge h θ).trans (le_max_right _ _)

theorem games_env_lower {θ : ℝ} (hθ : 1 ≤ θ) : ∀ T : List (ℝ × ℝ), (∀ p ∈ T, 0 < p.1 ∧ GamesLower p.1 p.2) → GamesLower θ (gamesEnv T θ)
  | [], _ => games_lower_zero hθ
  | p :: T, h =>
    ((h p (List.mem_cons_self ..)).2.move (h p (List.mem_cons_self ..)).1 hθ).max
      (games_env_lower hθ T fun q hq => h q (List.mem_cons_of_mem _ hq))

/-- A pair of the table at and above its `θ₀`. -/
theorem games_env_right {a v θ : ℝ} (h : (a, v) ∈ gamesTable) (ha : 0 < a) (hθ : a ≤ θ) : v ≤ gamesEnv gamesTable θ := by
  have := games_env_ge h θ
  rwa [min_eq_left ((one_le_div ha).2 hθ), mul_one] at this

/-- A pair of the table below its `θ₀`. -/
theorem games_env_left {a v θ u : ℝ} (h : (a, v) ∈ gamesTable) (ha : 0 < a) (hθ : θ ≤ a) (hu : u * a < v * θ) :
    u < gamesEnv gamesTable θ := by
  refine lt_of_lt_of_le ?_ (games_env_ge h θ)
  rw [min_eq_right ((div_le_one ha).2 hθ), ← mul_div_assoc, lt_div_iff₀ ha]
  exact hu

/-- The best bound proved before this file. -/
noncomputable def gamesOld (θ : ℝ) : ℝ := max (debtBound θ) (upperBest θ)

/-- **The best bound proved so far.** -/
noncomputable def gamesBound (θ : ℝ) : ℝ := max (gamesOld θ) (gamesEnv gamesTable θ)

theorem gamesOld_le_gamesBound (θ : ℝ) : gamesOld θ ≤ gamesBound θ := le_max_left _ _

theorem games_old_below {θ : ℝ} (h : θ < 3) : gamesOld θ = debtBound θ := by
  have e : upperBest θ = targetsBound θ := ite_eq_right (by linarith)
  exact max_eq_left (e ▸ (targetsBound_le_transferBound θ).1.trans (transferBound_le_debtBound θ).1)

theorem games_old_above {θ : ℝ} (h : 3 ≤ θ) : gamesOld θ = upperStep θ := by
  have e : upperBest θ = upperStep θ := ite_eq_left h
  have e1 : debtBound θ = transferBound θ := ite_eq_right (by rintro (h' | h') <;> linarith [h'.2])
  have e2 : transferBound θ = targetsBound θ := ite_eq_right (fun h' => by linarith [h'.2])
  unfold gamesOld
  rw [e1, e2, max_eq_right (targetsBound_le_upperBest θ), e]

/-- **The gain on one range**: for every `θ` with `673/250 = 2.692 ≤ θ < 941/251 = 3.7490…` the bound is above the best one known before. -/
theorem gamesOld_lt_gamesBound {θ : ℝ} (h1 : 673 / 250 ≤ θ) (h2 : θ < 941 / 251) : gamesOld θ < gamesBound θ := by
  refine lt_of_lt_of_le ?_ (le_max_right _ _)
  rcases lt_or_ge θ 3 with h3 | h3
  · rw [games_old_below h3]
    rcases lt_or_ge θ (14 / 5) with h4 | h4
    · have e : debtBound θ = debtStepBound θ := ite_eq_left (Or.inr ⟨by linarith, h4⟩)
      rw [e]
      unfold debtStepBound
      split_ifs with k1 k2 k3 k4 k5
      · exact lt_of_lt_of_le (by norm_num) (games_env_right (a := 11 / 4) (v := 1789 / 1000) (by simp [gamesTable]) (by norm_num) k1)
      · exact lt_of_lt_of_le (by norm_num) (games_env_right (a := 27 / 10) (v := 8863 / 5000) (by simp [gamesTable]) (by norm_num) k2)
      · exact games_env_left (a := 27 / 10) (v := 8863 / 5000) (by simp [gamesTable]) (by norm_num) (by linarith) (by linarith)
      all_goals exfalso; linarith
    · have e1 : debtBound θ = transferBound θ := ite_eq_right (by rintro (h' | h') <;> linarith [h'.2])
      have e2 : transferBound θ = targetsBound θ := ite_eq_right (fun h' => by linarith [h'.2])
      have r3 : (173 / 100 : ℝ) < √3 := Real.lt_sqrt_of_sq_lt (by norm_num)
      have r4 : √3 < 9 / 5 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
      have e3 : targetsBound θ = max (targetsRoot θ) (freeBound θ) := ite_eq_left ⟨by linarith, h3⟩
      have e4 : freeBound θ = freeStep θ := ite_eq_left ⟨by linarith, h3⟩
      have a1 : 18053 / 10000 ≤ gamesEnv gamesTable θ := games_env_right (a := 14 / 5) (by simp [gamesTable]) (by norm_num) h4
      rw [e1, e2, e3, e4]
      refine max_lt ?_ ?_
      · refine lt_of_lt_of_le ?_ a1
        unfold targetsRoot
        rw [div_lt_iff₀ (by linarith)]
        linarith
      · unfold freeStep
        split_ifs with k1
        · exact lt_of_lt_of_le (by norm_num) (games_env_right (a := 29 / 10) (v := 3673 / 2000) (by simp [gamesTable]) (by norm_num) k1)
        · exact lt_of_lt_of_le (by norm_num) a1
  · rw [games_old_above h3]
    unfold upperStep
    split_ifs with k1 k2 k3 k4 k5 k6 k7 k8
    · exfalso; linarith
    · exact lt_of_lt_of_le (by norm_num) (games_env_right (a := 37 / 10) (v := 9969 / 5000) (by simp [gamesTable]) (by norm_num) k2)
    · exact lt_of_lt_of_le (by norm_num) (games_env_right (a := 18 / 5) (v := 3959 / 2000) (by simp [gamesTable]) (by norm_num) k3)
    · exact lt_of_lt_of_le (by norm_num) (games_env_right (a := 7 / 2) (v := 4911 / 2500) (by simp [gamesTable]) (by norm_num) k4)
    · exact lt_of_lt_of_le (by norm_num) (games_env_right (a := 17 / 5) (v := 487 / 250) (by simp [gamesTable]) (by norm_num) k5)
    · exact lt_of_lt_of_le (by norm_num) (games_env_right (a := 33 / 10) (v := 19289 / 10000) (by simp [gamesTable]) (by norm_num) k6)
    · exact lt_of_lt_of_le (by norm_num) (games_env_right (a := 16 / 5) (v := 19103 / 10000) (by simp [gamesTable]) (by norm_num) k7)
    · exact lt_of_lt_of_le (by norm_num) (games_env_right (a := 31 / 10) (v := 18859 / 10000) (by simp [gamesTable]) (by norm_num) k8)
    · exact lt_of_lt_of_le (by norm_num) (games_env_right (a := 3) (v := 9331 / 5000) (by simp [gamesTable]) (by norm_num) h3)

/-- The nine short ranges below `673/250` on which a known game, moved down by `GamesLower.move`, beats the best bound known before. -/
def GamesWindow (θ : ℝ) : Prop :=
  (1199 / 500 ≤ θ ∧ θ < 12 / 5) ∨ (2423 / 1000 ≤ θ ∧ θ < 97 / 40) ∨ (2449 / 1000 ≤ θ ∧ θ < 49 / 20) ∨
  (4923 / 2000 ≤ θ ∧ θ < 493 / 200) ∨ (623 / 250 ≤ θ ∧ θ < 5 / 2) ∨ (5077 / 2000 ≤ θ ∧ θ < 51 / 20) ∨
  (259 / 100 ≤ θ ∧ θ < 13 / 5) ∨ (5281 / 2000 ≤ θ ∧ θ < 53 / 20) ∨ (5337 / 2000 ≤ θ ∧ θ < 107 / 40)

/-- **The gain on the short ranges.** -/
theorem gamesOld_lt_of_window {θ : ℝ} (h : GamesWindow θ) : gamesOld θ < gamesBound θ := by
  have h3 : θ < 3 := by
    unfold GamesWindow at h
    rcases h with h | h | h | h | h | h | h | h | h <;> linarith [h.2]
  refine lt_of_lt_of_le ?_ (le_max_right _ _)
  rw [games_old_below h3]
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have e : debtBound θ = debtStepBound θ := ite_eq_left (Or.inl ⟨by linarith, by linarith⟩)
    rw [e]
    refine games_env_left (a := 12 / 5) (v := 1081 / 625) (by simp [gamesTable]) (by norm_num) h2.le ?_
    unfold debtStepBound
    split_ifs <;> linarith
  · have e : debtBound θ = debtStepBound θ := ite_eq_left (Or.inl ⟨by linarith, by linarith⟩)
    rw [e]
    refine games_env_left (a := 97 / 40) (v := 8657 / 5000) (by simp [gamesTable]) (by norm_num) h2.le ?_
    unfold debtStepBound
    split_ifs <;> linarith
  · have e : debtBound θ = debtStepBound θ := ite_eq_left (Or.inl ⟨by linarith, by linarith⟩)
    rw [e]
    refine games_env_left (a := 49 / 20) (v := 8661 / 5000) (by simp [gamesTable]) (by norm_num) h2.le ?_
    unfold debtStepBound
    split_ifs <;> linarith
  · have e : debtBound θ = transferBound θ := ite_eq_right (by rintro (h' | h') <;> linarith [h'.1, h'.2])
    have e2 : transferBound θ = transferStepBound θ := ite_eq_left ⟨by linarith, by linarith⟩
    rw [e, e2]
    refine games_env_left (a := 493 / 200) (v := 347 / 200) (by simp [gamesTable]) (by norm_num) h2.le ?_
    unfold transferStepBound
    split_ifs <;> linarith
  · have e : debtBound θ = transferBound θ := ite_eq_right (by rintro (h' | h') <;> linarith [h'.1, h'.2])
    have e2 : transferBound θ = transferStepBound θ := ite_eq_left ⟨by linarith, by linarith⟩
    rw [e, e2]
    refine games_env_left (a := 5 / 2) (v := 1741 / 1000) (by simp [gamesTable]) (by norm_num) h2.le ?_
    unfold transferStepBound
    split_ifs <;> linarith
  · have e : debtBound θ = transferBound θ := ite_eq_right (by rintro (h' | h') <;> linarith [h'.1, h'.2])
    have e2 : transferBound θ = transferStepBound θ := ite_eq_left ⟨by linarith, by linarith⟩
    rw [e, e2]
    refine games_env_left (a := 51 / 20) (v := 1749 / 1000) (by simp [gamesTable]) (by norm_num) h2.le ?_
    unfold transferStepBound
    split_ifs <;> linarith
  · have e : debtBound θ = transferBound θ := ite_eq_right (by rintro (h' | h') <;> linarith [h'.1, h'.2])
    have e2 : transferBound θ = transferStepBound θ := ite_eq_left ⟨by linarith, by linarith⟩
    rw [e, e2]
    refine games_env_left (a := 13 / 5) (v := 439 / 250) (by simp [gamesTable]) (by norm_num) h2.le ?_
    unfold transferStepBound
    split_ifs <;> linarith
  · have e : debtBound θ = transferBound θ := ite_eq_right (by rintro (h' | h') <;> linarith [h'.1, h'.2])
    have e2 : transferBound θ = transferStepBound θ := ite_eq_left ⟨by linarith, by linarith⟩
    rw [e, e2]
    refine games_env_left (a := 53 / 20) (v := 141 / 80) (by simp [gamesTable]) (by norm_num) h2.le ?_
    unfold transferStepBound
    split_ifs <;> linarith
  · have e : debtBound θ = transferBound θ := ite_eq_right (by rintro (h' | h') <;> linarith [h'.1, h'.2])
    have e2 : transferBound θ = transferStepBound θ := ite_eq_left ⟨by linarith, by linarith⟩
    rw [e, e2]
    refine games_env_left (a := 107 / 40) (v := 1767 / 1000) (by simp [gamesTable]) (by norm_num) h2.le ?_
    unfold transferStepBound
    split_ifs <;> linarith

/-- **The lower bound `gamesBound ϑ` on `model_estimates`**, for every `ϑ ≥ 1`.  It is weaker than row E2 for `5/3 < ϑ < 941/251`. -/
theorem needsAt_gamesBound :
    RNeedsAt model_estimates.toModel model_estimates.q
      (fun w => (1 : ℝ) ≤ model_estimates.q w) (fun w => gamesBound (model_estimates.q w)) := by
  intro alg hsol w₀ hw₀ hw ε hε
  obtain ⟨I, i1, i2⟩ := games_env_lower hw gamesTable gamesTable_lower alg (fun I => hsol I trivial)
  obtain ⟨w, a1, a2, a3⟩ := EstimatesDebt.needsAt_debtBound alg hsol w₀ hw₀ hw ε hε
  obtain ⟨u, b1, b2, b3⟩ := EstimatesUpper.needsAt_upperBest alg hsol w₀ hw₀ hw ε hε
  rcases le_total (gamesOld (model_estimates.q w₀)) (gamesEnv gamesTable (model_estimates.q w₀)) with h | h
  · have e : gamesBound (model_estimates.q w₀) = gamesEnv gamesTable (model_estimates.q w₀) := max_eq_right h
    exact ⟨I, trivial, i1, by simp only [e]; exact (sub_le_self _ hε.le).trans i2⟩
  · have e : gamesBound (model_estimates.q w₀) = gamesOld (model_estimates.q w₀) := max_eq_left h
    rcases le_total (debtBound (model_estimates.q w₀)) (upperBest (model_estimates.q w₀)) with h' | h'
    · have e' : gamesOld (model_estimates.q w₀) = upperBest (model_estimates.q w₀) := max_eq_right h'
      exact ⟨u, b1, b2, by simp only [e, e']; exact b3⟩
    · have e' : gamesOld (model_estimates.q w₀) = debtBound (model_estimates.q w₀) := max_eq_left h'
      exact ⟨w, a1, a2, by simp only [e, e']; exact a3⟩

/-- **Instances that meet the hypotheses of the theorems of this file**: a lower bound at `941/251` that moves to `37/10`, a strategy
for `2` that moves to `5/2`, two points for `gamesValue_step`, and a `θ` in each range of gain. -/
theorem games_nonvacuous : GamesLower (941 / 251) 2 ∧ GamesLower (37 / 10) (2 * min 1 (37 / 10 / (941 / 251))) ∧
    GamesUpper 2 2 ∧ GamesUpper (5 / 2) (max 1 (5 / 2 / 2) * 2) ∧ gamesValue 2 ≤ gamesValue (5 / 2) ∧
    gamesOld (57 / 20) < gamesBound (57 / 20) ∧ GamesWindow (2399 / 1000) := by
  have h : GamesLower (941 / 251) 2 := fun A hsol => EstimatesUpper.ratio_ge_upperI A hsol _ le_rfl
  exact ⟨h, h.move (by norm_num) (by norm_num), games_upper_self 2, (games_upper_self 2).move (by norm_num),
    (gamesValue_step (by norm_num) (by norm_num)).1, gamesOld_lt_gamesBound (by norm_num) (by norm_num),
    Or.inl ⟨by norm_num, by norm_num⟩⟩

end MobilityMatters.Survey.OnlineExploration.EstimatesGames
