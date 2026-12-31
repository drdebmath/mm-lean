module

public import MobilityMatters.Survey.OnlineExploration.Models.Estimates
public import Mathlib.Data.Set.Finite.List

@[expose] public section

/-!
# Online exploration, variant `estimates`: the precomputed walk is `ϑ`-competitive

The rows of the variant "Known graph, weight estimates" over the model `model_estimates`
([Gehnen2025Graph], Definition 2, p. 3; `ϑ` is the paper's `α`, `s ≠ t`).

## The argument (Theorem 5, p. 9)

* `exists_shortest`: a covering walk from `s` to `t` that is shortest for the lower ends of the
  intervals exists, since the lower ends are positive and so only finitely many walks are as cheap
  as a given one.
* `followShortest` follows that walk and ignores the revealed weights; it explores every instance.
* Its true weight is at most `ϑ` times its weight for the lower ends (`hi_le_vartheta_mul`), which
  is at most the weight for the lower ends, hence the true weight, of any offline walk.

## The lower bound row is not formalised

Row E2 (`min(ϑ, 2)`, Theorem 3, p. 7, and Remark 4, p. 9) is NOT proved here, and it is not
refuted.  The step of the paper's proof (p. 8) that charges a traversal "to the end and back" with
the cost of an offline algorithm on top of the online cost does not hold for a component of depth
at least 1: the robot can pass through the start vertices of all subcomponents on the way out and
visit their other nodes on the way back.  See the notes of hub task #6095.

## Declared conventions

* Memory and computation are unbounded, as in the paper (p. 2).
* The robot stops when it has visited every node and stands at `t`, so it may stop before the end of
  the precomputed walk; this only lowers its cost (`travelled_followShortest_le`).

## Table

| Source | Lean name | Status |
|---|---|---|
| [Gehnen2025Graph] Theorem 5, p. 9 | `followShortest_solves`, `followShortest_ratio_le` | PROVED |
| survey row E1 (ratio at most `ϑ`) | `obligation_Gehnen2025Graph_estimates_0` | PROVED |
| survey row E2 (ratio at least `min(ϑ, 2)`); Theorem 3, p. 7; Remark 4, p. 9 | none in this file | STATED ONLY (as `Claims.online_exploration.obligation_lb_Gehnen2025Graph_estimates_0`) |
-/

namespace MobilityMatters.Survey.OnlineExploration.RowsEstimates

open MobilityMatters.Formalization
open MobilityMatters.Assemble.WeightEstimates

/-! ## Weights of walks -/

/-- If every edge of a walk weighs at most `c` times as much under `f` as under `g`, so does the
walk. -/
theorem walkWeight_le_mul {V : Type} {R : V → V → Prop} {f g : Sym2 V → ℝ} {c : ℝ}
    (h : ∀ x y, R x y → f s(x, y) ≤ c * g s(x, y)) :
    ∀ l : List V, l.IsChain R → walkWeight f l ≤ c * walkWeight g l
  | [], _ => by simp [walkWeight]
  | [_], _ => by simp [walkWeight]
  | a :: b :: l, hl => by
    rw [List.isChain_cons_cons] at hl
    have h1 := h a b hl.1
    have h2 := walkWeight_le_mul h (b :: l) hl.2
    simp only [walkWeight]
    linarith

/-- A walk along edges of nonnegative weight has nonnegative weight. -/
theorem walkWeight_nonneg {V : Type} {R : V → V → Prop} {f : Sym2 V → ℝ}
    (h : ∀ x y, R x y → 0 ≤ f s(x, y)) :
    ∀ l : List V, l.IsChain R → 0 ≤ walkWeight f l
  | [], _ => by simp [walkWeight]
  | [_], _ => by simp [walkWeight]
  | a :: b :: l, hl => by
    rw [List.isChain_cons_cons] at hl
    have h1 := h a b hl.1
    have h2 := walkWeight_nonneg h (b :: l) hl.2
    simp only [walkWeight]
    linarith

/-- A prefix of a walk along edges of nonnegative weight weighs at most the whole walk. -/
theorem walkWeight_take_le {V : Type} {R : V → V → Prop} {f : Sym2 V → ℝ}
    (h : ∀ x y, R x y → 0 ≤ f s(x, y)) :
    ∀ (l : List V) (k : ℕ), l.IsChain R → walkWeight f (l.take k) ≤ walkWeight f l
  | [], _, _ => by simp
  | [_], 0, _ => by simp [walkWeight]
  | [_], _ + 1, _ => by simp
  | a :: b :: l, 0, hl => by simpa [walkWeight] using walkWeight_nonneg h _ hl
  | a :: b :: l, 1, hl => by simpa [walkWeight] using walkWeight_nonneg h _ hl
  | a :: b :: l, k + 2, hl => by
    have hl' := (List.isChain_cons_cons.1 hl).2
    have h2 := walkWeight_take_le h (b :: l) (k + 1) hl'
    simp only [List.take_succ_cons, walkWeight] at h2 ⊢
    linarith

/-- A walk along edges of weight at least `m` has at most `1 + weight / m` nodes. -/
theorem length_mul_le {V : Type} {R : V → V → Prop} {f : Sym2 V → ℝ} {m : ℝ} (hm : 0 ≤ m)
    (h : ∀ x y, R x y → m ≤ f s(x, y)) :
    ∀ l : List V, l.IsChain R → m * l.length ≤ walkWeight f l + m
  | [], _ => by simpa [walkWeight] using hm
  | [_], _ => by simp [walkWeight]
  | a :: b :: l, hl => by
    rw [List.isChain_cons_cons] at hl
    have h1 := h a b hl.1
    have h2 := length_mul_le hm h (b :: l) hl.2
    simp only [walkWeight, List.length_cons, Nat.cast_add, Nat.cast_one] at h2 ⊢
    linarith

/-! ## The shortest walk for the lower ends -/

/-- **A shortest covering walk for the lower ends of the intervals exists**: only finitely many
walks weigh at most as much as a given one, because every lower end is positive. -/
theorem exists_shortest (K : Known) :
    ∃ P, IsTour K P ∧ ∀ Q, IsTour K Q → walkWeight K.lo P ≤ walkWeight K.lo Q := by
  obtain ⟨m, hm, hlo⟩ : ∃ m : ℝ, 0 < m ∧ ∀ e ∈ K.G.edgeSet, m ≤ K.lo e := by
    rcases K.G.edgeSet.eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, by simp [h]⟩
    · obtain ⟨e, he, hmin⟩ := Set.exists_min_image _ K.lo (Set.toFinite K.G.edgeSet) h
      exact ⟨K.lo e, K.lo_pos e he, hmin⟩
  have hlo' : ∀ x y, K.G.Adj x y → m ≤ K.lo s(x, y) := fun x y h => hlo _ h
  have hfin : {P | IsTour K P ∧ walkWeight K.lo P ≤ walkWeight K.lo K.tour}.Finite := by
    refine (List.finite_length_le (Fin K.n) ⌈(walkWeight K.lo K.tour + m) / m⌉₊).subset ?_
    rintro P ⟨hP, hle⟩
    have h1 := length_mul_le hm.le hlo' P hP.2.2.1
    have h2 : (P.length : ℝ) ≤ (walkWeight K.lo K.tour + m) / m := by
      rw [le_div_iff₀ hm]; linarith
    exact_mod_cast h2.trans (Nat.le_ceil _)
  obtain ⟨P, hP, hmin⟩ :=
    Set.exists_min_image _ (walkWeight K.lo) hfin ⟨K.tour, K.tour_spec, le_rfl⟩
  refine ⟨P, hP.1, fun Q hQ => ?_⟩
  rcases le_total (walkWeight K.lo Q) (walkWeight K.lo K.tour) with h | h
  · exact hmin Q ⟨hQ, h⟩
  · exact hP.2.trans h

/-- **The precomputed walk of Theorem 5**: a covering walk from `s` to `t` that is shortest for the
lower ends of the announced intervals. -/
noncomputable def shortestWalk (K : Known) : List (Fin K.n) := (exists_shortest K).choose

/-- The precomputed walk is a feasible offline walk. -/
theorem shortestWalk_isTour (K : Known) : IsTour K (shortestWalk K) :=
  (exists_shortest K).choose_spec.1

/-- The precomputed walk is shortest for the lower ends. -/
theorem shortestWalk_le (K : Known) {Q : List (Fin K.n)} (hQ : IsTour K Q) :
    walkWeight K.lo (shortestWalk K) ≤ walkWeight K.lo Q :=
  (exists_shortest K).choose_spec.2 Q hQ

/-- **The algorithm of Theorem 5** (p. 9): follow the precomputed walk and ignore the revealed
weights. -/
noncomputable def followShortest : Algorithm where
  next K v := (shortestWalk K).getD v.walk.length K.t

/-- The algorithm walks along its precomputed walk. -/
theorem run_followShortest (I : Instance) : ∀ k, k < (shortestWalk I.known).length →
    run followShortest I k = (shortestWalk I.known).take (k + 1) := by
  obtain ⟨hs, -, hc, -⟩ := shortestWalk_isTour I.known
  intro k
  induction k with
  | zero =>
    intro _
    simp [run, List.take_one, hs]
  | succ k ih =>
    intro hk
    have hk' : k < (shortestWalk I.known).length := by omega
    have hrun := ih hk'
    have hlen : (run followShortest I k).length = k + 1 := by
      rw [hrun, List.length_take]; omega
    have hnext : followShortest.next I.known (view I (run followShortest I k)) =
        (shortestWalk I.known)[k + 1] := by
      show (shortestWalk I.known).getD (run followShortest I k).length I.known.t = _
      rw [hlen, List.getD_eq_getElem _ _ hk]
    have hlast : (run followShortest I k).getLastD I.known.s = (shortestWalk I.known)[k] := by
      rw [hrun, List.getLastD_eq_getLast?, List.getLast?_take]
      simp [hk']
    have hadj : I.known.G.Adj (shortestWalk I.known)[k] (shortestWalk I.known)[k + 1] :=
      List.IsChain.getElem hc k hk
    simp only [run]
    rw [hnext, hlast]
    simp only [hadj, ↓reduceIte]
    rw [hrun, List.take_add_one (i := k + 1), List.getElem?_eq_getElem hk]
    rfl

/-- After its last step the algorithm has explored the graph and stands at `t`. -/
theorem followShortest_done (I : Instance) :
    Done I.known (run followShortest I ((shortestWalk I.known).length - 1)) := by
  obtain ⟨hs, ht, -, hall⟩ := shortestWalk_isTour I.known
  have hpos : 0 < (shortestWalk I.known).length :=
    List.length_pos_of_ne_nil (by intro h; simp [h] at hs)
  rw [run_followShortest I _ (by omega), Nat.sub_add_cancel hpos, List.take_length]
  refine ⟨?_, hall⟩
  rw [List.getLastD_eq_getLast?, ht]
  rfl

/-- **The algorithm explores every instance.** -/
theorem followShortest_solves (I : Instance) : Solves followShortest I :=
  ⟨_, followShortest_done I⟩

/-- Every true weight is positive. -/
theorem weight_pos (I : Instance) (x y : Fin I.known.n) (h : I.known.G.Adj x y) :
    0 < I.w s(x, y) :=
  (I.known.lo_pos _ h).trans_le (I.w_mem _ h).1

/-- The algorithm travels at most the weight of its precomputed walk. -/
theorem travelled_followShortest_le (I : Instance) :
    travelled followShortest I ≤ walkWeight I.w (shortestWalk I.known) := by
  classical
  have hs : ∃ k, Done I.known (run followShortest I k) := followShortest_solves I
  have hpos : 0 < (shortestWalk I.known).length :=
    List.length_pos_of_ne_nil (by
      intro h; have := (shortestWalk_isTour I.known).1; simp [h] at this)
  have hle := Nat.find_min' hs (followShortest_done I)
  unfold travelled
  rw [dite_eq_left hs]
  have hrun := run_followShortest I (Nat.find hs) (by omega)
  have key := walkWeight_take_le (fun x y h => (weight_pos I x y h).le)
    (shortestWalk I.known) (Nat.find hs + 1) (shortestWalk_isTour I.known).2.2.1
  rw [← hrun] at key
  convert key

/-- An upper end is at most `ϑ` times the lower end. -/
theorem hi_le_vartheta_mul (K : Known) {e : Sym2 (Fin K.n)} (he : e ∈ K.G.edgeSet) :
    K.hi e ≤ K.vartheta * K.lo e := by
  rw [← div_le_iff₀ (K.lo_pos e he)]
  exact le_ciSup (f := fun e : K.G.edgeSet => K.hi e / K.lo e)
    (Set.finite_range _).bddAbove ⟨e, he⟩

/-- `ϑ` is not negative. -/
theorem vartheta_nonneg (K : Known) : 0 ≤ K.vartheta :=
  Real.iSup_nonneg fun e =>
    div_nonneg ((K.lo_pos e e.2).le.trans (K.lo_le_hi e e.2)) (K.lo_pos e e.2).le

/-- **Theorem 5** ([Gehnen2025Graph], p. 9): the algorithm that follows a walk that is shortest for
the lower ends of the intervals has competitive ratio at most `ϑ` on every instance. -/
theorem followShortest_ratio_le (I : Instance) :
    ratio followShortest I ≤ I.known.vartheta := by
  have hθ := vartheta_nonneg I.known
  have hT := shortestWalk_isTour I.known
  have hopt0 : 0 ≤ opt I := by
    refine Real.sInf_nonneg ?_
    rintro _ ⟨P, hP, rfl⟩
    exact walkWeight_nonneg (fun x y h => (weight_pos I x y h).le) P hP.2.2.1
  have hopt : walkWeight I.known.lo (shortestWalk I.known) ≤ opt I := by
    refine le_csInf ⟨_, shortestWalk I.known, hT, rfl⟩ ?_
    rintro _ ⟨P, hP, rfl⟩
    refine (shortestWalk_le I.known hP).trans ?_
    have := walkWeight_le_mul (f := I.known.lo) (g := I.w) (c := 1)
      (fun x y (h : I.known.G.Adj x y) => by rw [one_mul]; exact (I.w_mem _ h).1) P hP.2.2.1
    rwa [one_mul] at this
  have h1 : walkWeight I.w (shortestWalk I.known) ≤
      I.known.vartheta * walkWeight I.known.lo (shortestWalk I.known) :=
    walkWeight_le_mul (fun x y (h : I.known.G.Adj x y) =>
      (I.w_mem _ h).2.trans (hi_le_vartheta_mul I.known h)) _ hT.2.2.1
  exact div_le_of_le_mul₀ hopt0 hθ ((travelled_followShortest_le I).trans
    (h1.trans (mul_le_mul_of_nonneg_left hopt hθ)))

/-! ## The row -/

/-- **Row E1** ([Gehnen2025Graph] Theorem 5, p. 9): one algorithm explores every instance with
competitive ratio at most the instance's `ϑ`. -/
theorem obligation_Gehnen2025Graph_estimates_0 :
    Claims.online_exploration.obligation_Gehnen2025Graph_estimates_0
      model_estimates model_estimates_assumptions := by
  refine obligation_Gehnen2025Graph_estimates_0_at_model.2
    ⟨followShortest, trivial, trivial, trivial, ⟨pairInstance 1 le_rfl, trivial, trivial⟩, ?_⟩
  intro w _ _
  exact ⟨followShortest_solves w, followShortest_ratio_le w⟩

end MobilityMatters.Survey.OnlineExploration.RowsEstimates
