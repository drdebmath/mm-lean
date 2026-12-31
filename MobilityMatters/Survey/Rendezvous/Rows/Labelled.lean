module

public import MobilityMatters.Survey.Rendezvous.Rows.LabelledMetropolis
public import MobilityMatters.Survey.Rendezvous.Rows.LabelledHiddenEdge
public import MobilityMatters.Survey.Rendezvous.Rows.LabelledTaShmaEngine
public import MobilityMatters.Formalization.Bound.Rendezvous.Labelled

@[expose] public section

/-!
# Rendezvous, variant `labelled`: the rows of [Pattanayak2026Rendezvous] and [Dessmark2006Deterministic] (hub task #6150)

| Source | Lean name | Status |
|---|---|---|
| [Pattanayak2026Rendezvous] Theorem 1.3 (PDF p.4), `O(n^4 log n + n^2 log λ)`, `n` unknown, any delay | `obligation_Pattanayak2026Rendezvous_labelled_3` | PROVED at `model_labelled` (restricted: a dormant agent can be met, #310 M1) |
| [Pattanayak2026Rendezvous] Theorem 1.1 (PDF p.3), `Ω(n^4)` | `obligation_lb_Pattanayak2026Rendezvous_labelled_0`; for any two labels `quartic_any_labels` | PROVED at `model_labelled`, on the sizes `n = 4 q` |
| [Pattanayak2026Rendezvous] Theorem 1.2 (PDF p.4), `Ω(n^2 log λ / log n)` | `obligation_lb_Pattanayak2026Rendezvous_labelled_1`; for any label set `HiddenEdge.lower_label_length` | PROVED at `model_labelled`, for labels of `Θ(n^3 log n)` bits |
| [Dessmark2006Deterministic] Theorem 4.4, `Ω(n^2)` | `obligation_lb_Dessmark2006Deterministic_labelled_2` | PROVED at `model_labelled`, from the quartic bound (not by the source's two cliques); a second proof, the first is `Rows/LabelledCliquesLower.lean` |
| some algorithm solves `model_labelled` (the lower rows are not vacuous) | `solver_exists` | PROVED |

**Upper bound: what differs from the source.** The rows of the lazy Metropolis walk are chosen
label by label, as in §5.4 (`LabelledMetropolis.lean`), by `Classical.choose`: the table of rows
exists, but no procedure that computes it is given. The source's waiting periods and inserted
closed explorations are absent. They serve a long delay, and in `model_labelled` a dormant agent
occupies its start node and can be met: an agent that walks alone long enough hits that node, so
only delays of `O(n^4 log n)` rounds remain. In the source an agent does not exist before its
start (§1.2, PDF p.2). The theorem for that stronger notion of meeting is in
`LabelledStartup.lean`; the survey row is bound to it.

**Lower bounds: what differs from the source.** The engine shows an agent the reverse port of
every incident edge before it moves, which the source does not. The joined graph must therefore
have cyclic reverse ports everywhere, so the proof is that of Corollary 3.4 (one common hidden
edge, four-sheet covers of `K_q`), which costs a factor 2 against Theorem 1.1. NOT FORMALISED:
the sizes not divisible by 4 (the row asks for arbitrarily large sizes only), the constant
`1/1024`, the bound on edge traversals (part (b)) and the diameter. Theorem 1.2 is proved with
`(T + 1)^k` in place of `(e s)^k` for the number of sets of rounds, which is of the same order in
the exponent while the labels have length polynomial in `n`. All starts are simultaneous
(delay 0).
-/

namespace MobilityMatters.Survey.Rendezvous.RowsLabelled

section upper

open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Survey.Rendezvous.Rows
open MobilityMatters.Survey.Rendezvous.Rows.TaShmaDefs
open MobilityMatters.Survey.Rendezvous.Rows.TaShmaEngine
open MobilityMatters.Survey.Rendezvous.Rows.Metropolis

/-- **One round of the algorithm**: in an even round an agent leaves by the port of its row (or
stays), in the next round it stays or returns, by the degrees of the two nodes. The state is the
own round, the degree of the node left and the return port plus one (`0`: did not move). -/
def mDec (ρ : ℕ → ℕ → Row) : Rule (ℕ × ℕ × ℕ) := fun lab D d arr x =>
  if x.1 % 2 = 0 then
    if h : (ρ lab (x.1 / 2)).1 = false ∧ 0 < d ∧ (ρ lab (x.1 / 2)).2.1 % d < D then
      ((x.1 + 1, d, (arr ⟨_, h.2.2⟩).val + 1), .leave ⟨_, h.2.2⟩)
    else ((x.1 + 1, 0, 0), .stay)
  else if h : 0 < x.2.2 ∧ x.2.1 ≤ (ρ lab (x.1 / 2)).2.2 % d ∧ x.2.2 - 1 < D then
    ((x.1 + 1, 0, 0), .leave ⟨_, h.2.2⟩)
  else ((x.1 + 1, 0, 0), .stay)

section transport

variable {V : Type} [Fintype V] {D : ℕ} (G : PortGraph V D) {H : SimpleGraph V}
  (compat : ∀ v w, H.Adj v w ↔ ∃ p : Fin D, p.val < G.degree v ∧ G.nbr v p = w)
  (e : V ≃ Fin (Fintype.card V))

/-- The code of a port-labelled graph through an equivalence with `Fin n`. -/
def codeOf : Code (Fintype.card V) :=
  (fun u => ⟨G.degree (e.symm u), UTSWalk.degree_lt_card G compat _⟩,
    fun u p => if h : p.val < G.degree (e.symm u) then
      e (G.nbr (e.symm u) ⟨p.val, h.trans_le (G.degree_le _)⟩) else u)

/-- The code of a connected graph is good. -/
theorem codeOf_good (hc : H.Connected) : Good (codeOf G compat e) (UTSWalk.trGraph H e) := by
  refine ⟨fun v w => ?_, fun v p q hp hq h => ?_, ?_⟩
  · show H.Adj (e.symm v) (e.symm w) ↔ _
    rw [compat]
    constructor
    · rintro ⟨p, hp, hpw⟩
      refine ⟨⟨p.val, hp.trans (UTSWalk.degree_lt_card G compat _)⟩, hp, ?_⟩
      show (if h : p.val < G.degree (e.symm v) then _ else v) = w
      rw [dite_eq_left hp, hpw, Equiv.apply_symm_apply]
    · rintro ⟨p, hp, hpw⟩
      have hp' : p.val < G.degree (e.symm v) := hp
      refine ⟨⟨p.val, hp'.trans_le (G.degree_le _)⟩, hp', ?_⟩
      have h2 : (if h : p.val < G.degree (e.symm v) then
        e (G.nbr (e.symm v) ⟨p.val, h.trans_le (G.degree_le _)⟩) else v) = w := hpw
      rw [dite_eq_left hp'] at h2
      rw [← h2, Equiv.symm_apply_apply]
  · have hp' : p.val < G.degree (e.symm v) := hp
    have hq' : q.val < G.degree (e.symm v) := hq
    have h2 : (if h : p.val < G.degree (e.symm v) then
        e (G.nbr (e.symm v) ⟨p.val, h.trans_le (G.degree_le _)⟩) else v) =
      (if h : q.val < G.degree (e.symm v) then
        e (G.nbr (e.symm v) ⟨q.val, h.trans_le (G.degree_le _)⟩) else v) := h
    rw [dite_eq_left hp', dite_eq_left hq'] at h2
    by_contra hne
    exact G.nbr_inj (e.symm v) ⟨p.val, _⟩ ⟨q.val, _⟩ hp' hq'
      (fun he => hne (Fin.ext (by have h3 := congrArg Fin.val he; exact h3))) (e.injective h2)
  · exact (SimpleGraph.Iso.comap e.symm H).connected_iff.2 hc

/-- The two rounds of a transition, on the port-labelled graph and on its code. -/
theorem mDec_two (ρ : ℕ → ℕ → Row) (lab : ℕ) (v : V) (j : ℕ) :
    (step (mDec ρ) G lab (v, (2 * j, 0, 0))).1 =
        e.symm (mid (codeOf G compat e) (ρ lab j) (e v)) ∧
      step (mDec ρ) G lab (step (mDec ρ) G lab (v, (2 * j, 0, 0))) =
        (e.symm (act (codeOf G compat e) (ρ lab j) (e v)), (2 * (j + 1), 0, 0)) := by
  have hdeg : ∀ u : V, ((codeOf G compat e).1 (e u)).val = G.degree u := fun u => by
    show G.degree (e.symm (e u)) = _; rw [Equiv.symm_apply_apply]
  have e0 : 2 * j % 2 = 0 := by omega
  have e1 : 2 * j / 2 = j := by omega
  have o0 : ¬ (2 * j + 1) % 2 = 0 := by omega
  have o1 : (2 * j + 1) / 2 = j := by omega
  by_cases h : (ρ lab j).1 = false ∧ 0 < G.degree v
  · have hlt : (ρ lab j).2.1 % G.degree v < G.degree v := Nat.mod_lt _ h.2
    have hD : (ρ lab j).2.1 % G.degree v < D := hlt.trans_le (G.degree_le _)
    set p : Fin D := ⟨_, hD⟩ with hp
    have hs1 : step (mDec ρ) G lab (v, (2 * j, 0, 0)) =
        (G.nbr v p, (2 * j + 1, G.degree v, (G.rev v p).val + 1)) := by
      unfold step mDec
      simp only [e0, e1, ite_true]
      rw [dite_eq_left ⟨h.1, h.2, hD⟩]
      simp only [DelayRows.actMove, arrivalAt]
      rw [ite_eq_left hlt, ite_eq_left hlt]
    have hmid : mid (codeOf G compat e) (ρ lab j) (e v) = e (G.nbr v p) := by
      unfold mid
      rw [dite_eq_left ⟨h.1, by rw [hdeg]; exact h.2⟩]
      show (if hq : _ < G.degree (e.symm (e v)) then _ else e v) = _
      rw [dite_eq_left (by simp only [hdeg, Equiv.symm_apply_apply]; exact hlt)]
      congr 1
      have key : ∀ (u : V) (hu : u = v) (q : Fin D), q.val = p.val → G.nbr u q = G.nbr v p := by
        rintro u rfl q hq; rw [Fin.ext hq]
      exact key _ (Equiv.symm_apply_apply e v) _ (by simp only [hdeg, hp])
    refine ⟨by rw [hs1, hmid, Equiv.symm_apply_apply], ?_⟩
    rw [hs1]
    unfold act
    rw [hmid, hdeg, hdeg]
    unfold step mDec
    simp only [o0, o1, ite_false]
    by_cases ha : (ρ lab j).2.2 % G.degree (G.nbr v p) < G.degree v
    · rw [dite_eq_right (by omega), ite_eq_left ha, Equiv.symm_apply_apply]
      rfl
    · rw [dite_eq_left ⟨by omega, by omega, by simp⟩, ite_eq_right ha, Equiv.symm_apply_apply]
      simp only [DelayRows.actMove, Nat.add_sub_cancel]
      rw [ite_eq_left (G.rev_valid v p hlt)]
      refine Prod.ext ?_ rfl
      exact G.rev_spec v p hlt
  · have hs1 : step (mDec ρ) G lab (v, (2 * j, 0, 0)) = (v, (2 * j + 1, 0, 0)) := by
      unfold step mDec
      simp only [e0, e1, ite_true]
      rw [dite_eq_right (fun hh => h ⟨hh.1, hh.2.1⟩)]
      rfl
    have hmid : mid (codeOf G compat e) (ρ lab j) (e v) = e v := by
      unfold mid; rw [dite_eq_right]; rw [hdeg]; exact h
    refine ⟨by rw [hs1, hmid, Equiv.symm_apply_apply], ?_⟩
    have hact : act (codeOf G compat e) (ρ lab j) (e v) = e v := by
      unfold act; rw [hmid]; split_ifs <;> rfl
    rw [hs1, hact, Equiv.symm_apply_apply]
    unfold step mDec
    simp only [o0, o1, ite_false]
    rw [dite_eq_right (by omega)]
    rfl

/-- **The solo run on the graph is the walk of the rows on the code.** -/
theorem posAt_eq (ρ : ℕ → ℕ → Row) (lab : ℕ) (s : V) (w r : ℕ) :
    posAt (mDec ρ) G lab (0, 0, 0) s w r =
      e.symm (opos (codeOf G compat e) (ρ lab) (e s) (r - w)) := by
  have heven : ∀ j, (step (mDec ρ) G lab)^[2 * j] (s, (0, 0, 0)) =
      (e.symm (run (act (codeOf G compat e)) (ρ lab) (e s) j), (2 * j, 0, 0)) := by
    intro j
    induction j with
    | zero => show (s, _) = (e.symm (e s), _); rw [Equiv.symm_apply_apply]
    | succ j ih =>
      rw [show 2 * (j + 1) = (2 * j + 1) + 1 by ring, Function.iterate_succ_apply',
        Function.iterate_succ_apply', ih, (mDec_two G compat e ρ lab _ j).2,
        Equiv.apply_symm_apply]
      rfl
  unfold posAt opos
  generalize r - w = t
  obtain ⟨j, hj | hj⟩ : ∃ j, t = 2 * j ∨ t = 2 * j + 1 := ⟨t / 2, by omega⟩
  · subst hj
    rw [heven, ite_eq_left (by omega), show 2 * j / 2 = j by omega]
  · subst hj
    rw [Function.iterate_succ_apply', heven, ite_eq_right (by omega),
      show (2 * j + 1) / 2 = j by omega, (mDec_two G compat e ρ lab _ j).1,
      Equiv.apply_symm_apply]

end transport

/-- `3072 n² (n² (log₂ n + 1) + |λ|)`, the number of transitions of an eligible stage. -/
def need (n l : ℕ) : ℕ := 3072 * n ^ 2 * (n ^ 2 * lg n + Nat.size l)

/-- A power of two between `X` and `2 X`. -/
theorem exists_stage {X : ℕ} (hX : 1 ≤ X) : ∃ i, X ≤ 2 ^ i ∧ 2 ^ i ≤ 2 * X := by
  refine ⟨lg X, (lt_two_pow_lg X).le, ?_⟩
  have := Nat.log2_self_le (n := X) (by omega)
  unfold lg; rw [pow_succ]; omega

/-- The two walks meet, on a good code: `E` starts first, `L` starts `τ` rounds later. -/
theorem code_meet {ρ : ℕ → ℕ → Row} (h0 : ρ 0 = stayRow)
    (hρ : ∀ l m, m < l → Beats (ρ l) (ρ m) m) {n : ℕ} {c : Code n} {H : SimpleGraph (Fin n)}
    (hg : Good c H) {lE lL : ℕ} (hE : 1 ≤ lE) (hne : lE ≠ lL) (sE sL : Fin n)
    (wE wL : ℕ) (hw : wE ≤ wL) :
    ∃ r, r - wL ≤ 72 * need n (min lE lL) ∧ r - wE ≤ 90 * need n (min lE lL) ∧
      opos c (ρ lE) sE (r - wE) = opos c (ρ lL) sL (r - wL) := by
  have hn : 1 ≤ n := Nat.succ_le_of_lt sE.pos
  have hX : 1 ≤ need n 0 := by
    show 0 < need n 0
    unfold need lg; positivity
  have hXm : need n 0 ≤ need n (min lE lL) := by
    unfold need; rw [Nat.size_zero]; exact Nat.mul_le_mul_left _ (by omega)
  have even_pos : ∀ (σ : ℕ → Row) (s : Fin n) (j : ℕ), opos c σ s (2 * j) = run (act c) σ s j := by
    intro σ s j
    unfold opos; rw [ite_eq_left (by omega), show 2 * j / 2 = j by omega]
  obtain ⟨i0, hi0, hi0'⟩ := exists_stage hX
  by_cases hτ : 4 * 2 ^ i0 < wL - wE
  · obtain ⟨t, ht, he⟩ := hρ lE 0 hE i0 n c H hg hi0 sE sL 0 (Nat.zero_le _) true
    rw [h0, opos_stay] at he
    refine ⟨wE + 2 * (2 ^ i0 + t), by omega, by omega, ?_⟩
    rw [show wE + 2 * (2 ^ i0 + t) - wE = 2 * (2 ^ i0 + t) by omega, even_pos, he,
      show wE + 2 * (2 ^ i0 + t) - wL = 2 * 0 by omega, even_pos]
    rfl
  · obtain ⟨i, hi, hi'⟩ := exists_stage (X := 4 * 2 ^ i0 + need n (min lE lL)) (by omega)
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · rw [min_eq_left hlt.le] at *
      obtain ⟨t, ht, he⟩ := hρ lL lE hlt i n c H hg (show need n lE ≤ 2 ^ i by omega) sL sE
        (wL - wE) (by omega) true
      refine ⟨wL + 2 * (2 ^ i + t), by omega, by omega, ?_⟩
      rw [show wL + 2 * (2 ^ i + t) - wL = 2 * (2 ^ i + t) by omega, even_pos, he,
        show wL + 2 * (2 ^ i + t) - wE = 2 * (2 ^ i + t) + (wL - wE) by omega]
      rfl
    · rw [min_eq_right hlt.le] at *
      obtain ⟨t, ht, he⟩ := hρ lE lL hlt i n c H hg (show need n lL ≤ 2 ^ i by omega) sE sL
        (wL - wE) (by omega) false
      refine ⟨wE + 2 * (2 ^ i + t), by omega, by omega, ?_⟩
      rw [show wE + 2 * (2 ^ i + t) - wE = 2 * (2 ^ i + t) by omega, even_pos, he,
        show wE + 2 * (2 ^ i + t) - wL = 2 * (2 ^ i + t) - (wL - wE) by omega]
      rfl

/-- **The solo runs meet** within `72 need n λ = O(n^4 log n + n² log λ)` rounds of the later
wake-up. -/
theorem solo_meets {ρ : ℕ → ℕ → Row} (h0 : ρ 0 = stayRow)
    (hρ : ∀ l m, m < l → Beats (ρ l) (ρ m) m) :
    SoloMeetsWithin (ℕ × ℕ × ℕ) (0, 0, 0) (mDec ρ) (fun n l => 72 * need n l) := by
  refine ⟨fun n la lb => 90 * need n (min la lb), ?_⟩
  intro V _ D G H compat hc la lb hla hlb hne sA sB wA wB
  let e := Fintype.equivFin V
  have hg := codeOf_good G compat e hc
  simp only [posAt_eq G compat e]
  rcases le_total wA wB with hw | hw
  · obtain ⟨r, h1, h2, h3⟩ := code_meet h0 hρ hg hla hne (e sA) (e sB) wA wB hw
    exact ⟨r, by rwa [max_eq_right hw], by rwa [min_eq_left hw], congrArg _ h3⟩
  · obtain ⟨r, h1, h2, h3⟩ := code_meet h0 hρ hg hlb hne.symm (e sB) (e sA) wB wA hw
    rw [min_comm lb la] at h1 h2
    exact ⟨r, by rwa [max_eq_left hw], by rwa [min_eq_right hw], congrArg _ h3.symm⟩

/-- The solo bound is `O(n^4 log₂ n + n² (log₂ λ + 1))`. -/
theorem need_le (n l : ℕ) : 72 * need n l ≤
    442368 * (n ^ 4 * Nat.log2 n + n ^ 2 * (Nat.log2 l + 1)) + 442368 := by
  have hs : Nat.size l ≤ Nat.log2 l + 1 := Nat.size_le.2 (lt_two_pow_lg l)
  have hL : n ^ 4 * lg n ≤ 2 * (n ^ 4 * Nat.log2 n) + n ^ 2 * (Nat.log2 l + 1) := by
    rcases Nat.lt_or_ge n 2 with h | h
    · interval_cases n
      · simp
      · simp [lg]
    · have : 1 ≤ Nat.log2 n := (Nat.le_log2 (by omega)).2 (by omega)
      have : n ^ 4 * lg n ≤ n ^ 4 * (2 * Nat.log2 n) := Nat.mul_le_mul_left _ (by unfold lg; omega)
      nlinarith
  have hm : n ^ 2 * Nat.size l ≤ n ^ 2 * (Nat.log2 l + 1) := Nat.mul_le_mul_left _ hs
  have e : 72 * need n l = 221184 * (n ^ 4 * lg n + n ^ 2 * Nat.size l) := by unfold need; ring
  rw [e]; omega

/-- **Non-vacuity of the lower rows**: some algorithm solves every instance that `model_labelled`
admits for it, and it admits one. -/
theorem solver_exists : ∃ alg : Formalization.Model.Algo Models.model_labelled,
    (∃ w, Models.model_labelled.admits alg w) ∧
      ∀ w, Models.model_labelled.admits alg w → Models.model_labelled.Solves alg w := by
  obtain ⟨ρ, h0, hρ⟩ := exists_table
  exact ⟨tzAlgo (0, 0, 0) (mDec ρ), ⟨DelayRows.twoPathL, rfl,
    DelayRows.twoPathL_ok Models.axes_labelled rfl rfl rfl rfl rfl rfl rfl⟩,
    fun w hw => (instance_of_solo _ _ _ (solo_meets h0 hρ) w hw).1⟩

/-- **[Pattanayak2026Rendezvous] Theorem 1.3 at `model_labelled`**: rendezvous within
`O(n^4 log n + n² log λ)` rounds of the later wake-up, for unknown `n` and any delay (restricted:
a dormant agent can be met). -/
theorem obligation_Pattanayak2026Rendezvous_labelled_3 :
    Claims.rendezvous.obligation_Pattanayak2026Rendezvous_labelled_3
      Models.model_labelled Models.model_labelled_assumptions := by
  obtain ⟨ρ, h0, hρ⟩ := exists_table
  have h := solo_meets h0 hρ
  refine ⟨tzAlgo (0, 0, 0) (mDec ρ), 0,
    ⟨⟨DelayRows.twoPathL,
      ⟨rfl, DelayRows.twoPathL_ok Models.axes_labelled rfl rfl rfl rfl rfl rfl rfl⟩, trivial⟩,
      trivial, trivial, ⟨⟨442368, fun w hw => ?_⟩,
        fun w hw => (instance_of_solo _ _ _ h w hw.1).2.2⟩,
      fun w hw => (instance_of_solo _ _ _ h w hw.1).1⟩⟩
  exact (instance_of_solo _ _ _ h w hw.1).2.1.trans (need_le _ _)

end upper

section lower

open MobilityMatters.Formalization
open MobilityMatters.Survey.Rendezvous.Rows.HiddenEdge
open MobilityMatters.Survey.Rendezvous.Rows.Metropolis (lg lt_two_pow_lg)

/-- **[Pattanayak2026Rendezvous] Theorem 1.1 at `model_labelled`**, on the sizes `n = 4 q`: any
solver takes time `Ω(n⁴)` for any two distinct positive labels `la`, `lb`. -/
theorem quartic_any_labels (alg : Models.model_labelled.Algo)
    (hsol : ∀ w, Models.model_labelled.admits alg w → Models.model_labelled.Solves alg w)
    {la lb : ℕ} (hla : 0 < la) (hlb : 0 < lb) (hab : la ≠ lb) (N : ℕ) :
    ∃ w, Models.model_labelled.admits alg w ∧ N ≤ Models.model_labelled.size w ∧
      Models.model_labelled.minLabel w = min la lb ∧
      (¬ Models.model_labelled.timeBounded alg w ∨ Models.model_labelled.size w ^ 4 ≤
        13824 * Models.model_labelled.time alg w + 13824) := by
  obtain ⟨r, hr⟩ : ∃ r, r = N := ⟨_, rfl⟩
  set P := (edges (r + 3)).card * ((edges (r + 3)).card - (r + 3 - 1)) with hP
  have hs := card_edges (r + 3)
  obtain ⟨β, hβ⟩ : ∃ β, β = (edges (r + 3)).card - (r + 3 - 1) := ⟨_, rfl⟩
  rw [show r + 3 - 1 = r + 2 by omega] at hs hβ
  have hge : r + 2 ≤ (edges (r + 3)).card := by nlinarith
  have hβ2 : 2 * β = (r + 2) * (r + 1) := by
    have h1 : 2 * β + 2 * (r + 2) = (r + 3) * (r + 2) := by omega
    nlinarith
  have hP4 : 4 * P = ((r + 3) * (r + 2)) * ((r + 2) * (r + 1)) := by
    rw [← hs, ← hβ2, hP, show r + 3 - 1 = r + 2 by omega, ← hβ]; ring
  have hq4 : 4 * (r + 3) ^ 4 ≤ 27 * (4 * P) := by
    rw [hP4]; ring_nf; omega
  have hPpos : 0 < P := by
    have : 0 < 4 * P := by rw [hP4]; positivity
    omega
  obtain ⟨w, hw, hsz, hml, ht⟩ := lower_any_labels alg (agents_two alg hsol) (q := r + 3)
    (by omega) hla hlb hab ((P - 1) / 2) (by rw [← hP]; omega)
  refine ⟨w, hw, by rw [hsz]; omega, hml, ht.imp_right fun ht => ?_⟩
  rw [hsz]
  have e : (4 * (r + 3)) ^ 4 = 64 * (4 * (r + 3) ^ 4) := by ring
  rw [e]
  omega

/-- **[Pattanayak2026Rendezvous] Theorem 1.1**: the `Ω(n⁴)` row at `model_labelled`. -/
theorem obligation_lb_Pattanayak2026Rendezvous_labelled_0 :
    Claims.rendezvous.obligation_lb_Pattanayak2026Rendezvous_labelled_0_at_model := by
  intro alg hsol
  refine ⟨13824, by norm_num, fun N => ?_⟩
  obtain ⟨w, hw, hN, -, ht⟩ := quartic_any_labels alg hsol one_pos two_pos (by norm_num) N
  exact ⟨w, hw, hN, ht⟩

/-- **[Dessmark2006Deterministic] Theorem 4.4**: the `Ω(n²)` row at `model_labelled`, from the
quartic bound. -/
theorem obligation_lb_Dessmark2006Deterministic_labelled_2 :
    Claims.rendezvous.obligation_lb_Dessmark2006Deterministic_labelled_2_at_model := by
  intro alg hsol
  refine ⟨13824, by norm_num, fun N => ?_⟩
  obtain ⟨w, hw, hN, -, ht⟩ := quartic_any_labels alg hsol one_pos two_pos (by norm_num) N
  refine ⟨w, hw, hN, ht.imp_right fun ht => le_trans ?_ ht⟩
  rcases Nat.eq_zero_or_pos (Models.model_labelled.size w) with h | h
  · show Models.model_labelled.size w ^ 2 ≤ _
    rw [h]; norm_num
  · exact Nat.pow_le_pow_right h (by norm_num)

/-- **[Pattanayak2026Rendezvous] Theorem 1.2**: the `Ω(n² log λ / log n)` row at
`model_labelled`. The witnesses have `n = 2 q` nodes and labels of `Θ(n³ log n)` bits, so that
the bound is of order `n⁵`, above the quartic bound. -/
theorem obligation_lb_Pattanayak2026Rendezvous_labelled_1 :
    Claims.rendezvous.obligation_lb_Pattanayak2026Rendezvous_labelled_1_at_model := by
  intro alg hsol
  have hsol : ∀ w, Models.model_labelled.admits alg w → Models.model_labelled.Solves alg w :=
    fun w hw => hsol w hw trivial
  refine ⟨312, by norm_num, fun N => ?_⟩
  obtain ⟨q, hq3, hqN⟩ : ∃ q, 3 ≤ q ∧ N ≤ q := ⟨N + 3, by omega, by omega⟩
  set s := (edges q).card with hs
  have hs2 : 2 * s = q * (q - 1) := card_edges q
  have hs3 : q ^ 2 ≤ 3 * s := by
    obtain ⟨r, rfl⟩ : ∃ r, q = r + 3 := ⟨q - 3, by omega⟩
    rw [show r + 3 - 1 = r + 2 by omega] at hs2
    nlinarith
  have hsq : 2 * s ≤ q ^ 2 := by
    rw [hs2, sq]; exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  set k := q ^ 3 with hk
  have hk1 : 1 ≤ k := Nat.one_le_pow _ _ (by omega)
  set T := k * s / 2 with hT
  have hT1 : 2 * T ≤ k * s := Nat.mul_div_le _ _
  have hT2 : k * s ≤ 2 * T + 1 := by omega
  have hTlt : 2 * T < (k + 1) * s := by
    have : 0 < s := by nlinarith
    rw [Nat.add_mul]; omega
  set L := Nat.log2 (2 * q) with hL
  have hL1 : 1 ≤ L := (Nat.le_log2 (by omega)).2 (by omega)
  have hTL : T + 1 < 2 ^ (10 * L) := by
    have h1 : 2 * q < 2 ^ (L + 1) := lt_two_pow_lg (2 * q)
    have h2 : 2 * (2 * T) ≤ q ^ 5 := by
      calc 2 * (2 * T) ≤ 2 * (k * s) := by omega
        _ = k * (2 * s) := by ring
        _ ≤ k * q ^ 2 := Nat.mul_le_mul_left _ hsq
        _ = q ^ 5 := by rw [hk]; ring
    have h3 : 1 ≤ q ^ 5 := Nat.one_le_pow _ _ (by omega)
    calc T + 1 ≤ (2 * q) ^ 5 := by rw [mul_pow]; omega
      _ < (2 ^ (L + 1)) ^ 5 := Nat.pow_lt_pow_left h1 (by norm_num)
      _ = 2 ^ ((L + 1) * 5) := by rw [← pow_mul]
      _ ≤ 2 ^ (10 * L) := Nat.pow_le_pow_right (by norm_num) (by omega)
  set m := 10 * L * k + 2 with hm
  have hcard : (Finset.Ico (2 ^ m) (2 ^ (m + 1))).card = 2 ^ m := by
    rw [Nat.card_Ico, pow_succ]; omega
  obtain ⟨w, l, hl, l', hl', hne, hw, hsz, hml, ht⟩ := lower_label_length alg
    (agents_two alg hsol) hq3 T k hTlt (Finset.Ico (2 ^ m) (2 ^ (m + 1)))
    (fun l hl => (Nat.two_pow_pos m).trans_le (Finset.mem_Ico.1 hl).1) (by
      rw [hcard, hm, pow_add, pow_mul]
      have := Nat.pow_le_pow_left hTL.le k
      have : 0 < (2 ^ (10 * L)) ^ k := by positivity
      omega)
  rw [Finset.mem_Ico] at hl hl'
  have hlog : Nat.log2 (min l l') = m := by
    have h0 : min l l' ≠ 0 := by
      have := Nat.two_pow_pos m; omega
    rw [Nat.log2_eq_iff h0]; omega
  have hf : Models.model_labelled.size w ^ 2 *
      (Nat.log2 (Models.model_labelled.minLabel w) + 1) /
        Nat.log2 (Models.model_labelled.size w) = (2 * q) ^ 2 * (m + 1) / L := by
    rw [hsz, hml, hlog]
  refine ⟨w, hw, trivial, ?_, ht.imp_right fun ht => ?_⟩
  · show N ≤ Models.model_labelled.size w ^ 2 *
      (Nat.log2 (Models.model_labelled.minLabel w) + 1) / Nat.log2 (Models.model_labelled.size w)
    rw [hf, Nat.le_div_iff_mul_le (by omega)]
    have hLq : L ≤ 2 * q := (Nat.log2_lt (by omega)).2 (Nat.lt_two_pow_self) |>.le
    calc N * L ≤ (2 * q) * (2 * q) := Nat.mul_le_mul (by omega) hLq
      _ = (2 * q) ^ 2 * 1 := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
  · show Models.model_labelled.size w ^ 2 *
      (Nat.log2 (Models.model_labelled.minLabel w) + 1) / Nat.log2 (Models.model_labelled.size w) ≤
      312 * Models.model_labelled.time alg w + 312
    rw [hf]
    have hm1 : m + 1 ≤ L * (13 * k) := by nlinarith
    have h1 : (2 * q) ^ 2 * (m + 1) / L ≤ (2 * q) ^ 2 * (13 * k) := by
      refine Nat.div_le_of_le_mul ?_
      calc (2 * q) ^ 2 * (m + 1) ≤ (2 * q) ^ 2 * (L * (13 * k)) := Nat.mul_le_mul_left _ hm1
        _ = _ := by ring
    have h2 : (2 * q) ^ 2 * (13 * k) = 52 * (k * q ^ 2) := by ring
    have h3 : k * q ^ 2 ≤ 3 * (k * s) := by
      calc k * q ^ 2 ≤ k * (3 * s) := Nat.mul_le_mul_left _ hs3
        _ = _ := by ring
    omega

end lower

end MobilityMatters.Survey.Rendezvous.RowsLabelled
