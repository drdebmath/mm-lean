module

public import MobilityMatters.Survey.OnlineExploration.Rows.EstimatesLevels

@[expose] public section

/-!
# Online exploration, variant `estimates`: fixed components one by one, and the bound `ϑ` for `ϑ ≤ 5/3`

Hub task #7453, on row E2, `obligation_lb_Gehnen2025Graph_estimates_0`: no algorithm has a competitive ratio
below `min(ϑ, 2)` ([Gehnen2025Graph], Theorem 3, p. 7, and Remark 4, p. 9; `ϑ` is the paper's `α`; the problem is
Definition 2, p. 3).

**Row E2 is proved here for `1 ≤ ϑ ≤ 5/3`** (before: `ϑ ≤ √13 - 2 = 1.6055…`, `EstimatesLevels`).  It stays open for
`5/3 < ϑ < 15/4`.  For `5/3 < ϑ < 5/2` the bound for ALL algorithms rises to `5/3`.

## The level

The graph is the chain of `EstimatesLower`: `K` components between two new ports, `K` odd.  As in `EstimatesLevels`, the
adversary has memory.  There, all cuts become a fixed path at one moment, after about `σ K/2` unpaid cuts; the components
before that moment gain nothing in a round trip.  Here the components are fixed one by one, from the start.

* When the first link of an odd component `j` is seen, `j` becomes *fixed* if there are at least five more unpaid cuts than
  odd components seen before (`Fixed`, `seen`; `unpaid` is that of `EstimatesLevels`).
* At the two cuts of a fixed component only links at one port are cheap: `false` at the cut on its left, `true` at the cut
  on its right (`retDoor`).  If the neighbour owns the cut, only the link at the owner is cheap (`RetCheap`).
* All other cuts follow the rule of `EstimatesLower`: the links at the owner are cheap.

## The argument

* *From port to port* (`ret_any`).  A component that owns a cut, is not fixed, and has its other cut crossed once, pays
  `σ ω` more (`owner_pays`).  A fixed component may pay nothing more.  But when the last component was fixed, there were
  three more unpaid cuts than fixed components in the end (`fixed_card`), and all unpaid cuts but two have different cuts
  that are crossed three times (`unpaid_le`).  Each of these pays `2 ω`, which covers one paying and one fixed component,
  because `σ ≤ 1`.
* *Round trips* (`ret_loop`).  Take each odd component `j` with the even one before it on the way.  If `j` is fixed, it is
  entered and left on each side only at one port, so it makes a round trip of its own and pays `σ ω` more, or a link is
  dear (`fixed_pays`, `door_pays`).  If in addition both cuts of the pair were paid for on the way out, the pair pays
  `2 σ ω` (`pair_core`): the dear link that paid for the even component leads to the port `false` or `true` of `j`, and in
  both cases `j` has to pay again.  A pair that is not fixed pays `σ ω` for each of its cuts that is not unpaid.
  Let `j₀` be the last component that is not fixed.  At its decision there were few unpaid cuts, so the pairs before it pay
  `σ ω` each on average (`before_pair`); the pairs after it are fixed.  Together: `σ ω` per pair, but for five
  (`pairs_pay`).
* *Growth.*  A round trip costs at least `K (a + 2 ω) + σ (K - 11)/2 · ω`, so the next links can weigh `K ω` if
  `11 σ ≤ K (2 - 3 σ)`.  This is possible for large `K` exactly if `σ < 2/3`.  The ratio tends to `1 + σ`.

**Why this argument stops at `5/3`** (on paper only, not in Lean).  In a chain with two ports per component the offline tour
gives a cheap port path.  On the way back the robot takes its link in every second cut and passes each component at one
port, so it pays at most one dear link for two components.  So no rule of this kind, with a tour of cheap links only, gains
more than `σ/2 · ω` per component, and the gain `σ ω` that would give `√3` needs another graph.

## Status

| source | Lean | status |
|---|---|---|
| (none) one more level with fixed components | `retGadget`, `ret_any`, `ret_loop`, `ret_tour` | PROVED (hypotheses: `0 ≤ σ ≤ 1`, `0 < ω`, `LoopPays G`, `K` odd, `11 σ ≤ K (2 - 3 σ)`) |
| (none) the recursive instance | `exists_ret` | PROVED (hypotheses: `0 ≤ σ ≤ 1`, `K` odd, `11 σ ≤ K (2 - 3 σ)`) |
| [Gehnen2025Graph] Thm 3 p. 7 with `min(ϑ, 5/3)` for `min(ϑ, 2)` | `ratio_ge_return` | PROVED (hypotheses: the algorithm explores every instance; `1 ≤ θ`; `0 < ε`) |
| [Gehnen2025Graph] Thm 3 p. 7 for `ϑ ≤ 5/3`, on `model_estimates` | `needsAt_of_le_return` | PROVED (hypotheses: `1 ≤ ϑ`, and the restriction `ϑ ≤ 5/3`) |
| (none) the best bound so far, for all `ϑ ≥ 1` | `needsAt_returnBound`, `levelsBound_le_returnBound` | PROVED |
| [Gehnen2025Graph] Thm 3 p. 7, Remark 4 p. 9 for all `ϑ ≥ 1` (row E2) | none | STATED ONLY: open for `5/3 < ϑ < 15/4` |
| (none) no rule on such a chain gains more than `σ/2 · ω` per component | none | NOT STATED: argument on paper only |

## What is not covered

* The bound `min(ϑ, 2)` for `5/3 < ϑ < 15/4`.
* Levels whose graph is not a chain, or whose components have more than two ports: NOT STATED.
* Randomised algorithms.
-/

namespace MobilityMatters.Survey.OnlineExploration.EstimatesReturn

open MobilityMatters.Formalization
open MobilityMatters.Assemble.WeightEstimates
open MobilityMatters.Survey.OnlineExploration.EstimatesLower
open MobilityMatters.Survey.OnlineExploration.EstimatesExit (dear Own own_side)
open MobilityMatters.Survey.OnlineExploration.EstimatesLevels

/-! The declarations up to `end flat` are about one level. -/

section flat

/-! ## Round trips as one walk -/

section walks

variable {V : Type} {K : ℕ} {Adj : V → V → Prop} {port : Bool → V}

/-- A step of a round trip: an edge, or a new excursion from the port where the last one ended. -/
def Con (Adj : V → V → Prop) (port : Bool → V) (u v : Bool ⊕ (Fin K × V)) : Prop :=
  SAdj Adj port u v ∨ ∃ b, u = Sum.inl b ∧ v = Sum.inl b

/-- The node stands on the side of the new port `b` of the cut `l`. -/
def OnSide (b : Bool) (l : ℕ) (u : Bool ⊕ (Fin K × V)) : Prop :=
  match b with
  | false => pos u ≤ l
  | true => l < pos u

/-- The cut `l` lies between the new port `b` and the cut `l'`. -/
def Before (b : Bool) (l l' : ℕ) : Prop :=
  match b with
  | false => l < l'
  | true => l' < l

/-- A property of all steps makes a chain. -/
theorem chain_of_step {α : Type} {P : α → α → Prop} : ∀ E : List α, (∀ u v, Step E u v → P u v) → E.IsChain P
  | [], _ => List.IsChain.nil
  | [x], _ => List.IsChain.singleton x
  | x :: y :: E, h => List.isChain_cons_cons.2 ⟨h x y (step_cons_cons.2 (Or.inl ⟨rfl, rfl⟩)),
      chain_of_step (y :: E) (fun u v hs => h u v (step_cons_cons.2 (Or.inr hs)))⟩

/-- The next node is on the side of the start, if no end node of the cut was visited. -/
theorem side_next {b : Bool} {l : ℕ} (hl : l ≤ K) {g : List (Bool ⊕ (Fin K × V))} {v : Bool ⊕ (Fin K × V)}
    (hc : (g ++ [v]).IsChain (Con Adj port)) (hb : (g ++ [v]).head? = some (Sum.inl b))
    (hs : ∀ u ∈ g, OnSide b l u) (hu : ∀ u ∈ g, ¬ atCut port l u) : OnSide b l v := by
  rcases List.eq_nil_or_concat g with rfl | ⟨g', z, rfl⟩
  · simp only [List.nil_append, List.head?_cons, Option.some.injEq] at hb
    subst hb
    cases b <;> simp only [OnSide, pos] <;> omega
  · rw [List.concat_eq_append] at *
    have h1 : Con Adj port z v := Step.rel (l := g' ++ [z] ++ [v]) ⟨g', [], by simp⟩ hc
    have h2 := hs z (by simp)
    have h3 := hu z (by simp)
    rcases h1 with h1 | ⟨b', rfl, rfl⟩
    · by_cases he : pos z = pos v
      · cases b <;> simp only [OnSide] at h2 ⊢ <;> omega
      · have h4 := h1.port_of_ne he
        have h5 := h1.pos
        have h6 : ¬ (pos z = l ∨ pos z = l + 1) := fun h => h3 ⟨h4.1, h⟩
        cases b <;> simp only [OnSide] at h2 ⊢ <;> omega
    · exact h2

/-- As long as no end node of a cut was visited, the walk is on the side of its start. -/
theorem side_all {b : Bool} {l : ℕ} (hl : l ≤ K) (g : List (Bool ⊕ (Fin K × V)))
    (hc : g.IsChain (Con Adj port)) (hb : ∀ x, g.head? = some x → x = Sum.inl b)
    (hu : ∀ u ∈ g, ¬ atCut port l u) : ∀ u ∈ g, OnSide b l u := by
  induction g using List.reverseRecOn with
  | nil => simp
  | append_singleton g v ih =>
    have h1 := ih (hc.prefix (List.prefix_append g [v])) (fun x hx => hb x (by
      cases g with
      | nil => simp at hx
      | cons y g => simpa using hx)) (fun u hu' => hu u (List.mem_append_left _ hu'))
    intro u hu'
    rcases List.mem_append.1 hu' with h | h
    · exact h1 u h
    · obtain rfl : u = v := by simpa using h
      obtain ⟨x, hx⟩ : ∃ x, (g ++ [u]).head? = some x := by
        cases g with
        | nil => exact ⟨u, rfl⟩
        | cons y g => exact ⟨y, rfl⟩
      exact side_next hl hc (by rw [hx, hb x hx]) h1 (fun w hw => hu w (List.mem_append_left _ hw))

/-- The first visited end node of a cut is on the side of the start. -/
theorem owner_onSide {b : Bool} {l : ℕ} (hl : l ≤ K) {g : List (Bool ⊕ (Fin K × V))}
    (hc : g.IsChain (Con Adj port)) (hb : ∀ x, g.head? = some x → x = Sum.inl b) {w}
    (ho : owner port g l = some w) : OnSide b l w := by
  unfold owner at ho
  obtain ⟨-, A, B, rfl, hA⟩ := List.find?_eq_some_iff_append.1 ho
  have hA : ∀ u ∈ A, ¬ atCut port l u := fun u hu => by simpa using hA u hu
  have hp : (A ++ [w]) <+: A ++ w :: B := ⟨B, by simp⟩
  obtain ⟨x, hx⟩ : ∃ x, (A ++ [w]).head? = some x := by
    cases A with
    | nil => exact ⟨w, rfl⟩
    | cons y A => exact ⟨y, rfl⟩
  have hx' : (A ++ w :: B).head? = some x := by
    cases A with
    | nil => exact hx
    | cons y A => exact hx
  refine side_next hl (hc.prefix hp) (by rw [hx, hb x hx']) (side_all hl A (hc.prefix ⟨w :: B, rfl⟩) ?_ hA) hA
  intro y hy
  cases A with
  | nil => simp at hy
  | cons z A => exact hb y hy

end walks

variable {σ a p ω : ℝ} (G : Gadget σ a p ω) {K : ℕ}

open Classical in
/-- The crossings of the cut `l` in the walk `g` with the property `P`. -/
noncomputable def tally (P : Bool ⊕ (Fin K × G.V) → Bool ⊕ (Fin K × G.V) → Prop) (l : ℕ)
    (g : List (Bool ⊕ (Fin K × G.V))) : ℕ :=
  stepSum (fun u v => if SAdj G.Adj G.port u v ∧ cross l u v ∧ P u v then 1 else 0) g

variable {G}

/-- A crossing with the property is counted. -/
theorem tally_pos {P : Bool ⊕ (Fin K × G.V) → Bool ⊕ (Fin K × G.V) → Prop} {l : ℕ} {g} {u v}
    (hs : Step g u v) (h1 : SAdj G.Adj G.port u v) (h2 : cross l u v) (h3 : P u v) : 1 ≤ tally G P l g := by
  classical
  refine le_trans (le_of_eq ?_) (le_stepSum _ g hs)
  exact (ite_eq_left ⟨h1, h2, h3⟩).symm

/-- A positive count has a crossing. -/
theorem tally_step {P : Bool ⊕ (Fin K × G.V) → Bool ⊕ (Fin K × G.V) → Prop} {l : ℕ} {g}
    (h : 1 ≤ tally G P l g) : ∃ u v, Step g u v ∧ SAdj G.Adj G.port u v ∧ cross l u v ∧ P u v := by
  classical
  by_contra hn
  push Not at hn
  have : tally G P l g = 0 := by
    unfold tally
    refine (stepSum_congr (g := fun _ _ => 0) _ (fun u v hs => ite_eq_right ?_)).trans (stepSum_zero _)
    rintro ⟨h1, h2, h3⟩
    exact hn u v hs h1 h2 h3
  omega

/-- The count is monotone in the property. -/
theorem tally_le {P Q : Bool ⊕ (Fin K × G.V) → Bool ⊕ (Fin K × G.V) → Prop} {l : ℕ} {g}
    (h : ∀ u v, Step g u v → cross l u v → P u v → Q u v) : tally G P l g ≤ tally G Q l g := by
  classical
  have : (tally G P l g : ℝ) ≤ tally G Q l g := by
    have e : ∀ P : Bool ⊕ (Fin K × G.V) → Bool ⊕ (Fin K × G.V) → Prop, (tally G P l g : ℝ) =
        stepSum (fun u v => if SAdj G.Adj G.port u v ∧ cross l u v ∧ P u v then (1 : ℝ) else 0) g := fun P => by
      have := stepSum_ite (fun u v => SAdj G.Adj G.port u v ∧ cross l u v ∧ P u v) (1 : ℝ) g
      rw [this, one_mul]; rfl
    rw [e, e]
    refine stepSum_le g (fun u v hs => ?_)
    by_cases h1 : SAdj G.Adj G.port u v ∧ cross l u v ∧ P u v
    · rw [ite_eq_left h1, ite_eq_left ⟨h1.1, h1.2.1, h u v hs h1.2.1 h1.2.2⟩]
    · rw [ite_eq_right h1]; split_ifs <;> norm_num
  exact_mod_cast this

/-- The count is monotone in the walk. -/
theorem tally_prefix {P : Bool ⊕ (Fin K × G.V) → Bool ⊕ (Fin K × G.V) → Prop} {l : ℕ} {g h}
    (hg : g <+: h) : tally G P l g ≤ tally G P l h := by
  obtain ⟨r, rfl⟩ := hg
  exact stepSum_prefix_le_nat r g

/-- Crossings with and without a property. -/
theorem tally_add (P Q : Bool ⊕ (Fin K × G.V) → Bool ⊕ (Fin K × G.V) → Prop) (l : ℕ) (g) :
    tally G (fun u v => P u v ∧ Q u v) l g + tally G (fun u v => P u v ∧ ¬ Q u v) l g = tally G P l g := by
  classical
  unfold tally
  rw [← stepSum_add]
  refine stepSum_congr g (fun u v _ => ?_)
  by_cases h1 : SAdj G.Adj G.port u v <;> by_cases h2 : cross l u v <;> by_cases h3 : P u v <;>
    by_cases h4 : Q u v <;> simp [h1, h2, h3, h4]

/-- All crossings. -/
theorem fcnt_eq (l : ℕ) (g : List (Bool ⊕ (Fin K × G.V))) : fcnt G l g = tally G (fun _ _ => True) l g := by
  classical
  unfold fcnt tally
  exact stepSum_congr g (fun u v _ => by simp)

variable {Es : List (List (Bool ⊕ (Fin K × G.V)))}

/-- Counting over the excursions is counting over the whole walk. -/
theorem tally_flat (hK : 0 < K) (hV : Valid (SAdj G.Adj G.port) Sum.inl Es)
    (P : Bool ⊕ (Fin K × G.V) → Bool ⊕ (Fin K × G.V) → Prop) [∀ u v, Decidable (P u v)] (l : ℕ) :
    esum (fun u v => if cross l u v ∧ P u v then 1 else 0) Es = tally G P l Es.flatten := by
  classical
  unfold tally
  rw [flat_esum (fun b b' => ite_eq_right (fun h => sadj_inl hK b b' h.1)) hV]
  refine esum_congr Es (fun E hE u v hs => ?_)
  have := hs.rel (hV E hE).2.1
  simp [this]

/-- A round trip is one walk. -/
theorem con_chain (hV : Valid (SAdj G.Adj G.port) Sum.inl Es) (hl : Loop Es) :
    Es.flatten.IsChain (Con G.Adj G.port) := by
  rw [List.isChain_flatten (fun h => (hV _ h).1 rfl)]
  refine ⟨fun E hE => (hV E hE).2.1.imp (fun _ _ h => Or.inl h), ?_⟩
  refine (hl.1).imp_of_mem_imp ?_
  intro E F hE hF h x hx y hy
  obtain ⟨-, -, -, b, hb⟩ := hV E hE
  rw [← h] at hy
  rw [hb] at hx hy
  exact Or.inr ⟨b, (Option.some.inj hx).symm, (Option.some.inj hy).symm⟩

/-- A round trip starts and ends at the same new port. -/
theorem loop_ends (hV : Valid (SAdj G.Adj G.port) Sum.inl Es) (hC : ∀ v, v ∈ Es.flatten) (hl : Loop Es) :
    ∃ b, Es.flatten.head? = some (Sum.inl b) ∧ Es.flatten.getLast? = some (Sum.inl b) := by
  have hne : Es ≠ [] := by
    rintro rfl; exact absurd (hC (Sum.inl false)) (by simp)
  obtain ⟨n0, -, ⟨b, hb⟩, -⟩ := hV _ (List.head_mem hne)
  obtain ⟨n1, -, -, b', hb'⟩ := hV _ (List.getLast_mem hne)
  have hbb : (Sum.inl b : Bool ⊕ (Fin K × G.V)) = Sum.inl b' := by
    have := hl.2
    rw [List.head?_eq_some_head hne, List.getLast?_eq_some_getLast hne] at this
    simp only [Option.bind_some] at this
    rw [hb, hb'] at this
    exact Option.some.inj this
  refine ⟨b, ?_, ?_⟩
  · cases Es with
    | nil => exact absurd rfl hne
    | cons E Fs => rw [List.flatten_cons, List.head?_append_of_ne_nil _ (hV E (by simp)).1]; exact hb
  · conv_lhs => rw [← List.dropLast_append_getLast hne]
    rw [List.flatten_append, List.flatten_singleton, List.getLast?_append_of_ne_nil _ n1, hb', hbb]

/-- The changes of side of a round trip are its crossings. -/
theorem con_sum {g : List (Bool ⊕ (Fin K × G.V))} (hc : g.IsChain (Con G.Adj G.port)) (l : ℕ) :
    stepSum (fun u v => if (pos u ≤ l ∧ ¬ pos v ≤ l) ∨ (pos v ≤ l ∧ ¬ pos u ≤ l) then 1 else 0) g = fcnt G l g := by
  classical
  unfold fcnt
  refine stepSum_congr g (fun u v hs => ?_)
  rcases hs.rel hc with h | ⟨b, rfl, rfl⟩
  · simp [h, cross]
  · rw [ite_eq_right (by omega), ite_eq_right (fun h => cross_ne G h.2 rfl)]

/-- **A cut crossed twice too early is crossed four times**: the walk has crossed `l` twice, and has still to visit a node
beyond it. -/
theorem cross_four (hK : 0 < K) (hV : Valid (SAdj G.Adj G.port) Sum.inl Es) (hC : ∀ v, v ∈ Es.flatten) (hl : Loop Es)
    {b : Bool} (hb : Es.flatten.head? = some (Sum.inl b)) {g r : List (Bool ⊕ (Fin K × G.V))}
    (hg : g ++ r = Es.flatten) (hne : g ≠ []) {l : ℕ} {z} (hz : z ∈ r) (hzl : ¬ OnSide b l z) (hlK : l ≤ K)
    (h2 : 2 ≤ fcnt G l g) : 4 ≤ cnt l Es := by
  have hc := con_chain hV hl
  have he := loop_even hV hC hl l
  rw [← fcnt_flat hK hV] at he ⊢
  rcases List.eq_nil_or_concat g with rfl | ⟨g', x, rfl⟩
  · exact absurd rfl hne
  rw [List.concat_eq_append] at *
  have hg' : g' ++ x :: r = Es.flatten := by rw [← hg]; simp
  have hc1 : (g' ++ [x]).IsChain (Con G.Adj G.port) := hc.prefix ⟨r, hg⟩
  have hc2 : (x :: r).IsChain (Con G.Adj G.port) := hc.suffix ⟨g', hg'⟩
  have e : fcnt G l Es.flatten = fcnt G l (g' ++ [x]) + fcnt G l (x :: r) := by
    unfold fcnt; rw [← hg', stepSum_split]
  have hx : (g' ++ [x]).head? = some (Sum.inl b) := by
    rw [← hb, ← hg]; exact (List.head?_append_of_ne_nil _ (by simp)).symm
  have hpar := parity_changes (fun u : Bool ⊕ (Fin K × G.V) => pos u ≤ l) (g' ++ [x]) _ x hx (by simp)
  rw [con_sum hc1] at hpar
  rcases Nat.eq_zero_or_pos (fcnt G l (x :: r)) with h0 | h0
  · have := side_const (fun u : Bool ⊕ (Fin K × G.V) => pos u ≤ l) (x :: r) x rfl (by rw [con_sum hc2]; exact h0) z
      (List.mem_cons_of_mem _ hz)
    have h3 : ¬ (pos (Sum.inl b : Bool ⊕ (Fin K × G.V)) ≤ l ↔ pos x ≤ l) := by
      have p0 : pos (Sum.inl false : Bool ⊕ (Fin K × G.V)) = 0 := rfl
      have p1 : pos (Sum.inl true : Bool ⊕ (Fin K × G.V)) = K + 1 := rfl
      cases b
      · have : ¬ pos z ≤ l := hzl
        rw [p0]; omega
      · have : ¬ l < pos z := hzl
        rw [p1]; omega
    rw [ite_eq_right h3] at hpar
    omega
  · omega

/-- A round trip crosses every cut at least twice. -/
theorem loop_two (hK : 0 < K) (hV : Valid (SAdj G.Adj G.port) Sum.inl Es) (hC : ∀ v, v ∈ Es.flatten) (hl : Loop Es)
    {l : ℕ} (hlK : l ≤ K) : 2 ≤ cnt l Es := by
  have hc := con_chain hV hl
  have he := loop_even hV hC hl l
  obtain ⟨b, hb, -⟩ := loop_ends hV hC hl
  rcases Nat.eq_zero_or_pos (cnt l Es) with h0 | h0
  · rw [← fcnt_flat hK hV] at h0
    have h1 := side_const (fun u : Bool ⊕ (Fin K × G.V) => pos u ≤ l) _ _ hb (by rw [con_sum hc]; exact h0)
    have h2 := h1 _ (hC (Sum.inl false))
    have h3 := h1 _ (hC (Sum.inl true))
    have : pos (Sum.inl false : Bool ⊕ (Fin K × G.V)) ≤ l := Nat.zero_le _
    have h4 := h3.2 (h2.1 this)
    simp only [pos] at h4; omega
  · omega

/-- **A component entered and left on each side only at one port** pays `σ ω` more in a round trip (`path_pays` of
`EstimatesLevels` without a condition on the other end of the link). -/
theorem door_pays (hL : LoopPays G) (hV : Valid (SAdj G.Adj G.port) Sum.inl Es)
    (hC : ∀ v, v ∈ Es.flatten) (hl : Loop Es) {j : ℕ} (hj : j < K)
    (h1 : ∀ u v, Step Es.flatten u v → SAdj G.Adj G.port u v → cross j u v →
      u = Sum.inr (⟨j, hj⟩, G.port false) ∨ v = Sum.inr (⟨j, hj⟩, G.port false))
    (h2 : ∀ u v, Step Es.flatten u v → SAdj G.Adj G.port u v → cross (j + 1) u v →
      u = Sum.inr (⟨j, hj⟩, G.port true) ∨ v = Sum.inr (⟨j, hj⟩, G.port true)) :
    a + σ * ω ≤ inside G Es j := by
  classical
  refine hL _ (subs_valid hV j) (subs_cover hC hj) ?_
  have hc := con_chain hV hl
  let R : Bool ⊕ (Fin K × G.V) → Bool ⊕ (Fin K × G.V) → Prop := fun u v => (∃ b, u = Sum.inl b ∧ v = Sum.inl b) ∨
    (SAdj G.Adj G.port u v ∧
      (cross j u v → u = Sum.inr (⟨j, hj⟩, G.port false) ∨ v = Sum.inr (⟨j, hj⟩, G.port false)) ∧
      (cross (j + 1) u v → u = Sum.inr (⟨j, hj⟩, G.port true) ∨ v = Sum.inr (⟨j, hj⟩, G.port true)))
  have hR : Es.flatten.IsChain R := chain_of_step _ (fun u v hs => by
    rcases hs.rel hc with h | h
    · exact Or.inr ⟨h, h1 u v hs h, h2 u v hs h⟩
    · exact Or.inl h)
  let φ : Bool ⊕ (Fin K × G.V) → Bool := fun u => decide (j + 1 < pos u)
  have hstep : ∀ u v x, (pos u = pos v ∨ pos u + 1 = pos v ∨ pos v + 1 = pos u) →
      (cross j u v → u = Sum.inr (⟨j, hj⟩, G.port false) ∨ v = Sum.inr (⟨j, hj⟩, G.port false)) →
      (cross (j + 1) u v → u = Sum.inr (⟨j, hj⟩, G.port true) ∨ v = Sum.inr (⟨j, hj⟩, G.port true)) →
      comp j u = some x → comp j v = none → x = G.port (φ v) := by
    intro u v x p3 c1 c2 hu hv
    have p1 := comp_pos hu
    have p2 := (comp_eq_none hj).1 hv
    obtain ⟨_, e⟩ := comp_eq_some.1 hu
    have key : ∀ b, (u = Sum.inr (⟨j, hj⟩, G.port b) ∨ v = Sum.inr (⟨j, hj⟩, G.port b)) → x = G.port b := by
      rintro b (h | h)
      · rw [e] at h
        simpa using h
      · rw [h] at p2; exact absurd rfl p2
    rcases Nat.lt_or_ge (j + 1) (pos v) with h | h
    · have e : φ v = true := decide_eq_true h
      rw [e]; exact key true (c2 (by unfold cross; omega))
    · have e : φ v = false := decide_eq_false (by omega)
      rw [e]; exact key false (c1 (by unfold cross; omega))
  have cs : ∀ l (u v : Bool ⊕ (Fin K × G.V)), cross l v u → cross l u v := by
    intro l u v h; unfold cross at h ⊢; omega
  obtain ⟨g1, g2, g3, -⟩ := link_parts (comp j) φ G.port R (by
      rintro u v (⟨b, rfl, rfl⟩ | ⟨hs, -, -⟩) hu hv
      · rfl
      · have p1 := (comp_eq_none hj).1 hu
        have p2 := (comp_eq_none hj).1 hv
        have p3 := hs.pos
        show decide _ = decide _
        rw [decide_eq_decide]; omega) (by
      rintro u v y (⟨b, rfl, rfl⟩ | ⟨hs, c1, c2⟩) hu hv
      · simp [comp] at hv
      · exact hstep v u y (by have := hs.pos; omega) (fun h => (c1 (cs _ _ _ h)).symm)
          (fun h => (c2 (cs _ _ _ h)).symm) hv hu) (by
      rintro u v x (⟨b, rfl, rfl⟩ | ⟨hs, c1, c2⟩) hu hv
      · simp [comp] at hu
      · exact hstep u v x (by have := hs.pos; omega) c1 c2 hu hv) Es.flatten hR
  rw [← subs_eq_parts j Es hV] at g1 g2 g3
  refine ⟨g1, ?_⟩
  have hsne : subs j Es ≠ [] := by
    intro h; have := subs_cover hC hj (G.port false); rw [h] at this; simp at this
  obtain ⟨b, f1, f2⟩ := loop_ends hV hC hl
  rw [List.head?_eq_some_head hsne, List.getLast?_eq_some_getLast hsne]
  simp only [Option.bind_some]
  rw [g2 _ f1 rfl _ (List.head?_eq_some_head hsne), g3 _ f2 rfl _ (List.getLast?_eq_some_getLast hsne)]

/-- A component that owns a cut was entered over its other cut, at the owner. -/
theorem entry_step {g : List (Bool ⊕ (Fin K × G.V))} (hg : g.IsChain (Flat G.Adj G.port)) {b : Bool}
    (hb : g.head? = some (Sum.inl b)) {l j e : ℕ} (h : Owns G.port g l j e) :
    ∃ z w, owner G.port g l = some w ∧ Step g z w ∧ SAdj G.Adj G.port z w ∧ cross e z w := by
  classical
  obtain ⟨w, h1, h2, h3, h4⟩ := h
  obtain ⟨hw, -⟩ := owner_some h1
  obtain ⟨v, hv⟩ : ∃ v, g.find? (fun v => decide (pos v = j + 1)) = some v :=
    Option.isSome_iff_exists.1 (List.find?_isSome.2 ⟨w, hw, by simpa using h2⟩)
  obtain ⟨hpv, A, B, hAB, hA⟩ := List.find?_eq_some_iff_append.1 hv
  have hpv : pos v = j + 1 := by simpa using hpv
  have hA : ∀ a ∈ A, pos a ≠ j + 1 := fun a ha => by simpa using hA a ha
  obtain ⟨z, hzA, E, hE, hs⟩ := pred_step (Q := fun v : Bool ⊕ (Fin K × G.V) => pos v = j + 1) [g] (by
    intro E hE y hy
    obtain rfl : E = g := by simpa using hE
    rw [hb] at hy
    obtain rfl := Option.some.inj hy
    cases b <;> simp only [pos] <;> omega) A v B (by simpa using hAB) hpv
  rw [(by simpa using hE : E = g)] at hs
  have hz := hA z hzA
  have hadj : SAdj G.Adj G.port z v := by
    rcases hs.rel hg with h | ⟨b, b', rfl, rfl⟩
    · exact h
    · exfalso; cases b' <;> simp only [pos] at hpv <;> omega
  have hport := hadj.port_of_ne (by rw [hpv]; exact hz)
  have hpos := hadj.pos
  -- the owner is the first visited node of the component
  have hnA : A.find? (fun v => decide (atCut G.port l v)) = none := by
    cases hc : A.find? (fun v => decide (atCut G.port l v)) with
    | none => rfl
    | some y =>
      unfold owner at h1
      rw [hAB, List.find?_append, hc] at h1
      obtain rfl := Option.some.inj h1
      exact absurd h2 (hA y (List.mem_of_find?_eq_some hc))
  have hvc : atCut G.port l v := ⟨hport.2, by omega⟩
  have hwv : owner G.port g l = some v := by
    unfold owner
    rw [hAB, List.find?_append, hnA, Option.none_or, List.find?_cons_of_pos (by simpa using hvc)]
  have hnl : ¬ (pos z = l ∨ pos z = l + 1) := fun h => by
    have := List.find?_eq_none.1 hnA z hzA
    rw [decide_eq_true_iff] at this
    exact this ⟨hport.1, h⟩
  exact ⟨z, v, hwv, hs, hadj, by unfold cross; omega⟩

/-! ## The rule -/

/-- The node is an end node of a link of component `j` to a neighbour. -/
def Touch {V : Type} (port : Bool → V) (j : ℕ) (u : Bool ⊕ (Fin K × V)) : Prop := atCut port j u ∨ atCut port (j + 1) u

open Classical in
/-- The odd components of which a link was seen. -/
noncomputable def seen {V : Type} (port : Bool → V) (g : List (Bool ⊕ (Fin K × V))) : Finset ℕ :=
  (Finset.range K).filter (fun j => j % 2 = 1 ∧ ∃ u ∈ g, Touch port j u)

/-- The walk `h` sees the first link of component `j` at the node `v`, after the beginning `g`. -/
def Decided {V : Type} (port : Bool → V) (j : ℕ) (h g : List (Bool ⊕ (Fin K × V))) (v : Bool ⊕ (Fin K × V)) : Prop :=
  (g ++ [v]) <+: h ∧ (∀ u ∈ g, ¬ Touch port j u) ∧ Touch port j v

variable (G) in
/-- **The component `j` is fixed**: `j` is odd, and when its first link was seen, the unpaid cuts were at least five more
than the odd components seen before. -/
def Fixed (j : ℕ) (h : List (Bool ⊕ (Fin K × G.V))) : Prop :=
  j % 2 = 1 ∧ j < K ∧ ∃ g v, Decided G.port j h g v ∧ (seen G.port g).card + 5 ≤ (unpaid G g).card

/-- The odd one of the two components at the cut `l`. -/
def mid (l : ℕ) : ℕ := if l % 2 = 1 then l else l - 1

/-- The port of the component `mid l` at the cut `l`: `false` if the cut is on its left, `true` if it is on its right. -/
def retDoor {V : Type} (port : Bool → V) (l : ℕ) : Bool ⊕ (Fin K × V) :=
  if l % 2 = 1 then stand K port (fun _ => false) (l + 1) else stand K port (fun _ => true) l

variable (G) in
/-- **The cheap links of the cut `l`.**  The rule of `EstimatesLower`: the links at the owner.  If the odd component at the
cut is fixed, only links at its `retDoor` are cheap: all of them if the component owns the cut, else the one at the owner. -/
def RetCheap (l : ℕ) (h : List (Bool ⊕ (Fin K × G.V))) (u v : Bool ⊕ (Fin K × G.V)) : Prop :=
  ((owner G.port h l = some u ∨ owner G.port h l = some v) ∨
    (Fixed G (mid l) h ∧ ∃ w, owner G.port h l = some w ∧ pos w = mid l + 1)) ∧
  (Fixed G (mid l) h → u = retDoor G.port l ∨ v = retDoor G.port l)

variable (G) in
open Classical in
/-- The weights of the links. -/
noncomputable def retLink (h : List (Bool ⊕ (Fin K × G.V))) (u v : Bool ⊕ (Fin K × G.V)) : ℝ :=
  if RetCheap G (min (pos u) (pos v)) h u v then ω else (1 + σ) * ω

variable (G) in
/-- The true weights of the new level after the walk `h`. -/
noncomputable def retW (h : List (Bool ⊕ (Fin K × G.V))) : Bool ⊕ (Fin K × G.V) → Bool ⊕ (Fin K × G.V) → ℝ :=
  glue (fun j => G.W (h.filterMap (comp j))) (retLink G h) ω

variable (G) in
/-- The dear crossings of the cut `l`. -/
noncomputable def retDear (l : ℕ) (Es : List (List (Bool ⊕ (Fin K × G.V)))) : ℕ :=
  tally G (fun u v => ¬ RetCheap G l Es.flatten u v) l Es.flatten

/-- The two cuts of an odd component and its ports there. -/
theorem door_eq {V : Type} {port : Bool → V} {j : ℕ} (hj : j < K) (ho : j % 2 = 1) :
    mid j = j ∧ mid (j + 1) = j ∧ retDoor port j = Sum.inr (⟨j, hj⟩, port false) ∧
      retDoor port (j + 1) = Sum.inr (⟨j, hj⟩, port true) := by
  refine ⟨ite_eq_left ho, ite_eq_right (by omega), ?_, ?_⟩
  · unfold retDoor; rw [ite_eq_left ho]; simp [stand, hj]
  · unfold retDoor; rw [ite_eq_right (by omega)]; simp [stand, hj]

/-- Every component is reached. -/
theorem decided_exists {V : Type} {port : Bool → V} {j : ℕ} {h : List (Bool ⊕ (Fin K × V))}
    (hh : ∃ u ∈ h, Touch port j u) : ∃ g v, Decided port j h g v := by
  classical
  obtain ⟨u, hu, ht⟩ := hh
  obtain ⟨v, hv⟩ : ∃ v, h.find? (fun v => decide (Touch port j v)) = some v :=
    Option.isSome_iff_exists.1 (List.find?_isSome.2 ⟨u, hu, by simpa using ht⟩)
  obtain ⟨h1, A, B, rfl, hA⟩ := List.find?_eq_some_iff_append.1 hv
  exact ⟨A, v, ⟨B, by simp⟩, fun u hu => by simpa using hA u hu, by simpa using h1⟩

/-- Whether a component is fixed does not change after an end node of one of its links was visited. -/
theorem fixed_append {l : ℕ} {h : List (Bool ⊕ (Fin K × G.V))} {x} (hx : x ∈ h) (hc : atCut G.port l x) (v) :
    Fixed G (mid l) (h ++ [v]) ↔ Fixed G (mid l) h := by
  constructor
  · rintro ⟨h1, h2, g, u, ⟨h3, h4, h5⟩, h6⟩
    refine ⟨h1, h2, g, u, ⟨?_, h4, h5⟩, h6⟩
    rcases List.prefix_concat_iff.1 h3 with h7 | h7
    · obtain ⟨rfl, -⟩ := List.append_inj' h7 rfl
      refine absurd ?_ (h4 x hx)
      unfold mid at h1 ⊢
      split_ifs at h1 ⊢ with ho
      · exact Or.inl hc
      · have : l - 1 + 1 = l := by omega
        exact Or.inr (by rw [this]; exact hc)
    · exact h7
  · rintro ⟨h1, h2, g, u, ⟨h3, h4, h5⟩, h6⟩
    exact ⟨h1, h2, g, u, ⟨h3.trans (List.prefix_append _ _), h4, h5⟩, h6⟩

/-- **Few components are fixed**: at some moment there were three more unpaid cuts than fixed components in the end. -/
theorem fixed_card {h : List (Bool ⊕ (Fin K × G.V))} (F : Finset ℕ) (hF : ∀ j ∈ F, Fixed G j h) (hne : F.Nonempty) :
    ∃ g, g <+: h ∧ F.card + 3 ≤ (unpaid G g).card := by
  classical
  have h2 := fun j hj => (hF j hj).2.2
  choose! gg vv hd using h2
  obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image F (fun j => (gg j).length) hne
  obtain ⟨⟨d1, d2, d3⟩, d4⟩ := hd m hm
  refine ⟨gg m, (List.prefix_append _ _).trans d1, ?_⟩
  have hsub : F ⊆ seen G.port (gg m) ∪ {pos (vv m) - (pos (vv m) + 1) % 2, pos (vv m) - 2} := by
    intro j hj
    obtain ⟨⟨e1, e2, e3⟩, -⟩ := hd j hj
    obtain ⟨o1, o2, -⟩ := hF j hj
    have hlen := hmax j hj
    rcases Nat.lt_or_ge (gg j).length (gg m).length with hlt | hge
    · refine Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_range.2 o2, o1, vv j, ?_, e3⟩)
      have := List.prefix_of_prefix_length_le e1 ((List.prefix_append _ _).trans d1) (by simp; omega)
      exact this.subset (by simp)
    · have h5 : gg j ++ [vv j] = gg m ++ [vv m] :=
        (List.prefix_of_prefix_length_le e1 d1 (by simp; omega)).eq_of_length (by simp; omega)
      have h6 : vv j = vv m := by simpa using (List.append_inj' h5 rfl).2
      rw [h6] at e3
      refine Finset.mem_union_right _ ?_
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases e3 with ⟨-, h⟩ | ⟨-, h⟩ <;> omega
  have := (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add_left (Finset.card_le_two) _))
  omega

/-! ## The cost -/

/-- The cost: inside the components, `ω` per crossing of a cut, and `σ ω` more per dear crossing. -/
theorem ret_cost (hK : 0 < K) (hV : Valid (SAdj G.Adj G.port) Sum.inl Es) :
    esum (retW G Es.flatten) Es = ∑ j ∈ Finset.range K, inside G Es j +
      ∑ l ∈ Finset.range (K + 1), (ω * cnt l Es + σ * ω * retDear G l Es) := by
  classical
  unfold retW
  rw [esum_congr Es (fun E hE u v hs => glue_split _ _ ω (hs.rel (hV E hE).2.1)), esum_add, esum_sum, esum_sum]
  congr 1
  · refine Finset.sum_congr rfl (fun j _ => ?_)
    unfold inside
    rw [subs_flatten]
    refine subs_esum j _ ?_ ?_ Es
    · intro a b x y ha hb; simp only [ha, hb]
    · rintro a b (h | h)
      · simp only [h]
      · simp only [h]; split <;> simp_all
  · refine Finset.sum_congr rfl (fun l _ => ?_)
    unfold retDear
    rw [← tally_flat hK hV]
    unfold cnt
    rw [← esum_ite, ← esum_ite, ← esum_add]
    refine esum_congr Es (fun E hE u v hs => ?_)
    by_cases hx : cross l u v
    · have h1 := (hs.rel (hV E hE).2.1).pos
      have h2 := hx
      unfold cross at h2
      have h3 : min (pos u) (pos v) = l := by omega
      rw [ite_eq_left hx, ite_eq_left hx]
      unfold retLink
      rw [h3]
      by_cases ho : RetCheap G l Es.flatten u v
      · rw [ite_eq_left ho, ite_eq_right (fun h => h.2 ho), add_zero]
      · rw [ite_eq_right ho, ite_eq_left ⟨hx, ho⟩]; ring
    · rw [ite_eq_right hx, ite_eq_right hx, ite_eq_right (fun h => hx h.1), add_zero]

/-- A crossing that is dear for the rule of `EstimatesLower` is dear, if the owner is not in a fixed component. -/
theorem not_cheap {h : List (Bool ⊕ (Fin K × G.V))} {l j e : ℕ} (ho : Owns G.port h l j e) (hj : ¬ Fixed G j h)
    {u v : Bool ⊕ (Fin K × G.V)} (hn : ¬ (owner G.port h l = some u ∨ owner G.port h l = some v)) : ¬ RetCheap G l h u v := by
  rintro ⟨h1 | ⟨h1, w, h2, h3⟩, -⟩
  · exact hn h1
  · obtain ⟨w', k1, k2, -⟩ := ho
    rw [k1] at h2
    obtain rfl := Option.some.inj h2
    have : mid l = j := by omega
    rw [this] at h1; exact hj h1

/-- The same for the numbers of crossings. -/
theorem dear_le (hK : 0 < K) (hV : Valid (SAdj G.Adj G.port) Sum.inl Es) {l j e : ℕ}
    (ho : Owns G.port Es.flatten l j e) (hj : ¬ Fixed G j Es.flatten) : dear G.port l Es ≤ retDear G l Es := by
  classical
  unfold dear retDear
  rw [tally_flat hK hV]
  exact tally_le (fun u v _ _ h => not_cheap ho hj h)

/-- What paying owners pay above `a` per component. -/
theorem collect (h0 : 0 ≤ σ) (hω : 0 < ω) (hV : Valid (SAdj G.Adj G.port) Sum.inl Es) (hC : ∀ v, v ∈ Es.flatten)
    (S : Finset ℕ) (hS : ∀ l ∈ S, l ≤ K ∧ ∃ j e, Owns G.port Es.flatten l j e ∧
      a + σ * ω ≤ inside G Es j + σ * ω * retDear G l Es) :
    K * a + σ * ω * S.card ≤ ∑ j ∈ Finset.range K, inside G Es j +
      ∑ l ∈ Finset.range (K + 1), σ * ω * retDear G l Es := by
  classical
  obtain ⟨J, E, hJE⟩ := owner_maps G.port Es.flatten
  have hq : 0 ≤ σ * ω := by positivity
  have hS' : ∀ l ∈ S, ∃ e, Owns G.port Es.flatten l (J l) e ∧
      a + σ * ω ≤ inside G Es (J l) + σ * ω * retDear G l Es := by
    intro l hl
    obtain ⟨-, j, e, h1, h2⟩ := hS l hl
    rw [(hJE l j e h1).1]; exact ⟨e, h1, h2⟩
  have i1 := charge (a := a) (K := K) (X := inside G Es) (S := S) (Q := ∅) (J := J)
    (fun j hj => inside_ge G hV hC (Finset.mem_range.1 hj)) (by
      intro l hl l' hl' h
      obtain ⟨e, h1, -⟩ := hS' l hl
      obtain ⟨e', h2, -⟩ := hS' l' hl'
      have h : J l = J l' := h
      rw [h] at h1
      exact owns_inj hV h1 h2) (by
      intro l hl
      obtain ⟨e, ⟨w, -, -, h, -⟩, -⟩ := hS' l hl
      exact Finset.mem_range.2 h) (by simp) (by simp)
  rw [Finset.sum_empty, add_zero] at i1
  have i2 : ∑ l ∈ S, σ * ω * (retDear G l Es : ℝ) ≤ ∑ l ∈ Finset.range (K + 1), σ * ω * (retDear G l Es : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg (fun l hl => Finset.mem_range.2 (by have := (hS l hl).1; omega))
      (fun l _ _ => by positivity)
  have i3 : ∑ _l ∈ S, σ * ω ≤ ∑ l ∈ S, ((inside G Es (J l) - a) + σ * ω * (retDear G l Es : ℝ)) :=
    Finset.sum_le_sum (fun l hl => by obtain ⟨e, -, h⟩ := hS' l hl; linarith)
  rw [Finset.sum_const, nsmul_eq_mul, Finset.sum_add_distrib] at i3
  linarith

/-- **Every covering set of excursions** pays `a + (1 + σ) ω` per component. -/
theorem ret_any (h0 : 0 ≤ σ) (h1 : σ ≤ 1) (hω : 0 < ω) (hL : LoopPays G) (hK : 0 < K)
    (hV : Valid (SAdj G.Adj G.port) Sum.inl Es) (hC : ∀ v, v ∈ Es.flatten) :
    K * (a + (1 + σ) * ω) ≤ esum (retW G Es.flatten) Es := by
  classical
  have hq : 0 ≤ σ * ω := by positivity
  rw [ret_cost hK hV, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hcast : ∑ l ∈ Finset.range (K + 1), (cnt l Es : ℝ) = ((∑ l ∈ Finset.range (K + 1), cnt l Es : ℕ) : ℝ) := by
    push_cast; rfl
  rw [hcast]
  obtain ⟨N, hN⟩ := cnt_parity hV
  rcases Nat.mod_two_eq_zero_or_one N with hN2 | hN2
  · have h2 := even_sum (K := K) (fun l => cnt l Es) (fun l hl => by rw [hN l hl, hN2])
      (fun l l' hl hl' h => cnt_zero hV hC (G.port false) hl' hl h.1 h.2)
    have h2 : (2 * K : ℝ) ≤ ((∑ l ∈ Finset.range (K + 1), cnt l Es : ℕ) : ℝ) := by exact_mod_cast h2
    have h3 := collect h0 hω hV hC ∅ (by simp)
    simp only [Finset.card_empty, Nat.cast_zero, mul_zero, add_zero] at h3
    have h4 := mul_le_mul_of_nonneg_left h2 hω.le
    have h5 : 0 ≤ (1 - σ) * (ω * K) := by
      have : 0 ≤ 1 - σ := by linarith
      positivity
    nlinarith
  · have hodd : ∀ l, l ≤ K → cnt l Es % 2 = 1 := fun l hl => by rw [hN l hl, hN2]
    have h2 : (K + 1) + 2 * (thrice Es).card ≤ ∑ l ∈ Finset.range (K + 1), cnt l Es := by
      have : ∑ l ∈ Finset.range (K + 1), (1 + if 3 ≤ cnt l Es then 2 else 0) ≤ ∑ l ∈ Finset.range (K + 1), cnt l Es := by
        refine Finset.sum_le_sum (fun l hl => ?_)
        have := hodd l (by have := Finset.mem_range.1 hl; omega)
        split_ifs <;> omega
      rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, Finset.sum_const, Finset.card_range] at this
      simp only [smul_eq_mul, mul_one] at this
      unfold thrice
      omega
    have h2 : ((K : ℝ) + 1) + 2 * (thrice Es).card ≤ ((∑ l ∈ Finset.range (K + 1), cnt l Es : ℕ) : ℝ) := by
      exact_mod_cast h2
    have h4 := mul_le_mul_of_nonneg_left h2 hω.le
    obtain ⟨J, E, hJE⟩ := owner_maps G.port Es.flatten
    -- the fixed components
    let F := (Finset.range K).filter (fun j => Fixed G j Es.flatten)
    have hF : F.card = 0 ∨ F.card + 1 ≤ (thrice Es).card := by
      rcases F.eq_empty_or_nonempty with h | h
      · exact Or.inl (by rw [h]; rfl)
      · obtain ⟨g, g1, g2⟩ := fixed_card F (fun j hj => (Finset.mem_filter.1 hj).2) h
        have hne : g ≠ [] := by
          rintro rfl
          have : (unpaid G ([] : List (Bool ⊕ (Fin K × G.V)))).card = 0 := by
            rw [Finset.card_eq_zero]
            unfold unpaid
            refine Finset.filter_eq_empty_iff.2 (fun l _ => ?_)
            rintro ⟨w, j, ho, -⟩
            simp [owner] at ho
          omega
        have := unpaid_le h0 hω hL hK hV hC hodd g1 hne
        omega
    -- the cuts whose owner is not in a fixed component
    have hOw : ∀ l ∈ Finset.Ico 1 K, Owns G.port Es.flatten l (J l) (E l) := by
      intro l hl
      obtain ⟨h5, h6⟩ := Finset.mem_Ico.1 hl
      obtain ⟨j, e, h7⟩ := inner_owns hC h5 h6
      rw [(hJE l j e h7).1, (hJE l j e h7).2]; exact h7
    let B := (Finset.Ico 1 K).filter (fun l => ¬ Fixed G (J l) Es.flatten)
    have hB : K ≤ B.card + F.card + 1 := by
      have k1 : ((Finset.Ico 1 K).filter (fun l => Fixed G (J l) Es.flatten)).card ≤ F.card := by
        refine Finset.card_le_card_of_injOn J (fun l hl => ?_) (fun l hl l' hl' h => ?_)
        · obtain ⟨h5, h6⟩ := Finset.mem_filter.1 hl
          exact Finset.mem_filter.2 ⟨Finset.mem_range.2 h6.2.1, h6⟩
        · have k3 := hOw l (Finset.mem_filter.1 hl).1
          have k4 := hOw l' (Finset.mem_filter.1 hl').1
          have h : J l = J l' := h
          rw [h] at k3
          exact owns_inj hV k3 k4
      have k2 := Finset.card_filter_add_card_filter_not (s := Finset.Ico 1 K) (fun l => Fixed G (J l) Es.flatten)
      rw [Nat.card_Ico] at k2
      show K ≤ ((Finset.Ico 1 K).filter (fun l => ¬ Fixed G (J l) Es.flatten)).card + F.card + 1
      omega
    have hB' : ∀ l ∈ B, ∃ j, Owns G.port Es.flatten l j (E l) := fun l hl => ⟨_, hOw l (Finset.mem_filter.1 hl).1⟩
    have k1 := card_once hV hC hodd B hB'
    have k2 := collect h0 hω hV hC (B.filter (fun l => cnt (E l) Es = 1)) (by
      intro l hl
      obtain ⟨h5, h6⟩ := Finset.mem_filter.1 hl
      obtain ⟨h7, h8⟩ := Finset.mem_filter.1 h5
      have h9 := hOw l h7
      refine ⟨by have := Finset.mem_Ico.1 h7; omega, _, _, h9, ?_⟩
      have h10 := owner_pays h0 hω hL hV hC h9 h6
      have h11 : (dear G.port l Es : ℝ) ≤ retDear G l Es := by exact_mod_cast dear_le hK hV h9 h8
      have := mul_le_mul_of_nonneg_left h11 hq
      linarith)
    have k3 : (K : ℝ) ≤ (B.filter (fun l => cnt (E l) Es = 1)).card + (thrice Es).card + F.card + 1 := by
      exact_mod_cast (by omega : K ≤ (B.filter (fun l => cnt (E l) Es = 1)).card + (thrice Es).card + F.card + 1)
    have k4 := mul_le_mul_of_nonneg_left k3 hq
    have k5 : 0 ≤ 1 + 2 * ((thrice Es).card : ℝ) - σ - σ * F.card - σ * (thrice Es).card := by
      have t0 : (0 : ℝ) ≤ (thrice Es).card := Nat.cast_nonneg _
      have f0 : (0 : ℝ) ≤ F.card := Nat.cast_nonneg _
      rcases hF with h | h
      · rw [h, Nat.cast_zero]; nlinarith
      · have h : (F.card : ℝ) + 1 ≤ (thrice Es).card := by exact_mod_cast h
        nlinarith [mul_le_mul_of_nonneg_left h (by linarith : (0 : ℝ) ≤ 2 - σ), mul_nonneg f0 (by linarith : (0 : ℝ) ≤ 1 - σ)]
    have k6 := mul_nonneg hω.le k5
    nlinarith

/-! ## Round trips -/

/-- What was paid inside a component does not decrease. -/
theorem inside_mono (hK : 0 < K) (hV : Valid (SAdj G.Adj G.port) Sum.inl Es) {g : List (Bool ⊕ (Fin K × G.V))}
    (hg : g <+: Es.flatten) (j : ℕ) : stepSum (compW G j g) g ≤ inside G Es j := by
  have hc := flat_chain hV
  have e : inside G Es j = stepSum (compW G j Es.flatten) Es.flatten := by
    have h1 := pay_flat (G := G) hK hV 0 j
    have h2 : fdear G 0 Es.flatten = dear G.port 0 Es := by
      classical
      unfold fdear dear
      rw [flat_esum (fun b b' => ite_eq_right (fun h => sadj_inl hK b b' h.1)) hV]
      refine esum_congr Es (fun E hE u v hs => ?_)
      have := hs.rel (hV E hE).2.1
      simp [this]
    unfold pay at h1
    rw [h2] at h1
    linarith
  rw [e]
  obtain ⟨r, hr⟩ := hg
  rw [← hr] at hc ⊢
  rw [stepSum_congr g (fun u v hs => (compW_append (hc.prefix (List.prefix_append g r)) j r hs).symm)]
  exact stepSum_prefix_le (compW_nonneg j _) r g

/-- The dear crossings of `EstimatesLevels` as a count. -/
theorem fdear_eq (l : ℕ) (g : List (Bool ⊕ (Fin K × G.V))) :
    fdear G l g = tally G (fun u v => ¬ (owner G.port g l = some u ∨ owner G.port g l = some v)) l g := by
  classical
  unfold fdear tally
  exact stepSum_congr g (fun u v _ => by congr)

/-- **A fixed component** pays `σ ω` more in a round trip, inside or on dear links of its two cuts. -/
theorem fixed_pays (h0 : 0 ≤ σ) (hω : 0 < ω) (hL : LoopPays G) (hV : Valid (SAdj G.Adj G.port) Sum.inl Es)
    (hC : ∀ v, v ∈ Es.flatten) (hl : Loop Es) {j : ℕ} (hF : Fixed G j Es.flatten) :
    a + σ * ω ≤ inside G Es j + σ * ω * (retDear G j Es + retDear G (j + 1) Es) := by
  obtain ⟨ho, hj, -⟩ := id hF
  have hq : 0 ≤ σ * ω := by positivity
  obtain ⟨m1, m2, d1, d2⟩ := door_eq (port := G.port) hj ho
  by_cases hz : retDear G j Es = 0 ∧ retDear G (j + 1) Es = 0
  · have := door_pays hL hV hC hl hj (fun u v hs h1 h2 => by
      by_contra hn
      have := tally_pos (P := fun u v => ¬ RetCheap G j Es.flatten u v) hs h1 h2
        (fun h => hn (by have := h.2 (by rw [m1]; exact hF); rwa [d1] at this))
      have h3 := hz.1
      unfold retDear at h3; omega) (fun u v hs h1 h2 => by
      by_contra hn
      have := tally_pos (P := fun u v => ¬ RetCheap G (j + 1) Es.flatten u v) hs h1 h2
        (fun h => hn (by have := h.2 (by rw [m2]; exact hF); rwa [d2] at this))
      have h3 := hz.2
      unfold retDear at h3; omega)
    rw [hz.1, hz.2]; simpa using this
  · have h9 : 1 ≤ retDear G j Es + retDear G (j + 1) Es := by omega
    have h9 : (1 : ℝ) ≤ (retDear G j Es : ℝ) + retDear G (j + 1) Es := by exact_mod_cast h9
    have := inside_ge G hV hC hj
    nlinarith

/-- **A fixed component and the component before it pay twice**, if both were paid for when the walk had crossed the cut
between them once. -/
theorem pair_core (h0 : 0 ≤ σ) (hω : 0 < ω) (hL : LoopPays G) (hK : 0 < K)
    (hV : Valid (SAdj G.Adj G.port) Sum.inl Es) (hC : ∀ v, v ∈ Es.flatten) (hl : Loop Es)
    {g : List (Bool ⊕ (Fin K × G.V))} (hg : g <+: Es.flatten) {b : Bool} (hb : g.head? = some (Sum.inl b)) {j : ℕ}
    (hF : Fixed G j Es.flatten) {lA lB α eA : ℕ} {β : Bool}
    (hcase : (lA = j ∧ lB = j + 1 ∧ β = false) ∨ (lA = j + 1 ∧ lB = j ∧ β = true)) (hα : ¬ Fixed G α Es.flatten)
    (hA : Owns G.port g lA α eA) (hB : Owns G.port g lB j lA) (hone : fcnt G lA g ≤ 1)
    (pA : a + σ * ω ≤ pay G lA α g) (pB : a + σ * ω ≤ pay G lB j g) :
    2 * a + 2 * (σ * ω) ≤ inside G Es α + inside G Es j + σ * ω * (retDear G lA Es + retDear G lB Es) := by
  classical
  obtain ⟨ho, hj, -⟩ := id hF
  have hq : 0 ≤ σ * ω := by positivity
  obtain ⟨m1, m2, d1, d2⟩ := door_eq (port := G.port) hj ho
  have hαK : α < K := by obtain ⟨w, -, -, h, -⟩ := hA; exact h
  have aA := inside_ge G hV hC hαK
  have aB := inside_ge G hV hC hj
  have iA := inside_mono hK hV hg α
  have iB := inside_mono hK hV hg j
  have c0 : (0 : ℝ) ≤ retDear G lA Es := Nat.cast_nonneg _
  have c1 : (0 : ℝ) ≤ retDear G lB Es := Nat.cast_nonneg _
  have q0 := mul_nonneg hq c0
  have q1 := mul_nonneg hq c1
  have hL1 : a + σ * ω ≤ inside G Es j + σ * ω * (retDear G lA Es + retDear G lB Es) := by
    have := fixed_pays h0 hω hL hV hC hl hF
    rcases hcase with ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩ <;> rw [h1, h2]
    · exact this
    · rw [add_comm (retDear G (j + 1) Es : ℝ)]; exact this
  have mA : mid lA = j := by rcases hcase with ⟨rfl, -, -⟩ | ⟨rfl, -, -⟩ <;> assumption
  have mB : mid lB = j := by rcases hcase with ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩ <;> assumption
  have dA : retDoor G.port lA = Sum.inr (⟨j, hj⟩, G.port β) := by
    rcases hcase with ⟨rfl, -, rfl⟩ | ⟨rfl, -, rfl⟩ <;> assumption
  have dB : retDoor G.port lB = Sum.inr (⟨j, hj⟩, G.port !β) := by
    rcases hcase with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ <;> assumption
  unfold pay at pA pB
  rcases Nat.eq_zero_or_pos (fdear G lA g) with zA | zA
  · rw [zA, Nat.cast_zero, mul_zero, add_zero] at pA
    linarith
  -- one dear crossing of the cut between the two components
  obtain ⟨r, hr⟩ := id hg
  have hAf : Owns G.port Es.flatten lA α eA := by rw [← hr]; exact hA.append r
  obtain ⟨x, y, s1, s2, s3, s4⟩ := tally_step (G := G)
    (P := fun u v => ¬ (owner G.port g lA = some u ∨ owner G.port g lA = some v)) (l := lA) (g := g) (by rw [← fdear_eq]; exact zA)
  have sg : ∀ {u v}, Step g u v → Step Es.flatten u v := fun h => by rw [← hr]; exact step_left h
  have hoA : owner G.port Es.flatten lA = owner G.port g lA := by
    obtain ⟨w, h, -⟩ := hA
    rw [h, ← hr]; exact owner_append h r
  have s5 : ¬ RetCheap G lA Es.flatten x y := not_cheap hAf hα (by rw [hoA]; exact s4)
  have c2 : 1 ≤ retDear G lA Es := tally_pos (P := fun u v => ¬ RetCheap G lA Es.flatten u v) (sg s1) s2 s3 s5
  have two : 2 ≤ retDear G lA Es + retDear G lB Es →
      2 * a + 2 * (σ * ω) ≤ inside G Es α + inside G Es j + σ * ω * (retDear G lA Es + retDear G lB Es) := by
    intro h
    have h : (2 : ℝ) ≤ retDear G lA Es + retDear G lB Es := by exact_mod_cast h
    have := mul_le_mul_of_nonneg_left h hq
    linarith
  have one : a + σ * ω ≤ inside G Es j →
      2 * a + 2 * (σ * ω) ≤ inside G Es α + inside G Es j + σ * ω * (retDear G lA Es + retDear G lB Es) := by
    intro h
    have h' : (1 : ℝ) ≤ retDear G lA Es + retDear G lB Es := by exact_mod_cast (by omega : 1 ≤ retDear G lA Es + retDear G lB Es)
    have := mul_le_mul_of_nonneg_left h' hq
    linarith
  rcases Nat.eq_zero_or_pos (fdear G lB g) with zB | zB
  · rw [zB, Nat.cast_zero, mul_zero, add_zero] at pB
    exact one (pB.trans iB)
  by_cases h2 : 2 ≤ retDear G lA Es + retDear G lB Es
  · exact two h2
  have eB : retDear G lB Es = 0 := by omega
  have eA' : retDear G lA Es = 1 := by omega
  refine one ?_
  -- all crossings of the second cut are at the door
  have cB : ∀ u v, Step Es.flatten u v → SAdj G.Adj G.port u v → cross lB u v →
      u = Sum.inr (⟨j, hj⟩, G.port !β) ∨ v = Sum.inr (⟨j, hj⟩, G.port !β) := by
    intro u v hs h1 h2
    by_contra hn
    have := tally_pos (P := fun u v => ¬ RetCheap G lB Es.flatten u v) hs h1 h2
      (fun h => hn (by have := h.2 (by rw [mB]; exact hF); rwa [dB] at this))
    unfold retDear at eB; omega
  -- so the owner is the other port
  obtain ⟨x', y', t1, t2, t3, t4⟩ := tally_step (G := G)
    (P := fun u v => ¬ (owner G.port g lB = some u ∨ owner G.port g lB = some v)) (l := lB) (g := g) (by rw [← fdear_eq]; exact zB)
  obtain ⟨z, w, w1, w2, w3, w4⟩ := entry_step ((flat_chain hV).prefix hg) hb hB
  have hw : w = Sum.inr (⟨j, hj⟩, G.port β) := by
    obtain ⟨w', k1, k2, -⟩ := hB
    rw [w1] at k1
    obtain rfl := Option.some.inj k1
    obtain ⟨-, k3, -⟩ := owner_some w1
    obtain ⟨q, hq'⟩ : ∃ q, comp j w = some q := Option.ne_none_iff_exists'.1 (fun h => (comp_eq_none hj).1 h k2)
    obtain ⟨_, rfl⟩ := comp_eq_some.1 hq'
    obtain ⟨c, rfl⟩ := k3
    by_cases hc : c = β
    · rw [hc]
    · have hc : c = !β := by cases c <;> cases β <;> simp_all
      rw [w1, hc] at t4
      rcases cB x' y' (sg t1) t2 t3 with h | h
      · exact absurd (Or.inl (by rw [h])) t4
      · exact absurd (Or.inr (by rw [h])) t4
  -- all crossings of the first cut are at that port
  let P : Bool ⊕ (Fin K × G.V) → Bool ⊕ (Fin K × G.V) → Prop := fun u v =>
    u = Sum.inr (⟨j, hj⟩, G.port β) ∨ v = Sum.inr (⟨j, hj⟩, G.port β)
  have n1 : 1 ≤ tally G (fun u v => True ∧ P u v) lA g := tally_pos w2 w3 w4 ⟨trivial, Or.inr hw⟩
  have n2 := tally_add (G := G) (fun _ _ => True) P lA g
  rw [← fcnt_eq] at n2
  have n3 : P x y := by
    by_contra hn
    have := tally_pos (P := fun u v => True ∧ ¬ P u v) s1 s2 s3 ⟨trivial, hn⟩
    omega
  have n4 : 1 ≤ tally G (fun u v => ¬ RetCheap G lA Es.flatten u v ∧ P u v) lA Es.flatten := tally_pos (sg s1) s2 s3 ⟨s5, n3⟩
  have n5 := tally_add (G := G) (fun u v => ¬ RetCheap G lA Es.flatten u v) P lA Es.flatten
  have n6 : tally G (fun u v => ¬ RetCheap G lA Es.flatten u v ∧ ¬ P u v) lA Es.flatten = 0 := by
    unfold retDear at eA'; omega
  have cA : ∀ u v, Step Es.flatten u v → SAdj G.Adj G.port u v → cross lA u v →
      u = Sum.inr (⟨j, hj⟩, G.port β) ∨ v = Sum.inr (⟨j, hj⟩, G.port β) := by
    intro u v hs h1 h2
    by_contra hn
    have := tally_pos (P := fun u v => ¬ RetCheap G lA Es.flatten u v ∧ ¬ P u v) hs h1 h2
      ⟨fun h => hn (by have := h.2 (by rw [mA]; exact hF); rwa [dA] at this), hn⟩
    omega
  rcases hcase with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact door_pays hL hV hC hl hj cA cB
  · exact door_pays hL hV hC hl hj cB cA

variable (G) in
/-- What is paid on the cut `l` above two cheap crossings. -/
noncomputable def excess (Es : List (List (Bool ⊕ (Fin K × G.V)))) (l : ℕ) : ℝ :=
  σ * ω * retDear G l Es + ω * ((cnt l Es : ℝ) - 2)

variable (G) in
open Classical in
/-- `1` for an unpaid cut, else `0`. -/
noncomputable def owed (g : List (Bool ⊕ (Fin K × G.V))) (l : ℕ) : ℝ := if l ∈ unpaid G g then 1 else 0

/-- The even component before `j`, seen from the new port `b`. -/
def mate (b : Bool) (j : ℕ) : ℕ := if b then j + 1 else j - 1

variable (G) in
/-- What a pair of components pays above two cheap crossings per cut. -/
noncomputable def pairGain (Es : List (List (Bool ⊕ (Fin K × G.V)))) (b : Bool) (j : ℕ) : ℝ :=
  (inside G Es (mate b j) - a) + (inside G Es j - a) + (excess G Es j + excess G Es (j + 1))

/-- **A pair seen before the decision on component `j₀`** pays `σ ω` for each of its two cuts that is not unpaid. -/
theorem before_pair (h0 : 0 ≤ σ) (h1 : σ ≤ 1) (hω : 0 < ω) (hL : LoopPays G) (hK : 0 < K)
    (hV : Valid (SAdj G.Adj G.port) Sum.inl Es) (hC : ∀ v, v ∈ Es.flatten) (hl : Loop Es) {b : Bool}
    (hb : Es.flatten.head? = some (Sum.inl b)) {j₀ : ℕ} (ho₀ : j₀ % 2 = 1) (hj₀ : j₀ < K)
    {g : List (Bool ⊕ (Fin K × G.V))} {v} (hd : Decided G.port j₀ Es.flatten g v) {j : ℕ} (ho : j % 2 = 1)
    (hj : j + 1 < K) (hbef : Before b j j₀) :
    σ * ω * (2 - owed G g j - owed G g (j + 1)) ≤ pairGain G Es b j := by
  classical
  obtain ⟨d1, d2, d3⟩ := hd
  have hq : 0 ≤ σ * ω := by positivity
  have hc := con_chain hV hl
  have hg : g <+: Es.flatten := (List.prefix_append g [v]).trans d1
  have hgc := hc.prefix hg
  have hhead : ∀ x, g.head? = some x → x = Sum.inl b := by
    intro x hx
    obtain ⟨r, hr⟩ := hg
    rw [← hr] at hb
    cases g with
    | nil => simp at hx
    | cons y g =>
      simp only [List.cons_append, List.head?_cons, Option.some.injEq] at hx hb
      rw [← hx, hb]
  have hhead' : (g ++ [v]).head? = some (Sum.inl b) := by
    obtain ⟨r, hr⟩ := d1
    rw [← hb, ← hr]; exact (List.head?_append_of_ne_nil _ (by simp)).symm
  -- both cuts of the pair were seen
  have htouch : ∀ c, (c = j ∨ c = j + 1) → ∃ w, owner G.port g c = some w ∧ atCut G.port c w ∧ OnSide b c w := by
    intro c hcj
    have hcK : c ≤ K := by omega
    cases hw : owner G.port g c with
    | none =>
      exfalso
      have k1 := owner_none.1 hw
      have k2 := side_next hcK (hc.prefix d1) hhead' (side_all hcK g hgc hhead k1) k1
      have k3 : pos v = j₀ ∨ pos v = j₀ + 1 ∨ pos v = j₀ + 2 := by
        rcases d3 with ⟨-, h⟩ | ⟨-, h⟩ <;> omega
      cases b
      · have k2 : pos v ≤ c := k2
        have hbef : j < j₀ := hbef
        omega
      · have k2 : c < pos v := k2
        have hbef : j₀ < j := hbef
        omega
    | some w => exact ⟨w, rfl, (owner_some hw).2, owner_onSide hcK hgc hhead hw⟩
  have hne : g ≠ [] := by
    rintro rfl
    obtain ⟨w, h, -⟩ := htouch j (Or.inl rfl)
    simp [owner] at h
  have hgb : g.head? = some (Sum.inl b) := by
    cases g with
    | nil => exact absurd rfl hne
    | cons y g => exact congrArg some (hhead y rfl)
  obtain ⟨r, hr⟩ := id hg
  -- the other new port was not visited
  have hfar : (Sum.inl (!b) : Bool ⊕ (Fin K × G.V)) ∈ r := by
    have k1 := hC (Sum.inl !b)
    rw [← hr] at k1
    refine (List.mem_append.1 k1).resolve_left (fun k2 => ?_)
    cases b
    · have : pos (Sum.inl true : Bool ⊕ (Fin K × G.V)) ≤ j₀ :=
        side_all hj₀.le g hgc hhead (fun u hu h => d2 u hu (Or.inl h)) _ k2
      simp only [pos] at this; omega
    · have : j₀ + 1 < pos (Sum.inl false : Bool ⊕ (Fin K × G.V)) :=
        side_all (show j₀ + 1 ≤ K from hj₀) g hgc hhead (fun u hu h => d2 u hu (Or.inr h)) _ k2
      simp only [pos] at this; omega
  have hfour : ∀ c, c ≤ K → 2 ≤ fcnt G c g → 4 ≤ cnt c Es := by
    intro c hcK h2
    refine cross_four hK hV hC hl hb hr hne hfar ?_ hcK h2
    cases b <;> simp only [OnSide, pos, Bool.not_false, Bool.not_true] <;> omega
  -- the sizes
  have hmK : mate b j < K := by unfold mate; split_ifs <;> omega
  have hmo : ¬ Fixed G (mate b j) Es.flatten := by
    rintro ⟨h, -⟩
    unfold mate at h; split_ifs at h <;> omega
  have aA := inside_ge G hV hC hmK
  have aB := inside_ge G hV hC (show j < K by omega)
  have c2 : ∀ c, c ≤ K → (2 : ℝ) ≤ cnt c Es := fun c h => by exact_mod_cast loop_two hK hV hC hl h
  have hco : ∀ c, 0 ≤ σ * ω * retDear G c Es := fun c => by positivity
  have hov : ∀ c, c ≤ K → σ * ω * retDear G c Es ≤ excess G Es c := fun c h => by
    have := mul_nonneg hω.le (sub_nonneg.2 (c2 c h))
    unfold excess; linarith
  have hI : ∀ c, 0 ≤ owed G g c ∧ owed G g c ≤ 1 := fun c => by unfold owed; split_ifs <;> norm_num
  have o1 := hov j (by omega)
  have o2 := hov (j + 1) (by omega)
  have p1 := hco j
  have p2 := hco (j + 1)
  have hbig : ∀ c, c ≤ K → 2 ≤ fcnt G c g → 2 * (σ * ω) ≤ excess G Es c := by
    intro c hcK h2
    have h3 : (4 : ℝ) ≤ cnt c Es := by exact_mod_cast hfour c hcK h2
    have h4 := mul_le_mul_of_nonneg_left (by linarith : (2 : ℝ) ≤ (cnt c Es : ℝ) - 2) hω.le
    have := hco c
    unfold excess
    nlinarith
  have hle : σ * ω * (2 - owed G g j - owed G g (j + 1)) ≤ 2 * (σ * ω) := by
    have := (hI j).1
    have := (hI (j + 1)).1
    nlinarith
  unfold pairGain
  by_cases f1 : 2 ≤ fcnt G j g
  · have := hbig j (by omega) f1; linarith
  by_cases f2 : 2 ≤ fcnt G (j + 1) g
  · have := hbig (j + 1) (by omega) f2; linarith
  -- the two owners
  obtain ⟨lA, lB, eA, hcase, hA, hB⟩ : ∃ lA lB eA,
      ((lA = j ∧ lB = j + 1 ∧ b = false) ∨ (lA = j + 1 ∧ lB = j ∧ b = true)) ∧
        Owns G.port g lA (mate b j) eA ∧ Owns G.port g lB j lA := by
    obtain ⟨w, w1, ⟨-, w2⟩, w3⟩ := htouch j (Or.inl rfl)
    obtain ⟨w', w1', ⟨-, w2'⟩, w3'⟩ := htouch (j + 1) (Or.inr rfl)
    cases b
    · have w3 : pos w ≤ j := w3
      have w3' : pos w' ≤ j + 1 := w3'
      refine ⟨j, j + 1, j - 1, Or.inl ⟨rfl, rfl, rfl⟩, ⟨w, w1, ?_, hmK, Or.inr ?_⟩, w', w1', by omega, by omega, Or.inr ⟨rfl, rfl⟩⟩ <;>
        rw [show mate false j = j - 1 from rfl] <;> omega
    · have w3 : j < pos w := w3
      have w3' : j + 1 < pos w' := w3'
      refine ⟨j + 1, j, j + 2, Or.inr ⟨rfl, rfl, rfl⟩, ⟨w', w1', ?_, hmK, Or.inl ?_⟩, w, w1, by omega, by omega, Or.inl ⟨rfl, rfl⟩⟩ <;>
        rw [show mate true j = j + 1 from rfl] <;> omega
  have hlA : lA ≤ K := by omega
  have hlB : lB ≤ K := by omega
  have hpaid : ∀ {l j' e}, l ≤ K → Owns G.port g l j' e → owed G g l = 1 ∨ (owed G g l = 0 ∧ a + σ * ω ≤ pay G l j' g) := by
    intro l j' e hlK ho'
    by_cases h : l ∈ unpaid G g
    · exact Or.inl (ite_eq_left h)
    · refine Or.inr ⟨ite_eq_right h, not_lt.1 (fun h' => h ?_)⟩
      obtain ⟨w, k1, k2, k3, -⟩ := ho'
      unfold unpaid
      exact Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), w, j', k1, k2, k3, h'⟩
  suffices H : σ * ω * (2 - owed G g lA - owed G g lB) ≤ (inside G Es (mate b j) - a) + (inside G Es j - a) +
      (σ * ω * retDear G lA Es + σ * ω * retDear G lB Es) by
    rcases hcase with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ <;> linarith
  have hone : fcnt G lA g ≤ 1 := by rcases hcase with ⟨rfl, -, -⟩ | ⟨rfl, -, -⟩ <;> omega
  have u0 := hco lA
  have u1 := hco lB
  have pA := hpaid hlA hA
  have pB := hpaid hlB hB
  by_cases hF : Fixed G j Es.flatten
  · have hL1 : a + σ * ω ≤ inside G Es j + (σ * ω * retDear G lA Es + σ * ω * retDear G lB Es) := by
      have := fixed_pays h0 hω hL hV hC hl hF
      rcases hcase with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ <;> linarith
    rcases pA with e1 | ⟨e1, pA⟩ <;> rcases pB with e2 | ⟨e2, pB⟩ <;> rw [e1, e2]
    · linarith
    · linarith
    · linarith
    · have := pair_core h0 hω hL hK hV hC hl hg hgb hF hcase hmo hA hB hone pA pB
      linarith
  · have fin : ∀ {l j' e}, Owns G.port g l j' e → ¬ Fixed G j' Es.flatten → a + σ * ω ≤ pay G l j' g →
        a + σ * ω ≤ inside G Es j' + σ * ω * retDear G l Es := by
      intro l j' e ho' hn hp
      obtain ⟨w, k1, -⟩ := id ho'
      have k2 := pay_mono h0 hω (r := r) (j := j') ((flat_chain hV).prefix hg) k1
      rw [hr, pay_flat hK hV] at k2
      have k3 := ho'.append r
      rw [hr] at k3
      have k4 : (dear G.port l Es : ℝ) ≤ retDear G l Es := by exact_mod_cast dear_le hK hV k3 hn
      have := mul_le_mul_of_nonneg_left k4 hq
      linarith
    have qA : σ * ω * (1 - owed G g lA) ≤ inside G Es (mate b j) - a + σ * ω * retDear G lA Es := by
      rcases pA with e1 | ⟨e1, pA⟩ <;> rw [e1]
      · linarith
      · have := fin hA hmo pA; linarith
    have qB : σ * ω * (1 - owed G g lB) ≤ inside G Es j - a + σ * ω * retDear G lB Es := by
      rcases pB with e1 | ⟨e1, pB⟩ <;> rw [e1]
      · linarith
      · have := fin hB hF pB; linarith
    linarith

/-- **All pairs together** pay `σ ω` each, but for five. -/
theorem pairs_pay (h0 : 0 ≤ σ) (h1 : σ ≤ 1) (hω : 0 < ω) (hL : LoopPays G) (hK : K % 2 = 1)
    (hV : Valid (SAdj G.Adj G.port) Sum.inl Es) (hC : ∀ v, v ∈ Es.flatten) (hl : Loop Es) {b : Bool}
    (hb : Es.flatten.head? = some (Sum.inl b)) :
    σ * ω * ((((Finset.range K).filter (fun j => j % 2 = 1)).card : ℝ) - 5) ≤
      ∑ j ∈ (Finset.range K).filter (fun j => j % 2 = 1), pairGain G Es b j := by
  classical
  have hK0 : 0 < K := by omega
  have hq : 0 ≤ σ * ω := by positivity
  set J := (Finset.range K).filter (fun j => j % 2 = 1) with hJ
  have hJ' : ∀ j ∈ J, j % 2 = 1 ∧ j + 1 < K := by
    intro j hj
    obtain ⟨k1, k2⟩ := Finset.mem_filter.1 hj
    have := Finset.mem_range.1 k1
    exact ⟨k2, by omega⟩
  have hov : ∀ c, c ≤ K → σ * ω * retDear G c Es ≤ excess G Es c := fun c h => by
    have : (2 : ℝ) ≤ cnt c Es := by exact_mod_cast loop_two hK0 hV hC hl h
    have := mul_nonneg hω.le (sub_nonneg.2 this)
    unfold excess; linarith
  have hmK : ∀ j ∈ J, mate b j < K := fun j hj => by have := hJ' j hj; unfold mate; split_ifs <;> omega
  have hnn : ∀ j ∈ J, 0 ≤ pairGain G Es b j := by
    intro j hj
    have k0 := hJ' j hj
    have k1 := inside_ge G hV hC (hmK j hj)
    have k2 := inside_ge G hV hC (show j < K by omega)
    have k3 := hov j (by omega)
    have k4 := hov (j + 1) (by omega)
    have k5 : 0 ≤ σ * ω * retDear G j Es := by positivity
    have k6 : 0 ≤ σ * ω * retDear G (j + 1) Es := by positivity
    unfold pairGain; linarith
  have hfix : ∀ j ∈ J, Fixed G j Es.flatten → σ * ω ≤ pairGain G Es b j := by
    intro j hj hF
    have k0 := hJ' j hj
    have k1 := inside_ge G hV hC (hmK j hj)
    have k2 := fixed_pays h0 hω hL hV hC hl hF
    have k3 := hov j (by omega)
    have k4 := hov (j + 1) (by omega)
    unfold pairGain; linarith
  let N := J.filter (fun j => ¬ Fixed G j Es.flatten)
  rcases N.eq_empty_or_nonempty with hN | hN
  · have : ∑ _j ∈ J, σ * ω ≤ ∑ j ∈ J, pairGain G Es b j := Finset.sum_le_sum (fun j hj => hfix j hj (by
      by_contra hn
      have : j ∈ N := Finset.mem_filter.2 ⟨hj, hn⟩
      rw [hN] at this; simp at this))
    rw [Finset.sum_const, nsmul_eq_mul] at this
    linarith
  -- the last component that is not fixed
  obtain ⟨j₀, hj₀, hlast⟩ : ∃ j₀ ∈ N, ∀ j ∈ N, ¬ Before b j₀ j := by
    cases b
    · obtain ⟨m, hm, h⟩ := Finset.exists_max_image N id hN
      exact ⟨m, hm, fun j hj => not_lt.2 (h j hj)⟩
    · obtain ⟨m, hm, h⟩ := Finset.exists_min_image N id hN
      exact ⟨m, hm, fun j hj => not_lt.2 (h j hj)⟩
  obtain ⟨hjJ, hjF⟩ := Finset.mem_filter.1 hj₀
  obtain ⟨ho₀, hjK⟩ := hJ' j₀ hjJ
  have hjK' : j₀ < K := by omega
  obtain ⟨g, v, hd⟩ := decided_exists (port := G.port) (j := j₀) (h := Es.flatten)
    ⟨Sum.inr (⟨j₀, hjK'⟩, G.port false), hC _, Or.inl ⟨⟨false, rfl⟩, Or.inr rfl⟩⟩
  have hun : (unpaid G g).card < (seen G.port g).card + 5 := by
    by_contra h
    exact hjF ⟨ho₀, hjK', g, v, hd, not_lt.1 h⟩
  let Bf := J.filter (fun j => Before b j j₀)
  let Af := J.filter (fun j => Before b j₀ j)
  have hcard : J.card ≤ Bf.card + Af.card + 1 := by
    have : J ⊆ insert j₀ (Bf ∪ Af) := by
      intro j hj
      rcases Nat.lt_trichotomy j j₀ with h | h | h
      · refine Finset.mem_insert_of_mem (Finset.mem_union.2 ?_)
        cases b
        · exact Or.inl (Finset.mem_filter.2 ⟨hj, h⟩)
        · exact Or.inr (Finset.mem_filter.2 ⟨hj, h⟩)
      · rw [h]; exact Finset.mem_insert_self _ _
      · refine Finset.mem_insert_of_mem (Finset.mem_union.2 ?_)
        cases b
        · exact Or.inr (Finset.mem_filter.2 ⟨hj, h⟩)
        · exact Or.inl (Finset.mem_filter.2 ⟨hj, h⟩)
    have k1 := (Finset.card_le_card this).trans (Finset.card_insert_le _ _)
    have k2 := Finset.card_union_le Bf Af
    omega
  have hdis : Disjoint Bf Af := by
    rw [Finset.disjoint_left]
    intro j h2 h3
    have h2 := (Finset.mem_filter.1 h2).2
    have h3 := (Finset.mem_filter.1 h3).2
    cases b <;> exact lt_asymm h2 h3
  have hseen : (seen G.port g).card ≤ Bf.card := by
    refine Finset.card_le_card (fun j hj => ?_)
    obtain ⟨k1, k2, u, k3, k4⟩ := Finset.mem_filter.1 hj
    refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨k1, k2⟩, ?_⟩
    obtain ⟨d1, d2, -⟩ := hd
    have hg : g <+: Es.flatten := (List.prefix_append g [v]).trans d1
    have hgc := (con_chain hV hl).prefix hg
    have hhead : ∀ x, g.head? = some x → x = Sum.inl b := by
      intro x hx
      obtain ⟨r, hr⟩ := hg
      rw [← hr] at hb
      cases g with
      | nil => simp at hx
      | cons y g =>
        simp only [List.cons_append, List.head?_cons, Option.some.injEq] at hx hb
        rw [← hx, hb]
    have hp : isPort G.port u := k4.elim (fun h => h.1) (fun h => h.1)
    have hpos : pos u = j ∨ pos u = j + 1 ∨ pos u = j + 2 := by
      rcases k4 with ⟨-, h⟩ | ⟨-, h⟩ <;> omega
    have hn1 : ¬ (pos u = j₀ ∨ pos u = j₀ + 1) := fun h => d2 u k3 (Or.inl ⟨hp, h⟩)
    have hn2 : ¬ (pos u = j₀ + 1 ∨ pos u = j₀ + 1 + 1) := fun h => d2 u k3 (Or.inr ⟨hp, h⟩)
    cases b
    · have : pos u ≤ j₀ := side_all hjK'.le g hgc hhead (fun u hu h => d2 u hu (Or.inl h)) u k3
      show j < j₀
      omega
    · have : j₀ + 1 < pos u := side_all (show j₀ + 1 ≤ K from hjK') g hgc hhead (fun u hu h => d2 u hu (Or.inr h)) u k3
      show j₀ < j
      omega
  have s1 : ∑ j ∈ Bf, σ * ω * (2 - owed G g j - owed G g (j + 1)) ≤ ∑ j ∈ Bf, pairGain G Es b j := by
    refine Finset.sum_le_sum (fun j hj => ?_)
    obtain ⟨k1, k2⟩ := Finset.mem_filter.1 hj
    exact before_pair h0 h1 hω hL hK0 hV hC hl hb ho₀ hjK' hd (hJ' j k1).1 (hJ' j k1).2 k2
  have s2 : ∑ _j ∈ Af, σ * ω ≤ ∑ j ∈ Af, pairGain G Es b j := by
    refine Finset.sum_le_sum (fun j hj => ?_)
    obtain ⟨k1, k2⟩ := Finset.mem_filter.1 hj
    refine hfix j k1 ?_
    by_contra hn
    exact hlast j (Finset.mem_filter.2 ⟨k1, hn⟩) k2
  have s3 : ∑ j ∈ Bf, pairGain G Es b j + ∑ j ∈ Af, pairGain G Es b j ≤ ∑ j ∈ J, pairGain G Es b j := by
    rw [← Finset.sum_union hdis]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)) (fun j hj _ => hnn j hj)
  have s4 : ∑ j ∈ Bf, owed G g (j + 1) + ∑ j ∈ Bf, owed G g j ≤ (unpaid G g).card := by
    have k := charge (a := 0) (K := K + 1) (X := owed G g) (S := Bf) (Q := Bf) (J := fun j => j + 1)
      (fun j _ => by unfold owed; split_ifs <;> norm_num) (fun x _ y _ h => Nat.succ_injective h)
      (fun j hj => by have := hJ' j (Finset.mem_filter.1 hj).1; exact Finset.mem_range.2 (by omega))
      (fun j hj => by have := hJ' j (Finset.mem_filter.1 hj).1; exact Finset.mem_range.2 (by omega))
      (fun j hj h => by
        have := hJ' j (Finset.mem_filter.1 hj).1
        have := hJ' _ (Finset.mem_filter.1 h).1
        omega)
    simp only [mul_zero, zero_add, sub_zero] at k
    refine k.trans ?_
    unfold owed
    rw [Finset.sum_ite_mem, Finset.sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast Finset.card_le_card Finset.inter_subset_right
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at s1
  rw [Finset.sum_const, nsmul_eq_mul] at s2
  have t1 : (J.card : ℝ) ≤ Bf.card + Af.card + 1 := by exact_mod_cast hcard
  have t2 : ((unpaid G g).card : ℝ) + 1 ≤ Bf.card + 5 := by exact_mod_cast (by omega : (unpaid G g).card + 1 ≤ Bf.card + 5)
  have t3 := mul_le_mul_of_nonneg_left (by linarith : (J.card : ℝ) - 5 ≤
    (Bf.card * 2 - ∑ j ∈ Bf, owed G g j - ∑ j ∈ Bf, owed G g (j + 1)) + Af.card) hq
  linarith

/-- **A round trip pays `σ K ω` more.** -/
theorem ret_loop (h0 : 0 ≤ σ) (h1 : σ ≤ 1) (hω : 0 < ω) (hL : LoopPays G) (hK : K % 2 = 1)
    (hσ : 11 * σ ≤ K * (2 - 3 * σ)) (hV : Valid (SAdj G.Adj G.port) Sum.inl Es) (hC : ∀ v, v ∈ Es.flatten)
    (hl : Loop Es) : K * (a + (1 + σ) * ω) + σ * (K * ω) ≤ esum (retW G Es.flatten) Es := by
  classical
  have hK0 : 0 < K := by omega
  obtain ⟨b, hb, -⟩ := loop_ends hV hC hl
  have hp := pairs_pay h0 h1 hω hL hK hV hC hl hb
  set J := (Finset.range K).filter (fun j => j % 2 = 1) with hJ
  have hJ' : ∀ j ∈ J, j % 2 = 1 ∧ j + 1 < K := by
    intro j hj
    obtain ⟨k1, k2⟩ := Finset.mem_filter.1 hj
    have := Finset.mem_range.1 k1
    exact ⟨k2, by omega⟩
  have hcard : K ≤ 2 * J.card + 1 := by
    have : (Finset.range (K / 2)).card ≤ J.card := Finset.card_le_card_of_injOn (fun i => 2 * i + 1) (fun i hi => by
      have := Finset.mem_range.1 hi
      exact Finset.mem_filter.2 ⟨Finset.mem_range.2 (show 2 * i + 1 < K by omega), show (2 * i + 1) % 2 = 1 by omega⟩) (fun x _ y _ h => by
      have h : 2 * x + 1 = 2 * y + 1 := h
      omega)
    rw [Finset.card_range] at this
    omega
  have i1 := charge (a := a) (K := K) (X := inside G Es) (S := J) (Q := J) (J := mate b)
    (fun j hj => inside_ge G hV hC (Finset.mem_range.1 hj)) (by
      intro x hx y hy h
      have := hJ' x hx
      have := hJ' y hy
      unfold mate at h
      split_ifs at h <;> omega) (fun j hj => by
      have := hJ' j hj
      refine Finset.mem_range.2 ?_
      unfold mate; split_ifs <;> omega) (Finset.filter_subset _ _) (fun j hj h => by
      have := hJ' j hj
      have := hJ' _ h
      unfold mate at this; split_ifs at this <;> omega)
  have i2 := charge (a := 0) (K := K + 1) (X := excess G Es) (S := J) (Q := J) (J := fun j => j + 1)
    (fun l hl' => by
      have k1 : (2 : ℝ) ≤ cnt l Es := by
        exact_mod_cast loop_two hK0 hV hC hl (by have := Finset.mem_range.1 hl'; omega : l ≤ K)
      have k2 := mul_nonneg hω.le (sub_nonneg.2 k1)
      have k3 : 0 ≤ σ * ω * retDear G l Es := by positivity
      unfold excess; linarith) (fun x _ y _ h => Nat.succ_injective h)
    (fun j hj => by have := hJ' j hj; exact Finset.mem_range.2 (by omega))
    (fun j hj => by have := hJ' j hj; exact Finset.mem_range.2 (by omega))
    (fun j hj h => by have := hJ' j hj; have := hJ' _ h; omega)
  simp only [mul_zero, zero_add, sub_zero] at i2
  have i3 : ∑ j ∈ J, pairGain G Es b j = ∑ j ∈ J, (inside G Es (mate b j) - a) + ∑ j ∈ J, (inside G Es j - a) +
      (∑ j ∈ J, excess G Es j + ∑ j ∈ J, excess G Es (j + 1)) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]; rfl
  have i4 : ∑ l ∈ Finset.range (K + 1), (ω * cnt l Es + σ * ω * retDear G l Es) =
      ∑ l ∈ Finset.range (K + 1), excess G Es l + (K + 1) * (2 * ω) := by
    have : ∑ _l ∈ Finset.range (K + 1), 2 * ω = (K + 1) * (2 * ω) := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
    rw [← this, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun l _ => by unfold excess; ring)
  rw [ret_cost hK0 hV, i4]
  have hcard : (K : ℝ) ≤ 2 * J.card + 1 := by exact_mod_cast hcard
  have k1 := mul_le_mul_of_nonneg_left (by linarith : ((K : ℝ) - 11) / 2 ≤ (J.card : ℝ) - 5) (by positivity : 0 ≤ σ * ω)
  have k2 := mul_le_mul_of_nonneg_left hσ hω.le
  nlinarith

/-! ## The offline tour -/

/-- **The offline tour of the new level uses cheap links only.** -/
theorem ret_tour (hK : K % 2 = 1) (hV : Valid (SAdj G.Adj G.port) Sum.inl Es) (hC : ∀ v, v ∈ Es.flatten) :
    ∃ P, P.head? = some (Sum.inl false) ∧ P.getLast? = some (Sum.inl true) ∧
      P.IsChain (SAdj G.Adj G.port) ∧ (∀ v, v ∈ P) ∧
        stepSum (retW G Es.flatten) P ≤ K * p + (K + 1) * ω := by
  classical
  have hd : ∀ j, ∃ d : Bool, (Fixed G j Es.flatten → d = false) ∧ (¬ Fixed G j Es.flatten →
      (∀ (h : j < K) b, owner G.port Es.flatten j = some (Sum.inr (⟨j, h⟩, G.port b)) → d = b) ∧
      (∀ (h : j < K) b, owner G.port Es.flatten (j + 1) = some (Sum.inr (⟨j, h⟩, G.port b)) → (!d) = b)) := by
    intro j
    by_cases h : Fixed G j Es.flatten
    · exact ⟨false, fun _ => rfl, fun h' => (h' h).elim⟩
    · obtain ⟨d, d1, d2⟩ := choose_ports G hV j
      exact ⟨d, fun h' => (h h').elim, fun _ => ⟨d1, d2⟩⟩
  choose d hd1 hd2 using hd
  have hT : ∀ j, ∃ P : List G.V, j < K → P.head? = some (G.port (d j)) ∧
      P.getLast? = some (G.port (!d j)) ∧ P.IsChain G.Adj ∧ (∀ v, v ∈ P) ∧
        stepSum (G.W (Es.flatten.filterMap (comp j))) P ≤ p := by
    intro j
    by_cases hj : j < K
    · obtain ⟨P, hP⟩ := tour_dir G (subs_valid hV j) (subs_cover hC hj) (d j)
      rw [subs_flatten] at hP
      exact ⟨P, fun _ => hP⟩
    · exact ⟨[], fun h => absurd h hj⟩
  choose T hT using hT
  refine level_walk (retW G Es.flatten) p ω d T (fun j hj => ?_) (fun k hk => ?_)
  · obtain ⟨t1, t2, t3, t4, t5⟩ := hT j hj
    refine ⟨t1, t2, t3, t4, ?_⟩
    rw [stepSum_map]
    refine le_trans (le_of_eq (stepSum_congr _ (fun x y _ => ?_))) t5
    simp [retW, glue, pos]
  · obtain ⟨a1, a2⟩ := stand_pos (K := K) G.port (fun j => !d j) (show k ≤ K + 1 by omega)
    obtain ⟨b1, b2⟩ := stand_pos (K := K) G.port d (show k + 1 ≤ K + 1 by omega)
    have hne : pos (stand K G.port (fun j => !d j) k) ≠ pos (stand K G.port d (k + 1)) := by omega
    have e : retW G Es.flatten (stand K G.port (fun j => !d j) k) (stand K G.port d (k + 1)) =
        retLink G Es.flatten (stand K G.port (fun j => !d j) k) (stand K G.port d (k + 1)) := by
      unfold retW glue; rw [ite_eq_right hne]
    rw [e]
    unfold retLink
    rw [a1, b1, min_eq_left (Nat.le_succ k), ite_eq_left]
    constructor
    · obtain ⟨w, hw⟩ : ∃ w, owner G.port Es.flatten k = some w :=
        Option.isSome_iff_exists.1 (List.find?_isSome.2 ⟨_, hC (stand K G.port d (k + 1)),
          decide_eq_true (⟨b2, Or.inr b1⟩ : atCut G.port k _)⟩)
      by_cases hF : Fixed G (mid k) Es.flatten ∧ pos w = mid k + 1
      · exact Or.inr ⟨hF.1, w, hw, hF.2⟩
      left
      have hwc : atCut G.port k w := (owner_some hw).2
      -- the component of the owner is not fixed
      have hnF : ∀ i, pos w = i + 1 → ¬ Fixed G i Es.flatten := by
        intro i hi hFi
        have h1 := hFi.1
        have h2 := hwc.2
        have : mid k = i := by unfold mid; split_ifs <;> omega
        exact hF ⟨by rw [this]; exact hFi, by rw [this]; exact hi⟩
      rw [hw]
      rcases w with b | ⟨i, x⟩
      · cases b with
        | false =>
          have : k = 0 := by have := hwc.2; simp only [pos] at this; omega
          subst this; exact Or.inl rfl
        | true =>
          have : k = K := by have := hwc.2; simp only [pos] at this; omega
          subst this; right; simp [stand]
      · obtain ⟨⟨b, rfl⟩, h⟩ := hwc
        have hi := i.2
        have hd3 := hd2 i.val (hnF i.val rfl)
        rcases h with h | h
        · left
          simp only [pos] at h
          subst h
          have := hd3.2 hi b hw
          simp [stand, hi, this]
        · right
          simp only [pos] at h
          obtain rfl : i.val = k := by omega
          have := hd3.1 hi b hw
          simp [stand, hi, this]
    · intro hF
      have hdF := hd1 _ hF
      obtain ⟨h1, h2, -⟩ := hF
      unfold retDoor
      unfold mid at hdF h1 h2
      by_cases ho : k % 2 = 1
      · rw [ite_eq_left ho] at hdF h2 ⊢
        right; simp only [stand, hdF]
      · rw [ite_eq_right ho] at hdF h1 h2 ⊢
        left
        cases k with
        | zero => rfl
        | succ i => simp only [Nat.add_sub_cancel] at hdF; simp only [stand, hdF]; rfl

end flat

/-! ## The new level and the recursion -/

/-- **One more level with fixed components**: a chain of `K` components between two new ports, `K` odd. -/
noncomputable def retGadget {σ a p ω : ℝ} (h0 : 0 ≤ σ) (h1 : σ ≤ 1) (hω : 0 < ω) (G : Gadget σ a p ω)
    (hL : LoopPays G) {K : ℕ} (hK : K % 2 = 1) (hσ : 11 * σ ≤ K * (2 - 3 * σ)) :
    Gadget σ (K * (a + (1 + σ) * ω)) (K * p + (K + 1) * ω) (K * ω) where
  V := Bool ⊕ (Fin K × G.V)
  fin := by have := G.fin; infer_instance
  Adj := SAdj G.Adj G.port
  adj_symm := by
    rintro u v (⟨i, x, y, rfl, rfl, h⟩ | ⟨h1, h2, h3⟩)
    · exact Or.inl ⟨i, y, x, rfl, rfl, G.adj_symm x y h⟩
    · exact Or.inr ⟨h2, h1, h3.symm⟩
  adj_irrefl := by
    rintro u (⟨i, x, y, rfl, h, h'⟩ | ⟨-, -, h⟩)
    · simp only [Sum.inr.injEq, Prod.mk.injEq, true_and] at h
      subst h; exact G.adj_irrefl _ h'
    · omega
  port := Sum.inl
  port_ne := by simp
  conn := by
    obtain ⟨P, h1, h2, h3, h4⟩ := G.conn
    obtain ⟨Q, q1, q2, q3, q4, -⟩ := level_walk (K := K) (Adj := G.Adj) (port := G.port)
      (fun _ _ => 0) 0 0 (fun _ => false) (fun _ => P)
      (fun j _ => ⟨h1, h2, h3, h4, (stepSum_zero _).le⟩) (fun _ _ => le_rfl)
    exact ⟨Q, q1, q2, q3, q4⟩
  lo := glue (fun _ => G.lo) (fun _ _ => ω) ω
  lo_symm := glue_symm (fun _ => G.lo_symm) (fun _ _ => rfl)
  lo_pos u v := by
    unfold glue
    split_ifs
    · rcases u with b | ⟨i, x⟩ <;> rcases v with b' | ⟨j, y⟩ <;>
        first | exact hω | exact G.lo_pos _ _
    · exact hω
  W := retW G
  W_symm h := glue_symm (fun _ => G.W_symm _) (fun u v => by
    have e : ∀ l u v, RetCheap G l h u v → RetCheap G l h v u := fun l u v c => ⟨c.1.imp Or.symm id, fun hF => (c.2 hF).symm⟩
    unfold retLink
    rw [min_comm (pos u) (pos v)]
    by_cases hp : RetCheap G (min (pos v) (pos u)) h u v
    · rw [ite_eq_left hp, ite_eq_left (e _ _ _ hp)]
    · rw [ite_eq_right hp, ite_eq_right (fun c => hp (e _ _ _ c))])
  lo_le h := glue_le (fun _ => G.lo_le _) (fun u v => by
    unfold retLink
    split_ifs
    · exact le_rfl
    · nlinarith) le_rfl
  le_hi h u v := by
    rw [← glue_mul]
    refine glue_le (fun _ => G.le_hi _) (fun u v => ?_) (by nlinarith) u v
    unfold retLink
    split_ifs <;> nlinarith
  stable h v x y hxy hm := by
    classical
    rcases hxy with ⟨i, x, y, rfl, rfl, h'⟩ | ⟨p1, p2, p3⟩
    · have key : ∀ h' : List (Bool ⊕ (Fin K × G.V)), retW G h' (Sum.inr (i, x)) (Sum.inr (i, y)) =
          G.W (h'.filterMap (comp i.val)) x y := fun h' => ite_eq_left rfl
      rw [key, key, List.filterMap_append]
      refine W_append h' ?_ _
      rcases hm with hm | hm
      · exact Or.inl (List.mem_filterMap.2 ⟨_, hm, by simp [comp]⟩)
      · exact Or.inr (List.mem_filterMap.2 ⟨_, hm, by simp [comp]⟩)
    · have hne : pos x ≠ pos y := by omega
      obtain ⟨z, hz, hzc⟩ : ∃ z ∈ h, atCut G.port (min (pos x) (pos y)) z := by
        rcases hm with hm | hm
        · exact ⟨x, hm, p1, by omega⟩
        · exact ⟨y, hm, p2, by omega⟩
      have key : ∀ h' : List (Bool ⊕ (Fin K × G.V)), retW G h' x y = retLink G h' x y := by
        intro h'; unfold retW glue; rw [ite_eq_right hne]
      have ho : owner G.port (h ++ [v]) (min (pos x) (pos y)) = owner G.port h (min (pos x) (pos y)) := by
        cases hc : owner G.port h (min (pos x) (pos y)) with
        | none => exact absurd hzc (owner_none.1 hc z hz)
        | some w => exact owner_append hc [v]
      rw [key, key]
      have hiff : RetCheap G (min (pos x) (pos y)) (h ++ [v]) x y ↔ RetCheap G (min (pos x) (pos y)) h x y := by
        unfold RetCheap
        rw [ho, fixed_append hz hzc v]
      unfold retLink
      by_cases hp : RetCheap G (min (pos x) (pos y)) h x y
      · rw [ite_eq_left hp, ite_eq_left (hiff.2 hp)]
      · rw [ite_eq_right hp, ite_eq_right (fun c => hp (hiff.1 c))]
  any _ hV hC := ret_any h0 h1 hω hL (by omega) hV hC
  closed E hV hC hE := by
    have := ret_loop (Es := [E]) h0 h1 hω hL hK hσ hV (by simpa using hC) ⟨by simp, by simpa using hE⟩
    rw [List.flatten_singleton] at this
    simpa only [esum_cons, esum_nil, add_zero] using this
  tour _ hV hC := ret_tour hK hV hC

/-- **The recursive instance** of depth `n` with chains of `K` components. -/
theorem exists_ret {σ : ℝ} (h0 : 0 ≤ σ) (h1 : σ ≤ 1) {K : ℕ} (hK : K % 2 = 1) (hσ : 11 * σ ≤ K * (2 - 3 * σ)) :
    ∀ n : ℕ, ∃ a p ω : ℝ, a = n * (1 + σ) * K ^ n ∧ p = K ^ n * (1 + n * ((K + 1) / K)) ∧ ω = K ^ n ∧
      ∃ G : Gadget σ a p ω, LoopPays G
  | 0 => ⟨0, 1, 1, by simp, by simp, by simp, exists_base h0 h1⟩
  | n + 1 => by
    obtain ⟨a, p, ω, ha, hp, hw, G, hG⟩ := exists_ret h0 h1 hK hσ n
    have hK0 : 0 < K := by omega
    have hK' : (0 : ℝ) < K := by exact_mod_cast hK0
    have hω : 0 < ω := by rw [hw]; positivity
    refine ⟨_, _, _, ?_, ?_, ?_, retGadget h0 h1 hω G hG hK hσ, fun Es hV hC hl =>
      ret_loop h0 h1 hω hG hK hσ hV hC hl⟩
    · rw [ha, hw]; push_cast; ring
    · rw [hp, hw]; push_cast; field_simp; ring
    · rw [hw]; ring

/-! ## The bound for all algorithms -/

/-- **The lower bound `min(θ, 5/3)`**: for every algorithm that explores all instances, every `θ ≥ 1` and every `ε > 0`,
some instance with `ϑ = θ` has ratio at least `min(θ, 5/3) - ε`. -/
theorem ratio_ge_return (A : Algorithm) (hsol : ∀ I : Instance, Solves A I) (θ : ℝ) (hθ : 1 ≤ θ)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ I : Instance, I.known.vartheta = θ ∧ min θ (5 / 3) - ε ≤ ratio A I := by
  set τ := min θ (5 / 3) with hτ
  have t1 : 1 ≤ τ := le_min hθ (by norm_num)
  have t2 : τ ≤ 5 / 3 := min_le_right _ _
  have t3 : τ ≤ θ := min_le_left _ _
  -- a slightly smaller `σ`
  obtain ⟨σ, h0, h1, h2, h3⟩ : ∃ σ : ℝ, 0 ≤ σ ∧ σ < 2 / 3 ∧ 1 + σ ≤ θ ∧ τ - ε / 2 ≤ 1 + σ := by
    refine ⟨max 0 (τ - 1 - ε / 2), le_max_left _ _, max_lt (by norm_num) (by linarith), ?_, ?_⟩
    · have : max 0 (τ - 1 - ε / 2) ≤ θ - 1 := max_le (by linarith) (by linarith)
      linarith
    · have := le_max_right 0 (τ - 1 - ε / 2); linarith
  have hδ : 0 < 2 - 3 * σ := by linarith
  obtain ⟨M, hM⟩ := exists_nat_gt (max (11 * σ / (2 - 3 * σ)) (8 / ε))
  obtain ⟨N, hNo, hMN⟩ : ∃ N : ℕ, N % 2 = 1 ∧ (M : ℝ) ≤ N :=
    ⟨2 * M + 1, by omega, by push_cast; linarith [(Nat.cast_nonneg M : (0 : ℝ) ≤ M)]⟩
  have n1 := ((le_max_left _ _).trans_lt hM).trans_le hMN
  have n2 := ((le_max_right _ _).trans_lt hM).trans_le hMN
  rw [div_lt_iff₀ hδ] at n1
  rw [div_lt_iff₀ hε] at n2
  have hN0' : 0 < N := by omega
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN0'
  obtain ⟨a, p, ω, ha, hp, -, G, -⟩ := exists_ret h0 (by linarith) hNo n1.le N
  obtain ⟨I, i1, i2, i3, i4⟩ := gadget_instance A hsol (θ := θ) h0 h2 G
  refine ⟨I, i1, ?_⟩
  unfold ratio
  rw [le_div_iff₀ i3]
  have hpow : (0 : ℝ) < (N : ℝ) ^ N := by positivity
  have e1 : (N : ℝ) ^ N * (1 + N * ((N + 1) / N)) = (N : ℝ) ^ N * (N + 2) := by
    field_simp; ring
  rw [hp, e1] at i4
  rw [ha] at i2
  rcases le_total (τ - ε) 0 with hc | hc
  · refine (mul_nonpos_of_nonpos_of_nonneg hc i3.le).trans (le_trans ?_ i2)
    positivity
  · refine (mul_le_mul_of_nonneg_left i4 hc).trans (le_trans ?_ i2)
    have key : (τ - ε) * (N + 2) ≤ N * (1 + σ) := by nlinarith
    calc (τ - ε) * ((N : ℝ) ^ N * (N + 2)) = (N : ℝ) ^ N * ((τ - ε) * (N + 2)) := by ring
      _ ≤ (N : ℝ) ^ N * (N * (1 + σ)) := mul_le_mul_of_nonneg_left key hpow.le
      _ = _ := by ring

/-! ## Over the survey's model -/

/-- **[Gehnen2025Graph] Theorem 3 for `ϑ ≤ 5/3`**: the bound `min(ϑ, 2) = ϑ` of row E2 holds at every instance with
`1 ≤ ϑ ≤ 5/3`. -/
theorem needsAt_of_le_return :
    RNeedsAt model_estimates.toModel model_estimates.q
      (fun w => (1 : ℝ) ≤ model_estimates.q w ∧ model_estimates.q w ≤ 5 / 3)
      (fun w => min (model_estimates.q w) 2) := by
  intro alg hsol w₀ _ hw ε hε
  obtain ⟨I, h1, h2⟩ := ratio_ge_return alg (fun I => hsol I trivial) (model_estimates.q w₀) hw.1 ε hε
  refine ⟨I, trivial, h1, le_trans (le_of_eq ?_) h2⟩
  show min (model_estimates.q w₀) 2 - ε = min (model_estimates.q w₀) (5 / 3) - ε
  rw [min_eq_left hw.2, min_eq_left (hw.2.trans (by norm_num))]

/-- The best bound proved so far: `min(θ, 5/3)`, or `EstimatesLevels.levelsBound` where that is larger. -/
noncomputable def returnBound (θ : ℝ) : ℝ := max (min θ (5 / 3)) (levelsBound θ)

/-- `returnBound` is nowhere below `EstimatesLevels.levelsBound`, and above it for `√13 - 2 < θ < 5/2`. -/
theorem levelsBound_le_returnBound (θ : ℝ) : levelsBound θ ≤ returnBound θ ∧
    (√13 - 2 < θ → θ < 5 / 2 → levelsBound θ < returnBound θ) := by
  refine ⟨le_max_right _ _, fun h1 h2 => lt_of_lt_of_le ?_ (le_max_left _ _)⟩
  have s1 : √13 < 11 / 3 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  have s2 := eight_fifths_lt
  have e1 : EstimatesLanes.lanesBound θ = EstimatesMiddle.bound θ := by
    unfold EstimatesLanes.lanesBound
    exact ite_eq_right (fun h => by linarith [h.1])
  have e2 : EstimatesMiddle.bound θ = if 2 ≤ θ then 21 / 13 else if 7 / 4 ≤ θ then 38 / 25 else
      if 17 / 10 ≤ θ then 301 / 200 else min θ (3 / 2) := by
    unfold EstimatesMiddle.bound
    rw [ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_right (by linarith)]
  have h4 := min_le_right θ (3 / 2)
  have h5 := min_le_right θ (√13 - 2)
  have h6 : EstimatesExit.exitBound θ < min θ (5 / 3) := by
    unfold EstimatesExit.exitBound
    rw [e1, e2, lt_min_iff]
    split_ifs <;> constructor <;> linarith
  exact max_lt (lt_min (h5.trans_lt h1) (by linarith)) h6

/-- **The lower bound `returnBound ϑ` on `model_estimates`**, for every `ϑ ≥ 1`.  It is weaker than row E2 for
`5/3 < ϑ < 15/4`. -/
theorem needsAt_returnBound :
    RNeedsAt model_estimates.toModel model_estimates.q
      (fun w => (1 : ℝ) ≤ model_estimates.q w) (fun w => returnBound (model_estimates.q w)) := by
  intro alg hsol w₀ hw₀ hw ε hε
  rcases le_total (levelsBound (model_estimates.q w₀)) (min (model_estimates.q w₀) (5 / 3)) with h | h
  · obtain ⟨I, h1, h2⟩ := ratio_ge_return alg (fun I => hsol I trivial) (model_estimates.q w₀) hw ε hε
    have e : returnBound (model_estimates.q w₀) = min (model_estimates.q w₀) (5 / 3) := max_eq_left h
    exact ⟨I, trivial, h1, by simp only [e]; exact h2⟩
  · obtain ⟨w, a1, a2, a3⟩ := needsAt_levelsBound alg hsol w₀ hw₀ hw ε hε
    have e : returnBound (model_estimates.q w₀) = levelsBound (model_estimates.q w₀) := max_eq_right h
    exact ⟨w, a1, a2, by simp only [e]; exact a3⟩

end MobilityMatters.Survey.OnlineExploration.EstimatesReturn
