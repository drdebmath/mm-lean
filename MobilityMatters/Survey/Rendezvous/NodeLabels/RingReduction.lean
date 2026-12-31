module

public import MobilityMatters.Survey.Rendezvous.NodeLabelsPathsModel
public import MobilityMatters.Assemble.GraphAgents.OrientedRing
public import Mathlib.Logic.Equiv.List
public import Mathlib.Data.List.MinMax
public import Mathlib.Data.ZMod.QuotientGroup

@[expose] public section

/-!
# From the labelled line to the ring, and the agent's history as a natural number (hub task #6858)

Part L6 of the proof of [Bourreau2026Optimal] Corollary 1.2, p. 3 (proof: section 5, p. 22), at
`model_node_labels_paths` (contract and ruling: hub task #6842).  Given an algorithm `X` for the
integer line with distinct labels, this file builds an algorithm `ringAlgo X` of the model and proves
that it meets on every ring, for all port numbers, start nodes and delays, within
`O(min(n, d log* σ_min))` rounds from the earlier wake-up.

**The line result is a hypothesis here**, the structure `LineRendezvous X C K`.  Its proof is hub task
#6857.  So Corollary 1.2 is not proved in this file, and no survey row is.

| source ([Bourreau2026Optimal]) | Lean name | status |
|---|---|---|
| Theorem 1.1, p. 3, with radius `D`; Propositions 4.1 and 4.2, p. 18-19 (the agent explores) | `LineRendezvous` (fields `meet`, `explore`) | HYPOTHESIS, not proved here |
| section 2.2, p. 9: decisions depend on all labels and entry ports seen so far | `Memo`, `ringAlgo`, `line_run` | DEFINED / PROVED |
| section 5, p. 22, item 1: run the line algorithm until a node is reached a second time | `segment_or_repeat`, `line_run` | PROVED |
| section 5, item 3: on a cycle, go to the node of minimum label and wait there | `after_repeat`, `solo` | PROVED (`after_repeat`: from `LineWalk`; `solo`: from `LineExplore`) |
| section 5, small `n`: both agents reach the minimum in `O(n)` rounds | `meet_small` | PROVED (CONDITIONAL: `LineExplore`) |
| section 5, `n ≥ c D log* ℓ_min`: the explored part is a segment of a labelled line | `meet_large` | PROVED (CONDITIONAL: `LineRendezvous`) |
| Corollary 1.2, p. 3, on rings | `ring_meets` | PROVED (CONDITIONAL: `LineRendezvous`) |
| the same reduction for a bound `β(d, σ_max)` in the two start labels (hub task #6890, for [Miller2025Fast]) | `ring_meets_by` | PROVED (CONDITIONAL: `LineExplore` and the meeting bound on the line) |
| Corollary 1.2 on finite paths (section 5, item 2) | none | NOT FORMALISED (the model has rings only) |

## The argument

* **Coordinates** (section 3).  An agent counts its moves: coordinate `0` is its start and forward is
  port `0` there.  `node s j` is the node at coordinate `j`.  It has period exactly `n`
  (`node_eq_iff`), and the chart of the other agent is this one shifted and possibly reflected
  (`node_shift`).
* **State** (section 4).  The state encodes the list of (coordinate, label) pairs read so far, the
  coordinate, and the direction of the last move, from which the entry port gives the forward port.
  From the list the agent rebuilds a labelling of the whole line (`lineOf`): the labels read, and
  fresh distinct labels elsewhere.  `X` depends only on the labels read, so the fresh ones do not
  matter (`LineWalk.causal`).
* **Repeated label** (`after_repeat`).  A label read at two coordinates means that the agent has gone
  round the ring and has visited every node.  It walks to the smallest label and stays.
* **Small rings** (`meet_small`).  By round `K n + K` of its own clock an agent has visited every
  node.  If the other one is still asleep then, it has been met; otherwise both stand on the node of
  the smallest label by round `3 (K n + K)`.
* **Large rings** (`meet_large`).  If `n > (2C+3) d log* ℓ`, the nodes that both agents can reach in
  `(C+1) d log* ℓ` rounds have distinct labels in the chart.  They are continued to a labelling of
  the line, on which both runs are runs of `X`.

## Remarks

* The hypotheses are layered: `LineWalk` (start, one edge per round, online), `LineExplore` (it also
  explores in linear time) and `LineRendezvous` (it also meets, with the bound of [Bourreau2026Optimal]).
  `line_run` and `after_repeat` use the first only.
* The source says that after `Θ(min(n, D log* ℓ_min))` rounds the agents "have discovered the entire
  graph" when `n ∈ O(D log* ℓ_min)`.  This needs that the line algorithm explores distance `m` in
  `O(m)` rounds.  It follows from Propositions 4.1 and 4.2 and is made explicit as the field
  `explore`.
* `Survey/Rendezvous/RingUpper.lean` has a chart of the ring (`plusMove`, `Φ`, `walk_Φ`), but its
  import closure (101 files) exceeds the budget of 60, and accepted files are not edited here.
  Section 3 therefore builds the chart anew, as the orbit of a permutation; this also gives the period.
-/

namespace MobilityMatters.Survey.Rendezvous.NodeLabels.RingReduction

open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Assemble.GraphAgents.NodeLabelledView
open MobilityMatters.Assemble.GraphAgentsArbitraryLabels
open MobilityMatters.Survey.Rendezvous.Models

/-! ## 1. The line result, as a hypothesis -/

/-- Position on the integer line, in round `t` of its own clock, of an agent that starts at `s`
and whose forward direction is `ε = 1` or `ε = -1`.  `X l t` is the displacement prescribed by the
algorithm when the labels in the agent's own coordinates are `l`. -/
def linePos (X : (ℤ → ℕ) → ℕ → ℤ) (l : ℤ → ℕ) (s ε : ℤ) (t : ℕ) : ℤ :=
  s + ε * X (fun i => l (s + ε * i)) t

/-- **A walk on the labelled line**: `X` is a deterministic algorithm on the integer line with distinct
labels; it starts at its start node, takes at most one edge per round, and a move depends only on the
labels read so far. -/
structure LineWalk (X : (ℤ → ℕ) → ℕ → ℤ) : Prop where
  /-- The agent starts at its start node. -/
  zero : ∀ l, Function.Injective l → X l 0 = 0
  /-- At most one edge per round. -/
  step : ∀ l, Function.Injective l → ∀ t, |X l (t + 1) - X l t| ≤ 1
  /-- The next move depends only on the labels of the nodes visited so far. -/
  causal : ∀ l l', Function.Injective l → Function.Injective l' → ∀ t,
    (∀ s ≤ t, l (X l s) = l' (X l s)) → X l' (t + 1) = X l (t + 1)

/-- **A walk that explores**: it goes to distance `m` within `K m + K` rounds. -/
structure LineExplore (X : (ℤ → ℕ) → ℕ → ℤ) (K : ℕ) : Prop extends LineWalk X where
  /-- The agent reaches distance `m` in `O(m)` rounds ([Bourreau2026Optimal] Prop. 4.1, 4.2). -/
  explore : ∀ l, Function.Injective l → ∀ m : ℕ, ∃ t ≤ K * m + K, (m : ℤ) ≤ |X l t|

/-- **The line result**, the hypothesis of `ring_meets`: `X` is a walk on the labelled line that
explores, and two agents at distance `D` meet within `C D log* ℓ` rounds of the earlier wake-up, for
every label `ℓ` within distance `D` of a start.  (`ring_meets_by` has a bound in the two start labels
instead.) -/
structure LineRendezvous (X : (ℤ → ℕ) → ℕ → ℤ) (C K : ℕ) : Prop extends LineExplore X K where
  /-- Rendezvous on the line, under every delay `τ` ([Bourreau2026Optimal] Theorem 1.1). -/
  meet : ∀ l, Function.Injective l → ∀ a b ε ε' : ℤ, (ε = 1 ∨ ε = -1) → (ε' = 1 ∨ ε' = -1) →
    ∀ (τ : ℕ) (j : ℤ), (|j - a| ≤ |a - b| ∨ |j - b| ≤ |a - b|) →
      ∃ t ≤ C * ((a - b).natAbs * logStar1 (l j)),
        linePos X l a ε t = linePos X l b ε' (t - τ)

/-! ## 2. Labellings that agree with a labelled segment, and unit-step walks -/

/-- The labelling `f` on `W`, continued outside `W` by fresh distinct labels. -/
def extend (W : Finset ℤ) (f : ℤ → ℕ) (j : ℤ) : ℕ :=
  if j ∈ W then f j else W.sup f + 1 + Encodable.encode j

theorem extend_of_mem {W : Finset ℤ} {f : ℤ → ℕ} {j : ℤ} (h : j ∈ W) : extend W f j = f j := by
  simp [extend, h]

theorem extend_injective {W : Finset ℤ} {f : ℤ → ℕ} (hf : Set.InjOn f W) :
    Function.Injective (extend W f) := by
  intro i j h
  unfold extend at h
  split_ifs at h with hi hj hj
  · exact hf hi hj h
  · have := Finset.le_sup (f := f) hi; omega
  · have := Finset.le_sup (f := f) hj; omega
  · exact Encodable.encode_injective (by omega)

theorem extend_congr {W : Finset ℤ} {f g : ℤ → ℕ} (h : ∀ j ∈ W, f j = g j) :
    extend W f = extend W g := by
  funext j
  unfold extend
  rw [Finset.sup_congr rfl h]
  split_ifs with hj
  · exact h j hj
  · rfl

/-- A unit-step walk moves by at most the number of rounds. -/
theorem walk_lip {p : ℕ → ℤ} (hp : ∀ t, |p (t + 1) - p t| ≤ 1) (a k : ℕ) :
    |p (a + k) - p a| ≤ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := hp (a + k)
    rw [← add_assoc]
    rw [abs_le] at *; push_cast; constructor <;> omega

/-- A unit-step walk visits every node between two visited nodes. -/
theorem walk_between {p : ℕ → ℤ} (hp : ∀ t, |p (t + 1) - p t| ≤ 1) (a k : ℕ) (z : ℤ)
    (hz : (p a ≤ z ∧ z ≤ p (a + k)) ∨ (p (a + k) ≤ z ∧ z ≤ p a)) :
    ∃ s, s ≤ a + k ∧ p s = z := by
  induction k with
  | zero => exact ⟨a, le_rfl, by simp at hz; omega⟩
  | succ k ih =>
    have h := hp (a + k)
    rw [← add_assoc] at hz ⊢
    rw [abs_le] at h
    by_cases he : p (a + k + 1) = z
    · exact ⟨_, le_rfl, he⟩
    · obtain ⟨s, hs, h2⟩ := ih (by omega)
      exact ⟨s, by omega, h2⟩

section causal

variable {X : (ℤ → ℕ) → ℕ → ℤ} (hX : LineWalk X)
include hX

/-- Two labellings that agree on the nodes visited before round `t` give the same run up to `t`. -/
theorem run_congr {l l' : ℤ → ℕ} (hl : Function.Injective l) (hl' : Function.Injective l') (t : ℕ)
    (h : ∀ s < t, l (X l s) = l' (X l s)) : ∀ s ≤ t, X l' s = X l s
  | 0, _ => by rw [hX.zero l hl, hX.zero l' hl']
  | s + 1, hs => hX.causal l l' hl hl' s fun r hr => h r (by omega)

/-- **Segment or repeated label.**  For any labels `u`, the run up to round `t` either sees
a labelled segment of a line with distinct labels, or reads by round `t` a label for the second time
at another place. -/
theorem segment_or_repeat (u : ℤ → ℕ) (t : ℕ) :
    ∃ l, Function.Injective l ∧ ((∀ s ≤ t, u (X l s) = l (X l s)) ∨
      ∃ t0 ≤ t, (∀ s < t0, u (X l s) = l (X l s)) ∧
        ∃ s < t0, u (X l s) = u (X l t0) ∧ X l s ≠ X l t0) := by
  induction t with
  | zero =>
    have hi : Function.Injective (extend {0} u) := extend_injective (by simp)
    refine ⟨_, hi, Or.inl fun s hs => ?_⟩
    obtain rfl : s = 0 := by omega
    rw [hX.zero _ hi, extend_of_mem (by simp)]
  | succ t ih =>
    obtain ⟨l, hl, h | ⟨t0, ht0, h1, h2⟩⟩ := ih
    · by_cases hr : ∃ s < t + 1, u (X l s) = u (X l (t + 1)) ∧ X l s ≠ X l (t + 1)
      · exact ⟨l, hl, Or.inr ⟨t + 1, le_rfl, fun s hs => h s (by omega), hr⟩⟩
      · push Not at hr
        have hinj : Set.InjOn u ((Finset.range (t + 2)).image (X l) : Finset ℤ) := by
          intro x hx y hy hxy
          simp only [Finset.coe_image, Set.mem_image, Finset.coe_range, Set.mem_Iio] at hx hy
          obtain ⟨a, ha, rfl⟩ := hx
          obtain ⟨b, hb, rfl⟩ := hy
          rcases Nat.lt_or_ge a (t + 1) with ha' | ha' <;>
            rcases Nat.lt_or_ge b (t + 1) with hb' | hb'
          · rw [h a (by omega), h b (by omega)] at hxy; exact hl hxy
          · obtain rfl : b = t + 1 := by omega
            exact hr a ha' hxy
          · obtain rfl : a = t + 1 := by omega
            exact (hr b hb' hxy.symm).symm
          · obtain rfl : b = t + 1 := by omega
            obtain rfl : a = t + 1 := by omega
            rfl
        have hi := extend_injective hinj
        have hmem : ∀ s ≤ t + 1, X l s ∈ (Finset.range (t + 2)).image (X l) := fun s hs =>
          Finset.mem_image_of_mem _ (by simp; omega)
        have hc := run_congr hX hl hi (t + 1) fun s hs => by
          rw [extend_of_mem (hmem s (by omega)), h s (by omega)]
        refine ⟨_, hi, Or.inl fun s hs => ?_⟩
        rw [hc s hs, extend_of_mem (hmem s hs)]
    · exact ⟨l, hl, Or.inr ⟨t0, by omega, h1, h2⟩⟩

end causal

/-! ## 3. The ring in integer coordinates, for arbitrary port numbers

The file `Survey/Rendezvous/RingUpper.lean` has such a chart (`plusMove`, `Φ`, `walk_Φ`), but its
import closure exceeds the budget.  Here the chart is the orbit of a permutation, which also gives
the period `n`. -/

section ring

variable (w : GraphAgentInstance) (hdeg : ∀ v, w.G.degree v = 2)

/-- The port `q` of the node `v` of a ring. -/
def port (v : Fin w.n) (q : Fin 2) : Fin w.D :=
  ⟨q.val, lt_of_lt_of_le q.isLt (hdeg v ▸ w.G.degree_le v)⟩

theorem port_lt (v : Fin w.n) (q : Fin 2) : (port w hdeg v q).val < w.G.degree v := by
  rw [hdeg]; exact q.isLt

/-- The neighbour behind the port `q`. -/
def nb (v : Fin w.n) (q : Fin 2) : Fin w.n := w.G.nbr v (port w hdeg v q)

/-- The port of that neighbour which leads back. -/
def back (v : Fin w.n) (q : Fin 2) : Fin 2 :=
  ⟨(w.G.rev v (port w hdeg v q)).val, by
    have := w.G.rev_valid v _ (port_lt w hdeg v q); rwa [hdeg] at this⟩

theorem port_back (v : Fin w.n) (q : Fin 2) :
    port w hdeg (nb w hdeg v q) (back w hdeg v q) = w.G.rev v (port w hdeg v q) := Fin.ext rfl

theorem nb_back (v : Fin w.n) (q : Fin 2) : nb w hdeg (nb w hdeg v q) (back w hdeg v q) = v := by
  rw [nb, port_back]; exact w.G.rev_spec v _ (port_lt w hdeg v q)

theorem nb_injective (v : Fin w.n) : Function.Injective (nb w hdeg v) := by
  intro p q h
  by_contra hne
  exact w.G.nbr_inj v _ _ (port_lt w hdeg v p) (port_lt w hdeg v q)
    (fun e => hne (Fin.ext (Fin.mk.inj e))) h

theorem back_back (v : Fin w.n) (q : Fin 2) :
    back w hdeg (nb w hdeg v q) (back w hdeg v q) = q := by
  have h := nb_back w hdeg (nb w hdeg v q) (back w hdeg v q)
  have h2 : nb w hdeg v (back w hdeg (nb w hdeg v q) (back w hdeg v q)) = nb w hdeg v q := by
    rwa [nb_back w hdeg v q] at h
  exact nb_injective w hdeg v h2

/-- One step forward, on pairs (node, port that leads forward). -/
def fwdPerm : Equiv.Perm (Fin w.n × Fin 2) where
  toFun x := (nb w hdeg x.1 x.2, (back w hdeg x.1 x.2).rev)
  invFun x := (nb w hdeg x.1 x.2.rev, back w hdeg x.1 x.2.rev)
  left_inv x := by simp [nb_back, back_back]
  right_inv x := by simp [nb_back, back_back]

theorem fwdPerm_apply (x : Fin w.n × Fin 2) :
    fwdPerm w hdeg x = (nb w hdeg x.1 x.2, (back w hdeg x.1 x.2).rev) := rfl

theorem fwdPerm_inv_apply (x : Fin w.n × Fin 2) :
    (fwdPerm w hdeg)⁻¹ x = (nb w hdeg x.1 x.2.rev, back w hdeg x.1 x.2.rev) := rfl

/-- Turning round: the same node, the other port. -/
def flipPerm (n : ℕ) : Equiv.Perm (Fin n × Fin 2) where
  toFun x := (x.1, x.2.rev)
  invFun x := (x.1, x.2.rev)
  left_inv x := by simp
  right_inv x := by simp

theorem flipPerm_apply {n : ℕ} (x : Fin n × Fin 2) : flipPerm n x = (x.1, x.2.rev) := rfl

/-- After turning round, forward steps are backward steps. -/
theorem zpow_flip (k : ℤ) (x : Fin w.n × Fin 2) :
    (fwdPerm w hdeg ^ k) (flipPerm w.n x) = flipPerm w.n ((fwdPerm w hdeg ^ (-k)) x) := by
  have h : flipPerm w.n * fwdPerm w hdeg * (flipPerm w.n)⁻¹ = (fwdPerm w hdeg)⁻¹ := by
    refine mul_inv_eq_of_eq_mul (Equiv.ext fun y => ?_)
    show flipPerm w.n (fwdPerm w hdeg y) = (fwdPerm w hdeg)⁻¹ (flipPerm w.n y)
    rw [fwdPerm_apply, fwdPerm_inv_apply, flipPerm_apply, flipPerm_apply]
    simp
  have h2 := conj_zpow (i := -k) (a := flipPerm w.n) (b := fwdPerm w hdeg)
  rw [h, inv_zpow, zpow_neg, inv_inv] at h2
  rw [h2, zpow_neg]
  simp [Equiv.Perm.mul_apply]

/-- The state (node, forward port) at the coordinate `j` of the agent that starts at `s`; its
forward direction is the port `0` of `s`. -/
def chart (s : Fin w.n) (j : ℤ) : Fin w.n × Fin 2 := (fwdPerm w hdeg ^ j) (s, 0)

/-- The node at the coordinate `j`. -/
def node (s : Fin w.n) (j : ℤ) : Fin w.n := (chart w hdeg s j).1

theorem chart_add (s : Fin w.n) (i k : ℤ) :
    chart w hdeg s (i + k) = (fwdPerm w hdeg ^ k) (chart w hdeg s i) := by
  unfold chart; rw [add_comm, zpow_add]; rfl

theorem chart_succ (s : Fin w.n) (i : ℤ) :
    chart w hdeg s (i + 1) = fwdPerm w hdeg (chart w hdeg s i) := by
  rw [chart_add, zpow_one]

theorem chart_pred (s : Fin w.n) (i : ℤ) :
    chart w hdeg s (i - 1) = (fwdPerm w hdeg)⁻¹ (chart w hdeg s i) := by
  rw [sub_eq_add_neg, chart_add, zpow_neg_one]

theorem node_zero (s : Fin w.n) : node w hdeg s 0 = s := by simp [node, chart]

theorem adj_nb (v : Fin w.n) (q : Fin 2) : w.H.Adj v (nb w hdeg v q) :=
  (w.compat _ _).2 ⟨_, port_lt w hdeg v q, rfl⟩

/-- No walk ever turns round by itself. -/
theorem zpow_ne_flip (k : ℤ) (y : Fin w.n × Fin 2) :
    (fwdPerm w hdeg ^ k) y ≠ flipPerm w.n y := by
  intro h
  have hrev : ∀ q : Fin 2, q ≠ q.rev := by decide
  obtain ⟨m, hm | hm⟩ := Int.even_or_odd' k
  · set z := (fwdPerm w hdeg ^ m) y with hz
    have h1 : (fwdPerm w hdeg ^ m) z = (fwdPerm w hdeg ^ m) (flipPerm w.n z) := by
      have e2 : (fwdPerm w hdeg ^ (-m)) z = y := by
        rw [hz, ← Equiv.Perm.mul_apply, ← zpow_add]; simp
      rw [zpow_flip, e2, ← h, hz, ← Equiv.Perm.mul_apply, ← zpow_add, ← two_mul, ← hm]
    exact hrev z.2 (congrArg Prod.snd ((fwdPerm w hdeg ^ m).injective h1))
  · set z := (fwdPerm w hdeg ^ m) y with hz
    have h1 : (fwdPerm w hdeg ^ m) (fwdPerm w hdeg z) =
        (fwdPerm w hdeg ^ m) (flipPerm w.n z) := by
      have e1 : (fwdPerm w hdeg ^ m) (fwdPerm w hdeg z) = (fwdPerm w hdeg ^ k) y := by
        rw [hz, hm, show 2 * m + 1 = m + (1 + m) by ring, zpow_add, zpow_add, zpow_one]; rfl
      have e2 : (fwdPerm w hdeg ^ (-m)) z = y := by
        rw [hz, ← Equiv.Perm.mul_apply, ← zpow_add]; simp
      rw [e1, h, zpow_flip, e2]
    have h2 := congrArg Prod.fst ((fwdPerm w hdeg ^ m).injective h1)
    have h3 := adj_nb w hdeg z.1 z.2
    rw [show nb w hdeg z.1 z.2 = z.1 from h2] at h3
    exact h3.ne rfl

/-- Two coordinates of one node have the same forward port. -/
theorem chart_eq_of_node_eq {s : Fin w.n} {i j : ℤ} (h : node w hdeg s i = node w hdeg s j) :
    chart w hdeg s i = chart w hdeg s j := by
  by_contra hne
  refine zpow_ne_flip w hdeg (j - i) (chart w hdeg s i) ?_
  rw [← chart_add, add_sub_cancel]
  have h2 : (chart w hdeg s j).2 = (chart w hdeg s i).2.rev := by
    have h3 : (chart w hdeg s i).2 ≠ (chart w hdeg s j).2 := fun e => hne (Prod.ext h e)
    revert h3
    generalize (chart w hdeg s i).2 = p
    generalize (chart w hdeg s j).2 = q
    revert p q; decide
  exact Prod.ext h.symm h2

/-- A walk of the ring graph from a node of the chart stays on it, within its length. -/
theorem walk_node (s : Fin w.n) : ∀ {u v : Fin w.n} (p : w.H.Walk u v) (i : ℤ),
    node w hdeg s i = u → ∃ j, |j - i| ≤ p.length ∧ node w hdeg s j = v
  | _, _, .nil, i, h => ⟨i, by simp, h⟩
  | u, _, .cons (v := x) hadj p, i, h => by
    have hx : node w hdeg s (i + 1) = x ∨ node w hdeg s (i - 1) = x := by
      obtain ⟨q, hq, hqx⟩ := (w.compat _ _).1 hadj
      rw [hdeg] at hq
      have hq' : nb w hdeg u ⟨q.val, hq⟩ = x := hqx
      unfold node at h ⊢
      rw [chart_succ, chart_pred, fwdPerm_apply, fwdPerm_inv_apply, h, ← hq']
      have : ∀ a b : Fin 2, a = b ∨ a.rev = b := by decide
      rcases this (chart w hdeg s i).2 ⟨q.val, hq⟩ with e | e
      · left; rw [e]
      · right; rw [e]
    rcases hx with hx | hx
    · obtain ⟨j, hj, hv⟩ := walk_node s p _ hx
      refine ⟨j, ?_, hv⟩
      rw [SimpleGraph.Walk.length_cons]; rw [abs_le] at *; push_cast; constructor <;> omega
    · obtain ⟨j, hj, hv⟩ := walk_node s p _ hx
      refine ⟨j, ?_, hv⟩
      rw [SimpleGraph.Walk.length_cons]; rw [abs_le] at *; push_cast; constructor <;> omega

/-- The chart of a second agent is the first agent's chart, shifted and possibly reflected. -/
theorem node_shift {s t : Fin w.n} {δ : ℤ} (h : node w hdeg s δ = t) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ ∀ k, node w hdeg t k = node w hdeg s (δ + ε * k) := by
  have hq : ∀ q : Fin 2, q = 0 ∨ q.rev = 0 := by decide
  rcases hq (chart w hdeg s δ).2 with h0 | h0
  · refine ⟨1, Or.inl rfl, fun k => ?_⟩
    have : ((t, 0) : Fin w.n × Fin 2) = chart w hdeg s δ := Prod.ext h.symm h0.symm
    unfold node
    rw [one_mul, chart_add, ← this]; rfl
  · refine ⟨-1, Or.inr rfl, fun k => ?_⟩
    have : ((t, 0) : Fin w.n × Fin 2) = flipPerm w.n (chart w hdeg s δ) :=
      Prod.ext h.symm h0.symm
    unfold node
    rw [neg_one_mul, chart_add]
    conv_lhs => unfold chart
    rw [this, zpow_flip]; rfl

variable (hconn : w.H.Connected)
include hconn

theorem node_surjective (s v : Fin w.n) : ∃ j, node w hdeg s j = v := by
  obtain ⟨p⟩ := hconn.preconnected s v
  obtain ⟨j, -, hj⟩ := walk_node w hdeg s p 0 (node_zero w hdeg s)
  exact ⟨j, hj⟩

/-- **The period of the chart is `n`.** -/
theorem node_eq_iff (s : Fin w.n) (i j : ℤ) :
    node w hdeg s i = node w hdeg s j ↔ (w.n : ℤ) ∣ j - i := by
  classical
  have key : ∀ i j, node w hdeg s i = node w hdeg s j ↔
      (fwdPerm w hdeg ^ (j - i)) • ((s, 0) : Fin w.n × Fin 2) = (s, 0) := by
    intro i j
    have e : chart w hdeg s i = chart w hdeg s j ↔
        (fwdPerm w hdeg ^ (j - i)) • ((s, 0) : Fin w.n × Fin 2) = (s, 0) := by
      have e3 : chart w hdeg s j = (fwdPerm w hdeg ^ i) ((fwdPerm w hdeg ^ (j - i)) (s, 0)) := by
        rw [← Equiv.Perm.mul_apply, ← zpow_add, add_sub_cancel]; rfl
      rw [e3, Equiv.Perm.smul_def]
      exact (fwdPerm w hdeg ^ i).injective.eq_iff.trans eq_comm
    exact ⟨fun h => e.1 (chart_eq_of_node_eq w hdeg h), fun h => congrArg Prod.fst (e.2 h)⟩
  rw [key, MulAction.zpow_smul_eq_iff_minimalPeriod_dvd, MulAction.minimalPeriod_eq_card]
  have hcard : Fintype.card
      (MulAction.orbit (Subgroup.zpowers (fwdPerm w hdeg)) ((s, 0) : Fin w.n × Fin 2)) = w.n := by
    refine Eq.trans ?_ (Fintype.card_fin w.n)
    refine Fintype.card_of_bijective (f := fun x => x.1.1) ⟨?_, ?_⟩
    · rintro ⟨x, ⟨⟨_, i, rfl⟩, rfl⟩⟩ ⟨y, ⟨⟨_, j, rfl⟩, rfl⟩⟩ h
      exact Subtype.ext (chart_eq_of_node_eq w hdeg (i := i) (j := j) h)
    · intro v
      obtain ⟨j, hj⟩ := node_surjective w hdeg hconn s v
      exact ⟨⟨chart w hdeg s j, ⟨⟨_, j, rfl⟩, rfl⟩⟩, hj⟩
  rw [hcard]

/-- Graph distance is at most distance in the chart. -/
theorem dist_node_le (s : Fin w.n) (i : ℤ) (k : ℕ) :
    w.H.dist (node w hdeg s i) (node w hdeg s (i + k)) ≤ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    refine (hconn.dist_triangle (v := node w hdeg s (i + k))).trans (Nat.add_le_add ih ?_)
    have h : w.H.Adj (node w hdeg s (i + k)) (node w hdeg s (i + (k + 1 : ℕ))) := by
      have e : i + ((k + 1 : ℕ) : ℤ) = (i + k) + 1 := by push_cast; ring
      unfold node
      rw [e, chart_succ]
      exact adj_nb w hdeg _ _
    exact (SimpleGraph.dist_eq_one_iff_adj.2 h).le

theorem dist_le_natAbs (s : Fin w.n) (i j : ℤ) :
    w.H.dist (node w hdeg s i) (node w hdeg s j) ≤ (i - j).natAbs := by
  rcases le_total i j with h | h
  · have := dist_node_le w hdeg hconn s i (i - j).natAbs
    rwa [show i + ((i - j).natAbs : ℤ) = j by omega] at this
  · have := dist_node_le w hdeg hconn s j (i - j).natAbs
    rwa [show j + ((i - j).natAbs : ℤ) = i by omega, SimpleGraph.dist_comm] at this

end ring

/-! ## 4. The algorithm on the ring, with its history as a natural number -/

/-- What an agent remembers.  `inl (h, x, b)`: it runs the line algorithm, `h` lists the pairs
(coordinate, label) of all earlier rounds, `x` is its coordinate, and `b` says that its last move was
backward.  `inr (k, b)`: it knows the whole ring and still has to go `k` steps. -/
abbrev Memo := (List (ℤ × ℕ) × ℤ × Bool) ⊕ (ℤ × Bool)

/-- The label that the history `h` records for the coordinate `j`. -/
noncomputable def labelOf (h : List (ℤ × ℕ)) (j : ℤ) : ℕ :=
  open Classical in if H : ∃ l, (j, l) ∈ h then H.choose else 0

/-- A labelling of the whole line with the labels of the history `h`. -/
noncomputable def lineOf (h : List (ℤ × ℕ)) : ℤ → ℕ :=
  extend (h.map Prod.fst).toFinset (labelOf h)

/-- The coordinate of a smallest label in the history. -/
def target (h : List (ℤ × ℕ)) : ℤ := ((h.argmin Prod.snd).getD (0, 0)).1

/-- The port that leads forward: `0` at the start; later it follows from the entry port `e` and the
direction `b` of the last move. -/
def fwdPort (b : Bool) : Option ℕ → ℕ
  | none => 0
  | some e => if b then e else 1 - e

/-- The port for the move `m ∈ {-1, 0, 1}`, when `q` leads forward. -/
def outPort (q : ℕ) (m : ℤ) : Option ℕ := if m = 0 then none else some (if m < 0 then 1 - q else q)

/-- The direction of the last move after the move `m`. -/
def dirAfter (b : Bool) (m : ℤ) : Bool := if m = 0 then b else decide (m < 0)

/-- One round of the walk of `k` steps along known nodes. -/
def goTo (k : ℤ) (b : Bool) (e : Option ℕ) : Memo × Option ℕ :=
  (.inr (k - k.sign, dirAfter b k.sign), outPort (fwdPort b e) k.sign)

open Classical in
/-- One round: on a label read before at another coordinate the agent turns to the node of the
smallest label; until then it makes the move of the line algorithm `X` on the labels it has read. -/
noncomputable def act (X : (ℤ → ℕ) → ℕ → ℤ) : Memo → NLView → Memo × Option ℕ
  | .inr (k, b), v => goTo k b v.entry
  | .inl (h, x, b), v =>
    if ∃ p ∈ h, p.2 = v.label ∧ p.1 ≠ x then goTo (target ((x, v.label) :: h) - x) b v.entry
    else
      let m := X (lineOf ((x, v.label) :: h)) (h.length + 1) - x
      (.inl ((x, v.label) :: h, x + m, dirAfter b m), outPort (fwdPort b v.entry) m)

/-- **The algorithm of [Bourreau2026Optimal] Corollary 1.2 on rings**, from the line algorithm `X`:
the memory is encoded into the natural-number states of the model. -/
noncomputable def ringAlgo (X : (ℤ → ℕ) → ℕ → ℤ) : NLAlgo where
  init := Encodable.encode (Sum.inl ([], 0, false) : Memo)
  step q v :=
    match Encodable.decode (α := Memo) q with
    | some st => (Encodable.encode (act X st v).1, (act X st v).2)
    | none => (q, none)

theorem ringAlgo_step (X : (ℤ → ℕ) → ℕ → ℤ) (st : Memo) (v : NLView) :
    (ringAlgo X).step (Encodable.encode st) v =
      (Encodable.encode (act X st v).1, (act X st v).2) := by
  simp only [ringAlgo, Encodable.encodek]

/-- The history before round `t` of a run with coordinates `p` on the labels `u`. -/
def hist (p : ℕ → ℤ) (u : ℤ → ℕ) : ℕ → List (ℤ × ℕ)
  | 0 => []
  | t + 1 => (p t, u (p t)) :: hist p u t

theorem hist_length (p : ℕ → ℤ) (u : ℤ → ℕ) (t : ℕ) : (hist p u t).length = t := by
  induction t with
  | zero => rfl
  | succ t ih => simp [hist, ih]

theorem mem_hist {p : ℕ → ℤ} {u : ℤ → ℕ} {t : ℕ} {x : ℤ × ℕ} :
    x ∈ hist p u t ↔ ∃ s < t, x = (p s, u (p s)) := by
  induction t with
  | zero => simp [hist]
  | succ t ih =>
    rw [hist, List.mem_cons, ih]
    constructor
    · rintro (h | ⟨s, hs, h⟩)
      · exact ⟨t, by omega, h⟩
      · exact ⟨s, by omega, h⟩
    · rintro ⟨s, hs, h⟩
      rcases Nat.lt_or_ge s t with h1 | h1
      · exact Or.inr ⟨s, h1, h⟩
      · obtain rfl : s = t := by omega
        exact Or.inl h

/-- The labelling rebuilt from the history is the labelling `u` on the visited nodes. -/
theorem lineOf_hist (p : ℕ → ℤ) (u : ℤ → ℕ) (t : ℕ) :
    lineOf (hist p u t) = extend ((Finset.range t).image p) u := by
  have hW : ((hist p u t).map Prod.fst).toFinset = (Finset.range t).image p := by
    ext j
    simp only [List.mem_toFinset, List.mem_map, mem_hist, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨_, ⟨s, hs, rfl⟩, rfl⟩; exact ⟨s, hs, rfl⟩
    · rintro ⟨s, hs, rfl⟩; exact ⟨_, ⟨s, hs, rfl⟩, rfl⟩
  unfold lineOf
  rw [hW]
  refine extend_congr fun j hj => ?_
  simp only [Finset.mem_image, Finset.mem_range] at hj
  obtain ⟨s, hs, rfl⟩ := hj
  have H : ∃ l, (p s, l) ∈ hist p u t := ⟨_, mem_hist.2 ⟨s, hs, rfl⟩⟩
  unfold labelOf
  rw [dite_eq_left H]
  obtain ⟨r, -, hr⟩ := mem_hist.1 H.choose_spec
  rw [Prod.mk.injEq] at hr
  rw [hr.2, ← hr.1]

/-- The target is a visited coordinate, and its label is smallest among the visited ones. -/
theorem target_hist (p : ℕ → ℤ) (u : ℤ → ℕ) (t : ℕ) :
    ∃ s ≤ t, target (hist p u (t + 1)) = p s ∧ ∀ r ≤ t, u (p s) ≤ u (p r) := by
  cases h : (hist p u (t + 1)).argmin Prod.snd with
  | none => rw [List.argmin_eq_none] at h; simp [hist] at h
  | some x =>
    obtain ⟨s, hs, rfl⟩ := mem_hist.1 (List.argmin_mem h)
    refine ⟨s, by omega, by simp [target, h], fun r hr => ?_⟩
    exact List.le_of_mem_argmin (f := Prod.snd) (mem_hist.2 ⟨r, by omega, rfl⟩) h

/-! ## 5. Runs on the ring -/

section runs

variable (w : GraphAgentInstance) (hdeg : ∀ v, w.G.degree v = 2)

/-- A move by the computed port is a step in the chart, and the forward port stays known. -/
theorem move_chart (s : Fin w.n) (x : ℤ) (b : Bool) (e : Option ℕ) (m : ℤ) (hm : |m| ≤ 1)
    (h : fwdPort b e = (chart w hdeg s x).2.val) :
    (nlMove w (node w hdeg s x) e (outPort (fwdPort b e) m)).1 = node w hdeg s (x + m) ∧
    fwdPort (dirAfter b m) (nlMove w (node w hdeg s x) e (outPort (fwdPort b e) m)).2 =
      (chart w hdeg s (x + m)).2.val := by
  have hmove : ∀ q : Fin 2, nlMove w (node w hdeg s x) e (some q.val) =
      (nb w hdeg (node w hdeg s x) q, some (back w hdeg (node w hdeg s x) q).val) := by
    intro q
    have hq : q.val < w.G.degree (node w hdeg s x) := by rw [hdeg]; exact q.isLt
    simp only [nlMove, dite_eq_left hq]
    rfl
  have hrev : ∀ q : Fin 2, 1 - q.val = q.rev.val := by decide
  rw [abs_le] at hm
  obtain rfl | rfl | rfl : m = 0 ∨ m = 1 ∨ m = -1 := by omega
  · simp [outPort, dirAfter, nlMove, h]
  · have e1 : outPort (fwdPort b e) 1 = some (chart w hdeg s x).2.val := by simp [outPort, h]
    rw [e1, hmove]
    unfold node
    rw [chart_succ, fwdPerm_apply]
    refine ⟨rfl, ?_⟩
    have e2 : dirAfter b 1 = false := by simp [dirAfter]
    rw [e2]
    exact hrev _
  · have e1 : outPort (fwdPort b e) (-1) = some (chart w hdeg s x).2.rev.val := by
      rw [← hrev, ← h]; simp [outPort]
    rw [e1, hmove]
    unfold node
    rw [← sub_eq_add_neg, chart_pred, fwdPerm_inv_apply]
    refine ⟨rfl, ?_⟩
    have e2 : dirAfter b (-1) = true := by simp [dirAfter]
    rw [e2]; rfl

variable (X : (ℤ → ℕ) → ℕ → ℤ)

/-- One round of the solo run, on configurations (node, entry port, state). -/
noncomputable def conf (c : Fin w.n × Option ℕ × ℕ) : Fin w.n × Option ℕ × ℕ :=
  let r := (ringAlgo X).step c.2.2 ⟨w.nodeLabel c.1, w.G.degree c.1, c.2.1⟩
  let m := nlMove w c.1 c.2.1 r.2
  (m.1, m.2, r.1)

theorem nlRun_add (s : Fin w.n) (t i : ℕ) :
    nlRun (ringAlgo X) w s (t + i) = (conf w X)^[i] (nlRun (ringAlgo X) w s t) := by
  induction i with
  | zero => rfl
  | succ i ih => rw [Function.iterate_succ_apply', ← ih]; rfl

theorem conf_encode (v : Fin w.n) (e : Option ℕ) (st : Memo) :
    conf w X (v, e, Encodable.encode st) =
      ((nlMove w v e (act X st ⟨w.nodeLabel v, w.G.degree v, e⟩).2).1,
        (nlMove w v e (act X st ⟨w.nodeLabel v, w.G.degree v, e⟩).2).2,
        Encodable.encode (act X st ⟨w.nodeLabel v, w.G.degree v, e⟩).1) := by
  simp only [conf, ringAlgo_step]

/-- The walk to a known coordinate arrives and stays. -/
theorem goTo_run (s : Fin w.n) (i : ℕ) : ∀ (e : Option ℕ) (b : Bool) (y k : ℤ),
    fwdPort b e = (chart w hdeg s y).2.val → k.natAbs ≤ i →
    ((conf w X)^[i] (node w hdeg s y, e, Encodable.encode (Sum.inr (k, b) : Memo))).1 =
      node w hdeg s (y + k) := by
  induction i with
  | zero =>
    intro e b y k _ hk
    obtain rfl : k = 0 := by omega
    simp
  | succ i ih =>
    intro e b y k h hk
    have hs : |k.sign| ≤ 1 ∧ (k - k.sign).natAbs ≤ i := by
      rcases lt_trichotomy k 0 with h0 | h0 | h0
      · rw [Int.sign_eq_neg_one_of_neg h0]; constructor
        · simp
        · omega
      · subst h0; simp
      · rw [Int.sign_eq_one_of_pos h0]; constructor
        · simp
        · omega
    obtain ⟨h1, h2⟩ := move_chart w hdeg s y b e k.sign hs.1 h
    rw [Function.iterate_succ_apply, conf_encode]
    simp only [act, goTo]
    rw [h1, ih _ _ _ _ h2 hs.2]
    congr 1; ring

section walk

variable {X} (hX : LineWalk X)
include hX

/-- **While no label is repeated, the run is the line run.**  If the labels `l` of a line agree with
the ring on the nodes visited before round `T`, the agent is up to round `T` where the line algorithm
puts it, and its state encodes its history. -/
theorem line_run (s : Fin w.n) {l : ℤ → ℕ} (hl : Function.Injective l) (T : ℕ)
    (h : ∀ r < T, w.nodeLabel (node w hdeg s (X l r)) = l (X l r)) : ∀ t ≤ T, ∃ e b,
      nlRun (ringAlgo X) w s t = (node w hdeg s (X l t), e, Encodable.encode
        (Sum.inl (hist (X l) (fun j => w.nodeLabel (node w hdeg s j)) t, X l t, b) : Memo)) ∧
      fwdPort b e = (chart w hdeg s (X l t)).2.val := by
  intro t
  induction t with
  | zero =>
    intro _
    refine ⟨none, false, ?_, ?_⟩
    · rw [hX.zero l hl, node_zero]; rfl
    · rw [hX.zero l hl]; simp [fwdPort, chart]
  | succ t ih =>
    intro ht
    obtain ⟨e, b, h1, h2⟩ := ih (by omega)
    set u : ℤ → ℕ := fun j => w.nodeLabel (node w hdeg s j) with hu
    have hno : ¬ ∃ p ∈ hist (X l) u t, p.2 = w.nodeLabel (node w hdeg s (X l t)) ∧
        p.1 ≠ X l t := by
      rintro ⟨p, hp, h3, h4⟩
      obtain ⟨r, hr, rfl⟩ := mem_hist.1 hp
      refine h4 (hl ?_)
      rw [← h r (by omega), ← h t (by omega)]
      exact h3
    have hW : Set.InjOn u ((Finset.range (t + 1)).image (X l) : Finset ℤ) := by
      intro x hx y hy hxy
      simp only [Finset.coe_image, Set.mem_image, Finset.coe_range, Set.mem_Iio] at hx hy
      obtain ⟨a, ha, rfl⟩ := hx
      obtain ⟨c, hc, rfl⟩ := hy
      refine hl ?_
      rw [← h a (by omega), ← h c (by omega)]
      exact hxy
    have hnext : X (lineOf (hist (X l) u (t + 1))) (t + 1) = X l (t + 1) := by
      rw [lineOf_hist]
      refine hX.causal l _ hl (extend_injective hW) t fun r hr => ?_
      rw [extend_of_mem (Finset.mem_image_of_mem _ (by simp; omega)), ← h r (by omega)]
    have hm := move_chart w hdeg s (X l t) b e (X l (t + 1) - X l t) (hX.step l hl t) h2
    have hstep : nlRun (ringAlgo X) w s (t + 1) = conf w X (nlRun (ringAlgo X) w s t) := rfl
    have hact : act X (Sum.inl (hist (X l) u t, X l t, b))
        ⟨w.nodeLabel (node w hdeg s (X l t)), w.G.degree (node w hdeg s (X l t)), e⟩ =
        (Sum.inl (hist (X l) u (t + 1), X l (t + 1), dirAfter b (X l (t + 1) - X l t)),
          outPort (fwdPort b e) (X l (t + 1) - X l t)) := by
      have hc : (X l t, w.nodeLabel (node w hdeg s (X l t))) :: hist (X l) u t =
        hist (X l) u (t + 1) := rfl
      simp only [act]
      rw [ite_eq_right hno, hc, hist_length, hnext, add_sub_cancel]
    rw [add_sub_cancel] at hm
    refine ⟨(nlMove w (node w hdeg s (X l t)) e
      (outPort (fwdPort b e) (X l (t + 1) - X l t))).2, dirAfter b (X l (t + 1) - X l t), ?_, hm.2⟩
    rw [hstep, h1, conf_encode, hact, ← hm.1]

variable (hconn : w.H.Connected)
include hconn

/-- **After a repeated label.**  If the agent reads in round `t0` a label for the second time at
another place, it has visited every node by then, and from round `2 t0` on it stands on the node `M`
of the smallest label. -/
theorem after_repeat (s M : Fin w.n) (hM : ∀ v, w.nodeLabel M ≤ w.nodeLabel v)
    {l : ℤ → ℕ} (hl : Function.Injective l) (t0 : ℕ)
    (h : ∀ r < t0, w.nodeLabel (node w hdeg s (X l r)) = l (X l r)) (r0 : ℕ) (hr0 : r0 < t0)
    (hrep : w.nodeLabel (node w hdeg s (X l r0)) = w.nodeLabel (node w hdeg s (X l t0)))
    (hne : X l r0 ≠ X l t0) :
    (∀ v, ∃ t ≤ t0, (nlRun (ringAlgo X) w s t).1 = v) ∧
      ∀ t, 2 * t0 ≤ t → (nlRun (ringAlgo X) w s t).1 = M := by
  have hstep := hX.step l hl
  have hrun := line_run w hdeg hX s hl t0 h
  have hn : 0 < w.n := s.pos
  -- the run has gone round the ring
  have hvis : ∀ v, ∃ t ≤ t0, node w hdeg s (X l t) = v := by
    intro v
    obtain ⟨j, hj⟩ := node_surjective w hdeg hconn s v
    obtain ⟨c, hc⟩ := (node_eq_iff w hdeg hconn s _ _).1 (w.nodeLabel.injective hrep)
    have hc0 : c ≠ 0 := by rintro rfl; apply hne; omega
    have hbig : (w.n : ℤ) ≤ |X l t0 - X l r0| := by
      rw [hc, abs_mul, Nat.abs_cast]
      exact le_mul_of_one_le_right (by omega) (Int.one_le_abs hc0)
    -- the representative of `j` just above the smaller end
    set lo := min (X l r0) (X l t0) with hlo
    have hmod0 := Int.emod_nonneg (j - lo) (show (w.n : ℤ) ≠ 0 by omega)
    have hmod1 := Int.emod_lt_of_pos (j - lo) (show (0 : ℤ) < w.n by omega)
    have hdiv := Int.emod_add_mul_ediv (j - lo) w.n
    obtain ⟨t, ht, hz⟩ := walk_between hstep r0 (t0 - r0) (lo + (j - lo) % w.n) (by
      rw [show r0 + (t0 - r0) = t0 by omega]
      rcases le_total (X l r0) (X l t0) with hle | hle
      · left; rw [abs_of_nonneg (by omega)] at hbig; omega
      · right; rw [abs_of_nonpos (by omega)] at hbig; omega)
    refine ⟨t, by omega, ?_⟩
    rw [hz, ← hj, node_eq_iff w hdeg hconn]
    exact ⟨(j - lo) / w.n, by omega⟩
  refine ⟨fun v => ?_, fun t ht => ?_⟩
  · obtain ⟨t, ht, hv⟩ := hvis v
    obtain ⟨e, b, h1, -⟩ := hrun t ht
    exact ⟨t, ht, by rw [h1]; exact hv⟩
  · obtain ⟨e, b, h1, h2⟩ := hrun t0 le_rfl
    obtain ⟨s2, hs2, htar, hmin⟩ :=
      target_hist (X l) (fun j => w.nodeLabel (node w hdeg s j)) t0
    have hMs : node w hdeg s (X l s2) = M := by
      obtain ⟨r, hr, hrM⟩ := hvis M
      have := hmin r hr
      simp only [hrM] at this
      exact w.nodeLabel.injective (le_antisymm this (hM _))
    set k := target (hist (X l) (fun j => w.nodeLabel (node w hdeg s j)) (t0 + 1)) - X l t0 with hk
    have hklen : k.natAbs ≤ t0 := by
      have := walk_lip hstep s2 (t0 - s2)
      rw [show s2 + (t0 - s2) = t0 by omega, abs_le] at this
      omega
    obtain ⟨i, rfl⟩ : ∃ i, t = t0 + (i + 1) := ⟨t - t0 - 1, by omega⟩
    have hsame : conf w X (nlRun (ringAlgo X) w s t0) =
        conf w X (node w hdeg s (X l t0), e, Encodable.encode (Sum.inr (k, b) : Memo)) := by
      rw [h1, conf_encode, conf_encode]
      have : act X (Sum.inl (hist (X l) (fun j => w.nodeLabel (node w hdeg s j)) t0, X l t0, b))
          ⟨w.nodeLabel (node w hdeg s (X l t0)), w.G.degree (node w hdeg s (X l t0)), e⟩ =
          act X (Sum.inr (k, b))
          ⟨w.nodeLabel (node w hdeg s (X l t0)), w.G.degree (node w hdeg s (X l t0)), e⟩ := by
        simp only [act]
        rw [ite_eq_left ⟨_, mem_hist.2 ⟨r0, hr0, rfl⟩, hrep, hne⟩]
        rfl
      rw [this]
    rw [nlRun_add, Function.iterate_succ_apply, hsame, ← Function.iterate_succ_apply,
      goTo_run w hdeg X s (i + 1) e b (X l t0) k h2 (by omega), ← hMs]
    congr 1; omega

end walk

variable {X} {C K : ℕ} (hX : LineExplore X K) (hconn : w.H.Connected)
include hdeg hX hconn

/-- **Within `K n + K` rounds a label is repeated**, so the agent has then visited every node and
from round `2 (K n + K)` on it stands on the node of the smallest label. -/
theorem solo (s M : Fin w.n) (hM : ∀ v, w.nodeLabel M ≤ w.nodeLabel v) :
    (∀ v, ∃ t ≤ K * w.n + K, (nlRun (ringAlgo X) w s t).1 = v) ∧
      ∀ t, 2 * (K * w.n + K) ≤ t → (nlRun (ringAlgo X) w s t).1 = M := by
  have hn : 0 < w.n := s.pos
  obtain ⟨l, hl, h | ⟨t0, ht0, h1, r0, hr0, h2, h3⟩⟩ :=
    segment_or_repeat hX.toLineWalk (fun j => w.nodeLabel (node w hdeg s j)) (K * w.n + K)
  · exfalso
    obtain ⟨t, ht, hfar⟩ := hX.explore l hl w.n
    have hz : ∃ z : ℤ, (z = w.n ∨ z = -w.n) ∧ ∃ r ≤ t, X l r = z := by
      have h0 := hX.zero l hl
      rcases le_total 0 (X l t) with hs | hs
      · rw [abs_of_nonneg hs] at hfar
        obtain ⟨r, hr, e⟩ := walk_between (hX.step l hl) 0 t w.n (by rw [zero_add]; omega)
        exact ⟨_, Or.inl rfl, r, by omega, e⟩
      · rw [abs_of_nonpos hs] at hfar
        obtain ⟨r, hr, e⟩ := walk_between (hX.step l hl) 0 t (-w.n) (by rw [zero_add]; omega)
        exact ⟨_, Or.inr rfl, r, by omega, e⟩
    obtain ⟨z, hz, r, hr, hrz⟩ := hz
    have e0 := h 0 (by omega)
    have e1 := h r (by omega)
    rw [hX.zero l hl] at e0
    rw [hrz] at e1
    have e2 : node w hdeg s 0 = node w hdeg s z := by
      rw [node_eq_iff w hdeg hconn]
      rcases hz with rfl | rfl <;> simp
    rw [← e2, e0] at e1
    have := hl e1
    omega
  · obtain ⟨h4, h5⟩ := after_repeat w hdeg hX.toLineWalk hconn s M hM hl t0 h1 r0 hr0 h2 h3
    refine ⟨fun v => ?_, fun t ht => h5 t (by omega)⟩
    obtain ⟨t, ht, hv⟩ := h4 v
    exact ⟨t, by omega, hv⟩

/-- **Small rings**: whatever the delay `τ`, two agents meet within `3 (K n + K)` rounds. -/
theorem meet_small (s s' : Fin w.n) (τ : ℕ) : ∃ t ≤ 3 * (K * w.n + K),
    (nlRun (ringAlgo X) w s t).1 = (nlRun (ringAlgo X) w s' (t - τ)).1 := by
  have : Nonempty (Fin w.n) := ⟨s⟩
  obtain ⟨M, hM⟩ := Finite.exists_min w.nodeLabel
  obtain ⟨h1, h2⟩ := solo w hdeg hX hconn s M hM
  obtain ⟨-, h2'⟩ := solo w hdeg hX hconn s' M hM
  rcases Nat.lt_or_ge (K * w.n + K) τ with hτ | hτ
  · obtain ⟨t, ht, hv⟩ := h1 s'
    refine ⟨t, by omega, ?_⟩
    rw [hv, show t - τ = 0 by omega]; rfl
  · exact ⟨3 * (K * w.n + K), le_rfl, by rw [h2 _ (by omega), h2' _ (by omega)]⟩

/-- **At most `min(n, q)`**: a meeting within `C q` rounds on the rings with `n > (2 C + 3) q`, and
`meet_small` on the others, give the bound `O(min(n, q))` on all rings. -/
theorem meet_min (s s' : Fin w.n) (τ q : ℕ)
    (far : (2 * C + 3) * q < w.n → ∃ t ≤ C * q,
      (nlRun (ringAlgo X) w s t).1 = (nlRun (ringAlgo X) w s' (t - τ)).1) :
    ∃ t ≤ (3 * K * (2 * C + 3) + 3 * K + C) * min w.n q + (3 * K * (2 * C + 3) + 3 * K + C),
      (nlRun (ringAlgo X) w s t).1 = (nlRun (ringAlgo X) w s' (t - τ)).1 := by
  by_cases hbig : (2 * C + 3) * q < w.n
  · obtain ⟨t, ht, h⟩ := far hbig
    refine ⟨t, ht.trans ?_, h⟩
    have hqn : q ≤ w.n := by nlinarith
    rw [min_eq_right hqn]
    exact (Nat.mul_le_mul_right q (Nat.le_add_left C _)).trans (Nat.le_add_right _ _)
  · obtain ⟨t, ht, h⟩ := meet_small w hdeg hX hconn s s' τ
    refine ⟨t, ht.trans ?_, h⟩
    have hnm : w.n ≤ (2 * C + 3) * min w.n q := by
      rcases min_choice w.n q with e | e <;> rw [e]
      · nlinarith
      · omega
    calc 3 * (K * w.n + K) = 3 * K * w.n + 3 * K := by ring
      _ ≤ 3 * K * ((2 * C + 3) * min w.n q) + 3 * K :=
        Nat.add_le_add_right (Nat.mul_le_mul_left _ hnm) _
      _ ≤ _ := by
        rw [← mul_assoc]
        exact Nat.add_le_add (Nat.mul_le_mul_right _ (by omega)) (by omega)

omit hX in
/-- **The explored segment**: if `2 T + d < n`, where `d` is the distance of the start nodes, the nodes
within distance `T` of the starts form a segment with distinct labels.  It is continued to a labelled
line `l`, on which the second start has the coordinate `δ`, and a meeting of the line runs on `l`
within `T` rounds is a meeting on the ring. -/
theorem meet_far (hW : LineWalk X) (s s' : Fin w.n) (τ T : ℕ) (hn' : 2 * T + w.H.dist s s' < w.n) :
    ∃ (l : ℤ → ℕ) (δ ε : ℤ), Function.Injective l ∧ (ε = 1 ∨ ε = -1) ∧
      (0 - δ).natAbs = w.H.dist s s' ∧ node w hdeg s δ = s' ∧
      (∀ i, min 0 δ - T ≤ i → i ≤ max 0 δ + T → l i = w.nodeLabel (node w hdeg s i)) ∧
      ∀ t ≤ T, linePos X l 0 1 t = linePos X l δ ε (t - τ) →
        (nlRun (ringAlgo X) w s t).1 = (nlRun (ringAlgo X) w s' (t - τ)).1 := by
  set d := w.H.dist s s' with hdd
  -- the second start in the coordinates of the first agent
  obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist s s'
  obtain ⟨δ, hδ, hs'⟩ := walk_node w hdeg s p 0 (node_zero w hdeg s)
  rw [hp, sub_zero, ← hdd] at hδ
  have hδd : (0 - δ).natAbs = d := by
    apply le_antisymm
    · rw [abs_le] at hδ; omega
    · have := dist_le_natAbs w hdeg hconn s 0 δ
      rwa [node_zero, hs'] at this
  obtain ⟨ε, hε, hshift⟩ := node_shift w hdeg hs'
  -- the labelled segment
  set u : ℤ → ℕ := fun i => w.nodeLabel (node w hdeg s i) with hu
  set W : Finset ℤ := Finset.Icc (min 0 δ - T) (max 0 δ + T) with hWd
  have hinj : Set.InjOn u W := by
    intro a ha b hb hab
    simp only [hWd, Finset.coe_Icc, Set.mem_Icc] at ha hb
    have hdvd := (node_eq_iff w hdeg hconn s a b).1 (w.nodeLabel.injective hab)
    have := Int.eq_zero_of_abs_lt_dvd hdvd (by rw [abs_lt]; constructor <;> omega)
    omega
  set l := extend W u with hl
  have hli : Function.Injective l := extend_injective hinj
  have hlW : ∀ i ∈ W, l i = u i := fun i hi => extend_of_mem hi
  -- both runs follow the line algorithm on `l`
  have hrun : ∀ (s1 : Fin w.n) (a η : ℤ), (a = 0 ∨ a = δ) → (η = 1 ∨ η = -1) →
      (∀ k, node w hdeg s1 k = node w hdeg s (a + η * k)) → ∀ t ≤ T,
      (nlRun (ringAlgo X) w s1 t).1 = node w hdeg s (linePos X l a η t) := by
    intro s1 a η ha hη hs1 t ht
    have hi : Function.Injective fun i => l (a + η * i) := by
      intro x y hxy
      have := hli hxy
      rcases hη with rfl | rfl <;> omega
    have hag : ∀ r < T, w.nodeLabel (node w hdeg s1 (X (fun i => l (a + η * i)) r)) =
        l (a + η * X (fun i => l (a + η * i)) r) := by
      intro r hr
      rw [hs1, hlW]
      have h1 := walk_lip (hW.step _ hi) 0 r
      rw [zero_add, hW.zero _ hi, sub_zero, abs_le] at h1
      rw [hWd, Finset.mem_Icc]
      rcases hη with rfl | rfl <;> rcases ha with rfl | rfl <;> constructor <;> omega
    obtain ⟨e, b, h1, -⟩ := line_run w hdeg hW s1 hi T hag t ht
    rw [h1]
    exact hs1 _
  refine ⟨l, δ, ε, hli, hε, hδd, hs', fun i h1 h2 => hlW i ?_, fun t htT hmeet => ?_⟩
  · rw [hWd, Finset.mem_Icc]; exact ⟨h1, h2⟩
  · rw [hrun s 0 1 (Or.inl rfl) (Or.inl rfl) (fun k => by rw [zero_add, one_mul]) t htT,
      hrun s' δ ε (Or.inr rfl) hε hshift (t - τ) (by omega), hmeet]

omit hX hconn in
/-- **Large rings**: if `n > (2 C + 3) d log* ℓ`, where `d ≥ 1` is the distance of the start nodes
and `ℓ` a label within distance `d` of one of them, the nodes visited in the first
`(C + 1) d log* ℓ` rounds form a segment with distinct labels, and the line result applies. -/
theorem meet_large (hL : LineRendezvous X C K) (hconn : w.H.Connected) (s s' v : Fin w.n) (τ : ℕ) (hd : 1 ≤ w.H.dist s s')
    (hv : w.H.dist s v ≤ w.H.dist s s' ∨ w.H.dist s' v ≤ w.H.dist s s')
    (hn : (2 * C + 3) * (w.H.dist s s' * logStar1 (w.nodeLabel v)) < w.n) :
    ∃ t ≤ C * (w.H.dist s s' * logStar1 (w.nodeLabel v)),
      (nlRun (ringAlgo X) w s t).1 = (nlRun (ringAlgo X) w s' (t - τ)).1 := by
  set d := w.H.dist s s' with hdd
  set q := d * logStar1 (w.nodeLabel v) with hq
  have hdq : d ≤ q := Nat.le_mul_of_pos_right _ (one_le_logStar1 _)
  have hn' : 2 * ((C + 1) * q) + d < w.n := by nlinarith
  obtain ⟨l, δ, ε, hli, hε, hδd, hs', hlW, hrun⟩ :=
    meet_far w hdeg hconn hL.toLineWalk s s' τ ((C + 1) * q) hn'
  -- the coordinate of `v`
  obtain ⟨j, hj, hjv⟩ : ∃ j, (|j - 0| ≤ |0 - δ| ∨ |j - δ| ≤ |0 - δ|) ∧ node w hdeg s j = v := by
    have habs : |0 - δ| = (d : ℤ) := by rw [Int.abs_eq_natAbs, hδd]
    rw [habs]
    rcases hv with hv | hv
    · obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist s v
      obtain ⟨j, hj, hjv⟩ := walk_node w hdeg s p 0 (node_zero w hdeg s)
      exact ⟨j, Or.inl (hj.trans (by rw [hp]; exact_mod_cast hv)), hjv⟩
    · obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist s' v
      obtain ⟨j, hj, hjv⟩ := walk_node w hdeg s p δ hs'
      exact ⟨j, Or.inr (hj.trans (by rw [hp]; exact_mod_cast hv)), hjv⟩
  have hjW : l j = w.nodeLabel v := by
    have hT : ((d : ℕ) : ℤ) ≤ ((C + 1) * q : ℕ) := by exact_mod_cast (by nlinarith : d ≤ (C + 1) * q)
    rw [← hjv]
    rcases hj with hj | hj <;> rw [abs_le] at hj <;>
      rcases abs_cases (0 - δ) with h | h <;> refine hlW j ?_ ?_ <;> omega
  obtain ⟨t, ht, hmeet⟩ := hL.meet l hli 0 δ 1 ε (Or.inl rfl) hε τ j hj
  rw [hδd, hjW] at ht
  exact ⟨t, ht, hrun t (by nlinarith) hmeet⟩

end runs

/-! ## 6. The bound on rings -/

/-- **Two agents**: it is enough that the two agents meet by round `T` when one of them, `i`, wakes in
round `0` and the other, `i'`, in round `τ`. -/
theorem meetsBy_of_pair {X : (ℤ → ℕ) → ℕ → ℤ} {w : GraphAgentInstance} (hteam : w.team = 2) (T : ℕ)
    (H : ∀ i i' : Fin w.team, (∀ k, k = i ∨ k = i') →
      startDistance w = w.H.dist (w.start i) (w.start i') → ∀ τ, ∃ t ≤ T,
        (nlRun (ringAlgo X) w (w.start i) t).1 = (nlRun (ringAlgo X) w (w.start i') (t - τ)).1) :
    NLMeetsBy (ringAlgo X) w T := by
  intro wake hwake
  obtain ⟨i, hi⟩ : ∃ i : Fin w.team, wake i = 0 := hwake
  obtain ⟨i', hi'⟩ : ∃ i' : Fin w.team, ∀ k, k = i ∨ k = i' := by
    refine ⟨⟨1 - i.val, by omega⟩, fun k => ?_⟩
    have h1 : k.val < w.team := k.isLt
    have h2 : i.val < w.team := i.isLt
    simp only [Fin.ext_iff]; omega
  have hsd : startDistance w = w.H.dist (w.start i) (w.start i') := by
    apply le_antisymm
    · refine Finset.sup_le fun x _ => ?_
      rcases hi' x.1 with h1 | h1 <;> rcases hi' x.2 with h2 | h2 <;> rw [h1, h2]
      · simp
      · exact (SimpleGraph.dist_comm).le
      · simp
    · exact Finset.le_sup (f := fun x : Fin w.team × Fin w.team =>
        w.H.dist (w.start x.1) (w.start x.2)) (Finset.mem_univ (i, i'))
  obtain ⟨t, ht, h⟩ := H i i' hi' hsd (wake i')
  have hall : ∀ k, nlPos (ringAlgo X) w wake t k = (nlRun (ringAlgo X) w (w.start i) t).1 := by
    intro k
    rcases hi' k with rfl | rfl
    · unfold nlPos; rw [hi, Nat.sub_zero]
    · exact h.symm
  exact ⟨t, ht, fun a b => (hall a).trans (hall b).symm⟩

/-- **[Bourreau2026Optimal] Corollary 1.2, p. 3 and section 5, p. 22, on rings, from the line
result.**  If `X` solves rendezvous on the labelled line, `ringAlgo X` meets on every ring, for all
port numbers, start nodes and delays, within `O(min(n, d log* σ_min))` rounds from the earlier
wake-up. -/
theorem ring_meets {X : (ℤ → ℕ) → ℕ → ℤ} {C K : ℕ} (hX : LineRendezvous X C K) :
    ∃ c : ℕ, ∀ w : NLWorld, NLMeetsBy (ringAlgo X) w.1
      (c * min w.1.n (startDistance w.1 * logStar1 (sigmaMin 1 w.1)) + c) := by
  refine ⟨3 * K * (2 * C + 3) + 3 * K + C, ?_⟩
  intro w'
  obtain ⟨w, hring, hteam, -⟩ := w'
  have hdeg : ∀ v, w.G.degree v = 2 := fun v =>
    (OrientedRing.H_degree_eq w v).symm.trans (hring.2 v)
  have hconn : w.H.Connected := hring.1
  refine meetsBy_of_pair hteam _ fun i i' hi' hsd τ => ?_
  -- a node with the label `σ_min`
  obtain ⟨v, i0, hv, hvl⟩ : ∃ v : Fin w.n, ∃ i0 : Fin w.team,
      w.H.dist (w.start i0) v ≤ 1 * startDistance w ∧ w.nodeLabel v = sigmaMin 1 w :=
    Nat.sInf_mem (s := {l | ∃ v : Fin w.n, ∃ i : Fin w.team,
      w.H.dist (w.start i) v ≤ 1 * startDistance w ∧ w.nodeLabel v = l})
      ⟨_, w.start i, i, by simp, rfl⟩
  rw [one_mul, hsd] at hv
  rw [← hvl, hsd]
  by_cases hd0 : w.H.dist (w.start i) (w.start i') = 0
  · refine ⟨0, Nat.zero_le _, ?_⟩
    rw [Nat.zero_sub]
    exact (hconn.preconnected _ _).dist_eq_zero_iff.1 hd0
  exact meet_min w hdeg hX.toLineExplore hconn _ _ τ _ fun hbig =>
    meet_large w hdeg hX hconn (w.start i) (w.start i') v τ
      (by omega) (by rcases hi' i0 with rfl | rfl; exacts [Or.inl hv, Or.inr hv]) hbig

/-- **The ring reduction for a bound in the start labels.**  Let `X` be a walk on the labelled line
that explores, and let two agents that start at distance `D ≥ 1` meet within `C β(D, ℓ)` rounds of the
earlier wake-up, where `ℓ` is the larger label of the two START nodes and `β(D, ℓ) ≥ D`.  Then
`ringAlgo X` meets on every ring, for all port numbers, start nodes and delays, within
`O(min(n, β(d, σ_max)))` rounds. -/
theorem ring_meets_by {X : (ℤ → ℕ) → ℕ → ℤ} {C K : ℕ} (β : ℕ → ℕ → ℕ)
    (hβ : ∀ D m, 1 ≤ D → D ≤ β D m) (hX : LineExplore X K)
    (meet : ∀ l, Function.Injective l → ∀ a b ε ε' : ℤ, (ε = 1 ∨ ε = -1) → (ε' = 1 ∨ ε' = -1) →
      ∀ τ : ℕ, ∃ t ≤ C * β (a - b).natAbs (max (l a) (l b)),
        linePos X l a ε t = linePos X l b ε' (t - τ)) :
    ∃ c : ℕ, ∀ w : NLWorld, NLMeetsBy (ringAlgo X) w.1
      (c * min w.1.n (β (startDistance w.1) (sigmaMax w.1)) + c) := by
  refine ⟨3 * K * (2 * C + 3) + 3 * K + C, ?_⟩
  intro w'
  obtain ⟨w, hring, hteam, -⟩ := w'
  have hdeg : ∀ v, w.G.degree v = 2 := fun v =>
    (OrientedRing.H_degree_eq w v).symm.trans (hring.2 v)
  have hconn : w.H.Connected := hring.1
  refine meetsBy_of_pair hteam _ fun i i' hi' hsd τ => ?_
  have hσ : sigmaMax w = max (w.nodeLabel (w.start i)) (w.nodeLabel (w.start i')) := by
    apply le_antisymm
    · refine Finset.sup_le fun k _ => ?_
      rcases hi' k with rfl | rfl
      · exact le_max_left _ _
      · exact le_max_right _ _
    · exact max_le (nodeLabel_start_le_sigmaMax w i) (nodeLabel_start_le_sigmaMax w i')
  rw [hσ, hsd]
  by_cases hd0 : w.H.dist (w.start i) (w.start i') = 0
  · refine ⟨0, Nat.zero_le _, ?_⟩
    rw [Nat.zero_sub]
    exact (hconn.preconnected _ _).dist_eq_zero_iff.1 hd0
  refine meet_min w hdeg hX hconn _ _ τ _ fun hbig => ?_
  have hdq := hβ _ (max (w.nodeLabel (w.start i)) (w.nodeLabel (w.start i')))
    (Nat.one_le_iff_ne_zero.2 hd0)
  obtain ⟨l, δ, ε, hli, hε, hδd, hs', hlW, hrun⟩ := meet_far w hdeg hconn hX.toLineWalk
    (w.start i) (w.start i') τ
    (C * β (w.H.dist (w.start i) (w.start i')) (max (w.nodeLabel (w.start i)) (w.nodeLabel (w.start i'))))
    (by nlinarith)
  obtain ⟨t, ht, hmeet⟩ := meet l hli 0 δ 1 ε (Or.inl rfl) hε τ
  rw [hδd, hlW 0 (by omega) (by omega), hlW δ (by omega) (by omega), node_zero, hs'] at ht
  exact ⟨t, ht, hrun t ht hmeet⟩

end MobilityMatters.Survey.Rendezvous.NodeLabels.RingReduction
