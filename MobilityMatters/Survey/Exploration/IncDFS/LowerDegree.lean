module

public import MobilityMatters.Survey.Exploration.IncDFS.Lower
public import MobilityMatters.Assemble.GraphAgents.Idle

@[expose] public section

/-!
# `Ω(D log Δ)` bits for every degree `Δ ≥ 3` ([Fraigniaud2005Automaton] Thm 4, Cor. 5)

Follow-up of hub task 237.  `IncDFS/Lower.lean` proves the row
`obligation_lb_Fraigniaud2005Automaton_perpetual_0` on the cubic cube-connected cycles, where
`log₂ Δ = 1`.  This file proves the bound for **every** maximum degree `Δ ≥ 3`, with one constant,
over the generated model `model_perpetual`.

## The trap graphs: lamplighter graphs

For `b = k + 2 ≥ 2` and `q = r + 3 ≥ 3` the nodes are `(x, i)`, `x : ℤ_q → ℤ_b`, `i : ℤ_q`
(`n = q · b^q`), with `Δ = b + 1 = k + 3` ports (a Cayley graph of the wreath product `ℤ_b ≀ ℤ_q`):

* port `0`: `i ↦ i + 1`; port `1`: `i ↦ i - 1`;
* port `p ∈ [2, b]`: `x ↦ x + (p - 1) · e_i` (change the lamp at `i`).

The reverse port `rp` is the same at every node, so every node shows the same view (degree `Δ`,
arrival map `rp`, empty board, the team), and the run of a silent program from a team of clones
has an instance-independent (state, light) sequence `UD` (`run_UD`) and moves by fixed actions
(`run_posD`).  A move adds a vector depending only on the action and on `i`
(`sg_eq`), so if the actions are periodic from `a` with period `L` the walk is periodic from `a`
with period `b q L` (`add_period`, `trapD`): a repeated (state, light) traps the robot in
`a + bqL + 1 < n` nodes of a large graph (`no_repD`, `U_injD`).  Up to the first coverage the
robot then carries `n` distinct memories, so `q log₂ b ≤ bits` (`bitsD_ge`).  The diameter is
between `q` (`diam_geD`, the number of lit lamps changes by at most one per edge) and `3q`
(`diamD`), and `log₂ (b + 1) ≤ 2 log₂ b`, so `D · log₂ Δ ≤ 6 · bits + 6`.

## Table

| Source | Lean | Status |
|---|---|---|
| [Fraigniaud2005Automaton] Thm 4 / Cor. 5 (`Ω(D log d)` bits for every `d ≥ 3` and every `D`, journal version p. 4, pp. 10-11) | `lb_perpetual_each_degree` | PROVED (over `model_perpetual`; the bound holds on lamplighter graphs of degree exactly `Δ`, not on the source's trap graphs) |
| sanity: some algorithm solves an admitted instance | `perpetual_some_solver` | PROVED |
| sanity: not every algorithm does | `perpetual_not_every` | PROVED |

The bound is the source's for every degree and arbitrarily large diameter, with the constant `6`
for all `Δ`; as in `IncDFS/Lower.lean` the memory is counted until the first coverage (the
model's `bits`), and the source's trap graphs (multigraphs with padding edges) are replaced by
simple lamplighter graphs.
-/

namespace MobilityMatters.Survey.Exploration.IncDFS.LowerDegree

open MobilityMatters.Common
open MobilityMatters.Formalization
open MobilityMatters.Graphs
open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Assemble.GraphAgents.Compose
open MobilityMatters.Survey.Exploration.Models
open MobilityMatters.Schedule
open MobilityMatters.Problems
open MobilityMatters.Survey.Exploration.IncDFS.Lower
open Function

/-! ## The lamplighter graphs -/

/-- The nodes: lamps `ℤ_q → ℤ_b` and a position `ℤ_q`, `b = k + 2`, `q = r + 3`. -/
abbrev Nd (k r : ℕ) : Type := (ZMod (r + 3) → ZMod (k + 2)) × ZMod (r + 3)

variable {k r : ℕ}

/-- The move of a port on the position. -/
def mv (r : ℕ) (p : Fin (k + 3)) : ZMod (r + 3) :=
  if p.val = 0 then 1 else if p.val = 1 then -1 else 0

/-- The change of a port on the lamp at the position. -/
def lv (k : ℕ) (p : Fin (k + 3)) : ZMod (k + 2) :=
  if p.val < 2 then 0 else ((p.val - 1 : ℕ) : ZMod (k + 2))

/-- The neighbour through a port. -/
def nb (z : Nd k r) (p : Fin (k + 3)) : Nd k r :=
  (z.1 + Pi.single z.2 (lv k p), z.2 + mv r p)

/-- The reverse port, the same at every node. -/
def rp (p : Fin (k + 3)) : Fin (k + 3) :=
  if h0 : p.val = 0 then ⟨1, by omega⟩ else if h1 : p.val = 1 then ⟨0, by omega⟩
  else ⟨k + 4 - p.val, by have := p.isLt; omega⟩

/-- A nonzero natural `a` below `n` casts to a nonzero element of `ZMod n`. The hypotheses `0 < a` and `a < n` rule out the two ways a cast can vanish: `a = 0` and `n ∣ a`. -/
theorem castne (n a : ℕ) (h0 : 0 < a) (h : a < n) : ((a : ℕ) : ZMod n) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  intro hd
  exact absurd (Nat.le_of_dvd h0 hd) (by omega)

/-- In `ZMod (r + 3)` the element `1` is nonzero, since `1 < r + 3` and `1 ≠ 0`. -/
theorem one_ne_zeroZ : (1 : ZMod (r + 3)) ≠ 0 := by
  simpa using castne (r + 3) 1 (by omega) (by omega)

/-- In `ZMod (r + 3)` the element `1` differs from `-1`: otherwise `2` would cast to `0`, but `0 < 2 < r + 3`. The modulus is at least `3`, so `1` and `-1` are distinct. -/
theorem one_ne_negZ : (1 : ZMod (r + 3)) ≠ -1 := by
  intro h
  have h2 : ((2 : ℕ) : ZMod (r + 3)) = 0 := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, Nat.cast_add, Nat.cast_one]
    nth_rewrite 2 [h]
    exact add_neg_cancel 1
  exact castne (r + 3) 2 (by omega) (by omega) h2

/-- The reverse port `rp p` moves the position by the negation of `mv r p`. Ports `0` and `1` swap, giving `1` and `-1`; a lamp port (value at least `2`) and its reverse both have position move `0`. -/
theorem mv_rp (p : Fin (k + 3)) : mv r (rp p) = - mv r p := by
  unfold mv rp
  by_cases h0 : p.val = 0
  · simp [h0]
  · by_cases h1 : p.val = 1
    · simp [h1]
    · simp only [h0, h1, ite_false]
      have e0 : (k + 4 - p.val) ≠ 0 := by have := p.isLt; omega
      have e1 : (k + 4 - p.val) ≠ 1 := by have := p.isLt; omega
      simp [e0, e1]

/-- For a lamp port `p`, whose value is neither `0` nor `1`, the reverse port `rp p` is the port with value `k + 4 - p.val`. This is the lamp-port involution: it sends the lamp change `p.val - 1` to its negation. -/
theorem rp_big (p : Fin (k + 3)) (h0 : p.val ≠ 0) (h1 : p.val ≠ 1) :
    rp p = ⟨k + 4 - p.val, by have := p.isLt; omega⟩ := by
  unfold rp; simp [h0, h1]

/-- The reverse port `rp p` changes the lamp at the current position by the negation of `lv k p`. Ports `0` and `1` change no lamp, and for a lamp port the two changes sum to `k + 2`, which is `0` in `ZMod (k + 2)`. -/
theorem lv_rp (p : Fin (k + 3)) : lv k (rp p) = - lv k p := by
  by_cases h0 : p.val = 0
  · unfold lv rp; simp [h0]
  · by_cases h1 : p.val = 1
    · unfold lv rp; simp [h1]
    · have hp := p.isLt
      rw [rp_big p h0 h1]
      unfold lv
      simp only [show ¬ p.val < 2 by omega, show ¬ (k + 4 - p.val) < 2 by omega,
        ite_false]
      rw [eq_neg_iff_add_eq_zero, ← Nat.cast_add,
        show k + 4 - p.val - 1 + (p.val - 1) = k + 2 by omega]
      exact ZMod.natCast_self _

/-- Traversing the reverse port from the neighbour returns to the start: `nb (nb z p) (rp p) = z`. The lamp change is negated by `lv_rp` at the unchanged position, and the position move is negated by `mv_rp`. -/
theorem nb_rp (z : Nd k r) (p : Fin (k + 3)) : nb (nb z p) (rp p) = z := by
  unfold nb
  refine Prod.ext ?_ ?_
  · simp only
    by_cases h : p.val < 2
    · have h1 : lv k p = 0 := by unfold lv; simp [h]
      rw [lv_rp, h1, neg_zero, Pi.single_zero, Pi.single_zero, add_zero, add_zero]
    · have h1 : mv r p = 0 := by
        unfold mv; simp [show p.val ≠ 0 by omega, show p.val ≠ 1 by omega]
      rw [h1, add_zero, lv_rp, Pi.single_neg, add_assoc, add_neg_cancel, add_zero]
  · simp only
    rw [mv_rp, add_neg_cancel_right]

/-- If two ports from the same node `z` lead to the same neighbour, then the ports have the same lamp change and the same position move: `lv k p = lv k q` and `mv r p = mv r q`. The position component gives the second equality, and evaluating the lamp component at `z.2` gives the first. -/
theorem nb_eq (z : Nd k r) (p q : Fin (k + 3)) (h : nb z p = nb z q) :
    lv k p = lv k q ∧ mv r p = mv r q := by
  have hs := congrArg Prod.snd h
  have hf := congrFun (congrArg Prod.fst h) z.2
  simp only [nb, Pi.add_apply, Pi.single_eq_same] at hs hf
  exact ⟨add_left_cancel hf, add_left_cancel hs⟩

/-- Two ports with the same lamp change `lv` and the same position move `mv` are equal. Ports `0` and `1` are distinguished by `mv` (`1` versus `-1`), a lamp port is distinguished from ports `0` and `1` by `lv` (nonzero versus `0`), and two lamp ports are distinguished by the values `p.val - 1` and `q.val - 1` in `ZMod (k + 2)`. -/
theorem port_eq (p q : Fin (k + 3)) (hl : lv k p = lv k q) (hm : mv r p = mv r q) : p = q := by
  have hp := p.isLt
  have hq := q.isLt
  unfold lv at hl
  unfold mv at hm
  apply Fin.ext
  by_cases h1 : p.val < 2 <;> by_cases h2 : q.val < 2
  · by_contra hne
    have : (p.val = 0 ∧ q.val = 1) ∨ (p.val = 1 ∧ q.val = 0) := by omega
    rcases this with ⟨a, b⟩ | ⟨a, b⟩
    · simp [a, b] at hm; exact one_ne_negZ hm
    · simp [a, b] at hm; exact one_ne_negZ hm.symm
  · simp only [h1, h2, ite_true, ite_false] at hl
    exact absurd hl.symm (castne (k + 2) (q.val - 1) (by omega) (by omega))
  · simp only [h1, h2, ite_true, ite_false] at hl
    exact absurd hl (castne (k + 2) (p.val - 1) (by omega) (by omega))
  · simp only [h1, h2, ite_false] at hl
    have := congrArg ZMod.val hl
    rw [ZMod.val_cast_of_lt (by omega), ZMod.val_cast_of_lt (by omega)] at this
    omega

/-- No port has both `lv k p = 0` and `mv r p = 0`. Ports `0` and `1` move the position by `1` and `-1`, both nonzero in `ZMod (r + 3)`; a lamp port does not move the position but has nonzero lamp change `p.val - 1` in `ZMod (k + 2)`. -/
theorem port_ne (p : Fin (k + 3)) (hl : lv k p = 0) (hm : mv r p = 0) : False := by
  have hp := p.isLt
  unfold lv at hl
  unfold mv at hm
  by_cases h1 : p.val < 2
  · by_cases h0 : p.val = 0
    · simp [h0] at hm; exact one_ne_zeroZ hm
    · simp [show p.val = 1 by omega] at hm; exact one_ne_zeroZ hm
  · simp only [h1, ite_false] at hl
    exact castne (k + 2) (p.val - 1) (by omega) (by omega) hl

/-- Every port leads away from the current node: `nb z p ≠ z`. Equality of the neighbour with `z` would force both `lv k p = 0` and `mv r p = 0`, contradicting `port_ne`. -/
theorem nb_ne (z : Nd k r) (p : Fin (k + 3)) : nb z p ≠ z := by
  intro h
  have hs := congrArg Prod.snd h
  have hf := congrFun (congrArg Prod.fst h) z.2
  simp only [nb, Pi.add_apply, Pi.single_eq_same] at hs hf
  exact port_ne (r := r) p (by simpa using hf) (by simpa using hs)

/-- Distinct ports from the same node `z` lead to distinct neighbours: if `p ≠ q` then `nb z p ≠ nb z q`. Equal neighbours would give equal `lv` and `mv` by `nb_eq`, hence `p = q` by `port_eq`. -/
theorem nb_inj (z : Nd k r) (p q : Fin (k + 3)) (hpq : p ≠ q) : nb z p ≠ nb z q := by
  intro h
  obtain ⟨hl, hm⟩ := nb_eq z p q h
  exact hpq (port_eq p q hl hm)

/-! ## Walks -/

variable (k r) in
/-- The graph on the nodes. -/
def HD : SimpleGraph (Nd k r) where
  Adj z z' := ∃ p, nb z p = z'
  symm := ⟨fun z z' h => by obtain ⟨p, hp⟩ := h; exact ⟨rp p, by rw [← hp]; exact nb_rp z p⟩⟩
  loopless := ⟨fun z h => by obtain ⟨p, hp⟩ := h; exact nb_ne z p hp⟩

/-- A walk of length at most `l`. -/
def RLD (z z' : Nd k r) (l : ℕ) : Prop := ∃ w : (HD k r).Walk z z', w.length ≤ l

/-- The empty walk at `z` has length `0`, so `z` reaches itself within any bound `l`: `RLD z z l` holds for every `l`. -/
theorem RLD_refl (z : Nd k r) (l : ℕ) : RLD z z l := ⟨.nil, Nat.zero_le _⟩

/-- Concatenation of walks. From `h1 : RLD a b l` and `h2 : RLD b c l'`, appending the two walks gives a walk from `a` to `c` whose length is the sum of the two lengths, hence at most `l + l'`. -/
theorem RLD_trans {a b c : Nd k r} {l l' : ℕ} (h1 : RLD a b l) (h2 : RLD b c l') :
    RLD a c (l + l') := by
  obtain ⟨p, hp⟩ := h1; obtain ⟨q, hq⟩ := h2
  exact ⟨p.append q, by rw [SimpleGraph.Walk.length_append]; omega⟩

/-- Weakening a walk bound. If `h : RLD a b l` and `hl : l ≤ l'`, the same walk from `a` to `b` witnesses `RLD a b l'` with the larger bound `l'`. -/
theorem RLD_mono {a b : Nd k r} {l l' : ℕ} (h : RLD a b l) (hl : l ≤ l') : RLD a b l' := by
  obtain ⟨p, hp⟩ := h; exact ⟨p, hp.trans hl⟩

/-- A single port step is a walk of length `1`: from `z`, port `p` leads to the neighbour `nb z p`, so `RLD z (nb z p) 1`. -/
theorem RLD_port (z : Nd k r) (p : Fin (k + 3)) : RLD z (nb z p) 1 :=
  ⟨SimpleGraph.Walk.cons (⟨p, rfl⟩ : (HD k r).Adj z (nb z p)) .nil, le_rfl⟩

/-- Port `0` moves only the position, by `+1`, and leaves the lamp configuration `x` unchanged. Hence `(x, i)` reaches `(x, i + 1)` in one step. -/
theorem RLD_fwd (x : ZMod (r + 3) → ZMod (k + 2)) (i : ZMod (r + 3)) :
    RLD (x, i) (x, i + 1) 1 := by
  have : nb (x, i) (⟨0, by omega⟩ : Fin (k + 3)) = (x, i + 1) := by
    simp [nb, lv, mv]
  rw [← this]; exact RLD_port _ _

/-- Iterating `RLD_fwd`: from `(x, i)`, `n` forward steps along port `0` reach `(x, i + (n : ZMod (r + 3)))` in at most `n` steps, with the lamp configuration `x` unchanged throughout. -/
theorem RLD_fwdn (x : ZMod (r + 3) → ZMod (k + 2)) (i : ZMod (r + 3)) :
    ∀ n : ℕ, RLD (x, i) (x, i + (n : ZMod (r + 3))) n := by
  intro n
  induction n with
  | zero => simpa using RLD_refl (x, i) 0
  | succ n ih =>
    have e : i + ((n + 1 : ℕ) : ZMod (r + 3)) = i + (n : ZMod (r + 3)) + 1 := by
      push_cast; ring
    rw [e]
    exact RLD_trans ih (RLD_fwd x _)

/-- One lamp-port step changes only the lamp at the current position `i`, leaving the position unchanged. Hence `(x, i)` reaches `(update x i c, i)`, the configuration with lamp `i` set to `c`, in at most one step (zero steps if `c = x i` already). -/
theorem RLD_set (x : ZMod (r + 3) → ZMod (k + 2)) (i : ZMod (r + 3)) (c : ZMod (k + 2)) :
    RLD (x, i) (update x i c, i) 1 := by
  by_cases hc : c = x i
  · rw [hc, update_eq_self]; exact RLD_mono (RLD_refl _ _) (Nat.zero_le _)
  · set d := c - x i with hd
    have hd0 : d ≠ 0 := by rw [hd]; exact sub_ne_zero.2 hc
    have hv0 : d.val ≠ 0 := fun h => hd0 ((ZMod.val_eq_zero d).1 h)
    have hvl : d.val < k + 2 := ZMod.val_lt d
    have hl : lv k (⟨d.val + 1, by omega⟩ : Fin (k + 3)) = d := by
      unfold lv
      simp only [show ¬ d.val + 1 < 2 by omega, ite_false, Nat.add_sub_cancel]
      exact ZMod.natCast_zmod_val d
    have hm : mv r (⟨d.val + 1, by omega⟩ : Fin (k + 3)) = 0 := by
      unfold mv
      simp [hd0]
    have : nb (x, i) (⟨d.val + 1, by omega⟩ : Fin (k + 3)) = (update x i c, i) := by
      unfold nb
      rw [hl, hm, add_zero]
      refine Prod.ext ?_ rfl
      funext j
      by_cases hj : j = i
      · subst hj; simp [hd]
      · simp [hj]
    rw [← this]; exact RLD_port _ _

/-- Sweep the cycle from `s`, setting the lamps to `y`. -/
theorem RLD_sweep (x y : ZMod (r + 3) → ZMod (k + 2)) (s : ZMod (r + 3)) :
    ∀ n, n ≤ r + 3 → RLD (x, s)
      (fun j => if (j - s).val < n then y j else x j, s + (n : ZMod (r + 3))) (2 * n) := by
  intro n
  induction n with
  | zero =>
    intro _
    have : (fun j : ZMod (r + 3) => if (j - s).val < 0 then y j else x j) = x := by
      funext j; simp
    rw [this]; simpa using RLD_refl (x, s) 0
  | succ n ih =>
    intro hn
    set g : ZMod (r + 3) → ZMod (k + 2) := fun j => if (j - s).val < n then y j else x j
    set g' : ZMod (r + 3) → ZMod (k + 2) := fun j => if (j - s).val < n + 1 then y j else x j
    have hval : ((n : ℕ) : ZMod (r + 3)).val = n := ZMod.val_cast_of_lt (by omega)
    have hupd : update g (s + (n : ZMod (r + 3))) (y (s + (n : ZMod (r + 3)))) = g' := by
      funext j
      by_cases hj : j = s + (n : ZMod (r + 3))
      · subst hj
        simp only [update_self, g', add_sub_cancel_left, hval, show n < n + 1 by omega, ite_true]
      · rw [update_of_ne hj]
        have hne : (j - s).val ≠ n := by
          intro h
          apply hj
          have : j - s = (n : ZMod (r + 3)) := by
            rw [← h, ZMod.natCast_zmod_val]
          rw [← this]; ring
        simp only [g, g']
        by_cases h1 : (j - s).val < n
        · simp [h1, show (j - s).val < n + 1 by omega]
        · simp [h1, show ¬ (j - s).val < n + 1 by omega]
    have h2 := RLD_set g (s + (n : ZMod (r + 3))) (y (s + (n : ZMod (r + 3))))
    rw [hupd] at h2
    have h3 := RLD_fwd g' (s + (n : ZMod (r + 3)))
    have e : s + ((n + 1 : ℕ) : ZMod (r + 3)) = s + (n : ZMod (r + 3)) + 1 := by
      push_cast; ring
    rw [e]
    exact RLD_mono (RLD_trans (RLD_trans (ih (by omega)) h2) h3) (by omega)

/-- **Any two nodes are at most `3q` apart.** -/
theorem walk_leD (a b : Nd k r) : RLD a b (3 * (r + 3)) := by
  obtain ⟨x, i⟩ := a
  obtain ⟨y, j⟩ := b
  have h1 := RLD_sweep x y i (r + 3) le_rfl
  have e1 : (fun t : ZMod (r + 3) => if (t - i).val < r + 3 then y t else x t) = y := by
    funext t; simp [ZMod.val_lt]
  have e2 : i + ((r + 3 : ℕ) : ZMod (r + 3)) = i := by rw [ZMod.natCast_self, add_zero]
  rw [e1, e2] at h1
  have h2 := RLD_fwdn y i (j - i).val
  rw [ZMod.natCast_zmod_val, add_sub_cancel] at h2
  have h3 : (j - i).val < r + 3 := ZMod.val_lt _
  exact RLD_mono (RLD_trans h1 h2) (by omega)

/-! ## The instance -/

/-- The number of nodes of the lamplighter graph: the lamp configuration `ZMod (r + 3) → ZMod (k + 2)` has `(k + 2) ^ (r + 3)` possibilities and the position contributes a factor `r + 3`, giving `Fintype.card (Nd k r) = (k + 2) ^ (r + 3) * (r + 3)`. -/
theorem card_nd (k r : ℕ) : Fintype.card (Nd k r) = (k + 2) ^ (r + 3) * (r + 3) := by
  simp [Fintype.card_prod, ZMod.card]

variable (k r) in
/-- The nodes as `Fin n`. -/
noncomputable def eqvD : Nd k r ≃ Fin (Fintype.card (Nd k r)) := Fintype.equivFin _

/-- The lamplighter graph has at least one node: by `card_nd` its cardinality is `(k + 2) ^ (r + 3) * (r + 3)`, a product of positive factors, so `0 < Fintype.card (Nd k r)`. -/
theorem card_posD (k r : ℕ) : 0 < Fintype.card (Nd k r) := by
  rw [card_nd]; positivity

variable (k r) in
/-- The port graph. -/
noncomputable def pgD : PortGraph (Fin (Fintype.card (Nd k r))) (k + 3) where
  degree := fun _ => k + 3
  degree_le := fun _ => le_rfl
  nbr := fun v p => eqvD k r (nb ((eqvD k r).symm v) p)
  nbr_inj := fun v p q _ _ hpq h => nb_inj _ p q hpq ((eqvD k r).injective h)
  rev := fun _ p => rp p
  rev_valid := fun _ p _ => (rp p).isLt
  rev_spec := fun v p _ => by simp [nb_rp]

variable (k r) in
/-- The graph. -/
noncomputable def hD : SimpleGraph (Fin (Fintype.card (Nd k r))) :=
  SimpleGraph.comap (eqvD k r).symm (HD k r)

/-- Adjacency in `hD k r` (the graph transported to `Fin (Fintype.card (Nd k r))` by `eqvD`) agrees with the port graph `pgD k r`: `v` is adjacent to `w` exactly when some port `p` with `p.val < (pgD k r).degree v` (i.e. `p.val < k + 3`) satisfies `(pgD k r).nbr v p = w`. -/
theorem compatD (v w : Fin (Fintype.card (Nd k r))) :
    (hD k r).Adj v w ↔ ∃ p : Fin (k + 3), p.val < (pgD k r).degree v ∧ (pgD k r).nbr v p = w := by
  show (∃ p, nb ((eqvD k r).symm v) p = (eqvD k r).symm w) ↔ _
  constructor
  · rintro ⟨p, hp⟩
    exact ⟨p, p.isLt, by show eqvD k r _ = w; rw [hp]; simp⟩
  · rintro ⟨p, -, hp⟩
    exact ⟨p, by rw [← hp]; show _ = (eqvD k r).symm (eqvD k r _); simp⟩

variable (k r) in
/-- The graph homomorphism from the nodes. -/
noncomputable def homD : HD k r →g hD k r where
  toFun := eqvD k r
  map_rel' := by
    intro a b h
    show (HD k r).Adj ((eqvD k r).symm (eqvD k r a)) ((eqvD k r).symm (eqvD k r b))
    simpa using h

/-- Transporting `walk_leD` across the equivalence `eqvD` and the homomorphism `homD`: any two nodes `u v : Fin (Fintype.card (Nd k r))` are joined in `hD k r` by a walk of length at most `3 * (r + 3)`. -/
theorem walkD (u v : Fin (Fintype.card (Nd k r))) :
    ∃ p : (hD k r).Walk u v, p.length ≤ 3 * (r + 3) := by
  obtain ⟨q, hq⟩ := walk_leD ((eqvD k r).symm u) ((eqvD k r).symm v)
  refine ⟨(q.map (homD k r)).copy (by simp [homD]) (by simp [homD]), ?_⟩
  rw [SimpleGraph.Walk.length_copy, SimpleGraph.Walk.length_map]; exact hq

/-- The transported graph `hD k r` is connected: it is nonempty by `card_posD`, and `walkD` supplies a walk between any two nodes `u` and `v`. -/
theorem connD (k r : ℕ) : (hD k r).Connected := by
  have : Nonempty (Fin (Fintype.card (Nd k r))) := ⟨⟨0, card_posD k r⟩⟩
  exact SimpleGraph.Connected.mk (fun u v => (walkD u v).elim fun p _ => p.reachable)

theorem diamD (k r : ℕ) : (hD k r).diam ≤ 3 * (r + 3) := by
  have : (hD k r).ediam ≤ (3 * (r + 3) : ℕ) := by
    apply SimpleGraph.ediam_le_of_edist_le
    intro u v
    obtain ⟨p, hp⟩ := walkD u v
    exact (SimpleGraph.edist_le p).trans (by exact_mod_cast hp)
  exact ENat.toNat_le_of_le_natCast this

/-- The number of lit lamps. -/
def nzc (x : ZMod (r + 3) → ZMod (k + 2)) : ℕ := (Finset.univ.filter (fun j => x j ≠ 0)).card

theorem nzc_step (x : ZMod (r + 3) → ZMod (k + 2)) (i : ZMod (r + 3)) (l : ZMod (k + 2)) :
    nzc (x + Pi.single i l) ≤ nzc x + 1 := by
  unfold nzc
  calc (Finset.univ.filter (fun j => (x + Pi.single i l : ZMod (r + 3) → ZMod (k + 2)) j ≠ 0)).card
      ≤ (insert i (Finset.univ.filter (fun j => x j ≠ 0))).card := by
        apply Finset.card_le_card
        intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert] at hj ⊢
        by_cases hji : j = i
        · exact Or.inl hji
        · right
          simpa [Pi.single_eq_of_ne hji] using hj
    _ ≤ _ := Finset.card_insert_le _ _

theorem nzc_adj {a b : Fin (Fintype.card (Nd k r))} (h : (hD k r).Adj a b) :
    nzc ((eqvD k r).symm b).1 ≤ nzc ((eqvD k r).symm a).1 + 1 := by
  obtain ⟨p, hp⟩ := h
  rw [← hp]
  exact nzc_step _ _ _

theorem nzc_walk : ∀ {a b : Fin (Fintype.card (Nd k r))} (w : (hD k r).Walk a b),
    nzc ((eqvD k r).symm b).1 ≤ nzc ((eqvD k r).symm a).1 + w.length
  | _, _, .nil => by simp
  | _, _, .cons h w => by
    have h1 := nzc_adj h
    have h2 := nzc_walk w
    rw [SimpleGraph.Walk.length_cons]; omega

/-- **The diameter is at least `q`**: all lamps off and all lamps at `1` are `q` changes apart. -/
theorem diam_geD (k r : ℕ) : r + 3 ≤ graphDiameter (hD k r) := by
  set u := eqvD k r ((fun _ => 0), 0)
  set v := eqvD k r ((fun _ => 1), 0)
  obtain ⟨w, hw⟩ := (connD k r).exists_walk_length_eq_dist u v
  have h1 := nzc_walk w
  have hu : nzc ((eqvD k r).symm u).1 = 0 := by simp [u, nzc]
  have h10 : (1 : ZMod (k + 2)) ≠ 0 := by simpa using castne (k + 2) 1 (by omega) (by omega)
  have hv : nzc ((eqvD k r).symm v).1 = r + 3 := by
    simp [v, nzc, h10, ZMod.card]
  have h2 := dist_le_graphDiameter (connD k r) u v
  omega

/-- **The instance**: the lamplighter graph with a team of `t` at node `0`. -/
noncomputable def instD (k r t : ℕ) (ht : 1 ≤ t) : GraphAgentInstance where
  n := Fintype.card (Nd k r)
  D := k + 3
  G := pgD k r
  H := hD k r
  hAdj := Classical.decRel _
  compat := compatD
  team := t
  hteam := ht
  start := fun _ => ⟨0, card_posD k r⟩
  labels := fun i => i.val
  blackHole := ⟨0, card_posD k r⟩
  goodCount := t
  hgoodCount := le_rfl
  weights := fun _ => 0
  treasure := ⟨0, card_posD k r⟩

theorem instD_ok (k r t : ℕ) (ht : 1 ≤ t) :
    (partsOf axes_perpetual familyGoal).instanceOk axes_perpetual (instD k r t ht) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ht
  · trivial
  · intro i; exact i.isLt
  · exact ⟨ht, le_rfl, fun _ => rfl⟩
  · trivial
  · exact connD k r
  · intro _; exact connD k r
  · intro _ u v huv; exact huv.symm
  · exact ht
  · exact ⟨graphSizeOf_ok_all axes_perpetual.graphSize _, by rfl, LabelSpaceOk.of_zero _ _ rfl⟩

/-! ## The trap: an eventually periodic walk visits few nodes -/

/-- The move of an action. -/
def sg (a : AgentAct (Fin (k + 3))) (z : Nd k r) : Nd k r :=
  match a with
  | .leave p => nb z p
  | _ => z

/-- The lamp change of an action. -/
def dl (a : AgentAct (Fin (k + 3))) : ZMod (k + 2) :=
  match a with
  | .leave p => lv k p
  | _ => 0

/-- The position change of an action. -/
def dm (r : ℕ) (a : AgentAct (Fin (k + 3))) : ZMod (r + 3) :=
  match a with
  | .leave p => mv r p
  | _ => 0

theorem sg_eq (a : AgentAct (Fin (k + 3))) (z : Nd k r) :
    sg a z = (z.1 + Pi.single z.2 (dl a), z.2 + dm r a) := by
  cases a <;> simp [sg, dl, dm, nb]

/-- **Additive periodicity**: increments periodic from `a` with period `M`, in a group of
exponent dividing `e`, give a sequence periodic from `a` with period `e M`. -/
theorem add_period {A : Type*} [AddCommGroup A] (y u : ℕ → A) (hy : ∀ t, y (t + 1) = y t + u t)
    (a M e : ℕ) (hu : ∀ t, a ≤ t → u (t + M) = u t) (he : ∀ x : A, e • x = 0) :
    ∀ t, a ≤ t → y (t + e * M) = y t := by
  have hd : ∀ t, a ≤ t → y (t + M) - y t = y (a + M) - y a := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => rfl
    | succ t ht ih =>
      rw [show t + 1 + M = (t + M) + 1 by omega, hy, hy, hu t ht, ← ih]
      abel
  have hk : ∀ t, a ≤ t → ∀ c : ℕ, y (t + c * M) = y t + c • (y (a + M) - y a) := by
    intro t ht c
    induction c with
    | zero => simp
    | succ c ih =>
      have h1 := hd (t + c * M) (by omega)
      rw [show t + (c + 1) * M = (t + c * M) + M by ring, succ_nsmul, ← add_assoc, ← ih, ← h1]
      abel
  intro t ht
  rw [hk t ht e, he, add_zero]

/-- **The trap.**  If the actions are periodic from `a` with period `L ≥ 1`, the walk takes at
most `a + bqL + 1` positions. -/
theorem trapD (act : ℕ → AgentAct (Fin (k + 3))) (z : ℕ → Nd k r)
    (hz : ∀ t, z (t + 1) = sg (act t) (z t)) (a L : ℕ) (hL : 1 ≤ L)
    (hper : ∀ t, a ≤ t → act (t + L) = act t) :
    ∀ t, ∃ t' < a + (k + 2) * (r + 3) * L + 1, z t = z t' := by
  have hmul : ∀ c t, a ≤ t → act (t + c * L) = act t := by
    intro c
    induction c with
    | zero => intro t _; simp
    | succ c ih =>
      intro t ht
      rw [show t + (c + 1) * L = (t + c * L) + L by ring, hper _ (by nlinarith), ih t ht]
  have hzs : ∀ t, (z (t + 1)).2 = (z t).2 + dm r (act t) := by
    intro t; rw [hz, sg_eq]
  have hzf : ∀ t, (z (t + 1)).1 = (z t).1 + Pi.single (z t).2 (dl (act t)) := by
    intro t; rw [hz, sg_eq]
  have hzq : ∀ e : ℕ, ∀ x : ZMod (r + 3), (e * (r + 3)) • x = 0 := by
    intro e x
    rw [nsmul_eq_mul, Nat.cast_mul, ZMod.natCast_self, mul_zero, zero_mul]
  have hI1 : ∀ t, a ≤ t → (z (t + 1 * (r + 3) * L)).2 = (z t).2 :=
    add_period (fun t => (z t).2) (fun t => dm r (act t)) hzs a L (1 * (r + 3))
      (fun t ht => by rw [hper t ht]) (hzq 1)
  have hX : ∀ t, a ≤ t → (z (t + (k + 2) * ((r + 3) * L))).1 = (z t).1 :=
    add_period (fun t => (z t).1) (fun t => Pi.single (z t).2 (dl (act t))) hzf a ((r + 3) * L)
      (k + 2)
      (fun t ht => by
        have h1 := hI1 t ht
        rw [Nat.one_mul] at h1
        rw [h1, hmul (r + 3) t ht])
      (fun x => by
        funext j
        rw [Pi.smul_apply, nsmul_eq_mul, ZMod.natCast_self, zero_mul]
        rfl)
  have hI : ∀ t, a ≤ t → (z (t + (k + 2) * (r + 3) * L)).2 = (z t).2 :=
    add_period (fun t => (z t).2) (fun t => dm r (act t)) hzs a L ((k + 2) * (r + 3))
      (fun t ht => by rw [hper t ht]) (hzq (k + 2))
  set P := (k + 2) * (r + 3) * L with hP
  have hP1 : 1 ≤ P := by
    have : 1 ≤ (k + 2) * (r + 3) := by nlinarith
    simp only [hP]; nlinarith
  have hzP : ∀ t, a ≤ t → z (t + P) = z t := by
    intro t ht
    refine Prod.ext ?_ (hI t ht)
    have := hX t ht
    rw [show (k + 2) * ((r + 3) * L) = P by simp only [hP]; ring] at this
    exact this
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    by_cases ht : t < a + P + 1
    · exact ⟨t, ht, rfl⟩
    · obtain ⟨t', ht', he⟩ := ih (t - P) (by omega)
      refine ⟨t', ht', ?_⟩
      rw [← he]
      have := hzP (t - P) (by omega)
      rw [show t - P + P = t by omega] at this
      exact this

theorem count_lt (k a L : ℕ) :
    a + (k + 2) * (a + L + 3) * L + 1 < (k + 2) ^ (a + L + 3) * (a + L + 3) := by
  set q := a + L + 3 with hq
  have h0 : q - 1 < (k + 2) ^ (q - 1) := by
    exact Nat.lt_pow_self (by omega)
  have h2 : (k + 2) ^ q = (k + 2) * (k + 2) ^ (q - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  have h3 : (k + 2) * q * q ≤ (k + 2) ^ q * q := by
    rw [h2]
    apply Nat.mul_le_mul_right
    exact Nat.mul_le_mul_left _ (by omega)
  have h4 : (k + 2) * q * q = (k + 2) * q * L + (k + 2) * q * (a + 3) := by
    rw [hq]; ring
  have h5 : a + 3 ≤ (k + 2) * q * (a + 3) :=
    Nat.le_mul_of_pos_left _ (by positivity)
  omega

/-! ## The run of a silent program: clones on the lamplighter graph -/

section run

variable (p : GraphAgentProgram) (k : ℕ)

/-- The view of an agent of a team of clones on a lamplighter graph, the others forgotten:
degree `Δ = k + 3`, arrival map `rp`, an empty board, `|team|` agents at the node. -/
def snapD (L : p.Mem (k + 3)) : AgentSnap (Fin p.agents) (p.Mem (k + 3)) (Fin (k + 3)) ℕ ℕ :=
  ⟨L.mem.entry, k + 3, rp, L, fun _ => none, 0, p.agents, none⟩

/-- The (state, light) sequence. -/
noncomputable def UD : ℕ → p.stateType × p.Mem (k + 3)
  | 0 => (p.init, ⟨(p.initLight (k + 3)).mem, none, (p.initLight (k + 3)).reg⟩)
  | t + 1 => ((p.computeFixed (k + 3) (UD t).1 (snapD p k (UD t).2)).1,
      (p.computeFixed (k + 3) (UD t).1 (snapD p k (UD t).2)).2.1)

/-- The actions. -/
noncomputable def actD (t : ℕ) : AgentAct (Fin (k + 3)) :=
  (p.computeFixed (k + 3) (UD p k t).1 (snapD p k (UD p k t).2)).2.2

theorem UD_succ (t : ℕ) : UD p k (t + 1) =
    ((p.computeFixed (k + 3) (UD p k t).1 (snapD p k (UD p k t).2)).1,
    (p.computeFixed (k + 3) (UD p k t).1 (snapD p k (UD p k t).2)).2.1) := rfl

/-- The synchronous run on the lamplighter graph, all agents of the team at node `0`. -/
noncomputable abbrev runD (r t : ℕ) : GraphAgentConf (instD k r p.agents p.hagents) p :=
  graphAgentRun (instD k r p.agents p.hagents) p
    ((partsOf axes_perpetual familyGoal).initialConf (instD k r p.agents p.hagents) p rfl) t

/-- One round of a clone. -/
noncomputable def clD (r : ℕ) (X : (Fin (Fintype.card (Nd k r)) × p.Mem (k + 3)) × p.stateType) :
    (Fin (Fintype.card (Nd k r)) × p.Mem (k + 3)) × p.stateType :=
  ((eqvD k r (sg (p.computeFixed (k + 3) X.2 (snapD p k X.1.2)).2.2 ((eqvD k r).symm X.1.1)),
    (p.computeFixed (k + 3) X.2 (snapD p k X.1.2)).2.1),
    (p.computeFixed (k + 3) X.2 (snapD p k X.1.2)).1)

theorem forget_lookD (r : ℕ) (X : (Fin (Fintype.card (Nd k r)) × p.Mem (k + 3)) × p.stateType)
    (j : Fin p.agents) :
    forgetOthers ((graphAgentSystem (instD k r p.agents p.hagents) p).look ⟨fun _ => 0, ()⟩
      (fun _ => X.1) j : AgentSnap (Fin p.agents) (p.Mem (k + 3)) (Fin (k + 3)) ℕ ℕ) =
      snapD p k X.1.2 := by
  have hextra : ((graphAgentSystem (instD k r p.agents p.hagents) p).look ⟨fun _ => 0, ()⟩
      (fun _ => X.1) j : AgentSnap (Fin p.agents) (p.Mem (k + 3)) (Fin (k + 3)) ℕ ℕ).extra =
      p.agents := by
    simp only [graphAgentSystem, labelledAgentSystem]
    simp
  have e : forgetOthers ((graphAgentSystem (instD k r p.agents p.hagents) p).look
      ⟨fun _ => 0, ()⟩ (fun _ => X.1) j :
        AgentSnap (Fin p.agents) (p.Mem (k + 3)) (Fin (k + 3)) ℕ ℕ) =
      AgentSnap.mk X.1.2.mem.entry (k + 3) rp X.1.2 (fun _ => none) 0
      ((graphAgentSystem (instD k r p.agents p.hagents) p).look ⟨fun _ => 0, ()⟩
        (fun _ => X.1) j : AgentSnap (Fin p.agents) (p.Mem (k + 3)) (Fin (k + 3)) ℕ ℕ).extra
        none := by
    -- the graph is `(k + 3)`-regular with `D = k + 3`: every port is valid
    have harr : ((graphAgentSystem (instD k r p.agents p.hagents) p).look ⟨fun _ => 0, ()⟩
        (fun _ => X.1) j : AgentSnap (Fin p.agents) (p.Mem (k + 3)) (Fin (k + 3)) ℕ ℕ).arrival =
        rp := by
      funext q
      exact (ite_eq_left (show q.val < k + 3 from q.isLt)).trans rfl
    unfold forgetOthers
    rw [harr]
    rfl
  rw [e, hextra]
  rfl

/-- **Clones stay clones**: a round from a configuration of clones. -/
theorem round_constD (r : ℕ) (hsil : p.Silent)
    (X : (Fin (Fintype.card (Nd k r)) × p.Mem (k + 3)) × p.stateType) :
    graphAgentRound (instD k r p.agents p.hagents) p (fun _ => X) = fun _ => clD p k r X := by
  funext j
  show Common.step _ _ Set.univ _ _ j = _
  unfold Common.step
  simp only [Set.mem_univ]
  have hc : (p.toAlgorithm (instD k r p.agents p.hagents)).compute X.2
      ((graphAgentSystem (instD k r p.agents p.hagents) p).look ⟨fun _ => 0, ()⟩
        (fun _ => X.1) j) = p.computeFixed (k + 3) X.2 (snapD p k X.1.2) := by
    show p.computeFixed (k + 3) X.2 _ = _
    refine (computeFixed_forget p hsil (k + 3) X.2 _).trans ?_
    exact congrArg _ (forget_lookD p k r X j)
  rw [hc]
  unfold clD
  generalize (p.computeFixed (k + 3) X.2 (snapD p k X.1.2)) = o
  obtain ⟨s, L, a⟩ := o
  cases a with
  | stay => simp [sg]; rfl
  | leave q =>
    simp only [ite_true]
    exact Prod.ext (Prod.ext (ite_eq_left (show q.val < k + 3 from q.isLt)) rfl) rfl
  | terminate => simp [sg]; rfl

theorem round_clonesD (r : ℕ) (hsil : p.Silent) (c : GraphAgentConf (instD k r p.agents p.hagents) p)
    (hc : ∀ j, c j = c (i0 p)) (j : Fin p.agents) :
    graphAgentRound (instD k r p.agents p.hagents) p c j = clD p k r (c (i0 p)) := by
  have e : c = fun _ => c (i0 p) := funext hc
  rw [e]
  exact congrFun (round_constD p k r hsil (c (i0 p))) j

theorem run_constD (r : ℕ) (hsil : p.Silent) : ∀ t j, runD p k r t j = runD p k r t (i0 p) := by
  intro t
  induction t with
  | zero => intro j; rfl
  | succ t ih =>
    intro j
    show graphAgentRound _ p (runD p k r t) j = graphAgentRound _ p (runD p k r t) (i0 p)
    rw [round_clonesD p k r hsil _ ih, round_clonesD p k r hsil _ ih]

theorem runD_succ' (r : ℕ) (hsil : p.Silent) (t : ℕ) :
    runD p k r (t + 1) (i0 p) = clD p k r (runD p k r t (i0 p)) :=
  round_clonesD p k r hsil _ (run_constD p k r hsil t) _

/-- **The run follows `UD`.** -/
theorem run_UD (r : ℕ) (hsil : p.Silent) :
    ∀ t, ((runD p k r t (i0 p)).2, (runD p k r t (i0 p)).1.2) = UD p k t := by
  intro t
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [runD_succ' p k r hsil, UD_succ]
    have h1 : (runD p k r t (i0 p)).2 = (UD p k t).1 := congrArg Prod.fst ih
    have h2 : (runD p k r t (i0 p)).1.2 = (UD p k t).2 := congrArg Prod.snd ih
    unfold clD
    rw [h1, h2]
    rfl

/-- **The node moves by `actD`.** -/
theorem run_posD (r : ℕ) (hsil : p.Silent) (t : ℕ) :
    (eqvD k r).symm (runD p k r (t + 1) (i0 p)).1.1 =
      sg (actD p k t) ((eqvD k r).symm (runD p k r t (i0 p)).1.1) := by
  rw [runD_succ' p k r hsil]
  have ih := run_UD p k r hsil t
  have h1 : (runD p k r t (i0 p)).2 = (UD p k t).1 := congrArg Prod.fst ih
  have h2 : (runD p k r t (i0 p)).1.2 = (UD p k t).2 := congrArg Prod.snd ih
  unfold clD actD
  rw [h1, h2]
  simp

theorem UD_shift (a b : ℕ) (h : UD p k a = UD p k b) : ∀ t, UD p k (a + t) = UD p k (b + t) := by
  intro t
  induction t with
  | zero => simpa using h
  | succ t ih => rw [← Nat.add_assoc, ← Nat.add_assoc, UD_succ, UD_succ, ih]

theorem actD_shift (a b : ℕ) (h : UD p k a = UD p k b) (t : ℕ) :
    actD p k (a + t) = actD p k (b + t) := by
  unfold actD; rw [UD_shift p k a b h t]

/-- **A solver never repeats its state**: else its walk is eventually periodic, and a large
lamplighter graph is a trap. -/
theorem no_repD (hsil : p.Silent)
    (hexp : ∀ r, ∀ v, ∃ t, (runD p k r t (i0 p)).1.1 = v)
    (a b : ℕ) (hlt : a < b) (hab : UD p k a = UD p k b) : False := by
  classical
  set L := b - a with hLdef
  set r := a + L with hr
  have hper : ∀ t, a ≤ t → actD p k (t + L) = actD p k t := by
    intro t ht
    have := actD_shift p k a b hab (t - a)
    rw [show a + (t - a) = t by omega, show b + (t - a) = t + L by omega] at this
    exact this.symm
  set z : ℕ → Nd k r := fun t => (eqvD k r).symm (runD p k r t (i0 p)).1.1
  have hz : ∀ t, z (t + 1) = sg (actD p k t) (z t) := fun t => run_posD p k r hsil t
  have hfew := trapD (actD p k) z hz a L (by omega) hper
  set K := a + (k + 2) * (r + 3) * L + 1
  have hcard : (Finset.image z (Finset.range K)).card < (Finset.univ : Finset (Nd k r)).card := by
    refine lt_of_le_of_lt Finset.card_image_le ?_
    rw [Finset.card_range, Finset.card_univ, card_nd]
    have := count_lt k a L
    simp only [K, hr]
    exact this
  obtain ⟨y, -, hy⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  obtain ⟨t, ht⟩ := hexp r (eqvD k r y)
  obtain ⟨t', ht', he⟩ := hfew t
  apply hy
  refine Finset.mem_image.2 ⟨t', Finset.mem_range.2 ht', ?_⟩
  rw [← he]
  show (eqvD k r).symm (runD p k r t (i0 p)).1.1 = y
  rw [ht]; simp

theorem U_injD (hsil : p.Silent)
    (hexp : ∀ r, ∀ v, ∃ t, (runD p k r t (i0 p)).1.1 = v) : Injective (UD p k) := by
  intro a b hab
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · exact no_repD p k hsil hexp a b h hab
  · exact no_repD p k hsil hexp b a h hab.symm

theorem label_UD (t : ℕ) : (UD p k t).2.label = none := by
  induction t with
  | zero => rfl
  | succ t ih => rw [UD_succ]; simp only [GraphAgentProgram.computeFixed]; exact ih

end run

/-! ## The bound -/

section bound

variable (alg : model_perpetual.Algo)

/-- The synchronous execution on the lamplighter graph. -/
noncomputable abbrev execD (k r : ℕ) :=
  (graphAgentExecution (instD k r alg.1.program.agents alg.1.program.hagents) alg.1.program
    ((partsOf axes_perpetual familyGoal).initialConf
      (instD k r alg.1.program.agents alg.1.program.hagents) alg.1.program rfl)).toRelaxed

theorem execD_timing (k r : ℕ) :
    (timingOf axes_perpetual.timing).predicate (execD alg k r).sched := by
  have : Nonempty (Fin alg.1.program.agents) := ⟨⟨0, alg.1.program.hagents⟩⟩
  exact (IsFSync.isSSync (fun _ => rfl)).2

theorem execD_ok (k r : ℕ) :
    (partsOf axes_perpetual familyGoal).execOk axes_perpetual
      (instD k r alg.1.program.agents alg.1.program.hagents) rfl (execD alg k r) :=
  ⟨⟨∅, AtMostFaulty.empty _, fun t i _ => Execution.noFaults _ t i,
    fun i hi => absurd hi (Set.notMem_empty i), fun _ i hi => absurd hi (Set.notMem_empty i)⟩,
      fun _ t v => rfl,
    fun h => absurd h (by decide), fun h => absurd h (by decide)⟩

/-- A solver explores the lamplighter graph in the synchronous run. -/
theorem explD (k r : ℕ)
    (hsol : model_perpetual.Solves alg (instD k r alg.1.program.agents alg.1.program.hagents)) :
    ∀ v, ∃ t, (runD alg.1.program k r t (i0 alg.1.program)).1.1 = v := by
  have hread := hsol.2.2.2.2 rfl (execD alg k r) (execD_timing alg k r) rfl (execD_ok alg k r)
  change ExplorePerpetual (fun s => ((execD alg k r).conf s ⟨0, _⟩).1.1) at hread
  exact hread

/-- **Counting on the lamplighter graph**: up to the first coverage, at least `n` memory values. -/
theorem usedMemory_geD (k r : ℕ) (hinj : Injective (UD alg.1.program k))
    (hsol : model_perpetual.Solves alg (instD k r alg.1.program.agents alg.1.program.hagents)) :
    Fintype.card (Nd k r) ≤
      ((partsOf axes_perpetual familyGoal).usedMemory axes_perpetual
        (instD k r alg.1.program.agents alg.1.program.hagents) alg.1.program).card *
      2 ^ (partsOf axes_perpetual familyGoal).registerBits axes_perpetual
        (instD k r alg.1.program.agents alg.1.program.hagents) alg.1.program := by
  classical
  set p := alg.1.program with hp
  set w := instD k r p.agents p.hagents with hw
  set E := execD alg k r
  have hT := execD_timing alg k r
  have hok := execD_ok alg k r
  let pos : ℕ → Fin w.n := fun t => (runD p k r t (i0 p)).1.1
  have hvisit : ∀ v, ∃ t, pos t = v := explD alg k r hsol
  have hcov : ∃ T, Problems.CoversBy pos T := by
    choose f hf using hvisit
    exact ⟨Finset.univ.sup f, fun v => ⟨f v, Finset.le_sup (Finset.mem_univ v), hf v⟩⟩
  set T := Nat.find hcov
  have hTc : Problems.CoversBy pos T := Nat.find_spec hcov
  have hbefore : ∀ u < T, ¬ Problems.CoversBy pos u := fun u hu => Nat.find_min hcov hu
  have hn : Fintype.card (Nd k r) ≤ T + 1 := by
    have hsub : (Finset.univ : Finset (Fin w.n)) ⊆ (Finset.range (T + 1)).image pos := by
      intro v _
      obtain ⟨t, ht, hv⟩ := hTc v
      exact Finset.mem_image.2 ⟨t, Finset.mem_range.2 (by omega), hv⟩
    have h1 := (Finset.card_le_card hsub).trans Finset.card_image_le
    have h2 : Fintype.card (Nd k r) = (Finset.univ : Finset (Fin w.n)).card := by
      rw [Finset.card_univ, Fintype.card_fin]; rfl
    rw [Finset.card_range] at h1
    rw [h2]; exact h1
  have hhor : ∀ t ≤ T, (partsOf axes_perpetual familyGoal).memoryHorizon E t :=
    fun t ht _ u hu => hbefore u (by omega)
  set B := (partsOf axes_perpetual familyGoal).registerBits axes_perpetual w p
  have hsched : (timingOf axes_perpetual.timing).predicate
      ((partsOf axes_perpetual familyGoal).schedule E) := hT
  have hreg : ∀ t ≤ T, p.regBits (runD p k r t (i0 p)).1.2.reg ≤ B := fun t ht =>
    le_csSup (show (partsOf axes_perpetual familyGoal).RegBoundedOn axes_perpetual w p from
      hsol.2.1.2)
      ⟨_, ⟨rfl, E, t, i0 p, hsched, rfl, hok, fun s _ => Execution.noFaults _ s (i0 p),
        hhor t ht, rfl⟩, rfl⟩
  have hlt : ∀ t ≤ T, regCode p.usesReg (runD p k r t (i0 p)).1.2.reg < 2 ^ B :=
    fun t ht => Nat.size_le.mp (hreg t ht)
  let val : ℕ → (Fin p.states × Fin p.dataStates × Option (Fin w.D)) × ℕ := fun t =>
    (((runD p k r t (i0 p)).2, (runD p k r t (i0 p)).1.2.mem.data,
      (runD p k r t (i0 p)).1.2.mem.entry), regCode p.usesReg (runD p k r t (i0 p)).1.2.reg)
  have hmem : ∀ t ∈ Finset.range (T + 1),
      val t ∈ (partsOf axes_perpetual familyGoal).usedMemory axes_perpetual w p ×ˢ
        Finset.range (2 ^ B) := by
    intro t ht
    have ht' : t ≤ T := by have := Finset.mem_range.1 ht; omega
    simp only [Finset.mem_product, Parts.usedMemory, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_range]
    exact ⟨⟨rfl, E, t, i0 p, hT, rfl, hok, hhor t ht', rfl⟩, hlt t ht'⟩
  have hinjOn : Set.InjOn val (Finset.range (T + 1) : Set ℕ) := by
    intro a _ b _ hab
    apply hinj
    rw [← run_UD p k r (alg_silent alg) a, ← run_UD p k r (alg_silent alg) b]
    have hst := congrArg (fun x => x.1.1) hab
    have hdat := congrArg (fun x => x.1.2.1) hab
    have hent := congrArg (fun x => x.1.2.2) hab
    have hrc := congrArg (fun x => x.2) hab
    simp only [val] at hst hdat hent hrc
    have hla : (runD p k r a (i0 p)).1.2.label = none := by
      rw [show (runD p k r a (i0 p)).1.2 = (UD p k a).2 from
        congrArg Prod.snd (run_UD p k r (alg_silent alg) a)]
      exact label_UD p k a
    have hlb : (runD p k r b (i0 p)).1.2.label = none := by
      rw [show (runD p k r b (i0 p)).1.2 = (UD p k b).2 from
        congrArg Prod.snd (run_UD p k r (alg_silent alg) b)]
      exact label_UD p k b
    exact Prod.ext hst (light_eq _ _ hent hdat (hla.trans hlb.symm) (regCode_injective _ hrc))
  have hc := Finset.card_le_card_of_injOn val hmem hinjOn
  rw [Finset.card_range, Finset.card_product, Finset.card_range] at hc
  exact hn.trans hc

/-- **The bound on the lamplighter graph**: a solver of every admitted instance uses at least
`q · log₂ b` bits on it. -/
theorem bitsD_ge (hsol : ∀ w, model_perpetual.admits alg w → model_perpetual.Solves alg w)
    (k r : ℕ) :
    (r + 3) * Nat.log 2 (k + 2) ≤
      model_perpetual.bits alg (instD k r alg.1.program.agents alg.1.program.hagents) := by
  have hexp : ∀ r', ∀ v, ∃ t, (runD alg.1.program k r' t (i0 alg.1.program)).1.1 = v :=
    fun r' => explD alg k r' (hsol _ ⟨rfl, instD_ok k r' _ _⟩)
  have hinj := U_injD alg.1.program k (alg_silent alg) hexp
  have hge := usedMemory_geD alg k r hinj (hsol _ ⟨rfl, instD_ok k r _ _⟩)
  change (r + 3) * Nat.log 2 (k + 2) ≤ Nat.clog 2
    ((partsOf axes_perpetual familyGoal).usedMemory axes_perpetual
      (instD k r alg.1.program.agents alg.1.program.hagents) alg.1.program).card +
      (partsOf axes_perpetual familyGoal).registerBits axes_perpetual
        (instD k r alg.1.program.agents alg.1.program.hagents) alg.1.program
  set A := ((partsOf axes_perpetual familyGoal).usedMemory axes_perpetual
    (instD k r alg.1.program.agents alg.1.program.hagents) alg.1.program).card
  set B := (partsOf axes_perpetual familyGoal).registerBits axes_perpetual
    (instD k r alg.1.program.agents alg.1.program.hagents) alg.1.program
  have hle : 2 ^ ((r + 3) * Nat.log 2 (k + 2)) ≤ 2 ^ (Nat.clog 2 A + B) := by
    calc 2 ^ ((r + 3) * Nat.log 2 (k + 2)) = (2 ^ Nat.log 2 (k + 2)) ^ (r + 3) := by
          rw [← pow_mul, mul_comm]
      _ ≤ (k + 2) ^ (r + 3) := Nat.pow_le_pow_left (Nat.pow_log_le_self 2 (by omega)) _
      _ ≤ (k + 2) ^ (r + 3) * (r + 3) := Nat.le_mul_of_pos_right _ (by omega)
      _ = Fintype.card (Nd k r) := (card_nd k r).symm
      _ ≤ A * 2 ^ B := hge
      _ ≤ 2 ^ Nat.clog 2 A * 2 ^ B := Nat.mul_le_mul_right _ (Nat.le_pow_clog (by norm_num) A)
      _ = 2 ^ (Nat.clog 2 A + B) := (pow_add 2 _ _).symm
  exact (Nat.pow_le_pow_iff_right (by norm_num)).1 hle

theorem log2_le (k : ℕ) : Nat.log2 (k + 3) ≤ 2 * Nat.log 2 (k + 2) := by
  rw [Nat.log2_eq_log_two]
  have h1 : Nat.log 2 (k + 3) ≤ Nat.log 2 ((k + 2) * 2) := Nat.log_mono_right (by omega)
  rw [Nat.log_mul_base (by norm_num) (by omega)] at h1
  have h2 : 1 ≤ Nat.log 2 (k + 2) := Nat.le_log_of_pow_le (by norm_num) (by omega)
  omega

end bound

/-- **[Fraigniaud2005Automaton] Theorem 4 / Corollary 5 for every degree**, over the generated
model `model_perpetual`: one constant `c = 6` such that for every `Δ ≥ 3`, every algorithm that
explores every admitted instance perpetually, and every `N`, some admitted instance of maximum
degree `Δ` and diameter `D ≥ N` makes it use `bits` with `D · log₂ Δ ≤ 6 · bits + 6`
(the lamplighter graph with `b = Δ - 1` lamp values on a cycle of length `N + 3`). -/
theorem lb_perpetual_each_degree :
    ∃ c : ℕ, 0 < c ∧ ∀ Δ : ℕ, 3 ≤ Δ → ∀ alg : model_perpetual.Algo,
      (∀ w, model_perpetual.admits alg w → model_perpetual.Solves alg w) → ∀ N : ℕ,
        ∃ w, model_perpetual.admits alg w ∧ model_perpetual.degree w = Δ ∧
          N ≤ model_perpetual.diameter w ∧
          model_perpetual.diameter w * Nat.log2 Δ ≤ c * model_perpetual.bits alg w + c := by
  refine ⟨6, by norm_num, fun Δ hΔ alg hsol N => ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, Δ = k + 3 := ⟨Δ - 3, by omega⟩
  refine ⟨instD k N alg.1.program.agents alg.1.program.hagents, ⟨rfl, instD_ok k N _ _⟩, rfl,
    ?_, ?_⟩
  · have := diam_geD k N
    change N ≤ graphDiameter (hD k N)
    omega
  · have hb := bitsD_ge alg hsol k N
    have hd := diamD k N
    have hl := log2_le k
    change graphDiameter (hD k N) * Nat.log2 (k + 3) ≤
      6 * model_perpetual.bits alg (instD k N alg.1.program.agents alg.1.program.hagents) + 6
    unfold graphDiameter
    calc (hD k N).diam * Nat.log2 (k + 3) ≤ (3 * (N + 3)) * (2 * Nat.log 2 (k + 2)) :=
          Nat.mul_le_mul hd hl
      _ = 6 * ((N + 3) * Nat.log 2 (k + 2)) := by ring
      _ ≤ 6 * model_perpetual.bits alg (instD k N alg.1.program.agents alg.1.program.hagents) :=
          Nat.mul_le_mul_left _ hb
      _ ≤ _ := Nat.le_add_right _ _

/-! ## Sanity facts of the model -/

/-- **Some algorithm meets the goal on an admitted instance**: the increasing DFS on `CCC(4)`. -/
theorem perpetual_some_solver :
    ∃ (alg : model_perpetual.Algo) (w : model_perpetual.World),
      model_perpetual.admits alg w ∧ model_perpetual.Solves alg w :=
  ⟨dfsAlg, CCC.cccInst (m := 2) le_rfl _ dfsAlg.1.program.hagents, ⟨rfl, CCC.cccInst_ok _ _ _⟩,
    dfs_solves _ ⟨rfl, CCC.cccInst_ok _ _ _⟩⟩

/-- The idle algorithm of one agent, as an algorithm of the model. -/
noncomputable def idleAlg : model_perpetual.Algo :=
  ⟨idleAlgorithm 1 le_rfl, fun _ => idleProgram_silent 1 le_rfl⟩

/-- **Not every algorithm does**: the idle algorithm of one agent repeats its (state, light), so it
fails on some admitted cube-connected cycles. -/
theorem perpetual_not_every :
    ∃ (alg : model_perpetual.Algo) (w : model_perpetual.World),
      model_perpetual.admits alg w ∧ ¬ model_perpetual.Solves alg w := by
  by_contra h
  have hsol : ∀ w, model_perpetual.admits idleAlg w → model_perpetual.Solves idleAlg w :=
    fun w hw => by_contra fun hn => h ⟨idleAlg, w, hw, hn⟩
  have hexp : ∀ m' (hm' : 2 ≤ m'), ∀ v,
      ∃ t, (runC idleAlg.1.program hm' t (i0 idleAlg.1.program)).1.1 = v :=
    fun m' hm' => ccc_explores idleAlg hm' (hsol _ ⟨rfl, CCC.cccInst_ok hm' _ _⟩)
  have hinj := U_inj idleAlg.1.program (alg_silent idleAlg) hexp
  have h01 : U idleAlg.1.program 0 = U idleAlg.1.program 1 := rfl
  exact absurd (hinj h01) (by decide)

end MobilityMatters.Survey.Exploration.IncDFS.LowerDegree
