module

public import MobilityMatters.Formalization.Bound.Exploration.DynamicRing
public import Mathlib.Algebra.CharP.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Exploring T-interval-connected, δ-recurrent dynamic rings: the rows of `exploration/dynamic_ring`

| Source | Lean name | Status |
|---|---|---|
| [Ilcinkas2018Ring] Thm 3 p. 1158: STUBBORN-TRAVERSAL explores every δ-recurrent T-interval-connected dynamic ring `C_N` within `N − 1 + ⌈(N − 1)/max{1, T − 1}⌉(δ − 1)` time units | `obligation_Ilcinkas2018Ring_dynamic_ring_0_at_model` (from `ilcinkasUpper`) | PROVED, for every `N ≥ 3`, `T ≥ 1`, `δ ≥ 1`, every start and orientation |
| [Ilcinkas2018Ring] Thm 4 p. 1158: every agent needs at least `N − 1 + ⌊(N − 3)/max{1, T − 1}⌋(δ − 1)` time units on some such ring, even if it knows `N`, `T`, `δ` | `obligation_lb_Ilcinkas2018Ring_dynamic_ring_0_at_model` (from `ilcinkasLowerSeeing`) | PROVED, for every `N ≥ 3`, `T ≥ 1`, `δ ≥ 1`, every deterministic single agent that sees in each round which edges at its node are present (`IlcinkasLowerSeeing.lean`, hub task 7302); `ilcinkasLower` is the case of an agent that does not see them |

**What the statements range over.**  Both rows are `Assemble.DynamicRingInterval.IlcinkasUpper ℕ`
and `IlcinkasLower ℕ`: the generated row does not mention its argument `M`, because the
framework's `Model` has no field for `T` or `δ` (declared deviation of hub task 394).  The
instances are `DynamicRingInterval.IWorld`, on which `model_dynamic_ring` is built, with the
source's Definitions 3 and 4 (p. 1148), the source's goal (visit every node, no stop) and time
in completed rounds.

**Declared deviations.**
* The survey's `n + n/max{1,T−1}(δ−1) ± O(δ)` is a relaxation of the two exact bounds proved here.
* The engine's agent does not see which edges are present before it moves; it learns in the next
  round that its move failed.  The source does not define the agent's view; it says that the agent
  may stay "typically to wait for an incident edge to appear" (p. 1148), which suggests that it sees
  them.  The upper bound uses no such information.  The lower bound is proved for the engine's
  agent only, so on this point it is weaker than Theorem 4 for an agent that sees its edges.
* The agent's memory ranges over `ℕ` in the rows; `ilcinkasLower` holds for every state type.

**Proof of the upper bound** (`stubborn_arrival`).  The agent waits at most `δ − 1` rounds at a node.
Rounds in which two different edges are absent are at least `T` apart (`absent_far`, from the cut
lemma `not_connected_of_two_absent`), so it crosses at least `max{1, T − 1}` edges between two waits.

**Proof of the lower bound.**  The adversary of the source's proof, on positions lifted to `ℤ`
(`Adv`, `adv`): it removes the edge `{iG + 1, iG + 2}` (`i ≥ 1`) when the agent tries to cross it
clockwise and `{−iG, −iG − 1}` (`i ≥ 0`) when it tries to cross it counter-clockwise, with
`G = max{1, T − 1}`, for at most `δ − 1` consecutive rounds, while a node is unvisited.  The
potential `time_inv` counts the crossed edges and the completed waits.  The adversary chooses the
edge after the agent's action, which is a function of the deterministic agent's configuration.
-/

namespace MobilityMatters.Survey.Exploration.RowsDynamicRing

open MobilityMatters.Assemble.DynamicGraph
open MobilityMatters.Assemble.DynamicRing
open MobilityMatters.Assemble.DynamicRingInterval

/-! ## Two absent edges -/

/-- The neighbours of a node of the ring. -/
theorem cycle_adj_cases {n : ℕ} {x y : Fin (n + 3)}
    (h : (SimpleGraph.cycleGraph (n + 3)).Adj x y) : y = x - 1 ∨ y = x + 1 := by
  have hm : y ∈ (SimpleGraph.cycleGraph (n + 3)).neighborSet x := h
  rw [show (SimpleGraph.cycleGraph (n + 3)).neighborSet x = {x - 1, x + 1} from
    SimpleGraph.cycleGraph_neighborSet] at hm
  simpa using hm

/-- A ring without two different edges is not connected. -/
theorem not_connected_of_two_absent {n : ℕ} (G : SimpleGraph (Fin (n + 3)))
    (hG : G ≤ SimpleGraph.cycleGraph (n + 3)) (a b : Fin (n + 3)) (hab : a ≠ b)
    (ha : ¬ G.Adj a (a + 1)) (hb : ¬ G.Adj b (b + 1)) : ¬ G.Connected := by
  wlog h : a < b generalizing a b
  · exact this b a hab.symm hb ha (lt_of_le_of_ne (not_lt.mp h) hab.symm)
  intro hc
  have key : ∀ x y, G.Adj x y → (a < x ∧ x ≤ b) → (a < y ∧ y ≤ b) := by
    intro x y hxy ⟨h1, h2⟩
    rcases cycle_adj_cases (hG hxy) with hy | hy
    · have hx : x = y + 1 := by rw [hy]; simp
      have hya : y ≠ a := by
        rintro rfl
        exact ha (hx ▸ hxy.symm)
      have hv := Fin.val_add_one y
      rw [← hx] at hv
      have hya' : y.val ≠ a.val := fun h => hya (Fin.ext h)
      rw [Fin.lt_def] at h1 ⊢
      rw [Fin.le_def] at h2 ⊢
      split at hv <;> omega
    · have hxb : x ≠ b := by
        rintro rfl
        exact hb (hy ▸ hxy)
      have hv := Fin.val_add_one x
      rw [← hy] at hv
      have hxb' : x.val ≠ b.val := fun h => hxb (Fin.ext h)
      have hbl := b.isLt
      rw [Fin.lt_def] at h1 ⊢
      rw [Fin.le_def] at h2 ⊢
      split at hv
      · rename_i hl
        have : x.val = n + 2 := by rw [hl]; rfl
        omega
      · omega
  have walk : ∀ u v, G.Walk u v → (a < u ∧ u ≤ b) → (a < v ∧ v ≤ b) := by
    intro u v p
    induction p with
    | nil => exact id
    | cons hadj _ ih => exact fun hu => ih (key _ _ hadj hu)
  obtain ⟨p⟩ := hc.preconnected b a
  exact lt_irrefl a (walk b a p ⟨h, le_rfl⟩).1

/-- A snapshot is a subgraph of the ring. -/
theorem snapshot_le (b : World) (d : Deletion b) :
    snapshot b d ≤ SimpleGraph.cycleGraph (b.n + 3) := by
  cases d with
  | none => exact le_rfl
  | some e => exact fun _ _ h => h.1

/-- Rounds in which two different edges are absent are at least `T` apart. -/
theorem absent_far (b : World) (T : ℕ) (s : ℕ → Deletion b)
    (hs : Graphs.IntervalConnected T (evolving b s)) (x y : Fin (b.n + 3)) (hxy : x ≠ y)
    (r r' : ℕ) (hr : r ≤ r') (hx : ¬ (snapshot b (s r)).Adj x (x + 1))
    (hy : ¬ (snapshot b (s r')).Adj y (y + 1)) : r + T ≤ r' := by
  by_contra hlt
  have h0 : (⨅ i : Fin T, evolving b s (r + i)) ≤ snapshot b (s r) :=
    iInf_le (fun i : Fin T => evolving b s (r + i)) ⟨0, by omega⟩
  have h1 : (⨅ i : Fin T, evolving b s (r + i)) ≤ snapshot b (s r') := by
    have := iInf_le (fun i : Fin T => evolving b s (r + i)) ⟨r' - r, by omega⟩
    have he : r + (r' - r) = r' := by omega
    simp only [he] at this
    exact this
  exact not_connected_of_two_absent _ (h0.trans (snapshot_le b _)) x y hxy
    (fun h => hx (h0 h)) (fun h => hy (h1 h)) (hs r)

/-! ## The upper bound -/

/-- The base node of the edge from `q` to `nextNode b q`: the edge is `{base, base + 1}`. -/
def edgeBase (b : World) (q : Fin (b.n + 3)) : Fin (b.n + 3) :=
  if b.reversed 0 then q - 1 else q

/-- If the edge from `q` to `nextNode b q` is absent from `G`, then so is the
edge `{edgeBase b q, edgeBase b q + 1}`: `edgeBase b q` is the base of that edge,
as defined by `edgeBase`. -/
theorem edgeBase_absent (b : World) (G : SimpleGraph (Fin (b.n + 3))) (q : Fin (b.n + 3))
    (h : ¬ G.Adj q (nextNode b q)) : ¬ G.Adj (edgeBase b q) (edgeBase b q + 1) := by
  unfold nextNode at h
  unfold edgeBase
  split
  · rename_i hr
    rw [ite_eq_left hr] at h
    intro h'
    apply h
    simpa using h'.symm
  · rename_i hr
    rwa [ite_eq_right hr] at h

/-- `edgeBase b` is injective: distinct nodes `q` have distinct base nodes for
the edges to their `nextNode b q` successors. -/
theorem edgeBase_injective (b : World) : Function.Injective (edgeBase b) := by
  intro x y h
  unfold edgeBase at h
  split at h
  · exact sub_left_injective h
  · exact h

section casts
open Fin.NatCast Fin.CommRing

/-- Iterating `nextNode b` fewer than `b.n + 3` times from `p` does not return
to a position reached by a smaller iteration count: for `l < j < b.n + 3`,
`(nextNode b)^[l] p ≠ (nextNode b)^[j] p`. -/
theorem iterate_nextNode_ne (b : World) (p : Fin (b.n + 3)) (l j : ℕ) (hl : l < j)
    (hj : j < b.n + 3) : (nextNode b)^[l] p ≠ (nextNode b)^[j] p := by
  rw [iterate_nextNode, iterate_nextNode]
  have hne : (l : Fin (b.n + 3)) ≠ (j : Fin (b.n + 3)) := by
    intro h
    have := congrArg Fin.val h
    rw [Fin.val_natCast, Fin.val_natCast, Nat.mod_eq_of_lt (hl.trans hj),
      Nat.mod_eq_of_lt hj] at this
    omega
  split
  · exact fun h => hne (sub_right_injective h)
  · exact fun h => hne (add_right_injective _ h)

end casts

/-- If `h : b.team = stubborn.k` and the edge from agent `i`'s position at round
`t` to its `nextNode b` successor is absent from `snapshot b (s t)`, then the
agent stays put: its position at round `t + 1` equals its position at round `t`. -/
theorem stubborn_step_blocked (b : World) (h : b.team = stubborn.k) (s : ℕ → Deletion b)
    (arbs : ArbitrationSchedule stubborn b) (t : ℕ) (i : Fin stubborn.k)
    (hadj : ¬ (snapshot b (s t)).Adj ((run stubborn b h s arbs t).pos i)
      (nextNode b ((run stubborn b h s arbs t).pos i))) :
    (run stubborn b h s arbs (t + 1)).pos i = (run stubborn b h s arbs t).pos i := by
  rw [stubborn_step]
  simp [move, hadj]

/-- `gap T = max 1 (T - 1)` is at least `1`, for every `T`. -/
theorem one_le_gap (T : ℕ) : 1 ≤ gap T := le_max_left _ _

/-- The stubborn agent has crossed `j` edges at some round `t ≤ j + B (δ − 1)`, where `B` counts the
nodes at which it waited; the last wait was at the node `l < j` and `(B − 1) · gap T ≤ l`. -/
theorem stubborn_arrival (w : IWorld) (δ : ℕ) (hδ : w.δ = some δ)
    (h : w.base.team = stubborn.k) (s : ℕ → Deletion w.base) (hs : Admissible w s)
    (arbs : ArbitrationSchedule stubborn w.base) (i : Fin stubborn.k) (p : Fin (w.base.n + 3))
    (hp : (run stubborn w.base h s arbs 0).pos i = p) (j : ℕ) (hj : j ≤ w.base.n + 2) :
    ∃ t B, (run stubborn w.base h s arbs t).pos i = (nextNode w.base)^[j] p ∧
      t ≤ j + B * (δ - 1) ∧ (B = 0 ∨ ∃ l r, l < j ∧ (B - 1) * gap w.T ≤ l ∧
        t = r + 1 + (j - l) ∧ ¬ (snapshot w.base (s r)).Adj ((nextNode w.base)^[l] p)
          (nextNode w.base ((nextNode w.base)^[l] p))) := by
  classical
  induction j with
  | zero => exact ⟨0, 0, hp, by simp, Or.inl rfl⟩
  | succ j ih =>
    obtain ⟨t, B, hpos, ht, hB⟩ := ih (by omega)
    set q := (nextNode w.base)^[j] p with hq
    rw [Function.iterate_succ_apply', ← hq]
    by_cases hadj : (snapshot w.base (s t)).Adj q (nextNode w.base q)
    · refine ⟨t + 1, B, ?_, by omega, ?_⟩
      · rw [stubborn_step_adj w.base h s arbs t i (by rw [hpos]; exact hadj), hpos]
      · rcases hB with hB | ⟨l, r, h1, h2, h3, h4⟩
        · exact Or.inl hB
        · exact Or.inr ⟨l, r, by omega, h2, by omega, h4⟩
    · have hrec : Recurrent δ (evolving w.base s) (SimpleGraph.cycleGraph (w.base.n + 3)) := by
        have := hs.2
        rw [hδ] at this
        exact this
      have hex : ∃ u, t ≤ u ∧ (snapshot w.base (s u)).Adj q (nextNode w.base q) := by
        obtain ⟨u, h1, _, h3⟩ := hrec t q _ (cycle_adj_nextNode w.base q)
        exact ⟨u, h1, h3⟩
      obtain ⟨htu, hu⟩ := Nat.find_spec hex
      have hmin : ∀ r, t ≤ r → r < Nat.find hex →
          ¬ (snapshot w.base (s r)).Adj q (nextNode w.base q) :=
        fun r h1 h2 h3 => Nat.find_min hex h2 ⟨h1, h3⟩
      have hud : Nat.find hex < t + δ := by
        obtain ⟨u, h1, h2, h3⟩ := hrec t q _ (cycle_adj_nextNode w.base q)
        exact lt_of_le_of_lt (Nat.find_min' hex ⟨h1, h3⟩) h2
      generalize Nat.find hex = u at htu hu hmin hud
      have htu' : t < u := lt_of_le_of_ne htu (by rintro rfl; exact hadj hu)
      have wait : ∀ r, t + r ≤ u → (run stubborn w.base h s arbs (t + r)).pos i = q := by
        intro r
        induction r with
        | zero => exact fun _ => hpos
        | succ r ihr =>
          intro hr
          have hr' := ihr (by omega)
          rw [← Nat.add_assoc, stubborn_step_blocked w.base h s arbs (t + r) i
            (by rw [hr']; exact hmin _ (by omega) (by omega)), hr']
      have hposu : (run stubborn w.base h s arbs u).pos i = q := by
        have := wait (u - t) (by omega)
        rwa [show t + (u - t) = u by omega] at this
      refine ⟨u + 1, B + 1, ?_, ?_, Or.inr ⟨j, u - 1, by omega, ?_, by omega,
        hmin _ (by omega) (by omega)⟩⟩
      · rw [stubborn_step_adj w.base h s arbs u i (by rw [hposu]; exact hu), hposu]
      · rw [Nat.succ_mul]; omega
      · rw [Nat.add_sub_cancel]
        rcases hB with rfl | ⟨l, r, h1, h2, h3, h4⟩
        · simp
        · have hfar := absent_far w.base w.T s hs.1 _ _
            ((edgeBase_injective w.base).ne (iterate_nextNode_ne w.base p l j h1 (by omega)))
            r t (by omega) (edgeBase_absent _ _ _ h4) (edgeBase_absent _ _ _ hadj)
          have hg : gap w.T ≤ j - l := by unfold gap; omega
          cases B with
          | zero => simp
          | succ B =>
            rw [Nat.add_sub_cancel] at h2
            rw [Nat.succ_mul]; omega

/-- **[Ilcinkas2018Ring] Theorem 3** (p. 1158): the stubborn agent explores every δ-recurrent
T-interval-connected ring within `upperTime`. -/
theorem stubborn_upperTime (w : IWorld) (δ : ℕ) (hδ : w.δ = some δ) :
    UniformExplore stubborn w (upperTime (w.base.n + 3) w.T δ) := by
  intro h s hs arbs v
  let i : Fin stubborn.k := ⟨0, by decide⟩
  obtain ⟨j, hj, hjv⟩ := exists_iterate_nextNode w.base ((run stubborn w.base h s arbs 0).pos i) v
  obtain ⟨t, B, hpos, ht, hB⟩ := stubborn_arrival w δ hδ h s hs arbs i _ rfl j hj
  refine ⟨t, ht.trans ?_, i, hpos.trans hjv⟩
  have hg := one_le_gap w.T
  have hBle : B ≤ ((w.base.n + 3 - 1) + gap w.T - 1) / gap w.T := by
    rw [Nat.le_div_iff_mul_le hg]
    rcases hB with rfl | ⟨l, r, h1, h2, -, -⟩
    · simp
    · cases B with
      | zero => simp
      | succ B =>
        rw [Nat.add_sub_cancel] at h2
        rw [Nat.succ_mul]; omega
  unfold upperTime
  exact Nat.add_le_add (by omega) (Nat.mul_le_mul_right _ hBle)

/-- The upper row: one agent, knowing nothing, explores within `upperTime`. -/
theorem ilcinkasUpper : IlcinkasUpper ℕ :=
  ⟨stubborn, rfl, fun w _ _ δ _ hδ => stubborn_upperTime w δ hδ⟩

/-! ## The adversary of the lower bound, on positions in `ℤ` -/

/-- The adversary's record: the lifted position `z` of the agent, the visited interval
`[-lo, hi]`, and the number `c` of consecutive rounds the current edge has been absent. -/
structure Adv where
  z : ℤ
  hi : ℕ
  lo : ℕ
  c : ℕ

/-- The agent at `z` tries to cross, outwards, one of the edges the adversary may remove. -/
def Blk (G : ℕ) (z d : ℤ) : Prop :=
  (d = 1 ∧ 2 ≤ z ∧ (G : ℤ) ∣ z - 1) ∨ (d = -1 ∧ z ≤ 0 ∧ (G : ℤ) ∣ z)

/-- The adversary removes the edge: a node is unvisited, recurrence allows one more absence, and
the edge is one of its own. -/
def Stop (n δ G : ℕ) (S : Adv) (d : ℤ) : Prop :=
  S.hi + S.lo < n + 2 ∧ S.c + 1 < δ ∧ Blk G S.z d

open Classical in
/-- One round of the adversary's record when the agent tries to move by `d`. -/
noncomputable def adv (n δ G : ℕ) (S : Adv) (d : ℤ) : Adv :=
  if Stop n δ G S d then { S with c := S.c + 1 }
  else ⟨S.z + d, max S.hi (S.z + d).toNat, max S.lo (-(S.z + d)).toNat, 0⟩

/-- When the adversary stops the agent, `Stop n δ G S d` holds, one round of
`adv` leaves the lifted position `z`, the visited interval `[-S.lo, S.hi]` and
the parameters unchanged, and increments only the consecutive-absence count
`c` to `S.c + 1`. -/
theorem adv_stop {n δ G : ℕ} {S : Adv} {d : ℤ} (h : Stop n δ G S d) :
    adv n δ G S d = { S with c := S.c + 1 } := ite_eq_left h

/-- When the adversary does not stop the agent (`¬ Stop n δ G S d`), one round
of `adv` moves the lifted position from `S.z` to `S.z + d`, enlarges the
visited interval to `[-max S.lo (-(S.z + d)).toNat, max S.hi (S.z + d).toNat]`,
and resets the consecutive-absence count `c` to `0`. -/
theorem adv_go {n δ G : ℕ} {S : Adv} {d : ℤ} (h : ¬ Stop n δ G S d) :
    adv n δ G S d =
      ⟨S.z + d, max S.hi (S.z + d).toNat, max S.lo (-(S.z + d)).toNat, 0⟩ := ite_eq_right h

/-- The number of removable edges inside the visited interval `[-lo, hi]`. -/
def cnt (G hi lo : ℕ) : ℕ := (hi - 2) / G + (lo + G - 1) / G

/-- Extending the visited interval on the right by one, from `hi` to `hi + 1`,
increases `cnt G · lo` by at most one. -/
theorem cnt_hi_le (G hi lo : ℕ) : cnt G (hi + 1) lo ≤ cnt G hi lo + 1 := by
  unfold cnt
  have : (hi + 1 - 2) / G ≤ (hi - 2 + 1) / G := Nat.div_le_div_right (by omega)
  have h2 := Nat.succ_div (a := hi - 2) (b := G)
  split at h2 <;> omega

/-- Extending the visited interval on the right by one does not change `cnt`
when the new right endpoint is not a removable edge: `¬ (2 ≤ hi ∧ (G : ℤ) ∣ (hi : ℤ) - 1)`. -/
theorem cnt_hi_eq (G hi lo : ℕ) (h : ¬ (2 ≤ hi ∧ (G : ℤ) ∣ (hi : ℤ) - 1)) :
    cnt G (hi + 1) lo = cnt G hi lo := by
  unfold cnt
  by_cases h2 : 2 ≤ hi
  · have hd : ¬ G ∣ hi - 2 + 1 := by
      intro hd
      apply h
      refine ⟨h2, ?_⟩
      have := Int.natCast_dvd_natCast.mpr hd
      rwa [show ((hi - 2 + 1 : ℕ) : ℤ) = (hi : ℤ) - 1 by omega] at this
    have hs := Nat.succ_div (a := hi - 2) (b := G)
    rw [ite_eq_right hd] at hs
    rw [show hi + 1 - 2 = hi - 2 + 1 by omega, hs, Nat.add_zero]
  · rw [show hi + 1 - 2 = 0 by omega, show hi - 2 = 0 by omega]

/-- Extending the visited interval on the left by one, from `lo` to `lo + 1`,
increases `cnt G hi ·` by at most one, provided `1 ≤ G`. -/
theorem cnt_lo_le (G hi lo : ℕ) (hG : 1 ≤ G) : cnt G hi (lo + 1) ≤ cnt G hi lo + 1 := by
  unfold cnt
  have h2 := Nat.succ_div (a := lo + G - 1) (b := G)
  rw [show lo + 1 + G - 1 = lo + G - 1 + 1 by omega]
  split at h2 <;> omega

/-- Extending the visited interval on the left by one does not change `cnt`
when `1 ≤ G` and the new left endpoint is not a removable edge:
`¬ (G : ℤ) ∣ -(lo : ℤ)`. -/
theorem cnt_lo_eq (G hi lo : ℕ) (hG : 1 ≤ G) (h : ¬ (G : ℤ) ∣ -(lo : ℤ)) :
    cnt G hi (lo + 1) = cnt G hi lo := by
  unfold cnt
  have hd : ¬ G ∣ lo + G - 1 + 1 := by
    rw [show lo + G - 1 + 1 = lo + G by omega, Nat.dvd_add_self_right]
    exact fun hd => h ((Int.natCast_dvd_natCast.mpr hd).neg_right)
  have h2 := Nat.succ_div (a := lo + G - 1) (b := G)
  rw [ite_eq_right hd] at h2
  rw [show lo + 1 + G - 1 = lo + G - 1 + 1 by omega, h2, Nat.add_zero]

/-- Once every node is visited, at least `⌊n / G⌋` removable edges have been crossed. -/
theorem le_cnt (n G hi lo : ℕ) (hG : 1 ≤ G) (h : n + 2 ≤ hi + lo) : n / G ≤ cnt G hi lo := by
  unfold cnt
  apply Nat.le_of_lt_succ
  rw [Nat.div_lt_iff_lt_mul hG]
  have h1 := Nat.lt_mul_div_succ (hi - 2) hG
  have h2 := Nat.lt_mul_div_succ (lo + G - 1) hG
  generalize (hi - 2) / G = x at *
  generalize (lo + G - 1) / G = y at *
  have : (x + y).succ * G + G = G * (x + 1) + G * (y + 1) := by rw [Nat.succ_eq_add_one]; ring
  omega

/-- The removable edges are at least `G` apart. -/
theorem blk_eq {G : ℕ} {z z' d d' : ℤ} (h : Blk G z d) (h' : Blk G z' d')
    (hlt : |z' - z| < G) : z' = z ∧ d' = d := by
  have habs := abs_lt.mp hlt
  rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;> rcases h' with ⟨h1', h2', h3'⟩ | ⟨h1', h2', h3'⟩
  · have hd : (G : ℤ) ∣ z' - z := by
      have := dvd_sub h3' h3
      rwa [show z' - 1 - (z - 1) = z' - z by ring] at this
    have := Int.eq_zero_of_abs_lt_dvd hd hlt
    omega
  · have := Int.le_of_dvd (by omega) h3
    omega
  · have := Int.le_of_dvd (by omega) h3'
    omega
  · have := Int.eq_zero_of_abs_lt_dvd (dvd_sub h3' h3) hlt
    omega

section sequence

variable {n δ G : ℕ} {S : ℕ → Adv} {D : ℕ → ℤ}

/-- Along a sequence `S` starting from `S 0 = ⟨0, 0, 0, 0⟩` and updated by
`S (t + 1) = adv n δ G (S t) (D t)`, the lifted position always lies inside
the visited interval: `-((S t).lo : ℤ) ≤ (S t).z ∧ (S t).z ≤ (S t).hi`. -/
theorem adv_range (h0 : S 0 = ⟨0, 0, 0, 0⟩) (hS : ∀ t, S (t + 1) = adv n δ G (S t) (D t))
    (t : ℕ) : -((S t).lo : ℤ) ≤ (S t).z ∧ (S t).z ≤ (S t).hi := by
  induction t with
  | zero => rw [h0]; simp
  | succ t ih =>
    rw [hS]
    by_cases h : Stop n δ G (S t) (D t)
    · rw [adv_stop h]; exact ih
    · rw [adv_go h]
      dsimp only
      omega

theorem adv_mono (hS : ∀ t, S (t + 1) = adv n δ G (S t) (D t)) :
    Monotone (fun t => (S t).hi) ∧ Monotone (fun t => (S t).lo) := by
  constructor <;> refine monotone_nat_of_le_succ fun t => ?_ <;> rw [hS] <;>
    by_cases h : Stop n δ G (S t) (D t)
  · rw [adv_stop h]
  · rw [adv_go h]; exact le_max_left _ _
  · rw [adv_stop h]
  · rw [adv_go h]; exact le_max_left _ _

theorem adv_disp (hD : ∀ t, D t = 0 ∨ D t = 1 ∨ D t = -1)
    (hS : ∀ t, S (t + 1) = adv n δ G (S t) (D t)) (t r : ℕ) :
    |(S (t + r)).z - (S t).z| ≤ r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [← Nat.add_assoc, hS]
    have hd := hD (t + r)
    rw [abs_le] at ih ⊢
    by_cases h : Stop n δ G (S (t + r)) (D (t + r))
    · rw [adv_stop h]; dsimp only; push_cast; omega
    · rw [adv_go h]; dsimp only; push_cast; omega

/-- **The potential**: while a node is unvisited, the elapsed time is at least the length of the
visited interval plus `δ − 1` for each removable edge inside it plus the current wait; when all
nodes are visited, at least `n + 2 + ⌊n / G⌋ (δ − 1)` rounds have passed. -/
theorem time_inv (hG : 1 ≤ G) (h0 : S 0 = ⟨0, 0, 0, 0⟩)
    (hD : ∀ t, D t = 0 ∨ D t = 1 ∨ D t = -1)
    (hS : ∀ t, S (t + 1) = adv n δ G (S t) (D t)) (t : ℕ) :
    ((S t).hi + (S t).lo < n + 2 ∧
      (S t).hi + (S t).lo + cnt G (S t).hi (S t).lo * (δ - 1) + (S t).c ≤ t) ∨
    n + 2 + n / G * (δ - 1) ≤ t := by
  induction t with
  | zero =>
    left
    rw [h0]
    have : cnt G 0 0 = 0 := by
      unfold cnt
      rw [Nat.div_eq_of_lt (by omega : 0 - 2 < G), Nat.div_eq_of_lt (by omega : 0 + G - 1 < G)]
    simp [this]
  | succ t ih =>
    rcases ih with ⟨h1, h2⟩ | h
    swap
    · right; omega
    have hr := adv_range h0 hS t
    have hd := hD t
    rw [hS]
    generalize S t = A at *
    generalize D t = d at *
    by_cases h : Stop n δ G A d
    · left
      rw [adv_stop h]
      exact ⟨h1, by dsimp only; omega⟩
    rw [adv_go h]
    dsimp only
    -- the new interval costs at most one more round than the time so far
    have key : ∀ hi' lo', hi' + lo' + cnt G hi' lo' * (δ - 1) ≤ t + 1 →
        (hi' + lo' < n + 2 ∧ hi' + lo' + cnt G hi' lo' * (δ - 1) + 0 ≤ t + 1) ∨
          n + 2 + n / G * (δ - 1) ≤ t + 1 := by
      intro hi' lo' hle
      by_cases hlt : hi' + lo' < n + 2
      · exact Or.inl ⟨hlt, by omega⟩
      · right
        have := Nat.mul_le_mul_right (δ - 1) (le_cnt n G hi' lo' hG (by omega))
        omega
    apply key
    by_cases hhi : A.z + d ≤ A.hi
    · by_cases hlo : -(A.lo : ℤ) ≤ A.z + d
      · rw [max_eq_left (by omega), max_eq_left (by omega)]
        omega
      · -- a new node counter-clockwise
        have hz : A.z = -(A.lo : ℤ) := by omega
        have hd1 : d = -1 := by omega
        rw [max_eq_left (by omega : (A.z + d).toNat ≤ A.hi),
          show max A.lo (-(A.z + d)).toNat = A.lo + 1 by omega]
        by_cases hdv : (G : ℤ) ∣ -(A.lo : ℤ)
        · have hc : δ ≤ A.c + 1 := by
            by_contra hc
            exact h ⟨h1, by omega, Or.inr ⟨hd1, by omega, by rw [hz]; exact hdv⟩⟩
          have := Nat.mul_le_mul_right (δ - 1) (cnt_lo_le G A.hi A.lo hG)
          rw [Nat.succ_mul] at this
          omega
        · rw [cnt_lo_eq G A.hi A.lo hG hdv]
          omega
    · -- a new node clockwise
      have hz : A.z = (A.hi : ℤ) := by omega
      have hd1 : d = 1 := by omega
      rw [max_eq_left (by omega : (-(A.z + d)).toNat ≤ A.lo),
        show max A.hi (A.z + d).toNat = A.hi + 1 by omega]
      by_cases hdv : 2 ≤ A.hi ∧ (G : ℤ) ∣ (A.hi : ℤ) - 1
      · have hc : δ ≤ A.c + 1 := by
          by_contra hc
          exact h ⟨h1, by omega, Or.inl ⟨hd1, by omega, by rw [hz]; exact hdv.2⟩⟩
        have := Nat.mul_le_mul_right (δ - 1) (cnt_hi_le G A.hi A.lo)
        rw [Nat.succ_mul] at this
        omega
      · rw [cnt_hi_eq G A.hi A.lo hdv]
        omega

/-- Two removals less than `T` rounds apart remove the same edge. -/
theorem stop_same {T : ℕ} (hD : ∀ t, D t = 0 ∨ D t = 1 ∨ D t = -1)
    (hS : ∀ t, S (t + 1) = adv n δ (gap T) (S t) (D t)) (r r' : ℕ) (hr : r ≤ r')
    (hr' : r' < r + T) (h : Stop n δ (gap T) (S r) (D r)) (h' : Stop n δ (gap T) (S r') (D r')) :
    (S r').z = (S r).z ∧ D r' = D r := by
  rcases Nat.eq_or_lt_of_le hr with rfl | hlt
  · exact ⟨rfl, rfl⟩
  apply blk_eq h.2.2 h'.2.2
  have hd := adv_disp hD hS (r + 1) (r' - (r + 1))
  rw [show r + 1 + (r' - (r + 1)) = r' by omega, hS r, adv_stop h] at hd
  refine lt_of_le_of_lt hd ?_
  have : r' - (r + 1) < gap T := by unfold gap; omega
  exact_mod_cast this

/-- The adversary never removes an edge in `δ` consecutive rounds. -/
theorem exists_not_stop (hδ : 1 ≤ δ) (hS : ∀ t, S (t + 1) = adv n δ G (S t) (D t)) (t : ℕ) :
    ∃ r, t ≤ r ∧ r < t + δ ∧ ¬ Stop n δ G (S r) (D r) := by
  by_contra hcon
  have hall : ∀ r, t ≤ r → r < t + δ → Stop n δ G (S r) (D r) := by
    intro r h1 h2
    by_contra h3
    exact hcon ⟨r, h1, h2, h3⟩
  have hc : ∀ r, r < δ → r ≤ (S (t + r)).c := by
    intro r
    induction r with
    | zero => exact fun _ => Nat.zero_le _
    | succ r ih =>
      intro hr
      have := ih (by omega)
      rw [← Nat.add_assoc, hS, adv_stop (hall (t + r) (by omega) (by omega))]
      dsimp only
      omega
  have h1 := hc (δ - 1) (by omega)
  have h2 := (hall (t + (δ - 1)) (by omega) (by omega)).2.1
  omega

end sequence

/-! ## The adversary against an agent of the engine -/

section engine

open Fin.NatCast Fin.IntCast Fin.CommRing

variable {State : Type}

/-- The direction of an action: port 0 is clockwise in the reference orientation. -/
def dir : Action → ℤ
  | .port0 => 1
  | .port1 => -1
  | _ => 0

theorem dir_cases (x : Action) : dir x = 0 ∨ dir x = 1 ∨ dir x = -1 := by
  cases x <;> simp [dir]

/-- The instance of the lower bound: one agent at node 0 of `C_{n+3}`, reference orientation, the
exact ring size announced. -/
abbrev ringW (n : ℕ) : World where
  n := n
  team := 1
  start := fun _ => 0

/-- A round of a single agent: its request is always granted. -/
theorem single_step (a : Algorithm State) (n : ℕ) (hk : a.k = 1) (d : Deletion (ringW n))
    (c : Config a (ringW n)) (arb : Arbitration a (ringW n) c) (i : Fin a.k) :
    (step a (ringW n) d c arb).pos i =
      move (snapshot (ringW n) d) (c.pos i) (request (c.pos i) (proposed a (ringW n) c i).2) := by
  classical
  have hsub : ∀ j : Fin a.k, j = i := fun j => Fin.ext (by omega)
  have hreq : agentRequest (ringW n) i (c.pos i) (proposed a (ringW n) c i).2 =
      request (c.pos i) (proposed a (ringW n) c i).2 := by simp [agentRequest]
  by_cases hg : granted a (ringW n) c arb i
  · rw [step_pos_granted _ _ _ _ _ _ hg, hreq]
  · have hnone : desiredPort (ringW n) i (proposed a (ringW n) c i).2 = none := by
      cases hp : desiredPort (ringW n) i (proposed a (ringW n) c i).2 with
      | none => rfl
      | some p =>
        exact absurd ⟨p, hp, arbitration_of_unique a (ringW n) c arb _ _ i
          ⟨rfl, hp, fun j hj => absurd (hsub j) hj⟩ (fun j _ => hsub j)⟩ hg
    have hpos : (step a (ringW n) d c arb).pos i = c.pos i := by simp [step, hg]
    rw [hpos]
    cases hact : (proposed a (ringW n) c i).2 <;> rw [hact] at hnone <;>
      simp [desiredPort, request, move] at hnone ⊢

open Classical in
/-- The edge the adversary removes in a round. -/
noncomputable def del (n δ G : ℕ) (S : Adv) (d : ℤ) : Deletion (ringW n) :=
  if Stop n δ G S d then some ((S.z : Fin (n + 3)), ((S.z + d : ℤ) : Fin (n + 3))) else none

/-- The execution against the adversary, together with the adversary's record. -/
noncomputable def duel (a : Algorithm State) (n δ G : ℕ) (h : (ringW n).team = a.k)
    (i : Fin a.k) : ℕ → Config a (ringW n) × Adv
  | 0 => (initialConfig a (ringW n) h, ⟨0, 0, 0, 0⟩)
  | t + 1 =>
    (step a (ringW n)
        (del n δ G (duel a n δ G h i t).2
          (dir (proposed a (ringW n) (duel a n δ G h i t).1 i).2))
        (duel a n δ G h i t).1
        (prioritySchedule a (ringW n) t (duel a n δ G h i t).1),
      adv n δ G (duel a n δ G h i t).2
        (dir (proposed a (ringW n) (duel a n δ G h i t).1 i).2))

/-- The direction the agent tries in round `t`. -/
noncomputable def duelDir (a : Algorithm State) (n δ G : ℕ) (h : (ringW n).team = a.k)
    (i : Fin a.k) (t : ℕ) : ℤ :=
  dir (proposed a (ringW n) (duel a n δ G h i t).1 i).2

/-- The adversary's schedule. -/
noncomputable def duelSchedule (a : Algorithm State) (n δ G : ℕ) (h : (ringW n).team = a.k)
    (i : Fin a.k) (t : ℕ) : Deletion (ringW n) :=
  del n δ G (duel a n δ G h i t).2 (duelDir a n δ G h i t)

theorem duel_run (a : Algorithm State) (n δ G : ℕ) (h : (ringW n).team = a.k) (i : Fin a.k)
    (t : ℕ) : run a (ringW n) h (duelSchedule a n δ G h i) (prioritySchedule a (ringW n)) t =
      (duel a n δ G h i t).1 := by
  induction t with
  | zero => rfl
  | succ t ih => rw [run, ih]; rfl

/-- The lifted position is the agent's node. -/
theorem duel_pos (a : Algorithm State) (n δ G : ℕ) (h : (ringW n).team = a.k) (i : Fin a.k)
    (t : ℕ) : (duel a n δ G h i t).1.pos i = (((duel a n δ G h i t).2.z : ℤ) : Fin (n + 3)) := by
  induction t with
  | zero => simp [duel, initialConfig]
  | succ t ih =>
    rw [duel]
    dsimp only
    rw [single_step a n h.symm, ih]
    generalize (proposed a (ringW n) (duel a n δ G h i t).1 i).2 = act
    generalize (duel a n δ G h i t).2 = A
    by_cases hst : Stop n δ G A (dir act)
    · rw [adv_stop hst, del, ite_eq_left hst]
      cases act <;> simp [request, move, snapshot, deleteEdge, dir, sub_eq_add_neg]
    · rw [adv_go hst, del, ite_eq_right hst]
      cases act with
      | stay | terminate => simp [request, move, dir]
      | port0 =>
        have := request_is_cycle_edge (A.z : Fin (n + 3)) _ .port0 rfl
        simp [request, move, snapshot, dir, this]
      | port1 =>
        have := request_is_cycle_edge (A.z : Fin (n + 3)) _ .port1 rfl
        rw [sub_eq_add_neg] at this
        simp [request, move, snapshot, dir, this, sub_eq_add_neg]

theorem duelSchedule_admissible (a : Algorithm State) (n T δ : ℕ) (hδ : 1 ≤ δ)
    (h : (ringW n).team = a.k) (i : Fin a.k) :
    Admissible ⟨ringW n, T, some δ⟩ (duelSchedule a n δ (gap T) h i) := by
  have hD : ∀ t, duelDir a n δ (gap T) h i t = 0 ∨ duelDir a n δ (gap T) h i t = 1 ∨
      duelDir a n δ (gap T) h i t = -1 := fun t => dir_cases _
  have hS : ∀ t, (duel a n δ (gap T) h i (t + 1)).2 =
      adv n δ (gap T) (duel a n δ (gap T) h i t).2 (duelDir a n δ (gap T) h i t) := fun _ => rfl
  constructor
  · intro t
    have hex : ∃ d : Deletion (ringW n), ∀ j : Fin T,
        snapshot (ringW n) d ≤ snapshot (ringW n) (duelSchedule a n δ (gap T) h i (t + j)) := by
      by_cases hst : ∃ j : Fin T, Stop n δ (gap T) (duel a n δ (gap T) h i (t + j)).2
          (duelDir a n δ (gap T) h i (t + j))
      · obtain ⟨j0, hj0⟩ := hst
        refine ⟨duelSchedule a n δ (gap T) h i (t + j0), fun j => ?_⟩
        by_cases hj : Stop n δ (gap T) (duel a n δ (gap T) h i (t + j)).2
          (duelDir a n δ (gap T) h i (t + j))
        · have hsame : (duel a n δ (gap T) h i (t + j)).2.z = (duel a n δ (gap T) h i (t + j0)).2.z ∧
              duelDir a n δ (gap T) h i (t + j) = duelDir a n δ (gap T) h i (t + j0) := by
            have b1 := j.isLt
            have b2 := j0.isLt
            rcases le_total j0.val j.val with hle | hle
            · exact stop_same (S := fun t => (duel a n δ (gap T) h i t).2) hD hS _ _
                (by omega) (by omega) hj0 hj
            · have := stop_same (S := fun t => (duel a n δ (gap T) h i t).2) hD hS (t + j) (t + j0)
                (by omega) (by omega) hj hj0
              exact ⟨this.1.symm, this.2.symm⟩
          unfold duelSchedule del
          rw [ite_eq_left hj, ite_eq_left hj0, hsame.1, hsame.2]
        · have : duelSchedule a n δ (gap T) h i (t + j) = none := ite_eq_right hj
          rw [this]
          exact snapshot_le _ _
      · refine ⟨none, fun j => ?_⟩
        have : duelSchedule a n δ (gap T) h i (t + j) = none := ite_eq_right fun hj => hst ⟨j, hj⟩
        rw [this]
    obtain ⟨d, hd⟩ := hex
    exact (snapshot_connected (ringW n) d).mono (le_iInf hd)
  · intro t x y hxy
    obtain ⟨r, h1, h2, h3⟩ := exists_not_stop (S := fun t => (duel a n δ (gap T) h i t).2) hδ hS t
    refine ⟨r, h1, h2, ?_⟩
    have : duelSchedule a n δ (gap T) h i r = none := ite_eq_right h3
    change (snapshot (ringW n) (duelSchedule a n δ (gap T) h i r)).Adj x y
    rw [this]
    exact hxy

/-- **[Ilcinkas2018Ring] Theorem 4** (p. 1158), for agents with any state type. -/
theorem ilcinkasLower (State : Type) : IlcinkasLower State := by
  intro n T δ _ hδ a hk
  refine ⟨⟨ringW n, T, some δ⟩, rfl, rfl, rfl, rfl, rfl, fun hu => ?_⟩
  have h : (ringW n).team = a.k := hk.symm
  let i : Fin a.k := ⟨0, by omega⟩
  let S := fun t => (duel a n δ (gap T) h i t).2
  have hD : ∀ t, duelDir a n δ (gap T) h i t = 0 ∨ duelDir a n δ (gap T) h i t = 1 ∨
      duelDir a n δ (gap T) h i t = -1 := fun t => dir_cases _
  have hS : ∀ t, S (t + 1) = adv n δ (gap T) (S t) (duelDir a n δ (gap T) h i t) := fun _ => rfl
  have hlow : lowerTime (n + 3) T δ = n + 2 + n / gap T * (δ - 1) := rfl
  set L := lowerTime (n + 3) T δ - 1 with hL
  have hlt : (S L).hi + (S L).lo < n + 2 := by
    rcases time_inv (S := S) (one_le_gap T) rfl hD hS L with h1 | h1
    · exact h1.1
    · omega
  obtain ⟨t, ht, j, hj⟩ := hu h (duelSchedule a n δ (gap T) h i)
    (duelSchedule_admissible a n T δ hδ h i) (prioritySchedule a (ringW n))
    ((((S L).hi + 1 : ℤ)) : Fin (n + 3))
  have hji : j = i := Fin.ext (by omega)
  rw [hji, duel_run, duel_pos] at hj
  have hdvd := ((CharP.intCast_eq_intCast (Fin (n + 3)) (n + 3)).mp hj).dvd
  have hr := adv_range (S := S) rfl hS t
  have h1 : (S t).hi ≤ (S L).hi := (adv_mono hS).1 ht
  have h2 : (S t).lo ≤ (S L).lo := (adv_mono hS).2 ht
  have hz : (duel a n δ (gap T) h i t).2.z = (S t).z := rfl
  rw [hz] at hdvd
  have := Int.le_of_dvd (by omega) hdvd
  push_cast at this
  omega

end engine

/-! ## The rows -/

/-- **Row** `obligation_Ilcinkas2018Ring_dynamic_ring_0` ([Ilcinkas2018Ring] Thm 3 p. 1158). -/
theorem obligation_Ilcinkas2018Ring_dynamic_ring_0_at_model :
    Claims.exploration.obligation_Ilcinkas2018Ring_dynamic_ring_0_at_model :=
  ilcinkasUpper

/-- **Row** `obligation_lb_Ilcinkas2018Ring_dynamic_ring_0` ([Ilcinkas2018Ring] Thm 4 p. 1158). -/
theorem obligation_lb_Ilcinkas2018Ring_dynamic_ring_0_at_model :
    Claims.exploration.obligation_lb_Ilcinkas2018Ring_dynamic_ring_0_at_model :=
  RowsDynamicRingSeeing.ilcinkasLowerSeeing ℕ

end MobilityMatters.Survey.Exploration.RowsDynamicRing
