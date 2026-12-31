module

public import MobilityMatters.Survey.Exploration.TreeLog.Tour
public import MobilityMatters.Survey.Rendezvous.TreeLabelLower
public import MobilityMatters.Survey.Rendezvous.RingUpper
public import MobilityMatters.Survey.Rendezvous.Shared.KInstancetimedLe
public import MobilityMatters.Graphs.PortGraphMask

@[expose] public section

/-!
# Labelled rendezvous in trees in `O(n + log λ)` rounds (12 Nov 2026)

Rows 5 and 25 of `verify/survey/rendezvous.md`: `obligation_Dessmark2006Deterministic_labelled_trees_0`
([Dessmark2006Deterministic] Theorem 2.2, `O(n + log λ)`) and
`obligation_optimal_time_labelled_trees` (`Θ`, lower half row 24, `TreeLabelLower`).

**The model** (since 12 Nov 2026, defect queue item 31).  `model_labelled_trees` is assembled by
`Compose.composeDelay`: the timing is `sync` with `start = delay`, so each agent has a
wake-up round chosen by the adversary (`IsDelayedFSync`); a dormant agent stays at its start and
can be met, and time is counted from the later start.  The rows are proved under **any** delay.

**The algorithm** (Rendezvous-in-Trees, §2 of the source, with its Procedure Extend-Labels):

1. **Explore** by the basic walk (leave by the port after the one entered by), keeping the stack of
   the ports from the start to the current node (`stk`: push on a new edge, pop on the edge back);
   the stack is the non-backtracking address of the node.  The walk is back on its first dart
   exactly after `L = 2(n − 1)` rounds (`tourLen_eq`), which the agent detects (at the start, empty
   stack, next port `0`).
2. **Plan**: the eccentricity of each recorded address, with the distance
   `|a| + |b| − 2 lcp(a, b)` (`dist_addr`); the centre is one node or two adjacent ones
   (`centre_adj`).  Go to the shorter centre address.
3. **Label phase**: if the centre is an edge, cross the central edge in the rounds where the
   Extend-Labels sequence of the label is `1` (`ext`, §5b; two distinct labels' sequences differ
   at some position under every shift `τ`, `ext_differ`).

**The meeting** (§9, `solo_meet_delay`): if the delay is at least the earlier agent's tour, that
tour passes the later agent's start while it is dormant; otherwise the parity of the crossings of
the central edge (`parQ`) changes at the first position where the two shifted sequences differ, and
the agents are on one node.  Time from the later start: at most `4 (n + ⌊log₂ λ⌋ + 1)`
(`t_time_le`).

§5 (`code`, `code_differ`) is the label code of the first, simultaneous-start version (each bit
twice, then `0 1`).  It is **no longer used** by the rows, which use `ext`; it is kept because it
is a correct lemma about codes and costs nothing.
-/

namespace MobilityMatters.Survey.Rendezvous.TreeUpper

open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Survey.Exploration.ChooseNextTree
open MobilityMatters.Survey.Exploration.TreeLog
open MobilityMatters.Survey.Exploration.TreePolylog
open MobilityMatters.Survey.Rendezvous.LabelledArbitrary

/-! ## 1. The length of the tour -/

section tour

variable {V : Type*} {D : ℕ} {G : PortGraph V D}

/-- A `PortGraph` on a finite vertex type has finitely many darts: a dart is a node together
with a port below its degree, so finiteness of `V` gives finiteness of `Dart G`. -/
instance dartFintype [Fintype V] : Fintype (Dart G) := by
  unfold Dart; infer_instance

/-- Darts as a sigma type. -/
def dartEquiv : Dart G ≃ (Σ v : V, {p : Fin D // p.val < G.degree v}) where
  toFun d := ⟨d.1.1, ⟨d.1.2, d.2⟩⟩
  invFun x := ⟨(x.1, x.2.1), x.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The number of darts of `G` is the sum of the degrees of its nodes.

A dart is a pair `(v, p)` with `p` a valid port at `v`, i.e. `p.val < G.degree v`;
the bijection `dartEquiv` identifies darts with pairs `(v, p)` over all nodes `v`.
No compatibility with a graph `H` is needed, only finiteness of `V`. -/
theorem card_dart [Fintype V] : Fintype.card (Dart G) = ∑ v, G.degree v := by
  rw [Fintype.card_congr dartEquiv, Fintype.card_sigma]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Fintype.card_subtype, Fin.card_filter_val_lt]
  exact min_eq_right (G.degree_le v)

variable [Fintype V] [DecidableEq V] {H : SimpleGraph V} [DecidableRel H.Adj] (ht : H.IsTree)
  (compat : ∀ v w, H.Adj v w ↔ ∃ p : Fin D, p.val < G.degree v ∧ G.nbr v p = w)

include compat in
/-- **The ports of a node are its neighbours.** -/
theorem degree_eq (v : V) : G.degree v = H.degree v := by
  have h1 : H.neighborFinset v =
      (Finset.univ.filter (fun p : Fin D => p.val < G.degree v)).image (G.nbr v) := by
    ext u
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and, compat]
  rw [← SimpleGraph.card_neighborFinset_eq_degree, h1, Finset.card_image_of_injOn]
  · rw [Fin.card_filter_val_lt]; exact (min_eq_right (G.degree_le v)).symm
  · intro p hp q hq hpq
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hp hq
    by_contra hne
    exact G.nbr_inj v p q hp hq hne hpq

include ht compat in
/-- **The tour has `2(n − 1)` steps.** -/
theorem tourLen_eq (s : V) (h0 : 0 < G.degree s) :
    tourLen s h0 = 2 * (Fintype.card V - 1) := by
  have hbij : Function.Bijective (fun i : Fin (tourLen s h0) => wk G (dart0 s h0) i.val) :=
    ⟨fun i j h => Fin.ext (wk_inj s h0 i.2 j.2 h),
     fun d => let ⟨i, hi, hd⟩ := exists_idx s h0 ht compat d; ⟨⟨i, hi⟩, hd⟩⟩
  have h1 := Fintype.card_of_bijective hbij
  rw [Fintype.card_fin] at h1
  rw [h1, card_dart]
  have h2 : ∑ v, G.degree v = ∑ v, H.degree v :=
    Finset.sum_congr rfl fun v _ => degree_eq compat v
  rw [h2, SimpleGraph.sum_degrees_eq_twice_card_edges]
  have h3 := ht.card_edgeFinset
  omega

end tour

/-! ## 2. The stack of the depth-first walk -/

section stack

variable {V : Type*} {D : ℕ} (G : PortGraph V D)

/-- The (port, arrival port) pairs of a walk. -/
def pairs : V → List (Fin D) → List (Fin D × Fin D)
  | _, [] => []
  | u, q :: l => (q, G.rev u q) :: pairs (G.nbr u q) l

variable {G}

/-- Appending one port `q` to a walk appends the pair `(q, G.rev (wend G u l) q)` to `pairs`.

The appended pair records the port `q` itself and the arrival port at the end
`wend G u l` of the original walk, as in the recursive definition of `pairs`. -/
theorem pairs_append (u : V) (l : List (Fin D)) (q : Fin D) :
    pairs G u (l ++ [q]) = pairs G u l ++ [(q, G.rev (wend G u l) q)] := by
  induction l generalizing u with
  | nil => rfl
  | cons r l ih => simp only [List.cons_append, pairs, ih]; rfl

/-- Projecting the first components of `pairs G u l` recovers the walk `l`.

Each pair produced by `pairs` stores the walk's port first, so `Prod.fst` drops
the arrival ports and leaves exactly the ports of `l`, in order. -/
theorem pairs_map_fst (u : V) (l : List (Fin D)) : (pairs G u l).map Prod.fst = l := by
  induction l generalizing u with
  | nil => rfl
  | cons r l ih => simp [pairs, ih]

/-- Appending `q` to a walk entered from `none` gives arrival port `G.rev (wend G u l) q`.

`warr G u none (l ++ [q])` is the port by which the extended walk enters its end;
the last step is taken from `wend G u l`, so its reverse port is the answer. -/
theorem warr_none_eq (u : V) (l : List (Fin D)) (q : Fin D) :
    warr G u none (l ++ [q]) = some (G.rev (wend G u l) q) := by
  rw [warr_append]; rfl

variable (G) [Fintype V] [DecidableEq V] (s : V) (h0 : 0 < G.degree s)

/-- **The stack of the walk**, bottom first: push the step, or pop it when the walk leaves by the
port it entered the top by. -/
noncomputable def stk : ℕ → List (Fin D × Fin D)
  | 0 => []
  | t + 1 =>
    match (stk t).getLast? with
    | some x => if pd G (dart0 s h0) t = x.2 then (stk t).dropLast
      else stk t ++ [(pd G (dart0 s h0) t, G.rev (nd G (dart0 s h0) t) (pd G (dart0 s h0) t))]
    | none => stk t ++ [(pd G (dart0 s h0) t, G.rev (nd G (dart0 s h0) t) (pd G (dart0 s h0) t))]

/-- **The address** of the walk at time `t`: the ports of its stack. -/
noncomputable def addr (t : ℕ) : List (Fin D) := (stk G s h0 t).map Prod.fst

variable {G}

omit [Fintype V] [DecidableEq V] in
/-- **The stack invariant**: the stack is the pairs of the address, the address is a
non-backtracking walk from the start, and it ends at the current node. -/
theorem stk_spec : ∀ t, stk G s h0 t = pairs G s (addr G s h0 t) ∧
    NB G s none (addr G s h0 t) ∧ wend G s (addr G s h0 t) = nd G (dart0 s h0) t
  | 0 => ⟨rfl, trivial, rfl⟩
  | t + 1 => by
    obtain ⟨hp, hNB, hw⟩ := stk_spec t
    set A := addr G s h0 t with hA
    have hpd := pd_valid (dart0 s h0) t
    have hnd : nd G (dart0 s h0) (t + 1) =
        G.nbr (nd G (dart0 s h0) t) (pd G (dart0 s h0) t) := by
      show (wk G (dart0 s h0) (t + 1)).1.1 = _
      rw [wk_succ]; rfl
    -- the push step
    have push : pd G (dart0 s h0) t ∉ (warr G s none A) →
        stk G s h0 t ++ [(pd G (dart0 s h0) t,
          G.rev (nd G (dart0 s h0) t) (pd G (dart0 s h0) t))] =
          pairs G s (A ++ [pd G (dart0 s h0) t]) ∧
        NB G s none (A ++ [pd G (dart0 s h0) t]) ∧
        wend G s (A ++ [pd G (dart0 s h0) t]) = nd G (dart0 s h0) (t + 1) := by
      intro hne
      refine ⟨by rw [pairs_append, ← hp, hw], ?_, ?_⟩
      · rw [NB_append]
        refine ⟨hNB, ?_⟩
        rw [hw]
        exact ⟨hpd, fun h => hne (by rw [h]; rfl), trivial⟩
      · rw [wend_append, hw, hnd]; rfl
    have haddr : addr G s h0 (t + 1) = (stk G s h0 (t + 1)).map Prod.fst := rfl
    show stk G s h0 (t + 1) = pairs G s (addr G s h0 (t + 1)) ∧
      NB G s none (addr G s h0 (t + 1)) ∧
        wend G s (addr G s h0 (t + 1)) = nd G (dart0 s h0) (t + 1)
    rcases hlast : (stk G s h0 t).getLast? with _ | ⟨x⟩
    · -- empty stack: push
      have hstk : stk G s h0 (t + 1) = stk G s h0 t ++ [(pd G (dart0 s h0) t,
          G.rev (nd G (dart0 s h0) t) (pd G (dart0 s h0) t))] := by
        simp only [stk, hlast]
      have hA0 : A = [] := by
        rw [List.getLast?_eq_none_iff] at hlast
        rw [hA, addr, hlast]; rfl
      have hpu := push (by rw [hA0]; simp [warr])
      rw [haddr, hstk, hpu.1, pairs_map_fst]
      exact ⟨rfl, hpu.2⟩
    · obtain ⟨A', e, hAe⟩ : ∃ A' e, A = A' ++ [e] := by
        have hne : A ≠ [] := by
          intro h
          rw [hA, addr, List.map_eq_nil_iff] at h
          rw [h] at hlast; simp at hlast
        exact ⟨A.dropLast, A.getLast hne, (List.dropLast_append_getLast hne).symm⟩
      have hx : x = (e, G.rev (wend G s A') e) := by
        rw [hp, hAe, pairs_append] at hlast
        simp at hlast
        exact hlast.symm
      have hwarr : warr G s none A = some x.2 := by rw [hAe, warr_none_eq, hx]
      by_cases hpop : pd G (dart0 s h0) t = x.2
      · -- pop
        have hstk : stk G s h0 (t + 1) = (stk G s h0 t).dropLast := by
          simp only [stk, hlast, hpop, ite_true]
        have hNB' := (NB_append s none A' [e]).1 (hAe ▸ hNB)
        have he : e.val < G.degree (wend G s A') := hNB'.2.1
        have hwe : wend G s A = G.nbr (wend G s A') e := by rw [hAe, wend_append]; rfl
        refine ⟨?_, ?_, ?_⟩
        · rw [haddr, hstk, hp, hAe, pairs_append, List.dropLast_concat, pairs_map_fst]
        · rw [haddr, hstk, hp, hAe, pairs_append, List.dropLast_concat, pairs_map_fst]
          exact hNB'.1
        · rw [haddr, hstk, hp, hAe, pairs_append, List.dropLast_concat, pairs_map_fst, hnd, hpop,
            hx, ← hw, hwe]
          exact (G.rev_spec _ _ he).symm
      · -- push
        have hstk : stk G s h0 (t + 1) = stk G s h0 t ++ [(pd G (dart0 s h0) t,
            G.rev (nd G (dart0 s h0) t) (pd G (dart0 s h0) t))] := by
          simp only [stk, hlast, hpop, ite_false]
        have hpu := push (by rw [hwarr]; exact fun h => hpop (Option.some.inj h).symm)
        rw [haddr, hstk, hpu.1, pairs_map_fst]
        exact ⟨rfl, hpu.2⟩

end stack

/-! ## 3. Distances by addresses, and the centre -/

section dist

/-- The length of the longest common prefix. -/
def lcp {α : Type*} [DecidableEq α] : List α → List α → ℕ
  | a :: l, b :: m => if a = b then lcp l m + 1 else 0
  | _, _ => 0

/-- Split two lists into their longest common prefix and the remainders.

There are `c`, `a'` and `b'` with `a = c ++ a'`, `b = c ++ b'` and
`c.length = lcp a b`, so `c` is a maximal common prefix: if both remainders are
nonempty, their heads `x` and `y` satisfy `x ≠ y`. -/
theorem lcp_decomp {α : Type*} [DecidableEq α] : ∀ a b : List α, ∃ c a' b',
    a = c ++ a' ∧ b = c ++ b' ∧ c.length = lcp a b ∧
      ∀ x y, a'.head? = some x → b'.head? = some y → x ≠ y
  | [], b => ⟨[], [], b, rfl, rfl, by simp [lcp], by simp⟩
  | a :: l, [] => ⟨[], a :: l, [], rfl, rfl, by simp [lcp], by simp⟩
  | a :: l, b :: m => by
    by_cases hab : a = b
    · obtain ⟨c, a', b', h1, h2, h3, h4⟩ := lcp_decomp l m
      refine ⟨a :: c, a', b', by rw [h1]; rfl, by rw [h2, hab]; rfl, ?_, h4⟩
      simp [lcp, hab, h3]
    · refine ⟨[], a :: l, b :: m, rfl, rfl, by simp [lcp, hab], ?_⟩
      intro x y hx hy
      simp at hx hy
      rw [← hx, ← hy]; exact hab

/-- The longest common prefix of `a` and `b` is no longer than `a` itself. -/
theorem lcp_le_left {α : Type*} [DecidableEq α] : ∀ a b : List α, lcp a b ≤ a.length
  | [], _ => by simp [lcp]
  | _ :: _, [] => by simp [lcp]
  | a :: l, b :: m => by
    unfold lcp; split_ifs
    · have := lcp_le_left l m; simp; omega
    · simp

/-- The length of the longest common prefix is symmetric in the two lists. -/
theorem lcp_comm {α : Type*} [DecidableEq α] : ∀ a b : List α, lcp a b = lcp b a
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | a :: l, b :: m => by
    unfold lcp
    by_cases h : a = b
    · subst h; simp [lcp_comm l m]
    · simp [h, Ne.symm h]

/-- The longest common prefix of `a` and `b` is no longer than `b` itself.

This is `lcp_le_left` with the arguments swapped, using `lcp_comm`. -/
theorem lcp_le_right {α : Type*} [DecidableEq α] (a b : List α) : lcp a b ≤ b.length := by
  rw [lcp_comm]; exact lcp_le_left b a

/-- Equal lengths and a full common prefix: the lists are equal. -/
theorem eq_of_lcp {α : Type*} [DecidableEq α] : ∀ a b : List α,
    lcp a b = a.length → lcp a b = b.length → a = b
  | [], [] => fun _ _ => rfl
  | [], _ :: _ => by intro h1 h2; simp [lcp] at h1 h2
  | _ :: _, [] => by intro h1 h2; simp [lcp] at h1 h2
  | a :: l, b :: m => by
    intro h1 h2
    unfold lcp at h1 h2
    split_ifs at h1 h2 with hab
    · simp at h1 h2
      rw [hab, eq_of_lcp l m h1 h2]

variable {V : Type*} {D : ℕ} {G : PortGraph V D} [Fintype V] {H : SimpleGraph V}
  (ht : H.IsTree)
  (compat : ∀ v w, H.Adj v w ↔ ∃ p : Fin D, p.val < G.degree v ∧ G.nbr v p = w)

omit [Fintype V] in
/-- Reversing a walk preserves its length.

`rwalk G u l` is the reverse walk from `u`, listing the reverse ports in
reverse order; reversing neither adds nor removes ports. -/
theorem rwalk_length (u : V) (l : List (Fin D)) : (rwalk G u l).length = l.length := by
  induction l generalizing u with
  | nil => rfl
  | cons q l ih => simp [rwalk, ih]

include ht compat in
omit [Fintype V] in
/-- **A non-backtracking walk from `x`, entered by nothing, ends at distance its length.** -/
theorem dist_NB (x : V) (l : List (Fin D)) (h : NB G x none l) :
    H.dist x (wend G x l) = l.length := by
  have := dist_wend ht compat x l x none (fun _ => rfl) (fun e he => by simp at he) h
  rw [SimpleGraph.dist_self, zero_add] at this
  exact this

omit [Fintype V] in
include ht compat in
/-- **The distance of two addresses**: `|a| + |b| − 2 lcp(a, b)`. -/
theorem dist_addr (s : V) (a b : List (Fin D)) (ha : NB G s none a) (hb : NB G s none b) :
    H.dist (wend G s a) (wend G s b) = a.length + b.length - 2 * lcp a b := by
  obtain ⟨c, a', b', rfl, rfl, hc, hdiff⟩ := lcp_decomp a b
  rw [← hc]
  have ha' := ((NB_append s none c a').1 ha).2
  have hb' := ((NB_append s none c b').1 hb).2
  set u := wend G s c
  set pu := warr G s none c
  simp only [List.length_append]
  rw [wend_append, wend_append]
  rcases a' with _ | ⟨q, l⟩
  · -- `a` is a prefix of `b`
    rcases b' with _ | ⟨r, m⟩
    · simp only [wend, List.length_nil, add_zero, SimpleGraph.dist_self]; omega
    · have hNB : NB G u none (r :: m) := NB_cons_change u pu none r m hb' (by simp)
      have hd := dist_NB ht compat u _ hNB
      show H.dist u (wend G u (r :: m)) = _
      rw [hd]; simp only [List.length_nil, List.length_cons]; omega
  · have hrev := NB_rwalk u q l pu ha' none (warr_cons_ne_none u pu q l).symm
    set x0 := wend G u (q :: l)
    have hNB : NB G x0 none (rwalk G u (q :: l) ++ b') := by
      rw [NB_append]
      refine ⟨hrev.1, ?_⟩
      rw [hrev.2, wend_rwalk u (q :: l) pu ha']
      rcases b' with _ | ⟨r, m⟩
      · trivial
      · refine NB_cons_change u pu (some q) r m hb' ?_
        intro h
        exact hdiff q r rfl rfl (Option.some.inj h)
    have hd := dist_NB ht compat x0 _ hNB
    rw [wend_append, wend_rwalk u (q :: l) pu ha', List.length_append, rwalk_length] at hd
    rw [hd]; simp; omega

omit [Fintype V] in
include ht compat in
/-- **Addresses are unique.** -/
theorem addr_unique (s : V) (a b : List (Fin D)) (ha : NB G s none a) (hb : NB G s none b)
    (h : wend G s a = wend G s b) : a = b := by
  have hd := dist_addr ht compat s a b ha hb
  rw [h, SimpleGraph.dist_self] at hd
  have h1 := lcp_le_left a b
  have h2 := lcp_le_right a b
  exact eq_of_lcp a b (by omega) (by omega)

omit [Fintype V] in
include ht compat in
/-- The start has the empty address only. -/
theorem addr_eq_nil (s : V) (a : List (Fin D)) (ha : NB G s none a) (h : wend G s a = s) :
    a = [] :=
  addr_unique ht compat s a [] ha trivial h

variable [DecidableEq V]

/-- **The eccentricity** of a node. -/
noncomputable def ecc (H : SimpleGraph V) (v : V) : ℕ := Finset.univ.sup fun u => H.dist v u

/-- **The radius**: the least eccentricity. -/
noncomputable def radius [Nonempty V] (H : SimpleGraph V) : ℕ :=
  Finset.univ.inf' Finset.univ_nonempty (ecc H)

omit [DecidableEq V] in
/-- The distance from `v` to any node `u` is at most the eccentricity of `v`.

`ecc H v` is the supremum of `H.dist v u` over all nodes `u`, so the bound
is the defining property of that supremum. -/
theorem dist_le_ecc (v u : V) : H.dist v u ≤ ecc H v :=
  Finset.le_sup (f := fun u => H.dist v u) (Finset.mem_univ u)

omit [DecidableEq V] in
/-- The radius of `H` is at most the eccentricity of every node `v`.

`radius H` is the infimum of `ecc H v` over all nodes `v` (which requires
`V` to be nonempty), so this is the defining property of that infimum. -/
theorem radius_le [Nonempty V] (v : V) : radius H ≤ ecc H v :=
  Finset.inf'_le _ (Finset.mem_univ v)

omit [DecidableEq V] in
include ht compat in
/-- **Two centre nodes are adjacent.** -/
theorem centre_adj [Nonempty V] (x y : V) (hx : ecc H x = radius H) (hy : ecc H y = radius H)
    (hxy : x ≠ y) : H.dist x y = 1 := by
  obtain ⟨b, hb, rfl⟩ := exists_walk ht compat x y
  have hk := dist_NB ht compat x b hb
  rcases b with _ | ⟨b0, b⟩
  · exact absurd rfl hxy
  by_contra hne
  have hk2 : 2 ≤ (b0 :: b).length := by
    rw [hk] at hne
    rcases b with _ | ⟨b1, b⟩
    · exact absurd rfl hne
    · simp
  set m := G.nbr x b0
  have hm : NB G x none [b0] := ⟨hb.1, by simp, trivial⟩
  have hR2 : 2 ≤ radius H := by
    rw [← hx]; have := dist_le_ecc (H := H) x (wend G x (b0 :: b)); omega
  -- every node is at most `radius − 1` from `m`
  have hall : ∀ u, H.dist m u ≤ radius H - 1 := by
    intro u
    obtain ⟨a, ha, rfl⟩ := exists_walk ht compat x u
    have hmu := dist_addr ht compat x [b0] a hm ha
    have hxu := dist_NB ht compat x a ha
    have hyu := dist_addr ht compat x (b0 :: b) a hb ha
    have hxu' := dist_le_ecc (H := H) x (wend G x a)
    have hyu' := dist_le_ecc (H := H) (wend G x (b0 :: b)) (wend G x a)
    rw [hx] at hxu'; rw [hy] at hyu'
    have hmw : wend G x [b0] = m := rfl
    rw [hmw] at hmu
    rcases a with _ | ⟨a0, a⟩
    · have h1 : H.dist m (wend G x []) = 1 := by rw [hmu]; simp [lcp]
      omega
    · by_cases h0 : b0 = a0
      · subst h0
        have h1 : H.dist m (wend G x (b0 :: a)) = a.length := by rw [hmu]; simp [lcp]; omega
        have h2 : H.dist x (wend G x (b0 :: a)) = a.length + 1 := by rw [hxu]; simp
        omega
      · have h1 : H.dist m (wend G x (a0 :: a)) = a.length + 2 := by
          rw [hmu]; simp [lcp, h0]; omega
        have h2 : H.dist (wend G x (b0 :: b)) (wend G x (a0 :: a)) =
            b.length + 1 + (a.length + 1) := by
          rw [hyu]; simp [lcp, h0]
        have h3 : 1 ≤ b.length := by simp at hk2; omega
        omega
  have hem : ecc H m ≤ radius H - 1 := Finset.sup_le fun u _ => hall u
  have := radius_le (H := H) m
  omega

omit [DecidableEq V] in
include ht compat in
/-- **No three centre nodes.** -/
theorem centre_two [Nonempty V] (x y z : V) (hx : ecc H x = radius H) (hy : ecc H y = radius H)
    (hz : ecc H z = radius H) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) : False := by
  have h1 := centre_adj ht compat x y hx hy hxy
  have h2 := centre_adj ht compat x z hx hz hxz
  have h3 := centre_adj ht compat y z hy hz hyz
  obtain ⟨a, ha, rfl⟩ := exists_walk ht compat x y
  obtain ⟨c, hc, rfl⟩ := exists_walk ht compat x z
  rw [dist_NB ht compat x a ha] at h1
  rw [dist_NB ht compat x c hc] at h2
  rw [dist_addr ht compat x a c ha hc] at h3
  rcases a with _ | ⟨a0, a⟩
  · simp at h1
  rcases c with _ | ⟨c0, c⟩
  · simp at h2
  simp at h1 h2
  subst h1; subst h2
  by_cases h : a0 = c0
  · subst h; exact hyz rfl
  · simp [lcp, h] at h3

end dist

/-! ## 4. The end of the tour, the cover, and the plan -/

section plan

variable {V : Type*} {D : ℕ} {G : PortGraph V D} [Fintype V] [DecidableEq V]
  {H : SimpleGraph V} (ht : H.IsTree)
  (compat : ∀ v w, H.Adj v w ↔ ∃ p : Fin D, p.val < G.degree v ∧ G.nbr v p = w)
  (s : V) (h0 : 0 < G.degree s)

include ht compat in
/-- **The tour ends at `L` and not before**: for `t ≥ 1`, the walk is back at the start with the
empty stack and leaves by port `0` exactly when `t` is the tour length (within a period). -/
theorem detect (t : ℕ) (ht1 : 1 ≤ t) (htL : t ≤ tourLen s h0) :
    (addr G s h0 t = [] ∧ (pd G (dart0 s h0) t).val = 0) ↔ t = tourLen s h0 := by
  constructor
  · rintro ⟨ha, hp⟩
    have hn : nd G (dart0 s h0) t = s := by rw [← (stk_spec s h0 t).2.2, ha]; rfl
    have hw : wk G (dart0 s h0) t = dart0 s h0 := by
      apply Subtype.ext
      show (nd G (dart0 s h0) t, pd G (dart0 s h0) t) = (s, _)
      rw [hn]; congr 1; exact Fin.ext hp
    by_contra hne
    have := wk_inj s h0 (i := t) (j := 0) (by omega) (tourLen_pos s h0) (by rw [hw]; rfl)
    omega
  · rintro rfl
    have hw : wk G (dart0 s h0) (tourLen s h0) = dart0 s h0 := by
      have := wk_periodic s h0 0; rw [Nat.zero_add] at this; exact this
    have hn : nd G (dart0 s h0) (tourLen s h0) = s := by
      show (wk G (dart0 s h0) (tourLen s h0)).1.1 = s; rw [hw]; rfl
    refine ⟨addr_eq_nil ht compat s _ (stk_spec s h0 _).2.1 (by rw [(stk_spec s h0 _).2.2, hn]), ?_⟩
    show (wk G (dart0 s h0) (tourLen s h0)).1.2.val = 0
    rw [hw]; rfl

include ht compat in
/-- **The tour covers the tree**: every node is the end of the address at some time `< L`. -/
theorem cover (v : V) : ∃ t < tourLen s h0, wend G s (addr G s h0 t) = v := by
  obtain ⟨k, hk⟩ := orbit_visits G H compat ht (dart0 s h0) v
  refine ⟨k % tourLen s h0, Nat.mod_lt _ (tourLen_pos s h0), ?_⟩
  rw [(stk_spec s h0 _).2.2]
  show (wk G (dart0 s h0) (k % tourLen s h0)).1.1 = v
  rw [wk_mod]; exact hk

/-- The ports of a walk, as numbers. -/
def vals (l : List (Fin D)) : List ℕ := l.map Fin.val

omit [Fintype V] [DecidableEq V] in
/-- Replacing ports by their values does not change the longest common prefix.

`vals` maps each `Fin D` to its natural number value, and `Fin.val` is
injective, so the common prefix of `vals a` and `vals b` has the same length
as that of `a` and `b`. -/
theorem lcp_vals : ∀ a b : List (Fin D), lcp (vals a) (vals b) = lcp a b
  | [], _ => by simp [vals, lcp]
  | _ :: _, [] => by simp [vals, lcp]
  | a :: l, b :: m => by
    simp only [vals, List.map_cons, lcp] at *
    have := lcp_vals l m
    simp only [vals] at this
    by_cases h : a = b
    · subst h; simp [this]
    · have h' : a.val ≠ b.val := fun e => h (Fin.ext e)
      simp [h, h']

omit [Fintype V] [DecidableEq V] in
/-- `vals` replaces each port by its natural-number value. Since `Fin.val` is injective, equality of the value lists forces equality of the port lists. -/
theorem vals_inj {a b : List (Fin D)} (h : vals a = vals b) : a = b :=
  List.map_injective_iff.2 (fun _ _ => Fin.ext) h

/-- The distance of two recorded addresses. -/
def dl (a b : List ℕ) : ℕ := a.length + b.length - 2 * lcp a b

/-- The eccentricity of a recorded address among the recorded ones. -/
def eccL (S : List (List ℕ)) (a : List ℕ) : ℕ := S.foldr (fun b m => max (dl a b) m) 0

/-- The eccentricity `eccL S a` of `a` among the recorded addresses `S` is at most `k` exactly when every recorded address `b ∈ S` is at `dl`-distance at most `k` from `a`. No hypothesis on `S` is needed: the empty list has eccentricity `0`. -/
theorem eccL_le_iff (S : List (List ℕ)) (a : List ℕ) (k : ℕ) :
    eccL S a ≤ k ↔ ∀ b ∈ S, dl a b ≤ k := by
  induction S with
  | nil => simp [eccL]
  | cons b S ih =>
    simp only [eccL, List.foldr_cons, List.mem_cons, forall_eq_or_imp] at ih ⊢
    rw [max_le_iff, ih]

/-- The `dl`-distance from `a` to a recorded address `b ∈ S` is at most the eccentricity `eccL S a` of `a` among all of `S`, since the eccentricity is the maximum of those distances. -/
theorem le_eccL (S : List (List ℕ)) (a b : List ℕ) (hb : b ∈ S) : dl a b ≤ eccL S a :=
  (eccL_le_iff S a _).1 le_rfl b hb

/-- The recorded addresses of least eccentricity. -/
def cands (S : List (List ℕ)) : List (List ℕ) :=
  S.filter fun a => S.all fun b => decide (eccL S a ≤ eccL S b)

/-- The shortest of a list of addresses. -/
def shortest : List (List ℕ) → List ℕ
  | [] => []
  | [a] => a
  | a :: l => if a.length ≤ (shortest l).length then a else shortest l

/-- For a nonempty list `l` of addresses, `shortest l` is one of its elements: it returns a shortest element, choosing the first on ties. The hypothesis `l ≠ []` rules out the empty case, where `shortest [] = []`. -/
theorem shortest_mem : ∀ (l : List (List ℕ)), l ≠ [] → shortest l ∈ l
  | [], h => absurd rfl h
  | [a], _ => by simp [shortest]
  | a :: b :: l, _ => by
    have := shortest_mem (b :: l) (by simp)
    unfold shortest
    split_ifs
    · simp
    · exact List.mem_cons_of_mem _ this

/-- The length of `shortest l` is at most the length of every element `b ∈ l`: `shortest l` is a shortest element of the list (the hypothesis `b ∈ l` is what ties `b` to the list). -/
theorem shortest_le : ∀ (l : List (List ℕ)) (b : List ℕ), b ∈ l → (shortest l).length ≤ b.length
  | [], _, h => by simp at h
  | [a], b, h => by simp at h; subst h; simp [shortest]
  | a :: c :: l, b, h => by
    have ih := shortest_le (c :: l)
    unfold shortest
    rcases List.mem_cons.1 h with rfl | hb
    · split_ifs with h1
      · exact le_rfl
      · omega
    · split_ifs with h1
      · exact h1.trans (ih b hb)
      · exact ih b hb

/-- **The plan**: the target address, and the port to the other centre node if there is one. -/
def planTarget (S : List (List ℕ)) : List ℕ := shortest (cands S)

/-- The other centre node, as a port from the target. -/
def otherPort (S : List (List ℕ)) : Option ℕ :=
  ((cands S).find? fun b => b.length = (planTarget S).length + 1).map fun b => b.getLastD 0

/-- **The recorded addresses of a full tour**: every element is the address of a node, and every
node's address is recorded. -/
structure Recorded (S : List (List ℕ)) : Prop where
  sound : ∀ b ∈ S, ∃ a, NB G s none a ∧ b = vals a
  complete : ∀ v, ∃ a, NB G s none a ∧ wend G s a = v ∧ vals a ∈ S

variable {s}

omit [DecidableEq V] in
include ht compat in
/-- For a recorded set `S` (`hS`), the address eccentricity `eccL S (vals a)` of a non-backtracking address `a` from `s` equals the graph eccentricity `ecc H (wend G s a)` of the node it reaches: `S` records every node's address (`Recorded.complete`) and only addresses of nodes (`Recorded.sound`), and `dl` on values is `H.dist` (`dist_addr`). -/
theorem eccL_eq [Nonempty V] {S : List (List ℕ)} (hS : Recorded (G := G) s S) (a : List (Fin D))
    (ha : NB G s none a) : eccL S (vals a) = ecc H (wend G s a) := by
  apply le_antisymm
  · rw [eccL_le_iff]
    intro b hb
    obtain ⟨b', hb', rfl⟩ := hS.sound b hb
    unfold dl
    rw [lcp_vals]
    simp only [vals, List.length_map]
    rw [← dist_addr ht compat s a b' ha hb']
    exact dist_le_ecc _ _
  · apply Finset.sup_le
    intro u _
    obtain ⟨b, hb, rfl, hmem⟩ := hS.complete u
    have := le_eccL S (vals a) (vals b) hmem
    unfold dl at this
    rw [lcp_vals] at this
    simp only [vals, List.length_map] at this
    rw [dist_addr ht compat s a b ha hb]
    exact this

omit [DecidableEq V] in
include ht compat in
/-- A recorded address is a candidate exactly when its node is in the centre. -/
theorem mem_cands_iff [Nonempty V] {S : List (List ℕ)} (hS : Recorded (G := G) s S)
    (a : List (Fin D)) (ha : NB G s none a) (hmem : vals a ∈ S) :
    vals a ∈ cands S ↔ ecc H (wend G s a) = radius H := by
  unfold cands
  rw [List.mem_filter, List.all_eq_true]
  simp only [decide_eq_true_eq]
  constructor
  · rintro ⟨-, hall⟩
    apply le_antisymm _ (radius_le _)
    obtain ⟨u, -, hu⟩ := Finset.exists_mem_eq_inf' (Finset.univ_nonempty (α := V)) (ecc H)
    obtain ⟨b, hb, rfl, hbm⟩ := hS.complete u
    have := hall (vals b) hbm
    rw [eccL_eq ht compat hS a ha, eccL_eq ht compat hS b hb] at this
    unfold radius; rw [hu]; exact this
  · intro hc
    refine ⟨hmem, fun b hb => ?_⟩
    obtain ⟨b', hb', rfl⟩ := hS.sound b hb
    rw [eccL_eq ht compat hS a ha, eccL_eq ht compat hS b' hb', hc]
    exact radius_le _

include ht compat in
/-- **The plan is right**: the target is the address of a centre node `c`; with `otherPort = none`
it is the only centre node, and with `some p` the port `p` of `c` leads to the other one. -/
theorem plan_spec [Nonempty V] {S : List (List ℕ)} (hS : Recorded (G := G) s S) :
    ∃ a, NB G s none a ∧ planTarget S = vals a ∧ ecc H (wend G s a) = radius H ∧
      match otherPort S with
      | none => ∀ c, ecc H c = radius H → c = wend G s a
      | some p => ∃ hp : p < D, p < G.degree (wend G s a) ∧
          ecc H (G.nbr (wend G s a) ⟨p, hp⟩) = radius H ∧
          G.nbr (wend G s a) ⟨p, hp⟩ ≠ wend G s a := by
  -- the centre is not empty
  obtain ⟨u, -, hu⟩ := Finset.exists_mem_eq_inf' (Finset.univ_nonempty (α := V)) (ecc H)
  obtain ⟨b, hb, rfl, hbm⟩ := hS.complete u
  have hbc : vals b ∈ cands S := (mem_cands_iff ht compat hS b hb hbm).2 hu.symm
  have hne : cands S ≠ [] := List.ne_nil_of_mem hbc
  have htm := shortest_mem _ hne
  obtain ⟨a, ha, hta⟩ := hS.sound _ (List.mem_of_mem_filter htm)
  have hamem : vals a ∈ S := hta ▸ List.mem_of_mem_filter htm
  have hac : ecc H (wend G s a) = radius H :=
    (mem_cands_iff ht compat hS a ha hamem).1 (hta ▸ htm)
  refine ⟨a, ha, hta, hac, ?_⟩
  -- every candidate of length `|a| + 1` is the other centre node
  have hother : ∀ c, NB G s none c → ecc H (wend G s c) = radius H → wend G s c ≠ wend G s a →
      ∃ p, c = a ++ [p] := by
    intro c hc hcc hne'
    have hd := centre_adj ht compat _ _ hcc hac hne'
    rw [dist_addr ht compat s c a hc ha] at hd
    have hcm : vals c ∈ S := by
      obtain ⟨c', hc', hw, hm⟩ := hS.complete (wend G s c)
      rwa [addr_unique ht compat s c' c hc' hc hw] at hm
    have hlen : a.length ≤ c.length := by
      have := shortest_le _ _ ((mem_cands_iff ht compat hS c hc hcm).2 hcc)
      rw [hta] at this
      simpa [vals] using this
    have h1 := lcp_le_left c a
    have h2 := lcp_le_right c a
    obtain ⟨d, c', a', hc1, ha1, hd1, -⟩ := lcp_decomp c a
    have ha' : a' = [] := by
      have : a.length = d.length + a'.length := by rw [ha1]; simp
      rw [← hd1] at hd; apply List.eq_nil_of_length_eq_zero; omega
    rw [ha', List.append_nil] at ha1
    have hc'1 : c'.length = 1 := by
      have : c.length = d.length + c'.length := by rw [hc1]; simp
      have : a.length = d.length := by rw [ha1]
      rw [← hd1] at hd; omega
    obtain ⟨p, rfl⟩ : ∃ p, c' = [p] := by
      rcases c' with _ | ⟨p, _ | _⟩ <;> simp at hc'1; exact ⟨p, rfl⟩
    exact ⟨p, by rw [hc1, ha1]⟩
  unfold otherPort
  rcases hfind : (cands S).find? (fun b => b.length = (planTarget S).length + 1) with _ | ⟨c⟩
  · -- no candidate one step further: the centre is one node
    rw [hfind]
    simp only [Option.map_none]
    intro x hx
    by_contra hxa
    obtain ⟨c, hc, rfl, hcm⟩ := hS.complete x
    obtain ⟨p, rfl⟩ := hother c hc hx hxa
    have hmc : vals (a ++ [p]) ∈ cands S := (mem_cands_iff ht compat hS _ hc hcm).2 hx
    have := List.find?_eq_none.1 hfind _ hmc
    unfold planTarget at this
    simp [hta, vals] at this
  · obtain ⟨hcm, hlen⟩ := List.find?_some hfind |> fun h => (⟨List.mem_of_find?_eq_some hfind, h⟩ :
      c ∈ cands S ∧ _)
    simp only [decide_eq_true_eq] at hlen
    obtain ⟨c', hc', rfl⟩ := hS.sound c (List.mem_of_mem_filter hcm)
    have hcc : ecc H (wend G s c') = radius H :=
      (mem_cands_iff ht compat hS c' hc' (List.mem_of_mem_filter hcm)).1 hcm
    have hne' : wend G s c' ≠ wend G s a := by
      intro h
      rw [addr_unique ht compat s c' a hc' ha h] at hlen
      unfold planTarget at hlen
      rw [hta] at hlen; simp at hlen
    obtain ⟨p, rfl⟩ := hother c' hc' hcc hne'
    have hNB := ((NB_append s none a [p]).1 hc').2
    rw [hfind]
    have hw : wend G s (a ++ [p]) = G.nbr (wend G s a) p := by rw [wend_append]; rfl
    have key : ∀ q, q = p.val → ∃ hq : q < D, q < G.degree (wend G s a) ∧
        ecc H (G.nbr (wend G s a) ⟨q, hq⟩) = radius H ∧
        G.nbr (wend G s a) ⟨q, hq⟩ ≠ wend G s a := by
      rintro q rfl
      exact ⟨p.isLt, hNB.1, by rw [← hw]; exact hcc, by rw [← hw]; exact hne'⟩
    exact key _ (by simp [vals])

end plan

/-! ## 5. The label code (of the first, simultaneous-start version; not used by the rows) -/

/-- **The code of a label**: its bits, most significant first, each twice, then `0 1`, then `0`s. -/
def code (ℓ i : ℕ) : Bool :=
  if i < 2 * Nat.size ℓ then ℓ.testBit (Nat.size ℓ - 1 - i / 2) else decide (i = 2 * Nat.size ℓ + 1)

/-- If `a` has fewer bits than `b` (`Nat.size a < Nat.size b`), the codes of `a` and `b` differ at one of the first two positions after `a`'s doubled bits, namely at `2 * Nat.size a` or `2 * Nat.size a + 1`: there `code a` reads `0` then `1` (the `0 1` terminator), while `code b` reads the same bit at both positions, `b.testBit (Nat.size b - 1 - Nat.size a)` (bit number `Nat.size a` counting from the top of `b`), so the two codes differ at one of them. -/
theorem code_differ_lt (a b : ℕ) (hsz : Nat.size a < Nat.size b) :
    ∃ i < 2 * Nat.size a + 2, code a i ≠ code b i := by
  have hb : ∀ i, i = 2 * Nat.size a ∨ i = 2 * Nat.size a + 1 →
      code b i = b.testBit (Nat.size b - 1 - Nat.size a) := by
    rintro i (rfl | rfl)
    · unfold code; rw [ite_eq_left (by omega)]; congr 2; omega
    · unfold code; rw [ite_eq_left (by omega)]; congr 2; omega
  rcases Bool.eq_false_or_eq_true (b.testBit (Nat.size b - 1 - Nat.size a)) with h | h
  · refine ⟨2 * Nat.size a, by omega, ?_⟩
    rw [hb _ (Or.inl rfl), h]; unfold code; simp
  · refine ⟨2 * Nat.size a + 1, by omega, ?_⟩
    rw [hb _ (Or.inr rfl), h]; unfold code; simp

/-- If `a ≠ b` and `a` and `b` have the same bit-length (`Nat.size a = Nat.size b`), the codes differ within the doubled bits: some bit `j` of `a` and `b` differs, and position `2 * (Nat.size a - 1 - j)` of both codes reads exactly that bit. -/
theorem code_differ_eq (a b : ℕ) (hab : a ≠ b) (hsz : Nat.size a = Nat.size b) :
    ∃ i < 2 * Nat.size a + 2, code a i ≠ code b i := by
  obtain ⟨j, hj⟩ := LabelBits.exists_bit hab
  have hjk : j < Nat.size a := by
    by_contra hc
    push Not at hc
    have h1 : a.testBit j = false := Nat.testBit_eq_false_of_lt
      (lt_of_lt_of_le (Nat.lt_size_self a) (Nat.pow_le_pow_right (by norm_num) hc))
    have h2 : b.testBit j = false := Nat.testBit_eq_false_of_lt
      (lt_of_lt_of_le (Nat.lt_size_self b) (Nat.pow_le_pow_right (by norm_num) (hsz ▸ hc)))
    exact hj (h1.trans h2.symm)
  refine ⟨2 * (Nat.size a - 1 - j), by omega, ?_⟩
  unfold code
  rw [ite_eq_left (by omega), ite_eq_left (by omega), ← hsz,
    show Nat.size a - 1 - 2 * (Nat.size a - 1 - j) / 2 = j by omega]
  exact hj

/-- **Two distinct labels' codes differ before `2 size(λ) + 2`**, `λ` the smaller label. -/
theorem code_differ (a b : ℕ) (hab : a ≠ b) :
    ∃ i < 2 * Nat.size (min a b) + 2, code a i ≠ code b i := by
  rcases lt_trichotomy (Nat.size a) (Nat.size b) with h | h | h
  · have hle : a ≤ b := by
      by_contra hc; push Not at hc; have := Nat.size_le_size hc.le; omega
    rw [min_eq_left hle]; exact code_differ_lt a b h
  · rcases le_total a b with hle | hle
    · rw [min_eq_left hle]; exact code_differ_eq a b hab h
    · rw [min_eq_right hle, ← h]
      obtain ⟨i, hi, hd⟩ := code_differ_eq a b hab h
      exact ⟨i, hi, hd⟩
  · have hle : b ≤ a := by
      by_contra hc; push Not at hc; have := Nat.size_le_size hc.le; omega
    rw [min_eq_right hle]
    obtain ⟨i, hi, hd⟩ := code_differ_lt b a h
    exact ⟨i, hi, Ne.symm hd⟩

/-! ## 5b. The Extend-Labels sequence ([Dessmark2006Deterministic] Procedure Extend-Labels) -/

/-- The length of one period of the sequence: `1 0`, then the bits of the label, each twice. -/
def extLen (ℓ : ℕ) : ℕ := 2 * Nat.size ℓ + 2

/-- The symbol at the place `m` of a period. -/
def extW (ℓ m : ℕ) : Bool :=
  if m = 0 then true else if m = 1 then false else ℓ.testBit (Nat.size ℓ - 1 - (m - 2) / 2)

/-- **The Extend-Labels sequence**: the agent crosses in step `i` iff the symbol is `1`. -/
def ext (ℓ i : ℕ) : Bool := extW ℓ (i % extLen ℓ)

/-- Within one period, consecutive symbols starting at an even position `m ≥ 2` are equal: positions `2, 3` read the same bit of the label, and so do `4, 5`, etc., since `extW` uses `(m - 2) / 2`. The hypothesis `2 ≤ m` keeps both positions past the leading `1 0`. -/
theorem extW_pair (ℓ m : ℕ) (hm : 2 ≤ m) (he : m % 2 = 0) : extW ℓ (m + 1) = extW ℓ m := by
  unfold extW
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega)]
  congr 2; omega

/-- For a positive label `ℓ`, the symbol at position `2` of a period is `true`: it reads the most significant bit of `ℓ`, which is `1` when `1 ≤ ℓ`. -/
theorem extW_two (ℓ : ℕ) (h : 1 ≤ ℓ) : extW ℓ 2 = true := by
  unfold extW
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  rw [RingUpper.size_eq_log2 ℓ (by omega)]
  simpa using Nat.testBit_log2 (n := ℓ) (by omega)

/-- Position `2 + 2 * (Nat.size ℓ - 1 - k)` of a period reads bit `k` of `ℓ`, for `k < Nat.size ℓ`: the positions `2, 4, …` read the bits most-significant first, each twice. The hypothesis `k < Nat.size ℓ` keeps the index inside the label. -/
theorem extW_bit (ℓ k : ℕ) (hk : k < Nat.size ℓ) :
    extW ℓ (2 + 2 * (Nat.size ℓ - 1 - k)) = ℓ.testBit k := by
  unfold extW
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  congr 1; omega

/-- Before the end of the first period (`j < extLen ℓ`), the periodic sequence `ext ℓ j` agrees with the single-period function `extW ℓ j`, since `j % extLen ℓ = j` there. -/
theorem ext_lt (ℓ j : ℕ) (hj : j < extLen ℓ) : ext ℓ j = extW ℓ j := by
  unfold ext; rw [Nat.mod_eq_of_lt hj]

/-- A positive label has positive bit length: if `1 ≤ ℓ`, then `1 ≤ Nat.size ℓ`, so the
`Nat.size`-based bounds below are at least one. -/
theorem size_pos (ℓ : ℕ) (h : 1 ≤ ℓ) : 1 ≤ Nat.size ℓ := Nat.lt_size.2 (by simpa using h)

/-- **Procedure Extend-Labels works for every delay** ([Dessmark2006Deterministic] Theorem 2.1):
for distinct positive labels and any offset `τ` of the first agent, the two sequences differ in a
step `j < 2 size(λ) + 4`. -/
theorem ext_differ (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : a ≠ b) (τ : ℕ) :
    ∃ j < 2 * Nat.size (min a b) + 4, ext a (τ + j) ≠ ext b j := by
  have hsa := size_pos a ha
  have hsb := size_pos b hb
  have hmin : 1 ≤ Nat.size (min a b) := size_pos _ (le_min ha hb)
  set Ma := extLen a with hMa
  set p := τ % Ma with hp
  have hMa4 : 4 ≤ Ma := by rw [hMa]; unfold extLen; omega
  have hMb4 : 4 ≤ extLen b := by unfold extLen; omega
  have hpM : p < Ma := Nat.mod_lt _ (by omega)
  have hA : ∀ j, ext a (τ + j) = extW a ((p + j) % Ma) := by
    intro j; unfold ext; rw [← hMa, hp, Nat.mod_add_mod]
  have hB0 : ext b 0 = true := by rw [ext_lt b 0 (by omega)]; rfl
  have hB1 : ext b 1 = false := by rw [ext_lt b 1 (by omega)]; rfl
  have hB2 : ext b 2 = true := by rw [ext_lt b 2 (by omega)]; exact extW_two b hb
  rcases Nat.even_or_odd p with ⟨q, hq⟩ | ⟨q, hq⟩
  · rcases Nat.eq_zero_or_pos p with hp0 | hp0
    · -- the periods are aligned
      have hA' : ∀ j, ext a (τ + j) = ext a j := by
        intro j; rw [hA, hp0, Nat.zero_add]; rfl
      rcases lt_trichotomy (Nat.size a) (Nat.size b) with hs | hs | hs
      · have hle : a ≤ b := by
          by_contra hc; push Not at hc; have := Nat.size_le_size hc.le; omega
        rw [min_eq_left hle]
        have h1 : ext a Ma = true := by unfold ext; rw [← hMa, Nat.mod_self]; rfl
        have h2 : ext a (Ma + 1) = false := by
          unfold ext; rw [← hMa, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]; rfl
        have hMb : Ma + 2 ≤ extLen b := by rw [hMa]; unfold extLen; omega
        have h3 : ext b (Ma + 1) = ext b Ma := by
          rw [ext_lt b _ (by omega), ext_lt b _ (by omega)]
          exact extW_pair b Ma (by omega) (by rw [hMa]; unfold extLen; omega)
        by_cases hb' : ext b Ma = true
        · refine ⟨Ma + 1, by rw [hMa]; unfold extLen; omega, ?_⟩
          rw [hA', h2, h3, hb']; simp
        · refine ⟨Ma, by rw [hMa]; unfold extLen; omega, ?_⟩
          rw [hA', h1]; simpa using hb'
      · obtain ⟨k, hk⟩ := LabelBits.exists_bit hab
        have hkk : k < Nat.size a := by
          by_contra hc; push Not at hc
          have h1 : a.testBit k = false := Nat.testBit_eq_false_of_lt
            (lt_of_lt_of_le (Nat.lt_size_self a) (Nat.pow_le_pow_right (by norm_num) hc))
          have h2 : b.testBit k = false := Nat.testBit_eq_false_of_lt
            (lt_of_lt_of_le (Nat.lt_size_self b) (Nat.pow_le_pow_right (by norm_num) (hs ▸ hc)))
          exact hk (h1.trans h2.symm)
        have hlen : extLen a = extLen b := by unfold extLen; rw [hs]
        have hmn : Nat.size (min a b) = Nat.size a := by
          rcases le_total a b with h | h
          · rw [min_eq_left h]
          · rw [min_eq_right h, hs]
        refine ⟨2 + 2 * (Nat.size a - 1 - k), by rw [hmn]; omega, ?_⟩
        rw [hA', ext_lt a _ (by unfold extLen; omega), ext_lt b _ (by rw [← hlen]; unfold extLen; omega),
          extW_bit a k hkk]
        rw [show Nat.size a = Nat.size b from hs, extW_bit b k (hs ▸ hkk)]
        exact hk
      · have hle : b ≤ a := by
          by_contra hc; push Not at hc; have := Nat.size_le_size hc.le; omega
        rw [min_eq_right hle]
        set Mb := extLen b with hMb
        have h1 : ext b Mb = true := by unfold ext; rw [← hMb, Nat.mod_self]; rfl
        have h2 : ext b (Mb + 1) = false := by
          unfold ext; rw [← hMb, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]; rfl
        have hMa' : Mb + 2 ≤ Ma := by rw [hMa, hMb]; unfold extLen; omega
        have h3 : ext a (Mb + 1) = ext a Mb := by
          rw [ext_lt a _ (by omega), ext_lt a _ (by omega)]
          exact extW_pair a Mb (by omega) (by rw [hMb]; unfold extLen; omega)
        by_cases ha' : ext a Mb = true
        · refine ⟨Mb + 1, by rw [hMb]; unfold extLen; omega, ?_⟩
          rw [hA', h2, h3, ha']; simp
        · refine ⟨Mb, by rw [hMb]; unfold extLen; omega, ?_⟩
          rw [hA', h1]; simpa using ha'
    · -- `p ≥ 2` even: the first agent is inside a pair of equal symbols
      have h0 : ext a (τ + 0) = extW a p := by rw [hA, Nat.add_zero, Nat.mod_eq_of_lt hpM]
      have h1 : ext a (τ + 1) = extW a p := by
        rw [hA, Nat.mod_eq_of_lt (by rw [hMa] at hpM ⊢; unfold extLen at hpM ⊢; omega)]
        exact extW_pair a p (by omega) (by omega)
      by_cases hw : extW a p = true
      · exact ⟨1, by omega, by rw [h1, hw, hB1]; simp⟩
      · exact ⟨0, by omega, by rw [h0, hB0]; simpa using hw⟩
  · -- `p` odd
    by_cases hw0 : extW a p = true
    · have hp3 : 3 ≤ p := by
        by_contra hc
        have : p = 1 := by omega
        rw [this] at hw0; simp [extW] at hw0
      by_cases hwrap : p + 1 = Ma
      · refine ⟨1, by omega, ?_⟩
        rw [hA, hwrap, Nat.mod_self, hB1]; simp [extW]
      · have hp1 : p + 1 < Ma := by omega
        by_cases hw1 : extW a (p + 1) = true
        · refine ⟨1, by omega, ?_⟩
          rw [hA, Nat.mod_eq_of_lt hp1, hw1, hB1]; simp
        · have hp2 : p + 2 < Ma := by
            rw [hMa] at hp1 ⊢; unfold extLen at hp1 ⊢; omega
          refine ⟨2, by omega, ?_⟩
          rw [hA, Nat.mod_eq_of_lt hp2, show p + 2 = (p + 1) + 1 by omega,
            extW_pair a (p + 1) (by omega) (by omega), hB2]
          simpa using hw1
    · refine ⟨0, by omega, ?_⟩
      rw [hA, Nat.add_zero, Nat.mod_eq_of_lt hpM, hB0]; simpa using hw0

/-! ## 6. The agent -/

/-- **The state of the agent**: the round, the phase (`0`: the tour), the port it entered its
node by (`+ 1`; `0`: none), the stack (exit port, arrival port), the recorded addresses, the
length of the tour, the ports still to follow, and the port to the other centre node (`+ 1`;
`0`: none). -/
structure TS where
  t : ℕ
  mode : ℕ
  entry : ℕ
  stack : List (ℕ × ℕ)
  seen : List (List ℕ)
  L : ℕ
  path : List ℕ
  other : ℕ

/-- The state as a tuple. -/
def tsEquiv : TS ≃ ℕ × ℕ × ℕ × List (ℕ × ℕ) × List (List ℕ) × ℕ × List ℕ × ℕ where
  toFun x := (x.t, x.mode, x.entry, x.stack, x.seen, x.L, x.path, x.other)
  invFun y := ⟨y.1, y.2.1, y.2.2.1, y.2.2.2.1, y.2.2.2.2.1, y.2.2.2.2.2.1, y.2.2.2.2.2.2.1,
    y.2.2.2.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : Denumerable TS := Denumerable.ofEquiv _ tsEquiv

/-- The state before the first round. -/
def tsInit : TS := ⟨0, 0, 0, [], [[]], 0, [], 0⟩

/-- The port the tour leaves by: the one after the port entered by. -/
def exitOf (deg entry : ℕ) : ℕ := if entry = 0 then 0 else entry % deg

/-- The new stack after leaving by `e` and arriving by `q`. -/
def stackStep (stack : List (ℕ × ℕ)) (e q : ℕ) : List (ℕ × ℕ) :=
  match stack.getLast? with
  | some x => if e = x.2 then stack.dropLast else stack ++ [(e, q)]
  | none => stack ++ [(e, q)]

/-- The first round of the label phase. -/
def k0 (L : ℕ) : ℕ := L + 1 + L / 2

/-- The port to the other centre node, `+ 1` (`0`: none). -/
def otherCode (S : List (List ℕ)) : ℕ :=
  match otherPort S with
  | some p => p + 1
  | none => 0

/-- **One decision**, from the label, the degree of the node, its arrival ports and the state. -/
def tDecide (lab D deg : ℕ) (arr : Fin D → Fin D) (st : TS) : TS × AgentAct (Fin D) :=
  if st.mode = 0 then
    if 1 ≤ st.t ∧ st.stack = [] ∧ exitOf deg st.entry = 0 then
      (TS.mk (st.t + 1) 1 st.entry st.stack st.seen st.t (planTarget st.seen)
        (otherCode st.seen), .stay)
    else if he : exitOf deg st.entry < D then
      (TS.mk (st.t + 1) 0 ((arr ⟨exitOf deg st.entry, he⟩).val + 1)
        (stackStep st.stack (exitOf deg st.entry) (arr ⟨exitOf deg st.entry, he⟩).val)
        ((stackStep st.stack (exitOf deg st.entry) (arr ⟨exitOf deg st.entry, he⟩).val).map
          Prod.fst :: st.seen) st.L st.path st.other, .leave ⟨exitOf deg st.entry, he⟩)
    else (TS.mk (st.t + 1) st.mode st.entry st.stack st.seen st.L st.path st.other, .stay)
  else
    match st.path with
    | p :: rest =>
      if hp : p < D then
        (TS.mk (st.t + 1) st.mode st.entry st.stack st.seen st.L rest st.other, .leave ⟨p, hp⟩)
      else (TS.mk (st.t + 1) st.mode st.entry st.stack st.seen st.L rest st.other, .stay)
    | [] =>
      if h : 0 < st.other ∧ st.other - 1 < D ∧ k0 st.L ≤ st.t ∧ ext lab (st.t - k0 st.L) = true then
        (TS.mk (st.t + 1) st.mode st.entry st.stack st.seen st.L [] ((arr ⟨st.other - 1, h.2.1⟩).val + 1),
          .leave ⟨st.other - 1, h.2.1⟩)
      else (TS.mk (st.t + 1) st.mode st.entry st.stack st.seen st.L [] st.other, .stay)

section solo

variable {V : Type*} {D : ℕ} (G : PortGraph V D)

/-- The arrival ports the engine shows at `v`: `G.rev v` at the ports of `v`, the port itself
above the degree (`AgentsRound.look_arrival`). -/
def tArrival (v : V) : Fin D → Fin D := fun q => if q.val < G.degree v then G.rev v q else q

/-- `tArrival` is the reverse-port map of `PortGraph.mask`. -/
theorem tArrival_eq_mask (v : V) : tArrival G v = (PortGraph.mask G).rev v := rfl

/-- **One step of the solo run.** -/
def tStep (lab : ℕ) (x : V × TS) : V × TS :=
  (actMove G x.1 (tDecide lab D (G.degree x.1) (tArrival G x.1) x.2).2,
    (tDecide lab D (G.degree x.1) (tArrival G x.1) x.2).1)

variable {G} [Fintype V] [DecidableEq V] (s : V) (h0 : 0 < G.degree s)

/-- The recorded addresses after `t` steps of the tour. -/
noncomputable def seenT : ℕ → List (List ℕ)
  | 0 => [vals (addr G s h0 0)]
  | t + 1 => vals (addr G s h0 (t + 1)) :: seenT t

/-- The stack as numbers. -/
noncomputable def stackN (t : ℕ) : List (ℕ × ℕ) := (stk G s h0 t).map fun x => (x.1.val, x.2.val)

/-- **The state during the tour.** -/
noncomputable def dfsState (t : ℕ) : TS :=
  ⟨t, 0, if t = 0 then 0 else (ar G (dart0 s h0) t).val + 1, stackN s h0 t, seenT s h0 t, 0, [], 0⟩

omit [Fintype V] [DecidableEq V] in
/-- The exit port computed from the tour state at time `t` is the port the walk leaves by at
that step: `exitOf` applied to the degree of the current node `nd G (dart0 s h0) t` and the
`entry` field of `dfsState s h0 t` equals `(pd G (dart0 s h0) t).val`. -/
theorem exit_eq (t : ℕ) :
    exitOf (G.degree (nd G (dart0 s h0) t)) (dfsState s h0 t).entry = (pd G (dart0 s h0) t).val := by
  rcases t with _ | t
  · simp [dfsState, exitOf]; rfl
  · simp only [dfsState, exitOf, Nat.add_one_ne_zero, ite_false]
    rw [pd_succ]

omit [Fintype V] [DecidableEq V] in
/-- The numeric stack `stackN s h0 t` is empty exactly when the address `addr G s h0 t` is
empty: both record the ports of the stack of the walk from the start `s` at time `t`. -/
theorem stackN_nil (t : ℕ) : stackN s h0 t = [] ↔ addr G s h0 t = [] := by
  simp [stackN, addr]

omit [Fintype V] [DecidableEq V] in
/-- One step of the numeric stack update reproduces the next stack: `stackStep` applied to
`stackN s h0 t`, the port left by at time `t`, `(pd G (dart0 s h0) t).val`, and the reverse
port `(G.rev (nd G (dart0 s h0) t) (pd G (dart0 s h0) t)).val`, gives `stackN s h0 (t + 1)`
(push on a new edge, pop on the edge back). -/
theorem stackStep_eq (t : ℕ) :
    stackStep (stackN s h0 t) (pd G (dart0 s h0) t).val
      (G.rev (nd G (dart0 s h0) t) (pd G (dart0 s h0) t)).val = stackN s h0 (t + 1) := by
  unfold stackStep stackN
  rw [List.getLast?_map]
  rcases hl : (stk G s h0 t).getLast? with _ | ⟨x⟩
  · simp only [Option.map_none]
    show _ = List.map _ (stk G s h0 (t + 1))
    simp only [stk, hl, List.map_append, List.map_cons, List.map_nil]
  · simp only [Option.map_some]
    show _ = List.map _ (stk G s h0 (t + 1))
    by_cases he : pd G (dart0 s h0) t = x.2
    · have : (pd G (dart0 s h0) t).val = x.2.val := by rw [he]
      simp only [ite_true, stk, hl, he, List.map_dropLast]
    · have : (pd G (dart0 s h0) t).val ≠ x.2.val := fun h => he (Fin.ext h)
      simp only [this, ite_false, stk, hl, he, List.map_append, List.map_cons, List.map_nil]

omit [Fintype V] [DecidableEq V] in
/-- The first components of the numeric stack are the values of the address: taking `Prod.fst`
of each pair of `stackN s h0 t` and mapping over the list gives `vals (addr G s h0 t)`, since
`addr` is the stack's first components and `vals` applies `Fin.val`. -/
theorem vals_addr (t : ℕ) : (stackN s h0 t).map Prod.fst = vals (addr G s h0 t) := by
  simp [stackN, addr, vals, Function.comp_def]

variable {H : SimpleGraph V} (ht : H.IsTree)
  (compat : ∀ v w, H.Adj v w ↔ ∃ p : Fin D, p.val < G.degree v ∧ G.nbr v p = w)

include ht compat in
/-- **The tour, step by step**: before the end of the tour, the agent follows the walk. -/
theorem dfs_step (lab t : ℕ) (htL : t < tourLen s h0) :
    tStep G lab (nd G (dart0 s h0) t, dfsState s h0 t) =
      (nd G (dart0 s h0) (t + 1), dfsState s h0 (t + 1)) := by
  have hex := exit_eq s h0 t
  have hpd := pd_valid (dart0 s h0) t
  have hD : (pd G (dart0 s h0) t).val < D := lt_of_lt_of_le hpd (G.degree_le _)
  have hnot : ¬ (1 ≤ (dfsState s h0 t).t ∧ (dfsState s h0 t).stack = [] ∧
      exitOf (G.degree (nd G (dart0 s h0) t)) (dfsState s h0 t).entry = 0) := by
    rintro ⟨h1, h2, h3⟩
    have h1' : 1 ≤ t := h1
    have h2' : addr G s h0 t = [] := (stackN_nil s h0 t).1 h2
    rw [hex] at h3
    have := (detect ht compat s h0 t h1' htL.le).1 ⟨h2', h3⟩
    omega
  unfold tStep tDecide
  simp only [show (dfsState s h0 t).mode = 0 from rfl, ite_true, hnot, ite_false]
  rw [dite_eq_left (by rw [hex]; exact hD)]
  have hpe : (⟨exitOf (G.degree (nd G (dart0 s h0) t)) (dfsState s h0 t).entry, by rw [hex]; exact hD⟩
      : Fin D) = pd G (dart0 s h0) t := Fin.ext hex
  simp only [hpe]
  -- the tour leaves through a port of the node (`pd_valid`), where the engine reads `G.rev`
  have har : tArrival G (nd G (dart0 s h0) t) (pd G (dart0 s h0) t) =
      G.rev (nd G (dart0 s h0) t) (pd G (dart0 s h0) t) := ite_eq_left hpd
  simp only [har]
  refine Prod.ext ?_ ?_
  · refine (ite_eq_left hpd).trans ?_
    rw [nd_succ]
  · show TS.mk _ _ _ _ _ _ _ _ = _
    have hex' : exitOf (G.degree (nd G (dart0 s h0) t))
        (if t = 0 then 0 else (ar G (dart0 s h0) t).val + 1) = (pd G (dart0 s h0) t).val := hex
    simp only [dfsState, Nat.add_one_ne_zero, ite_false]
    rw [ar_succ, hex', stackStep_eq, vals_addr]
    rfl

include ht compat in
/-- **The tour**: for `t ≤ L` the agent is on the `t`-th node of the walk, in the state of the
tour. -/
theorem dfs_iter (lab : ℕ) : ∀ t ≤ tourLen s h0,
    (tStep G lab)^[t] (s, tsInit) = (nd G (dart0 s h0) t, dfsState s h0 t)
  | 0, _ => by
    show (s, tsInit) = (s, dfsState s h0 0)
    simp [dfsState, tsInit, stackN, seenT, stk, addr, vals]
  | t + 1, h => by
    rw [Function.iterate_succ_apply', dfs_iter lab t (by omega), dfs_step s h0 ht compat lab t (by omega)]

end solo

/-! ## 7. After the tour: the walk, the wait, the label phase -/

section after

variable {V : Type*} {D : ℕ} {G : PortGraph V D}

/-- **One step along the plan**, through a port `q` of `v` (`hq`). -/
theorem path_step (lab : ℕ) (v : V) (q : Fin D) (rest : List ℕ) (t e L o : ℕ)
    (stk : List (ℕ × ℕ)) (se : List (List ℕ)) (hq : q.val < G.degree v) :
    tStep G lab (v, TS.mk t 1 e stk se L (q.val :: rest) o) =
      (G.nbr v q, TS.mk (t + 1) 1 e stk se L rest o) := by
  unfold tStep tDecide
  simp only [Nat.one_ne_zero, ite_false]
  rw [dite_eq_left q.isLt]
  exact Prod.ext (ite_eq_left hq) rfl

/-- **One step of waiting.** -/
theorem stay_step (lab : ℕ) (v : V) (t e L o : ℕ) (stk : List (ℕ × ℕ)) (se : List (List ℕ))
    (h : ¬ (0 < o ∧ k0 L ≤ t ∧ ext lab (t - k0 L) = true)) :
    tStep G lab (v, TS.mk t 1 e stk se L [] o) = (v, TS.mk (t + 1) 1 e stk se L [] o) := by
  unfold tStep tDecide
  simp only [Nat.one_ne_zero, ite_false]
  rw [dite_eq_right (fun h' => h ⟨h'.1, h'.2.2.1, h'.2.2.2⟩)]
  rfl

/-- **One crossing**, through a port `q` of `v` (`hq`). -/
theorem cross_step (lab : ℕ) (v : V) (q : Fin D) (t e L : ℕ) (stk : List (ℕ × ℕ))
    (se : List (List ℕ)) (ht : k0 L ≤ t) (hc : ext lab (t - k0 L) = true)
    (hq : q.val < G.degree v) :
    tStep G lab (v, TS.mk t 1 e stk se L [] (q.val + 1)) =
      (G.nbr v q, TS.mk (t + 1) 1 e stk se L [] ((G.rev v q).val + 1)) := by
  unfold tStep tDecide
  simp only [Nat.one_ne_zero, ite_false]
  rw [dite_eq_left ⟨by omega, by simp, ht, hc⟩]
  have hq' : (⟨q.val + 1 - 1, by simp⟩ : Fin D) = q := Fin.ext (by simp)
  simp only [hq']
  simp only [actMove, tArrival, hq, ↓reduceIte]

/-- **Following the plan**: a valid (non-backtracking, `hl`) walk is followed port by port. -/
theorem path_iter (lab : ℕ) : ∀ (l : List (Fin D)) (v : V) (t e L o : ℕ)
    (stk : List (ℕ × ℕ)) (se : List (List ℕ)) (pr : Option (Fin D)) (_hl : NB G v pr l),
    (tStep G lab)^[l.length] (v, TS.mk t 1 e stk se L (vals l) o) =
      (wend G v l, TS.mk (t + l.length) 1 e stk se L [] o)
  | [], v, t, e, L, o, stk, se, _, _ => rfl
  | q :: l, v, t, e, L, o, stk, se, _, hl => by
    rw [List.length_cons, Function.iterate_succ_apply]
    simp only [vals, List.map_cons]
    rw [path_step _ _ _ _ _ _ _ _ _ _ hl.1, show List.map Fin.val l = vals l from rfl,
      path_iter lab l _ _ _ _ _ _ _ _ hl.2.2]
    simp only [wend]
    congr 2; omega

/-- **Waiting**: before the label phase, or with no other node, the agent stays. -/
theorem wait_iter (lab : ℕ) (v : V) (t e L o : ℕ) (stk : List (ℕ × ℕ)) (se : List (List ℕ)) :
    ∀ j, (o = 0 ∨ t + j ≤ k0 L) →
      (tStep G lab)^[j] (v, TS.mk t 1 e stk se L [] o) = (v, TS.mk (t + j) 1 e stk se L [] o)
  | 0, _ => rfl
  | j + 1, h => by
    rw [Function.iterate_succ_apply', wait_iter lab v t e L o stk se j (by omega), stay_step]
    · rfl
    · rintro ⟨h1, h2, -⟩; omega

/-- The number of crossings in the first `i` rounds of the label phase. -/
def cnt (lab : ℕ) (i : ℕ) : ℕ := ((List.range i).filter fun j => ext lab j).length

/-- Extending the label phase by one round adds the new symbol: `cnt lab (i + 1)` counts one
more than `cnt lab i` when `ext lab i` is true, and the same otherwise. -/
theorem cnt_succ (lab i : ℕ) : cnt lab (i + 1) = cnt lab i + if ext lab i then 1 else 0 := by
  unfold cnt
  rw [List.range_succ, List.filter_append]
  split_ifs with h <;> simp [h]

/-- **The label phase**: from round `k0`, at `v` with the port `p` to the other centre node, the
agent is at `v` after an even number of crossings and at `nbr v p` after an odd one. -/
theorem k2_iter (lab : ℕ) (v : V) (p : Fin D) (hp : p.val < G.degree v) (e L : ℕ)
    (stk : List (ℕ × ℕ)) (se : List (List ℕ)) : ∀ i,
    (tStep G lab)^[i] (v, TS.mk (k0 L) 1 e stk se L [] (p.val + 1)) =
      if Even (cnt lab i) then (v, TS.mk (k0 L + i) 1 e stk se L [] (p.val + 1))
      else (G.nbr v p, TS.mk (k0 L + i) 1 e stk se L [] ((G.rev v p).val + 1))
  | 0 => by simp [cnt]
  | i + 1 => by
    rw [Function.iterate_succ_apply', k2_iter lab v p hp e L stk se i, cnt_succ]
    have hti : k0 L + i - k0 L = i := by omega
    by_cases he : Even (cnt lab i) <;> by_cases hc : ext lab i = true
    · have hodd : ¬ Even (cnt lab i + 1) := by rw [Nat.even_add_one]; exact not_not.2 he
      simp only [he, hc, ite_true, hodd, ite_false]
      rw [cross_step lab v p (k0 L + i) e L stk se (by omega) (by rw [hti]; exact hc) hp]; rfl
    · simp only [Bool.not_eq_true] at hc
      simp only [he, hc, ite_true, Bool.false_eq_true, ite_false, add_zero]
      rw [stay_step _ _ _ _ _ _ _ _ (by rintro ⟨-, -, h⟩; rw [hti, hc] at h; simp at h)]; rfl
    · have heven : Even (cnt lab i + 1) := by
        rcases Nat.even_or_odd (cnt lab i) with h | h
        · exact absurd h he
        · exact h.add_one
      simp only [he, hc, ite_true, heven, ite_false]
      rw [cross_step lab (G.nbr v p) (G.rev v p) (k0 L + i) e L stk se (by omega)
        (by rw [hti]; exact hc) (G.rev_valid v p hp), G.rev_spec v p hp,
        MobilityMatters.Survey.Exploration.ChooseNextTree.rev_rev G hp]; rfl
    · simp only [Bool.not_eq_true] at hc
      simp only [he, hc, Bool.false_eq_true, ite_false, add_zero]
      rw [stay_step _ _ _ _ _ _ _ _ (by rintro ⟨-, -, h⟩; rw [hti, hc] at h; simp at h)]; rfl

end after

/-! ## 8. The whole solo run, and two solo runs meet -/

section meet

variable {V : Type*} {D : ℕ} {G : PortGraph V D} [Fintype V] [DecidableEq V]
  {H : SimpleGraph V} [DecidableRel H.Adj] (ht : H.IsTree)
  (compat : ∀ v w, H.Adj v w ↔ ∃ p : Fin D, p.val < G.degree v ∧ G.nbr v p = w)
  (s : V) (h0 : 0 < G.degree s)

omit [Fintype V] [DecidableEq V] in
/-- Every address visited by time `t` is recorded: for all `t` and `j` with `j ≤ t`, the value
list `vals (addr G s h0 j)` occurs in `seenT s h0 t`, the list of recorded addresses. -/
theorem mem_seenT_aux [Fintype V] [DecidableEq V] :
    ∀ t j, j ≤ t → vals (addr G s h0 j) ∈ seenT s h0 t
  | 0, j, h => by rw [Nat.le_zero.1 h]; exact List.mem_singleton_self _
  | t + 1, j, h => by
    rcases Nat.lt_or_ge j (t + 1) with h' | h'
    · exact List.mem_cons_of_mem _ (mem_seenT_aux t j (by omega))
    · rw [show j = t + 1 by omega]; exact List.mem_cons_self

omit [Fintype V] [DecidableEq V] in
/-- Soundness of the record: every `b` in `seenT s h0 t` is the value list of the address at
some `j ≤ t`, i.e. there exists `j ≤ t` with `b = vals (addr G s h0 j)`; nothing spurious is
recorded. -/
theorem seenT_sound : ∀ t, ∀ b ∈ seenT s h0 t, ∃ j ≤ t, b = vals (addr G s h0 j)
  | 0, b, hb => ⟨0, le_rfl, List.mem_singleton.1 hb⟩
  | t + 1, b, hb => by
    rcases List.mem_cons.1 hb with rfl | hb
    · exact ⟨t + 1, le_rfl, rfl⟩
    · obtain ⟨j, hj, rfl⟩ := seenT_sound t b hb
      exact ⟨j, by omega, rfl⟩

include ht compat in
omit [DecidableRel H.Adj] in
/-- **The record of a full tour.** -/
theorem recorded : Recorded (G := G) s (seenT s h0 (tourLen s h0)) where
  sound b hb := by
    obtain ⟨j, -, rfl⟩ := seenT_sound s h0 _ b hb
    exact ⟨_, (stk_spec s h0 j).2.1, rfl⟩
  complete v := by
    obtain ⟨t, htL, hv⟩ := cover ht compat s h0 v
    exact ⟨_, (stk_spec s h0 t).2.1, hv, mem_seenT_aux s h0 _ t htL.le⟩

include ht compat in
omit [DecidableRel H.Adj] in
/-- **The plan round**: at the end of the tour the agent is back at the start and makes its plan. -/
theorem plan_round (lab : ℕ) :
    tStep G lab (nd G (dart0 s h0) (tourLen s h0), dfsState s h0 (tourLen s h0)) =
      (s, TS.mk (tourLen s h0 + 1) 1 (dfsState s h0 (tourLen s h0)).entry
        [] (seenT s h0 (tourLen s h0)) (tourLen s h0)
        (planTarget (seenT s h0 (tourLen s h0))) (otherCode (seenT s h0 (tourLen s h0)))) := by
  have hL := tourLen_pos s h0
  obtain ⟨h1, h2⟩ := (detect ht compat s h0 (tourLen s h0) hL le_rfl).2 rfl
  have hn : nd G (dart0 s h0) (tourLen s h0) = s := by
    rw [← (stk_spec s h0 _).2.2, h1]; rfl
  have hcond : 1 ≤ (dfsState s h0 (tourLen s h0)).t ∧ (dfsState s h0 (tourLen s h0)).stack = [] ∧
      exitOf (G.degree (nd G (dart0 s h0) (tourLen s h0))) (dfsState s h0 (tourLen s h0)).entry
        = 0 := ⟨hL, (stackN_nil s h0 _).2 h1, by rw [exit_eq]; exact h2⟩
  unfold tStep tDecide
  simp only [show (dfsState s h0 (tourLen s h0)).mode = 0 from rfl, ite_true, hcond, and_self]
  refine Prod.ext ?_ rfl
  show nd G (dart0 s h0) (tourLen s h0) = s
  exact hn

/-- The round after the tour. -/
noncomputable abbrev Lt := tourLen s h0

include ht compat in
/-- **The solo run from round `k0`**: at the target `c`, a centre node; with no other centre node it
stays there, else it is at `c` after an even number of crossings and at the other centre node after
an odd one. -/
theorem solo_after [Nonempty V] (lab : ℕ) : ∃ a, NB G s none a ∧ ecc H (wend G s a) = radius H ∧
    match otherPort (seenT s h0 (tourLen s h0)) with
    | none => (∀ c, ecc H c = radius H → c = wend G s a) ∧
        ∀ i, ((tStep G lab)^[k0 (tourLen s h0) + i] (s, tsInit)).1 = wend G s a
    | some p => ∃ hp : p < D, p < G.degree (wend G s a) ∧
        ecc H (G.nbr (wend G s a) ⟨p, hp⟩) = radius H ∧
        G.nbr (wend G s a) ⟨p, hp⟩ ≠ wend G s a ∧
        ∀ i, ((tStep G lab)^[k0 (tourLen s h0) + i] (s, tsInit)).1 =
          if Even (cnt lab i) then wend G s a else G.nbr (wend G s a) ⟨p, hp⟩ := by
  set L := tourLen s h0 with hLdef
  set S := seenT s h0 L
  obtain ⟨a, ha, hta, hac, hoth⟩ := plan_spec ht compat (recorded ht compat s h0)
  refine ⟨a, ha, hac, ?_⟩
  -- the run up to the end of the walk to the target
  have hlen : a.length ≤ L / 2 := by
    have := length_lt_card ht compat s a ha
    have hL := tourLen_eq ht compat s h0
    omega
  set e := (dfsState s h0 L).entry
  have hrun : (tStep G lab)^[L + 1 + a.length] (s, tsInit) =
      (wend G s a, TS.mk (L + 1 + a.length) 1 e [] S L [] (otherCode S)) := by
    rw [show L + 1 + a.length = a.length + (1 + L) by omega, Function.iterate_add_apply,
      Function.iterate_add_apply, dfs_iter s h0 ht compat lab L le_rfl]
    rw [show (tStep G lab)^[1] (nd G (dart0 s h0) L, dfsState s h0 L) =
        tStep G lab (nd G (dart0 s h0) L, dfsState s h0 L) from rfl, plan_round ht compat s h0 lab,
      hta, path_iter lab a _ _ _ _ _ _ _ none ha]
    congr 2; omega
  have hk0 : (tStep G lab)^[k0 L] (s, tsInit) =
      (wend G s a, TS.mk (k0 L) 1 e [] S L [] (otherCode S)) := by
    rw [show k0 L = (k0 L - (L + 1 + a.length)) + (L + 1 + a.length) by unfold k0; omega,
      Function.iterate_add_apply, hrun, wait_iter]
    · congr 2; unfold k0; omega
    · right; unfold k0; omega
  have hiter : ∀ i, (tStep G lab)^[k0 L + i] (s, tsInit) =
      (tStep G lab)^[i] (wend G s a, TS.mk (k0 L) 1 e [] S L [] (otherCode S)) := by
    intro i; rw [Nat.add_comm, Function.iterate_add_apply, hk0]
  have hS : seenT s h0 (tourLen s h0) = S := rfl
  rw [hS] at hoth
  revert hoth hiter
  unfold otherCode
  rcases hop : otherPort S with _ | ⟨p⟩
  · intro hoth hiter
    refine ⟨hoth, fun i => ?_⟩
    rw [hiter, wait_iter _ _ _ _ _ _ _ _ i (Or.inl rfl)]
  · rintro ⟨hp, hpd, hpc, hpne⟩ hiter
    refine ⟨hp, hpd, hpc, hpne, fun i => ?_⟩
    rw [hiter]
    have := k2_iter (G := G) lab (wend G s a) ⟨p, hp⟩ hpd e L [] S i
    rw [this]
    split_ifs <;> rfl

end meet

/-! ## 9. Two solo runs meet, whatever the delay -/

section two

variable {V : Type*} {D : ℕ} {G : PortGraph V D} [Fintype V] [DecidableEq V]
  {H : SimpleGraph V} [DecidableRel H.Adj] (ht : H.IsTree)
  (compat : ∀ v w, H.Adj v w ↔ ∃ p : Fin D, p.val < G.degree v ∧ G.nbr v p = w)

/-- The node of the agent labelled `lab`, started at `s` and woken up in round `w`, in round
`r` (on its start node before `w`). -/
def posAt (G : PortGraph V D) (lab : ℕ) (s : V) (w r : ℕ) : V :=
  ((tStep G lab)^[r - w] (s, tsInit)).1

/-- The number of its own rounds by which every agent meets the other, whatever the delay. -/
def kmax (n la lb : ℕ) : ℕ := 2 * (n - 1) + k0 (2 * (n - 1)) + 2 * Nat.size (min la lb) + 4

/-- The two agents' crossings have the same parity, `j` rounds into the later agent's label
phase. -/
def parQ (la lb τ j : ℕ) : Prop := (Even (cnt la (τ + j)) ↔ Even (cnt lb j))

/-- Stepping the parity relation by one round: `parQ la lb τ (j + 1)` holds exactly when
`parQ la lb τ j` holds exactly when the next symbols agree, `ext la (τ + j) = ext lb j` (the
offset `τ` applies to the first agent's sequence). -/
theorem parQ_step (la lb τ j : ℕ) :
    parQ la lb τ (j + 1) ↔ (parQ la lb τ j ↔ ext la (τ + j) = ext lb j) := by
  unfold parQ
  rw [show τ + (j + 1) = (τ + j) + 1 by omega, cnt_succ, cnt_succ]
  rcases Bool.eq_false_or_eq_true (ext la (τ + j)) with h1 | h1 <;>
    rcases Bool.eq_false_or_eq_true (ext lb j) with h2 | h2 <;>
    simp only [h1, h2, Bool.false_eq_true, ite_false, ite_true, add_zero, Nat.even_add_one] <;>
    tauto

/-- **Up to the first differing symbol the parity relation is kept, and there it flips.** -/
theorem parQ_flip (la lb τ js : ℕ) (hjs : ext la (τ + js) ≠ ext lb js)
    (hbefore : ∀ j < js, ext la (τ + j) = ext lb j) :
    (parQ la lb τ 0 ∨ parQ la lb τ (js + 1)) ∧ (¬ parQ la lb τ 0 ∨ ¬ parQ la lb τ (js + 1)) := by
  have hagree : ∀ j ≤ js, (parQ la lb τ j ↔ parQ la lb τ 0) := by
    intro j hj
    induction j with
    | zero => exact Iff.rfl
    | succ j ih =>
      have e := parQ_step la lb τ j
      have e2 := ih (by omega)
      have e3 := hbefore j (by omega)
      tauto
  have e := parQ_step la lb τ js
  have e2 := hagree js le_rfl
  tauto

include ht compat in
/-- **Two solo runs meet, the first agent woken up no later**: the later agent meets the other
within `k0 + 2 size(λ) + 4` of its own rounds, and neither agent takes more than `kmax` of its
own rounds. -/
theorem solo_meet_le [Nonempty V] (la lb : ℕ) (ha : 1 ≤ la) (hb : 1 ≤ lb) (hab : la ≠ lb)
    (sA sB : V) (hA : 0 < G.degree sA) (hB : 0 < G.degree sB) (wA wB : ℕ) (hw : wA ≤ wB) :
    ∃ r, r ≤ wB + (k0 (2 * (Fintype.card V - 1)) + 2 * Nat.size (min la lb) + 4) ∧
      r - wA ≤ kmax (Fintype.card V) la lb ∧ r - wB ≤ kmax (Fintype.card V) la lb ∧
      posAt G la sA wA r = posAt G lb sB wB r := by
  have hLA := tourLen_eq ht compat sA hA
  have hLB := tourLen_eq ht compat sB hB
  set L := 2 * (Fintype.card V - 1)
  set K := k0 L
  set τ := wB - wA
  by_cases hτ : L ≤ τ
  · -- the first agent's tour reaches the sleeping one
    obtain ⟨t, htL, hv⟩ := cover ht compat sA hA sB
    have hpos : ((tStep G la)^[t] (sA, tsInit)).1 = sB := by
      rw [dfs_iter sA hA ht compat la t htL.le, ← (stk_spec sA hA t).2.2, hv]
    refine ⟨wA + t, ?_, ?_, ?_, ?_⟩
    · rw [hLA] at htL; omega
    · unfold kmax; rw [hLA] at htL; omega
    · unfold kmax; rw [hLA] at htL; omega
    · unfold posAt
      rw [show wA + t - wA = t by omega, show wA + t - wB = 0 by rw [hLA] at htL; omega, hpos]
      rfl
  · push Not at hτ
    obtain ⟨aA, haA, hcA, hA'⟩ := solo_after ht compat sA hA la
    obtain ⟨aB, haB, hcB, hB'⟩ := solo_after ht compat sB hB lb
    set cA := wend G sA aA
    set cB := wend G sB aB
    have hposA : ∀ j, posAt G la sA wA (wB + K + j) =
        ((tStep G la)^[k0 (tourLen sA hA) + (τ + j)] (sA, tsInit)).1 := by
      intro j; unfold posAt; rw [hLA]; congr 2; omega
    have hposB : ∀ j, posAt G lb sB wB (wB + K + j) =
        ((tStep G lb)^[k0 (tourLen sB hB) + j] (sB, tsInit)).1 := by
      intro j; unfold posAt; rw [hLB]; congr 2; omega
    have hbnd : ∀ j, j ≤ 2 * Nat.size (min la lb) + 4 →
        wB + K + j ≤ wB + (K + 2 * Nat.size (min la lb) + 4) ∧
        wB + K + j - wA ≤ kmax (Fintype.card V) la lb ∧
        wB + K + j - wB ≤ kmax (Fintype.card V) la lb := by
      intro j hj
      have hτ' : wB - wA < L := hτ
      have e1 : kmax (Fintype.card V) la lb = L + K + 2 * Nat.size (min la lb) + 4 := rfl
      rw [e1]
      refine ⟨by omega, by omega, by omega⟩
    have hsz : 0 ≤ 2 * Nat.size (min la lb) + 4 := by omega
    revert hA' hB'
    rcases hoA : otherPort (seenT sA hA (tourLen sA hA)) with _ | ⟨pA⟩ <;>
      rcases hoB : otherPort (seenT sB hB (tourLen sB hB)) with _ | ⟨pB⟩
    · rintro ⟨huA, hrA⟩ ⟨-, hrB⟩
      obtain ⟨h1, h2, h3⟩ := hbnd 0 hsz
      refine ⟨wB + K + 0, h1, h2, h3, ?_⟩
      rw [hposA, hposB, hrA, hrB]; exact (huA cB hcB).symm
    · rintro ⟨huA, -⟩ ⟨hpB, -, hcB', hneB, -⟩
      exact absurd ((huA _ hcB').trans (huA cB hcB).symm) hneB
    · rintro ⟨hpA, -, hcA', hneA, -⟩ ⟨huB, -⟩
      exact absurd ((huB _ hcA').trans (huB cA hcA).symm) hneA
    · rintro ⟨hpA, hpdA, hcA', hneA, hrA⟩ ⟨hpB, hpdB, hcB', hneB, hrB⟩
      set cA' := G.nbr cA ⟨pA, hpA⟩
      set cB' := G.nbr cB ⟨pB, hpB⟩
      -- the other agent's two nodes are the same two
      have hBin : cB = cA ∨ cB = cA' := by
        by_contra h; push Not at h
        exact centre_two ht compat cA cA' cB hcA hcA' hcB (Ne.symm hneA) (Ne.symm h.1)
          (Ne.symm h.2)
      have hB'in : cB' = (if cB = cA then cA' else cA) := by
        split_ifs with h
        · by_contra h'
          have : cB' ≠ cA := fun e => hneB (e.trans h.symm)
          exact centre_two ht compat cA cA' cB' hcA hcA' hcB' (Ne.symm hneA) (Ne.symm this) (Ne.symm h')
        · have hcBA' : cB = cA' := hBin.resolve_left h
          by_contra h'
          have : cB' ≠ cA' := fun e => hneB (e.trans hcBA'.symm)
          exact centre_two ht compat cA cA' cB' hcA hcA' hcB' (Ne.symm hneA) (Ne.symm h') (Ne.symm this)
      -- where the two agents are, by the parities of their crossings
      have hmeet : ∀ j, (parQ la lb τ j ↔ cB = cA) →
          posAt G la sA wA (wB + K + j) = posAt G lb sB wB (wB + K + j) := by
        intro j hQ
        rw [hposA, hposB, hrA, hrB, hB'in]
        unfold parQ at hQ
        by_cases hc : cB = cA
        · have hq := hQ.2 hc
          by_cases he : Even (cnt lb j)
          · rw [ite_eq_left (hq.2 he), ite_eq_left he, hc]
          · rw [ite_eq_right (fun h => he (hq.1 h)), ite_eq_right he, ite_eq_left hc]
        · have hq : ¬ (Even (cnt la (τ + j)) ↔ Even (cnt lb j)) := fun h => hc (hQ.1 h)
          have hcB : cB = cA' := hBin.resolve_left hc
          by_cases he : Even (cnt lb j)
          · have : ¬ Even (cnt la (τ + j)) := fun h => hq ⟨fun _ => he, fun _ => h⟩
            rw [ite_eq_right this, ite_eq_left he, hcB]
          · have : Even (cnt la (τ + j)) := by
              by_contra h; exact hq ⟨fun h' => absurd h' h, fun h' => absurd h' he⟩
            rw [ite_eq_left this, ite_eq_right he, ite_eq_right hc]
      obtain ⟨j0, hj0, hd0⟩ := ext_differ la lb ha hb hab τ
      have hex : ∃ j, ext la (τ + j) ≠ ext lb j := ⟨j0, hd0⟩
      obtain ⟨js, hjs, hbefore, hjsle⟩ : ∃ js, ext la (τ + js) ≠ ext lb js ∧
          (∀ j < js, ext la (τ + j) = ext lb j) ∧ js ≤ j0 :=
        ⟨Nat.find hex, Nat.find_spec hex,
          fun j hj => by by_contra h; exact Nat.find_min hex hj h, Nat.find_min' hex hd0⟩
      obtain ⟨hf1, hf2⟩ := parQ_flip la lb τ js hjs hbefore
      by_cases h0 : (parQ la lb τ 0 ↔ cB = cA)
      · obtain ⟨h1, h2, h3⟩ := hbnd 0 hsz
        exact ⟨wB + K + 0, h1, h2, h3, hmeet 0 h0⟩
      · obtain ⟨h1, h2, h3⟩ := hbnd (js + 1) (by omega)
        refine ⟨wB + K + (js + 1), h1, h2, h3, hmeet _ ?_⟩
        tauto

include ht compat in
/-- **Two solo runs meet, whatever the delay**, by `k0 + 2 size(λ) + 4` rounds after the later
start, and neither agent takes more than `kmax` of its own rounds. -/
theorem solo_meet_delay [Nonempty V] (la lb : ℕ) (ha : 1 ≤ la) (hb : 1 ≤ lb) (hab : la ≠ lb)
    (sA sB : V) (hA : 0 < G.degree sA) (hB : 0 < G.degree sB) (wA wB : ℕ) :
    ∃ r, r ≤ max wA wB + (k0 (2 * (Fintype.card V - 1)) + 2 * Nat.size (min la lb) + 4) ∧
      r - wA ≤ kmax (Fintype.card V) la lb ∧ r - wB ≤ kmax (Fintype.card V) la lb ∧
      posAt G la sA wA r = posAt G lb sB wB r := by
  rcases le_total wA wB with hw | hw
  · obtain ⟨r, h1, h2, h3, h4⟩ := solo_meet_le ht compat la lb ha hb hab sA sB hA hB wA wB hw
    exact ⟨r, by rw [max_eq_right hw]; exact h1, h2, h3, h4⟩
  · obtain ⟨r, h1, h2, h3, h4⟩ := solo_meet_le ht compat lb la hb ha (Ne.symm hab) sB sA hB hA wB wA hw
    refine ⟨r, by rw [max_eq_left hw, min_comm]; exact h1, ?_, ?_, h4.symm⟩
    · unfold kmax at h3 ⊢; rw [min_comm]; exact h3
    · unfold kmax at h2 ⊢; rw [min_comm]; exact h2

end two

/-! ## 10. The program in the engine -/

attribute [local irreducible] tDecide

open MobilityMatters.Common
open MobilityMatters.Formalization
open MobilityMatters.Graphs
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Assemble.GraphAgents.Compose
open MobilityMatters.Survey.Rendezvous.Models
open MobilityMatters.Schedule

/-- **The program**: two agents, one state, one data value, a register holding the encoded state
`TS`.  An agent that sees the other one stays for ever. -/
def tProgram : GraphAgentProgram where
  agents := 2
  hagents := by decide
  states := 1
  hstates := le_rfl
  dataStates := 1
  hdata := le_rfl
  usesReg := true
  init := 0
  initLight := fun _ => ⟨⟨none, 0⟩, none, (Encodable.encode tsInit : ℕ)⟩
  compute := fun D _ snap =>
    if 2 ≤ snap.extra then (0, snap.own, .stay)
    else
      (0, { snap.own with
          reg := (Encodable.encode (tDecide (snap.own.label.getD 0) D snap.degree snap.arrival
            (Denumerable.ofNat TS snap.own.reg)).1 : ℕ) },
        (tDecide (snap.own.label.getD 0) D snap.degree snap.arrival
          (Denumerable.ofNat TS snap.own.reg)).2)

/-- The program, with an output channel that produces nothing. -/
def tAlgorithm : GraphAgentAlgorithm where
  program := tProgram
  output := fun _ => ⟨fun _ _ => ⟨none, none, none, none⟩⟩

/-- The program does not read the co-located agents (it reads only their number). -/
theorem t_admissible (axes : GraphAgentAxes) :
    axes.communication = .none → tProgram.Silent :=
  fun _ _ _ _ => rfl

section step

variable {w : GraphAgentInstance} (active : Set (Fin tProgram.agents))
  (adv : (graphAgentSystem w tProgram).Adv) (c : GraphAgentConf w tProgram)

/-- The (node, state) of an agent. -/
def tpOf (c : GraphAgentConf w tProgram) (i : Fin tProgram.agents) : Fin w.n × TS :=
  ((c i).1.1, Denumerable.ofNat TS (c i).1.2.reg)

/-- The `extra` field of the look for agent `i` is the number of agents co-located with `i`:
it equals the cardinality of the filter of `Finset.univ` keeping those agents `a` with
`(c a).1.1 = (c i).1.1` (the same node as `i`, including `i` itself). -/
theorem t_look_extra (i : Fin tProgram.agents) :
    ((graphAgentSystem w tProgram).look adv (fun j => (c j).1) i).extra =
      (@Finset.filter _ (fun a => @Eq (Fin w.n) (c a).1.1 (c i).1.1)
        (fun _ => instDecidableEqFin w.n _ _) Finset.univ).card := rfl

/-- If the two agents `a` and `b` are distinct and at different nodes (`(c a).1.1 ≠ (c b).1.1`),
then `b`'s look reports `extra < 2`: the co-located filter is the singleton `{b}`, of
cardinality one. -/
theorem t_extra_lt_two {a b : Fin tProgram.agents} (hab : a ≠ b) (hne : (c a).1.1 ≠ (c b).1.1) :
    ((graphAgentSystem w tProgram).look adv (fun j => (c j).1) b).extra < 2 := by
  rw [t_look_extra]
  have : (@Finset.filter _ (fun x => @Eq (Fin w.n) (c x).1.1 (c b).1.1)
      (fun _ => instDecidableEqFin w.n _ _) Finset.univ) = {b} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hx
      by_contra hxb
      have hxa : x = a := by
        have h1 := x.isLt; have h2 := a.isLt; have h3 := b.isLt
        have h4 : a.val ≠ b.val := fun h => hab (Fin.ext h)
        have h5 : x.val ≠ b.val := fun h => hxb (Fin.ext h)
        change x.val < 2 at h1; change a.val < 2 at h2; change b.val < 2 at h3
        exact Fin.ext (by omega)
      exact hne (hxa ▸ hx)
    · rintro rfl; rfl
  rw [this, Finset.card_singleton]
  omega

theorem t_two_le_extra {a b : Fin tProgram.agents} (hab : a ≠ b) (heq : (c a).1.1 = (c b).1.1) :
    2 ≤ ((graphAgentSystem w tProgram).look adv (fun j => (c j).1) b).extra := by
  rw [t_look_extra, ← Finset.card_pair hab]
  apply Finset.card_le_card
  intro x hx
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rcases hx with rfl | rfl
  · exact heq
  · rfl

theorem t_step_label (i : Fin tProgram.agents) :
    (Common.step (graphAgentSystem w tProgram) (tProgram.toAlgorithm w)
      active adv c i).1.2.label = (c i).1.2.label := by
  unfold Common.step
  by_cases hi : i ∈ active
  · simp only [hi, ite_true]
    rfl
  · simp only [hi, ite_false]

/-- An agent that sees another agent at its node keeps its node and its light. -/
theorem t_step_still (i : Fin tProgram.agents)
    (hs : 2 ≤ ((graphAgentSystem w tProgram).look adv (fun j => (c j).1) i).extra) :
    (Common.step (graphAgentSystem w tProgram) (tProgram.toAlgorithm w)
      active adv c i).1 = (c i).1 := by
  unfold Common.step
  by_cases hi : i ∈ active
  · simp only [hi, ite_true]
    have hc : tProgram.compute w.D (c i).2
        ((graphAgentSystem w tProgram).look adv (fun j => (c j).1) i) =
        (⟨0, tProgram.hstates⟩,
          ((graphAgentSystem w tProgram).look adv (fun j => (c j).1) i).own, .stay) :=
      ite_eq_left hs
    simp only [GraphAgentProgram.toAlgorithm, GraphAgentProgram.computeFixed, hc]
    rfl
  · simp only [hi, ite_false]

theorem t_move_eq (pos : Fin tProgram.agents → (graphAgentSystem w tProgram).Pos ×
      (graphAgentSystem w tProgram).Light) (i : Fin tProgram.agents)
    (act : AgentAct (Fin w.D)) :
    (graphAgentSystem w tProgram).move adv pos i act = actMove w.G (pos i).1 act := by
  cases act <;> rfl

/-- An active agent that is alone makes one step of its solo run. -/
theorem t_step_walk (i : Fin tProgram.agents) (hi : i ∈ active) (lab : ℕ)
    (hl : (c i).1.2.label = some lab)
    (hx : ((graphAgentSystem w tProgram).look adv (fun j => (c j).1) i).extra < 2) :
    tpOf (Common.step (graphAgentSystem w tProgram) (tProgram.toAlgorithm w)
      active adv c) i = tStep w.G lab (tpOf c i) := by
  unfold tpOf Common.step
  simp only [hi, ite_true]
  have hc : tProgram.compute w.D (c i).2
      ((graphAgentSystem w tProgram).look adv (fun j => (c j).1) i) =
      (⟨0, tProgram.hstates⟩, { (c i).1.2 with
          reg := (Encodable.encode (tDecide lab w.D (w.G.degree (c i).1.1) (tArrival w.G (c i).1.1)
            (Denumerable.ofNat TS (c i).1.2.reg)).1 : ℕ) },
        (tDecide lab w.D (w.G.degree (c i).1.1) (tArrival w.G (c i).1.1)
          (Denumerable.ofNat TS (c i).1.2.reg)).2) := by
    have h1 : ((graphAgentSystem w tProgram).look adv (fun j => (c j).1) i).own.label.getD 0
        = lab := by
      change (c i).1.2.label.getD 0 = lab
      rw [hl]; rfl
    refine (ite_eq_right (by omega)).trans ?_
    rw [h1]
    rfl
  simp only [GraphAgentProgram.toAlgorithm, GraphAgentProgram.computeFixed, hc]
  unfold tStep
  rw [Denumerable.ofNat_encode, t_move_eq]

end step

/-- The smaller label of a two-agent instance. -/
noncomputable def minLabelOf (w : GraphAgentInstance) : ℕ :=
  Assemble.GraphAgentsArbitraryLabels.minLabel w

theorem minLabelOf_pair (w : GraphAgentInstance) (hteam : w.team = 2)
    (a b : Fin tProgram.agents) (hab : a ≠ b) :
    min (w.labels (Fin.cast hteam.symm a)) (w.labels (Fin.cast hteam.symm b)) = minLabelOf w := by
  set ia := Fin.cast hteam.symm a
  set ib := Fin.cast hteam.symm b
  have hiab : ia ≠ ib := fun h => hab (Fin.cast_injective _ h)
  obtain ⟨k, hk⟩ := Assemble.GraphAgentsArbitraryLabels.minLabel_attained w
  have h1 := Assemble.GraphAgentsArbitraryLabels.minLabel_le w ia
  have h2 := Assemble.GraphAgentsArbitraryLabels.minLabel_le w ib
  have hk2 : k = ia ∨ k = ib := by
    have := k.isLt; have := ia.isLt; have := ib.isLt
    have h4 : ia.val ≠ ib.val := fun h => hiab (Fin.ext h)
    rcases Nat.lt_or_ge k.val 1 with h5 | h5
    · by_cases h6 : ia.val = 0
      · exact Or.inl (Fin.ext (by omega))
      · exact Or.inr (Fin.ext (by omega))
    · by_cases h6 : ia.val = 1
      · exact Or.inl (Fin.ext (by omega))
      · exact Or.inr (Fin.ext (by omega))
  unfold minLabelOf
  rcases hk2 with rfl | rfl <;> omega

theorem minLabelOf_pos (w : GraphAgentInstance) (_hteam : w.team = 2) (hpos : ∀ i, 0 < w.labels i) :
    1 ≤ minLabelOf w := by
  obtain ⟨k, hk⟩ := Assemble.GraphAgentsArbitraryLabels.minLabel_attained w
  unfold minLabelOf; rw [← hk]; exact hpos k

theorem t_step_idle {w : GraphAgentInstance} (active : Set (Fin tProgram.agents))
    (adv : (graphAgentSystem w tProgram).Adv) (c : GraphAgentConf w tProgram)
    (i : Fin tProgram.agents) (hi : i ∉ active) :
    Common.step (graphAgentSystem w tProgram) (tProgram.toAlgorithm w) active adv c i = c i := by
  unfold Common.step
  simp only [hi, ite_false]

section run

variable {w : GraphAgentInstance}
  (e : Common.RelaxedExecution (graphAgentSystem w tProgram) (tProgram.toAlgorithm w))
  (hfol : ∀ t i, e.FollowsStep t i) (wake : Fin tProgram.agents → ℕ)
  (hds : ∀ t i, i ∈ e.sched t ↔ wake i ≤ t)
include hfol

theorem t_conf_succ_eq (t : ℕ) :
    e.conf (t + 1) = Common.step (graphAgentSystem w tProgram) (tProgram.toAlgorithm w)
      (e.sched t) (e.adv t) (e.conf t) :=
  funext (hfol t)

theorem t_label_const (i : Fin tProgram.agents) :
    ∀ t, (e.conf t i).1.2.label = (e.conf 0 i).1.2.label
  | 0 => rfl
  | t + 1 => by rw [t_conf_succ_eq e hfol, t_step_label, t_label_const i t]

variable (a b : Fin tProgram.agents) (hab : a ≠ b) (la lb : ℕ)
  (hla : (e.conf 0 a).1.2.label = some la) (hlb : (e.conf 0 b).1.2.label = some lb)
  (r0 : ℕ)
  (hr0 : ((tStep w.G la)^[r0 - wake a] (tpOf (e.conf 0) a)).1 =
    ((tStep w.G lb)^[r0 - wake b] (tpOf (e.conf 0) b)).1)
  (hmin : ∀ r < r0, ((tStep w.G la)^[r - wake a] (tpOf (e.conf 0) a)).1 ≠
    ((tStep w.G lb)^[r - wake b] (tpOf (e.conf 0) b)).1)
include hds hab hla hlb hr0 hmin

/-- **The run follows the solo runs, each from its wake-up round, until their first common node,
and stays there.** -/
theorem t_run_eq : ∀ t,
    tpOf (e.conf t) a = (tStep w.G la)^[min t r0 - wake a] (tpOf (e.conf 0) a) ∧
    tpOf (e.conf t) b = (tStep w.G lb)^[min t r0 - wake b] (tpOf (e.conf 0) b)
  | 0 => by simp
  | t + 1 => by
    obtain ⟨ha, hb⟩ := t_run_eq t
    have hla' : (e.conf t a).1.2.label = some la := (t_label_const e hfol a t).trans hla
    have hlb' : (e.conf t b).1.2.label = some lb := (t_label_const e hfol b t).trans hlb
    have hpa : (e.conf t a).1.1 = (tpOf (e.conf t) a).1 := rfl
    have hpb : (e.conf t b).1.1 = (tpOf (e.conf t) b).1 := rfl
    rw [t_conf_succ_eq e hfol]
    by_cases ht : t < r0
    · have hne : (e.conf t a).1.1 ≠ (e.conf t b).1.1 := by
        rw [hpa, hpb, ha, hb, min_eq_left ht.le]; exact hmin t ht
      -- one agent, active (one more step) or asleep (no step)
      have one : ∀ (i j : Fin tProgram.agents) (lab : ℕ), i ≠ j →
          (e.conf t i).1.2.label = some lab → (e.conf t i).1.1 ≠ (e.conf t j).1.1 →
          tpOf (e.conf t) i = (tStep w.G lab)^[min t r0 - wake i] (tpOf (e.conf 0) i) →
          tpOf (Common.step (graphAgentSystem w tProgram) (tProgram.toAlgorithm w)
            (e.sched t) (e.adv t) (e.conf t)) i =
            (tStep w.G lab)^[min (t + 1) r0 - wake i] (tpOf (e.conf 0) i) := by
        intro i j lab hij hl hn hi
        rw [min_eq_left (show t + 1 ≤ r0 by omega)]
        rw [min_eq_left ht.le] at hi
        by_cases hw : wake i ≤ t
        · rw [t_step_walk _ _ _ i ((hds t i).2 hw) lab hl
            (t_extra_lt_two _ _ (Ne.symm hij) (Ne.symm hn)), hi,
            show t + 1 - wake i = (t - wake i) + 1 by omega, Function.iterate_succ_apply']
        · have hidle := t_step_idle (e.sched t) (e.adv t) (e.conf t) i
            (fun h => hw ((hds t i).1 h))
          unfold tpOf at hi ⊢
          rw [hidle, hi, show t + 1 - wake i = t - wake i by omega]
      exact ⟨one a b la hab hla' hne ha, one b a lb (Ne.symm hab) hlb' (Ne.symm hne) hb⟩
    · have heq : (e.conf t a).1.1 = (e.conf t b).1.1 := by
        rw [hpa, hpb, ha, hb, min_eq_right (by omega)]; exact hr0
      have keep : ∀ (i j : Fin tProgram.agents), i ≠ j → (e.conf t i).1.1 = (e.conf t j).1.1 →
          (Common.step (graphAgentSystem w tProgram) (tProgram.toAlgorithm w)
            (e.sched t) (e.adv t) (e.conf t) i).1 = (e.conf t i).1 := by
        intro i j hij hq
        by_cases hact : i ∈ e.sched t
        · exact t_step_still (e.sched t) (e.adv t) (e.conf t) i
            (t_two_le_extra _ _ (Ne.symm hij) hq.symm)
        · rw [t_step_idle (e.sched t) (e.adv t) (e.conf t) i hact]
      rw [min_eq_right (show r0 ≤ t + 1 by omega)]
      rw [min_eq_right (show r0 ≤ t by omega)] at ha hb
      refine ⟨?_, ?_⟩
      · unfold tpOf at ha ⊢; rw [keep a b hab heq]; exact ha
      · unfold tpOf at hb ⊢; rw [keep b a (Ne.symm hab) heq.symm]; exact hb

/-- **The two agents meet at the round `r0`.** -/
theorem t_meets : (e.conf r0 a).1.1 = (e.conf r0 b).1.1 := by
  have h := t_run_eq e hfol wake hds a b hab la lb hla hlb r0 hr0 hmin r0
  rw [min_self] at h
  change (tpOf (e.conf r0) a).1 = (tpOf (e.conf r0) b).1
  rw [h.1, h.2]; exact hr0

end run

/-- **The delay of a run is at least every wake-up round.** -/
theorem wake_le_execDelay {w : GraphAgentInstance}
    (e : Common.RelaxedExecution (graphAgentSystem w tProgram) (tProgram.toAlgorithm w))
    (wake : Fin tProgram.agents → ℕ) (hds : ∀ t i, i ∈ e.sched t ↔ wake i ≤ t)
    (i : Fin tProgram.agents) : wake i ≤ execDelay e := by
  have hex : ∃ t, ∀ j, ∃ t' ≤ t, j ∈ e.sched t' :=
    ⟨Finset.univ.sup wake, fun j => ⟨wake j, Finset.le_sup (Finset.mem_univ j),
      (hds _ j).2 le_rfl⟩⟩
  unfold execDelay
  rw [dite_eq_left hex]
  obtain ⟨t', ht', hj⟩ := @Nat.find_spec _ (fun _ => Classical.propDecidable _) hex i
  exact le_trans ((hds t' i).1 hj) ht'

/-- The delayed time is at most every delayed time bound (the legacy
`GraphAgentsDelay.instanceTimeD_le`, over the parts). -/
theorem instanceTimeD_le_parts (X : Parts) (axes : GraphAgentAxes) (a : GraphAgentAlgorithm)
    (w : GraphAgentInstance) (h : a.program.agents = w.team) (t : ℕ)
    (ht : X.TimeBoundD axes a w h t) : X.instanceTimeD axes a w ≤ t :=
  Shared.instanceTimeD_le_of_timeBoundD X axes a w h t ht

section generic

variable (axes : GraphAgentAxes)

/-- The algorithm, in the generated model of the axes. -/
def tAlgoOf : (compose axes familyGoal false (partsOf axes familyGoal)).Algo :=
  ⟨tAlgorithm, fun hc => t_admissible axes (cast (communicationOf_isNone _) hc)⟩

theorem t_follows_of_execOk (hfaults : axes.faults = .none)
    {w : GraphAgentInstance} (h : tProgram.agents = w.team)
    (e : Common.RelaxedExecution (graphAgentSystem w tProgram) (tProgram.toAlgorithm w))
    (hok : (partsOf axes familyGoal).execOk axes w h e)
    (hglob : (communicationOf axes.communication).glob = false := by decide) : ∀ t i, e.FollowsStep t i := by
  exact execOk_noFaults hfaults hok hglob

theorem t_initial_label (hids : axes.ids = .unique) (w : GraphAgentInstance)
    (h : tProgram.agents = w.team) (i : Fin tProgram.agents) :
    ((partsOf axes familyGoal).initialConf w tProgram h i).1.2.label = some (w.labels (Fin.cast h i)) := by
  show (idsOf axes.ids).visible w (Fin.cast h i) = _
  rw [hids]
  rfl

theorem t_initial_rp (w : GraphAgentInstance) (h : tProgram.agents = w.team)
    (i : Fin tProgram.agents) :
    tpOf ((partsOf axes familyGoal).initialConf w tProgram h) i = (w.start (Fin.cast h i), tsInit) :=
  Prod.ext rfl (Denumerable.ofNat_encode tsInit)

/-- The time bound of the label phase, from the later start. -/
def tbnd (w : GraphAgentInstance) (la lb : ℕ) : ℕ :=
  k0 (2 * (w.n - 1)) + 2 * Nat.size (min la lb) + 4

omit axes in
/-- **The facts of a two-agent tree instance, for given wake-up rounds**: the first meeting round
`r0` of the solo runs, at most `tbnd` after the later start, and at most `kmax` of each agent's
own rounds. -/
theorem t_instance_facts (w : GraphAgentInstance) (hteam : w.team = 2)
    (hinj : Function.Injective w.labels) (hpos : ∀ i, 0 < w.labels i) (htree : w.H.IsTree)
    (wake : Fin tProgram.agents → ℕ) :
    ∃ (a b : Fin tProgram.agents) (r0 : ℕ), a ≠ b ∧
      r0 ≤ max (wake a) (wake b) + tbnd w (w.labels (Fin.cast hteam.symm a))
        (w.labels (Fin.cast hteam.symm b)) ∧
      r0 - wake a ≤ kmax w.n (w.labels (Fin.cast hteam.symm a)) (w.labels (Fin.cast hteam.symm b)) ∧
      r0 - wake b ≤ kmax w.n (w.labels (Fin.cast hteam.symm a)) (w.labels (Fin.cast hteam.symm b)) ∧
      ((tStep w.G (w.labels (Fin.cast hteam.symm a)))^[r0 - wake a]
          (w.start (Fin.cast hteam.symm a), tsInit)).1 =
        ((tStep w.G (w.labels (Fin.cast hteam.symm b)))^[r0 - wake b]
          (w.start (Fin.cast hteam.symm b), tsInit)).1 ∧
      ∀ r < r0, ((tStep w.G (w.labels (Fin.cast hteam.symm a)))^[r - wake a]
          (w.start (Fin.cast hteam.symm a), tsInit)).1 ≠
        ((tStep w.G (w.labels (Fin.cast hteam.symm b)))^[r - wake b]
          (w.start (Fin.cast hteam.symm b), tsInit)).1 := by
  classical
  let := w.hAdj
  let a : Fin tProgram.agents := ⟨0, by decide⟩
  let b : Fin tProgram.agents := ⟨1, by decide⟩
  have hab : a ≠ b := by decide
  have hne : w.labels (Fin.cast hteam.symm a) ≠ w.labels (Fin.cast hteam.symm b) :=
    fun he => hab (Fin.cast_injective _ (hinj he))
  set sa := w.start (Fin.cast hteam.symm a)
  set sb := w.start (Fin.cast hteam.symm b)
  set la := w.labels (Fin.cast hteam.symm a)
  set lb := w.labels (Fin.cast hteam.symm b)
  have hmeet : ∃ t, t ≤ max (wake a) (wake b) + tbnd w la lb ∧ t - wake a ≤ kmax w.n la lb ∧
      t - wake b ≤ kmax w.n la lb ∧
      ((tStep w.G la)^[t - wake a] (sa, tsInit)).1 =
        ((tStep w.G lb)^[t - wake b] (sb, tsInit)).1 := by
    by_cases hs : sa = sb
    · refine ⟨0, Nat.zero_le _, by simp, by simp, ?_⟩
      simp only [Nat.zero_sub, Function.iterate_zero, id]; exact hs
    · have hdeg : ∀ x y : Fin w.n, x ≠ y → 0 < w.G.degree x := by
        intro x y hxy
        obtain ⟨l, hl, hle⟩ := exists_walk htree w.compat x y
        rcases l with _ | ⟨q, l⟩
        · exact absurd hle hxy
        · exact lt_of_le_of_lt (Nat.zero_le _) hl.1
      have : Nonempty (Fin w.n) := ⟨sa⟩
      have h := solo_meet_delay htree w.compat la lb (hpos _) (hpos _) hne sa sb
        (hdeg sa sb hs) (hdeg sb sa (Ne.symm hs)) (wake a) (wake b)
      rw [Fintype.card_fin] at h
      exact h
  have hex : ∃ t, ((tStep w.G la)^[t - wake a] (sa, tsInit)).1 =
      ((tStep w.G lb)^[t - wake b] (sb, tsInit)).1 :=
    let ⟨t, _, _, _, h⟩ := hmeet; ⟨t, h⟩
  obtain ⟨t, ht1, ht2, ht3, ht4⟩ := hmeet
  have hle := Nat.find_min' hex ht4
  exact ⟨a, b, Nat.find hex, hab, le_trans hle ht1, le_trans (Nat.sub_le_sub_right hle _) ht2,
    le_trans (Nat.sub_le_sub_right hle _) ht3, Nat.find_spec hex,
    fun r hr => Nat.find_min hex hr⟩

variable (hids : axes.ids = .unique) (hfaults : axes.faults = .none)
include hids hfaults

/-- The bound on the own rounds of an agent, by the smaller label. -/
noncomputable def kmaxW (w : GraphAgentInstance) : ℕ :=
  2 * (w.n - 1) + k0 (2 * (w.n - 1)) + 2 * Nat.size (minLabelOf w) + 4

/-- **The program solves every two-agent tree instance with distinct positive labels, whatever
the delay** (the register is bounded over the delayed runs). -/
theorem t_solves (w : GraphAgentInstance) (hteam : w.team = 2)
    (hinj : Function.Injective w.labels) (hpos : ∀ i, 0 < w.labels i) (htree : w.H.IsTree)
    (hglob : (communicationOf axes.communication).glob = false := by decide) :
    (composeDelay axes familyGoal (partsOf axes familyGoal)).Solves (tAlgoOf axes) w := by
  -- every delayed run follows the solo runs until the first meeting
  have hrun : ∀ (h' : tProgram.agents = w.team)
      (e : Common.RelaxedExecution (graphAgentSystem w tProgram) (tProgram.toAlgorithm w))
      (wake : Fin tProgram.agents → ℕ), (∀ t i, i ∈ e.sched t ↔ wake i ≤ t) →
      e.conf 0 = (partsOf axes familyGoal).initialConf w tProgram h' → (partsOf axes familyGoal).execOk axes w h' e →
      (∃ (a' b' : Fin tProgram.agents) (r0 : ℕ), a' ≠ b' ∧ (e.conf r0 a').1.1 = (e.conf r0 b').1.1) ∧
        ∀ t i, ∃ j ≤ kmaxW w, (e.conf t i).1.2.reg =
            Encodable.encode ((tStep w.G (w.labels (Fin.cast hteam.symm i)))^[j]
              (w.start (Fin.cast hteam.symm i), tsInit)).2 := by
    intro h' e wake hds h0 hok
    obtain ⟨a', b', r0, hab', -, hka, hkb, hr0, hmin⟩ :=
      t_instance_facts w hteam hinj hpos htree wake
    have hk : kmax w.n (w.labels (Fin.cast hteam.symm a')) (w.labels (Fin.cast hteam.symm b')) =
        kmaxW w := by
      unfold kmax kmaxW; rw [minLabelOf_pair w hteam a' b' hab']
    rw [hk] at hka hkb
    have hl : ∀ i, (e.conf 0 i).1.2.label = some (w.labels (Fin.cast hteam.symm i)) := fun i => by
      rw [h0]; exact t_initial_label axes hids w h' i
    have hp : ∀ i, tpOf (e.conf 0) i = (w.start (Fin.cast hteam.symm i), tsInit) := fun i => by
      rw [h0]; exact t_initial_rp axes w h' i
    have hfol := t_follows_of_execOk axes hfaults h' e hok hglob
    have hR := t_run_eq e hfol wake hds a' b' hab' _ _ (hl a') (hl b') r0
      (by rw [hp, hp]; exact hr0) (by rw [hp, hp]; exact hmin)
    refine ⟨⟨a', b', r0, hab', t_meets e hfol wake hds a' b' hab' _ _ (hl a') (hl b') r0
      (by rw [hp, hp]; exact hr0) (by rw [hp, hp]; exact hmin)⟩, fun t i => ?_⟩
    obtain ⟨hA, hB⟩ := hR t
    have hreg : (e.conf t i).1.2.reg = Encodable.encode (tpOf (e.conf t) i).2 :=
      (Denumerable.encode_ofNat _).symm
    rcases LabelBits.two_agents a' b' i hab' with hi | hi
    · subst hi
      refine ⟨min t r0 - wake i, le_trans (Nat.sub_le_sub_right (min_le_right _ _) _) hka, ?_⟩
      rw [hreg, hA, hp]
    · subst hi
      refine ⟨min t r0 - wake i, le_trans (Nat.sub_le_sub_right (min_le_right _ _) _) hkb, ?_⟩
      rw [hreg, hB, hp]
  refine ⟨hteam.symm, ⟨(tAlgoOf axes).2, ?_⟩,
    fun h => absurd h (show ¬ (goalOf familyGoal).isExploration by decide), fun _ => hteam, ?_⟩
  · -- the register is bounded over the delayed runs
    refine ⟨Finset.univ.sup (fun i : Fin tProgram.agents => (Finset.range (kmaxW w + 1)).sup
      (fun j => Nat.size (Encodable.encode ((tStep w.G (w.labels (Fin.cast hteam.symm i)))^[j]
        (w.start (Fin.cast hteam.symm i), tsInit)).2))), ?_⟩
    rintro _ ⟨r, ⟨h', e, t, i, hT, h0, hok, -, -, rfl⟩, rfl⟩
    have hT' : Assemble.GraphAgentsDelay.IsDelayedFSync e.sched := by
      exact hT
    obtain ⟨wake, hds⟩ := hT'
    obtain ⟨j, hjK, hjr⟩ := (hrun h' e wake hds h0 hok).2 t i
    show Nat.size (e.conf t i).1.2.reg ≤ _
    rw [hjr]
    refine le_trans ?_ (Finset.le_sup (f := fun i : Fin tProgram.agents =>
      (Finset.range (kmaxW w + 1)).sup (fun j =>
        Nat.size (Encodable.encode ((tStep w.G (w.labels (Fin.cast hteam.symm i)))^[j]
          (w.start (Fin.cast hteam.symm i), tsInit)).2))) (Finset.mem_univ i))
    exact Finset.le_sup (f := fun j =>
      Nat.size (Encodable.encode ((tStep w.G (w.labels (Fin.cast hteam.symm i)))^[j]
        (w.start (Fin.cast hteam.symm i), tsInit)).2)) (Finset.mem_range.2 (by omega))
  · intro h' e hT h0 hok
    obtain ⟨wake, hds⟩ := hT
    obtain ⟨⟨a', b', r0, hab', hmeet⟩, -⟩ := hrun h' e wake hds h0 hok
    exact ⟨r0, a', b', hab', hmeet⟩

/-- **The time bound over the delayed runs**: the agents meet by `tbnd` rounds after the start of
the later agent (both agents good). -/
theorem t_timeBound (w : GraphAgentInstance) (hteam : w.team = 2)
    (hinj : Function.Injective w.labels) (hpos : ∀ i, 0 < w.labels i) (htree : w.H.IsTree)
    (hgood : w.goodCount = 2)
    (hglob : (communicationOf axes.communication).glob = false := by decide) :
    (partsOf axes familyGoal).TimeBoundD axes tAlgorithm w hteam.symm
      (k0 (2 * (w.n - 1)) + 2 * Nat.size (minLabelOf w) + 4) := by
  have h : tProgram.agents = w.team := hteam.symm
  intro e hT h0 hok
  obtain ⟨wake, hds⟩ := hT
  obtain ⟨a, b, r0, hab, hle, -, -, hr0, hmin⟩ := t_instance_facts w hteam hinj hpos htree wake
  have hl : ∀ i, (e.conf 0 i).1.2.label = some (w.labels (Fin.cast h i)) := fun i => by
    rw [h0]; exact t_initial_label axes hids w h i
  have hp : ∀ i, tpOf (e.conf 0) i = (w.start (Fin.cast h i), tsInit) := fun i => by
    rw [h0]; exact t_initial_rp axes w h i
  have hfol := t_follows_of_execOk axes hfaults h e hok hglob
  have hmeet := t_meets e hfol wake hds a b hab _ _ (hl a) (hl b) r0
    (by rw [hp, hp]; exact hr0) (by rw [hp, hp]; exact hmin)
  have hda := wake_le_execDelay e wake hds a
  have hdb := wake_le_execDelay e wake hds b
  have hmin2 : min (w.labels (Fin.cast hteam.symm a)) (w.labels (Fin.cast hteam.symm b)) =
      minLabelOf w :=
    minLabelOf_pair w hteam a b hab
  refine ⟨r0, ?_, a, b, ?_, ?_, hab, hmeet⟩
  · unfold tbnd at hle; rw [hmin2] at hle
    have : max (wake a) (wake b) ≤ execDelay e := max_le hda hdb
    omega
  · simp only [goodTeamOf]; rw [hgood]; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, a.isLt⟩
  · simp only [goodTeamOf]; rw [hgood]; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, b.isLt⟩

end generic

/-! ## 11. The rows -/

open MobilityMatters.Assemble.GraphAgentsArbitraryLabels in
/-- **Admitted instances are two-agent trees** with distinct positive labels, both good. -/
theorem admitted_facts (w : GraphAgentInstance)
    (hw : model_labelled_trees.admits (tAlgoOf axes_labelled_trees) w) :
    w.team = 2 ∧ Function.Injective w.labels ∧ (∀ i, 0 < w.labels i) ∧ w.H.IsTree ∧
      w.goodCount = 2 := by
  obtain ⟨hteam, hinst⟩ := hw
  obtain ⟨-, hidsOk, hpos, hgood, -, htop, -, -⟩ := hinst
  have hteam' : w.team = 2 := hteam
  exact ⟨hteam', hidsOk, hpos, htop, by rw [hgood.2.2 rfl, hteam']⟩

/-- **The time is `O(n + log λ)`** on every admitted instance, from the later start: at most
`4 (n + ⌊log₂ λ⌋ + 1)`, and the time is a uniform bound. -/
theorem t_time_le (w : GraphAgentInstance)
    (hw : model_labelled_trees.admits (tAlgoOf axes_labelled_trees) w) :
    model_labelled_trees.time (tAlgoOf axes_labelled_trees) w ≤
        4 * (model_labelled_trees.size w + (Nat.log2 (model_labelled_trees.minLabel w) + 1)) ∧
      model_labelled_trees.timeBounded (tAlgoOf axes_labelled_trees) w := by
  obtain ⟨hteam, hinj, hpos, htree, hgood⟩ := admitted_facts w hw
  have hTB := t_timeBound axes_labelled_trees rfl rfl w hteam hinj hpos htree hgood
  have hlam : 1 ≤ minLabelOf w := minLabelOf_pos w hteam hpos
  have hsz : Nat.size (minLabelOf w) = Nat.log2 (minLabelOf w) + 1 :=
    RingUpper.size_eq_log2 _ (by omega)
  have htime := instanceTimeD_le_parts (partsOf axes_labelled_trees familyGoal) axes_labelled_trees
    tAlgorithm w hteam.symm _ hTB
  have hn : 0 < w.n := (w.start ⟨0, by rw [hteam]; decide⟩).pos
  refine ⟨?_, ⟨hteam.symm, _, hTB⟩⟩
  show (partsOf axes_labelled_trees familyGoal).instanceTimeD axes_labelled_trees tAlgorithm w ≤
    4 * (w.n + (Nat.log2 (minLabelOf w) + 1))
  refine le_trans htime ?_
  unfold k0
  rw [hsz]
  have : 2 * (w.n - 1) / 2 = w.n - 1 := by omega
  rw [this]
  omega

/-- The witness tree: the two-node path with the labels `1, 2`. -/
theorem t_admits_twoPath :
    model_labelled_trees.admits (tAlgoOf axes_labelled_trees)
      (LabelBits.relabel ComposeFacts.twoPathInstance) :=
  ⟨rfl, LabelBits.relabel_ok axes_labelled_trees rfl _ LabelledTrees.twoPathInstance_ok_trees⟩

/-- **[Dessmark2006Deterministic] Theorem 2.2, with the start delay**, over the generated model
on its admitted instances: one algorithm, the time `O(n + log λ)` from the later start (constant
`4`), the register bounded over every delayed run. -/
theorem upper :
    ClaimT model_labelled_trees Bound.finite Bound.finite Bound.finite
      (Bound.bigO (fun w => (model_labelled_trees.size w +
        (Nat.log2 (model_labelled_trees.minLabel w) + 1)))) := by
  refine ⟨tAlgoOf axes_labelled_trees, 0, ⟨⟨_, t_admits_twoPath, trivial⟩, trivial,
    trivial, ⟨⟨4, fun w hw => ?_⟩, fun w hw => (t_time_le w hw.1).2⟩, fun w hw => ?_⟩⟩
  · dsimp only; have := (t_time_le w hw.1).1; omega
  · obtain ⟨hteam, hinj, hpos, htree, -⟩ := admitted_facts w hw.1
    exact t_solves axes_labelled_trees rfl rfl w hteam hinj hpos htree

/-- **Row 5**: [Dessmark2006Deterministic] Theorem 2.2, `O(n + log λ)` with a start delay, as
generated. -/
theorem obligation_Dessmark2006Deterministic_labelled_trees_0 :
    Claims.rendezvous.obligation_Dessmark2006Deterministic_labelled_trees_0
      model_labelled_trees model_labelled_trees_assumptions :=
  upper

/-- **Row 25**: `Θ(n + log λ)` — the upper half above, the lower half row 24
(`TreeLabelLower`, carried to the model with a delay). -/
theorem obligation_optimal_time_labelled_trees :
    Claims.rendezvous.obligation_optimal_time_labelled_trees
      model_labelled_trees model_labelled_trees_assumptions :=
  ⟨upper, TreeLabelLower.lb_Dessmark2006Deterministic_labelled_trees_0⟩

/-- **The non-vacuity witness of row 24** in the model with a delay: the tree algorithm solves
every admitted instance and admits one. -/
theorem lb_Dessmark2006Deterministic_labelled_trees_0_solver :
    ∃ alg : model_labelled_trees.Algo, (∃ w, model_labelled_trees.admits alg w) ∧
      ∀ w, model_labelled_trees.admits alg w → model_labelled_trees.Solves alg w :=
  ⟨tAlgoOf axes_labelled_trees, ⟨_, t_admits_twoPath⟩, fun w hw => by
    obtain ⟨hteam, hinj, hpos, htree, -⟩ := admitted_facts w hw
    exact t_solves axes_labelled_trees rfl rfl w hteam hinj hpos htree⟩

/-- **The tree algorithm on `labelled-infinite-trees`, with the start delay** (finite trees only,
no time bound): it solves every admitted instance and admits one.  This was the proof of the old
row `obligation_Bhagat2024Deterministic_labelled_infinite_trees_0` (`Claim … finite`); hub task 310
(ruling of 28 Nov 2026, R8) restated that row on the finite internally regular trees with the time
`O(startBall · log L)`, which this theorem does not prove.  The fact rests on [Dessmark2006Deterministic]
Thm 2.2 (trees), not on [Bhagat2024Deterministic]. -/
theorem labelled_infinite_trees_finite_claim :
    Claim model_labelled_infinite_trees Bound.finite Bound.finite Bound.finite Bound.finite := by
  refine ⟨tAlgoOf axes_labelled_infinite_trees, trivial, trivial, trivial, trivial,
    ⟨_, ⟨rfl, LabelBits.relabel_ok axes_labelled_infinite_trees rfl _
      LabelledRingsTrees.twoPath_ok_infinite_trees⟩⟩, fun w hw => ?_⟩
  obtain ⟨hteam, hinst⟩ := hw
  obtain ⟨-, hidsOk, hpos, -, -, htop, -, -⟩ := hinst
  exact t_solves axes_labelled_infinite_trees rfl rfl w hteam hidsOk hpos htop

end MobilityMatters.Survey.Rendezvous.TreeUpper
