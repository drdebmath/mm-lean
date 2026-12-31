module

public import MobilityMatters.Survey.Decontamination.HypercubeModel
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.List.Sublists
public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Nat.Pairing
public import Mathlib.InformationTheory.Hamming
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Tauto

@[expose] public section

/-!
# Decontamination of the hypercube: a level sweep with `O(n/√log n)` agents

Hub task #6906.  Source: [Flocchini2008Hypercubes], Theorems 2, 3 and 4, p. 172-173.

| source | Lean name | status |
|---|---|---|
| Theorem 3 (agents) and Theorem 4 (time), row `obligation_Flocchini2008Hypercubes_hypercube_0` | `hypercube_0` | PROVED in fair SSYNC, for an own program; weaker than the source's asynchronous agents (D1) |
| Theorem 4, `O(n log n)` moves | `levelSweep_moves` | PROVED in fair SSYNC, for the same own program |
| Theorem 2, every node is cleaned and none is contaminated again | `levelSweep_solves` | PROVED for the own program, not for Algorithm `Clean` |
| Lemma 4, p. 172, and the Note, p. 173: the exact team of Algorithm `Clean`, `C(d,d/2) + C(d-1,d/2-2) + 1` for even `d ≥ 4` | none | STATED ONLY (here, in words) |
| `O(log n)` bits, p. 169 | `levelSweep_bitsBy` | PROVED for the own program, if the identifiers are polynomial in `n` |
| non-vacuity of the lower row | `exists_solver_of_team` | PROVED |
| sanity: a solver of the instance on which the idle program fails | `sweep_solves_edgeWorld` | PROVED |

## The program (deviation D3: it is not Algorithm `Clean`)

The agent with the smallest identifier is the coordinator; it starts when every other agent has
recorded that it is a follower.  At stage `l = 0, …, d-1` it escorts one agent to each node at
distance `l+1` from the home base, and then escorts the guard of each node at distance `l` back
home.  To escort an agent over an edge, the coordinator announces the agent's identifier, waits
until that agent has left through the port, and follows.  It works with every team of at
least `2` and at least `max_l C(d+1, l+1) + 1` agents (`HEnough`), and `2 (n/√log n) + 2` agents are enough (`hEnough_of_team`).
Further agents stay at the home base.

## The proof

* `HSafe` runs the itinerary on the visited set `V` and the multiset of the other agents' nodes.  It
  requires that every visited node without a guard has only visited neighbours; `hSafe_itin` proves
  it for the whole itinerary.
* `HSweep.act`: in each configuration one agent is responsible, nothing changes until it is active,
  and then the number of actions left drops.  This gives termination, epochs and moves together.
* `hCont_next`: the contaminated set is the complement of the visited set.

The deviations D1, D2 and D4 of `HypercubeModel.lean` apply: fair SSYNC with atomic cycles, epochs,
and no contamination of a node that an agent leaves while it cleans its last contaminated
neighbour.
-/

namespace MobilityMatters.Survey.Decontamination.Models

open MobilityMatters MobilityMatters.Formalization MobilityMatters.Survey.Decontamination
open MobilityMatters.Schedule MobilityMatters.Assemble.GraphAgents

/-! ## Walks in the hypercube -/

/-- The neighbour of `x` through port `i`. -/
def hFlip {d : ℕ} (x : HNode d) (i : Fin d) : HNode d := Function.update x i (!x i)

theorem hMove_val {d : ℕ} (x : HNode d) (i : Fin d) : hMove x (some i.val) = hFlip x i := by
  simp [hMove, hFlip]

theorem hFlip_flip {d : ℕ} (x : HNode d) (i : Fin d) : hFlip (hFlip x i) i = x := by
  simp [hFlip]

theorem hFlip_ne {d : ℕ} (x : HNode d) (i : Fin d) : hFlip x i ≠ x := fun e => by
  have := congrFun e i
  simp [hFlip] at this

theorem hFlip_comm {d : ℕ} (x : HNode d) (i j : Fin d) :
    hFlip (hFlip x i) j = hFlip (hFlip x j) i := by
  by_cases h : i = j
  · rw [h]
  · have h' : j ≠ i := fun e => h e.symm
    simp only [hFlip, Function.update_of_ne h, Function.update_of_ne h']
    exact Function.update_comm h' _ _ _ |>.symm

/-- The end of the walk from `x` through the ports `q`. -/
def hWalk {d : ℕ} (x : HNode d) (q : List (Fin d)) : HNode d := q.foldl hFlip x

theorem hWalk_flip {d : ℕ} (i : Fin d) : ∀ (q : List (Fin d)) (x : HNode d),
    hWalk (hFlip x i) q = hFlip (hWalk x q) i
  | [], _ => rfl
  | j :: q, x => by
    change hWalk (hFlip (hFlip x i) j) q = hFlip (hWalk (hFlip x j) q) i
    rw [hFlip_comm, hWalk_flip i q]

theorem hWalk_cancel {d : ℕ} : ∀ (q : List (Fin d)) (x : HNode d), hWalk (hWalk x q) q = x
  | [], _ => rfl
  | i :: q, x => by
    change hWalk (hFlip (hWalk (hFlip x i) q) i) q = x
    rw [hWalk_flip, hWalk_cancel q, hFlip_flip]

theorem hWalk_comm {d : ℕ} (q : List (Fin d)) : ∀ (s : List (Fin d)) (x : HNode d),
    hWalk (hWalk x q) s = hWalk (hWalk x s) q
  | [], _ => rfl
  | i :: s, x => by
    change hWalk (hFlip (hWalk x q) i) s = hWalk (hWalk (hFlip x i) s) q
    rw [← hWalk_flip, hWalk_comm q s]

theorem hWalk_back {d : ℕ} (x : HNode d) (q s : List (Fin d)) :
    hWalk (hWalk x (q ++ s)) q = hWalk x s := by
  have : hWalk x (q ++ s) = hWalk (hWalk x q) s := List.foldl_append
  rw [this, hWalk_comm, hWalk_cancel]

theorem hWalk_apply {d : ℕ} (i : Fin d) : ∀ (q : List (Fin d)) (x : HNode d), q.Nodup →
    hWalk x q i = if i ∈ q then !x i else x i
  | [], _, _ => by simp [hWalk]
  | j :: q, x, h => by
    obtain ⟨h1, h2⟩ := List.nodup_cons.1 h
    change hWalk (hFlip x j) q i = _
    rw [hWalk_apply i q _ h2]
    by_cases e : i = j
    · subst e; simp [h1, hFlip]
    · simp [e, hFlip]

theorem hammingDist_flip_le {d : ℕ} (h x : HNode d) (i : Fin d) :
    hammingDist h (hFlip x i) ≤ hammingDist h x + 1 := by
  refine (hammingDist_triangle h x _).trans (Nat.add_le_add_left ?_ _)
  refine (Finset.card_le_card (t := {i}) fun j hj => ?_).trans (by simp)
  by_contra e
  have e' : j ≠ i := by simpa using e
  exact (Finset.mem_filter.1 hj).2 (by rw [hFlip, Function.update_of_ne e'])

theorem hammingDist_walk_le {d : ℕ} (h : HNode d) : ∀ (q : List (Fin d)) (x : HNode d),
    hammingDist h (hWalk x q) ≤ hammingDist h x + q.length
  | [], _ => le_rfl
  | i :: q, x => by
    have h1 := hammingDist_walk_le h q (hFlip x i)
    have h2 := hammingDist_flip_le h x i
    change hammingDist h (hWalk (hFlip x i) q) ≤ _
    rw [List.length_cons]; omega

theorem hammingDist_home_walk {d : ℕ} (h : HNode d) (q : List (Fin d)) :
    hammingDist h (hWalk h q) ≤ q.length := by
  simpa using hammingDist_walk_le h q h

theorem adj_iff_flip {d : ℕ} (x y : HNode d) :
    (Graphs.hypercube d).Adj x y ↔ ∃ i, y = hFlip x i := by
  constructor
  · rintro ⟨i, h1, h2⟩
    refine ⟨i, funext fun j => ?_⟩
    by_cases e : j = i
    · subst e
      simp only [hFlip, Function.update_self]
      cases hx : x j <;> cases hy : y j <;> simp_all
    · simp [hFlip, e, h2 j e]
  · rintro ⟨i, rfl⟩
    exact (adj_update x i).symm

/-! ## The itinerary -/

/-- The port sets of size `l`, as increasing lists: the nodes at distance `l` from the home base. -/
def hLevel (d l : ℕ) : List (List (Fin d)) := (List.finRange d).sublistsLen l

/-- Escort one agent from the home base to the node `y`, and return alone. -/
def hDeploy {d : ℕ} (y : List (Fin d)) : List (Bool × Fin d) :=
  y.map (fun p => (true, p)) ++ y.map (fun p => (false, p))

/-- Walk to the node `y`, and escort its guard to the home base. -/
def hRecall {d : ℕ} (y : List (Fin d)) : List (Bool × Fin d) :=
  y.map (fun p => (false, p)) ++ y.map (fun p => (true, p))

/-- Stage `l`: guard every node of level `l + 1`, then recall the guards of level `l`. -/
def hStage (d l : ℕ) : List (Bool × Fin d) :=
  (hLevel d (l + 1)).flatMap hDeploy ++ (hLevel d l).flatMap hRecall

/-- The itinerary of the coordinator: `(true, p)` escorts one agent through port `p`,
`(false, p)` crosses it alone. -/
def hItin (d : ℕ) : List (Bool × Fin d) := (List.range' 0 d).flatMap (hStage d)

theorem hLevel_length {d l : ℕ} {y : List (Fin d)} (h : y ∈ hLevel d l) : y.length = l :=
  (List.mem_sublistsLen.1 h).2

theorem hLevel_length_le {d l : ℕ} {y : List (Fin d)} (h : y ∈ hLevel d l) : y.length ≤ d := by
  simpa using (List.mem_sublistsLen.1 h).1.length_le

theorem hLevel_card (d l : ℕ) : (hLevel d l).length = d.choose l := by
  simp [hLevel, List.length_sublistsLen]

theorem hLevel_surj {d : ℕ} (h v : HNode d) : ∃ y ∈ hLevel d (hammingDist h v), hWalk h y = v := by
  classical
  let y := (List.finRange d).filter fun i => h i ≠ v i
  have hn : y.Nodup := (List.nodup_finRange d).filter _
  refine ⟨y, List.mem_sublistsLen.2 ⟨List.filter_sublist, ?_⟩, funext fun i => ?_⟩
  · rw [← List.toFinset_card_of_nodup hn, hammingDist]
    congr 1
    ext i
    simp [y]
  · rw [hWalk_apply i y h hn]
    by_cases e : h i = v i
    · simp [y, e]
    · simp only [y, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq, ne_eq, e,
        not_false_eq_true, ite_true]
      cases hx : h i <;> cases hy : v i <;> simp_all

theorem flatMap_length_le {d : ℕ} (f : List (Fin d) → List (Bool × Fin d))
    (hf : ∀ y, (f y).length = 2 * y.length) : ∀ ys : List (List (Fin d)),
    (∀ y ∈ ys, y.length ≤ d) → (ys.flatMap f).length ≤ ys.length * (2 * d)
  | [], _ => by simp
  | y :: ys, h => by
    have h1 := flatMap_length_le f hf ys fun z hz => h z (List.mem_cons_of_mem _ hz)
    have h2 := h y List.mem_cons_self
    rw [List.flatMap_cons, List.length_append, hf, List.length_cons,
      Nat.add_mul ys.length 1, Nat.one_mul]
    omega

theorem hStage_length_le (d l : ℕ) : (hStage d l).length ≤ (d + 1).choose (l + 1) * (2 * d) := by
  have h1 := flatMap_length_le (d := d) hDeploy (fun y => by simp [hDeploy]; omega)
    (hLevel d (l + 1)) fun y hy => hLevel_length_le hy
  have h2 := flatMap_length_le (d := d) hRecall (fun y => by simp [hRecall]; omega)
    (hLevel d l) fun y hy => hLevel_length_le hy
  rw [hLevel_card] at h1 h2
  rw [hStage, List.length_append, Nat.choose_succ_succ', Nat.add_mul]
  omega

/-- **The itinerary has at most `4 n log n` steps.** -/
theorem hItin_length_le (d : ℕ) : (hItin d).length ≤ 4 * (d * 2 ^ d) := by
  have h1 : ∀ m, ((List.range' 0 m).flatMap (hStage d)).length ≤
      ∑ l ∈ Finset.range m, (d + 1).choose (l + 1) * (2 * d) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [List.range'_1_concat, List.flatMap_append, List.length_append, Finset.sum_range_succ]
      have := hStage_length_le d m
      simpa using Nat.add_le_add ih this
  have h2 := Nat.sum_range_choose (d + 1)
  rw [Finset.sum_range_succ', Finset.sum_range_succ] at h2
  have h3 := h1 d
  rw [← Finset.sum_mul] at h3
  have h4 : ∑ l ∈ Finset.range d, (d + 1).choose (l + 1) ≤ 2 ^ (d + 1) := by omega
  calc _ ≤ _ := h3
    _ ≤ 2 ^ (d + 1) * (2 * d) := Nat.mul_le_mul_right _ h4
    _ = _ := by rw [pow_succ]; ring

/-! ## The abstract sweep: the visited nodes and the guards -/

/-- `M` guards `V`: every node of `V` without an agent of `M` has all its neighbours in `V`. -/
def HGuards {d : ℕ} (M : Multiset (HNode d)) (V : Set (HNode d)) : Prop :=
  (∀ v ∈ M, v ∈ V) ∧ ∀ v ∈ V, v ∉ M → ∀ i, hFlip v i ∈ V

/-- The rest `L` of the itinerary is safe when the coordinator is at `x`, the others stand on `M`
and the visited nodes are `V`; at its end every node is visited. -/
def HSafe {d : ℕ} : List (Bool × Fin d) → HNode d → Multiset (HNode d) → Set (HNode d) → Prop
  | [], x, M, V => x ∈ V ∧ HGuards M V ∧ V = Set.univ
  | (false, p) :: L, x, M, V => x ∈ V ∧ HGuards M V ∧ hFlip x p ∈ V ∧ HSafe L (hFlip x p) M V
  | (true, p) :: L, x, M, V => x ∈ V ∧ HGuards M V ∧
      ∃ B, M = x ::ₘ B ∧ HSafe L (hFlip x p) (hFlip x p ::ₘ B) (insert (hFlip x p) V)

theorem HSafe.mem {d : ℕ} {L : List (Bool × Fin d)} {x : HNode d} {M : Multiset (HNode d)}
    {V : Set (HNode d)} (h : HSafe L x M V) : x ∈ V := by
  match L, h with
  | [], h => exact h.1
  | (false, _) :: _, h => exact h.1
  | (true, _) :: _, h => exact h.1

theorem HSafe.guards {d : ℕ} {L : List (Bool × Fin d)} {x : HNode d} {M : Multiset (HNode d)}
    {V : Set (HNode d)} (h : HSafe L x M V) : HGuards M V := by
  match L, h with
  | [], h => exact h.2.1
  | (false, _) :: _, h => exact h.2.1
  | (true, _) :: _, h => exact h.2.1

theorem HGuards.add {d : ℕ} {R G : Multiset (HNode d)} {V : Set (HNode d)} (h : HGuards G V)
    (hR : ∀ v ∈ R, v ∈ V) : HGuards (R + G) V := by
  refine ⟨fun v hv => (Multiset.mem_add.1 hv).elim (hR v) (h.1 v), fun v hv hn => h.2 v hv ?_⟩
  exact fun hG => hn (Multiset.mem_add.2 (Or.inr hG))

theorem HGuards.cons {d : ℕ} {G : Multiset (HNode d)} {V : Set (HNode d)} {x : HNode d}
    (h : HGuards G V) (hx : x ∈ V) : HGuards (x ::ₘ G) V := by
  rw [← Multiset.singleton_add]
  exact h.add fun v hv => (Multiset.mem_singleton.1 hv) ▸ hx

theorem HGuards.insert {d : ℕ} {G : Multiset (HNode d)} {V : Set (HNode d)} (x : HNode d)
    (h : HGuards G V) : HGuards (x ::ₘ G) (insert x V) := by
  refine ⟨fun v hv => ?_, fun v hv hn i => ?_⟩
  · rcases Multiset.mem_cons.1 hv with e | e
    · exact Or.inl e
    · exact Or.inr (h.1 v e)
  · rw [Multiset.mem_cons, not_or] at hn
    exact Or.inr (h.2 v (hv.resolve_left hn.1) hn.2 i)

theorem hSafe_escort {d : ℕ} {L : List (Bool × Fin d)} {B : Multiset (HNode d)}
    {V : Set (HNode d)} (hB : HGuards B V) : ∀ (y : List (Fin d)) (x : HNode d), x ∈ V →
    (∀ q s, y = q ++ s → s ≠ [] → hWalk x q ∈ V) →
    HSafe L (hWalk x y) (hWalk x y ::ₘ B) (insert (hWalk x y) V) →
    HSafe (y.map (fun p => (true, p)) ++ L) x (x ::ₘ B) V
  | [], x, hx, _, h => by
    have h' : HSafe L x (x ::ₘ B) (insert x V) := h
    rw [Set.insert_eq_of_mem hx] at h'
    exact h'
  | [p], x, hx, _, h => ⟨hx, hB.cons hx, B, rfl, h⟩
  | p :: p' :: y, x, hx, hq, h => by
    have hx' : hFlip x p ∈ V := hq [p] (p' :: y) rfl (by simp)
    refine ⟨hx, hB.cons hx, B, rfl, ?_⟩
    rw [Set.insert_eq_of_mem hx']
    exact hSafe_escort hB (p' :: y) (hFlip x p) hx'
      (fun q s e hs => hq (p :: q) s (by rw [e]; rfl) hs) h

theorem hSafe_walk {d : ℕ} {L : List (Bool × Fin d)} {M : Multiset (HNode d)}
    {V : Set (HNode d)} (hM : HGuards M V) : ∀ (y : List (Fin d)) (x : HNode d),
    (∀ q s, y = q ++ s → hWalk x q ∈ V) → HSafe L (hWalk x y) M V →
    HSafe (y.map (fun p => (false, p)) ++ L) x M V
  | [], _, _, h => h
  | p :: y, x, hq, h =>
    ⟨hq [] _ rfl, hM, hq [p] y rfl, hSafe_walk hM y (hFlip x p)
      (fun q s e => hq (p :: q) s (by rw [e]; rfl)) h⟩

/-- The nodes at distance at most `l` from `h`. -/
def hBall {d : ℕ} (h : HNode d) (l : ℕ) : Set (HNode d) := {v | hammingDist h v ≤ l}

theorem hSafe_deploy {d l : ℕ} {L : List (Bool × Fin d)} {B : Multiset (HNode d)}
    {V : Set (HNode d)} {h : HNode d} (hB : HGuards B V) (hV : hBall h l ⊆ V)
    (y : List (Fin d)) (hy : y.length ≤ l + 1)
    (hL : HSafe L h (hWalk h y ::ₘ B) (insert (hWalk h y) V)) :
    HSafe (hDeploy y ++ L) h (h ::ₘ B) V := by
  have near : ∀ q : List (Fin d), q.length ≤ l → hWalk h q ∈ V := fun q hq =>
    hV ((hammingDist_home_walk h q).trans hq)
  rw [hDeploy, List.append_assoc]
  refine hSafe_escort hB y h (near [] (Nat.zero_le _)) (fun q s e hs => near q ?_) ?_
  · have := congrArg List.length e
    have := List.length_pos_of_ne_nil hs
    rw [List.length_append] at *; omega
  · refine hSafe_walk (hB.insert _) y _ (fun q s e => ?_) (by rw [hWalk_cancel]; exact hL)
    rcases q with _ | ⟨p, q⟩
    · exact Or.inl rfl
    · refine Or.inr ?_
      have e' := congrArg List.length e
      rw [e, hWalk_back]
      refine near s ?_
      simp only [List.length_append, List.length_cons] at e'; omega

theorem hSafe_recall {d l : ℕ} {L : List (Bool × Fin d)} {B : Multiset (HNode d)}
    {V : Set (HNode d)} {h : HNode d} (hB : HGuards B V) (hV : hBall h l ⊆ V)
    (z : List (Fin d)) (hz : z.length ≤ l) (hL : HSafe L h (h ::ₘ B) V) :
    HSafe (hRecall z ++ L) h (hWalk h z ::ₘ B) V := by
  have near : ∀ q : List (Fin d), q.length ≤ l → hWalk h q ∈ V := fun q hq =>
    hV ((hammingDist_home_walk h q).trans hq)
  have hz' := near z hz
  have hh : h ∈ V := near [] (Nat.zero_le _)
  rw [hRecall, List.append_assoc]
  refine hSafe_walk (hB.cons hz') z h (fun q s e => near q ?_) ?_
  · have := congrArg List.length e
    rw [List.length_append] at this; omega
  · refine hSafe_escort hB z _ hz' (fun q s e _ => ?_) ?_
    · have e' := congrArg List.length e
      rw [List.length_append] at e'
      rw [e, hWalk_back]
      exact near s (by omega)
    · rw [hWalk_cancel, Set.insert_eq_of_mem hh]; exact hL

theorem hSafe_deploys {d l c : ℕ} {L : List (Bool × Fin d)} {h : HNode d} :
    ∀ (ys : List (List (Fin d))) (G : Multiset (HNode d)) (V : Set (HNode d)),
    (∀ y ∈ ys, y.length ≤ l + 1) → hBall h l ⊆ V → HGuards G V →
    HSafe L h (Multiset.replicate c h + (↑(ys.map (hWalk h)) + G))
      (V ∪ {v | v ∈ ys.map (hWalk h)}) →
    HSafe (ys.flatMap hDeploy ++ L) h (Multiset.replicate (c + ys.length) h + G) V
  | [], G, V, _, _, _, hL => by simpa using hL
  | y :: ys, G, V, hy, hV, hG, hL => by
    have hh : h ∈ V := hV (by simp [hBall])
    rw [List.flatMap_cons, List.append_assoc, List.length_cons, ← Nat.add_assoc,
      Multiset.replicate_succ, Multiset.cons_add]
    refine hSafe_deploy (l := l) (hG.add fun v hv => (Multiset.eq_of_mem_replicate hv) ▸ hh) hV y
      (hy y List.mem_cons_self) ?_
    rw [← Multiset.add_cons]
    refine hSafe_deploys ys _ _ (fun z hz => hy z (List.mem_cons_of_mem _ hz))
      (hV.trans (Set.subset_insert _ _)) (hG.insert _) ?_
    have e1 : (↑(ys.map (hWalk h)) + hWalk h y ::ₘ G : Multiset (HNode d)) =
        ↑((y :: ys).map (hWalk h)) + G := by
      rw [List.map_cons, ← Multiset.cons_coe, Multiset.add_cons, Multiset.cons_add]
    have e2 : (insert (hWalk h y) V ∪ {v | v ∈ ys.map (hWalk h)} : Set (HNode d)) =
        V ∪ {v | v ∈ (y :: ys).map (hWalk h)} := by
      ext v
      simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_ofPred_eq, List.map_cons,
        List.mem_cons]
      tauto
    rw [e1, e2]; exact hL

theorem hSafe_recalls {d l : ℕ} {L : List (Bool × Fin d)} {h : HNode d} {G : Multiset (HNode d)}
    {V : Set (HNode d)} (hV : hBall h l ⊆ V) (hG : HGuards G V) :
    ∀ (zs : List (List (Fin d))) (c : ℕ), (∀ z ∈ zs, z.length ≤ l) →
    HSafe L h (Multiset.replicate (c + zs.length) h + G) V →
    HSafe (zs.flatMap hRecall ++ L) h
      (Multiset.replicate c h + (↑(zs.map (hWalk h)) + G)) V
  | [], c, _, hL => by simpa using hL
  | z :: zs, c, hz, hL => by
    have hh : h ∈ V := hV (by simp [hBall])
    have hzs : ∀ y ∈ zs, y.length ≤ l := fun y hy => hz y (List.mem_cons_of_mem _ hy)
    rw [List.flatMap_cons, List.append_assoc, List.map_cons, ← Multiset.cons_coe,
      Multiset.cons_add, Multiset.add_cons]
    refine hSafe_recall (l := l) ?_ hV z (hz z List.mem_cons_self) ?_
    · refine HGuards.add (HGuards.add hG fun v hv => ?_)
        fun v hv => (Multiset.eq_of_mem_replicate hv) ▸ hh
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 (Multiset.mem_coe.1 hv)
      exact hV ((hammingDist_home_walk h y).trans (hzs y hy))
    · rw [← Multiset.cons_add, ← Multiset.replicate_succ]
      refine hSafe_recalls hV hG zs (c + 1) hzs ?_
      rwa [show c + 1 + zs.length = c + (z :: zs).length by simp; omega]

/-- The guards of level `l`. -/
def hRing {d : ℕ} (h : HNode d) (l : ℕ) : Multiset (HNode d) := ↑((hLevel d l).map (hWalk h))

theorem mem_hRing {d : ℕ} (h v : HNode d) : v ∈ hRing h (hammingDist h v) := by
  obtain ⟨y, hy, e⟩ := hLevel_surj h v
  exact Multiset.mem_coe.2 (List.mem_map.2 ⟨y, hy, e⟩)

theorem hRing_sub {d l : ℕ} {h v : HNode d} (hv : v ∈ hRing h l) : v ∈ hBall h l := by
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 (Multiset.mem_coe.1 hv)
  exact (hammingDist_home_walk h y).trans (hLevel_length hy).le

theorem hRing_guards {d : ℕ} (h : HNode d) (l : ℕ) : HGuards (hRing h l) (hBall h l) := by
  refine ⟨fun v hv => hRing_sub hv, fun v hv hn i => ?_⟩
  have h1 : hammingDist h v ≤ l := hv
  have h2 : hammingDist h v ≠ l := fun e => hn (e ▸ mem_hRing h v)
  have h3 := hammingDist_flip_le h v i
  change hammingDist h _ ≤ l
  omega

/-- **The sweep is safe** with `K` agents besides the coordinator, if two consecutive levels never
have more than `K` nodes together. -/
theorem hSafe_from {d K : ℕ} (h : HNode d)
    (hK : ∀ l < d, d.choose l + d.choose (l + 1) ≤ K) :
    ∀ (n l c : ℕ), l + n = d → c + d.choose l = K →
    HSafe ((List.range' l n).flatMap (hStage d)) h (Multiset.replicate c h + hRing h l) (hBall h l)
  | 0, l, c, hl, _ => by
    have hu : hBall h l = Set.univ := by
      ext v
      have := hammingDist_le_card_fintype (x := h) (y := v)
      simp only [Fintype.card_fin] at this
      simp only [hBall, Set.mem_ofPred_eq, Set.mem_univ, iff_true]; omega
    rw [hu]
    exact ⟨trivial, ⟨fun _ _ => trivial, fun _ _ _ _ => trivial⟩, rfl⟩
  | n + 1, l, c, hl, hc => by
    have hh : ∀ l, h ∈ hBall h l := fun l => by simp [hBall]
    have h1 := hK l (by omega)
    obtain ⟨c0, rfl⟩ : ∃ c0, c = c0 + (hLevel d (l + 1)).length :=
      ⟨c - d.choose (l + 1), by rw [hLevel_card]; omega⟩
    rw [hLevel_card] at hc
    rw [List.range'_succ, List.flatMap_cons, hStage, List.append_assoc]
    refine hSafe_deploys (l := l) _ _ _ (fun y hy => (hLevel_length hy).le) le_rfl
      (hRing_guards h l) ?_
    have e : (hBall h l ∪ {v | v ∈ (hLevel d (l + 1)).map (hWalk h)} : Set (HNode d)) =
        hBall h (l + 1) := by
      ext v
      constructor
      · rintro (hv | hv)
        · exact Nat.le_succ_of_le hv
        · exact hRing_sub (Multiset.mem_coe.2 hv)
      · intro hv
        rcases Nat.lt_or_ge l (hammingDist h v) with h2 | h2
        · have h3 : hammingDist h v = l + 1 := le_antisymm hv h2
          exact Or.inr (Multiset.mem_coe.1 (h3 ▸ mem_hRing h v))
        · exact Or.inl h2
    rw [e, add_comm (↑((hLevel d (l + 1)).map (hWalk h)) : Multiset (HNode d))]
    refine hSafe_recalls (l := l) (fun v hv => Nat.le_succ_of_le hv) (hRing_guards h (l + 1)) _ _
      (fun y hy => (hLevel_length hy).le) ?_
    exact hSafe_from h hK n (l + 1) _ (by omega) (by rw [hLevel_card]; omega)

/-- The team is large enough for the sweep: two consecutive levels and the coordinator. -/
def HEnough (d k : ℕ) : Prop := 2 ≤ k ∧ ∀ l < d, (d + 1).choose (l + 1) + 1 ≤ k

theorem hSafe_itin {d k : ℕ} (h : HNode d) (hk : HEnough d k) :
    HSafe (hItin d) h (Multiset.replicate (k - 1) h) {h} := by
  have h2 := hk.1
  have := hSafe_from (K := k - 1) h (fun l hl => by
    have := hk.2 l hl
    rw [Nat.choose_succ_succ'] at this; omega) d 0 (k - 2) (by omega)
    (by rw [Nat.choose_zero_right]; omega)
  have e1 : hRing h 0 = {h} := by simp [hRing, hLevel, hWalk]
  have e2 : hBall h 0 = {h} := by
    ext v; simp [hBall, eq_comm]
  rw [e1, e2, add_comm, Multiset.singleton_add, ← Multiset.replicate_succ,
    show k - 2 + 1 = k - 1 by omega] at this
  exact this

/-! ## The program -/

/-- The state of the coordinator: the next step of the itinerary, and the announced agent
(`0`: none, `i + 1`: the agent with identifier `i`). -/
def hEnc (j an : ℕ) : ℕ := Nat.pair j an + 2

/-- An agent in state `s` is a coordinator that tells agent `id` to leave through port `p`. -/
def hCalls (d s id p : ℕ) : Prop :=
  2 ≤ s ∧ (Nat.unpair (s - 2)).2 = id + 1 ∧
    ((hItin d)[(Nat.unpair (s - 2)).1]?).map (fun e => e.2.val) = some p

instance (d s id p : ℕ) : Decidable (hCalls d s id p) := by unfold hCalls; infer_instance

/-- The coordinator, at step `j` with announcement `an`, in state `s`. -/
def hLead (d j an s : ℕ) (others : Finset (ℕ × ℕ)) : ℕ × Option ℕ :=
  match (hItin d)[j]? with
  | none => (s, none)
  | some (false, p) => (hEnc (j + 1) 0, some p.val)
  | some (true, p) =>
    if an = 0 then
      if h : (others.image Prod.fst).Nonempty then
        (hEnc j ((others.image Prod.fst).min' h + 1), none)
      else (s, none)
    else if ∃ o ∈ others, o.1 + 1 = an then (s, none) else (hEnc (j + 1) 0, some p.val)

/-- One cycle.  State `0`: not decided; `1`: follower; `≥ 2`: coordinator (`hEnc`). -/
def hSweepStep (s : ℕ) (v : HView) : ℕ × Option ℕ :=
  if s = 0 then (if ∀ o ∈ v.others, v.id < o.1 then hEnc 0 0 else 1, none)
  else if s = 1 then
    (1, (List.range v.deg).find? fun p => decide (∃ o ∈ v.others, hCalls v.deg o.2 v.id p))
  else if ∃ o ∈ v.others, o.2 = 0 then (s, none)
  else hLead v.deg (Nat.unpair (s - 2)).1 (Nat.unpair (s - 2)).2 s v.others

/-- **The level sweep**, a program of this file (not Algorithm `Clean` of the source). -/
def levelSweep : HAlgo := ⟨0, hSweepStep⟩

theorem hEnc_ne_zero (j an : ℕ) : hEnc j an ≠ 0 := by simp [hEnc]
theorem hEnc_ne_one (j an : ℕ) : hEnc j an ≠ 1 := by simp [hEnc]

theorem hCalls_enc (d j an id p : ℕ) : hCalls d (hEnc j an) id p ↔
    an = id + 1 ∧ ((hItin d)[j]?).map (fun e => e.2.val) = some p := by
  simp [hCalls, hEnc]

theorem hCalls_two {d s id p : ℕ} (h : hCalls d s id p) : 2 ≤ s := h.1

open Classical in
/-- The configuration after a round in which the agents of `act` are active. -/
noncomputable def hNext (w : HWorld) (c : HConf w) (act : Set (Fin w.k)) : HConf w := fun a =>
  if a ∈ act then
    (hMove (c a).1 (hSweepStep (c a).2 (hView w c a)).2, (hSweepStep (c a).2 (hView w c a)).1)
  else c a

theorem hRun_next (w : HWorld) (σ : RoundSchedule (Fin w.k)) (t : ℕ) :
    hRun levelSweep w σ (t + 1) = hNext w (hRun levelSweep w σ t) (σ t) := rfl

theorem mem_hView {w : HWorld} {c : HConf w} {a : Fin w.k} {o : ℕ × ℕ} :
    o ∈ (hView w c a).others ↔ ∃ b, b ≠ a ∧ (c b).1 = (c a).1 ∧ o = (w.ids b, (c b).2) := by
  simp only [hView, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun ⟨b, h, e⟩ => ⟨b, h.1, h.2, e.symm⟩, fun ⟨b, h, h', e⟩ => ⟨b, ⟨h, h'⟩, e.symm⟩⟩

theorem follower_idle {w : HWorld} {c : HConf w} {b : Fin w.k} (hb : (c b).2 = 1)
    (h : ∀ a, a ≠ b → (c a).1 = (c b).1 → ∀ p, ¬ hCalls w.d (c a).2 (w.ids b) p) :
    hSweepStep (c b).2 (hView w c b) = ((c b).2, none) := by
  rw [hb, hSweepStep, ite_eq_right one_ne_zero, ite_eq_left rfl]
  refine Prod.ext rfl (List.find?_eq_none.2 fun p _ => ?_)
  rw [decide_eq_true_iff]
  rintro ⟨o, ho, hc⟩
  obtain ⟨a, h1, h2, rfl⟩ := mem_hView.1 ho
  exact h a h1 h2 p hc

theorem follower_moves {w : HWorld} {c : HConf w} {a b : Fin w.k} {j : ℕ} {e : Bool}
    {p : Fin w.d} (hb : (c b).2 = 1) (hab : a ≠ b) (hpos : (c a).1 = (c b).1)
    (ha : (c a).2 = hEnc j (w.ids b + 1)) (hj : (hItin w.d)[j]? = some (e, p))
    (h : ∀ a', a' ≠ a → (c a').2 = 1) :
    hSweepStep (c b).2 (hView w c b) = (1, some p.val) := by
  rw [hb, hSweepStep, ite_eq_right one_ne_zero, ite_eq_left rfl]
  refine Prod.ext rfl ?_
  change (List.range w.d).find? _ = some p.val
  have hp : hCalls w.d (c a).2 (w.ids b) p.val := by
    rw [ha, hCalls_enc, hj]; exact ⟨rfl, rfl⟩
  cases hf : (List.range w.d).find? fun p =>
      decide (∃ o ∈ (hView w c b).others, hCalls w.d o.2 (w.ids b) p) with
  | none =>
    have := List.find?_eq_none.1 hf p.val (List.mem_range.2 p.2)
    rw [decide_eq_true_iff] at this
    exact absurd ⟨_, mem_hView.2 ⟨a, hab, hpos, rfl⟩, hp⟩ this
  | some q =>
    have := List.find?_some hf
    rw [decide_eq_true_iff] at this
    obtain ⟨o, ho, hc⟩ := this
    obtain ⟨a', -, -, rfl⟩ := mem_hView.1 ho
    by_cases e : a' = a
    · subst e
      rw [show ((w.ids a', (c a').2) : ℕ × ℕ).2 = (c a').2 from rfl, ha, hCalls_enc, hj] at hc
      exact hf.trans hc.2.symm
    · have := hCalls_two hc
      rw [show ((w.ids a', (c a').2) : ℕ × ℕ).2 = (c a').2 from rfl, h a' e] at this
      omega

theorem leader_step {w : HWorld} {c : HConf w} {a : Fin w.k} {j an : ℕ}
    (ha : (c a).2 = hEnc j an) (h : ∀ b, b ≠ a → (c b).2 = 1) :
    hSweepStep (c a).2 (hView w c a) = hLead w.d j an (c a).2 (hView w c a).others := by
  have h0 : ¬ ∃ o ∈ (hView w c a).others, o.2 = 0 := by
    rintro ⟨o, ho, h0⟩
    obtain ⟨b, h1, -, rfl⟩ := mem_hView.1 ho
    have := h b h1
    simp only at h0
    omega
  have e : Nat.unpair ((c a).2 - 2) = (j, an) := by simp [ha, hEnc]
  rw [hSweepStep, ite_eq_right (by rw [ha]; exact hEnc_ne_zero _ _),
    ite_eq_right (by rw [ha]; exact hEnc_ne_one _ _), ite_eq_right h0, e]
  rfl

theorem hNext_eq {w : HWorld} {c : HConf w} (r : Fin w.k) (v : HNode w.d × ℕ)
    (h : ∀ a, a ≠ r → hSweepStep (c a).2 (hView w c a) = ((c a).2, none))
    (hv : (hMove (c r).1 (hSweepStep (c r).2 (hView w c r)).2,
      (hSweepStep (c r).2 (hView w c r)).1) = v) (act : Set (Fin w.k)) :
    (r ∈ act → hNext w c act = Function.update c r v) ∧ (r ∉ act → hNext w c act = c) := by
  classical
  have idle : ∀ a, a ≠ r → hNext w c act a = c a := fun a ha => by
    simp only [hNext, h a ha]
    split_ifs <;> rfl
  constructor
  · intro hr
    funext a
    by_cases e : a = r
    · subst e
      rw [Function.update_self, ← hv]
      simp only [hNext, ite_eq_left hr]
    · rw [idle a e, Function.update_of_ne e]
  · intro hr
    funext a
    by_cases e : a = r
    · subst e; simp only [hNext, ite_eq_right hr]
    · exact idle a e

/-! ## The invariant of a run -/

/-- The nodes of the agents other than `ℓ`. -/
def hOthers {w : HWorld} (ℓ : Fin w.k) (c : HConf w) : Multiset (HNode w.d) :=
  (Finset.univ.erase ℓ).val.map fun b => (c b).1

theorem hOthers_update_self {w : HWorld} (ℓ : Fin w.k) (c : HConf w) (v : HNode w.d × ℕ) :
    hOthers ℓ (Function.update c ℓ v) = hOthers ℓ c := by
  refine Multiset.map_congr rfl fun b hb => ?_
  have : b ≠ ℓ := (Finset.mem_erase.1 (Eq.mp Finset.mem_val hb)).1
  rw [Function.update_of_ne this]

theorem hOthers_split {w : HWorld} {ℓ b : Fin w.k} (hb : b ≠ ℓ) (c : HConf w) :
    hOthers ℓ c = (c b).1 ::ₘ ((Finset.univ.erase ℓ).erase b).val.map fun a => (c a).1 := by
  have h : b ∈ (Finset.univ.erase ℓ : Finset (Fin w.k)) := by simp [hb]
  conv_lhs => rw [hOthers, ← Finset.insert_erase h,
    Finset.insert_val_of_notMem (Finset.notMem_erase _ _), Multiset.map_cons]

theorem hOthers_update {w : HWorld} {ℓ b : Fin w.k} (hb : b ≠ ℓ) (c : HConf w)
    (v : HNode w.d × ℕ) {x : HNode w.d} {B : Multiset (HNode w.d)} (hx : (c b).1 = x)
    (hB : hOthers ℓ c = x ::ₘ B) : hOthers ℓ (Function.update c b v) = v.1 ::ₘ B := by
  rw [hOthers_split hb c, hx, Multiset.cons_inj_right] at hB
  rw [hOthers_split hb, Function.update_self, ← hB]
  congr 1
  refine Multiset.map_congr rfl fun a ha => ?_
  have : a ≠ b := (Finset.mem_erase.1 (Eq.mp Finset.mem_val ha)).1
  rw [Function.update_of_ne this]

/-- **The invariant of the sweep**, with coordinator `ℓ`, visited nodes `V`, and the number of
actions left. -/
inductive HSweep (w : HWorld) (ℓ : Fin w.k) (c : HConf w) (V : Set (HNode w.d)) : ℕ → Prop
  /-- The coordinator is about to start a step. -/
  | start (j : ℕ) (L : List (Bool × Fin w.d)) (hst : (c ℓ).2 = hEnc j 0)
      (hd : (hItin w.d).drop j = L) (hj : j ≤ (hItin w.d).length)
      (hs : HSafe L (c ℓ).1 (hOthers ℓ c) V) : HSweep w ℓ c V (3 * L.length)
  /-- Agent `b` is announced and has not moved. -/
  | called (j : ℕ) (p : Fin w.d) (L : List (Bool × Fin w.d)) (b : Fin w.k)
      (hst : (c ℓ).2 = hEnc j (w.ids b + 1)) (hd : (hItin w.d).drop j = (true, p) :: L)
      (hb : b ≠ ℓ) (hpos : (c b).1 = (c ℓ).1)
      (hs : HSafe ((true, p) :: L) (c ℓ).1 (hOthers ℓ c) V) : HSweep w ℓ c V (3 * L.length + 2)
  /-- Agent `b` has moved and the coordinator has not followed. -/
  | gone (j : ℕ) (p : Fin w.d) (L : List (Bool × Fin w.d)) (b : Fin w.k)
      (hst : (c ℓ).2 = hEnc j (w.ids b + 1)) (hd : (hItin w.d).drop j = (true, p) :: L)
      (hb : b ≠ ℓ) (hpos : (c b).1 = hFlip (c ℓ).1 p) (hx : (c ℓ).1 ∈ V)
      (hs : HSafe L (hFlip (c ℓ).1 p) (hOthers ℓ c) V) : HSweep w ℓ c V (3 * L.length + 1)

theorem drop_head {α : Type*} {l L : List α} {j : ℕ} {e : α} (h : l.drop j = e :: L) :
    l[j]? = some e ∧ l.drop (j + 1) = L ∧ j + 1 ≤ l.length ∧ L.length + 1 ≤ l.length := by
  have h1 : (l.drop j)[0]? = some e := by rw [h]; rfl
  have h2 := congrArg List.length h
  rw [List.length_drop, List.length_cons] at h2
  refine ⟨by simpa using h1, ?_, by omega, by omega⟩
  rw [← List.drop_drop, h]; rfl

theorem HSweep.guards {w : HWorld} {ℓ : Fin w.k} {c : HConf w} {V : Set (HNode w.d)} {n : ℕ}
    (h : HSweep w ℓ c V n) : (c ℓ).1 ∈ V ∧ HGuards (hOthers ℓ c) V := by
  cases h with
  | start j L _ _ _ hs => exact ⟨hs.mem, hs.guards⟩
  | called j p L b _ _ _ _ hs => exact ⟨hs.mem, hs.guards⟩
  | gone j p L b _ _ _ _ hx hs => exact ⟨hx, hs.guards⟩

theorem HSweep.le {w : HWorld} {ℓ : Fin w.k} {c : HConf w} {V : Set (HNode w.d)} {n : ℕ}
    (h : HSweep w ℓ c V n) : n ≤ 3 * (hItin w.d).length := by
  cases h with
  | start j L _ hd _ _ =>
    have := congrArg List.length hd
    rw [List.length_drop] at this; omega
  | called j p L b _ hd _ _ _ => have := (drop_head hd).2.2.2; omega
  | gone j p L b _ hd _ _ _ _ => have := (drop_head hd).2.2.2; omega

theorem HSweep.univ {w : HWorld} {ℓ : Fin w.k} {c : HConf w} {V : Set (HNode w.d)} {n : ℕ}
    (h : HSweep w ℓ c V n) (hn : n = 0) : V = Set.univ := by
  cases h with
  | start j L _ _ _ hs =>
    have : L = [] := List.length_eq_zero_iff.1 (by omega)
    subst this
    exact hs.2.2
  | called => omega
  | gone => omega

/-- **One action of the sweep.**  One agent `r` is responsible: nothing changes until it is
active, and its action lowers the number of actions left. -/
theorem HSweep.act {w : HWorld} {ℓ : Fin w.k} {c : HConf w} {V : Set (HNode w.d)} {n : ℕ}
    (hF : ∀ b, b ≠ ℓ → (c b).2 = 1) (h : HSweep w ℓ c V n) :
    ∃ (r : Fin w.k) (v : HNode w.d × ℕ),
      (∀ act : Set (Fin w.k), (r ∈ act → hNext w c act = Function.update c r v) ∧
        (r ∉ act → hNext w c act = c)) ∧
      ((n = 0 ∧ v = c r) ∨ ∃ n' < n, HSweep w ℓ (Function.update c r v) (insert v.1 V) n' ∧
        (∀ b, b ≠ ℓ → (Function.update c r v b).2 = 1) ∧
        (v.1 = (c r).1 ∨ ∃ i, v.1 = hFlip (c r).1 i)) := by
  have hF' : ∀ v b, b ≠ ℓ → (Function.update c ℓ v b).2 = 1 := fun v b hb => by
    rw [Function.update_of_ne hb]; exact hF b hb
  -- a follower that is not called does nothing
  have idle : ∀ j an, (c ℓ).2 = hEnc j an → ∀ b, b ≠ ℓ →
      ¬ ((c ℓ).1 = (c b).1 ∧ an = w.ids b + 1) →
      hSweepStep (c b).2 (hView w c b) = ((c b).2, none) := by
    intro j an hst b hb hn
    refine follower_idle (hF b hb) fun a hab hpos p hc => ?_
    by_cases e : a = ℓ
    · subst e
      rw [hst, hCalls_enc] at hc
      exact hn ⟨hpos, hc.1⟩
    · have := hCalls_two hc
      rw [hF a e] at this; omega
  cases h with
  | start j L hst hd hj hs =>
    have idle0 : ∀ b, b ≠ ℓ → hSweepStep (c b).2 (hView w c b) = ((c b).2, none) :=
      fun b hb => idle j 0 hst b hb (by omega)
    have hl := leader_step hst hF
    match L, hd, hs with
    | [], hd, hs =>
      have hn : (hItin w.d)[j]? = none := by
        rw [List.getElem?_eq_none_iff]; exact List.drop_eq_nil_iff.1 hd
      refine ⟨ℓ, c ℓ, hNext_eq ℓ _ idle0 ?_, Or.inl ⟨rfl, rfl⟩⟩
      rw [hl]; simp only [hLead, hn]; rfl
    | (false, p) :: L, hd, hs =>
      obtain ⟨h1, h2, h3, -⟩ := drop_head hd
      refine ⟨ℓ, (hFlip (c ℓ).1 p, hEnc (j + 1) 0), hNext_eq ℓ _ idle0 ?_,
        Or.inr ⟨3 * L.length, by rw [List.length_cons]; omega, ?_, hF' _, Or.inr ⟨p, rfl⟩⟩⟩
      · rw [hl]; simp only [hLead, h1, hMove_val]
      · rw [Set.insert_eq_of_mem hs.2.2.1]
        refine .start (j + 1) L (by rw [Function.update_self]) h2 h3 ?_
        rw [hOthers_update_self, Function.update_self]
        exact hs.2.2.2
    | (true, p) :: L, hd, hs =>
      obtain ⟨h1, h2, h3, -⟩ := drop_head hd
      obtain ⟨B, hB, -⟩ := hs.2.2
      have hmem : (c ℓ).1 ∈ hOthers ℓ c := by rw [hB]; exact Multiset.mem_cons_self _ _
      obtain ⟨b, hb, hbx⟩ := Multiset.mem_map.1 hmem
      have hb' : b ≠ ℓ := (Finset.mem_erase.1 (Eq.mp Finset.mem_val hb)).1
      have hne : ((hView w c ℓ).others.image Prod.fst).Nonempty :=
        ⟨w.ids b, Finset.mem_image.2 ⟨_, mem_hView.2 ⟨b, hb', hbx, rfl⟩, rfl⟩⟩
      obtain ⟨o, ho, hoe⟩ := Finset.mem_image.1 (Finset.min'_mem _ hne)
      obtain ⟨b1, hb1, hpos, rfl⟩ := mem_hView.1 ho
      refine ⟨ℓ, ((c ℓ).1, hEnc j (w.ids b1 + 1)), hNext_eq ℓ _ idle0 ?_,
        Or.inr ⟨3 * L.length + 2, by rw [List.length_cons]; omega, ?_, hF' _, Or.inl rfl⟩⟩
      · rw [hl]
        simp only [hLead, h1, ite_true, dite_eq_left hne, ← hoe]
        rfl
      · rw [Set.insert_eq_of_mem hs.mem]
        refine .called j p L b1 (by rw [Function.update_self]) hd hb1 ?_ ?_
        · rw [Function.update_self, Function.update_of_ne hb1]; exact hpos
        · rw [hOthers_update_self, Function.update_self]; exact hs
  | called j p L b hst hd hb hpos hs =>
    obtain ⟨h1, h2, h3, -⟩ := drop_head hd
    refine ⟨b, (hFlip (c ℓ).1 p, 1), hNext_eq b _ (fun a ha => ?_) ?_,
      Or.inr ⟨3 * L.length + 1, by omega, ?_, fun a ha => ?_, Or.inr ⟨p, by rw [hpos]⟩⟩⟩
    · by_cases e : a = ℓ
      · subst e
        rw [leader_step hst hF]
        have : ∃ o ∈ (hView w c a).others, o.1 + 1 = w.ids b + 1 :=
          ⟨_, mem_hView.2 ⟨b, hb, hpos, rfl⟩, rfl⟩
        simp only [hLead, h1, ite_eq_right (Nat.succ_ne_zero _), ite_eq_left this]
      · exact idle j _ hst a e fun hc => ha (w.ids_inj (by omega))
    · rw [follower_moves (hF b hb) (Ne.symm hb) hpos.symm hst h1 hF]
      simp only [hMove_val, hpos]
    · obtain ⟨B, hB, hs'⟩ := hs.2.2
      refine .gone j p L b ?_ hd hb ?_ ?_ ?_
      · rw [Function.update_of_ne (Ne.symm hb)]; exact hst
      · rw [Function.update_self, Function.update_of_ne (Ne.symm hb)]
      · rw [Function.update_of_ne (Ne.symm hb)]; exact Or.inr hs.mem
      · rw [Function.update_of_ne (Ne.symm hb), hOthers_update hb c _ hpos hB]; exact hs'
    · by_cases e : a = b
      · subst e; rw [Function.update_self]
      · rw [Function.update_of_ne e]; exact hF a ha
  | gone j p L b hst hd hb hpos hx hs =>
    obtain ⟨h1, h2, h3, -⟩ := drop_head hd
    refine ⟨ℓ, (hFlip (c ℓ).1 p, hEnc (j + 1) 0), hNext_eq ℓ _ (fun a ha => ?_) ?_,
      Or.inr ⟨3 * L.length, by omega, ?_, hF' _, Or.inr ⟨p, rfl⟩⟩⟩
    · refine idle j _ hst a ha fun hc => ?_
      have : a = b := w.ids_inj (by omega)
      subst this
      exact hFlip_ne _ _ (hpos.symm.trans hc.1.symm)
    · rw [leader_step hst hF]
      have : ¬ ∃ o ∈ (hView w c ℓ).others, o.1 + 1 = w.ids b + 1 := by
        rintro ⟨o, ho, e⟩
        obtain ⟨a, -, h5, rfl⟩ := mem_hView.1 ho
        have : a = b := w.ids_inj (by simpa using e)
        subst this
        exact hFlip_ne _ _ (hpos.symm.trans h5)
      simp only [hLead, h1, ite_eq_right (Nat.succ_ne_zero _), ite_eq_right this, hMove_val]
    · rw [Set.insert_eq_of_mem hs.mem]
      refine .start (j + 1) L (by rw [Function.update_self]) h2 h3 ?_
      rw [hOthers_update_self, Function.update_self]
      exact hs

/-! ## The contaminated set along a run -/

/-- The contaminated set after a round is the set of the nodes never visited, if the visited set
`V'` is guarded. -/
theorem hCont_next {A : HAlgo} {w : HWorld} {σ : RoundSchedule (Fin w.k)} {t : ℕ}
    {V V' : Set (HNode w.d)} (hC : hCont A w σ t = Vᶜ) (h1 : V ⊆ V')
    (h2 : ∀ v ∈ V', v ∈ V ∨ v ∈ Set.range fun a => (hRun A w σ (t + 1) a).1)
    (h3 : ∀ a, (hRun A w σ (t + 1) a).1 ∈ V')
    (h4 : ∀ v ∈ V', (v ∉ Set.range fun a => (hRun A w σ (t + 1) a).1) → ∀ i, hFlip v i ∈ V') :
    hCont A w σ (t + 1) = V'ᶜ := by
  ext v
  constructor
  · rintro ⟨-, u, hu, hu', hpath⟩
    rw [hC] at hu
    have hu1 : u ∉ V' := fun h => (h2 u h).elim hu hu'
    clear hu hu'
    induction hpath with
    | refl => exact hu1
    | tail _ hstep ih =>
      rename_i x y _
      intro hy
      obtain ⟨i, hi⟩ := (adj_iff_flip y x).1 hstep.1.symm
      exact ih (hi ▸ h4 y hy hstep.2.2 i)
  · intro hv
    have hocc : v ∉ Set.range fun a => (hRun A w σ (t + 1) a).1 := by
      rintro ⟨a, rfl⟩; exact hv (h3 a)
    exact ⟨hocc, v, by rw [hC]; exact fun h => hv (h1 h), hocc, .refl⟩

/-- The visited set `V` is connected (from the home base). -/
def HConn (w : HWorld) (V : Set (HNode w.d)) : Prop :=
  ∀ v ∈ V, Relation.ReflTransGen
    (fun x y => (Graphs.hypercube w.d).Adj x y ∧ x ∈ V ∧ y ∈ V) w.home v

theorem HConn.insert {w : HWorld} {V : Set (HNode w.d)} (h : HConn w V) {x y : HNode w.d}
    (hx : x ∈ V) (hy : y = x ∨ ∃ i, y = hFlip x i) : HConn w (insert y V) := by
  have mono : ∀ v ∈ V, Relation.ReflTransGen
      (fun a b => (Graphs.hypercube w.d).Adj a b ∧ a ∈ Insert.insert y V ∧ b ∈ Insert.insert y V)
      w.home v :=
    fun v hv => Relation.ReflTransGen.mono
      (fun a b hab => ⟨hab.1, Or.inr hab.2.1, Or.inr hab.2.2⟩) _ _ (h v hv)
  rintro v (rfl | hv)
  · rcases hy with rfl | hy
    · exact mono _ hx
    · exact (mono x hx).tail ⟨(adj_iff_flip _ _).2 hy, Or.inr hx, Or.inl rfl⟩
  · exact mono v hv

/-- The start phase: all agents are at home, and some agent has not decided its role. -/
def HStart (w : HWorld) (ℓ : Fin w.k) (c : HConf w) : Prop :=
  ∀ a, (c a).1 = w.home ∧ ((c a).2 = 0 ∨ (c a).2 = if a = ℓ then hEnc 0 0 else 1)

theorem HStart.next {w : HWorld} {ℓ : Fin w.k} {c : HConf w}
    (hℓ : ∀ b, b ≠ ℓ → w.ids ℓ < w.ids b) (h : HStart w ℓ c) (h0 : ∃ a, (c a).2 = 0)
    (act : Set (Fin w.k)) :
    HStart w ℓ (hNext w c act) ∧
      ∀ a, (c a).2 ≠ 0 ∨ a ∈ act → (hNext w c act a).2 ≠ 0 := by
  classical
  have key : ∀ a, hSweepStep (c a).2 (hView w c a) = (if a = ℓ then hEnc 0 0 else 1, none) := by
    intro a
    by_cases ha : (c a).2 = 0
    · rw [ha, hSweepStep, ite_eq_left rfl]
      congr 1
      by_cases e : a = ℓ
      · rw [ite_eq_left e, ite_eq_left]
        intro o ho
        obtain ⟨b, hb, -, rfl⟩ := mem_hView.1 ho
        subst e
        exact hℓ b hb
      · rw [ite_eq_right e, ite_eq_right]
        intro hall
        have := hall _ (mem_hView.2 ⟨ℓ, Ne.symm e, ((h ℓ).1.trans (h a).1.symm), rfl⟩)
        exact absurd this (not_lt.2 (hℓ a e).le)
    · have hs := (h a).2.resolve_left ha
      by_cases e : a = ℓ
      · obtain ⟨b, hb⟩ := h0
        have hba : b ≠ a := fun e' => ha (e' ▸ hb)
        rw [ite_eq_left e] at hs
        rw [ite_eq_left e, hs, hSweepStep, ite_eq_right (hEnc_ne_zero _ _),
          ite_eq_right (hEnc_ne_one _ _), ite_eq_left]
        exact ⟨_, mem_hView.2 ⟨b, hba, (h b).1.trans (h a).1.symm, rfl⟩, hb⟩
      · rw [ite_eq_right e] at hs
        rw [ite_eq_right e, follower_idle hs, hs]
        intro b _ _ p hc
        have h2 := hCalls_two hc
        rcases (h b).2 with hb | hb
        · omega
        · by_cases e' : b = ℓ
          · rw [ite_eq_left e'] at hb
            rw [hb, hCalls_enc] at hc
            omega
          · rw [ite_eq_right e'] at hb; omega
  refine ⟨fun a => ?_, fun a ha => ?_⟩
  · by_cases hact : a ∈ act
    · simp only [hNext, ite_eq_left hact, key a]
      exact ⟨(h a).1, Or.inr trivial⟩
    · simp only [hNext, ite_eq_right hact]; exact h a
  · by_cases hact : a ∈ act
    · simp only [hNext, ite_eq_left hact, key a]
      split_ifs
      · exact hEnc_ne_zero _ _
      · exact one_ne_zero
    · simp only [hNext, ite_eq_right hact]; exact ha.resolve_right hact

theorem HStart.sweep {w : HWorld} {ℓ : Fin w.k} {c : HConf w} (hk : HEnough w.d w.k)
    (h : HStart w ℓ c) (h0 : ¬ ∃ a, (c a).2 = 0) :
    (∀ b, b ≠ ℓ → (c b).2 = 1) ∧ HSweep w ℓ c {w.home} (3 * (hItin w.d).length) := by
  have hs : ∀ a, (c a).2 = if a = ℓ then hEnc 0 0 else 1 := fun a =>
    (h a).2.resolve_left fun e => h0 ⟨a, e⟩
  refine ⟨fun b hb => by rw [hs, ite_eq_right hb], .start 0 _ (by rw [hs, ite_eq_left rfl]) rfl
    (Nat.zero_le _) ?_⟩
  have e : hOthers ℓ c = Multiset.replicate (w.k - 1) w.home := by
    rw [Multiset.eq_replicate]
    refine ⟨by simp [hOthers], fun v hv => ?_⟩
    obtain ⟨b, -, rfl⟩ := Multiset.mem_map.1 hv
    exact (h b).1
  rw [e, (h ℓ).1]
  exact hSafe_itin _ hk

/-- **The invariant at round `t`**: the contaminated nodes are the nodes outside `V`, `V` is
connected, and at most `n` actions are left. -/
def HInv (w : HWorld) (ℓ : Fin w.k) (σ : RoundSchedule (Fin w.k)) (t : ℕ) (V : Set (HNode w.d))
    (n : ℕ) : Prop :=
  hCont levelSweep w σ t = Vᶜ ∧ HConn w V ∧
    ((HStart w ℓ (hRun levelSweep w σ t) ∧ (∃ a, (hRun levelSweep w σ t a).2 = 0) ∧
        V = {w.home} ∧ n = 3 * (hItin w.d).length + 1) ∨
      ((∀ b, b ≠ ℓ → (hRun levelSweep w σ t b).2 = 1) ∧
        HSweep w ℓ (hRun levelSweep w σ t) V n))

section Run

variable {w : HWorld} {ℓ : Fin w.k} {σ : RoundSchedule (Fin w.k)}

theorem hConn_home : HConn w {w.home} := by
  rintro v rfl; exact .refl

theorem hInv_zero : HInv w ℓ σ 0 {w.home} (3 * (hItin w.d).length + 1) := by
  refine ⟨?_, hConn_home, Or.inl ⟨fun a => ⟨rfl, Or.inl rfl⟩, ⟨ℓ, rfl⟩, rfl, rfl⟩⟩
  have : (Set.range fun a => (hRun levelSweep w σ 0 a).1) = {w.home} := by
    ext v
    exact ⟨fun ⟨a, ha⟩ => ha.symm, fun hv => ⟨ℓ, (show v = w.home from hv).symm⟩⟩
  rw [hCont, this]

/-- The guards of a sweep configuration, read on the occupied nodes. -/
theorem HSweep.occupied {c : HConf w} {V : Set (HNode w.d)} {n : ℕ} (h : HSweep w ℓ c V n) :
    (∀ a, (c a).1 ∈ V) ∧
      ∀ v ∈ V, (v ∉ Set.range fun a => (c a).1) → ∀ i, hFlip v i ∈ V := by
  obtain ⟨h1, h2⟩ := h.guards
  refine ⟨fun a => ?_, fun v hv hn => h2.2 v hv fun hm => ?_⟩
  · by_cases e : a = ℓ
    · rw [e]; exact h1
    · exact h2.1 _ (Multiset.mem_map.2 ⟨a,
        Eq.mpr Finset.mem_val (Finset.mem_erase.2 ⟨e, Finset.mem_univ _⟩), rfl⟩)
  · obtain ⟨b, -, rfl⟩ := Multiset.mem_map.1 hm
    exact hn ⟨b, rfl⟩

/-- A round in the start phase. -/
theorem HInv.start_step (hℓ : ∀ b, b ≠ ℓ → w.ids ℓ < w.ids b) (hk : HEnough w.d w.k) {t : ℕ}
    (hC : hCont levelSweep w σ t = {w.home}ᶜ) (h : HStart w ℓ (hRun levelSweep w σ t))
    (h0 : ∃ a, (hRun levelSweep w σ t a).2 = 0) :
    HStart w ℓ (hRun levelSweep w σ (t + 1)) ∧ hCont levelSweep w σ (t + 1) = {w.home}ᶜ ∧
      ((¬ ∃ a, (hRun levelSweep w σ (t + 1) a).2 = 0) →
        HInv w ℓ σ (t + 1) {w.home} (3 * (hItin w.d).length)) := by
  have h1 : HStart w ℓ (hRun levelSweep w σ (t + 1)) := by
    rw [hRun_next]; exact (h.next hℓ h0 _).1
  have h2 : hCont levelSweep w σ (t + 1) = {w.home}ᶜ :=
    hCont_next hC le_rfl (fun v hv => Or.inl hv) (fun a => (h1 a).1)
      fun v hv hn => absurd ⟨ℓ, (h1 ℓ).1.trans (show v = w.home from hv).symm⟩ hn
  exact ⟨h1, h2, fun hn => ⟨h2, hConn_home, Or.inr (h1.sweep hk hn)⟩⟩

/-- A round of the sweep in which nothing changes. -/
theorem HSweep.stay {t n : ℕ} {V : Set (HNode w.d)} (hC : hCont levelSweep w σ t = Vᶜ)
    (h : HSweep w ℓ (hRun levelSweep w σ t) V n)
    (e : hRun levelSweep w σ (t + 1) = hRun levelSweep w σ t) :
    hCont levelSweep w σ (t + 1) = Vᶜ := by
  obtain ⟨h1, h2⟩ := h.occupied
  exact hCont_next hC le_rfl (fun v hv => Or.inl hv) (by rw [e]; exact h1) (by rw [e]; exact h2)

/-- A round of the sweep in which the responsible agent acts. -/
theorem HSweep.advance {t n' : ℕ} {V : Set (HNode w.d)} {r : Fin w.k} {v : HNode w.d × ℕ}
    (hC : hCont levelSweep w σ t = Vᶜ) (hV : HConn w V)
    (hocc : ∀ a, (hRun levelSweep w σ t a).1 ∈ V)
    (e : hRun levelSweep w σ (t + 1) = Function.update (hRun levelSweep w σ t) r v)
    (h : HSweep w ℓ (Function.update (hRun levelSweep w σ t) r v) (insert v.1 V) n')
    (hF : ∀ b, b ≠ ℓ → (Function.update (hRun levelSweep w σ t) r v b).2 = 1)
    (hv : v.1 = (hRun levelSweep w σ t r).1 ∨ ∃ i, v.1 = hFlip (hRun levelSweep w σ t r).1 i) :
    HInv w ℓ σ (t + 1) (insert v.1 V) n' := by
  rw [← e] at h hF
  obtain ⟨h1, h2⟩ := h.occupied
  refine ⟨hCont_next hC (Set.subset_insert _ _) (fun u hu => ?_) h1 h2,
    hV.insert (hocc r) hv, Or.inr ⟨hF, h⟩⟩
  rcases hu with rfl | hu
  · refine Or.inr ⟨r, ?_⟩
    change (hRun levelSweep w σ (t + 1) r).1 = v.1
    rw [e, Function.update_self]
  · exact Or.inl hu

/-- The edge traversals of round `t`. -/
noncomputable def hMoved (w : HWorld) (σ : RoundSchedule (Fin w.k)) (t : ℕ) : ℕ :=
  ∑ a, if (hRun levelSweep w σ (t + 1) a).1 = (hRun levelSweep w σ t a).1 then 0 else 1

/-- **Every round keeps the invariant**; the visited set grows, and each edge traversal is paid by
an action. -/
theorem HInv.step (hℓ : ∀ b, b ≠ ℓ → w.ids ℓ < w.ids b) (hk : HEnough w.d w.k) {t n : ℕ}
    {V : Set (HNode w.d)} (h : HInv w ℓ σ t V n) :
    ∃ V' n', HInv w ℓ σ (t + 1) V' n' ∧ V ⊆ V' ∧ hMoved w σ t + n' ≤ n := by
  obtain ⟨hC, hV, ⟨hS, h0, rfl, rfl⟩ | ⟨hF, hS⟩⟩ := h
  · obtain ⟨h1, h2, h3⟩ := HInv.start_step hℓ hk hC hS h0
    have hm : hMoved w σ t = 0 := Finset.sum_eq_zero fun a _ => by
      rw [(h1 a).1, (hS a).1, ite_eq_left rfl]
    by_cases hn : ∃ a, (hRun levelSweep w σ (t + 1) a).2 = 0
    · exact ⟨_, _, ⟨h2, hConn_home, Or.inl ⟨h1, hn, rfl, rfl⟩⟩, le_rfl, by omega⟩
    · exact ⟨_, _, h3 hn, le_rfl, by omega⟩
  · obtain ⟨r, v, hact, hr⟩ := hS.act hF
    have stay : hRun levelSweep w σ (t + 1) = hRun levelSweep w σ t →
        ∃ V' n', HInv w ℓ σ (t + 1) V' n' ∧ V ⊆ V' ∧ hMoved w σ t + n' ≤ n := fun e => by
      refine ⟨V, n, ⟨hS.stay hC e, hV, Or.inr (by rw [e]; exact ⟨hF, hS⟩)⟩, le_rfl, ?_⟩
      have : hMoved w σ t = 0 := Finset.sum_eq_zero fun a _ => by rw [e, ite_eq_left rfl]
      omega
    by_cases hrs : r ∈ σ t
    · have e : hRun levelSweep w σ (t + 1) = Function.update (hRun levelSweep w σ t) r v :=
        (hRun_next w σ t).trans ((hact _).1 hrs)
      rcases hr with ⟨-, hv⟩ | ⟨n', hn', hS', hF', hv⟩
      · exact stay (by rw [e, hv, Function.update_eq_self])
      · refine ⟨_, n', HSweep.advance hC hV hS.occupied.1 e hS' hF' hv, Set.subset_insert _ _, ?_⟩
        have : hMoved w σ t ≤ ∑ a, if a = r then 1 else 0 := by
          refine Finset.sum_le_sum fun a _ => ?_
          by_cases ha : a = r
          · rw [ite_eq_left ha]; split_ifs <;> omega
          · rw [e, Function.update_of_ne ha, ite_eq_left rfl]; exact Nat.zero_le _
        rw [Finset.sum_ite_eq' Finset.univ r, ite_eq_left (Finset.mem_univ _)] at this
        omega
    · exact stay ((hRun_next w σ t).trans ((hact _).2 hrs))

theorem HInv.mono (hℓ : ∀ b, b ≠ ℓ → w.ids ℓ < w.ids b) (hk : HEnough w.d w.k) {s n : ℕ}
    {V : Set (HNode w.d)} (h : HInv w ℓ σ s V n) : ∀ r, s ≤ r →
    ∃ V' n', HInv w ℓ σ r V' n' ∧ n' ≤ n := by
  intro r hr
  induction r, hr using Nat.le_induction with
  | base => exact ⟨V, n, h, le_rfl⟩
  | succ r _ ih =>
    obtain ⟨V', n', h', hn⟩ := ih
    obtain ⟨V2, n2, h2, -, hm⟩ := h'.step hℓ hk
    exact ⟨V2, n2, h2, by omega⟩

/-- **An epoch makes progress**: if every agent is active in `[s, r)`, an action is done. -/
theorem HInv.epoch (hℓ : ∀ b, b ≠ ℓ → w.ids ℓ < w.ids b) (hk : HEnough w.d w.k) {s r n : ℕ}
    {V : Set (HNode w.d)} (h : HInv w ℓ σ s V n) (hsr : s ≤ r)
    (hall : ∀ i, ∃ u, s ≤ u ∧ u < r ∧ i ∈ σ u) :
    ∃ V' n', HInv w ℓ σ r V' n' ∧ (n' < n ∨ n' = 0) := by
  have h' := h
  obtain ⟨hC, hV, ⟨hS, h0, rfl, rfl⟩ | ⟨hF, hS⟩⟩ := h
  · have claim : ∀ u, s ≤ u →
        (HStart w ℓ (hRun levelSweep w σ u) ∧ (∃ a, (hRun levelSweep w σ u a).2 = 0) ∧
          hCont levelSweep w σ u = {w.home}ᶜ ∧
          ∀ a, (∃ v, s ≤ v ∧ v < u ∧ a ∈ σ v) → (hRun levelSweep w σ u a).2 ≠ 0) ∨
        ∃ V' n', HInv w ℓ σ u V' n' ∧ n' < 3 * (hItin w.d).length + 1 := by
      intro u hu
      induction u, hu using Nat.le_induction with
      | base => exact Or.inl ⟨hS, h0, hC, fun a ⟨v, h1, h2, _⟩ => by omega⟩
      | succ u _ ih =>
        rcases ih with ⟨i1, i2, i3, i4⟩ | ⟨V', n', i1, i2⟩
        · obtain ⟨h1, h2, h3⟩ := HInv.start_step hℓ hk i3 i1 i2
          by_cases hn : ∃ a, (hRun levelSweep w σ (u + 1) a).2 = 0
          · refine Or.inl ⟨h1, hn, h2, fun a ⟨v, hv1, hv2, hv3⟩ => ?_⟩
            rw [hRun_next]
            refine (i1.next hℓ i2 (σ u)).2 a ?_
            by_cases e : v = u
            · exact Or.inr (e ▸ hv3)
            · exact Or.inl (i4 a ⟨v, hv1, by omega, hv3⟩)
          · exact Or.inr ⟨_, _, h3 hn, by omega⟩
        · obtain ⟨V2, n2, h2, -, hm⟩ := i1.step hℓ hk
          exact Or.inr ⟨V2, n2, h2, by omega⟩
    rcases claim r hsr with ⟨-, ⟨a, ha⟩, -, h4⟩ | ⟨V', n', h1, h2⟩
    · exact absurd ha (h4 a (hall a))
    · exact ⟨V', n', h1, Or.inl h2⟩
  · obtain ⟨q, v, hact, hr⟩ := hS.act hF
    rcases hr with ⟨rfl, -⟩ | ⟨n1, hn1, hS', hF', hv⟩
    · obtain ⟨V', n', h1, h2⟩ := h'.mono hℓ hk r hsr
      exact ⟨V', n', h1, Or.inr (by omega)⟩
    have claim : ∀ u, s ≤ u →
        (hRun levelSweep w σ u = hRun levelSweep w σ s ∧ hCont levelSweep w σ u = Vᶜ ∧
          ∀ x, s ≤ x → x < u → q ∉ σ x) ∨
        ∃ V' n', HInv w ℓ σ u V' n' ∧ n' < n := by
      intro u hu
      induction u, hu using Nat.le_induction with
      | base => exact Or.inl ⟨rfl, hC, fun x h1 h2 => by omega⟩
      | succ u _ ih =>
        rcases ih with ⟨i1, i2, i3⟩ | ⟨V', n', i1, i2⟩
        · by_cases hq : q ∈ σ u
          · refine Or.inr ⟨_, n1, HSweep.advance (r := q) (v := v) i2 hV
              (by rw [i1]; exact hS.occupied.1) ?_ (by rw [i1]; exact hS')
              (by rw [i1]; exact hF') (by rw [i1]; exact hv), hn1⟩
            rw [hRun_next, i1]; exact (hact _).1 hq
          · have e : hRun levelSweep w σ (u + 1) = hRun levelSweep w σ u := by
              rw [hRun_next, i1]; exact (hact _).2 hq
            refine Or.inl ⟨e.trans i1, HSweep.stay (n := n) (ℓ := ℓ) i2 (by rw [i1]; exact hS) e,
              fun x h1 h2 => ?_⟩
            by_cases ex : x = u
            · exact ex ▸ hq
            · exact i3 x h1 (by omega)
        · obtain ⟨V2, n2, h2, -, hm⟩ := i1.step hℓ hk
          exact Or.inr ⟨V2, n2, h2, by omega⟩
    rcases claim r hsr with ⟨-, -, h3⟩ | ⟨V', n', h1, h2⟩
    · obtain ⟨u, h1, h2, h4⟩ := hall q
      exact absurd h4 (h3 u h1 h2)
    · exact ⟨V', n', h1, Or.inl h2⟩

theorem HInv.epochs (hℓ : ∀ b, b ≠ ℓ → w.ids ℓ < w.ids b) (hk : HEnough w.d w.k) :
    ∀ j r, EpochsBy σ j r →
      ∃ V n, HInv w ℓ σ r V n ∧ (n = 0 ∨ n + j ≤ 3 * (hItin w.d).length + 1)
  | 0, r, _ => by
    obtain ⟨V, n, h, hn⟩ := (hInv_zero (ℓ := ℓ) (σ := σ)).mono hℓ hk r (Nat.zero_le _)
    exact ⟨V, n, h, Or.inr hn⟩
  | j + 1, r, ⟨s, hs, hj, hall⟩ => by
    obtain ⟨V, n, h, hn⟩ := HInv.epochs hℓ hk j s hj
    obtain ⟨V', n', h', hn'⟩ := h.epoch hℓ hk hs hall
    exact ⟨V', n', h', by omega⟩

theorem HInv.clean {t : ℕ} {V : Set (HNode w.d)} (h : HInv w ℓ σ t V 0) :
    hCont levelSweep w σ t = ∅ := by
  obtain ⟨hC, -, ⟨-, -, -, h0⟩ | ⟨-, hS⟩⟩ := h
  · omega
  · rw [hC, hS.univ rfl, Set.compl_univ]

end Run

/-! ## The theorems on the program -/

theorem exists_coordinator (w : HWorld) : ∃ ℓ : Fin w.k, ∀ b, b ≠ ℓ → w.ids ℓ < w.ids b := by
  have : Nonempty (Fin w.k) := ⟨⟨0, w.hk⟩⟩
  obtain ⟨ℓ, hℓ⟩ := Finite.exists_min w.ids
  exact ⟨ℓ, fun b hb => lt_of_le_of_ne (hℓ b) fun e => hb (w.ids_inj e).symm⟩

/-- Under a fair schedule every number of epochs ends. -/
theorem fair_epochs {k : ℕ} {σ : RoundSchedule (Fin k)} (hσ : σ.Fair) : ∀ j, ∃ r, EpochsBy σ j r
  | 0 => ⟨0, trivial⟩
  | j + 1 => by
    obtain ⟨s, hs⟩ := fair_epochs hσ j
    choose u hu hu' using fun i => hσ i s
    refine ⟨s + (∑ i, u i) + 1, s, by omega, hs, fun i => ⟨u i, hu i, ?_, hu' i⟩⟩
    have := Finset.single_le_sum (f := u) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    omega

/-- **Time**: the network is clean after `3 |itinerary| + 1` epochs. -/
theorem levelSweep_cleanBy (w : HWorld) (hk : HEnough w.d w.k) :
    HCleanBy levelSweep w (3 * (hItin w.d).length + 1) := by
  intro σ _ r hr
  obtain ⟨ℓ, hℓ⟩ := exists_coordinator w
  obtain ⟨V, n, h, hn⟩ := HInv.epochs hℓ hk _ r hr
  obtain rfl : n = 0 := by omega
  exact ⟨r, le_rfl, h.clean⟩

/-- **The level sweep decontaminates the hypercube**, monotonically and with a connected clean
part, under every fair schedule. -/
theorem levelSweep_solves (w : HWorld) (hk : HEnough w.d w.k) : HSolves levelSweep w := by
  intro σ hσ
  obtain ⟨ℓ, hℓ⟩ := exists_coordinator w
  have inv := fun t => (hInv_zero (ℓ := ℓ) (σ := σ)).mono hℓ hk t (Nat.zero_le _)
  refine ⟨(goal_iff _ _).2 ⟨rfl, fun t => rfl, ?_⟩, fun t u v hu hv => ?_, fun t => ?_⟩
  · obtain ⟨r, hr⟩ := fair_epochs hσ (3 * (hItin w.d).length + 1)
    obtain ⟨T, -, hT⟩ := levelSweep_cleanBy w hk σ hσ r hr
    exact ⟨T, hT⟩
  · obtain ⟨V, n, ⟨hC, hV, -⟩, -⟩ := inv t
    change u ∉ hCont levelSweep w σ t at hu
    change v ∉ hCont levelSweep w σ t at hv
    change Relation.ReflTransGen (fun x y => (Graphs.hypercube w.d).Adj x y ∧
      x ∉ hCont levelSweep w σ t ∧ y ∉ hCont levelSweep w σ t) u v
    rw [hC] at hu hv ⊢
    simp only [Set.mem_compl_iff, not_not] at hu hv ⊢
    refine Relation.ReflTransGen.trans ?_ (hV v hv)
    have : Std.Symm fun x y => (Graphs.hypercube w.d).Adj x y ∧ x ∈ V ∧ y ∈ V :=
      ⟨fun x y h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
    exact Relation.ReflTransGen.stdSymm.symm _ _ (hV u hu)
  · obtain ⟨V, n, h, -⟩ := inv t
    obtain ⟨V', n', h', hVV, -⟩ := h.step hℓ hk
    change hCont levelSweep w σ (t + 1) ⊆ hCont levelSweep w σ t
    rw [h.1, h'.1]
    exact Set.compl_subset_compl.2 hVV

/-- **Moves**: at most `3 |itinerary| + 1` edge traversals over the whole run. -/
theorem levelSweep_movesBy (w : HWorld) (hk : HEnough w.d w.k) :
    HMovesBy levelSweep w (3 * (hItin w.d).length + 1) := by
  intro σ _ T
  obtain ⟨ℓ, hℓ⟩ := exists_coordinator w
  have : ∀ T, ∃ V n, HInv w ℓ σ T V n ∧
      MoveCost (hDecon levelSweep w σ) T + n ≤ 3 * (hItin w.d).length + 1 := by
    intro T
    induction T with
    | zero => exact ⟨_, _, hInv_zero, by simp [MoveCost]⟩
    | succ T ih =>
      obtain ⟨V, n, h, hn⟩ := ih
      obtain ⟨V', n', h', -, hm⟩ := h.step hℓ hk
      refine ⟨V', n', h', ?_⟩
      have e : MoveCost (hDecon levelSweep w σ) (T + 1) =
          MoveCost (hDecon levelSweep w σ) T + hMoved w σ T := by
        rw [MoveCost, Finset.sum_range_succ]
        refine congrArg (MoveCost (hDecon levelSweep w σ) T + ·)
          (Finset.sum_congr rfl fun a _ => ?_)
        by_cases e : (hRun levelSweep w σ (T + 1) a).1 = (hRun levelSweep w σ T a).1
        · exact (ite_eq_left e).trans (ite_eq_left e).symm
        · exact (ite_eq_right e).trans (ite_eq_right e).symm
      omega
  obtain ⟨V, n, -, h⟩ := this T
  omega

/-- **Memory**: if the identifiers are at most `S`, every state of the run has at most
`2 log (4 n log n + S)` bits, up to rounding. -/
theorem levelSweep_bitsBy (w : HWorld) (hk : HEnough w.d w.k) (S : ℕ) (hS : ∀ a, w.ids a ≤ S) :
    HBitsBy levelSweep w (2 * Nat.size (4 * (w.d * 2 ^ w.d) + S + 4)) := by
  intro σ _ t a
  obtain ⟨ℓ, hℓ⟩ := exists_coordinator w
  obtain ⟨V, n, h, -⟩ := (hInv_zero (ℓ := ℓ) (σ := σ)).mono hℓ hk t (Nat.zero_le _)
  have hI := hItin_length_le w.d
  set X := 4 * (w.d * 2 ^ w.d) + S + 4 with hX
  have enc : ∀ j an, j ≤ (hItin w.d).length → an ≤ S + 1 → hEnc j an < X ^ 2 := by
    intro j an hj han
    have h1 := Nat.pair_lt_max_add_one_sq j an
    have h2 : max j an + 1 ≤ X - 1 := by omega
    have h3 := Nat.pow_le_pow_left h2 2
    obtain ⟨Y, hY⟩ : ∃ Y, X = Y + 1 := ⟨X - 1, by omega⟩
    rw [hY] at h3 ⊢
    rw [Nat.add_sub_cancel] at h3
    have : 2 ≤ Y := by omega
    rw [hEnc]; nlinarith
  have one : 1 < X ^ 2 := by
    have : 4 ≤ X := by omega
    nlinarith
  have key : (hRun levelSweep w σ t a).2 < X ^ 2 := by
    obtain ⟨-, -, ⟨hs, -, -, -⟩ | ⟨hF, hs⟩⟩ := h
    · rcases (hs a).2 with e | e
      · rw [e]; omega
      · rw [e]; split_ifs
        · exact enc 0 0 (Nat.zero_le _) (Nat.zero_le _)
        · exact one
    · by_cases e : a = ℓ
      · subst e
        cases hs with
        | start j L hst _ hj _ => rw [hst]; exact enc _ _ hj (Nat.zero_le _)
        | called j p L b hst hd _ _ _ =>
          rw [hst]; exact enc _ _ (by have := (drop_head hd).2.2.1; omega)
            (Nat.succ_le_succ (hS b))
        | gone j p L b hst hd _ _ _ _ =>
          rw [hst]; exact enc _ _ (by have := (drop_head hd).2.2.1; omega)
            (Nat.succ_le_succ (hS b))
      · rw [hF a e]; exact one
  refine Nat.size_le.2 (key.trans_le ?_)
  rw [mul_comm, pow_mul]
  exact Nat.pow_le_pow_left (Nat.lt_size_self X).le 2

/-! ## The team -/

theorem centralBinom_sq_le (m : ℕ) : m.centralBinom ^ 2 * (2 * m + 1) ≤ 16 ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h := Nat.succ_mul_centralBinom_succ m
    have h1 : ((m + 1) * (m + 1).centralBinom) ^ 2 * (2 * (m + 1) + 1) ≤
        (m + 1) ^ 2 * 16 ^ (m + 1) := by
      rw [h]
      calc (2 * (2 * m + 1) * m.centralBinom) ^ 2 * (2 * (m + 1) + 1)
          = 4 * ((2 * m + 1) * (2 * m + 3)) * (m.centralBinom ^ 2 * (2 * m + 1)) := by ring
        _ ≤ 4 * ((2 * m + 1) * (2 * m + 3)) * 16 ^ m := Nat.mul_le_mul_left _ ih
        _ ≤ (16 * (m + 1) ^ 2) * 16 ^ m := Nat.mul_le_mul_right _ (by ring_nf; omega)
        _ = _ := by ring
    rw [mul_pow, mul_assoc] at h1
    exact Nat.le_of_mul_le_mul_left h1 (by positivity)

/-- **Every binomial coefficient of `n` is at most `2^n / √(n+1)`.** -/
theorem choose_sq_mul_le (n r : ℕ) : n.choose r ^ 2 * (n + 1) ≤ 4 ^ n := by
  refine (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.choose_le_middle r n) 2)).trans ?_
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · have := centralBinom_sq_le m
    rw [Nat.mul_div_cancel_left m two_pos, ← Nat.centralBinom_eq_two_mul_choose]
    rwa [pow_mul]
  · have h := centralBinom_sq_le (m + 1)
    have e : (m + 1).centralBinom = 2 * (2 * m + 1).choose m := by
      rw [Nat.centralBinom_eq_two_mul_choose, show 2 * (m + 1) = 2 * m + 1 + 1 by ring,
        Nat.choose_succ_succ', ← Nat.choose_symm_half m]; ring
    rw [show (2 * m + 1) / 2 = m by omega]
    rw [e] at h
    have e2 : (16 : ℕ) ^ (m + 1) = 4 * 4 ^ (2 * m + 1) := by
      rw [pow_succ 4 (2 * m), pow_mul, pow_succ]; norm_num; ring
    rw [e2] at h
    nlinarith

/-- **`2 n / √log n + 2` agents are enough.** -/
theorem hEnough_of_team (d k : ℕ) (h : 2 * (2 ^ d / Nat.sqrt d) + 2 ≤ k) : HEnough d k := by
  refine ⟨by omega, fun l hl => ?_⟩
  have hs : 0 < Nat.sqrt d := Nat.sqrt_pos.2 (by omega)
  have h1 := choose_sq_mul_le (d + 1) (l + 1)
  have h2 : Nat.sqrt d ^ 2 ≤ d + 1 + 1 := (Nat.sqrt_le' d).trans (by omega)
  have h3 : ((d + 1).choose (l + 1) * Nat.sqrt d) ^ 2 ≤ (2 * 2 ^ d) ^ 2 := by
    rw [mul_pow]
    refine (Nat.mul_le_mul_left _ h2).trans (h1.trans (le_of_eq ?_))
    rw [← pow_succ', ← pow_mul, mul_comm (d + 1) 2, pow_mul]; norm_num
  have h4 := (Nat.pow_le_pow_iff_left two_ne_zero).1 h3
  have h5 := Nat.lt_mul_div_succ (2 ^ d) hs
  have h6 : (d + 1).choose (l + 1) * Nat.sqrt d <
      (2 * (2 ^ d / Nat.sqrt d) + 2) * Nat.sqrt d := by nlinarith
  have := Nat.lt_of_mul_lt_mul_right h6
  omega

/-! ## The rows -/

theorem hLeast_le {P : ℕ → Prop} {m : ℕ} (h : P m) : hLeast P ≤ m := by
  classical
  have hex : ∃ m, P m := ⟨m, h⟩
  rw [hLeast, dite_eq_left hex]
  convert Nat.find_min' hex h

theorem HCleanBy.mono {A : HAlgo} {w : HWorld} {E E' : ℕ} (h : HCleanBy A w E) (hE : E ≤ E') :
    HCleanBy A w E' := by
  intro σ hσ r hr
  have down : ∀ j r, EpochsBy σ (j + 1) r → EpochsBy σ j r := by
    intro j
    induction j with
    | zero => exact fun _ _ => trivial
    | succ j ih => exact fun r ⟨s, hs, hj, hall⟩ => ⟨s, hs, ih s hj, hall⟩
  have : ∀ m, EpochsBy σ (E + m) r → EpochsBy σ E r := by
    intro m
    induction m with
    | zero => exact id
    | succ m ih => exact fun h => ih (down _ _ h)
  exact h σ hσ r (this (E' - E) (by rwa [Nat.add_sub_cancel' hE]))

/-- **One program for every hypercube**: with a team of at least `2 n / √log n + 2` agents the
level sweep solves the instance, in at most `12 n log n + 1` epochs and with at most
`12 n log n + 1` moves. -/
theorem levelSweep_spec (w : HWorld)
    (h : 2 * (2 ^ w.d / Nat.sqrt w.d) + 2 ≤ w.k) :
    HSolves levelSweep w ∧ HCleanBy levelSweep w (12 * (2 ^ w.d * w.d) + 1) ∧
      HMovesBy levelSweep w (12 * (2 ^ w.d * w.d) + 1) := by
  have hk := hEnough_of_team _ _ h
  have hI := hItin_length_le w.d
  have hle : 3 * (hItin w.d).length + 1 ≤ 12 * (2 ^ w.d * w.d) + 1 := by
    rw [mul_comm (2 ^ w.d)]; omega
  exact ⟨levelSweep_solves w hk, (levelSweep_cleanBy w hk).mono hle,
    fun σ hσ T => (levelSweep_movesBy w hk σ hσ T).trans hle⟩

/-- **Row 0**: `O(n / √log n)` agents and time `O(n log n)`. -/
theorem hypercube_0 :
    Claims.decontamination.obligation_Flocchini2008Hypercubes_hypercube_0
      model_hypercube model_hypercube_assumptions := by
  have team : ∀ w : HWorld,
      2 * (2 ^ w.d / Nat.sqrt (Nat.log2 (2 ^ w.d))) + 2 ≤ w.k →
      2 * (2 ^ w.d / Nat.sqrt w.d) + 2 ≤ w.k := fun w h => by rwa [Nat.log2_two_pow] at h
  refine ⟨2, levelSweep, 0, ⟨⟨1, 6, by decide, fun _ => false, Fin.val,
    Fin.val_injective⟩, trivial, ?_⟩, trivial, trivial, ⟨⟨12, ?_⟩, ?_⟩, ?_⟩
  · change 2 * (2 ^ 1 / Nat.sqrt (Nat.log2 (2 ^ 1))) + 2 ≤ 6
    rw [Nat.log2_two_pow]; decide
  · intro w hw
    have := hLeast_le (levelSweep_spec w (team w hw.2)).2.1
    change hLeast (HCleanBy levelSweep w) ≤ 12 * (2 ^ w.d * Nat.log2 (2 ^ w.d)) + 12
    rw [Nat.log2_two_pow]; omega
  · exact fun w hw => ⟨_, (levelSweep_spec w (team w hw.2)).2.1⟩
  · exact fun w hw => (levelSweep_spec w (team w hw.2)).1

/-- **The moves beside row 0** ([Flocchini2008Hypercubes], Theorem 4): the same program, on the
same teams, makes `O(n log n)` moves over the whole run. -/
theorem levelSweep_moves (w : model_hypercube.World)
    (h : 2 * (model_hypercube.size w / Nat.sqrt (Nat.log2 (model_hypercube.size w))) + 2 ≤
      model_hypercube.teamAt levelSweep w) :
    model_hypercube.movesBounded levelSweep w ∧ model_hypercube.moves levelSweep w ≤
      12 * (model_hypercube.size w * Nat.log2 (model_hypercube.size w)) + 12 := by
  change 2 * (2 ^ w.d / Nat.sqrt (Nat.log2 (2 ^ w.d))) + 2 ≤ w.k at h
  rw [Nat.log2_two_pow] at h
  have h1 := (levelSweep_spec w h).2.2
  refine ⟨⟨_, h1⟩, ?_⟩
  change hLeast (HMovesBy levelSweep w) ≤ 12 * (2 ^ w.d * Nat.log2 (2 ^ w.d)) + 12
  rw [Nat.log2_two_pow]
  exact (hLeast_le h1).trans (by omega)

/-- **Non-vacuity of the lower row**: some program solves every instance whose team is at least
`A (n / √log n) + A`. -/
theorem exists_solver_of_team :
    ∃ (A : ℕ) (alg : model_hypercube.Algo), ∀ w : model_hypercube.World,
      A * (model_hypercube.size w / Nat.sqrt (Nat.log2 (model_hypercube.size w))) + A ≤
        model_hypercube.teamAt alg w → model_hypercube.Solves alg w := by
  refine ⟨2, levelSweep, fun w h => (levelSweep_spec w ?_).1⟩
  change 2 * (2 ^ w.d / Nat.sqrt (Nat.log2 (2 ^ w.d))) + 2 ≤ w.k at h
  rwa [Nat.log2_two_pow] at h

/-- The level sweep solves the instance on which the idle program fails. -/
theorem sweep_solves_edgeWorld : model_hypercube.Solves levelSweep edgeWorld := by
  refine levelSweep_solves edgeWorld ⟨by decide, fun l hl => ?_⟩
  have hl' : l < 1 := hl
  obtain rfl : l = 0 := by omega
  decide

end MobilityMatters.Survey.Decontamination.Models
