module

public import MobilityMatters.Survey.CollaborativeExploration.Models.TreeGlobal
public import MobilityMatters.Formalization.Bound.CollaborativeExploration.TreeGlobal
public import MobilityMatters.Assemble.CollaborativeExploration
public import MobilityMatters.Survey.CollaborativeExploration.Lemmas.PortTree
public import MobilityMatters.Survey.CollaborativeExploration.Shared.OneinstOk
public import Mathlib.Logic.Equiv.Finset
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Metric

@[expose] public section

/-!
# Collaborative exploration, `tree_global`: `O(D + n / log k)` rounds (hub task 6291)

Row `obligation_Fraigniaud2006Collective_tree_global_0`, stated by its `_at_model` form (the
variant's model, `measures axes_tree_global`).  Source: [Fraigniaud2006Collective] Lemma 3.3 p. 170
(complete communication) and Thm 4.1 p. 175.

| source | Lean name | status |
|---|---|---|
| [Fraigniaud2006Collective] Lemma 3.3 p. 170 / Thm 4.1 p. 175, `O(D + n / log k)` | `obligation_Fraigniaud2006Collective_tree_global_0` | PROVED in the variant's model (global view) |
| [Fraigniaud2006Collective] §3.2, Procedure Partition | `mvTo`, `pick`, `stp`, `arun` | definitions (the strategy, see the deviations) |
| [Fraigniaud2006Collective] Lemma 3.1 p. 170, balance of the unfinished subtrees | `balance`, `balance_step` | PROVED for this strategy |
| [Fraigniaud2006Collective] Lemma 3.2 p. 170, time in a subtree | `stay_bound`, `active_bound` | PROVED for this strategy, with `4` times the number of nodes of the subtree |
| [Fraigniaud2006Collective] Lemma 3.3 p. 170, steps until a node is visited | `unvisited_pow`, `visited_by` | PROVED, `D + 4 n / log k` steps |
| (glue) addresses of the nodes of a port-labelled tree | `addr`, `trOf`, `addr_inj`, `cons_mem_trOf`, `obs_eq` | PROVED |
| (glue) depths and parent ports in a tree | `adj_dist`, `exists_upPort`, `upPort_unique`, `rev_rev` | PROVED in `Lemmas/PortTree.lean`, exported here |
| (glue) the robot program and its run in the engine | `cte`, `good_all`, `regBounded`, `explores` | PROVED |

**The strategy.** A subtree is unfinished when it has an unvisited node.  In a step, a robot at a
node with an unfinished subtree goes down to an unfinished child, and the robots of the node are
split, in the order of their labels, so that the loads of the unfinished children differ by at most
one; any other robot goes to the parent, and the root stays.

**The program** `cte` spends two rounds on a step.  A node is named by its address, the list of the
ports (and arrival ports) of the path from the root.  In the first round a robot writes the child
ports of its node into its light; in the second it reads the lights of the whole team (global
communication), updates the set of visited and of known addresses, and moves.  All robots hold the
same sets, so they compute the same split.  The program does not read the node labels.

**The time argument** replaces the count of steps of type A and B of the paper by one potential.
Let `z` be a node not yet visited and `P` the product of `1 +` the number of robots in the subtrees
along the path from the root (excluded) to `z`.  By the balance, one step multiplies `P` by at least
`(k + 1) / 2 ^ a`, where `a` is the number of siblings of the path whose subtrees hold a robot
(`pot_step`).  These subtrees are disjoint and each holds robots for at most four times its size, so
the exponents `a` add up to at most `4 n`; and `P ≤ (k + 1) ^ D`.

**Deviations, declared.**  (1) A robot leaves a finished subtree at once; the paper's robots wait
for the robots still inside (Case 3, p. 170).  (2) The time is the first round at which every node
is visited, as in the model (audit of hub task 183), not the return to the root.  (3) `D` is the
depth of the tree from the start, at most the diameter of the paper.  (4) `log k` is
`Nat.log2 (max 2 k)` and the quotient is rounded up, as in the row.  (5) Two rounds per step; the
bound proved is `2 (D + 4 ⌈n / log k⌉)`, and the row is met with `C = 8`.
The write-read model of Thm 4.1 (whiteboards) is not formalised: the row is about the model with
global communication.

The facts on parent ports, the root `rt`, the action `toAct` of a port choice and the one-node instance
`oneInst` are in `Lemmas/PortTree.lean`, shared with the other tree rows of the family.
-/

namespace MobilityMatters.Survey.CollaborativeExploration.Rows.Fraigniaud

export MobilityMatters.Survey.CollaborativeExploration.PortTree (rev_rev adj_nbr dist_eq_zero_iff adj_dist exists_upPort upPort_unique rt toAct oneInst)

/-! ## The balanced split -/

section Abstract

open scoped Classical

set_option linter.unusedSectionVars false

variable {α : Type} [Inhabited α]

/-- A letter of `Q` with the least load `c` (a fixed choice, the same for every robot). -/
noncomputable def leastOf (Q : Finset α) (c : α → ℕ) : α :=
  if h : Q.Nonempty then (Q.exists_min_image c h).choose else default

/-- The least loaded letter of a nonempty `Q` is a letter of `Q`. -/
theorem leastOf_mem {Q : Finset α} (c : α → ℕ) (h : Q.Nonempty) : leastOf Q c ∈ Q := by
  unfold leastOf; rw [dite_eq_left h]; exact (Q.exists_min_image c h).choose_spec.1

/-- No letter of `Q` has a smaller load than `leastOf Q c`. -/
theorem leastOf_le {Q : Finset α} (c : α → ℕ) {e : α} (he : e ∈ Q) : c (leastOf Q c) ≤ c e := by
  unfold leastOf; rw [dite_eq_left ⟨e, he⟩]
  exact (Q.exists_min_image c ⟨e, he⟩).choose_spec.2 e he

/-- The loads after `r` robots went, one after another, to a least loaded letter of `Q`. -/
noncomputable def loads (Q : Finset α) (c : α → ℕ) : ℕ → α → ℕ
  | 0 => c
  | r + 1 => fun q => loads Q c r q + if leastOf Q (loads Q c r) = q then 1 else 0

/-- The letter the robot of rank `r` takes. -/
noncomputable def pick (Q : Finset α) (c : α → ℕ) (r : ℕ) : α := leastOf Q (loads Q c r)

/-- Loads that differ by at most one on `Q` keep this property when robots are added greedily. -/
theorem loads_balanced {Q : Finset α} {c : α → ℕ} (h : ∀ f ∈ Q, ∀ e ∈ Q, c f ≤ c e + 1) (r : ℕ) :
    ∀ f ∈ Q, ∀ e ∈ Q, loads Q c r f ≤ loads Q c r e + 1 := by
  induction r with
  | zero => exact h
  | succ r ih =>
    intro f hf e he
    have h1 := ih f hf e he
    have h2 := leastOf_le (loads Q c r) he
    simp only [loads]
    by_cases hfm : leastOf Q (loads Q c r) = f
    · rw [hfm] at h2 ⊢
      split_ifs <;> omega
    · rw [ite_eq_right hfm]; omega

/-- The load of `q` is its first load plus the number of ranks that picked `q`. -/
theorem loads_eq (Q : Finset α) (c : α → ℕ) (r : ℕ) (q : α) :
    loads Q c r q = c q + ((Finset.range r).filter (fun s => pick Q c s = q)).card := by
  induction r with
  | zero => simp [loads]
  | succ r ih =>
    rw [Finset.range_add_one, Finset.filter_insert]
    simp only [loads]
    rw [ih]
    by_cases h : pick Q c r = q
    · rw [ite_eq_left h, ite_eq_left (show leastOf Q (loads Q c r) = q from h),
        Finset.card_insert_of_notMem (by simp)]
      omega
    · rw [ite_eq_right h, ite_eq_right (show ¬ leastOf Q (loads Q c r) = q from h)]
      omega

/-- The ranks (by label) of the robots of `S` are `0, …, |S| - 1`, each once. -/
theorem rank_count {ι β : Type*} (lab : ι → ℕ) (hlab : Function.Injective lab) (S : Finset ι)
    (f : ℕ → β) (q : β) :
    (S.filter (fun j => f ((S.filter (fun i => lab i < lab j)).card) = q)).card =
      ((Finset.range S.card).filter (fun s => f s = q)).card := by
  set ρ : ι → ℕ := fun j => (S.filter (fun i => lab i < lab j)).card
  have hlt : ∀ a ∈ S, ∀ b ∈ S, lab a < lab b → ρ a < ρ b := by
    intro a ha b _ hab
    apply Finset.card_lt_card
    refine ⟨fun x hx => ?_, fun hsub => ?_⟩
    · rw [Finset.mem_filter] at hx ⊢
      exact ⟨hx.1, hx.2.trans hab⟩
    · have := hsub (Finset.mem_filter.2 ⟨ha, hab⟩)
      exact absurd (Finset.mem_filter.1 this).2 (lt_irrefl _)
  have hinj : Set.InjOn ρ S := by
    intro a ha b hb hab
    by_contra hne
    rcases lt_or_gt_of_ne (fun h => hne (hlab h)) with h | h
    · exact absurd hab (hlt a ha b hb h).ne
    · exact absurd hab (hlt b hb a ha h).ne'
  have himg : S.image ρ = Finset.range S.card := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
      rw [Finset.mem_range]
      apply Finset.card_lt_card
      refine ⟨Finset.filter_subset _ _, fun hsub => ?_⟩
      exact absurd (Finset.mem_filter.1 (hsub ha)).2 (lt_irrefl _)
    · rw [Finset.card_image_of_injOn hinj, Finset.card_range]
  rw [← himg, Finset.filter_image, Finset.card_image_of_injOn
    (hinj.mono (fun x hx => (Finset.mem_filter.1 hx).1))]

/-! ## The strategy on an address tree -/

/-- **The move rule** of a robot at address `a`: with unvisited nodes below `a` (`un a`) it goes to
the child that the balanced split over the unfinished children gives to its rank; otherwise it goes
to the parent (the root stays). -/
noncomputable def mvTo (un : List α → Prop) (ch : Finset α) (cnt : α → ℕ) (rank : ℕ)
    (a : List α) : List α :=
  if un a then pick (ch.filter (fun e => un (e :: a))) cnt rank :: a else a.tail

/-- Some node of the tree below `v` is outside the visited set `W`. -/
def Un (Tr W : Finset (List α)) (v : List α) : Prop := ∃ w ∈ Tr, w ∉ W ∧ v <:+ w

/-- The letters of the children of `v`. -/
noncomputable def kids (Tr : Finset (List α)) (v : List α) : Finset α :=
  Tr.preimage (fun e => e :: v) (fun _ _ _ _ h => (List.cons.inj h).1)

/-- `e` is a child letter of `v` exactly when `e :: v` is a node. -/
theorem mem_kids {Tr : Finset (List α)} {v : List α} {e : α} : e ∈ kids Tr v ↔ e :: v ∈ Tr := by
  unfold kids; exact Finset.mem_preimage

variable {ι : Type} [Fintype ι]

/-- The visited set once the robots at `c.1` are counted. -/
noncomputable def seen (c : (ι → List α) × Finset (List α)) : Finset (List α) :=
  c.2 ∪ Finset.univ.image c.1

/-- The node of a robot is in the set `seen`. -/
theorem mem_seen_pos (c : (ι → List α) × Finset (List α)) (i : ι) : c.1 i ∈ seen c :=
  Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))

/-- One synchronous step of the strategy. -/
noncomputable def stp (Tr : Finset (List α)) (lab : ι → ℕ)
    (c : (ι → List α) × Finset (List α)) : (ι → List α) × Finset (List α) :=
  (fun j => mvTo (Un Tr (seen c)) (kids Tr (c.1 j))
      (fun e => (Finset.univ.filter (fun i => e :: c.1 j <:+ c.1 i)).card)
      (Finset.univ.filter (fun i => c.1 i = c.1 j ∧ lab i < lab j)).card (c.1 j), seen c)

/-- The run of the strategy from the root. -/
noncomputable def arun (Tr : Finset (List α)) (lab : ι → ℕ) :
    ℕ → (ι → List α) × Finset (List α)
  | 0 => (fun _ => [], ∅)
  | t + 1 => stp Tr lab (arun Tr lab t)

/-- The number of robots in the subtree of `v` after `t` steps. -/
noncomputable def inh (Tr : Finset (List α)) (lab : ι → ℕ) (t : ℕ) (v : List α) : ℕ :=
  (Finset.univ.filter (fun j => v <:+ (arun Tr lab t).1 j)).card

/-- The nodes of the subtree of `v`. -/
noncomputable def sub (Tr : Finset (List α)) (v : List α) : Finset (List α) :=
  Tr.filter (fun w => v <:+ w)

variable {Tr : Finset (List α)} {lab : ι → ℕ}

/-- The tree holds every ancestor (suffix) of its nodes. -/
theorem mem_of_suffix (hcl : ∀ e v, e :: v ∈ Tr → v ∈ Tr) {v w : List α} (h : v <:+ w)
    (hw : w ∈ Tr) : v ∈ Tr := by
  induction w with
  | nil => rwa [List.suffix_nil.1 h]
  | cons e w ih =>
    rcases List.suffix_cons_iff.1 h with rfl | h
    · exact hw
    · exact ih h (hcl _ _ hw)

/-- The set `seen` after `t` steps holds the nodes that some robot occupied by step `t`. -/
theorem mem_seen (t : ℕ) (w : List α) :
    w ∈ seen (arun Tr lab t) ↔ ∃ s ≤ t, ∃ j, (arun Tr lab s).1 j = w := by
  induction t with
  | zero => simp [seen, arun]
  | succ t ih =>
    unfold seen
    rw [Finset.mem_union]
    have : (arun Tr lab (t + 1)).2 = seen (arun Tr lab t) := rfl
    rw [this, ih]
    constructor
    · rintro (⟨s, hs, h⟩ | h)
      · exact ⟨s, by omega, h⟩
      · obtain ⟨j, -, hj⟩ := Finset.mem_image.1 h
        exact ⟨t + 1, le_rfl, j, hj⟩
    · rintro ⟨s, hs, j, hj⟩
      rcases Nat.lt_or_ge t s with h | h
      · obtain rfl : s = t + 1 := by omega
        exact Or.inr (Finset.mem_image.2 ⟨j, Finset.mem_univ _, hj⟩)
      · exact Or.inl ⟨s, h, j, hj⟩

/-- The subtree of `v` is unfinished after `t` steps. -/
def U (Tr : Finset (List α)) (lab : ι → ℕ) (t : ℕ) (v : List α) : Prop :=
  Un Tr (seen (arun Tr lab t)) v

/-- A subtree that is unfinished later was unfinished before. -/
theorem U_anti {s t : ℕ} (h : s ≤ t) {v : List α} (hu : U Tr lab t v) : U Tr lab s v := by
  obtain ⟨w, hw, hn, hs⟩ := hu
  refine ⟨w, hw, fun h' => hn ?_, hs⟩
  rw [mem_seen] at h' ⊢
  obtain ⟨r, hr, x⟩ := h'
  exact ⟨r, hr.trans h, x⟩

/-- The ancestors of the root of an unfinished subtree have unfinished subtrees. -/
theorem U_suffix {t : ℕ} {u v : List α} (h : u <:+ v) (hu : U Tr lab t v) : U Tr lab t u := by
  obtain ⟨w, hw, hn, hs⟩ := hu
  exact ⟨w, hw, hn, h.trans hs⟩

/-- An unfinished subtree with a visited root has an unfinished child. -/
theorem exists_kid (hcl : ∀ e v, e :: v ∈ Tr → v ∈ Tr) {W : Finset (List α)} {v : List α}
    (hv : v ∈ W) (hu : Un Tr W v) : ∃ e, e ∈ (kids Tr v).filter (fun e => Un Tr W (e :: v)) := by
  obtain ⟨w, hw, hn, ⟨l, hl⟩⟩ := hu
  rcases List.eq_nil_or_concat l with rfl | ⟨l', e, rfl⟩
  · exact absurd hv (by rw [List.nil_append] at hl; rwa [hl])
  · have hs : e :: v <:+ w := ⟨l', by rw [← hl]; simp⟩
    exact ⟨e, Finset.mem_filter.2 ⟨mem_kids.2 (mem_of_suffix hcl hs hw), w, hw, hn, hs⟩⟩

/-- The node of a robot after `t` steps is visited. -/
theorem pos_seen (t : ℕ) (j : ι) : (arun Tr lab t).1 j ∈ seen (arun Tr lab t) :=
  (mem_seen t _).2 ⟨t, le_rfl, j, rfl⟩

/-- A robot whose subtree is unfinished goes down to an unfinished child. -/
theorem step_down (hcl : ∀ e v, e :: v ∈ Tr → v ∈ Tr) {t : ℕ} {j : ι}
    (h : U Tr lab t ((arun Tr lab t).1 j)) :
    ∃ g, (arun Tr lab (t + 1)).1 j = g :: (arun Tr lab t).1 j ∧
      g :: (arun Tr lab t).1 j ∈ Tr ∧ U Tr lab t (g :: (arun Tr lab t).1 j) := by
  have hm := fun c => leastOf_mem (Q := (kids Tr ((arun Tr lab t).1 j)).filter
    (fun e => Un Tr (seen (arun Tr lab t)) (e :: (arun Tr lab t).1 j))) c
    (exists_kid hcl (pos_seen t j) h)
  refine ⟨_, ite_eq_left h, ?_, ?_⟩
  · exact mem_kids.1 (Finset.mem_filter.1 (hm _)).1
  · exact (Finset.mem_filter.1 (hm _)).2

/-- A robot whose subtree is finished goes to the parent (the root stays). -/
theorem step_up {t : ℕ} {j : ι} (h : ¬ U Tr lab t ((arun Tr lab t).1 j)) :
    (arun Tr lab (t + 1)).1 j = ((arun Tr lab t).1 j).tail := ite_eq_right h

/-- The robots stay in the tree. -/
theorem pos_mem (h0 : [] ∈ Tr) (hcl : ∀ e v, e :: v ∈ Tr → v ∈ Tr) (t : ℕ) (j : ι) :
    (arun Tr lab t).1 j ∈ Tr := by
  induction t with
  | zero => exact h0
  | succ t ih =>
    by_cases h : U Tr lab t ((arun Tr lab t).1 j)
    · obtain ⟨g, hg, hT, -⟩ := step_down hcl h
      rw [hg]; exact hT
    · rw [step_up h]; exact mem_of_suffix hcl (List.tail_suffix _) ih

/-- A robot does not leave an unfinished subtree. -/
theorem stays (hcl : ∀ e v, e :: v ∈ Tr → v ∈ Tr) {t : ℕ} {j : ι} {v : List α}
    (hu : U Tr lab t v) (hv : v <:+ (arun Tr lab t).1 j) : v <:+ (arun Tr lab (t + 1)).1 j := by
  by_cases h : U Tr lab t ((arun Tr lab t).1 j)
  · obtain ⟨g, hg, -, -⟩ := step_down hcl h
    rw [hg]; exact hv.trans (List.suffix_cons _ _)
  · rw [step_up h]
    generalize hp : (arun Tr lab t).1 j = p at *
    cases p with
    | nil => simpa using hv
    | cons e p =>
      rcases List.suffix_cons_iff.1 hv with rfl | h'
      · exact absurd hu h
      · exact h'

/-- A robot enters a subtree only at its root, from the parent, while it is unfinished. -/
theorem enters (hcl : ∀ e v, e :: v ∈ Tr → v ∈ Tr) {t : ℕ} {j : ι} {v : List α}
    (hn : ¬ v <:+ (arun Tr lab t).1 j) (hv : v <:+ (arun Tr lab (t + 1)).1 j) :
    v = (arun Tr lab (t + 1)).1 j ∧ U Tr lab t v ∧ v.tail = (arun Tr lab t).1 j := by
  by_cases h : U Tr lab t ((arun Tr lab t).1 j)
  · obtain ⟨g, hg, -, hu⟩ := step_down hcl h
    rw [hg] at hv ⊢
    rcases List.suffix_cons_iff.1 hv with rfl | h'
    · exact ⟨rfl, hu, rfl⟩
    · exact absurd h' hn
  · rw [step_up h] at hv
    exact absurd (hv.trans (List.tail_suffix _)) hn

/-- A child address is not a suffix of the address of its parent. -/
theorem not_cons_suffix (e : α) (v : List α) : ¬ e :: v <:+ v :=
  MobilityMatters.Survey.CollaborativeExploration.PortTree.not_cons_suffix e v

/-- The loads of the unfinished children after a step are the loads of the balanced split. -/
theorem inh_succ (hcl : ∀ e v, e :: v ∈ Tr → v ∈ Tr) (hlab : Function.Injective lab) {t : ℕ}
    {e : α} {v : List α} (hu : U Tr lab t (e :: v)) :
    inh Tr lab (t + 1) (e :: v) =
      loads ((kids Tr v).filter (fun f => U Tr lab t (f :: v))) (fun f => inh Tr lab t (f :: v))
        (Finset.univ.filter (fun j => (arun Tr lab t).1 j = v)).card e := by
  have huv : U Tr lab t v := U_suffix (List.suffix_cons _ _) hu
  rw [loads_eq, ← rank_count lab hlab]
  unfold inh
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    by_cases hj : (arun Tr lab t).1 j = v
    · have hstep : (arun Tr lab (t + 1)).1 j =
          pick ((kids Tr v).filter (fun f => U Tr lab t (f :: v)))
            (fun f => (Finset.univ.filter (fun j => f :: v <:+ (arun Tr lab t).1 j)).card)
            ((Finset.univ.filter (fun j => (arun Tr lab t).1 j = v)).filter
              (fun i => lab i < lab j)).card :: v := by
        rw [Finset.filter_filter]
        subst hj
        exact ite_eq_left huv
      rw [hstep, hj]
      constructor
      · intro h
        refine Or.inr ⟨rfl, ?_⟩
        rcases List.suffix_cons_iff.1 h with h' | h'
        · exact (List.cons.inj h').1.symm
        · exact absurd h' (not_cons_suffix _ _)
      · rintro (h | ⟨-, h⟩)
        · exact absurd h (not_cons_suffix _ _)
        · rw [h]
    · constructor
      · intro h
        by_contra hc
        exact hj (enters hcl (fun h' => hc (Or.inl h')) h).2.2.symm
      · rintro (h | ⟨h, -⟩)
        · exact stays hcl hu h
        · exact absurd h hj
  · rw [Finset.disjoint_left]
    intro j h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    rw [h2.1] at h1
    exact not_cons_suffix _ _ h1

/-- An unfinished subtree loses no robot in a step. -/
theorem inh_mono (hcl : ∀ e v, e :: v ∈ Tr → v ∈ Tr) {t : ℕ} {v : List α}
    (hu : U Tr lab t v) : inh Tr lab t v ≤ inh Tr lab (t + 1) v :=
  Finset.card_le_card fun j hj => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact stays hcl hu hj

/-- A finished subtree gains no robot in a step. -/
theorem inh_anti (hcl : ∀ e v, e :: v ∈ Tr → v ∈ Tr) {t : ℕ} {v : List α}
    (hu : ¬ U Tr lab t v) : inh Tr lab (t + 1) v ≤ inh Tr lab t v :=
  Finset.card_le_card fun j hj => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    by_contra hn
    exact hu (enters hcl hn hj).2.1

/-- One step keeps the balance, seen from a child unfinished before the step. -/
theorem balance_step (hcl : ∀ e v, e :: v ∈ Tr → v ∈ Tr) (hlab : Function.Injective lab) {t : ℕ}
    {v : List α}
    (ih : ∀ f e, f :: v ∈ Tr → e :: v ∈ Tr → U Tr lab t (e :: v) →
      inh Tr lab t (f :: v) ≤ inh Tr lab t (e :: v) + 1)
    {f e : α} (hf : f :: v ∈ Tr) (he : e :: v ∈ Tr) (hu : U Tr lab t (e :: v)) :
    inh Tr lab (t + 1) (f :: v) ≤ inh Tr lab (t + 1) (e :: v) + 1 := by
  by_cases huf : U Tr lab t (f :: v)
  · rw [inh_succ hcl hlab huf, inh_succ hcl hlab hu]
    apply loads_balanced
    · intro a ha b hb
      rw [Finset.mem_filter, mem_kids] at ha hb
      exact ih a b ha.1 hb.1 hb.2
    · exact Finset.mem_filter.2 ⟨mem_kids.2 hf, huf⟩
    · exact Finset.mem_filter.2 ⟨mem_kids.2 he, hu⟩
  · have h1 := inh_anti hcl huf
    have h2 := ih f e hf he hu
    have h3 := inh_mono hcl hu
    omega

/-- **Balance** ([Fraigniaud2006Collective], Lemma 3.1): no child of `v` holds more than one robot
more than an unfinished child of `v`. -/
theorem balance (hcl : ∀ e v, e :: v ∈ Tr → v ∈ Tr) (hlab : Function.Injective lab) (v : List α)
    (t : ℕ) : ∀ f e, f :: v ∈ Tr → e :: v ∈ Tr → U Tr lab t (e :: v) →
      inh Tr lab t (f :: v) ≤ inh Tr lab t (e :: v) + 1 := by
  induction t with
  | zero =>
    intro f e _ _ _
    have : inh Tr lab 0 (f :: v) = 0 := by simp [inh, arun]
    omega
  | succ t ih =>
    intro f e hf he hu
    exact balance_step hcl hlab ih hf he (U_anti (Nat.le_succ t) hu)

/-! ## The time a subtree is inhabited -/

/-- A robot stays in a subtree as long as the subtree is unfinished. -/
theorem stays_until (hcl : ∀ e v, e :: v ∈ Tr → v ∈ Tr) {a b : ℕ} {j : ι} {v : List α}
    (hv : v <:+ (arun Tr lab a).1 j) (hab : a ≤ b) (hu : ∀ s, a ≤ s → s < b → U Tr lab s v) :
    v <:+ (arun Tr lab b).1 j := by
  induction b, hab using Nat.le_induction with
  | base => exact hv
  | succ b hab ih =>
    exact stays hcl (hu b hab (Nat.lt_succ_self b)) (ih fun s h1 h2 => hu s h1 (by omega))

/-- A robot that enters the subtree of `v` stays there for less than `2 |T_v|` steps: every step
goes down to a node that is new to the robot, or goes up. -/
theorem stay_bound (h0 : [] ∈ Tr) (hcl : ∀ e v, e :: v ∈ Tr → v ∈ Tr) {v : List α} (hne : v ≠ [])
    {j : ι} {a : ℕ} (ha : (arun Tr lab a).1 j = v) (d : ℕ)
    (hs : ∀ s, a ≤ s → s ≤ a + d → v <:+ (arun Tr lab s).1 j) : d + 2 ≤ 2 * (sub Tr v).card := by
  have key : d + ((arun Tr lab (a + d)).1 j).length + 2 ≤
      2 * ((sub Tr v).filter (fun w => ∃ s, a ≤ s ∧ s ≤ a + d ∧ (arun Tr lab s).1 j = w)).card
        + v.length := by
    induction d with
    | zero =>
      have : 1 ≤ ((sub Tr v).filter
          (fun w => ∃ s, a ≤ s ∧ s ≤ a + 0 ∧ (arun Tr lab s).1 j = w)).card := by
        apply Finset.card_pos.2
        refine ⟨v, ?_⟩
        simp only [sub, Finset.mem_filter]
        exact ⟨⟨ha ▸ pos_mem h0 hcl a j, List.suffix_refl v⟩, a, le_rfl, le_rfl, ha⟩
      simp only [Nat.add_zero, ha] at this ⊢; omega
    | succ d ih =>
      have ih' := ih fun s h1 h2 => hs s h1 (by omega)
      have hvp := hs (a + d) (by omega) (by omega)
      have hmono : (sub Tr v).filter (fun w => ∃ s, a ≤ s ∧ s ≤ a + d ∧ (arun Tr lab s).1 j = w) ⊆
          (sub Tr v).filter
            (fun w => ∃ s, a ≤ s ∧ s ≤ a + (d + 1) ∧ (arun Tr lab s).1 j = w) := by
        intro w hw
        rw [Finset.mem_filter] at hw ⊢
        obtain ⟨h1, s, h2, h3, h4⟩ := hw
        exact ⟨h1, s, h2, by omega, h4⟩
      by_cases hu : U Tr lab (a + d) ((arun Tr lab (a + d)).1 j)
      · obtain ⟨g, hg, hT, hug⟩ := step_down hcl hu
        have hlt : ((sub Tr v).filter
            (fun w => ∃ s, a ≤ s ∧ s ≤ a + d ∧ (arun Tr lab s).1 j = w)).card <
            ((sub Tr v).filter
              (fun w => ∃ s, a ≤ s ∧ s ≤ a + (d + 1) ∧ (arun Tr lab s).1 j = w)).card := by
          apply Finset.card_lt_card
          refine ⟨hmono, fun hsub => ?_⟩
          have hin : g :: (arun Tr lab (a + d)).1 j ∈ (sub Tr v).filter
              (fun w => ∃ s, a ≤ s ∧ s ≤ a + (d + 1) ∧ (arun Tr lab s).1 j = w) := by
            simp only [sub, Finset.mem_filter]
            exact ⟨⟨hT, hvp.trans (List.suffix_cons _ _)⟩, a + (d + 1), by omega, le_rfl, hg⟩
          obtain ⟨-, s, h1, h2, h3⟩ := Finset.mem_filter.1 (hsub hin)
          have := stays_until hcl (lab := lab) (j := j) (v := g :: (arun Tr lab (a + d)).1 j)
            (h3 ▸ List.suffix_refl _) h2 (fun r _ h5 => U_anti (by omega) hug)
          exact not_cons_suffix _ _ this
        rw [show a + (d + 1) = a + d + 1 by omega, hg, List.length_cons]
        rw [show a + (d + 1) = a + d + 1 by omega] at hlt
        omega
      · have hle := Finset.card_le_card hmono
        have hpos : 0 < ((arun Tr lab (a + d)).1 j).length := by
          have := hvp.length_le
          have := List.length_pos_iff.2 hne
          omega
        rw [show a + (d + 1) = a + d + 1 by omega, step_up hu, List.length_tail]
        rw [show a + (d + 1) = a + d + 1 by omega] at hle
        omega
  have h1 := Finset.card_filter_le (sub Tr v)
    (fun w => ∃ s, a ≤ s ∧ s ≤ a + d ∧ (arun Tr lab s).1 j = w)
  have h2 := (hs (a + d) (by omega) le_rfl).length_le
  omega

/-- The entry of a robot into the subtree in which it stands. -/
theorem entry_time (hcl : ∀ e v, e :: v ∈ Tr → v ∈ Tr) {v : List α} (hne : v ≠ []) {j : ι} (i : ℕ)
    (hv : v <:+ (arun Tr lab i).1 j) :
    ∃ a, a + 1 ≤ i ∧ (arun Tr lab (a + 1)).1 j = v ∧ U Tr lab a v ∧
      ∀ s, a + 1 ≤ s → s ≤ i → v <:+ (arun Tr lab s).1 j := by
  induction i with
  | zero => exact absurd (List.suffix_nil.1 hv) hne
  | succ i ih =>
    by_cases h : v <:+ (arun Tr lab i).1 j
    · obtain ⟨a, h1, h2, h3, h4⟩ := ih h
      refine ⟨a, by omega, h2, h3, fun s hs1 hs2 => ?_⟩
      rcases Nat.lt_or_ge i s with h5 | h5
      · obtain rfl : s = i + 1 := by omega
        exact hv
      · exact h4 s hs1 h5
    · obtain ⟨h1, h2, -⟩ := enters hcl h hv
      refine ⟨i, le_rfl, h1.symm, h2, fun s hs1 hs2 => ?_⟩
      obtain rfl : s = i + 1 := by omega
      exact hv

/-- The subtree of `v` holds a robot after step `i` or after step `i + 1`. -/
def Act (Tr : Finset (List α)) (lab : ι → ℕ) (v : List α) (i : ℕ) : Prop :=
  ∃ j, v <:+ (arun Tr lab i).1 j ∨ v <:+ (arun Tr lab (i + 1)).1 j

/-- **A subtree is inhabited for at most `4 |T_v|` steps** (after [Fraigniaud2006Collective],
Lemma 3.2): the first robot in it stays until it is finished, and nobody enters later. -/
theorem active_bound (h0 : [] ∈ Tr) (hcl : ∀ e v, e :: v ∈ Tr → v ∈ Tr) {v : List α}
    (hne : v ≠ []) (T : ℕ) :
    ((Finset.range T).filter (Act Tr lab v)).card ≤ 4 * (sub Tr v).card := by
  by_cases hex : ∃ i, ∃ j, v <:+ (arun Tr lab i).1 j
  · obtain ⟨j₀, hj₀⟩ := Nat.find_spec hex
    set i₀ := Nat.find hex
    have hmin : ∀ i j, v <:+ (arun Tr lab i).1 j → i₀ ≤ i := fun i j h => Nat.find_min' hex ⟨j, h⟩
    obtain ⟨a₀, h1, h2, -, -⟩ := entry_time hcl hne i₀ hj₀
    have ha₀ : i₀ = a₀ + 1 := by
      have := hmin (a₀ + 1) j₀ (h2 ▸ List.suffix_refl _)
      omega
    have hv₀ : (arun Tr lab i₀).1 j₀ = v := by rw [ha₀]; exact h2
    have hub : ∀ i j, v <:+ (arun Tr lab i).1 j → i + 4 ≤ i₀ + 4 * (sub Tr v).card := by
      intro i j h
      obtain ⟨a, g1, g2, g3, g4⟩ := entry_time hcl hne i h
      have hge := hmin (a + 1) j (g2 ▸ List.suffix_refl _)
      have b1 := stay_bound h0 hcl hne g2 (i - (a + 1)) (fun s hs1 hs2 => g4 s hs1 (by omega))
      have b2 := stay_bound h0 hcl hne hv₀ (a + 1 - i₀) (fun s hs1 hs2 =>
        stays_until hcl hj₀ hs1 (fun r _ hr => U_anti (by omega) g3))
      omega
    have hc := stay_bound h0 hcl hne hv₀ 0 (fun s hs1 hs2 => by
      obtain rfl : s = i₀ := by omega
      exact hj₀)
    have hsub : (Finset.range T).filter (Act Tr lab v) ⊆
        Finset.Ico (i₀ - 1) (i₀ + 4 * (sub Tr v).card - 3) := by
      intro i hi
      obtain ⟨-, j, h | h⟩ := Finset.mem_filter.1 hi
      · have := hmin i j h
        have := hub i j h
        rw [Finset.mem_Ico]; omega
      · have := hmin _ j h
        have := hub _ j h
        rw [Finset.mem_Ico]; omega
    refine (Finset.card_le_card hsub).trans ?_
    rw [Nat.card_Ico]; omega
  · rw [Finset.filter_false_of_mem]
    · simp
    · rintro i - ⟨j, h | h⟩
      · exact hex ⟨_, j, h⟩
      · exact hex ⟨_, j, h⟩

/-! ## The potential along the path to an unvisited node -/

/-- The active siblings of the nodes on the path to `z`, at step `i`. -/
noncomputable def sib (Tr : Finset (List α)) (lab : ι → ℕ) (i : ℕ) : List α → ℕ
  | [] => 0
  | e :: v => sib Tr lab i v +
      (((kids Tr v).erase e).filter (fun f => Act Tr lab (f :: v) i)).card

/-- The potential: the product of `1 +` the loads along the path to `z`. -/
noncomputable def pot (Tr : Finset (List α)) (lab : ι → ℕ) (i : ℕ) : List α → ℕ
  | [] => 1
  | e :: v => (inh Tr lab i (e :: v) + 1) * pot Tr lab i v

/-- The sizes of the subtrees hanging off the path to `z`. -/
noncomputable def off (Tr : Finset (List α)) : List α → ℕ
  | [] => 0
  | e :: v => off Tr v + ∑ f ∈ (kids Tr v).erase e, (sub Tr (f :: v)).card

/-- Every robot below `v` is, after the step, below the unfinished child `e`, or it is counted by an
active sibling of `e`; the balance bounds each of the counts. -/
theorem inh_parent_le (h0 : [] ∈ Tr) (hcl : ∀ e v, e :: v ∈ Tr → v ∈ Tr)
    (hlab : Function.Injective lab) {t : ℕ} {e : α} {v : List α} (he : e :: v ∈ Tr)
    (hu : U Tr lab t (e :: v)) :
    inh Tr lab t v + 1 ≤ 2 ^ (((kids Tr v).erase e).filter (fun f => Act Tr lab (f :: v) t)).card *
      (inh Tr lab (t + 1) (e :: v) + 1) := by
  set A := ((kids Tr v).erase e).filter (fun f => Act Tr lab (f :: v) t)
  set B : α → Finset ι := fun f => if U Tr lab t (f :: v) then
      Finset.univ.filter (fun j => f :: v <:+ (arun Tr lab (t + 1)).1 j)
    else Finset.univ.filter (fun j => f :: v <:+ (arun Tr lab t).1 j)
  have huv : U Tr lab t v := U_suffix (List.suffix_cons _ _) hu
  have hB : ∀ f ∈ A, (B f).card ≤ inh Tr lab (t + 1) (e :: v) + 1 := by
    intro f hf
    have hfT : f :: v ∈ Tr :=
      mem_kids.1 (Finset.mem_of_mem_erase (Finset.mem_filter.1 hf).1)
    by_cases huf : U Tr lab t (f :: v)
    · simp only [B, ite_eq_left huf]
      exact balance_step hcl hlab (balance hcl hlab v t) hfT he hu
    · simp only [B, ite_eq_right huf]
      have h1 := balance hcl hlab v t f e hfT he hu
      have h2 := inh_mono hcl hu
      exact h1.trans (by omega)
  have hcover : Finset.univ.filter (fun j => v <:+ (arun Tr lab t).1 j) ⊆
      Finset.univ.filter (fun j => e :: v <:+ (arun Tr lab (t + 1)).1 j) ∪ A.biUnion B := by
    intro j hj
    have hj' : v <:+ (arun Tr lab t).1 j := (Finset.mem_filter.1 hj).2
    -- the child of `v` that counts the robot
    have hf : ∃ f, f :: v ∈ Tr ∧ (f :: v <:+ (arun Tr lab t).1 j ∨
        (f :: v <:+ (arun Tr lab (t + 1)).1 j ∧ U Tr lab t (f :: v))) := by
      obtain ⟨l, hl⟩ := hj'
      rcases List.eq_nil_or_concat l with rfl | ⟨l', f, rfl⟩
      · rw [List.nil_append] at hl
        obtain ⟨g, hg, hT, hug⟩ := step_down hcl (lab := lab) (t := t) (j := j) (hl ▸ huv)
        rw [← hl] at hg hT hug
        exact ⟨g, hT, Or.inr ⟨hg ▸ List.suffix_refl _, hug⟩⟩
      · have hs : f :: v <:+ (arun Tr lab t).1 j := ⟨l', by rw [← hl]; simp⟩
        exact ⟨f, mem_of_suffix hcl hs (pos_mem h0 hcl t j), Or.inl hs⟩
    obtain ⟨f, hfT, hf⟩ := hf
    have hnext : U Tr lab t (f :: v) → f :: v <:+ (arun Tr lab (t + 1)).1 j := by
      intro huf
      rcases hf with h | h
      · exact stays hcl huf h
      · exact h.1
    rw [Finset.mem_union]
    by_cases hfe : f = e
    · subst hfe
      exact Or.inl (Finset.mem_filter.2 ⟨Finset.mem_univ _, hnext hu⟩)
    · refine Or.inr (Finset.mem_biUnion.2 ⟨f, ?_, ?_⟩)
      · refine Finset.mem_filter.2 ⟨Finset.mem_erase.2 ⟨hfe, mem_kids.2 hfT⟩, j, ?_⟩
        exact hf.imp id And.left
      · by_cases huf : U Tr lab t (f :: v)
        · simp only [B, ite_eq_left huf]
          exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hnext huf⟩
        · simp only [B, ite_eq_right huf]
          exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hf.resolve_right (fun h => huf h.2)⟩
  have h1 : inh Tr lab t v ≤ inh Tr lab (t + 1) (e :: v) +
      A.card * (inh Tr lab (t + 1) (e :: v) + 1) :=
    (Finset.card_le_card hcover).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_left (Finset.card_biUnion_le_card_mul _ _ _ hB) _))
  have h2 : A.card + 1 ≤ 2 ^ A.card := Nat.lt_two_pow_self
  calc inh Tr lab t v + 1 ≤ (A.card + 1) * (inh Tr lab (t + 1) (e :: v) + 1) := by linarith
    _ ≤ _ := Nat.mul_le_mul_right _ h2

/-- One step multiplies the potential by `k + 1`, up to the factor `2 ^ sib` and the load of `z`. -/
theorem pot_step (h0 : [] ∈ Tr) (hcl : ∀ e v, e :: v ∈ Tr → v ∈ Tr)
    (hlab : Function.Injective lab) {t : ℕ} (z : List α) (hz : z ∈ Tr) (hu : U Tr lab t z) :
    pot Tr lab t z * (Fintype.card ι + 1) ≤
      2 ^ sib Tr lab t z * pot Tr lab (t + 1) z * (inh Tr lab t z + 1) := by
  induction z with
  | nil => simp [pot, sib, inh]
  | cons e v ih =>
    have h1 := ih (hcl _ _ hz) (U_suffix (List.suffix_cons _ _) hu)
    have h2 := inh_parent_le h0 hcl hlab hz hu
    simp only [pot, sib, pow_add]
    set k := Fintype.card ι
    set x := inh Tr lab t (e :: v)
    set y := inh Tr lab (t + 1) (e :: v)
    set S := (((kids Tr v).erase e).filter (fun f => Act Tr lab (f :: v) t)).card
    calc (x + 1) * pot Tr lab t v * (k + 1) = (x + 1) * (pot Tr lab t v * (k + 1)) := by ring
      _ ≤ (x + 1) * (2 ^ sib Tr lab t v * pot Tr lab (t + 1) v * (2 ^ S * (y + 1))) :=
          Nat.mul_le_mul_left _ (h1.trans (Nat.mul_le_mul_left _ h2))
      _ = _ := by ring

/-- The potential is at least one. -/
theorem pot_pos (t : ℕ) (z : List α) : 1 ≤ pot Tr lab t z := by
  induction z with
  | nil => exact le_rfl
  | cons e v ih => exact Nat.mul_pos (Nat.succ_pos _) ih

/-- The potential is at most `(k + 1) ^ |z|`. -/
theorem pot_le (t : ℕ) (z : List α) : pot Tr lab t z ≤ (Fintype.card ι + 1) ^ z.length := by
  induction z with
  | nil => exact le_rfl
  | cons e v ih =>
    rw [List.length_cons, pow_succ, mul_comm ((Fintype.card ι + 1) ^ v.length)]
    exact Nat.mul_le_mul (Nat.succ_le_succ (Finset.card_le_univ _)) ih

/-- The active siblings along the path to `z`, summed over the steps, cost at most `4 off`. -/
theorem sum_sib (h0 : [] ∈ Tr) (hcl : ∀ e v, e :: v ∈ Tr → v ∈ Tr) (T : ℕ) (z : List α) :
    ∑ i ∈ Finset.range T, sib Tr lab i z ≤ 4 * off Tr z := by
  induction z with
  | nil => simp [sib, off]
  | cons e v ih =>
    simp only [sib, off, Finset.sum_add_distrib, mul_add]
    refine Nat.add_le_add ih ?_
    simp only [Finset.card_filter]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun f _ => ?_
    rw [← Finset.card_filter]
    exact active_bound h0 hcl (List.cons_ne_nil _ _) T

/-- The subtrees hanging off the path to `z` are disjoint. -/
theorem off_le (hcl : ∀ e v, e :: v ∈ Tr → v ∈ Tr) (z : List α) (hz : z ∈ Tr) :
    off Tr z + (sub Tr z).card ≤ Tr.card := by
  induction z with
  | nil => simp [off, sub]
  | cons e v ih =>
    have h1 := ih (hcl _ _ hz)
    have h2 : ∑ f ∈ kids Tr v, (sub Tr (f :: v)).card ≤ (sub Tr v).card := by
      rw [← Finset.card_biUnion]
      · apply Finset.card_le_card
        intro w hw
        obtain ⟨f, -, hf⟩ := Finset.mem_biUnion.1 hw
        rw [sub, Finset.mem_filter] at hf ⊢
        exact ⟨hf.1, (List.suffix_cons _ _).trans hf.2⟩
      · intro f _ g _ hfg
        rw [Function.onFun, Finset.disjoint_left]
        intro w hw1 hw2
        have s1 := (Finset.mem_filter.1 hw1).2
        have s2 := (Finset.mem_filter.1 hw2).2
        have := (List.suffix_of_suffix_length_le s1 s2 (by simp)).eq_of_length (by simp)
        exact hfg (List.cons.inj this).1
    have h3 := Finset.sum_erase_add (kids Tr v) (fun f => (sub Tr (f :: v)).card) (mem_kids.2 hz)
    simp only [off]
    omega

/-- **The potential argument**: as long as `z` is not visited, every step multiplies the potential
by `k + 1`, up to a factor `2` for every active sibling. -/
theorem unvisited_pow (h0 : [] ∈ Tr) (hcl : ∀ e v, e :: v ∈ Tr → v ∈ Tr)
    (hlab : Function.Injective lab) (z : List α) (hz : z ∈ Tr) (T : ℕ)
    (hun : ∀ i < T, ∀ j, (arun Tr lab i).1 j ≠ z) :
    (Fintype.card ι + 1) ^ T ≤ 2 ^ (4 * Tr.card) * (Fintype.card ι + 1) ^ z.length := by
  have hU : ∀ i < T, U Tr lab i z := fun i hi => ⟨z, hz, fun h => by
    obtain ⟨s, hs, j, hj⟩ := (mem_seen i z).1 h
    exact hun s (by omega) j hj, List.suffix_refl z⟩
  have hzero : ∀ i < T, inh Tr lab i z = 0 := by
    intro i hi
    rw [inh, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro j - hj
    by_cases hne : z = []
    · subst hne
      exact hun 0 (by omega) j rfl
    · obtain ⟨a, h1, h2, -⟩ := entry_time hcl hne i hj
      exact hun _ (by omega) j h2
  have key : ∀ t ≤ T, (Fintype.card ι + 1) ^ t ≤
      2 ^ (∑ i ∈ Finset.range t, sib Tr lab i z) * pot Tr lab t z := by
    intro t
    induction t with
    | zero => intro _; simpa using pot_pos 0 z
    | succ t ih =>
      intro ht
      have h1 := pot_step h0 hcl hlab z hz (hU t (by omega))
      rw [hzero t (by omega), Nat.zero_add, Nat.mul_one] at h1
      rw [pow_succ, Finset.sum_range_succ, pow_add]
      calc _ ≤ (2 ^ (∑ i ∈ Finset.range t, sib Tr lab i z) * pot Tr lab t z) *
            (Fintype.card ι + 1) := Nat.mul_le_mul_right _ (ih (by omega))
        _ = 2 ^ (∑ i ∈ Finset.range t, sib Tr lab i z) *
            (pot Tr lab t z * (Fintype.card ι + 1)) := by ring
        _ ≤ 2 ^ (∑ i ∈ Finset.range t, sib Tr lab i z) *
            (2 ^ sib Tr lab t z * pot Tr lab (t + 1) z) := Nat.mul_le_mul_left _ h1
        _ = _ := by ring
  refine (key T le_rfl).trans (Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) ?_) (pot_le T z))
  have h1 := sum_sib (lab := lab) h0 hcl T z
  have h2 := off_le hcl z hz
  omega

/-- **`O(D + n / log k)` steps** ([Fraigniaud2006Collective], Lemma 3.3) on an address tree: with
`2 ^ K ≤ k + 1`, a node of depth `|z|` is visited within `|z| + 4 n / K` steps. -/
theorem visited_by (h0 : [] ∈ Tr) (hcl : ∀ e v, e :: v ∈ Tr → v ∈ Tr)
    (hlab : Function.Injective lab) (z : List α) (hz : z ∈ Tr) (K : ℕ) (hK : 1 ≤ K)
    (hk : 2 ^ K ≤ Fintype.card ι + 1) :
    ∃ i ≤ z.length + 4 * Tr.card / K, ∃ j, (arun Tr lab i).1 j = z := by
  by_contra hcon
  push Not at hcon
  set d := 4 * Tr.card / K + 1
  have h1 := unvisited_pow h0 hcl hlab z hz (d + z.length)
    (fun i hi => hcon i (by omega))
  rw [pow_add] at h1
  have h2 : (Fintype.card ι + 1) ^ d ≤ 2 ^ (4 * Tr.card) :=
    Nat.le_of_mul_le_mul_right h1 (Nat.pow_pos (Nat.succ_pos _))
  have h3 : 2 ^ (K * d) ≤ 2 ^ (4 * Tr.card) := by
    rw [pow_mul]; exact (Nat.pow_le_pow_left hk d).trans h2
  have h4 : K * d ≤ 4 * Tr.card := (Nat.pow_le_pow_iff_right (by norm_num)).1 h3
  have h5 := Nat.lt_mul_div_succ (4 * Tr.card) hK
  exact absurd h4 (not_le.2 h5)

end Abstract

/-! ## The address tree of an instance -/

section Address

open MobilityMatters.Assemble.GraphAgents

/-- The address of a node, by recursion on its depth: the letters (port at the parent, port back to
the parent) of the path from the root, the last edge first. -/
noncomputable def adr (w : GraphAgentInstance) (root : Fin w.n) : ℕ → Fin w.n → List (ℕ × ℕ)
  | 0, _ => []
  | m + 1, v =>
    open scoped Classical in
    if h : ∃ p : Fin w.D, p.val < w.G.degree v ∧
        w.H.dist root (w.G.nbr v p) + 1 = w.H.dist root v then
      ((w.G.rev v h.choose).val, h.choose.val) :: adr w root m (w.G.nbr v h.choose)
    else []

/-- The address of `v` in the tree rooted at `root`. -/
noncomputable def addr (w : GraphAgentInstance) (root v : Fin w.n) : List (ℕ × ℕ) :=
  adr w root (w.H.dist root v) v

variable {w : GraphAgentInstance} (ht : w.H.IsTree) (root : Fin w.n)

/-- The root has the empty address. -/
theorem addr_root : addr w root root = [] := by
  unfold addr; rw [SimpleGraph.dist_self]; rfl

include ht in
/-- The address of the child through port `p` adds the letter of `p`. -/
theorem addr_child {v : Fin w.n} {p : Fin w.D} (hp : p.val < w.G.degree v)
    (hd : w.H.dist root (w.G.nbr v p) = w.H.dist root v + 1) :
    addr w root (w.G.nbr v p) = (p.val, (w.G.rev v p).val) :: addr w root v := by
  have hrv := w.G.rev_valid v p hp
  have hrs := w.G.rev_spec v p hp
  have hex : ∃ q : Fin w.D, q.val < w.G.degree (w.G.nbr v p) ∧
      w.H.dist root (w.G.nbr (w.G.nbr v p) q) + 1 = w.H.dist root (w.G.nbr v p) :=
    ⟨w.G.rev v p, hrv, by rw [hrs, hd]⟩
  have hq : hex.choose = w.G.rev v p :=
    upPort_unique w ht root _ _ _ hex.choose_spec.1 hrv hex.choose_spec.2 (by rw [hrs, hd])
  unfold addr
  rw [hd]
  simp only [adr]
  rw [dite_eq_left hex, hq, hrs, rev_rev w v p hp]

include ht in
/-- Every node is the root or a child. -/
theorem root_or_child (v : Fin w.n) : v = root ∨ ∃ (x : Fin w.n) (p : Fin w.D),
    p.val < w.G.degree x ∧ v = w.G.nbr x p ∧ w.H.dist root v = w.H.dist root x + 1 := by
  by_cases hv : v = root
  · exact Or.inl hv
  · obtain ⟨q, hq, hd⟩ := exists_upPort w ht root v hv
    exact Or.inr ⟨w.G.nbr v q, w.G.rev v q, w.G.rev_valid v q hq, (w.G.rev_spec v q hq).symm,
      hd.symm⟩

include ht in
/-- The length of an address is the depth of the node. -/
theorem addr_length (v : Fin w.n) : (addr w root v).length = w.H.dist root v := by
  generalize hm : w.H.dist root v = m
  induction m generalizing v with
  | zero => rw [(dist_eq_zero_iff w ht root v).1 hm, addr_root]; rfl
  | succ m ih =>
    rcases root_or_child ht root v with rfl | ⟨x, p, hp, rfl, hd⟩
    · rw [SimpleGraph.dist_self] at hm; omega
    · rw [addr_child ht root hp hd, List.length_cons, ih x (by omega)]

include ht in
/-- Different nodes have different addresses. -/
theorem addr_inj : Function.Injective (addr w root) := by
  intro u v h
  generalize hm : w.H.dist root u = m
  induction m generalizing u v with
  | zero =>
    have h1 := addr_length ht root u
    have h2 := addr_length ht root v
    rw [h, h2, hm] at h1
    rw [(dist_eq_zero_iff w ht root u).1 hm, (dist_eq_zero_iff w ht root v).1 h1]
  | succ m ih =>
    have hl : w.H.dist root v = m + 1 := by
      rw [← addr_length ht root v, ← h, addr_length ht root u, hm]
    rcases root_or_child ht root u with rfl | ⟨x, p, hp, rfl, hd⟩
    · rw [SimpleGraph.dist_self] at hm; omega
    · rcases root_or_child ht root v with rfl | ⟨y, q, hq, rfl, hd'⟩
      · rw [SimpleGraph.dist_self] at hl; omega
      · rw [addr_child ht root hp hd, addr_child ht root hq hd'] at h
        obtain ⟨h1, h2⟩ := List.cons.inj h
        obtain rfl := ih h2 (by omega)
        obtain rfl : p = q := Fin.ext (Prod.mk.inj h1).1
        rfl

/-- The address tree of the instance. -/
noncomputable def trOf (w : GraphAgentInstance) (root : Fin w.n) : Finset (List (ℕ × ℕ)) :=
  open scoped Classical in Finset.univ.image (addr w root)

/-- The members of the address tree are the addresses of the nodes. -/
theorem mem_trOf {a : List (ℕ × ℕ)} : a ∈ trOf w root ↔ ∃ v, addr w root v = a := by
  simp [trOf]

/-- The address tree holds the root. -/
theorem trOf_nil : [] ∈ trOf w root := (mem_trOf root).2 ⟨root, addr_root root⟩

/-- The address tree has at most `n` members. -/
theorem trOf_card : (trOf w root).card ≤ w.n := by
  classical
  unfold trOf
  refine Finset.card_image_le.trans ?_
  simp

include ht in
/-- A letter `e` below the address of `v` is a child port of `v` with its arrival port. -/
theorem cons_mem_trOf {v : Fin w.n} {e : ℕ × ℕ} : e :: addr w root v ∈ trOf w root ↔
    ∃ p : Fin w.D, p.val < w.G.degree v ∧ w.H.dist root (w.G.nbr v p) = w.H.dist root v + 1 ∧
      e = (p.val, (w.G.rev v p).val) := by
  rw [mem_trOf]
  constructor
  · rintro ⟨u, hu⟩
    rcases root_or_child ht root u with rfl | ⟨x, p, hp, rfl, hd⟩
    · rw [addr_root] at hu; exact absurd hu (by simp)
    · rw [addr_child ht root hp hd] at hu
      obtain ⟨h1, h2⟩ := List.cons.inj hu
      obtain rfl := addr_inj ht root h2
      exact ⟨p, hp, hd, h1.symm⟩
  · rintro ⟨p, hp, hd, rfl⟩
    exact ⟨_, addr_child ht root hp hd⟩

include ht in
/-- The address tree holds the parent of each of its members. -/
theorem trOf_closed (e : ℕ × ℕ) (a : List (ℕ × ℕ)) (h : e :: a ∈ trOf w root) :
    a ∈ trOf w root := by
  obtain ⟨u, hu⟩ := (mem_trOf root).1 h
  rcases root_or_child ht root u with rfl | ⟨x, p, hp, rfl, hd⟩
  · rw [addr_root] at hu; exact absurd hu (by simp)
  · rw [addr_child ht root hp hd] at hu
    exact (mem_trOf root).2 ⟨x, (List.cons.inj hu).2⟩

/-- The child letters a robot reads at a node: the ports of the node with their arrival ports,
without the port back to the parent (the second component of the last letter of the address). -/
noncomputable def obs (deg : ℕ) (arr : ℕ → ℕ) (a : List (ℕ × ℕ)) : Finset (ℕ × ℕ) :=
  open scoped Classical in
  ((Finset.range deg).image (fun q => (q, arr q))).filter (fun e => ∀ h ∈ a.head?, e.1 ≠ h.2)

include ht in
/-- The letters read at the node `v` are the child letters of its address. -/
theorem obs_eq (v : Fin w.n) (arr : ℕ → ℕ)
    (harr : ∀ q : Fin w.D, q.val < w.G.degree v → arr q.val = (w.G.rev v q).val) :
    obs (w.G.degree v) arr (addr w root v) = kids (trOf w root) (addr w root v) := by
  classical
  ext e
  rw [mem_kids, cons_mem_trOf ht root]
  unfold obs
  simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨⟨q, hq, rfl⟩, hne⟩
    have hqD : q < w.D := hq.trans_le (w.G.degree_le v)
    refine ⟨⟨q, hqD⟩, hq, ?_, by rw [← harr ⟨q, hqD⟩ hq]⟩
    rcases adj_dist w ht root _ _ (adj_nbr w v ⟨q, hqD⟩ hq) with h | h
    · exact h
    · exfalso
      rcases root_or_child ht root v with rfl | ⟨x, p, hp, rfl, hd⟩
      · rw [SimpleGraph.dist_self] at h; omega
      · rw [addr_child ht root hp hd] at hne
        have hrs := w.G.rev_spec x p hp
        have := upPort_unique w ht root _ ⟨q, hqD⟩ (w.G.rev x p) hq (w.G.rev_valid x p hp) h.symm
          (by rw [hrs, hd])
        exact hne _ rfl (congrArg Fin.val this)
  · rintro ⟨p, hp, hd, rfl⟩
    refine ⟨⟨p.val, hp, by rw [harr p hp]⟩, ?_⟩
    rcases root_or_child ht root v with rfl | ⟨x, q, hq, rfl, hd'⟩
    · rw [addr_root]; simp
    · rw [addr_child ht root hq hd']
      intro h hh
      obtain rfl : (q.val, (w.G.rev x q).val) = h := by simpa using hh
      intro heq
      have : p = w.G.rev x q := Fin.ext heq
      rw [this, w.G.rev_spec x q hq] at hd
      omega

end Address

/-! ## The program -/

section Program

open scoped Classical
open MobilityMatters.Common MobilityMatters.Graphs.AgentsRound MobilityMatters.Assemble.GraphAgents

/-- The value of a label (labels are `some l` under unique identifiers). -/
def labelNat (o : Option ℕ) : ℕ := o.getD 0

/-- An address. -/
abbrev Ad := List (ℕ × ℕ)

/-- What a robot keeps in its light: the visited addresses, the known addresses, its own address and
the child letters of its node. -/
abbrev Know := Finset Ad × Finset Ad × Ad × Finset (ℕ × ℕ)

/-- The content of a register. -/
def dec (m : ℕ) : Know := (Denumerable.eqv Know).symm m

/-- The register of a content. -/
def enc (r : Know) : ℕ := Denumerable.eqv Know r

/-- Decoding a register gives back its content. -/
theorem dec_enc (r : Know) : dec (enc r) = r :=
  (Denumerable.eqv Know).symm_apply_apply r

/-- The visited addresses after the exchange of the lights `all`. -/
noncomputable def newVis (V : Finset Ad) (all : Multiset (ℕ × Know)) : Finset Ad :=
  V ∪ all.toFinset.image (fun x => x.2.2.2.1)

/-- The known addresses after the exchange. -/
noncomputable def newKn (K : Finset Ad) (all : Multiset (ℕ × Know)) : Finset Ad :=
  K ∪ all.toFinset.biUnion (fun x => x.2.2.2.2.image (fun e => e :: x.2.2.2.1))

/-- A known address below `v` is not visited: the subtree of `v` is unfinished, as far as the robots
know. -/
def openBelow (K V : Finset Ad) (v : Ad) : Prop := ∃ b ∈ K, b ∉ V ∧ v <:+ b

/-- The next address of a robot with label `l` and light `r`, from all the lights `all`. -/
noncomputable def nextAd (l : ℕ) (r : Know) (all : Multiset (ℕ × Know)) : Ad :=
  mvTo (openBelow (newKn r.2.1 all) (newVis r.1 all)) r.2.2.2
    (fun e => (all.filter (fun x => e :: r.2.2.1 <:+ x.2.2.2.1)).card)
    (all.filter (fun x => x.2.2.2.1 = r.2.2.1 ∧ x.1 < l)).card r.2.2.1

/-- The port a robot leaves by: down through the first letter of the new address, or up through the
port back to the parent. -/
noncomputable def nextPort (l : ℕ) (r : Know) (all : Multiset (ℕ × Know)) : Option ℕ :=
  if openBelow (newKn r.2.1 all) (newVis r.1 all) r.2.2.1 then
    (nextAd l r all).head?.map Prod.fst
  else r.2.2.1.head?.map Prod.snd

/-- All the lights of a global view, the own one included. -/
noncomputable def allOf (D : ℕ) (v : GraphUniformView (GraphAgentMem 1 D (RegType true)) (Fin D) ℕ ℕ) :
    Multiset (ℕ × Know) :=
  (v.own ::ₘ v.others).map (fun m => (labelNat m.label, dec m.reg))

/-- **Collective exploration** ([Fraigniaud2006Collective], §3.2) with two rounds per step.
State `0`: stay, and write the child letters of the node into the light.  State `1`: from all the
lights, update the visited and the known addresses, and move by the rule `mvTo`. -/
noncomputable def cte : GraphUniformProgram where
  states := 2
  hstates := by decide
  dataStates := 1
  hdata := le_rfl
  usesReg := true
  init := 0
  initLight := fun _ => ⟨⟨none, 0⟩, none, enc (∅, {[]}, [], ∅)⟩
  compute := fun D s v =>
    let r := dec v.own.reg
    if s.val = 0 then
      (1, ⟨⟨none, 0⟩, v.own.label, enc (r.1, r.2.1, r.2.2.1,
        obs v.degree (fun q => if h : q < D then (v.arrival ⟨q, h⟩).val else 0) r.2.2.1)⟩, .stay)
    else
      (0, ⟨⟨none, 0⟩, v.own.label, enc (newVis r.1 (allOf D v), newKn r.2.1 (allOf D v),
        nextAd (labelNat v.own.label) r (allOf D v), ∅)⟩,
        toAct D (nextPort (labelNat v.own.label) r (allOf D v)))
  output := fun _ => ⟨fun _ _ => ⟨none, none, none, none⟩⟩

/-! ### The program computes the strategy -/

/-- The known addresses when `V` is visited: the root and the children of the visited nodes. -/
noncomputable def kn (Tr V : Finset Ad) : Finset Ad := Tr.filter (fun a => a = [] ∨ a.tail ∈ V)

/-- The move rule depends on the predicate `un` only at the node and its child letters. -/
theorem mvTo_congr {un un' : Ad → Prop} {ch : Finset (ℕ × ℕ)} {cnt : ℕ × ℕ → ℕ} {rk : ℕ} {a : Ad}
    (h1 : un a ↔ un' a) (h2 : ∀ e ∈ ch, un (e :: a) ↔ un' (e :: a)) :
    mvTo un ch cnt rk a = mvTo un' ch cnt rk a := by
  unfold mvTo
  rw [Finset.filter_congr h2]
  by_cases h : un a
  · rw [ite_eq_left h, ite_eq_left (h1.1 h)]
  · rw [ite_eq_right h, ite_eq_right (fun h' => h (h1.2 h'))]

/-- The known addresses decide whether a subtree is unfinished. -/
theorem openBelow_iff {Tr V : Finset Ad} (hcl : ∀ e v, e :: v ∈ Tr → v ∈ Tr) {v : Ad}
    (hv : v ∈ V ∨ v.tail ∈ V) :
    openBelow (kn Tr V) V v ↔ Un Tr V v := by
  constructor
  · rintro ⟨b, hb, hn, hs⟩
    exact ⟨b, (Finset.mem_filter.1 hb).1, hn, hs⟩
  · rintro ⟨w, hw, hn, hs⟩
    have key : ∀ w : Ad, (∀ u, u <:+ w → u ∈ Tr) → w ∉ V → v <:+ w →
        openBelow (kn Tr V) V v := by
      intro w
      induction w with
      | nil =>
        intro hT hn hs
        exact ⟨[], Finset.mem_filter.2 ⟨hT _ (List.suffix_refl _), Or.inl rfl⟩, hn, hs⟩
      | cons e w ih =>
        intro hT hn hs
        by_cases hwV : w ∈ V
        · exact ⟨e :: w, Finset.mem_filter.2 ⟨hT _ (List.suffix_refl _), Or.inr hwV⟩, hn, hs⟩
        · rcases List.suffix_cons_iff.1 hs with rfl | hs'
          · exact absurd hv (not_or.2 ⟨hn, hwV⟩)
          · exact ih (fun u hu => hT u (hu.trans (List.suffix_cons _ _))) hwV hs'
    exact key w (fun u hu => mem_of_suffix hcl hu hw) hn hs

variable {ι : Type} [Fintype ι]

/-- After the exchange the visited addresses are those of `seen`. -/
theorem newVis_eq (lb : ι → ℕ) (c : (ι → Ad) × Finset Ad) (K : Finset Ad)
    (C : ι → Finset (ℕ × ℕ)) :
    newVis c.2 (Finset.univ.val.map fun j => (lb j, (c.2, K, c.1 j, C j))) = seen c := by
  ext a
  simp [newVis, seen]

/-- After the exchange the known addresses are those of the new visited set. -/
theorem newKn_eq {Tr : Finset Ad} (lb : ι → ℕ) (c : (ι → Ad) × Finset Ad) :
    newKn (kn Tr c.2) (Finset.univ.val.map fun j => (lb j, (c.2, kn Tr c.2, c.1 j, kids Tr (c.1 j))))
      = kn Tr (seen c) := by
  ext b
  simp only [newKn, seen, kn, Finset.mem_union, Finset.mem_filter, Finset.mem_biUnion,
    Multiset.mem_toFinset, Multiset.mem_map, Finset.mem_val, Finset.mem_univ, true_and,
    Finset.mem_image, exists_exists_eq_and, mem_kids]
  constructor
  · rintro (⟨h1, h2 | h2⟩ | ⟨j, e, he, rfl⟩)
    · exact ⟨h1, Or.inl h2⟩
    · exact ⟨h1, Or.inr (Or.inl h2)⟩
    · exact ⟨he, Or.inr (Or.inr ⟨j, rfl⟩)⟩
  · rintro ⟨h1, h2 | h2 | ⟨j, hj⟩⟩
    · exact Or.inl ⟨h1, Or.inl h2⟩
    · exact Or.inl ⟨h1, Or.inr h2⟩
    · cases b with
      | nil => exact Or.inl ⟨h1, Or.inl rfl⟩
      | cons e b =>
        have hj' : c.1 j = b := hj
        subst hj'
        exact Or.inr ⟨j, e, h1, rfl⟩

/-- At the node of a robot, the known addresses decide whether the subtree is unfinished. -/
theorem open_pos_iff {Tr : Finset Ad} (hcl : ∀ e v, e :: v ∈ Tr → v ∈ Tr)
    (c : (ι → Ad) × Finset Ad) (i : ι) :
    openBelow (kn Tr (seen c)) (seen c) (c.1 i) ↔ Un Tr (seen c) (c.1 i) :=
  openBelow_iff hcl (Or.inl (mem_seen_pos c i))

/-- **The robots compute the strategy**: from all the lights, the next address is the one of
`stp`. -/
theorem nextAd_eq {Tr : Finset Ad} (hcl : ∀ e v, e :: v ∈ Tr → v ∈ Tr) (lb : ι → ℕ)
    (c : (ι → Ad) × Finset Ad) (i : ι) :
    nextAd (lb i) (c.2, kn Tr c.2, c.1 i, kids Tr (c.1 i))
      (Finset.univ.val.map fun j => (lb j, (c.2, kn Tr c.2, c.1 j, kids Tr (c.1 j)))) =
      (stp Tr lb c).1 i := by
  unfold nextAd
  simp only
  rw [newVis_eq, newKn_eq]
  rw [mvTo_congr (open_pos_iff hcl c i) (fun e _ => openBelow_iff hcl (Or.inr (mem_seen_pos c i)))]
  unfold stp
  simp only
  congr 1
  · funext e
    rw [Multiset.filter_map, Multiset.card_map, Finset.card_def, Finset.filter_val]
    congr!
  · rw [Multiset.filter_map, Multiset.card_map, Finset.card_def, Finset.filter_val]
    congr!

/-! ### The moves on the graph -/

/-- The node a robot at `x` reaches with an action. -/
abbrev land (w : GraphAgentInstance) (x : Fin w.n) : AgentAct (Fin w.D) → Fin w.n :=
  MobilityMatters.Survey.CollaborativeExploration.PortTree.mvNode w x

/-- Leaving by a valid port reaches the neighbour of the port. -/
theorem land_valid (w : GraphAgentInstance) (x : Fin w.n) (q : Fin w.D)
    (hq : q.val < w.G.degree x) : land w x (toAct w.D (some q.val)) = w.G.nbr x q := by
  simp [toAct, land, MobilityMatters.Survey.CollaborativeExploration.PortTree.mvNode, hq]

/-- Leaving by the first component of a child letter reaches the child. -/
theorem land_down {w : GraphAgentInstance} (ht : w.H.IsTree) (root x : Fin w.n) {g : ℕ × ℕ}
    (hg : g :: addr w root x ∈ trOf w root) :
    addr w root (land w x (toAct w.D (some g.1))) = g :: addr w root x := by
  obtain ⟨p, hp, hd, rfl⟩ := (cons_mem_trOf ht root).1 hg
  rw [land_valid w x p hp, addr_child ht root hp hd]

/-- Leaving by the second component of the last letter reaches the parent; the root stays. -/
theorem land_up {w : GraphAgentInstance} (ht : w.H.IsTree) (root x : Fin w.n) :
    addr w root (land w x (toAct w.D ((addr w root x).head?.map Prod.snd))) =
      (addr w root x).tail := by
  rcases root_or_child ht root x with rfl | ⟨y, p, hp, rfl, hd⟩
  · rw [addr_root]; exact addr_root _
  · rw [addr_child ht root hp hd]
    show addr w root (land w _ (toAct w.D (some (w.G.rev y p).val))) = addr w root y
    rw [land_valid w _ _ (w.G.rev_valid y p hp), w.G.rev_spec y p hp]

/-- The port the program computes leads to the node of the next step of the strategy. -/
theorem land_next {w : GraphAgentInstance} (ht : w.H.IsTree) (root x : Fin w.n) (lb : ι → ℕ)
    (t : ℕ) (i : ι) (hx : addr w root x = (arun (trOf w root) lb t).1 i) :
    addr w root (land w x (toAct w.D (nextPort (lb i)
      ((arun (trOf w root) lb t).2, kn (trOf w root) (arun (trOf w root) lb t).2,
        (arun (trOf w root) lb t).1 i, kids (trOf w root) ((arun (trOf w root) lb t).1 i))
      (Finset.univ.val.map fun j => (lb j, ((arun (trOf w root) lb t).2,
        kn (trOf w root) (arun (trOf w root) lb t).2, (arun (trOf w root) lb t).1 j,
        kids (trOf w root) ((arun (trOf w root) lb t).1 j))))))) =
      (arun (trOf w root) lb (t + 1)).1 i := by
  have hcl := trOf_closed ht root
  unfold nextPort
  rw [nextAd_eq hcl]
  simp only
  rw [newVis_eq, newKn_eq]
  by_cases h : U (trOf w root) lb t ((arun (trOf w root) lb t).1 i)
  · rw [ite_eq_left ((open_pos_iff hcl _ i).2 h)]
    obtain ⟨g, hg, hT, -⟩ := step_down hcl h
    have hg' : (stp (trOf w root) lb (arun (trOf w root) lb t)).1 i =
      g :: (arun (trOf w root) lb t).1 i := hg
    rw [hg, hg', ← hx]
    rw [← hx] at hT
    exact land_down ht root x hT
  · rw [ite_eq_right (fun h' => h ((open_pos_iff hcl _ i).1 h')), step_up h, ← hx]
    exact land_up ht root x

/-! ### The engine run -/

/-- The output of `cte` in state `0`. -/
theorem cte_zero (D : ℕ) (s : Fin cte.states) (hs : s.val = 0)
    (v : GraphUniformView (GraphAgentMem 1 D (RegType true)) (Fin D) ℕ ℕ) :
    Fin.val (cte.compute D s v).1 = 1 ∧
      (cte.compute D s v).2.1.reg = enc ((dec v.own.reg).1, (dec v.own.reg).2.1,
        (dec v.own.reg).2.2.1, obs v.degree
          (fun q => if h : q < D then (v.arrival ⟨q, h⟩).val else 0) (dec v.own.reg).2.2.1) ∧
      (cte.compute D s v).2.2 = .stay := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [cte, hs]

/-- The output of `cte` in state `1`. -/
theorem cte_one (D : ℕ) (s : Fin cte.states) (hs : s.val ≠ 0)
    (v : GraphUniformView (GraphAgentMem 1 D (RegType true)) (Fin D) ℕ ℕ) :
    Fin.val (cte.compute D s v).1 = 0 ∧
      (cte.compute D s v).2.1.reg = enc (newVis (dec v.own.reg).1 (allOf D v),
        newKn (dec v.own.reg).2.1 (allOf D v),
        nextAd (labelNat v.own.label) (dec v.own.reg) (allOf D v), ∅) ∧
      (cte.compute D s v).2.2 =
        toAct D (nextPort (labelNat v.own.label) (dec v.own.reg) (allOf D v)) := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [cte, hs]

/-- The light of robot `a` in round `t`. -/
def lightAt (w : GraphAgentInstance)
    (e : RelaxedExecution (graphAgentSystem w (cte.runProgram w.team))
      ((cte.runProgram w.team).toAlgorithm w))
    (t : ℕ) (a : Fin (cte.runProgram w.team).agents) : GraphAgentMem 1 w.D (RegType true) :=
  (e.conf t a).1.2

/-- The uniform global view of robot `i` in round `t`. -/
noncomputable def viewAt (w : GraphAgentInstance)
    (e : RelaxedExecution (graphAgentSystem w (cte.runProgram w.team))
      ((cte.runProgram w.team).toAlgorithm w))
    (t : ℕ) (i : Fin (cte.runProgram w.team).agents) :
    GraphUniformView (GraphAgentMem 1 w.D (RegType true)) (Fin w.D) ℕ ℕ :=
  collapseView ((graphAgentSystemG true w (cte.runProgram w.team)).look (e.adv t)
    (fun j => (e.conf t j).1) i)

/-- The move of the global system is `land`. -/
theorem move_land (w : GraphAgentInstance) (p : GraphAgentProgram)
    (env : (graphAgentSystemG true w p).Adv)
    (c : Fin p.agents → (graphAgentSystemG true w p).Pos × (graphAgentSystemG true w p).Light)
    (i : Fin p.agents) (act : AgentAct (Fin w.D)) :
    (graphAgentSystemG true w p).move env c i act = land w (c i).1 act := by
  cases act <;> rfl

/-- One round of an active robot that follows the global step. -/
theorem engine_step (w : GraphAgentInstance)
    (e : RelaxedExecution (graphAgentSystem w (cte.runProgram w.team))
      ((cte.runProgram w.team).toAlgorithm w))
    (t : ℕ) (i : Fin (cte.runProgram w.team).agents) (hf : (e.viewAs true).FollowsStep t i)
    (ha : i ∈ e.sched t) :
    (e.conf (t + 1) i).1.1 =
        land w (e.conf t i).1.1 (cte.compute w.D (e.conf t i).2 (viewAt w e t i)).2.2 ∧
      (e.conf (t + 1) i).1.2.reg = (cte.compute w.D (e.conf t i).2 (viewAt w e t i)).2.1.reg ∧
      (e.conf (t + 1) i).1.2.label = (e.conf t i).1.2.label ∧
      (e.conf (t + 1) i).2 = (cte.compute w.D (e.conf t i).2 (viewAt w e t i)).1 := by
  have hf' : e.conf (t + 1) i = Common.step (graphAgentSystemG true w (cte.runProgram w.team))
      ((cte.runProgram w.team).toAlgorithmG w true) (e.sched t) (e.adv t) (e.conf t) i := hf
  rw [hf']
  unfold Common.step
  simp only [ha, ↓reduceIte]
  exact ⟨move_land w _ (e.adv t) _ i _, rfl, rfl, rfl⟩

/-- A `filterMap` whose function is `some ∘ L` on the multiset is a `map`. -/
theorem filterMap_some {β γ : Type*} (g : β → Option γ) (L : β → γ) (s : Multiset β)
    (h : ∀ a ∈ s, g a = some (L a)) : s.filterMap g = s.map L := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.filterMap_cons_some _ _ _ (h a (Multiset.mem_cons_self a s)), Multiset.map_cons,
      ih fun b hb => h b (Multiset.mem_cons_of_mem hb)]

/-- The own light and the others of a global view are the lights of the whole team. -/
theorem allOf_view (w : GraphAgentInstance)
    (e : RelaxedExecution (graphAgentSystem w (cte.runProgram w.team))
      ((cte.runProgram w.team).toAlgorithm w))
    (t : ℕ) (i : Fin (cte.runProgram w.team).agents) :
    allOf w.D (viewAt w e t i) = Finset.univ.val.map
      (fun a => (labelNat (lightAt w e t a).label, dec (lightAt w e t a).reg)) := by
  have hoth : (viewAt w e t i).others = (Finset.univ.erase i).val.map (lightAt w e t) := by
    unfold viewAt collapseView
    dsimp only
    rw [Multiset.filterMap_map]
    have hu : (Finset.univ : Finset (Fin (cte.runProgram w.team).agents)).val =
        i ::ₘ (Finset.univ.erase i).val := by
      rw [Finset.erase_val, Multiset.cons_erase (Finset.mem_univ i)]
    rw [hu, Multiset.filterMap_cons_none]
    · apply filterMap_some
      intro a ha
      have hai : a ≠ i := (Finset.mem_erase.1 (show a ∈ Finset.univ.erase i from ha)).1
      simp only [Function.comp, id]
      exact (graphAgentSystemG_look_others_global w _ _ _ i a).trans (by simp [hai]; rfl)
    · simp only [Function.comp, id]
      exact (graphAgentSystemG_look_others_global w _ _ _ i i).trans (by simp; rfl)
  unfold allOf
  rw [hoth]
  have hown : (viewAt w e t i).own = lightAt w e t i := rfl
  rw [hown, ← Multiset.map_cons (lightAt w e t), Finset.erase_val,
    Multiset.cons_erase (Finset.mem_univ i), Multiset.map_map]
  rfl

open MobilityMatters.Assemble.GraphAgents.Compose
open MobilityMatters.Survey.CollaborativeExploration.Models

/-- The abstract run of an instance. -/
noncomputable def absR (w : GraphAgentInstance) (h : (cte.runProgram w.team).agents = w.team)
    (t : ℕ) : (Fin (cte.runProgram w.team).agents → Ad) × Finset Ad :=
  arun (trOf w (rt w)) (fun i => w.labels (Fin.cast h i)) t

/-- What holds of robot `i` in round `2 t`, with the child letters `C` in its light and the control
state `s`. -/
def Good (w : GraphAgentInstance) (h : (cte.runProgram w.team).agents = w.team)
    (e : RelaxedExecution (graphAgentSystem w (cte.runProgram w.team))
      ((cte.runProgram w.team).toAlgorithm w))
    (r t s : ℕ) (C : Ad → Finset (ℕ × ℕ)) (i : Fin (cte.runProgram w.team).agents) : Prop :=
  Fin.val (e.conf r i).2 = s ∧
    addr w (rt w) (e.conf r i).1.1 = (absR w h t).1 i ∧
    (e.conf r i).1.2.reg = enc ((absR w h t).2, kn (trOf w (rt w)) (absR w h t).2,
      (absR w h t).1 i, C ((absR w h t).1 i)) ∧
    (e.conf r i).1.2.label = some (w.labels (Fin.cast h i))

/-- **State `0`**: the robots write the child letters of their nodes. -/
theorem good_odd (w : GraphAgentInstance) (hw : parts_tree_global.instanceOk axes_tree_global w)
    (h : (cte.runProgram w.team).agents = w.team)
    (e : RelaxedExecution (graphAgentSystem w (cte.runProgram w.team))
      ((cte.runProgram w.team).toAlgorithm w))
    (htime : parts_tree_global.timing.predicate e.sched) (hnf : NoFaults (e.viewAs true))
    (r t : ℕ) (i : Fin (cte.runProgram w.team).agents) (hg : Good w h e r t 0 (fun _ => ∅) i) :
    Good w h e (r + 1) t 1 (kids (trOf w (rt w))) i := by
  have ht : w.H.IsTree := hw.2.2.2.2.2.1
  obtain ⟨hs, hp, hr, hl⟩ := hg
  have ha : i ∈ e.sched r := by rw [show e.sched r = Set.univ from htime r]; trivial
  obtain ⟨g1, g2, g3, g4⟩ := engine_step w e r i (hnf r i) ha
  obtain ⟨c1, c2, c3⟩ := cte_zero w.D (e.conf r i).2 hs (viewAt w e r i)
  rw [c3] at g1
  have hpos : (e.conf (r + 1) i).1.1 = (e.conf r i).1.1 := g1
  refine ⟨by rw [g4]; exact c1, by rw [hpos]; exact hp, ?_, g3.trans hl⟩
  rw [g2, c2]
  have hown : (viewAt w e r i).own.reg = (e.conf r i).1.2.reg := rfl
  rw [hown, hr, dec_enc]
  have hobs := obs_eq ht (rt w) (e.conf r i).1.1
    (fun q => if hq : q < w.D then ((viewAt w e r i).arrival ⟨q, hq⟩).val else 0) (by
      intro q hq
      simp only [q.isLt, dite_true]
      show ((if q.val < w.G.degree (e.conf r i).1.1 then w.G.rev (e.conf r i).1.1 q else q) :
        Fin w.D).val = _
      rw [ite_eq_left hq])
  rw [hp] at hobs
  exact congrArg (fun C => enc ((absR w h t).2, kn (trOf w (rt w)) (absR w h t).2,
    (absR w h t).1 i, C)) hobs

/-- **State `1`**: the robots exchange their lights and make one step of the strategy. -/
theorem good_even (w : GraphAgentInstance) (hw : parts_tree_global.instanceOk axes_tree_global w)
    (h : (cte.runProgram w.team).agents = w.team)
    (e : RelaxedExecution (graphAgentSystem w (cte.runProgram w.team))
      ((cte.runProgram w.team).toAlgorithm w))
    (htime : parts_tree_global.timing.predicate e.sched) (hnf : NoFaults (e.viewAs true))
    (r t : ℕ) (hg : ∀ i, Good w h e r t 1 (kids (trOf w (rt w))) i)
    (i : Fin (cte.runProgram w.team).agents) : Good w h e (r + 1) (t + 1) 0 (fun _ => ∅) i := by
  have ht : w.H.IsTree := hw.2.2.2.2.2.1
  obtain ⟨hs, hp, hr, hl⟩ := hg i
  have ha : i ∈ e.sched r := by rw [show e.sched r = Set.univ from htime r]; trivial
  obtain ⟨g1, g2, g3, g4⟩ := engine_step w e r i (hnf r i) ha
  obtain ⟨c1, c2, c3⟩ := cte_one w.D (e.conf r i).2 (by rw [hs]; omega) (viewAt w e r i)
  have hall : allOf w.D (viewAt w e r i) = Finset.univ.val.map (fun j =>
      (w.labels (Fin.cast h j), ((absR w h t).2, kn (trOf w (rt w)) (absR w h t).2,
        (absR w h t).1 j, kids (trOf w (rt w)) ((absR w h t).1 j)))) := by
    rw [allOf_view]
    refine congrArg (fun f => Multiset.map f Finset.univ.val) (funext fun j => ?_)
    obtain ⟨-, -, hrj, hlj⟩ := hg j
    show (labelNat (e.conf r j).1.2.label, dec (e.conf r j).1.2.reg) = _
    rw [hrj, hlj, dec_enc]
    rfl
  have hreg : dec (viewAt w e r i).own.reg = ((absR w h t).2,
      kn (trOf w (rt w)) (absR w h t).2, (absR w h t).1 i,
      kids (trOf w (rt w)) ((absR w h t).1 i)) := by
    show dec (e.conf r i).1.2.reg = _
    rw [hr, dec_enc]
  have hlab : labelNat (viewAt w e r i).own.label = w.labels (Fin.cast h i) := by
    show labelNat (e.conf r i).1.2.label = _
    rw [hl]; rfl
  rw [c3, hall, hreg, hlab] at g1
  rw [c2, hall, hreg, hlab] at g2
  refine ⟨by rw [g4]; exact c1, ?_, ?_, g3.trans hl⟩
  · rw [g1]
    exact land_next ht (rt w) _ (fun i => w.labels (Fin.cast h i)) t i hp
  · rw [g2]
    have e1 := nextAd_eq (trOf_closed ht (rt w)) (fun i => w.labels (Fin.cast h i))
      (absR w h t) i
    have e2 := newVis_eq (fun i => w.labels (Fin.cast h i)) (absR w h t)
      (kn (trOf w (rt w)) (absR w h t).2) (fun j => kids (trOf w (rt w)) ((absR w h t).1 j))
    have e3 := newKn_eq (Tr := trOf w (rt w)) (fun i => w.labels (Fin.cast h i)) (absR w h t)
    simp only at e1 e2 e3 ⊢
    rw [e1, e2, e3]
    rfl

/-- **The engine follows the strategy**: round `2 t` of every admitted run is step `t`. -/
theorem good_all (w : GraphAgentInstance) (hw : parts_tree_global.instanceOk axes_tree_global w)
    (h : (cte.runProgram w.team).agents = w.team)
    (e : RelaxedExecution (graphAgentSystem w (cte.runProgram w.team))
      ((cte.runProgram w.team).toAlgorithm w))
    (htime : parts_tree_global.timing.predicate e.sched)
    (h0 : e.conf 0 = parts_tree_global.initialConf w (cte.runProgram w.team) h)
    (hnf : NoFaults (e.viewAs true)) (t : ℕ) :
    ∀ i, Good w h e (2 * t) t 0 (fun _ => ∅) i := by
  induction t with
  | zero =>
    intro i
    have h0i := congrFun h0 i
    simp only [Parts.initialConf] at h0i
    have hr : parts_tree_global.initial.ok w.start := hw.2.2.2.2.1
    unfold Good
    rw [Nat.mul_zero, h0i]
    refine ⟨rfl, ?_, ?_, ?_⟩
    · show addr w (rt w) (w.start (Fin.cast h i)) = []
      rw [show w.start (Fin.cast h i) = rt w from hr _ _]
      exact addr_root _
    · have hk : kn (trOf w (rt w)) ∅ = {[]} := by
        ext a
        simp only [kn, Finset.mem_filter, Finset.notMem_empty, or_false, Finset.mem_singleton]
        exact ⟨And.right, fun ha => ⟨ha ▸ trOf_nil _, ha⟩⟩
      show enc (∅, {[]}, [], ∅) = enc (∅, kn (trOf w (rt w)) ∅, [], ∅)
      rw [hk]
    · simp [parts_tree_global, Assumptions.Model.Ids.Unique.meaning]
  | succ t ih =>
    exact good_even w hw h e htime hnf (2 * t + 1) t
      (fun i => good_odd w hw h e htime hnf (2 * t) t i (ih i))

/-! ### Registers, time and the row -/

/-- The abstract run stays in the address tree. -/
theorem absR_mem (w : GraphAgentInstance) (hw : parts_tree_global.instanceOk axes_tree_global w)
    (h : (cte.runProgram w.team).agents = w.team) (t : ℕ) :
    (absR w h t).2 ∈ (trOf w (rt w)).powerset ∧ ∀ i, (absR w h t).1 i ∈ trOf w (rt w) := by
  have ht : w.H.IsTree := hw.2.2.2.2.2.1
  have hpos : ∀ s i, (absR w h s).1 i ∈ trOf w (rt w) := fun s i =>
    pos_mem (trOf_nil _) (trOf_closed ht _) s i
  refine ⟨Finset.mem_powerset.2 ?_, hpos t⟩
  cases t with
  | zero => exact Finset.empty_subset _
  | succ t =>
    intro a ha
    obtain ⟨s, -, j, rfl⟩ := (mem_seen t a).1 ha
    exact hpos s j

/-- **The registers are bounded** on every instance: a register codes a set of nodes, a node, and
nothing else that varies. -/
theorem regBounded (w : GraphAgentInstance)
    (hw : parts_tree_global.instanceOk axes_tree_global w) :
    parts_tree_global.RegBoundedOn axes_tree_global w (cte.runProgram w.team) := by
  set Tr := trOf w (rt w)
  let f : Finset Ad × Ad → ℕ := fun x =>
    enc (x.1, kn Tr x.1, x.2, ∅) + enc (x.1, kn Tr x.1, x.2, kids Tr x.2)
  refine ⟨Nat.size ((Tr.powerset ×ˢ Tr).sup f), ?_⟩
  rintro _ ⟨r, ⟨h, e, t, i, htime, h0, hok, -, -, rfl⟩, rfl⟩
  have htime' : parts_tree_global.timing.predicate e.sched := htime
  show Nat.size ((e.conf t i).1.2.reg : ℕ) ≤ _
  apply Nat.size_le_size
  obtain ⟨s, hs⟩ := Nat.even_or_odd' t
  obtain ⟨m1, m2⟩ := absR_mem w hw h s
  have hle : f ((absR w h s).2, (absR w h s).1 i) ≤ (Tr.powerset ×ˢ Tr).sup f :=
    Finset.le_sup (f := f) (Finset.mem_product.2 ⟨m1, m2 i⟩)
  refine le_trans ?_ hle
  have hg := good_all w hw h e htime' h0 hok.1 s i
  rcases hs with rfl | rfl
  · rw [hg.2.2.1]; exact Nat.le_add_right _ _
  · rw [(good_odd w hw h e htime' hok.1 (2 * s) s i hg).2.2.1]; exact Nat.le_add_left _ _

/-- **Every admitted run explores the tree within `2 (D + 4 ⌈n / log k⌉)` rounds.** -/
theorem explores (w : GraphAgentInstance) (hw : parts_tree_global.instanceOk axes_tree_global w)
    (h : (cte.runProgram w.team).agents = w.team)
    (e : RelaxedExecution (graphAgentSystem w (cte.runProgram w.team))
      ((cte.runProgram w.team).toAlgorithm w))
    (htime : parts_tree_global.timing.predicate e.sched)
    (h0 : e.conf 0 = parts_tree_global.initialConf w (cte.runProgram w.team) h)
    (hok : parts_tree_global.execOk axes_tree_global w h e) :
    MobilityMatters.Specs.TeamExploresBy (agentPosition e)
      (2 * (MobilityMatters.Assemble.CollaborativeExploration.depth w +
        4 * ((w.n + Nat.log2 (max 2 w.team) - 1) / Nat.log2 (max 2 w.team)))) := by
  have ht : w.H.IsTree := hw.2.2.2.2.2.1
  have hlab : Function.Injective w.labels := hw.2.1
  have hteam := w.hteam
  set K := Nat.log2 (max 2 w.team) with hKdef
  have hK : 1 ≤ K := (Nat.le_log2 (by omega)).2 (by simp)
  have hk : 2 ^ K ≤ Fintype.card (Fin (cte.runProgram w.team).agents) + 1 := by
    rw [Fintype.card_fin, h]
    exact (Nat.log2_self_le (by omega)).trans (by omega)
  intro v
  obtain ⟨i, hi, j, hj⟩ := visited_by (trOf_nil (rt w)) (trOf_closed ht (rt w))
    (lab := fun i : Fin (cte.runProgram w.team).agents => w.labels (Fin.cast h i))
    (hlab.comp (Fin.cast_injective h)) (addr w (rt w) v) ((mem_trOf _).2 ⟨v, rfl⟩) K hK hk
  refine ⟨2 * i, Nat.mul_le_mul_left 2 (hi.trans (Nat.add_le_add ?_ ?_)), j, ?_⟩
  · rw [addr_length ht]
    exact Finset.le_sup (f := fun v => w.H.dist (w.start ⟨0, w.hteam⟩) v) (Finset.mem_univ v)
  · have hn := trOf_card (rt w)
    have h1 := Nat.lt_mul_div_succ (w.n + K - 1) hK
    set c := (w.n + K - 1) / K
    have h2 : w.n ≤ K * c := by rw [Nat.mul_succ] at h1; omega
    refine Nat.div_le_of_le_mul ?_
    calc 4 * (trOf w (rt w)).card ≤ 4 * (K * c) := by omega
      _ = K * (4 * c) := by ring
  · exact addr_inj ht (rt w) ((good_all w hw h e htime h0 hok.1 i j).2.1.trans hj)

/-- The one-node instance is well formed for the variant. -/
theorem oneInst_ok : parts_tree_global.instanceOk axes_tree_global oneInst :=
  MobilityMatters.Survey.CollaborativeExploration.Shared.oneInst_instanceOk_tree_global

end Program

open MobilityMatters.Assemble.GraphAgents MobilityMatters.Assemble.GraphAgents.Compose
  MobilityMatters.Survey.CollaborativeExploration.Models in
/-- **Row `_0`** ([Fraigniaud2006Collective], Lemma 3.3 p. 170 and Thm 4.1 p. 175): a team of `k`
robots explores every tree in `O(D + n / log k)` rounds; the program `cte` needs at most
`2 (D + 4 ⌈n / log k⌉)` rounds. -/
theorem obligation_Fraigniaud2006Collective_tree_global_0 :
    Claims.collaborative_exploration.obligation_Fraigniaud2006Collective_tree_global_0_at_model := by
  let ua : parts_tree_global.UniformAlgo := ⟨cte, fun h => absurd h (by decide)⟩
  refine ⟨ua, ⟨oneInst, (composeU_admits _ _ _ _ ua _).2 oneInst_ok⟩, 8, ?_⟩
  intro w hadm
  have hw : parts_tree_global.instanceOk axes_tree_global w := (composeU_admits _ _ _ _ ua _).1 hadm
  have hag : (cte.runProgram w.team).agents = w.team := Nat.max_eq_right w.hteam
  have hTB : parts_tree_global.TimeBound axes_tree_global (cte.runAlgorithm w.team) w hag
      (2 * (MobilityMatters.Assemble.CollaborativeExploration.depth w +
        4 * ((w.n + Nat.log2 (max 2 w.team) - 1) / Nat.log2 (max 2 w.team)))) := by
    intro e htime h0 hok
    refine ⟨_, ?_, explores w hw hag e htime h0 hok⟩
    rw [execDelay_of_FSync e htime]; omega
  refine ⟨?_, ⟨hag, _, hTB⟩, ?_⟩
  · refine ⟨hag, ⟨fun h => absurd h (by decide), regBounded w hw⟩,
      fun h => absurd h (by decide), fun h => absurd h (by decide), ?_⟩
    intro h e htime h0 hok
    exact ⟨_, explores w hw h e htime h0 hok⟩
  · refine (leastTime_le hag _ hTB).trans ?_
    show _ ≤ 8 * (MobilityMatters.Assemble.CollaborativeExploration.depth w +
      ((w.n + Nat.log2 (max 2 w.team) - 1) / Nat.log2 (max 2 w.team))) + 8
    omega

end MobilityMatters.Survey.CollaborativeExploration.Rows.Fraigniaud
