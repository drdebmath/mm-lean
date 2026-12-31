module

public import MobilityMatters.Survey.MapConstruction.MergeTree.Walk
public import Mathlib.Logic.Relation
public import Mathlib.Data.List.Pairwise

@[expose] public section

/-!
# MERGE-TREE: the territories in one phase

Hub task 6809.  The territories at the start of a phase (`Forest`), who is defeated by whom
(`Up`), the lists handed over (`handed`), and the territories after the phase (`next`).  Nothing
here depends on the schedule.

| [Das2007Map] | Lean | status |
|---|---|---|
| p.41: the bridge, the first edge to a larger Token | `spl` | DEFINED |
| Lemma 5.2, items 2 and 3, p.43: the territories partition the nodes | `good_next` (`Good`: closed walks that name every node, homebase and port of the territory once) | PROVED |
| Lemma 5.2, item 1: the territories are trees | `tree_next` (`TreeOK`: `2 (N - 1)` moves along edges walked both ways) | PROVED |
| proof of Lemma 5.2: a defeated territory is acquired by one agent | `flat_keys`, `handed_keys`, `root_eq` | PROVED |
-/

namespace MobilityMatters.Survey.MapConstruction.MergeTree

variable {n k : ℕ}

/-! ## The first element with a property -/

open Classical in
/-- Split a list at the first element with the property `P`. -/
noncomputable def splitFirst {α : Type*} (P : α → Prop) : List α → Option (List α × α × List α)
  | [] => none
  | x :: l => if P x then some ([], x, l) else (splitFirst P l).map fun s => (x :: s.1, s.2)

theorem splitFirst_some {α : Type*} {P : α → Prop} {l a b : List α} {x : α}
    (h : splitFirst P l = some (a, x, b)) : l = a ++ x :: b ∧ P x := by
  induction l generalizing a with
  | nil => simp [splitFirst] at h
  | cons y l ih =>
    unfold splitFirst at h
    split_ifs at h with hy
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact ⟨rfl, hy⟩
    · obtain ⟨⟨a', x', b'⟩, h1, h2⟩ := Option.map_eq_some_iff.1 h
      simp only [Prod.mk.injEq] at h2
      obtain ⟨rfl, rfl, rfl⟩ := h2
      obtain ⟨h3, h4⟩ := ih h1
      exact ⟨by rw [h3]; rfl, h4⟩

theorem splitFirst_none {α : Type*} {P : α → Prop} {l : List α} :
    splitFirst P l = none ↔ ∀ y ∈ l, ¬ P y := by
  induction l with
  | nil => simp [splitFirst]
  | cons y l ih =>
    unfold splitFirst
    split_ifs with hy
    · simp [hy]
    · simp [hy, ih]

theorem splitFirst_eq {α : Type*} {P : α → Prop} {a b : List α} {x : α} (h : ∀ y ∈ a, ¬ P y)
    (hx : P x) : splitFirst P (a ++ x :: b) = some (a, x, b) := by
  induction a with
  | nil => simp [splitFirst, hx]
  | cons y a ih =>
    have h1 := h y (by simp)
    rw [List.cons_append, splitFirst, ite_eq_right h1, ih (fun z hz => h z (by simp [hz]))]
    rfl

/-! ## Territories -/

/-- The territories at the start of a phase: the owner of every node, and the list of every
agent. -/
structure Forest (n k : ℕ) where
  /-- the agent that owns a node -/
  own : Fin n → Fin k
  /-- the list of an agent -/
  L : Fin k → List (GItem n k)

/-- The agent is active: it owns its homebase. -/
def Act (home : Fin k → Fin n) (F : Forest n k) (i : Fin k) : Prop := F.own (home i) = i

/-- **The territories partition the graph** ([Das2007Map] Lemma 5.2): the list of an active agent
is a closed walk from its homebase that names every node, homebase and port of its territory
exactly once. -/
structure Good (G : MapGraph n) (home : Fin k → Fin n) (F : Forest n k) : Prop where
  own_act : ∀ v, Act home F (F.own v)
  tour : ∀ i, Act home F i → Tour G home (home i) (F.L i) (home i)
  nodup : ∀ i, Act home F i → ((F.L i).map Prod.snd).Nodup
  mem : ∀ i, Act home F i → ∀ κ, κ ∈ (F.L i).map Prod.snd ↔ VK G κ ∧ F.own (src home κ) = i

/-- The Token as one number: node-count first, then agent-count. -/
def T (F : Forest n k) (i : Fin k) : ℕ :=
  (nodesOf (F.L i)).length * (k + 1) + (homsOf (F.L i)).length

/-- The entry is an edge out of the tree to a territory with a larger Token. -/
def big (G : MapGraph n) (F : Forest n k) (i : Fin k) : GItem n k → Prop
  | (false, .dart d) => T F i < T F (F.own (opp G d).1)
  | _ => False

/-- The bridge of `i`: its first edge to a larger Token, with the list before and after it. -/
noncomputable def spl (G : MapGraph n) (F : Forest n k) (i : Fin k) :
    Option (List (GItem n k) × GItem n k × List (GItem n k)) := splitFirst (big G F i) (F.L i)

theorem spl_some {G : MapGraph n} {F : Forest n k} {i : Fin k} {a b : List (GItem n k)}
    {x : GItem n k} (h : spl G F i = some (a, x, b)) :
    ∃ d, x = (false, .dart d) ∧ F.L i = a ++ (false, .dart d) :: b ∧
      T F i < T F (F.own (opp G d).1) := by
  obtain ⟨h1, h2⟩ := splitFirst_some h
  obtain ⟨f, κ⟩ := x
  cases f <;> cases κ <;> simp only [big] at h2
  exact ⟨_, rfl, h1, h2⟩

/-- The port `d` of the territory of `i` is the far end of the bridge of a smaller territory. -/
def Joins (G : MapGraph n) (F : Forest n k) (i : Fin k) (d : Fin n × ℕ) : Prop :=
  T F (F.own (opp G d).1) < T F i ∧
    ∃ a b, spl G F (F.own (opp G d).1) = some (a, (false, .dart (opp G d)), b)

open Classical in
/-- **The map a defeated agent hands over**: its list from the bridge on, with the lists it
took in itself put in their places. -/
noncomputable def handed (G : MapGraph n) (F : Forest n k) (j : Fin k) : List (GItem n k) :=
  match spl G F j with
  | none => []
  | some s => (s.2.2 ++ s.1).flatMap fun x => match x with
    | (false, .dart d) =>
      if h : Joins G F j d then
        (true, .dart d) :: (handed G F (F.own (opp G d).1) ++ [(true, .dart (opp G d))])
      else [(false, .dart d)]
    | x => [x]
termination_by T F j
decreasing_by exact h.1

open Classical in
/-- What the entry `x` of `i` becomes in the phase: an edge through which a defeated agent asked
to be added becomes a tree edge, followed by the list handed over and the way back. -/
noncomputable def blk (G : MapGraph n) (F : Forest n k) (i : Fin k) :
    GItem n k → List (GItem n k)
  | (false, .dart d) =>
    if Joins G F i d then
      (true, .dart d) :: (handed G F (F.own (opp G d).1) ++ [(true, .dart (opp G d))])
    else [(false, .dart d)]
  | x => [x]

theorem handed_eq {G : MapGraph n} {F : Forest n k} {j : Fin k} {a b : List (GItem n k)}
    {x : GItem n k} (h : spl G F j = some (a, x, b)) :
    handed G F j = (b ++ a).flatMap (blk G F j) := by
  rw [handed, h]
  simp only
  congr 1

/-- `j` is defeated by `i`. -/
def Up (G : MapGraph n) (F : Forest n k) (j i : Fin k) : Prop :=
  ∃ a d b, spl G F j = some (a, (false, .dart d), b) ∧ i = F.own (opp G d).1

/-- The defeats lead from `j` to `i`. -/
def Rch (G : MapGraph n) (F : Forest n k) : Fin k → Fin k → Prop := Relation.ReflTransGen (Up G F)

theorem Up.lt {G : MapGraph n} {F : Forest n k} {j i : Fin k} (h : Up G F j i) : T F j < T F i := by
  obtain ⟨a, d, b, h1, rfl⟩ := h
  obtain ⟨d', h2, -, h3⟩ := spl_some h1
  cases h2
  exact h3

theorem Up.unique {G : MapGraph n} {F : Forest n k} {j i i' : Fin k} (h : Up G F j i)
    (h' : Up G F j i') : i = i' := by
  obtain ⟨a, d, b, h1, rfl⟩ := h
  obtain ⟨a', d', b', h1', rfl⟩ := h'
  rw [h1] at h1'
  cases h1'
  rfl

theorem Rch.total {G : MapGraph n} {F : Forest n k} {j i i' : Fin k} (h : Rch G F j i)
    (h' : Rch G F j i') : Rch G F i i' ∨ Rch G F i' i :=
  Relation.ReflTransGen.total_of_right_unique (r := Up G F) (fun _ _ _ h h' => Up.unique h h') h h'

theorem Rch.le {G : MapGraph n} {F : Forest n k} {j i : Fin k} (h : Rch G F j i) :
    T F j ≤ T F i := by
  induction h with
  | refl => exact le_rfl
  | tail _ h ih => exact ih.trans h.lt.le

variable {G : MapGraph n} {home : Fin k → Fin n} {F : Forest n k}

theorem Up.act (hF : Good G home F) {j i : Fin k} (h : Up G F j i) : Act home F i := by
  obtain ⟨a, d, b, -, rfl⟩ := h
  exact hF.own_act _

theorem Rch.act (hF : Good G home F) {j i : Fin k} (h : Rch G F j i) (hj : Act home F j) :
    Act home F i := by
  induction h with
  | refl => exact hj
  | tail _ h _ => exact h.act hF

/-- A tree edge stays in the territory. -/
theorem Good.tree_in (hF : Good G home F) {i : Fin k} (hi : Act home F i) {d : Fin n × ℕ}
    (h : (true, Key.dart d) ∈ F.L i) : F.own (opp G d).1 = i := by
  rcases tour_next G home (hF.tour i hi) h with h' | ⟨y, hy, h'⟩
  · simp only [tgt] at h'; rw [h']; exact hi
  · simp only [tgt] at h'
    rw [← h']
    exact ((hF.mem i hi _).1 (List.mem_map_of_mem hy)).2

theorem Good.mem_dart (hF : Good G home F) {i : Fin k} (hi : Act home F i) {f : Bool}
    {d : Fin n × ℕ} (h : (f, Key.dart d) ∈ F.L i) : d.2 < G.deg d.1 ∧ F.own d.1 = i :=
  (hF.mem i hi (.dart d)).1 (List.mem_map_of_mem h)

/-- The keys of a handed list. -/
def HKeys (G : MapGraph n) (home : Fin k → Fin n) (F : Forest n k) (j : Fin k) : Prop :=
  ∀ a d b, spl G F j = some (a, (false, .dart d), b) →
    ((handed G F j).map Prod.snd).Nodup ∧
    (∀ κ, κ ∈ (handed G F j).map Prod.snd ↔
      VK G κ ∧ Rch G F (F.own (src home κ)) j ∧ κ ≠ .dart d) ∧
    Tour G home d.1 (handed G F j) d.1

theorem spl_valid (hF : Good G home F) {j : Fin k} (hj : Act home F j) {a b : List (GItem n k)}
    {d : Fin n × ℕ} (h : spl G F j = some (a, (false, .dart d), b)) :
    d.2 < G.deg d.1 ∧ F.own d.1 = j := by
  obtain ⟨d', h1, h2, -⟩ := spl_some h
  cases h1
  exact hF.mem_dart hj (f := false) (by rw [h2]; simp)

theorem blk_spec (hF : Good G home F) {i : Fin k} (hi : Act home F i)
    (IH : ∀ j, Act home F j → T F j < T F i → HKeys G home F j) {x : GItem n k}
    (hx : x ∈ F.L i) :
    ((blk G F i x).map Prod.snd).Nodup ∧ Tour G home (src home x.2) (blk G F i x) (tgt G home x) ∧
    ((∃ d, x = (false, .dart d) ∧ Joins G F i d ∧ ∀ κ, κ ∈ (blk G F i x).map Prod.snd ↔
        κ = x.2 ∨ (VK G κ ∧ Rch G F (F.own (src home κ)) (F.own (opp G d).1))) ∨
      ((∀ d, x = (false, .dart d) → ¬ Joins G F i d) ∧
        ∀ κ, κ ∈ (blk G F i x).map Prod.snd ↔ κ = x.2)) := by
  have triv : blk G F i x = [x] → ((blk G F i x).map Prod.snd).Nodup ∧
      Tour G home (src home x.2) (blk G F i x) (tgt G home x) ∧
      ∀ κ, κ ∈ (blk G F i x).map Prod.snd ↔ κ = x.2 := by
    intro h; rw [h]; simp [Tour]
  obtain ⟨f, κ⟩ := x
  by_cases hc : ∃ d, (f, κ) = (false, Key.dart d) ∧ Joins G F i d
  · obtain ⟨d, h1, hJ⟩ := hc
    cases h1
    obtain ⟨hv, hid⟩ := hF.mem_dart hi hx
    have hj := hF.own_act (opp G d).1
    have hJ' := hJ
    obtain ⟨hlt, a, b, hs⟩ := hJ'
    obtain ⟨h1, h2, h3⟩ := IH _ hj hlt _ _ _ hs
    have e : blk G F i (false, .dart d) =
        (true, .dart d) :: (handed G F (F.own (opp G d).1) ++ [(true, .dart (opp G d))]) := by
      simp [blk, hJ]
    have hd1 : Key.dart d ∉ (handed G F (F.own (opp G d).1)).map Prod.snd := by
      intro h
      have := ((h2 _).1 h).2.1.le
      simp only [src, hid] at this
      omega
    have hne : d ≠ opp G d := fun h => opp_ne G hv (by rw [← h])
    refine ⟨?_, ?_, Or.inl ⟨d, rfl, hJ, fun κ => ?_⟩⟩
    · rw [e]
      simp only [List.map_cons, List.map_append, List.map_nil, List.nodup_cons, List.mem_append,
        List.mem_singleton, not_or, Key.dart.injEq]
      refine ⟨⟨hd1, hne⟩, ?_⟩
      rw [List.nodup_append]
      refine ⟨h1, by simp, fun κ hκ κ' hκ' => ?_⟩
      rw [List.mem_singleton] at hκ'
      subst hκ'
      exact ((h2 _).1 hκ).2.2
    · rw [e]
      refine ⟨rfl, (tour_append G home).2 ⟨_, h3, rfl, ?_⟩⟩
      simp only [tgt, Tour, opp_opp G hv, src]
    · rw [e]
      simp only [List.map_cons, List.map_append, List.map_nil, List.mem_cons, List.mem_append,
        List.not_mem_nil, or_false, h2]
      constructor
      · rintro (h | h | rfl)
        · exact Or.inl h
        · exact Or.inr ⟨h.1, h.2.1⟩
        · exact Or.inr ⟨opp_valid G hv, Relation.ReflTransGen.refl⟩
      · rintro (h | h)
        · exact Or.inl h
        · by_cases hκ : κ = .dart (opp G d)
          · exact Or.inr (Or.inr hκ)
          · exact Or.inr (Or.inl ⟨h.1, h.2, hκ⟩)
  · have e : blk G F i (f, κ) = [(f, κ)] := by
      cases f <;> cases κ <;> simp only [blk]
      rename_i d
      exact ite_eq_right fun h => hc ⟨d, rfl, h⟩
    obtain ⟨h1, h2, h3⟩ := triv e
    exact ⟨h1, h2, Or.inr ⟨fun d hd hJ => hc ⟨d, hd, hJ⟩, h3⟩⟩

theorem flat_keys (hF : Good G home F) {i : Fin k} (hi : Act home F i)
    (IH : ∀ j, Act home F j → T F j < T F i → HKeys G home F j) {l : List (GItem n k)}
    (X : Key n k → Prop) (hl : (l.map Prod.snd).Nodup)
    (hm : ∀ κ, κ ∈ l.map Prod.snd ↔ VK G κ ∧ F.own (src home κ) = i ∧ ¬ X κ)
    (hsub : ∀ x ∈ l, x ∈ F.L i) (hX : ∀ d, X (.dart d) → ¬ T F (F.own (opp G d).1) < T F i)
    (hX' : ∀ κ, X κ → F.own (src home κ) = i) :
    ((l.flatMap (blk G F i)).map Prod.snd).Nodup ∧
      ∀ κ, κ ∈ (l.flatMap (blk G F i)).map Prod.snd ↔
        VK G κ ∧ Rch G F (F.own (src home κ)) i ∧ ¬ X κ := by
  have own_i : ∀ x ∈ l, F.own (src home x.2) = i := fun x hx =>
    ((hF.mem i hi _).1 (List.mem_map_of_mem (hsub x hx))).2
  have up_i : ∀ d, (false, Key.dart d) ∈ l → Joins G F i d → Up G F (F.own (opp G d).1) i := by
    intro d hd ⟨_, a, b, hs⟩
    refine ⟨a, _, b, hs, ?_⟩
    rw [opp_opp G (hF.mem_dart hi (hsub _ hd)).1, (hF.mem_dart hi (hsub _ hd)).2]
  constructor
  · rw [List.map_flatMap, List.nodup_flatMap]
    refine ⟨fun x hx => (blk_spec hF hi IH (hsub x hx)).1, ?_⟩
    have hp : l.Pairwise fun x y => x.2 ≠ y.2 := List.pairwise_map.1 hl
    refine hp.imp_of_mem ?_
    intro x y hx hy hxy
    simp only [Function.onFun, List.disjoint_left]
    intro κ h1 h2
    have low : ∀ z ∈ l, ∀ d, Joins G F i d →
        ¬ Rch G F (F.own (src home z.2)) (F.own (opp G d).1) := by
      intro z hz d hJ hr
      have := hr.le
      rw [own_i z hz] at this
      have := hJ.1
      omega
    rcases (blk_spec hF hi IH (hsub x hx)).2.2 with ⟨d, rfl, hJ, hk⟩ | ⟨-, hk⟩ <;>
      rcases (blk_spec hF hi IH (hsub y hy)).2.2 with ⟨d', rfl, hJ', hk'⟩ | ⟨-, hk'⟩ <;>
      rw [hk] at h1 <;> rw [hk'] at h2
    · rcases h1 with rfl | h1 <;> rcases h2 with h2 | h2
      · exact hxy h2
      · exact low _ hx d' hJ' h2.2
      · subst h2; exact low _ hy d hJ h1.2
      · have hv := (hF.mem_dart hi (hsub _ hx)).1
        have hv' := (hF.mem_dart hi (hsub _ hy)).1
        have key : ∀ e e', (false, Key.dart e) ∈ l → Joins G F i e → Joins G F i e' →
            Rch G F (F.own (opp G e).1) (F.own (opp G e').1) →
            F.own (opp G e).1 = F.own (opp G e').1 := by
          intro e e' he hJe hJe' hr
          rcases Relation.ReflTransGen.cases_head hr with h | ⟨m, hm1, hm2⟩
          · exact h
          · have := (up_i e he hJe).unique hm1
            subst this
            have h3 := Rch.le hm2
            have := hJe'.1
            omega
        have hown : F.own (opp G d).1 = F.own (opp G d').1 := by
          rcases Rch.total h1.2 h2.2 with h | h
          · exact key d d' hx hJ hJ' h
          · exact (key d' d hy hJ' hJ h).symm
        obtain ⟨-, a, b, hs⟩ := hJ
        obtain ⟨-, a', b', hs'⟩ := hJ'
        rw [hown, hs'] at hs
        simp only [Option.some.injEq, Prod.mk.injEq, Key.dart.injEq, true_and] at hs
        apply hxy
        have := congrArg (opp G) hs.2.1
        rw [opp_opp G hv, opp_opp G hv'] at this
        simp [this]
    · rcases h1 with rfl | h1
      · exact hxy h2
      · subst h2; exact low _ hy d hJ h1.2
    · rcases h2 with rfl | h2
      · exact hxy h1.symm
      · subst h1; exact low _ hx d' hJ' h2.2
    · exact hxy (h1.symm.trans h2)
  · intro κ
    rw [List.map_flatMap, List.mem_flatMap]
    constructor
    · rintro ⟨x, hx, h⟩
      have hx2 := (hm x.2).1 (List.mem_map_of_mem hx)
      rcases (blk_spec hF hi IH (hsub x hx)).2.2 with ⟨d, rfl, hJ, hk⟩ | ⟨-, hk⟩ <;> rw [hk] at h
      · rcases h with rfl | h
        · exact ⟨hx2.1, by rw [hx2.2.1]; exact .refl, hx2.2.2⟩
        · refine ⟨h.1, h.2.tail (up_i d hx hJ), fun hXκ => ?_⟩
          have h1 := h.2.le
          rw [hX' κ hXκ] at h1
          have := hJ.1
          omega
      · subst h
        exact ⟨hx2.1, by rw [hx2.2.1]; exact .refl, hx2.2.2⟩
    · rintro ⟨h1, h2, h3⟩
      rcases Relation.ReflTransGen.cases_tail h2 with h | ⟨j, hj, hup⟩
      · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ((hm κ).2 ⟨h1, h.symm, h3⟩)
        refine ⟨x, hx, ?_⟩
        rcases (blk_spec hF hi IH (hsub x hx)).2.2 with ⟨d, -, -, hk⟩ | ⟨-, hk⟩
        · exact (hk _).2 (Or.inl rfl)
        · exact (hk _).2 rfl
      · have hja : Act home F j := Rch.act hF hj (hF.own_act _)
        have hlt := hup.lt
        obtain ⟨a, e, b, hs, hi'⟩ := hup
        obtain ⟨hve, hoe⟩ := spl_valid hF hja hs
        have hoo := opp_opp G hve
        have hJ : Joins G F i (opp G e) := by
          refine ⟨by rw [hoo, hoe]; exact hlt, a, b, ?_⟩
          rw [hoo, hoe]; exact hs
        have hmem : Key.dart (opp G e) ∈ l.map Prod.snd :=
          (hm _).2 ⟨opp_valid G hve, hi'.symm, fun h => hX _ h hJ.1⟩
        obtain ⟨⟨f, κ'⟩, hx, hx'⟩ := List.mem_map.1 hmem
        simp only at hx'
        subst hx'
        cases f with
        | true =>
          have := hF.tree_in hi (hsub _ hx)
          rw [hoo, hoe] at this
          subst this
          exact absurd hlt (lt_irrefl _)
        | false =>
          refine ⟨_, hx, ?_⟩
          rcases (blk_spec hF hi IH (hsub _ hx)).2.2 with ⟨d, hd, -, hk⟩ | ⟨hk, -⟩
          · cases hd
            refine (hk _).2 (Or.inr ⟨h1, ?_⟩)
            rw [hoo, hoe]; exact hj
          · exact absurd hJ (hk _ rfl)

theorem handed_keys (hF : Good G home F) : ∀ j, Act home F j → HKeys G home F j := by
  have : ∀ t j, T F j = t → Act home F j → HKeys G home F j := by
    intro t
    induction t using Nat.strong_induction_on with
    | _ t ih =>
      intro j hjt hj a d b hs
      have IH : ∀ j', Act home F j' → T F j' < T F j → HKeys G home F j' :=
        fun j' h1 h2 => ih _ (hjt ▸ h2) j' rfl h1
      obtain ⟨d', h1, hL, hbig⟩ := spl_some hs
      cases h1
      obtain ⟨hv, ho⟩ := spl_valid hF hj hs
      have hnd := hF.nodup j hj
      have hme := hF.mem j hj
      have hto := hF.tour j hj
      rw [hL] at hnd hme hto
      rw [handed_eq hs]
      have hnd' : ((b ++ a).map Prod.snd).Nodup ∧ Key.dart d ∉ (b ++ a).map Prod.snd := by
        simp only [List.map_append, List.map_cons] at hnd ⊢
        have h2 := (List.perm_middle (a := Key.dart d) (l₁ := a.map Prod.snd)
          (l₂ := b.map Prod.snd)).nodup_iff.1 hnd
        rw [List.nodup_cons] at h2
        exact ⟨(List.perm_append_comm.nodup_iff).1 h2.2,
          fun h => h2.1 ((List.perm_append_comm.mem_iff).1 h)⟩
      have hsub : ∀ x ∈ b ++ a, x ∈ F.L j := by
        intro x hx; rw [hL]; simp only [List.mem_append, List.mem_cons] at hx ⊢; tauto
      obtain ⟨h3, h4⟩ := flat_keys hF hj IH (fun κ => κ = .dart d) hnd'.1 (by
          intro κ
          rw [← and_assoc, ← hme κ]
          simp only [List.map_append, List.map_cons, List.mem_append, List.mem_cons]
          constructor
          · intro h
            refine ⟨by tauto, ?_⟩
            rintro rfl
            exact hnd'.2 (by simpa using h)
          · tauto) hsub
        (by intro e he; cases he; omega) (by rintro κ rfl; exact ho)
      refine ⟨h3, h4, ?_⟩
      refine tour_flatMap G home _ (fun x hx => (blk_spec hF hj IH (hsub x hx)).2.1) ?_
      obtain ⟨m, h5, h6, h7⟩ := (tour_append G home).1 hto
      simp only [src] at h6
      subst h6
      exact (tour_append G home).2 ⟨_, h7, h5⟩
  exact fun j hj => this _ j rfl hj

/-- Every chain of defeats ends at an undefeated agent. -/
theorem exists_root (j : Fin k) :
    ∃ i, Rch G F j i ∧ spl G F i = none := by
  obtain ⟨i, hi, hmax⟩ := (Set.toFinite {i | Rch G F j i}).exists_maximalFor (T F) _
    ⟨j, Relation.ReflTransGen.refl⟩
  refine ⟨i, hi, ?_⟩
  by_contra h
  obtain ⟨⟨a, x, b⟩, hs⟩ := Option.ne_none_iff_exists'.1 h
  obtain ⟨d, rfl, -, hlt⟩ := spl_some hs
  have h2 := hmax (j := F.own (opp G d).1) (Relation.ReflTransGen.tail hi ⟨a, d, b, hs, rfl⟩) hlt.le
  exact absurd hlt (not_lt.2 h2)

open Classical in
/-- The undefeated agent at the end of the chain of `j` (`j` itself if there is none). -/
noncomputable def root (G : MapGraph n) (F : Forest n k) (j : Fin k) : Fin k :=
  if h : ∃ i, Rch G F j i ∧ spl G F i = none then h.choose else j

theorem root_eq {j i : Fin k} (h : Rch G F j i) (hi : spl G F i = none) : root G F j = i := by
  have hex : ∃ i, Rch G F j i ∧ spl G F i = none := ⟨i, h, hi⟩
  have hr : root G F j = hex.choose := by unfold root; exact dite_eq_left hex
  obtain ⟨h1, h2⟩ := hex.choose_spec
  rw [hr]
  have stuck : ∀ {x y}, spl G F x = none → Rch G F x y → x = y := by
    intro x y hx hxy
    rcases Relation.ReflTransGen.cases_head hxy with h | ⟨m, ⟨a, d, b, hs, -⟩, -⟩
    · exact h
    · rw [hx] at hs; cases hs
  rcases Rch.total h1 h with h3 | h3
  · exact stuck h2 h3
  · exact (stuck hi h3).symm

theorem root_spec (j : Fin k) :
    Rch G F j (root G F j) ∧ spl G F (root G F j) = none := by
  obtain ⟨i, h1, h2⟩ := exists_root (G := G) (F := F) j
  rw [root_eq h1 h2]; exact ⟨h1, h2⟩

/-- **The territories after a phase** (UPDATE-TOKEN). -/
noncomputable def next (G : MapGraph n) (F : Forest n k) : Forest n k where
  own v := root G F (F.own v)
  L i := (F.L i).flatMap (blk G F i)

theorem act_next (hF : Good G home F) (i : Fin k) :
    Act home (next G F) i ↔ Act home F i ∧ spl G F i = none := by
  constructor
  · intro h
    have h1 := root_spec (G := G) (F := F) (F.own (home i))
    have h2 : root G F (F.own (home i)) = i := h
    rw [h2] at h1
    exact ⟨h1.1.act hF (hF.own_act _), h1.2⟩
  · rintro ⟨h1, h2⟩
    change root G F (F.own (home i)) = i
    rw [show F.own (home i) = i from h1]
    exact root_eq .refl h2

/-- **[Das2007Map] Lemma 5.2**: the territories after a phase partition the graph again. -/
theorem good_next (hF : Good G home F) : Good G home (next G F) := by
  have hk := fun {i} (hi : Act home (next G F) i) =>
    let h := (act_next hF i).1 hi
    flat_keys hF h.1 (fun j hj _ => handed_keys hF j hj) (l := F.L i) (fun _ => False)
      (hF.nodup i h.1) (by simpa using hF.mem i h.1) (fun _ h => h) (by simp) (by simp)
  refine ⟨fun v => ?_, fun i hi => ?_, fun i hi => (hk hi).1, fun i hi κ => ?_⟩
  · have h := root_spec (G := G) (F := F) (F.own v)
    exact (act_next hF _).2 ⟨h.1.act hF (hF.own_act _), h.2⟩
  · have h := (act_next hF i).1 hi
    exact tour_flatMap G home _ (fun x hx => (blk_spec hF h.1
      (fun j hj _ => handed_keys hF j hj) hx).2.1) (hF.tour i h.1)
  · have h := (act_next hF i).1 hi
    refine ((hk hi).2 κ).trans ?_
    simp only [not_false_eq_true, and_true]
    refine and_congr_right fun _ => ⟨fun hr => root_eq hr h.2, fun hr => ?_⟩
    have := (root_spec (G := G) (F := F) (F.own (src home κ))).1
    rwa [show root G F (F.own (src home κ)) = i from hr] at this

/-! ## The territories are trees -/

theorem flat_tree (hF : Good G home F) {i : Fin k} (hi : Act home F i)
    (IH : ∀ d, Joins G F i d → TreeOK G (handed G F (F.own (opp G d).1)))
    (l : List (GItem n k)) (hl : ∀ x ∈ l, x ∈ F.L i) :
    nt (l.flatMap (blk G F i)) + 2 * (nodesOf l).length =
      nt l + 2 * (nodesOf (l.flatMap (blk G F i))).length ∧
    (SymT G l → SymT G (l.flatMap (blk G F i))) := by
  constructor
  · induction l with
    | nil => rfl
    | cons x l ih =>
      have h1 := ih fun y hy => hl y (by simp [hy])
      have h2 : nt (blk G F i x) + 2 * (nodesOf [x]).length =
          nt [x] + 2 * (nodesOf (blk G F i x)).length := by
        obtain ⟨b, κ⟩ := x
        cases κ with
        | node v => cases b <;> simp [blk, Nat.add_comm]
        | hom v => cases b <;> simp [blk, Nat.add_comm]
        | dart d =>
          cases b with
          | true => simp [blk, Nat.add_comm]
          | false =>
            by_cases hJ : Joins G F i d
            · have h3 := (IH d hJ).2
              have h4 : nodesOf ((true, Key.dart d) :: (handed G F (F.own (opp G d).1) ++
                  [(true, Key.dart (opp G d))])) = nodesOf (handed G F (F.own (opp G d).1)) := by
                simp [nodesOf, Key.asNode]
              have h5 : nt ((true, Key.dart d) :: (handed G F (F.own (opp G d).1) ++
                  [(true, Key.dart (opp G d))])) = nt (handed G F (F.own (opp G d).1)) + 2 := by
                simp [nt, isT, List.countP_cons]
              have h6 : nt [((false, Key.dart d) : GItem n k)] = 0 := by simp [nt, isT]
              have h7 : (nodesOf [((false, Key.dart d) : GItem n k)]).length = 0 := by
                simp [nodesOf, Key.asNode]
              simp only [blk, hJ, ite_true]
              rw [h4, h5, h6, h7]
              omega
            · simp [blk, hJ, Nat.add_comm]
      have e1 : nt (x :: l) = nt [x] + nt l := nt_append [x] l
      have e2 : nodesOf (x :: l) = nodesOf [x] ++ nodesOf l := nodesOf_append [x] l
      rw [List.flatMap_cons, nt_append, nodesOf_append, e1, e2, List.length_append,
        List.length_append]
      omega
  · intro hs d hd
    obtain ⟨x, hx, h⟩ := List.mem_flatMap.1 hd
    have plain : x = (true, .dart d) →
        (true, Key.dart (opp G d)) ∈ l.flatMap (blk G F i) := by
      rintro rfl
      exact List.mem_flatMap.2 ⟨_, hs d hx, by simp [blk]⟩
    obtain ⟨b, κ⟩ := x
    cases κ with
    | node v => cases b <;> simp [blk] at h
    | hom v => cases b <;> simp [blk] at h
    | dart e =>
      cases b with
      | true => simp only [blk, List.mem_singleton] at h; exact plain h.symm
      | false =>
        by_cases hJ : Joins G F i e
        · have hv := (hF.mem_dart hi (hl _ hx)).1
          simp only [blk, hJ, ite_true, List.mem_cons, List.mem_append, Prod.mk.injEq,
            Key.dart.injEq, true_and, List.not_mem_nil, or_false] at h
          refine List.mem_flatMap.2 ⟨_, hx, ?_⟩
          simp only [blk, hJ, ite_true, List.mem_cons, List.mem_append, Prod.mk.injEq,
            Key.dart.injEq, true_and, List.not_mem_nil, or_false]
          rcases h with rfl | h | rfl
          · exact Or.inr (Or.inr rfl)
          · exact Or.inr (Or.inl ((IH e hJ).1 d h))
          · exact Or.inl (opp_opp G hv)
        · simp [blk, hJ] at h

/-- **The territories are trees**, before the phase and in the lists handed over. -/
theorem handed_tree (hF : Good G home F) (hT : ∀ i, Act home F i → TreeOK G (F.L i)) :
    ∀ j, Act home F j → spl G F j ≠ none → TreeOK G (handed G F j) := by
  have : ∀ t j, T F j = t → Act home F j → spl G F j ≠ none → TreeOK G (handed G F j) := by
    intro t
    induction t using Nat.strong_induction_on with
    | _ t ih =>
      intro j hjt hj hs
      obtain ⟨⟨a, x, b⟩, hs⟩ := Option.ne_none_iff_exists'.1 hs
      obtain ⟨d, rfl, hL, -⟩ := spl_some hs
      have IH : ∀ d, Joins G F j d → TreeOK G (handed G F (F.own (opp G d).1)) := by
        rintro e ⟨h1, a', b', h2⟩
        exact ih _ (hjt ▸ h1) _ rfl (hF.own_act _) (by rw [h2]; simp)
      obtain ⟨h1, h2⟩ := flat_tree hF hj IH (b ++ a) (by
        intro x hx; rw [hL]; simp only [List.mem_append, List.mem_cons] at hx ⊢; tauto)
      obtain ⟨h3, h4⟩ := hT j hj
      rw [hL] at h3 h4
      rw [handed_eq hs]
      have e1 : nt (a ++ (false, Key.dart d) :: b) = nt (b ++ a) := by
        simp [nt, isT, List.countP_append, Nat.add_comm]
      have e2 : (nodesOf (a ++ (false, Key.dart d) :: b)).length = (nodesOf (b ++ a)).length := by
        simp [nodesOf, Key.asNode, Nat.add_comm]
      refine ⟨h2 fun e he => ?_, by omega⟩
      have := h3 e (by simp only [List.mem_append, List.mem_cons] at he ⊢; tauto)
      simp only [List.mem_append, List.mem_cons, Prod.mk.injEq, Bool.true_eq_false, false_and,
        false_or] at this ⊢
      tauto
  exact fun j hj => this _ j rfl hj

/-- **[Das2007Map] Lemma 5.2, item 1**: the territories after a phase are trees. -/
theorem tree_next (hF : Good G home F) (hT : ∀ i, Act home F i → TreeOK G (F.L i)) :
    ∀ i, Act home (next G F) i → TreeOK G ((next G F).L i) := by
  intro i hi
  have hi' := ((act_next hF i).1 hi).1
  obtain ⟨h1, h2⟩ := flat_tree hF hi' (fun d ⟨_, a, b, h⟩ =>
    handed_tree hF hT _ (hF.own_act _) (by rw [h]; simp)) (F.L i) fun _ h => h
  obtain ⟨h3, h4⟩ := hT i hi'
  exact ⟨h2 h3, by change nt ((F.L i).flatMap _) + 2 = 2 * (nodesOf ((F.L i).flatMap _)).length; omega⟩

end MobilityMatters.Survey.MapConstruction.MergeTree
