module

public import MobilityMatters.Survey.MapConstruction.MergeTree.Progress

@[expose] public section

/-!
# MERGE-TREE: the procedure EXPLORE

Hub task 6809.  Every agent marks the free nodes it finds by depth-first search; a marked far end
gives an edge out of the tree.

| [Das2007Map] | Lean | status |
|---|---|---|
| §3: the invariant of the search | `EG`, `explore_init`, `explore_step` | PROVED |
| §3: at most two moves for every port of the own territory (part of Theorem 5.3, p.45) | `EInv` (`m ≤ 2 * dl g`), `dl_le_all` | PROVED |

Lemma 3.1 (p.39: every node is marked by one agent, whose tree edges form a tree) and the end of
the search are `good_first` and `explore_ends` in `TeamMergeTree.lean`.
-/

namespace MobilityMatters.Survey.MapConstruction.MergeTree

variable {n k : ℕ}

/-! ## The invariant of EXPLORE -/

/-- The entries without flags. -/
abbrev keys (g : List (GItem n k)) : List (Key n k) := g.map Prod.snd

/-- `g` is a walk of the agent `i` from its homebase to `e`, without repetition; it names no
other homebase, and only ports of nodes it names. -/
structure Reg (G : MapGraph n) (home : Fin k → Fin n) (i : Fin k) (g : List (GItem n k))
    (e : Fin n) : Prop where
  tour : Tour G home (home i) g e
  nodup : (keys g).Nodup
  hom : ∀ j, Key.hom j ∈ keys g ↔ j = i
  base : Key.node (home i) ∈ keys g
  valid : ∀ d, Key.dart d ∈ keys g → d.2 < G.deg d.1 ∧ Key.node d.1 ∈ keys g

/-- The ports still to be done, from the stack and the nodes on it. -/
def Pend : Fin n → ℕ → List (ℕ × ℕ) → List (Fin n) → Fin n × ℕ → Prop
  | v, c, [], _, d => d.1 = v ∧ c ≤ d.2
  | v, c, (q, p) :: st, u :: us, d => (d.1 = v ∧ (c ≤ d.2 ∨ d.2 = q)) ∨ Pend u (p + 1) st us d
  | _, _, _ :: _, [], _ => False

/-- The stack leads from `v` back to the homebase `h` through the nodes `us`. -/
def Stk (G : MapGraph n) (h : Fin n) : Fin n → List (ℕ × ℕ) → List (Fin n) → Prop
  | v, [], us => v = h ∧ us = []
  | v, (q, p) :: st, u :: us => G.port v q = some (u, p) ∧ Stk G h u st us
  | _, _ :: _, [] => False

theorem Pend.mem {v : Fin n} {c : ℕ} {st : List (ℕ × ℕ)} {us : List (Fin n)} {d : Fin n × ℕ}
    (h : Pend v c st us d) : d.1 ∈ v :: us := by
  induction st generalizing v c us with
  | nil => simp only [Pend] at h; simp [h.1]
  | cons x st ih =>
    obtain ⟨q, p⟩ := x
    cases us with
    | nil => exact h.elim
    | cons u us =>
      rcases h with h | h
      · simp [h.1]
      · exact List.mem_cons_of_mem _ (ih h)

/-- The ports back to the parents, for the nodes on the stack. -/
def BackT : Fin n → List (ℕ × ℕ) → List (Fin n) → Fin n × ℕ → Prop
  | v, (q, _) :: st, u :: us, d => d = (v, q) ∨ BackT u st us d
  | _, _, _, _ => False

/-- The tree edges go both ways, except for those back to the parents of the stack. -/
structure TreeSt (G : MapGraph n) (v : Fin n) (st : List (ℕ × ℕ)) (us : List (Fin n))
    (g : List (GItem n k)) : Prop where
  cnt : nt g + st.length + 2 = 2 * (nodesOf g).length
  both : ∀ d, (true, Key.dart d) ∈ g → (true, Key.dart (opp G d)) ∈ g ∨ BackT v st us (opp G d)
  back : ∀ d, BackT v st us d → (true, Key.dart (opp G d)) ∈ g

/-- The state of the procedure EXPLORE at the node `v`. -/
structure Look (G : MapGraph n) (home : Fin k → Fin n) (i : Fin k) (st : List (ℕ × ℕ)) (c : ℕ)
    (acc : List Item) (v : Fin n) (g : List (GItem n k)) : Prop where
  acc_eq : acc = g.map (proj G)
  reg : Reg G home i g v
  stack : ∃ us, TreeSt G v st us g ∧ Stk G (home i) v st us ∧ (v :: us).Nodup ∧ (∀ u ∈ v :: us, Key.node u ∈ keys g) ∧
    ∀ d : Fin n × ℕ, d.2 < G.deg d.1 → Key.node d.1 ∈ keys g →
      (Key.dart d ∈ keys g ↔ ¬ Pend v c st us d)

/-- The result of EXPLORE ([Das2007Map] Lemma 3.1). -/
structure Expl (G : MapGraph n) (home : Fin k → Fin n) (i : Fin k) (L : List Item)
    (g : List (GItem n k)) : Prop where
  acc_eq : L = g.map (proj G)
  reg : Reg G home i g (home i)
  tree : TreeOK G g
  full : ∀ d : Fin n × ℕ, d.2 < G.deg d.1 → Key.node d.1 ∈ keys g → Key.dart d ∈ keys g

/-- The invariant of one agent. -/
def EInv (G : MapGraph n) (home : Fin k → Fin n) (i : Fin k) (s : St) (v : Fin n) (e : Option ℕ)
    (m : ℕ) (g : List (GItem n k)) : Prop :=
  match s with
  | .look st c acc => Look G home i st c acc v g ∧ m ≤ 2 * dl g
  | .try st c acc => ∃ u, Look G home i st c acc u g ∧ c < G.deg u ∧
      st.head?.map Prod.fst ≠ some c ∧ v = (opp G (u, c)).1 ∧ e = some (opp G (u, c)).2 ∧
      m ≤ 2 * dl g + 1
  | .run L _ => Expl G home i L g

/-- The invariant of all agents: a node is marked if and only if some agent names it, no two
agents name the same node, and the far end of every port done is marked. -/
structure EG (G : MapGraph n) (home : Fin k → Fin n) (a : ACfg n k)
    (g : Fin k → List (GItem n k)) : Prop where
  inv : ∀ i, EInv G home i (a.st i) (a.loc i) (a.ent i) (a.mv i) (g i)
  mark : ∀ v, (a.bd v).1 = true ↔ ∃ i, Key.node v ∈ keys (g i)
  disj : ∀ v i j, Key.node v ∈ keys (g i) → Key.node v ∈ keys (g j) → i = j
  closed : ∀ i d, Key.dart d ∈ keys (g i) → (a.bd (opp G d).1).1 = true

variable {G : MapGraph n} {home : Fin k → Fin n}

theorem Reg.add {i : Fin k} {g : List (GItem n k)} {v : Fin n} (h : Reg G home i g v) (b : Bool)
    {x : ℕ} (hx : x < G.deg v) (hn : Key.dart (v, x) ∉ keys g) (hv : Key.node v ∈ keys g) :
    Reg G home i (g ++ [(b, .dart (v, x))]) (tgt G home (b, .dart (v, x))) where
  tour := (tour_append G home).2 ⟨v, h.tour, rfl, rfl⟩
  nodup := by
    simp only [keys, List.map_append, List.map_cons, List.map_nil]
    rw [List.nodup_append]
    refine ⟨h.nodup, by simp, fun κ hκ κ' hκ' => ?_⟩
    rw [List.mem_singleton] at hκ'
    subst hκ'
    rintro rfl
    exact hn hκ
  hom j := by
    have := h.hom j
    simp only [keys, List.map_append, List.mem_append] at this ⊢
    simpa using this
  base := by
    have := h.base
    simp only [keys, List.map_append, List.mem_append] at this ⊢
    exact Or.inl this
  valid d hd := by
    have h1 := h.valid d
    simp only [keys, List.map_append, List.mem_append, List.map_cons, List.map_nil,
      List.mem_singleton, Key.dart.injEq] at hd h1 hv ⊢
    rcases hd with hd | rfl
    · exact ⟨(h1 hd).1, Or.inl (h1 hd).2⟩
    · exact ⟨hx, Or.inl hv⟩

theorem TreeSt.out {v : Fin n} {st : List (ℕ × ℕ)} {us : List (Fin n)} {g : List (GItem n k)}
    (h : TreeSt G v st us g) (e : Fin n × ℕ) : TreeSt G v st us (g ++ [(false, .dart e)]) where
  cnt := by simpa [nt, isT, nodesOf, Key.asNode] using h.cnt
  both d hd := by
    have := h.both d (by simpa using hd)
    simpa using this
  back d hd := by simpa using h.back d hd

theorem TreeSt.pop {v u : Fin n} {q p : ℕ} {st : List (ℕ × ℕ)} {us : List (Fin n)}
    {g : List (GItem n k)} (h : TreeSt G v ((q, p) :: st) (u :: us) g)
    (_hp : G.port v q = some (u, p)) : TreeSt G u st us (g ++ [(true, .dart (v, q))]) where
  cnt := by
    have := h.cnt
    have e1 : nt [((true, Key.dart (v, q)) : GItem n k)] = 1 := rfl
    have e2 : (nodesOf [((true, Key.dart (v, q)) : GItem n k)]).length = 0 := rfl
    rw [List.length_cons] at this
    rw [nt_append, nodesOf_append, List.length_append, e1, e2]
    omega
  both d hd := by
    simp only [List.mem_append, List.mem_singleton, Prod.mk.injEq, Key.dart.injEq,
      true_and] at hd ⊢
    rcases hd with hd | rfl
    · rcases h.both d hd with h1 | h1 | h1
      · exact Or.inl (Or.inl h1)
      · exact Or.inl (Or.inr h1)
      · exact Or.inr h1
    · exact Or.inl (Or.inl (h.back _ (Or.inl rfl)))
  back d hd := by
    simp only [List.mem_append]
    exact Or.inl (h.back d (Or.inr hd))

theorem TreeSt.push {v : Fin n} {c : ℕ} {st : List (ℕ × ℕ)} {us : List (Fin n)}
    {g : List (GItem n k)} (h : TreeSt G v st us g) (hc : c < G.deg v) :
    TreeSt G (opp G (v, c)).1 (((opp G (v, c)).2, c) :: st) (v :: us)
      ((g ++ [(true, .dart (v, c))]) ++ [(false, .node (opp G (v, c)).1)]) where
  cnt := by
    have := h.cnt
    have e1 : nt [((true, Key.dart (v, c)) : GItem n k)] = 1 := rfl
    have e2 : (nodesOf [((true, Key.dart (v, c)) : GItem n k)]).length = 0 := rfl
    have e3 : nt [((false, Key.node (opp G (v, c)).1) : GItem n k)] = 0 := rfl
    have e4 : (nodesOf [((false, Key.node (opp G (v, c)).1) : GItem n k)]).length = 1 := rfl
    rw [nt_append, nt_append, nodesOf_append, nodesOf_append, List.length_append,
      List.length_append, List.length_cons, e1, e2, e3, e4]
    omega
  both d hd := by
    simp only [List.mem_append, List.mem_singleton, Prod.mk.injEq, Key.dart.injEq, reduceCtorEq,
      and_false, or_false, true_and] at hd ⊢
    rcases hd with hd | rfl
    · rcases h.both d hd with h1 | h1
      · exact Or.inl (Or.inl h1)
      · exact Or.inr (Or.inr h1)
    · exact Or.inr (Or.inl rfl)
  back d hd := by
    simp only [List.mem_append, List.mem_singleton, Prod.mk.injEq, Key.dart.injEq, reduceCtorEq,
      and_false, or_false, true_and]
    rcases hd with rfl | hd
    · exact Or.inr (opp_opp G (d := (v, c)) hc)
    · exact Or.inl (h.back d hd)

theorem dl_le_all {i : Fin k} {g : List (GItem n k)} {v : Fin n} (h : Reg G home i g v) :
    dl g ≤ Fintype.card (Darts G) :=
  (dl_le G h.nodup (fun _ => True) (fun d hd => ⟨(h.valid d hd).1, trivial⟩)).trans
    (Finset.card_le_univ _)

/-- The entry names a port. -/
def Item.isPort : Item → Bool
  | .out _ _ => true
  | .tree _ _ => true
  | _ => false

/-- The number of entries that name ports. -/
def np (l : List Item) : ℕ := l.countP Item.isPort

theorem np_proj (g : List (GItem n k)) : np (g.map (proj G)) = dl g := by
  induction g with
  | nil => rfl
  | cons x l ih =>
    obtain ⟨b, κ⟩ := x
    unfold np at *
    cases κ <;> cases b <;> simp [proj, ih, Item.isPort, List.countP_cons]

/-- What is left to do in EXPLORE. -/
def meas (D : ℕ) : St → ℕ
  | .look st c acc => 3 * (D - np acc) + if st.head?.map Prod.fst = some c then 2 else 1
  | .try _ _ acc => 3 * (D - np acc)
  | .run _ _ => 0

/-- How the invariant of all agents follows from that of the agent that acted. -/
theorem EG.upd {a a' : ACfg n k} {g : Fin k → List (GItem n k)} (h : EG G home a g) (i : Fin k)
    (gi : List (GItem n k)) (hne : ∀ j, j ≠ i → a'.st j = a.st j ∧ a'.loc j = a.loc j ∧
      a'.ent j = a.ent j ∧ a'.mv j = a.mv j)
    (hi : EInv G home i (a'.st i) (a'.loc i) (a'.ent i) (a'.mv i) gi)
    (hm : ∀ v, (a'.bd v).1 = true ↔ (a.bd v).1 = true ∨ Key.node v ∈ keys gi)
    (hsub : ∀ v, Key.node v ∈ keys (g i) → Key.node v ∈ keys gi)
    (hnew : ∀ v, Key.node v ∈ keys gi → Key.node v ∈ keys (g i) ∨ ¬ (a.bd v).1 = true)
    (hc : ∀ d, Key.dart d ∈ keys gi → Key.dart d ∈ keys (g i) ∨ (a'.bd (opp G d).1).1 = true) :
    EG G home a' (Function.update g i gi) where
  inv j := by
    by_cases hj : j = i
    · subst hj; simpa using hi
    · obtain ⟨h1, h2, h3, h4⟩ := hne j hj
      simpa [hj, h1, h2, h3, h4] using h.inv j
  mark v := by
    rw [hm, h.mark]
    constructor
    · rintro (⟨j, hj⟩ | hv)
      · refine ⟨j, ?_⟩
        by_cases hji : j = i
        · subst hji; simpa using hsub v hj
        · simpa [hji] using hj
      · exact ⟨i, by simpa using hv⟩
    · rintro ⟨j, hj⟩
      by_cases hji : j = i
      · subst hji; exact Or.inr (by simpa using hj)
      · exact Or.inl ⟨j, by simpa [hji] using hj⟩
  disj v j j' hj hj' := by
    have key : ∀ j, j ≠ i → Key.node v ∈ keys (g j) → Key.node v ∈ keys gi → False := by
      intro j hji h1 h2
      rcases hnew v h2 with h3 | h3
      · exact hji (h.disj v j i h1 h3)
      · exact h3 ((h.mark v).2 ⟨j, h1⟩)
    by_cases h1 : j = i <;> by_cases h2 : j' = i
    · rw [h1, h2]
    · subst h1
      rw [Function.update_self] at hj
      rw [Function.update_of_ne h2] at hj'
      exact (key j' h2 hj' hj).elim
    · subst h2
      rw [Function.update_self] at hj'
      rw [Function.update_of_ne h1] at hj
      exact (key j h1 hj hj').elim
    · rw [Function.update_of_ne h1] at hj
      rw [Function.update_of_ne h2] at hj'
      exact h.disj v j j' hj hj'
  closed j d hd := by
    by_cases hj : j = i
    · subst hj
      rw [Function.update_self] at hd
      rcases hc d hd with h1 | h1
      · exact (hm _).2 (Or.inl (h.closed _ d h1))
      · exact h1
    · rw [Function.update_of_ne hj] at hd
      exact (hm _).2 (Or.inl (h.closed _ d hd))

theorem astep_run (st : List Item → Prog) (a : ACfg n k) (i : Fin k) {L : List Item} {P : Prog}
    (h : a.st i = .run L P) : (∃ P', (astep G st a i).st i = .run L P') ∧
      ∀ v, ((astep G st a i).bd v).1 = (a.bd v).1 := by
  have key : (∃ P', (mact st (.run L P) (G.deg (a.loc i)) (a.bd (a.loc i)) (a.ent i)).1 =
      .run L P') ∧ (mact st (.run L P) (G.deg (a.loc i)) (a.bd (a.loc i)) (a.ent i)).2.1.1 =
      (a.bd (a.loc i)).1 := by
    cases P with
    | stop m => simp [mact]
    | go p P => simp [mact]
    | put s P => simp [mact]
    | read g f => simp only [mact]; split_ifs <;> simp
  refine ⟨by simpa [astep, h] using key.1, fun v => ?_⟩
  by_cases hv : v = a.loc i
  · subst hv; simpa [astep, h] using key.2
  · simp [astep, hv]

/-- **One step of EXPLORE**: the invariant is kept, and less is left to do. -/
theorem explore_step (st : List Item → Prog) {a : ACfg n k} {g : Fin k → List (GItem n k)}
    (h : EG G home a g) (i : Fin k) : ∃ g', EG G home (astep G st a i) g' ∧
      ((∀ L P, a.st i ≠ .run L P) →
        meas (Fintype.card (Darts G)) ((astep G st a i).st i) <
          meas (Fintype.card (Darts G)) (a.st i) ∧ bset (astep G st a i) = bset a ∧
        ∀ L P, (astep G st a i).st i = .run L P → P = st L ∧ (astep G st a i).loc i = home i ∧
          (astep G st a i).mv i ≤ 2 * Fintype.card (Darts G)) := by
  have hne := fun j (hj : j ≠ i) => astep_ne G st a i hj
  have hI := h.inv i
  have syms : ∀ {b : Bool}, (astep G st a i).bd = Function.update a.bd (a.loc i)
      (b, (a.bd (a.loc i)).2) → bset (astep G st a i) = bset a := by
    intro b hb
    ext ⟨v, s⟩
    by_cases hv : v = a.loc i
    · subst hv; simp [bset, hb]
    · simp [bset, hb, hv]
  cases hs : a.st i with
  | run L P =>
    obtain ⟨⟨P', h1⟩, h2⟩ := astep_run (G := G) st a i hs
    refine ⟨g, ?_, fun h' => absurd rfl (h' L P)⟩
    rw [← Function.update_eq_self i g]
    refine h.upd i (g i) hne ?_ (fun v => ?_) (fun _ h => h) (fun _ h => Or.inl h)
      (fun _ h => Or.inl h)
    · rw [h1]; rw [hs] at hI; exact hI
    · rw [h2]
      exact ⟨Or.inl, fun h' => h'.elim id fun h' => (h.mark v).2 ⟨i, h'⟩⟩
  | look sk c acc =>
    rw [hs] at hI
    obtain ⟨⟨hacc, hreg, us, htr, hstk, hnd, hmem, hpend⟩, hmv⟩ := hI
    have markself : ∀ gi : List (GItem n k), (∀ v, Key.node v ∈ keys gi → Key.node v ∈ keys (g i)) →
        ∀ v, (a.bd v).1 = true ↔ (a.bd v).1 = true ∨ Key.node v ∈ keys gi := fun gi hgi v =>
      ⟨Or.inl, fun h' => h'.elim id fun h' => (h.mark v).2 ⟨i, hgi v h'⟩⟩
    by_cases hc : c < G.deg (a.loc i)
    · by_cases hq : sk.head?.map Prod.fst = some c
      · -- the port back to the parent is skipped
        have e : (astep G st a i).st i = .look sk (c + 1) acc ∧ (astep G st a i).loc i = a.loc i ∧
            (astep G st a i).mv i = a.mv i ∧ (astep G st a i).bd = a.bd := by
          simp [astep, hs, mact, hc, hq, dest]
        obtain ⟨e1, e2, e3, e4⟩ := e
        refine ⟨Function.update g i (g i), h.upd i (g i) hne ?_ (by rw [e4]; exact markself _ fun _ h => h)
          (fun _ h => h) (fun _ h => Or.inl h) (fun _ h => Or.inl h), fun _ => ⟨?_, ?_, ?_⟩⟩
        · rw [e1, e2, e3]
          refine ⟨⟨hacc, hreg, us, htr, hstk, hnd, hmem, fun d h1 h2 => ?_⟩, hmv⟩
          rw [hpend d h1 h2]
          cases sk with
          | nil => simp at hq
          | cons x sk =>
            obtain ⟨q, p⟩ := x
            simp only [List.head?_cons, Option.map_some, Option.some.injEq] at hq
            subst hq
            cases us with
            | nil => exact hstk.elim
            | cons u us =>
              simp only [Pend]
              have : (q ≤ d.2 ∨ d.2 = q) ↔ (q + 1 ≤ d.2 ∨ d.2 = q) := by omega
              rw [this]
        · rw [e1]; simp only [meas, hq]
          rw [ite_eq_right (by simp)]
          simp
        · exact syms (b := (a.bd (a.loc i)).1) (by rw [e4]; simp)
        · rw [e1]; intro L P h'; cases h'
      · -- the port `c` is tried
        have hp := port_opp G (d := (a.loc i, c)) hc
        simp only at hp
        have e : (astep G st a i).st i = .try sk c acc ∧
            (astep G st a i).loc i = (opp G (a.loc i, c)).1 ∧
            (astep G st a i).ent i = some (opp G (a.loc i, c)).2 ∧
            (astep G st a i).mv i = a.mv i + 1 ∧ (astep G st a i).bd = a.bd := by
          simp [astep, hs, mact, hc, hq, dest, hp]
        obtain ⟨e1, e2, e3, e4, e5⟩ := e
        refine ⟨Function.update g i (g i), h.upd i (g i) hne ?_ (by rw [e5]; exact markself _ fun _ h => h)
          (fun _ h => h) (fun _ h => Or.inl h) (fun _ h => Or.inl h), fun _ => ⟨?_, ?_, ?_⟩⟩
        · rw [e1, e2, e3, e4]
          exact ⟨a.loc i, ⟨hacc, hreg, us, htr, hstk, hnd, hmem, hpend⟩, hc, hq, rfl, rfl, by omega⟩
        · rw [e1]; simp [meas, hq]
        · exact syms (b := (a.bd (a.loc i)).1) (by rw [e5]; simp)
        · rw [e1]; intro L P h'; cases h'
    · cases sk with
      | nil =>
        -- EXPLORE ends
        simp only [Stk] at hstk
        obtain ⟨hh, rfl⟩ := hstk
        have e : (astep G st a i).st i = .run acc (st acc) ∧ (astep G st a i).loc i = a.loc i ∧
            (astep G st a i).mv i = a.mv i ∧ (astep G st a i).bd = a.bd := by
          simp [astep, hs, mact, hc, dest]
        obtain ⟨e1, e2, e3, e4⟩ := e
        refine ⟨Function.update g i (g i), h.upd i (g i) hne ?_ (by rw [e4]; exact markself _ fun _ h => h)
          (fun _ h => h) (fun _ h => Or.inl h) (fun _ h => Or.inl h), fun _ => ⟨?_, ?_, ?_⟩⟩
        · rw [e1]
          refine ⟨hacc, hh ▸ hreg, ⟨fun d hd => (htr.both d hd).resolve_right id, htr.cnt⟩,
            fun d h1 h2 => (hpend d h1 h2).2 ?_⟩
          rintro ⟨h3, h4⟩
          rw [h3] at h1
          omega
        · rw [e1]; simp only [meas]; split_ifs <;> omega
        · exact syms (b := (a.bd (a.loc i)).1) (by rw [e4]; simp)
        · rw [e1]; intro L P h'
          cases h'
          have := dl_le_all hreg
          exact ⟨rfl, by rw [e2, hh], by rw [e3]; omega⟩
      | cons x sk =>
        -- back to the parent
        obtain ⟨q, p⟩ := x
        cases us with
        | nil => exact hstk.elim
        | cons u us =>
          obtain ⟨hp, hstk⟩ := hstk
          have hqd : q < G.deg (a.loc i) := (G.exists_port _ _).1 (by rw [hp]; rfl)
          have ho : opp G (a.loc i, q) = (u, p) := opp_of_port G hp
          have hvm : Key.node (a.loc i) ∈ keys (g i) := hmem _ (by simp)
          have hnew : Key.dart (a.loc i, q) ∉ keys (g i) := by
            rw [hpend _ hqd hvm]
            exact fun h' => h' (Or.inl ⟨rfl, Or.inr rfl⟩)
          have hreg' := hreg.add true hqd hnew hvm
          simp only [tgt, ho] at hreg'
          have e : (astep G st a i).st i = .look sk (p + 1) (acc ++ [.tree q p]) ∧
              (astep G st a i).loc i = u ∧
              (astep G st a i).mv i = a.mv i + 1 ∧ (astep G st a i).bd = a.bd := by
            simp [astep, hs, mact, hc, dest, hp]
          obtain ⟨e1, e2, e3, e4⟩ := e
          have hacc' : acc ++ [.tree q p] =
              (g i ++ [(true, Key.dart (a.loc i, q))]).map (proj G) := by
            simp [hacc, proj, ho]
          have hdl := dl_le_all hreg'
          have hnode : ∀ v, Key.node v ∈ keys (g i ++ [(true, Key.dart (a.loc i, q))]) ↔
              Key.node v ∈ keys (g i) := by intro v; simp [keys]
          refine ⟨Function.update g i (g i ++ [(true, .dart (a.loc i, q))]), h.upd i _ hne ?_
            (by rw [e4]; exact markself _ fun v h => (hnode v).1 h) (fun v h => (hnode v).2 h)
            (fun v h => Or.inl ((hnode v).1 h)) (fun d hd => ?_), fun _ => ⟨?_, ?_, ?_⟩⟩
          · rw [e1, e2, e3]
            refine ⟨⟨hacc', hreg', us, htr.pop hp, hstk, (List.nodup_cons.1 hnd).2,
              fun w hw => (hnode w).2 (hmem w (List.mem_cons_of_mem _ hw)), fun d h1 h2 => ?_⟩, ?_⟩
            · have h3 := hpend d h1 ((hnode _).1 h2)
              have h4 : Key.dart d ∈ keys (g i ++ [(true, Key.dart (a.loc i, q))]) ↔
                  Key.dart d ∈ keys (g i) ∨ d = (a.loc i, q) := by simp [keys]
              rw [h4, h3]
              simp only [Pend]
              by_cases h5 : Pend u (p + 1) sk us d
              · have h6 : d ≠ (a.loc i, q) := by
                  rintro rfl
                  exact (List.nodup_cons.1 hnd).1 h5.mem
                simp [h5, h6]
              · simp only [h5, or_false, not_false_eq_true, iff_true]
                by_cases h7 : d.1 = a.loc i
                · by_cases h8 : d.2 = q
                  · exact Or.inr (Prod.ext h7 h8)
                  · left
                    rw [h7] at h1
                    rintro ⟨-, h9⟩
                    omega
                · exact Or.inl fun h' => h7 h'.1
            · simp only [dl_append, dl_dart, dl_nil]; omega
          · simp only [keys, List.map_append, List.mem_append, List.map_cons, List.map_nil,
              List.mem_singleton, Key.dart.injEq] at hd
            rcases hd with hd | rfl
            · exact Or.inl hd
            · right
              rw [ho, e4, h.mark]
              exact ⟨i, hmem u (by simp)⟩
          · rw [e1, hacc', hacc]
            simp only [meas, np_proj]
            simp only [dl_append, dl_dart, dl_nil] at hdl ⊢
            split_ifs <;> omega
          · exact syms (b := (a.bd (a.loc i)).1) (by rw [e4]; simp)
          · rw [e1]; intro L P h'; cases h'
  | «try» sk c acc =>
    rw [hs] at hI
    obtain ⟨v, ⟨hacc, hreg, us, htr, hstk, hnd, hmem, hpend⟩, hc, hq, hl, hent, hmv⟩ := hI
    have hvm : Key.node v ∈ keys (g i) := hmem _ (by simp)
    have hnew : Key.dart (v, c) ∉ keys (g i) := by
      rw [hpend _ hc hvm]
      refine fun h' => h' ?_
      cases sk with
      | nil => exact ⟨rfl, le_rfl⟩
      | cons x sk =>
        cases us with
        | nil => exact hstk.elim
        | cons u us => exact Or.inl ⟨rfl, Or.inl le_rfl⟩
    have hback := port_back G (d := (v, c)) hc
    -- the ports left after `(v, c)` is done
    have hpend' : ∀ d : Fin n × ℕ, Pend v (c + 1) sk us d ↔ Pend v c sk us d ∧ d ≠ (v, c) := by
      intro d
      cases sk with
      | nil =>
        simp only [Pend, ne_eq, Prod.ext_iff]
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨⟨h1, by omega⟩, fun h' => by omega⟩
        · rintro ⟨⟨h1, h2⟩, h3⟩
          exact ⟨h1, by have : d.2 ≠ c := fun h' => h3 ⟨h1, h'⟩
                        omega⟩
      | cons x sk =>
        obtain ⟨q, p⟩ := x
        cases us with
        | nil => exact hstk.elim
        | cons u us =>
          simp only [List.head?_cons, Option.map_some, ne_eq, Option.some.injEq] at hq
          simp only [Pend, ne_eq]
          constructor
          · rintro (⟨h1, h2⟩ | h1)
            · refine ⟨Or.inl ⟨h1, by omega⟩, ?_⟩
              rintro rfl
              simp only at h2
              omega
            · refine ⟨Or.inr h1, ?_⟩
              rintro rfl
              exact (List.nodup_cons.1 hnd).1 h1.mem
          · rintro ⟨⟨h1, h2⟩ | h1, h3⟩
            · have : d.2 ≠ c := fun h' => h3 (Prod.ext h1 h')
              exact Or.inl ⟨h1, by omega⟩
            · exact Or.inr h1
    by_cases hmk : (a.bd (a.loc i)).1 = true
    · -- the far end is marked: an edge out of the tree
      have hreg' := hreg.add false hc hnew hvm
      simp only [tgt, src] at hreg'
      have e : (astep G st a i).st i = .look sk (c + 1) (acc ++ [.out c (opp G (v, c)).2]) ∧
          (astep G st a i).loc i = v ∧
          (astep G st a i).mv i = a.mv i + 1 ∧ (astep G st a i).bd = a.bd := by
        rw [← hl] at hback
        simp [astep, hs, mact, hmk, hent, dest, hback]
      obtain ⟨e1, e2, e3, e4⟩ := e
      have hacc' : acc ++ [.out c (opp G (v, c)).2] =
          (g i ++ [(false, Key.dart (v, c))]).map (proj G) := by simp [hacc, proj]
      have hdl := dl_le_all hreg'
      have hnode : ∀ w, Key.node w ∈ keys (g i ++ [(false, Key.dart (v, c))]) ↔
          Key.node w ∈ keys (g i) := by intro w; simp [keys]
      refine ⟨Function.update g i (g i ++ [(false, .dart (v, c))]), h.upd i _ hne ?_ (fun w => ?_)
        (fun v h => (hnode v).2 h) (fun v h => Or.inl ((hnode v).1 h)) (fun d hd => ?_),
        fun _ => ⟨?_, ?_, ?_⟩⟩
      · rw [e1, e2, e3]
        refine ⟨⟨hacc', hreg', us, htr.out _, hstk, hnd, fun w hw => (hnode w).2 (hmem w hw),
          fun d h1 h2 => ?_⟩, ?_⟩
        · have h4 : Key.dart d ∈ keys (g i ++ [(false, Key.dart (v, c))]) ↔
              Key.dart d ∈ keys (g i) ∨ d = (v, c) := by simp [keys]
          rw [h4, hpend d h1 ((hnode _).1 h2), hpend' d]
          tauto
        · simp only [dl_append, dl_dart, dl_nil]; omega
      · rw [e4, hnode]
        exact ⟨Or.inl, fun h' => h'.elim id fun h' => (h.mark w).2 ⟨i, h'⟩⟩
      · simp only [keys, List.map_append, List.mem_append, List.map_cons, List.map_nil,
          List.mem_singleton, Key.dart.injEq] at hd
        rcases hd with hd | rfl
        · exact Or.inl hd
        · right; rw [e4, ← hl]; exact hmk
      · rw [e1, hacc', hacc]
        simp only [meas, np_proj]
        simp only [dl_append, dl_dart, dl_nil] at hdl ⊢
        split_ifs <;> omega
      · exact syms (b := (a.bd (a.loc i)).1) (by rw [e4]; simp)
      · rw [e1]; intro L P h'; cases h'
    · -- the far end is free: it is marked and becomes a node of the tree
      have hreg0 := hreg.add true hc hnew hvm
      simp only [tgt] at hreg0
      have e : (astep G st a i).st i = .look (((opp G (v, c)).2, c) :: sk) 0
            (acc ++ [.tree c (opp G (v, c)).2, .node]) ∧ (astep G st a i).loc i = a.loc i ∧
          (astep G st a i).mv i = a.mv i ∧
          (astep G st a i).bd = Function.update a.bd (a.loc i) (true, (a.bd (a.loc i)).2) := by
        simp [astep, hs, mact, hmk, hent, dest]
      obtain ⟨e1, e2, e3, e4⟩ := e
      set u := a.loc i with hu
      have hfree : ∀ j, Key.node u ∉ keys (g j) := fun j hj => hmk ((h.mark _).2 ⟨j, hj⟩)
      let gi : List (GItem n k) := (g i ++ [(true, .dart (v, c))]) ++ [(false, .node u)]
      have hnode : ∀ w, Key.node w ∈ keys gi ↔ Key.node w ∈ keys (g i) ∨ w = u := by
        intro w; simp [keys, gi]
      have hdart : ∀ d, Key.dart d ∈ keys gi ↔ Key.dart d ∈ keys (g i) ∨ d = (v, c) := by
        intro d; simp [keys, gi]
      have hdlg : dl gi = dl (g i) + 1 := by simp [gi]
      have hreg' : Reg G home i gi u := by
        refine ⟨(tour_append G home).2 ⟨u, ?_, rfl, rfl⟩, ?_, fun j => ?_, ?_, fun d hd => ?_⟩
        · rw [hl]; exact hreg0.tour
        · simp only [gi, keys]
          rw [List.map_append, List.nodup_append]
          refine ⟨hreg0.nodup, by simp, fun κ hκ κ' hκ' => ?_⟩
          simp only [List.map_cons, List.map_nil, List.mem_singleton] at hκ'
          subst hκ'
          rintro rfl
          refine hfree i ?_
          simpa [keys] using hκ
        · rw [← hreg.hom j]; simp [keys, gi]
        · exact (hnode _).2 (Or.inl hreg.base)
        · rcases (hdart d).1 hd with h1 | rfl
          · exact ⟨(hreg.valid d h1).1, (hnode _).2 (Or.inl (hreg.valid d h1).2)⟩
          · exact ⟨hc, (hnode _).2 (Or.inl hvm)⟩
      have hacc' : acc ++ [.tree c (opp G (v, c)).2, .node] = gi.map (proj G) := by
        simp [hacc, proj, gi]
      have hdl := dl_le_all hreg'
      have humem : u ∉ v :: us := fun h' => hfree i (hmem u h')
      refine ⟨Function.update g i gi, h.upd i _ hne ?_ (fun w => ?_)
        (fun v h => (hnode v).2 (Or.inl h)) (fun w hw => ?_) (fun d hd => ?_),
        fun _ => ⟨?_, ?_, ?_⟩⟩
      · rw [e1, e2, e3]
        refine ⟨⟨hacc', hreg', v :: us, by have := htr.push hc; rw [← hl] at this; exact this, ⟨?_, hstk⟩, List.nodup_cons.2 ⟨humem, hnd⟩, ?_, ?_⟩, by omega⟩
        · rw [hl]; exact hback
        · intro w hw
          rcases List.mem_cons.1 hw with rfl | hw
          · exact (hnode _).2 (Or.inr rfl)
          · exact (hnode _).2 (Or.inl (hmem w hw))
        · intro d h1 h2
          rw [hdart]
          simp only [Pend, Nat.zero_le, true_or, and_true]
          rcases (hnode _).1 h2 with h3 | h3
          · have h4 : d.1 ≠ u := by intro h'; rw [h'] at h3; exact hfree i h3
            rw [hpend d h1 h3, hpend' d]
            simp only [h4, false_or]
            tauto
          · have h4 : Key.dart d ∉ keys (g i) := by
              intro h'
              have := (hreg.valid d h').2
              rw [h3] at this
              exact hfree i this
            have h5 : d ≠ (v, c) := by
              rintro rfl
              exact humem (by simp [← h3])
            simp [h3, h4, h5]
      · rw [e4, hnode]
        by_cases hw : w = u
        · subst hw; simp
        · rw [Function.update_of_ne hw]
          simp only [hw, or_false]
          exact ⟨Or.inl, fun h' => h'.elim id fun h' => (h.mark w).2 ⟨i, h'⟩⟩
      · rcases (hnode w).1 hw with h1 | rfl
        · exact Or.inl h1
        · exact Or.inr hmk
      · rcases (hdart d).1 hd with h1 | rfl
        · exact Or.inl h1
        · right; rw [e4, ← hl]; simp
      · rw [e1, hacc', hacc]
        simp only [meas, np_proj]
        rw [hdlg] at hdl ⊢
        split_ifs <;> omega
      · exact syms e4
      · rw [e1]; intro L P h'; cases h'

theorem explore_init (hinj : Function.Injective home) :
    EG G home (ainit home) (fun i => [(false, .hom i), (false, .node (home i))]) where
  inv i := by
    refine ⟨⟨rfl, ⟨⟨rfl, rfl, rfl⟩, by simp [keys], fun j => by simp [keys], by simp [keys],
      fun d hd => by simp [keys] at hd⟩, [],
      ⟨rfl, fun d hd => by simp at hd, fun d hd => hd.elim⟩, ⟨rfl, rfl⟩, by simp, ?_, ?_⟩, Nat.zero_le _⟩
    · intro u hu; simp only [List.mem_singleton] at hu; subst hu; simp [keys, ainit]
    · intro d _ h2
      simp only [keys, List.map_cons, List.map_nil, List.mem_cons, reduceCtorEq, Key.node.injEq,
        List.not_mem_nil, or_false, false_or] at h2
      simp [keys, Pend, h2, ainit]
  mark v := by simp [ainit, keys, eq_comm]
  disj v i j h1 h2 := by
    simp only [keys, List.map_cons, List.map_nil, List.mem_cons, reduceCtorEq, Key.node.injEq,
      List.not_mem_nil, or_false, false_or] at h1 h2
    exact hinj (h1.symm.trans h2)
  closed i d hd := by simp [keys] at hd

end MobilityMatters.Survey.MapConstruction.MergeTree
