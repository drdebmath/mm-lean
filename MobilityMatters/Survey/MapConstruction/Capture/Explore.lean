module

public import MobilityMatters.Survey.MapConstruction.Capture.Program
public import MobilityMatters.Survey.MapConstruction.MergeTree.Explore

@[expose] public section

/-!
# Explore-and-Capture: the search of one agent in one phase

Hub task 6810.  The depth-first search of STEP 1 ([Das2007Map] p.45), seen from one agent: what its
list names, and what every step adds to it.  Which far ends count as free depends on the other
agents; here it is a hypothesis of the step.

| [Das2007Map] | Lean | status |
|---|---|---|
| §3 and p.45: the state of the search | `Look`, `look_init` | PROVED |
| the steps of the search | `Look.skip`, `Look.finish`, `Look.pop`, `Look.out`, `Look.push` | PROVED |
| Lemma 3.1, p.39: at the end the list is a closed walk that names every port of the territory once | `Expl` | PROVED (`Look.finish`) |
-/

namespace MobilityMatters.Survey.MapConstruction.Capture

open MergeTree

variable {n k : ℕ} {G : MapGraph n} {home : Fin k → Fin n}

/-- `g` is a walk from `h` to `e`, without repetition; it names the homebases on its nodes, and
only ports of its nodes. -/
structure Reg (G : MapGraph n) (home : Fin k → Fin n) (h : Fin n) (g : List (GItem n k))
    (e : Fin n) : Prop where
  tour : Tour G home h g e
  nodup : (keys g).Nodup
  hom : ∀ j, Key.hom j ∈ keys g ↔ Key.node (home j) ∈ keys g
  base : Key.node h ∈ keys g
  valid : ∀ d, Key.dart d ∈ keys g → d.2 < G.deg d.1 ∧ Key.node d.1 ∈ keys g

/-- The list names every port of its nodes. -/
def Full (G : MapGraph n) (g : List (GItem n k)) : Prop :=
  ∀ d : Fin n × ℕ, d.2 < G.deg d.1 → Key.node d.1 ∈ keys g → Key.dart d ∈ keys g

/-- The state of EXPLORE at the node `v`. -/
structure Look (G : MapGraph n) (home : Fin k → Fin n) (h : Fin n) (st : List (ℕ × ℕ)) (c : ℕ)
    (acc : List Item) (v : Fin n) (g : List (GItem n k)) : Prop where
  acc_eq : acc = g.map (proj G)
  reg : Reg G home h g v
  stack : ∃ us, Stk G h v st us ∧ (v :: us).Nodup ∧ (∀ u ∈ v :: us, Key.node u ∈ keys g) ∧
    ∀ d : Fin n × ℕ, d.2 < G.deg d.1 → Key.node d.1 ∈ keys g →
      (Key.dart d ∈ keys g ↔ ¬ Pend v c st us d)

/-- The result of EXPLORE. -/
structure Expl (G : MapGraph n) (home : Fin k → Fin n) (h : Fin n) (g : List (GItem n k)) :
    Prop where
  reg : Reg G home h g h
  full : Full G g

/-! ## New nodes -/

theorem homL_cases (v : Fin n) :
    (∃ j, home j = v ∧ homL home v = [(false, Key.hom j)]) ∨
      ((∀ j, home j ≠ v) ∧ homL home v = []) := by
  unfold homL
  by_cases h : ∃ j, home j = v
  · rw [dite_eq_left h]; exact Or.inl ⟨_, h.choose_spec, rfl⟩
  · rw [dite_eq_right h]; exact Or.inr ⟨fun j hj => h ⟨j, hj⟩, rfl⟩

/-- The entries for a new node. -/
noncomputable def newL (home : Fin k → Fin n) (v : Fin n) : List (GItem n k) :=
  (false, .node v) :: homL home v

theorem mem_newL (hinj : Function.Injective home) (v : Fin n) (κ : Key n k) :
    κ ∈ keys (newL home v) ↔ κ = .node v ∨ ∃ j, home j = v ∧ κ = .hom j := by
  rcases homL_cases (home := home) v with ⟨j, hj, h⟩ | ⟨h1, h⟩
  · simp only [newL, h, keys, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
      or_false]
    refine or_congr Iff.rfl ⟨fun e => ⟨j, hj, e⟩, ?_⟩
    rintro ⟨j', hj', rfl⟩
    rw [hinj (hj'.trans hj.symm)]
  · simp only [newL, h, keys, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
      or_false]
    exact ⟨Or.inl, fun h' => h'.elim id fun ⟨j, hj, _⟩ => absurd hj (h1 j)⟩

theorem newL_nodup (v : Fin n) : (keys (newL home v)).Nodup := by
  rcases homL_cases (home := home) v with ⟨j, hj, h⟩ | ⟨h1, h⟩ <;> simp [newL, h, keys]

theorem newL_tour (v : Fin n) :
    Tour G home v (newL home v) v := by
  rcases homL_cases (home := home) v with ⟨j, hj, h⟩ | ⟨h1, h⟩
  · rw [newL, h]; exact ⟨rfl, hj, by simp only [tgt, src]; exact hj⟩
  · rw [newL, h]; exact ⟨rfl, rfl⟩

theorem newL_proj (v : Fin n) (b : Bd) (hb : b.isHome = true ↔ ∃ j, home j = v) :
    (newL home v).map (proj G) = acc0 b := by
  unfold newL homL acc0
  by_cases h : ∃ j, home j = v
  · rw [dite_eq_left h, ite_eq_left (hb.2 h)]; rfl
  · rw [dite_eq_right h, ite_eq_right (fun h' => h (hb.1 h'))]; rfl

theorem dl_newL (v : Fin n) : dl (newL home v) = 0 := by
  rcases homL_cases (home := home) v with ⟨j, hj, h⟩ | ⟨h1, h⟩ <;> simp [newL, h]

theorem newL_flag (hinj : Function.Injective home) (v : Fin n) (f : Bool) (d : Fin n × ℕ) :
    (f, Key.dart d) ∉ newL home v := fun h => by
  have := (mem_newL hinj v (.dart d)).1 (List.mem_map_of_mem h)
  rcases this with h | ⟨_, _, h⟩ <;> cases h

theorem look_init (hinj : Function.Injective home) (v : Fin n) (b : Bd)
    (hb : b.isHome = true ↔ ∃ j, home j = v) :
    Look G home v [] 0 (acc0 b) v (newL home v) where
  acc_eq := (newL_proj v b hb).symm
  reg := by
    refine ⟨newL_tour v, newL_nodup v, fun j => ?_, (mem_newL hinj v _).2 (Or.inl rfl),
      fun d hd => ?_⟩
    · rw [mem_newL hinj, mem_newL hinj]
      simp only [reduceCtorEq, false_or, Key.hom.injEq, Key.node.injEq, and_false, exists_false,
        or_false]
      exact ⟨fun ⟨j', h, e⟩ => e ▸ h, fun h => ⟨j, h, rfl⟩⟩
    · rcases (mem_newL hinj v _).1 hd with h | ⟨_, _, h⟩ <;> cases h
  stack := by
    refine ⟨[], ⟨rfl, rfl⟩, by simp, fun u hu => ?_, fun d _ h2 => ?_⟩
    · simp only [List.mem_singleton] at hu; subst hu; exact (mem_newL hinj _ _).2 (Or.inl rfl)
    · have h3 : d.1 = v := by
        rcases (mem_newL hinj v _).1 h2 with h | ⟨_, _, h⟩
        · simpa using h
        · cases h
      refine ⟨fun h => ?_, fun h => (h ⟨h3, Nat.zero_le _⟩).elim⟩
      rcases (mem_newL hinj v _).1 h with h | ⟨_, _, h⟩ <;> cases h

theorem Reg.add {h v : Fin n} {g : List (GItem n k)} (hr : Reg G home h g v) (b : Bool)
    {x : ℕ} (hx : x < G.deg v) (hn : Key.dart (v, x) ∉ keys g) (hv : Key.node v ∈ keys g) :
    Reg G home h (g ++ [(b, .dart (v, x))]) (tgt G home (b, .dart (v, x))) where
  tour := (tour_append G home).2 ⟨v, hr.tour, rfl, rfl⟩
  nodup := by
    simp only [keys, List.map_append, List.map_cons, List.map_nil]
    rw [List.nodup_append]
    refine ⟨hr.nodup, by simp, fun κ hκ κ' hκ' => ?_⟩
    rw [List.mem_singleton] at hκ'
    subst hκ'
    rintro rfl
    exact hn hκ
  hom j := by simpa [keys] using hr.hom j
  base := by
    have := hr.base
    simp only [keys, List.map_append, List.mem_append] at this ⊢
    exact Or.inl this
  valid d hd := by
    have h1 := hr.valid d
    simp only [keys, List.map_append, List.mem_append, List.map_cons, List.map_nil,
      List.mem_singleton, Key.dart.injEq] at hd h1 hv ⊢
    rcases hd with hd | rfl
    · exact ⟨(h1 hd).1, Or.inl (h1 hd).2⟩
    · exact ⟨hx, Or.inl hv⟩

theorem Reg.dl_le {h v : Fin n} {g : List (GItem n k)} (hr : Reg G home h g v) :
    dl g ≤ Fintype.card (Darts G) :=
  (MergeTree.dl_le G hr.nodup (fun _ => True) (fun d hd => ⟨(hr.valid d hd).1, trivial⟩)).trans
    (Finset.card_le_univ _)

/-! ## The steps -/

section steps

variable {h v : Fin n} {st : List (ℕ × ℕ)} {c : ℕ} {acc : List Item} {g : List (GItem n k)}

theorem Look.here (hl : Look G home h st c acc v g) : Key.node v ∈ keys g := by
  obtain ⟨us, -, -, h3, -⟩ := hl.stack
  exact h3 v (by simp)

/-- The port back to the parent is skipped. -/
theorem Look.skip (hl : Look G home h st c acc v g) (hq : st.head?.map Prod.fst = some c) :
    Look G home h st (c + 1) acc v g := by
  obtain ⟨hacc, hreg, us, hstk, hnd, hmem, hpend⟩ := hl
  refine ⟨hacc, hreg, us, hstk, hnd, hmem, fun d h1 h2 => ?_⟩
  rw [hpend d h1 h2]
  cases st with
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

/-- EXPLORE ends at the homebase. -/
theorem Look.finish (hl : Look G home h [] c acc v g) (hc : ¬ c < G.deg v) :
    v = h ∧ Expl G home h g := by
  obtain ⟨hacc, hreg, us, hstk, hnd, hmem, hpend⟩ := hl
  simp only [Stk] at hstk
  obtain ⟨rfl, rfl⟩ := hstk
  refine ⟨rfl, hreg, fun d h1 h2 => (hpend d h1 h2).2 ?_⟩
  rintro ⟨h3, h4⟩
  rw [h3] at h1
  omega

/-- Back to the parent. -/
theorem Look.pop {q p : ℕ} (hl : Look G home h ((q, p) :: st) c acc v g) (hc : ¬ c < G.deg v) :
    ∃ u, G.port v q = some (u, p) ∧ Key.node u ∈ keys g ∧ Key.dart (v, q) ∉ keys g ∧
      Look G home h st (p + 1) (acc ++ [.tree q p]) u (g ++ [(true, .dart (v, q))]) := by
  obtain ⟨hacc, hreg, us, hstk, hnd, hmem, hpend⟩ := hl
  cases us with
  | nil => exact hstk.elim
  | cons u us =>
    obtain ⟨hp, hstk⟩ := hstk
    have hqd : q < G.deg v := (G.exists_port _ _).1 (by rw [hp]; rfl)
    have ho : opp G (v, q) = (u, p) := opp_of_port G hp
    have hvm : Key.node v ∈ keys g := hmem _ (by simp)
    have hnew : Key.dart (v, q) ∉ keys g := by
      rw [hpend _ hqd hvm]
      exact fun h' => h' (Or.inl ⟨rfl, Or.inr rfl⟩)
    have hreg' := hreg.add true hqd hnew hvm
    simp only [tgt, ho] at hreg'
    have hnode : ∀ w, Key.node w ∈ keys (g ++ [(true, Key.dart (v, q))]) ↔
        Key.node w ∈ keys g := by intro w; simp [keys]
    refine ⟨u, hp, hmem u (by simp), hnew, by simp [hacc, proj, ho], hreg', us, hstk,
      (List.nodup_cons.1 hnd).2, fun w hw => (hnode w).2 (hmem w (List.mem_cons_of_mem _ hw)),
      fun d h1 h2 => ?_⟩
    have h3 := hpend d h1 ((hnode _).1 h2)
    have h4 : Key.dart d ∈ keys (g ++ [(true, Key.dart (v, q))]) ↔
        Key.dart d ∈ keys g ∨ d = (v, q) := by simp [keys]
    rw [h4, h3]
    simp only [Pend]
    by_cases h5 : Pend u (p + 1) st us d
    · have h6 : d ≠ (v, q) := by
        rintro rfl
        exact (List.nodup_cons.1 hnd).1 h5.mem
      simp [h5, h6]
    · simp only [h5, or_false, not_false_eq_true, iff_true]
      by_cases h7 : d.1 = v
      · by_cases h8 : d.2 = q
        · exact Or.inr (Prod.ext h7 h8)
        · left
          rw [h7] at h1
          rintro ⟨-, h9⟩
          omega
      · exact Or.inl fun h' => h7 h'.1

/-- The ports left after `(v, c)` is done. -/
theorem Look.pend_succ (hl : Look G home h st c acc v g) (hc : c < G.deg v)
    (hq : st.head?.map Prod.fst ≠ some c) : Key.dart (v, c) ∉ keys g ∧
    ∃ us, Stk G h v st us ∧ (v :: us).Nodup ∧ (∀ u ∈ v :: us, Key.node u ∈ keys g) ∧
    ∀ d : Fin n × ℕ, d.2 < G.deg d.1 → Key.node d.1 ∈ keys g →
      (Pend v (c + 1) st us d ↔ ¬ (Key.dart d ∈ keys g ∨ d = (v, c))) := by
  obtain ⟨-, -, us, hstk, hnd, hmem, hpend⟩ := hl
  have hnew : Key.dart (v, c) ∉ keys g := by
    rw [hpend _ hc (hmem _ (by simp))]
    refine fun h' => h' ?_
    cases st with
    | nil => exact ⟨rfl, le_rfl⟩
    | cons x sk =>
      cases us with
      | nil => exact hstk.elim
      | cons u us => exact Or.inl ⟨rfl, Or.inl le_rfl⟩
  have hpend' : ∀ d : Fin n × ℕ, Pend v (c + 1) st us d ↔ Pend v c st us d ∧ d ≠ (v, c) := by
    intro d
    cases st with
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
  refine ⟨hnew, us, hstk, hnd, hmem, fun d h1 h2 => ?_⟩
  rw [hpend' d, hpend d h1 h2]
  tauto

/-- The far end of the port is taken: an edge out of the tree. -/
theorem Look.out (hl : Look G home h st c acc v g) (hc : c < G.deg v)
    (hq : st.head?.map Prod.fst ≠ some c) :
    Look G home h st (c + 1) (acc ++ [.out c (opp G (v, c)).2]) v
      (g ++ [(false, .dart (v, c))]) := by
  obtain ⟨hnew, us, hstk, hnd, hmem, hpend⟩ := hl.pend_succ hc hq
  have hreg' := hl.reg.add false hc hnew hl.here
  simp only [tgt, src] at hreg'
  have hnode : ∀ w, Key.node w ∈ keys (g ++ [(false, Key.dart (v, c))]) ↔
      Key.node w ∈ keys g := by intro w; simp [keys]
  refine ⟨by simp [hl.acc_eq, proj], hreg', us, hstk, hnd,
    fun w hw => (hnode w).2 (hmem w hw), fun d h1 h2 => ?_⟩
  have h4 : Key.dart d ∈ keys (g ++ [(false, Key.dart (v, c))]) ↔
      Key.dart d ∈ keys g ∨ d = (v, c) := by simp [keys]
  rw [h4, hpend d h1 ((hnode _).1 h2), not_not]

/-- The far end of the port is free: it becomes a node of the tree. -/
theorem Look.push (hinj : Function.Injective home) (hl : Look G home h st c acc v g)
    (hc : c < G.deg v) (hq : st.head?.map Prod.fst ≠ some c)
    (hfree : Key.node (opp G (v, c)).1 ∉ keys g) (b : Bd)
    (hb : b.isHome = true ↔ ∃ j, home j = (opp G (v, c)).1) :
    Look G home h (((opp G (v, c)).2, c) :: st) 0 (acc ++ .tree c (opp G (v, c)).2 :: acc0 b)
      (opp G (v, c)).1 (g ++ (true, .dart (v, c)) :: newL home (opp G (v, c)).1) := by
  obtain ⟨hnew, us, hstk, hnd, hmem, hpend⟩ := hl.pend_succ hc hq
  have hreg := hl.reg
  have hvm := hl.here
  have hback := port_back G (d := (v, c)) hc
  set u := (opp G (v, c)).1 with hu
  have hkey : ∀ κ, κ ∈ keys (g ++ (true, .dart (v, c)) :: newL home u) ↔
      κ ∈ keys g ∨ κ = .dart (v, c) ∨ κ = .node u ∨ ∃ j, home j = u ∧ κ = .hom j := by
    intro κ
    rw [← mem_newL hinj]
    simp [keys]
  have hnode : ∀ w, Key.node w ∈ keys (g ++ (true, .dart (v, c)) :: newL home u) ↔
      Key.node w ∈ keys g ∨ w = u := by intro w; rw [hkey]; simp
  have hdart : ∀ d, Key.dart d ∈ keys (g ++ (true, .dart (v, c)) :: newL home u) ↔
      Key.dart d ∈ keys g ∨ d = (v, c) := by intro d; rw [hkey]; simp
  have hhom : ∀ j, Key.hom j ∈ keys g → home j ≠ u := fun j hj h' =>
    hfree (h' ▸ (hreg.hom j).1 hj)
  have hreg' : Reg G home h (g ++ (true, .dart (v, c)) :: newL home u) u := by
    refine ⟨(tour_append G home).2 ⟨v, hreg.tour, rfl, newL_tour u⟩, ?_, fun j => ?_, ?_,
      fun d hd => ?_⟩
    · simp only [keys]
      rw [List.map_append, List.nodup_append]
      refine ⟨hreg.nodup, ?_, fun κ hκ κ' hκ' => ?_⟩
      · rw [List.map_cons, List.nodup_cons]
        refine ⟨fun h' => ?_, newL_nodup u⟩
        rcases (mem_newL hinj u _).1 h' with h' | ⟨_, _, h'⟩ <;> cases h'
      · rw [List.map_cons, List.mem_cons] at hκ'
        rintro rfl
        rcases hκ' with rfl | hκ'
        · exact hnew hκ
        · rcases (mem_newL hinj u _).1 hκ' with rfl | ⟨j, hj, rfl⟩
          · exact hfree hκ
          · exact hhom j hκ hj
    · rw [hkey, hnode, hreg.hom j]
      simp only [reduceCtorEq, false_or, Key.hom.injEq]
      exact or_congr Iff.rfl ⟨fun ⟨j', h1, h2⟩ => h2 ▸ h1, fun h' => ⟨j, h', rfl⟩⟩
    · exact (hnode _).2 (Or.inl hreg.base)
    · rcases (hdart d).1 hd with h1 | rfl
      · exact ⟨(hreg.valid d h1).1, (hnode _).2 (Or.inl (hreg.valid d h1).2)⟩
      · exact ⟨hc, (hnode _).2 (Or.inl hvm)⟩
  have humem : u ∉ v :: us := fun h' => hfree (hmem u h')
  refine ⟨?_, hreg', v :: us, ⟨hback, hstk⟩, List.nodup_cons.2 ⟨humem, hnd⟩, ?_, ?_⟩
  · rw [List.map_append, List.map_cons, newL_proj u b hb, hl.acc_eq]; rfl
  · intro w hw
    rcases List.mem_cons.1 hw with rfl | hw
    · exact (hnode _).2 (Or.inr rfl)
    · exact (hnode _).2 (Or.inl (hmem w hw))
  · intro d h1 h2
    rw [hdart]
    simp only [Pend, Nat.zero_le, true_or, and_true]
    rcases (hnode _).1 h2 with h3 | h3
    · have h4 : d.1 ≠ u := by intro h'; rw [h'] at h3; exact hfree h3
      rw [hpend d h1 h3]
      simp only [h4, false_or, not_not]
    · have h4 : Key.dart d ∉ keys g := by
        intro h'
        have := (hreg.valid d h').2
        rw [h3] at this
        exact hfree this
      have h5 : d ≠ (v, c) := by
        rintro rfl
        exact humem (by simp [← h3])
      simp [h3, h4, h5]

end steps

end MobilityMatters.Survey.MapConstruction.Capture
