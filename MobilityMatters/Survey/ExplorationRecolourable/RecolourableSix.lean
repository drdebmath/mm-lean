module

public import MobilityMatters.Survey.ExplorationRecolourable.Recolourable
public import MobilityMatters.Survey.ExplorationRecolourable.ViewAgentRuns

@[expose] public section

/-!
# Recolourable nodes, an agent without memory, any graph: six colours (hub task #6818)

HAND-WRITTEN.  Theorem 1 of [Takahashi2025Recolorable] in the model `model_recolourable` of
`Recolourable.lean` (hub task #6814), which is used unchanged: the algorithm `A_Gen6` (Algorithm 2,
p. 7) explores every finite connected graph from every start, against every adversary, returns to the
start and stops.  The initial colour `init` is one of the six colours, as in the source (p. 5).

| Source | Lean name | Status |
|---|---|---|
| [Takahashi2025Recolorable] Algorithm 2, p. 7: the algorithm `A_Gen6` | `RecolourableSix.genRule`, `RecolourableSix.gen6` | DEFINED |
| [Takahashi2025Recolorable] Thm 1, p. 8: `A_Gen6` explores every graph | `RecolourableSix.gen6_solves` | PROVED |
| generated row `obligation_Takahashi2025Recolorable_recolourable_1` | `Takahashi2025Recolorable_recolourable_1_at_model` | PROVED; the row leaves the time `finite`, and the source has no time bound |
| generated row `obligation_optimal_memory_recolourable` | `optimal_memory_recolourable_at_model` | PROVED (the same statement as the row above; a `ViewAgent` has no state) |
| time of `A_Gen6`: every run has at most `1 + (2n-1)(4Δ+3)` steps | `RecolourableSix.gen6_runsWithin`, `RecolourableSix.gen6_time` | PROVED; **ours**, not in the source; no row; the literature was not searched for it |
| generated row `obligation_optimal_colours_recolourable` | none | STATED ONLY: its upper half is the first row; its lower half (three colours do not suffice) is [Hiraoka2026Block] Thm 13, computer-assisted |
| [Takahashi2025Recolorable] Note 1 (seven colours, never back to `init`), Thms 2 and 3 | none | NOT FORMALISED; no row here |
| an admitted instance, solved | `Recolourable.oneNode`, by `RecolourableSix.gen6_solves` | PROVED |
| an algorithm that fails: stop at once | `Recolourable.stopper_solves_iff` (`Recolourable.lean`) | PROVED |

**Deviations.**
* A request for a colour that no neighbour has ends the execution in the source (p. 5) and is a failure
  in the model.  The model is stricter; the proof shows that `A_Gen6` never makes such a request.
* The source leaves the rule on a node coloured `fin` open (p. 8).  Here it is `(fin, stop)`.  The proof
  shows that the agent never acts on such a node.

## The proof

The source simulates a semi-DFS (Algorithm 1, p. 6): a depth-first search whose return path is an
induced path.  `Ret` is the return path, head first.  `CI` describes the colours during one iteration:
the head `h`, the path `L` behind it, perhaps a node `u` found for the next extension, and the
neighbours of `h` marked `neigh`, which all have a neighbour on `L`.  `St` lists the six situations of
the agent: at the head in searching mode, at an `init` neighbour, at the head with a node found, at the
head in cleaning mode, at a `neigh` neighbour, and at the new head after backtracking.

*Coverage.*  Lemma 1 (p. 7) argues with the boundary node that was finished last.  Here this is a local
invariant (`CI.cover`): an unfinished neighbour of a finished node, off the path, has a neighbour on
the path.  When the path is empty, connectivity gives that all nodes are finished (`CI.all_fin`).

*Termination.*  `2 · #fin + |path|` grows by one in each iteration, as in Lemma 1, and an iteration has
at most `4Δ + 3` steps.  `St` carries this count.
-/

namespace MobilityMatters.Survey.ExplorationRecolourable

open MobilityMatters.Formalization

namespace RecolourableSix

/-! ## The algorithm -/

/-- **Algorithm 2** (p. 7).  The colours are `0 = init`, `1 = path`, `2 = fin`, `3 = head1`,
`4 = head2`, `5 = neigh`.  The rule on `fin` is not specified in the source. -/
def genRule (c : Fin 6) (M : Multiset (Fin 6)) : Fin 6 × ViewAct (Fin 6) :=
  if c = 0 then
    if 1 ∈ M then (5, .move 3) else if 3 ∈ M then (3, .move 3) else (3, .stay)
  else if c = 3 then
    if 0 ∈ M ∧ 3 ∉ M then (3, .move 0) else (4, .stay)
  else if c = 4 then
    if 5 ∈ M then (4, .move 5) else if 3 ∈ M then (1, .move 3)
    else if 1 ∈ M then (2, .move 1) else (2, .stop)
  else if c = 1 then (3, .stay)
  else if c = 5 then (0, .move 4)
  else (2, .stop)

/-- the agent of `A_Gen6` -/
def genAgent : ViewAgent (Fin 6) := ⟨0, genRule⟩

/-- `A_Gen6` with its palette of six colours -/
def gen6 : BoundedViewAgent := ⟨6, genAgent⟩

/-! ## The return path -/

/-- the return path, head first: an induced path that ends at the start -/
def Ret (w : GraphWorld) : List (Fin w.n) → Prop
  | [] => False
  | [s] => s = w.start
  | h :: p :: L => w.G.Adj h p ∧ h ∉ p :: L ∧ (∀ x ∈ L, ¬ w.G.Adj h x) ∧ Ret w (p :: L)

theorem Ret.not_mem {w : GraphWorld} {h : Fin w.n} {L : List (Fin w.n)} (r : Ret w (h :: L)) :
    h ∉ L := by
  cases L with
  | nil => exact List.not_mem_nil
  | cons p L => exact r.2.1

theorem Ret.nodup {w : GraphWorld} : ∀ {L : List (Fin w.n)}, Ret w L → L.Nodup
  | [], r => r.elim
  | [_], _ => List.nodup_singleton _
  | _ :: _ :: _, r => List.nodup_cons.2 ⟨r.2.1, r.2.2.2.nodup⟩

/-! ## The colours during an iteration -/

/-- **The colours during one iteration** (p. 8).  The head `h` has colour `x`, the nodes of `L` behind
it are `path`; `O` is the node found for the next extension, if there is one. -/
structure CI (w : GraphWorld) (col : Fin w.n → Fin 6) (x : Fin 6) (O : Option (Fin w.n))
    (h : Fin w.n) (L : List (Fin w.n)) : Prop where
  ret : Ret w (h :: L)
  head : col h = x
  path : ∀ v ∈ L, col v = 1
  found : ∀ u, O = some u → col u = 3 ∧ w.G.Adj h u ∧ u ∉ L ∧ ∀ z ∈ L, ¬ w.G.Adj u z
  rest : ∀ v, v ≠ h → v ∉ L → O ≠ some v →
    col v = 0 ∨ col v = 2 ∨ (col v = 5 ∧ w.G.Adj h v ∧ ∃ z ∈ L, w.G.Adj v z)
  cover : ∀ a b, w.G.Adj a b → col a = 2 → (col b = 0 ∨ col b = 5) → ∃ z ∈ h :: L, w.G.Adj b z

variable {w : GraphWorld} {col : Fin w.n → Fin 6} {x : Fin 6} {O : Option (Fin w.n)}
  {h : Fin w.n} {L : List (Fin w.n)}

/-- the four kinds of nodes -/
theorem CI.cls (I : CI w col x O h L) (v : Fin w.n) :
    (v = h ∧ col v = x) ∨ (v ∈ L ∧ col v = 1) ∨ (O = some v ∧ col v = 3) ∨
      (col v = 0 ∨ col v = 2 ∨ (col v = 5 ∧ w.G.Adj h v ∧ ∃ z ∈ L, w.G.Adj v z)) := by
  by_cases h1 : v = h
  · exact Or.inl ⟨h1, by rw [h1]; exact I.head⟩
  by_cases h2 : v ∈ L
  · exact Or.inr (Or.inl ⟨h2, I.path v h2⟩)
  by_cases h3 : O = some v
  · exact Or.inr (Or.inr (Or.inl ⟨h3, (I.found v h3).1⟩))
  exact Or.inr (Or.inr (Or.inr (I.rest v h1 h2 h3)))

theorem CI.of_one (I : CI w col x O h L) (hx : x ≠ 1) {v : Fin w.n} (hv : col v = 1) : v ∈ L := by
  rcases I.cls v with ⟨_, h1⟩ | ⟨h1, _⟩ | ⟨_, h1⟩ | h1 | h1 | ⟨h1, _⟩
  · exact (hx (h1.symm.trans hv)).elim
  · exact h1
  all_goals rw [hv] at h1; exact absurd h1 (by decide)

theorem CI.of_three (I : CI w col x O h L) {v : Fin w.n} (hv : col v = 3) :
    (v = h ∧ x = 3) ∨ O = some v := by
  rcases I.cls v with ⟨h0, h1⟩ | ⟨_, h1⟩ | ⟨h1, _⟩ | h1 | h1 | ⟨h1, _⟩
  · exact Or.inl ⟨h0, h1.symm.trans hv⟩
  · rw [hv] at h1; exact absurd h1 (by decide)
  · exact Or.inr h1
  all_goals rw [hv] at h1; exact absurd h1 (by decide)

theorem CI.of_four (I : CI w col x O h L) {v : Fin w.n} (hv : col v = 4) : v = h := by
  rcases I.cls v with ⟨h1, _⟩ | ⟨_, h1⟩ | ⟨_, h1⟩ | h1 | h1 | ⟨h1, _⟩
  · exact h1
  all_goals rw [hv] at h1; exact absurd h1 (by decide)

theorem CI.of_five (I : CI w col x O h L) (hx : x ≠ 5) {v : Fin w.n} (hv : col v = 5) :
    w.G.Adj h v ∧ ∃ z ∈ L, w.G.Adj v z := by
  rcases I.cls v with ⟨_, h1⟩ | ⟨_, h1⟩ | ⟨_, h1⟩ | h1 | h1 | ⟨_, h1⟩
  · exact (hx (h1.symm.trans hv)).elim
  all_goals first | exact h1 | (rw [hv] at h1; exact absurd h1 (by decide))

/-- the head gets another head colour, or `path` -/
theorem CI.setHead (I : CI w col x O h L) {y : Fin 6} (h0 : y ≠ 0) (h2 : y ≠ 2) (h5 : y ≠ 5) :
    CI w (Function.update col h y) y O h L := by
  have ho : ∀ v, v ≠ h → Function.update col h y v = col v := fun v hv =>
    Function.update_of_ne hv ..
  have hs : Function.update col h y h = y := Function.update_self ..
  refine ⟨I.ret, hs, fun v hv => ?_, fun u hu => ?_, fun v h1 hL hO => ?_, fun a b hab ha hb => ?_⟩
  · rw [ho v fun e => I.ret.not_mem (e ▸ hv)]; exact I.path v hv
  · have := I.found u hu
    rw [ho u this.2.1.ne']; exact this
  · rw [ho v h1]; exact I.rest v h1 hL hO
  · have ha' : a ≠ h := fun e => by rw [e, hs] at ha; exact h2 ha
    have hb' : b ≠ h := fun e => by rw [e, hs] at hb; exact hb.elim h0 h5
    rw [ho a ha'] at ha; rw [ho b hb'] at hb
    exact I.cover a b hab ha hb

/-- a node off the path changes between `init` and `neigh`, or is found -/
theorem CI.setOff (I : CI w col x O h L) {u : Fin w.n} {y : Fin 6} {O' : Option (Fin w.n)}
    (hu : w.G.Adj h u) (hc : col u = 0 ∨ col u = 5) (h2 : y ≠ 2)
    (hO : ∀ v, v ≠ u → (O' = some v ↔ O = some v))
    (hnew : (O' = some u ∧ y = 3 ∧ ∀ z ∈ L, ¬ w.G.Adj u z) ∨
      (O' ≠ some u ∧ (y = 0 ∨ (y = 5 ∧ ∃ z ∈ L, w.G.Adj u z)))) :
    CI w (Function.update col u y) x O' h L := by
  have ho : ∀ v, v ≠ u → Function.update col u y v = col v := fun v hv =>
    Function.update_of_ne hv ..
  have hs : Function.update col u y u = y := Function.update_self ..
  have huL : u ∉ L := fun hm => by
    rw [I.path u hm] at hc; exact absurd hc (by decide)
  refine ⟨I.ret, by rw [ho h hu.ne]; exact I.head, fun v hv => ?_, fun v hv => ?_,
    fun v h1 hL hOv => ?_, fun a b hab ha hb => ?_⟩
  · rw [ho v fun e => huL (e ▸ hv)]; exact I.path v hv
  · by_cases e : v = u
    · subst e
      rcases hnew with ⟨_, h3, h4⟩ | ⟨h3, _⟩
      · exact ⟨hs.trans h3, hu, huL, h4⟩
      · exact (h3 hv).elim
    · rw [ho v e]; exact I.found v ((hO v e).1 hv)
  · by_cases e : v = u
    · subst e
      rw [hs]
      rcases hnew with ⟨h3, _⟩ | ⟨_, h3 | ⟨h3, h4⟩⟩
      · exact (hOv h3).elim
      · exact Or.inl h3
      · exact Or.inr (Or.inr ⟨h3, hu, h4⟩)
    · rw [ho v e]; exact I.rest v h1 hL fun h3 => hOv ((hO v e).2 h3)
  · have ha' : a ≠ u := fun e => by rw [e, hs] at ha; exact h2 ha
    by_cases e : b = u
    · subst e; exact ⟨h, List.mem_cons_self, hu.symm⟩
    · rw [ho a ha'] at ha; rw [ho b e] at hb
      exact I.cover a b hab ha hb

/-- **Path expansion** (Case 1, p. 9): the found node becomes the head. -/
theorem CI.expand {u : Fin w.n} (I : CI w col 4 (some u) h L) (h5 : ∀ v, col v ≠ 5) :
    CI w (Function.update col h 1) 3 none u (h :: L) := by
  have ho : ∀ v, v ≠ h → Function.update col h 1 v = col v := fun v hv =>
    Function.update_of_ne hv ..
  have hs : Function.update col h 1 h = 1 := Function.update_self ..
  obtain ⟨h3, hu, huL, hi⟩ := I.found u rfl
  refine ⟨⟨hu.symm, ?_, hi, I.ret⟩, by rw [ho u hu.ne']; exact h3, fun v hv => ?_,
    fun v hv => (Option.some_ne_none v hv.symm).elim, fun v h1 hL _ => ?_, fun a b hab ha hb => ?_⟩
  · exact fun hm => (List.mem_cons.1 hm).elim hu.ne' huL
  · by_cases e : v = h
    · rw [e]; exact hs
    · rw [ho v e]; exact I.path v ((List.mem_cons.1 hv).resolve_left e)
  · have e : v ≠ h := fun e => hL (e ▸ List.mem_cons_self)
    rw [ho v e]
    rcases I.rest v e (fun hm => hL (List.mem_cons_of_mem _ hm))
      (fun hm => h1 (Option.some.inj hm).symm) with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact (h5 v h.1).elim
  · have ha' : a ≠ h := fun e => by rw [e, hs] at ha; exact absurd ha (by decide)
    have hb' : b ≠ h := fun e => by rw [e, hs] at hb; exact absurd hb (by decide)
    rw [ho a ha'] at ha; rw [ho b hb'] at hb
    obtain ⟨z, hz, h⟩ := I.cover a b hab ha hb
    exact ⟨z, List.mem_cons_of_mem _ hz, h⟩

/-- **Backtracking** (Case 2, p. 9): the head is finished, and the node before it is the new head.
The coverage step of Lemma 1 is the last item. -/
theorem CI.back {p : Fin w.n} (I : CI w col 4 none h (p :: L)) (h5 : ∀ v, col v ≠ 5)
    (hU : ∀ y, w.G.Adj h y → col y = 0 → ∃ z ∈ p :: L, w.G.Adj y z) :
    CI w (Function.update col h 2) 1 none p L := by
  have ho : ∀ v, v ≠ h → Function.update col h 2 v = col v := fun v hv =>
    Function.update_of_ne hv ..
  have hs : Function.update col h 2 h = 2 := Function.update_self ..
  have hh := I.ret.not_mem
  have hP : ∀ v ∈ p :: L, Function.update col h 2 v = 1 := fun v hv => by
    rw [ho v fun e => hh (e ▸ hv)]; exact I.path v hv
  refine ⟨I.ret.2.2.2, hP p List.mem_cons_self, fun v hv => hP v (List.mem_cons_of_mem _ hv),
    fun v hv => (Option.some_ne_none v hv.symm).elim, fun v h1 hL _ => ?_, fun a b hab ha hb => ?_⟩
  · by_cases e : v = h
    · rw [e]; exact Or.inr (Or.inl hs)
    · rw [ho v e]
      rcases I.rest v e (fun hm => (List.mem_cons.1 hm).elim h1 hL)
        (fun hm => Option.some_ne_none v hm.symm) with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact (h5 v h.1).elim
  · have hb' : b ≠ h := fun e => by rw [e, hs] at hb; exact absurd hb (by decide)
    rw [ho b hb'] at hb
    have hb0 : col b = 0 := hb.resolve_right (h5 b)
    by_cases e : a = h
    · exact hU b (e ▸ hab) hb0
    · rw [ho a e] at ha
      obtain ⟨z, hz, h1⟩ := I.cover a b hab ha hb
      rcases List.mem_cons.1 hz with rfl | hz
      · exact hU b h1.symm hb0
      · exact ⟨z, hz, h1⟩

/-- **Full visitation** (Lemma 1, p. 7): if the head is the start and has nothing left to do, all
other nodes are finished. -/
theorem CI.all_fin (I : CI w col 4 none h []) (h5 : ∀ v, col v ≠ 5)
    (hU : ∀ y, w.G.Adj h y → col y ≠ 0) (v : Fin w.n) : v = h ∨ col v = 2 := by
  have key : ∀ a b, w.G.Adj a b → (a = h ∨ col a = 2) → (b = h ∨ col b = 2) := by
    intro a b hab ha
    by_cases e : b = h
    · exact Or.inl e
    rcases I.rest b e List.not_mem_nil (fun hm => Option.some_ne_none b hm.symm) with h0 | h0 | h0
    · rcases ha with rfl | ha
      · exact (hU b hab h0).elim
      · obtain ⟨z, hz, h1⟩ := I.cover a b hab ha (Or.inl h0)
        rw [List.mem_singleton] at hz
        subst hz
        exact (hU b h1.symm h0).elim
    · exact Or.inr h0
    · exact (h5 b h0.1).elim
  obtain ⟨p⟩ := w.conn.preconnected h v
  have walk : ∀ {a b : Fin w.n}, w.G.Walk a b → (a = h ∨ col a = 2) → (b = h ∨ col b = 2) := by
    intro a b q
    induction q with
    | nil => exact id
    | cons hab _ ih => exact fun ha => ih (key _ _ hab ha)
  exact walk p (Or.inl rfl)

/-! ## Counting -/

/-- the number of nodes of colour `y` -/
def cnt (col : Fin w.n → Fin 6) (y : Fin 6) : ℕ := (Finset.univ.filter fun v => col v = y).card

theorem cnt_same {p : Fin w.n} {y z : Fin 6} (h1 : col p ≠ y) (h2 : z ≠ y) :
    cnt (Function.update col p z) y = cnt col y := by
  unfold cnt
  congr 1
  ext v
  by_cases e : v = p
  · subst e; simp [h1, h2]
  · simp [Function.update_of_ne e]

theorem cnt_add {p : Fin w.n} {y : Fin 6} (h1 : col p ≠ y) :
    cnt (Function.update col p y) y = cnt col y + 1 := by
  unfold cnt
  rw [← Finset.card_insert_of_notMem (a := p) (by simp [h1])]
  congr 1
  ext v
  by_cases e : v = p
  · subst e; simp
  · simp [e]

theorem cnt_sub {p : Fin w.n} {y z : Fin 6} (h1 : col p = y) (h2 : z ≠ y) :
    cnt (Function.update col p z) y + 1 = cnt col y := by
  have h3 := cnt_add (col := Function.update col p z) (p := p) (y := y)
    (by rw [Function.update_self]; exact h2)
  rw [Function.update_idem, ← h1, Function.update_eq_self] at h3
  rw [← h1]; exact h3.symm

/-- the marked nodes are neighbours of the head -/
theorem CI.cnt_five (I : CI w col x O h L) (hx : x ≠ 5) : cnt col 5 ≤ w.G.maxDegree := by
  refine le_trans (Finset.card_le_card fun v hv => ?_) (w.G.degree_le_maxDegree h)
  rw [SimpleGraph.mem_neighborFinset]
  exact (I.of_five hx (Finset.mem_filter.1 hv).2).1

/-- the found node is one more neighbour of the head -/
theorem CI.cnt_five_found {u : Fin w.n} (I : CI w col x (some u) h L) (hx : x ≠ 5) :
    cnt col 5 + 1 ≤ w.G.maxDegree := by
  obtain ⟨h3, hu, _⟩ := I.found u rfl
  unfold cnt
  rw [← Finset.card_insert_of_notMem (a := u) (by simp [h3])]
  refine le_trans (Finset.card_le_card fun v hv => ?_) (w.G.degree_le_maxDegree h)
  rw [SimpleGraph.mem_neighborFinset]
  rcases Finset.mem_insert.1 hv with rfl | hv
  · exact hu
  · exact (I.of_five hx (Finset.mem_filter.1 hv).2).1

/-- finished nodes and path nodes are different nodes -/
theorem CI.card_le (I : CI w col x O h L) (hx : x ≠ 2) : cnt col 2 + (L.length + 1) ≤ w.n := by
  have h1 : (h :: L).toFinset.card = L.length + 1 := List.toFinset_card_of_nodup I.ret.nodup
  have h2 : Disjoint (Finset.univ.filter fun v => col v = 2) (h :: L).toFinset := by
    rw [Finset.disjoint_left]
    intro v hv hm
    have hv := (Finset.mem_filter.1 hv).2
    rcases List.mem_cons.1 (List.mem_toFinset.1 hm) with rfl | hm
    · exact hx (I.head.symm.trans hv)
    · rw [I.path v hm] at hv; exact absurd hv (by decide)
  rw [← h1, cnt, ← Finset.card_union_of_disjoint h2]
  exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)

/-- the potential: `4Δ + 3` for each iteration; `l` is the length of the return path -/
def pot (w : GraphWorld) (f l : ℕ) : ℕ := (4 * w.G.maxDegree + 3) * (2 * f + l)

theorem pot_path (f l : ℕ) : pot w f (l + 1) = pot w f l + (4 * w.G.maxDegree + 3) :=
  Nat.mul_succ _ _

theorem pot_fin (f l : ℕ) : pot w (f + 1) l = pot w f (l + 1) + (4 * w.G.maxDegree + 3) := by
  unfold pot; ring

/-! ## The situations of the agent -/

/-- **The situations after `t` steps**, with the bound on `t`. -/
inductive St (w : GraphWorld) (t : ℕ) : ViewAgent.Conf (Fin 6) w → Prop
  /-- at the head, searching -/
  | search {col : Fin w.n → Fin 6} {h : Fin w.n} {L : List (Fin w.n)} (I : CI w col 3 none h L)
      (ht : t + (4 * w.G.maxDegree + 3) ≤ pot w (cnt col 2) (L.length + 1) + 1 + 2 * cnt col 5) :
      St w t ⟨h, col⟩
  /-- at an `init` neighbour of the head -/
  | visit {col : Fin w.n → Fin 6} {h u : Fin w.n} {L : List (Fin w.n)} (I : CI w col 3 none h L) (hu : w.G.Adj h u) (h0 : col u = 0)
      (ht : t + (4 * w.G.maxDegree + 3) ≤ pot w (cnt col 2) (L.length + 1) + 2 + 2 * cnt col 5) :
      St w t ⟨u, col⟩
  /-- back at the head, with a node found -/
  | found {col : Fin w.n → Fin 6} {h u : Fin w.n} {L : List (Fin w.n)} (I : CI w col 3 (some u) h L)
      (ht : t + (4 * w.G.maxDegree + 3) ≤ pot w (cnt col 2) (L.length + 1) + 3 + 2 * cnt col 5) :
      St w t ⟨h, col⟩
  /-- at the head, cleaning -/
  | clean {col : Fin w.n → Fin 6} {O : Option (Fin w.n)} {h : Fin w.n} {L : List (Fin w.n)} (I : CI w col 4 O h L)
      (hU : O = none → ∀ y, w.G.Adj h y → col y = 0 → ∃ z ∈ L, w.G.Adj y z)
      (ht : t + (4 * w.G.maxDegree + 3) + 2 * cnt col 5 ≤
        pot w (cnt col 2) (L.length + 1) + 4 * w.G.maxDegree + 2) :
      St w t ⟨h, col⟩
  /-- at a `neigh` neighbour of the head -/
  | unmark {col : Fin w.n → Fin 6} {O : Option (Fin w.n)} {h u : Fin w.n} {L : List (Fin w.n)} (I : CI w col 4 O h L)
      (hU : O = none → ∀ y, w.G.Adj h y → col y = 0 → ∃ z ∈ L, w.G.Adj y z)
      (hu : w.G.Adj h u) (h5 : col u = 5)
      (ht : t + (4 * w.G.maxDegree + 3) + 2 * cnt col 5 ≤
        pot w (cnt col 2) (L.length + 1) + 4 * w.G.maxDegree + 3) :
      St w t ⟨u, col⟩
  /-- at the new head after backtracking, still coloured `path` -/
  | back {col : Fin w.n → Fin 6} {h : Fin w.n} {L : List (Fin w.n)} (I : CI w col 1 none h L)
      (ht : t + (4 * w.G.maxDegree + 3) ≤ pot w (cnt col 2) (L.length + 1)) :
      St w t ⟨h, col⟩

/-- a move to a colour that is present -/
theorem go_move {P : ViewAgent.Conf (Fin 6) w → Prop} {c : ViewAgent.Conf (Fin 6) w} {y d : Fin 6}
    (ha : genRule (c.col c.pos) (ViewAgent.nbrs c) = (y, .move d))
    (he : ∃ u, w.G.Adj c.pos u ∧ c.col u = d)
    (hP : ∀ u, w.G.Adj c.pos u → c.col u = d → P ⟨u, Function.update c.col c.pos y⟩) :
    (∃ c', genAgent.Step c c') ∧ ∀ c', genAgent.Step c c' → P c' := by
  have ha' : genAgent.act c = (y, .move d) := ha
  obtain ⟨u, hu, hd⟩ := he
  refine ⟨⟨_, .move (by rw [ha']) hu hd⟩, fun c' hs => ?_⟩
  cases hs with
  | move h1 h2 h3 =>
    rw [ha'] at h1 ⊢
    cases h1
    exact hP _ h2 h3
  | stay h1 => rw [ha'] at h1; cases h1

/-- a step without a move -/
theorem go_stay {P : ViewAgent.Conf (Fin 6) w → Prop} {c : ViewAgent.Conf (Fin 6) w} {y : Fin 6}
    (ha : genRule (c.col c.pos) (ViewAgent.nbrs c) = (y, .stay))
    (hP : P ⟨c.pos, Function.update c.col c.pos y⟩) :
    (∃ c', genAgent.Step c c') ∧ ∀ c', genAgent.Step c c' → P c' := by
  have ha' : genAgent.act c = (y, .stay) := ha
  refine ⟨⟨_, .stay (by rw [ha'])⟩, fun c' hs => ?_⟩
  cases hs with
  | move h1 h2 h3 => rw [ha'] at h1; cases h1
  | stay h1 => rw [ha']; exact hP

/-- **One step** (the proof of Theorem 1, pp. 8–9): the agent stops at the start with every node
recoloured, or it has a step, and every step leads to a situation of the list. -/
theorem St.next {t : ℕ} {c : ViewAgent.Conf (Fin 6) w} (s : St w t c) :
    (genAgent.Stops c ∧ c.pos = w.start ∧ ∀ v, c.col v ≠ 0) ∨
      ((∃ c', genAgent.Step c c') ∧ ∀ c', genAgent.Step c c' → St w (t + 1) c') := by
  cases s with
  | @search col h L I ht =>
    right
    have hh := I.head
    have h3 : (3 : Fin 6) ∉ ViewAgent.nbrs ⟨h, col⟩ := fun hm => by
      obtain ⟨v, hv, h1⟩ := ViewAgent.mem_nbrs.1 hm
      rcases I.of_three h1 with ⟨h2, _⟩ | h2
      · exact hv.ne h2.symm
      · exact Option.some_ne_none v h2.symm
    by_cases h0 : (0 : Fin 6) ∈ ViewAgent.nbrs ⟨h, col⟩
    · refine go_move (y := 3) (d := 0) (by simp [genRule, hh, h0, h3]) (ViewAgent.mem_nbrs.1 h0) ?_
      intro u hu hc
      have e : Function.update col h 3 = col := by rw [← hh]; exact Function.update_eq_self _ _
      show St w (t + 1) ⟨u, Function.update col h 3⟩
      rw [e]
      exact .visit I hu hc (by omega)
    · refine go_stay (y := 4) (by simp [genRule, hh, h0]) ?_
      have h5 := I.cnt_five (by decide)
      refine .clean (I.setHead (y := 4) (by decide) (by decide) (by decide)) (fun _ y hy hc => ?_) ?_
      · change Function.update col h 4 y = 0 at hc
        rw [Function.update_of_ne hy.ne'] at hc
        exact (h0 (ViewAgent.mem_nbrs.2 ⟨y, hy, hc⟩)).elim
      · show t + 1 + _ + 2 * cnt (Function.update col h 4) 5 ≤
          pot w (cnt (Function.update col h 4) 2) _ + _ + 2
        rw [cnt_same (by rw [hh]; decide) (by decide), cnt_same (by rw [hh]; decide) (by decide)]
        omega
  | @visit col h u L I hu h0 ht =>
    right
    have hO : ∀ v, col v = 3 → v = h := fun v hv =>
      (I.of_three hv).elim (·.1) fun h2 => (Option.some_ne_none v h2.symm).elim
    have he : ∃ v, w.G.Adj u v ∧ col v = 3 := ⟨h, hu.symm, I.head⟩
    have h3 : (3 : Fin 6) ∈ ViewAgent.nbrs ⟨u, col⟩ := ViewAgent.mem_nbrs.2 he
    by_cases h1 : (1 : Fin 6) ∈ ViewAgent.nbrs ⟨u, col⟩
    · refine go_move (y := 5) (d := 3) (by simp [genRule, h0, h1]) he ?_
      intro v _ hv
      obtain rfl := hO v hv
      obtain ⟨z, hz, hz1⟩ := ViewAgent.mem_nbrs.1 h1
      refine .search (I.setOff (O' := none) hu (Or.inl h0) (by decide) (fun _ _ => Iff.rfl)
        (Or.inr ⟨fun h => Option.some_ne_none _ h.symm, Or.inr ⟨rfl, z,
          I.of_one (by decide) hz1, hz⟩⟩)) ?_
      show t + 1 + _ ≤ pot w (cnt (Function.update col u 5) 2) _ + 1 +
        2 * cnt (Function.update col u 5) 5
      rw [cnt_same (by rw [h0]; decide) (by decide), cnt_add (by rw [h0]; decide)]
      omega
    · refine go_move (y := 3) (d := 3) (by simp [genRule, h0, h1, h3]) he ?_
      intro v _ hv
      obtain rfl := hO v hv
      refine .found (u := u) (I.setOff (O' := some u) hu (Or.inl h0) (by decide)
        (fun v hv => ⟨fun h => (hv (Option.some.inj h).symm).elim,
          fun h => (Option.some_ne_none _ h.symm).elim⟩)
        (Or.inl ⟨rfl, rfl, fun z hz ha => h1 (ViewAgent.mem_nbrs.2 ⟨z, ha, I.path z hz⟩)⟩)) ?_
      show t + 1 + _ ≤ pot w (cnt (Function.update col u 3) 2) _ + 3 +
        2 * cnt (Function.update col u 3) 5
      rw [cnt_same (by rw [h0]; decide) (by decide), cnt_same (by rw [h0]; decide) (by decide)]
      omega
  | @found col h u L I ht =>
    right
    have hh := I.head
    obtain ⟨hu3, hu, _⟩ := I.found u rfl
    have h3 : (3 : Fin 6) ∈ ViewAgent.nbrs ⟨h, col⟩ := ViewAgent.mem_nbrs.2 ⟨u, hu, hu3⟩
    refine go_stay (y := 4) (by simp [genRule, hh, h3]) ?_
    have h5 := I.cnt_five_found (by decide)
    refine .clean (I.setHead (y := 4) (by decide) (by decide) (by decide))
      (fun h => (Option.some_ne_none _ h).elim) ?_
    show t + 1 + _ + 2 * cnt (Function.update col h 4) 5 ≤
      pot w (cnt (Function.update col h 4) 2) _ + _ + 2
    rw [cnt_same (by rw [hh]; decide) (by decide), cnt_same (by rw [hh]; decide) (by decide)]
    omega
  | @clean col O h L I hU ht =>
    have hh := I.head
    by_cases h5 : (5 : Fin 6) ∈ ViewAgent.nbrs ⟨h, col⟩
    · right
      refine go_move (y := 4) (d := 5) (by simp [genRule, hh, h5]) (ViewAgent.mem_nbrs.1 h5) ?_
      intro u hu hc
      have e : Function.update col h 4 = col := by rw [← hh]; exact Function.update_eq_self _ _
      show St w (t + 1) ⟨u, Function.update col h 4⟩
      rw [e]
      exact .unmark I hU hu hc (by omega)
    have h5' : ∀ v, col v ≠ 5 := fun v hv =>
      h5 (ViewAgent.mem_nbrs.2 ⟨v, (I.of_five (by decide) hv).1, hv⟩)
    cases O with
    | some u =>
      right
      obtain ⟨hu3, hu, _⟩ := I.found u rfl
      have h3 : (3 : Fin 6) ∈ ViewAgent.nbrs ⟨h, col⟩ := ViewAgent.mem_nbrs.2 ⟨u, hu, hu3⟩
      refine go_move (y := 1) (d := 3) (by simp [genRule, hh, h5, h3]) ⟨u, hu, hu3⟩ ?_
      intro v _ hv
      obtain rfl : u = v := by
        rcases I.of_three hv with ⟨_, h2⟩ | h2
        · exact absurd h2 (by decide)
        · exact Option.some.inj h2
      refine .search (I.expand h5') ?_
      show t + 1 + _ ≤ pot w (cnt (Function.update col h 1) 2) (L.length + 1 + 1) + 1 + _
      rw [cnt_same (by rw [hh]; decide) (by decide), pot_path]
      omega
    | none =>
      have hU := hU rfl
      have h3 : (3 : Fin 6) ∉ ViewAgent.nbrs ⟨h, col⟩ := fun hm => by
        obtain ⟨v, _, h1⟩ := ViewAgent.mem_nbrs.1 hm
        rcases I.of_three h1 with ⟨_, h2⟩ | h2
        · exact absurd h2 (by decide)
        · exact Option.some_ne_none v h2.symm
      cases L with
      | cons p L =>
        right
        have hp : w.G.Adj h p ∧ col p = 1 := ⟨I.ret.1, I.path p List.mem_cons_self⟩
        have h1 : (1 : Fin 6) ∈ ViewAgent.nbrs ⟨h, col⟩ := ViewAgent.mem_nbrs.2 ⟨p, hp⟩
        refine go_move (y := 2) (d := 1) (by simp [genRule, hh, h5, h3, h1]) ⟨p, hp⟩ ?_
        intro v hv hc
        obtain rfl : v = p := (List.mem_cons.1 (I.of_one (by decide) hc)).resolve_right
          fun hm => I.ret.2.2.1 v hm hv
        refine .back (I.back h5' hU) ?_
        show t + 1 + _ ≤ pot w (cnt (Function.update col h 2) 2) (L.length + 1)
        rw [cnt_add (by rw [hh]; decide), pot_fin]
        change _ ≤ pot w (cnt col 2) (L.length + 1 + 1) + _ + 2 at ht
        omega
      | nil =>
        left
        have h1 : (1 : Fin 6) ∉ ViewAgent.nbrs ⟨h, col⟩ := fun hm => by
          obtain ⟨v, _, hv⟩ := ViewAgent.mem_nbrs.1 hm
          exact List.not_mem_nil (I.of_one (by decide) hv)
        refine ⟨?_, I.ret, fun v => ?_⟩
        · show (genRule (col h) (ViewAgent.nbrs ⟨h, col⟩)).2 = .stop
          simp [genRule, hh, h5, h3, h1]
        · show col v ≠ 0
          rcases I.all_fin h5' (fun y hy hc => by
            obtain ⟨z, hz, _⟩ := hU y hy hc
            exact List.not_mem_nil hz) v with rfl | h2
          · rw [hh]; decide
          · rw [h2]; decide
  | @unmark col O h u L I hU hu h5 ht =>
    right
    refine go_move (y := 0) (d := 4) (by simp [genRule, h5]) ⟨h, hu.symm, I.head⟩ ?_
    intro v _ hv
    obtain rfl := I.of_four hv
    have hOu : O ≠ some u := fun h => by
      have := (I.found u h).1
      rw [h5] at this; exact absurd this (by decide)
    refine .clean (I.setOff (O' := O) hu (Or.inr h5) (by decide) (fun _ _ => Iff.rfl)
      (Or.inr ⟨hOu, Or.inl rfl⟩)) (fun hn y hy hc => ?_) ?_
    · by_cases e : y = u
      · subst e; exact (I.of_five (by decide) h5).2
      · change Function.update col u 0 y = 0 at hc
        rw [Function.update_of_ne e] at hc
        exact hU hn y hy hc
    · show t + 1 + _ + 2 * cnt (Function.update col u 0) 5 ≤
        pot w (cnt (Function.update col u 0) 2) _ + _ + 2
      have h6 := cnt_sub (z := 0) h5 (by decide)
      rw [cnt_same (y := 2) (by rw [h5]; decide) (by decide)]
      omega
  | @back col h L I ht =>
    right
    have hh := I.head
    refine go_stay (y := 3) (by simp [genRule, hh]) ?_
    refine .search (I.setHead (y := 3) (by decide) (by decide) (by decide)) ?_
    show t + 1 + _ ≤ pot w (cnt (Function.update col h 3) 2) _ + 1 + _
    rw [cnt_same (by rw [hh]; decide) (by decide)]
    omega

/-- the first step (Rule 2.3): the start becomes the head -/
theorem start_next (w : GraphWorld) : (∃ c', genAgent.Step (genAgent.start w) c') ∧
    ∀ c', genAgent.Step (genAgent.start w) c' → St w 1 c' := by
  have hm : ∀ y : Fin 6, y ≠ 0 → y ∉ ViewAgent.nbrs (genAgent.start w) := fun y hy hx => by
    obtain ⟨v, _, hv⟩ := ViewAgent.mem_nbrs.1 hx
    exact hy hv.symm
  have hr : genRule 0 (ViewAgent.nbrs (genAgent.start w)) = (3, .stay) := by
    simp [genRule, hm 1 (by decide), hm 3 (by decide)]
  refine go_stay (y := 3) hr ?_
  have ho : ∀ v, v ≠ w.start → Function.update (fun _ => (0 : Fin 6)) w.start 3 v = 0 :=
    fun v hv => Function.update_of_ne hv ..
  have hs : Function.update (fun _ => (0 : Fin 6)) w.start 3 w.start = 3 := Function.update_self ..
  show St w 1 ⟨w.start, Function.update (fun _ => (0 : Fin 6)) w.start 3⟩
  refine .search (L := []) ⟨rfl, hs, fun v hv => (List.not_mem_nil hv).elim,
    fun v hv => (Option.some_ne_none v hv.symm).elim, fun v h1 _ _ => Or.inl (ho v h1),
    fun a b _ ha _ => ?_⟩ ?_
  · by_cases e : a = w.start
    · rw [e, hs] at ha; exact absurd ha (by decide)
    · rw [ho a e] at ha; exact absurd ha (by decide)
  · have h1 : pot w (cnt (Function.update (fun _ => (0 : Fin 6)) w.start 3) 2) (0 + 1) =
        pot w (cnt (Function.update (fun _ => (0 : Fin 6)) w.start 3) 2) 0 +
          (4 * w.G.maxDegree + 3) := pot_path _ _
    show 1 + _ ≤ pot w _ (0 + 1) + 1 + _
    omega

/-! ## Runs -/

/-- after the first step a run is always in a situation of the list -/
theorem run_inv {ρ : ℕ → ViewAgent.Conf (Fin 6) w} {T : ℕ} (hr : genAgent.IsRun w ρ T) :
    ∀ t, t + 1 ≤ T → St w (t + 1) (ρ (t + 1)) := by
  intro t
  induction t with
  | zero =>
    intro ht
    have hs := hr.2 0 ht
    rw [hr.1] at hs
    exact (start_next w).2 _ hs
  | succ t ih =>
    intro ht
    have hs := hr.2 (t + 1) ht
    rcases (ih (by omega)).next with ⟨h1, _⟩ | ⟨_, h1⟩
    · exact ((ViewAgent.no_step_iff _ _).2 (Or.inl h1) ⟨_, hs⟩).elim
    · exact h1 _ hs

/-- the potential is bounded -/
theorem CI.pot_le (I : CI w col x O h L) (hx : x ≠ 2) :
    pot w (cnt col 2) (L.length + 1) ≤ (2 * w.n - 1) * (4 * w.G.maxDegree + 3) := by
  have := I.card_le hx
  rw [pot, Nat.mul_comm]
  exact Nat.mul_le_mul_right _ (by omega)

theorem St.time_le {t : ℕ} {c : ViewAgent.Conf (Fin 6) w} (s : St w t c) :
    t ≤ 1 + (2 * w.n - 1) * (4 * w.G.maxDegree + 3) := by
  cases s with
  | search I ht => have := I.pot_le (by decide); have := I.cnt_five (by decide); omega
  | visit I _ _ ht => have := I.pot_le (by decide); have := I.cnt_five (by decide); omega
  | found I ht => have := I.pot_le (by decide); have := I.cnt_five (by decide); omega
  | clean I _ ht => have := I.pot_le (by decide); omega
  | unmark I _ _ _ ht => have := I.pot_le (by decide); omega
  | back I ht => have := I.pot_le (by decide); omega

/-- **The time of `A_Gen6`**: every run has at most `1 + (2n-1)(4Δ+3)` steps.  Not in the source. -/
theorem gen6_runsWithin (w : GraphWorld) :
    gen6.agent.RunsWithin w (1 + (2 * w.n - 1) * (4 * w.G.maxDegree + 3)) := by
  intro ρ T hr
  rcases T with _ | T
  · exact Nat.zero_le _
  · exact (run_inv hr T le_rfl).time_le

/-- **Theorem 1 of [Takahashi2025Recolorable]** (p. 8): `A_Gen6`, which uses six colours, explores
every finite connected graph from every start, against every adversary, returns to the start and
stops. -/
theorem gen6_solves (w : GraphWorld) : model_recolourable.Solves gen6 w := by
  refine ⟨(gen6_runsWithin w).no_infinite, ?_⟩
  show ∀ (ρ : ℕ → ViewAgent.Conf (Fin 6) w) (T : ℕ), genAgent.IsRun w ρ T →
    (¬ ∃ c, genAgent.Step (ρ T) c) →
    genAgent.Stops (ρ T) ∧ (ρ T).pos = w.start ∧ ∀ v, ∃ t ≤ T, (ρ t).pos = v
  intro ρ T hr hend
  rcases T with _ | T
  · rw [hr.1] at hend
    exact (hend (start_next w).1).elim
  · rcases (run_inv hr T le_rfl).next with ⟨h1, h2, h3⟩ | ⟨h1, _⟩
    · exact ⟨h1, h2, fun v => OnceTrees.visited_of_coloured hr v _ le_rfl (h3 v)⟩
    · exact (hend h1).elim

/-- The time of the model, for `A_Gen6`.  Not in the source. -/
theorem gen6_time (w : GraphWorld) : model_recolourable.timeBounded gen6 w ∧
    model_recolourable.time gen6 w ≤ 1 + (2 * w.n - 1) * (4 * w.G.maxDegree + 3) :=
  ⟨⟨_, gen6_runsWithin w⟩,
    csSup_le ⟨0, fun _ => genAgent.start w, rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
      fun _ ⟨ρ, hr⟩ => gen6_runsWithin w ρ _ hr⟩

end RecolourableSix

/-! ## The rows -/

/-- **Row `obligation_Takahashi2025Recolorable_recolourable_1`** (Theorem 1, p. 8): one agent without
memory and with six colours, the initial one included, explores every finite connected graph. -/
theorem Takahashi2025Recolorable_recolourable_1_at_model :
    Claims.exploration_recolourable.obligation_Takahashi2025Recolorable_recolourable_1
      model_recolourable model_recolourable_assumptions :=
  ⟨RecolourableSix.gen6, 0, ⟨Recolourable.oneNode, trivial, trivial⟩, fun _ _ => le_refl 6,
    fun _ _ => rfl, trivial, fun w _ => RecolourableSix.gen6_solves w⟩

/-- **Row `obligation_optimal_memory_recolourable`**: no memory is needed; the statement is that of
the row above. -/
theorem optimal_memory_recolourable_at_model :
    Claims.exploration_recolourable.obligation_optimal_memory_recolourable
      model_recolourable model_recolourable_assumptions :=
  Takahashi2025Recolorable_recolourable_1_at_model

end MobilityMatters.Survey.ExplorationRecolourable
