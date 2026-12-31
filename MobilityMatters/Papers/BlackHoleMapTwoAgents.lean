module

public import MobilityMatters.Papers.BlackHoleStNumbering
public import MobilityMatters.Papers.BlackHoleRingTwoAgents
public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Data.List.GetD

@[expose] public section

/-!
# Two agents with a map locate the black hole on every graph with an st-numbering

In the papers' asynchronous model (`Papers/BlackHoleModel.lean`), two agents that know the
graph solve black hole search on every port-labelled graph `G` with an st-numbering `S` from
the home base `h` (`BlackHoleStNumbering.StNumbering`), for every black hole `b ≠ h` and every
fair schedule: `two_agents_solve_st`, with its coded form `two_agents_solve_st_coded`
(`stProtocolCoded G h S : Protocol ℕ ℕ D`).  The protocol depends on `G`, `h`, `S` (the map),
not on `b`.  Neither simplicity (`NoLoops`) nor finiteness of `V` is needed.

This is the ring protocol of `BlackHoleRingTwoAgents.lean` with the two sides of the ring
replaced by the two orders of the st-numbering.

## The protocol (`actF`)

`m = S.seq.length`.  Agent `0` explores `seq[0], seq[1], …`, agent `1` explores
`seq[m-1], seq[m-2], …` (`ord i j`).  The `j`-th node of agent `i` has a neighbour among `h`
and its first `j` nodes (`pred_adj`, from the fields `earlier` and `later`), so there is a
port path from `h` to it through that region with valid ports (`exists_path`); the map
chooses one, `path S i j`.

State `(id, c, d)`: `c` = number of nodes of its order found safe, `d` = number of actions in
the current round trip (out along `path i c`, back along its reverse, the return ports read
off the map: `portAt`).  Whiteboards hold `(a₀, a₁)`; only the home's one changes.
* `d = 0` (at home): write `aᵢ := c`, read `a_{1-i}`; if `m - 1 ≤ c + a_{1-i}` stop with output
  `path i c`; else take the first port, `d := 1`.
* `0 < d < 2L` (`L` = length of `path i c`): take the next port, `d := d + 1`.
* `d = 2L` (back home): `c := c + 1`, `d := 0` (a wait action; the report comes next).

## The proof

With `β` the index of `b` in `seq`, agent `0` can find `mm 0 = β` safe nodes and agent `1`
`mm 1 = m - 1 - β` (`mm_sum`); the trip to the `c`-th node meets `b` iff `c = mm i`, and then
only at its far end (`u_eq_b_iff`).  `AgOK` records: the position along the trip (`hhere`,
`htr`), `c ≤ mm i`, the report `aᵢ ≤ c` with equality during a trip, `c = mm i → d ≤ L`,
dead agents were on the trip with `c = mm i`, stopped agents are at home with output
`path i (mm i)`.  `Inv`: `AgOK` for both, and not both *doomed* (`c = mm i ∧ 1 ≤ d`): an agent
becomes doomed only by a home action reading `a_{1-i} < mm (1-i)`, while a doomed agent has
`a = c = mm`.  Liveness: every action of a live, unstopped agent increases
`c * (4 Lsum + 4) + tau` (`Lsum` bounds every path length), which is bounded (`mu_le`).
-/

namespace MobilityMatters.Papers.BlackHoleMapTwoAgents

open MobilityMatters.Graphs.AgentsRound MobilityMatters.Papers.BlackHoleModel
open MobilityMatters.Papers.BlackHoleStNumbering
open MobilityMatters.Papers.BlackHoleRingTwoAgents (oth get put oth_ne oth_oth fin2_cases
  get_put_self get_put_oth codeProtocol solves_code)

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

variable {V : Type*} [DecidableEq V] {D : ℕ}

/-! ## Walks along port sequences -/

section Walk

variable (G : PortGraph V D)

/-- The node reached from `x` along the ports `ps` (no validity check). -/
def walk : V → List (Fin D) → V
  | x, [] => x
  | x, p :: ps => walk (G.nbr x p) ps

lemma walk_append (x : V) (l₁ l₂ : List (Fin D)) :
    walk G x (l₁ ++ l₂) = walk G (walk G x l₁) l₂ := by
  induction l₁ generalizing x with
  | nil => rfl
  | cons p ps ih => exact ih _

lemma walk_take_succ (ps : List (Fin D)) (x : V) (k : ℕ) (hk : k < ps.length) :
    walk G x (ps.take (k + 1)) = G.nbr (walk G x (ps.take k)) ps[k] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hk, walk_append]; rfl

lemma follow_eq (ps : List (Fin D)) (x : V)
    (hv : ∀ k (hk : k < ps.length), ps[k].val < G.degree (walk G x (ps.take k))) :
    follow (net G) x ps = some (walk G x ps) := by
  induction ps generalizing x with
  | nil => rfl
  | cons p ps ih =>
    have h0 : p.val < G.degree x := by
      have := hv 0 (by simp); simp only [List.take_zero, walk, List.getElem_cons_zero] at this
      exact this
    have h0' : p.val < (net G).degree x := h0
    simp only [follow, walk, h0', ↓reduceIte]
    refine ih _ (fun k hk => ?_)
    have := hv (k + 1) (by simp; omega)
    simp only [List.take_succ_cons, walk, List.getElem_cons_succ] at this
    exact this

end Walk

/-! ## The two orders and the paths of the map -/

section Paths

variable {G : PortGraph V D} {h : V} (S : StNumbering G h)

/-- The `j`-th node of the order of agent `i`: `seq[j]` for agent `0`, `seq[m-1-j]` for
agent `1`. -/
def ord (i : Fin 2) (j : ℕ) : V :=
  if i.val = 0 then S.seq.getD j h else S.seq.getD (S.seq.length - 1 - j) h

/-- The region of agent `i` before its `j`-th node: `h` and its first `j` nodes. -/
def Region (i : Fin 2) (j : ℕ) (x : V) : Prop := x = h ∨ ∃ j' < j, x = ord S i j'

lemma region_mono {i : Fin 2} {j j' : ℕ} (hjj : j' ≤ j) {x : V} (hx : Region S i j' x) :
    Region S i j x := by
  rcases hx with hx | ⟨k, hk, hx⟩
  · exact Or.inl hx
  · exact Or.inr ⟨k, by omega, hx⟩

/-- A port path from `h` to the `j`-th node of agent `i`, through its region, with valid
ports. -/
def PathSpec (i : Fin 2) (j : ℕ) (ps : List (Fin D)) : Prop :=
  (∀ k (hk : k < ps.length), Region S i j (walk G h (ps.take k)) ∧
    ps[k].val < G.degree (walk G h (ps.take k))) ∧ walk G h ps = ord S i j

lemma ord_mem {i : Fin 2} {j : ℕ} (hj : j < S.seq.length) :
    ord S i j ∈ S.seq := by
  unfold ord
  split_ifs
  · rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem _
  · rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _

lemma ord_ne_h {i : Fin 2} {j : ℕ} (hj : j < S.seq.length) : ord S i j ≠ h :=
  (S.mem _).1 (ord_mem S hj)

lemma pred_adj (i : Fin 2) (j : ℕ) (hj : j < S.seq.length) :
    Adj G h (ord S i j) ∨ ∃ j' < j, Adj G (ord S i j') (ord S i j) := by
  fin_cases i
  · simp only [ord, Fin.zero_eta, Fin.val_zero, ↓reduceIte]
    rw [List.getD_eq_getElem _ _ hj]
    rcases S.earlier j hj with h1 | ⟨i', hi', h2⟩
    · exact Or.inl h1
    · refine Or.inr ⟨i', hi', ?_⟩
      rw [List.getD_eq_getElem _ _ (by omega)]; exact h2
  · simp only [ord, Fin.mk_one, Fin.val_one, one_ne_zero, ↓reduceIte]
    have hj0 : S.seq.length - 1 - j < S.seq.length := by omega
    rw [List.getD_eq_getElem _ _ hj0]
    rcases S.later _ hj0 with ⟨-, h1⟩ | ⟨i', hi', hlt, h2⟩
    · exact Or.inl h1
    · refine Or.inr ⟨S.seq.length - 1 - i', by omega, ?_⟩
      rw [List.getD_eq_getElem _ _ (by omega)]
      have : S.seq.length - 1 - (S.seq.length - 1 - i') = i' := by omega
      simp only [this]; exact h2

lemma pathSpec_single {i : Fin 2} {j : ℕ} {p : Fin D} (hp : p.val < G.degree h)
    (hn : G.nbr h p = ord S i j) : PathSpec S i j [p] := by
  refine ⟨fun k hk => ?_, by simpa [walk] using hn⟩
  simp only [List.length_singleton, Nat.lt_one_iff] at hk
  subst hk
  exact ⟨Or.inl rfl, by simpa [walk] using hp⟩

lemma pathSpec_snoc {i : Fin 2} {j j' : ℕ} {ps : List (Fin D)} {p : Fin D} (hj' : j' < j)
    (hps : PathSpec S i j' ps) (hp : p.val < G.degree (ord S i j'))
    (hn : G.nbr (ord S i j') p = ord S i j) : PathSpec S i j (ps ++ [p]) := by
  refine ⟨fun k hk => ?_, ?_⟩
  · simp only [List.length_append, List.length_singleton] at hk
    by_cases hk' : k < ps.length
    · rw [List.take_append_of_le_length (by omega), List.getElem_append_left hk']
      obtain ⟨h1, h2⟩ := hps.1 k hk'
      exact ⟨region_mono S hj'.le h1, h2⟩
    · have hk2 : k = ps.length := by omega
      subst hk2
      rw [List.take_left, List.getElem_append_right (le_refl _)]
      simp only [Nat.sub_self, List.getElem_singleton]
      rw [hps.2]
      exact ⟨Or.inr ⟨j', hj', rfl⟩, hp⟩
  · rw [walk_append, hps.2]; simpa [walk] using hn

lemma exists_path (i : Fin 2) (j : ℕ) (hj : j < S.seq.length) : ∃ ps, PathSpec S i j ps := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    rcases pred_adj S i j hj with ⟨p, hp, hn⟩ | ⟨j', hj', p, hp, hn⟩
    · exact ⟨[p], pathSpec_single S hp hn⟩
    · obtain ⟨ps, hps⟩ := ih j' hj' (by omega)
      exact ⟨ps ++ [p], pathSpec_snoc S hj' hps hp hn⟩

/-- **The map**: the chosen port path from `h` to the `j`-th node of agent `i`. -/
noncomputable def path (i : Fin 2) (j : ℕ) : List (Fin D) :=
  if hj : j < S.seq.length then Classical.choose (exists_path S i j hj) else []

lemma path_spec {i : Fin 2} {j : ℕ} (hj : j < S.seq.length) : PathSpec S i j (path S i j) := by
  rw [path, dif_pos hj]; exact Classical.choose_spec (exists_path S i j hj)

/-- The length of a path. -/
noncomputable def len (i : Fin 2) (c : ℕ) : ℕ := (path S i c).length

/-- The node after `k` steps of the path of agent `i` to its `c`-th node. -/
noncomputable def u (i : Fin 2) (c k : ℕ) : V := walk G h ((path S i c).take k)

/-- The distance from home after `d` actions of a round trip of length `2L`. -/
def dist (L d : ℕ) : ℕ := if d ≤ L then d else 2 * L - d

/-- The port taken at the action `d` of the round trip of agent `i` to its `c`-th node: the
path out, then the reversed path back (the return ports read off the map). -/
noncomputable def portAt (i : Fin 2) (c d : ℕ) : Option (Fin D) :=
  if d < len S i c then (path S i c)[d]?
  else ((path S i c)[2 * len S i c - d - 1]?).map
    (fun p => G.rev (u S i c (2 * len S i c - d - 1)) p)

lemma u_zero (i : Fin 2) (c : ℕ) : u S i c 0 = h := by simp [u, walk]

lemma u_len {i : Fin 2} {c : ℕ} (hc : c < S.seq.length) : u S i c (len S i c) = ord S i c := by
  simp only [u, len, List.take_length]; exact (path_spec S hc).2

lemma len_pos {i : Fin 2} {c : ℕ} (hc : c < S.seq.length) : 1 ≤ len S i c := by
  by_contra hl
  have h0 : len S i c = 0 := by omega
  have := u_len S (i := i) hc
  rw [h0, u_zero] at this
  exact ord_ne_h S hc this.symm

lemma port_lemma {i : Fin 2} {c d : ℕ} (hc : c < S.seq.length) (hd : d < 2 * len S i c) :
    ∃ p, portAt S i c d = some p ∧ p.val < G.degree (u S i c (dist (len S i c) d)) ∧
      G.nbr (u S i c (dist (len S i c) d)) p = u S i c (dist (len S i c) (d + 1)) := by
  have hps := path_spec S (i := i) hc
  by_cases hdl : d < len S i c
  · have hd' : d < (path S i c).length := hdl
    refine ⟨(path S i c)[d], by simp [portAt, hdl, hd'], ?_, ?_⟩
    · rw [dist, if_pos hdl.le]; exact (hps.1 d hd').2
    · rw [dist, if_pos hdl.le, dist, if_pos (by omega)]
      simp only [u]; rw [walk_take_succ G _ _ _ hd']
  · set k := 2 * len S i c - d - 1 with hk
    have hkl : k < (path S i c).length := by simp only [len] at *; omega
    refine ⟨G.rev (u S i c k) (path S i c)[k], by simp [portAt, hdl, ← hk, hkl], ?_, ?_⟩
    · have hdk : dist (len S i c) d = k + 1 := by unfold dist; split_ifs <;> omega
      rw [hdk]
      have := (hps.1 k hkl).2
      simp only [u] at this ⊢
      rw [walk_take_succ G _ _ _ hkl]
      exact G.rev_valid _ _ this
    · have hdk : dist (len S i c) d = k + 1 := by unfold dist; split_ifs <;> omega
      have hdk' : dist (len S i c) (d + 1) = k := by unfold dist; split_ifs <;> omega
      rw [hdk, hdk']
      have := (hps.1 k hkl).2
      simp only [u] at this ⊢
      rw [walk_take_succ G _ _ _ hkl]
      exact G.rev_spec _ _ this

lemma dist_le (L d : ℕ) : dist L d ≤ L := by unfold dist; split_ifs <;> omega

/-! ### The black hole -/

variable (b : V)

/-- The number of safe nodes of agent `i` before the black hole in its order. -/
def mm (i : Fin 2) : ℕ :=
  if i.val = 0 then S.seq.idxOf b else S.seq.length - 1 - S.seq.idxOf b

variable {b} (hb : b ≠ h)
include hb

lemma idx_lt : S.seq.idxOf b < S.seq.length :=
  List.idxOf_lt_length_iff.2 ((S.mem b).2 hb)

lemma mm_lt (i : Fin 2) : mm S b i < S.seq.length := by
  have := idx_lt S hb
  unfold mm; split_ifs <;> omega

lemma mm_sum (i : Fin 2) : mm S b i + mm S b (oth i) = S.seq.length - 1 := by
  have := idx_lt S hb
  fin_cases i <;> simp [mm, oth] <;> omega

lemma ord_eq_b_iff (i : Fin 2) {j : ℕ} (hj : j < S.seq.length) : ord S i j = b ↔ j = mm S b i := by
  have hlt := idx_lt S hb
  have hb' : S.seq[S.seq.idxOf b] = b := List.getElem_idxOf hlt
  fin_cases i
  · simp only [ord, mm, Fin.zero_eta, Fin.val_zero, ↓reduceIte]
    rw [List.getD_eq_getElem _ _ hj]
    conv_lhs => rw [← hb']
    exact S.nodup.getElem_inj_iff
  · simp only [ord, mm, Fin.mk_one, Fin.val_one, one_ne_zero, ↓reduceIte]
    rw [List.getD_eq_getElem _ _ (by omega)]
    conv_lhs => rw [← hb']
    rw [S.nodup.getElem_inj_iff]
    omega

lemma u_eq_b_iff {i : Fin 2} {c k : ℕ} (hc : c ≤ mm S b i) (hk : k ≤ len S i c) :
    u S i c k = b ↔ c = mm S b i ∧ k = len S i c := by
  have hcm : c < S.seq.length := lt_of_le_of_lt hc (mm_lt S hb i)
  rcases Nat.lt_or_eq_of_le hk with hk | rfl
  · have hR := ((path_spec S (i := i) hcm).1 k hk).1
    have : u S i c k ≠ b := by
      rcases hR with hx | ⟨j', hj', hx⟩
      · rw [u, hx]; exact hb.symm
      · rw [u, hx, Ne, ord_eq_b_iff S hb i (by omega)]; omega
    constructor
    · intro h'; exact absurd h' this
    · rintro ⟨-, h'⟩; omega
  · rw [u_len S hcm, ord_eq_b_iff S hb i hcm]; simp

end Paths

/-! ## The protocol -/

/-- The state of an agent: its identifier, the number `c` of nodes of its order found safe,
and the number `d` of actions done in its current round trip (`d = 0`: at home, about to
report). -/
structure St where
  /-- the identifier: agent `0` explores `seq` forwards, agent `1` backwards -/
  id : Fin 2
  /-- the number of nodes of its order found safe -/
  c : ℕ
  /-- the number of moves done in the current round trip -/
  d : ℕ
  deriving DecidableEq

section Protocol

variable {G : PortGraph V D} {h : V} (S : StNumbering G h)

/-- One atomic action (the view used is the whiteboard; the position is known from the map).
* `d = 0` (at home): write `aᵢ := c`, read `a_{1-i}`; if `m - 1 ≤ c + a_{1-i}`, stop with the
  path to the `c`-th node of the order; otherwise start the round trip.
* `0 < d < 2L`: take the next port of the round trip (out along the path, back along its
  reverse).
* `d = 2L` (back at home): the `c`-th node was safe: `c := c + 1`, `d := 0`. -/
noncomputable def actF (s : St) (w : ℕ × ℕ) : St × (ℕ × ℕ) × Action D :=
  if s.d = 0 ∧ S.seq.length - 1 ≤ s.c + get w (oth s.id) then
    (s, put w s.id s.c, .stop (path S s.id s.c))
  else if s.d < 2 * len S s.id s.c then
    match portAt S s.id s.c s.d with
    | some p => ({ s with d := s.d + 1 }, if s.d = 0 then put w s.id s.c else w, .go p)
    | none => (s, w, .wait)
  else ({ s with c := s.c + 1, d := 0 }, w, .wait)

/-- The protocol (internal form). -/
noncomputable def stProto : Protocol St (ℕ × ℕ) D where
  init k := ⟨⟨k % 2, Nat.mod_lt _ (by norm_num)⟩, 0, 0⟩
  board0 := (0, 0)
  act s v := actF S s v.board

end Protocol

/-- **The two-agent protocol with the map `S`** (an st-numbering of `G` from `h`). -/
noncomputable def stProtocol (G : PortGraph V D) (h : V) (S : StNumbering G h) :
    Protocol St (ℕ × ℕ) D :=
  stProto S

/-! ## The invariant -/

section Inv

variable {G : PortGraph V D} {h : V} (S : StNumbering G h) (b : V)

/-- The configurations. -/
abbrev Cfg (V : Type*) (D : ℕ) := Config V St (ℕ × ℕ) D 2

/-- The facts about agent `i`, in state `s`, status `st`, at node `x`, with report `a`. -/
structure AgOK (i : Fin 2) (s : St) (st : Status D) (x : V) (a : ℕ) : Prop where
  hid : s.id = i
  hc : s.c ≤ mm S b i
  ha : a ≤ s.c
  haeq : 1 ≤ s.d → a = s.c
  hd : s.d ≤ 2 * len S i s.c
  hhere : st = .here → x = u S i s.c (dist (len S i s.c) s.d) ∧
    (s.c = mm S b i → s.d < len S i s.c)
  htr : ∀ p, st = .transit p → 1 ≤ s.d ∧ portAt S i s.c (s.d - 1) = some p ∧
    x = u S i s.c (dist (len S i s.c) (s.d - 1)) ∧ (s.c = mm S b i → s.d ≤ len S i s.c)
  hdead : st = .dead → s.c = mm S b i ∧ 1 ≤ s.d
  hdone : ∀ o, st = .done o → x = h ∧ o = path S i s.c ∧ s.d = 0 ∧ s.c = mm S b i

/-- Agent `i` is **doomed**: it is on the round trip to the black hole. -/
def Doom (i : Fin 2) (s : St) : Prop := s.c = mm S b i ∧ 1 ≤ s.d

/-- The facts about agent `i` in `c`. -/
def AgOf (c : Cfg V D) (i : Fin 2) : Prop :=
  AgOK S b i (c.state i) (c.status i) (c.pos i) (get (c.board h) i)

/-- **The invariant**. -/
def Inv (c : Cfg V D) : Prop :=
  (∀ i, AgOf S b c i) ∧ ∀ i, ¬ (Doom S b i (c.state i) ∧ Doom S b (oth i) (c.state (oth i)))

lemma inv_glue (c c' : Cfg V D) (j : Fin 2) (hI : Inv S b c)
    (hst : c'.state (oth j) = c.state (oth j)) (hsta : c'.status (oth j) = c.status (oth j))
    (hpos : c'.pos (oth j) = c.pos (oth j))
    (hbd : get (c'.board h) (oth j) = get (c.board h) (oth j))
    (hok : AgOf S b c' j)
    (hdoom : Doom S b j (c'.state j) →
      Doom S b j (c.state j) ∨ get (c.board h) (oth j) < mm S b (oth j)) :
    Inv S b c' := by
  have hother : AgOf S b c' (oth j) := by
    unfold AgOf; rw [hst, hsta, hpos, hbd]; exact hI.1 (oth j)
  have key : ¬ (Doom S b j (c'.state j) ∧ Doom S b (oth j) (c'.state (oth j))) := by
    rintro ⟨h1, h2⟩
    rw [hst] at h2
    rcases hdoom h1 with h3 | h3
    · exact hI.2 j ⟨h3, h2⟩
    · have := (hI.1 (oth j)).haeq h2.2
      rw [this, h2.1] at h3; exact lt_irrefl _ h3
  refine ⟨fun i => ?_, fun i => ?_⟩
  · rcases fin2_cases i j with rfl | rfl
    · exact hok
    · exact hother
  · rcases fin2_cases i j with rfl | rfl
    · exact key
    · rw [oth_oth]; exact fun hh => key ⟨hh.2, hh.1⟩

/-- The length of all the paths together (a bound on each path used). -/
noncomputable def Lsum : ℕ := ∑ j ∈ Finset.range S.seq.length, (len S 0 j + len S 1 j)

lemma len_le_Lsum {i : Fin 2} {c : ℕ} (hc : c < S.seq.length) : len S i c ≤ Lsum S := by
  have : len S 0 c + len S 1 c ≤ Lsum S :=
    Finset.single_le_sum (f := fun j => len S 0 j + len S 1 j) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.2 hc)
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one] <;> omega

/-- The position of an agent in its round trip. -/
def tau (s : St) : Status D → ℕ
  | .here => 2 * s.d
  | .transit _ => 2 * s.d - 1
  | _ => 0

/-- **The measure**. -/
noncomputable def mu (s : St) (st : Status D) : ℕ := s.c * (4 * Lsum S + 4) + tau s st

/-- The agent has stopped or is dead. -/
def Term (st : Status D) : Prop := st = .dead ∨ ∃ o, st = .done o

/-- What a step of agent `j` must achieve. -/
def Good (c c' : Cfg V D) (j : Fin 2) : Prop :=
  get (c'.board h) (oth j) = get (c.board h) (oth j) ∧ AgOf S b c' j ∧
  (Doom S b j (c'.state j) →
    Doom S b j (c.state j) ∨ get (c.board h) (oth j) < mm S b (oth j)) ∧
  (Term (c'.status j) ∨ mu S (c.state j) (c.status j) < mu S (c'.state j) (c'.status j))

lemma actStep_eq (c : Cfg V D) (j : Fin 2) (s' : St) (w' : ℕ × ℕ) (a : Action D)
    (hr : actF S (c.state j) (c.board (c.pos j)) = (s', w', a)) :
    actStep (net G) (stProto S) c j =
      { c with state := Function.update c.state j s'
               board := Function.update c.board (c.pos j) w'
               status := Function.update c.status j (afterAct (net G) (c.pos j) a) } := by
  have : (stProto S).act (c.state j) (viewOf (net G) c j) = (s', w', a) := hr
  simp only [actStep, this]
  congr
  exact Subsingleton.elim _ _

lemma afterAct_go (x : V) (p : Fin D) (hp : p.val < G.degree x) :
    afterAct (net G) x (.go p) = .transit p := by
  simp [afterAct, net, hp]

end Inv

lemma afterAct_wait' (N : Net V D) (x : V) : afterAct N x .wait = .here := rfl

lemma afterAct_stop' (N : Net V D) (x : V) (o : List (Fin D)) :
    afterAct N x (.stop o) = .done o := rfl

/-! ## One step of an agent -/

section Step

variable {G : PortGraph V D} {h : V} (S : StNumbering G h) {b : V} (hb : b ≠ h)
include hb

lemma good_here (c : Cfg V D) (hI : Inv S b c) (j : Fin 2) (hs : c.status j = .here) :
    Good S b c (step (net G) b (stProto S) c (j, true)) j := by
  rw [step_here _ _ _ c j hs]
  have hoth := hI.1 (oth j)
  have hsum := mm_sum S hb j
  obtain ⟨hid, hc, ha, haeq, hd, hhere, -, -, -⟩ := hI.1 j
  obtain ⟨hx, hlt⟩ := hhere hs
  generalize hsd : c.state j = s at hid hc ha haeq hd hx hlt
  have hcm : s.c < S.seq.length := lt_of_le_of_lt hc (mm_lt S hb j)
  have hL := len_pos S (i := j) hcm
  have hLs := len_le_Lsum S (i := j) hcm
  by_cases hstop : s.d = 0 ∧ S.seq.length - 1 ≤ s.c + get (c.board (c.pos j)) (oth j)
  · -- stop
    obtain ⟨hd0, hle⟩ := hstop
    have hxh : c.pos j = h := by rw [hx, hd0]; simp [dist, u_zero]
    have hr : actF S (c.state j) (c.board (c.pos j)) =
        (s, put (c.board (c.pos j)) j s.c, .stop (path S j s.c)) := by
      simp [actF, hsd, hid, hd0, hle]
    rw [actStep_eq S c j _ _ _ hr, afterAct_stop']
    rw [hxh] at hle
    have hcm' : s.c = mm S b j := by have := hoth.ha; have := hoth.hc; om
    simp only [Good, AgOf, Function.update_self, hxh, get_put_oth, get_put_self]
    refine ⟨trivial, ⟨hid, hc, le_rfl, (by om), (by om), (by intro hh; cases hh),
      (by intro p hh; cases hh), (by intro hh; cases hh), fun o ho => ⟨rfl, ?_, hd0, hcm'⟩⟩,
      (fun hh => absurd hh.2 (by om)), Or.inl (Or.inr ⟨_, rfl⟩)⟩
    cases ho; rfl
  by_cases hdl : s.d < 2 * len S j s.c
  · obtain ⟨p, hp, hval, hnb⟩ := port_lemma S (i := j) hcm hdl
    rw [← hx] at hval hnb
    have hgo := afterAct_go (G := G) (c.pos j) p hval
    by_cases hd0 : s.d = 0
    · -- leave home
      have hxh : c.pos j = h := by rw [hx, hd0]; simp [dist, u_zero]
      have hle : ¬ (S.seq.length - 1 ≤ s.c + get (c.board h) (oth j)) := fun hh =>
        hstop ⟨hd0, by rw [hxh]; exact hh⟩
      have hr : actF S (c.state j) (c.board (c.pos j)) =
          ({ s with d := s.d + 1 }, put (c.board (c.pos j)) j s.c, .go p) := by
        rw [hxh]
        simp only [actF, hsd, hid, hd0, hle, and_false, ↓reduceIte, true_and]
        rw [hd0] at hdl hp
        simp only [hdl, ↓reduceIte, hp, hd0]
      rw [actStep_eq S c j _ _ _ hr, hgo]
      simp only [Good, AgOf, Function.update_self]
      try dsimp only
      simp only [hxh, Function.update_self, get_put_oth, get_put_self]
      rw [hxh] at hx
      refine ⟨trivial, ⟨hid, hc, le_rfl, fun _ => rfl, (by om), (by intro hh; cases hh),
        fun q hq => ?_, (by intro hh; cases hh), (by intro o hh; cases hh)⟩,
        fun hD => Or.inr ?_, Or.inr ?_⟩
      · cases hq
        refine ⟨by om, by simpa [hd0] using hp, by simpa using hx, fun hh => ?_⟩
        have := hlt hh; om
      · have := hD.1; dsimp only at this; om
      · simp only [mu, tau, hs, hsd]; om
    · -- walk on
      have hr : actF S (c.state j) (c.board (c.pos j)) =
          ({ s with d := s.d + 1 }, c.board (c.pos j), .go p) := by
        simp only [actF, hsd, hid, hd0, false_and, ↓reduceIte, hdl, hp]
      rw [actStep_eq S c j _ _ _ hr, hgo]
      simp only [Good, AgOf, Function.update_self, Function.update_eq_self]
      try dsimp only
      refine ⟨trivial, ⟨hid, hc, ha, fun _ => haeq (by om), (by om),
        (by intro hh; cases hh), fun q hq => ?_, (by intro hh; cases hh),
        (by intro o hh; cases hh)⟩, fun hD => Or.inl (by rw [hsd]; exact ⟨hD.1, by om⟩), Or.inr ?_⟩
      · cases hq
        refine ⟨by om, by simpa using hp, by simpa using hx, fun hh => ?_⟩
        have := hlt hh; om
      · simp only [mu, tau, hs, hsd]; om
  · -- back home: the node was safe
    have hd2 : s.d = 2 * len S j s.c := by om
    have hd0 : s.d ≠ 0 := by om
    have hcl : s.c ≠ mm S b j := fun hh => by have := hlt hh; om
    have hxh : c.pos j = h := by
      have : dist (len S j s.c) (2 * len S j s.c) = 0 := by unfold dist; split_ifs <;> om
      rw [hx, hd2, this, u_zero]
    have hr : actF S (c.state j) (c.board (c.pos j)) =
        ({ s with c := s.c + 1, d := 0 }, c.board (c.pos j), .wait) := by
      simp only [actF, hsd, hid, hd0, false_and, ↓reduceIte, hdl]
    rw [actStep_eq S c j _ _ _ hr, afterAct_wait']
    simp only [Good, AgOf, Function.update_self, Function.update_eq_self]
    try dsimp only
    have hcm1 : s.c + 1 < S.seq.length := by have := mm_lt S hb j; om
    have hL1 := len_pos S (i := j) hcm1
    refine ⟨trivial, ⟨hid, by om, by have := haeq (by om); om, (by intro hh; om),
      (by om), fun _ => ⟨?_, fun _ => by om⟩, (by intro q hh; cases hh),
      (by intro hh; cases hh), (by intro o hh; cases hh)⟩,
      (fun hD => absurd hD.2 (by om)), Or.inr ?_⟩
    · rw [hxh]; simp [dist, u_zero]
    · simp only [mu, tau, hs, hsd]
      rw [add_mul, one_mul]
      om

lemma good_transit (c : Cfg V D) (hI : Inv S b c) (j : Fin 2) (p : Fin D)
    (hs : c.status j = .transit p) :
    Good S b c (step (net G) b (stProto S) c (j, true)) j := by
  rw [step_transit _ _ _ c j p hs]
  obtain ⟨hid, hc, ha, haeq, hd, -, htr, -, -⟩ := hI.1 j
  obtain ⟨hd1, hpo, hx, hle⟩ := htr p hs
  generalize hsd : c.state j = s at hid hc ha haeq hd hd1 hpo hx hle
  have hcm : s.c < S.seq.length := lt_of_le_of_lt hc (mm_lt S hb j)
  obtain ⟨q, hq, hval, hnb⟩ := port_lemma S (i := j) hcm (d := s.d - 1) (by om)
  rw [hpo] at hq
  obtain rfl : p = q := Option.some.inj hq
  rw [Nat.sub_add_cancel hd1, ← hx] at hnb
  have hnb' : (net G).nbr (c.pos j) p = u S j s.c (dist (len S j s.c) s.d) := hnb
  have hdl := dist_le (len S j s.c) s.d
  unfold arriveStep
  rw [hnb']
  by_cases hbd : u S j s.c (dist (len S j s.c) s.d) = b
  · rw [if_pos hbd]
    obtain ⟨hcm', -⟩ := (u_eq_b_iff S hb hc hdl).1 hbd
    simp only [Good, AgOf, Function.update_self, hsd]
    exact ⟨trivial, ⟨hid, hc, ha, haeq, hd, (by intro hh; cases hh), (by intro q hh; cases hh),
      fun _ => ⟨hcm', hd1⟩, (by intro o hh; cases hh)⟩, fun hh => Or.inl hh, Or.inl (Or.inl rfl)⟩
  · rw [if_neg hbd]
    simp only [Good, AgOf, Function.update_self, hsd]
    refine ⟨trivial, ⟨hid, hc, ha, haeq, hd, fun _ => ⟨rfl, fun hh => ?_⟩, (by intro q hh; cases hh),
      (by intro hh; cases hh), (by intro o hh; cases hh)⟩, fun hh => Or.inl hh, Or.inr ?_⟩
    · have h1 := hle hh
      have hdd : dist (len S j s.c) s.d = s.d := by unfold dist; rw [if_pos h1]
      by_contra hc'
      exact hbd ((u_eq_b_iff S hb hc hdl).2 ⟨hh, by om⟩)
    · simp only [mu, tau, hs]; om

end Step

/-! ## Every step preserves the invariant -/

section Run

variable {G : PortGraph V D} {h : V} (S : StNumbering G h) {b : V} (hb : b ≠ h)

lemma inv_init (hb : b ≠ h) : Inv S b (init (k := 2) (stProto S) h) := by
  refine ⟨fun i => ?_, fun i => ?_⟩
  · have hid : (⟨i.val % 2, Nat.mod_lt _ (by norm_num)⟩ : Fin 2) = i :=
      Fin.ext (Nat.mod_eq_of_lt i.isLt)
    have hm : 0 < S.seq.length := lt_of_le_of_lt (Nat.zero_le _) (mm_lt S hb i)
    have hL := len_pos S (i := i) hm
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [init, stProto, hid, BlackHoleRingTwoAgents.get, dist, u_zero] <;> omega
  · simp [Doom, init, stProto]

lemma inv_of_good (c : Cfg V D) (hI : Inv S b c) (j : Fin 2)
    (hG : Good S b c (step (net G) b (stProto S) c (j, true)) j) :
    Inv S b (step (net G) b (stProto S) c (j, true)) := by
  obtain ⟨h1, h2, h3, -⟩ := hG
  obtain ⟨p1, p2, -, p4⟩ := step_other (net G) b (stProto S) c (j, true) (oth j) (oth_ne j)
  exact inv_glue S b c _ j hI p4 p2 p1 h1 h2 h3

include hb

lemma inv_step (c : Cfg V D) (hI : Inv S b c) (e : Fin 2 × Bool) :
    Inv S b (step (net G) b (stProto S) c e) := by
  obtain ⟨j, x⟩ := e
  cases x with
  | false => simpa using hI
  | true =>
    cases hs : c.status j with
    | here => exact inv_of_good S c hI j (good_here S hb c hI j hs)
    | transit p => exact inv_of_good S c hI j (good_transit S hb c hI j p hs)
    | dead => rw [step_dead _ _ _ c j hs]; exact hI
    | done o => rw [step_done _ _ _ c j o hs]; exact hI

lemma inv_run (σ : ℕ → Fin 2 × Bool) :
    ∀ t, Inv S b (run (net G) b h (stProto S) σ t)
  | 0 => inv_init S hb
  | t + 1 => inv_step S hb _ (inv_run σ t) (σ t)

omit hb in
lemma step_not_mine (c : Cfg V D) (e : Fin 2 × Bool) (i : Fin 2) (he : e ≠ (i, true)) :
    (step (net G) b (stProto S) c e).state i = c.state i ∧
      (step (net G) b (stProto S) c e).status i = c.status i := by
  by_cases hi : i = e.1
  · obtain ⟨j, x⟩ := e
    simp only at hi
    subst hi
    cases x with
    | false => simp
    | true => exact absurd rfl he
  · obtain ⟨-, h2, -, h4⟩ := step_other (net G) b (stProto S) c e i hi
    exact ⟨h4, h2⟩

/-- **Progress**. -/
lemma live (σ : ℕ → Fin 2 × Bool) (i : Fin 2) :
    ∀ t, Term ((run (net G) b h (stProto S) σ t).status i) ∨
      count σ i t ≤ mu S ((run (net G) b h (stProto S) σ t).state i)
        ((run (net G) b h (stProto S) σ t).status i) := by
  intro t
  induction t with
  | zero => right; simp [count]
  | succ t ih =>
    have hI := inv_run S hb σ t
    change Term ((step (net G) b (stProto S) (run (net G) b h (stProto S) σ t)
        (σ t)).status i) ∨ count σ i (t + 1) ≤
      mu S ((step (net G) b (stProto S) (run (net G) b h (stProto S) σ t) (σ t)).state i)
        ((step (net G) b (stProto S) (run (net G) b h (stProto S) σ t) (σ t)).status i)
    rw [count_succ]
    set c := run (net G) b h (stProto S) σ t
    by_cases he : σ t = (i, true)
    · simp only [he, ↓reduceIte]
      have hnt : ∀ st : Status D, ¬ Term st → (st = .here ∨ ∃ p, st = .transit p) := by
        intro st hst
        cases st with
        | here => exact Or.inl rfl
        | transit p => exact Or.inr ⟨p, rfl⟩
        | dead => exact absurd (Or.inl rfl) hst
        | done o => exact absurd (Or.inr ⟨o, rfl⟩) hst
      by_cases ht : Term (c.status i)
      · left
        rcases ht with hd | ⟨o, ho⟩
        · exact Or.inl (step_dead_stable _ _ _ c _ i hd)
        · exact Or.inr ⟨o, (step_done_stable _ _ _ c _ i o ho).1⟩
      · have hih := ih.resolve_left ht
        have hG : Good S b c (step (net G) b (stProto S) c (i, true)) i := by
          rcases hnt _ ht with hs | ⟨p, hs⟩
          · exact good_here S hb c hI i hs
          · exact good_transit S hb c hI i p hs
        rcases hG.2.2.2 with h1 | h1
        · exact Or.inl h1
        · right; omega
    · simp only [he, ↓reduceIte, add_zero]
      obtain ⟨h1, h2⟩ := step_not_mine S c (σ t) i he
      rw [h1, h2]
      exact ih

/-- The measure is bounded. -/
lemma mu_le (c : Cfg V D) (i : Fin 2) (hA : AgOf S b c i) :
    mu S (c.state i) (c.status i) ≤ S.seq.length * (4 * Lsum S + 4) + 4 * Lsum S := by
  have hc : (c.state i).c ≤ S.seq.length := by
    have := hA.hc; have := mm_lt S hb i; omega
  have hcm : (c.state i).c < S.seq.length := lt_of_le_of_lt hA.hc (mm_lt S hb i)
  have hLs := len_le_Lsum S (i := i) hcm
  have hd := hA.hd
  have ht : tau (c.state i) (c.status i) ≤ 4 * Lsum S := by
    cases c.status i <;> simp only [tau] <;> omega
  unfold mu
  have : (c.state i).c * (4 * Lsum S + 4) ≤ S.seq.length * (4 * Lsum S + 4) :=
    Nat.mul_le_mul_right _ hc
  omega

/-- The output of a stopped agent leads to the black hole. -/
lemma follow_path (i : Fin 2) :
    follow (net G) h (path S i (mm S b i)) = some b := by
  have hm := mm_lt S hb i
  have hps := path_spec S (i := i) hm
  rw [follow_eq G _ _ (fun k hk => (hps.1 k hk).2), hps.2, (ord_eq_b_iff S hb i hm).2 rfl]

/-- The internal form of the main theorem. -/
theorem solves_stProto : Solves G h b (stProto S) 2 := by
  refine ⟨by norm_num, fun σ hσ => ?_⟩
  set K := S.seq.length * (4 * Lsum S + 4) + 4 * Lsum S + 1
  obtain ⟨t₀, h₀⟩ := count_unbounded σ hσ 0 K
  obtain ⟨t₁, h₁⟩ := count_unbounded σ hσ 1 K
  refine ⟨max t₀ t₁, ?_⟩
  set T := max t₀ t₁
  have hc : ∀ i : Fin 2, K ≤ count σ i T := by
    intro i
    fin_cases i
    · exact h₀.trans (count_mono σ 0 (le_max_left _ _))
    · exact h₁.trans (count_mono σ 1 (le_max_right _ _))
  have hI := inv_run S hb σ T
  have hterm : ∀ i, Term ((run (net G) b h (stProto S) σ T).status i) := fun i =>
    (live S hb σ i T).resolve_right (by
      have := mu_le S hb _ i (hI.1 i); have := hc i; omega)
  have halive : ∃ i, Alive (run (net G) b h (stProto S) σ T) i := by
    by_contra hcon
    push Not at hcon
    have d0 := (hI.1 0).hdead (not_not.mp (hcon 0))
    have d1 := (hI.1 (oth 0)).hdead (not_not.mp (hcon (oth 0)))
    exact hI.2 0 ⟨d0, d1⟩
  refine ⟨halive, fun i hi => ?_⟩
  rcases hterm i with hd | ⟨o, ho⟩
  · exact absurd hd hi
  · obtain ⟨hx, hoo, -, hcm⟩ := (hI.1 i).hdone o ho
    refine ⟨o, ho, ?_⟩
    rw [hx, hoo, hcm]
    exact follow_path S hb i

end Run

/-! ## The theorems -/

/-- **Two agents with a map locate the black hole on every graph with an st-numbering.**  The
protocol `stProtocol G h S` depends on the graph, the home base and the st-numbering `S`
(the map), not on the black hole `b`; it works for every position `b ≠ h` and every fair
schedule. -/
theorem two_agents_solve_st {V : Type*} [DecidableEq V] {D : ℕ} (G : PortGraph V D)
    (h : V) (S : StNumbering G h) (b : V) (hb : b ≠ h) :
    Solves G h b (stProtocol G h S) 2 :=
  solves_stProto S hb

/-! ## The coded protocol -/

/-- The code of a state. -/
def encS (s : St) : ℕ := Nat.pair s.id.val (Nat.pair s.c s.d)

/-- Decoding a state. -/
def decS (k : ℕ) : St :=
  ⟨⟨k.unpair.1 % 2, Nat.mod_lt _ (by norm_num)⟩, k.unpair.2.unpair.1, k.unpair.2.unpair.2⟩

lemma decS_encS (s : St) : decS (encS s) = s := by
  obtain ⟨⟨i, hi⟩, c, d⟩ := s
  simp [encS, decS, Nat.unpair_pair, Nat.mod_eq_of_lt hi]

/-- The code of a whiteboard content. -/
def encW (w : ℕ × ℕ) : ℕ := Nat.pair w.1 w.2

/-- Decoding a whiteboard content. -/
def decW (k : ℕ) : ℕ × ℕ := Nat.unpair k

lemma decW_encW (w : ℕ × ℕ) : decW (encW w) = w := by simp [encW, decW, Nat.unpair_pair]

/-- The protocol with states and whiteboards coded by natural numbers. -/
noncomputable def stProtocolCoded (G : PortGraph V D) (h : V) (S : StNumbering G h) :
    Protocol ℕ ℕ D :=
  codeProtocol (stProtocol G h S) encS decS encW decW

/-- **The coded protocol solves every instance.** -/
theorem two_agents_solve_st_coded {V : Type*} [DecidableEq V] {D : ℕ} (G : PortGraph V D)
    (h : V) (S : StNumbering G h) (b : V) (hb : b ≠ h) :
    Solves G h b (stProtocolCoded G h S) 2 :=
  solves_code _ _ _ _ _ decS_encS decW_encW G h b (two_agents_solve_st G h S b hb)

end MobilityMatters.Papers.BlackHoleMapTwoAgents
