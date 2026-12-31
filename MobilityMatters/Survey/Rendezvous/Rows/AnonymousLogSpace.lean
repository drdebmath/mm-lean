module

public import MobilityMatters.Survey.Rendezvous.DelayRowsWalk
public import MobilityMatters.Theorems.UniversalExploration
public import MobilityMatters.Survey.Rendezvous.FeasibleStartsLeafCentre
public import MobilityMatters.Formalization.Bound.Rendezvous.Anonymous
public import Mathlib.Data.Nat.Pairing
public import Mathlib.Data.Nat.Size
public import Mathlib.Tactic.IntervalCases

@[expose] public section

/-!
# Rendezvous of anonymous agents with `O(log n)` bits from every nonsymmetric start (hub task #6709)

The upper row of [Czyzowicz2012Forget] at `model_anonymous_nonsym`: one program for two anonymous
agents meets from every pair of start nodes with different views, with every delay, and its
register holds `O(log n)` bits over all rounds of all runs on a graph with `n` nodes.

| Source | Lean name | Status |
|---|---|---|
| [Czyzowicz2012Forget] Theorem 1 (PDF p. 8), the row | `obligation_Czyzowicz2012Forget_anonymous_0` | PROVED at `model_anonymous_nonsym` (a dormant agent can be met; see the reading below) |
| a universal exploration sequence tells nonsymmetric nodes apart (role of Lemma 2, PDF pp. 5-6) | `equalViews_of_sym`, `Cubic.cover`, used in `dart_meet` | PROVED (another proof: pairs of darts) |
| a walk retraced with no stack of ports (role of the UXS with backtracking, PDF p. 4) | `Cubic.walk_bwd`, `dartCubic` | PROVED |
| meeting with every delay (role of SimRV and its delayed version, PDF p. 8) | `meet_dir`, `dart_meet`, `solo_meet` | PROVED (another schedule) |
| `O(log n)` bits | `size_enc_le`, `solves_and_bits` | PROVED (the bits of the register, from its largest value) |

**Proof.**  A dart `(v, j)`, `j < 3 deg v`, stands for the port `j / 3` of `v`.  The three moves
"next offset", "previous offset", "cross the edge" make the darts, and the pairs of darts, a simple
3-regular graph in which a move is undone from the move alone; so an agent that knows its clock and
its offset can walk a sequence and come back.  A universal exploration sequence for the pairs of
darts (`KowalskiUXS.exists_uxs`) reaches a pair with different (degree, offset) from every
nonsymmetric pair of starts (`equalViews_of_sym`).  Phase `m` uses the sequence `u` for `m` nodes
and has a chunk for every index `i` and symbol `σ`: walk `i` steps, set the bit to "the symbol is
`σ`", walk back, then make `(m + 1)^73` sweeps (`u` and back) if the bit is set and wait as long if
not.  Two agents whose delay is below the end of phase `n` meet in a chunk of a phase `m = O(n^2)`
in which one sweeps and the other waits; for a larger delay the first agent finds the second
one asleep in phase `n`.  The register is (clock, offset, bit), a number polynomial in `n` until the
meeting; then both agents stay.

**Reading of the row.**
* The agents of Theorem 1 are made for the graphs with at most `n` nodes; the program here is one for
  all graphs and is not given `n`.
* The memory of the model is the register (one internal state, one datum, the port register unused).
  The schedule (`thePlan`), with its exploration sequences, is a fixed table of the program: Compute
  is any function in the model.  That the table can be computed in logarithmic space (Reingold's
  theorem, used by the paper, PDF p. 4) is NOT FORMALISED.
* As everywhere in this model, an agent met before its wake-up round counts as met; a sleeping agent
  wakes beside the other one and stays.
* The view of the model shows the arrival port of every port before the move; the program reads it
  only for the port it is about to cross, which the paper's agent learns on arrival.
* Symmetric starts are excluded by the row's model: Lemma 1 (PDF p. 4).
* No time bound is claimed (the row has none); `solo_meet` gives a polynomial one.
-/

namespace MobilityMatters.Survey.Rendezvous.Rows.AnonymousLogSpace

open MobilityMatters.Graphs.AgentsRound MobilityMatters.Survey.Rendezvous.FeasibleStarts

/-! ### Walks that can be undone without a stack -/

/-- A set with three moves `nx`, `pv`, `cr` ("next", "previous", "cross"): `pv` undoes `nx`, `cr`
undoes itself, and the three moves lead to three different points, none of them the point left.
It is a simple 3-regular port-labelled graph in which the reverse of a move depends on the move
alone. -/
structure Cubic (X : Type) where
  nx : X → X
  pv : X → X
  cr : X → X
  pv_nx : ∀ x, pv (nx x) = x
  nx_pv : ∀ x, nx (pv x) = x
  cr_cr : ∀ x, cr (cr x) = x
  nx_ne_pv : ∀ x, nx x ≠ pv x
  cr_ne_nx : ∀ x, cr x ≠ nx x
  cr_ne_pv : ∀ x, cr x ≠ pv x
  nx_ne : ∀ x, nx x ≠ x
  pv_ne : ∀ x, pv x ≠ x
  cr_ne : ∀ x, cr x ≠ x

/-- The instruction that undoes the instruction `o` (read modulo 3). -/
def inv (o : ℕ) : ℕ := (3 - o % 3) % 3

/-- The instructions that undo the list `l`. -/
def bwd (l : List ℕ) : List ℕ := (l.map inv).reverse

namespace Cubic

variable {X Y : Type} (C : Cubic X)

/-- One instruction: `0` crosses, `1` is "next", `2` is "previous" (modulo 3). -/
def act (o : ℕ) (x : X) : X :=
  if o % 3 = 0 then C.cr x else if o % 3 = 1 then C.nx x else C.pv x

/-- The point reached by a list of instructions. -/
def walk (x : X) (l : List ℕ) : X := l.foldl (fun y o => C.act o y) x

theorem act_inv (o : ℕ) (x : X) : C.act (inv o) (C.act o x) = x := by
  have h : o % 3 = 0 ∨ o % 3 = 1 ∨ o % 3 = 2 := by omega
  rcases h with h | h | h <;> simp [act, inv, h, C.pv_nx, C.nx_pv, C.cr_cr]

theorem act_mod (o : ℕ) (x : X) : C.act (o % 3) x = C.act o x := by simp [act]

theorem act_ne (o : ℕ) (x : X) : C.act o x ≠ x := by
  unfold act; split_ifs
  · exact C.cr_ne x
  · exact C.nx_ne x
  · exact C.pv_ne x

theorem act_inj {p q : ℕ} (hp : p < 3) (hq : q < 3) (hpq : p ≠ q) (x : X) :
    C.act p x ≠ C.act q x := by
  have h1 := C.nx_ne_pv x
  have h2 := C.cr_ne_nx x
  have h3 := C.cr_ne_pv x
  interval_cases p <;> interval_cases q <;> simp_all [act, Ne.symm h1, Ne.symm h2, Ne.symm h3]

@[simp] theorem walk_nil (x : X) : C.walk x [] = x := rfl

@[simp] theorem walk_cons (x : X) (o : ℕ) (l : List ℕ) :
    C.walk x (o :: l) = C.walk (C.act o x) l := rfl

theorem walk_append (x : X) (l l' : List ℕ) : C.walk x (l ++ l') = C.walk (C.walk x l) l' := by
  simp [walk, List.foldl_append]

/-- **The way back**: the undoing instructions lead back to the start. -/
theorem walk_bwd (l : List ℕ) : ∀ x : X, C.walk (C.walk x l) (bwd l) = x := by
  induction l with
  | nil => intro x; rfl
  | cons o l ih =>
    intro x
    have h : bwd (o :: l) = bwd l ++ [inv o] := by simp [bwd]
    rw [h, walk_append, walk_cons C x, ih]
    exact C.act_inv o x

/-- The points reached from `x0`. -/
def Reach (x0 : X) : Type := {y : X // ∃ l, C.walk x0 l = y}

/-- The points reached from `x0`, as a port-labelled graph with three ports at every node. -/
def port (x0 : X) : PortGraph (C.Reach x0) 3 where
  degree _ := 3
  degree_le _ := le_rfl
  nbr y p := ⟨C.act p.val y.1, by
    obtain ⟨l, h⟩ := y.2
    exact ⟨l ++ [p.val], by rw [walk_append, h]; rfl⟩⟩
  nbr_inj := fun v p q _ _ hpq h =>
    C.act_inj p.isLt q.isLt (fun he => hpq (Fin.ext he)) v.1 (congrArg Subtype.val h)
  rev _ p := ⟨inv p.val, Nat.mod_lt _ (by decide)⟩
  rev_valid _ p _ := Nat.mod_lt _ (by decide)
  rev_spec v p _ := Subtype.ext (C.act_inv p.val v.1)

theorem follow_port (x0 : X) (l : List ℕ) : ∀ s : C.Reach x0,
    (DelayRows.follow (C.port x0) s l).1 = C.walk s.1 l := by
  induction l with
  | nil => intro s; rfl
  | cons p l ih =>
    intro s
    have h3 : p % 3 < 3 := Nat.mod_lt _ (by decide)
    have h : p % (C.port x0).degree s < (C.port x0).degree s ∧ p % (C.port x0).degree s < 3 :=
      ⟨h3, h3⟩
    rw [DelayRows.follow, dite_eq_left h, ih, walk_cons]
    exact congrArg (fun z => C.walk z l) (C.act_mod p s.1)

/-- **A universal exploration sequence visits every point reached from the start**, on a
three-move set with at most `N` points. -/
theorem cover {U : ℕ → List ℕ} {c : ℕ} (hU : KowalskiDefs.IsUXS U c) [Finite X] {N : ℕ}
    (hN : Nat.card X ≤ N) (x0 : X) (l : List ℕ) :
    ∃ j ≤ (U N).length, C.walk x0 ((U N).take j) = C.walk x0 l := by
  classical
  have : Finite (C.Reach x0) := Subtype.finite
  let _ : Fintype (C.Reach x0) := Fintype.ofFinite _
  let H : SimpleGraph (C.Reach x0) :=
    SimpleGraph.fromRel fun v w => ∃ p : Fin 3, (C.port x0).nbr v p = w
  have hH : ∀ v w, H.Adj v w ↔ ∃ p : Fin 3, p.val < (C.port x0).degree v ∧
      (C.port x0).nbr v p = w := by
    intro v w
    rw [SimpleGraph.fromRel_adj]
    constructor
    · rintro ⟨-, ⟨p, h⟩ | ⟨p, h⟩⟩
      · exact ⟨p, p.isLt, h⟩
      · exact ⟨(C.port x0).rev w p, Nat.mod_lt _ (by decide), by
          rw [← h]; exact (C.port x0).rev_spec w p p.isLt⟩
    · rintro ⟨p, -, h⟩
      exact ⟨fun he => C.act_ne p.val v.1 (congrArg Subtype.val (h.trans he.symm)),
        Or.inl ⟨p, h⟩⟩
  let s0 : C.Reach x0 := ⟨x0, [], rfl⟩
  have hr : ∀ (l : List ℕ) (s : C.Reach x0), H.Reachable s
      (DelayRows.follow (C.port x0) s l) := by
    intro l
    induction l with
    | nil => intro s; exact SimpleGraph.Reachable.refl _
    | cons p l ih =>
      intro s
      have h3 : p % 3 < 3 := Nat.mod_lt _ (by decide)
      have h : p % (C.port x0).degree s < (C.port x0).degree s ∧
          p % (C.port x0).degree s < 3 := ⟨h3, h3⟩
      rw [DelayRows.follow, dite_eq_left h]
      exact (SimpleGraph.Adj.reachable ((hH _ _).2 ⟨_, h.1, rfl⟩)).trans (ih _)
  have hs : ∀ y : C.Reach x0, H.Reachable s0 y := by
    rintro ⟨y, l, rfl⟩
    have h := hr l s0
    rwa [show DelayRows.follow (C.port x0) s0 l = ⟨C.walk x0 l, l, rfl⟩ from
      Subtype.ext (C.follow_port x0 l s0)] at h
  have hc : H.Connected :=
    { preconnected := fun a b => (hs a).symm.trans (hs b), nonempty := ⟨s0⟩ }
  have hcard : Fintype.card (C.Reach x0) ≤ N := by
    rw [← Nat.card_eq_fintype_card]
    exact (Nat.card_le_card_of_injective _ Subtype.val_injective).trans hN
  obtain ⟨j, hj, h⟩ := hU.2.2 N (C.port x0) H hH hc hcard s0 ⟨C.walk x0 l, l, rfl⟩
  exact ⟨j, hj, by rw [← C.follow_port x0 _ s0, h]⟩

/-- Two walkers that follow the same instructions. -/
def prod (C : Cubic X) (C' : Cubic Y) : Cubic (X × Y) where
  nx z := (C.nx z.1, C'.nx z.2)
  pv z := (C.pv z.1, C'.pv z.2)
  cr z := (C.cr z.1, C'.cr z.2)
  pv_nx _ := Prod.ext (C.pv_nx _) (C'.pv_nx _)
  nx_pv _ := Prod.ext (C.nx_pv _) (C'.nx_pv _)
  cr_cr _ := Prod.ext (C.cr_cr _) (C'.cr_cr _)
  nx_ne_pv _ h := C.nx_ne_pv _ (congrArg Prod.fst h)
  cr_ne_nx _ h := C.cr_ne_nx _ (congrArg Prod.fst h)
  cr_ne_pv _ h := C.cr_ne_pv _ (congrArg Prod.fst h)
  nx_ne _ h := C.nx_ne _ (congrArg Prod.fst h)
  pv_ne _ h := C.pv_ne _ (congrArg Prod.fst h)
  cr_ne _ h := C.cr_ne _ (congrArg Prod.fst h)

theorem walk_prod (C : Cubic X) (C' : Cubic Y) (l : List ℕ) : ∀ (x : X) (y : Y),
    (C.prod C').walk (x, y) l = (C.walk x l, C'.walk y l) := by
  induction l with
  | nil => intro x y; rfl
  | cons o l ih =>
    intro x y
    have h : (C.prod C').act o (x, y) = (C.act o x, C'.act o y) := by
      unfold act prod; split_ifs <;> rfl
    rw [walk_cons, h, ih]; rfl

end Cubic

/-! ### The darts of a port-labelled graph -/

section darts

variable {V : Type} {D : ℕ} (G : PortGraph V D)

/-- A **dart**: a node `v` and an offset `j < 3 deg v`; it stands for the port `j / 3` of `v`. -/
def Dart : Type := {x : V × ℕ // x.2 < 3 * G.degree x.1}

/-- Crossing the edge of the port `j / 3`, on pairs (node, offset). -/
def crv (x : V × ℕ) : V × ℕ :=
  if h : x.2 / 3 < D then
    (G.nbr x.1 ⟨x.2 / 3, h⟩, 3 * (G.rev x.1 ⟨x.2 / 3, h⟩).val + x.2 % 3)
  else x

theorem crv_mk (u : V) (r : Fin D) (k : ℕ) (hk : k < 3) :
    crv G (u, 3 * r.val + k) = (G.nbr u r, 3 * (G.rev u r).val + k) := by
  have h1 : (3 * r.val + k) / 3 = r.val := by omega
  have h2 : (3 * r.val + k) % 3 = k := by omega
  simp only [crv, h1, h2, r.isLt, dite_true, Fin.eta]

theorem rev_rev (v : V) (p : Fin D) (hp : p.val < G.degree v) :
    G.rev (G.nbr v p) (G.rev v p) = p := by
  by_contra h
  have hv := G.rev_valid v p hp
  have h1 := G.rev_valid _ _ hv
  have h2 := G.rev_spec _ _ hv
  rw [G.rev_spec v p hp] at h1 h2
  exact G.nbr_inj v _ _ h1 hp h h2

/-- Every offset is `3 p + k` with a valid port `p`. -/
theorem dart_cases (x : Dart G) : ∃ (p : Fin D) (k : ℕ), k < 3 ∧ p.val < G.degree x.1.1 ∧
    x.1 = (x.1.1, 3 * p.val + k) := by
  have h := x.2
  have h' := G.degree_le x.1.1
  exact ⟨⟨x.1.2 / 3, by omega⟩, x.1.2 % 3, by omega, by show x.1.2 / 3 < _; omega,
    Prod.ext rfl (by show x.1.2 = 3 * (x.1.2 / 3) + x.1.2 % 3; omega)⟩

theorem crv_lt (x : Dart G) : (crv G x.1).2 < 3 * G.degree (crv G x.1).1 := by
  obtain ⟨p, k, hk, hp, hx⟩ := dart_cases G x
  rw [hx, crv_mk G _ _ _ hk]
  have := G.rev_valid _ _ hp
  show 3 * (G.rev x.1.1 p).val + k < 3 * G.degree (G.nbr x.1.1 p)
  omega

theorem crv_crv (x : Dart G) : crv G (crv G x.1) = x.1 := by
  obtain ⟨p, k, hk, hp, hx⟩ := dart_cases G x
  rw [hx, crv_mk G _ _ _ hk, crv_mk G _ _ _ hk, G.rev_spec _ _ hp, rev_rev G _ _ hp]

/-- The three moves on the darts of a graph without loops: turn to the next or to the previous
offset, or cross the edge. -/
def dartCubic (hG : ∀ v (p : Fin D), p.val < G.degree v → G.nbr v p ≠ v) : Cubic (Dart G) where
  nx x := ⟨(x.1.1, if x.1.2 + 1 < 3 * G.degree x.1.1 then x.1.2 + 1 else 0), by
    have := x.2; dsimp only; split_ifs <;> omega⟩
  pv x := ⟨(x.1.1, if x.1.2 = 0 then 3 * G.degree x.1.1 - 1 else x.1.2 - 1), by
    have := x.2; dsimp only; split_ifs <;> omega⟩
  cr x := ⟨crv G x.1, crv_lt G x⟩
  pv_nx x := Subtype.ext (Prod.ext rfl (by
    have := x.2
    by_cases h : x.1.2 + 1 < 3 * G.degree x.1.1
    · simp only [h, ite_true]; rw [ite_eq_right (by omega)]; omega
    · simp only [h, ite_false, ite_true]; omega))
  nx_pv x := Subtype.ext (Prod.ext rfl (by
    have := x.2
    by_cases h : x.1.2 = 0
    · simp only [h, ite_true]; rw [ite_eq_right (by omega)]
    · simp only [h, ite_false]; rw [ite_eq_left (by omega)]; omega))
  cr_cr x := Subtype.ext (crv_crv G x)
  nx_ne_pv x h := by
    have := x.2
    have h2 := congrArg (fun z : Dart G => z.1.2) h
    dsimp only at h2; split_ifs at h2 <;> omega
  cr_ne_nx x h := by
    obtain ⟨p, k, hk, hp, hx⟩ := dart_cases G x
    have h2 := congrArg (fun z : Dart G => z.1.1) h
    dsimp only at h2
    rw [hx, crv_mk G _ _ _ hk] at h2
    exact hG _ p hp h2
  cr_ne_pv x h := by
    obtain ⟨p, k, hk, hp, hx⟩ := dart_cases G x
    have h2 := congrArg (fun z : Dart G => z.1.1) h
    dsimp only at h2
    rw [hx, crv_mk G _ _ _ hk] at h2
    exact hG _ p hp h2
  nx_ne x h := by
    have := x.2
    have h2 := congrArg (fun z : Dart G => z.1.2) h
    dsimp only at h2; split_ifs at h2 <;> omega
  pv_ne x h := by
    have := x.2
    have h2 := congrArg (fun z : Dart G => z.1.2) h
    dsimp only at h2; split_ifs at h2 <;> omega
  cr_ne x h := by
    obtain ⟨p, k, hk, hp, hx⟩ := dart_cases G x
    have h2 := congrArg (fun z : Dart G => z.1.1) h
    dsimp only at h2
    rw [hx, crv_mk G _ _ _ hk] at h2
    exact hG _ p hp h2

variable (hG : ∀ v (p : Fin D), p.val < G.degree v → G.nbr v p ≠ v)

theorem walk_down : ∀ (j : ℕ) (x : Dart G), x.1.2 = j →
    ((dartCubic G hG).walk x (List.replicate j 2)).1 = (x.1.1, 0) := by
  intro j
  induction j with
  | zero => intro x h; exact Prod.ext rfl h
  | succ j ih =>
    intro x h
    rw [List.replicate_succ, Cubic.walk_cons]
    refine ih ((dartCubic G hG).act 2 x) ?_
    show (if x.1.2 = 0 then 3 * G.degree x.1.1 - 1 else x.1.2 - 1) = j
    split_ifs <;> omega

theorem walk_up (x : Dart G) (h : x.1.2 = 0) : ∀ t, t < 3 * G.degree x.1.1 →
    ((dartCubic G hG).walk x (List.replicate t 1)).1 = (x.1.1, t) := by
  intro t
  induction t with
  | zero => intro _; exact Prod.ext rfl h
  | succ t ih =>
    intro ht
    have h1 := ih (by omega)
    rw [List.replicate_succ', Cubic.walk_append]
    show (((dartCubic G hG).walk x (List.replicate t 1)).1.1,
      if ((dartCubic G hG).walk x (List.replicate t 1)).1.2 + 1 <
        3 * G.degree ((dartCubic G hG).walk x (List.replicate t 1)).1.1 then
        ((dartCubic G hG).walk x (List.replicate t 1)).1.2 + 1 else 0) = _
    rw [h1]
    exact Prod.ext rfl (ite_eq_left ht)

/-- Turn from the offset `j` to the offset `t` of the same node. -/
def turn (j t : ℕ) : List ℕ := List.replicate j 2 ++ List.replicate t 1

theorem walk_turn (x : Dart G) (t : ℕ) (ht : t < 3 * G.degree x.1.1) :
    ((dartCubic G hG).walk x (turn x.1.2 t)).1 = (x.1.1, t) := by
  have h := walk_down G hG _ x rfl
  rw [turn, Cubic.walk_append, walk_up G hG _ (congrArg Prod.snd h) t (by rw [h]; exact ht), h]

/-- Turn to the port `p` and cross. -/
theorem walk_cross (x : Dart G) (p : Fin D) (hp : p.val < G.degree x.1.1) :
    ((dartCubic G hG).walk x (turn x.1.2 (3 * p.val) ++ [0])).1 =
      (G.nbr x.1.1 p, 3 * (G.rev x.1.1 p).val) := by
  rw [Cubic.walk_append]
  show crv G ((dartCubic G hG).walk x (turn x.1.2 (3 * p.val))).1 = _
  rw [walk_turn G hG x _ (by omega)]
  exact crv_mk G _ p 0 (by decide)

/-- **The darts of a connected graph are connected**: every node is reached from every dart. -/
theorem dart_reach (H : SimpleGraph V)
    (hH : ∀ v w, H.Adj v w ↔ ∃ p : Fin D, p.val < G.degree v ∧ G.nbr v p = w) {v w : V}
    (q : H.Walk v w) : ∀ x : Dart G, x.1.1 = v → ∃ l, ((dartCubic G hG).walk x l).1.1 = w := by
  induction q with
  | nil => intro x h; exact ⟨[], h⟩
  | cons h q ih =>
    intro x hx
    obtain ⟨p, hp, hn⟩ := (hH _ _).1 h
    subst hx
    have hc := walk_cross G hG x p hp
    obtain ⟨l, hl⟩ := ih _ ((congrArg Prod.fst hc).trans hn)
    exact ⟨_ ++ l, by rw [Cubic.walk_append]; exact hl⟩

/-- What an agent on a dart sees: the degree of the node and its offset, as one number. -/
def sym (x : Dart G) : ℕ := Nat.pair (G.degree x.1.1) x.1.2

/-- **Darts that no common walk tells apart are at nodes with equal views.** -/
theorem equalViews_of_sym (α : List ℕ) : ∀ x y : Dart G,
    (∀ l, sym G ((dartCubic G hG).walk x l) = sym G ((dartCubic G hG).walk y l)) →
    portTrace G x.1.1 α = portTrace G y.1.1 α := by
  induction α with
  | nil =>
    intro x y h
    have h0 := (Nat.pair_eq_pair.1 (h [])).1
    change G.degree x.1.1 = G.degree y.1.1 at h0
    simp only [portTrace, h0]
  | cons p α ih =>
    intro x y h
    obtain ⟨h0, h1⟩ := Nat.pair_eq_pair.1 (h [])
    change G.degree x.1.1 = G.degree y.1.1 at h0
    change x.1.2 = y.1.2 at h1
    by_cases hp : p < G.degree x.1.1
    · have hp' : p < G.degree y.1.1 := h0 ▸ hp
      let q : Fin D := ⟨p, lt_of_lt_of_le hp (G.degree_le _)⟩
      have hx := walk_cross G hG x q hp
      have hy := walk_cross G hG y q hp'
      rw [← h1] at hy
      have h2 := (Nat.pair_eq_pair.1 (h (turn x.1.2 (3 * q.val) ++ [0]))).2
      rw [hx, hy] at h2
      have h3 : (G.rev x.1.1 q).val = (G.rev y.1.1 q).val := by
        change 3 * _ = 3 * _ at h2; omega
      have h4 := ih ((dartCubic G hG).walk x (turn x.1.2 (3 * q.val) ++ [0]))
        ((dartCubic G hG).walk y (turn x.1.2 (3 * q.val) ++ [0]))
        (fun l => by rw [← Cubic.walk_append, ← Cubic.walk_append]; exact h _)
      rw [hx, hy] at h4
      simp only [portTrace, entryPort, portStep, hp', dite_true, h0]
      exact congrArg₂ _ (Prod.ext rfl (congrArg some h3)) h4
    · have hp' : ¬ p < G.degree y.1.1 := h0 ▸ hp
      simp only [portTrace, entryPort, portStep, hp', dite_false, h0]
      exact congrArg _ (ih x y h)

theorem degree_le_card [Fintype V] (v : V) : G.degree v ≤ Fintype.card V := by
  have hle := G.degree_le v
  have h : Function.Injective fun p : Fin (G.degree v) => G.nbr v ⟨p.val, by omega⟩ := by
    intro p q h
    by_contra hpq
    exact G.nbr_inj v _ _ p.isLt q.isLt (fun he => hpq (Fin.ext (Fin.mk.inj he))) h
  simpa using Fintype.card_le_of_injective _ h

theorem dart_finite_card [Fintype V] :
    Finite (Dart G) ∧ Nat.card (Dart G) ≤ 3 * Fintype.card V * Fintype.card V := by
  let f : Dart G → V × Fin (3 * Fintype.card V) := fun x =>
    (x.1.1, ⟨x.1.2, by have := x.2; have := degree_le_card G x.1.1; omega⟩)
  have hf : Function.Injective f := by
    intro x y h
    exact Subtype.ext (Prod.ext (congrArg (fun z : V × Fin _ => z.1) h)
      (congrArg (fun z : V × Fin _ => z.2.val) h))
  refine ⟨Finite.of_injective f hf, (Nat.card_le_card_of_injective f hf).trans (le_of_eq ?_)⟩
  rw [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin, Nat.mul_comm]

end darts

/-! ### The schedule -/

/-- An instruction of the schedule: `op r c` makes the move `r`, when `c` holds only with the bit
set; `chk σ` sets the bit to "the symbol seen is `σ`". -/
inductive Ins where
  | op (r : ℕ) (c : Bool)
  | chk (σ : ℕ)

section schedule

variable {X : Type} (C : Cubic X) (code : X → ℕ)

/-- One instruction, on a point and a bit. -/
def ex : X × Bool → Ins → X × Bool
  | (x, b), .op r c => if (c && !b) = true then (x, b) else (C.act r x, b)
  | (x, _), .chk σ => (x, decide (code x = σ))

/-- A list of instructions. -/
def exL (s : X × Bool) (l : List Ins) : X × Bool := l.foldl (ex C code) s

theorem exL_append (s : X × Bool) (l l' : List Ins) :
    exL C code s (l ++ l') = exL C code (exL C code s l) l' := by
  simp [exL, List.foldl_append]

/-- The moves of a list of instructions, all of them conditional or none. -/
def fwd (c : Bool) (l : List ℕ) : List Ins := l.map fun r => .op r c

theorem exL_fwd (c b : Bool) (h : (c && !b) = false) (l : List ℕ) : ∀ x : X,
    exL C code (x, b) (fwd c l) = (C.walk x l, b) := by
  induction l with
  | nil => intro x; rfl
  | cons o l ih =>
    intro x
    have h1 : ex C code (x, b) (.op o c) = (C.act o x, b) := by simp [ex, h]
    show exL C code (ex C code (x, b) (.op o c)) (fwd c l) = _
    rw [h1, ih]; rfl

/-- Conditional instructions do nothing when the bit is not set. -/
theorem exL_off (x : X) (l : List Ins) (h : ∀ i ∈ l, ∃ r, i = .op r true) :
    exL C code (x, false) l = (x, false) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    obtain ⟨r, rfl⟩ := h i List.mem_cons_self
    exact ih fun j hj => h j (List.mem_cons_of_mem _ hj)

/-- One conditional sweep: the whole of `u` and back. -/
def sw (u : List ℕ) : List Ins := fwd true u ++ fwd true (bwd u)

/-- `R` sweeps. -/
def reps (u : List ℕ) (R : ℕ) : List Ins := (List.replicate R (sw u)).flatten

/-- The head of a chunk: walk `i` steps, compare the symbol with `σ`, walk back. -/
def hd (u : List ℕ) (i σ : ℕ) : List Ins :=
  fwd false (u.take i) ++ (.chk σ :: fwd false (bwd (u.take i)))

/-- A chunk. -/
def chunk (u : List ℕ) (R i σ : ℕ) : List Ins := hd u i σ ++ reps u R

theorem exL_hd (u : List ℕ) (i σ : ℕ) (x : X) (b : Bool) :
    exL C code (x, b) (hd u i σ) = (x, decide (code (C.walk x (u.take i)) = σ)) := by
  rw [hd, exL_append, exL_fwd C code false b rfl]
  show exL C code (ex C code _ (.chk σ)) (fwd false _) = _
  rw [ex, exL_fwd C code false _ rfl, C.walk_bwd]

theorem exL_reps (u : List ℕ) (R : ℕ) (x : X) (b : Bool) :
    exL C code (x, b) (reps u R) = (x, b) := by
  have h : exL C code (x, b) (sw u) = (x, b) := by
    cases b
    · refine exL_off C code x _ fun i hi => ?_
      simp only [sw, fwd, List.mem_append, List.mem_map] at hi
      rcases hi with ⟨r, -, rfl⟩ | ⟨r, -, rfl⟩ <;> exact ⟨r, rfl⟩
    · rw [sw, exL_append, exL_fwd C code true true rfl, exL_fwd C code true true rfl, C.walk_bwd]
  induction R with
  | zero => rfl
  | succ R ih =>
    rw [reps, List.replicate_succ, List.flatten_cons, exL_append, h]; exact ih

theorem reps_cond (u : List ℕ) (R : ℕ) : ∀ i ∈ reps u R, ∃ r, i = Ins.op r true := by
  intro i hi
  simp only [reps, List.mem_flatten, List.mem_replicate] at hi
  obtain ⟨l, ⟨-, rfl⟩, hi⟩ := hi
  simp only [sw, fwd, List.mem_append, List.mem_map] at hi
  rcases hi with ⟨r, -, rfl⟩ | ⟨r, -, rfl⟩ <;> exact ⟨r, rfl⟩

theorem length_sw (u : List ℕ) : (sw u).length = 2 * u.length := by
  simp [sw, fwd, bwd]; omega

theorem length_reps (u : List ℕ) (R : ℕ) : (reps u R).length = R * (2 * u.length) := by
  simp [reps, length_sw]

theorem length_chunk (u : List ℕ) (R i σ : ℕ) :
    (chunk u R i σ).length ≤ (2 * u.length + 1) * (R + 1) := by
  have h : (hd u i σ).length ≤ 2 * u.length + 1 := by
    simp [hd, fwd, bwd]; omega
  rw [chunk, List.length_append, length_reps]
  nlinarith

/-- A list of instructions that brings every point back. -/
def Ret (l : List Ins) : Prop := ∀ x b, ∃ b', exL C code (x, b) l = (x, b')

theorem ret_chunk (u : List ℕ) (R i σ : ℕ) : Ret C code (chunk u R i σ) := fun x b =>
  ⟨_, by rw [chunk, exL_append, exL_hd, exL_reps]⟩

theorem Ret.append {l l' : List Ins} (h : Ret C code l) (h' : Ret C code l') :
    Ret C code (l ++ l') := fun x b => by
  obtain ⟨b1, h1⟩ := h x b
  obtain ⟨b2, h2⟩ := h' x b1
  exact ⟨b2, by rw [exL_append, h1, h2]⟩

theorem ret_flatMap {ι : Type} (l : List ι) (f : ι → List Ins) (h : ∀ i, Ret C code (f i)) :
    Ret C code (l.flatMap f) := by
  induction l with
  | nil => exact fun x b => ⟨b, rfl⟩
  | cons i l ih => rw [List.flatMap_cons]; exact (h i).append C code ih

variable (u : ℕ → List ℕ) (A R : ℕ → ℕ)

/-- Phase `m`: the chunks of the pairs `(i, σ)` coded by the numbers below `A m`. -/
def phase (m : ℕ) : List Ins :=
  (List.range (A m)).flatMap fun q => chunk (u m) (R m) q.unpair.1 q.unpair.2

/-- The phases below `M`. -/
def pre (M : ℕ) : List Ins := (List.range M).flatMap (phase u A R)

theorem pre_succ (M : ℕ) : pre u A R (M + 1) = pre u A R M ++ phase u A R M := by
  simp [pre, List.range_succ, List.flatMap_append]

theorem pre_prefix {M M' : ℕ} (h : M ≤ M') : pre u A R M <+: pre u A R M' := by
  induction h with
  | refl => exact List.prefix_rfl
  | step _ ih => exact ih.trans (by rw [pre_succ]; exact List.prefix_append _ _)

theorem ret_pre (M : ℕ) : Ret C code (pre u A R M) :=
  ret_flatMap C code _ _ fun _ => ret_flatMap C code _ _ fun _ => ret_chunk C code _ _ _ _

/-- The chunk `(i, σ)` of phase `M` inside the schedule. -/
theorem chunk_at (M i σ : ℕ) (h : Nat.pair i σ < A M) : ∃ P Z, Ret C code P ∧
    pre u A R (M + 1) = P ++ (chunk (u M) (R M) i σ ++ Z) := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt h
  refine ⟨pre u A R M ++ (List.range (Nat.pair i σ)).flatMap
      fun q => chunk (u M) (R M) q.unpair.1 q.unpair.2,
    ((List.range k).map (Nat.pair i σ + 1 + ·)).flatMap
      fun q => chunk (u M) (R M) q.unpair.1 q.unpair.2,
    (ret_pre C code u A R M).append C code
      (ret_flatMap C code _ _ fun _ => ret_chunk C code _ _ _ _), ?_⟩
  have h1 : List.range (A M) = List.range (Nat.pair i σ) ++
      (Nat.pair i σ :: (List.range k).map (Nat.pair i σ + 1 + ·)) := by
    rw [hk, show Nat.pair i σ + k + 1 = Nat.pair i σ + 1 + k by omega, List.range_add,
      List.range_succ, List.append_assoc]; rfl
  rw [pre_succ, phase, h1, List.flatMap_append, List.flatMap_cons, Nat.unpair_pair,
    List.append_assoc]

theorem le_length_pre (hA : ∀ m, 1 ≤ A m) (M : ℕ) : M ≤ (pre u A R M).length := by
  induction M with
  | zero => exact Nat.zero_le _
  | succ M ih =>
    rw [pre_succ, List.length_append]
    have : 1 ≤ (phase u A R M).length := by
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (hA M)
      rw [phase, hk, Nat.add_comm, List.range_succ_eq_map, List.flatMap_cons, List.length_append,
        chunk, List.length_append, hd, List.length_append, List.length_cons]
      omega
    omega

/-- **The schedule**: the instruction of the clock value `T`. -/
def plan (T : ℕ) : Ins := (pre u A R (T + 1)).getD T (.chk 0)

theorem plan_eq (hA : ∀ m, 1 ≤ A m) {M T : ℕ} (h : T < (pre u A R M).length) :
    plan u A R T = (pre u A R M)[T] := by
  have h' : T < (pre u A R (T + 1)).length := le_length_pre u A R hA (T + 1)
  rw [plan, List.getD_eq_getElem _ _ h']
  rcases le_total M (T + 1) with hm | hm
  · exact ((pre_prefix u A R hm).getElem h).symm
  · exact (pre_prefix u A R hm).getElem h'

/-- The point and the bit after `T` instructions of the schedule. -/
def tr (s : X × Bool) : ℕ → X × Bool
  | 0 => s
  | T + 1 => ex C code (tr s T) (plan u A R T)

theorem tr_eq (hA : ∀ m, 1 ≤ A m) (s : X × Bool) (M : ℕ) : ∀ T, T ≤ (pre u A R M).length →
    tr C code u A R s T = exL C code s ((pre u A R M).take T) := by
  intro T
  induction T with
  | zero => intro _; rfl
  | succ T ih =>
    intro hT
    rw [tr, ih (by omega), plan_eq u A R hA (M := M) hT, ← List.take_concat_get' _ _ hT,
      exL_append]
    rfl

theorem tr_at (hA : ∀ m, 1 ≤ A m) (s : X × Bool) {M : ℕ} {P Q Z : List Ins}
    (h : pre u A R M = P ++ (Q ++ Z)) {j : ℕ} (hj : j ≤ Q.length) :
    tr C code u A R s (P.length + j) = exL C code (exL C code s P) (Q.take j) := by
  rw [tr_eq C code u A R hA s M _ (by rw [h]; simp; omega), h, List.take_length_add_append,
    List.take_append_of_le_length hj, exL_append]

/-- **The meeting**: the walker started at `x`, `δ` rounds ahead, meets the walker started at `y`
(which stays at `y` before its start), at a clock value below the end of phase `M`. -/
theorem meet_dir {V : Type} (node : X → V) (hA : ∀ m, 1 ≤ A m) (x y : X) (n M : ℕ) (hnM : n ≤ M)
    (h1 : ∃ j ≤ (u n).length, node (C.walk x ((u n).take j)) = node y)
    (h2 : ∃ j ≤ (u M).length, node (C.walk x ((u M).take j)) = node y)
    (h3 : ∃ i, Nat.pair i (code (C.walk x ((u M).take i))) < A M ∧
      code (C.walk y ((u M).take i)) ≠ code (C.walk x ((u M).take i)))
    (h4 : Nat.pair (u n).length 0 < A n) (h5 : (pre u A R (n + 1)).length + 1 ≤ R M)
    (h6 : 1 ≤ (u M).length) (δ : ℕ) :
    ∃ t ≤ (pre u A R (M + 1)).length,
      node (tr C code u A R (x, false) t).1 = node (tr C code u A R (y, false) (t - δ)).1 := by
  rcases le_or_gt (pre u A R (n + 1)).length δ with hδ | hδ
  · obtain ⟨P, Z, hP, hpre⟩ := chunk_at C code u A R n _ _ h4
    obtain ⟨j, hj, hm⟩ := h1
    obtain ⟨b, hb⟩ := hP x false
    have hfl : (fwd false ((u n).take (u n).length)).length = (u n).length := by simp [fwd]
    rw [chunk, hd, List.append_assoc, List.append_assoc] at hpre
    have ht := tr_at C code u A R hA (x, false) hpre (j := j) (by rw [hfl]; exact hj)
    have hl : P.length + j ≤ (pre u A R (n + 1)).length := by
      rw [hpre]; simp only [List.length_append, hfl]; omega
    refine ⟨P.length + j, hl.trans (pre_prefix u A R (by omega)).length_le, ?_⟩
    rw [show P.length + j - δ = 0 by omega, ht, hb, List.take_length, fwd, ← List.map_take]
    have := exL_fwd C code false b rfl ((u n).take j) x
    rw [fwd] at this
    rw [this]
    exact hm
  · obtain ⟨i, hi, hne⟩ := h3
    obtain ⟨j, hj, hm⟩ := h2
    obtain ⟨P, Z, hP, hpre⟩ := chunk_at C code u A R M _ _ hi
    obtain ⟨bx, hbx⟩ := hP x false
    obtain ⟨by', hby⟩ := hP y false
    set L := (pre u A R (n + 1)).length with hL
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le h5
    set σ := code (C.walk x ((u M).take i)) with hσ
    set W := 2 * (u M).length with hW
    have hB : pre u A R (M + 1) = (P ++ hd (u M) i σ) ++ (reps (u M) (R M) ++ Z) := by
      rw [hpre, chunk]; simp only [List.append_assoc]
    have hsplit : reps (u M) (R M) = reps (u M) L ++ (sw (u M) ++ reps (u M) k) := by
      rw [reps, hk, Nat.add_assoc, List.replicate_add, Nat.add_comm 1 k, List.replicate_succ,
        List.flatten_append, List.flatten_cons]; rfl
    have hA' : pre u A R (M + 1) = (P ++ hd (u M) i σ ++ reps (u M) L) ++
        (fwd true (u M) ++ (fwd true (bwd (u M)) ++ reps (u M) k ++ Z)) := by
      rw [hB, hsplit, sw]; simp only [List.append_assoc]
    have hfl : (fwd true (u M)).length = (u M).length := by simp [fwd]
    have htx := tr_at C code u A R hA (x, false) hA' (j := j) (by rw [hfl]; exact hj)
    have hLW : L ≤ L * W := Nat.le_mul_of_pos_right _ (by omega)
    have hRW : L * W + W ≤ R M * W := by
      calc L * W + W = (L + 1) * W := by ring
        _ ≤ R M * W := Nat.mul_le_mul_right _ h5
    have hty := tr_at C code u A R hA (y, false) hB (j := L * W + j - δ)
      (by rw [length_reps, ← hW]; omega)
    refine ⟨(P ++ hd (u M) i σ ++ reps (u M) L).length + j, ?_, ?_⟩
    · rw [hA']; simp only [List.length_append, hfl]; omega
    · have hδ' : (P ++ hd (u M) i σ ++ reps (u M) L).length + j - δ =
          (P ++ hd (u M) i σ).length + (L * W + j - δ) := by
        rw [List.length_append (as := P ++ _), length_reps, ← hW]; omega
      rw [hδ', htx, hty, exL_append, exL_append, hbx, exL_hd, exL_reps, exL_append, hby, exL_hd,
        decide_eq_true hσ.symm, decide_eq_false hne,
        exL_off C code y _ fun a ha => reps_cond _ _ a (List.mem_of_mem_take ha), fwd,
        ← List.map_take]
      have := exL_fwd C code true true rfl ((u M).take j) x
      rw [fwd] at this
      rw [this]
      exact hm

end schedule

/-! ### The parameters and the time -/

section parameters

variable (U : ℕ → List ℕ)

/-- The exploration sequence of phase `m`: universal for the pairs of darts of `m` nodes. -/
def uu (m : ℕ) : List ℕ := U ((3 * m * m) ^ 2)

/-- The number of chunks of phase `m`. -/
def AA (m : ℕ) : ℕ := ((uu U m).length + (3 * m + 1) ^ 2 + 1) ^ 2

/-- The number of sweeps in a chunk of phase `m`. -/
def RR (m : ℕ) : ℕ := (m + 1) ^ 73

theorem one_le_AA (m : ℕ) : 1 ≤ AA U m := Nat.one_le_pow _ _ (by omega)

theorem base_poly {c : ℕ} (hU : KowalskiDefs.IsUXS U c) :
    ∃ a, 1 ≤ a ∧ ∀ m, AA U m * (2 * (uu U m).length + 1) ≤ a * (m + 1) ^ 72 := by
  refine ⟨2 * (531441 * c + 10) ^ 3, Nat.mul_pos (by decide) (Nat.pow_pos (by omega)), fun m => ?_⟩
  have hl : (uu U m).length = c * ((3 * m * m) ^ 2 + 1) ^ 6 := hU.2.1 _
  obtain ⟨q, hq⟩ : ∃ q, q = m + 1 := ⟨_, rfl⟩
  have hq1 : 1 ≤ q := by omega
  have h1 : (3 * m * m) ^ 2 + 1 ≤ (3 * q * q) ^ 2 := by
    have : 3 * m * m + 1 ≤ 3 * q * q := by subst hq; nlinarith
    calc (3 * m * m) ^ 2 + 1 ≤ (3 * m * m + 1) ^ 2 := by nlinarith
      _ ≤ _ := Nat.pow_le_pow_left this 2
  have h2 : (uu U m).length ≤ 531441 * c * q ^ 24 := by
    rw [hl]
    calc c * ((3 * m * m) ^ 2 + 1) ^ 6 ≤ c * ((3 * q * q) ^ 2) ^ 6 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h1 6)
      _ = _ := by ring
  have h3 : (3 * m + 1) ^ 2 ≤ 9 * q ^ 24 := by
    calc (3 * m + 1) ^ 2 ≤ (3 * q) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      _ = 9 * q ^ 2 := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hq1 (by decide))
  have h4 : 1 ≤ q ^ 24 := Nat.one_le_pow _ _ hq1
  have h5 : (uu U m).length + (3 * m + 1) ^ 2 + 1 ≤ (531441 * c + 10) * q ^ 24 := by nlinarith
  have h6 : 2 * (uu U m).length + 1 ≤ 2 * ((531441 * c + 10) * q ^ 24) := by omega
  rw [← hq]
  calc AA U m * (2 * (uu U m).length + 1)
      ≤ ((531441 * c + 10) * q ^ 24) ^ 2 * (2 * ((531441 * c + 10) * q ^ 24)) :=
        Nat.mul_le_mul (Nat.pow_le_pow_left h5 2) h6
    _ = _ := by ring

theorem length_flatMap_le {ι : Type} (l : List ι) (f : ι → List Ins) (B : ℕ)
    (h : ∀ i ∈ l, (f i).length ≤ B) : (l.flatMap f).length ≤ l.length * B := by
  induction l with
  | nil => simp
  | cons i l ih =>
    have h1 := h i List.mem_cons_self
    have h2 := ih fun j hj => h j (List.mem_cons_of_mem _ hj)
    rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
    omega

theorem length_pre_le {a : ℕ}
    (ha : ∀ m, AA U m * (2 * (uu U m).length + 1) ≤ a * (m + 1) ^ 72) (n : ℕ) :
    (pre (uu U) (AA U) RR (n + 1)).length ≤ 2 * a * (n + 1) ^ (2 * 73) := by
  have h : ∀ m ∈ List.range (n + 1),
      (phase (uu U) (AA U) RR m).length ≤ 2 * a * (n + 1) ^ 145 := by
    intro m hm
    have hm' : m + 1 ≤ n + 1 := List.mem_range.1 hm
    have h1 := length_flatMap_le (List.range (AA U m))
      (fun q => chunk (uu U m) (RR m) q.unpair.1 q.unpair.2) _
      (fun q _ => length_chunk (uu U m) (RR m) q.unpair.1 q.unpair.2)
    rw [List.length_range, ← Nat.mul_assoc] at h1
    refine h1.trans ((Nat.mul_le_mul_right _ (ha m)).trans ?_)
    have h2 : RR m + 1 ≤ 2 * (m + 1) ^ 73 := by
      have : 1 ≤ (m + 1) ^ 73 := Nat.one_le_pow _ _ (by omega)
      unfold RR; omega
    generalize m + 1 = q at *
    generalize n + 1 = p at *
    calc a * q ^ 72 * (RR m + 1) ≤ a * q ^ 72 * (2 * q ^ 73) := Nat.mul_le_mul_left _ h2
      _ = 2 * a * q ^ 145 := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hm' _)
  have h1 := length_flatMap_le _ _ _ h
  rw [List.length_range] at h1
  refine h1.trans (le_of_eq ?_)
  generalize n + 1 = p
  ring

/-- A phase whose chunks outlast the phases up to `n`. -/
def MM (a n : ℕ) : ℕ := 5 * a * (n + 1) ^ 2

/-- The arithmetic of `MM`, for any exponent `s` of the number of sweeps. -/
theorem MM_arith {a s : ℕ} (h1 : 1 ≤ a) (hs : 1 ≤ s) (n : ℕ) :
    n ≤ MM a n ∧ 2 * a * (n + 1) ^ (2 * s) + 1 ≤ (MM a n + 1) ^ s ∧
      2 * a * (MM a n + 1) ^ (2 * s) ≤ 2 * a * (6 * a) ^ (2 * s) * (n + 1) ^ (2 * (2 * s)) := by
  have hp1 : 1 ≤ n + 1 := by omega
  have hn : n + 1 ≤ (n + 1) ^ 2 := Nat.le_self_pow two_ne_zero _
  have hM : MM a n + 1 ≤ 6 * a * (n + 1) ^ 2 := by
    have : 1 ≤ a * (n + 1) ^ 2 := Nat.mul_pos h1 (Nat.pow_pos hp1)
    unfold MM; nlinarith
  have hM2 : (n + 1) ^ 2 ≤ MM a n := by
    unfold MM; exact Nat.le_mul_of_pos_left _ (by omega)
  refine ⟨by omega, ?_, ?_⟩
  · have h4 : 5 * a ≤ (5 * a) ^ s := Nat.le_self_pow (by omega) _
    have h5 : 1 ≤ (n + 1) ^ (2 * s) := Nat.one_le_pow _ _ hp1
    have h6 : 1 ≤ a * (n + 1) ^ (2 * s) := Nat.mul_pos h1 h5
    calc 2 * a * (n + 1) ^ (2 * s) + 1 ≤ 5 * a * (n + 1) ^ (2 * s) := by
          rw [Nat.mul_assoc, Nat.mul_assoc]; omega
      _ ≤ (5 * a) ^ s * (n + 1) ^ (2 * s) := Nat.mul_le_mul_right _ h4
      _ = (5 * a * (n + 1) ^ 2) ^ s := by rw [Nat.mul_pow (5 * a), ← Nat.pow_mul]
      _ ≤ _ := Nat.pow_le_pow_left (Nat.le_succ _) s
  · calc 2 * a * (MM a n + 1) ^ (2 * s) ≤ 2 * a * (6 * a * (n + 1) ^ 2) ^ (2 * s) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hM _)
      _ = _ := by rw [Nat.mul_pow (6 * a), ← Nat.pow_mul, ← Nat.mul_assoc]

theorem MM_facts {a : ℕ} (h1 : 1 ≤ a)
    (ha : ∀ m, AA U m * (2 * (uu U m).length + 1) ≤ a * (m + 1) ^ 72) :
    ∃ K E, 2 ≤ E ∧ ∀ n, n ≤ MM a n ∧
      (pre (uu U) (AA U) RR (n + 1)).length + 1 ≤ RR (MM a n) ∧
      (pre (uu U) (AA U) RR (MM a n + 1)).length ≤ K * (n + 1) ^ E := by
  obtain ⟨s, hs⟩ : ∃ s, s = 73 := ⟨_, rfl⟩
  have hR : ∀ m, RR m = (m + 1) ^ s := fun m => by rw [hs]; rfl
  have hL : ∀ n, (pre (uu U) (AA U) RR (n + 1)).length ≤ 2 * a * (n + 1) ^ (2 * s) :=
    fun n => by rw [hs]; exact length_pre_le U ha n
  refine ⟨2 * a * (6 * a) ^ (2 * s), 2 * (2 * s), by omega, fun n => ?_⟩
  obtain ⟨g1, g2, g3⟩ := MM_arith h1 (by omega : 1 ≤ s) n
  exact ⟨g1, by rw [hR]; exact (Nat.succ_le_succ (hL n)).trans g2, (hL _).trans g3⟩

/-- The schedule of the program. -/
def thePlan : ℕ → Ins := plan (uu U) (AA U) RR

variable {V : Type} {D : ℕ} (G : PortGraph V D)

/-- The run of the schedule on the darts. -/
def dtr (hG : ∀ v (p : Fin D), p.val < G.degree v → G.nbr v p ≠ v) (x : Dart G) (T : ℕ) :
    Dart G × Bool :=
  tr (dartCubic G hG) (sym G) (uu U) (AA U) RR (x, false) T

/-- **From nonsymmetric nodes the walkers meet**, whatever the delay `δ`. -/
theorem dart_meet {c M B : ℕ} (hU : KowalskiDefs.IsUXS U c) [Fintype V]
    (hnM : Fintype.card V ≤ M)
    (h5 : (pre (uu U) (AA U) RR (Fintype.card V + 1)).length + 1 ≤ RR M)
    (hlen : (pre (uu U) (AA U) RR (M + 1)).length ≤ B)
    (hG : ∀ v (p : Fin D), p.val < G.degree v → G.nbr v p ≠ v) (H : SimpleGraph V)
    (hH : ∀ v w, H.Adj v w ↔ ∃ p : Fin D, p.val < G.degree v ∧ G.nbr v p = w) (hc : H.Connected)
    (x y : Dart G) (hxy : ¬ EqualViews G x.1.1 y.1.1) (δ : ℕ) :
    ∃ t ≤ B,
      (dtr U G hG x t).1.1.1 = (dtr U G hG y (t - δ)).1.1.1 := by
  obtain ⟨hfin, hcard⟩ := dart_finite_card G
  have hcov : ∀ m, Fintype.card V ≤ m → ∀ l, ∃ j ≤ (uu U m).length,
      (dartCubic G hG).walk x ((uu U m).take j) = (dartCubic G hG).walk x l ∧
      (dartCubic G hG).walk y ((uu U m).take j) = (dartCubic G hG).walk y l := by
    intro m hm l
    have hN : Nat.card (Dart G × Dart G) ≤ (3 * m * m) ^ 2 := by
      rw [Nat.card_prod, sq]
      have h : Nat.card (Dart G) ≤ 3 * m * m :=
        hcard.trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ hm) hm)
      exact Nat.mul_le_mul h h
    obtain ⟨j, hj, h⟩ := ((dartCubic G hG).prod (dartCubic G hG)).cover hU hN (x, y) l
    rw [Cubic.walk_prod, Cubic.walk_prod] at h
    exact ⟨j, hj, congrArg Prod.fst h, congrArg Prod.snd h⟩
  obtain ⟨q⟩ := hc.preconnected x.1.1 y.1.1
  obtain ⟨l, hl⟩ := dart_reach G hG H hH q x rfl
  have hvis : ∀ m, Fintype.card V ≤ m → ∃ j ≤ (uu U m).length,
      ((dartCubic G hG).walk x ((uu U m).take j)).1.1 = y.1.1 := by
    intro m hm
    obtain ⟨j, hj, h, -⟩ := hcov m hm l
    exact ⟨j, hj, by rw [h, hl]⟩
  have hdiff : ∃ l, sym G ((dartCubic G hG).walk y l) ≠ sym G ((dartCubic G hG).walk x l) := by
    by_contra hcon
    push Not at hcon
    exact hxy fun α => equalViews_of_sym G hG α x y fun l => (hcon l).symm
  obtain ⟨l', hl'⟩ := hdiff
  obtain ⟨i, hi, hix, hiy⟩ := hcov _ hnM l'
  have h3 : Nat.pair i (sym G ((dartCubic G hG).walk x ((uu U M).take i))) < AA U M := by
    set z := (dartCubic G hG).walk x ((uu U M).take i)
    have hd := degree_le_card G z.1.1
    have hz := z.2
    have hs : sym G z < (3 * M + 1) ^ 2 :=
      (Nat.pair_lt_max_add_one_sq _ _).trans_le (Nat.pow_le_pow_left (by omega) 2)
    exact (Nat.pair_lt_max_add_one_sq _ _).trans_le (Nat.pow_le_pow_left (by omega) 2)
  have h4 : Nat.pair (uu U (Fintype.card V)).length 0 < AA U (Fintype.card V) :=
    (Nat.pair_lt_max_add_one_sq _ _).trans_le (Nat.pow_le_pow_left (by omega) 2)
  have h6 : 1 ≤ (uu U M).length := by
    rw [show (uu U M).length = c * ((3 * M * M) ^ 2 + 1) ^ 6 from hU.2.1 _]
    exact Nat.mul_pos hU.1 (Nat.pow_pos (Nat.succ_pos _))
  obtain ⟨t, ht, hm⟩ := meet_dir (dartCubic G hG) (sym G) (uu U) (AA U) RR
    (fun z => z.1.1) (one_le_AA U) x y (Fintype.card V) M hnM (hvis _ le_rfl) (hvis _ hnM)
    ⟨i, h3, by rw [hix, hiy]; exact hl'⟩ h4 h5 h6 δ
  exact ⟨t, ht.trans hlen, hm⟩

/-! ### The program -/

/-- The state of an agent: its clock, its offset and its bit. -/
abbrev St : Type := ℕ × ℕ × Bool

/-- The state as the number in the register. -/
def enc (s : St) : ℕ := Nat.pair s.1 (Nat.pair s.2.1 (if s.2.2 then 1 else 0))

/-- The state read from the register. -/
def dec (r : ℕ) : St := (r.unpair.1, r.unpair.2.unpair.1, decide (r.unpair.2.unpair.2 = 1))

theorem dec_enc (s : St) : dec (enc s) = s := by
  obtain ⟨T, j, b⟩ := s
  cases b <;> simp [dec, enc]

/-- **One decision**: the instruction of the clock value, from the degree `d` and the reverse ports
`arr` of the node.  Turning costs a round in place, crossing is a move. -/
def dcd (P : ℕ → Ins) (D d : ℕ) (arr : Fin D → Fin D) (s : St) : St × AgentAct (Fin D) :=
  match P s.1 with
  | .chk σ => ((s.1 + 1, s.2.1, decide (Nat.pair d s.2.1 = σ)), .stay)
  | .op r c =>
    if (c && !s.2.2) = true then ((s.1 + 1, s.2.1, s.2.2), .stay)
    else if r % 3 = 0 then
      if h : s.2.1 / 3 < D then
        ((s.1 + 1, 3 * (arr ⟨s.2.1 / 3, h⟩).val + s.2.1 % 3, s.2.2), .leave ⟨s.2.1 / 3, h⟩)
      else ((s.1 + 1, s.2.1, s.2.2), .stay)
    else if r % 3 = 1 then
      ((s.1 + 1, if s.2.1 + 1 < 3 * d then s.2.1 + 1 else 0, s.2.2), .stay)
    else ((s.1 + 1, if s.2.1 = 0 then 3 * d - 1 else s.2.1 - 1, s.2.2), .stay)

/-- The reverse ports the engine shows at `v`. -/
def arrAt (v : V) : Fin D → Fin D := fun q => if q.val < G.degree v then G.rev v q else q

/-- One round of an agent alone. -/
def solo (P : ℕ → Ins) (x : V × St) : V × St :=
  (DelayRows.actMove G x.1 (dcd P D (G.degree x.1) (arrAt G x.1) x.2).2,
    (dcd P D (G.degree x.1) (arrAt G x.1) x.2).1)

/-- **An agent alone follows the schedule on the darts.** -/
theorem solo_eq (hG : ∀ v (p : Fin D), p.val < G.degree v → G.nbr v p ≠ v) (x : Dart G)
    (h0 : x.1.2 = 0) (T : ℕ) :
    (solo G (thePlan U))^[T] (x.1.1, (0, 0, false)) =
      ((dtr U G hG x T).1.1.1, (T, (dtr U G hG x T).1.1.2, (dtr U G hG x T).2)) := by
  induction T with
  | zero =>
    show (x.1.1, ((0 : ℕ), (0 : ℕ), false)) = (x.1.1, (0, x.1.2, false))
    rw [h0]
  | succ T ih =>
    rw [Function.iterate_succ_apply', ih]
    have hs : dtr U G hG x (T + 1) =
        ex (dartCubic G hG) (sym G) (dtr U G hG x T) (thePlan U T) := rfl
    rw [hs]
    obtain ⟨z, b⟩ := dtr U G hG x T
    unfold solo dcd
    dsimp only
    rcases thePlan U T with ⟨r, c⟩ | σ
    · dsimp only [ex]
      by_cases hcb : (c && !b) = true
      · simp only [hcb, ite_true]; rfl
      · simp only [hcb]
        unfold Cubic.act
        by_cases h0 : r % 3 = 0
        · obtain ⟨p, k, hk, hp, hx⟩ := dart_cases G z
          have hj : z.1.2 = 3 * p.val + k := congrArg Prod.snd hx
          have h3 : z.1.2 / 3 = p.val := by omega
          have hD : z.1.2 / 3 < D := h3 ▸ p.isLt
          have hq : (⟨z.1.2 / 3, hD⟩ : Fin D) = p := Fin.ext h3
          simp only [h0, ite_true, hD, dite_true]
          show (DelayRows.actMove G z.1.1 (.leave ⟨z.1.2 / 3, hD⟩), _) =
            ((crv G z.1).1, (T + 1, (crv G z.1).2, b))
          rw [crv, dite_eq_left hD, hq]
          simp only [DelayRows.actMove, arrAt, hp, ite_true, Bool.false_eq_true, ite_false]
        · by_cases h1 : r % 3 = 1
          · simp only [h1]; rfl
          · simp only [h0, h1, ite_false]; rfl
    · rfl

/-- **The solo runs meet within a polynomial number of own rounds**, from every pair of
nonsymmetric start nodes and for all wake-up rounds; until then the offset is below `3 n`. -/
theorem solo_meet {c : ℕ} (hU : KowalskiDefs.IsUXS U c) :
    ∃ K E, 2 ≤ E ∧ ∀ {V : Type} [Fintype V] {D : ℕ} (G : PortGraph V D) (H : SimpleGraph V),
      (∀ v w, H.Adj v w ↔ ∃ p : Fin D, p.val < G.degree v ∧ G.nbr v p = w) → H.Connected →
      ∀ v w : V, ¬ EqualViews G v w →
        (∀ T, ((solo G (thePlan U))^[T] (v, (0, 0, false))).2.1 = T ∧
          ((solo G (thePlan U))^[T] (v, (0, 0, false))).2.2.1 < 3 * Fintype.card V) ∧
        ∀ wA wB : ℕ, ∃ r, r - wA ≤ K * (Fintype.card V + 1) ^ E ∧
          r - wB ≤ K * (Fintype.card V + 1) ^ E ∧
          ((solo G (thePlan U))^[r - wA] (v, (0, 0, false))).1 =
            ((solo G (thePlan U))^[r - wB] (w, (0, 0, false))).1 := by
  obtain ⟨a, h1, ha⟩ := base_poly U hU
  obtain ⟨K, E, hE, hMM⟩ := MM_facts U h1 ha
  refine ⟨K, E, hE, fun {V} _ {D} G H hH hc v w hvw => ?_⟩
  obtain ⟨hnM, h5, hlen⟩ := hMM (Fintype.card V)
  have hG : ∀ v (p : Fin D), p.val < G.degree v → G.nbr v p ≠ v := fun v p hp h =>
    H.irrefl ((hH v v).2 ⟨p, hp, h⟩)
  have hne : v ≠ w := fun h => hvw (h ▸ fun _ => rfl)
  have hdeg : ∀ z z' : V, z ≠ z' → 0 < 3 * G.degree z := by
    intro z z' hz
    obtain ⟨q⟩ := hc.preconnected z z'
    cases q with
    | nil => exact absurd rfl hz
    | cons h _ => obtain ⟨p, hp, -⟩ := (hH _ _).1 h; omega
  let x : Dart G := ⟨(v, 0), hdeg v w hne⟩
  let y : Dart G := ⟨(w, 0), hdeg w v hne.symm⟩
  have hx := solo_eq U G hG x rfl
  have hy := solo_eq U G hG y rfl
  refine ⟨fun T => ?_, fun wA wB => ?_⟩
  · change ((solo G (thePlan U))^[T] (x.1.1, (0, 0, false))).2.1 = T ∧
      ((solo G (thePlan U))^[T] (x.1.1, (0, 0, false))).2.2.1 < _
    rw [hx]
    refine ⟨rfl, ?_⟩
    have h2 := (dtr U G hG x T).1.2
    have h3 := degree_le_card G (dtr U G hG x T).1.1.1
    exact lt_of_lt_of_le h2 (Nat.mul_le_mul_left _ h3)
  · change ∃ r, _ ∧ _ ∧ ((solo G (thePlan U))^[r - wA] (x.1.1, (0, 0, false))).1 =
      ((solo G (thePlan U))^[r - wB] (y.1.1, (0, 0, false))).1
    rcases le_total wA wB with h | h
    · obtain ⟨t, ht, hm⟩ := dart_meet U G hU hnM h5 hlen hG H hH hc x y hvw (wB - wA)
      refine ⟨wA + t, by omega, by omega, ?_⟩
      rw [hx, hy, show wA + t - wA = t by omega, show wA + t - wB = t - (wB - wA) by omega]
      exact hm
    · obtain ⟨t, ht, hm⟩ := dart_meet U G hU hnM h5 hlen hG H hH hc y x
        (fun h => hvw fun α => (h α).symm) (wA - wB)
      refine ⟨wB + t, by omega, by omega, ?_⟩
      rw [hx, hy, show wB + t - wB = t by omega, show wB + t - wA = t - (wA - wB) by omega]
      exact hm.symm

/-- **The register has `O(log n)` bits** while the clock is polynomial and the offset below
`3 n`. -/
theorem size_enc_le (K E n : ℕ) (hE : 2 ≤ E) (s : St) (hT : s.1 ≤ K * (n + 1) ^ E)
    (hj : s.2.1 < 3 * n) :
    Nat.size (enc s) ≤ (2 * K + 20 + 2 * E) * Nat.log2 n + (2 * K + 20 + 2 * E) := by
  obtain ⟨T, j, b⟩ := s
  change T ≤ _ at hT
  change j < _ at hj
  have hb : (if b then 1 else 0 : ℕ) ≤ 1 := by split_ifs <;> omega
  have hq : 1 ≤ n + 1 := by omega
  have h1 : Nat.pair j (if b then 1 else 0) ≤ 9 * (n + 1) ^ E := by
    refine (Nat.pair_lt_max_add_one_sq _ _).le.trans ?_
    calc _ ≤ (3 * (n + 1)) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      _ = 9 * (n + 1) ^ 2 := by rw [Nat.mul_pow]
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hq hE)
  have h2 : 1 ≤ (n + 1) ^ E := Nat.one_le_pow _ _ hq
  have h3 : enc (T, j, b) < ((K + 10) * (n + 1) ^ E) ^ 2 := by
    refine (Nat.pair_lt_max_add_one_sq _ _).trans_le (Nat.pow_le_pow_left ?_ 2)
    dsimp only
    rw [Nat.add_mul]
    omega
  have h4 : n + 1 ≤ 2 ^ (Nat.log2 n + 1) := Nat.lt_log2_self
  have h5 : K + 10 ≤ 2 ^ (K + 10) := Nat.lt_two_pow_self.le
  have h6 : (K + 10) * (n + 1) ^ E ≤ 2 ^ (K + 10 + (Nat.log2 n + 1) * E) := by
    rw [Nat.pow_add, Nat.pow_mul]
    exact Nat.mul_le_mul h5 (Nat.pow_le_pow_left h4 _)
  have h7 : Nat.size (enc (T, j, b)) ≤ (K + 10 + (Nat.log2 n + 1) * E) * 2 := by
    rw [Nat.size_le, Nat.pow_mul]
    exact h3.trans_le (Nat.pow_le_pow_left h6 2)
  refine h7.trans ?_
  have h8 : 0 ≤ K * Nat.log2 n := Nat.zero_le _
  nlinarith

end parameters

/-! ### The engine -/

section engine

open MobilityMatters.Common MobilityMatters.Assemble.GraphAgents
  MobilityMatters.Assemble.GraphAgents.Compose MobilityMatters.Survey.Rendezvous.Models

/-- **The program**: two anonymous agents, one internal state, the state `St` in the register; an
agent that sees another agent at its node stays for ever. -/
def prog (P : ℕ → Ins) : GraphAgentProgram where
  agents := 2
  hagents := by decide
  states := 1
  hstates := le_rfl
  dataStates := 1
  hdata := le_rfl
  usesReg := true
  init := 0
  initLight := fun _ => ⟨⟨none, 0⟩, none, (enc (0, 0, false) : ℕ)⟩
  compute := fun D _ snap =>
    if 2 ≤ snap.extra then (0, snap.own, .stay)
    else
      (0, { snap.own with
          reg := (enc (dcd P D snap.degree snap.arrival (dec snap.own.reg)).1 : ℕ) },
        (dcd P D snap.degree snap.arrival (dec snap.own.reg)).2)

/-- The program, with an output channel that produces nothing. -/
def algo (P : ℕ → Ins) : GraphAgentAlgorithm where
  program := prog P
  output := fun _ => ⟨fun _ _ => ⟨none, none, none, none⟩⟩

/-- The algorithm of the model: it is silent. -/
def theAlgo (P : ℕ → Ins) : model_anonymous_nonsym.Algo := ⟨algo P, fun _ _ _ _ => rfl⟩

variable (P : ℕ → Ins) {w : GraphAgentInstance}

theorem extra_lt_two (adv : (graphAgentSystem w (prog P)).Adv) (c : GraphAgentConf w (prog P))
    {a b : Fin (prog P).agents} (hab : a ≠ b) (hne : (c a).1.1 ≠ (c b).1.1) :
    ((graphAgentSystem w (prog P)).look adv (fun j => (c j).1) b).extra < 2 := by
  show (@Finset.filter _ (fun x => @Eq (Fin w.n) (c x).1.1 (c b).1.1)
    (fun _ => instDecidableEqFin w.n _ _) Finset.univ).card < 2
  have : (@Finset.filter _ (fun x => @Eq (Fin w.n) (c x).1.1 (c b).1.1)
      (fun _ => instDecidableEqFin w.n _ _) Finset.univ) = {b} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hx
      by_contra hxb
      have hxa : x = a := (DelayRows.two_agents a b x hab).resolve_right hxb
      exact hne (hxa ▸ hx)
    · rintro rfl; rfl
  rw [this, Finset.card_singleton]
  omega

theorem two_le_extra (adv : (graphAgentSystem w (prog P)).Adv) (c : GraphAgentConf w (prog P))
    {a b : Fin (prog P).agents} (hab : a ≠ b) (heq : (c a).1.1 = (c b).1.1) :
    2 ≤ ((graphAgentSystem w (prog P)).look adv (fun j => (c j).1) b).extra := by
  show 2 ≤ (@Finset.filter _ (fun x => @Eq (Fin w.n) (c x).1.1 (c b).1.1)
    (fun _ => instDecidableEqFin w.n _ _) Finset.univ).card
  rw [← Finset.card_pair hab]
  apply Finset.card_le_card
  intro x hx
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rcases hx with rfl | rfl
  · exact heq
  · rfl

/-- An agent that sees another agent keeps its node and its light. -/
theorem step_still (active : Set (Fin (prog P).agents)) (adv : (graphAgentSystem w (prog P)).Adv)
    (c : GraphAgentConf w (prog P)) (i : Fin (prog P).agents)
    (hs : 2 ≤ ((graphAgentSystem w (prog P)).look adv (fun j => (c j).1) i).extra) :
    (Common.step (graphAgentSystem w (prog P)) ((prog P).toAlgorithm w) active adv c i).1 =
      (c i).1 := by
  unfold Common.step
  by_cases hi : i ∈ active
  · simp only [hi, ite_true]
    have hc : (prog P).compute w.D (c i).2
        ((graphAgentSystem w (prog P)).look adv (fun j => (c j).1) i) =
        (⟨0, (prog P).hstates⟩,
          ((graphAgentSystem w (prog P)).look adv (fun j => (c j).1) i).own, .stay) :=
      ite_eq_left hs
    simp only [GraphAgentProgram.toAlgorithm, GraphAgentProgram.computeFixed, hc]
    rfl
  · simp only [hi, ite_false]

theorem move_eq (adv : (graphAgentSystem w (prog P)).Adv)
    (pos : Fin (prog P).agents → (graphAgentSystem w (prog P)).Pos ×
      (graphAgentSystem w (prog P)).Light) (i : Fin (prog P).agents) (act : AgentAct (Fin w.D)) :
    (graphAgentSystem w (prog P)).move adv pos i act = DelayRows.actMove w.G (pos i).1 act := by
  cases act <;> rfl

/-- An active agent alone at its node makes one round of its solo run; its port register is not
used. -/
theorem step_walk (active : Set (Fin (prog P).agents)) (adv : (graphAgentSystem w (prog P)).Adv)
    (c : GraphAgentConf w (prog P)) (i : Fin (prog P).agents) (hi : i ∈ active)
    (hx : ((graphAgentSystem w (prog P)).look adv (fun j => (c j).1) i).extra < 2)
    (y : Fin w.n × St) (h1 : (c i).1.1 = y.1) (h2 : (c i).1.2.reg = enc y.2) :
    (Common.step (graphAgentSystem w (prog P)) ((prog P).toAlgorithm w) active adv c i).1.1 =
        (solo w.G P y).1 ∧
      (Common.step (graphAgentSystem w (prog P)) ((prog P).toAlgorithm w) active adv c i).1.2.reg =
        enc (solo w.G P y).2 ∧
      (Common.step (graphAgentSystem w (prog P)) ((prog P).toAlgorithm w) active adv c i).1.2.mem =
        (c i).1.2.mem := by
  obtain ⟨v, s⟩ := y
  have hd : dec (c i).1.2.reg = s := by rw [h2]; exact dec_enc s
  unfold Common.step
  simp only [hi, ite_true]
  have hc : (prog P).compute w.D (c i).2
      ((graphAgentSystem w (prog P)).look adv (fun j => (c j).1) i) =
      (⟨0, (prog P).hstates⟩, { (c i).1.2 with
          reg := (enc (dcd P w.D (w.G.degree (c i).1.1) (arrAt w.G (c i).1.1)
            (dec (c i).1.2.reg)).1 : ℕ) },
        (dcd P w.D (w.G.degree (c i).1.1) (arrAt w.G (c i).1.1) (dec (c i).1.2.reg)).2) :=
    (ite_eq_right (by omega)).trans rfl
  simp only [GraphAgentProgram.toAlgorithm, GraphAgentProgram.computeFixed, hc]
  rw [move_eq, hd]
  change (c i).1.1 = v at h1
  rw [h1]
  exact ⟨rfl, rfl, trivial⟩

/-- **The run follows the solo runs until their first common node, and stays there.** -/
theorem run_eq (e : RelaxedExecution (graphAgentSystem w (prog P)) ((prog P).toAlgorithm w))
    (hfol : ∀ t i, e.FollowsStep t i) (wake : Fin (prog P).agents → ℕ)
    (hds : ∀ t i, i ∈ e.sched t ↔ wake i ≤ t) (st : Fin (prog P).agents → Fin w.n)
    (h0 : ∀ i, (e.conf 0 i).1.1 = st i ∧ (e.conf 0 i).1.2.reg = enc (0, 0, false) ∧
      (e.conf 0 i).1.2.mem.entry = none) (r0 : ℕ)
    (hr0 : ∀ i j, ((solo w.G P)^[r0 - wake i] (st i, (0, 0, false))).1 =
      ((solo w.G P)^[r0 - wake j] (st j, (0, 0, false))).1)
    (hmin : ∀ r < r0, ∀ i j, i ≠ j → ((solo w.G P)^[r - wake i] (st i, (0, 0, false))).1 ≠
      ((solo w.G P)^[r - wake j] (st j, (0, 0, false))).1) (t : ℕ) :
    ∀ i, (e.conf t i).1.1 = ((solo w.G P)^[min t r0 - wake i] (st i, (0, 0, false))).1 ∧
      (e.conf t i).1.2.reg = enc ((solo w.G P)^[min t r0 - wake i] (st i, (0, 0, false))).2 ∧
      (e.conf t i).1.2.mem.entry = none := by
  have other : ∀ i : Fin (prog P).agents, ∃ j, j ≠ i := by
    intro i
    by_cases h : i = ⟨0, by show 0 < 2; decide⟩
    · exact ⟨⟨1, by show 1 < 2; decide⟩, fun he => by
        rw [h] at he; exact absurd (Fin.mk.inj he) (by decide)⟩
    · exact ⟨_, fun he => h he.symm⟩
  induction t with
  | zero => intro i; simpa using h0 i
  | succ t ih =>
    intro i
    obtain ⟨j, hj⟩ := other i
    obtain ⟨h1, h2, h3⟩ := ih i
    have h1j := (ih j).1
    rw [show e.conf (t + 1) i = Common.step (graphAgentSystem w (prog P)) ((prog P).toAlgorithm w)
      (e.sched t) (e.adv t) (e.conf t) i from hfol t i]
    by_cases ht : t < r0
    · rw [min_eq_left ht.le] at h1 h2 h1j
      rw [min_eq_left (show t + 1 ≤ r0 by omega)]
      by_cases hw : wake i ≤ t
      · have hx := extra_lt_two P (e.adv t) (e.conf t) hj
          (by rw [h1, h1j]; exact hmin t ht j i hj)
        obtain ⟨g1, g2, g3⟩ := step_walk P (e.sched t) (e.adv t) (e.conf t) i ((hds t i).2 hw) hx
          _ h1 h2
        rw [show t + 1 - wake i = (t - wake i) + 1 by omega, Function.iterate_succ_apply']
        exact ⟨g1, g2, by rw [g3]; exact h3⟩
      · have hidle : Common.step (graphAgentSystem w (prog P)) ((prog P).toAlgorithm w)
            (e.sched t) (e.adv t) (e.conf t) i = e.conf t i := by
          unfold Common.step
          simp only [show i ∉ e.sched t from fun h => hw ((hds t i).1 h), ite_false]
        rw [hidle, show t + 1 - wake i = t - wake i by omega]
        exact ⟨h1, h2, h3⟩
    · rw [min_eq_right (show r0 ≤ t by omega)] at h1 h2 h1j
      rw [min_eq_right (show r0 ≤ t + 1 by omega)]
      rw [step_still P _ _ _ _ (two_le_extra P _ _ hj (by rw [h1, h1j]; exact hr0 j i))]
      exact ⟨h1, h2, h3⟩

end engine

section row

open MobilityMatters.Common MobilityMatters.Formalization MobilityMatters.Assemble.GraphAgents
  MobilityMatters.Assemble.GraphAgents.Compose MobilityMatters.Survey.Rendezvous.Models

/-- **On every admitted instance the program meets, with `O(log n)` bits**; the constant comes from the
polynomial bound on the clock (`solo_meet`). -/
theorem solves_and_bits {U : ℕ → List ℕ} {c : ℕ} (hU : KowalskiDefs.IsUXS U c) :
    ∃ K, ∀ w, model_anonymous_nonsym.admits (theAlgo (thePlan U)) w →
      model_anonymous_nonsym.Solves (theAlgo (thePlan U)) w ∧
        model_anonymous_nonsym.bits (theAlgo (thePlan U)) w ≤ K * Nat.log2 w.n + K := by
  classical
  obtain ⟨K, E, hE, hK⟩ := solo_meet U hU
  refine ⟨2 * K + 20 + 2 * E, fun w hw => ?_⟩
  obtain ⟨⟨hteam, hok⟩, hsym⟩ := hw
  have hteam' : w.team = 2 := hteam
  have hconn : w.H.Connected := hok.2.2.2.2.2.2.1 trivial
  let P := thePlan U
  have h : (prog P).agents = w.team := hteam'.symm
  let a : Fin (prog P).agents := ⟨0, by show 0 < 2; decide⟩
  let b : Fin (prog P).agents := ⟨1, by show 1 < 2; decide⟩
  have hab : a ≠ b := fun h => Nat.zero_ne_one (congrArg Fin.val h)
  let st (i : Fin (prog P).agents) : Fin w.n := w.start (Fin.cast h i)
  have hview : ¬ EqualViews w.G (st a) (st b) := fun he => hsym ⟨hteam'.ge, he⟩
  obtain ⟨hSa, hmeet⟩ := hK w.G w.H w.compat hconn (st a) (st b) hview
  obtain ⟨hSb, -⟩ := hK w.G w.H w.compat hconn (st b) (st a) fun he => hview fun α => (he α).symm
  rw [Fintype.card_fin] at hSa hSb hmeet
  have hS : ∀ i T, ((solo w.G P)^[T] (st i, (0, 0, false))).2.1 = T ∧
      ((solo w.G P)^[T] (st i, (0, 0, false))).2.2.1 < 3 * w.n := by
    intro i
    rcases DelayRows.two_agents a b i hab with rfl | rfl
    · exact hSa
    · exact hSb
  have hrun (e : RelaxedExecution (graphAgentSystem w (prog P)) ((prog P).toAlgorithm w))
      (h' : (prog P).agents = w.team)
      (hT : Assemble.GraphAgentsDelay.IsDelayedFSync e.sched)
      (h0 : e.conf 0 = parts_anonymous.initialConf w (prog P) h')
      (hfol : ∀ t i, e.FollowsStep t i) :
      (∃ r, (e.conf r a).1.1 = (e.conf r b).1.1) ∧ ∀ t i,
        Nat.size (e.conf t i).1.2.reg ≤ (2 * K + 20 + 2 * E) * Nat.log2 w.n + (2 * K + 20 + 2 * E) ∧
        (e.conf t i).1.2.mem.entry = none := by
    obtain ⟨wake, hds⟩ := hT
    obtain ⟨r, hra, hrb, hm⟩ := hmeet (wake a) (wake b)
    have hex : ∃ r, ((solo w.G P)^[r - wake a] (st a, (0, 0, false))).1 =
        ((solo w.G P)^[r - wake b] (st b, (0, 0, false))).1 := ⟨r, hm⟩
    have hle : Nat.find hex ≤ r := Nat.find_min' hex hm
    have hR := run_eq P e hfol wake hds st (fun i => by rw [h0]; exact ⟨rfl, rfl, rfl⟩)
      (Nat.find hex) (fun i j => by
        have := Nat.find_spec hex
        rcases DelayRows.two_agents a b i hab with rfl | rfl <;>
          rcases DelayRows.two_agents a b j hab with rfl | rfl
        · rfl
        · exact this
        · exact this.symm
        · rfl)
      (fun r hr i j hij => by
        have := Nat.find_min hex hr
        rcases DelayRows.two_agents a b i hab with rfl | rfl <;>
          rcases DelayRows.two_agents a b j hab with rfl | rfl
        · exact absurd rfl hij
        · exact this
        · exact fun he => this he.symm
        · exact absurd rfl hij)
    refine ⟨⟨Nat.find hex, ?_⟩, fun t i => ?_⟩
    · rw [(hR _ a).1, (hR _ b).1, min_self]; exact Nat.find_spec hex
    · obtain ⟨-, h2, h3⟩ := hR t i
      refine ⟨?_, h3⟩
      rw [h2]
      refine size_enc_le K E w.n hE _ ?_ (hS i _).2
      rw [(hS i _).1]
      have hi : r - wake i ≤ K * (w.n + 1) ^ E := by
        rcases DelayRows.two_agents a b i hab with rfl | rfl
        · exact hra
        · exact hrb
      have := min_le_right t (Nat.find hex)
      exact le_trans (by omega) hi
  have hreg : ∀ x ∈ (prog P).regBits '' parts_anonymous.usedRegsD axes_anonymous w (prog P),
      x ≤ (2 * K + 20 + 2 * E) * Nat.log2 w.n + (2 * K + 20 + 2 * E) := by
    rintro _ ⟨reg, ⟨h', e, t, i, hT, h0, hok, -, -, rfl⟩, rfl⟩
    exact ((hrun e h' hT h0 hok.1).2 t i).1
  refine ⟨⟨⟨h, ⟨fun _ _ _ _ => rfl, ⟨_, hreg⟩⟩, fun he => absurd he (by decide),
    fun _ => hteam', fun h' e hT h0 hok => ?_⟩, hsym⟩, ?_⟩
  · obtain ⟨r, hr⟩ := (hrun e h' hT h0 hok.1).1
    exact ⟨r, a, b, hab, hr⟩
  · have hmem : (parts_anonymous.usedMemoryD axes_anonymous w (prog P)).card ≤ 1 := by
      refine Finset.card_le_one.2 fun x hx y hy => ?_
      have key : ∀ x ∈ parts_anonymous.usedMemoryD axes_anonymous w (prog P), x.2.2 = none := by
        intro x hx
        obtain ⟨-, h', e, t, i, hT, h0, hok, -, rfl⟩ := Finset.mem_filter.1 hx
        exact ((hrun e h' hT h0 hok.1).2 t i).2
      exact Prod.ext (Subsingleton.elim (α := Fin 1) _ _)
        (Prod.ext (Subsingleton.elim (α := Fin 1) _ _) ((key x hx).trans (key y hy).symm))
    show Nat.clog 2 (parts_anonymous.usedMemoryD axes_anonymous w (prog P)).card +
      sSup ((prog P).regBits '' parts_anonymous.usedRegsD axes_anonymous w (prog P)) ≤ _
    rw [Nat.clog_of_right_le_one hmem, Nat.zero_add]
    exact csSup_le' hreg

/-- **[Czyzowicz2012Forget], Theorem 1**: one algorithm for two anonymous agents with `O(log n)`
bits of memory meets from every nonsymmetric start, with every delay. -/
theorem obligation_Czyzowicz2012Forget_anonymous_0 :
    Claims.rendezvous.obligation_Czyzowicz2012Forget_anonymous_0_at_model := by
  obtain ⟨U, c, hU⟩ := KowalskiUXS.exists_uxs
  obtain ⟨K, hK⟩ := solves_and_bits hU
  exact ⟨theAlgo (thePlan U), 0,
    ⟨pathLeafCentre, ⟨⟨rfl, FeasibleStartsLeafCentre.leaf_instanceOk⟩,
      not_symmetricStarts_pathLeafCentre⟩, trivial⟩,
    trivial, ⟨K, fun w hw => (hK w hw.1).2⟩, trivial, fun w hw => (hK w hw.1).1⟩

end row

end MobilityMatters.Survey.Rendezvous.Rows.AnonymousLogSpace
