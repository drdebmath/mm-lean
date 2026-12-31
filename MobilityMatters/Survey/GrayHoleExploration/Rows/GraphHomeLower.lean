module

public import MobilityMatters.Formalization.Bound.GrayHoleExploration.GraphHome
public import Mathlib.Data.Set.Finite.List
public import Mathlib.Data.List.Infix
public import Mathlib.Data.Fintype.EquivFin

@[expose] public section

/-!
# `2 d - 2` agents fail on general graphs of maximum degree `d` (hub task #6274)

For every `d ≥ 4` and every protocol for at most `2 d - 2` agents that start together and communicate
face to face, there is a graph of maximum degree at most `d` with a gray hole on which the agents do not
explore the component of the home perpetually.

## Table: source → Lean name → status

| Source ([Bhattacharya2025Perpetual]) | Lean name | Status |
|---|---|---|
| Sect. 4.1 p. 10, App. F pp. 41-42, the class of graphs (here: trees joined to the hole) | `Wd`, `gr`, `inst` | DEFINED |
| Thm 10 p. 10, the adversary makes the agents visit a further neighbour of the hole | `event`, `step_new` | PROVED |
| Thm 10 p. 10, a second agent is destroyed at each of `d - 1` neighbours | `step_enter`, `two_each` | PROVED |
| Thm 10 p. 10, on the tree of addresses | `not_explores` | PROVED |
| the run on the graph is the run on the tree | `rel_round`, `explores_of_solves` | PROVED |
| Thm 10 p. 10, the survey's row (component of the home) | `graph_home_two_lb` | PROVED |

## Proof

A world is a tree in which every inner node has degree `d`.  Nodes are addresses (lists of directions from
the home `[]`).  The subtrees at the addresses `X 0, …, X (m-1)` are cut off, and the parents of these
addresses are joined to the hole instead; the other ports of the hole lead to leaves.  An agent that goes to
`X j` sees a node of degree `d` in both cases.  The adversary chooses the labels and the addresses `X j`
during the run (`St`).  The hole is active only in the rounds of the following events.

* `E1`: an agent enters an edge `X j` that is already fixed.  It is destroyed (`step_enter`).
* `E2`: an agent goes on from an address `x` that is new since the last event, or two agents are at `x`.
  Then `x` becomes the next edge `X m` of the hole and the agents at `x` are destroyed (`step_new`).

If only one agent is destroyed at `X j`, the others cannot tell the hole at `X j` from a hole one step
further (`Pd`, `rd_alt`, `rd_new`).  In that other world the node `X j` is safe and has to be visited, so a
second agent enters `X j`.  Hence there is always a next event (`event`) unless two agents were destroyed at
each of the edges `1, …, d - 1`, that is, `2 d - 2` agents.  Each event destroys an agent, so a team of at
most `2 d - 2` agents has no protocol.  The edge `X 0`, next to the home, is not counted.

## Declared deviations

* The source places the neighbours of the hole on a path and separates them by long distances; here they are
  nodes of a tree, and rounds in which agents enter several edges are treated directly.  The class of graphs
  is therefore not the class of the source; the row only bounds the maximum degree.
* The source's goal is some component; the row, and this file, take the component of the home, to which the
  source transfers the bound (Sect. 4, p. 10).  The bound for some component is NOT STATED.
* The graph depends on the protocol, as in the proof of the source ("Given an algorithm …", p. 11).
* The memory of the agents is not restricted, and fewer than `2 d - 2` agents are included.
* The model is not vacuous: `Assemble.GrayHole.nonvacuous` gives an instance that one agent solves.
-/

namespace MobilityMatters.Survey.GrayHoleExploration.Rows.GraphHomeLower

open MobilityMatters.Formalization MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Assemble.GrayHole
open MobilityMatters.Survey.GrayHoleExploration.Models

/-! ## Part 1: the labelled tree and the agents on it -/

/-- An agent on the tree: alive with its address, entry port and state, or destroyed at the edge `j`
of the hole. -/
abbrev Ag := (List ℕ × Option ℕ × ℕ) ⊕ ℕ

/-- The agents. -/
abbrev Cf (k : ℕ) := Fin k → Ag

section Defs

variable (d D : ℕ) (P : Proto) {k : ℕ}

/-- An address: the directions from the last to the first.  Direction `0` leads to the parent, except
at the home `[]`; the depth is at most `D`. -/
def Val : List ℕ → Prop
  | [] => True
  | c :: a => Val a ∧ c < d ∧ (c = 0 → a = []) ∧ a.length < D

/-- The port to the parent; the nodes of depth `D` are leaves. -/
def lb (lam : List ℕ → ℕ) (a : List ℕ) : ℕ := if a.length < D then lam a else 0

/-- The degree. -/
def dg (a : List ℕ) : ℕ := if a.length < D then d else 1

/-- The neighbour in a direction. -/
def nbD (a : List ℕ) (c : ℕ) : List ℕ := if c = 0 ∧ a ≠ [] then a.tail else c :: a

/-- The direction back. -/
def rvD (a : List ℕ) (c : ℕ) : ℕ := if c = 0 ∧ a ≠ [] then a.headI else 0

/-- Ports and directions are exchanged by a transposition. -/
def tw (lam : List ℕ → ℕ) (a : List ℕ) (p : ℕ) : ℕ := Equiv.swap 0 (lb D lam a) p

/-- A move on the tree. -/
def mvA (lam : List ℕ → ℕ) (a : List ℕ) (e : Option ℕ) : Option ℕ → List ℕ × Option ℕ
  | none => (a, e)
  | some p => if p < dg d D a then
      (nbD a (tw D lam a p), some (tw D lam (nbD a (tw D lam a p)) (rvD a (tw D lam a p))))
    else (a, e)

/-- The agents met at the address `a`. -/
def mtA (σ : Cf k) (i : Fin k) (a : List ℕ) : List (ℕ × ℕ) :=
  (List.finRange k).filterMap fun j =>
    match σ j with
    | .inl (b, _, s) => if j ≠ i ∧ b = a then some (j.val, P.say s) else none
    | .inr _ => none

/-- The view. -/
def vwA (σ : Cf k) (i : Fin k) (a : List ℕ) (e : Option ℕ) : View := ⟨dg d D a, e, mtA P σ i a, [], 0, 0⟩

/-- Where an alive agent is after the round, if it is not destroyed. -/
def nxA (lam : List ℕ → ℕ) (σ : Cf k) (i : Fin k) (a : List ℕ) (e : Option ℕ) (s : ℕ) :
    List ℕ × Option ℕ × ℕ :=
  ((mvA d D lam a e (P.act s (vwA d D P σ i a e)).2.move).1,
    (mvA d D lam a e (P.act s (vwA d D P σ i a e)).2.move).2, (P.act s (vwA d D P σ i a e)).1)

/-- Destruction at the start of the round or on arrival. -/
def out (o₁ o₂ : Option ℕ) (z : Ag) : Ag :=
  match o₁ with
  | some j => .inr j
  | none => match o₂ with
    | some j => .inr j
    | none => z

/-- One round in which the addresses with a value under `κ` destroy. -/
def rd (lam : List ℕ → ℕ) (κ : List ℕ → Option ℕ) (σ : Cf k) : Cf k := fun i =>
  match σ i with
  | .inr j => .inr j
  | .inl (a, e, s) => out (κ a) (κ (nxA d D P lam σ i a e s).1) (.inl (nxA d D P lam σ i a e s))

/-- A round without destruction. -/
def fr (lam : List ℕ → ℕ) (σ : Cf k) : Cf k := rd d D P lam (fun _ => none) σ

/-- Agent `i` is alive at the address `a`. -/
def At (σ : Cf k) (i : Fin k) (a : List ℕ) : Prop := ∃ e s, σ i = .inl (a, e, s)

open Classical in
/-- The addresses `X 0, …, X (m-1)` of the hole, if it is active. -/
noncomputable def kl (X : ℕ → List ℕ) (m : ℕ) (b : Bool) (a : List ℕ) : Option ℕ :=
  if h : b = true ∧ ∃ j, j < m ∧ X j = a then some h.2.choose else none

/-- A step from an address to an address. -/
def Mv (a a' : List ℕ) : Prop :=
  a' = a ∨ a' = a.tail ∨ ∃ c, a' = c :: a ∧ (c = 0 → a = []) ∧ a.length < D ∧ c < d

/-- The world: the labels and the addresses of the hole fit together. -/
structure Wd (lam : List ℕ → ℕ) (X : ℕ → List ℕ) (m : ℕ) : Prop where
  pos : 1 ≤ m
  le : m ≤ d
  lt : ∀ a, lam a < d
  lab : ∀ j < m, lam (X j) = j
  ne : ∀ j < m, X j ≠ []
  val : ∀ j < m, Val d D (X j)
  len : ∀ j < m, (X j).length < D
  anti : ∀ i < m, ∀ j < m, X i <:+ X j → i = j
  sib : ∀ i < m, ∀ j < m, (X i).tail = (X j).tail → i = j

/-- In a round without destruction the agents at the hole came through one edge and do not leave
through another. -/
def Gd (X : ℕ → List ℕ) (m : ℕ) (σ σ' : Cf k) : Prop :=
  (∀ i i' j j', j < m → j' < m → At σ i (X j) → At σ i' (X j') → j = j') ∧
    ∀ i j c, j < m → At σ i (X j) → ¬ At σ' i (c :: X j)

/-- `r` is the run of the world up to time `T`. -/
def Rz (lam : List ℕ → ℕ) (X : ℕ → List ℕ) (m : ℕ) (act : ℕ → Bool) (r : ℕ → Cf k) (T : ℕ) : Prop :=
  ∀ s < T, r (s + 1) = rd d D P lam (kl X m (act s)) (r s) ∧
    (act s = false → Gd X m (r s) (r (s + 1)))

/-- No agent is at or behind the hole. -/
def Cl (X : ℕ → List ℕ) (m : ℕ) (σ : Cf k) : Prop := ∀ i a, At σ i a → ∀ j < m, ¬ X j <:+ a

/-- The address `a` was visited by time `T`. -/
def Vs (r : ℕ → Cf k) (T : ℕ) (a : List ℕ) : Prop := ∃ s ≤ T, ∃ i, At (r s) i a

/-- The start. -/
def ini (k : ℕ) : Cf k := fun i => .inl ([], none, P.init i.val)

/-- The run goes on without destruction after time `T`. -/
def ext (lam : List ℕ → ℕ) (r : ℕ → Cf k) (T : ℕ) : ℕ → Cf k
  | 0 => r 0
  | s + 1 => if s + 1 ≤ T then r (s + 1) else fr d D P lam (ext lam r T s)

/-- **The protocol explores every world**: all addresses outside the hole are visited infinitely
often. -/
def Explores (k : ℕ) : Prop :=
  ∀ lam X m, Wd d D lam X m → ∀ act (r : ℕ → Cf k), r 0 = ini P k →
    (∀ T, Rz d D P lam X m act r T) → ∀ a, Val d D a → (∀ j < m, ¬ X j <:+ a) →
      ∀ T, ∃ t, T ≤ t ∧ ∃ i, At (r t) i a

end Defs

/-- The agents destroyed at the edge `j`. -/
def cn {k : ℕ} (σ : Cf k) (j : ℕ) : ℕ := (Finset.univ.filter fun i => σ i = .inr j).card

/-- The number of destroyed agents. -/
def dd {k : ℕ} (σ : Cf k) : ℕ := (Finset.univ.filter fun i => (σ i).isRight = true).card

section Basic

variable {d D : ℕ} {P : Proto} {k : ℕ} {lam lam' : List ℕ → ℕ} {X : ℕ → List ℕ} {m : ℕ}
  {σ : Cf k} {act : ℕ → Bool} {r : ℕ → Cf k} {T : ℕ}

/-- An alive agent `i` has at most one address: if `h : At σ i a` and `h' : At σ i b`, then `a = b`. -/
theorem At.uniq {i : Fin k} {a b : List ℕ} (h : At σ i a) (h' : At σ i b) : a = b := by
  obtain ⟨e, s, h⟩ := h
  obtain ⟨e', s', h'⟩ := h'
  rw [h] at h'
  simp only [Sum.inl.injEq, Prod.mk.injEq] at h'
  exact h'.1

/-- Swapping `0` and `u` stays below `n`: if `0 < n`, `u < n` and `p < n`, then `Equiv.swap 0 u p < n`. -/
theorem swap_lt {n u p : ℕ} (hn : 0 < n) (hu : u < n) (hp : p < n) : Equiv.swap 0 u p < n := by
  rw [Equiv.swap_apply_def]
  split_ifs <;> assumption

/-- The swap `tw` preserves the degree bound at `a`: if `hl : ∀ a, lam a < d` and `hp : p < dg d D a`, then `tw D lam a p < dg d D a`. -/
theorem tw_lt (hl : ∀ a, lam a < d) {a : List ℕ} {p : ℕ} (hp : p < dg d D a) :
    tw D lam a p < dg d D a := by
  unfold tw lb
  unfold dg at hp ⊢
  split_ifs at hp ⊢
  · exact swap_lt (by omega) (hl a) hp
  · exact swap_lt (by omega) (by omega) hp

/-- The first component of `mvA d D lam a e o` is an `Mv d D` step from `a`, given `hl : ∀ a, lam a < d` and `hD : 0 < D`. -/
theorem mvA_mv (hl : ∀ a, lam a < d) (hD : 0 < D) (a : List ℕ) (e o : Option ℕ) :
    Mv d D a (mvA d D lam a e o).1 := by
  cases o with
  | none => exact .inl rfl
  | some p =>
    simp only [mvA]
    split_ifs with hp
    · have h := tw_lt hl hp
      generalize tw D lam a p = c at h ⊢
      simp only [nbD]
      split_ifs with hc
      · exact .inr (.inl rfl)
      · refine .inr (.inr ⟨c, rfl, fun h0 => ?_, ?_, ?_⟩)
        · by_contra h1
          exact hc ⟨h0, h1⟩
        · by_contra h1
          simp only [dg, h1, ite_false] at h
          refine hc ⟨by omega, fun h2 => h1 ?_⟩
          rw [h2]
          exact hD
        · unfold dg at h
          split_ifs at h with h1
          · exact h
          · exfalso
            refine hc ⟨by omega, fun h2 => h1 ?_⟩
            rw [h2]
            exact hD
    · exact .inl rfl

/-- A destroyed agent stays destroyed: if `h : σ i = .inr j`, then `rd d D P lam κ σ i = .inr j` for every `κ`. -/
theorem rd_dead {i : Fin k} {j : ℕ} (κ : List ℕ → Option ℕ) (h : σ i = .inr j) :
    rd d D P lam κ σ i = .inr j := by simp only [rd, h]

/-- The round of an alive agent. -/
theorem rd_at (hl : ∀ a, lam a < d) (hD : 0 < D) {i : Fin k} {a : List ℕ} (h : At σ i a) :
    ∃ a', At (fr d D P lam σ) i a' ∧ Mv d D a a' ∧
      ∀ κ, rd d D P lam κ σ i = out (κ a) (κ a') (fr d D P lam σ i) := by
  obtain ⟨e, s, h⟩ := h
  have h1 : fr d D P lam σ i = .inl (nxA d D P lam σ i a e s) := by simp only [fr, rd, h, out]
  refine ⟨(nxA d D P lam σ i a e s).1, ⟨_, _, h1⟩, mvA_mv hl hD _ _ _, fun κ => ?_⟩
  rw [h1]
  simp only [rd, h]

/-- Where an agent that is alive after the round was before. -/
theorem at_rd (hl : ∀ a, lam a < d) (hD : 0 < D) {κ : List ℕ → Option ℕ} {i : Fin k} {a' : List ℕ}
    (h : At (rd d D P lam κ σ) i a') :
    ∃ a, At σ i a ∧ κ a = none ∧ κ a' = none ∧ Mv d D a a' ∧ At (fr d D P lam σ) i a' := by
  cases hσ : σ i with
  | inr j =>
    obtain ⟨e, s, h⟩ := h
    rw [rd_dead κ hσ] at h
    cases h
  | inl z =>
    obtain ⟨a, e, s⟩ := z
    have ha : At σ i a := ⟨e, s, hσ⟩
    obtain ⟨b, hb, hm, hr⟩ := rd_at (P := P) hl hD ha
    have hr := hr κ
    unfold At at h
    rw [hr] at h
    cases h1 : κ a with
    | some j => simp [out, h1] at h
    | none =>
      cases h2 : κ b with
      | some j => simp [out, h1, h2] at h
      | none =>
        simp only [out, h1, h2] at h
        have h : At (fr d D P lam σ) i a' := h
        obtain rfl := hb.uniq h
        exact ⟨a, ha, h1, h2, hm, h⟩

/-- A step preserves validity: if `h : Mv d D a a'` and `ha : Val d D a`, then `Val d D a'`. -/
theorem Mv.val {a a' : List ℕ} (h : Mv d D a a') (ha : Val d D a) : Val d D a' := by
  rcases h with rfl | rfl | ⟨c, rfl, h1, h2, h3⟩
  · exact ha
  · cases a with
    | nil => exact ha
    | cons c a => exact ha.1
  · exact ⟨ha, h3, h1, h2⟩

/-- A subtree is entered at its root. -/
theorem Mv.enter {a a' x : List ℕ} (h : Mv d D a a') (hx : ¬ x <:+ a) (hx' : x <:+ a') : a' = x := by
  rcases h with rfl | rfl | ⟨c, rfl, -⟩
  · exact absurd hx' hx
  · exact absurd (hx'.trans (List.tail_suffix a)) hx
  · rcases List.suffix_cons_iff.1 hx' with h | h
    · exact h.symm
    · exact absurd h hx

/-- `kl X m b a = some j` exactly when the hole is active and `j` is an edge at `a`: if `X` is injective on indices `< m`, then this holds iff `b = true ∧ j < m ∧ X j = a`. -/
theorem kl_some (hX : ∀ i < m, ∀ j < m, X i = X j → i = j) {b : Bool} {a : List ℕ} {j : ℕ} :
    kl X m b a = some j ↔ b = true ∧ j < m ∧ X j = a := by
  unfold kl
  split_ifs with h
  · have h1 := h.2.choose_spec
    rw [Option.some.injEq]
    refine ⟨fun h2 => ⟨h.1, h2 ▸ h1⟩, fun h2 => hX _ h1.1 _ h2.2.1 (h1.2.trans h2.2.2.symm)⟩
  · refine ⟨fun h2 => absurd h2 (by simp), fun h2 => absurd ⟨h2.1, j, h2.2⟩ h⟩

/-- If `h : ∀ j < m, X j ≠ a`, then `kl X m b a = none` for every `b : Bool`. -/
theorem kl_none {b : Bool} {a : List ℕ} (h : ∀ j < m, X j ≠ a) : kl X m b a = none := by
  unfold kl
  rw [dite_eq_right]
  rintro ⟨-, j, h1, h2⟩
  exact h j h1 h2

/-- With `b = false` the hole is inactive: `kl X m false` is constantly `none`. -/
theorem kl_false : kl X m false = fun _ => none := by
  funext a
  unfold kl
  rw [dite_eq_right]
  rintro ⟨h, -⟩
  cases h

/-- If the active hole lookup gives `h : kl X m true a = none`, then `∀ j < m, X j ≠ a`. -/
theorem ne_of_kl {a : List ℕ} (h : kl X m true a = none) : ∀ j < m, X j ≠ a := by
  intro j hj hX
  unfold kl at h
  rw [dite_eq_left ⟨rfl, j, hj, hX⟩] at h
  cases h

/-- In a world `w : Wd d D lam X m`, `X` is injective on indices `< m`: `X i = X j` implies `i = j` for `i, j < m`. -/
theorem Wd.inj (w : Wd d D lam X m) : ∀ i < m, ∀ j < m, X i = X j → i = j :=
  fun i hi j hj h => w.anti i hi j hj (h ▸ List.suffix_refl _)

/-- An address outside the new one is killed as before. -/
theorem kl_add {x a : List ℕ} (hX : ∀ i < m, ∀ j < m, X i = X j → i = j)
    (hX' : ∀ i < m + 1, ∀ j < m + 1, Function.update X m x i = Function.update X m x j → i = j)
    (h : a ≠ x) (b : Bool) : kl (Function.update X m x) (m + 1) b a = kl X m b a := by
  ext j
  rw [kl_some hX, kl_some hX']
  refine and_congr_right fun _ => ⟨fun h1 => ?_, fun h1 => ⟨by omega, ?_⟩⟩
  · by_cases hj : j = m
    · subst hj
      rw [Function.update_self] at h1
      exact absurd h1.2.symm h
    · rw [Function.update_of_ne hj] at h1
      exact ⟨by omega, h1.2⟩
  · rw [Function.update_of_ne (by omega)]
    exact h1.2

/-- Updating edge `j` to `y` does not change the lookup at `a` when `X` and the updated family are injective on indices `< m` and `a ≠ y` and `a ≠ X j`. -/
theorem kl_upd {y a : List ℕ} {j : ℕ} (hX : ∀ i < m, ∀ j < m, X i = X j → i = j)
    (hX' : ∀ i < m, ∀ i' < m, Function.update X j y i = Function.update X j y i' → i = i')
    (h : a ≠ y) (h' : a ≠ X j) (b : Bool) : kl (Function.update X j y) m b a = kl X m b a := by
  ext i
  rw [kl_some hX, kl_some hX']
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  by_cases hj : i = j
  · subst hj
    rw [Function.update_self]
    exact ⟨fun h1 => absurd h1.symm h, fun h1 => absurd h1.symm h'⟩
  · rw [Function.update_of_ne hj]

/-! ### Runs -/

/-- `r` moves by rounds up to time `T`. -/
def IsRun (d D : ℕ) (P : Proto) (lam : List ℕ → ℕ) (r : ℕ → Cf k) (T : ℕ) : Prop :=
  ∀ s < T, ∃ κ, r (s + 1) = rd d D P lam κ (r s)

/-- Forgetting the hole: if `h : Rz d D P lam X m act r T`, so `r` follows the rounds `rd`
with the hole lookup `kl X m (act s)` and satisfies `Gd` in the inactive rounds, then `r` is an
`IsRun` for the same `lam`, `r` and `T` -- each step is some `rd` round, the killing lookup
being forgotten. -/
theorem Rz.isRun (h : Rz d D P lam X m act r T) : IsRun d D P lam r T := fun s hs => ⟨_, (h s hs).1⟩

/-- Every agent starts at the home: if `h : At (ini P k) i a`, that is, agent `i` is alive at
address `a` in the initial configuration `ini P k`, then `a = []`. -/
theorem at_ini {i : Fin k} {a : List ℕ} (h : At (ini P k) i a) : a = [] := by
  obtain ⟨e, s, h⟩ := h
  simp only [ini, Sum.inl.injEq, Prod.mk.injEq] at h
  exact h.1.symm

/-- Visited addresses are valid: if `h : IsRun d D P lam r T`, `h0 : r 0 = ini P k`,
`hl : ∀ a, lam a < d` and `hD : 0 < D`, then for every `s ≤ T`, agent `i` and address `a` with
`At (r s) i a`, `Val d D a` -- the address is within depth `D` and every direction is below `d`,
and direction `0` occurs only as the first step out of the home (the last entry of the list). -/
theorem IsRun.val (h : IsRun d D P lam r T) (h0 : r 0 = ini P k) (hl : ∀ a, lam a < d) (hD : 0 < D) :
    ∀ s ≤ T, ∀ i a, At (r s) i a → Val d D a := by
  intro s
  induction s with
  | zero =>
    intro _ i a ha
    rw [h0] at ha
    rw [at_ini ha]
    trivial
  | succ s ih =>
    intro hs i a ha
    obtain ⟨κ, hκ⟩ := h s (by omega)
    rw [hκ] at ha
    obtain ⟨b, hb, -, -, hm, -⟩ := at_rd hl hD ha
    exact hm.val (ih (by omega) i b hb)

/-- The ancestors of a visited address were visited. -/
theorem IsRun.closed (h : IsRun d D P lam r T) (h0 : r 0 = ini P k) (hl : ∀ a, lam a < d)
    (hD : 0 < D) {b : List ℕ} : ∀ s ≤ T, ∀ i a, At (r s) i a → b <:+ a → Vs r s b := by
  intro s
  induction s with
  | zero =>
    intro _ i a ha hb
    have h1 := ha
    rw [h0] at h1
    rw [at_ini h1, List.suffix_nil] at hb
    rw [at_ini h1, ← hb] at ha
    exact ⟨0, le_rfl, i, ha⟩
  | succ s ih =>
    intro hs i a ha hb
    obtain ⟨κ, hκ⟩ := h s (by omega)
    have ha' := ha
    rw [hκ] at ha'
    obtain ⟨c, hc, -, -, hm, -⟩ := at_rd hl hD ha'
    by_cases hbc : b <:+ c
    · obtain ⟨s', h1, h2⟩ := ih (by omega) i c hc hbc
      exact ⟨s', by omega, h2⟩
    · obtain rfl := hm.enter hbc hb
      exact ⟨s + 1, le_rfl, i, ha⟩

/-- The extension agrees up to `T`: for every `s ≤ T`, `ext d D P lam r T s = r s`; the
extension `ext` continues `r` past `T` by rounds without destruction. -/
theorem ext_le : ∀ s ≤ T, ext d D P lam r T s = r s
  | 0, _ => rfl
  | s + 1, h => by simp only [ext, ite_eq_left h]

/-- One step of the extension past `T`: if `h : T ≤ s`, then
`ext d D P lam r T (s + 1) = fr d D P lam (ext d D P lam r T s)` -- after time `T` the
extension takes the destruction-free round `fr`. -/
theorem ext_succ {s : ℕ} (h : T ≤ s) :
    ext d D P lam r T (s + 1) = fr d D P lam (ext d D P lam r T s) := by
  simp only [ext, ite_eq_right (show ¬ s + 1 ≤ T by omega)]

/-- The extension is still a run: if `h : IsRun d D P lam r T`, then for every `T'`,
`IsRun d D P lam (ext d D P lam r T) T'` -- before `T` by `h`, and from `T` on by the
destruction-free rounds `fr`. -/
theorem ext_isRun (h : IsRun d D P lam r T) (T' : ℕ) : IsRun d D P lam (ext d D P lam r T) T' := by
  intro s _
  by_cases hs : s < T
  · rw [ext_le s hs.le, ext_le (s + 1) hs]
    exact h s hs
  · exact ⟨_, ext_succ (by omega)⟩

/-- Destruction is permanent in the extension: if `h : r T i = .inr j`, that is, agent `i` is
destroyed at hole edge `j` at time `T`, then for every `s` with `T ≤ s`,
`ext d D P lam r T s i = .inr j` -- the extension's rounds `fr` never revive it. -/
theorem ext_dead {i : Fin k} {j : ℕ} (h : r T i = .inr j) :
    ∀ s, T ≤ s → ext d D P lam r T s i = .inr j := by
  intro s hs
  induction s, hs using Nat.le_induction with
  | base => rw [ext_le T le_rfl, h]
  | succ s hs ih =>
    rw [ext_succ hs]
    exact rd_dead _ ih

/-- The run that goes on without destruction until time `t` and is destroyed in round `t`. -/
def kr (q : ℕ → Cf k) (t : ℕ) (z : Cf k) : ℕ → Cf k := fun s => if s ≤ t then q s else z

/-- Its schedule. -/
def ka (act : ℕ → Bool) (T t : ℕ) : ℕ → Bool := fun s => if s < T then act s else decide (s = t)

/-- Extending a hole run to a killing round at time `t`: if `hTt : T ≤ t`,
`h : Rz d D P lam X m act r T`, `hG` gives `Gd X m` for each step of the destruction-free
extension `ext d D P lam r T` from `T` to `t`, and
`hz : z = rd d D P lam (kl X m true) (ext d D P lam r T t)` is the round with the hole
active, then the spliced run `kr (ext d D P lam r T) t z` is an `Rz` up to `t + 1` under the
schedule `ka act T t` -- `act` before `T`, inactive until `t`, active in round `t`. -/
theorem rz_kill {t : ℕ} {z : Cf k} (hTt : T ≤ t) (h : Rz d D P lam X m act r T)
    (hG : ∀ s, T ≤ s → s < t → Gd X m (ext d D P lam r T s) (ext d D P lam r T (s + 1)))
    (hz : z = rd d D P lam (kl X m true) (ext d D P lam r T t)) :
    Rz d D P lam X m (ka act T t) (kr (ext d D P lam r T) t z) (t + 1) := by
  intro s hs
  by_cases h1 : s < T
  · have e1 : ka act T t s = act s := ite_eq_left h1
    have e2 : kr (ext d D P lam r T) t z s = r s := by
      rw [kr, ite_eq_left (by omega), ext_le s h1.le]
    have e3 : kr (ext d D P lam r T) t z (s + 1) = r (s + 1) := by
      rw [kr, ite_eq_left (by omega), ext_le (s + 1) h1]
    rw [e1, e2, e3]
    exact h s h1
  · have e1 : ka act T t s = decide (s = t) := ite_eq_right h1
    have e2 : kr (ext d D P lam r T) t z s = ext d D P lam r T s := ite_eq_left (by omega)
    by_cases h2 : s = t
    · subst h2
      have e3 : kr (ext d D P lam r T) s z (s + 1) = z := ite_eq_right (by omega)
      rw [e1, e2, e3, decide_eq_true rfl]
      exact ⟨hz, fun h => by cases h⟩
    · have e3 : kr (ext d D P lam r T) t z (s + 1) = ext d D P lam r T (s + 1) :=
        ite_eq_left (by omega)
      rw [e1, e2, e3, decide_eq_false h2, kl_false]
      exact ⟨ext_succ (by omega), fun _ => hG s (by omega) (by omega)⟩

/-- Extending a hole run with the hole inactive: if `h : Rz d D P lam X m act r T` and `hG`
gives `Gd X m` for every step of the destruction-free extension `ext d D P lam r T` from `T`
onwards, then for every `T'`, `ext d D P lam r T` is an `Rz` up to `T'` under the schedule
that is `act` before `T` and `false` (inactive) from `T` on. -/
theorem rz_free (h : Rz d D P lam X m act r T)
    (hG : ∀ s, T ≤ s → Gd X m (ext d D P lam r T s) (ext d D P lam r T (s + 1))) (T' : ℕ) :
    Rz d D P lam X m (fun s => if s < T then act s else false) (ext d D P lam r T) T' := by
  intro s _
  by_cases h1 : s < T
  · simp only [ite_eq_left h1]
    rw [ext_le s h1.le, ext_le (s + 1) h1]
    exact h s h1
  · simp only [ite_eq_right h1, kl_false]
    exact ⟨ext_succ (by omega), fun _ => hG s (by omega)⟩

/-- No agent at a hole address gives `Gd`: if `h : ∀ i, ∀ j < m, ¬ At σ i (X j)`, then
`Gd X m σ σ'` for every `σ'` -- the first condition is vacuous, and no agent at `X j` can
leave through a child `c :: X j`, since it is not at `X j`. -/
theorem gd_of_cl {σ' : Cf k} (h : ∀ i, ∀ j < m, ¬ At σ i (X j)) : Gd X m σ σ' :=
  ⟨fun i _ j _ hj _ h1 _ => absurd h1 (h i j hj), fun i j _ hj h1 => absurd h1 (h i j hj)⟩

/-- An unvisited address may be joined to the hole. -/
theorem Rz.add (h : Rz d D P lam X m act r T) (hl : ∀ a, lam a < d) (hD : 0 < D)
    (hX : ∀ i < m, ∀ j < m, X i = X j → i = j) {x : List ℕ}
    (hX' : ∀ i < m + 1, ∀ j < m + 1, Function.update X m x i = Function.update X m x j → i = j)
    (hx : ¬ Vs r T x) : Rz d D P lam (Function.update X m x) (m + 1) act r T := by
  intro s hs
  obtain ⟨h1, h2⟩ := h s hs
  have hne : ∀ i a, At (r s) i a → a ≠ x := fun i a ha hax => hx ⟨s, hs.le, i, hax ▸ ha⟩
  have hxX : ∀ j < m, X j ≠ x := by
    intro j hj hjx
    have := hX' j (by omega) m (by omega) (by
      rw [Function.update_self, Function.update_of_ne (by omega), hjx])
    omega
  constructor
  · rw [h1]
    funext i
    cases hσ : r s i with
    | inr j => rw [rd_dead _ hσ, rd_dead _ hσ]
    | inl z =>
      obtain ⟨a, e, st⟩ := z
      have ha : At (r s) i a := ⟨e, st, hσ⟩
      obtain ⟨a', ha', -, hr⟩ := rd_at (P := P) hl hD ha
      rw [hr, hr, kl_add hX hX' (hne i a ha)]
      by_cases hax : a' = x
      · cases hk : kl X m (act s) a with
        | some j => rfl
        | none =>
          exfalso
          have h3 := hr (kl X m (act s))
          rw [hk, hax, kl_none hxX] at h3
          refine hx ⟨s + 1, hs, i, ?_⟩
          unfold At
          rw [h1, h3]
          exact hax ▸ ha'
      · rw [kl_add hX hX' hax]
  · intro hact
    obtain ⟨g1, g2⟩ := h2 hact
    have key : ∀ i j, j < m + 1 → At (r s) i (Function.update X m x j) → j < m ∧ At (r s) i (X j) := by
      intro i j hj ha
      by_cases hjm : j = m
      · subst hjm
        rw [Function.update_self] at ha
        exact absurd rfl (hne i _ ha)
      · rw [Function.update_of_ne hjm] at ha
        exact ⟨by omega, ha⟩
    refine ⟨fun i i' j j' hj hj' ha ha' => ?_, fun i j c hj ha => ?_⟩
    · obtain ⟨h3, h4⟩ := key i j hj ha
      obtain ⟨h5, h6⟩ := key i' j' hj' ha'
      exact g1 i i' j j' h3 h5 h4 h6
    · obtain ⟨h3, h4⟩ := key i j hj ha
      rw [Function.update_of_ne (by omega)]
      exact g2 i j c h3 h4

/-- The labels of unvisited addresses do not matter. -/
theorem rd_lam {κ : List ℕ → Option ℕ} (h1 : ∀ i a, At σ i a → lam' a = lam a)
    (h2 : ∀ i a, At (rd d D P lam κ σ) i a → lam' a = lam a) :
    rd d D P lam' κ σ = rd d D P lam κ σ := by
  funext i
  cases hσ : σ i with
  | inr j => rw [rd_dead _ hσ, rd_dead _ hσ]
  | inl z =>
    obtain ⟨a, e, s⟩ := z
    have ha := h1 i a ⟨e, s, hσ⟩
    have h2 := h2 i (nxA d D P lam σ i a e s).1
    have e1 : ∀ p, tw D lam' a p = tw D lam a p := fun p => by simp only [tw, lb, ha]
    have e2 : (nxA d D P lam' σ i a e s).1 = (nxA d D P lam σ i a e s).1 := by
      simp only [nxA]
      cases (P.act s (vwA d D P σ i a e)).2.move with
      | none => rfl
      | some p =>
        simp only [mvA, e1]
        split_ifs <;> rfl
    simp only [At, rd, hσ] at h2 ⊢
    rw [e2]
    cases hk : κ a with
    | some j => rfl
    | none =>
      cases hk' : κ (nxA d D P lam σ i a e s).1 with
      | some j => rfl
      | none =>
        have h3 := h2 ⟨_, _, by simp only [hk, hk', out]; rfl⟩
        simp only [out]
        congr 1
        simp only [nxA] at h3 ⊢
        cases hm : (P.act s (vwA d D P σ i a e)).2.move with
        | none => rfl
        | some p =>
          rw [hm] at h3
          simp only [mvA, e1] at h3 ⊢
          split_ifs at h3 ⊢ with hp
          · have h3 : lam' (nbD a (tw D lam a p)) = lam (nbD a (tw D lam a p)) := h3
            have e3 : ∀ p', tw D lam' (nbD a (tw D lam a p)) p' = tw D lam (nbD a (tw D lam a p)) p' :=
              fun p' => by unfold tw lb at h3 ⊢; rw [h3]
            simp only [e3]
          · rfl

/-- Relabelling the labels at visited addresses: if `h : Rz d D P lam X m act r T` and
`h1 : ∀ s ≤ T, ∀ i a, At (r s) i a → lam' a = lam a`, that is, `lam'` agrees with `lam` at
every address occupied by some agent at some time `s ≤ T`, then `r` is also an `Rz` with
labels `lam'` (same `X`, `m`, `act` and `T`); the `Gd` conditions do not involve the labels. -/
theorem Rz.relabel (h : Rz d D P lam X m act r T)
    (h1 : ∀ s ≤ T, ∀ i a, At (r s) i a → lam' a = lam a) : Rz d D P lam' X m act r T := by
  intro s hs
  obtain ⟨h2, h3⟩ := h s hs
  refine ⟨?_, h3⟩
  rw [rd_lam (h1 s hs.le) fun i a ha => h1 (s + 1) hs i a (h2 ▸ ha)]
  exact h2

/-- Relabelling a world: if `w : Wd d D lam X m`, `h : ∀ a, lam' a < d` and
`h' : ∀ j < m, lam' (X j) = lam (X j)`, that is, `lam'` is below `d` everywhere and agrees
with `lam` at the hole addresses `X j` for `j < m`, then `Wd d D lam' X m` -- the other
conditions of `Wd` do not involve the labels. -/
theorem Wd.relabel (w : Wd d D lam X m) (h : ∀ a, lam' a < d) (h' : ∀ j < m, lam' (X j) = lam (X j)) :
    Wd d D lam' X m :=
  ⟨w.pos, w.le, h, fun j hj => (h' j hj).trans (w.lab j hj), w.ne, w.val, w.len, w.anti, w.sib⟩

/-- A new edge of the hole. -/
theorem Wd.add (w : Wd d D lam X m) (hm : m < d) {x : List ℕ} (h1 : lam x = m) (h2 : x ≠ [])
    (h3 : Val d D x) (h4 : x.length < D) (h5 : ∀ j < m, ¬ X j <:+ x) (h6 : ∀ j < m, ¬ x <:+ X j)
    (h7 : ∀ j < m, (X j).tail ≠ x.tail) : Wd d D lam (Function.update X m x) (m + 1) := by
  have key : ∀ (p : ℕ → List ℕ → Prop), p m x → (∀ j < m, p j (X j)) →
      ∀ j < m + 1, p j (Function.update X m x j) := by
    intro p hp hq j hj
    by_cases hjm : j = m
    · subst hjm
      rwa [Function.update_self]
    · rw [Function.update_of_ne hjm]
      exact hq j (by omega)
  refine ⟨by omega, hm, w.lt, key (fun j a => lam a = j) h1 w.lab, key (fun _ a => a ≠ []) h2 w.ne,
    key (fun _ a => Val d D a) h3 w.val,
    key (fun _ a => a.length < D) h4 w.len, ?_, ?_⟩ <;> intro i hi j hj <;> revert i
  · refine key (fun j a => ∀ i, i < m + 1 → Function.update X m x i <:+ a → i = j) ?_ ?_ j hj
    · intro i hi h
      by_contra hne
      rw [Function.update_of_ne hne] at h
      exact h5 i (by omega) h
    · intro j hj i hi h
      by_cases hne : i = m
      · subst hne
        rw [Function.update_self] at h
        exact absurd h (h6 j hj)
      · rw [Function.update_of_ne hne] at h
        exact w.anti i (by omega) j hj h
  · refine key (fun j a => ∀ i, i < m + 1 → (Function.update X m x i).tail = a.tail → i = j) ?_ ?_ j hj
    · intro i hi h
      by_contra hne
      rw [Function.update_of_ne hne] at h
      exact h7 i (by omega) h
    · intro j hj i hi h
      by_cases hne : i = m
      · subst hne
        rw [Function.update_self] at h
        exact absurd h.symm (h7 j hj)
      · rw [Function.update_of_ne hne] at h
        exact w.sib i (by omega) j hj h

/-! ### The other world of a pending edge -/

/-- If nobody enters the edge `j`, it cannot be told apart from an edge one step further. -/
theorem rd_alt {j c : ℕ} (hl : ∀ a, lam a < d) (hD : 0 < D) {b : Bool}
    (hX : ∀ i < m, ∀ j < m, X i = X j → i = j)
    (hX' : ∀ i < m, ∀ i' < m, Function.update X j (c :: X j) i = Function.update X j (c :: X j) i' → i = i')
    (h1 : ∀ i a, At σ i a → ¬ X j <:+ a) (h2 : ∀ i, ¬ At (fr d D P lam σ) i (X j)) :
    rd d D P lam (kl X m b) σ = rd d D P lam (kl (Function.update X j (c :: X j)) m b) σ := by
  funext i
  cases hσ : σ i with
  | inr j => rw [rd_dead _ hσ, rd_dead _ hσ]
  | inl z =>
    obtain ⟨a, e, st⟩ := z
    have ha : At σ i a := ⟨e, st, hσ⟩
    obtain ⟨a', ha', hm, hr⟩ := rd_at (P := P) hl hD ha
    have h3 := h1 i a ha
    have h4 : ¬ X j <:+ a' := fun h => h2 i (hm.enter h3 h ▸ ha')
    have key : ∀ a, ¬ X j <:+ a → a ≠ c :: X j ∧ a ≠ X j := by
      intro a h
      exact ⟨fun h' => h (h' ▸ List.suffix_cons _ _), fun h' => h (h' ▸ List.suffix_refl _)⟩
    rw [hr, hr, kl_upd hX hX' (key a h3).1 (key a h3).2, kl_upd hX hX' (key a' h4).1 (key a' h4).2]

/-- An agent that goes on alone from `x` disappears in the same way if the hole is at `x` and if it is
one step further. -/
theorem rd_new {x : List ℕ} {c : ℕ} {α : Fin k} (hl : ∀ a, lam a < d) (hD : 0 < D)
    (hX : ∀ i < m, ∀ j < m, X i = X j → i = j)
    (hX' : ∀ i < m + 1, ∀ j < m + 1, Function.update X m x i = Function.update X m x j → i = j)
    (hY : ∀ i < m + 1, ∀ j < m + 1,
      Function.update X m (c :: x) i = Function.update X m (c :: x) j → i = j)
    (h1 : ∀ j < m, X j ≠ x) (h2 : At σ α x) (h3 : At (fr d D P lam σ) α (c :: x))
    (h4 : ∀ i a, At σ i a → x <:+ a → i = α) (h5 : ∀ i, i ≠ α → ¬ At (fr d D P lam σ) i x) :
    rd d D P lam (kl (Function.update X m x) (m + 1) true) σ =
      rd d D P lam (kl (Function.update X m (c :: x)) (m + 1) true) σ := by
  have hcx : x ≠ c :: x := fun h => by simpa using congrArg List.length h
  funext i
  by_cases hi : i = α
  · subst hi
    obtain ⟨a', ha', -, hr⟩ := rd_at (P := P) hl hD h2
    obtain rfl := ha'.uniq h3
    have e1 : kl (Function.update X m x) (m + 1) true x = some m :=
      (kl_some hX').2 ⟨rfl, by omega, Function.update_self ..⟩
    have e2 : kl (Function.update X m (c :: x)) (m + 1) true (c :: x) = some m :=
      (kl_some hY).2 ⟨rfl, by omega, Function.update_self ..⟩
    rw [hr, hr, e1, e2, kl_add hX hY hcx, kl_none h1]
    rfl
  · cases hσ : σ i with
    | inr j => rw [rd_dead _ hσ, rd_dead _ hσ]
    | inl z =>
      obtain ⟨a, e, st⟩ := z
      have ha : At σ i a := ⟨e, st, hσ⟩
      obtain ⟨a', ha', hm, hr⟩ := rd_at (P := P) hl hD ha
      have h6 : ¬ x <:+ a := fun h => hi (h4 i a ha h)
      have h7 : ¬ x <:+ a' := fun h => h5 i hi (hm.enter h6 h ▸ ha')
      have key : ∀ a, ¬ x <:+ a → a ≠ c :: x ∧ a ≠ x := by
        intro a h
        exact ⟨fun h' => h (h' ▸ List.suffix_cons _ _), fun h' => h (h' ▸ List.suffix_refl _)⟩
      rw [hr, hr, kl_add hX hX' (key a h6).2, kl_add hX hX' (key a' h7).2,
        kl_add hX hY (key a h6).1, kl_add hX hY (key a' h7).1]

/-- After an active round nobody is at or behind the hole. -/
theorem cl_kill (hl : ∀ a, lam a < d) (hD : 0 < D)
    (h : ∀ i a, At σ i a → ∀ j < m, X j <:+ a → a = X j) :
    Cl X m (rd d D P lam (kl X m true) σ) := by
  intro i a' ha' j hj hs
  obtain ⟨a, ha, h1, h2, hm, -⟩ := at_rd hl hD ha'
  have h3 : ¬ X j <:+ a := fun h' => ne_of_kl h1 j hj (h i a ha j hj h').symm
  exact ne_of_kl h2 j hj (hm.enter h3 hs).symm

/-! ### Counting -/

/-- Destruction at edge `j` is monotone: if `h` says every agent destroyed at any edge in `σ` is
still destroyed at the same edge in `σ'`, then `cn σ j ≤ cn σ' j`, the number destroyed at `j`
does not decrease from `σ` to `σ'`. -/
theorem cn_mono {σ' : Cf k} (h : ∀ i j, σ i = .inr j → σ' i = .inr j) (j : ℕ) : cn σ j ≤ cn σ' j := by
  refine Finset.card_le_card fun i hi => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  exact h i j hi

/-- Destruction at edge `j` increases strictly when a new agent is destroyed there: if `h` says
destruction in `σ` is preserved in `σ'` at the same edge, `hi : At σ i a` says agent `i` is alive
in `σ` (so not counted by `cn σ j`), and `hi' : σ' i = .inr j` says `i` is destroyed at `j` in
`σ'`, then `cn σ j + 1 ≤ cn σ' j`. -/
theorem cn_lt {σ' : Cf k} (h : ∀ i j, σ i = .inr j → σ' i = .inr j) {j : ℕ} {i : Fin k} {a : List ℕ}
    (hi : At σ i a) (hi' : σ' i = .inr j) : cn σ j + 1 ≤ cn σ' j := by
  refine Finset.card_lt_card (Finset.ssubset_iff_of_subset (fun i hi => ?_) |>.2 ⟨i, ?_, ?_⟩)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact h i j hi
  · simpa using hi'
  · obtain ⟨e, s, hi⟩ := hi
    simp [hi]

/-- The total number destroyed increases strictly when a new agent is destroyed: if `h` says
destruction in `σ` is preserved in `σ'` at the same edge, `hi : At σ i a` says agent `i` is alive
in `σ` (so not counted by `dd σ`), and `hi' : σ' i = .inr j` says `i` is destroyed in `σ'`, then
`dd σ + 1 ≤ dd σ'`. -/
theorem dd_lt {σ' : Cf k} (h : ∀ i j, σ i = .inr j → σ' i = .inr j) {j : ℕ} {i : Fin k} {a : List ℕ}
    (hi : At σ i a) (hi' : σ' i = .inr j) : dd σ + 1 ≤ dd σ' := by
  refine Finset.card_lt_card (Finset.ssubset_iff_of_subset (fun i hi => ?_) |>.2 ⟨i, ?_, ?_⟩)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    cases hσ : σ i with
    | inl z => simp [hσ] at hi
    | inr j => simp [h i j hσ]
  · simp [hi']
  · obtain ⟨e, s, hi⟩ := hi
    simp [hi]

/-- Two distinct agents destroyed at the same edge `j`, `h : σ i = .inr j` and
`h' : σ i' = .inr j` with `hne : i ≠ i'`, give `2 ≤ cn σ j`. -/
theorem cn_two {j : ℕ} {i i' : Fin k} (hne : i ≠ i') (h : σ i = .inr j) (h' : σ i' = .inr j) :
    2 ≤ cn σ j :=
  Finset.one_lt_card.2 ⟨i, by simpa using h, i', by simpa using h', hne⟩

/-- One agent destroyed at edge `j`, `h : σ i = .inr j`, gives `1 ≤ cn σ j`. -/
theorem cn_one {j : ℕ} {i : Fin k} (h : σ i = .inr j) : 1 ≤ cn σ j :=
  Finset.card_pos.2 ⟨i, by simpa using h⟩

/-- At most `k` agents are destroyed: `dd σ ≤ k`, since `dd σ` counts a subset of the `k`
agents `Fin k`. -/
theorem dd_le (σ : Cf k) : dd σ ≤ k := by
  simpa [dd] using Finset.card_filter_le (Finset.univ : Finset (Fin k)) fun i => (σ i).isRight = true

/-- An alive agent is not destroyed, so the count is strict: if `h : At σ i a`, then
`dd σ < k`, as agent `i` is not among the agents counted by `dd σ`. -/
theorem dd_lt_of_at {i : Fin k} {a : List ℕ} (h : At σ i a) : dd σ < k := by
  obtain ⟨e, s, h⟩ := h
  have := Finset.card_lt_card (Finset.filter_ssubset (s := (Finset.univ : Finset (Fin k)))
    (p := fun i => (σ i).isRight = true) |>.2 ⟨i, Finset.mem_univ i, by simp [h]⟩)
  simpa [dd] using this

/-- Two agents at each of the edges `1, …, d-1`. -/
theorem two_each (h : ∀ j, 1 ≤ j → j < d → 2 ≤ cn σ j) : 2 * (d - 1) ≤ dd σ := by
  have h1 : (Finset.Ico 1 d).biUnion (fun j => Finset.univ.filter fun i => σ i = .inr j) ⊆
      Finset.univ.filter fun i => (σ i).isRight = true := by
    intro i hi
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    obtain ⟨j, -, hj⟩ := hi
    simp [hj]
  have h2 := Finset.card_le_card h1
  rw [Finset.card_biUnion] at h2
  · refine le_trans ?_ h2
    have h3 := Finset.sum_le_sum (s := Finset.Ico 1 d) (f := fun _ => 2)
      (g := fun j => (Finset.univ.filter fun i => σ i = .inr j).card) fun j hj => by
        rw [Finset.mem_Ico] at hj
        exact h j hj.1 hj.2
    simp only [Finset.sum_const, Nat.card_Ico, smul_eq_mul] at h3
    omega
  · intro i _ j _ hij
    rw [Function.onFun, Finset.disjoint_left]
    intro a ha hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    rw [ha] at hb
    exact hij (Sum.inr.inj hb)

/-- With fewer than `d` edges at the hole, some addresses of every depth remain. -/
theorem room (w : Wd d D lam X m) (h0 : X 0 = [0]) (hm : m < d) :
    ∀ n ≤ D, ∃ a, Val d D a ∧ a.length = n ∧ ∀ j < m, ¬ X j <:+ a := by
  intro n
  induction n with
  | zero =>
    intro _
    exact ⟨[], trivial, rfl, fun j hj h => w.ne j hj (List.suffix_nil.1 h)⟩
  | succ n ih =>
    intro hn
    obtain ⟨a, h1, h2, h3⟩ := ih (by omega)
    by_contra hno
    have h4 : ∀ c, 1 ≤ c → c < d → ∃ j, 1 ≤ j ∧ j < m ∧ X j = c :: a := by
      intro c hc hcd
      by_contra hno'
      refine hno ⟨c :: a, ⟨h1, hcd, fun h => by omega, by omega⟩, by simp [h2], fun j hj hs => ?_⟩
      rcases List.suffix_cons_iff.1 hs with h | h
      · rcases Nat.eq_zero_or_pos j with rfl | hj0
        · rw [h0] at h
          simp only [List.cons.injEq] at h
          omega
        · exact hno' ⟨j, hj0, hj, h⟩
      · exact h3 j hj h
    choose! g hg using h4
    have h5 : (Finset.Ico 1 d).card ≤ (Finset.Ico 1 m).card := by
      refine Finset.card_le_card_of_injOn g (fun c hc => ?_) fun c hc c' hc' h => ?_
      · have hc := Finset.mem_Ico.1 hc
        obtain ⟨g1, g2, -⟩ := hg c hc.1 hc.2
        exact Finset.mem_coe.2 (Finset.mem_Ico.2 ⟨g1, g2⟩)
      · have hc := Finset.mem_Ico.1 hc
        have hc' := Finset.mem_Ico.1 hc'
        have e1 := (hg c hc.1 hc.2).2.2
        have e2 := (hg c' hc'.1 hc'.2).2.2
        rw [h, e2] at e1
        simp only [List.cons.injEq] at e1
        exact e1.1.symm
    simp only [Nat.card_Ico] at h5
    have := w.pos
    omega

end Basic

/-! ## Part 2: the adversary -/

section Adversary

variable {d D : ℕ} {P : Proto} {k : ℕ} {lam : List ℕ → ℕ} {X : ℕ → List ℕ} {m : ℕ}
  {act : ℕ → Bool} {r : ℕ → Cf k} {T t : ℕ}

/-- The edge `j` has cost one agent, and the hole may still be one step further. -/
def Pd (d D : ℕ) (P : Proto) (lam : List ℕ → ℕ) (X : ℕ → List ℕ) (m : ℕ) (act : ℕ → Bool)
    (r : ℕ → Cf k) (T j : ℕ) : Prop :=
  ∃ c, Wd d D lam (Function.update X j (c :: X j)) m ∧
    Rz d D P lam (Function.update X j (c :: X j)) m act r T

/-- **The state of the construction** at time `T`: `m` edges of the hole are fixed, and each edge except
the edge `0` has cost two agents, or one agent and is pending. -/
structure St (d D : ℕ) (P : Proto) (lam : List ℕ → ℕ) (X : ℕ → List ℕ) (m : ℕ) (act : ℕ → Bool)
    (r : ℕ → Cf k) (T : ℕ) : Prop where
  wd : Wd d D lam X m
  x0 : X 0 = [0]
  r0 : r 0 = ini P k
  rz : Rz d D P lam X m act r T
  cl : Cl X m (r T)
  vis : ∀ j, 1 ≤ j → j < m → Vs r T (X j)
  lab : m < d → ∀ a, Val d D a → a.length < D → ¬ Vs r T a → (∀ j < m, ¬ X j <:+ a) → lam a = m
  dep : m < d → ∀ a, Vs r T a → a.length ≤ 3 * dd (r T)
  cnt : ∀ j, 1 ≤ j → j < m →
    2 ≤ cn (r T) j ∨ (1 ≤ cn (r T) j ∧ Pd d D P lam X m act r T j)

/-- An agent enters an edge of the hole in round `t`. -/
def E1 (X : ℕ → List ℕ) (m : ℕ) (q : ℕ → Cf k) (t : ℕ) : Prop :=
  ∃ i j, j < m ∧ At (q (t + 1)) i (X j)

/-- An agent goes on from an address that is new since time `T`, or two agents are there; the parent of
the address is not yet a neighbour of the hole. -/
def E2 (d : ℕ) (X : ℕ → List ℕ) (m : ℕ) (r : ℕ → Cf k) (T : ℕ) (q : ℕ → Cf k) (t : ℕ) : Prop :=
  m < d ∧ ∃ x, ¬ Vs r T x ∧ (∀ j < m, (X j).tail ≠ x.tail) ∧
    ((∃ i c, At (q t) i x ∧ At (q (t + 1)) i (c :: x)) ∨
    ∃ i i', i ≠ i' ∧ At (q t) i x ∧ At (q t) i' x)

/-- Reflexivity of the suffix relation via equality: if `h : a = b`, then `a <:+ b`. -/
theorem suf {a b : List ℕ} (h : a = b) : a <:+ b := h ▸ List.suffix_refl _

/-- Visiting is monotone in the time bound: if `h : Vs r s a`, that is, some agent is at `a`
at some time `≤ s`, and `hs : s ≤ T`, then `Vs r T a`, visited by time `T`. -/
theorem Vs.mono {a : List ℕ} {s : ℕ} (h : Vs r s a) (hs : s ≤ T) : Vs r T a := by
  obtain ⟨s', h1, h2⟩ := h
  exact ⟨s', by omega, h2⟩

/-- An agent alive in the extension is alive at time `T`: if `hTt : T ≤ t` and
`h : At (ext d D P lam r T t) i a`, then there is an address `b` with `At (r T) i b` --
Destruction is permanent in `ext`, so `i` was not already destroyed at time `T`. -/
theorem alive_back {i : Fin k} {a : List ℕ} (hTt : T ≤ t) (h : At (ext d D P lam r T t) i a) :
    ∃ b, At (r T) i b := by
  cases hσ : r T i with
  | inl z => exact ⟨z.1, z.2.1, z.2.2, hσ⟩
  | inr j =>
    obtain ⟨e, s, h⟩ := h
    rw [ext_dead hσ t hTt] at h
    cases h

/-- One step of the extension past `T`: if `hl : ∀ a, lam a < d`, `hD : 0 < D`, `hs : T ≤ s`
and `h : At (ext d D P lam r T (s + 1)) i a'`, then there is an address `a` with
`At (ext d D P lam r T s) i a` and `Mv d D a a'` -- the round from `s` to `s + 1` in the
extension is a destruction-free step. -/
theorem ext_step (hl : ∀ a, lam a < d) (hD : 0 < D) {s : ℕ} (hs : T ≤ s) {i : Fin k} {a' : List ℕ}
    (h : At (ext d D P lam r T (s + 1)) i a') :
    ∃ a, At (ext d D P lam r T s) i a ∧ Mv d D a a' := by
  rw [ext_succ hs] at h
  obtain ⟨a, h1, -, -, h2, -⟩ := at_rd hl hD h
  exact ⟨a, h1, h2⟩

/-- No agent reaches or passes a hole edge while no `E1` event occurs: if `st : St d D P lam X m
act r T` is a state at time `T`, `hD : 0 < D`, and `h` says no round `s` with `T ≤ s` and `s < t`
is an `E1` event for the destruction-free extension `ext d D P lam r T`, then for every `s` with
`T ≤ s ≤ t`, `Cl X m (ext d D P lam r T s)` -- no agent is at or behind an edge `X j`, `j < m`. -/
theorem cl_free (st : St d D P lam X m act r T) (hD : 0 < D)
    (h : ∀ s, T ≤ s → s < t → ¬ E1 X m (ext d D P lam r T) s) :
    ∀ s, T ≤ s → s ≤ t → Cl X m (ext d D P lam r T s) := by
  intro s hs
  induction s, hs using Nat.le_induction with
  | base =>
    intro _
    rw [ext_le T le_rfl]
    exact st.cl
  | succ s hs ih =>
    intro hst i a' ha' j hj hx
    obtain ⟨a, h1, h2⟩ := ext_step st.wd.lt hD hs ha'
    exact h s hs (by omega) ⟨i, j, hj, h2.enter (ih (by omega) i a h1 j hj) hx ▸ ha'⟩

/-- The neighbours of the hole were visited. -/
theorem St.par (st : St d D P lam X m act r T) (hD : 0 < D) (i : Fin k) (j : ℕ) (hj : j < m) :
    Vs r T (X j).tail := by
  have key : ∀ {a}, Vs r T a → Vs r T a.tail := by
    rintro a ⟨s, hs, i, h⟩
    exact (st.rz.isRun.closed st.r0 st.wd.lt hD s hs i a h (List.tail_suffix a)).mono hs
  rcases Nat.eq_zero_or_pos j with rfl | hj1
  · refine ⟨0, Nat.zero_le _, i, ?_⟩
    rw [st.r0, st.x0]
    exact ⟨_, _, rfl⟩
  · exact key (st.vis j hj1 hj)

/-- While no `E2` event occurs in the rounds `s` with `T ≤ s < t`, the addresses reached in the
destruction-free extension `ext d D P lam r T` stay shallow: if `st : St d D P lam X m act r T` is
a state at time `T`, `hD : 0 < D`, `hm : m < d` and `h` says no such round is an `E2` event, then
for every `s` with `T ≤ s ≤ t`, every agent `i` and every address `a` with
`At (ext d D P lam r T s) i a`, `a.length ≤ 3 * dd (r T) + 2` -- the `3 * dd (r T)` bound of
`St.dep` for addresses visited by time `T`, plus the slack of the steps since. -/
theorem len_free (st : St d D P lam X m act r T) (hD : 0 < D) (hm : m < d)
    (h : ∀ s, T ≤ s → s < t → ¬ E2 d X m r T (ext d D P lam r T) s) :
    ∀ s, T ≤ s → s ≤ t → ∀ i a, At (ext d D P lam r T s) i a → a.length ≤ 3 * dd (r T) + 2 := by
  intro s hs
  induction s, hs using Nat.le_induction with
  | base =>
    intro _ i a ha
    rw [ext_le T le_rfl] at ha
    have := st.dep hm a ⟨T, le_rfl, i, ha⟩
    omega
  | succ s hs ih =>
    intro hst i a' ha'
    obtain ⟨a, h1, h2⟩ := ext_step st.wd.lt hD hs ha'
    have h3 := ih (by omega) i a h1
    rcases h2 with rfl | rfl | ⟨c, rfl, -⟩
    · exact h3
    · rw [List.length_tail]
      omega
    · by_cases hv : Vs r T a
      · have := st.dep hm a hv
        simp only [List.length_cons]
        omega
      · by_cases hj : ∃ j, j < m ∧ (X j).tail = a.tail
        · obtain ⟨j, hj, hja⟩ := hj
          have h4 := st.dep hm _ (st.par hD i j hj)
          rw [hja, List.length_tail] at h4
          simp only [List.length_cons]
          omega
        · exact absurd ⟨hm, a, hv, fun j hj' h' => hj ⟨j, hj', h'⟩, .inl ⟨i, c, h1, ha'⟩⟩
            (h s hs (by omega))

/-- Nobody goes on from a new address before the event. -/
theorem und_free (st : St d D P lam X m act r T) (hD : 0 < D) (hm : m < d)
    (h : ∀ s, T ≤ s → s < t → ¬ E2 d X m r T (ext d D P lam r T) s) {x : List ℕ} (hx : ¬ Vs r T x)
    (hx0 : x ≠ []) (hxs : ∀ j < m, (X j).tail ≠ x.tail) :
    ∀ s, T ≤ s → s ≤ t → ∀ i a, At (ext d D P lam r T s) i a → x <:+ a → a = x := by
  intro s hs
  induction s, hs using Nat.le_induction with
  | base =>
    intro _ i a ha hxa
    rw [ext_le T le_rfl] at ha
    exact absurd (st.rz.isRun.closed st.r0 st.wd.lt hD T le_rfl i a ha hxa) hx
  | succ s hs ih =>
    intro hst i a' ha' hxa
    obtain ⟨a, h1, h2⟩ := ext_step st.wd.lt hD hs ha'
    by_cases h3 : x <:+ a
    · obtain rfl := ih (by omega) i a h1 h3
      rcases h2 with rfl | rfl | ⟨c, rfl, -⟩
      · rfl
      · have h4 := hxa.length_le
        rw [List.length_tail] at h4
        have := List.length_pos_iff.2 hx0
        omega
      · exact absurd ⟨hm, a, hx, hxs, .inl ⟨i, c, h1, ha'⟩⟩ (h s hs (by omega))
    · exact h2.enter h3 hxa

/-- **There is always a next event.** -/
theorem event (st : St d D P lam X m act r T) (hD : 3 * k + 4 ≤ D) (hk : k ≤ 2 * d - 2)
    (hE : Explores d D P k) :
    ∃ t, T ≤ t ∧ (E1 X m (ext d D P lam r T) t ∨ E2 d X m r T (ext d D P lam r T) t) := by
  by_contra hno
  have n1 : ∀ s, T ≤ s → ¬ E1 X m (ext d D P lam r T) s := fun s hs h => hno ⟨s, hs, .inl h⟩
  have n2 : ∀ s, T ≤ s → ¬ E2 d X m r T (ext d D P lam r T) s := fun s hs h => hno ⟨s, hs, .inr h⟩
  have hD0 : 0 < D := by omega
  have hcl : ∀ s, T ≤ s → Cl X m (ext d D P lam r T s) := fun s hs =>
    cl_free st hD0 (fun s hs _ => n1 s hs) s hs le_rfl
  have hq0 : ext d D P lam r T 0 = ini P k := st.r0
  have hX := hE lam X m st.wd _ _ hq0 (rz_free st.rz fun s hs => gd_of_cl fun i j hj h =>
    hcl s hs i _ h j hj (List.suffix_refl _))
  rcases Nat.lt_or_ge m d with hm | hm
  · have h1 := dd_le (r T)
    obtain ⟨a, h2, h3, h4⟩ := room st.wd st.x0 hm (3 * dd (r T) + 3) (by omega)
    obtain ⟨t, ht, i, hi⟩ := hX a h2 h4 T
    have := len_free st hD0 hm (fun s hs _ => n2 s hs) t ht le_rfl i a hi
    omega
  · have hmd : m = d := le_antisymm st.wd.le hm
    obtain ⟨t, ht, i, hi⟩ := hX [] trivial (fun j hj h => st.wd.ne j hj (List.suffix_nil.1 h)) T
    obtain ⟨b, hb⟩ := alive_back ht hi
    have h1 := dd_lt_of_at hb
    obtain ⟨j, hj1, hj, h2⟩ : ∃ j, 1 ≤ j ∧ j < d ∧ ¬ 2 ≤ cn (r T) j := by
      by_contra hno'
      have := two_each (d := d) (σ := r T) fun j hj hjd => by
        by_contra h
        exact hno' ⟨j, hj, hjd, h⟩
      omega
    rw [← hmd] at hj
    obtain ⟨c, w, hr⟩ := ((st.cnt j hj1 hj).resolve_left h2).2
    have hY := hE lam _ m w _ _ hq0 (rz_free hr fun s hs => gd_of_cl fun i i' hi' h => by
      by_cases hij : i' = j
      · subst hij
        rw [Function.update_self] at h
        exact hcl s hs i _ h i' hi' (List.suffix_cons _ _)
      · rw [Function.update_of_ne hij] at h
        exact hcl s hs i _ h i' hi' (List.suffix_refl _))
    obtain ⟨t, ht, i, hi⟩ := hY (X j) (st.wd.val j hj) (fun i' hi' h => by
      by_cases hij : i' = j
      · subst hij
        rw [Function.update_self] at h
        have := h.length_le
        simp at this
      · rw [Function.update_of_ne hij] at h
        exact hij (st.wd.anti i' hi' j hj h)) T
    exact hcl t ht i _ hi j hj (List.suffix_refl _)

/-- An address visited by time `T` is still visited in the truncated run `kr (ext d D P lam r T) t z`
up to time `t + 1`: if `hTt : T ≤ t` and `h : Vs r T a`, then `Vs (kr (ext d D P lam r T) t z)
(t + 1) a`. The witnessing time is `≤ T ≤ t`, where `kr` agrees with `ext`, and `ext` agrees with
`r` up to `T`; the final value `z` of `kr` is never used. -/
theorem vs_kr {z : Cf k} (hTt : T ≤ t) {a : List ℕ} (h : Vs r T a) :
    Vs (kr (ext d D P lam r T) t z) (t + 1) a := by
  obtain ⟨s, hs, i, h⟩ := h
  refine ⟨s, by omega, i, ?_⟩
  rw [kr, ite_eq_left (by omega), ext_le s hs]
  exact h

/-- `kr q t z` takes the value `z` at time `t + 1`: by definition `kr q t z s` is `q s` for
`s ≤ t` and `z` afterwards, and `t + 1 > t`. -/
theorem kr_last {q : ℕ → Cf k} {z : Cf k} : kr q t z (t + 1) = z := ite_eq_right (by omega)

/-- The depth of the visited part after the event. -/
theorem dep_next (st : St d D P lam X m act r T) (hD : 0 < D) (hm : m < d) (hTt : T ≤ t)
    (h : ∀ s, T ≤ s → s < t → ¬ E2 d X m r T (ext d D P lam r T) s) {κ : List ℕ → Option ℕ}
    {a : List ℕ}
    (ha : Vs (kr (ext d D P lam r T) t (rd d D P lam κ (ext d D P lam r T t))) (t + 1) a) :
    a.length ≤ 3 * (dd (r T) + 1) := by
  obtain ⟨s, hs, i, ha⟩ := ha
  by_cases h1 : s ≤ t
  · rw [kr, ite_eq_left h1] at ha
    by_cases h2 : s ≤ T
    · rw [ext_le s h2] at ha
      have := st.dep hm a ⟨s, h2, i, ha⟩
      omega
    · have := len_free st hD hm h s (by omega) h1 i a ha
      omega
  · rw [kr, ite_eq_right h1] at ha
    obtain ⟨b, hb, -, -, hmv, -⟩ := at_rd st.wd.lt hD ha
    have := len_free st hD hm h t hTt le_rfl i b hb
    rcases hmv with rfl | rfl | ⟨c, rfl, -⟩
    · omega
    · rw [List.length_tail]
      omega
    · simp only [List.length_cons]
      omega

/-- **An agent enters an edge of the hole**: the hole is active in this round. -/
theorem step_enter (st : St d D P lam X m act r T) (hD : 0 < D) (hTt : T ≤ t)
    (h1 : ∀ s, T ≤ s → s < t → ¬ E1 X m (ext d D P lam r T) s)
    (h2 : ∀ s, T ≤ s → s < t → ¬ E2 d X m r T (ext d D P lam r T) s)
    (he : E1 X m (ext d D P lam r T) t) :
    ∃ act', ∃ r' : ℕ → Cf k, St d D P lam X m act' r' (t + 1) ∧ dd (r T) + 1 ≤ dd (r' (t + 1)) := by
  have hl := st.wd.lt
  have hcl := cl_free st hD h1
  have hclt := hcl t hTt le_rfl
  have hinj := st.wd.inj
  -- who enters an edge is destroyed there
  have kill : ∀ i j, j < m → At (ext d D P lam r T (t + 1)) i (X j) →
      rd d D P lam (kl X m true) (ext d D P lam r T t) i = .inr j := by
    intro i j hj ha
    rw [ext_succ hTt] at ha
    obtain ⟨a, h3, -, -, -, -⟩ := at_rd hl hD ha
    obtain ⟨a', h4, -, h5⟩ := rd_at (P := P) hl hD h3
    obtain rfl := h4.uniq ha
    rw [h5, kl_none fun j' hj' h => hclt i a h3 j' hj' (suf h),
      (kl_some hinj).2 ⟨rfl, hj, rfl⟩]
    rfl
  have pers : ∀ i j, r T i = .inr j →
      rd d D P lam (kl X m true) (ext d D P lam r T t) i = .inr j :=
    fun i j h => rd_dead _ (ext_dead h t hTt)
  have hdd : dd (r T) + 1 ≤ dd (rd d D P lam (kl X m true) (ext d D P lam r T t)) := by
    obtain ⟨i, j, hj, ha⟩ := he
    obtain ⟨b, hb⟩ := alive_back (by omega) ha
    exact dd_lt pers hb (kill i j hj ha)
  refine ⟨ka act T t, kr (ext d D P lam r T) t (rd d D P lam (kl X m true) (ext d D P lam r T t)),
    ⟨st.wd, st.x0, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [kr, ite_eq_left (Nat.zero_le _)]
    exact st.r0
  · exact rz_kill hTt st.rz (fun s hs hst => gd_of_cl fun i j hj h =>
      hcl s hs hst.le i _ h j hj (List.suffix_refl _)) rfl
  · rw [kr_last]
    exact cl_kill hl hD fun i a ha j hj h => absurd h (hclt i a ha j hj)
  · exact fun j hj1 hj => vs_kr hTt (st.vis j hj1 hj)
  · exact fun hm a h3 h4 h5 h6 => st.lab hm a h3 h4 (fun h => h5 (vs_kr hTt h)) h6
  · intro hm a ha
    rw [kr_last]
    have := dep_next st hD hm hTt h2 ha
    omega
  · intro j hj1 hj
    rw [kr_last]
    have hmono := cn_mono pers j
    rcases st.cnt j hj1 hj with h3 | ⟨h3, c, w, hr⟩
    · exact .inl (h3.trans hmono)
    · by_cases hen : ∃ i, At (ext d D P lam r T (t + 1)) i (X j)
      · obtain ⟨i, ha⟩ := hen
        obtain ⟨b, hb⟩ := alive_back (by omega) ha
        have := cn_lt pers hb (kill i j hj ha)
        exact .inl (by omega)
      · refine .inr ⟨h3.trans hmono, c, w, rz_kill hTt hr (fun s hs hst => gd_of_cl fun i i' hi' h => ?_)
          (rd_alt hl hD hinj w.inj (fun i a ha => hclt i a ha j hj) fun i h => hen ⟨i, ?_⟩)⟩
        · by_cases hij : i' = j
          · subst hij
            rw [Function.update_self] at h
            exact hcl s hs hst.le i _ h i' hi' (List.suffix_cons _ _)
          · rw [Function.update_of_ne hij] at h
            exact hcl s hs hst.le i _ h i' hi' (List.suffix_refl _)
        · rw [ext_succ hTt]
          exact h
  · rw [kr_last]
    exact hdd

/-- **An agent goes on from a new address `x`, or two agents are there**: the hole is at `x` and is
active in this round. -/
theorem step_new (st : St d D P lam X m act r T) (hD : 3 * k + 4 ≤ D) (hTt : T ≤ t)
    (h1 : ∀ s, T ≤ s → s < t → ¬ E1 X m (ext d D P lam r T) s)
    (h2 : ∀ s, T ≤ s → s < t → ¬ E2 d X m r T (ext d D P lam r T) s)
    (hn : ¬ E1 X m (ext d D P lam r T) t) (he : E2 d X m r T (ext d D P lam r T) t) :
    ∃ lam' X' act', ∃ r' : ℕ → Cf k, St d D P lam' X' (m + 1) act' r' (t + 1) ∧
      dd (r T) + 1 ≤ dd (r' (t + 1)) := by
  have hD0 : 0 < D := by omega
  have hl := st.wd.lt
  have hcl := cl_free st hD0 h1
  have hclt := hcl t hTt le_rfl
  have hinj := st.wd.inj
  obtain ⟨hm, x, hx, hxs, hev⟩ := he
  have hm1 := st.wd.pos
  obtain ⟨β, hβ⟩ : ∃ β, At (ext d D P lam r T t) β x := by
    rcases hev with ⟨i, c, h, -⟩ | ⟨i, -, -, h, -⟩ <;> exact ⟨i, h⟩
  have hrun := ext_isRun st.rz.isRun (t + 1)
  have hx0 : x ≠ [] := by
    rintro rfl
    refine hx ⟨0, Nat.zero_le _, β, ?_⟩
    rw [st.r0]
    exact ⟨_, _, rfl⟩
  have hxv : Val d D x := hrun.val st.r0 hl hD0 t (by omega) β x hβ
  have hdk := dd_le (r T)
  have hxl : x.length ≤ 3 * dd (r T) + 2 := len_free st hD0 hm h2 t hTt le_rfl β x hβ
  have hxX : ∀ j < m, ¬ X j <:+ x := hclt β x hβ
  have closed : ∀ {b a}, Vs r T a → b <:+ a → Vs r T b := by
    rintro b a ⟨s, hs, i, h⟩ hb
    exact (st.rz.isRun.closed st.r0 hl hD0 s hs i a h hb).mono hs
  have hXx : ∀ j < m, ¬ x <:+ X j := by
    intro j hj h
    rcases Nat.eq_zero_or_pos j with rfl | hj1
    · rw [st.x0] at h
      rcases List.suffix_cons_iff.1 h with h | h
      · exact hxX 0 hj (by rw [st.x0, h])
      · exact hx0 (List.suffix_nil.1 h)
    · exact hx (closed (st.vis j hj1 hj) h)
  have hxm : lam x = m := st.lab hm x hxv (by omega) hx hxX
  have hund := und_free st hD0 hm h2 hx hx0 hxs
  have wX := st.wd.add hm hxm hx0 hxv (by omega) hxX hXx hxs
  -- at most one edge is occupied before the event
  have gdx : ∀ Z : ℕ → List ℕ, Z m = x → (∀ j < m, ∀ s, T ≤ s → s ≤ t → ∀ i,
      ¬ At (ext d D P lam r T s) i (Z j)) → ∀ s, T ≤ s → s < t →
        Gd Z (m + 1) (ext d D P lam r T s) (ext d D P lam r T (s + 1)) := by
    intro Z hZ hZ' s hs hst
    have key : ∀ i j, j < m + 1 → At (ext d D P lam r T s) i (Z j) → j = m := by
      intro i j hj h
      by_contra hne
      exact hZ' j (by omega) s hs hst.le i h
    refine ⟨fun i i' j j' hj hj' h h' => (key i j hj h).trans (key i' j' hj' h').symm,
      fun i j c hj h h' => ?_⟩
    obtain rfl := key i j hj h
    rw [hZ] at h h'
    exact h2 s hs hst ⟨hm, x, hx, hxs, .inl ⟨i, c, h, h'⟩⟩
  have oldX : ∀ j < m, ∀ s, T ≤ s → s ≤ t → ∀ i,
      ¬ At (ext d D P lam r T s) i (Function.update X m x j) := by
    intro j hj s hs hst i h
    rw [Function.update_of_ne (by omega)] at h
    exact hcl s hs hst i _ h j hj (List.suffix_refl _)
  obtain ⟨z, hz⟩ : ∃ z, z = rd d D P lam (kl (Function.update X m x) (m + 1) true)
    (ext d D P lam r T t) := ⟨_, rfl⟩
  have rX : Rz d D P lam (Function.update X m x) (m + 1) (ka act T t)
      (kr (ext d D P lam r T) t z) (t + 1) :=
    rz_kill hTt (st.rz.add hl hD0 hinj wX.inj hx) (gdx _ (Function.update_self ..) oldX) hz
  have klx : kl (Function.update X m x) (m + 1) true x = some m :=
    (kl_some wX.inj).2 ⟨rfl, by omega, Function.update_self ..⟩
  -- agents at `x` or on the way to `x` are destroyed at the edge `m`
  have kill : ∀ i, At (ext d D P lam r T t) i x → z i = .inr m := by
    intro i h
    obtain ⟨a', -, -, h3⟩ := rd_at (P := P) hl hD0 h
    rw [hz, h3, klx]
    rfl
  have kill' : ∀ i, At (fr d D P lam (ext d D P lam r T t)) i x → z i = .inr m := by
    intro i h
    obtain ⟨a, h3, -, -, -, -⟩ := at_rd hl hD0 h
    by_cases hax : a = x
    · exact kill i (hax ▸ h3)
    · obtain ⟨a', h4, -, h5⟩ := rd_at (P := P) hl hD0 h3
      obtain rfl := h4.uniq h
      rw [hz, h5, klx, kl_add hinj wX.inj hax,
        kl_none fun j hj h => hclt i a h3 j hj (suf h)]
      rfl
  have pers : ∀ i j, r T i = .inr j → z i = .inr j := by
    intro i j h
    rw [hz]
    exact rd_dead _ (ext_dead h t hTt)
  have hdd : dd (r T) + 1 ≤ dd z := by
    obtain ⟨b, hb⟩ := alive_back hTt hβ
    exact dd_lt pers hb (kill β hβ)
  -- the old edges
  have old : ∀ j, 1 ≤ j → j < m → 2 ≤ cn z j ∨ (1 ≤ cn z j ∧
      Pd d D P lam (Function.update X m x) (m + 1) (ka act T t) (kr (ext d D P lam r T) t z)
        (t + 1) j) := by
    intro j hj1 hj
    have hmono := cn_mono pers j
    rcases st.cnt j hj1 hj with h3 | ⟨h3, c, w, hr⟩
    · exact .inl (h3.trans hmono)
    refine .inr ⟨h3.trans hmono, c, ?_⟩
    have ej : Function.update X m x j = X j := Function.update_of_ne (by omega) _ _
    have ec : Function.update (Function.update X m x) j (c :: Function.update X m x j) =
        Function.update (Function.update X j (c :: X j)) m x := by
      rw [ej]
      exact Function.update_comm (by omega) _ _ _
    have w' : Wd d D lam (Function.update (Function.update X j (c :: X j)) m x) (m + 1) := by
      refine w.add hm hxm hx0 hxv (by omega) (fun i hi h => ?_) (fun i hi h => ?_)
        fun i hi h => ?_
      · by_cases hij : i = j
        · subst hij
          rw [Function.update_self] at h
          exact hxX i hi ((List.suffix_cons _ _).trans h)
        · rw [Function.update_of_ne hij] at h
          exact hxX i hi h
      · by_cases hij : i = j
        · subst hij
          rw [Function.update_self] at h
          rcases List.suffix_cons_iff.1 h with h | h
          · exact hxX i hi (h ▸ List.suffix_cons _ _)
          · exact hXx i hi h
        · rw [Function.update_of_ne hij] at h
          exact hXx i hi h
      · by_cases hij : i = j
        · subst hij
          rw [Function.update_self, List.tail_cons] at h
          exact hxX i hi (h ▸ List.tail_suffix x)
        · rw [Function.update_of_ne hij] at h
          exact hxs i hi h
    refine ⟨ec ▸ w', ?_⟩
    have hz' := hz
    rw [rd_alt (c := c) (j := j) hl hD0 wX.inj (ec ▸ w'.inj) (fun i a ha => ej ▸ hclt i a ha j hj)
      fun i h => hn ⟨i, j, hj, by rw [ext_succ hTt]; exact ej ▸ h⟩] at hz'
    rw [ec] at hz' ⊢
    refine rz_kill hTt (hr.add hl hD0 w.inj w'.inj hx) (gdx _ (Function.update_self ..) ?_) hz'
    intro i hi s hs hst a h
    rw [Function.update_of_ne (by omega)] at h
    by_cases hij : i = j
    · subst hij
      rw [Function.update_self] at h
      exact hcl s hs hst a _ h i hi (List.suffix_cons _ _)
    · rw [Function.update_of_ne hij] at h
      exact hcl s hs hst a _ h i hi (List.suffix_refl _)
  -- the new edge
  have new : 2 ≤ cn z m ∨ (1 ≤ cn z m ∧
      Pd d D P lam (Function.update X m x) (m + 1) (ka act T t) (kr (ext d D P lam r T) t z)
        (t + 1) m) := by
    by_cases htwo : ∃ i i', i ≠ i' ∧ z i = .inr m ∧ z i' = .inr m
    · obtain ⟨i, i', h3, h4, h5⟩ := htwo
      exact .inl (cn_two h3 h4 h5)
    refine .inr ⟨cn_one (kill β hβ), ?_⟩
    obtain ⟨α, c, hα, hα'⟩ : ∃ i c, At (ext d D P lam r T t) i x ∧
        At (ext d D P lam r T (t + 1)) i (c :: x) := by
      rcases hev with h | ⟨i, i', h3, h4, h5⟩
      · exact h
      · exact absurd ⟨i, i', h3, kill i h4, kill i' h5⟩ htwo
    have em : Function.update X m x m = x := Function.update_self ..
    have ec : Function.update (Function.update X m x) m (c :: Function.update X m x m) =
        Function.update X m (c :: x) := by
      rw [em, Function.update_idem]
    have hyu : ¬ Vs r T (c :: x) := fun h => hx (closed h (List.suffix_cons _ _))
    have hyv : Val d D (c :: x) := hrun.val st.r0 hl hD0 (t + 1) le_rfl α _ hα'
    have hyX : ∀ j < m, ¬ X j <:+ c :: x := by
      intro j hj h
      rcases List.suffix_cons_iff.1 h with h | h
      · exact hn ⟨α, j, hj, h ▸ hα'⟩
      · exact hxX j hj h
    have hyl : (c :: x).length < D := by
      simp only [List.length_cons]
      omega
    have w' : Wd d D lam (Function.update X m (c :: x)) (m + 1) :=
      st.wd.add hm (st.lab hm _ hyv hyl hyu hyX) (by simp) hyv hyl hyX
        (fun j hj h => hXx j hj ((List.suffix_cons _ _).trans h))
        fun j hj h => hXx j hj ((suf (h.symm : x = (X j).tail)).trans (List.tail_suffix _))
    refine ⟨c, ec ▸ w', ?_⟩
    rw [ec]
    refine rz_kill hTt (st.rz.add hl hD0 hinj w'.inj hyu) (fun s hs hst => gd_of_cl ?_) ?_
    · intro i j hj h
      by_cases hjm : j = m
      · subst hjm
        rw [Function.update_self] at h
        have := congrArg List.length (hund s hs hst.le i _ h (List.suffix_cons _ _))
        simp at this
      · rw [Function.update_of_ne hjm] at h
        exact hcl s hs hst.le i _ h j (by omega) (List.suffix_refl _)
    · rw [hz]
      refine rd_new (α := α) hl hD0 hinj wX.inj w'.inj
        (fun j hj h => hxX j hj (suf h)) hα ?_ ?_ ?_
      · rw [← ext_succ hTt]
        exact hα'
      · intro i a ha hxa
        by_contra hne
        obtain rfl := hund t hTt le_rfl i a ha hxa
        exact htwo ⟨i, α, hne, kill i ha, kill α hα⟩
      · intro i hne h
        exact htwo ⟨i, α, hne, kill' i h, kill α hα⟩
  -- new labels for the unvisited addresses
  classical
  let lam' : List ℕ → ℕ := fun a =>
    if Vs (kr (ext d D P lam r T) t z) (t + 1) a ∨ ∃ j < m + 1, Function.update X m x j <:+ a then lam a
    else (m + 1) % d
  have l1 : ∀ s ≤ t + 1, ∀ i a, At (kr (ext d D P lam r T) t z s) i a → lam' a = lam a :=
    fun s hs i a h => ite_eq_left (.inl ⟨s, hs, i, h⟩)
  have l2 : ∀ j < m + 1, ∀ a, Function.update X m x j <:+ a → lam' a = lam a :=
    fun j hj a h => ite_eq_left (.inr ⟨j, hj, h⟩)
  have l3 : ∀ a, lam' a < d := by
    intro a
    simp only [lam']
    split_ifs
    · exact hl a
    · exact Nat.mod_lt _ (by omega)
  have cnt : ∀ j, 1 ≤ j → j < m + 1 → 2 ≤ cn z j ∨ (1 ≤ cn z j ∧
      Pd d D P lam' (Function.update X m x) (m + 1) (ka act T t) (kr (ext d D P lam r T) t z)
        (t + 1) j) := by
    intro j hj1 hj
    have h3 : 2 ≤ cn z j ∨ (1 ≤ cn z j ∧
        Pd d D P lam (Function.update X m x) (m + 1) (ka act T t) (kr (ext d D P lam r T) t z)
          (t + 1) j) := by
      by_cases hjm : j = m
      · subst hjm
        exact new
      · exact old j hj1 (by omega)
    refine h3.imp_right fun ⟨h4, c, w, hr⟩ => ⟨h4, c, w.relabel l3 fun i hi => ?_, hr.relabel l1⟩
    by_cases hij : i = j
    · subst hij
      refine l2 i hi _ ?_
      rw [Function.update_self]
      exact List.suffix_cons _ _
    · refine l2 i hi _ ?_
      rw [Function.update_of_ne hij]
  refine ⟨lam', Function.update X m x, ka act T t, kr (ext d D P lam r T) t z,
    ⟨wX.relabel l3 fun j hj => l2 j hj _ (List.suffix_refl _), ?_, ?_, rX.relabel l1, ?_, ?_, ?_, ?_, ?_⟩,
    ?_⟩
  · rw [Function.update_of_ne (by omega)]
    exact st.x0
  · rw [kr, ite_eq_left (Nat.zero_le _)]
    exact st.r0
  · rw [kr_last, hz]
    refine cl_kill hl hD0 fun i a ha j hj h => ?_
    by_cases hjm : j = m
    · subst hjm
      rw [Function.update_self] at h ⊢
      exact hund t hTt le_rfl i a ha h
    · rw [Function.update_of_ne hjm] at h
      exact absurd h (hclt i a ha j (by omega))
  · intro j hj1 hj
    by_cases hjm : j = m
    · subst hjm
      rw [Function.update_self]
      refine ⟨t, by omega, β, ?_⟩
      rw [kr, ite_eq_left le_rfl]
      exact hβ
    · rw [Function.update_of_ne hjm]
      exact vs_kr hTt (st.vis j hj1 (by omega))
  · intro hmd a _ _ h5 h6
    refine (ite_eq_right ?_).trans (Nat.mod_eq_of_lt hmd)
    rintro (h | ⟨j, hj, h⟩)
    · exact h5 h
    · exact h6 j hj h
  · intro _ a ha
    rw [hz] at ha
    have := dep_next st hD0 hm hTt h2 ha
    rw [kr_last]
    omega
  · rw [kr_last]
    exact cnt
  · rw [kr_last]
    exact hdd

/-- The start of the construction: the edge `0` of the hole is next to the home. -/
theorem st_zero (hd : 2 ≤ d) (hD : 2 ≤ D) : St d D P (fun a => if a = [0] then 0 else 1)
    (fun _ => [0]) 1 (fun _ => false) (fun _ => ini P k) 0 := by
  have hv : ∀ {a}, Vs (fun _ => ini P k) 0 a → a = [] := by
    rintro a ⟨s, -, i, h⟩
    exact at_ini h
  refine ⟨⟨le_rfl, by omega, fun a => ?_, fun j hj => ?_, fun _ _ => by simp, fun _ _ => ?_, fun _ _ => ?_,
    fun i hi j hj _ => by omega, fun i hi j hj _ => by omega⟩,
    rfl, rfl, fun s hs => by omega, ?_, fun j h h' => by omega, ?_, ?_,
    fun j h h' => by omega⟩
  · show (if a = [0] then 0 else 1) < d
    split_ifs <;> omega
  · show (if [0] = [0] then 0 else 1) = j
    rw [ite_eq_left rfl]
    omega
  · exact ⟨trivial, by omega, fun _ => rfl, by simp only [List.length_nil]; omega⟩
  · show 1 < D
    omega
  · intro i a ha j _ h
    rw [at_ini ha] at h
    exact absurd (List.suffix_nil.1 h) (by simp)
  · intro _ a _ _ _ h
    exact ite_eq_right fun h' => h 0 (by omega) (suf h'.symm)
  · intro _ a ha
    rw [hv ha]
    exact Nat.zero_le _

/-- **At most `2 d - 2` agents do not explore every world** ([Bhattacharya2025Perpetual] Thm 10
p. 10). -/
theorem not_explores (hd : 2 ≤ d) (hk : k ≤ 2 * d - 2) (hD : 3 * k + 4 ≤ D) : ¬ Explores d D P k := by
  intro hE
  have all : ∀ n, ∃ lam X m act, ∃ r : ℕ → Cf k, ∃ T, St d D P lam X m act r T ∧ n ≤ dd (r T) := by
    intro n
    induction n with
    | zero => exact ⟨_, _, _, _, _, _, st_zero hd (by omega), Nat.zero_le _⟩
    | succ n ih =>
      obtain ⟨lam, X, m, act, r, T, st, hn⟩ := ih
      classical
      have hex := event st hD hk hE
      have h1 := Nat.find_spec hex
      have h2 : ∀ s, T ≤ s → s < Nat.find hex → ¬ (E1 X m (ext d D P lam r T) s ∨
          E2 d X m r T (ext d D P lam r T) s) := fun s hs hst h => Nat.find_min hex hst ⟨hs, h⟩
      by_cases he : E1 X m (ext d D P lam r T) (Nat.find hex)
      · obtain ⟨act', r', st', h3⟩ := step_enter st (by omega) h1.1
          (fun s hs hst h => h2 s hs hst (.inl h)) (fun s hs hst h => h2 s hs hst (.inr h)) he
        exact ⟨_, _, _, _, _, _, st', by omega⟩
      · obtain ⟨lam', X', act', r', st', h3⟩ := step_new st hD h1.1
          (fun s hs hst h => h2 s hs hst (.inl h)) (fun s hs hst h => h2 s hs hst (.inr h)) he
          (h1.2.resolve_left he)
        exact ⟨_, _, _, _, _, _, st', by omega⟩
  obtain ⟨lam, X, m, act, r, T, -, h⟩ := all (k + 1)
  have := dd_le (r T)
  omega

end Adversary

/-! ## Part 3: the graph of a world -/

/-- The nodes: the addresses, the hole, and leaves that fill the ports of the hole. -/
inductive Nd where
  | t (a : List ℕ)
  | hole
  | lf (j : ℕ)
  deriving DecidableEq

section Graph

variable {d D : ℕ} {lam : List ℕ → ℕ} {X : ℕ → List ℕ} {m : ℕ}

/-- The nodes of the graph: the subtrees at the edges of the hole are cut off. -/
def In (d D : ℕ) (X : ℕ → List ℕ) (m : ℕ) : Nd → Prop
  | .t a => Val d D a ∧ ∀ j < m, ¬ X j <:+ a
  | .hole => True
  | .lf j => m ≤ j ∧ j < d

/-- The hole node `.hole` is always a node of the graph: `In d D X m .hole` holds unconditionally,
since the `.hole` case of `In` is `True` (no validity or non-suffix condition applies to it). -/
theorem in_hole : In d D X m .hole := trivial

/-- The degrees. -/
def deg (d D : ℕ) : Nd → ℕ
  | .t a => dg d D a
  | .hole => d
  | .lf _ => 1

open Classical in
/-- The node at an address. -/
noncomputable def emb (X : ℕ → List ℕ) (m : ℕ) (a : List ℕ) : Nd :=
  if ∃ j, j < m ∧ X j = a then .hole else .t a

/-- The neighbour through a port. -/
noncomputable def nb (D : ℕ) (lam : List ℕ → ℕ) (X : ℕ → List ℕ) (m : ℕ) : Nd → ℕ → Nd
  | .t a, p => emb X m (nbD a (tw D lam a p))
  | .hole, p => if p < m then .t (X p).tail else .lf p
  | .lf _, _ => .hole

/-- The port at the other end. -/
def rv (D : ℕ) (lam : List ℕ → ℕ) (X : ℕ → List ℕ) (m : ℕ) : Nd → ℕ → ℕ
  | .t a, p => tw D lam (nbD a (tw D lam a p)) (rvD a (tw D lam a p))
  | .hole, p => if p < m then tw D lam (X p).tail (X p).headI else 0
  | .lf j, _ => j

/-- An edge address of the hole embeds to the hole node: if `hj : j < m`, then `emb X m (X j) = .hole`,
because `j` itself witnesses `∃ j, j < m ∧ X j = X j`, the condition for the `.hole` case of `emb`. -/
theorem emb_hole {j : ℕ} (hj : j < m) : emb X m (X j) = .hole := by
  unfold emb
  exact ite_eq_left ⟨j, hj, rfl⟩

/-- An address that is no edge of the hole embeds to the tree node at that address: if `h` says
`X j ≠ a` for every `j < m`, then `emb X m a = .t a`, the `else` branch of `emb`. -/
theorem emb_t {a : List ℕ} (h : ∀ j < m, X j ≠ a) : emb X m a = .t a := by
  unfold emb
  rw [ite_eq_right]
  rintro ⟨j, hj, h'⟩
  exact h j hj h'

/-- The `.t` case of `emb` records the address itself: if `h : emb X m a = .t b`, then `a = b`.
In particular the `.t` branch was taken, so `a` is no edge of the hole. -/
theorem emb_eq_t {a b : List ℕ} (h : emb X m a = .t b) : a = b := by
  unfold emb at h
  split_ifs at h
  simpa using h

/-- The hole case of `emb` comes from an edge: if `h : emb X m a = .hole`, then there is an index
`j < m` with `X j = a` -- exactly the condition for the `.hole` branch of `emb`. -/
theorem emb_eq_hole {a : List ℕ} (h : emb X m a = .hole) : ∃ j < m, X j = a := by
  unfold emb at h
  split_ifs at h with h'
  exact h'

/-- `tw D lam a` is an involution: `tw D lam a (tw D lam a p) = p` for every address `a` and port
`p`. This is `Equiv.swap_apply_self` for the transposition `Equiv.swap 0 (lb D lam a)` defining `tw`;
no hypothesis on `a`, `p`, `lam` or `D` is needed. -/
theorem tw_tw (a : List ℕ) (p : ℕ) : tw D lam a (tw D lam a p) = p := Equiv.swap_apply_self _ _ _

/-- `tw D lam a` sends port `0` to the parent port `lb D lam a`: `tw D lam a 0 = lb D lam a`
for every address `a`. This is `Equiv.swap_apply_left` for the transposition
`Equiv.swap 0 (lb D lam a)` defining `tw`. -/
theorem tw_zero (a : List ℕ) : tw D lam a 0 = lb D lam a := Equiv.swap_apply_left _ _

/-- The degree `dg d D a` is positive: if `hd : 0 < d`, then `0 < dg d D a` for every address `a`,
since `dg d D a` is `d` when `a.length < D` and `1` otherwise. -/
theorem dg_pos (hd : 0 < d) (a : List ℕ) : 0 < dg d D a := by
  unfold dg
  split_ifs <;> omega

/-- Below depth `D` the degree is `d`: if `h : a.length < D`, then `dg d D a = d`, the
`then` branch of the definition of `dg`. -/
theorem dg_of_lt {a : List ℕ} (h : a.length < D) : dg d D a = d := ite_eq_left h

/-- The parent of an address. -/
theorem val_tail {a : List ℕ} (h : Val d D a) (h0 : a ≠ []) :
    Val d D a.tail ∧ a.headI < d ∧ a.tail.length < D ∧ nbD a.tail a.headI = a := by
  cases a with
  | nil => exact absurd rfl h0
  | cons c a =>
    refine ⟨h.1, h.2.1, h.2.2.2, ?_⟩
    show (if c = 0 ∧ a ≠ [] then a.tail else c :: a) = c :: a
    exact ite_eq_right fun h' => h'.2 (h.2.2.1 h'.1)

theorem nbD_up {a : List ℕ} (h0 : a ≠ []) : nbD a 0 = a.tail := ite_eq_left ⟨rfl, h0⟩

theorem rvD_up {a : List ℕ} (h0 : a ≠ []) : rvD a 0 = a.headI := ite_eq_left ⟨rfl, h0⟩

/-- The two kinds of ports of an address. -/
theorem dir_cases (hD : 0 < D) {a : List ℕ} {c : ℕ} (hc : c < dg d D a) (ha : Val d D a) :
    (c = 0 ∧ a ≠ []) ∨
      (nbD a c = c :: a ∧ rvD a c = 0 ∧ a.length < D ∧ Val d D (c :: a)) := by
  by_cases h : c = 0 ∧ a ≠ []
  · exact .inl h
  · have h1 : a.length < D := by
      by_contra h1
      refine h ⟨?_, fun h2 => h1 (by rw [h2]; exact hD)⟩
      unfold dg at hc
      rw [ite_eq_right h1] at hc
      omega
    rw [dg_of_lt h1] at hc
    refine .inr ⟨ite_eq_right h, ite_eq_right h, h1, ha, hc, fun h2 => ?_, h1⟩
    by_contra h3
    exact h ⟨h2, h3⟩

theorem nbD_zero_cons (c : ℕ) (a : List ℕ) : nbD (c :: a) 0 = a := nbD_up (by simp)

theorem in_tail (w : Wd d D lam X m) {j : ℕ} (hj : j < m) : In d D X m (.t (X j).tail) := by
  refine ⟨(val_tail (w.val j hj) (w.ne j hj)).1, fun i hi h => ?_⟩
  obtain rfl := w.anti i hi j hj (h.trans (List.tail_suffix _))
  have := h.length_le
  rw [List.length_tail] at this
  have := List.length_pos_iff.2 (w.ne i hi)
  omega

theorem in_up {a : List ℕ} (h : In d D X m (.t a)) (h0 : a ≠ []) : In d D X m (.t a.tail) :=
  ⟨(val_tail h.1 h0).1, fun j hj h' => h.2 j hj (h'.trans (List.tail_suffix a))⟩

theorem emb_of_in {a : List ℕ} (h : In d D X m (.t a)) : emb X m a = .t a :=
  emb_t fun j hj h' => h.2 j hj (suf h')

/-- An edge fits together at both ends. -/
theorem nb_spec (w : Wd d D lam X m) (hD : 0 < D) (x : Nd) (hx : In d D X m x) (p : ℕ)
    (hp : p < deg d D x) :
    In d D X m (nb D lam X m x p) ∧ rv D lam X m x p < deg d D (nb D lam X m x p) ∧
      nb D lam X m (nb D lam X m x p) (rv D lam X m x p) = x := by
  have hd : 0 < d := lt_of_lt_of_le w.pos w.le
  cases x with
  | t a =>
    have hc := tw_lt w.lt (show p < dg d D a from hp)
    simp only [nb, rv]
    generalize tw D lam a p = c at hc ⊢
    rcases dir_cases hD hc hx.1 with ⟨rfl, h0⟩ | ⟨e1, e2, h1, h2⟩
    · obtain ⟨-, h2, h3, h4⟩ := val_tail hx.1 h0
      have h5 := in_up hx h0
      rw [nbD_up h0, rvD_up h0, emb_of_in h5]
      refine ⟨h5, tw_lt w.lt (by rwa [dg_of_lt h3]), ?_⟩
      simp only
      rw [tw_tw, h4, emb_of_in hx]
    · rw [e1, e2]
      by_cases hj : ∃ j < m, X j = c :: a
      · obtain ⟨j, hj, h⟩ := hj
        have h3 : tw D lam (c :: a) 0 = j := by
          rw [tw_zero, ← h, lb, ite_eq_left (w.len j hj), w.lab j hj]
        rw [h3, ← h, emb_hole hj]
        refine ⟨trivial, lt_of_lt_of_le hj w.le, ?_⟩
        simp only [ite_eq_left hj, h, List.tail_cons]
      · have h3 : In d D X m (.t (c :: a)) := by
          refine ⟨h2, fun j hj' h => ?_⟩
          rcases List.suffix_cons_iff.1 h with h | h
          · exact hj ⟨j, hj', h⟩
          · exact hx.2 j hj' h
        rw [emb_of_in h3]
        refine ⟨h3, tw_lt w.lt (dg_pos hd _), ?_⟩
        simp only
        rw [tw_tw, nbD_zero_cons, emb_of_in hx]
  | hole =>
    simp only [nb, rv]
    split_ifs with hpm
    · obtain ⟨-, h2, h3, h4⟩ := val_tail (w.val p hpm) (w.ne p hpm)
      refine ⟨in_tail w hpm, tw_lt w.lt (by rwa [dg_of_lt h3]), ?_⟩
      simp only
      rw [tw_tw, h4, emb_hole hpm]
    · exact ⟨⟨by omega, hp⟩, Nat.one_pos, rfl⟩
  | lf j =>
    refine ⟨trivial, hx.2, ?_⟩
    simp only [nb, rv]
    exact ite_eq_right (by have := hx.1; omega)

theorem nb_ne (w : Wd d D lam X m) (hD : 0 < D) (x : Nd) (hx : In d D X m x) (p : ℕ)
    (hp : p < deg d D x) : nb D lam X m x p ≠ x := by
  cases x with
  | t a =>
    intro h
    have h := congrArg List.length (emb_eq_t h)
    rcases dir_cases hD (tw_lt w.lt (show p < dg d D a from hp)) hx.1 with ⟨e, h0⟩ | ⟨e1, -⟩
    · rw [e, nbD_up h0, List.length_tail] at h
      have := List.length_pos_iff.2 h0
      omega
    · rw [e1] at h
      simp at h
  | hole =>
    simp only [nb]
    split_ifs <;> simp
  | lf j => simp [nb]

theorem nb_inj (w : Wd d D lam X m) (hD : 0 < D) (x : Nd) (hx : In d D X m x) (p q : ℕ)
    (hp : p < deg d D x) (hq : q < deg d D x) (h : nb D lam X m x p = nb D lam X m x q) : p = q := by
  cases x with
  | t a =>
    have hc := tw_lt w.lt (show p < dg d D a from hp)
    have hc' := tw_lt w.lt (show q < dg d D a from hq)
    suffices tw D lam a p = tw D lam a q by rw [← tw_tw (D := D) (lam := lam) a p, this, tw_tw]
    simp only [nb] at h
    generalize tw D lam a p = c at hc h ⊢
    generalize tw D lam a q = c' at hc' h ⊢
    have h2 : nbD a c = nbD a c' ∨ ∃ j < m, ∃ j' < m, X j = nbD a c ∧ X j' = nbD a c' := by
      cases he : emb X m (nbD a c) with
      | t b =>
        rw [he] at h
        exact .inl ((emb_eq_t he).trans (emb_eq_t h.symm).symm)
      | hole =>
        rw [he] at h
        obtain ⟨j, hj, h3⟩ := emb_eq_hole he
        obtain ⟨j', hj', h4⟩ := emb_eq_hole h.symm
        exact .inr ⟨j, hj, j', hj', h3, h4⟩
      | lf j =>
        unfold emb at he
        split_ifs at he
    have up : ∀ j < m, X j ≠ a.tail := fun j hj h => hx.2 j hj ((suf h).trans (List.tail_suffix a))
    have len : ∀ c : ℕ, a.tail ≠ c :: a := by
      intro c h
      have := congrArg List.length h
      rw [List.length_tail, List.length_cons] at this
      omega
    rcases dir_cases hD hc hx.1 with ⟨rfl, h0⟩ | ⟨e1, -⟩ <;>
      rcases dir_cases hD hc' hx.1 with ⟨rfl, h0'⟩ | ⟨e1', -⟩
    · rfl
    · rw [nbD_up h0, e1'] at h2
      rcases h2 with h2 | ⟨j, hj, -, -, h3, -⟩
      · exact absurd h2 (len _)
      · exact absurd h3 (up j hj)
    · rw [nbD_up h0', e1] at h2
      rcases h2 with h2 | ⟨-, -, j, hj, -, h3⟩
      · exact absurd h2.symm (len _)
      · exact absurd h3 (up j hj)
    · rw [e1, e1'] at h2
      rcases h2 with h2 | ⟨j, hj, j', hj', h3, h4⟩
      · simpa using h2
      · obtain rfl := w.sib j hj j' hj' (by rw [h3, h4]; rfl)
        rw [h3] at h4
        simpa using h4
  | hole =>
    simp only [nb] at h
    split_ifs at h with h1 h2 h2
    · exact w.sib p h1 q h2 (by simpa using h)
    · simpa using h
  | lf j =>
    have hp : p < 1 := hp
    have hq : q < 1 := hq
    omega

theorem deg_le (hd : 0 < d) (x : Nd) : deg d D x ≤ d := by
  cases x with
  | t a =>
    show dg d D a ≤ d
    unfold dg
    split_ifs <;> omega
  | hole => exact le_rfl
  | lf j => exact hd

theorem val_finite (d D : ℕ) : {a | Val d D a}.Finite := by
  refine ((List.finite_length_le (Fin d) D).image (List.map Fin.val)).subset ?_
  intro a ha
  induction a with
  | nil => exact ⟨[], Nat.zero_le _, rfl⟩
  | cons c a ih =>
    obtain ⟨h1, h2, -, h3⟩ := ha
    obtain ⟨l, -, h5⟩ := ih h1
    refine ⟨⟨c, h2⟩ :: l, ?_, by simp [h5]⟩
    have h6 := congrArg List.length h5
    rw [List.length_map] at h6
    show l.length + 1 ≤ D
    omega

theorem in_finite (d D : ℕ) (X : ℕ → List ℕ) (m : ℕ) : Finite {x // In d D X m x} := by
  refine Set.Finite.to_subtype (((val_finite d D).image Nd.t).union
    ((Set.finite_singleton Nd.hole).union ((Set.finite_Iio d).image Nd.lf)) |>.subset ?_)
  intro x hx
  cases x with
  | t a => exact .inl ⟨a, hx.1, rfl⟩
  | hole => exact .inr (.inl rfl)
  | lf j => exact .inr (.inr ⟨j, hx.2, rfl⟩)

/-- The numbers of the nodes. -/
noncomputable def nu (d D : ℕ) (X : ℕ → List ℕ) (m : ℕ) :
    {x // In d D X m x} ≃ Fin (Nat.card {x // In d D X m x}) :=
  haveI := in_finite d D X m
  Finite.equivFin _

/-- The node with a number. -/
noncomputable def dec (x : Fin (Nat.card {x // In d D X m x})) : Nd := ((nu d D X m).symm x).1

theorem dec_in (x : Fin (Nat.card {x // In d D X m x})) : In d D X m (dec x) :=
  ((nu d D X m).symm x).2

theorem dec_nu (x : Nd) (hx : In d D X m x) : dec (nu d D X m ⟨x, hx⟩) = x := by
  simp only [dec, Equiv.symm_apply_apply]

theorem dec_inj {x y : Fin (Nat.card {x // In d D X m x})} (h : dec x = dec y) : x = y :=
  (nu d D X m).symm.injective (Subtype.ext h)

/-- **The graph of a world.** -/
noncomputable def gr (w : Wd d D lam X m) (hD : 0 < D) :
    PortGraph (Fin (Nat.card {x // In d D X m x})) d where
  degree x := deg d D (dec x)
  degree_le x := deg_le (lt_of_lt_of_le w.pos w.le) _
  nbr x p := if h : p.val < deg d D (dec x) then
    nu d D X m ⟨nb D lam X m (dec x) p.val, (nb_spec w hD _ (dec_in x) _ h).1⟩ else x
  nbr_inj x p q hp hq hpq h := by
    rw [dite_eq_left hp, dite_eq_left hq] at h
    have h := congrArg Subtype.val ((nu d D X m).injective h)
    exact hpq (Fin.ext (nb_inj w hD _ (dec_in x) _ _ hp hq h))
  rev x p := if h : p.val < deg d D (dec x) then
    ⟨rv D lam X m (dec x) p.val, lt_of_lt_of_le (nb_spec w hD _ (dec_in x) _ h).2.1
      (deg_le (lt_of_lt_of_le w.pos w.le) _)⟩ else p
  rev_valid x p hp := by
    rw [dite_eq_left hp, dite_eq_left hp, dec_nu]
    exact (nb_spec w hD _ (dec_in x) _ hp).2.1
  rev_spec x p hp := by
    apply dec_inj
    have h1 := (nb_spec w hD _ (dec_in x) _ hp).2
    rw [dite_eq_left hp, dite_eq_left hp, dite_eq_left (by rw [dec_nu]; exact h1.1), dec_nu, dec_nu]
    exact h1.2

theorem moveTo_gr (w : Wd d D lam X m) (hD : 0 < D) (x : Fin (Nat.card {x // In d D X m x}))
    (e : Option ℕ) (p : ℕ) :
    (p < deg d D (dec x) → dec (moveTo (gr w hD) x e (some p)).1 = nb D lam X m (dec x) p ∧
      (moveTo (gr w hD) x e (some p)).2 = some (rv D lam X m (dec x) p)) ∧
    (¬ p < deg d D (dec x) → moveTo (gr w hD) x e (some p) = (x, e)) := by
  constructor
  · intro hp
    have hp' : p < (gr w hD).degree x := hp
    simp only [moveTo, dite_eq_left hp']
    constructor
    · simp only [gr, dite_eq_left hp, dec_nu]
    · simp only [gr, dite_eq_left hp]
  · intro hp
    have hp' : ¬ p < (gr w hD).degree x := hp
    simp only [moveTo, dite_eq_right hp']

theorem adj_gr (w : Wd d D lam X m) (hD : 0 < D) {x y : Nd} (hx : In d D X m x) (hy : In d D X m y)
    {p : ℕ} (hp : p < deg d D x) (h : nb D lam X m x p = y) :
    Papers.BlackHoleModel.Adj (gr w hD) (nu d D X m ⟨x, hx⟩) (nu d D X m ⟨y, hy⟩) := by
  have hp' : p < deg d D (dec (nu d D X m ⟨x, hx⟩)) := by rwa [dec_nu]
  refine ⟨⟨p, lt_of_lt_of_le hp (deg_le (lt_of_lt_of_le w.pos w.le) x)⟩, hp', ?_⟩
  apply dec_inj
  show dec (dite _ _ _) = _
  rw [dite_eq_left hp', dec_nu, dec_nu, dec_nu, h]

theorem noLoops (w : Wd d D lam X m) (hD : 0 < D) : Papers.BlackHoleModel.NoLoops (gr w hD) := by
  intro x p hp h
  have hp : p.val < deg d D (dec x) := hp
  have h := congrArg dec h
  simp only [gr, dite_eq_left hp, dec_nu] at h
  exact nb_ne w hD _ (dec_in x) _ hp h

theorem in_nil (w : Wd d D lam X m) : In d D X m (.t []) :=
  ⟨trivial, fun j hj h => w.ne j hj (List.suffix_nil.1 h)⟩

/-- Without the hole, all addresses are reached from the home. -/
theorem reach_t (w : Wd d D lam X m) (hD : 0 < D) : ∀ (a : List ℕ) (ha : In d D X m (.t a)),
    Reach (gr w hD) (nu d D X m ⟨.hole, in_hole⟩) (nu d D X m ⟨.t [], in_nil w⟩) (nu d D X m ⟨.t a, ha⟩)
  | [], _ => .refl
  | c :: a, ha => by
    have h0 : c :: a ≠ [] := by simp
    have h1 : In d D X m (.t a) := in_up ha h0
    have ne : ∀ (b : List ℕ) (hb : In d D X m (.t b)),
        nu d D X m ⟨.t b, hb⟩ ≠ nu d D X m ⟨.hole, in_hole⟩ := by
      intro b hb h
      have := congrArg Subtype.val ((nu d D X m).injective h)
      cases this
    refine (reach_t w hD a h1).tail ⟨ne _ _, ne _ _, adj_symm (adj_gr w hD ha h1
      (p := tw D lam (c :: a) 0) (tw_lt w.lt (dg_pos (lt_of_lt_of_le w.pos w.le) _)) ?_)⟩
    simp only [nb]
    rw [tw_tw, nbD_zero_cons, emb_of_in h1]

theorem connected (w : Wd d D lam X m) (hD : 0 < D) : PConnected (gr w hD) := by
  have weak : ∀ {x y}, Reach (gr w hD) (nu d D X m ⟨.hole, in_hole⟩) x y →
      Relation.ReflTransGen (Papers.BlackHoleModel.Adj (gr w hD)) x y := by
    intro x y h
    induction h with
    | refl => exact .refl
    | tail _ h ih => exact ih.tail h.2.2
  have hh : Relation.ReflTransGen (Papers.BlackHoleModel.Adj (gr w hD))
      (nu d D X m ⟨.t [], in_nil w⟩) (nu d D X m ⟨.hole, in_hole⟩) :=
    (weak (reach_t w hD _ (in_tail w w.pos))).tail (adj_symm (adj_gr w hD in_hole (in_tail w w.pos)
      (p := 0) (lt_of_lt_of_le w.pos w.le) (ite_eq_left w.pos)))
  have all : ∀ (x : Nd) (hx : In d D X m x), Relation.ReflTransGen (Papers.BlackHoleModel.Adj (gr w hD))
      (nu d D X m ⟨.t [], in_nil w⟩) (nu d D X m ⟨x, hx⟩) := by
    intro x hx
    cases x with
    | t a => exact weak (reach_t w hD a hx)
    | hole => exact hh
    | lf j => exact hh.tail (adj_symm (adj_gr w hD hx in_hole (p := 0) Nat.one_pos rfl))
  have symm : ∀ {x y}, Relation.ReflTransGen (Papers.BlackHoleModel.Adj (gr w hD)) x y →
      Relation.ReflTransGen (Papers.BlackHoleModel.Adj (gr w hD)) y x := by
    intro x y h
    induction h with
    | refl => exact .refl
    | tail _ h ih => exact ih.head (adj_symm h)
  intro x y
  have h1 := all (dec x) (dec_in x)
  have h2 := all (dec y) (dec_in y)
  have e : ∀ x : Fin (Nat.card {x // In d D X m x}), nu d D X m ⟨dec x, dec_in x⟩ = x :=
    fun x => dec_inj (dec_nu _ _)
  rw [e] at h1 h2
  exact (symm h1).trans h2

end Graph

/-! ## Part 4: the run on the graph is the run on the tree -/

section Bridge

variable {d D : ℕ} {lam : List ℕ → ℕ} {X : ℕ → List ℕ} {m k : ℕ}

/-- The instance: `k` agents at the home. -/
noncomputable def inst (w : Wd d D lam X m) (hD : 0 < D) (k : ℕ) : GHInst where
  n := Nat.card {x // In d D X m x}
  D := d
  G := gr w hD
  noLoops := noLoops w hD
  connected := connected w hD
  h := nu d D X m ⟨.t [], in_nil w⟩
  g := nu d D X m ⟨.hole, in_hole⟩
  hole_ne_home h := by
    have := congrArg Subtype.val ((nu d D X m).injective h)
    cases this
  k := k
  f := 0
  start _ := nu d D X m ⟨.t [], in_nil w⟩
  start_safe _ h := by
    have := congrArg Subtype.val ((nu d D X m).injective h)
    cases this

/-- The environment: face-to-face communication, honest agents, a gray hole. -/
noncomputable def En (w : Wd d D lam X m) (hD : 0 < D) (k : ℕ) (P : Proto) (ha : HoleAdv) :
    Env (Nat.card {x // In d D X m x}) d k :=
  ⟨gr w hD, nu d D X m ⟨.hole, in_hole⟩, .byzantine, .none, P, ∅, advIdle, ha⟩

/-- The configuration of the graph and the agents on the tree agree. -/
structure Rel (d D : ℕ) (X : ℕ → List ℕ) (m : ℕ) (c : Config (Nat.card {x // In d D X m x}) k)
    (σ : Cf k) : Prop where
  live : ∀ i a e s, σ i = .inl (a, e, s) → c.alive i = true ∧ dec (c.pos i) = emb X m a ∧
    c.entry i = e ∧ c.state i = s ∧ Val d D a ∧ ∀ j < m, X j <:+ a → X j = a
  dead : ∀ i j, σ i = .inr j → c.alive i = false
  carry : ∀ i, c.carry i = 0

variable {P : Proto} {ha : HoleAdv} {w : Wd d D lam X m} {hD : 0 < D} {t : ℕ}
  {c : Config (Nat.card {x // In d D X m x}) k} {σ : Cf k}

theorem pos_hole (x : Fin (Nat.card {x // In d D X m x})) :
    x = nu d D X m ⟨.hole, in_hole⟩ ↔ dec x = .hole :=
  ⟨fun h => by rw [h, dec_nu], fun h => dec_inj (by rw [h, dec_nu])⟩

theorem decide_hole (x : Fin (Nat.card {x // In d D X m x})) :
    decide (x ≠ nu d D X m ⟨.hole, in_hole⟩) = decide (dec x ≠ .hole) :=
  decide_eq_decide.2 (not_congr (pos_hole x))

theorem kl_iff (b : Bool) (a : List ℕ) :
    kl X m b a = none ↔ b = false ∨ emb X m a ≠ .hole := by
  constructor
  · intro h
    cases b with
    | false => exact .inl rfl
    | true =>
      refine .inr fun h' => ?_
      obtain ⟨j, hj, h'⟩ := emb_eq_hole h'
      exact ne_of_kl h j hj h'
  · rintro (rfl | h)
    · rw [kl_false]
    · exact kl_none fun j hj h' => h (h' ▸ emb_hole hj)

theorem up_iff (hR : Rel d D X m c σ) {i : Fin k} {a : List ℕ} {e : Option ℕ} {s : ℕ}
    (h : σ i = .inl (a, e, s)) :
    (En w hD k P ha).up t c i = true ↔ kl X m (ha.act t) a = none := by
  obtain ⟨h1, h2, -⟩ := hR.live i a e s h
  have h3 : i ∉ (En w hD k P ha).B := Finset.notMem_empty i
  have h4 : (En w hD k P ha).active t = ha.act t := rfl
  have h5 : (En w hD k P ha).g = nu d D X m ⟨.hole, in_hole⟩ := rfl
  rw [kl_iff, Env.up, h1, h4, h5, decide_eq_false h3]
  simp only [Bool.true_and, Bool.false_or, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq]
  rw [Ne, pos_hole, h2]

theorem up_dead (hR : Rel d D X m c σ) {i : Fin k} {j : ℕ} (h : σ i = .inr j) :
    (En w hD k P ha).up t c i = false := by
  rw [Env.up, hR.dead i j h, Bool.false_and]

/-- Agents meet on the graph if and only if they meet on the tree. -/
theorem mates_eq (hR : Rel d D X m c σ) {σ' : Cf k} (hG : ha.act t = false → Gd X m σ σ') {i : Fin k}
    {a : List ℕ} {e : Option ℕ} {s : ℕ} (h : σ i = .inl (a, e, s))
    (hu : kl X m (ha.act t) a = none) : (En w hD k P ha).mates t c i = mtA P σ i a := by
  unfold Env.mates mtA
  refine List.filterMap_congr fun j _ => ?_
  cases hj : σ j with
  | inr l =>
    have h1 := up_dead (w := w) (hD := hD) (P := P) (ha := ha) (t := t) hR hj
    simp only [h1]
    exact ite_eq_right (by simp)
  | inl z =>
    obtain ⟨b, e', s'⟩ := z
    obtain ⟨-, h2, -, h4, -⟩ := hR.live j b e' s' hj
    obtain ⟨-, h2', -⟩ := hR.live i a e s h
    have h5 : ((En w hD k P ha).up t c j = true ∧ c.pos j = c.pos i) ↔ b = a := by
      rw [up_iff hR hj]
      constructor
      · rintro ⟨-, h6⟩
        have h7 : emb X m b = emb X m a := by rw [← h2, ← h2', h6]
        cases h8 : emb X m a with
        | t a' =>
          rw [h8] at h7
          rw [emb_eq_t h7, emb_eq_t h8]
        | hole =>
          rw [h8] at h7
          obtain ⟨l, hl, rfl⟩ := emb_eq_hole h7
          obtain ⟨l', hl', rfl⟩ := emb_eq_hole h8
          rcases (kl_iff _ _).1 hu with h9 | h9
          · rw [(hG h9).1 j i l l' hl hl' ⟨_, _, hj⟩ ⟨_, _, h⟩]
          · exact absurd h8 h9
        | lf l =>
          unfold emb at h8
          split_ifs at h8
      · rintro rfl
        exact ⟨hu, dec_inj (h2.trans h2'.symm)⟩
    have h6 : (En w hD k P ha).sayOf t c j i = some (P.say s') := by
      unfold Env.sayOf
      rw [ite_eq_right (show j ∉ (En w hD k P ha).B from Finset.notMem_empty j), h4]
      rfl
    simp only [h5, h6, Option.map_some]

theorem deg_emb (w : Wd d D lam X m) (a : List ℕ) : deg d D (emb X m a) = dg d D a := by
  by_cases h : ∃ j < m, X j = a
  · obtain ⟨j, hj, rfl⟩ := h
    rw [emb_hole hj, dg_of_lt (w.len j hj)]
    rfl
  · rw [emb_t fun j hj h' => h ⟨j, hj, h'⟩]
    rfl

theorem res_eq (hR : Rel d D X m c σ) {σ' : Cf k} (hG : ha.act t = false → Gd X m σ σ') {i : Fin k}
    {a : List ℕ} {e : Option ℕ} {s : ℕ} (h : σ i = .inl (a, e, s))
    (hu : kl X m (ha.act t) a = none) :
    (En w hD k P ha).res t c i = P.act s (vwA d D P σ i a e) := by
  obtain ⟨-, h2, h3, h4, -⟩ := hR.live i a e s h
  have h5 : (En w hD k P ha).view t c i = vwA d D P σ i a e := by
    have e1 : (En w hD k P ha).G.degree (c.pos i) = dg d D a := by
      show deg d D (dec (c.pos i)) = _
      rw [h2, deg_emb w]
    unfold Env.view vwA
    rw [mates_eq hR hG h hu, e1, h3, hR.carry i]
    rfl
  unfold Env.res
  rw [h5, h4]
  rfl

/-- The move on the graph is the move on the tree. -/
theorem dest_eq (hR : Rel d D X m c σ)
    (hG : ha.act t = false → Gd X m σ (rd d D P lam (kl X m (ha.act t)) σ)) {i : Fin k}
    {a : List ℕ} {e : Option ℕ} {s : ℕ} (h : σ i = .inl (a, e, s))
    (hu : kl X m (ha.act t) a = none) :
    dec ((En w hD k P ha).dest t c i).1 = emb X m (nxA d D P lam σ i a e s).1 ∧
      ((En w hD k P ha).dest t c i).2 = (nxA d D P lam σ i a e s).2.1 ∧
      ∀ j < m, X j <:+ (nxA d D P lam σ i a e s).1 → X j = (nxA d D P lam σ i a e s).1 := by
  obtain ⟨-, h2, h3, -, hv, h5⟩ := hR.live i a e s h
  have hdest : (En w hD k P ha).dest t c i =
      moveTo (gr w hD) (c.pos i) e (P.act s (vwA d D P σ i a e)).2.move := by
    unfold Env.dest
    rw [ite_eq_right (show i ∉ (En w hD k P ha).B from Finset.notMem_empty i), res_eq hR hG h hu, h3]
    rfl
  -- nobody goes on from the hole
  have deeper : ∀ j < m, ∀ c', a = X j → (nxA d D P lam σ i a e s).1 ≠ c' :: a := by
    intro j hj c' haj hc
    rcases (kl_iff _ _).1 hu with h6 | h6
    · refine (hG h6).2 i j c' hj ⟨e, s, haj ▸ h⟩ ?_
      rw [h6, kl_false, ← haj, ← hc]
      exact ⟨_, _, by simp only [rd, h, out]; rfl⟩
    · exact h6 (haj ▸ emb_hole hj)
  have hmv : Mv d D a (nxA d D P lam σ i a e s).1 := mvA_mv w.lt hD _ _ _
  have h7 : ∀ j < m, X j <:+ (nxA d D P lam σ i a e s).1 → X j = (nxA d D P lam σ i a e s).1 := by
    intro j hj hs
    by_cases h8 : X j <:+ a
    · have h9 := h5 j hj h8
      rcases hmv with h10 | h10 | ⟨c', h10, -⟩
      · rw [h10]
        exact h9
      · have h11 := hs.length_le
        have h12 := List.length_pos_iff.2 (w.ne j hj)
        rw [h10, h9, List.length_tail] at h11
        rw [h9] at h12
        omega
      · exact absurd h10 (deeper j hj c' h9.symm)
    · exact (hmv.enter h8 hs).symm
  refine ⟨?_, ?_, h7⟩ <;> rw [hdest] <;> simp only [nxA] at deeper ⊢ <;>
    cases hm : (P.act s (vwA d D P σ i a e)).2.move with
    | none => first | exact h2 | rfl
    | some p =>
      rw [hm] at deeper
      obtain ⟨g1, g2⟩ := moveTo_gr w hD (c.pos i) e p
      rw [h2, deg_emb w] at g1 g2
      by_cases hp : p < dg d D a
      · have key : nb D lam X m (emb X m a) p = emb X m (nbD a (tw D lam a p)) ∧
            rv D lam X m (emb X m a) p =
              tw D lam (nbD a (tw D lam a p)) (rvD a (tw D lam a p)) := by
          by_cases hj : ∃ j < m, X j = a
          · obtain ⟨j, hj, rfl⟩ := hj
            have hc := tw_lt w.lt hp
            rcases dir_cases hD hc hv with ⟨h8, h0⟩ | ⟨h8, -⟩
            · have hpj : p = j := by
                have h9 := tw_tw (D := D) (lam := lam) (X j) p
                rw [h8, tw_zero, lb, ite_eq_left (w.len j hj), w.lab j hj] at h9
                exact h9.symm
              subst hpj
              rw [h8, nbD_up h0, rvD_up h0, emb_hole hj, emb_of_in (in_tail w hj)]
              exact ⟨ite_eq_left hj, ite_eq_left hj⟩
            · refine absurd ?_ (deeper j hj (tw D lam (X j) p) rfl)
              simp only [mvA, ite_eq_left hp, h8]
          · rw [emb_t fun j hj' h' => hj ⟨j, hj', h'⟩]
            exact ⟨rfl, rfl⟩
        simp only [mvA, ite_eq_left hp]
        first
          | exact (g1 hp).1.trans key.1
          | exact (g1 hp).2.trans (congrArg some key.2)
      · rw [g2 hp]
        simp only [mvA, ite_eq_right hp]
        try exact h2

/-- **One round.** -/
theorem rel_round (hR : Rel d D X m c σ)
    (hG : ha.act t = false → Gd X m σ (rd d D P lam (kl X m (ha.act t)) σ)) :
    Rel d D X m ((En w hD k P ha).round t c) (rd d D P lam (kl X m (ha.act t)) σ) := by
  have hB : ∀ i, i ∉ (En w hD k P ha).B := fun i => Finset.notMem_empty i
  have hal : ∀ i, ((En w hD k P ha).round t c).alive i = ((En w hD k P ha).up t c i &&
      (decide (i ∈ (En w hD k P ha).B) || !ha.act t ||
        decide (((En w hD k P ha).dest t c i).1 ≠ nu d D X m ⟨.hole, in_hole⟩))) := fun _ => rfl
  refine ⟨fun i a' e' s' h' => ?_, fun i j h' => ?_, fun i => ?_⟩
  · cases hσ : σ i with
    | inr j =>
      rw [rd_dead _ hσ] at h'
      cases h'
    | inl z =>
      obtain ⟨a, e, s⟩ := z
      simp only [rd, hσ] at h'
      cases h1 : kl X m (ha.act t) a with
      | some j => simp [out, h1] at h'
      | none =>
        cases h2 : kl X m (ha.act t) (nxA d D P lam σ i a e s).1 with
        | some j => simp [out, h1, h2] at h'
        | none =>
          simp only [out, h1, h2, Sum.inl.injEq] at h'
          obtain ⟨g1, g2, g3⟩ := dest_eq (w := w) (hD := hD) hR hG hσ h1
          have hup := (up_iff (w := w) (hD := hD) (P := P) hR hσ).2 h1
          have hho : (En w hD k P ha).honestUp t c i = true := by
            rw [Env.honestUp, hup, decide_eq_true (hB i)]
            rfl
          have hval : Val d D (nxA d D P lam σ i a e s).1 :=
            Mv.val (mvA_mv w.lt hD _ _ _) (hR.live i a e s hσ).2.2.2.2.1
          have e1 : ((En w hD k P ha).round t c).pos i = ((En w hD k P ha).dest t c i).1 :=
            ite_eq_left hup
          have e2 : ((En w hD k P ha).round t c).entry i = ((En w hD k P ha).dest t c i).2 :=
            ite_eq_left hup
          have e3 : ((En w hD k P ha).round t c).state i = ((En w hD k P ha).res t c i).1 :=
            ite_eq_left hho
          rw [e1, e2, e3, res_eq hR hG hσ h1, g1, g2, hal, hup]
          rw [h'] at g3 hval h2 g1 ⊢
          refine ⟨?_, rfl, rfl, ?_, hval, g3⟩
          · rw [decide_hole, g1]
            rcases (kl_iff _ _).1 h2 with h3 | h3
            · simp [h3]
            · simp [h3]
          · exact congrArg (fun z => z.2.2) h'
  · rw [hal]
    cases hσ : σ i with
    | inr j' => rw [up_dead hR hσ, Bool.false_and]
    | inl z =>
      obtain ⟨a, e, s⟩ := z
      cases h1 : kl X m (ha.act t) a with
      | some j' =>
        have : (En w hD k P ha).up t c i = false := by
          rw [← Bool.not_eq_true, up_iff hR hσ, h1]
          simp
        rw [this, Bool.false_and]
      | none =>
        obtain ⟨g1, -, -⟩ := dest_eq (w := w) (hD := hD) hR hG hσ h1
        cases h2 : kl X m (ha.act t) (nxA d D P lam σ i a e s).1 with
        | none => simp [rd, hσ, out, h1, h2] at h'
        | some j' =>
          have h3 : ¬ (ha.act t = false ∨ emb X m (nxA d D P lam σ i a e s).1 ≠ .hole) := by
            rw [← kl_iff, h2]
            simp
          rw [decide_hole, g1, decide_eq_false (hB i)]
          push Not at h3
          simp [h3.1, h3.2]
  · have h1 : (En w hD k P ha).picks t c i = false := by
      simp [Env.picks, Env.wantsPick, En]
    have h2 : (En w hD k P ha).drops t c i = false := by
      simp [Env.drops, En]
    show c.carry i + (if (En w hD k P ha).picks t c i = true then 1 else 0) -
      (if (En w hD k P ha).drops t c i = true then 1 else 0) = 0
    rw [h1, h2, hR.carry i]
    rfl

/-- **A protocol that solves the instances of all worlds explores all worlds.** -/
theorem explores_of_solves (hD : 0 < D)
    (h : ∀ lam X m (w : Wd d D lam X m), SolvesW axes_graph_home P (inst w hD k)) :
    Explores d D P k := by
  intro lam X m w act r r0 hr a hav haX T
  have hin : In d D X m (.t a) := ⟨hav, haX⟩
  let ha : HoleAdv := ⟨act, fun _ => true⟩
  let c0 : Config (Nat.card {x // In d D X m x}) k :=
    initConfig .none .none P (nu d D X m ⟨.t [], in_nil w⟩) fun _ => nu d D X m ⟨.t [], in_nil w⟩
  have hR : ∀ t, Rel d D X m ((En w hD k P ha).run c0 t) (r t) := by
    intro t
    induction t with
    | zero =>
      rw [r0]
      refine ⟨fun i a e s h => ?_, fun i j h => (by cases h), fun i => rfl⟩
      simp only [ini, Sum.inl.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      refine ⟨rfl, ?_, rfl, rfl, trivial, fun j hj h => absurd (List.suffix_nil.1 h) (w.ne j hj)⟩
      rw [emb_of_in (in_nil w)]
      exact dec_nu _ _
    | succ t ih =>
      obtain ⟨h1, h2⟩ := hr (t + 1) t (by omega)
      rw [h1] at h2 ⊢
      exact rel_round (ha := ha) (t := t) ih h2
  have hgoal : ∀ v, Reach (gr w hD) (nu d D X m ⟨.hole, in_hole⟩) (nu d D X m ⟨.t [], in_nil w⟩) v →
      VisitedIO ((En w hD k P ha).run c0) ∅ v := h lam X m w ha ∅ advIdle (by simp)
  obtain ⟨t, ht, i, -, h1, h2⟩ := hgoal _ (reach_t w hD a hin) T
  refine ⟨t, ht, i, ?_⟩
  cases hσ : r t i with
  | inr j =>
    rw [(hR t).dead i j hσ] at h1
    cases h1
  | inl z =>
    obtain ⟨b, e, s⟩ := z
    have h3 := ((hR t).live i b e s hσ).2.1
    rw [h2, dec_nu] at h3
    exact ⟨e, s, by rw [hσ, emb_eq_t h3.symm]⟩

end Bridge

/-! ## Part 5: the row -/

/-- **The survey's row** ([Bhattacharya2025Perpetual] Thm 10 p. 10): for every `d ≥ 4`, no protocol for at
most `2 d - 2` agents explores the component of the home on all graphs of maximum degree at most `d`. -/
theorem graph_home_two_lb :
    Claims.gray_hole_exploration.obligation_lb_Bhattacharya2025Perpetual_graph_home_0_at_model := by
  intro d hd
  rintro ⟨alg, ha, -, -, -, ⟨w, -, -⟩, hall⟩
  have hk : (alg : GHAlgo).k ≤ 2 * d - 2 := ha w
  refine not_explores (D := 3 * (alg : GHAlgo).k + 4) (by omega) hk le_rfl
    (explores_of_solves (P := (alg : GHAlgo).P) (by omega) fun lam X m w => ?_)
  have hfit : Fits axes_graph_home (inst w (by omega) (alg : GHAlgo).k) :=
    ⟨trivial, fun _ => rfl, fun _ _ => rfl⟩
  refine solves_iff.1 (hall ⟨_, hfit⟩ (admits_iff.2 ⟨rfl, ?_, ?_⟩) ?_)
  · intro h
    exact absurd h (by decide)
  · intro h
    exact absurd h (by decide)
  · show Finset.univ.sup (inst w (by omega) (alg : GHAlgo).k).G.degree ≤ d
    exact Finset.sup_le fun x _ => (inst w (by omega) (alg : GHAlgo).k).G.degree_le x

end MobilityMatters.Survey.GrayHoleExploration.Rows.GraphHomeLower
