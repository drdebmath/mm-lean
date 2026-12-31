module

public import MobilityMatters.Graphs.AgentsRound
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Cube-connected cycles and their trap: the part without a model

`CCC(d)`, `d = 2m`, `m ≥ 2`: nodes `(x, i)`, `x : Fin d → Bool`, `i : Fin d`.  Port `0` joins
`i ↔ i xor 1`, port `1` joins `2j + 1 ↔ 2j + 2 (mod d)`, port `2` flips the bit `i` of `x`.  Every
port is an involution (`nbrC_nbrC`): the port graph is cubic and its ports are an edge colouring
(`rev v p = p`).  Any two nodes are joined by a walk of length `≤ 4d` (`walk_le`).

The declarations were moved here unchanged, with their names and namespaces, from
`Survey/Exploration/IncDFS/CCC.lean` and `Survey/Exploration/IncDFS/Lower.lean` (hub task #6797), so
that a file of another family can use the trap without the model of `exploration/perpetual`.
`trap_misses` is new: it is the counting step that `Lower.no_rep` contained.

| Source | Lean name | Status |
|---|---|---|
| the cubic port graph `CCC(2m)`, connected, diameter at most `8m` | `CCC.cccPG`, `CCC.ccc_connected`, `CCC.ccc_diam` | PROVED |
| trap graphs of [Fraigniaud2005Automaton], here on `CCC(2m)`: an eventually periodic walk visits few nodes | `Lower.trap` | PROVED |
| such a walk misses a node of every large `CCC(2m)` | `Lower.trap_misses` | PROVED |
-/

namespace MobilityMatters.Survey.Exploration.IncDFS.CCC

open Function
open MobilityMatters.Graphs.AgentsRound

variable {m : ℕ}

/-- The nodes. -/
abbrev Node (m : ℕ) : Type := (Fin (2 * m) → Bool) × Fin (2 * m)

/-- Port `0` on the cycle. -/
def c0 (i : Fin (2 * m)) : Fin (2 * m) :=
  ⟨if i.val % 2 = 0 then i.val + 1 else i.val - 1, by split_ifs <;> omega⟩

/-- Port `1` on the cycle. -/
def c1 (i : Fin (2 * m)) : Fin (2 * m) :=
  ⟨if i.val % 2 = 1 then (if i.val + 1 = 2 * m then 0 else i.val + 1)
    else (if i.val = 0 then 2 * m - 1 else i.val - 1), by have := i.isLt; split_ifs <;> omega⟩

/-- Port `2`: flip a bit. -/
def flip (x : Fin (2 * m) → Bool) (i : Fin (2 * m)) : Fin (2 * m) → Bool := update x i (!x i)

/-- The neighbour through a port. -/
def nbrC (z : Node m) (p : Fin 3) : Node m :=
  if p.val = 0 then (z.1, c0 z.2) else if p.val = 1 then (z.1, c1 z.2) else (flip z.1 z.2, z.2)

/-- Port `0` is an involution on cycle positions: applying `c0` twice to `i : Fin (2 * m)` returns `i`. `c0` moves an even position to the next position and an odd position to the previous one, so the second application reverses the first. -/
theorem c0_c0 (i : Fin (2 * m)) : c0 (c0 i) = i := by
  apply Fin.ext; unfold c0; simp only; split_ifs <;> omega

/-- Under `hm : 2 ≤ m`, port `1` is an involution on cycle positions: applying `c1` twice to `i : Fin (2 * m)` returns `i`. `c1` sends an odd position `i` to `i + 1`, or to `0` when `i + 1 = 2 * m`, and an even position `i` to `i - 1`, or to `2 * m - 1` when `i = 0`, so the second application reverses the first. -/
theorem c1_c1 (hm : 2 ≤ m) (i : Fin (2 * m)) : c1 (c1 i) = i := by
  apply Fin.ext; unfold c1; simp only
  have hi := i.isLt
  split_ifs <;> first | omega | contradiction

/-- Flipping the bit at `i` twice restores the whole function: `flip (flip x i) i = x` for `x : Fin (2 * m) → Bool`. At `i` the Boolean is negated twice; at every other position `flip` leaves `x` unchanged. -/
theorem flip_flip (x : Fin (2 * m) → Bool) (i : Fin (2 * m)) : flip (flip x i) i = x := by
  funext t; unfold flip
  by_cases h : t = i
  · subst h; simp
  · simp [update_of_ne h]

/-- Port `0` never fixes a cycle position: `c0 i ≠ i` for `i : Fin (2 * m)`, since `c0` moves an even position up by one and an odd position down by one. -/
theorem c0_ne (i : Fin (2 * m)) : c0 i ≠ i := by
  intro h; have := congrArg Fin.val h; unfold c0 at this; simp only at this
  have hi := i.isLt
  split_ifs at this with h1 <;> omega

/-- Under `hm : 2 ≤ m`, port `1` never fixes a cycle position: `c1 i ≠ i` for `i : Fin (2 * m)`, since `c1` sends an odd position `i` to `i + 1` (or to `0` when `i + 1 = 2 * m`) and an even position `i` to `i - 1` (or to `2 * m - 1` when `i = 0`), never to `i` itself. -/
theorem c1_ne (hm : 2 ≤ m) (i : Fin (2 * m)) : c1 i ≠ i := by
  intro h; have := congrArg Fin.val h; unfold c1 at this; simp only at this
  have hi := i.isLt
  split_ifs at this <;> omega

/-- Under `hm : 2 ≤ m`, ports `0` and `1` give different cycle positions: `c0 i ≠ c1 i` for `i : Fin (2 * m)`. `c0` sends an even position `i` to `i + 1` and an odd position `i` to `i - 1`, while `c1` sends an odd position `i` to `i + 1` (or to `0` when `i + 1 = 2 * m`) and an even position `i` to `i - 1` (or to `2 * m - 1` when `i = 0`), so the two ports send each `i` to a different neighbour. -/
theorem c0_ne_c1 (hm : 2 ≤ m) (i : Fin (2 * m)) : c0 i ≠ c1 i := by
  intro h; have := congrArg Fin.val h; unfold c0 c1 at this; simp only at this
  have hi := i.isLt
  split_ifs at this <;> omega

/-- Flipping the bit at `i` changes the function: `flip x i ≠ x` for `x : Fin (2 * m) → Bool`, since the two functions already differ at `i`, where `flip x i` has `!x i`. -/
theorem flip_ne (x : Fin (2 * m) → Bool) (i : Fin (2 * m)) : flip x i ≠ x := by
  intro h; have := congrFun h i; unfold flip at this; simp at this

/-- Under `hm : 2 ≤ m`, every port is an involution on nodes: going from `z : Node m` through port `p : Fin 3` and then through the same port again returns to `z`. Ports `0` and `1` use `c0_c0` and `c1_c1` on the cycle coordinate, and port `2` uses `flip_flip` on the Boolean coordinate. -/
theorem nbrC_nbrC (hm : 2 ≤ m) (z : Node m) (p : Fin 3) : nbrC (nbrC z p) p = z := by
  unfold nbrC
  split_ifs <;> simp_all [c0_c0, c1_c1 hm, flip_flip]

/-- Under `hm : 2 ≤ m`, no port is a loop: `nbrC z p ≠ z` for `z : Node m` and `p : Fin 3`. Ports `0` and `1` change the cycle coordinate, by `c0_ne` and `c1_ne`; port `2` changes the Boolean coordinate, by `flip_ne`. -/
theorem nbrC_ne (hm : 2 ≤ m) (z : Node m) (p : Fin 3) : nbrC z p ≠ z := by
  unfold nbrC
  split_ifs
  · intro h; exact c0_ne z.2 (congrArg Prod.snd h)
  · intro h; exact c1_ne hm z.2 (congrArg Prod.snd h)
  · intro h; exact flip_ne z.1 z.2 (congrArg Prod.fst h)

/-- Under `hm : 2 ≤ m`, distinct ports from the same node `z : Node m` lead to distinct neighbours: if `hpq : p ≠ q` for `p q : Fin 3`, then `nbrC z p ≠ nbrC z q`. The proof compares the second coordinates only, with `omega`, `c0_ne_c1`, `c0_ne` and `c1_ne`: ports `0` and `1` against each other are separated by `c0_ne_c1`, and port `2` against port `0` or port `1` is separated by `c0_ne` or `c1_ne`, since ports `0` and `1` change the cycle coordinate from `z.2` while port `2` leaves it unchanged. -/
theorem nbrC_inj (hm : 2 ≤ m) (z : Node m) (p q : Fin 3) (hpq : p ≠ q) : nbrC z p ≠ nbrC z q := by
  have hp := p.isLt; have hq := q.isLt
  have hne : p.val ≠ q.val := fun h => hpq (Fin.ext h)
  unfold nbrC
  intro h
  split_ifs at h with h1 h2 h3 h4 h3 h4 h3 h4
  all_goals first
    | omega
    | exact c0_ne_c1 hm z.2 (congrArg Prod.snd h)
    | exact c0_ne_c1 hm z.2 (congrArg Prod.snd h).symm
    | exact c0_ne z.2 (congrArg Prod.snd h).symm
    | exact c1_ne hm z.2 (congrArg Prod.snd h).symm
    | exact c0_ne z.2 (congrArg Prod.snd h)
    | exact c1_ne hm z.2 (congrArg Prod.snd h)

/-! ## Walks -/

variable (m) in
/-- The graph on the nodes. -/
def HC (hm : 2 ≤ m) : SimpleGraph (Node m) where
  Adj z z' := ∃ p, nbrC z p = z'
  symm := ⟨fun z z' h => by obtain ⟨p, hp⟩ := h; exact ⟨p, by rw [← hp]; exact nbrC_nbrC hm z p⟩⟩
  loopless := ⟨fun z h => by obtain ⟨p, hp⟩ := h; exact nbrC_ne hm z p hp⟩

/-- A walk of length at most `k`. -/
def RL (hm : 2 ≤ m) (z z' : Node m) (k : ℕ) : Prop := ∃ p : (HC m hm).Walk z z', p.length ≤ k

/-- Reflexivity for `RL`: under `hm : 2 ≤ m`, every node `z : Node m` reaches itself in at most `k` steps, for any `k : ℕ`, via the empty walk of length `0`. -/
theorem RL_refl (hm : 2 ≤ m) (z : Node m) (k : ℕ) : RL hm z z k := ⟨.nil, Nat.zero_le _⟩

/-- Transitivity for `RL` under `hm : 2 ≤ m`: if `h1 : RL hm a b k` and `h2 : RL hm b c l`, then appending the two walks gives `RL hm a c (k + l)`. -/
theorem RL_trans {hm : 2 ≤ m} {a b c : Node m} {k l : ℕ} (h1 : RL hm a b k) (h2 : RL hm b c l) :
    RL hm a c (k + l) := by
  obtain ⟨p, hp⟩ := h1; obtain ⟨q, hq⟩ := h2
  exact ⟨p.append q, by rw [SimpleGraph.Walk.length_append]; omega⟩

theorem RL_mono {hm : 2 ≤ m} {a b : Node m} {k l : ℕ} (h : RL hm a b k) (hkl : k ≤ l) :
    RL hm a b l := by
  obtain ⟨p, hp⟩ := h; exact ⟨p, hp.trans hkl⟩

theorem RL_port (hm : 2 ≤ m) (z : Node m) (p : Fin 3) : RL hm z (nbrC z p) 1 :=
  ⟨SimpleGraph.Walk.cons (⟨p, rfl⟩ : (HC m hm).Adj z (nbrC z p)) .nil, le_rfl⟩

/-- One step forward on the cycle. -/
theorem RL_adv (hm : 2 ≤ m) (x : Fin (2 * m) → Bool) (k : ℕ) (hk : k + 1 < 2 * m) :
    RL hm (x, ⟨k, by omega⟩) (x, ⟨k + 1, hk⟩) 1 := by
  by_cases he : k % 2 = 0
  · have : nbrC (x, (⟨k, by omega⟩ : Fin (2 * m))) 0 = (x, ⟨k + 1, hk⟩) := by
      unfold nbrC c0; simp [he]
    rw [← this]; exact RL_port hm _ 0
  · have : nbrC (x, (⟨k, by omega⟩ : Fin (2 * m))) 1 = (x, ⟨k + 1, hk⟩) := by
      unfold nbrC c1
      simp only [show ((1 : Fin 3).val = 1) by rfl]
      simp [show k % 2 = 1 by omega, show k + 1 ≠ 2 * m by omega]
    rw [← this]; exact RL_port hm _ 1

/-- From the last position to `0`. -/
theorem RL_wrap (hm : 2 ≤ m) (x : Fin (2 * m) → Bool) :
    RL hm (x, ⟨2 * m - 1, by omega⟩) (x, ⟨0, by omega⟩) 1 := by
  have : nbrC (x, (⟨2 * m - 1, by omega⟩ : Fin (2 * m))) 1 = (x, ⟨0, by omega⟩) := by
    unfold nbrC c1
    simp only [show ((1 : Fin 3).val = 1) by rfl]
    simp [show (2 * m - 1) % 2 = 1 by omega, show 2 * m - 1 + 1 = 2 * m by omega]
  rw [← this]; exact RL_port hm _ 1

theorem RL_up (hm : 2 ≤ m) (x : Fin (2 * m) → Bool) (k : ℕ) :
    ∀ l (hl : k + l < 2 * m), RL hm (x, ⟨k, by omega⟩) (x, ⟨k + l, hl⟩) l := by
  intro l
  induction l with
  | zero => intro _; exact RL_refl hm _ _
  | succ l ih =>
    intro hl
    exact RL_trans (ih (by omega)) (RL_adv hm x (k + l) (by omega))

/-- Fix the bits one by one. -/
theorem RL_bits (hm : 2 ≤ m) (x y : Fin (2 * m) → Bool) :
    ∀ k (hk : k < 2 * m), RL hm (x, ⟨0, by omega⟩)
      (fun t => if t.val < k then y t else x t, ⟨k, hk⟩) (2 * k) := by
  intro k
  induction k with
  | zero =>
    intro hk
    have : (fun t : Fin (2 * m) => if t.val < 0 then y t else x t) = x := by funext t; simp
    rw [this]; exact RL_refl hm _ _
  | succ k ih =>
    intro hk
    set xk : Fin (2 * m) → Bool := fun t => if t.val < k then y t else x t
    set xk1 : Fin (2 * m) → Bool := fun t => if t.val < k + 1 then y t else x t
    have hmid : RL hm (xk, ⟨k, by omega⟩) (xk1, ⟨k, by omega⟩) 1 := by
      by_cases hb : x ⟨k, by omega⟩ = y ⟨k, by omega⟩
      · have : xk1 = xk := by
          funext t
          simp only [xk, xk1]
          by_cases h1 : t.val < k
          · simp [h1, show t.val < k + 1 by omega]
          · by_cases h2 : t.val = k
            · have : t = ⟨k, by omega⟩ := Fin.ext h2
              rw [this]; simp [hb]
            · simp [h1, show ¬ t.val < k + 1 by omega]
        rw [this]; exact RL_mono (RL_refl hm _ _) (Nat.zero_le _)
      · have : nbrC (xk, (⟨k, by omega⟩ : Fin (2 * m))) 2 = (xk1, ⟨k, by omega⟩) := by
          unfold nbrC
          simp only [show ((2 : Fin 3).val = 0) ↔ False by decide,
            show ((2 : Fin 3).val = 1) ↔ False by decide, ite_false]
          refine Prod.ext ?_ rfl
          funext t
          show update xk ⟨k, by omega⟩ (!xk ⟨k, by omega⟩) t = xk1 t
          by_cases h2 : t = ⟨k, by omega⟩
          · rw [h2, update_self]
            simp only [xk, xk1, lt_irrefl, ite_false, show k < k + 1 by omega, ite_true]
            cases hx : x ⟨k, by omega⟩ <;> cases hy : y ⟨k, by omega⟩ <;> simp_all
          · rw [update_of_ne h2]
            have h3 : t.val ≠ k := fun h => h2 (Fin.ext h)
            simp only [xk, xk1]
            by_cases h1 : t.val < k
            · simp [h1, show t.val < k + 1 by omega]
            · simp [h1, show ¬ t.val < k + 1 by omega]
        rw [← this]; exact RL_port hm _ 2
    exact RL_mono (RL_trans (ih (by omega)) (RL_trans hmid (RL_adv hm _ k hk))) (by omega)

/-- **Any two nodes are at most `8m` apart.** -/
theorem walk_le (hm : 2 ≤ m) (a b : Node m) : RL hm a b (8 * m) := by
  obtain ⟨x, i⟩ := a
  obtain ⟨y, j⟩ := b
  -- to position `2m - 1`, then `0`
  have h1 : RL hm (x, i) (x, ⟨0, by omega⟩) (2 * m) := by
    have := RL_up hm x i.val (2 * m - 1 - i.val) (by omega)
    have e1 : (x, (⟨i.val + (2 * m - 1 - i.val), by omega⟩ : Fin (2 * m))) =
        (x, ⟨2 * m - 1, by omega⟩) := by
      congr 1; exact Fin.ext (by simp only; omega)
    rw [e1] at this
    exact RL_mono (RL_trans this (RL_wrap hm x)) (by omega)
  -- fix the bits
  have h2 : RL hm (x, ⟨0, by omega⟩) (y, ⟨0, by omega⟩) (4 * m) := by
    have := RL_bits hm x y (2 * m - 1) (by omega)
    have h3 : RL hm (fun t => if t.val < 2 * m - 1 then y t else x t, ⟨2 * m - 1, by omega⟩)
        (y, ⟨2 * m - 1, by omega⟩) 1 := by
      by_cases hb : x ⟨2 * m - 1, by omega⟩ = y ⟨2 * m - 1, by omega⟩
      · have : (fun t : Fin (2 * m) => if t.val < 2 * m - 1 then y t else x t) = y := by
          funext t
          by_cases h1 : t.val < 2 * m - 1
          · simp [h1]
          · have : t = ⟨2 * m - 1, by omega⟩ := Fin.ext (by show t.val = 2 * m - 1; have := t.isLt; omega)
            rw [this]; simp [hb]
        rw [this]; exact RL_mono (RL_refl hm _ _) (Nat.zero_le _)
      · have : nbrC (fun t : Fin (2 * m) => if t.val < 2 * m - 1 then y t else x t,
            (⟨2 * m - 1, by omega⟩ : Fin (2 * m))) 2 = (y, ⟨2 * m - 1, by omega⟩) := by
          unfold nbrC
          simp only [show ((2 : Fin 3).val = 0) ↔ False by decide,
            show ((2 : Fin 3).val = 1) ↔ False by decide, ite_false]
          refine Prod.ext ?_ rfl
          funext t
          dsimp only [flip]
          by_cases h2 : t = ⟨2 * m - 1, by omega⟩
          · rw [h2]
            simp only [update_self, lt_irrefl, ite_false]
            cases hx : x ⟨2 * m - 1, by omega⟩ <;> cases hy : y ⟨2 * m - 1, by omega⟩ <;> simp_all
          · rw [update_of_ne h2]
            have : t.val < 2 * m - 1 := by
              have := t.isLt; have h3 : t.val ≠ 2 * m - 1 := fun h => h2 (Fin.ext h); omega
            simp [this]
        rw [← this]; exact RL_port hm _ 2
    exact RL_mono (RL_trans (RL_trans this h3) (RL_wrap hm y)) (by omega)
  -- to `j`
  have h3 : RL hm (y, ⟨0, by omega⟩) (y, j) (2 * m) := by
    have := RL_up hm y 0 j.val (by omega)
    have e1 : (y, (⟨0 + j.val, by omega⟩ : Fin (2 * m))) = (y, j) := by
      congr 1; exact Fin.ext (by simp only; omega)
    rw [e1] at this
    exact RL_mono this (by omega)
  exact RL_mono (RL_trans (RL_trans h1 h2) h3) (by omega)

/-! ## The port graph on `Fin n` -/

theorem card_node (m : ℕ) : Fintype.card (Node m) = 2 ^ (2 * m) * (2 * m) := by
  simp [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]

variable (m) in
/-- The nodes as `Fin n`. -/
noncomputable def eqv : Node m ≃ Fin (Fintype.card (Node m)) := Fintype.equivFin _

theorem card_pos (hm : 2 ≤ m) : 0 < Fintype.card (Node m) := by
  rw [card_node]; positivity

/-- The port graph. -/
noncomputable def cccPG (hm : 2 ≤ m) : PortGraph (Fin (Fintype.card (Node m))) 3 where
  degree := fun _ => 3
  degree_le := fun _ => le_rfl
  nbr := fun v p => eqv m (nbrC ((eqv m).symm v) p)
  nbr_inj := fun v p q _ _ hpq h => nbrC_inj hm _ p q hpq ((eqv m).injective h)
  rev := fun _ p => p
  rev_valid := fun _ p hp => hp
  rev_spec := fun v p _ => by simp [nbrC_nbrC hm]

/-- The graph. -/
noncomputable def cccH (hm : 2 ≤ m) : SimpleGraph (Fin (Fintype.card (Node m))) :=
  SimpleGraph.comap (eqv m).symm (HC m hm)

theorem ccc_compat (hm : 2 ≤ m) (v w : Fin (Fintype.card (Node m))) :
    (cccH hm).Adj v w ↔ ∃ p : Fin 3, p.val < (cccPG hm).degree v ∧ (cccPG hm).nbr v p = w := by
  show (∃ p, nbrC ((eqv m).symm v) p = (eqv m).symm w) ↔ _
  constructor
  · rintro ⟨p, hp⟩
    exact ⟨p, p.isLt, by show eqv m _ = w; rw [hp]; simp⟩
  · rintro ⟨p, -, hp⟩
    exact ⟨p, by rw [← hp]; show _ = (eqv m).symm (eqv m _); simp⟩

/-- The graph homomorphism from the nodes. -/
noncomputable def homC (hm : 2 ≤ m) : HC m hm →g cccH hm where
  toFun := eqv m
  map_rel' := by
    intro a b h
    show (HC m hm).Adj ((eqv m).symm (eqv m a)) ((eqv m).symm (eqv m b))
    simpa using h

theorem ccc_walk (hm : 2 ≤ m) (u v : Fin (Fintype.card (Node m))) :
    ∃ p : (cccH hm).Walk u v, p.length ≤ 8 * m := by
  obtain ⟨q, hq⟩ := walk_le hm ((eqv m).symm u) ((eqv m).symm v)
  have := q.map (homC hm)
  refine ⟨(q.map (homC hm)).copy (by simp [homC]) (by simp [homC]), ?_⟩
  rw [SimpleGraph.Walk.length_copy, SimpleGraph.Walk.length_map]; exact hq

theorem ccc_connected (hm : 2 ≤ m) : (cccH hm).Connected := by
  have : Nonempty (Fin (Fintype.card (Node m))) := ⟨⟨0, card_pos hm⟩⟩
  exact SimpleGraph.Connected.mk (fun u v => (ccc_walk hm u v).elim fun p _ => p.reachable)

theorem ccc_diam (hm : 2 ≤ m) : (cccH hm).diam ≤ 8 * m := by
  have : (cccH hm).ediam ≤ (8 * m : ℕ) := by
    apply SimpleGraph.ediam_le_of_edist_le
    intro u v
    obtain ⟨p, hp⟩ := ccc_walk hm u v
    exact (SimpleGraph.edist_le p).trans (by exact_mod_cast hp)
  exact ENat.toNat_le_of_le_natCast this

end MobilityMatters.Survey.Exploration.IncDFS.CCC

namespace MobilityMatters.Survey.Exploration.IncDFS.Lower

open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Survey.Exploration.IncDFS.CCC
open Function

/-- The move of an action on the nodes. -/
def sig {m : ℕ} : AgentAct (Fin 3) → Node m → Node m
  | .leave q => fun z => nbrC z q
  | _ => id

/-! ## The trap: an eventually periodic walk visits few nodes -/

section trap

variable {m : ℕ}

/-- The cycle part of a move. -/
def stepI : AgentAct (Fin 3) → Fin (2 * m) → Fin (2 * m)
  | .leave q => fun i => if q.val = 0 then c0 i else if q.val = 1 then c1 i else i
  | _ => id

/-- The bits a move flips. -/
def fl : AgentAct (Fin 3) → Fin (2 * m) → Fin (2 * m) → Bool
  | .leave q => fun i s => decide (q.val = 2 ∧ s = i)
  | _ => fun _ _ => false

/-- Splitting a move into its two components: `sig a z` has bit vector
`fun s => xor (z.1 s) (fl a z.2 s)` and cycle position `stepI a z.2`. For `stay`
and `terminate` this is the identity on `z`; for `leave q`, `fl` records the bit
flipped when `q = 2` and `stepI` records the cycle move for `q = 0` or `q = 1`. -/
theorem sig_eq (a : AgentAct (Fin 3)) (z : Node m) :
    sig a z = (fun s => xor (z.1 s) (fl a z.2 s), stepI a z.2) := by
  cases a with
  | stay => simp [sig, fl, stepI]
  | terminate => simp [sig, fl, stepI]
  | leave q =>
    have hq := q.isLt
    simp only [sig, fl, stepI, nbrC]
    split_ifs with h0 h1
    · refine Prod.ext ?_ rfl; funext s; simp [h0]
    · refine Prod.ext ?_ rfl; funext s; simp [h1]
    · have h2 : q.val = 2 := by omega
      refine Prod.ext ?_ rfl
      funext s
      unfold CCC.flip
      by_cases hs : s = z.2
      · subst hs; simp [h2]
      · simp [h2, hs]

variable (act : ℕ → AgentAct (Fin 3)) (z : ℕ → Node m)
  (hz : ∀ t, z (t + 1) = sig (act t) (z t))

/-- The flips accumulated from `T` during `k` steps. -/
def acc (T : ℕ) : ℕ → Fin (2 * m) → Bool
  | 0 => fun _ => false
  | k + 1 => fun s => xor (acc T k s) (fl (act (T + k)) (z (T + k)).2 s)

include hz in
/-- Accumulating the bit flips along the walk: under the step rule `hz`, the bit
vector of `z (T + k)` at `s` is `xor ((z T).1 s) (acc act z T k s)` -- the initial
bit at `T`, xored with the flips `acc` accumulates over the next `k` steps. -/
theorem z_acc (T : ℕ) : ∀ k s, (z (T + k)).1 s = xor ((z T).1 s) (acc act z T k s) := by
  intro k
  induction k with
  | zero => intro s; simp [acc]
  | succ k ih =>
    intro s
    rw [← Nat.add_assoc, hz, sig_eq]
    simp only [acc]
    rw [ih s, Bool.xor_assoc]

include hz in
/-- The cycle position is periodic under the same shift as the actions: if `hz`
is the step rule, `hQ` says `act (t + Q) = act t` for all `t ≥ T`, and `hi` says
the cycle position `(z (T + Q)).2` already equals `(z T).2`, then
`(z (T + k + Q)).2 = (z (T + k)).2` for every `k`. -/
theorem i_per (T Q : ℕ) (hQ : ∀ t, T ≤ t → act (t + Q) = act t) (hi : (z (T + Q)).2 = (z T).2) :
    ∀ k, (z (T + k + Q)).2 = (z (T + k)).2 := by
  intro k
  induction k with
  | zero => simpa using hi
  | succ k ih =>
    rw [show T + (k + 1) + Q = (T + k + Q) + 1 by omega, hz, ← Nat.add_assoc, hz, sig_eq, sig_eq]
    simp only
    rw [ih, hQ _ (by omega)]

include hz in
/-- The accumulated flips repeat after one period: under `hz`, the action
periodicity `hQ` for `t ≥ T`, and the cycle-position repetition `hi` at `T + Q`,
the flips accumulated over `k` steps starting at `T + Q` equal those starting at
`T`, for every `k`. -/
theorem acc_per (T Q : ℕ) (hQ : ∀ t, T ≤ t → act (t + Q) = act t)
    (hi : (z (T + Q)).2 = (z T).2) : ∀ k, acc act z (T + Q) k = acc act z T k := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    funext s
    simp only [acc]
    rw [ih, show T + Q + k = T + k + Q by omega, hQ _ (by omega), i_per act z hz T Q hQ hi k]

include hz in
/-- **Twice the period brings the walk back.** -/
theorem z_back (T Q : ℕ) (hQ : ∀ t, T ≤ t → act (t + Q) = act t)
    (hi : (z (T + Q)).2 = (z T).2) : z (T + 2 * Q) = z T := by
  have h2 : (z (T + 2 * Q)).2 = (z T).2 := by
    have := i_per act z hz T Q hQ hi Q
    rw [show T + Q + Q = T + 2 * Q by omega] at this
    rw [this, hi]
  refine Prod.ext ?_ h2
  funext s
  rw [show T + 2 * Q = (T + Q) + Q by omega, z_acc act z hz (T + Q) Q s, z_acc act z hz T Q s,
    acc_per act z hz T Q hQ hi Q, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]

include hz in
/-- The full walk is periodic with period `2 * Q` from `T` on: under `hz`, the
action periodicity `hQ` for `t ≥ T`, and the cycle-position repetition `hi` at
`T + Q`, `z (T + k + 2 * Q) = z (T + k)` for every `k`. -/
theorem z_period (T Q : ℕ) (hQ : ∀ t, T ≤ t → act (t + Q) = act t)
    (hi : (z (T + Q)).2 = (z T).2) : ∀ k, z (T + k + 2 * Q) = z (T + k) := by
  intro k
  induction k with
  | zero => simpa using z_back act z hz T Q hQ hi
  | succ k ih =>
    rw [show T + (k + 1) + 2 * Q = (T + k + 2 * Q) + 1 by omega, hz, ih, ← Nat.add_assoc, hz,
      show T + k + 2 * Q = (T + k + Q) + Q by omega, hQ _ (by omega), hQ _ (by omega)]

include hz in
/-- A periodic walk visits only finitely many distinct positions in its first
`T + 2 * Q + 1` steps: under `hz`, `hQ1 : 1 ≤ Q`, the action periodicity `hQ`
for `t ≥ T`, and the cycle-position repetition `hi` at `T + Q`, every `t` has a
`t' < T + 2 * Q + 1` with `z t = z t'`. -/
theorem z_few (T Q : ℕ) (hQ1 : 1 ≤ Q) (hQ : ∀ t, T ≤ t → act (t + Q) = act t)
    (hi : (z (T + Q)).2 = (z T).2) : ∀ t, ∃ t' < T + 2 * Q + 1, z t = z t' := by
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    by_cases ht : t < T + 2 * Q + 1
    · exact ⟨t, ht, rfl⟩
    · obtain ⟨t', ht', he⟩ := ih (t - 2 * Q) (by omega)
      refine ⟨t', ht', ?_⟩
      rw [← he]
      have := z_period act z hz T Q hQ hi (t - 2 * Q - T)
      rw [show T + (t - 2 * Q - T) + 2 * Q = t by omega,
        show T + (t - 2 * Q - T) = t - 2 * Q by omega] at this
      exact this

include hz in
/-- **The trap.**  If the actions are periodic from `a` with period `L ≥ 1`, the walk takes at
most `a + 4mL + 1` positions. -/
theorem trap (a L : ℕ) (hL : 1 ≤ L) (hper : ∀ t, a ≤ t → act (t + L) = act t) (hm : 1 ≤ m) :
    ∀ t, ∃ t' < a + 4 * m * L + 1, z t = z t' := by
  -- the cycle positions at the period starts
  have hmul : ∀ c t, a ≤ t → act (t + c * L) = act t := by
    intro c
    induction c with
    | zero => intro t _; simp
    | succ c ih =>
      intro t ht
      rw [show t + (c + 1) * L = (t + c * L) + L by ring, hper _ (by nlinarith), ih t ht]
  let j : Fin (2 * m + 1) → Fin (2 * m) := fun k => (z (a + k.val * L)).2
  obtain ⟨u, v, huv, hj⟩ := Fintype.exists_ne_map_eq_of_card_lt j (by simp)
  wlog hlt : u < v generalizing u v
  · exact this v u (Ne.symm huv) hj.symm (lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm huv))
  have hvd := v.isLt
  set T := a + u.val * L
  set Q := (v.val - u.val) * L
  have hQ : ∀ t, T ≤ t → act (t + Q) = act t := fun t ht => hmul _ t (by
    have : a ≤ T := Nat.le_add_right _ _; omega)
  have hi : (z (T + Q)).2 = (z T).2 := by
    have e : T + Q = a + v.val * L := by
      simp only [T, Q]
      rw [Nat.sub_mul]
      have : u.val * L ≤ v.val * L := Nat.mul_le_mul_right _ hlt.le
      omega
    rw [e]; exact hj.symm
  intro t
  have hQ1 : 1 ≤ Q := by
    have : 1 ≤ v.val - u.val := by have := Fin.lt_def.1 hlt; omega
    simp only [Q]; nlinarith
  obtain ⟨t', ht', he⟩ := z_few act z hz T Q hQ1 hQ hi t
  refine ⟨t', lt_of_lt_of_le ht' ?_, he⟩
  have h1 : u.val * L + 2 * ((v.val - u.val) * L) ≤ 4 * m * L := by
    have e : (v.val - u.val) * L + u.val * L = v.val * L := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (Fin.lt_def.1 hlt).le]
    have h2 : v.val * L ≤ 2 * m * L := Nat.mul_le_mul_right _ (by omega)
    have h3 : 4 * m * L = 2 * (2 * m * L) := by ring
    omega
  simp only [T, Q]; omega

include hz in
/-- **An eventually periodic walk misses a node** of every large `CCC(2m)`: the size `m` depends
only on the start `a` and the length `L` of the period. -/
theorem trap_misses (a L : ℕ) (hL : 1 ≤ L) (hper : ∀ t, a ≤ t → act (t + L) = act t)
    (hm : a + L + 2 ≤ m) : ∃ y, ∀ t, z t ≠ y := by
  classical
  have hfew := trap act z hz a L hL hper (by omega)
  set K := a + 4 * m * L + 1
  have hcard : (Finset.image z (Finset.range K)).card < (Finset.univ : Finset (Node m)).card := by
    refine lt_of_le_of_lt Finset.card_image_le ?_
    rw [Finset.card_range, Finset.card_univ, card_node]
    have h1 : 2 * m < 2 ^ (2 * m) := Nat.lt_two_pow_self
    have h2 : a + 2 * L + 1 < 2 ^ (2 * m) := by omega
    have h3 : K ≤ (a + 2 * L + 1) * (2 * m) := by
      simp only [K]; nlinarith
    calc K ≤ (a + 2 * L + 1) * (2 * m) := h3
      _ < 2 ^ (2 * m) * (2 * m) := Nat.mul_lt_mul_of_pos_right h2 (by omega)
  obtain ⟨y, -, hy⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  refine ⟨y, fun t ht => hy ?_⟩
  obtain ⟨t', ht', he⟩ := hfew t
  exact Finset.mem_image.2 ⟨t', Finset.mem_range.2 ht', he.symm.trans ht⟩

end trap

end MobilityMatters.Survey.Exploration.IncDFS.Lower
